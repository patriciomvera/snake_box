import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2295020 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 92369446043676) (lf 155653) (lf 155653)) (lf 8265006124671490523280) (lf 112713432342661) (lf 1941613)) (node (node (lf 112711552835717) (lf 117660227125306) (lf 112711552835717) (lf 112711552835717)) (lf 129205167022243) (lf 909391) (lf 9445818463007429755056)) (node (node (lf 47832446984211) (lf 139653010145376) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 122060556427418) (lf 3211535)) (node (lf 1302559) (lf 35738356211759) (lf 7315677221) (lf 3277151))) (node (node (node (lf 1409392645) (lf 94569274638376) (lf 1409392645) (lf 1409392645)) (lf 10773096719422698307588) (lf 44535120437257) (lf 130307833036972)) (node (node (lf 1433745) (lf 139650862661696) (lf 1433745) (lf 1433745)) (lf 129753983303820) (lf 114912724066449) (lf 8255135803)) (node (lf 1253401) (lf 3959840787) (lf 69825364451359) (lf 3211553)) (node (lf 10671579287) (lf 106115691405471) (lf 495453140528185382) (lf 11274616839))) (node (node (node (lf 1237127) (lf 102266124582956) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 647245) (lf 132507192090799)) (node (node (lf 10805715085) (lf 126457259802696) (lf 10805715085) (lf 10805715085)) (lf 16040468655) (lf 5704925204) (lf 141304358887647)) (node (lf 1269787) (lf 1499289) (lf 9371954918371161129118) (lf 3227955)) (node (lf 53328528777241) (lf 9371810785588751548574) (lf 66527500755017) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 109963377180726) (lf 110511187370117) (lf 110511187370117)) (lf 15637815465) (lf 7315529805) (lf 508967238012370992)) (node (node (lf 10335994003) (lf 17046683727) (lf 10335994003) (lf 10335994003)) (lf 62125695672361) (lf 122060220711062) (lf 3187075)) (node (lf 33537051025429) (lf 12752216218) (lf 141302345474257) (lf 3227975)) (node (lf 123708011454623) (lf 141300197744801) (lf 132506789159081) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 3422871587) (lf 1630279) (lf 7315742765)) (node (node (lf 139271) (lf 12483231802) (lf 139271) (lf 139271)) (lf 59926672416811) (lf 1958095) (lf 811091)) (node (node (lf 84023517546408279781031942) (lf 16107110512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607913) (lf 123160135155868) (lf 3326223)) (node (lf 6375612447) (lf 69823350956063) (lf 59380608024644) (lf 3211631))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (lf 56627600613411) (lf 468418346611146760) (lf 69826572574827)) (node (node (lf 1433759) (lf 1597524) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 132506252353737) (lf 999484)) (node (lf 18143619751945) (lf 34638307680279) (lf 105785658228184424395685918) (lf 3326241)) (node (lf 14966579351) (lf 140200686117047) (lf 130857454854342) (lf 12214255623))) (node (node (node (lf 22541666164741) (lf 11543371820) (lf 22541666164741) (lf 22541666164741)) (lf 8486322024707295297670) (lf 1695949) (lf 140203773485287)) (node (node (lf 11879456905) (lf 688207) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 1761367) (lf 140754602934462)) (node (lf 87421711769747) (lf 1384601) (lf 6510329888) (lf 3244349)) (node (lf 35736342700049) (lf 35738356260913) (lf 7584161865) (lf 14362402902))) (node (node (node (lf 6198790635083801870468) (lf 117659958689846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994520702001000833058) (lf 14027432077) (lf 132507192107185)) (node (node (lf 15944596496389) (lf 15435874388) (lf 15944596496389) (lf 15944596496389)) (lf 62126769446953) (lf 123709622395033) (lf 3260675)) (node (lf 270233571774644236) (lf 4094124077) (lf 9445746397716005191888) (lf 3195211)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 1925227) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 13892812828) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 12027736550504854511622) (lf 7584194605)) (node (node (lf 253959) (lf 12885549120) (lf 253959) (lf 253959)) (lf 3984766962290204688420) (lf 53331750395921) (lf 1040507)) (node (lf 100615985488019) (lf 8855301943827497320616) (lf 53332690034775) (lf 3211543)) (node (lf 4228112407) (lf 69823216705583) (lf 1892455) (lf 3342703))) (node (node (node (lf 13221601413) (lf 11274977320) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 119310502125705) (lf 69826438324327)) (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 8265082710607389065360) (lf 69827243663455)) (node (lf 17593863929864) (lf 34088551858198) (lf 123710025195679) (lf 3195179)) (node (lf 18144022470681) (lf 105015911309471) (lf 1071984270166769830) (lf 12885426183))) (node (node (node (lf 40133852274697) (lf 123156845821996) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 1794255) (lf 9372022478413690945710)) (node (node (lf 7674638256168252833928) (lf 15033172047) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 51682885648406) (lf 141304358904001)) (node (lf 120407060603027) (lf 34638710399027) (lf 123710025212113) (lf 3211583)) (node (lf 87045020344130017658339344) (lf 292768064666468384) (lf 7047028777) (lf 15436144742))) (node (node (node (lf 9887797121270329483268) (lf 12214796342) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96218878664867) (lf 15906611405) (lf 132507057856689)) (node (node (lf 10182728842672787832836) (lf 123159664394326) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 91882494649641645491191824) (lf 123159866572952) (lf 3350935)) (node (lf 121506572230797) (lf 4362575901) (lf 9445746397715736690848) (lf 3342667)) (node (lf 123705863905425) (lf 46734412161093) (lf 8255299691) (lf 13892780056)))) (node (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 3020202019) (lf 8486466157489704943750) (lf 132507057873069)) (node (node (lf 647215) (lf 123158187999296) (lf 647215) (lf 647215)) (lf 130303739125901) (lf 101553310987325458780586000) (lf 8523833451)) (node (lf 6715326495144419672198) (lf 3959873587) (lf 53332690001951) (lf 3195163)) (node (lf 10805829787) (lf 96114251527134608856825886) (lf 61029808136231) (lf 10200743943))) (node (node (node (lf 188423) (lf 131952670539816) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 7969930299079227113608) (lf 110621361578709332567638062)) (node (node (lf 3288604689) (lf 13893173320) (lf 3288604689) (lf 3288604689)) (lf 4058562945784431853606) (lf 6107619411) (lf 69827176546398)) (node (lf 10805780617) (lf 12819292311) (lf 140202699612375) (lf 3178801)) (node (lf 53328528793625) (lf 140200551833775) (lf 8121032807) (lf 13422362631))) (node (node (node (lf 79791760605864921497911300) (lf 139649520484396) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468400752277372936) (lf 1925339) (lf 62129722499121)) (node (node (lf 5570207763) (lf 16107044943) (lf 5570207763) (lf 5570207763)) (lf 62125695688745) (lf 999917878962077846) (lf 141304291786944)) (node (lf 120409073868947) (lf 4501284810151336230938) (lf 123710025113761) (lf 3195205)) (node (lf 106113677910173) (lf 35738154827808) (lf 66527500509225) (lf 1106040))) (node (node (node (lf 112710479126669) (lf 109963645616186) (lf 112710479126669) (lf 112710479126669)) (lf 129204227498147) (lf 1695823) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849705) (lf 549490837693284378) (lf 3326217)) (node (lf 120957017759898) (lf 35738356244535) (lf 811043) (lf 3293521)) (node (lf 8264866511433774596240) (lf 4899512325) (lf 16040960235) (lf 126454038577176))))) (node (node (node (node (node (lf 1161947396767268868) (lf 94568469331996) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1335331) (lf 112163609419970) (lf 7584194667)) (node (node (lf 112711552966797) (lf 123157785346106) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 1712335) (lf 1007715)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 123709890977949) (lf 3244303)) (node (lf 2214846491) (lf 35738356211743) (lf 6644342821) (lf 3293535))) (node (node (node (lf 2483134469) (lf 100066832859176) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 468418346611163204) (lf 131957301805228)) (node (node (lf 1695889) (lf 13423370312) (lf 1695889) (lf 1695889)) (lf 129754184654988) (lf 132506252353741) (lf 8255283261)) (node (lf 18143619768341) (lf 11289668611578869858322) (lf 69825364418591) (lf 3244321)) (node (lf 12819095707) (lf 140200686117051) (lf 495452590436827174) (lf 11275395112))) (node (node (node (lf 1368199) (lf 105564659515436) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 745551) (lf 140203907735783)) (node (node (lf 11879456909) (lf 131954818023496) (lf 11879456909) (lf 11879456909)) (lf 11745452199) (lf 46734747664404) (lf 140203773386943)) (node (lf 10404224882845128286226) (lf 12282306713) (lf 1843297) (lf 3277107)) (node (lf 35736342732817) (lf 9371810785588483047582) (lf 66527500754985) (lf 688135))) (node (node (node (lf 110511187435657) (lf 12214460470) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915957384) (lf 7315497029) (lf 508966138500743216)) (node (node (lf 15944596496403) (lf 17047347326) (lf 15944596496403) (lf 15944596496403)) (lf 35737416605713) (lf 123709622509769) (lf 3195139)) (node (lf 33537319477269) (lf 104466155389082) (lf 123709890896033) (lf 3260743)) (node (lf 88521223381137) (lf 12953460897) (lf 131957033582760) (lf 94568200896536)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (lf 6644097059) (lf 56630687899719) (lf 925805)) (node (node (lf 253969) (lf 139650460008506) (lf 253969) (lf 253969)) (lf 33538393350181) (lf 1712209) (lf 811059)) (node (node (lf 118207768879251) (lf 139654083887216) (lf 118207768879251) (lf 118207768879251)) (lf 132503030800529) (lf 121510666272924) (lf 3178773)) (node (lf 2080595991) (lf 34638576148527) (lf 59380608024612) (lf 3244399))) (node (node (node (lf 4630814725) (lf 109962437656616) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 119310502125765) (lf 69826572574823)) (node (node (lf 1695903) (lf 14362894422) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 123709085524113) (lf 8188166204)) (node (lf 17593863946260) (lf 30239992635415) (lf 105785658223678075989245982) (lf 3178789)) (node (lf 14966841503) (lf 140200686117039) (lf 130857454854310) (lf 12214919222))) (node (node (node (lf 40133852209157) (lf 13892943916) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 1679555) (lf 140203773485231)) (node (node (lf 11879587985) (lf 1695828) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 47834326425623) (lf 1153061708313116862)) (node (lf 102815008792731) (lf 12953395353) (lf 53332622835744) (lf 3277117)) (node (lf 53328528744465) (lf 35738356260897) (lf 7584161833) (lf 15033171975))) (node (node (node (lf 7379454317793297612932) (lf 123157516910646) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10994736874783114616866) (lf 14832738501) (lf 141303419363505)) (node (node (lf 46731190542357) (lf 16107044948) (lf 46731190542357) (lf 46731190542357)) (lf 62125695639569) (lf 123159866687688) (lf 3285391)) (node (lf 270233571774595084) (lf 4094124061) (lf 8302034753247350751392) (lf 3244363)) (node (lf 123705863938193) (lf 1614019) (lf 7449976939) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 10469670940) (lf 1597587) (lf 1597587)) (lf 11409866915) (lf 127008023060679) (lf 893005)) (node (node (lf 385031) (lf 13893107776) (lf 385031) (lf 385031)) (lf 3984766962290204688396) (lf 62128917192777) (lf 1007723)) (node (lf 118208171532435) (lf 8855234388183685070992) (lf 69825498701915) (lf 3227927)) (node (lf 6375596055) (lf 69823216705567) (lf 61029942616135) (lf 3252619))) (node (node (node (lf 107761535877253) (lf 117659019165736) (lf 107761535877253) (lf 107761535877253)) (lf 56628540203047) (lf 128107668906181) (lf 69826438291503)) (node (node (lf 2214731785) (lf 1597560) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 5839167571) (lf 69827243663423)) (node (lf 10805780631) (lf 30239925518358) (lf 140202833862871) (lf 3260715)) (node (lf 35736342749213) (lf 140200551866551) (lf 130857387475110) (lf 12886007872))) (node (node (node (lf 40134926016521) (lf 126455380754476) (lf 40134926016521) (lf 40134926016521)) (lf 26940786647049) (lf 1925327) (lf 1974385)) (node (node (lf 1204243) (lf 15034081376) (lf 1204243) (lf 1204243)) (lf 26941189365801) (lf 47834259308566) (lf 141304358772929)) (node (lf 120409073885339) (lf 34638710399019) (lf 141302345490653) (lf 3244351)) (node (lf 87046200935750735069642768) (lf 35738289143856) (lf 66528037642313) (lf 16107044871))) (node (node (node (lf 86321394720901) (lf 139650191573046) (lf 86321394720901) (lf 86321394720901)) (lf 102816082665643) (lf 14832738445) (lf 141303419314353)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 1794139) (lf 3178761)) (node (lf 121506840682637) (lf 4094009373) (lf 9445746396616225063072) (lf 3178833)) (node (lf 123708011454617) (lf 5167980613) (lf 7449960491) (lf 10201235480)))) (node (node (node (node (lf 1409359877) (lf 131951865233436) (lf 1409359877) (lf 1409359877)) (lf 24741763391493) (lf 1646665) (lf 132507057627309)) (node (node (lf 9961593105864873607174) (lf 126456722931776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 96768634470540) (lf 101553901283135817486237712) (lf 8523833435)) (node (lf 7895918115861830975622) (lf 3691405347) (lf 69825498701855) (lf 3277083)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 495453140528414790) (lf 10201653272))) (node (node (node (lf 319495) (lf 11275272232) (lf 319495) (lf 319495)) (lf 100617059377319) (lf 8560226109437932765320) (lf 110621361574202983892762670)) (node (node (lf 5436088337) (lf 13422461000) (lf 5436088337) (lf 5436088337)) (lf 11879702699) (lf 5839151123) (lf 69827176546366)) (node (lf 14563942553) (lf 104465886920854) (lf 140202699612319) (lf 3211569)) (node (lf 53330676293663) (lf 140200551833759) (lf 7047274569) (lf 13422878792))) (node (node (node (lf 84122371432581) (lf 102266795671606) (lf 84122371432581) (lf 84122371432581)) (lf 468400752277356552) (lf 1053962173398220994) (lf 508967238281003088)) (node (node (lf 1812127763) (lf 16107823216) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 122060287959190) (lf 141304291655872)) (node (lf 981871590655615122) (lf 4501284809600976371738) (lf 141302345490593) (lf 3227973)) (node (lf 123705863954589) (lf 12953575601) (lf 132506789404873) (lf 17046683655))) (node (node (node (lf 112711552868493) (lf 12482895930) (lf 112711552868493) (lf 112711552868493)) (lf 129205167038635) (lf 663631) (lf 8892402629997261095088)) (node (node (lf 30238650343447) (lf 126458870415456) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 14967087323) (lf 3195149)) (node (lf 990879889489084556) (lf 35738356244527) (lf 7181492323) (lf 3342673)) (node (lf 8265006124671624773784) (lf 5704884293) (lf 15906726059) (lf 131951596797976))))) (node (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (lf 2617548835) (lf 109964384813188) (lf 7584194667)) (node (node (lf 918820095555379332) (lf 126456320278586) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053944579064422562) (lf 1695943) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 15436021862) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132504104607917) (lf 123709890863261) (lf 3260687)) (node (lf 2214846487) (lf 69823350956087) (lf 7315726405) (lf 3318163))) (node (node (node (lf 4630618117) (lf 102265856147496) (lf 4630618117) (lf 4630618117)) (lf 25841275035683) (lf 468414498119122952) (lf 1957999)) (node (node (lf 1302663) (lf 1597519) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 123709085556881) (lf 999532)) (node (lf 13745439023113) (lf 1499191) (lf 105784551419033653416149022) (lf 3277089)) (node (lf 14966579355) (lf 106115691372719) (lf 131407277777095) (lf 11543085063))) (node (node (node (lf 1630343) (lf 13087637548) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 876623) (lf 132507192058031)) (node (node (lf 14026940557) (lf 13422755912) (lf 14026940557) (lf 14026940557)) (lf 12819226795) (lf 46734747664404) (lf 140754603065566)) (node (lf 10404368998033204142098) (lf 1581225) (lf 53332689952801) (lf 3309875)) (node (lf 53328528777233) (lf 9371806279240076607646) (lf 57731273269289) (lf 1106004))) (node (node (node (lf 110512261177481) (lf 13893025846) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 14832771277) (lf 141303419363565)) (node (node (lf 46730922074131) (lf 14362001492) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446957) (lf 123709622509721) (lf 3227907)) (node (lf 144131132739452940) (lf 12550750362) (lf 141302345474209) (lf 3342663)) (node (lf 106113677893785) (lf 17248559281) (lf 128108541313192) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (lf 3422904355) (lf 12027664488512367419398) (lf 7584194605)) (node (node (lf 385041) (lf 13087801408) (lf 385041) (lf 385041)) (lf 59927477755949) (lf 53331750395977) (lf 679987)) (node (node (lf 118208171548823) (lf 17046683768) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607889) (lf 123160135041180) (lf 3227925)) (node (lf 4228112411) (lf 34638576148511) (lf 57181181870116) (lf 3285391))) (node (node (node (lf 9463472261) (lf 11274936360) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 128106595147973) (lf 62129856897071)) (node (node (lf 1695919) (lf 15033983072) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 132505178546321) (lf 884796)) (node (lf 13745371906056) (lf 34638307581975) (lf 123710025195735) (lf 3309861)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 1071984270166769830) (lf 12482723847))) (node (node (node (lf 40134925950981) (lf 11543412780) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663461) (lf 1794253) (lf 140203773452463)) (node (node (lf 14027071633) (lf 14362001487) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 52232641372183) (lf 140203706269886)) (node (lf 120407194837147) (lf 105565331456152) (lf 6510215200) (lf 3309885)) (node (lf 53330676293657) (lf 35738356162593) (lf 8121032777) (lf 15033491552))) (node (node (node (lf 1155085) (lf 126456051843126) (lf 1155085) (lf 1155085)) (lf 10994736881380318609451) (lf 15906480325) (lf 132507191877809)) (node (node (lf 46730922074117) (lf 983124) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446929) (lf 123159866687640) (lf 3293443)) (node (lf 88521223397517) (lf 35738221912093) (lf 9445746397716005191840) (lf 3260747)) (node (lf 123708011454621) (lf 1630403) (lf 7315742763) (lf 109961363914776)))) (node (node (node (node (lf 1597603) (lf 117658213859356) (lf 1597603) (lf 1597603)) (lf 24741763391523) (lf 7896134315035445444742) (lf 892973)) (node (node (lf 385055) (lf 12885590080) (lf 385055) (lf 385055)) (lf 97318390292621) (lf 53331750363153) (lf 1007707)) (node (lf 118209782145171) (lf 8855301943827497287824) (lf 53332690034719) (lf 3277079)) (node (lf 6375858207) (lf 69823216672815) (lf 61029808365639) (lf 3187075))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 128107668971721) (lf 110621361578709332567834702)) (node (node (lf 3288473609) (lf 17047249022) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 6107603027) (lf 69827243532351)) (node (lf 10268893321) (lf 34088551759894) (lf 123710025162911) (lf 3309867)) (node (lf 53328528793629) (lf 140200551866543) (lf 1908841) (lf 1597447))) (node (node (node (lf 40134926082057) (lf 131952938975276) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277372964) (lf 1794243) (lf 62129856946257)) (node (node (lf 1543675923) (lf 15435874383) (lf 1543675923) (lf 1543675923)) (lf 35737416622125) (lf 51682885550102) (lf 141303419248833)) (node (lf 102815008776339) (lf 34638710399003) (lf 123710025212065) (lf 3277119)) (node (lf 87046201075363972919820304) (lf 35738289143840) (lf 66528037642281) (lf 16107233392))) (node (node (node (lf 95117487743109) (lf 105565599039546) (lf 95117487743109) (lf 95117487743109)) (lf 129204361732267) (lf 15906480269) (lf 132506789224625)) (node (node (lf 17044108140563) (lf 131955757547606) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783085) (lf 6376087635) (lf 3211529)) (node (lf 87971467575436) (lf 11658630518499585654812) (lf 843875) (lf 3211601)) (node (lf 123708011454609) (lf 5704851525) (lf 7181459499) (lf 117657945423896)))) (node (node (node (node (lf 2483101701) (lf 10469965852) (lf 2483101701) (lf 2483101701)) (lf 3020234789) (lf 44535120453701) (lf 131957302051020)) (node (node (lf 1187975) (lf 131954281152576) (lf 1187975) (lf 1187975)) (lf 129754184655018) (lf 101553901350691461298487312) (lf 8523833403)) (node (lf 7896026205551489900678) (lf 3691405331) (lf 69825364451415) (lf 3326235)) (node (lf 12819112095) (lf 106115691405495) (lf 495453140528414758) (lf 10469212167))) (node (node (node (lf 581639) (lf 139649252048936) (lf 581639) (lf 581639)) (lf 127005338443943) (lf 8560262142083443769480) (lf 132507192090855)) (node (node (lf 5436219409) (lf 117661166649416) (lf 5436219409) (lf 5436219409)) (lf 11879702695) (lf 46734814781461) (lf 69827176415294)) (node (lf 14563877001) (lf 1581239) (lf 140202699579551) (lf 3309873)) (node (lf 18143888220177) (lf 7084410014100092207262) (lf 7047274537) (lf 1695751))) (node (node (node (lf 92918464454789) (lf 105565330604086) (lf 92918464454789) (lf 92918464454789)) (lf 11879653543) (lf 1679437) (lf 508967238281003056)) (node (node (lf 3025491222364862709779) (lf 983119) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416605737) (lf 118761685827734) (lf 141303352131776)) (node (lf 1286173) (lf 105015911211163) (lf 141302345474265) (lf 3293509)) (node (lf 106113677910169) (lf 12953575585) (lf 132506789404841) (lf 17046757502))) (node (node (node (lf 95118293049477) (lf 13893058618) (lf 95118293049477) (lf 95118293049477)) (lf 102816082649251) (lf 647239) (lf 9445818464107209818288)) (node (node (lf 47830836387863) (lf 131956428636256) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766697) (lf 14832853147) (lf 3326221)) (node (lf 120956816408716) (lf 35738356244511) (lf 6913024035) (lf 3211615)) (node (lf 8265006124671624773776) (lf 5704818693) (lf 16040943787) (lf 10201530392))))) (node (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (lf 2885984291) (lf 112163408068740) (lf 893035)) (node (node (lf 918828891648401540) (lf 131953878499386) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 1827023) (lf 1007667)) (node (node (lf 84023517438318590189256710) (lf 139653412798566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833297) (lf 123160135155916) (lf 3293455)) (node (lf 4228128799) (lf 69823350956079) (lf 7315431461) (lf 3342687))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 30239321546787) (lf 468418346611163144) (lf 62129856929895)) (node (node (lf 1433735) (lf 1695939) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 132505178579089) (lf 8188166204)) (node (lf 18143619768329) (lf 34638307680295) (lf 105785658228184424664121374) (lf 3293473)) (node (lf 12819095703) (lf 106115691372703) (lf 131407143297191) (lf 11543830572))) (node (node (node (lf 1122313) (lf 109962706092076) (lf 1122313) (lf 1122313)) (lf 8486322024707362447494) (lf 1486246157188972620) (lf 140203907735727)) (node (node (lf 10805715081) (lf 139651399532616) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 5704810516) (lf 140754603065534)) (node (lf 10404369013426501148690) (lf 1581209) (lf 6510329936) (lf 3195197)) (node (lf 53330676293661) (lf 1581121) (lf 8121098345) (lf 14362001415))) (node (node (node (lf 110512261243017) (lf 12214501430) (lf 110512261243017) (lf 110512261243017)) (lf 32438747488291) (lf 15906513101) (lf 132507192107217)) (node (node (lf 46731190509587) (lf 15033172052) (lf 46731190509587) (lf 46731190509587)) (lf 35737416572945) (lf 119311441666201) (lf 3252619)) (node (lf 270233571774644244) (lf 4362575931) (lf 141302345441441) (lf 3162443)) (node (lf 123705863938201) (lf 17248559265) (lf 131957033337000) (lf 102264782405656)))) (node (node (node (node (lf 1335431) (lf 10469629980) (lf 1335431) (lf 1335431)) (lf 3615787041520735256611) (lf 12027736546106405347334) (lf 7584194637)) (node (node (lf 647185) (lf 109964048269376) (lf 647185) (lf 647185)) (lf 59927477723173) (lf 62128917192781) (lf 67076786634802)) (node (lf 118209782161559) (lf 7084346957107568115856) (lf 1826911) (lf 3277077)) (node (lf 6375596059) (lf 69823216705591) (lf 59380607778852) (lf 3309935))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 128107668906183) (lf 69826572574767)) (node (node (lf 927837191354318982) (lf 15436636262) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 132506252353681) (lf 2089087)) (node (lf 17593863946248) (lf 34088551858214) (lf 140202833862875) (lf 3211559)) (node (lf 1318945) (lf 105015911309487) (lf 127558852591782) (lf 12483354682))) (node (node (node (lf 22541666230281) (lf 117659287601196) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 1925325) (lf 8855513644349823500462)) (node (node (lf 14027202705) (lf 14362992726) (lf 14027202705) (lf 14027202705)) (lf 8781505959783715651750) (lf 51682885648454) (lf 141304358904033)) (node (lf 102814874558611) (lf 1531963) (lf 123710025212121) (lf 3326269)) (node (lf 53330676293649) (lf 35738221944865) (lf 8121032745) (lf 15435874311))) (node (node (node (lf 9887797112474236461060) (lf 131953610063926) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736881380184383522) (lf 13758931085) (lf 141303419347177)) (node (node (lf 46731190509573) (lf 17046683732) (lf 46731190509573) (lf 46731190509573)) (lf 91882494582086001678942224) (lf 119311374549144) (lf 3326211)) (node (lf 121506840682651) (lf 4362575917) (lf 9445746397716005126304) (lf 3293515)) (node (lf 106113677861009) (lf 1613893) (lf 7449960547) (lf 10201194520)))) (node (node (node (node (lf 873787397950718084) (lf 123155772080156) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766563) (lf 8486430125394151096454) (lf 7315497005)) (node (node (lf 647199) (lf 117660629778496) (lf 647199) (lf 647199)) (lf 130304007577771) (lf 62128917192721) (lf 1007675)) (node (lf 118209782210711) (lf 8855301943827363070096) (lf 69825498701911) (lf 3326231)) (node (lf 3468267126628559306774) (lf 69823216672799) (lf 56631493189671) (lf 3219847))) (node (node (node (lf 73735) (lf 126455112319016) (lf 73735) (lf 73735)) (lf 96218610196643) (lf 8560262142083443769540) (lf 110620845065368920025317422)) (node (node (lf 5435957257) (lf 13422420040) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 5704933395) (lf 69826438225983)) (node (lf 14563877015) (lf 12819292327) (lf 140202833862815) (lf 3326251)) (node (lf 35736342749209) (lf 140200551866527) (lf 7584161895) (lf 1597575))) (node (node (node (lf 79791760533807327459983364) (lf 11543707692) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468396903785332744) (lf 1925315) (lf 62129856716849)) (node (node (lf 3422724115) (lf 15436734566) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 122060287959238) (lf 141304291786976)) (node (lf 120409073901723) (lf 4501284810151336230954) (lf 141302345490649) (lf 3350935)) (node (lf 88521357631641) (lf 35738289045536) (lf 62129453998121) (lf 983047))) (node (node (node (lf 95118293082253) (lf 13087752250) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431523) (lf 8707854109071898083468) (lf 9445818464107210014928)) (node (node (lf 30238247673875) (lf 14362280022) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849709) (lf 6376087579) (lf 3227913)) (node (lf 990879889489084556) (lf 1564735) (lf 876643) (lf 3244369)) (node (lf 7084274890716363292816) (lf 46734143692805) (lf 4501501009324950700074) (lf 123155503644696)))) (node (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 2751766533) (lf 57729259986953) (lf 131957302050988)) (node (node (lf 1302673) (lf 12885884992) (lf 1302673) (lf 1302673)) (lf 1062946280693907596) (lf 132505178579145) (lf 8255266875)) (node (lf 7896026205551422750854) (lf 3959840803) (lf 52232909938719) (lf 3178785)) (node (lf 14966595743) (lf 106115691405487) (lf 468430992672604198) (lf 10470088732))) (node (node (node (lf 1122439) (lf 100067101294636) (lf 1122439) (lf 1122439)) (lf 100617059360931) (lf 8560262142083443753096) (lf 140203907735787)) (node (node (lf 2951695242168969035784) (lf 123158724870216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12819243183) (lf 5704925252) (lf 69826371108926)) (node (lf 972865490711134344) (lf 1499305) (lf 8265145767599913156766) (lf 3326257)) (node (lf 35736342732825) (lf 9371810785588751548590) (lf 66528037642343) (lf 1105999))) (node (node (node (lf 110510650499205) (lf 13087719478) (lf 110510650499205) (lf 110510650499205)) (lf 11342766217) (lf 5436448837) (lf 508967238280806448)) (node (node (lf 10403111059) (lf 1695864) (lf 10403111059) (lf 10403111059)) (lf 26941055115281) (lf 999917878962077846) (lf 3162371)) (node (lf 33537319477275) (lf 12752216234) (lf 123709890961569) (lf 3211591)) (node (lf 123705863954585) (lf 17248559295) (lf 128108608430249) (lf 85772107743256))) (node (node (node (lf 112710479093893) (lf 12482936890) (lf 112710479093893) (lf 112710479093893)) (lf 129205167055019) (lf 778319) (lf 9445818464106941382832)) (node (node (lf 47832447000599) (lf 15033368672) (lf 47832447000599) (lf 47832447000599)) (lf 97318390276241) (lf 14967070875) (lf 3162383)) (node (lf 120957017759884) (lf 69823350956091) (lf 7315677253) (lf 3244383)) (node (lf 8265006124671624741008) (lf 11953868503918762827780) (lf 130857723322538) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2295020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfac201440587d6101229fc4870a7d10661f68418882b0fb420a46518912194220bc3ed082d01ae01f806a94930b1c52449b9890e26e24a8c04112a12b463698948959f18ac4d94acd89c2233a565ca270d512b2625980ff09a11c16382809a958f041c4e1c00313861c42562c691147a1aec197833113c6145c2f5822b020e18dc38b87570f212b0e31286cc92af149422389570ef91b8e371800295830fd42124abf845e095a55ec0b704b52aee13c829c957318942ce49738a1e1b32065c0cb12e52ade28786bc956b14cc25484e30ad119b629b856f0cda1b2a559c30705ee02ba49ec27706bd0f06031893c877f0f0405483be8ed3111c31b87690f2e1e22558c4e9095215aa557c35d05352ab62388473053d2aae02080430675293643e8a4c955319e42b0867a954f09ec1af4aa58d221a92551c46508e219f2550c0c900652a7e2fc86c6953b0c34257867c95372a4c4a44a9987461b2a54bc5230a3a256254aca67097d2a4e1d18943138d2a4636886430cf12a2e545809a951f151c20e84ce951b026c0e88a8b8dfe1e5438f43c58142027c1e244df8826137a3aac3990eaa026a382c78d0e091336266859e951318043524a8788e2141a542c4fd06c12a0e22484510a0d2a06441888b0a2e220249ec4ad127929fe03b817494fb186c33e4a7b86ee28f43ee89751115101e1f5840692930e8c1f4487790ee25244034a79808200fc3cf89910f3529de2ed86430cfd29d60d783e894e705742854a718c7e186433e4a6f8aaa07d449c89890c8e1b2a536c989015e0bd41f44a6b8826135a534c1a701c1299e34484bd0b19299608584da94c7189435d43a788d6119421b43a5874e0e940574a6186ee278a52fc8291292200252eca5d0bb2170441b4a5d9056170c4604a5b8f4617643dd4a5987720eec0574a578912120c33f4a558d52294e34284be94a312cc269450d88b2141a284c50d089a1422527c6910d5129363d780ae949703cc28784da949317f41414a4784ee0a6a522c2770425290e0a781789483190c2ed85aa947f12e428884ce947b1a4435e4a3b80ee078c0bf46df8f2a1b7c001475b8f261d6a51cc377065d28de07f812c946b03dc09646f78f261bda519c6430b511dc63b88446946312542134a2f89b610c42704a2d85ba0f62515c3f5098528a62bd857d1251289e34284c0944b03ec07b86e694470d9c4934a2187ea280250fc68d0981287628784e0943708a42cf4a198446096250bc0ff0661285618182f5015d248e491809a8e031c0404d4a138aea166a508c09b0ee61e5437f4a0f838e0f62506c4b30981282e07589f49413124c2a64a07844610242d7476b8ed6111a502c1bf07a9280e25984be940315d42c449ff87ea17242c749fd839a04aa4fdc58d0d12130a4fcc3f512d927de1fa84c693eb07044f9c055026127c6041817e93df1784340476d8436096a375c4470dd61db24f6c5750446167a4f5c083054527a602a812c93cf1a0c2c549e584f60a824f1c22f065d278601c803b0665277e2c586830d4d27762de822f04a9276e04d839b0eab1c143c6875493b3182c35349d7819602ba4eac10d09b5274e29b86ca8b4f169c13149d18c7a16a24e7c1af07a927361c283d285f30be405749cb8c86272620985a8938f0c3417d80ae8ecf12b405746e18dc21d9c22349c58aea162a4e1c7970dc5270617684970cc526fe1b084ff0d99080634886a683f707ec04f8200937b02d405983d6937717ac2f785889373069427f8540936f12cc26849b5884a02dc21149b38aea16724d8c6870d7926be03b89a8935b0e3c198499189d226424d5c6870d5126a64cf80af134f052c4d2c3b106c1267e139899e898b12d426249a38826138211bc237042526863b48446933f0ebc1af499d86de21422fac5f506b5266e1da83b7015d266629986c8932f0e3c450499581060a6a4c9c27706c926460f3813e92eb0e7c4ba498f8a2e1af24c6c199130b0d841b2819d1309262e17980ae93130eac1d680ae930f09dc14e4985858a02ba4c1c3850d751d8e3c687629303104c26e497f8d2225f630a86a692f71a5c35449798aea16e42c6497785360a7423a808492eb0e840574973857e067405749718906121421e496f87460d824b6c4b3098525ae20985ae8e331e5c38c42fd92d60bf4180889c92d7210c18488548e631e5c39848a99152005a4b4c7c5119602ba4b3c8770f5e005a399c78d0e6525961a38349104d258e1a4883a92c3139c47b495f861219fa4aec1a502b5256e1c786bc92b3026c223870112af1e5c3b4495581e603824a9c1c70a9125460d080df0231253e28b8548929b06fc1ec494b8a02068c1de49498a0a140c22d494786de223a4a2c09b00b21bfc3ca86f29287052c1b049418b3a1a2c199493f80ee0a8a384c7650de3026c3788708927b01dc06842498422092249dc30507d124e60f081f5015d24de1f784c2926b07341ea4933895e15ba498c575125f08742c546e78006026c37187970e011b9600186e70dc924b6079833092570fec494c003088e1b943c9876a924f1a5c3534925895e0c2c33f49238dfe1e5439c492186ba0a7a48fc1eb03b602ba48ec87910fe246e1fa84be88af115c00b49198d160cba48bc0ff09a52456119862d0b39244e081851907062446268868d0661243e2e385b91205) (ReplayFast.packedGroup 6 0x1e944ac4bd597a61b943b6c0490ed919b61f4866d138d2f4e10a822704a92f461978af506612f3e5a0812e979b10342cf4bcb80aa2cda5e4c537015e2f1e03b817e978b012410f825a978701f40194bc184b6081412c4bbf87f60fd45c445f586b609ac2f685770bea12f42c446a1838204aa34fc6f10dda1b942bc821716ba163434f86a107f61dc25dec08308ed2d065a08258977703940768bb996ba1b925dbc38d06612ed6072892881eb039407a812a97671e2431d4bb181ca130a508c65d0cc60ad45088498975f01dc4c44bad84ea0a725d5c38f17530cf443348a9919622a25d3c04f037a04c25d2c8db002a002c0098016974712a42b74ba189c6225a5cfc07713120fa25cec1cd07b12e6e1cb83950e012e6610b858a972f06440954b95809e0724098401d84aa007412c4b9384b604a41eb4b9180aa095a5c7c57d0b3d2e3601c8037025d2e2e28a85489713126c2a64b8788f612043304b8588be131a5c1c2e907ad2e0616c82b3056e09542c3865c96ff161c12a45f58bea1a3a5bec7710dde22ce18f88b296f711ec23f854a96f3118c2634b77891e151a5bac72f0efa08d434e838f142e1af45b9cb4d0a492dc616b837b07a52dbe3be852496db1a745b1839302552dae17381c907ad2da60db8b67832604aa5b2c4b50a2613e24e1c9c302110e4e34e819307252d8e0c381890d792d8654581d496bf120423f86b896bb0c7c5ac4b5b8d3a146c1c94b59842e15e45abca670d1d2d5631786ba96a7130c1fe86e296a30fbc0194b4f905e002c00a80130f192d3625a84c08c0718a4301865c87270e4c35e4b4b89c6135a5a4c3fb12b12d1e12a82230b552d1603b80689153002c4544b438c4a1b1a5a0c22301e60cea58ac89316292cfe2d988d695ff002c57f4b3d807200dc0964b3b870e0e243764b3989361b843b94b3787ea10a259ac1cd037e205a599c865002a002c00987b6966303ac2604b2f8d3a263a596c2c10c9d2cae1fa858c965318ac35d4b278dda1d1c2074b25845e16f45904b23845e2c862ba859e9603002c5804af780162bda58fc5130a36256258ec04f039604c258dc1310256013c5124b198092095a06ec4b701ee0372582c00b16092c5e25b84c0962b0054009800b0f692c4e5648880962305040bc4b0f891e2562586c5d115812c2e20484d8961317cc583c0030e6a09aa582c013002a1e12581c38f063226b457a832e96030054009896695ff00540098794915300544544afd8d7618942d94af584562bd257dc50f0a912be650b8ac906ee143c3644aed87162bb257bc0150026202a57ac22714492bce1fb84c695e30b843314aef844e085412b470988fa1c242084aed863208ac1974aeb838e059a574c5cf10692b9e0d080df023d2b9603b829a95c723443e586e695c30b6c302895895bf1bc43c34add8c9217fa56dc76f0dcd2b6630e82a295af0c1436a83e895ab2a9c0094a9b8ada15ac25486d89343018c25680d0931b0a6401948b587660d7a457c05d01a10bd617a8303115d22ce2bc868e9163182c41c48af92ea02bc0a58362915b056422a48ab919609dc13d800b1153004c3d348a78a2e28f2452c27304ee1de405748a38dca184c3b5488d912609ec005889304ee09ec00987b490bf1b4454d4845814a263200bc7d5002d20a63e6885e8fd71e6c3f5480b8fb221123dbc7ab10511ed63d9880a8f4f1f14454479f8f921ed23cbc7d10f2d1e563cf87948f271f743c9478d8f461e323c2c7a70f091e0e3dd878288b71f0422d476f8f7e1dba3abc0350ead0fb602283ec8493010c1244419890a106220ac4850829105e24284168ef31f043bc441188fa1042207c47d081d103623e840c88b71edc22d4015802a116a005c00b08b5004e009845a802f22c400b485f915a005a3f5c7eb002d211645980169053217c00b480b911a005a3dac8ab002d1e5e45780168f2b202c00b4793916a005a3c6c829002d1e1642280168f07228c00b4779914e005a3b7c8a5002d1d5e3da801688ab115400b43ed87da005a225c44b002d0fae1f580168ddf1d5c377474f8eae1d3a39fc7570e7d1cde3ab87368e531d5c394471d8eae1c7238bc7570e2d1bf63ab86fc8df31d5c37c44478f0a111a04dc7850135000e3c280028ebb1e143ae47278f0a1c9a3b0c7850ef11d663c287828dd31e3437447078f261c1a389c7930e251c363c9870c8e8f1e4c3b047458f2e2682371c7970dc51d0e3cb87588e831e5c3a346fb8f2e1bea37fc7950dfd111e3b7844686471d1419147078e820c8a381c7430645026e383809a8dff1bfc04d46ed8e06026a001c6ed00051ba637480028ddf1bbc0014a2580722892537c6d514dd1da62408768931b02ac4c649318b7a24c24a2c0371289297e4178a5e90ef21f443b49c58b7227124d6c319135908d601d8234820b00e40824639890218e224dc47b093518de24086368c77120431d4635890218d2295c47f0a55149623f85248a4f11fc2934059806e016202bc03700ad104601e8410881f00f4207440d807a103224cc47b0931127623d849c8a5311fc294410980720422083c039020d2b4e1d986cc80d300fc03444b1890612c208dc0410235047e020811e8233010408c411d80820472124c2c30491091e0218246848b010c122464f8912193a121c0430485150624385408807)) (q (ReplayFast.packedGroup 6 0x12fc19e8c050afe1a3c18c8805107e1eac432817f060a2e7a601c69706d61aa25dccbeb0c26181c30a86970982131c5dc8689096a0fd4601847d0902025c04c8be316be166c6214c03898212d45dc8b3d0ed630dc5ec8b6d180630ea0c1c18306b1312631d8660988f0ab43b44c4591c22f2656b83ab13122f244994c4397b22f5c46888d911c222dc46a8305095229da61fc5770b1130ee61f8c3b18830c6407d8bb6987f27a40c289f2987b1a3c18c8c3b867a21bc402883f10e621ac3d5886510c22b5c1d58bc9174530e6344859e8c071a5c2fa8beb0c161aa41b3836906d6227440488430c0e184c30184f3096a12fc1fa888f02fe05e40418141162a13e42878ba31132144c4508bbb8c7e1b12301c7b111221dac61b860317762ee25d5c0b917552ee602784c70262161c39fc0b904b5180e44887710e7e1dac42187b112b20bc45e2860301ca2ee2301c89d11222db44508c030c06226261bcc3701ca03b43728c35863e085c2bc8c34986f13042638c210d1a1a2425b85870dca30d61128267041d30a63b585790dc92ed63ce895896b305fc03b834d14b21b2436386471791180e3d988930c062d6424584a91796223a5acc56f14e20bdc5e446038c0615bc2b6848b095213bc447805513d2109c079840909c1180e29789f1162917d62fa87e710fe2d643018bb5110e1b44527888a976b182c5da4b55865a0962588c74517362d544ac4603976a0f1c30588870daa1b44441888b0d4621ec30a86070c2617dc0758a0b03822e9c5a68b390a9917de43d880706ea1d2c3758b1116c909a62bb86030c520b6413485f696b330a42fa88750fce21fc5ac8bfb10f6182c3038613110e293c3548a5511161a54367874511061dd40e68bbe98630b5c1c383d296b330a42fa88750fce21fc1b8836f0d46201c420860b0c0e184c4438c2b02fe01dc03e8069069a05fc03e8083080e05e403b887f01da0394300887510f61eb443e87af0646080c10b85791846309c533858d029224741fa8ab3149a0a943208c3111161b6c2548b590cf608242ed8255110a0b9c1e4859f0d7a1024619851d0872138c4404c338ed61d1c4ac8523081930c643e87af0d9e29644418c2f8d9a30b60e68afa86470c9443d87ad0dde000c3b88323180d30ae420887b0f5a2e5426084c718421a3434484b5096e161c3b887370dde080c613817f02f2052403b8a4d054a2f6413681b7041e04c4095825103220f5a614c5f510fe1f9c5dac87b0f5a2e6435286830d0a1a4c34a8589098200a41fd8bb4984f259c612c07d02fd308e43e817f02f201f4041896702a22c025bac6a50d0a1a4c34a84bf098200a422f80e516e9307e12783348beb17d43f98c1f181d30861fe821f13f5307e3f787990d2e2fa43fd86d50da21fdc3ff8b5b149e1a941aa8607183a0cf43f28319135a0e3c562c0d5158930763f784c7141a130423184b70ee21c5c08389ad18370cf43f24c198632304a60bc6050d49303e60087e8975704240974ba984ea17fa2facbe90bea23ac5d086d50da2239c4778beb0d2e303c2f58bab0d7a144c5d4808d009e072c2a68491017a0cf43b48259045e219a5d4c5eb11921f0c5d48613163d305618c89e2975323245d44c0f97561aea5d4c2b5055a00745818ba897431a5c5ff88948e53181c35345f58d2e1ca42fa86a895370e3c35d45f597d61a5c1b4836b17422a6c60785f498270e3c1ad45f581da039434b861318161b5436887cb11a2205c480817916ba0cf40a0800310d61cd418c8b03071e02342fa4c0b91b2302a607c69717d60dac5d08a9b01da03945f18c0e98231cf41784c0f86d20f1c34b861318161b445ae8c0506aa30363b8873f0dde00dc01d808901260bc412c43558d2e144c5b28355147930163ed86e50ed60cf425a8873097e0c646024c0b8fa60cf4437831916ba1b943b58c07896a12fc602c57f0d1d2a6e59e84c1098e1a3425a84b708c62a6c5f18b1d0ee21c7460183fd16b61bbc4ac81450722099c1ad4ba18c0e2faa5bac76b17321b9254dc3c7167a2a6c36a86d311b22dd44854a9b967a0f1c46888fd0e8a1dac3688a9b12011ca634b8c010e521aa25bac76b0e8a2a6e5b68b748e531ec4448889d0d2e0da41b5884310122fac3038613180a226436788a10e5203940768b5d02f21bbc0a08771096a12fc27c83f50a1e14744478ba115351ca626084c7096a12dc1fe87710e521bbc0278bc1017204c2602c6010f66224c3d88891113a150c36d86af18060394076817f02f201dc03e8083180a02bc1528c07009e072c2a680bd1782096c37785870ee2302625a84be980f300c07680e50d3e06e42a4854d03261454097874500aa1dd424d4c05829a052458a87b50c7e09e42ff4c03969a283458e89f70e8a1dd43be849b0a9a151c0dc852a96eb1ca4046804f026202e45e08259178a1b9419084b70d1e15d45ba47298e8a1df43b8872916da2f640ea8391025604c435e80490a4a12cc07c8b7c98031a5c5ffc3670d512ff63ed895897f70b9c5fcc1c907b12fde55288ee97eb0b4432e4bf3837203ec0974bf1845609625f7c12917812fb602a842697d71a5c3524be98d2e2f9e30586a497cb183c3524be388f611fc2a34be193c21ea25efc38f065d2f7623d84810cb52e662bc8b9897b70d9c34b89d897b32cf44ac4bd79092) (ReplayFast.packedGroup 6 0x1f9c2dc88851306088c66c888b0c8628cc4e484091102245c259887e99b31a441c286bb066a189407f8cd8930729042d5888b0c4a1a444c14cdb9112173c1a2882499b327244404cd78da226243634cd582f205d4239808699a722242e688788ecf29dc666876699a302d405b8662999f14cc36786c499471aa435686930c2e328a666c6430d8a06ac3634ccb816e02cc2a54c399872133a664c9e3045e1a2c2ce4cc78c8e1b1a662c4bf0d0a1aaa661c3010cf12b861c0838315c1330634986090d4d2b8637f87390d521ab4349869515c2256430b82ee997f1bac3c0852a997b0bb4570c60f15c11b9e11582270dcd06a60d4811899770ccc2cf80f30812137265cc0ff0816134c3468332996f07342a44cb5988a1c02659c68d09a532c63038217125132be07f840b14a132b6305865c995704b4654c0e501da1b8a5aacb55025d329e6228332994b117c4ac4ca3993e328634a86a8993f0f4c1ec8c61070232760e7895899370b9c0e783d8993314642888958992f182c3314c9599021622649c25917f60f641e982b3036e276a648c38707122562646c6051919323e16d8ae112b2323634986a6991718bc3148958991301f41518c87853617ec1424c8583821522082c0d50209320e2058426959f16dc5674c818d061a9263fc6870d4931f61f7858898f70dbc1e94c798cae2c3c34c86ba98ef0f5c35f898f037618bc314869b161e151a638c69918e131d625984ce98e70e1c16d83d698e31a6c4ac4c6f81e61362587c497161d31b607f8a170d1a1342160c6810cee0b043284c6b8d1a2f422ebc4930bae1982634c1cd07ad310e16e8c4298cf12cc48e4c65870a2ca2631c69710b531861c18c5f83760f5262ec333065e1ba40c88715020d0b2e16482cb0d8d316e25984b70b3e3166371875f08190c2e161830a98af053c1b0430b84220a0a17cc30b05f131561f7843898a71d1c3b54c51895210fa627c04901d204c2626c6870d7503f6140821281f303f407c86e69897087417089dc988b0c6c18e86e2988708744ee4a7d81fe0cd2253c307094e29f261ec6a50d261a543b84c3b8c162f9c1fa8c378d061622615c64b0d8d309e117825898471a4460ec3850d79303e28b86b89817131c5a683f112b1301e182893f1311301630a892e97df0fd42e88bc98b121a2425f4bbf85d225325bac497039615322f7c5ef0d1d2d66259851709821344091854896270e3c5974a6d86320e3c4f147af871a0e2c37643238b9e0c8a34fc3770d9517d648088c711f212a42718572872722fc20988f086ab07342a684bf08be126a191c3550fce17d419183930d5a1a7c43f86ad10f61eb443e87af0d521a1434886930d2a222c52a84c10c2600a407580e50ee2201c377817f02f2080c03b8c27029229b2562c303127d0e4e1c986950d261a141aa887506461f9c43f887b0f5a2c4c52a84c108c600a407287710dde2b1442082dd17de0f62562c3550f5a21fc3f383930d0a2c4c260832314aa00a443d86950d26118c3b880e50dde080c075880702f205fc37087730d22222c43a8bfb00ee309c0a4860b149a221c1528ac512b2220c0db8bbe96270c8c356469f8c2a21021c9c6a906470d543f3887f0bea0c8c1c986830d0a1a4435184c1111603ac07280ed100e05fc0bc869f125e210234fc807078e1eb443e87af050e01dc1ba8a6d0e9205243728203184d0e4e1c988410c07185435245f78c1215dc49743938fce21fc43d833d10b62f9c443830507d20ddc1c9880701d62e9c260868d18422f421c9c87f078e21f43d78be7110e0c141f48377050e21ec0ae83750e961a9430386130dd60e4c25a8883123a2f245d1860311150e4e1e3828702ba21f43d785f70d3e222a191c3550fce21fc43d87ad06461a1434986950d46130425f80e501da2e64495432386aa0e4c443887506de21041b888070fce21fc43e87af0d4a181c309860118560394076817f02f201dc1918c23184e05245268ab317592b161aa88070bea21f43d78b588c07143c51e44ef8a1e14cc589432384060c8c1a6439386aa21d43f3887f10f61eb4174860b16ea198a1aac5f506aa303c34b86a90fe21fbc3cc87f30f361a5c1b4836b0fc61f7c19e87e506322bb45f487fb060a0fa41bb833113c62fac30386030fee2f243ff86bd0d760e4c2878637174615b43c587910fda13bc3a386f1099210441fa89b48c071f8c19e87e506321fec18283e906ee0cc434b87c5180e180a3e2c18503261522301c7e3067a1f9418c87fb060a0fa41bb833115da1fbc3cc86030ffe2b1460e46038fe21fbc3cc879b131202c42f6c61312b1060e1be818307a90d562fa83550c062fa45f588eb0f8a232c34b833d10ce0c6457686a906d20dac4268813060a05fc0bc83e900ee05041bb8989065e278c1ad88ef044e17b413586bb17731cc43c48636975f0124096460397420d562fa860317d6182c1aa432186422eae25b868e86ab300c5f586970c2a181c3098bb901ca03b4605835516be11e43df880f17c6212462288d08d3f2ebc0bf435598062ee434b8beb0c2a03b430980e50c0e302c5ae86a9078e303425a8355097e15fc2c383f50d1e30f418c83510d7628f4287851d0a422e7c34f8089009e1b8c12d871117551a7e34f8ae317461ee25cfc2b5055a09521aac6150c26181c34b84b506aa))) (q (q (ReplayFast.packedGroup 6 0x245a6b7c00f04ee291c6b4c2f50535291e6b4893c948b08e4522498b801e291c17f898a9adb182c4844d0f907220f468788369ad720d417488fc9ad309dc007807712ea266c1b281a3135233d41e142bf857e0bd41e14d5b8c16163a6a1c90d11fe1b3c4844a3180a628c2286c44f0a1934fe0a98992962f03b4610472f81ca2c5a11ac6e30e5e08d2549c3a306bd07961cf836282e705cc1ee81731526216c0f6886b03ca1f9443287ab03b2271c66988630f520d144118c631a8620fc681886710e61aa43528d3f0c02184c303829d13d62d6c5ac827504e2356c5994d6784e20a6a6a1ca931a8535961b4897a957b02f455e44678cfe119c33c4a9382e607643d5886519a6340c43989c7152635926a7c1091ab12a4e139836302a605b46b4829e82e705cc5498d671ad605e40bf808300fa353a6b5cd6715260c140b987ab10ca25d403b817b1242054c6b4c61b0c322cca6b3c34510460d1c438817306452a4e0b987ab10ca3594439885f152535966a5883e9a9f054c6a78b329ac7143c6afc377147935361408364980f17341fa8ce8952721c41a28823068e0c8a4e9c6d10c7e1b2a0b9c7ab10ca05cc36a8d4d1526271c1ed8c070c7e274a603c87302e607b42828a9310ca1eac4e38305061a20fc5528a4f1abe0da4043885b1797052c0ba4a9382e607b436a886707d20d1c1a283770fca208c54988730d222a9430086bb0c4a2aa433e85b5091612a45e58860952705cc36a81ed07d235343d5886510be18fc4c4885b18c62a743008619107e0da435541738f5621940b988730da22a4c6b183a310b6318c6b286a90d4a0da43008c07107d3596551850709f61b126b1c6d107d2334c32386cb09f62a8c2834a938f5621941828a93107e350e42d8c63098b0da4354417390d613144338a4f154a18040ae83c70f56219443186150c26181c41f81731a861dc43a78375069e358a0b9c305035e334c0b9854d053e122c163867c9ac7216c18286af10d61a442628aa50c021eac432893b06ee0f144f5829d165e28f435d82c510d2143c31280af0cf219f40d38d6192d612c26afc6010c2a20fc1828d5d80fa0a8a6a1c4f316ca141c0a0847302e9303635e82b70d7113166a1887110d6219c3488653078e1eac43288630f520d141a383e707be0f944118aa50fca18045ac8615107e2b1415189eb053a05c428384f309f62a1442d8b5b0c26173c3038d5b040609c405781ad01e635644ac83910d762e7c10f84c501ca30326adc4f30ed61c4c22c8455050a034c152810912b235660e58d57809e04ba6a1c3df07ca293c5528d3f1a862a1428389eb0c2a20fa6aac09b0f1d354e1cf827f06bd354633e86790bc212c26a7cc5706be0a043db4d4d8a0614145994d4b8d22180a6a4c2730535351e0a983609a8b17ec1af4d438da221cc6a0c691151134fe42d8c6306d220fc182807d15120a8a69ec403006534ee0f38a429a731c1438a81089a6f184c3564d3580aa04ba545ca8b03a534ce4d889e285970b2c19d4cd984f6186431e85fe991f054c2804c7988f631e2508c03b142130ee2e48c3a81bb039406e4623808601142d6461f890a12242d643178c3e113c31143118622028418b4c778a2e31da5c3c2ed191d2c465af8b1095c30f245704a11970e2842603c489180d316e3448c5a986711fc6194b818b962e02336c6d50cd932d601b8cb4991712046454b0f88f62c3a64cc47f19311b9e01d86e681f300e407c4a9788fe2a5a56dc75715b52c7e23f8b1e991300246444bfd91c22ff25dac80f17692bae30d8cd881bb0c7406e4a2186e22baa2ddc5bb144133e667c89709a071b446814b658d362d92384c03d0e11211604f884499bb176c66e4b0590962c12580c87d16012bde46f8af68833011420c4417808a105a698c14102e20d6c132829e9a5f05fc0bc807d029e1e4a690c8e300163482696c211048932d60278049196934ae16283c29a5309cc1af4b2b8aea16ec5954d2784f60d92692c48b0a991a8607f86a09a470de460a4cb9845e32e23c3c6f10f0e149a690c8e3002a004c3c9496b89c210bc26d45df8bbe25aa20ac0450829347e24a81cf0a99347624a854a9a37053c0be43f387e60fe44944d198a2e263c34284ce9643102c2dd8b209a2f1a4435c4d1587661b1a689c36b101118ae0e0854c8237037c08d45b78c56182c2db865c9a230e1c31986ba9a1f1a445944d0d94921b32685c36f12fd342623684069a0f2254172884c9a0b13dc0a34d038756331a67fc60b19fd34065cd87010a361af267fc5750b6e162a67ec60b154933ee24484870d8933e62248483090a00bc21b411b8342046a67bc5ab085e16ca57fc52f0d9100be017840693af204457f41998332275a2d8c5df082616c267ac2c519e70b241094cf1890a121c2704cef80821382676c013002a0fb43cf853309c2135c27281189577186455d4ceb944e1a92262c217043e087430986070b0e130c26284b718191ca6349872899d3130c344858899cf1a2c2c54c298a2615222bbc5771851335e3688a770c8612b466b4ce582c61532671c64d07561b1a670c2ad0552167266fc2a3053618641424cd383d2334a66ec63d1391336e31e85aa99b30c044f549839112260c2e3888699a7076405749839112260c2e788249307336c43a8cd30b6a222419f834910b6) (ReplayFast.packedGroup 6 0x1bac17380bd016a1e0441785250bc2320c45c4b4b86e219ce3398a4f11c52a0e05c89588ef317b4469866f08a2114c2248cfb06de0d9c1b8884b1602275c1a087f1067e20bc2da825f11b61f0405680ab01460ce4522877906be24f4452807d05460b4454182231af60912541c485090e12242d9833b0bca2d2c08d4779866e0d7410982a100fa1de2522c7c10156028c1b0836506ee229403e8175054606bc16883d68673053c62b833901c119ce12f88db0906121c24486cf0cfa1b2c168837707a517b6337825f11b6150c68788e30ce6291454185ed19f7342435445ed84be19bc2a18d0f11c6236c3398a45150620bc3de847910ca318446586a914aa1ab434a869308c617b464f877107020b9c37845ed98c21ef423c83d507a6073c16b85ec95070f1c2288453090e1124244836f06ce0dc44258b0113ae2b4c54187c10156028c151829d00fa22940a780e102f204cc1a64a4591b6238c3398543078e16d412f84510156028c22984490bba178446b88b919f621946c3836f06ce0dc44258b0113ae0a8c541807d148a053c0bc834903fd361e63087290aea1ef423c86ad0d52347c309869512b2338464f4d8587ea295267dc487091234245698bff10f919ce3398cfa9a1f150c33783c704be236c24184890d5e1b6c687867c9aef08bc19a4d0f8b6a0b44685884b060220bc5278d0f039e0f5c1c288650682232c3f88b591b0a3562687c2d10d221ef468783d7070e1a943098607163e1522687c6910f7a11e41e581cd147a263c35d85130a8a2a943098607163e1dac6888b9f056a1d1c37b8411043e161c12c842300ad33561808acd9a16212a337c8930cde0d144174a458f8202ac05188a5053919be449825f11b6120c244866f11a61b5433e8305109633ec54c466f9aee219444985b511b611442298449159a2c0433788e30d22291466a87f11a1e03fc2da88931aee219446d845308a211245668b010cde238c3488cd50fe2343c6c2c0f319e2233a6bdc2590bb6015445c4d0f8f7a11e419983351ab20e541cb8d01196a311412b8027025933561a388928997132c2cf4a459aee2194111822f148a235a566c865159a238c3688cfa959b1214243838f135a2cbc0798acc9533352c4714a61850e1882142c3f50b1d097e46d8cd504be0a1430088db090a35044718a611466235a530c45108a6112435286870d2e3424580886514c20d7a52bc6cf19f5097e12f89778c021ab2337c6d11531097e46d882f1a1e097c52b88d70602180424184890cde35ec33f466f850a20bc46d8d0f06020a6c12f84510146114c224866f04c600b44bb834511260d9c5808365029e35be10987789a13114422984870892122434b869116022b4c471425f91b6343c417860104be0c0424484830cfe178445c85dd1ade235a12fc82f11b6343c142866f0602180412f8beb10f9097e22880ab01460a6c12f8977000e056c1b2425f8c021214241807d119634241b2814f0ef208e412f88d7087616ec45c4d8181aa0cca4b8c06712e10b8e17189589a1f114c224862099f30ddc3664a578bba187a142c4530892188468788db0c020a5c6c08a57050a1b446b44285852e295c14c82850c0233e446f88cb0aea180424284830b7216ec2c488b907de10ec03386011b0a1b3c6b44d858fe2232c30084510156028c2298449150e07fc352817f0d0a2cc44eb4cf9905e16f446588930aea121422884530906121c22484890b76162445c83ef19f210ec09e834d15a6238c36d82010ace15741b8817f13ad360646d8cd58c02335254cc48709122a626bec31d01ee0cca6bdc5e1117235be2dd88ca9a1f236c1428d6f1a1d35de19e88929adf12242438ad31a82238a69fc489090a16a2687c8d711b61804687882f0bba34fc6b4caa511c534fe2428a329a1f114c224862111b60a1413b88d70c0202b412582430c3e33563378aa519f6238a142c485015a114c244887d050a00441088cd511262cfc1a2882f01560d1c19e87f1023221941178bdf11c61b444178865045e121c24486cb19e20ddc53e88ce97bf0c645ef4cd590fa0d9c34b8a478c021a9a522c485091216ca2dbc241001e0024057814b19a9090613b8a4704820d7c007829b0542032c238817e848f343c41c424184ee291c1508a4704ee003c14d82f504ee084c111893d148e0a6c1688247148a18041bb82411ade2172120c8b5048222842db889a948b091c0078d3f002a186452382771ad222724c5c21305a2088c12a4247927a09dc109833704ee291c69f801506ca052c4c583c70c3235f4058821304460a6c12386011489343e2e78908948b0b4441c88eb11b20f1c1a689090242173c6bf42479a7e005430c8601148e09dc1b2814b131624f452282471aee208c109822306ee35ba123c37704ee084c67a8247116a343a522ca45148e09dc1b2814b131624f413b821319ea0cdc1234a45927a0ddc32982771af636045224d83866a049c12c4d5b8b96087c1fe8d5a9b03182c10982231adf31fc1974a45801e09dc1af899b0162182c17485cb1aee35bc522886310ce084c111834d024235fe6408259003a16245f783fb00ae1be461e4d7b9ade291452382771af635f614d8213057a0c526bdcd771ade028404f83c3127935e602a82589aef09dc12082129aeb20c42e788ec9ae70fd44304d718966)) (q (ReplayFast.packedGroup 6 0x2962449c0a3133521f6051898890cb028c537485f8146217a425c0a314f520be0518ab29023028c4e347f1814626ba3e0c0a312711cb605189848d63028c4d44489814625d2057c0a3015d121e051891e890b067414d8273078509d613a82ce88f3140c64744538b96162a228c251025d1126389810884bb0de41e940ab8dde1d92051c0ab11260d14051410f8c0a2c42056c0030e5a0882055ca7d021e182c3298453089218741e380a3090a02ac244836706de0dc443e884b1022237c2e388cb067e0d2443287f104ba02b408c87c119e20b4413088cf0b52235c0878487091229141ae86cd0cba2b2447186b118c902b60878653090a02b405584870912053c62b80e10786047436284d70dba15742b3817884bb028c1b2829d0542053c12e807d1add028e051882e873b102c26740a3959a212c051824b021e194c0568971062a224c23c839d08a2114c2248ac106e20d9c4eb8acf16012b36087897111b6224a4b8c0ad04962b34594825f12e20e744b788e3021e219424284890ef22cfa594c971073a0d9256cc07d02f92b36684810f0496194c05680a3159a224c18a89d908f20e74228845308920dc41b3836f13ae2c044258acf8f820d92566c10f0c1635a4243848907521b323dec36913b111e606988cb021e237c2ea87bd08f2182c5cc8d5b0d4a1bbc3418c3d07f61622560c10f0c16043c1ce845108a6112435382010d2e238c580836112de0ddc4498a9985d20f4a4e6c60f0d5922e61598254873b043c305839d08a2112422989d7139a29f41b888931ad2114c22884491602121c24483a30d990e76229845108922734580814f073a092c0878653015a028c53e88b906ee0d1c449831506de2a6245cc39d11720d1c229845108922734580814f021e092c32980ad0146224c18a82e918f62a6642587c106bd22e6229845108922734580835d021e0e74329861d068e043c1258653015a028c449831505d222e253ec10f14af182c35649cd873a043c1a3889305d20d9c1e98379068221921cec39d12e321f434b8be7021d24de3738332873b1fc41ce893706be092c0878485015a121c244833d10ca097c36685b311c61de446b493786be043c22884530892224c4b889d718ae24da4b8c371177d24de449810f0146092c32980ad062a1144055815b0f82212c46dc61111a70dbc35647c1821e194c3e080ab0146114c22488a500fa2b621cec10f0496194c05680a306ee0d741ce8893062a043c174865308a6112430e88b998f60a74425439d86ee1fc4087848509120e741d1886512a2238c3488b2911ae33c42d988cf044629f23bcc22f159d19be0b185488c07058c26045ed8dee015a241c579041d097e1088242821f043c244848304be236c2f686770cf6180c33788d30fe20b442438489060a224c36d8cf918d119be46987f1109619bc44986d1153119ce1b98a4e8cdf212c16881cd06de0f62301c4890906097c46d85ed0cee1b54367889311c62b3412f88db090612242f686770d9e238c3018a4e8c3f181c3a2460384be236c24184890bda19ec18086770daa043c3f888df069a232c244848304be236c33b86d5112619ec180882f0d9e238c34882d10f7a121423c84870c06233c69f88d71a2233c407984d709c622e402a89e9025e2d8c0e48a5d178232a43804603864a1b544498367060220bc36788e30d220b4424284890966180c45c866f090a120c2e18bc50aea1a3c339825504b2085c023861f0876035c49b467384521cbc30fc7bd0dd21c0a301c0550bb20964111861f11ae102c560410f8912120c12f88db0bda19dc33d82d108a202b405580a308a6112430186d50d9e224c471810f0ace1574339830f068221941e189cd16960d9c4eb8b0102fe0a541af46738912120c12f88db19aa19ea087c8e3112619cc4678a4f06de212c0878301105d19ce33988b911961c7e1fa8a028ce7224c2428483086e25c41f7882f021e233c50188ca821f121424384d9021e21946418cfa8c071224241825f11b617b433b867b0ce6219438f877911261b4447186910c06212a3bcc84b11a60b443de847906de328a38fc8db0bda097c24184890cf619dc339886511a6237c18286db0e3e0c144498301105e04841688485090e0f5c0e78a570ef2233c678813709ad295e2e789dd04aa235c111861e8ef3173c24284790912232c2d48a0311ae161c1178d7e8e3f121c2448cf88ce734242288453090e112424486a50c2a212c354830511261b6c1b38ad3160119be2d488d68bdb19bc46d85ed11a61de4432867319060dbc4258a570e3d320e243848906ee0e1447186cf0d95295e3488a568e3f19bc2f688d30ef221945a586a51906184c38f4c838bda234c33788db0ef2320c51e8a56990721941e384f5190620bc1a68cfb119e147452b4cfb890a121c24484e509b203cc19a8223045e2cfa641c5e11172246c465471f91a60a1c46d825f08f2120c244871f012a022c64183d705a219f436788e30d7a1aec0c985eb188e0cd4370822f0e720bba641cb6314ad1c7e46988db0b6a320c38f8a5794ae238a38fc3d708f21af435d85eb0dc21bac38f87810a4a33ec04682b514fa074a67dc3d70f7a11e43b48959137a07243f88349184e20ba641c8db11a616d412f87bd08f2120c24482d10cfa1b3c47186bd0d7617ac1568c4712b2) (ReplayFast.packedGroup 6 0x9040f78828820b0e1411789e31a6635dc664831b063a064c31981070e221c546ec86e282070d0408285910a8a22443d8885d104e227c44a8c5309d6225c20d8517136e3654081840f0ebe1d1c3c5898f072a0cb45938ccb16ee173c12c4b77817237324c7c517131e26c435f86990d360cbc3a2822b16ee18da629c34110ba04dc09e813b09ce223c44f85d9112a314c1c788751ad2378c3da82411bad378e2ec889503de375e6eb884298a7227c2ec88950f6222441fa86910d4a28f430386131b1212fc2898771042e087c25b86ee8a8b04142c883410a8a208c41883851bc61324629841b09d5378e2a2883309ce20ac1a0883b104604844168831070a17346c483f502ba28f434886a50c0e184c28989f71bc312fc3b58027096e31de38680f08a8b04142c883410a8a132428b84eb083631dc1c28389070e1ea44338d95164e073c2a44c778a8a13242758105068231da6efc32f066204043734c778836164462988670b22106c62988c90f86145c60e86870d0a31dc19784cf0d7e23ac11184090c4a176c2d64c539b2a11f46294545868204dc09e813b0a8a0e146da887110d2219c6b484e710c217646eb883f048207bc3db4dd7843a36222a2c137027a04ec2a28a4f1b46215c0f78367111235a4120880a9b470b7463d4545820a0d0452785910a8a13ac5408d990d220dbc3528a3d0c4a213c30586070c26144c67b82410ed20a941214d8b87fa16324dcc5cf07ae095412d81bb039e08ac37686f700ae006c6104545826e04f409d84e70a8a0d9c1b78a3d10fe21342878d69048207bc6c545458b9e26e40f78a3d0a1e1384204854506ce21e46b482410f0515161fa8423084a15141eb82531b1107be03e817f02ea00cc27e81ee937328f428784e108120dbc2e7884712c226e421184250a8a094c1eb4d198dc6311425b833101aa13024dcc5cf1b12211a4b0c3f5108d04161a08961099213ac20d810511aa226c474886d070a314a082c9610a2e0d04082885d104e227c44a822f0b8612cc69989b7065215d4359c68f0d661672082c34112c226e41a08121020a0e143d48da310cd041609081049373145c4118831070a3074343832f1b2a166435f41058a2e369c4c78d1913621a144f184d1020a219a4b0c341026e258444d88f311d221b42738385082e375c4604961868226e44b0888f09ce225a4b0c1211bbe139c4b088691066376e2e183851bb5377e430882b118a0e1452e8dda937304dc20d89b909d536d61c2837f10b526e620d841702ba04844dc88910f62138428786911b6937761fa89789373106c20b83411372208c41883851baf0fd455b84be9373106c20b83411bae0ddc1c2837f10b613844dc83609baf0d0409085c5156e375c6edc22f13c635dc664831d136200e424086330a36041c3888715188a376638282e70039375e48d88669bab0dbc6e9c6150d5937461d780ae951f12cc5478a029b5b052c6d64dcf8aea16f46024dcb9afe2072540cdbb1b962a026e6c0bd0a95372e1bf88809b931e2431c4dc7897603542694dc585fe02ba6e1ca1d12a536ee28b8dba9b8315d46704dbf9afe2052651c1d719452ade3428ab709c136f635d8d110c622c7a6ddcdaf149d36e641782a29a5b0b0c6964db784f617fa6dacc0d0a92151c5b18db381762a326d8c3d307aa0b9c5454daf947a32761e58548945b330464e8a2c9b5b075c0ba4dab81662a2a6d4c2110489369e01c803d09a9041623e84b30a2e1afc31985490376073c38284c10e2a0412031c03f00c531de1748c769b4b00340a78a7f015d368e5f183890a2e28344db8549020a073c3898b3a84230cec108835e848b0cec1af82c3048936866bf88009b3f071c6cec37107a9366e6bf881695031a4451e8bff1501366634886ba9a3b071468e4d979702276a6cac51718e92c9e23e8b269b2700e401e8a510f8d314e28b898f1a32280c2a386990d36103c22f8c529b2327dc6c480e701de363e10b86e49b1b01f43d34d8b87da13826c4c3f5152a27da1fbc3f7097d361e0dd85488e1703c45ae86df8dbe1c2a6bfc6911af70dc43544d6f981a1da435c4d69829e038269fc07902fd3356005801519a9343e2818505159934261af836104e633ee0a580ae99f314f43644cf18a721b320f7c46b0a0d07760f781dd015d330e2ee8cc299db215c30d861915ed335e29c86c499ab004c3f54cd387020b6c1e94ca383c602ba641ca85191d247e005891e87830c1c0f183c0819f19dc067867898cb002c3f5406380c602ba61ec52d1a412d2e32485b2967f237c0bf4b298b8e17344614b1182a62b0256ac3b30675066e0bc817d033603040ff4acf89c615c2566c00b002600543cf4ac18026002c00a88289567126c2a34a7d9276214a53dc013002a002c3cb4a6f8c86333a52cc4a9139529162718a6a942b011c21c49cb8c86176c33b49c785d20f624d7c0f3025d26a62ed8a329337176c4e54989802a1e0a4c2c041008a13724bac647015d25c620b84d69273064409745b78c8616aa0d4c1a909ad028e05185b68483028c12042bf81460afa0ccc0a30331247e0518cec91c7028c66b476781461d9a46fc0a319a50be605182f88cdb028c336400b8146002a009c0a30025235e0518ad4919f028c50a42f581460bd200ac0a300290e9605183a48197028c06548cb8146)))) (q (q (q (ReplayFast.packedGroup 6 0x9464e4c7387120e140e68c730a9215343978a090a2e125c59d8713021204bc095801b1289361e098801f193934ce16386509a3336f43fc4ab38de22c7c3bd8ab29997183c6454c9d898e153409880b7170a108424d80590df21dea171ccc105c530e6665812e97e31ac4183893e96930124098492392460bba085c10b0d7528b603e87ea8d371a6c28986bc890b1a6c2898c9d0d7900060008485121926e66308cc105c6327a242c001090a0d2441e4485800224041a0887311de228447087db090a0dc46cf8ca114aa31843948c9b07022d22242c0010fb6238448088a1068221cc4778a2d10b2173c600888b0242207c6998241118e2fc41bb89b905a224b43c9806100fa12140f7492d81a6053c61c892d01c12fc6120836106be315c0a5815304f609cc3c98d2100c601f467b49b98b9e0f5c4dc8c0b0376087c10b8d190dea1c0402b8bf09a572e642bc86a30d1d28b61b78da30d52295463086ad07021a542318a2c99eb33d45284c498f123122029c0530dcd33de200803299eb1d7c20740018692000263cc277127a0d9467a81a3078531c618e8c38942716e45094c6f8b9a362261cc68d0636130425f83fd19ed307e28d8d8682170f5c2a682ad0215302e0e783d713ab02f42a646bf890211fc35f410385e63522000c00111ce226441a834110d60e143e588d10206048447f8ae9147a275447885231afe205c6f388f1113220d46d1885111ce09046058c1f1052053c62b80e106ca069c6954c1f80fa018401983ef1405302e478871f117d27561c28a3d0a1e048446887cb020a23ec1fb88bf07ea275426b84db0d161024079858d183e1092082c3850b8613340824b238b8a102c61c4a6b897213e2525ca4b0d7925e64bc889a838b0d7c0e2836489232c3c31b87690f22124437849d58662292c51e494186ce21023bccc8b18e21aea379c4b3096e041a34cc061006507160d1815a821b043426c41b58ba234ca0b1c14f1a4e004a000c1030682000444887b110ba209c3d98895113e27540b18377071e0e5c1ca8875036a143c28985170d6e1ad444b81c51136293c35286730c0e302c309884312b2223c05884df021a0d7c13980ae838b08bc2e185a11282102463741b5868221740b18395072e225444f87b1112215242a381c501361bfc37886ed0f1e1dcc3b285cf1b2206d42068b230d221a9468b86070caa18da0dacd951406103c1fd87790935058e44a889f068221743d88891036a143c2898517112e1a6444d83f7111e1a4452786a50d7617ac6f8816313ed1a6611785c31aee246437941b58d7a26c42a485470d0a1a6434d832f038a06d425f822b19492756000889f112a0d04413885d0f622244081812113aa0e5c1ca85cf1b66143c28b86b7112e34cc44789b314d6226a4d9c22f136529962bb858c93ab227c44a834110ba1ec409085cf147a143c28b88971b16226c1fb8d33111d04ce626832e821702f404d8c790e7a0bba000cd7f020604846d7838500022074400879d1026229c51e8dbf1bb6143c40c83f71bd500061a080011bc600046d783850682048408588a711c9042e1c2810b114e23da085c3851502308c28985170f8e376c4798d991b46173c34886a50c4a213c699860b0c26181c12088bd11ea1da42ed82a5048616aa000cdaf070a040c0008691149e1a9451e836706de180428788251042042c12088b10f1a001403e89d4800336bc1c28103000228f42878a65149e0d9c1b7888910ae090426d81331015362e2ba85bd045e35dc379c0f309b210242cf4135843e362a000cdaf070a040c0008a3d1b46143c4268de510fe042c12087a709b604ce09a813303dd00066d781030242308c289847f0992376c1c285cf00021a44352860b0c261aec30387690dc2311c046822b0de6096468fc01d00ad000628d850f070a1324000833515fb03cc26d43f78826137c0798afc800311fc11582271bd2347c00087010662311434683f69bdb0ad41974afd866a0cc4111868715f936be6dd8341100a1eac0818869149e1a44352836706de36bc300885b107e143c08582410f6e182c03e886f13ab0a8c4ea882e9b4308bc59041039b4222640818d9a9b970b9c0e183d69b43040c6d08827101222541a0885d0f62224444f8691149e1a946e58397072a302c44784e7112e145c3378a0c9817184c30385d91816144c6f74c0b9a2e347433785eb1815372e34886a5149e1ec444888a7147a1aec44b85130a3617ac273888f1bda37c40e286030d1a12dc6e54df18bb215342468def9b221daa6f6c0ef15e5372e373832e9b43040c6d081031b9635fc090879d102636ec6df84e71bd720342ec8d329bd300e401d83349bcf220c1b38aed1b61378e4118de3106537961b38a4e9b6715246d985468217042c6b44de38a2e308a6ecc0ab081d375e3488be5191537360ce83c29a670fd46c489f7097e085c10f84b719ef1ba438780f08a8b297448285c51189000668f87c50e021bb468c87130002041a081c10311320d044358385106a04dc09e813b11fe151427388f1099a23ec3488da30d76214431281ef19ee088c5ef8883048235a44144c5387f6280a4c7c0bb1515133611785c31a6635dc48c84cc8a8b20d444c838511fe239c27588bf0bb228f41fa8d0b0a1e214427085450812220c2128bdf06ce09441e945459ad2) (ReplayFast.packedGroup 6 0x390e282800a80a701340294e3f954e351c66a4bff97fe23b2710c88506fe0d9c5b88e209c772a5c40a4e39807a00ec2cf4bff8d2238e45ff88889c7338ec71c8e3e9c83140c57b4e3f8ffa258c08586af1afe20740f38da310ae09046cd8dfb1c12381271ec6130b1138ee1a087fc9c730e143fe834110e138de0a5817a9c6b1f640a78c5706ca0b142438d9a9c6705fc03e87b689bf138c26f4c4d989a285a718c4e3082d38be528812f00aa013c5934e2d890e2f1a715c6531bf138a608a8d689c4f018c21c4e25830a2d8c34383308c5f18bc1158132831f063c0c589b10661388e25a84f89c431afc3e788850d3a1af4545c3d507a602e454542e385aa0b8a70fc5cd05092ace5f18ab285c70dbc17149b986de26e23bcc6bf0ef112462408490986700f4619498f88f6263a697c2411a5d0c8e1258322936716f44d94b27807a2c9a52cc6cf14b12a7636a8a9c8a8b092c2a2425f8586097a70ec57907ea162432c84289c372a9c4eb4e19806e00ec3d082e91c2f175412c4e158cba19842308498822f010408b80ae9c27070c1ec4dff988a0cc26fcccfd0d22042c6fc8d7f103628f42878a4f06de0d9c42a88871bfe323c6dd81af07ae0b445448e11853a27ac139827b08b6121a6fcccfd021635fc40d8df91a16215215fc2bf0539383e18d8a249c1b2da45a68bd89c17072417683d69c1309043ec85030a0a34e457b880b04f601f41b2829b03460afa702c2410fb2351c1af8c5704e609ec40584871c0a2bda167c273059d381e5998e0580fa31ca701cc8d0f4a2f5c5c38bf89c0337943f349f18a0a27c26ffc2411bfd36ee1208dba9bf30ddc1bf8385110e21bc1208d47154e315c4cf8017000a01f46fc4d359a6a1af26ffc5030a0a34e435280170c0201f44f2800a9bfb05fc03e878c9b5700dc6d54dfb82fe01f44054df9890e3462122c24502360d826fbc2e9195937be1fa85c919d2162407280ed0aed281e25980ff066a281c2694485836e12124c4c013001626226f5c40503b6001441789ea9bcf016c0684de383d61cb26f0c2b50ed1376e1ae8174951706245454dbd830a2a2a6ddc17902fe053c03e80169b6713dc3b44d9b829e34e40bc4d5189821a242ce4d4f80ee1cb269cc5030a0a058a69acc3107aa06246d84d19801631ce282817e822304440a480e096cb02340e94ae38c4a3662224c5b90b7a20ea1cec4b30739042e685810b0d5e0f1c224883510a22b8c34886bb0c4a1b6c6cd8b6507ae0b446398aa4999711b40194c738c02182c49f89eb1aa223f25b2c10b089220d435783c700021fdc571833f10d61a4435d8a3d11a206dc0e48db3169a2a9450686130bd6255a571c385067e21aa242c1c90e0111262248da3021621441e386af0002042c6cd84851bca220a242c3c704962a94242834c8e0f186456044858f9a18043058bf111f9114622883348893042c24283c70d5e0004085838510d60dfc441844907120e1c6bf88ff04961fdc3e6881715d22c5c10b86b101621cbc57144498216112447f4485933a293a224c3c70d5e000408587f70d220e241c3838511a211245ca8a0d0e5e1aa460f83cb025511261e386af0002042c3fb824b15d2299c0728691070a0dfc3e588d10d522a9425f83c90afe095412d868f009e08243838b3a82171a4424281cd171a11246f38ddb0215112624281cd171a0f1c357800106fe293c1b78371089234641c28377078e0d7c1b08a81069a218c41f880518e609ec0a9886f15d62cca540c33f100220845528c5704821804458878d000a2fc2224c6af089212141c48387070a0dfc0e68b8d16ca21ec54084c9042e332c65480e50e22353c3804b6587120e1c1c28377039a2e34348836102822a946658b6501ca2d7c6dd854d1bde118469a8d5902121c4410b8ca89a33209419f8db499970e241c383850d2236ec58e89fd0e5e2d7c60f448588921abc1e380010fde293c5528d7f090a161c30386131987378426344498d5e0f1c2244c1f807234e25a4c0ed169120b608a84da8893000436d882d183e0e1466181cd171a1a440e6838707120e143528b5f0891330e19f87e4983f342c1258c1f039a2e34348810b8d7a144c23f810a983f1e643f18691149e1a943008a3d0d76302c2428c1f0c4a332c3fd8cc30c263462416c0011b7a378c685882c96b301542ec825a905b07345c6838707120e145ac882d0d221a94224cdbb0e5e30a42a68df70c26181c05b876b089204ba5accd7f039a2e345ac8857070a21c41bf8889103a1f6446e81cd070e0e246f58df78d2230a46f88df592b237ce30386a49be3184c3524b598d2207341c38389149e1a941e48b5f16b21cbc614854d08c237bc69a804f0b9e096a69ac38707120e1459d86f10e261dec0848d35093537be3028b0e9bd702c43584de3870e0e243f787990ffa1f843488a4f0d4a0f2c1e4854d08c2182c2e78c6f0c0e096c05b8ab29b7b00046de8de31bcf0dbc49a4de3839a2e346ed882d0d221af4289810a9bb71a4435e86bb18d20b5c17381cd171a1a942f58b1f1b7f11842a64d259a4a19f26dec7ef0f321ff43f08691149e1a9424286bb1816307c66585eb0b9e31bc3098b9f1565042e60f810a9b6703b4072812306620cd4343831b0d760ad45714daf8262007c2634d95988a2f426c8c74f0ee1362e2e88d88804b)) (q (ReplayFast.packedGroup 6 0x181c5168a3d0d76143c3128ab10b0e0fd45cf87830fde12a45c982d105ce0f3c33e8a970aba1e7c21c84d9008e26ba516c10b0a0a140c1bb8aa708b636e22b2c10b0aca24b603e892d12fd1596557869116be2a94125872f021634e428282410242101c3ab83ed0b9e2c5c6f88a2d147a1aec3128ab10b0e0fd45cf87830fde12a45c982d10cfa15942ae8175168a10e2516caaf0b9e2c5c1f6872f02160ddc1c4838707920f2c7308bcf008e0154027878315b612a421d82170bb609541148796859309046fc82c9145a054c0a5814f12fe1e345758301053a24fc13d845b114928b6120810b15b2188c51e850f12821e341808179191e38424a0c00d1a36353c6cd462386ee0d82164c24102160b241bb83851a8e188c0a5814f12fe1edc5558d470c46053c0a58a2d06bd188e1b1817d02f20a5470842c98d22042c0908a3d0d76143c3128b65167a25041648c8f0c4630c668d808302c5188e56c82410f2e33643118ad9049630c41b2807704820fb413986b1048616ca618c17b03d6076c452882f053d0b2634886bb0c4a090408581530296053c4bf879719b20b24311c45b0c46392c2ed84048593054c1644b65947a143c64780ed01ca2abc34886bb0c4a2d7c1258241021604845b2817d15b205e40418077035e058c2038069171a0f5c1f682d10b9e37c455883f50f0612a421c85670cf92d96120814b029e25fc3ab8aaf0d22053c120814b12fe37c42e783ed01da039435d8a3d16be042c09082c9007e2ac41f783f50f062a9425484390c0e161c2718b9f0f3e2a5c02782e704b52ac660489bb0aee1dac6c7858c859309040a7814b12fe0fb455786910d76189451e850f105e112c22b8a2d06be0a7c03b80af0d620b2459981190b6613843cb84cd159928b61398e2d114925fe002807d1b7125063488a3d1a221fba496c1db02e91fbe3488b5f0216150c5ca8b690e0a1e045068b7287ef0dbc4a042bf820a0afc418837f86921fca15fc1051c661fcc1fb881303ce1f0c464837f0a861abc3488da31a6a21341b3887f0482366c3d3800500fa05fc0ba85030a0a052c1a086a51156180415f835e87ef04143f983f70d7f0d2441846318952178433d43f7820a1f0c464837f1b961a441b886a70e520f546188ca10c2606cc4ac410587ee0dfc3f78105125a38cc6bf897f155e37e41b783670c6216e41a48821106e20944008cd903ce090452f8d9b1bf918c64bf836706de1a446fc85430d7e28f435d850f0c4a18c45168b648c63189455786911be20d9c1b7863115622d961a488211056209440084e90952079c2b58db714bd2ac61fa8ddd1812330a4bfc5430d2237a435f8a3d0d7625fc1e943f786fe1fbc082892d0692208a082c92d1c6637e46bf8e010a862abc2e78db10d7e37a40828da306ce28b462384e90d221aec3128a3d0a1e37c47128e2107ee2d9440a888103ce33646878ab096cb150c35f8de9020a28f434886bb1be237cc5b24e218a86206471081e70482366c55887970a0614140058db78c3236da712c4e90a1e150c401885303ce0fdc558884f0a0614145b285e91609311e4068879108e23040f382411b3633643c1807d1c8a05fa516c6910d7637c451e83f51376302435d8e2b145a2d9635f8e2b0a3a148c3758c470ed21c945b283d6820b04145574db19bd21afc61883d51c4a36c2700cd7f100a1a446d18a4f03ce1aec41f83670c4a216c1208d9b0f6e01f40bf85030a0a1a9459986011b6d24b63f28e5d1afe38ac527836706de1f9c3f187e10ff60c04348892d0d4928b65b780950ed124b63ef82410f321804151892d145937ae2f0867e92ff0ab454547ef868238046bf87df0d2237e41bf8e330a861fbc1b787e3048225fc1d783b114f220bc24380af00ee05d4544892094f3003400287ea92ff1f7c3f18241069e38fc04185051c96346c6f5840114f2112a3f7cd7f0d221fbc3cc833f1a6a1f821bfce3312fe0dfc730cdb5070a0ddc6bf8a4f100a0dbc2818505107e2a9c599437f868238cc4bf837706fe1f9c6bf8a4f0fbe0dbc2828e3f0fc538ce35783c70002042c3f9497f9c66398c4bf836f06e20d041c28e6092ff38cc4bf8e629a770d04433497f8d220e141a08db512fe20fc6bd8d3a9cc70dfc1bb87f30fce37e4732836f06e2398c3f14e658fe637e41bf87e706ee25fc3f18d7f1cc71f7c71f82410106392c68d84010fd52dbe5af874516de35ba719c385149e0dbc1b88e330fca39866da8d3b107d38ce1b8836f1cc20dfc1bb8df9068237ae3f387e30fbe38fc0418e4b0c3637ac0bf4d3b900a079c69d82411c6539861a087f29cbf0cbc19882330462289272ec3c71cb7092c1a64a1b881a286a72ac33f107538d62c38b9e9c130c6450b4cb9902a201465c881897ff185c304877096832d040964aaf955e042c4764aaf955e37944444aaf97fe395468588ed10ae1abc6fc8d7f060220741208e051c6a38244058ad900fa2aba72cc121078e0d326edcddb15c92ffe5ff8121078e0d3472ace5511d9395e42b8e051039127637f87730939395634887d91bf235ec685881d10ae38141d883af105e02bc2438e5380ee2abc0ba4e51924a02ba659c0ff1965393e1b7883e94971a7452589ac996732cc50b44b989721342726c6131921392e251861b177939261d88dd09c8f0b9c7094e458a06) (ReplayFast.packedGroup 6 0x37e40858121104a03f4007807f0646076c0b6808481fb00b41b3882500d22abc3488df113061eb45af83f71bf2042c1e38121069a01fc19181af03d6076c0b68a4d014e0bdc151829b0c32186c16182c516020b240a8845480ff00b41b38983162e01a43488df10f5a2d7c1fb8df9021621dc0b8872f0d4a1864452857f0546161c1c382d1147a1aec5c98b9f0fdd01a6016836713061a445af83f71bf2042c1e3806900fe0c045758abb10ee03f400a41119ace121a07ec33f1b6a0682042c487105e359a03fc825001e04841a6807f02f2121c138823f042501fe58b8df10f5a21dc39786a504f22aec4528587131501a61b38691005a0fdc6fc810b0d5e0f1c034830115d60cfc6da885b077e28f435d850f0c4a01fc4b3800d01c203cc19883350d1a088c04281790a02121c13a8b00810b0c0443b891d0c3218c203fc30115b2357430c887680d300b41b38aaf07ee37e408583c700d2259c0068121104a1a446f887ad16be0d3408880e101e6045444089b70a3a148c03f81af090e04bc152804f1be901fe417832302ea21dc03b8619175a02ba034c00500fa2b640ba8877090e18643208ba8805b0214016836f100500b60428df9005a0dbc0a7814b02a6042c090807f00d22c1428284a302fe03f43c28005090e0ce41bb80cb075e0b3451e895104fd0ce600281af0216128c1b7869102420ce417c833f06be20fc4a882c7183a09fe2878aa50c0211dc33e83ef0ace280c13f4339955e1a441b78df10f4a2d7c1e381211042173c1af834d06160b2600c833b01e604ac09780e5008e2d4445240fd8216003c1648486810f1a3c2bf86a480d31a440a5807f06de053c0348785010e0ddc35d862506ba03f213fc4db109d021e00c80050bd20dbc348810b06be09fc24380af02fe02c4257872f0d4a021c19c882105f222ba19ccaaf0d221aec51e80b1003237c43d28b5f0b9e22944b0858700be2e7c0688e0d05a22e4a043c6910d4a1cbc1b78df10f4a2d7c0858e61167632443728c090af2161c1c3833f104101a6348806880ff0dbc0a7814b02a605b4043807900fe1e1405182c984fa33cc1af408786de2c14043800500e602bc320827f01fb35042ff40878d221e14034c28106be0ddc35d8625151217fa016c691010a0dbc6f88b5f1bf2042c2a186af078e01a4410808700120cfc1b08365107e0ddc1628c1d1b9a0a0c1e181750bd20604018802d01fa25846048a0312ad03f625485e101fa3142043c36f010a042c043817d02ea140c28281eb160a3534396800d0f09021e1b7808500d2042c1e3808681fb138c21d884f081232ca043c8210d5e0cfc1b08365058a37341e18179013e1414043406982160f1c090824b00d2001407e8de302e903f60028073069a0d844d38dd080d32abc1b785cf162e092c3488df10f4a2d7c085812101fa05f40ba85050ac607ac2af872f080e01a445289610e5a011421c40fd86de0f1c1a683610672269c1d783370f0a03f40078487015e05e403c8503160902166a08084834328f42878500810b0b246fc86af078e0684400830105460a74139827b010a07dc2ae800d02aa0564057807b13ad07de0028075010202bc0ab89d6810b2004180829d04e60a8c08583c703ee1594006808500f602bc5348360810b1abc042809f06c20cfc1e141f790020c0414e827b04e60a8c348800500ea02041b080af13ae0ddc29881a70d7614043128aa90c62177440684170e3e138440a41a1955e0b243488df10f3a203c6fc810b0d5e0f1c09085cf162e0e240d0855d001a034c0aa8159114a20bc1fa880d054612a4006882f155e0f1c285847300f607dc057827306be0ddc1d782cd147a201433d850f0bb615ac40c84e3099a2052285c4a90d221e7404289d70a16235c05880c10bd233641bb8819147a34442878e3b09c615aa0d0c389155e173c12583c70242001441682a1054609ec1ae82d1105e06840ab89d7049604841a6833b04460964023805500661004406482d800a01d4040834d133e02bc0d181571c3515763ca800f130e20bc63c81a1034608421c4caaf0b9e2c5c3488df10f3a203c085892d0946264c2b280d3071222941f783f508ee203435286070b0e15fc1c38a3d0d76143c3128b9f0fde2e4c16882e7155219f471d85db0aba20b440c880512aa35da1c3caaf0d2237c42e78b17114a0f241c3825b04aa12f4027868f1676082437248a5981215dc2c68cb10b110e26090892d13261594125807b11490e1e5ca838507120e1c1e5812b141a307a452c00d078e22924c9c24b078e04840028081054620bc4d2834c925b349c55785cf162e1a446f8879d101e38ac4eb84f306c20ddc51e86bb125a1594069857715620fd435286070b0e1dac5cf86e50fde1da41148b930b3e0b9c619492d955e1a4469389d706c20ddc35d84f30b9e2c5c1258df10f3a203c1e38121000a24b415182d1105e1cbc35283d703022ac430381c91c6a2ed2496c00500ea22961a68e4906c115964c98794859335041438df9078e04841648565114a05c415182a106020d74540834c914b042c496810b1a721a44282850304821e341f68301053a24fc13d845b067e0d844528e610356069c35d84e10c4a2b34318871f0f051596557872f021634e428282410d222a945af856502e2052c4bf84070eae0fb42e78b171be2))) (q (q (ReplayFast.packedGroup 6 0x2b541618487077d01ae41f8d4706be0d841e3808b109e01ac29982c715a501461bb802306be0d841b7837107960f240168121064a0e041c1895100de1e74401881704f609cc0d08815096603fc028800d01a6055405780b10e0a1e044db85271812129400f812e80a3008c1b8806f06ee0f240908361064a25441b78803102e0d7c13d82730342205407f84b3127a1e741c1838102820f2c0168795000a00640fb89b701ba129409780b1008e01440578033101a055c20089d6834314cc4cc86cd103a1b3c312864f1036137c40685d3195901be090837700460d84192895106be0dbc1e38d4718ae052c037816d062203fc266893d04f609cc0ff802306ee0d840378121005a0c941b78951062203fc266835f04e609ec49e84b318ae351c1c1838102820dc41e583c9078e08fc0f58487136e001401a845b01ba04ac09780ed094a013c05b81a115d6005c2e38c96899b0dbc1b089510622052c1af899d03d626dc2878d0d001e09f4057431186c205b40a58c571a8e0d7c1e3808b127a09ec139831103ff1f344148ac103fe06640638ccb127d0c462438005008a1e7c29989990ace1362045c99d109e14cc36682c71492003c243406f86ee008c1b0814b18ae351c1c1838106be0f2c037808b127a09cc26687cd105202bc03e8310899b0ddc011835f07960e041c1806f011609cc13d80ff096613241b0814b1a8e050401689b701ba364c09580ed094a02c405789f108b5129638286ed0e021e043728c450a4e082c148c6950d1d08fe1bb8274811703fc1b0814106be0dbc3d289b70a1e037409580ed1a1a080c13e80a30dca02c4376406f86c2052c62b8d4702420c940a0835f06de0f1c06e806f127a09ec13985010f9a20a405781ef00ba0d32037cb8d133a213c29986cd058e17f45248b05001e080c28280af0162129437687010ad61b9465484e30262012c423402386ee00b404581af037e0734011835f00de0ddc016808b035e06fc0e6802306be0d8414883cd039206dc1a78121099a142c4ed82a5056e0acc11f84c9023614c459a880515aa0cfc69688010ac62b4c363850f0d9e26dc40d8123024e17545a045638c86206c2afc5d51959157656989bf12b914c61af8d4718ae0efc49e827b09462aac3588077067e05fc3568a550a622ba45bf88348a63297c2e78b7e894721ac70387b6877f0d840a58c5706be214441f8aab15aa084405783bf09461e1211fc1af037e0734016850b03920d3c1e38121010a2cd4402881513321b3c40d8ca1191a273419f874510021dd42ea8c9300aa3852042c35f06c2351c62b814b00d624f413d823f15561ac403b808510520c460bf8a8703de032449f40859a8e315c1b0814b127a0d7c13d823f15561ac403b8247133202143678cad002e390c6dd424798e62b32042c9990d9e0cfc12385d514be021211fc50110d501ae0a58851047e213c41f86530a662aac36680af0bfa29245828009067e14142528079062215ac06884e300d5142e1af80350f4a1e743d487cb127a09ec3588d4718ae1d5c03b8d18899b008c04581cd039206dc1bb802d064a0e0465084cd09922b246c98786899b06bc0df81cd039206dc266850b0f3a09e2285c3610296351c1af827b0a021f2c13c450193e2247a266cca1005a08fc4e68e028047022c1e681c9037e008a251cad30d8e01cc2a9817e80470ddc1af8265194233041c4802288e7141469f40238ee21bf430a80228527141469f80ae85230ddc04581bf1ba6073413a406f9202216440f827b1a8e27c4690402385260a44011806e877f17f418541518a4e05443c043898c2e1ab2105c20b06650e1e6a186c68117374c04543398d9e1b1a171cca114aa1ab423182e28117022c15583d884f33284394827912b10b2634a8e22846f143c564408b81162e5c045834f005a08dc5ca82c913b608dc045834f07b20b9c5c6812b02622d2404d832d0652094c51287350e5209b42414237811608da164c039025508de1ec8b8d0262328405a823684ff32844d5820f125109d672b88fe8123024442b881d05fe315c1208d4706be202c49f827b00ba26342368af682a3328435486ad14aa1a4c23186ea81231f6442b8d091039022e1bb81510122022c0c880ed01ca0f64097827904ea328452a86a913561ab434984470ed60d7c39e86e504ca09fc32982e9116109fe177858704a2120a13ac27504f30fec52a42759942295c12582ef0e761ca43a2423f90b2214442a884f0d9e26620a8c151069e00b41e3812107b22e344ed83251cb6328411bc923139a2e1a0d0c80110421e8c358834c82a300b41ec80b5025e32843948a550d5a118c04480ed01ca0d3c3a287710ea21cdc377839b04da0cb418d8a550d521ab43418587041d053640f8817103620645378814829321644288855109e29246674111867e209207ec30101fa24fc19f880481fb0a7419f836104e620143d58cfa810b20044108d47154e05fc0418b4e80d31a445af402d949e0dc4016806900ff0d9c4034069805a0fdc6fc810b06ce01a403f8301010a003c55d887701fa05b408840fd95d60c0455d8015029a03f208ac06501a103f6007817f00ee02bc1388236810b00b41fb8df900fe2bac180806906ce02146a082a2810b01f403b8967001a05440a480af160218645d6407f80d20d9c01683f7155e) (ReplayFast.packedGroup 6 0x197e32f84e08f0f06fc320476f89c6136a32fce3109b5190600383d48c6323dc24ec4b3166110ee032843a87e3109421383f10939185e00385008bff1b3c55a45a38d9e12a42998ace822b001c1ea81b707a622dc3dc88c305b604520fbc8cb03ed15ae0a78d391281159e18e8565863624a2171c00707aa0f4c0db81c905c6248a2b1cca916a505de168817705ba19f457b861910ad157e2f089248abb13246c980ff19662b2419a847d0a4e0aa456f450187aa0f4c0db85008ab7001c49a453185ca0f4a285c4871266140c04c863f123d14064e68ca1170d133617183d2894b125c2a644a38bfa0b1c32744738a1e26da222c5cb0887087412a44418f9607345c6441f860e107630d89ea880b11fc08d439b830e2e5a165c191032a26da149c5a30b3a107c206420b99523114105868e8477003c4b3417785a20b7433e861b10ad026624385051265001e0038099005a300444540999802026208dc47d022331d4466409982ee0c940038377005a0f1c3d6887b0132220c0e689830a9a32dc28781950d921b3436e86250c8622142ba859d04460acc19d89db01e602dc097409982ee0ddc5558099000e044411d82b70556046c1b8898307ee201c0b38cad110d059e36781f70d8e2bfc03b83070c7e0a8c30d8b0082372aac0b3811b110d059e09086cf03ee266436486c715fe027c25788810a1e190c31f894d18ea221443b8b0107b2201c2058079035e21e4191808f104904460bb800706ee061c0c88195136e22044cc85330d9e1b34443862502ce221c4e381108477001c43d87ad02ee0ddc0168aab064a026409089db073602c40e487530e2607dc44382ed13060a4c44082cb04761b34200c625195908ee287855b0aa614dc4db8323015e03cc412823b06750b2e364850f0a6e26dc05780f305950a4e26485330d9a189433080b7025e1cbc08441f78d9e1b24363853712e905de6008177000e0ddc1e387ad10f6216c4418381070607342a68cb70a1e07dc1b88983077e0a4c36e86c8877f122c09084ed110212cc07f8a03122e04bc1f7841d0812011c21c88788527201c1fb850f07061eb41bb802d09921b2436686650cd61894321863f110a0a8c041857516021674279832d046214ac4fe8ca90ef907de0e6854d173a32843548a55017a1a4c6524177980207dc003837710b62204564850f05262b0c0bb42939592143c36786c883ef0ddc4cc85330d9e1b34312817706ce1a5c1bc89d910dd05de00387ad110e21ec42d8381070604540b3c3c90237260c6564115939a32846468b8717f2256207ec7d9015e048408d8b31103a121c282807902ed0266003809798022222047c2f90229017e2398af6800f001c1bb805f010b23440e68b7a80bf00b4470847d08fe31d446684450886110404c8097011e120423d853313321b3436788d900be2f5c0428361101e05040df837101d6059a042c7bf1a8e315c1b0835f02960b1c2fe80af090e24f403b8d190edd017e17286110cbd014627f895c804709f41408015090e0a4a003c05100460dbc1b883cb06ee00b41b0835f000e1f7442c881f127a09ec1398d4718ae052c3c98d21015e01f413a890b1412017c463400786ee008c1af836100a2150c1b7837107960f1c0428803127a09ec1398007100a15242878ad30d921b7432186650cd605643ca80df01fa36a20acc1f70545001e1c1838106ee008c1af837106de0214401827300a2150c284879d06c20f2c1e383bf000e00340aa815911ae02bc22e807b01621bc43bd85490a9a143c24586cd0d921b743298665093611dc20d8404877f0ddc1af837106de200c139827b127a0d842a183cb078e1e540fb85490a1e1b3436486dd0cca19ac15142c386be09ec49e83610296315c6a3880b10e22bdc3ec807d0d6209d44848c3b118a017e02f8cf684eb186c4bf408580460ddc04280510a860f2c1e38549047f143c1af827304f60d840a58d470d9a1b2436e86650cd624fc4f5845b015d02161bb802306c2052c6a3835f00a20dbc1e5834f005a1e94042883f155607fc05780b10342080c1408211002a03cc22e8857067e20842e7812b01ca03b46548775025e22942a4854d00aa06546cb849a83430d7c52481a083ff0d7c16381a1985a2b4a042c37700460d840a5814106be01441b783cb07020e0c04281a1149225cc2a441a18f4a003c10180af01621c04045cca901ba36bc371408586be0b1c617405180460dbc1b88377005a0d7c02887dd1202216440f827b04e6351c690848713e101461bb802306be0d841b7837107960f241a7802d02420144042879d1006201440b827b04e62aac13a808b102a046c56a833f1a5a20045a481a115a61b1c4df855d0a1e069436789d701a626dc057881b08ba064405885d513b62e0445241a18c4a158a045c53313322b4c367862510360cfc2af8800810b0d7c1b0836f1a8e315c0a5808510a21f3447f886b127a09ec13980af10522b0403b833f106a2ba45e7804700aa00cc20088be810b315c6a3835f06c20dbc1b8802d078e0484035893d04f609cc0378aab04ea1ac424380770a16021426484b302362b5419f82231a5a05fc2c88a5f1406283439785cf16922f3c12a83f5024a085c6ec84d2810b2aac2438d47048e0214299862515a501be3d58487094501ae1af8361107e2aac03584c90236)) (q (ReplayFast.packedGroup 6 0x1401a87bf008601143d5817d06ca05040a980dd05c62d2c2d7845b04c22652171c0070f2e08e43cf84b301fe285c6578335063608cc2b186f5090a04ac09780ed137a016211cc5330cbd05f613d835d042605f4041845b0a5e323a109c5050a06116a0a4c0af090e0bfc729406f8046017c2b58241050e092c2a18091000e04841b0835f1a8e05040a5895104e609ec0378149000a00d422d850501062bac0bf8017035e0c4430585c701ba03fc50b812b0636339c07680ac8293001c057848705fe01dc49f817f0c02141448f811d8d4a1a1c50b40a394220ff424c832f188a1dd2011c33f00be150c003802d0242393c0118011029e315c0708365076e03cc08e833109921a1c1b786a50c160522011c05f0492393c20b82e3090e001c09085010146027c08c850d04720b0c07f83350446084c1ae80230a060cea11cc4790cbe008c11c82128a1b0d7c6a380228a03092411b82e3090e0dbc26683b711260464039805d02fe00cc28283ef0806280c0fb884e899b34341af441780be143c2998ac90585101629984e10d9a169432f43d1866a0cc46ff82a90d0e1cec352865905dd0e1e2a684c719d604c400f865919390a0e2868282867705f406081788673250c05742e3876a0d7c16386cc85870dbc4274249801a0014007823786de1e120fbc4db0856138208ac24118ae0d7c1b0844b04e6052c6e28d5c8123017c1e3812106e20dbc1b3881d10ae22240fb8115069a23dc259881d10ae09043ec812101220edc449811d00ee0bfc572835d01c205d440580c700660fbc25f4115878e017c1b8836f103a215c1b3888903ee048408a834c83ef0c941d982c2822b017c1b8881d06ce22241b788570fb2001c090809107660ed4449887100ee0bfc57282a304f60d740ba817d090e031c54384710a72187408a85e104c6266c124411589e2045426d86430bba03cc2d582230669054602e803280bf00b402f88e10fb6054430b890a82a3017c01688e10fb6001c11b883d0c8205440db81c9024609e41e982a9067e0cd44394151805a017c11b883d02a223843ed88af120e1e1c40f855b120207dc42c8aeb141a23e46c288c7148a337461e4237805a017c47087db000e1fba0fbc02d00be23843ed80070c8206dc2664151805a017c486411589e225c202fc05f022a156c259802d0c8206dc2028151136e05de09184c082a332840a8405f822a1f1c466805f0c2e23d202fc11500be23343e388af11e6156c47887c902ee1b3c0fb86431b0a12bc19c88bd13960ecc3008927110105de08a81770ab6001c47888d10f9621ac07f8641036e072413c833505520f4a0bbc05f022a156c003802d0c8206dc0e484051b260f4c65081770aba1eac13c8617115e0a9416b886f10da208c3678643199a17747284177800e017c1e982d1022a1f2430b88af04f223d44798d85054a1b3c3b388bc81fb103c528405f85c6017c08a8007121223dc2598b3101fa0cfc54c883a81fb207408a88f70fb2001c43885311c12215c4448e0511260f4c0f5807701330b446ed405f85c61b3c08a87d9046e21c40fb84af00be190c362852f013216d42ed8e55082a23140bb85b300aa286204cc23710e21b3c02f86430d8e0ecc44486970fb207dc2578a470ced017e3ec823710e207dc05086cf01fa03ac40e805f1776026202fc0fd022a1f6411b887103ee12bc47b86cf000e143c297805f0d8639540bb83d1045b048c4db405f8fb207dc075881d03d6150c329802d070e18fc02f40fd822a1f6411b887103ee028447b86cf01fa2eec04c849d103903f64828575022a1f6411b887103ee027c05088f7096614bc11686250c7e1b0c57b80fd06760cfc111883b0b7a1672116c11511ee241428789f9118a14bc3ec823710e207dc25780b111ba1b3c2af883b02ee26dc00383d1024e16f44b683fd1782096411680f8846f045447b8007093a382440e8889046e1f643678bbb0d8a1b2432380991125045e0578893198d045608b81150ab620b208ac1170a66105c280890f148a2ca446589d90c161a0c2c483f50229243e48188d50f9e185a280c0070aea16e432081b71c720f4c65085010c1627345ee8b868a0316e42ba8e3911b222ba20bc501022f132408b84170ab623443e588af11f6361445f8393135122be00385750b7219040db81c907a6338413c4417822e0b8e003893511fd045e171853314de197c36789990766333c32385331776045c3c38641035e24cc4bd887681331f6424380991c8224ca171c55b082e0b8c416c8d10f96185c47e42e38a66105c1718a45105a2ca445788cb9b0a230a416c7d711ba35b448488c5194227346f742e3882e001c416890f05c62a6443788d9120633244f18d7707a62fec58b82ad1c1d0b8e48782e3115f2764305868717ba2f8430b42e3800e0f4c3e988d912063704171482d882e140600387d711ba1404484450b87fa162220bc55b000e142c20b883511a21f2c3f7c641036e072413c82d707a5142e329855b0992092c20b850b0bba190c51985ab08120e4c11187ee882f001c5378787082d1fbe00388ff10d617341fa8641066a049c212450b8ab61fbc00388ff11a21f2c2ba85b907a6338417144178d9e333c4cc8417139e168a20bc6470a661b3c264841709c201040d380af0a16361440647ef8ab623ea241c2170905) (q (ReplayFast.packedGroup 6 0xf4407980ff102a138426d840909e228bc4d1896b1032098c2dc89ec810b2014407805f000e20045b585cf162e01bc18e831b00e606dc1e786e71b0501ce5b583d705ae2894228406b8a86024402f8371100a0dbc407879d000e00b4125806b00e6039407681231bfe0cd419884850466028c30585c70109028e40c881b029a1774503407380be0dc4402806b000e01cc07c805f079e07240db83710a8602443ce800701e603fc40a853301ba182c0514073900a01cc07cca1f066101ce40d80f9100901ae02f837106de092c048880f0f3a0d3c00383d700d60394076815105da0b6c30585c7010a285c1988e5f102a03cc0928a25103214cc70e807282a30f5c3ce881b01f20cd40978dff055226f439d82ee81f303cc07f881514de08e2035c09100be0dc400383d70496150c407879d06de00b4098812b137a03cc07d80f701fe2054299806b05b61c143c0871b0a52050c1648cbd01f2012c3b7880c81f3203c1258c07128903762df85d3103201ce26f880c80d7203c3ce814d12460ab41548919065e0a4c346875f0986007c622402380be008c0398325000e0d9c3d6887b13060cfc41280dd16d6220c0e68c6917062d2439782d701f2052409787c5022a1bfc2598a030ee601aa0a4c2d70e5e001c0e68b83196e094c02a8a6706aa12fc3bb87750ee60fec37286ff1732145430f41158f8a307a07cc05f06ce001c63482d70e5e32dc5b5887b13fa28345b48c1e81bb017c1b38023012201cc4c1833f104a057409080f9035e0f3c19188770bd2045430588870d9e03745dd88810a1e08b450641158e5e21ec3d68ceb0d4a03b409486850d2a2f0449584be81f3024402f802306ce260c43d87ad00e6001c09083d705a20cfc4128b8316d60b5c44386cf01ba22042598a0d01ca03e45cc85791a561804104891d0952296433e8ab9110903e65a486e301f21d7c380812f136e294428f825100aa143c2078c530d8a28a455c40dd8d9e05742998ccf13322eec32383bb10ee29340f5832280e7017c01183f700be001c1b3885b0f5a21ec4c18073104a2dac58b8d9500de31ac3ba8687063a0c6c6f888a507ea21e408a8b8301ba0d54441411580de0c740038b6b18d606dc3738177066903765b5887b17060f5c44382d105ae1b3c2548a2514ee35dc442407380be0d9c42d89830f5a0a1c0038121049601cc44181cd196e0f5c605854d0a1e0b441c383bf01da0f4407984db09c213c42048413085e10c444289ed04c501ce02f836710b601cc0488983000e0f1c06e81b703920f3c42d84ef0a86092c3d68287022a221c30580a301ca03b409180850661028e3318c0719d22e1405140dd8122017c1b3885b000e0f5c03984ef0496260c43d8287078e04544438e0b05b6182c06e8c0719d204ac098801f01f6251208ac15d0d9e2bac5dd86c5160221dc323894a80e7017c1b384ef13061b2436686cf0c4a221c03983cf195901ce02f8367000e0f5c168811500e6003411d411580fa3224163829a80e7017c1b38287000e0f5c168807301ba059c44340dd81da0394125805f06ce260c43d87ad000e382c16d860b010a285c19783311cbe22041118125144a22142ef8e1d10f1021618d80ad19cd01ce095813101e603fc02388810a66101411c84e10b4e1b32037c00716d62f4202ec52f08f1008e011805d078e02441d98aab1a8e01bc19f80850a1e1ac45538cb700e502161d98ad30d921b743328bf080e70f1c5748ac1083e1b746b588fd08021b1a037c05f133a0cfc0e6805f134e22d41d98091000e0dbc0ff87a51092068441080af0b9e080c1088281170602c407980150256117458b80e5195222942a6877507ea126a02ece5900ba008c03783b7076a01cc43587ab10c602bc05882ff127e2b9430085fb06ba0cec543847109e6187432986a50d0a1a4c25f83fb07ea1b843b9835480e70edc1da824b04820a1c0038441010a01cc0e68cb707ae302c2a6850f05a20e1c07683d101e603fc04580af00ee24fc572860106ba1a9419d80e10d0a2a1c25f845507de0542045c04509c21f22039c3b7076a1f3405780b105fe24fc57286010bf60d7419d847119d61a9430e80ed0d0e397c19788fb0446190c2ee85aa80df01bc1af827b04e60d840a58d4718ae09043e68829158202bc03e815108da0452037c3c7047e32da02ec3c7024201741a6406b87ea0d5202ec0910046017c4ce8e4f010a1104124824b00d60ed41db88930162017410181cd000e0f5c02f836f070e153439780ed19520f4451280ad0eea0b6c1548c6f06aa1a34197405d878e048402e814f01c20d94141819a80bb017c0908119046e01cc02e803307de017c4ce8121196e280c28782c309b607dc278406b84960244011805f133a0214220824906be351c1b08141029601ac101828104fa0054057845d016203740e6800707ae017c1b783870a9a022c07683d10eea02b45128c6f05b6126a035c05f133a30b4266402382ba0244011806b048215ac72c899f07662a9c5558d47090e1fc40bf850514be002c2e7806f15a61b2431286cf1bee005a037c3b3154e1414005815d14be15ac12080070242143c2998553048e09143638a0d136e190c0918b83002d01ae2a1805f005a0484037832507660dbc035406f9cb2008e19f80230ad60904125812100de0ed41db81190292) (ReplayFast.packedGroup 6 0x1d7c1158ca689ab12145f34487874611ba242c691085e11e6483846f8da6266222dc7690d7511462d188650bfd11061b58a4e88632a9435d822d0c163782217c6970d2222141d1890688571f3c3688907045a2c7a213cbe71205107e40c8417893a23a2202c33d080904160038104880b226c1a083f682b305646cf44018b9e070a1fbc8e9000e1fe21e8c8cf015e01dc6438ac4879f0e3c18c86910b9e2f7c11389ad18820d6c35d80f70be609ac58387350e622f1404d878905d618da1dfc227177209aa18fc837118201542a28aef09921f3c65482a78ebe1044586418787a6095412d8187056636aa0d9c5cf06e206cc42981c38c2a08744ef41b3854e06fc0e181b30ff223a41b888d50f9e09e416b83d307020d0443642a786e2328439482870b9e23543e788e91af61ab434186130ee21bf472383d907aa04d4155807112b206340b4427f8c1617242c441d783ae09fc5f5887484ff22540eb815d11220d3c35282718b9e320434286930d2a12fc60286ad07f636441ba41d783ae18544214263851a0a3c5ac41d7912a1ec444881d70bb209843f48d85162e1a8c397835684c3057409081b483af182c30382610c26075a130c5cf112a0ff410f8225952a27ea0ebc89d111e0efc35788950f62089409085cf068221740eb85db113626cc1178261042e161c62d84be84c308bc4ee8b9f04ae18e405a85ed0f15075e44a888f0b9e150c30081d702420efc0ae87b11122098c3da80d3114a161c1a0885d04c209c412a89dd0446089c44d85ad125210242098a3f112d09c6168889104c219ec24585470a9a062405c86e703a2095c2f6872284c722542e783bf0c021ec43d98891048221d41a0885d15da0984153826305a209fc14e818104e201aa153c6970b02161c19088a484ff1ec444882d113d62aec33d8b15091613cc541854c84c709544ee826283af01844bf81d703dd08961df86af050e22540ae87b111221fa42e7872f114a15fc2c38387044a09fc178825b054e126c59c8773169a1bfc0948b8a854f15340dc83ce84ff1ce439e86ff0ec206e45c44225870e1cbc04a8225054e0aa412b83cf09361ddc3ba86e50e82083c18f837504fd0f3e2a3854d02522d345068cbe844b0e1c397825504b6089449486e5169a1ddc0948b88877f22542a187b11122228434880010fd21cbc2e78b171be208b43058357114a161c1c383bf173e1aec15588b8877f2acc58f81b90a910e1e0e5804f0a9a02f412d43579be20fd445240f98e1208bc60f404d8bb208bc2058b2301f228fc2d085190d1615f42bd891906660adc080804c86ab32042c543138b9a227a018c03108de101a026ca3112b21c0424686e3009a109a188c333065e0644083419b99a62734188838303350c466468ca1139a25645c38e1285df209c498889a85db0bac12c42e38d3a2a6a16ac22f06650b1e207810114a10b0e34b868e8527102450a428981fe12cc2698ac90666285c113822f04560654593840f009e32ac3af42838632310449b428181da2bca13ec5c51af1098e44d82230b6d098631286431366226a124c15302e9091e44981170d9209160d28360847f08bc6bb89b306660adc65a423b8a2e2b2211cc2eb05b2256211bc61106e61ab2116c6931be508463ad877684070d7c25186c683ff12b433f41e58a2e13520e4c09f0a6e274c18941b7873e34a20d0cd4711ad066e65083d307aa06cc5c3418391be09cc0f2417d81d61a820bbc44d08b218820b3c5d11809035e06b868e82b307341b88b9d05562e3465086ad0d5232142a68b7b08c21a4c0ca80bd12b1054634883711c8e328472686a6829b087441341498b5e16cc32185e6822b0fdc421836910e9040e34b86a706ae060c1e982a70512248a07cc40b0b82167a06fc187127103762408d550c7102461c082d518f5021619f886680e7001c6ea884c80df09cc327405f99421daa016c4d309aa13d4293402391da001e011805f005a001c1b3888a800f008c02f802d000e0dc440f4007810a00b401188e10fb6017c003836f10b201bc19280731202073419f883d0b9e2c5c6348b6b0e5e32dc16b80910c0e184c7068c99029204540974091800e07345c185cf005a008c3ed8ceb0d4a2e645f7868519521dd41aa407384821f742b5879300fa0cfc358883d03d6173c0ba8d2f02a61414690827b05420a6c30080c9190231f4019406f804600b402f836f10b2238400383c7024221cc0488901039a03745a48073063601ba06ec02d004621cc09083c700be0dbc42c8091120232dc2878007181607342a683d704821f6c1c380ed07a203cc07f88f909b635a427084f10f2610ac2188bc2812309043ee856b0f2601f41a68103090e05d469781530296141469083c3154d02160168023121901ae1518077015d008e02f802300d601fe1b8807e80d7008c02f800706e20dbc401806b0766267c5538361127a0cfc4008085166a205c1eb8b83196e0b4440d850f15a61b2432186651b52056406f8794810b001c048805f06e20dbc401833f10022dac407879d0242021440d8b830baa0ba40db80dd025209645e08ca90c161c0415a865c81bb017c1b8881b0147182c6754085876624f436789990d8e190c122406b8122017c1b8836f0f3a001c0908805010a092c0358b35102e0f5c65b82d1070e302c2a6850f01da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21b41a387f9068a20dc01688fb110a01ac48180bf120e1a5c3de885300de1f44562887c817f02fc3078aa480d7221434b840510da0c6408b806f005a23ec0358907071e26b45978a3d0d7603cc479850f0c4a06b41ed83c50cf2358433e41ad8d2e1f440de83e3060a20440d6885302820da41ac41bd87d219e433e81e91ac101ae01688fb110a1a5c03787d100d6072418281bc83930fa446f86470cf219f414786ca80d7221434b87d107b60eb41d5806b037b131442941178fa207240de828d1206045c4428d650506214a147c50f051d045e42f81d903d2045a146c1bd0ca6093c442828d0d2e1ef4429428d839201bc041828d07b60a8a146c06f089e07243298083058206f414686ca8583128c596829e851b0a340e481bd00de1f4429e88cf13d50a36202886d068e1fe40de8653049e2214620844f11e603fc26d81af07d22cb4365850f159223a2127c3a3040506f64838691037a109a05fc69118822bb41c789ad17be28f435d80f7044e144c3148c8b1252124411c81cb163a013c01080be837b241c0e4806f080a21b401688fb0fa2093c51e8d1706ee0e3c3128885051a0a3c0de867c851f122c33a8a750a950a3622782c10cf2119423483e31c6e2042127c9070392113c0378905068e1fe401688fb068a20dc28d8513049e0a3c160849f14ba0a32147c5b5051b1174202886d068e1fe401688fb068a20dc46a87cf154a293c2a681cb0506214c1468609051e09541158958850707240378271860a27aa127c9070a26194c22e844f11aa122c1608aa5149e16d4127885301060c1414f8d330cf9093e3048263051e0e1c59c41c988ba113c037840510da0d1c3fc802d11f61f3c40c81c1180632142a68885091607244838aa50ce630a428d885303ab043c481830503aa19f41cf8650821f1a4424b810e83ab0c141f4867d0ca2028405481f88393143c046c3a30d9101be1a387f9005a23ec300808d089e350448386a50d5a1a5c21788851526072440c8c8506e6143c42986cb0c3601ba0e4c8d50c0224143528697068a20dc1e3815d04e223a2046c08d0c021a94552842f153e241a046c08d14f503e60a9896e81eb1a5c2178d471109023630086a5154a1a5c2178907110a0d8427f86c8805b0d1c3fc80f511e6107c016840510da0d1c3fc80f511e603fc4d68885068a023448180f90daa1f440f683e9037b250c408402d920e02344818d03005a2214483840510da0d141a387f9011a240c07a88f301f21b543e887c107d20c34123402d920e101443683470ff203d447980ff0a860d1441b83c711aa1f3c704838b071a06f40168055025e04b45b080e301d20a0a0dec40510da0d141a387f9011a240c07a88f301f203fc36a8837009e06f40978819035e24ec0e4402d8e0a2c9c3c0802c839310144368345068e1fe4046890301ea23cc07c86d50fa207b41f4866d05f620442818505039229ea07cc543106e0ddc07f83c711aa1f443e78cb3142e0cd4488831d063208ac44283a30912241c0588523164e1c143738cb513d21c9409780e903a903d604689030fa2121407a8487120e03e435d8625049e12246a08a9c849f03d42438907090a03e435d8625011a240c36a8345106e0d1c3fc82cb07c607b440c824f0952350433e424f890a230402a824f11d10b2e1a28905011a240c36a8837068e1fe43e88ad707d20b2c42982d1118208745ac40f991d2101443680f5090e241c1cb839506ee02344818345106e0d1c3fc88d50fa21f3c07c82cb03da20640758aa5174e131c5a68463045a2562165c4e309521b541f485710a6a2042127c0eb0d5204c41b981af15ae214a07cc377080a21b4482808d12061b541a28837068e1fe44608a5d00aa03e4196825905a20fa40d781ed026203ac40c40f9868e1fe41a2883711820154202886d13d204bc18f81af14f903d6202886d110a03d41bb838f08f103d6202886d110a0c64264808d120624142a18345106e0d1c3fc88d50fa21f3c07a890708a2230452e805511d231045768331065e03dc237887d016203e41f840f5910a1214264808d0a8610144368345106e0d1c3fc87cf18822bb45ef8a3d0d76089c4748aa50bd618dc3c4878f19521d645b9408d880a21b41a387f9011a03fc26a88f2811b03d420b840510da24141a288370baa150c1e388d50f9e0b2c26d808d066a08ac12744db880a21b41a28837068e1fe43e7812b025e0154027801b09b62944474408d859603d420b840510da24141a288370baa150c1a387f9078e23543e788e91592137c199831b09de023416c81d5003a311439044df8566089c27742cb81ea105c202886d120a0d1441b85d50a860d1c3fc83c711aa1f3c47988e90596137c19982b3049e04ac0978b49009e039437344ef96c20bac02780bb025a198c3308ca90c0a1adc5d944df8a860f1c46a87cf064e0c644428487120e0e5465a8259025e02e45b042cb8a860f1c46a87cf06620cd41158cb5025e093e5b082eb0176325a07ac40510da0d1441b83470ff223543e78c4101f6221412788f3090a121c4748be5120e0e5c5b18a3d0d760cc407a8b490a4218a42b2418981f604ac1cd81891221093e202886d068e1fe407d8905068a20dc2ea88e90c162b241658189142e0cd4097824f19cd105e1a387f909aa105c47941bd837a355a26dc40f164e) (ReplayFast.packedGroup 6 0x1efc01a8377041629343aa82b3099a0ccc143868b0636182c2e3858b170202b2105c0ed03921efc01a838b0d2e082c3804261868e00fc020813f001e001400688290f4e029404e81af03fa0d243d18045007e00d402082610a9215343dd850f091610e426c83ef14061f220e4c7ab014e029404e800f000a00341a08a79067a1ed40038968836f1b545d14187830e0f620d9c6c70d9206cc524835e83670044028c05106c1066e34b87bc831b1a543b540f5892e0bac33140d98c0a24a2035c489036e0ce202ec8df030609cc0b6829e805b1b4418281c8800301ac016889b0fa2000447d80d9120603d440c818d0242079c02e836f10a609042b582bf0f2e241c03e86cf048e12bc1838de680bb0634090806b01ea2064016889b01b2240c00088fb120a1f4415f89070d9e0d24123805d106e12bc2008853048215ac51d830714e2390c3cb40f5920a00b444d80f5036620da06cc8e9005a226c06c883705d2066a06cc02d1136001c06c41d58c2a387a0cdc06b005a226c7158907000e1fe400088fb120a101443688d50fa21f3c2ea80bf1032079c0cd836f10a609042b5879700ba182c03e817f0a0a1a9453d868304f616241af829b07de2a84449419b9c56001c54c8cd307b232344e68ca107061d144c78c48817f0dc40cd4001805a226c3e788d5080a21b448280bf120603d441b82e911d2150c0c680010baa1b74035860b1ab608b42138b9919d606f43318687091e24a406a8203035b0ddc198418d805a0fdc44d40f5805a226c1a483f681b30d243fc40bf91d20364016889b080a21b446a87cf000e1aa43fc86930d2a29541a4883718c2326c3568463017e327a06cc8e900d600b444d837110320dbc42982410a861f443e7810b000e241c3fc8349106e098446083c11126315c1af83611a8e1e5c13d814b04ea29ea05fc2d712b101ae016889b18022212016c40510da23543e78347068a1fe441b802d11f601ac06c89030da2241c34880bf110a2bb41c7810f0d7603d42f586a4817f01ac06c89030da2241c34886a5120a0d1441b85cf080a21b41a387f9005a23ec03580d912061b444838691068a20dc46a87cf017e0e541158c0d0d760cd419785130bd60ab407b831b003a096449481271b7d02fe48283470ff200b447d806b01b2240c3688907149e0d3c05f83df068a20dc1e388d50f9e06340e081cb037220643808d470e8229ec1ba845d0c12098c559418d880a21b41a387f9005a23ec03580d912061b444838691068a20dc3e7854d0a921184289851b0c0e10ac248804f017a2d5435d40d980d624141a387f9005a23ec1a288370baa194c202886d11aa1f3c36b86af031a214c30886a5035a123c24b82e10eda184432e86870d262f4415b80d8837b1a54352418d8506093c482802d11f60d1441b85d5080a21b446a87cf031a08ac16c801d0c16198c32e848f056e159c197418d849e194c035802d0dae1abc48283470ff223ec1a288370baa23543e781bd031a122c0ea41bd961e06f4307874504723122127c693182d063605f806b07ce0f941ef83470ff200b447d840510da1f440c08bf31882011c442835f12de24f413980af01a201ec03a88ad14f502fe03583df068e1fe4482802d11f610144368345106e23543e785e9017e241c36889030baa093c24b848f05820364429828d161e310414740d98c220b845e9865d0eda18ec512878b0f121e446ff8bd50e8a1bc41cd818d01b21a5428a84f885831014436806b017e241c1a288370da2240c1ef8aed04560b64442835f04f61114429424f880a21b4482806b017e241c1a288370da2240c2ea83df035a214c1278aed051f2a9c442428d80d602fc48386d112060a0e34a8be6849f0d1441b806b017e241c3688903120a17541a387f9005a23ec2f488d50f9e075630581bd8cb6198c31d82eb0f221bc40dc854c835b18445784117872a18ba087c69d12b502fe35785e900d60d1c3fc802d11f610144368345106e23543e786910dae194c05f888515da0e3c35d8a3d01eb18dc3c885130a3612442a681cb0de102fe482806b07be0d1441b835f04f6214c046c5cf00df185410e835480d70d1c3fc802d11f6101443687cf00de045c03588190382300c642854d110a143c245808d017e241c34886730a262a9428d885308c209ec087835f12060ddc1ed8a630cf902fe54983a30bfa1b2a046c8fb0ff220646018885190a143c53d84f3017e023448340bf91f620643fc81c10a9a122c6018885190a1f3c3578673154a146c429846103a901ae08b806f068a1f4403580bf037a29ec07a815301f2351c1b284891a6606b421341bd817e01ac037802d11f60d143e887cf1aa6237c1f48377085e0e8c2448907016228f435d85130a3618946eb8903035b19e433e84ad0bc902fe08b806b0fa20f6c6a3836106be29ec0a5827b1022214c481824f0c222a94483406b822e10144368905068e1fe401688fb068a20dc46a87d10f9e221434b8c4115da01ac48185d50f7a214c05f8907035a06f41f482d1119e0a0c2f4828d19f223ca146c0ff1ab21bc43c8863b0bae19845938a3f161d0a0e53d8b2d0a761b2a0dec1ad0f9e2354202886d068e1fe41a28837005a23ec442806b120602fc4838c41022e1f440d788df037a23cc07f84da837b30ac364853914f506b63e788d5080a)) (q (ReplayFast.packedGroup 6 0x1417c44c5800a22b2251c005119d0fae00283ea88ab001422a4457800a115a17ac00505e9112e002844a874b00141d240cb800a032a24fc00511251246002887c8913001442f4487800a20ba23cc005102111d6002872c862f001424440af800a02ba14bc89d152611d418b829704e611e223ac8eb0c0211d440d86a50d0a2cc4242c3470ff511d61d18d45152603e45438ba508ea0c5c0028273167d11e600287c115a111be10e8e1e88cb10345c74451962e2d343978928888b182c475443b800a11c403e814b119e0a8a01cc039138505ce42e880502e621ba217c51b16c61522215c0070f4d109e2f084ad087506a60d484dc883f191c1d586ca8833289c3554005800a1f62177c59105dd080e2c88202882f16444bc40018b6e0002209c591197110164e8800087ef16442a243f1969600021f3c9a900010f964cd800087c7336400043df934600021e6c5b100010f1667180008737238c00043938ece00021acc9c900010ce666e8000865b336c000431f999a0002165c39300010b06548800085672d1c000428d95ba0002141c59114b9098e520800084c32604000423d847a0002109c4130001082e32280008393193400041498c920002085c5dd000103662c885e4814f176c00040a58b66000204ec5ad0001022e2d5800080a316bc00040458b520002021c643000101062c88418807f164432840358b22178a007c3a30d8d00361bb8c14800b029c052809d12d203640e48045008200fc3e48005000e1e6c27284d90a1e14cc61187dc800b00fc3e480d90f7e00d400787b3068e29e402180e501da00144c284e30d221eec2e6834506ae1e8a002c7c9001e0014020800d0f2614cc04540438f660014006800f00861e5406c81ed039200fc3e4809d0082022c4c2850f0aae14cc27187dd0f76043c603884b0c1618541f487d5060a1e12021c00f01b200fc3e4834714f2029c052809d008200340ae8c03149a121c3ee80eb0116010c1bb8050808701140208ab7098100fe007800d000a042c3da8105001e0014006879302161ed4003879b039203641a487a3007e1eec02280431b4205243e8403f800e1e6c0e48045007e1efc01a800f000a0034274820b0f2a02fc1b887d514aa12a462a420b8f3600fc0208990836b1d2c1ba410b94060fd41e3810b001e0d1c53c81b50e5e2834076820b068a1e8a105c1c9006a0a24345831b063226ac60281b78dca082a0dac1c9001e0014006810b0f2a0d1c53c8ac90a1e03640f68045008616d41a287a3036a170c2ea82130fa21f5431e85ac836b1e8c52d85d5036e1f52085c49d068e1e6a06cc0d9068e098206cc0d904c2003c0068005036a0724414810b0f6a254c28781c706921e8c13184eb08361f24288854d08be1efc01a80bf06e208b47238b3884c7011467741b5801e003400287a71052042c0228041036a1ed45018dc30f9106d6007800d000a1e9c529800f001a00143d3810b0f7e00d41a287a30b9e37c426380e701de2292085c261068e003c002800d105207243df80350f6a098c1c083830566042c3548ca10d5a1a4c2318c9f12b20f344ea410b801e003400287a70f6a07241308263056620a414684bd05820e0c1c0810b024203643df803507960a0c1a4854d0a921e8c22f822d0b9e06d469587bb09ce1f2428889290ed61d145878dc70e8e1e2431c89b3081d0a360078005001a20a43d3804500822b2c506828c8583003c002800d05821e9a159c00f000a003441487a7008a01045018a55051b1f241e582b284c707240078005001a20a43da87a704c20484605828306620cbc13187c5051a0b0601482c084c7098c0078005001a1e9c13080d914061f2427383490f76362c3d142c187fa131a146c1c90f7e0b0426084b705190b060e487bf01aa0a3637383490f450a0e0e4803518e1098e002800d001e07243d388290f6a0984605812101b21efc01a83490f46087c0da87bb09ce1f244898a031bbe161c63f40b584aa02d412b4261814e029404e828d0d1a0984260896884c3029404e80a703920a3418c8a4d001e001400682610f260a0c3e48a790f4e001c3d9896f0282072418e80ed0d1a2cc40038687008a0104270850f09f2098a130c0a5013a029c0e4828d063a0c6c3468687001e29e4002800d10520b0460686bd072e0ca41308adb059603b44b442cb814e029404e812d003e130c4b442c180820a0c287808a851b003c002800d10520a3414187c9008a0104159ca1d0a910a3e02a8abe851b003c53c828d024e072407b8005001a20a40e687b30372072c3df87a7068a1e8c2e7828f162e085c3738bd1144a0aac12c428f83921efc12b8b1715e90a360e483310666003c002800d105229e43d381cb0f7e06e401a82b30e0207343d981c90e5e0d143d182270dce32a45d7428381b213242764261839630e2015c9c50056162206cc0d9130a1f2206cc0a7014a02744b4800f04c229e4002800d1052003c002800d03922b2428b879302fa2834003851101ca03b406c8af904c707243df80350d0e0c6c18c89ab0d4a1b943778bff04171d241ba40d9800e1ecc0e48a0d001e00140068ac90a2e1e4c28885190a1e280c07280ed096603fc3df80350da21f545ba820b142e1a1c18d86a517ca0362105c0070f66003c002800d0f261b443ea80e501da072405380a5013a) (ReplayFast.packedGroup 6 0x2f8c2a78481890223622a7c48900d301a4470425d8b720972240c48108f6182c2e3865a84bb15d412e454b895e12422a2c4a90d01150e23e847b059717341654541815e11e4105867e82070d9c081428f8b8a0a3a0d9c3a30365023e04f808e883f1b4420f453f8a861b5a29ec5430db513c62a184f083f3150c0fc41fd8a8607f2283c5430a0d14ee2a186dc8963150c25841fb8a8607ea29bc5430a8114d62a1853e8a13150c284406d8ae201b2299c56f00d914c62b6806c8a5f15a4036452d8ae601b20f8c1f100d907d60fa806c83b7076c03641df83be01b20f0c1e100d914a6296806c8a07140c03641f383e601b2272c4e500d9138e271806c89d313a403645278ac201b2257c4af00d9147e2ac806c895712ac03644a9895201b228ac55500d914362a8806c8a0b14dc03644f98a5e01b2277c53300d913862a9806c89bb141403644898d9e01b20f3c1e700d907ae0f5806c88d3153c03644358daa01b2219c6d300d907b60f6806c8863122468184c8883b084c02843cf8bb22fb2165c3f50845097623e84810b35063668388ea82631aec35c8395152d02561b3825c80db23fc03684f9106a23f42ea83cf102e01b447e860b11ce04c444c80070fee0b2c04a8883048213e441a88d10f961a94341858907de0fd41fd88bf031a034c414807d0d310f3e03688fd026222641c9c60b03df0dc4356418d8c162e646ad822d0d4a1b940c6413191ce07bc40b806d11fa028c075813083df025444182cb03de2b1400241ef812a220c16581ef12020e8c49e8c57105201f41e28393150a2a1a17ac2f505350f160ec84c9094635221c9cc25059507be0368cfd11f904c61a387f6812b01b45f488fc80db0e4c44c806d1802220a036c09500da205c1c98899024238cc48082cb048204c41db83b5093e13346d2882900b607ba1c9c347012906861e983d505ae36f2098c2cb0482315c1b08d47154e20a40a582751581025647f81a11106025403688e70fee001c44c88170ca613e441a88d10f960e4c0d784c9054a0f144808b49079e13e441a88d10262013c581850c879f1a5c6f885cf01ca2d7465488a50f1212f45278aa5045a15fc31b868f06a21aea1abcb4913e603941ab43c5800e226436883c48727239c0d0888305961fdc0038899060a13e441a88d10726240436883e906ee0ea4248886b01620c645748b1717a10e4e0d088830d2e02543fb84f9106a0b2c14388d10f960e4c435838f154a28f45ef8aed0c2610c427b83ce8343239c3fb80070341025647f84f9106a025448088e70fee001c0d0888314da21ac1c9c8e707261fda0d0c2cb00da226418288170a2a10740d0817502fe054c28341a18596090403e807710520c5c0d0441d883a0b2a04ac8e70fee0e4c435857501290e4e003833d1131025647387f7000e226436884f9106a170c165830500da205c1c9822f1276167c2ce84c90a2a1024312841f1106143c18c8ac9066623c40798cf109ba30ac2708ac109e210d4219861b15462ef2036c8e709f220d447f806d06d60dc44418899012a24041a383a30da21fdc26f80eb0b860cf4435822f001e18946a8409580da0dc444c88e70d220254352834711fe13e441a85c311a21f2c3fb80eb093a131c231845b89821a245a684c7045a0fd4228874502d708a43af8bcc812b1a4447386531be208b40b587f701d612745a68d6f16de065404a845a82d701b41b884ee80db147c473806d0fee05ac20d88ff09f220d446887cb159629543568ca10d5203bc07384630d261d144948ae90b0e1bd41a388991c8e015c12b82230452098a0b5cd85117d01b616580eb000e2264527830512021b44293806d0086003c44186970d56180423482a280db03ac165800711320c140b5806d0546180420c4469949e240436882cb060a01b40b580a7008619f4062846882d7293c48086d105960c1427c883502d606bc19e83e9072621aa293c8ff000e226452789010da20b2c18284f9106a23443e58ae9141a23c429380430582335c23387068a4f15d4263841908c6180430384510cf208a455c42f385fe0bcc057446988d212c228ac2cb00ba060c30d8619162113e627c851486770cec23a817889f3149c1a487f6859713e43fb82cb1132149e00388e68a3f293c48045198c2a0dcc20c42cb8596143619e886a8597214430a84f90fee239c16588ff0f9614341a2883515d208742378519117e23c41f28aa512011436428861512621432276cbd504b2013c37641b38da2340c27681b28a33339c23782888423117c1ff821109310b2e47e88e711fe214430884f90fee1f2c0038899068a0cf441a886b15d20b84625821d08de09546738223051219741658625014914561a288988a1b0d1441a450186320b0a1c9c3770746278c18c8882863f340c18f8479072513e627c8dd310a113e64ce84ef868e2262276c4c9091113ae15b863889c330ac32384671581137e02186c689b7010c36242db85b60e041eb409d8216027226cc31706c113561af8273015d0a5e07f89ac851710241098d7111e9071612b828b04b10046008827704820712035c297110d0016002806a80bb001402e402d800a00b21e8c00507a1091e0028246830700140c144cd800a328a047c005011d077600281dc833300140cc439b800a0e6a1c9c0050725132600288de85f3))) (q (q (ReplayFast.packedGroup 6 0xc1434882410d4a180402e83e907420e7c4bf8da50f4d07de222809917ed07761a28830810b02644778085023311145524085813223bc3e18691057e021441881511026090452786a5023218043d3897f00fa21145e5415182a2056a042c30103ba204c0ad8385010907763488a4f0d4a04643008d5d04821e9a0adc371140902660ad86c90132056c26d837707460ecc44a886703ba204c1b881f710620f540df837e83ef0dc44d589e283bb0e8c1db84870766127c1da81dd15ca0d341ae84cd14fd077624f807703320e8c44a83b70692100c0fb87f28133056c3648377093e0e8c1d9889503ba204c03b80c707aa0f4c0d7809883bb23ac0ad86c90f860e8c1d98895017e219a0adc15b0a6e0b7427f84f906c2127c53f881303ba345443384530c460ebc44a42dd8a1e056c31182dc8a6f114c44a84ff0a2a06644098371035e056c1b0837707a913fe229889502b613fc0d7836506c209cc1bb85c90fe613346ce881289ff056c22984ff112a14dc1b08377093e29fc2ee45ed890e19f22eecd9f102517261bb8159126a032c4094537912a23bc29b84fb03320afc0ac881289ff06ac1b0445382b6114c1b0447b83c207d4057445382b625bc6b188ee85bb28f4477415b8a1e114c0ee82dd093e056a229c8ef1abe069427f85370a1e34a40578453112a23bc348847b067e3074433447b857e1f0c4188a3d02a2204c2e4819888a7128c0fa83e883bb1b0c0ee43c38c161a94341845283bb1b040adc36109fe0d7c13d88a9034a09cc057807b127a07740ad87a703320f0c2358aa083bb0d8427f81a506be09ec4548273015e01ec20188eb0a1e077444a87c3029e204c1b880bf10ce0cfc1a08831177e1fca201c41f08f50f0e0cc8471054507762518a93129209cc0ee84c9015e1fcc4098c8503e90b763638d1510ce13fc1bb83a306ba225416e8813075f1f0c1b880bf11d6367c2df841f0bb90b760cc807705422b9423882ff0a0e20c416e818683ef0ddc1d9849f018e17f208cc14f0196315a063c11902a6053c063812106de2134120819900ee0d243d3883100b600cc0c3846b0a0d04662fd80cb8232032c0638121057e23bc24f807703c605d208cc0cb04820ddc1d883b3075e23bc0578077067e05d441881af03d62e0c475894f11ca38a43d38d4112fd032e1b3887e818f0f1c1b78367109a21fc0cc80c706ba068c0b8829b05e60d32063c36710fe0dbc426824106ca09cc06380af08ea069c0ba80e11b19031e1b3887f06de21341e3836504e6066412087f310ce0ddc04f8077078605d40d780cb03d6031c2a4850f0bda1e9c08c82a30066180423884030d4a07dc3438a1711c917b61b3887f06ee038407983310bda1a1c22286a48bfb24d428145ed86ee17ec2f6860118fe0cc22fdc36f109917b624f807708f51796254843c8bc708bc02a828f04fa2bbc10d82d305be134a2efc1ed07d11776257867c8bb70dac493441f8c3618644544103860a10d40f080af0c8e107c27c851f14e219f430d88a8812b02541ea80b902050b1616280ae8a8b17842a2446d89de1b2219dc2f90cfd0666120833b0bae30c43d38ad900fa052c2ed819905460a6c2368273131a031c0574199819634a40cc45db915222ac55380cb0535175e120817902fe053c6c645d383d22f1a0a8c3710e52054219dc1530675172626e850305b90e9e105867a805f12a405384e3042615042a8852d087a0e9c0174541886a07d40f085408b8b07d418683e88b830ffc3ad85548b7f1224168848707a6141434f45b789de12245dd42dd824222a41e388ab1a4e05c415085bf0c022fda0c3cc0110fe137428188a90496061c42688ab1a4e35d40b882a10c0216dc35283ef186d061e0ae836f05ba092c6ba821d030d16fe45588b5069916de45482bf0fe623bc511887f0482058c455835f1a4e1e9c24f817100b600ca034c0b30add017e034805e834301a40d0435780d20d5a22dc06908b513b603484ec817f01a405f418780d2061a026c069009908e60348238847f01a411f45b380d22ce2081c0690205054603481508b6301a445245af80d224a213cc06904f116b60348a648b5701a472f405380d2014a2d4c0691515169e03489b88aef01a42bb45a580d2377a2d1c069151916760348cb487e701a41f9459780d234022c8c0690dcd162e0348c9e8af701a4570457380d21d522b8c0690f5d15be0348b608adb01a45e8456b80d22e6a2b4c06912b1159e0348b7c8acb01a45ec444780d2111a2b1c0690dc1158603486ea8abf01a43a2455d80d21dc22adc0690de1156603487048aaf01a4380409b80d2026a2aac0690ed5154e03486ec8a9f01a458d454380d2228a269c069144912065ef89ad1626089c563447f8d160cac2cf447d80ee0c5a0c4c06901fe062411f812c88a301a42e78a27045a37c4228447b890e0a8a161c3190966130c2bf82c2859712cc07f868f09a6165c199425d86ce1a9a08dc7e3000e210a088c4ab03ea01b2034c06904ba2372034c8dd09022374464847d08f601a416588b680d3154c08d8be300d2029c2a188b680d3232423f847d00d2100c017854f09c604422a7c8c908fe11f421e8213022101a62a7846d0cee010c034455397c612a208dc543116e2f8c25480a7119211fc08d85518426138c21b454391ba150c464454f91ba) (ReplayFast.packedGroup 6 0x131c2608a0d0aaa0fd41fe868d096e213c38988470dca0c44246883f0446089c118882100860f3207ec607169a048408d84b90c161e9442b848d107e084430985550e8e157c42a8451058627e407f818901f911462e78c2108a22c7418d856b0ad90b0e090811b086a213c42b85cf0f4a131c22d802f12c10846246883f0976184c30581210236216442a86d1088e1e3c3d284cb1082310457682c30c7215a442789b301622c7427780430421132e09081b3023512ee090811b09730d14410448d867a123224bc5d91721123e21a8544891b21341a0811a88fb122426f446581d61462047c4ad011d008e3fe8023113d019e2f0806709d21792229c6530a7d100621a890887ff13ec29a41df83e2077c05743af83e20ca6255806c8597315c24f83b5076e078c6d241e5895214b2098c1e50fbe021440980070596200c0988aa485970ca440085cf03ca1f7c4098007043a0b2a194c1e50fbe204c003834510110b2e0f287df1592148c34880ff0f3a021416583af0b3a04bc194825a875f0e545cf8c4c859707943ef8ac90a4603fc3ce8085142e0b2c144839516b238bc194c2df0add04c607f89ad10121a44403879d0c02182c40d8435075e0c141a283e9100206bc097804f00aa203425486130c0e19f4312813083cb0d1c4048121057d021e2e786911be2021c2d8415f895219da080c4bb02021342042c517010a057c63a4085914e0e1404287f301fe057c0f241d783ae20220afc5171a2e229c0af80bb0a2e0ca41ca8397164e0ffc2c985990801057e28b8a8f08a61f0c4538395072e145c0af8d1688a7119428b8da708a5119628b8d1688a7229c1ca8397070a145c55285490176151c2f585a3091a03fc25c856882bf1a4428b8549149e3474552854702be17ac2468a6b0ad1113e1168aa50176182c3098ab2885325943f483450fc102ee05d8548884317ac31b440384a60bc410d8aef0dc50ca6346832909a11006200833287ff145c34483ff099d100626586b287ff1a0c2ca8c0e817702ec2a341c584b2071417843f985ce309a096c345100101a6095806902590f3e1ca86ba878b03fc07d855309a61d1c23242af988a37fc19780f7044e1b8a106c22d02da184c22385550b5e1cd417a820d044e09b4157832e86c703bc61042f58dca15dc10b831b044e083a0b6c22d17321a943418589026a0fec2d74163848205b4227845904f6058c3c9807d05e9060e03b84d882db0d8c697818302da0f121b1c3f903060d8c2388d2109f6320c23e817486c70fe40c18ac5062e0f3c1b1829502e90fe60a98d210482053c21d8792879f0904151807d18ae1e4a1cec21f16310bb602782ec86db001c47742e185c223ba172c5c70c1633a2170c3490ffe001c1a288a08327102c2ba83f5073a2944590859b0b7626d42118193056a26ec32a80dc85bb173414fc3f517910a362af8dc884231244365407383d602ba00fc4f909b5000e001801f112a084403987f2842323b400f88950006213435f818d86de100200fc003109a007c6a588ee803f007c001884d036621fc1b4869712fa2132063c5b30a9902161a38894803f23b4001884d11d6021443f828d10ce007c41880c711de0d1444a818d070a31ea063c8eb10ce007c41885c70006213430680c7068a2252063c8eb00062134172865d16860ddc24f83d306da031c409401f800621343e1829f18960b8410e85c70c1a0844331865d04b62e7c2fb858f0926123c00f863b07fe1d743c7429f85c208742e3860d0422045c331825b125e163c249848f092e007c34183ff0e86165a146c33d010a21fc47585c7000621343068895031a19743128d151a1623ba135c369124d08462e3860d043a0b8412d858f0cc6334400f842104210216475800303362132001c003067a021444a4103867e20c2042c085180221fa055c37d18bd014e18089ee8007219c04c8445010a21fc5d0800306ee02aa001c00301321804042887f068a20c40298a6d11dd02ae001808510fe0c641a289e31061014e0818c03005a204a001c08510fe000c1bb838f11de026426f844480070264305808510fe114c1b58813063202646008895065e1a5c300828711d60c1420186130c0e042c4188aed044e000c1ad826504d60a7c39a87310106111c3c484f30c6e22a435d828d11dd000e042887f063223b43e180991802225416e832f11d6180434b83050806042c418822715da029c45d86070662062c06d805300061e3c31b86bb11de010c1a3867d0fe6122c50b83cf085210441fc80aa8007026c001821f07f2096c05e842888a70214226c97b10fd100e33c82c10c4a1aec47742dd868a35d2081c30507d2171408142c585460a74060819d058907de1a387f283c30dac35340cd889a116430e4099810a2fac43f408581322fdc16e8813010a22540fb8305068e1fcc04c88ef0c02114c1f480cd03c2100a066c085112a07dc182809911de0d1c3f982dd1026180422983e9035e153423086010c0e0332229c69108a5033616e8813010a22541a387f303ee02644778691019a114e1828377075e1aec0e086251a490336042889503ee0c1416e809911de0d1c19e88670d220fa4422830507d206bc3e1840303f230a405880cd0abe15ac53185ec8807171426a43af86ee0e8418b86bb095e18942f642dd810a22540fb809911de)) (q (ReplayFast.packedGroup 6 0xccc5768d2305b215221acc04f16ee2d5216cc9b3045e170c0e581270136155c12c82570e7a100c32b8546851b00741e2419b845e348c0cd828d112a10cc001428d97be23ba0cdc6970632278c1c68377045e0ccc5ef8aed1a4626cc3128c030b3a0a345f2819b010e0d642d382d90fd10d664d98627045e170c3ff82ed17fa12d45a6868f0afa0d62146cc030d2e0ddc18c828d010e16542cb881f121607b42c945958c4a169c2ca889c8b4f10cc36584ef0a0a128c2ef83898fbe03fc40a428d86d20e246608ca1051916761a389b30632348c4f18377071a1a5c2ce8121045e0ccc2ca889d0c4e2f942d085750d1d168625a86f30e2e15722cac62509120e7c36588970a1e12cc63a85950d1d167618c89e3068e165e1bc89968b2710d449d440b881616822c1c6f70aa50aae12a80b5055615be04d8c108a831d7c3b286e30ab6006c58e452384fa007462c4359824a048c00d8b550556134a099c55b0ef50146109805106b2088c3128132894f0afc3f443e18952029c2a0409586320de41b380948743129c043439f891213bc365431f814e0d62182cc57076e3692167c3fb14a637c20c1c4a90a4500062e7800082f71b4418f405d81fe32a467a400180ba172c4848001121a2abc44f856f0ba223142da822f044605ec1a387fd0306243414b888882f7021c4868aaf113e0d1c3fe83e3060a0b3c25486810c362bdc0bd881d11da00bc31842cf921a088c557889f068e0b3c3fe405d800224342e58909155e227c21a8223045e16d42e888c50ade021c2c1805d103a2434557889f068e1ff40e0841d129e23da167c8ed0476060a02ecaaf113e0c14120805d1a820b3c6ae880a859f315c1d0839f1b490176182805d09920f8433282ce8b07000448685cb1212174446285b5155e227c4448435045e088c20e8b1311ed15be0008d4b1219060e20e88f682f707b42818153030605ea2a8c0150016004c1f64001845e16d411185cb000224222a7c7f5000e239216cc22f0b960e74176860b1732134c16c862d0cb914fe2048b248a6f112c22a85068a47077c036409186de328404883890b4d146e5068a03005203c228cc49f0d99113e60680bb0aad042607e8513181a113a01cc10900721c542be82290ec62f32252c591066a129419945178ba20fd458b82c089ff01542e88b3689ab0c1404344cf899a2f1a265c0710dfa157225ec60b076a234c25dcd29010d10f621e8409164a084a0e4c3b50d8e18944d981c8897302ec6068ab2894b31142b5448d8e5e05b60de816c89030e1c2d9446d8952029c2a841cf8376073c2ab4451897e12dc25a85ae80e7076c039442d8e220c42210c42d0bcd0fce12f835e872f138c277846d022212420c7c1b9072e063a157c5cf045e26cc5928d7d081a1d7c15786e3188a0adc10b8333016a0f121f2cc4f0a9d0f3632982fd0bc219e21e4c0bd0b650e562f885ee864f0e046f642918c4a2fd2119c91504660e0448c41f38f8a0e0c19841b7839e12920cbcd1f1c2d063e07d818f0a36065a043c0871099012e2e68085163e0e5428986bb0aaa0ad431987471afa0cbc208831b0dca0fcc0258424823706e45c540fd845a1a94309855c810f07cc1e3811b104203f43d28087004e085c19384bd07f6160c2c382910dca0d1c3f180eb06961a3c0db86aa86971a4c34a8554864f03f4043802710ae046c41085cf0f4a0b0625f82638d1212dc161408790ae046c41085cf01fa299c25f8857023620842e7835512c20fd41fd80fd0052215c08d88210b9e299c0f9860b0c0e15fc0438263052303941a387e284c7046c410848d107e08ac113885504c61e9437286ef0b5e1e2c3b286950842103c347832706561aec528885907ca213a043c26312c2182c42a80a70c020fd407e802910ae046c41085cf091a20fc53381f3078e1e94108825504ae02d416882c110b2021c5278c45036e1bd4075805684c707cc1e38857091a20fc08d882101fa1e9411785c30422006c2ba89b3058612f41fd826319fe27744e280b5173e181c178873b0abe311414842c39c7a16c2131c48d107e215c07e811b104208bc2e1821100361e9410b86e50ea626cc2ba81f3078e12f42c38aa518fe278c199868f03220adc34b83988037006c013825684230c746c041f390ae123441f811b1042210c3d285cf04220d9c0f98c09097e1a2425b8135041907ce08d88210422001c15f885910ae123441f822d0b9e03f40f987a500520fec4b082310d4a2e6434386950b5e111c06a878f06620ccc1e48381044608bc31d82630cba2152118c4bd005215fc35181890d1e03c418d86de8423001c15f885910ae123441f822d0b9e03f43d28ca10d5a1aa44d58a550c16118c34b802910aa157410680d506620ccc1bb8381070608bc26f855b193612220f9c857091a20fc07e87a506e203bc0738c031942173c106411b868a046a0dbc48d107e1e9418c831b036d046e1a4811a81fb33ac305860701f9062618e8baa81fb215407e87e310ae123441f87a503121a445a68b79057e210c10888210b9e3084118843503e60b0c4238961145612dc2d842c38aaa1d1c20d84a909d201b42878d6f141a1034592423190ae123441f85cf18422d3434887a5098210bc25b8481041908460c480fd057e210c1a587e28313216442a80fd091a20fc3d28b4d16f2) (ReplayFast.packedGroup 6 0x23ba138c653121a0034170883d0fb609c44778b490a9a1cbc2d783578b9e145c10b848084e309c443988ef000e0cf44504271921a13cc00682e1107a1f6c34a81bd0a92180428884f50b9e09c41ab88ee84e323e422d890d05c220f43ed88c7073a0ce44778d21000e2cc44508271103d0e762e782af045e0e7222dc61505c220f448685cf0fb60a9e24688ee801b2434170883d11de001c45084351692116c40f833d03da21cc00684030bb20154097811b01fe0a9c18d8aef044e28e418742a785c220f402a87db0dc60a9a201c007114210d40f6800d0fb6231c20185f511f2137428183391a410036486800711421f6c06f8163061e0034445445b85c220f448687db01d628344f984c711f2231c1f7846d0b860fec22d45958fda001c45d42d9899201dc16c459385c220f22c8c29b107110ae00a842a8ae311fc155817102960b0412f45598b9e0fd42d8452b86321f145db44ed896e039c26044d386922d3a267c85d10ce001c3f244a58c022e62215c013001610ac3f5430586ce344a043c305010d09c613880868947133c043416382c6021a0ccc199010d124e2f68086883f107c04342cb8596021a243c5d7010d014e0298086890b174c04340998132021a065c0cb010d0a1e2df808683670a1c0d942c5858a021a008c011010d0bce1798086800b001404343e387c6021a21dc43b010d0f461e88086805b00b40434177850e05da08ac287022911fe693808684eb09d4043446f9bf6021a229cda5010d0f061e080868483090404343df9a62021a1cccd2f010d0e5e49e80868687337c043430b850e0c2a187c93b010d0c1e5628086860722ac0434301911a021a17fc8d7010d0bde251808685bf2ab404342d3927e021a160c487010d0aae553808680ef01dc043407580ea021a14cc299010d0a5614a808685470c1c04342a185ee021a13dc27b010d01f603e808684ef09dc043428f850e0c3a145c2a1010d020e041808681030204043407b80f6021a130c2a3010d097e49080868437186404342158c36021a0d4c2ff010d03ee180808681730c0c043406b9212005e475806b002d01864f18d7701e62c2c23f401781721fec242889d1bf2242c14d88390fa6173c0c68087068221bc60088870246206c12082cb01f6005c300807d00c23252091c37106c62b2c0738ca1041903ee0f38241059636ec00b850309ba01f44f28ba4817302e4242889c81731fec14d88390fa637e448580b9031a021c02f837106ce206c44382410596005c00c807d058201861f783f500660184461405f845a0b3c6c286ad14aa326c650805f0b66161c1fe855f0dee15340e7805705ae096a05cc29b0b9e20e2035c8eb000e2274035833d10dd01ae475829b10721f4c03585170fa60a6c41c80df045e170c6be89b30246278c48c83350636167c07f80fb081a148c3af82ad01721b8a091c7d3053620e406f822f0b8626cc15b811301fe03ec15780b9800e2d2400e80b90add044e1178d7d06660c6c0898ca9175e1b8a06fc22f0b8635f44d980df0246095c05a8b9f00920f146bb8333188a044a091c22f1afa086c10a86e30ebe048c48c83350b3e03fc2064123842a08bc6be821b0dc60adc089833301f6134c16f84ec82270adc3a8875f000e1a2c18c859f081a2b2435b81950731037e1178055051e178c13e8aef043635dc16f82d30dca037c2a940f98c2a11ba035c123053620e4035890b11d6001c44e834310360c9409087d3154a03e44618403051623d42718615010e06a427181ed064a098426b89510226143c0bc84a3147a13841bb85de824701ac475812301f2230a091c90b0d2210bc09184c10d1a097a091c08511ea1cbc348829b107210bc3e980ed055603cc09185490a1e0f7a155cd59094903e614d883901f223aa08dc0e5146901ae14d883911d60d0c40d806b118603e63e9851680d7001c44e829b10721f4c20d828b080623d403580f9023603ec12fc72f053620e400387d30b9e2c5c167848d0b6218542c383870b220aac2b6411b8e5e0a6c41c87d3066600041138b171ab20b3c11685af0236164207cc433072d01ae44e8325053620e43458319110e01ac4b78a9301f2052c12f83f10b9e2e946028087094627aa201c0ff0512294418d831d081e01743af8a3700921b8a1a1c8eb01d62b2c5a6872f098e300c1b9829b10721f4c2e783fd04190bb66c384c685d7261c043429d853a021a14dc34505350b6624883e885370d243fd889d000e23aa139c273010d0a3614d8086824f21741a1882681bb026c1a38c030336348c0eb40b3941a2d3426086f30e2a1c4c2ac877f0a5602ea04dc5c3045e066c18c89e3071a0ddc1928be106662f7c5768d23136602cc3ff85971afa1a5c04d854d051a1a942f580dd009e02f45aa409b845e170c0d781cb024e026c2ab825904ae1cf4168840308a60fa2146c22f05da195c249828c8167300c2e1822f03360c644f1838d064a2f845768d2313660b6405982eb06320c945f08bdf15da1a5c352854d0bd6195405b80dc85d7170c1178d2315da0c641928be113c60e3460182d901661fa40cd837706662f7c4d9862504b20bac2b887130fe61bcc1ca80dd0cae1532175c2eb0ff61b44365850f16ed02ce2d180b30172096216cc31913c60ddc4d9862512e6066c1178d7d0632278c1c6832517c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1224036417b800e20c2098c01f001904b60f3800e801b23bc3ed82e1107a24342e7800d118e034e1fa809b844a12fc10f8262801b034c450834711de2434170883d0b9e1f6c3ff800d0136242a084c1ed001d041e276810081a72434170883d0b9e1f6c47780070ffe041c084890b025a003c3058c011116090464a816d07de034c3c9807d0d3104b60838109121623bc00387ff068221cc3ed80be821323bc48682e1000e1ffc1a08873107a173c3ed8c01111604240968123001d04b600387ff03ce0e6426e85031a42086c2b8410985c220f448686530fb623bc00387ff1802222c0268371001e0f0412081090f2601f46d682c1015e09cc1464109829e315c23a836501c209cc0d38452820f0b8441e818d12190406305816c80ff0f1c4b2400f801e204a02fcca1193615a2007c05f19fa207402f879d00fe202400387df0682201430585c7001e06f44e086a5049e0b3c34383490aba07cc40082390ab60c9c32e400f903e01fc404805f000e1f7c1a4880105d220742ea8107100e0d04402800f0c1619743128109063a12dc19383950c761e44096850f0336040440a412d8f3a14640c480b107ae0cc40c2855a8213017c40e85d50c161e740b641078d2e1a94305805e80ff01fc1a2834710021f7c02f879d013501fe02f85c7103901be2e389e680bf01bc40480070fbe017c098406f825a017e40d805f020e10d440e85cf001e1e7403784d502120fa41a383e100fd042640e800f1036017c08385cf00de135408486010372207c0bd8613045a10d41bb86bb0c4a19e433e80a7095e20341d2831707ea20144038c0915da1da20dcc4d5086a010c23e854b0cf905ee00786910d2e207c40383a308f9042600786a5192a1a441fa881f07362032083c81d0b9e01bc02f817b078e206c3ce8107103e1a44527842f02121d3c1ba834f068e08b440e82cf0a12173c3ce87df06462c5c39781af0dde1534614835682f71e7428b83470fbd041e007879d068e05ec03fc7df0a2e203202fc81d1036003c40481050b9e207c02181cd00be01fc1f1810713ae068424f851906c20d7c0d28273015d068610a82a300f60982083c81b101220740078105103e173c0e6805f00fe041c11682cf000e1f7c1a08805060a010c3ce84f3137e1554223855f06ee1d1c39a878f181618d40d084110372073c5da83d70a9a1f142d9833504a22c320dcc2d704560ae412a820704dd06862aa870d000e244c506851b0ad208ac108410787c6010c24484db048e13e41d089d680bf207440d85cf039a003c082881f0086001c3ef879d009a1224143847d06ee0f4c16b82e70b5206844db881519ae16dc02f8aa313ad017e244839f09ca13bc1bb89cf0a6101362e7800700bd007611785c3003a09644f18c450e421c4437a831d1aee001c1eb89bd030a074c02b804d020d03c62888548805703ec2a2400f801e202400387df037220141a48801045e20742e180f10f3a15d42c4802b17320fec10686950d26289c10885ae841b03c435241b9801e202400383410fbd066e28784ef1846207a0c4c377070a1b3440f40f1801e202400387df01e20dbc1a48801060a20743ce819b0b861a8c2ba8135031208341618231169903c60078809000e1f7c3548a550d0e1a543498acb08c6158401483410e1e03c440280d5066608bc098419b86822012098c3491001003e40e879d001e0d1419e8347100220143ef81310a2e0e72089c3750e9e157204dc60b0919003e40e881f001e1e741a2833d068e200440287df013626cc06f88070c4a00f41d1896f1526206c0a0827b16ea189c316811319e21b344eb850f08ba152416481b90ad1044e40e88051366170c3ef879d08260e24089400f903a10cc1a2833d100220140cd89b3100e18940074113822635da11fc2cd03bd07361b781c28323125424b8b59055215ba0b1c241148611ba094c08302fd00f60068121007a04a40e68163075a12441d58190839b05ec02186d1001e0f1c32981cd09221b2c2878c85101a201c3ce8b5918822bb45bb856e839b194c058823f101a201c3ce8b5918822bb42b7412980861b4400781210252058c1d68491075602c40c8823f043e073211fcc850a1e136a0e6c807063215b20c8c0430da20e8400781e9060e0f4410d8015064613ec26d41638da2137a094c6d106ee137a01ec4d5001a1b441e38653136600f40b181290091058e312822f0496194c20d805504fa03645f982ad0ade19fc23380b1096104a601e80dd0b8626cc26a800d0da2194c094403d807a2c92094c625045e0f1c09489e306660ddc0c882b707d21b2c2b981af0a1e0d62094c22f1afa1a2c18d859f02522fcc12c82ad0a8215bc20680ff1ab104a6117868b0b3e0c6c3468d7d04a6148c07f84d11aee065411f40498b8608bc5cf8257016a095401b804905e20f14653873a801b164c4868271001a06e40e581cd1142070440f85cf0fb60a9c34a81bd0c2a058c44588ef169a30240948b5d0b0e095c654825b0552155a153c5cf0fb60abc30a82a6855f22843ed816311161a5c4778b170e5e37c411680fd0dde30d45fe4271921a0b8441e836d114210d42e787db11de2c5c28b88c704e2207c19e849d10e623e4157802e8807087430a837313bd09c6170883d067a100c439400d845a09c4006854d08c2117c3528685097e) (ReplayFast.packedGroup 6 0x10c00641298d860032082c3b30019040e368800c81c310bc22740cd8baa065a034cb3d00d1032e2748182818b0c2424740c389d20eba04cc601013102de2e781b88033041400c40ab80322252050cc011049021e1588b0880e701cc007407b92e6003202fc4f90019016e34e8b9f07221aea010c2e9009900666ea83c700321fcc47680871062008400b805b001e000c29d81e7030e2f6c03d405b91da008400b80190fe61f0c05f8d3a8043021c41880a1001a016c007800309120dc42268371038e391c6cf837706c205045108169004232843948d370995016e043883100321fcc050800d0f86000c244805b10fe288c1b386130c0e2dc4055805e80b7000c24482cb0482030c3d3849f076e016c03e83c104ea34f2043c37f003323b405b8017088a00645ed887e8033000c1e3853b002e00641af80c51a8e021c18140c5802e1f0c0078371017e06fc433833f138e20c2043c4dd03310066050800d0f860ddc24f83b3076a0edc0588867017e003c0cc824103d601dc28184dd010e1a9418187a70d0e04a400c856d106102de00180a1001a12240ac800f016e21fc0cc80c306ee127c49a82a300ee032c27e841f04bd030e120819918ae2a141b087a70a0e052c13a40b780060284006848906ce24d41b387c306fa0de41bd88670e52328469b856917f6040a050cd0b078e2abc35780030db2194c29e80a11bca21fa050c0170006122400686911512005c0018489001a0afc00b8121016e003c0018489001a1f0c0ad83850142219a05bc1990a0613742b8842a8143054408140978912003203dc48710fd00d6277800c805b10d42e2401f91da01ec1a3804b001a025c444802d121233b400f8d43048e13e415181f1095e0614299813d09fa034414c8364803f01ec016890919da007c04b8889068e012c006889f12c60d0443880350cca26fc1bb83b5093e367c0078077099a092201ac247006a027e31289b2806b027c05089bf19ae1b141bb83ff1b3e128c007402d92c6007c04b8889068e012c006807b113e0d241a088710ca6033401a89b30c4a00b461d853b097a231410186c506ee0edc24f85351b3e018c273843d001e128428384a2805b025c4448963003e16f41a3804b001a01ec32980cd002218041a0887113661894016835f0d9a09cc14c850509de031447b80630e3e2312016c89f0b7a1804025800d06ee127c54c823106e2202c007807d00b6031200fc07b068e012c061802d001a24246a1801f19d900b60618347012e222403d889f06920d0443887d70ca60334008802d017e003a016c04b001a18041658189016e075c03e85f9055600b424f824300b60fc404584210065030e1a3804b001a025c444807b113e258c1a0887112ee08c41b8800f0482202c03e80c3019a14ec0e484cd0456058a061c04319da26fc0a983b5099a05d204bc3471802227a040c909013e00346a184af09261a0406c804280f70d1c025800d0692258c04b8237018609cc03d826101020a8c06489090b9635b40704081893e02041b040e1868e03163568c9504620fbc019880a81030c540578247034a19ac366407b868e012c00680c304f609cc11b8963018a0d8403d80af02aa055c405808115ed01ee03a807b1016131417f40c580960034061829504f6227c1bb849f058a0d7403a8077018a01ec405800f15ee03841188137001a367c54c8d4309f201b2061c35f0516030c14e423784ee0e5c175828b0187030c24f4097868e025c44f42318096227c00683710596003a0bfc17f001d08ae2388506841b23b410686ad0b0a2952106c371041908961a387fc841b0d1c44f402f886a00ba105c6a50b0a131a103c33d113d07b619e887083af140c26e8af683a7138c294806c83731744462405180a210741bb83f283670b041d380ae834f0e3c525419b90ce21a424e87e48313079c0b1417b8ca610d40258d4282db1a0433e80d90415051e1fd83fd0acd019e00a800b002610ac5a783ed00cd02de05b83470f6902de6ea87a71016048415f800d0eae112c22b83ed08aa134c2e782cf045a0d043db80b7043e085c22883f50b0e1e0c0b68ceb0422088c126822f014a0f9c312865d00d502de2e783c306aa005c3008489048e0a8c169402d805a2a94006402d814200b427080b682530bcc146406f80de227a074c591106230ec41540b7893e30aa037c1d7104d012e557889e805b192c28c4025863214943be87190abe05142f98c12800b1f84016800d00de208c1a6883b031e1a4400281c1190a18ac6018c29154a08b407e86130df21c7402580f7028e0092002c18f0d22003c41886a50e5e180430a88b1060e135414e8265016e001441240b78d220c641c78c130d36051438e80fc80df0cf402cc17b104d012e0e087a1025604bc07480b700960162016c7e10312209c0378129104a066c0c488271806003c34b86a50c0222c401686d109aa0f741d582d902e9066e0c48827067a208c09488251806003c18c86970d4a1a5c30088b1005a13541bb849107be1212094c7e112de0504094800f004b20c40e080eb02ca131c051802482532a4c139827704f625bc1d18d4718ae13245a7878d087604a2037c83b0f42066c00788310c2a359435281bd19d61cbc11682cf104a03b42d78431043201bc2c8419b846e300c2c881b3104906260bd87e0830b)) (q (ReplayFast.packedGroup 6 0x5fc0078153029e141c16f807504ee14da141c151032d09c657d818884c708dc257825f8a66004c33e4049809226ca128c6910a26059a11fc3e90a3e19f211bc6250505052e084802d07d20bec0a54211830e06620fdc18303a60bdc05781c907d1078611385ae80a3029c028414b89b2052c057402199421aa43568a550d26118c010858a83a705a40c54183830612ea0c5c14b06c105de03b80ae8037170c1178211003605dc206859f0d1615f462e41778ebe1d9462287170621059e21784b882b30a64025410d89ca061c0864143881a284a06fc043032d01d603a847104c1012e0218103032d00a622f85c0802b004c33c85270cf5004e6a080098096025c0648097054e11c43008009159a086c00988d3112d004e014809701be004c005c189030e11e2004c0290952025c00580150cfe002418684790532061c0c44009843618040a18931005212a404b867f05a2002404582230b9e110c10d414380521804254809701aa07ec085c187051903564698826802b002c10d80290c02029c2f0801511a60bba04cc159032d005633880138052025c009400b801200a4254809708e2298408585b50ce2029c2f08b4f0016004e06f817707d1002e2ba84710016004c00a87570c020a1c27489c5042e087c2c486a5045a02641fd8a730d2a28342d7812d01aa11cc036410b802a004c00583eb0aa212a433f843709aa13a41434029812e002401485b90b9a173c021810b105500a623881e108b229cc10d85e90012059c04b804b019222f445d8a03141a180401489c513be074c4a3402987f600a404b80c9117a12cc3dc8219051a143c26880d50b5e1ba434a82c90e361aac0c58369028507860b3809708e2012c153898882cf025c0b383f50005059e3008bc90005032601a81a48013180411b8ced02ce0024462889f06de23b41fa8cc4801312a40bd8471046e2bdc2fc8d4103c2093c4388167113e33b40d2818703f620ec62184a9014e19fc0d2819701160af42348251051e0024064840704e907864448601046e33b40b3889f06de249a0b3c23719da07840e988c50aea059c1a2883a846f350427d804b0519078621a804b03a6037c14a883b03c2373c67641e18c0213ec27e81d903120d8434881e082ef10d428a828b08f5037e025829503a611241bb84350006012c14a81d30c020cf41a383db1a82054414c815b0162037c3f08823104a0c642ba850b0b55037e6a0804b086a0d1c19e8003052a074c1e3847101be086c15381768403066c1178a1f065d05de539801500ee0d0a06fc4710ca608040bb8a7302e630543f387ad01bd0806138887083a7350421a804b08e2074c19e825f026207be2a880a483a7074c21a804b046e065c19b825e83a710d402584a9014e19fc6a082628097012c1a2833d0bf2189423881d316662d3c4d982ac83c3078444441d38cca000c0ec804b068e0d1419e83c70cce19a433286250c020ab40c980eb154a04f423d81ef141a21a40e98d73098d07be55280eb13660fa40a8882506d610620c9c42913661f92025c1ef0682199c2fc86650c4a11c40c9896315ee012c43884fb027a010c0ef80cb045e01b446283f709ca102c47b419383de0d241a085f90c4a11c4156819303b22ccc4d98b4e832707bc33283490682199c238860114e613ec27e823f040204f40ef819300d90ab630082ac847f199c332860106d60dc443a819306c208fc03641ef8bf219942388601050e076400181ef0fd203ac67541ef8c0207ba141c9b30085064e31284e509d2000c55280430506364c0c989b30b7621820c9c833032620aa156caa500850a9e27d81a48533058c0ad80ae852b1784254843512bd042e08581a5032e14340d5833a851b025c0d2428b827a0622143c42b162909d625480a7087d09c64448c15107509be462883b09fe1ff212fc1030086097c1318aa30cfe069427d85070a19098e021810304c5097e021810304be2a8c131c47902c6065a12fc0a70086040c1118653078e065c0d2837702a213ec0018a730a0e00d40b9832f0632319c4404259856a26ec3b441ff814e07fa12ac3f5113e182c2e685890d12246a04ec043013907ae44789df0c16227405384a9149e07aa129c07702fd06ce0ed81e70365057e053815e84a3060c0828242849f04140cb401184ee00440a98364849b04140064249829e1ed2123c625031109060a7847e846f05240d280a5006a1052118c1e700cb0194255822b80ee0342092c1250849080e20482131ae2225a0fec1db015d06760f381d90a65055e1bb815702d2067442e887500da0c642718a17112d07ee17c8dea83f3086c24941f1827a065a0f5c097008619da0aec15d03f107a60ae81fc82eb05740fd400f82ea003a0bcc179001d076e0ed800e83cf07ac00741e389ba003a0ecc503001d075e0ec800e80ef01dc007407d80fa003a0e4c1e9001d06fe0f1800e80f301e400740838106003a0a9c153001d05be0b7800e82e305c4007414b8296003a0a7c14f001d06e6357853c807f1abc01f400d8d9a00320d2c6c500190666364800c832f1b1c00641898d9600320c3c50500190616219800c829305240064183876a00320b4c3b70019058e1d6800c82b70eac0064159877200320abc3bb0019055629c800c82a30e8c00641418752003209ec647001904de31f800c8087) (ReplayFast.packedGroup 6 0x173412589650fd21ec416e86131406225c01a8c090e5e0a0425f81990b5a02b4346833f06ee081419784ce8153086c10a813d162a017c0ce81fd0a6502660558057913e182c2e380ce8083092c4b240238046185402b80d48047015c04c8057104e008c0558041012e0e4c2c8404182620dc43d080bf1b0a164441584e9095202a408682c10d5a1804065867d006a017c09b813d00822d3c0ef8e2708d603ca02bc0c3004602ac003810107261fec3fe809701ce063402b40e7818602ac003810100460e4c3fd83711b0a16542548097006a138c03681af0216367202bc3710b9e361400387990a9e283450186a90d5a039c07783fb0b0e1a5434b8693069616bc3f386f70246391c02b819b04ae093c11480428203030c0118101012e0e4c035410b86ee0662080c0ab0186008c1b881010b9e0e4c00b810b09d212a4054810d0aea1ab430086150582124c312813d03be166c03180af081210e401889a0821b010c4bb815e82170dc42e78d850f7206343548697024608ca080c01f041a100a065c4a90152032c09e84928187008c06187e9015603ac051889d012e283444b80350f62145c44784e30146227450688970f62145c44784a900da06bc57e812a8187008c44f87b10156030c04b889d0786182c12a814d111e0404085848b0956182c44f85cf0f62300c43a8183192a1a941168663015e0fec34a8181047104062e78a0d01ce0402085c2bd112e223c274889f0b9e300c43a8183192a1a941f783fb06961d1c2068b250426043471340c3804602ac44f85cf0f62042c0618897141a039c50183f50806223c09f84e9113a12a407980a90a5e047c0ef40c3806a139429881df018604f4064410b804602ac44f85cf0f62042c44b8a0d01ce280c1f783f50806223c274813f113a004c25480a9092604f402180411c4d02a6054828c827f173c080410b857a00d405580c3046e0322061c023113a0f0c12a8c03029a223c43a80c303060a3c0cc40f389d20792033c5cb0399008e0338023013301643f040238132008c0c680f281f3001c05540f38046026407980970c2a173c10e80ab1262010c07c888f0952029c33f82d1056503ce44e80d1843a0f0a04cc0670046026405580070f3203cc06881af03b6079c05782a503061f9c1b383d507b20df4173827881e7001c07987fb012e07640f1842b026e03242a78a0307ea1654254810b03f103ce003860b14461f9c15f807703ce05fc003860b14461f9c2e781d903c610ac079841b04ee06b426740f38b9e0a7c3f640998046019c07980ab012e1fa43d8813f02ae03440ed81e7015e04f40c188750192026444b84cf06320a220abc7e90f62145a09fc7e9012e07640f18013050e04dc064889714060fd444784a90926061c0ab8188823f017c09e81f90926085458a40f380460abc44e40d1855a0c8a067c1130d59008e03380228117001c3fe406783aa375405581d502f604b404580cf09d2019c00b88b101a1019e04b84a900da14b40c3805f03c6004c03381370925034609685c70682208c0508183057e074c0318077095603cc14880d0819f022c0bd81d510560fd41678c09023e033c300813f014104c61a08822819f0fd42e68c070b1e033c2c4411f87ea30242e68017116227fc13f82e5019f30fc01385790ac61cac110408b83aa05ec096808b012e033c27484a90a5a01b400981870582124c09e8063045602ba067c0cf043e085c1a0811f0c02161c09f813110b60d9c52a4131812e08dc06486130c0e364c228411f826221842dd8a23023e216a098c237144604c443c87ad057104c604b811f057e036425782a30cfd033e0988601019e07bc119c34110c107be2e78d88827f025c08f82bf01b212bc1518680819f08dc067813f180221e209fc5cf064a0fd42c6868b17c20ae2067c097023e0afc06c80ce8263271408f8131144621e2098c5cf0509047e02180970306004412783e3057e090c09883a103dd022e0bd81d5025a005c305808b068208cc08f817f00ee0afc09f411f8682182c2e781d903c62ccc08f813f90b6318c12e411f868213a409681830022074c120847f00c6115c0b8813f0066047c1f7803509ae280410942338836173c0d6c2e90c16198c32e8c95045a1a941fd86870d2a0c9c2af87750f12126431d8cd107f103ce1a084e9025a060c0e98063015e04fc03b80f3001e2b9c35280350d0e06b4006408b8c160ba42e781210bce0d0416287b910c2288c43c818303a6004432e8243015e1894058808b045e08cc00e80cd0706160a162c60b0b9e0a7a15fc18303a602ba0eac17b104e0afc0a680ab0c2a04b4162809703aa223c27484a90a5a07640f18013162a04dc498815e858b0f0c44e42bf904e05ec09680ab055e227404b82bf09d212a41a0852d00da21740098187046e124a15fc88f07ea209c2e787b101350af61a0885c85730fd42e7809a856f1a2425b813505850abe05581c38c16070c35642ad82fe05de0c181d302ed070e2e7860b02273254352822d07f61a5434b811282f7007c44f883b038605ec15782ad00050abe0e1817b025a13a4254852d03b2078c0098af7026e373c0af42ad803e20ec153c21d0c2a231405b828483870dbc48485cb03850a56166828f82d202ba0acc10303fe0562146c18701950a2e0a8835e84ef0414155407580ee))) (q (q (ReplayFast.packedGroup 6 0xd40e383710a9a36146508c9b0b6500861bb8c0110b61eb40108237079609c202ec0ab180206340358d9f006a216c2e78c0b059e37a411b809b07ea065c0d2850f035615242a383bd0376126c1528132809737a448985a506360c7436f851a806b0afc151807480673754011402d800e00240558653005a1e8407488b10fc2208c41d8091017e171c0508bc903060afc00883ef03a6018c03b8033001e053c3c6402d801202ac005c2e90b96019c61d860b00460b3c70c822d0d4a06f40db865d0696157c37b80cd056a15a40e78549032a2e0a004c0ab0f6201bc44f882710ba173c601808d10ea0b3c0c184ed06c6156409f888f002e08dc0cb823706ee05a416080af095a07fc33e89e30c0231fa003c007068a002c0038009005a00d419e8822806b001c0c280350c2a09ac4128151033100d6287803510662b24418402d805a002c004804b067a001a025c007030a01740cc800701a2143c01a805f00ba1854498804a80bf173c43788f501fe13443448c0480bb034430a818502c60a640fa805d1262005c257804308f2097a02ec163028205441bb80d1006a017423c888710de382447a405d828200d4094837701a208742e786151262339c602805d02b210540528223092e2464430405d90de285c47a4009801600b40038185001201742c884d500be01a40c4813d00f101a6003818506ee05440a08299104a208c0fa84af063214cc036825f0026010c34080d9142e138c419405f80be001a02ec00700d2182c2e3818500ba019404085db104901a6003805f0c1606141bb815102820a6441288230632285c419800305ba20ac271811080bf06142878187006a0bdc419805f00ca1274418405f86ee050463688228013002c016800700d20cf40038185001206640c2818700be0bdc1f4847b0a3e023c437813d092607e410a8b32811f06140c382f707d211ec15281af00ca173c0c28003002e03ac11b823f094a0f92040c18507d2060c23d40098242001c0c2837702c60a6417b81f50012020443784af011e097c03685330086004c340800301b203ac2718200811f12bc02f8129074207e45994081853207d4058816305ee05441bb85cf030a0f1c0408de904c6023c443408186ee173c6f48081011f0c646208aed0ade2f142b64009800e07d40c283c700ee05cc00b8237095e124c004817e80bb061402e4069805a002c003818500d2028c00140818a1e00d4636888080d3182c2e78007030a0f1c06780028017002c00380691835019608483e88017001c00583470fc1002e0058065005a173c201400b80ca001c0408069021206141f480d10ff608dc0054081800e18540a8806904d61f9a034c347000d0196003806900ca0d1c3f3836b0d2e1f840c289d90ff608dc26a808108f6056c0c4823f00be086c10a8cd4810313540c283e902c6020414c4069805a001c1e3842900ca06140018109078e023c1f4834709aa1f9c00b869700d1023e0328185000604241e3816305320bdc1a387e70d2e01a400b8237010312bc1d081f904be017c66a40698b9e182c08989d880bb0b4417b865d030e091a016c05d000e20ec034808106e6185410e88ed030a176c4448151011e00b40548630811f24242e589de8103017441d88ed00d204840038185067a21c403288890bb618043058d6d09aa0204045c4a90d0219f404f80a68103001c26a818504de0204245829902da01e623d83e880cb06140a8818308f60192034c225000d017600381ed0116001c0848185000620ec1a387fd054e106c04b88f701fe0174484806911120c6470482d506ee010c00583e880d306140a8814a80bb061400188f701fe18543eb83c70b96312c03c88891c120e2c1c68b9900ba01a203cc109030a05440cc828b05060fa40c3805f0576052457b80af03c601e40bf408b800e07b40118007030a00ac44483190116023c04bc035030a138c08882990331023e41d80230fae231400381850a2e000a045c00711ee04240c28a1706ee01961f4821105ed00ae0a881fa8047007c3fe40078132375401180990156001c015809705360d243fe860b05ba288c2ca87e700ca04141c9818b057e0bcc1184065800e1e643f280bf00c900ae1a4833f0156001c3cc87e5011601941b880bf1b0a1ab414d85950c0200aa032c0070f321f9412580650536025407d87e7057e079c03b808f04c2165430082dc80cb001c3058c0105ba1f9c2ca82bf03ce06a4032409981320cfc0114099815603543f4809908ca035401180990fd2227c05587b10192025c14d85c701cf0b3c30a872f17920d5411686a507fa086434a85ae8193026406a87e910ba02ac064888f0c2a039c44b86151592143c0cc83770239039e01a84e301ce02a4135887481cf079c19440c9913e02b61fa85cd0c2a2f22054c03501920a540cc40998156026401180ad012e02a414d40d58082008a056c0ab0132008c056889d0196223c254802b0692004c10d82150fd22c54075805f141a14bc27188968197092c1fa80cb0fd203ac26340cb913e17341fa8a030f62048409382dd097e131c60484ed0c0e184c34680ef14ce150c2af8205085902b605580990153008c02087e9014703ac0514099804602a404b8099053502a60118099113a0bf4056888f0bc212a4015867f002602a2061c33f10b902b605583f5113e) (ReplayFast.packedGroup 6 0x11b413a8437112e011c20484b304b6095c528868f0552082419582348037173c1b184ed0b620fbc2ac80070d2200d453381610d1e006c10482570526167a00dc6e90b5e1c0c164851d003500d65068b4d0b5e157c0b540318012001c00c84a7006a209c0558aa50882180430588750b220bf40658261053a1274447803104e609ec44b84a90bc211b401f867a806b02ac00380eb00321ec42e780a3141a2a9403588970c0e184c58b85170e5e2d34263888f0aee157c2d783ef0ebe286c2364033862e0c3a016c17f02f201f4124402b8c4a050a002c02b000a01fc015c0070d22164400c8009104e0d24015841b07ea3614278833f0196280c42e8c09112e03f40d3874f06e900ae00380190692129c0dc87b1111e030c0038009154a00ac16786010c0e072c128855f079a15ac571402b800e0024552854d0c02122c0294027868a227a011caa5000d008634786b5065d00761928050801f0e3c57682e30d361da2006ca4f000d00266a58007800e0024010800d001e173c01181c1189e009c30580a314120072014c5cf0c5607042a48c03189e27d458e812b0f8a0074309849b0eea1bec38c807102ca036c682402780d6040c00580028047001c007800d0012009c01483c70b9e182c0678be9004621fa014c00900520084003800f001a0024013803d002d003e010800f001a23b42e5860b0fae1232011c033057d003e476800f001a008400480271212040c19e887109aa04840038a0b02fa231447b802d00460fa40158ced006a05740608260806b067c0cc402b82aa0662011c37702a23054444400f804e2424004810309aa003c1f481d7039207c4057400f89aa0a641ee8077004600ac00784fd19d900ae14c83dd04a5008e14c807704c100860048027004600ac01083470f32300c3f380410ff600d43f9404182a20f1c08180df067a065c31281928057009c00483c7004200ac1a3860b0046173c06787f28057009c01180210b9e00240358103068e00ac01487990fce037401687ed01a6000a010c021001100d62e78106806702e40e48074805b010c26a8158804f009c068800c804f009c046800c80530f1c19e8172804f242401380090206010c1418d651111009e6e7800d800e00240068005868a0012010c3c7085100361a38009801a375400480270536008400680290c2a02ac35687e9022a030c30a87b10d4a02b4342888f01ce178425f85b907de080c04e8405084e08f418580af06be068c1b2402980820022013c00d11b6009c010800d0fd21ec42e380e70155009e1a48008804300346ea889e801b003407c800d0012001c0108023015600a430086070c260a6c07d8c01004e00b41a487e702ee0982016c1c706e2283c2a68ca10791009e1fa8d8518de27dc25f8c0906e2009c25b8c770aa900a601180ab05360d2416782dd180206f4356822d0fce0dc415f8035016206bc0634021801a001c00483490f32182c05582cf18021ab435281bd045a0cfc0db87e706e21a1c2af87e5057e07cc0d480750042155a006c0090052001c004824b015600b400681c101d60bb2006c89f01560a6c00685b5067e16e4189885d0086223c1018044801b02ac17e829b0f62033c167872f045a180419f8261053a217403b8265057e21d434b83190a5600cc00684b31592280c2888146801b223c18c8697113e225c00685750a0212d42af855d0ebe1e2438e840d028a284c275835a8067227c055822d059e04843d8841b07ea31bc4fb828109e2302450184510b02157c44b82050ebe0ccc65d8411024900b60518056805301043f44021835e0b6a006c043063d00260048059001203e4006401d837a1534116802919290036004800700de02ac005c1c10a9a08b40758a0b01460b3c5a68ba70b65002600e80090fc20d0441380070f4206bc411809118022094016800d01620dc46cf857b07b100260048021003a001c0d780ab1baa00cc00585cf00d630042a685490916143c1a081750f321f9c15f801101360414126827706c201dc1f781990cca05bc0a7815308ee3192006c1bf057d0026004801d0156001c6ea8023001601ac1a681af0b9e15342458c01059e3754006802d10b61eb404d83ef07ea21e409d8139087e10e429f80a6805b0afc42281e8801b08b405881bf06e232846c285b28013001c0068008803b007401683410fc100b600e80210156001c016800b031a300403583410f321f9c0268371006900b600e803300430d043f4401d8042003405580070a76194c02e80ab000e194c00e87a910e20634026837106ce00d442d401d9baa194c01185cf046e300401680350f5a013404d83fd07ea00741bb83cb00f6152200ec8790f5a08dc605804b11020c7c00e8d7700360b5c3e280b2805b0dc409189ab17c1003605580070f6201bc44f882710ba14ec2e782370ca602346018875059e026c2768363045a0fd4447800d136608bc01684eb06ee1e2c3c4835f0dca31141328482805b278c02f89aa801b060c0168169048a0032016c2c1015e12b40d0802c80bf13b44f1868d0636130430185af01e2006a016c89f0b9e1ec41f180a7162a19ec2798601173216ba010c007001202ac016806b004201763d08823012202544128035059e071c1b88d9f045a153465083d918c20e0405e8568804301ac0558033031a0b3c116805d0042)) (q (ReplayFast.packedGroup 6 0x140018007154a08b40058613001d002e0038691000600243548aa5045a0dd4309874b0e8200842b040058006001c34885cf0c16276408b8be5173206f407a802f16b60e3c3bc4001800a092c00380190006006c000806f0016129a000c01b000a000c000800d0016003419e8003000e00142e78aa50f32026c2c380d309da0d8c348842f0c26181c3548be7002e1f92006c007000a173c55286130c0e1a443548be7003200340098037007602240498257038a161c39d8c090abd004e0028003000e173c55286130c0e1a443548be700320024069802504a2059c1c380fd163e1d3c02d8374801b0cf4009800480030cf400d87fd00021f5c438801f001a0dac00e401f81d6001c348820a803b001c07582cf000a1a440048b17013612342768b31169a08b407e85770b0e1a342d78737044e083c13682b1079d000600386910d520cf4001801b0ffa21c4002824b00461f5c329801f0b7a000405b80070476007447b4023800a006c3fe87d7121235b42e5848c803b001c5ef801d1111007e011801f0c26181c00280070d2200640048b170e5e13045a680fd0d1a15542d7874f05ea0dd41a9826705c6278c3b44023803e001c0028691004615e410b831b16ad008e07280ed0c26181c00180070d2232a42d780218a26038200fc48d0009006e002824b0006001c348801902420d1c03787b1113e2f9c2e78aa50d52181c309836301a6026c2768587085e005c15e4005800e1a440018be70009005e00a8b4d09821a342d089e103c20cca00ac003000e19bc6728513157a16ca009c003000e1a4421786a9154a184c3038be7003200240b9801306ea29b400740138006001c00c874b0e9a15843938513185202ec0e84003800623b40018009003e004c0018871000e006400182068027004c00187fd0046001c00c8003113e0024300860b1ada100426a80150116231200ac0030fae145a009c0031076001c00c8003004d00461a380aa8007004400180aa8023001c5528013000e006401080150036002430580170d2200ac6f8812d0f620094008802d03c6076458a83e3048211fc59584170f6a05c444783ef0d3100962e7821f0b02161c15b85b101ae130a010c013000e006443a86070d2200ac6f8801502421ec42e7801b004200942ba8b2b026a0c843858034804b00ac2e780070032004c3d886910042016c00a860b0c0e37c415e800705c6043c6d98009000e2f7c17183bf1831008610f85810b0e0c841614015800e2a9400380190026009400d8015007a005c004860100422174008802d03c6076414382ab08fe0ec40b882c104c10086003802b0032004c3d884a7059e00c42c383f5007a002402480208063173c58b82b7176216c2010c013000e006401587b1094e173c58b82cf0062223c300801b002a0d3c01e801700120fbc2c3846d03d6225c1ba80210e9100c602a811b0ab10096009801b002a00f400b800903ce009410a821b050e054c23a40258012006c0398015007a005c1508273053900560038013094e00ac2e78b1700321ec400d88750d3a0b3c00a8017004a00c419181e303b21a941168a4f0e5e145c14385b1111e15fc2c3805b006600d401f8a670b5e1b9434783511362148428e85530072013c39f812e80671ec40538339065a101444b8223081231d405a8a968063001c5528013000e006401587b1094e173c58b82cf035e00c4447801b00e60a940128015002e21d434e80090c02181c0198575064216c42c3803f0b5e1b9465084b50d1e0d444d885210a3a154c01c8d56807f001c34e85cf045222cc5ae80b5096a2db42b240338952029c0d940318ab203944f94025800e004c253802b0b9e0b3c00c88750d3a2c5c3d8801b001226b45ef82e3004a03dc1138086802b001c00c802b003600240e14013802600f400b80070036042400484d5086a0fa40198377095e366451e86250a1e097a009c347007a001c348802b1be2006c084800904960064191801700261a9411684d5086a01941bb8d990c4a005433e848b095212bc06c83a502e600c45768769096a30242bf850080631f9c27f8878805f00240da8009000e1ccc13485608057001c00c802b104e0cfc003802b0036002400c88270692129c01e82cf0d220bf426786a50c020a7413082650106009443a802f03b20c02012c10f004a13dc60c402f85d60a741398073005900ae00d8009000e0064084803d0b22135421a833d068a0fa40b98377059e366451e86250a1e097c24584a9095e20ac01985cd07ea2094604842317be166412c4025852e31044d6810f05c603dc012401b8056006c001c003086a0464003402b8036002400380310056173c01e801709aa10d419e8aa50c02184c1b1802f0f321f9404587ed09da1562017c02b0b9e001c01e8363154a184c303869101d62cf424e872f169a27dc2bb803516de35bc0d88b668057001c00c8429007e106c003801b001203ac55286010c16181c3098591093a2d3426a843509520314419855f0cfa00bc3af802a807f00c400d83450fc220ac07589f680630d1c00d40218e8e0b1c25980070e8e1b9420785790636089c0108c74803700c4003801912ca006c01eccfd000d006e0038017154a02ac00386910032173c3548c0306c6184c303803102421ec427685590b62223c1f7857f0b0e13a4254801b014e) (q (ReplayFast.packedGroup 2 0x293c2e7803d0d22000400481c10052313c2a68b8d185210bc07185af042e064400a4005800202ac19e8001001e219c0ee8001001a04840018007031e021447287c3078e00242e78005001608bc1ce89b304fa106c319856f16ee13c428786b700c1002e1e380010f86002a007c00111d9003600081f68017) (ReplayFast.packedGroup 1 0x1e000400c80068003000c000801080070004055800700021fcc55286070c2607740018007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295020 : (runProg 6 (evenMask 217) (s2295020,get4 s2295020 0) p2295020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h33 h44 h46 h50 h59 h62 h64 h90 h92 h122 h188
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u82 := (R u122 (R u92 (R u90 Z1329 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2295020 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3960,(R u1 Z5 1),(R u1 Z5 1)⟩,Z810,Z1751,Z2753⟩,⟨⟨Z292,Z4057,Z292,Z292⟩,Z1067,(R u37 (R u7 Z1974 7) 37),Z2911⟩,⟨⟨Z509,Z4152,Z509,Z509⟩,Z1221,(R (R Z2325 u105 105) u125 125),Z3384⟩,⟨Z705,Z1558,(R u50 Z2548 50),Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3980,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z885 u26 26),Z1831,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u71 Z321 71),Z4078,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1127 u82 82) u94 94),Z2050,(R u57 Z3124 57)⟩,⟨Z546,(R u57 Z1254 57),Z2398,Z3470⟩,⟨(R u71 Z742 71),Z1582,(R (R Z2619 u59 59) u179 179),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4001,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R u37 Z1873 37),Z2836⟩,⟨⟨(R u71 Z362 71),Z4109,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1165 71),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3245⟩,⟨Z599,(R u92 (R u90 Z1423 90) 92),Z2432,Z3557⟩,⟨Z771,Z1602,Z2655,Z3920⟩⟩,⟨⟨⟨Z182,Z4038,Z182,Z182⟩,(R u92 Z1014 92),(R u37 Z1908 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z4130,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,Z1195,(R (R Z2222 u105 105) u123 123),Z3318⟩,⟨Z658,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2475,Z3645⟩,⟨Z794,Z1642,Z2692,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3965,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z825 1),Z1765,(R u62 Z2762 62)⟩,⟨⟨(R u7 Z303 7),(R Z4062 u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1080,(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z519,(R Z4162 u124 124),Z519,Z519⟩,Z1226,(R (R Z2378 u106 106) u126 126),Z3390⟩,⟨(R u7 Z714 7),Z1563,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3986,(R u1 Z44 1),(R u1 Z44 1)⟩,Z921,(R (R Z1844 u44 44) u164 164),Z2808⟩,⟨⟨(R u71 Z330 71),(R Z4086 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),Z2054,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z557,Z1353,Z2407,Z3475⟩,⟨(R u71 Z749 71),Z1586,(R (R Z2641 u113 113) u123 123),Z3905⟩⟩,⟨⟨⟨Z155,Z4006,Z155,Z155⟩,Z969,(R u101 Z1889 101),Z2843⟩,⟨⟨(R u71 Z366 71),(R Z4114 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),Z2170,(R (R Z3260 u123 123) u125 125)⟩,⟨Z626,(R u92 (R u90 Z1434 90) 92),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3601⟩,⟨Z775,Z1608,(R u50 Z2659 50),Z3924⟩⟩,⟨⟨⟨Z188,Z4042,Z188,Z188⟩,(R Z1044 u5 5),(R u101 Z1935 101),Z2889⟩,⟨⟨Z451,(R Z4135 u106 106),Z451,Z451⟩,Z1200,Z2267,Z3323⟩,⟨(R (R Z676 u46 46) u142 142),(R u62 Z1509 62),Z2482,Z3663⟩,⟨Z798,(R Z1656 u94 94),Z2700,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),(R Z1791 u33 33),(R u62 Z2768 62)⟩,⟨⟨(R u7 Z311 7),Z4068,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1098 u150 150),Z2026,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z531,Z1230,Z2383,Z3424⟩,⟨(R u7 Z722 7),Z1568,Z2594,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,Z1853,Z2817⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,(R u7 Z1145 7),Z2059,Z3225⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2412,Z3519⟩,⟨Z759,Z1591,(R Z2645 u123 123),Z3909⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,Z976,(R u101 Z1895 101),Z2858⟩,⟨⟨Z386,Z4118,Z386,Z386⟩,Z1182,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3299⟩,⟨Z632,Z1448,Z2463,Z3608⟩,⟨Z779,(R (R Z1627 u28 28) u160 160),(R u50 Z2663 50),Z3930⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4047 u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1050,(R u101 Z1939 101),Z2898⟩,⟨⟨(R Z461 u26 26),Z4140,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1206,(R (R Z2275 u106 106) u124 124),Z3328⟩,⟨Z687,(R u62 Z1516 62),Z2486,Z3670⟩,⟨Z802,Z1723,(R u37 Z2714 37),Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z3975,Z35,Z35⟩,(R u50 Z871 50),Z1817,Z2783⟩,⟨⟨(R u7 Z316 7),Z4072,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1112,Z2033,(R u57 Z3116 57)⟩,⟨Z540,(R u57 Z1248 57),Z2389,Z3443⟩,⟨(R u71 Z733 71),Z1577,Z2613,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3995,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,Z1866,Z2830⟩,⟨⟨(R u7 Z342 7),Z4104,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1151 u151 151),(R u57 Z2076 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z589 92),(R u92 Z1373 92),Z2420,Z3545⟩,⟨Z765,Z1597,(R u50 Z2649 50),Z3915⟩⟩,⟨⟨⟨Z164,Z4016,Z164,Z164⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1901 101),Z2875⟩,⟨⟨(R u1 Z396 1),Z4124,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1189,(R Z2218 u105 105),(R (R Z3312 u124 124) u126 126)⟩,⟨Z644,(R Z1470 u157 157),Z2470,Z3633⟩,⟨Z787,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2667,(R Z3934 u124 124)⟩⟩,⟨⟨⟨Z288,Z4053,Z288,Z288⟩,Z1056,Z1958,Z2907⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,Z1215,(R (R Z2299 u46 46) u173 173),Z3359⟩,⟨(R (R Z701 u74 74) u94 94),Z1554,(R u57 (R u50 Z2497 50) 57),Z3694⟩,⟨Z806,(R u50 Z1728 50),(R u101 Z2729 101),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3961,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z811,(R (R Z1759 u106 106) u114 114),(R u50 Z2754 50)⟩,⟨⟨Z293,Z4058,Z293,Z293⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1222,Z2359,Z3385⟩,⟨(R u7 Z707 7),Z1559,(R u50 Z2551 50),Z3755⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,Z917,(R (R Z1839 u44 44) u164 164),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u71 Z322 71),Z4080,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1128 u82 82) u94 94),Z2051,(R u62 Z3167 62)⟩,⟨Z547,(R Z1256 u26 26),Z2401,Z3471⟩,⟨(R u71 Z745 71),Z1583,(R (R Z2620 u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4002,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,(R u37 Z1879 37),Z2837⟩,⟨⟨(R u71 Z363 71),Z4110,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1167 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3257⟩,⟨(R Z620 u5 5),(R u92 Z1428 92),Z2435,Z3559⟩,⟨Z772,Z1604,Z2656,(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z185,Z4039,Z185,Z185⟩,(R Z1019 u82 82),(R u37 Z1911 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z441,Z4131,Z441,Z441⟩,Z1196,Z2254,Z3319⟩,⟨Z664,(R (R Z1497 u94 94) u125 125),Z2476,Z3647⟩,⟨Z795,(R u92 Z1649 92),(R (R Z2695 u114 114) u124 124),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z827 1),Z1773,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u7 Z304 7),Z4064,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1087,Z2011,(R u57 Z2927 57)⟩,⟨⟨Z523,Z4164,Z523,Z523⟩,Z1227,(R (R Z2380 u106 106) u126 126),Z3412⟩,⟨(R u7 Z716 7),Z1564,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3987,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,Z1846,Z2811⟩,⟨⟨(R u71 Z331 71),Z4088,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1137 7),Z2055,(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1355,Z2408,Z3488⟩,⟨(R u71 Z751 71),Z1588,(R (R Z2642 u113 113) u123 123),Z3906⟩⟩,⟨⟨⟨Z156,Z4007,Z156,Z156⟩,Z970,(R u101 Z1890 101),Z2847⟩,⟨⟨(R u71 Z368 71),(R Z4115 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),Z2185,(R Z3262 u123 123)⟩,⟨Z628,(R u92 Z1437 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602⟩,⟨Z776,Z1609,(R u50 Z2660 50),Z3925⟩⟩,⟨⟨⟨Z191,Z4043,Z191,Z191⟩,(R Z1046 u5 5),(R u101 Z1936 101),Z2894⟩,⟨⟨Z453,(R Z4136 u106 106),Z453,Z453⟩,Z1201,(R (R Z2270 u106 106) u124 124),Z3324⟩,⟨(R (R Z678 u46 46) u142 142),(R u62 Z1510 62),Z2483,Z3665⟩,⟨Z799,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3971 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z859 u82 82) u89 89) u113 113),Z1799,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u7 Z312 7),Z4069,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1100 u150 150),Z2028,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z532,Z1231,Z2385,Z3425⟩,⟨(R u7 Z723 7),Z1569,Z2600,Z3854⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3991,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,Z935,Z1858,Z2824⟩,⟨⟨(R u7 Z339 7),(R Z4098 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),(R u57 Z2067 57),Z3226⟩,⟨(R u92 Z578 92),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2414,Z3522⟩,⟨Z761,Z1592,(R (R Z2646 u113 113) u123 123),Z3910⟩⟩,⟨⟨⟨Z160,Z4012,Z160,Z160⟩,Z982,(R u101 Z1896 101),Z2859⟩,⟨⟨Z387,Z4119,Z387,Z387⟩,Z1183,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3300⟩,⟨Z635,Z1449,Z2464,Z3609⟩,⟨Z780,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2664,Z3931⟩⟩,⟨⟨⟨Z284,Z4049,Z284,Z284⟩,Z1051,(R u101 Z1940 101),Z2903⟩,⟨⟨Z493,Z4142,Z493,Z493⟩,Z1209,Z2276,Z3351⟩,⟨Z693,(R u62 Z1520 62),Z2487,Z3689⟩,⟨Z803,(R u50 Z1724 50),(R u37 Z2716 37),(R Z3951 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,Z876,Z1818,Z2795⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4074,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1123 u82 82) u94 94),Z2034,(R u57 Z3117 57)⟩,⟨Z541,(R u57 Z1250 57),Z2392,Z3446⟩,⟨(R u71 Z736 71),Z1579,(R (R Z2615 u59 59) u179 179),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3996 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z948,Z1867,Z2832⟩,⟨⟨(R u7 Z343 7),(R Z4105 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1158 71),(R u57 Z2080 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z591 92),(R (R Z1393 u89 89) u123 123),Z2424,Z3546⟩,⟨Z768,Z1598,(R u50 Z2650 50),Z3916⟩⟩,⟨⟨⟨Z178,Z4034,Z178,Z178⟩,(R (R Z996 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),Z4125,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1191,(R (R Z2219 u105 105) u123 123),(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z647 u69 69),(R Z1473 u157 157),Z2471,Z3635⟩,⟨Z788,(R u92 Z1637 92),Z2679,Z3937⟩⟩,⟨⟨⟨Z289,Z4054,Z289,Z289⟩,Z1058,(R u37 (R u7 Z1962 7) 37),Z2908⟩,⟨⟨Z499,Z4148,Z499,Z499⟩,Z1217,(R u101 Z2304 101),Z3373⟩,⟨(R Z702 u94 94),Z1555,(R u57 Z2499 57),Z3696⟩,⟨Z807,(R u50 Z1729 50),(R u101 Z2736 101),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z814 1),(R (R Z1762 u106 106) u114 114),(R u62 Z2755 62)⟩,⟨⟨(R Z295 u69 69),Z4060,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z514,(R Z4159 u124 124),Z514,Z514⟩,Z1223,Z2370,Z3386⟩,⟨(R u7 Z710 7),Z1560,(R u50 Z2553 50),Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3983,(R u1 Z42 1),(R u1 Z42 1)⟩,Z918,(R (R Z1842 u44 44) u164 164),Z2806⟩,⟨⟨(R u71 Z327 71),Z4083,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1129,Z2052,(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z548,Z1341,Z2404,Z3472⟩,⟨(R u71 Z746 71),Z1584,Z2626,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4004,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,(R u37 Z1880 37),Z2839⟩,⟨⟨(R u71 Z364 71),(R Z4111 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1169 71),(R (R (R Z2142 u46 46) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z621 u5 5),(R u92 (R u90 Z1431 90) 92),Z2444,Z3560⟩,⟨Z773,Z1605,Z2657,(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z186,Z4040,Z186,Z186⟩,Z1023,(R u101 Z1933 101),Z2887⟩,⟨⟨Z444,(R Z4132 u106 106),Z444,Z444⟩,Z1197,Z2256,Z3321⟩,⟨(R (R Z674 u46 46) u142 142),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2477,Z3651⟩,⟨Z796,(R u92 Z1650 92),(R (R Z2697 u114 114) u124 124),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3968,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z828 1),(R Z1787 u33 33),(R u50 Z2766 50)⟩,⟨⟨(R u7 Z305 7),Z4066,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1091,Z2022,(R u57 Z2928 57)⟩,⟨⟨Z526,(R Z4166 u124 124),Z526,Z526⟩,Z1228,(R (R Z2381 u106 106) u126 126),Z3415⟩,⟨(R u7 Z719 7),Z1565,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3988,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,Z1847,Z2813⟩,⟨⟨(R u71 Z332 71),Z4090,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1139 7),Z2056,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1358,Z2409,Z3495⟩,⟨Z754,Z1589,(R Z2643 u113 113),Z3907⟩⟩,⟨⟨⟨Z157,(R Z4008 u106 106),Z157,Z157⟩,Z971,(R u101 Z1891 101),Z2850⟩,⟨⟨(R u71 Z369 71),Z4116,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),Z2188,(R (R Z3263 u123 123) u125 125)⟩,⟨Z629,(R (R u92 Z1445 92) u124 124),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3603⟩,⟨Z777,Z1614,(R u50 Z2661 50),Z3926⟩⟩,⟨⟨⟨Z247,Z4045,Z247,Z247⟩,(R Z1047 u5 5),(R u101 Z1937 101),Z2895⟩,⟨⟨Z455,(R (R Z4137 u106 106) u124 124),Z455,Z455⟩,Z1202,(R (R Z2272 u106 106) u124 124),Z3325⟩,⟨Z680,Z1514,Z2484,Z3666⟩,⟨Z800,(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3972,(R u65 Z33 65),(R u65 Z33 65)⟩,Z865,Z1813,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u7 Z314 7),(R Z4070 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1105,Z2029,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z535,Z1233,Z2386,Z3427⟩,⟨(R u7 Z725 7),Z1571,Z2606,Z3866⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,Z943,Z1861,Z2827⟩,⟨⟨(R u7 Z340 7),Z4102,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),(R u57 Z2070 57),Z3227⟩,⟨(R u92 Z580 92),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2415,Z3524⟩,⟨Z762,Z1594,Z2647,Z3912⟩⟩,⟨⟨⟨Z161,Z4013,Z161,Z161⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1898 101),Z2862⟩,⟨⟨(R u1 Z389 1),Z4122,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1184,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3310⟩,⟨Z637,Z1450,Z2465,Z3610⟩,⟨Z782,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2665,Z3932⟩⟩,⟨⟨⟨Z285,Z4050,Z285,Z285⟩,Z1053,(R u101 Z1941 101),Z2904⟩,⟨⟨Z494,Z4143,Z494,Z494⟩,Z1210,(R u37 Z2287 37),Z3352⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1521 u26 26),(R u57 (R u50 Z2490 50) 57),Z3690⟩,⟨Z804,(R u50 Z1726 50),(R u37 Z2719 37),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3977 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z877 50),Z1819,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u71 Z319 71),Z4075,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1124 u82 82) u94 94),Z2035,(R u57 Z3118 57)⟩,⟨Z544,(R u57 Z1251 57),Z2394,Z3449⟩,⟨(R u71 Z739 71),Z1580,(R (R Z2616 u59 59) u179 179),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3998,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z950,Z1869,Z2833⟩,⟨⟨(R u7 Z344 7),Z4106,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1161 71),Z2126,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u92 Z592 92),(R u92 (R u90 Z1421 90) 92),Z2427,Z3550⟩,⟨Z769,Z1600,(R u50 Z2651 50),Z3918⟩⟩,⟨⟨⟨Z179,Z4035,Z179,Z179⟩,(R u92 Z1001 92),Z1905,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z410 u137 137),(R Z4126 u124 124),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1193,(R (R Z2220 u105 105) u123 123),(R (R Z3316 u124 124) u126 126)⟩,⟨Z652,Z1487,Z2473,Z3639⟩,⟨Z790,(R u92 Z1638 92),Z2680,Z3938⟩⟩,⟨⟨⟨Z290,Z4055,Z290,Z290⟩,Z1060,(R u37 (R u7 Z1971 7) 37),Z2909⟩,⟨⟨Z500,Z4149,Z500,Z500⟩,Z1219,(R u101 Z2311 101),Z3380⟩,⟨(R (R Z703 u74 74) u94 94),Z1556,(R u57 Z2503 57),Z3752⟩,⟨Z808,(R u50 Z1732 50),(R u101 Z2742 101),(R Z3957 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z817 1),(R (R Z1763 u106 106) u114 114),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R Z296 u69 69),Z4061,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z515,Z4161,Z515,Z515⟩,Z1224,(R (R Z2376 u106 106) u126 126),Z3388⟩,⟨(R u7 Z713 7),Z1562,(R u50 Z2560 50),Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,Z919,(R (R Z1843 u44 44) u164 164),Z2807⟩,⟨⟨(R u71 Z328 71),Z4084,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1132 7),Z2053,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z551,Z1352,Z2406,Z3473⟩,⟨(R u71 Z748 71),Z1585,Z2639,Z3902⟩⟩,⟨⟨⟨Z141,Z4005,Z141,Z141⟩,Z968,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2841⟩,⟨⟨(R u71 Z365 71),Z4113,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z625 u5 5),(R u92 (R u90 Z1432 90) 92),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3599⟩,⟨Z774,Z1606,(R u50 Z2658 50),Z3923⟩⟩,⟨⟨⟨Z187,(R Z4041 u106 106),Z187,Z187⟩,Z1034,(R u101 Z1934 101),Z2888⟩,⟨⟨Z447,(R Z4133 u106 106),Z447,Z447⟩,Z1199,Z2258,Z3322⟩,⟨(R (R Z675 u46 46) u142 142),(R u62 Z1504 62),Z2480,Z3661⟩,⟨Z797,(R u92 Z1651 92),(R (R Z2699 u114 114) u124 124),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z833 u145 145),(R Z1788 u33 33),(R u62 Z2767 62)⟩,⟨⟨(R u7 Z306 7),Z4067,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1094,Z2025,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z529,Z1229,Z2382,Z3417⟩,⟨(R u7 Z720 7),Z1566,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,Z1852,Z2815⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4094,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1143 7),Z2057,Z3211⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2411,Z3500⟩,⟨Z758,Z1590,(R (R Z2644 u113 113) u123 123),Z3908⟩⟩,⟨⟨⟨Z158,Z4009,Z158,Z158⟩,Z973,(R u101 Z1892 101),Z2855⟩,⟨⟨(R u71 Z370 71),Z4117,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1177,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3298⟩,⟨Z631,Z1447,Z2462,Z3604⟩,⟨Z778,Z1620,(R u50 Z2662 50),Z3929⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4046,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1048 u5 5),(R u101 Z1938 101),Z2896⟩,⟨⟨Z458,(R Z4139 u106 106),Z458,Z458⟩,Z1205,(R (R Z2273 u106 106) u124 124),Z3327⟩,⟨Z682,(R u62 Z1515 62),Z2485,Z3668⟩,⟨Z801,Z1712,(R u37 Z2712 37),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3973,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 Z868 50),Z1814,(R u62 Z2773 62)⟩,⟨⟨(R u7 Z315 7),Z4071,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1106,Z2031,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z538,Z1234,Z2388,Z3430⟩,⟨(R Z728 u143 143),Z1572,Z2610,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3994,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z944,Z1865,Z2829⟩,⟨⟨(R u7 Z341 7),Z4103,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),(R u57 Z2074 57),Z3231⟩,⟨(R u92 Z582 92),(R u92 Z1372 92),Z2418,Z3525⟩,⟨Z764,Z1595,(R u50 Z2648 50),Z3914⟩⟩,⟨⟨⟨Z163,(R Z4014 u124 124),Z163,Z163⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1899 101),Z2869⟩,⟨⟨(R u1 Z395 1),Z4123,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1187,(R (R Z2217 u105 105) u123 123),(R (R Z3311 u124 124) u126 126)⟩,⟨Z641,(R Z1469 u157 157),Z2467,Z3613⟩,⟨Z785,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2666,(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z287,Z4052,Z287,Z287⟩,Z1054,Z1957,Z2906⟩,⟨⟨Z496,(R Z4144 u124 124),Z496,Z496⟩,Z1212,(R u37 Z2291 37),Z3353⟩,⟨(R Z700 u74 74),Z1553,(R u57 (R u50 Z2493 50) 57),Z3691⟩,⟨Z805,Z1727,(R Z2722 u181 181),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z880 50),Z1828,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u71 Z320 71),(R Z4076 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1126 u94 94),Z2049,(R u57 Z3123 57)⟩,⟨Z545,(R u57 Z1253 57),Z2395,Z3469⟩,⟨(R u71 Z740 71),Z1581,(R (R Z2618 u59 59) u179 179),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4000,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z954,Z1870,Z2834⟩,⟨⟨(R Z360 u136 136),Z4107,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1163 71),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z594 u74 74),(R u92 (R u90 Z1422 90) 92),Z2430,Z3551⟩,⟨Z770,Z1601,Z2652,Z3919⟩⟩,⟨⟨⟨Z180,Z4037,Z180,Z180⟩,(R u92 Z1004 92),(R u37 Z1906 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),(R Z4127 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1194,(R Z2221 u123 123),Z3317⟩,⟨Z655,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2474,Z3644⟩,⟨Z791,(R u92 Z1639 92),Z2683,Z3939⟩⟩,⟨⟨⟨Z291,(R Z4056 u106 106),Z291,Z291⟩,Z1064,(R u37 (R u7 Z1973 7) 37),Z2910⟩,⟨⟨Z503,(R Z4150 u124 124),Z503,Z503⟩,Z1220,(R u101 Z2317 101),Z3382⟩,⟨(R (R Z704 u74 74) u94 94),Z1557,(R u50 Z2547 50),Z3753⟩,⟨Z809,(R Z1734 u33 33),(R (R Z2748 u113 113) u125 125),Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295020 ok2295020)
