import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2076578 : Store4 := (node (node (node (node (node (lf 286739) (lf 11879653521) (lf 15906726059) (lf 286739)) (node (lf 84672462880915) (lf 140200686117047) (lf 69826438225983) (lf 84672462880915)) (node (lf 86322065875085) (lf 53331750395977) (lf 3277149) (lf 86322065875085)) (node (lf 10847144912193109418018) (lf 15101304989) (lf 2080894) (lf 10847144912193109418018))) (node (node (lf 13221798021) (lf 4026941460) (lf 69826438291503) (lf 13221798021)) (node (lf 30238247673875) (lf 35738154827808) (lf 141304291786944) (lf 30238247673875)) (node (lf 12819095707) (lf 1777813) (lf 1245208) (lf 12819095707)) (node (lf 128104447402149) (lf 1843297) (lf 128104447402149) (lf 128104447402149))) (node (node (lf 110512261243017) (lf 106115288719529) (lf 9445818464107209818288) (lf 110512261243017)) (node (lf 18143619768341) (lf 112163609419908) (lf 3326223) (lf 18143619768341)) (node (lf 88521357631641) (lf 5973401673) (lf 126455112319016) (lf 88521357631641)) (node (lf 129754184630436) (lf 61029942616135) (lf 129754184630436) (lf 129754184630436))) (node (node (lf 3288473609) (lf 35738356211759) (lf 8523800679) (lf 3288473609)) (node (lf 7969822190145161576596) (lf 7969930299079227113608) (lf 3326257) (lf 7969822190145161576596)) (node (lf 8265006124671624773776) (lf 1008925627905540248) (lf 117661166649416) (lf 8265006124671624773776)) (node (lf 1450033) (lf 7047274569) (lf 1450033) (lf 1450033)))) (node (node (node (lf 10872832132) (lf 16174686353) (lf 7584194637) (lf 10872832132)) (node (lf 1946361877) (lf 12819292319) (lf 572024230268092478) (lf 1946361877)) (node (lf 990878240020267148) (lf 62128917192721) (lf 3342687) (lf 990878240020267148)) (node (lf 127005875314855) (lf 69825498701915) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 22541666230281) (lf 34638307680279) (lf 140203907735783) (lf 22541666230281)) (node (lf 47832447049751) (lf 141300197630113) (lf 3195139) (lf 47832447049751)) (node (lf 35736342749209) (lf 47834326425623) (lf 109961632350236) (lf 35736342749209)) (node (lf 8560081976655523119240) (lf 436900847076114464) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 10537246853) (lf 101717040758936) (lf 974899) (lf 10537246853)) (node (lf 18143619751945) (lf 179227241021511) (lf 3211543) (lf 18143619751945)) (node (lf 123705863954585) (lf 6510288921) (lf 123157516910646) (lf 123705863954585)) (node (lf 3288719399) (lf 4353927054535982596166) (lf 3288719399) (lf 3288719399))) (node (node (lf 5436219409) (lf 69823350956063) (lf 7986798647) (lf 5436219409)) (node (lf 1270064574955216914) (lf 1794253) (lf 3178821) (lf 1270064574955216914)) (node (lf 93469629776035) (lf 6510321755) (lf 139651399532616) (lf 93469629776035)) (node (lf 35737416572945) (lf 7584161833) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 2483200005) (lf 132504104607889) (lf 131957302051020) (lf 2483200005)) (node (lf 86321931657363) (lf 140200551833775) (lf 140754603065534) (lf 86321931657363)) (node (lf 4228128799) (lf 132505178579089) (lf 3285391) (lf 4228128799)) (node (lf 1035927981531652258) (lf 69825364451415) (lf 1035927981531652258) (lf 1035927981531652258))) (node (node (lf 9740205143287027277828) (lf 531454995955236886) (lf 62129856946225) (lf 9740205143287027277828)) (node (lf 87421443301523) (lf 1153027620231053472) (lf 3326211) (lf 87421443301523)) (node (lf 35736342732817) (lf 4353854988144777674774) (lf 126454307012636) (lf 35736342732817)) (node (lf 1400995) (lf 9445746397716005191888) (lf 1400995) (lf 1400995))) (node (node (lf 253969) (lf 1556634) (lf 811091) (lf 253969)) (node (lf 396334361072549896) (lf 15436677319) (lf 3195163) (lf 396334361072549896)) (node (lf 123705863938201) (lf 14564384921) (lf 139650191573046) (lf 123705863938201)) (node (lf 7449468967) (lf 4353927053985891008550) (lf 7449468967) (lf 7449468967))) (node (node (lf 11879587985) (lf 11732696719620923834398) (lf 8523833451) (lf 11879587985)) (node (lf 10671579283) (lf 7315529805) (lf 3162443) (lf 10671579283)) (node (lf 1315073083908046852) (lf 53332555702301) (lf 131955757547606) (lf 1315073083908046852)) (node (lf 11216124826914795094032) (lf 132506789404841) (lf 11216124826914795094032) (lf 11216124826914795094032)))) (node (node (node (lf 13221568645) (lf 3691405347) (lf 69826572574823) (lf 13221568645)) (node (lf 10537345173) (lf 35738356260913) (lf 141304358904001) (lf 10537345173)) (node (lf 10805829787) (lf 132506252353681) (lf 85772107743256) (lf 10805829787)) (node (lf 468400752277372964) (lf 140202833862871) (lf 468400752277372964) (lf 468400752277372964))) (node (node (lf 92919001325701) (lf 104465954168998) (lf 508967238012370992) (lf 92919001325701)) (node (lf 118209782145171) (lf 178125984538628) (lf 3162383) (lf 118209782145171)) (node (lf 53328528744465) (lf 118761685827734) (lf 109962437656616) (lf 53328528744465)) (node (lf 11879669925) (lf 9445746396616225063072) (lf 11879669925) (lf 11879669925))) (node (node (lf 11678236816) (lf 532541) (lf 1040503) (lf 11678236816)) (node (lf 119307280507017) (lf 3837319128084159971396) (lf 3309861) (lf 119307280507017)) (node (lf 106113677861009) (lf 15101272265) (lf 1572928) (lf 106113677861009)) (node (lf 12819226795) (lf 127558852591782) (lf 12819226795) (lf 12819226795))) (node (node (lf 1543675923) (lf 12953575583) (lf 8188035132) (lf 1543675923)) (node (lf 2213753419977885646860) (lf 13758931085) (lf 3293515) (lf 2213753419977885646860)) (node (lf 56628003282983) (lf 15101305051) (lf 131956428636256) (lf 56628003282983)) (node (lf 106114751783081) (lf 131957033337000) (lf 106114751783081) (lf 106114751783081))))) (node (node (node (node (lf 141839281831940) (lf 16174686377) (lf 130857723322538) (lf 141839281831940)) (node (lf 1220629) (lf 140200686117039) (lf 572024230805094494) (lf 1220629)) (node (lf 720662262378037388) (lf 62128917192781) (lf 3211615) (lf 720662262378037388)) (node (lf 100616656707747) (lf 14832738461) (lf 131956831289446) (lf 100616656707747))) (node (node (lf 7231862348606289805445) (lf 3355738132) (lf 13503521126143666995246) (lf 7231862348606289805445)) (node (lf 30238650343447) (lf 106115691389105) (lf 141303352131776) (lf 30238650343447)) (node (lf 12819095703) (lf 120960776175764) (lf 92369446043676) (lf 12819095703)) (node (lf 97318121824393) (lf 53332690051105) (lf 97318121824393) (lf 97318121824393))) (node (node (lf 86321394720901) (lf 106115288719513) (lf 9445818464106941382832) (lf 86321394720901)) (node (lf 13745439023113) (lf 1630279) (lf 3178773) (lf 13745439023113)) (node (lf 106113677910173) (lf 5973401625) (lf 139649252048936) (lf 106113677910173)) (node (lf 129754184630412) (lf 61029808365639) (lf 129754184630412) (lf 129754184630412))) (node (node (lf 5435957257) (lf 35738356211743) (lf 8523800663) (lf 5435957257)) (node (lf 7969822186296669536392) (lf 8560262138234951729288) (lf 3211583) (lf 7969822186296669536392)) (node (lf 2617548835) (lf 6376104027) (lf 123158724870216) (lf 2617548835)) (node (lf 35737416622121) (lf 7047274537) (lf 35737416622121) (lf 35737416622121)))) (node (node (node (lf 1409359877) (lf 106114751733905) (lf 1639371844329750604) (lf 1409359877)) (node (lf 1677893637) (lf 17114325175) (lf 572022031244836926) (lf 1677893637)) (node (lf 990879889489035404) (lf 12396644407632368042000) (lf 3244397) (lf 990879889489035404)) (node (lf 127005875298467) (lf 69825498701911) (lf 127005875298467) (lf 127005875298467))) (node (node (lf 40133852274697) (lf 34638307581975) (lf 140203907735727) (lf 40133852274697)) (node (lf 10256632915856673923090) (lf 869299194036617376) (lf 3227907) (lf 10256632915856673923090)) (node (lf 53328528793625) (lf 4353854988144777773126) (lf 117658213859356) (lf 53328528793625)) (node (lf 8560118009301034123400) (lf 436900846807679008) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 112710479093893) (lf 12819194011) (lf 1007715) (lf 112710479093893)) (node (lf 144128933447761928) (lf 179227241136199) (lf 3227927) (lf 144128933447761928)) (node (lf 123708011454623) (lf 5973286937) (lf 1490998) (lf 123708011454623)) (node (lf 4228259887) (lf 4353927054535982596134) (lf 4228259887) (lf 4228259887))) (node (node (lf 10805715085) (lf 69823216672815) (lf 1040507) (lf 10805715085)) (node (lf 10671595675) (lf 15705260236) (lf 3211591) (lf 10671595675)) (node (lf 1351717) (lf 53332555816989) (lf 123159664394326) (lf 1351717)) (node (lf 62126769446953) (lf 62129453998121) (lf 62126769446953) (lf 62126769446953)))) (node (node (node (lf 4630814725) (lf 450611) (lf 1957999) (lf 4630814725)) (node (lf 10268876947) (lf 140200551833759) (lf 140754602934462) (lf 10268876947)) (node (lf 6375612447) (lf 132506252353737) (lf 3252619) (lf 6375612447)) (node (lf 1384489) (lf 69825364418591) (lf 1384489) (lf 1384489))) (node (node (lf 9740205152083120300036) (lf 105015777091735) (lf 62129856716849) (lf 9740205152083120300036)) (node (lf 100615582834835) (lf 9445602264933327044768) (lf 3350935) (lf 100615582834835)) (node (lf 53328528777233) (lf 122060287959238) (lf 139648446742556) (lf 53328528777233)) (node (lf 1925291) (lf 8302034753247350751392) (lf 1925291) (lf 1925291))) (node (node (lf 148437157003280) (lf 12752076954) (lf 811059) (lf 148437157003280)) (node (lf 396334361072533512) (lf 15436792007) (lf 3178785) (lf 396334361072533512)) (node (lf 106113677893777) (lf 123709622509769) (lf 109964048269376) (lf 106113677893777)) (node (lf 7449600047) (lf 131407277777095) (lf 7449600047) (lf 7449600047))) (node (node (lf 14027202705) (lf 11732696719070564040734) (lf 8523833435) (lf 14027202705)) (node (lf 981871590655615122) (lf 7315497029) (lf 3195211) (lf 981871590655615122)) (node (lf 11342749859) (lf 6510321693) (lf 139652339056726) (lf 11342749859)) (node (lf 11879702697) (lf 128108608430249) (lf 11879702697) (lf 11879702697)))) (node (node (node (lf 10000375941) (lf 3691405331) (lf 62129856897071) (lf 10000375941)) (node (lf 10268876933) (lf 35738289143856) (lf 141304358772929) (lf 10268876933)) (node (lf 12819112095) (lf 6107619411) (lf 105563317338136) (lf 12819112095)) (node (lf 468396903785332744) (lf 140202833862815) (lf 468396903785332744) (lf 468396903785332744))) (node (node (lf 110511187370117) (lf 104465954168982) (lf 508966138500743216) (lf 110511187370117)) (node (lf 118209782210711) (lf 13758963909) (lf 3211535) (lf 118209782210711)) (node (lf 53330676293657) (lf 122060220711062) (lf 117659019165736) (lf 53330676293657)) (node (lf 15906201765) (lf 7181492323) (lf 15906201765) (lf 15906201765))) (node (node (lf 1187857) (lf 4362575901) (lf 974951) (lf 1187857)) (node (lf 119307280490633) (lf 3837319124235667931144) (lf 3211559) (lf 119307280490633)) (node (lf 123705863905425) (lf 15101272217) (lf 126456722931776) (lf 123705863905425)) (node (lf 16040452267) (lf 130857387475110) (lf 16040452267) (lf 16040452267))) (node (node (lf 3422740499) (lf 17114341567) (lf 7248511036) (lf 3422740499)) (node (lf 3394471143134332092428) (lf 15906611405) (lf 3342667) (lf 3394471143134332092428)) (node (lf 56628540153895) (lf 123709890977949) (lf 139653010145376) (lf 56628540153895)) (node (lf 132503030849705) (lf 7449976939) (lf 132503030849705) (lf 132503030849705))))) (node (node (node (node (lf 1204357) (lf 12953460881) (lf 1941613) (lf 1204357)) (node (lf 1677893651) (lf 140200686117023) (lf 572024230805094462) (lf 1677893651)) (node (lf 990879889489084564) (lf 62128917192777) (lf 3244383) (lf 990879889489084564)) (node (lf 127004935774371) (lf 1826911) (lf 139653412798566) (lf 127004935774371))) (node (node (lf 1122313) (lf 4026826772) (lf 132507192090855) (lf 1122313)) (node (lf 47832447000599) (lf 141300197744817) (lf 3162371) (lf 47832447000599)) (node (lf 1318945) (lf 1761367) (lf 100066027552796) (lf 1318945)) (node (lf 97318121808009) (lf 436900847076180048) (lf 97318121808009) (lf 97318121808009))) (node (node (lf 9731940485) (lf 101717107875993) (lf 9445818463007429755056) (lf 9731940485)) (node (lf 48929945346069) (lf 56630687899719) (lf 3195157) (lf 48929945346069)) (node (lf 123705863954589) (lf 6510288969) (lf 105565330604086) (lf 123705863954589)) (node (lf 129754184581260) (lf 61029808365607) (lf 129754184581260) (lf 129754184581260))) (node (node (lf 3288604689) (lf 69823350956087) (lf 8523800631) (lf 3288604689)) (node (lf 7969822190145161576584) (lf 8560262142083443753096) (lf 3277119) (lf 7969822190145161576584)) (node (lf 11208532131) (lf 14967070875) (lf 1638472) (lf 11208532131)) (node (lf 62125695688745) (lf 57731273269289) (lf 62125695688745) (lf 62125695688745)))) (node (node (node (lf 2483101701) (lf 132504104607913) (lf 16175177963) (lf 2483101701)) (node (lf 1946329093) (lf 17114325167) (lf 141304358756543) (lf 1946329093)) (node (lf 1302559) (lf 12396716465226405969936) (lf 3309933) (lf 1302559)) (node (lf 127005875364007) (lf 53332690001951) (lf 127005875364007) (lf 127005875364007))) (node (node (lf 40134926016521) (lf 531458844581576742) (lf 140203773452463) (lf 40134926016521)) (node (lf 10256777031044749778962) (lf 1153027620231119024) (lf 3252619) (lf 10256777031044749778962)) (node (lf 53330676293663) (lf 4353854988144777773078) (lf 123155772080156) (lf 53330676293663)) (node (lf 8560118009301034107016) (lf 436899747296051232) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 13758603405) (lf 12752076954) (lf 1007699) (lf 13758603405)) (node (lf 396334361072549908) (lf 127008023060679) (lf 3277079) (lf 396334361072549908)) (node (lf 88521223381137) (lf 15101272279) (lf 126456051843126) (lf 88521223381137)) (node (lf 7449485359) (lf 4353900032388126785574) (lf 7449485359) (lf 7449485359))) (node (node (lf 10805715081) (lf 69823216672799) (lf 1007723) (lf 10805715081)) (node (lf 10537361555) (lf 5436448837) (lf 3227975) (lf 10537361555)) (node (lf 2751766563) (lf 6241869853) (lf 1753174) (lf 2751766563)) (node (lf 62125695639569) (lf 7047028777) (lf 62125695639569) (lf 62125695639569)))) (node (node (node (lf 10000343173) (lf 417827) (lf 62129856929895) (lf 10000343173)) (node (lf 10537312403) (lf 9371810785588483047582) (lf 140203706269886) (lf 10537312403)) (node (lf 4228112407) (lf 123709085524113) (lf 3187075) (lf 4228112407)) (node (lf 26940786663461) (lf 12913153249393756520478) (lf 26940786663461) (lf 26940786663461))) (node (node (lf 84122371432581) (lf 105015642742935) (lf 62129722499121) (lf 84122371432581)) (node (lf 100615985504407) (lf 1153027619828400288) (lf 3178761) (lf 100615985504407)) (node (lf 53330676293661) (lf 999917878962077846) (lf 100066832859176) (lf 53330676293661)) (node (lf 15772016811) (lf 9445746397716005191840) (lf 15772016811) (lf 15772016811))) (node (node (lf 1302673) (lf 1392794) (lf 679987) (lf 1302673)) (node (lf 88520954929289) (lf 1646665) (lf 3178789) (lf 88520954929289)) (node (lf 123705863938193) (lf 123709622509721) (lf 117660629778496) (lf 123705863938193)) (node (lf 12819243183) (lf 130857454854342) (lf 12819243183) (lf 12819243183))) (node (node (lf 7674638256168252833928) (lf 12953575607) (lf 8188166236) (lf 7674638256168252833928)) (node (lf 1286173) (lf 7315628109) (lf 3244363) (lf 1286173)) (node (lf 11342749829) (lf 6241755165) (lf 1835104) (lf 11342749829)) (node (lf 12953460911) (lf 132506789159081) (lf 12953460911) (lf 12953460911)))) (node (node (node (lf 13221601413) (lf 4093943829) (lf 69826572574767) (lf 13221601413)) (node (lf 10537312389) (lf 35738289143840) (lf 141303419248833) (lf 10537312389)) (node (lf 14966595743) (lf 5839151123) (lf 109961363914776) (lf 14966595743)) (node (lf 468400752277372936) (lf 140202699612375) (lf 468400752277372936) (lf 468400752277372936))) (node (node (lf 92919001391241) (lf 101167352037526) (lf 9445818464107210014896) (lf 92919001391241)) (node (lf 963857191877664914) (lf 13490495621) (lf 3244303) (lf 963857191877664914)) (node (lf 53330676293649) (lf 1777753) (lf 123156577386536) (lf 53330676293649)) (node (lf 15906152589) (lf 6913024035) (lf 15906152589) (lf 15906152589))) (node (node (lf 3288473613) (lf 499741) (lf 974935) (lf 3288473613)) (node (lf 6789122479188201341064) (lf 3837319128084159971336) (lf 3227943) (lf 6789122479188201341064)) (node (lf 123708011454617) (lf 14564270233) (lf 131954281152576) (lf 123708011454617)) (node (lf 12819226791) (lf 7584161895) (lf 12819226791) (lf 12819226791))) (node (node (lf 10134659219) (lf 106115691372719) (lf 2089087) (lf 10134659219)) (node (lf 88521223397517) (lf 15906480269) (lf 3178833) (lf 88521223397517)) (node (lf 56628540137507) (lf 14832853149) (lf 1884262) (lf 56628540137507)) (node (lf 132504104607919) (lf 7315742819) (lf 132504104607919) (lf 132504104607919))))) (node (node (node (node (lf 1335443) (lf 16174817457) (lf 7584194667) (lf 1335443)) (node (lf 1946329107) (lf 12819292335) (lf 572024230804963390) (lf 1946329107)) (node (lf 990879889489084556) (lf 53331750363153) (lf 3318163) (lf 990879889489084556)) (node (lf 100617059377319) (lf 53332690034775) (lf 139654083887216) (lf 100617059377319))) (node (node (lf 40133852209157) (lf 1499191) (lf 140203907735787) (lf 40133852209157)) (node (lf 47832446984211) (lf 141300197744801) (lf 3187075) (lf 47832446984211)) (node (lf 35736342749213) (lf 52232641470487) (lf 105563585773596) (lf 35736342749213)) (node (lf 6789194545579406164104) (lf 436900847076180000) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 10537279629) (lf 106115288604825) (lf 1007735) (lf 10537279629)) (node (lf 48930482233367) (lf 179226167279687) (lf 3227925) (lf 48930482233367)) (node (lf 106113677910169) (lf 53332287234073) (lf 117659958689846) (lf 106113677910169)) (node (lf 1433647) (lf 61029808136231) (lf 1433647) (lf 1433647))) (node (node (lf 5436088337) (lf 69823350956079) (lf 7986798679) (lf 5436088337)) (node (lf 7969822190145161560200) (lf 181426532859980) (lf 3350935) (lf 7969822190145161560200)) (node (lf 11476983971) (lf 1810525) (lf 126457259802696) (lf 11476983971)) (node (lf 62126769446959) (lf 7584161865) (lf 62126769446959) (lf 62126769446959)))) (node (node (node (lf 4630585349) (lf 132503030800529) (lf 16175177933) (lf 4630585349)) (node (lf 10182728842672787832836) (lf 17114325151) (lf 140754603065566) (lf 10182728842672787832836)) (node (lf 2214846487) (lf 132506252353741) (lf 3211631) (lf 2214846487)) (node (lf 1035923583082487970) (lf 69825498701855) (lf 1035923583082487970) (lf 1035923583082487970))) (node (node (lf 40134926082057) (lf 531458844581576726) (lf 1974385) (lf 40134926082057)) (node (lf 10256777044239291965458) (lf 1153027620231119008) (lf 3285391) (lf 10256777044239291965458)) (node (lf 35736342732825) (lf 4353827965996922093590) (lf 1277980) (lf 35736342732825)) (node (lf 1433771) (lf 141302345474257) (lf 1433771) (lf 1433771))) (node (node (lf 918820095555379332) (lf 1556650) (lf 1007667) (lf 918820095555379332)) (node (lf 396330512580509704) (lf 14362935495) (lf 3326231) (lf 396330512580509704)) (node (lf 106113677893785) (lf 14564384969) (lf 131953610063926) (lf 106113677893785)) (node (lf 4228243495) (lf 4353927054535982366758) (lf 4228243495) (lf 4228243495))) (node (node (lf 14026940553) (lf 11732417495893667069982) (lf 1007707) (lf 14026940553)) (node (lf 14698127515) (lf 6241787981) (lf 3342663) (lf 14698127515)) (node (lf 2751766533) (lf 6510321741) (lf 126458199326806) (lf 2751766533)) (node (lf 62126769446929) (lf 132506789404873) (lf 62126769446929) (lf 62126769446929)))) (node (node (node (lf 11074084997) (lf 417811) (lf 69826572574827) (lf 11074084997)) (node (lf 86321931657349) (lf 1581121) (lf 141304358904033) (lf 86321931657349)) (node (lf 6375858207) (lf 132505178546321) (lf 3219847) (lf 6375858207)) (node (lf 26940786647049) (lf 140202833862875) (lf 26940786647049) (lf 26940786647049))) (node (node (lf 92918464454789) (lf 855785096552431766) (lf 508967238281003056) (lf 92918464454789)) (node (lf 118209782161559) (lf 1613893) (lf 3326217) (lf 118209782161559)) (node (lf 35736342700049) (lf 122060287959190) (lf 105564391079976) (lf 35736342700049)) (node (lf 15771984035) (lf 9445746397715736690848) (lf 15771984035) (lf 15771984035))) (node (node (lf 1433745) (lf 4362575901) (lf 549504032302579762) (lf 1433745)) (node (lf 119307817394327) (lf 44535120453641) (lf 3195173) (lf 119307817394327)) (node (lf 123708011454621) (lf 119311441666201) (lf 123158187999296) (lf 123708011454621)) (node (lf 11745452199) (lf 130857454854310) (lf 11745452199) (lf 11745452199))) (node (node (lf 1204243) (lf 12953575599) (lf 8188166204) (lf 1204243)) (node (lf 51129505521685) (lf 14832771277) (lf 3260747) (lf 51129505521685)) (node (lf 1368103) (lf 12839366271999406604316) (lf 126458870415456) (lf 1368103)) (node (lf 16174686383) (lf 128108541313192) (lf 16174686383) (lf 16174686383)))) (node (node (node (lf 11074183301) (lf 4026941476) (lf 69826438324327) (lf 11074183301)) (node (lf 1237015) (lf 35738289045536) (lf 141304291786976) (lf 1237015)) (node (lf 10671579287) (lf 1810649) (lf 123155503644696) (lf 10671579287)) (node (lf 92919941079177) (lf 1144037465621479582) (lf 92919941079177) (lf 92919941079177))) (node (node (lf 110511187435657) (lf 104465886920854) (lf 8892402629997261095088) (lf 110511187435657)) (node (lf 1253401) (lf 13758931077) (lf 3260687) (lf 1253401)) (node (lf 87045020344130017658339344) (lf 6510288983) (lf 1376296) (lf 87045020344130017658339344)) (node (lf 96768433094796) (lf 1892455) (lf 96768433094796) (lf 96768433094796))) (node (node (lf 2214731785) (lf 1564735) (lf 974903) (lf 2214731785)) (node (lf 7969714099905612644488) (lf 114912455614661) (lf 3178801) (lf 7969714099905612644488)) (node (lf 123708011454609) (lf 123709622395033) (lf 139650862661696) (lf 123708011454609)) (node (lf 16040583343) (lf 62129454243913) (lf 16040583343) (lf 16040583343))) (node (node (lf 10403111059) (lf 106115691372703) (lf 69827243663423) (lf 10403111059)) (node (lf 121506840682651) (lf 8707854109071898083468) (lf 3342673) (lf 121506840682651)) (node (lf 10846928735012546469922) (lf 15101305037) (lf 1966192) (lf 10846928735012546469922)) (node (lf 12953460905) (lf 16040960235) (lf 12953460905) (lf 12953460905))))))
set_option maxRecDepth 524288 in
private def p2076578 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x190234fc2c5066108ae11580d088cb099423286308d2f084c34b829a8d3b0da434dc46f08f11a6623c847705ea0da427a4697845a065410f469583d204f41504693844a087c04585128d2312ec25884a90a260214110468f84ce09a42d3468b880e1a2a346c1e70c82169c345c46d08ed107620e84170b4d18fe112863f04411a260bb83ce8d0f01e4055468587be0b1416e468386ce11e2340c18b047d19fe18283aa8cfb095c14e467b88e211cc2d34335813e0cd233cc1e1034d19de22883c88ceb11cc2414673826a0ea2338c2c5079118be18283eb08710c46131820f825a0a720fdc20f03f5086610c821b0951082610483110c5d16de1cc83328877099423284868837118c1c58482861302e42db4303887610dc1848303083519be0e684228cdb11441e6466b884e123a115c22b033919a60f182670535199e0e985a68a1b102c173850c8ccb07a409bc1370541198e2bf84f78aea125c2c0437789ee0dda330c2810b99197e09b84b08cbb07ac32dc13b05411966136826b0975195e08a80cc8cab0664006819c8ca707940178305033a074421c41138222044c243465188321184241464f84ce09a4258464d861a129c27e4649860e0c0432445b988c616e22d9c4610b65192e25884c5059119261c4838f0b4d191e014813901a519160f5829e8bcf00bc2f344c189820b2a321c047037d19060f384070b4d14262358615053a0a6c23c811306c60e5403284b30a1118961dc848d076517de04980b3016203742df803d00b1174613a8243055617fc05a823a8a3f07fc12382aa8823008420881c48a3b18ac17545178a2e147c1a585628a2f0d241a2851c8a2b03bc2f14513842a085c25541f58516093a078c1f5040a0932058c0b101e20202126c279049a0162283c47b08ee0db41ba846d09e913e6109822e89db103417544d38932134a273c3450bed000e273800289c3139c27044cf89ce133a25bc4e7096d0b9e28382e689bb144c26e44cb8a26132a263c513098d131628984ec897b145c2e844a98a2e12a225cc5170989014e28a805285cf13e417340538972014a258c4bd00a5000e25880028bbb0914312403b86ba00ea0c8c1d7032112fe25f80528993000c2ee84c88c7f085c10a816f095513c6278826e895312a40014037806e069a2d9c419090901c603885b289ab02e411d44a5800605c4252851509a918f610080588c7703b412841f7841207dc02c450f835e093a279c1b1049d108e173842309e6145c2874639848608ea31bc25d08f118d613a82aa8c5b11ac23a42f785ee0bec22044d389a618b2319c27b049d134e13d8632827f014c09f84b90a2a134a288c1c5080206fa26bc51709ad13a625384e889e313c402944bf8a2212fa2f9c4590be518ce2d181fc8b37084c2cd454788ba117c2a34631842608b2317c40f088118b613d82b08c5706cc1274629816e0cda313c3670c3d189611d8239016a16ea2f5c4590bd5188e04f832c84fb09fc13e80588b5b082c2d6429385220a4c02c46218892088230fc46b08f1187604f8385066d186e0b981b1037d18660d881688c2f03b408245d98bb208821c3c31b070e0caa30ac46b090d184e02386128bb7175c2ed8613829a042a0d5c04103550f5621483d48b5f09042d7461183fe0ab2307c37308f1183612c855e89f713ec173460b811208821ffc3ff0885182610982308c0f0c1c16e45b1847a08ec0ee85b08c0b0eec1de85928c070b341ea424d81d60932300c15304f117fe10281f500b112ee25d80528bfb0c3402984fd0a2a12e22fdc189047117e609a82a08bef0c141d645f5817208f22f9c45f0aa113d627a82e68be302dc19c45ef84be08e22f6c02f01a517ae22d85848a0303540d344f78a0212be17384af09ed17a6017834b019d179e1f5830505b9166e234859a8bcb118c23585b88bc709d4128427380a609cc278c4bf0a221392171c003011e129428a84c283f707ec02c403b80760af4171421183120f5a0fec21103fa0162253c4a709e20b9a2f0c0b70b6d177e20c838b0911177628b84a8859f0b4c1f982ce891711ac23b44898916111c24445db808e175a2ecc44f08f1175e2e7805901d60a2412845cf835e173a2eac0ed0101174e0d8824c8ba313cc17345cf850e093a2c7c28d0b1d17361cc84928b9705cc0d345c9836209522e3c289047509e613b82788b730e2c243411b84a2095408d85b88b8b07cc02c45c3851608ea2e0c28d049d16fe0c38287046d16f6141828500b106b60d58165035916ee0c380588b73076402c45b7859a0ce217ec183047907061408490809f06fc0e082fd009d09e613c80588b5f061c2d745b5830608da2d9c1d50b63046c02c45af84fa08da2d6c1f900b1134616683d881d303a4264851709a116ae1ae809301c516a62ac815d82ba15d220dc41b082a169e02982e70976145c27945a582f60f2a019c053006612e428a84b48b4703ac12845a188d20f2c2298230898313bc259c053096613022cfc373074d06460b381908b3b081c158459b82f608b22c4c4690b11166609d829c8b2f04d414e44ad8006014c2548517097512ae00184ad0955165610982208447084c111459380060b9c255851309e9164612382b48b1f0a3c02c458d80a607c425c851509bd092e12581c28b1705540a280588b1305ec1e584530459) (ReplayFast.packedGroup 6 0x153a095c019030215fa064c3490c4a117422d842f07d203241fc8565005e179c09582c30596022c04283d909d605dc254816d0335032600c845f0a960a0422e856d069e0b341848333073a01cc315800901920baa095c2ff0256179a0c0c49908520702095c64703ba04ac26040c987060afa00cc53f00320d2c2b2862507aa006419e845b039e16dc2be401987aa1894064845d0aaa0e6422d855b069a0ccc19b82c3059a027c2a9802f07da17a404180890a4e0e0400c82da81930f5431280c9030215fc0e78399069a0ccc31082d08303096422e845b088e060424b8313039e0e641a98683076106062b881810b05188621486a6839f11742b6418186b216da064c45f08b611240f583e904b21adc15082210cca087c08880c902da06740e781808c03096411043d58a7e15642ba8449069204ec1ea82590c42022c2b2802f054207a40f1829d043e03440b681150d210f5622d857d0c4a096422e856d059a18041f783d48c670af404e83228c4b11642c0461b822a034230cc1cb0d21181e0bb825f046d180632e857e8ba707ac15045c98d560a72177c2590ab50afe04e82bf06450ade12e82590a4d006615b8322802b05d40d48019002a0c8a0f7c3a705de0eaa09bc1ef026d018e03184388b8b04f40f782a08b2f053c28f458f84821b2a256c16309591546204861889bb10241ba847a83fb07f4112418189ba06022a2c09f06611326059823c8943112c1e5447584ae165a194c0690b4d077e0ba86be83ab0ca41e641bd80f208c2091c123036f1b2402c418b8c3a121a0b4c4c90d0d01ce0db81b1037a077c0da857f036206f40ef84f3031605a40b581c3080a01cc321862d06ce156413a827902a60752039c073030a06f429f81b109e6062c0b4816b03be070c202825f0c0218cc13a82790aa2054c23a822301060d9c08541df836213cc0f080f104be077c2ac43218706042a0c5c4f304be01cc0c281bd0a7e06c40b2818b037e03c42ac854b052b096422f8696849709642a241bd837a13ca0c2c1850bed01ce03984f283ef08042e24073837a163c12585d3036e06c403981c3037e06d4202816b052a09d4319849f0702075608580830446152a039c5d3036206f403881d501e2172409081f700b201cc25184a107021894190810a849706f430d820103aa092c2e445d3837a172409085d30c7a186a2e9c1bd03ee06c42e9816b037e0784078857f04be181c0ef85368c0f097c30045d3837a163c2e481f7024206c412f85d3080a070c0f080f10c0e077c2ae4607836206f420281c301e2097c29f86018d6e15622e9c2950bfe174a14ac25f0c020a2c29f8559052a0d9c08580830d6e088c2a746018a7e15fc30086b70ab5180636186068ba709d43198279056a092404c861306ce11d623a846b0b01163e0db81b1037a01c42e981bf036a05ac300812504be163c14586450a6e1b3429a46458c8a15742a786cd84b21a8a322c6450ab1163e092825f0b1d190e12c848a8b1f14fc2c785870c0f1adc2af458f8a7e15fc36186450ab5100e1c083b2852b096423d41f78362093c12a8121037a06dc0fb81b483bf096414d41bd836206dc026804705d609e42c782550242175c14a81d903be06f420145d3836205cc321825503b2092e0908058805b00b430341fd811a144a0dbc0ef0b910406080815304f204040a181fd0b2206bc12980ef01fa06d636681c2820306d4103824b05561b3c0268049020206dc08241018092025408085d300111b3e0858099013a0254124861b0011092e10381b504f2011c083824b01de1b3620784ec836f03bc0db82ea8d7f01240e2424d890e074c24141b58d2606d4103840d0366070c023824c836b1a4c02b8279036a093a0dbc63b049e06dc004469387060df4175468d835e06fa33bc0ef04a1010e0a980430215194e12c86928c330dbc23d44ab82de05b425545f782e6186226fc21308d205ec118442583661034212840287bf0afc1ef441183de1a3214cc29909bd0fae12b85f887bf007420842ff87d6194a0ddc2450bed06e62338676823f090408f4037840200da07fc4990d7d02c604980b080eb042c082804901da0022022c1b304a9008618283df05b1005e008808e800b01140028021002e06e40dd825100ea0bfc07f80f28cef19dc19746cb84ea08e201bc175006d13460c483f309a11b260c3828704711b1e05c833a860f0c1c09e83ac8d8b0c1c1d546c181da0422091c23d024608e233cc46b090519b60b58678817b19b4197407f80fe02f208fc275047608e40c386c10416016408f85e288c31184133842109091b0e23585b28d83164415544e189c213ea35fc2830856124205ec11f01791af6045802701a518de23583730c6d1aee070801501c918f60ea863c8d7311ac30746b784b20d1e0f5829a83bb00bc1a380d283b307640ee816886d70dac1c483a68d6b02cc2d546b386e61ac612e86af8112176234dc36d0d3516de16685b68d5b091405a80e48d57072c1d683a700d2045c25844dd89ba12c20e6c1cd03920f2a354c087044116460a9814300b10ae60a78590801f003c15c46a78732125c247405f80c6017c1d5460b8426182a352c2c506551a8e109821e8c83058c10f44df84c2098c02984df0c820da41b7868d03e1190602984df08f211ec237864103e11a860f786418812)) (q (ReplayFast.packedGroup 6 0x2dc1ab82d10675063e05580370ab60cf40c7809f016e15541ae869f0aa5063e05580370ab605e4122833d06a215541ae855307c20b14058c32b089a11442438607079902ae0bc8193006e0cf405f835d0156027c05b801707120e3c1c5856f08d6096423b861f07460a8414e84610d42097c058805b0bb902c61c7858c802f04cc07a801705de11ac30f8679091607741268200802f02c41968455089a0c74241841f04b21a6410f8221098e005a058c56108d6096430f867908c207741b78369083e169c09e86c4815705e401b833d06a201ec058809904b2187c1d1829d04be08f203dc193052604cc03d818f0a6101ee12285bf044e02fc05582b703ba06ec03d84cb03e2020c110844f0836107c34c41f1848a075c0f84293848a026416585bf047a0a2402c423d848a0b2c2e382be826708f42b38531026a095c15081dd053a04cc33f82670b1908f60dd832d0662113418d823d090e120c230813504ae09a420f82a1075607bc19441bb8ac214ac09a82570266077414e8267053d02c61c58389048a0cf41a8856f0ac214ac1f0813504ae083c14e825f04ce120411b81770796114c1dd82210c9202341d683710c0902ae0c98227017e01dc0dd80b1024a016402d83ab03de0a4c1348267053e19ec259864f0ca213fc265830d01561a7a14fc1ef0a5619ec259836b0906107c27d4293853a095c149852a83e309140c98487091211c4239841908420bfc06e8125053e0eac0f7806903e10bfe12285bf007200f402c82890b6a0022165c03d029a037215fc5bb046d0a4e1c585df090e122414f81ef08e211cc21081f189c207c2125c3a30539075e12f823a831f096435c4179806e05e42af85570c6e11ac2ad833d044e02fc1a885550716179420d824d03a6107c1b78369097a138c1ae826f031e154a0e9c24d074e0e940898067027d05e601b81790af615dc29e825908d6118415f8259052615ea0bcc03702f20cf415b81d30a8614cc09a83730bf2083c0fe85c883a7074c31b852283a70d440eb838b0c6e187c245836f06d2092c2984179806e0cf411380bf02f2150c2a0825903ba11ac1a8835d0a7614e41c5841b058a107c1988699099601ea0bcc33d01ea00dc11380bf06a20b3c30685850ae60f8c165835d0ad20b14195832f005a0e3403d84cd097e078c0bc829b03a60f3a167c2590527187c0e7c367039d092e23586790ca2107c28641038282040a11fc257041e07f43348292831f045434f416782ce063a11ec531058a14a20ebc52b026a095c10785f9053a07f41254167847e059c127418f847e093c0eb818e817715541c58189059d00de01b80ba824717bc14e4037848a062411e85f7006e048a167c2cf089a188c11e42cf831217bc2dc4037816600dc004413382661b1205dc0bb0ab10b2e22a831d0442087c0b7816d05c502ee05d8574857f14b410781fd052708cc150829d049707a43274233824e04c425841fd895607f2107c2170d5102ee1ae80ba84030da41b783fb0402108a0eec269041d01ee34380ab00f6088205dc22703ba02ea108c25b0c3d02ee19e82b70176150c2b48533026a167c1b985f9053a045c18381e304e502ee05d86b90a4502ee1df86690c6e14a41a8846b0c3e190c295841b06d20dbc1fd80bb084507f60fe821e83bb0c7c0e7c0990bb5063605985d4825b0634143823e802b117c2a58015025a189414081cf016e18e2096c1cf03ba0d4400a40bb8ba60d1c2e280bb0d1604b433342018b8a169a0eec1dd002a117c2a58625039e0e6431441dd8ab2005422f82590a9615d422381dd0c1e14ba0eec447013211e40e0c3670bb500d604b80350353053406f418583d60faa00ac0150a4106061228189046d047e0ac814700b1032613081e7053500fe01f8058817707ac317401f80721aec0718071003e069a021c3fb0cdd00660488008802b032400a845b08be010c24d8019057e19842a640198032005402180c9030208442a34043802a00642f981dd0bd5005600a845b0af900560e080c90c4a010c00c81cf0892088404480150a5d01be1ed82cf07ad010e021845b05dd010e021845f0495010e064801908b202fc3068043056e00561cc834d0666062419b80b90176005424a8291052608cc2c58201006e100c004806f0b9500561c0842d07a601642c5820108060054037800902e606a2080c5a300b103260c2845b0032032422f854d023e040215fc45b08ba15ba0c2c0c908be061415f8548830b117c064862500321acc15f8525030a02740ff8175009206fc0d981af0d261644085418584f6061431d8008857f077400c421183120a04120823883bb06242c740c98ab2116c2be845f0a961894064842900320fc410840c988be152c25181cf04b2189400c80bf088e134428b84770aea096409d865b053a097c2498385075610d42bf404388ba116c021407f8afe0f9c2b240438a8e15bc0c4828b04a201fc11f401988b20064064854308ba117c29d85350502010c24d85cc8087116406480190a7a1acc291854308be14d4140862b0c7614542f180eb00e6173c00482eb00b202741c180428193006431280c90502070622f854a819300640648625093617340e74181893609ec2e6412b87da1592080c5770d6614c2064c0c90aea1acc29740c98aea116c2be862508be0064064812b0202) (q (ReplayFast.packedGroup 6 0x93e212857c849b180c2be424b859a15f20c4c1890af908f61f9857c845b0efc1fb421d87de15f20c8c3bf0321085e1ed857c840b10a42be4201877e0b4a0ccc3bf05a1043e087829c82730664030819a80bf04e402f405184ae01420fec24701e60abc105827883ef0d3c19b40d7823e035c2d741f1856a0abc1028278820309e40c08100819b088410a822502760334069829d05420454030800d0c31077612d80c883b7101431641d7856a0abc13f85ac82c301240b041d3811209742ca4051825e022406d8221054209a41338215044a0144069412384be04b203ac073012201d2042c08502450066039801900e901ae076806a839f07940f684be81e70ad4156815904f102b6118822d022a02b2064c0c909ba03cc131811a81e71a2c34d84dd0b4e104407941cd85760baa0e0c1ed033902e61f280b883770c5c22141b780e60242021c46b08b21854242829b091610c402141a987160cc20c0c2770a1d049e20a818082371a6c14d829d024e1042007c15b023e003a088c1110c35031e14e80c7025901ae035811a80470124011851107bd01ae084806b02090636146824f03b612520c5c1110cad010e245861f05ea0d8c021417984b205e20c0c3bb079105e632984ab010a18fa0b0c09d021504ce18d832c8123025404e800880770e0c1be803a807f00fc1704037843a00da002c2e9000900b6234802c803f095c00f4055802a0242002c055000904c600a8608825b005427c4129802a18c200ec2f90039048e10b8220821b0fa40ce40f382620a8206dc12f0cf901d6039807481b31b04026803a81a304a432f40b9805e0672058c03d01cd02a6235848480f702e419b406f896e13fa02fc05f01a10146030800d0d21003e0078580806f004427c807905360a740588630803f0a840b38036801f01442ab800f0a92007c12c80a901b215dc109846b04ca01ec03740d984b211ac13280d909f2185423083270a1101be1328465090a05dc03740d98426099422b8465078a1212054c21304ca0d442b584f908ca029c054822105360a7435180110163072403284ac80a3156400780510a95025e0f9868c803f007c2ba4091831613e200fc01f0ab10116127804504a901ee117861d0c29007e007801f0a6a014612c846b04ca187c125843a803f007c2a54045824203ca00fc265003d00ee076804505d500b60bd83e3079e1684161833480431954018401d803a0b0200fc2590d2d005e03280d88027115c23f83ca801f16042ba8013048a003c00b80b100a2156c2358013048a003c01682d30aaa0e2c19f8091004202cc05a85530076025a00bc013001e005c00f82450312096430f8123074619e4037c41300dd005e009800f021a04b406d8193017e05e41c58133008201ec04f8016826705e41c582b70c2a099c13482450326060404f80b502660cb416a8455089a088420d808301ce04940b082a1075607bc02d84330bf9060612281d70c2905e631b852a82d30cfc2b6412d80260914007812d016a05a401e81b682d304b405a8099048a039c0a681b6825b026412280e1059616c2086c013048a003c05b81130be20bf416880410b5602ee04d80088163007c2aa833f0175025e328855c812309141c5833f0042154c02080e5029a050415f825f0c29007e0c48245016e17d40c082fd003e0022016c24502260244016403b80820fd40fd803b035a0022016c245016e044c17e8097001100861f082c50a8a02c2009c1690042004c29b802d00a100d608a832c805b156c00780bf01ea11ac016855507160cfc0e781d2805b02640c68227016e0ce42f0812d05860cdc2a98385068a0fb4243824d005a097c2788681021a002401a8058820703ac0814013802605a62ab81690a7a08fc2968073003105a629e823f0a5a09640e0861e82cf083c0fe40db867e14ac06d86b8822702dc07180e100da16c2009c02100260264028c527056e1ae2009c0210c6e11ac1df800f044e02fc29380130aaa0e2c19f85e50836093432881d3083e0dbc1b484a7095e13f4272826f00a2044c08a83ab06620b141864013816e004a06cc0690755008616786370a5d004e009802102cd00de0f484b080430a241438059007e06a2009c2d10be1003e009855f0af600dc0bc83510ae6161419e835d0ad205a419e858506ba15a4162838707c2091404f80b3016a0364198832f03720e3422883cd02ee003c0ba81ba801f16142b482c507c2069c0f081fb0b0e0c141818021082a1a1417984e9001d05a616283e1048a089c05f82930a6604d412b820f053a097c11b8177079a114c22883bd04420cac197808d071a05a20ddc009031f05cc0fb81a681b7095c29540ab830e069a009c0ab0aae00dc2bb8179048a004c04f80b7016a03641ae856b0aae0cf42b183e1058a0cbc0dc845508a210641e6857902ee07ec0d3816b04b2087a009c57706a20d740094019812e0062009c01301b615ac19e82450326089c2b183e1058a026404d8093016214b400481bb04ae063c0c1866d0535004e1ae856b067a09140c982270ac60f8416282930a5a095c10780b107220e4c0c781bb053a0a6c092813101ba009416e82db05da004c30283cd039a12b20ddc25f09021a2411b418f84ae083c112821f011a113c229821508c20f340bfc4a909b605fa055c0370156063c1c2838b0aaa) (ReplayFast.packedGroup 6 0xf8c0bd83cf0586168404f833902d20092014c3e30b11009605d844b000602fc01480a10ab20f8c2c4825f02f6168404f8003004a028c02d813902d609742978073013218ec004804902060a1c07840258ab2071c13581cb023e16040ce80250ab20974297809901fe037c2bf835d0c5e1592051c0a101760eec1f1858902f6168408a845f079e000c05f84b3097e13bc272825d04e204fc0098155058e0b342d340a18176112c00180bf04b200a630781a4800714840bd83e30326089c10982490006166c26f82210146028406180c1018a08ac0cd80bb031211e40e584ab077611dc17a84b10a1600a4205400384ba09640bd83e308be166c26f825f014a028405d83cf02de0ef42ac852f000613bc0ab82c70556078405c41a5842605ec1f184df044201e405d800b077a0b8a0d1c21d0499067e235846104ce010a0abc2cb04b2156206cc52f0ab2067c0ab807305d20584004809501b1068612c829e833f055c19480ef0382041a0c4c45b094100d61c68034830f0c1c176833a82ff1144117414785b6051a0b2c3730ce5058e12381ff0c220b0415a415b863e0cca0aac3890ce905160a28154828f0c6417f8369061216f2099c335091a0d32090c2ff03320cca086c2ed059d0086010810c822704cc286411188da11bc27a400b801600440cd40dd843606f206bc34f072902ee22f83e30b49024e12e84dd04ba1a6c0b3868b09e900be0e5802f03d20444139408185ba0d7a007c56d001e091405b82fd017615b4049800f848a02dc17e800f001217d426a811303120d5c0cc8080801f02dc122803901ba00542d885c3001d02061228113063602dc04086c70242170c1a940d588b60b141a0832f08aa0c74110808d08b602f40dc832f03a205fc22a8640815707cc05540b387c2159202bc0570166069412280d701aa056a059c187028e015c0ba80b2828f015c1228165035a16b413f814681670024059809302c5061e02b81a1048a13240c381730011061e0ba805682c709142d7811f01b9035e02b8245033e00f413e823680af035c02b81f903ad056e01e81a881af035c0ad8187023e09140b180e5007a068c0d4c27d0555058e0ad8187023e091405a82350b5a0aaa0adc2450526069c01e827d02b5035e06b820b054a177206bc0d7048a18d20adc1d7055505260c5827282670bcc17882d88203056c0a48058819f059c01b826104c608cc00f406784ae182a02fc1c90b19009e0bb8130803b0b4c1838334803309940214013802618dc00c801d029e14ba00ec5e504ca156200cc33f0716004c05f86370bca0994136826b003a0d9c01380190a4d009e31b852f0026026419f838b017e18dc2f2826504da09ac00e83670c26040200ec067027e0e9a009c63708be0e2c33c85e504ca0c94013805f0a36146400982d502660d541b38323020200740a9810a80270cfc31b805f0a321794132851b08be0e2c33c801300b60402009c26b04da09941c58013027e0e1c0f781a880bf117c19f838b0cf2104c2f280a503aa04c419882c502ee0b0c10b4027867e18dc22f838b0cf21794041822300be029401381630261017e0db8518804f0e2c196831d00be07540678659004e12a20eac38b014a017c1988013871608a4135826d0c9607541e083c700250b2610682aa82671794135826d04ca0e2c19f845f0c5a0e9c03383a507f604fc18080a50266169a0fcc1f9023d06a61c58053096610742d384fd09de107c18682c9075606a4052813e80cf019c1d3422988aa08a41964013802608c20eac38b08a20dec195401383aa004a1bdc44b0786106a1bcc04106ba039a033c06707490dc6170815d05650a7e132803682df05bc04582228383011c14f4029805207021b5c3fd07f60afa172c3f5060e0b920f1c3110d2a12c40f1826105350afe1f0867082ab055402c415f86060afa0a5c14b02be0162063c265018d096e1fa825a86d30bfc24942ad83e20ab40af827880db01b402c436585ea0fec286435386ca0d4a1b0c32705d50be617c8334869f141428184c5097a0b1c09343098612057c1a7435f82ba03821adc2f905de0cea167c2ff0cd5096e18384448237096c08d422f88ce0b3a0ebc247045d06a623181a88163091c05840578482075a007c057001d0d661d0849e86ab0e841b0435387420e7a1a7c3b70ae90d361d98574868f0ed42ba433b876215d219ac3b90ae9056e0ad857482bf057c2ba4145828a15d20a4c1490ae9052e0a5857486530dec2ba432786f215d218fc34d0ae90c6e1aa857486330d4c2ba431586be15d2189c3af0ae90c3e18c857486130c542ba4307862615d2182c39b0ae90c0e1cb857485ff0e642ba42f9861e15d2177c37f0ae90bb624b857485d30e042ba415182a215d20aac1550ae90b8624e857485bb0d6c2ba42db893615d20abc1570ae90b4e1ac857481ff134c07f859085a3165410f801102e10b3e1a086a4859b0c041b783ac859706042c840f181e206fa117c11f030e14042d74037842600543518221006e08ba058c15901610b060ac85bc8357091c0d542bf840a123a157c03d01c90a7e13c82508527091c15285ad028f02d411b410f848a09ba079c0b500b100de0878036808b07c407981470bfd001e00381b100e60112144c0830b290a1e0d7805884ef0dcc23d426f8bf615f212ac4d10af9)))) (q (q (ReplayFast.packedGroup 6 0x214053806f00e60392033c0050a42096403380430116097c087853f047e026405280d701be173c065804700b1019e27b824f0122029c033808101cb039417540f984be0212056c4eb09de086426780ac81eb01ac07a40f7807a021207ac03b005e0212079c0f1087a0c4c21f406780ce0212078c32705f613b2036c01f02b501ae036806b00b102d610e81ba80e3060c1ae8041031e069c05a86ad00e208da077c31f003e0cda071c04701c503b6019862a81d700cc04240e98196094a073c07501ad03961048058803b0c1c00e83f50676047400681fb07fe0732071c1070a5d03860a0852e81b7050c2974047808e14ba024c0490a5d027604e852e81a7054c29740d1829a14ba04ac0950a5d03361c1852e819703ac29740bf81fa14ba05dc0ed0a5d02be23e8358812f12542c04091891e1602046c4930b010216248858081030c142c0407d85b61602039c28d0b0101be147858080db0a142c0406b85061602033c2910b01018e1ce858080c309ec2c0405d85021602028c42b0b0100f62138580807708142c0403385161602017c4990b0100b610982d08057119c05d402988ba0daa013c467057d008e122803c80430d2c2f6401b86961592009c1b304a500361818580800b00342978013000a0ba403980910036009c0044005802611f4006852f04b204ec1a485990542097c0f080cd010601cc31d8677001200840b581750d4614fc2a5865d005e175c0fa802d0afe159418b8004804301240df81c508020bac17d840f0042042408c8022804f0584013814480271604006852f04b200a409d82a103c201cc04880130916006c29f840503be0022014c581001a14bc12c82e9002614fc039809100360024024816100760512006c00d0b0201441a1805c801b04bc04482590d6600a415080db00da072c11280d30056062c0cb800d00c200ca02ec12f011209642b6806700ba15941a582a10056036a02ec56d00ce15fc359831f025e0964031858100a201f41508581025e01ac13482590026072c2c6805d00c2022404280cb01f603e4057836d01d101ae12c829c80cf1acc033854b00da0d2c035856480db0964033812f01120a8409b805101b6079c0a4406b84b201ac01482550b02004c29f4029867a0d2c1a185650ada00a4031c2ff021a0bb40c3835b06c100a6014857e804701240df8023035e01b2027c08d010e164a01cc581004f06bc2e04013833e19940bc80d10c9e0a72005c0570a96002c1238297002614bc31b85a90b2a020c07080808027002c0a7846b00ae152c12380130afe083416482b904be0b842f2804f0ad9004e0a780570a9610bc28f806f03f9002e02b854b0426064c05f858102c6126416d857f001603d42ca821f0d3a0044345855105ce129c26c84c300c5002e0b182db0a5e0dcc24c857f04f6002c2b284e7024a147a005c16300ae152c005828906ba0104123837901c60aa404f80270355002e123800b010600e41bc400b80ae152c07285950446002c2c0825d012e14ba005c0570a9608f40b58041048e004c2b6835703fe069c0bb81910015039602b854b0082091c14b85a9062a0394070c09f0246147a06fc10b0a5d035e082852e818f1a741b28642809b013429740c588d6106a061c37d0a5d022e1b382e9042214ba03ec259018d01d6077852e80d70d0c1a58349067a01ac2c080750052048203ac3430ad901ae1ee845b08d616cc24586510c3e10241b1811701ad00a61a4814700520d9c174852f056e1aba014c33d06920bfc199824b08b60cdc04f814700ea0214014806b00fa0c8c16f834d0ab2152c09285d304261654351823102fa022a014c349028e0bfc03a833d0666092c1ee8337013e030c22d82c306920cf4227844b0442087c1e48083011205ac20983230a5e125415e800905be07640144075856e06340a2807481870b0c22d83dd024e0cf423b84790ab21024061836d0a5e01cc319800881870d241bb84f5025e0224329822101960034289408b81161292060c2f905d5025e13d8596807705d404b401b8076006a05ec27904a502ee16280bc8173170c2c040a782be1602052c1510a5d028e1b383730646026604c852e8047027401140a180e614ba047c25f04dd01ee174852e807b040407380e1007a03ca037c25f04f609e4153812d06b2027c16e8247055d01ae18f807a80c705c4000c001011d0156101825a80a705b410a821e809f0d4402a404b8302016201cc181023d00c6092859c8057072c2f680d3031600ac2c6402d8c5619dc175402985d20514099402582ba1742010c09d00960c8200dc06b0c2d002e0df8247025204c412f809f0b2e147c0ac804f0072006c071400380060094005831b08be02ec016844b070a0bfc2418580803f0bfc2c0400b803e009400180bf02f60f8c22f802901760f3c2d08453022a028401081cf099a002c16280ad00f2028a005c02902f60f8c22f85a1022a018c1e78003017e009401081e500a612d40cb80310016088a010c063086e10e420482d7061601bc010406383da018a051c2d70872065c11140a18ada0f8c0bd801f033a079401485a1022a07b4258819b014e12aa00fc57f004a05ec098859b0176045412f844b003e156417080a0803f084c00180bf04b218041308479034a03dc00f40a1804a000c2ac85a90b390096012833d08be) (q (ReplayFast.packedGroup 5 0x90c1b84013806614fc003854b00260b4c049857f00060c1c01bc07d040e1104078840d081e016c19d40138a96001c0e985210a9614fc16e8033052e16a403e8007012615fc001820700260c9c17b80f305d608b412740338a7e15640168037000e024c331857f000a148400c803904020c1c18a803301d60234028803d010200340e6803e807302dc0774037800e024c2bf825d0aca04ac0b385070d3600640cc806d0ada0d0401482c50225006601d8018805b156429f80070a960974067402b806602e411c809f02ee00aa009c07d066a0d1c17c830f001a0bac03580f6800f001c002852104b2018c00a8013005a06842a580370ada0d4405b8337070a190c33c861f0d3a0d9201bc46b04b203140638478805b11ac002852104b206842a5802d0a7e003c0628419082e11e434e804306de1714347402d84b207ac35b864305421024203813d0d3a1a3a009c007000a148400980d101c200e2000c0010afd004e00380a1005a030c00285210132012417580ed000e028401680c3000a148404c80490a3a152c008c25904be00da003c01300ca15640318007054e0aa406980db00b206bc1298075017e06d405740078026019403180af000e025404e80a10011001e2ac8049000e030c0734007840e0bac0d9840d000e070c00880470179004e2ac801301a6036c025401380ca15640f8801300be09e415183670186033417580470366076c0e140138ab20ac400985ff036203a2032c55900de156403084f300ca1564024806109e600b4061851c80e7002c290406f81a6036c01cc03900b1004e2ac82b1005a030c06685ff05d6032c009406381b2001429080a500c5019e0ff8241055500b60168065812a0274004405f80be09e2031c07b01320284016c0d701be02ec016405f808e038c06f807501760274003800880b70034175404d81f2166a001c413000600ea024c0cd009a037a016c0490011005e331808c802301d405d82eb001206cc02481c280030964217831100020a6c14e806500bd00060d0802d04b20014290825f0002016c09e82a100d2019c00b80970826014402c806304b216543668011000a00541b9808708f20eb4252844b068a0cfc0be83d1015a0b1a031c0cb04a1005e034813d070a005c1d4833d068a0cfc05185650ada0aec031851c80cf00ec04b8385002e0d1419f8565034615b2016c2590b2a020c366801503c60a540b384ab04be01dc03c80dd09e6137c0ca824f00120a840248251024a037c03a80cd05d5000612c831104c212ec26b84b90b2a1b340088005053200b41f5800080bf096414a812900be0a6a00cc25900ce152c00c84f7049e) (ReplayFast.packedGroup 4 0x22400d820f0442085411282750326129403381250d79004e00b856500160034003825d002a0014290800f048a187c1ba836d0c86004c21783650a1a02a4014808e8027002c0098017800e003429f823f0ab2002c0088521012615fc170827500410046003800d0a7e08fc2ac80250017152c003800b03a61482005c54b002e0034008800704ba002a00bc53f001a152c008829708d6001c12e801508ee024c0e9857f0a420b842d4861f0d360d942ce825f015100460d08558801b00340088019002e00440068009800a148412280410d6a0c5400e80710156002404d8022803b05cc0ba8008802f004400680170033156403e824103fe0ab200bc00d00220014290800f0aca0d040098245003202cc01540138aca0014290800f048a089c0c9800704ba15fc03f84dd0236097c137823b013e0352008c54b000e09740088559001a07fc2ca855900fa003400380830112148412385a905ba0acc058806a8023001c12e80110192198a008c0050a420b7400680130022015402080f1003a0b92008c0130aca00440468085070a007c209803b0ada05fc0134013800e0974064857e801b001c29f80930afe00cc009805d00fa081c01c852100420b4c1838017006e0034028803d02960bac17780c08043001c04480930afe159401880208073))) (q (ReplayFast.packedGroup 3 0x2c003853f012615fc017800906e609742b283450d3a11e42ec8053040e11b4027806105620494166400b800e0974004853f0ab2061400582d5001a15b4002852106e600b405b81f7070a11ec0b3847902ca0bc4088400d826a0dcc13b833f0d2a1a7423c83ad08da0bc4326400b8012001c09a837304ba15941a2860f0d3a014c2ec83ad08da0c04027400980160034004824104ea019c364814a8013004c005800d00121562006c013000e003429f80110a420b4c049857f060e005c170846b04ba0054313833b070a122c358836d06ca120a00bc00d000e08fc2ac40138016001c12e8565002e004c2ac80570a42) (q (ReplayFast.packedGroup 2 0xc0c9800700120dcc12e80150ab2001409a85210002003c13b833f08f20eb41508475089a01a421a81cb006a1632000c5590012152c00081dd000d000e00380090c6e002c00480070d661484001854b048614fc049857f005e0112001c00d0016001c29f80930afe00bc0018207009a00bc05a80f4801b) (ReplayFast.packedGroup 0 0x4003825d0006002435980728003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2076578 : (runProg 5 (evenMask 217) (s2076578,get4 s2076578 0) p2076578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h28 h50 h58 h60 h64 h93 h94 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u86 := (R (R (R Z4011 u22 22) u50 50) u114 114)
  have u26 := (R (R (R Z4028 u50 50) u90 90) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u62 := (R (R (R Z4156 u50 50) u114 114) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076578 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u86 Z1220 86),(R u101 Z2736 101),(R u1 Z15 1)⟩,⟨(R (R Z436 u89 89) u105 105),Z1586,Z3231,(R (R Z436 u89 89) u105 105)⟩,⟨Z683,Z2022,Z3746,Z683⟩,⟨(R Z943 u3 3),(R u106 Z2368 106),(R (R Z4157 u50 50) u114 114),(R Z943 u3 3)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2824,(R u65 Z71 65)⟩,⟨Z496,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z3312 u124 124) u126 126),Z496⟩,⟨(R u71 Z745 71),(R u122 (R u106 Z2159 106) 122),(R (R Z3954 u50 50) u114 114),(R u71 Z745 71)⟩,⟨Z1000,Z2435,Z1000,Z1000⟩⟩,⟨⟨Z187,Z1425,Z2909,Z187⟩,⟨Z547,(R (R Z1761 u97 97) u114 114),Z3390,Z547⟩,⟨Z785,(R u60 Z2231 60),Z3994,Z785⟩,⟨(R (R u86 Z1124 86) u94 94),Z2600,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩⟩,⟨⟨(R u7 Z340 7),Z1558,(R u57 Z3010 57),(R u7 Z340 7)⟩,⟨Z595,Z1866,Z3551,Z595⟩,⟨Z808,(R Z2274 u124 124),Z4106,Z808⟩,⟨Z1182,(R u60 Z2655 60),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u86 Z1224 86),(R u62 Z2767 62),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u26 Z452 26),(R u93 Z1591 93),(R (R Z3235 u64 64) u191 191),(R u26 Z452 26)⟩,⟨(R Z703 u94 94),Z2031,Z3757,(R Z703 u94 94)⟩,⟨Z952,Z2385,Z952,Z952⟩⟩,⟨⟨Z158,Z1353,Z2837,Z158⟩,⟨Z512,Z1652,Z3319,Z512⟩,⟨Z764,Z2185,Z3968,Z764⟩,⟨Z1019,(R (R Z2459 u64 64) u176 176),Z1019,Z1019⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z1444 u90 90) u124 124),(R u57 Z2922 57),(R u86 Z290 86)⟩,⟨Z557,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3424,Z557⟩,⟨Z791,(R u60 Z2242 60),Z4043,Z791⟩,⟨(R u7 Z1135 7),(R Z2615 u179 179),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1563,(R u57 Z3014 57),(R u7 Z344 7)⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 Z1891 101),Z3632,(R (R Z625 u5 5) u29 29)⟩,⟨(R (R Z859 u89 89) u113 113),(R u62 Z2332 62),Z4113,(R (R Z859 u89 89) u113 113)⟩,⟨Z1199,(R u60 Z2665 60),Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1228,(R (R Z2800 u114 114) u126 126),(R u1 Z43 1)⟩,⟨Z467,Z1597,(R (R Z3259 u123 123) u125 125),Z467⟩,⟨(R u7 Z713 7),Z2053,Z3823,(R u7 Z713 7)⟩,⟨(R Z969 u67 67),Z2394,(R Z969 u67 67),(R Z969 u67 67)⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1365 u28 28) u155 155),Z2863,(R Z163 u3 3)⟩,⟨Z520,(R Z1656 u94 94),Z3327,Z520⟩,⟨Z772,(R Z2195 u171 171),Z3975,Z772⟩,⟨(R u93 (R u86 Z1054 86) 93),Z2482,(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R u57 Z2926 57),(R u7 Z304 7)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3443,(R (R Z571 u28 28) u140 140)⟩,⟨Z797,(R u106 Z2253 106),Z4049,Z797⟩,⟨(R u7 Z1148 7),(R Z2620 u179 179),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1577 u29 29),(R u57 Z3116 57),(R u71 Z368 71)⟩,⟨(R u93 Z637 93),(R u37 Z1908 37),Z3661,(R u93 Z637 93)⟩,⟨(R (R Z887 u22 22) u50 50),Z2344,Z4143,(R (R Z887 u22 22) u50 50)⟩,⟨(R Z1205 u22 22),Z2680,(R Z1205 u22 22),(R Z1205 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1250 57),Z2811,(R u65 Z65 65)⟩,⟨(R u106 Z479 106),Z1608,Z3299,(R u106 Z479 106)⟩,⟨(R u71 Z733 71),Z2057,Z3939,(R u71 Z733 71)⟩,⟨(R (R Z992 u28 28) u148 148),Z2414,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z181,(R (R Z1389 u89 89) u123 123),(R (R Z2884 u64 64) u184 184),Z181⟩,⟨Z535,(R (R (R Z1737 u33 33) u42 42) u50 50),Z3382,Z535⟩,⟨Z776,(R (R Z2220 u105 105) u123 123),Z3987,Z776⟩,⟨(R u86 Z1103 86),Z2487,(R u86 Z1103 86),(R u86 Z1103 86)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u62 (R u26 Z1513 26) 62),(R u60 (R u57 Z3000 57) 60),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z581,(R Z1839 u164 164),Z3495,Z581⟩,⟨Z801,(R u106 Z2260 106),(R (R Z4073 u50 50) u114 114),Z801⟩,⟨(R u71 Z1169 71),(R (R Z2644 u113 113) u123 123),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u1 Z389 1),(R u93 Z1582 93),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u1 Z389 1)⟩,⟨(R Z673 u142 142),(R u101 Z1938 101),Z3668,(R Z673 u142 142)⟩,⟨Z924,(R u106 Z2356 106),Z4149,Z924⟩,⟨Z1213,(R (R Z2699 u114 114) u124 124),Z1213,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u86 Z1221 86),(R (R Z2748 u113 113) u125 125),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z440,Z1588,(R (R Z3232 u64 64) u191 191),Z440⟩,⟨(R Z699 u94 94),Z2025,Z3752,(R Z699 u94 94)⟩,⟨Z945,(R u106 Z2373 106),Z4158,Z945⟩⟩,⟨⟨Z87,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2829 u39 39),Z87⟩,⟨Z499,Z1637,(R (R Z3316 u124 124) u126 126),Z499⟩,⟨(R u71 Z748 71),(R u106 (R Z2165 u105 105) 106),Z3960,(R u71 Z748 71)⟩,⟨Z1002,Z2439,Z1002,Z1002⟩⟩,⟨⟨Z284,Z1426,Z2910,Z284⟩,⟨Z548,Z1765,Z3412,Z548⟩,⟨Z787,(R u60 Z2233 60),Z3998,Z787⟩,⟨(R (R u86 Z1126 86) u94 94),Z2606,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨(R u7 Z341 7),Z1559,(R u57 Z3011 57),(R u7 Z341 7)⟩,⟨Z596,Z1868,Z3608,Z596⟩,⟨(R u1 Z814 1),(R u37 Z2278 37),Z4107,(R u1 Z814 1)⟩,⟨Z1187,(R u60 Z2656 60),Z1187,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1225,(R (R Z2776 u22 22) u50 50),(R u1 Z37 1)⟩,⟨(R u26 Z454 26),(R u93 Z1592 93),(R (R Z3236 u64 64) u191 191),(R u26 Z454 26)⟩,⟨(R Z704 u94 94),(R Z2033 u39 39),Z3813,(R Z704 u94 94)⟩,⟨Z958,Z2388,Z958,Z958⟩⟩,⟨⟨Z159,Z1358,Z2841,Z159⟩,⟨(R Z514 u3 3),(R Z1653 u94 94),Z3321,(R Z514 u3 3)⟩,⟨Z765,(R Z2191 u171 171),Z3972,Z765⟩,⟨Z1021,(R (R Z2460 u64 64) u176 176),Z1021,Z1021⟩⟩,⟨⟨Z291,(R u93 Z1487 93),(R u57 Z2923 57),Z291⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3425,(R (R Z567 u28 28) u140 140)⟩,⟨Z794,(R u60 Z2243 60),(R (R Z4044 u50 50) u114 114),Z794⟩,⟨(R u7 Z1137 7),(R Z2616 u179 179),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z362 71),Z1571,(R u62 (R u57 Z3106 57) 62),(R u71 Z362 71)⟩,⟨(R u93 Z628 93),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3644,(R u93 Z628 93)⟩,⟨Z864,Z2333,Z4140,Z864⟩,⟨Z1200,Z2666,Z1200,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 (R u26 Z1239 26) 57),Z2806,(R u1 Z45 1)⟩,⟨(R u106 Z470 106),Z1598,(R (R Z3260 u123 123) u125 125),(R u106 Z470 106)⟩,⟨(R u7 Z714 7),Z2054,Z3854,(R u7 Z714 7)⟩,⟨Z970,Z2401,Z970,Z970⟩⟩,⟨⟨(R Z164 u3 3),Z1373,Z2869,(R Z164 u3 3)⟩,⟨Z522,Z1657,Z3328,Z522⟩,⟨Z773,(R (R Z2217 u105 105) u123 123),Z3979,Z773⟩,⟨(R u93 (R u86 Z1058 86) 93),Z2483,(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R u93 Z1497 93) u94 94) u125 125),(R u57 Z2927 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3469,(R (R Z572 u28 28) u140 140)⟩,⟨Z798,Z2254,Z4067,Z798⟩,⟨(R u7 Z1149 7),Z2626,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1579 u29 29),(R u57 Z3117 57),(R u71 Z370 71)⟩,⟨(R Z647 u69 69),(R u37 Z1911 37),Z3663,(R Z647 u69 69)⟩,⟨(R u86 Z891 86),(R u62 Z2345 62),Z4146,(R u86 Z891 86)⟩,⟨(R u86 Z1209 86),Z2683,(R u86 Z1209 86),(R u86 Z1209 86)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1251 57),Z2813,(R u65 Z66 65)⟩,⟨(R u106 Z481 106),(R (R (R Z1628 u28 28) u64 64) u160 160),Z3300,(R u106 Z481 106)⟩,⟨(R u71 Z739 71),(R u57 Z2076 57),Z3945,(R u71 Z739 71)⟩,⟨(R (R Z994 u28 28) u148 148),Z2418,(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z182,(R (R Z1390 u89 89) u123 123),(R (R Z2885 u64 64) u184 184),Z182⟩,⟨Z538,(R u106 Z1749 106),Z3384,Z538⟩,⟨Z777,(R (R Z2222 u105 105) u123 123),Z3991,Z777⟩,⟨(R u86 Z1109 86),(R u57 Z2499 57),(R u86 Z1109 86),(R u86 Z1109 86)⟩⟩,⟨⟨Z334,(R u62 Z1516 62),(R u60 (R u57 Z3001 57) 60),Z334⟩,⟨Z587,(R Z1842 u164 164),Z3500,Z587⟩,⟨Z802,(R u106 Z2262 106),Z4074,Z802⟩,⟨(R u71 Z1171 71),(R (R Z2646 u113 113) u123 123),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u1 Z401 1),(R u93 Z1583 93),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u1 Z401 1)⟩,⟨(R Z678 u142 142),(R u101 Z1939 101),Z3670,(R Z678 u142 142)⟩,⟨Z926,Z2359,Z4152,Z926⟩,⟨Z1215,(R u37 Z2703 37),Z1215,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u86 Z1222 86),Z2753,(R u65 Z21 65)⟩,⟨(R u26 Z443 26),Z1589,(R (R Z3233 u64 64) u191 191),(R u26 Z443 26)⟩,⟨(R Z701 u94 94),Z2028,Z3753,(R Z701 u94 94)⟩,⟨Z947,Z2382,Z4161,Z947⟩⟩,⟨⟨Z141,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2833,Z141⟩,⟨Z503,Z1641,Z3317,Z503⟩,⟨Z758,Z2170,Z3963,Z758⟩,⟨Z1008,(R (R Z2456 u64 64) u176 176),Z1008,Z1008⟩⟩,⟨⟨(R u86 Z285 86),Z1428,Z2911,(R u86 Z285 86)⟩,⟨Z550,Z1773,Z3413,Z550⟩,⟨Z788,(R u60 Z2240 60),Z4035,Z788⟩,⟨(R (R u86 Z1128 86) u94 94),Z2607,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩⟩,⟨⟨(R u7 Z342 7),Z1560,(R u57 Z3012 57),(R u7 Z342 7)⟩,⟨Z597,Z1870,Z3610,Z597⟩,⟨(R u65 Z840 65),(R u101 Z2317 101),(R (R Z4108 u50 50) u114 114),(R u65 Z840 65)⟩,⟨Z1189,Z2657,Z1189,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1226,(R u86 Z2783 86),(R u1 Z38 1)⟩,⟨(R u26 Z457 26),(R u93 Z1594 93),Z3247,(R u26 Z457 26)⟩,⟨Z705,(R Z2034 u39 39),Z3816,Z705⟩,⟨Z961,Z2389,Z961,Z961⟩⟩,⟨⟨Z160,(R (R Z1363 u28 28) u155 155),Z2850,Z160⟩,⟨(R Z515 u3 3),(R Z1654 u94 94),Z3322,(R Z515 u3 3)⟩,⟨Z768,(R Z2193 u171 171),Z3973,Z768⟩,⟨Z1022,(R (R Z2461 u64 64) u176 176),Z1022,Z1022⟩⟩,⟨⟨(R u86 Z293 86),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R u57 Z2924 57),(R u86 Z293 86)⟩,⟨(R (R Z569 u28 28) u140 140),Z1799,Z3427,(R (R Z569 u28 28) u140 140)⟩,⟨Z795,(R u106 Z2250 106),Z4045,Z795⟩,⟨(R u7 Z1139 7),(R Z2618 u179 179),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1572,(R u62 (R u57 Z3110 57) 62),(R u71 Z365 71)⟩,⟨(R u93 Z631 93),(R u37 Z1906 37),Z3645,(R u93 Z631 93)⟩,⟨(R u26 Z866 26),(R u62 Z2339 62),(R (R Z4141 u50 50) u114 114),(R u26 Z866 26)⟩,⟨Z1201,(R u60 Z2667 60),Z1201,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 (R u26 Z1244 26) 57),Z2807,(R u65 Z63 65)⟩,⟨(R u106 Z473 106),Z1604,(R (R Z3263 u123 123) u125 125),(R u106 Z473 106)⟩,⟨(R u7 Z722 7),Z2055,Z3866,(R u7 Z722 7)⟩,⟨Z971,(R Z2404 u39 39),Z971,Z971⟩⟩,⟨⟨Z178,Z1384,Z2875,Z178⟩,⟨Z525,(R Z1658 u94 94),Z3351,Z525⟩,⟨Z774,(R Z2218 u105 105),Z3982,Z774⟩,⟨(R u93 Z1064 93),Z2484,(R u93 Z1064 93),(R u93 Z1064 93)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R u57 Z2928 57),(R u71 Z320 71)⟩,⟨Z577,Z1818,Z3488,Z577⟩,⟨Z799,Z2256,Z4071,Z799⟩,⟨(R u71 Z1163 71),(R (R Z2641 u113 113) u123 123),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z386,(R u93 Z1580 93),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z386⟩,⟨Z652,(R u37 Z1913 37),Z3665,Z652⟩,⟨(R u86 Z902 86),(R u62 Z2349 62),(R (R Z4147 u50 50) u114 114),(R u86 Z902 86)⟩,⟨(R u86 Z1210 86),Z2692,(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u26 Z1305 26),Z2815,(R u65 Z68 65)⟩,⟨(R u106 Z484 106),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3310,(R u106 Z484 106)⟩,⟨(R u71 Z740 71),(R u57 Z2080 57),Z3948,(R u71 Z740 71)⟩,⟨(R (R Z995 u28 28) u148 148),Z2420,(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z184,(R (R Z1391 u89 89) u123 123),Z2907,Z184⟩,⟨(R Z541 u67 67),(R u106 Z1753 106),Z3385,(R Z541 u67 67)⟩,⟨Z778,Z2223,Z3992,Z778⟩,⟨(R u86 Z1121 86),(R u57 Z2503 57),(R u86 Z1121 86),(R u86 Z1121 86)⟩⟩,⟨⟨(R u7 Z337 7),(R u62 (R u26 Z1519 26) 62),(R u60 (R u57 Z3002 57) 60),(R u7 Z337 7)⟩,⟨Z593,(R Z1843 u164 164),Z3501,Z593⟩,⟨Z803,(R u106 Z2264 106),Z4075,Z803⟩,⟨(R u71 Z1172 71),(R u60 Z2652 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1584,Z3211,(R u65 Z415 65)⟩,⟨Z680,(R u101 Z1941 101),Z3689,Z680⟩,⟨Z932,(R u106 Z2362 106),(R (R Z4153 u50 50) u114 114),Z932⟩,⟨Z1217,(R u37 Z2706 37),Z1217,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u86 Z1223 86),(R u62 Z2755 62),(R u65 Z31 65)⟩,⟨(R u26 Z446 26),(R u93 Z1590 93),(R (R Z3234 u64 64) u191 191),(R u26 Z446 26)⟩,⟨(R Z702 u94 94),Z2029,Z3756,(R Z702 u94 94)⟩,⟨Z948,Z2383,Z4164,Z948⟩⟩,⟨⟨Z156,Z1341,Z2834,Z156⟩,⟨Z509,Z1642,Z3318,Z509⟩,⟨Z761,Z2183,Z3965,Z761⟩,⟨Z1017,(R (R Z2458 u64 64) u176 176),Z1017,Z1017⟩⟩,⟨⟨(R u86 Z287 86),Z1437,(R u57 Z2919 57),(R u86 Z287 86)⟩,⟨Z553,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3415,Z553⟩,⟨Z790,Z2241,Z4042,Z790⟩,⟨Z1129,Z2613,Z1129,Z1129⟩⟩,⟨⟨(R u7 Z343 7),Z1562,(R u57 Z3013 57),(R u7 Z343 7)⟩,⟨Z598,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3613,Z598⟩,⟨(R u65 Z849 65),Z2329,Z4109,(R u65 Z849 65)⟩,⟨Z1191,(R u60 Z2664 60),Z1191,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1227,(R u86 Z2795 86),(R u1 Z39 1)⟩,⟨(R Z462 u42 42),(R u93 Z1595 93),(R (R Z3258 u123 123) u125 125),(R Z462 u42 42)⟩,⟨(R u7 Z710 7),Z2051,Z3820,(R u7 Z710 7)⟩,⟨(R Z966 u67 67),Z2392,(R Z966 u67 67),(R Z966 u67 67)⟩⟩,⟨⟨Z161,(R (R Z1364 u28 28) u155 155),Z2859,Z161⟩,⟨(R Z519 u3 3),(R Z1655 u94 94),Z3324,(R Z519 u3 3)⟩,⟨Z770,(R Z2194 u171 171),(R (R Z3974 u50 50) u114 114),Z770⟩,⟨(R u93 (R u86 Z1051 86) 93),Z2475,(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R u57 Z2925 57),(R Z295 u69 69)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3430,(R (R Z570 u28 28) u140 140)⟩,⟨Z796,(R u106 Z2251 106),Z4046,Z796⟩,⟨(R u7 Z1146 7),(R Z2619 u179 179),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1574 u29 29),(R u62 (R u57 Z3111 57) 62),(R u71 Z367 71)⟩,⟨(R u93 Z635 93),(R u37 Z1907 37),Z3651,(R u93 Z635 93)⟩,⟨(R u26 Z878 26),(R u62 Z2343 62),Z4142,(R u26 Z878 26)⟩,⟨Z1202,Z2679,Z1202,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 (R u26 Z1245 26) 57),Z2808,(R u65 Z64 65)⟩,⟨Z477,Z1606,Z3298,Z477⟩,⟨(R u7 Z725 7),Z2056,Z3868,(R u7 Z725 7)⟩,⟨Z982,Z2411,Z982,Z982⟩⟩,⟨⟨Z179,(R Z1388 u89 89),(R (R Z2881 u64 64) u184 184),Z179⟩,⟨Z529,Z1712,Z3359,Z529⟩,⟨Z775,(R (R Z2219 u105 105) u123 123),Z3984,Z775⟩,⟨(R u93 Z1067 93),Z2486,(R u93 Z1067 93),(R u93 Z1067 93)⟩⟩,⟨⟨(R u71 Z321 71),(R u26 Z1512 26),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u71 Z321 71)⟩,⟨Z579,Z1825,Z3489,Z579⟩,⟨Z800,Z2258,Z4072,Z800⟩,⟨(R u71 Z1167 71),(R (R Z2642 u113 113) u123 123),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z387,(R u93 Z1581 93),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z387⟩,⟨Z665,(R u101 Z1933 101),Z3666,Z665⟩,⟨Z917,(R Z2351 u42 42),Z4148,Z917⟩,⟨(R u86 Z1212 86),(R (R Z2697 u114 114) u124 124),(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2817,(R u65 Z69 65)⟩,⟨Z493,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z3311 u124 124) u126 126),Z493⟩,⟨(R u71 Z742 71),(R u122 (R u106 Z2155 106) 122),Z3953,(R u71 Z742 71)⟩,⟨Z999,(R Z2432 u103 103),Z999,Z999⟩⟩,⟨⟨Z185,(R (R Z1393 u89 89) u123 123),Z2908,Z185⟩,⟨Z546,(R u106 Z1756 106),Z3386,Z546⟩,⟨Z779,(R u60 Z2229 60),(R (R Z3993 u50 50) u114 114),Z779⟩,⟨(R (R u86 Z1123 86) u94 94),Z2594,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩⟩,⟨⟨(R u7 Z339 7),Z1553,(R u60 (R u57 Z3003 57) 60),(R u7 Z339 7)⟩,⟨Z594,Z1845,Z3545,Z594⟩,⟨Z804,Z2267,Z4078,Z804⟩,⟨(R u71 Z1175 71),Z2653,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1585,Z3226,(R u65 Z424 65)⟩,⟨Z682,Z1957,Z3696,Z682⟩,⟨(R Z938 u3 3),(R u106 Z2366 106),(R (R Z4154 u50 50) u114 114),(R Z938 u3 3)⟩,⟨(R u86 Z1219 86),(R u101 Z2729 101),(R u86 Z1219 86),(R u86 Z1219 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076578 ok2076578)
