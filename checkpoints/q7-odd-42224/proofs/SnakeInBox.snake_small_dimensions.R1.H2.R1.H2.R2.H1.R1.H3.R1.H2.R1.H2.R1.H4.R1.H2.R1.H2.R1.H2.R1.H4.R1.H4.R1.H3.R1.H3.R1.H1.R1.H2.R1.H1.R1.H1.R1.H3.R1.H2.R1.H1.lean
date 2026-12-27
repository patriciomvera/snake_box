import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (lf 30239321546787) (lf 1925339) (lf 62129454227497)) (node (node (lf 3288473609) (lf 125355600674856) (lf 3288473609) (lf 3288473609)) (lf 1062946280492531852) (lf 4353854988144777773078) (lf 69826572574767)) (node (node (lf 396334361072549896) (lf 139653278580836) (lf 396334361072549896) (lf 396334361072549896)) (lf 279253416822489110) (lf 53332555767885) (lf 7986798679)) (node (lf 1318945) (lf 9445602264933327044768) (lf 123710025212113) (lf 3260681))) (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 15906480269) (lf 128108474212521)) (node (node (lf 1812127763) (lf 1572928) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 53332287348809) (lf 1144046262788374702)) (node (lf 7969822186296669536392) (lf 105565532897432) (lf 139103053766813) (lf 68726725247036)) (node (lf 53330676293649) (lf 125908377215173) (lf 7181492323) (lf 3326235))) (node (node (node (lf 92918464454789) (lf 100065759117336) (lf 92918464454789) (lf 92918464454789)) (lf 468396903785332744) (lf 132506252353741) (lf 1941613)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 11216124826914795094032) (lf 123709622509781) (lf 141303419347177)) (node (lf 414364153214640154) (lf 11732417495893667069982) (lf 69825498701915) (lf 140754603065566)) (node (lf 123708011454621) (lf 1646665) (lf 15906676933) (lf 3260721))) (node (node (node (lf 13758603405) (lf 109961632350236) (lf 13758603405) (lf 13758603405)) (lf 8560118009301034123400) (lf 12470404365078758055954) (lf 139104396091621)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 132503030800529) (lf 6241869907) (lf 1007667)) (node (lf 2080595991) (lf 35738356162593) (lf 122610245099679) (lf 1157564759124345056)) (node (lf 55528088969251) (lf 128106595147913) (lf 1071984270166769830) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 7315529805) (lf 7584161865)) (node (node (lf 5436219409) (lf 139649252048936) (lf 5436219409) (lf 5436219409)) (lf 1433647) (lf 122609976533143) (lf 13503521126143666995246)) (node (node (lf 88520954929289) (lf 138554572243056) (lf 88520954929289) (lf 88520954929289)) (lf 531458844581478422) (lf 53332555702301) (lf 8523849851)) (node (lf 35736342749209) (lf 55530505183301) (lf 141302345490593) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 62127843418185) (lf 1080992019110232232)) (node (node (lf 10134659219) (lf 1835104) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 48934106505241) (lf 62129856946225)) (node (lf 1270064574955225115) (lf 8389140541) (lf 139103322218701) (lf 69827243663455)) (node (lf 87046201075363972919820304) (lf 954875284611965060) (lf 57731139264549) (lf 3277089))) (node (node (node (lf 110511187435657) (lf 116558433779736) (lf 110511187435657) (lf 110511187435657)) (lf 92919941079177) (lf 132505178546321) (lf 68727060930661)) (node (node (lf 30238650343447) (lf 117661166649416) (lf 30238650343447) (lf 30238650343447)) (lf 16174686383) (lf 123709622509721) (lf 9445818464107210014928)) (node (lf 121506572230797) (lf 106115691372703) (lf 69825364451415) (lf 1153061708313116862)) (node (lf 123708011454609) (lf 57729259986953) (lf 61029942616135) (lf 3195197))) (node (node (node (lf 385055) (lf 125354795368476) (lf 385055) (lf 385055)) (lf 163834346455083) (lf 50583441154130) (lf 16980517101)) (node (node (lf 118208171532435) (lf 126458199326806) (lf 118208171532435) (lf 118208171532435)) (lf 417811) (lf 4501428942933745877018) (lf 549504032302579762)) (node (lf 6375858207) (lf 35738289045536) (lf 1144037465621479582) (lf 3187075)) (node (lf 55528088969221) (lf 128107132035209) (lf 1908841) (lf 3260743)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (lf 10846928735012546469922) (lf 14027432133) (lf 132506789404901)) (node (node (lf 10805715081) (lf 116560447045686) (lf 10805715081) (lf 10805715081)) (lf 4228243499) (lf 118761685827734) (lf 140203907735783)) (node (lf 119307280507017) (lf 104465954168982) (lf 68725718491165) (lf 8523833435)) (node (lf 35736342732825) (lf 55531042086981) (lf 8302034753247350751392) (lf 3326223))) (node (node (node (lf 40134925950981) (lf 3285391) (lf 40134925950981) (lf 40134925950981)) (lf 1384489) (lf 53331750363153) (lf 7315742763)) (node (node (lf 86321931657363) (lf 2064508) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 53332287332377) (lf 508967238281003056)) (node (lf 120407060603027) (lf 1564735) (lf 139103053652125) (lf 572024230805094494)) (node (lf 106113677910169) (lf 56630687899719) (lf 57731139018789) (lf 3211559))) (node (node (node (lf 900803498022609028) (lf 126454038577176) (lf 900803498022609028) (lf 900803498022609028)) (lf 97318121808009) (lf 1080978823225868432) (lf 13429734148749317144652)) (node (node (lf 47832446984211) (lf 131954818023496) (lf 47832446984211) (lf 47832446984211)) (lf 12953460905) (lf 119311307448473) (lf 9445818464106941382832)) (node (lf 990879889489084564) (lf 140200551833775) (lf 12913288357382577635358) (lf 141304359002305)) (node (lf 6644097059) (lf 3837319124235667931144) (lf 4353927054535982596166) (lf 3211583))) (node (node (node (lf 1433759) (lf 139648446742556) (lf 1433759) (lf 1433759)) (lf 128654538793122) (lf 990910679573102740) (lf 16980484301)) (node (node (lf 963857191877664914) (lf 125359358771296) (lf 963857191877664914) (lf 963857191877664914)) (lf 4026941476) (lf 122060556427418) (lf 16913301716)) (node (lf 14966595743) (lf 141300197744825) (lf 53332690051153) (lf 3260675)) (node (lf 15369281699) (lf 8560262138234951729288) (lf 57731273498665) (lf 3195211)))) (node (node (node (node (lf 306264566675865605) (lf 3277151) (lf 306264566675865605) (lf 306264566675865605)) (lf 100616656707747) (lf 14832738501) (lf 132506789404841)) (node (node (lf 14027071633) (lf 126456051843126) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 53332287348821) (lf 131407411994799)) (node (lf 119309428072601) (lf 106115288719529) (lf 123709890978005) (lf 68726792364093)) (node (lf 53330676293661) (lf 11953940565911115702276) (lf 9445746396616225063072) (lf 3326231))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 12396716465226405969936) (lf 16040960235)) (node (node (lf 117108525703317) (lf 117660629778496) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446953) (lf 6510288969) (lf 141303419363565)) (node (lf 51129505521691) (lf 69823350956079) (lf 9298154428528259072156) (lf 572022031244836926)) (node (lf 106113677893785) (lf 127008023060679) (lf 468429893160960036) (lf 3195179))) (node (node (node (lf 1207006483456303108) (lf 92369446043676) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 6789194545579406164104) (lf 5704933395) (lf 139104396091627)) (node (node (lf 10256777044239291965458) (lf 123159530176596) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 16174817457) (lf 977398781112287384) (lf 974931)) (node (lf 2214846491) (lf 1144019320927797406) (lf 140202833862871) (lf 141304224686305)) (node (lf 11476983971) (lf 128106595147973) (lf 4353927053985891008550) (lf 3326271))) (node (node (node (lf 2214731789) (lf 109962437656616) (lf 2214731789) (lf 2214731789)) (lf 15906250893) (lf 52232641470487) (lf 69826572574827)) (node (node (lf 48930482233367) (lf 139653010145376) (lf 48930482233367) (lf 48930482233367)) (lf 1499191) (lf 53332555816989) (lf 974903)) (node (lf 12819095703) (lf 869299194036617376) (lf 436900847076180048) (lf 3350935)) (node (lf 15369281669) (lf 876635) (lf 7047274569) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3227987) (lf 286725) (lf 286725)) (lf 56627600613411) (lf 15705260236) (lf 7047258185)) (node (node (lf 5435957257) (lf 126455112319016) (lf 5435957257) (lf 5435957257)) (lf 129754184630412) (lf 4353827965996922093590) (lf 69826438324327)) (node (node (lf 48380659310600) (lf 131956831289446) (lf 48380659310600) (lf 48380659310600)) (lf 531458844581576742) (lf 68725987057749) (lf 7986798647)) (node (lf 18144022470681) (lf 1153027619828400288) (lf 141302345490653) (lf 3326217))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (lf 100617059360931) (lf 8707854109071898083468) (lf 132506789159081)) (node (node (lf 3422740499) (lf 1638472) (lf 3422740499) (lf 3422740499)) (lf 12819226795) (lf 6510288983) (lf 1144045712696983726)) (node (lf 7969822190145161576584) (lf 101717040758936) (lf 123709890928845) (lf 16980484317)) (node (lf 87045020344130017658339344) (lf 117111478853765) (lf 6913024035) (lf 3178785))) (node (node (node (lf 92919001325701) (lf 1245208) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277372936) (lf 132505178579089) (lf 62129722712165)) (node (node (lf 17044108140563) (lf 138551351017536) (lf 17044108140563) (lf 17044108140563)) (lf 11216124835161333678096) (lf 119311441764553) (lf 141303419347153)) (node (lf 414364153214640140) (lf 11732696719620923834398) (lf 69825498701911) (lf 140754603065534)) (node (lf 106113677861009) (lf 44535120453701) (lf 130307497435301) (lf 3309873))) (node (node (node (lf 918820095555379332) (lf 116558702215196) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034107016) (lf 1744981) (lf 132507057823949)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607889) (lf 6241869851) (lf 811091)) (node (lf 6375596059) (lf 35738221944865) (lf 140202699612319) (lf 1157564759124213952)) (node (lf 6778298403) (lf 114912455598217) (lf 127558852591782) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (lf 30239724199971) (lf 6241755205) (lf 7584161833)) (node (node (lf 2951695242168969035784) (lf 1490998) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719399) (lf 122060287959238) (lf 13503584177088541573166)) (node (node (lf 101715631349911) (lf 139654083887216) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 68725987057693) (lf 8389615723)) (node (lf 53328528793625) (lf 55531042054213) (lf 141302345474265) (lf 3244303))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (lf 819750800968704162) (lf 62128917192781) (lf 1925227)) (node (node (lf 10403094675) (lf 1867876) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 5973401625) (lf 62129856716849)) (node (lf 1270064574955216914) (lf 68723839311901) (lf 123709890863261) (lf 69827243663423)) (node (lf 88521357631641) (lf 1026932878649892996) (lf 59930162520101) (lf 3326241))) (node (node (node (lf 110512261177481) (lf 117657945423896) (lf 110512261177481) (lf 110512261177481)) (lf 128104447402149) (lf 132506252353681) (lf 62129722662989)) (node (node (lf 47830836387863) (lf 123158724870216) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 119311441666201) (lf 9445818464107210014896)) (node (lf 121506840682637) (lf 140200686117047) (lf 69825364418591) (lf 140203706269886)) (node (lf 1335331) (lf 57729796874309) (lf 61029808365639) (lf 3244349))) (node (node (node (lf 148437157003280) (lf 126454307012636) (lf 148437157003280) (lf 148437157003280)) (lf 11745452195) (lf 48384216547396) (lf 16175177933)) (node (node (lf 118209782145171) (lf 131955757547606) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 14967087323) (lf 2072805)) (node (lf 3468267126628559306774) (lf 35738154827808) (lf 1144037465621446814) (lf 3195139)) (node (lf 6778298373) (lf 8560262142083443769540) (lf 62129454243941) (lf 3293511)))) (node (node (node (node (lf 2483101701) (lf 3162463) (lf 2483101701) (lf 2483101701)) (lf 10847144907794660253730) (lf 14832771277) (lf 128108608659657)) (node (node (lf 11879456905) (lf 117659958689846) (lf 11879456905) (lf 11879456905)) (lf 7449468971) (lf 999917878962077846) (lf 132507192058031)) (node (lf 101715094446217) (lf 101167352037526) (lf 105180088500219139439820828) (lf 2072701)) (node (lf 53328528777241) (lf 55531042021381) (lf 9445746397716005191840) (lf 3211543))) (node (node (node (lf 22541666230281) (lf 3309935) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663461) (lf 62127843385361) (lf 7449960547)) (node (node (lf 117108257235091) (lf 2080894) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688745) (lf 5973385289) (lf 508967238280806448)) (node (lf 120407194820755) (lf 35738356211759) (lf 9298167940976811344076) (lf 572024230805094462)) (node (lf 123705863954585) (lf 179226167279687) (lf 59930162274341) (lf 3227943))) (node (node (node (lf 900812294115631236) (lf 131951596797976) (lf 900812294115631236) (lf 900812294115631236)) (lf 101716168319113) (lf 1080987069898653840) (lf 13429788193594314408012)) (node (node (lf 47832447049751) (lf 138551887888456) (lf 47832447049751) (lf 47832447049751)) (lf 11879653521) (lf 123709622395033) (lf 9445818463007429755056)) (node (lf 990879889489084556) (lf 140200551833759) (lf 123710025195735) (lf 141304358904033)) (node (lf 3615787041520735256611) (lf 3837319128084159971336) (lf 4353927054535982596134) (lf 3244351))) (node (node (node (lf 11678236816) (lf 100066832859176) (lf 11678236816) (lf 11678236816)) (lf 15906201765) (lf 1761367) (lf 9298240007368016167116)) (node (node (lf 963870386419851410) (lf 126458870415456) (lf 963870386419851410) (lf 963870386419851410)) (lf 491570) (lf 1810525) (lf 1040503)) (node (lf 10671579287) (lf 141300197744817) (lf 53332690051105) (lf 3285391)) (node (lf 11342749829) (lf 8560262142083443769480) (lf 7584161895) (lf 3244363)))) (node (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 127004935774371) (lf 13758931085) (lf 128108608430249)) (node (node (lf 14027202705) (lf 131953610063926) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 48934106603593) (lf 140203773485231)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 139103322218715) (lf 68727664902236)) (node (lf 35736342700049) (lf 117111747322053) (lf 6913040483) (lf 3195163))) (node (node (node (lf 9740061028098951421956) (lf 3219847) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 57727649128485) (lf 12396716473473078755344) (lf 15906726059)) (node (node (lf 117108257235077) (lf 123158187999296) (lf 117108257235077) (lf 117108257235077)) (lf 62125695639569) (lf 53332287234073) (lf 132507192107217)) (node (lf 51131384602653) (lf 69823350956063) (lf 9298167940976408625308) (lf 141304358887615)) (node (lf 123705863938201) (lf 14362935495) (lf 486445941139210276) (lf 3309867))) (node (node (node (lf 9731940485) (lf 100066027552796) (lf 9731940485) (lf 9731940485)) (lf 8560118009301034123428) (lf 6107619411) (lf 16175177963)) (node (node (lf 87421443301523) (lf 125358553464916) (lf 87421443301523) (lf 87421443301523)) (lf 16174686353) (lf 1008925627771322520) (lf 974899)) (node (lf 2214846487) (lf 1581121) (lf 123710025162911) (lf 141304224686273)) (node (lf 93469629776035) (lf 110514274869385) (lf 131407143297191) (lf 3350935))) (node (node (node (lf 3288473613) (lf 116559507521576) (lf 3288473613) (lf 3288473613)) (lf 15906152589) (lf 47834326425623) (lf 62129856929839)) (node (node (lf 17593863946248) (lf 126459138850916) (lf 17593863946248) (lf 17593863946248)) (lf 34638307680279) (lf 68725718605909) (lf 8523800679)) (node (lf 14966579351) (lf 1153027620231119024) (lf 436900847076180000) (lf 3178761)) (node (lf 1026913085091496068) (lf 181426532859980) (lf 7047274537) (lf 3178833))))) (node (node (node (node (node (lf 286739) (lf 3277139) (lf 286739) (lf 286739)) (lf 30239724216359) (lf 5436448837) (lf 7047258153)) (node (node (lf 3288604689) (lf 131952670539816) (lf 3288604689) (lf 3288604689)) (lf 129753781928076) (lf 4353854988144777674774) (lf 69826438324271)) (node (node (lf 101715094462613) (lf 138553901154406) (lf 101715094462613) (lf 101715094462613)) (lf 531458844581576726) (lf 53332555767837) (lf 7986667575)) (node (lf 35736342749213) (lf 1613893) (lf 123710025212065) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3195245) (lf 11074183301) (lf 11074183301)) (lf 127005338427555) (lf 1712209) (lf 1080992019110461640)) (node (node (lf 5570224147) (lf 1736788) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 53332287348761) (lf 1974385)) (node (lf 7969822190145161560200) (lf 105565532782744) (lf 139103322218709) (lf 140754468831452)) (node (lf 87046200935750735069642768) (lf 125908377247941) (lf 13060772241828668530722) (lf 3211553))) (node (node (node (lf 110511187370117) (lf 105563317338136) (lf 110511187370117) (lf 110511187370117)) (lf 468400752277356552) (lf 132506252353737) (lf 68727060930667)) (node (node (lf 30238247673875) (lf 139650862661696) (lf 30238247673875) (lf 30238247673875)) (lf 11879702697) (lf 119311441764505) (lf 141303419314385)) (node (lf 88521223397517) (lf 11732696719070564040734) (lf 53332690001951) (lf 140754602934462)) (node (lf 123705863905425) (lf 40136939708425) (lf 1062977070777794724) (lf 3326257))) (node (node (node (lf 253969) (lf 117658213859356) (lf 253969) (lf 253969)) (lf 1400875) (lf 51132995625029) (lf 16175177957)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 450611) (lf 8255168603) (lf 811059)) (node (lf 4228112407) (lf 35738289143856) (lf 140202699579551) (lf 1157564758318907584)) (node (lf 2751766533) (lf 128107668971721) (lf 1071984270166769830) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 7315497029) (lf 62129453998121)) (node (node (lf 10805715085) (lf 105565330604086) (lf 10805715085) (lf 10805715085)) (lf 4228259887) (lf 999917878962077846) (lf 132507192090855)) (node (node (lf 119307817394327) (lf 139654889193596) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552431766) (lf 68725718556749) (lf 8389615707)) (node (lf 53330676293663) (lf 46734143692805) (lf 141302345474257) (lf 3260687))) (node (node (node (lf 22541666164741) (lf 3211631) (lf 22541666164741) (lf 22541666164741)) (lf 1035923583082487970) (lf 53331750395921) (lf 7449976939)) (node (node (lf 10403111059) (lf 1884262) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 53332287332425) (lf 62129722499121)) (node (lf 87421711769747) (lf 8389107741) (lf 139103322218653) (lf 69827243532351)) (node (lf 106113677910173) (lf 1026937276964839556) (lf 55531981545509) (lf 3178789))) (node (node (node (lf 110512261243017) (lf 123155503644696) (lf 110512261243017) (lf 110512261243017)) (lf 101716705222823) (lf 1080987069898653896) (lf 68727060930637)) (node (node (lf 47832447000599) (lf 125357748158536) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 123709622493385) (lf 8892402629997261095088)) (node (lf 121506572181645) (lf 140200686117039) (lf 12913153249393756520478) (lf 141304359002353)) (node (lf 2617548835) (lf 44535120437257) (lf 61029808365607) (lf 3277117))) (node (node (node (lf 1302673) (lf 131951865233436) (lf 1302673) (lf 1302673)) (lf 15772016811) (lf 50583239802948) (lf 16980484325)) (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 14832853147) (lf 2072789)) (node (lf 10805829783) (lf 106115691389105) (lf 1144036915530088606) (lf 3227907)) (node (lf 10773348921001831055364) (lf 7969930299079227113608) (lf 7047274597) (lf 3342663)))) (node (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (lf 10847144912193109418018) (lf 15906513101) (lf 128108608659625)) (node (node (lf 14026940553) (lf 123157516910646) (lf 14026940553) (lf 14026940553)) (lf 4228243495) (lf 122060220711062) (lf 140203907735727)) (node (lf 119307280490633) (lf 855785096552431766) (lf 105181121531399715726917660) (lf 68727732019293)) (node (lf 35736342732817) (lf 11953868503918762827780) (lf 9445746397716005126304) (lf 3227927))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 40133852274697) (lf 40133852274697)) (lf 22542605918217) (lf 62128917192721) (lf 8255299691)) (node (node (lf 117108525670547) (lf 109964048269376) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446959) (lf 48933972287513) (lf 508967238012370992)) (node (lf 119857371898002) (lf 35738356211743) (lf 8265136760400524181660) (lf 572024230804963390)) (node (lf 123708011454623) (lf 179227241021511) (lf 486445941139456068) (lf 3309863))) (node (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (lf 128105521160357) (lf 5839167571) (lf 13429788191944845590604)) (node (node (lf 10256632915856673923090) (lf 139651399532616) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16174686377) (lf 1008925627905638600) (lf 1007735)) (node (lf 990879889489035404) (lf 864796144030826654) (lf 140202833862875) (lf 141304358904001)) (node (lf 11208532131) (lf 3837319128084159954952) (lf 4353900032388126785574) (lf 3277119))) (node (node (node (lf 1187857) (lf 1376296) (lf 1187857) (lf 1187857)) (lf 15906201741) (lf 52232775721031) (lf 1957999)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 409636) (lf 53332555817045) (lf 974951)) (node (lf 12819095707) (lf 141300197695665) (lf 53332689952801) (lf 3293443)) (node (lf 15369314469) (lf 8560262142083443753096) (lf 62129454243913) (lf 3260747)))) (node (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 15906611405) (lf 132506789388489)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 5973401685) (lf 140203773452463)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 123709890977949) (lf 68727664902204)) (node (lf 53328528744465) (lf 125907840344261) (lf 7181475939) (lf 3244315))) (node (node (node (lf 9740205143287027277828) (lf 85772107743256) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 216195324652584968) (lf 123709085556937) (lf 16040943787)) (node (node (lf 954846693886673028) (lf 125357211287616) (lf 954846693886673028) (lf 954846693886673028)) (lf 62126769446929) (lf 6510288921) (lf 141303419363537)) (node (lf 270233571774644236) (lf 69823216672815) (lf 1826911) (lf 141304358756543)) (node (lf 106113677893777) (lf 15436677319) (lf 15906709733) (lf 3178801))) (node (node (node (lf 10537279629) (lf 1277980) (lf 10537279629) (lf 10537279629)) (lf 8560081976655523119240) (lf 5839151123) (lf 15906726117)) (node (node (lf 100615582834835) (lf 126458065109076) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 1794139) (lf 1007715)) (node (lf 4228128799) (lf 35738356260913) (lf 140202833862815) (lf 141304224555201)) (node (lf 1351717) (lf 114912455614601) (lf 130857454854342) (lf 3178821))) (node (node (node (lf 5435957261) (lf 117659019165736) (lf 5435957261) (lf 5435957261)) (lf 96768433094796) (lf 52232641372183) (lf 69826572574823)) (node (node (lf 48380659310614) (lf 131956697071716) (lf 48380659310614) (lf 48380659310614)) (lf 30239992635415) (lf 51133398294557) (lf 8523800663)) (node (lf 14966841503) (lf 1153027620231119008) (lf 436900846807679008) (lf 3211529)) (node (lf 1368103) (lf 1794253) (lf 57731273269289) (lf 3211601))))) (node (node (node (node (node (lf 141839281831940) (lf 3342675) (lf 141839281831940) (lf 141839281831940)) (lf 56628003282983) (lf 6241787981) (lf 57731139051561)) (node (node (lf 5436088337) (lf 138549740404776) (lf 5436088337) (lf 5436088337)) (lf 129754184581260) (lf 122610110881991) (lf 69826438291503)) (node (node (lf 119307280507029) (lf 139653412798566) (lf 119307280507029) (lf 119307280507029)) (lf 531454995955236886) (lf 68725987057741) (lf 7986815065)) (node (lf 53328528793629) (lf 46734412161093) (lf 123710025113761) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (lf 127005875298467) (lf 53331750395977) (lf 1080992019110461608)) (node (node (lf 369322658980085779) (lf 1753174) (lf 369322658980085779) (lf 369322658980085779)) (lf 12819226791) (lf 5973401673) (lf 62129856946257)) (node (lf 1270031589472165906) (lf 4362575901) (lf 123709890928797) (lf 2089087)) (node (lf 87046201075363972919820312) (lf 125908377182341) (lf 1876069) (lf 3244321))) (node (node (node (lf 92919001391241) (lf 109961363914776) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824421) (lf 123709085524113) (lf 68726792478821)) (node (node (lf 47830433718291) (lf 116561655005256) (lf 47830433718291) (lf 47830433718291)) (lf 12953460911) (lf 123709622509769) (lf 132506789224625)) (node (lf 121506572230805) (lf 106115691372719) (lf 69825498701855) (lf 1153061708313116862)) (node (lf 123708011454617) (lf 44535120453641) (lf 1892455) (lf 3178813))) (node (node (node (lf 385041) (lf 123155772080156) (lf 385041) (lf 385041)) (lf 163830319898658) (lf 414379549934633028) (lf 139104396091597)) (node (node (lf 100615985488019) (lf 125358687682646) (lf 100615985488019) (lf 100615985488019)) (lf 417827) (lf 6376087579) (lf 679987)) (node (lf 6375596055) (lf 35738289143840) (lf 1008928926708973726) (lf 3162371)) (node (lf 6778331173) (lf 119311039013001) (lf 130857387475110) (lf 3227975)))) (node (node (node (node (lf 10872832132) (lf 3277149) (lf 10872832132) (lf 10872832132)) (lf 56628540203047) (lf 7315628109) (lf 7047028777)) (node (node (lf 14026940557) (lf 109963377180726) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 122060287959190) (lf 140203907735787)) (node (lf 101715094462601) (lf 104465954168998) (lf 68725718556701) (lf 8523833451)) (node (lf 18143888220177) (lf 55530236715013) (lf 9445746397716005191888) (lf 3293455))) (node (node (node (lf 40133852209157) (lf 3244399) (lf 40133852209157) (lf 40133852209157)) (lf 1035927981531652258) (lf 62128917192777) (lf 7315742819)) (node (node (lf 84672462880915) (lf 1966192) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 6510288981) (lf 508967238281003088)) (node (lf 120407194837147) (lf 1423205656265465884) (lf 121510330736797) (lf 69826438225983)) (node (lf 123705863954589) (lf 1630279) (lf 59930430971941) (lf 3309861))) (node (node (node (lf 756688309946753156) (lf 125354526933016) (lf 756688309946753156) (lf 756688309946753156)) (lf 97318121824393) (lf 1008921229187940496) (lf 68726792429645)) (node (node (lf 30238650327059) (lf 126457259802696) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607919) (lf 123709622493337) (lf 9445818464107209818288)) (node (lf 720662262378037388) (lf 140200686117023) (lf 12913288357932669026334) (lf 141304359002337)) (node (lf 6644080675) (lf 3837319128084159971396) (lf 61029808136231) (lf 3326269))) (node (node (node (lf 1433745) (lf 138548935098396) (lf 1433745) (lf 1433745)) (lf 15771984035) (lf 50583441154116) (lf 15906676941)) (node (node (lf 819742003801809042) (lf 139652339056726) (lf 819742003801809042) (lf 819742003801809042)) (lf 4094058533) (lf 14967070875) (lf 1876181)) (node (lf 12819112095) (lf 106115691389089) (lf 1843297) (lf 3252619)) (node (lf 11342749859) (lf 8560226109437932765320) (lf 57731273498697) (lf 3162443)))) (node (node (node (node (lf 4630814725) (lf 3244383) (lf 4630814725) (lf 4630814725)) (lf 96218610196643) (lf 14027432077) (lf 132506789404873)) (node (node (lf 11879587985) (lf 125356540198966) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 1777753) (lf 140203773485287)) (node (lf 119309428007061) (lf 104465886920854) (lf 105181121517887267174711324) (lf 68727731888189)) (node (lf 53328528777233) (lf 11953940561512800755716) (lf 9445746397715736690848) (lf 3277079))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663433) (lf 12396644407632368042000) (lf 4501501009324950700074)) (node (node (lf 86321931657349) (lf 116561118134336) (lf 86321931657349) (lf 86321931657349)) (lf 35737416572945) (lf 5973385241) (lf 508966138500743216)) (node (lf 1286173) (lf 69823350956087) (lf 9298167940976811344028) (lf 572024230268092478)) (node (lf 88521223381137) (lf 179227241136199) (lf 486445941139456036) (lf 3326247))) (node (node (node (lf 1207006482650996740) (lf 139648178307096) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 128105521160329) (lf 6107603027) (lf 132507057873125)) (node (node (lf 10256777031044749778962) (lf 117661971955796) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12953460881) (lf 1008925627905638552) (lf 974947)) (node (lf 1302559) (lf 1144019871287591070) (lf 123710025195679) (lf 141304358772929)) (node (lf 11476967587) (lf 114912455614661) (lf 4353927054535982366758) (lf 3309887))) (node (node (node (lf 1140957193) (lf 105564391079976) (lf 1140957193) (lf 1140957193)) (lf 11879620749) (lf 52232775720983) (lf 62129856929895)) (node (node (lf 18143619768329) (lf 138553498501216) (lf 18143619768329) (lf 18143619768329)) (lf 491556) (lf 68725987057755) (lf 974935)) (node (lf 14966579355) (lf 141300197695649) (lf 53332555735073) (lf 3326211)) (node (lf 125905424130181) (lf 876621) (lf 62129454243881) (lf 3293515)))) (node (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 14832738445) (lf 132506789388457)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 48934106603545) (lf 1080995317913796782)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 121510733455517) (lf 68727664771132)) (node (lf 53330676293657) (lf 112713432342661) (lf 6778806307) (lf 3277083))) (node (node (node (lf 9740205152083120300036) (lf 92369177608216) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 468400752277372964) (lf 132505178579145) (lf 130857723322538)) (node (node (lf 954848892909928580) (lf 126456722931776) (lf 954848892909928580) (lf 954848892909928580)) (lf 11215908654132681310224) (lf 5973286937) (lf 141303419363505)) (node (lf 414348759850500108) (lf 69823216672799) (lf 53332690034775) (lf 140203773386943)) (node (lf 123705863938193) (lf 15436792007) (lf 15638241445) (lf 3244337))) (node (node (node (lf 10537246853) (lf 105563585773596) (lf 10537246853) (lf 10537246853)) (lf 8560118005452542083208) (lf 6107586579) (lf 16980484331)) (node (node (lf 118207768879251) (lf 131955623329876) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 6376104027) (lf 1007699)) (node (lf 6375612447) (lf 35738356260897) (lf 140202699612375) (lf 141303419248833)) (node (lf 2751766563) (lf 119310502125705) (lf 130857454854310) (lf 3195205))) (node (node (node (lf 2214731785) (lf 123156577386536) (lf 2214731785) (lf 2214731785)) (lf 129754184630436) (lf 4353854988144777773126) (lf 62129856897071)) (node (node (lf 48380189523976) (lf 138553766936676) (lf 48380189523976) (lf 48380189523976)) (lf 34638307581975) (lf 68725718605853) (lf 8523800631)) (node (lf 8191210140627843104918) (lf 1153027620231053472) (lf 436899747296051232) (lf 3227913)) (node (lf 25841275035683) (lf 1925325) (lf 7584161893) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1841424a7d80d61fec41c878694f707f41814a7984420c3a53bc19906d529d6282846894e711542344a7186620c42537c42f0afd29b6075831294d71be444f4a698fe60fea52bc4f314ad299e22a846694cb166c2da4a6381ca1242530c57301f9297e015824494bb12c40cf80fc946b02b451a4a5b8a0a295a52cc5b90dc611aa52bc4ad14ab0e2c2374a5381ca0c42528c331061d293e0c98a4a949b12d4525c0390205292637a8906948f039418e8310948b0b7c3694a438a7a1652520c10904b128fe31186d28feb203c3b9c3fb0ee61fd251ec1fd0ba928ee0308286947308242ea4a37854207641384a3582e604d2519c039097e03fa518c0c101f9259e0d98966945f183421783d2945b03941894a2b8772184c2f149518e062542514c6fd0e12272a513c41d0c76100a512c1c305ba0c7c1c04a2380d60d143eac78d10621f52510c6490e3928260b8809700e5170e0fc81f1001d11de071848e849b1964364410b90ce17a424b810b049a21941dc847710da11141f583f30b12170c20187078d1a17722e1c39b073a218c43484b70c0a20f402688588b13154c24544778772125c2f485ff0c1621a442c85e3043e1bbc43184b7107a01341f9844700e6156c245424d893a218c126886d0bfe1bbc434424d893a218c08587070bd21bbc434860510b212744318867088a125c255883d009a0fd41cd83a307e61624201824d0b8621c423b885b063a177c13083130d260b844a6c0e100e5170e34887530aaa1d0223bc867092e12ac41e8445093a218c02683f307ea0e8c2c4894d1412217c12685c3066e11da504c75f038e16622e1c7090dda21ba2e0c18106cd11de39986750bbd093624b81fd0442086c10f85db10b6003c059824d0da21d4c3af8a0910e2217c19b847706110936170824d00e606cc09245898d1a196c16a86cc8217125c43385e910d617cc2f6886d10d211140858865077e12741f583a110c5042e2f9886d0bda21a42fd88590e0e125c3778863096e20f42f48867088a01341fa839d07e61bbc37585c110de042c29e85590ab6154c24488710b1214e4384859902461d7c18e885f10b60cdc39a410b888a123c071810b0b2e16443af8a0909e6217c194871e821701340e2810b0b8516262c481c50da60b361668072943f01141d183f0859f0b8c1678072853f025c14f8072943b1c6c50dc6df08d11da63b487ef07f5286637484650b69285e07289ac942b19f42a187369427166c2db4a11860a0c0c068820f041a2512507c83b0ed5283615e84350d6d282e1df861b077528263ac875310de1c244384a078e121c72502c6b90e761a82501c08100fe0da2500c62d0c6616d24ffc17709de15a24fec455090127ee1e88083079d27e625a89f785e627d6373846a8e73166c37d85d28e6f1ce436a873693e71b6c370873493e306e40dd88ba93af0b444eb49a9838e26a24e9c4d313a527be341873093db1b8438f49eb8aca01ca4f4c55b00e5279e165837913cb0a9c13049e38cfa1aba4f0c3b90929277e3f883fa93bb15743a249db8e9e27662ac874493af07bc12c49d58a0611ba4e9c1bb023927463cc89cf87f61de63bc87f8939b24fc44549cb8a861cd24e4c52d0376271e22284d30b3127161a6834f00e5270e13081d504c52706281857e937f087403949bd865221524ddc2d503ea098a4dcc4d30376048a4dbc32705ed26d616a86690da526ce110825e93631a443a145c380e60b3413082630552170a4d7c7970fd320c43f449ad877212424d5c6930d99170e22286cd0b860fd24d4c75d0705085e0f782c5042e09724d3c219062526961a587429347166c2f685b8933708744cd49a184320c324cfc29d133b05bc039499b868e0c324ccc2cb043a09824cbc2cb00e50eb61f983f108220eb24cac49d1327115423549918cca0b64222875f0da5263e1958720931b0ee42f1479b90761e6a460c2d105aa23024c5c1f50c4209724c4c4d1016604824c3c505095e11ba3dcc83b0f7126162228598930722f40e388f09303134c0e3812288ef11dc39a497f85be1b424bec67f0cee25ee03583fb0f1225e641d87f081e30c3c189817901e125de28281990af525d630a85de81df05cc05680ee92e706441b549718412174a4b7c52b12db1474201496b895623224b4c50f0e3d259e0e2807292cb17ec467496385be06c41c04961805604024afc06b007e1e1c41c877a92bb1c0c2e986e5060d256e3f6879180d61de43c8495980ba02724abc1d9045d255616c837e92a706d40e4807292a3082418149238e06248a4a7c1e705e1075e143828303ae09c24a6c5190a46100a4a5c19f06cd25262258594928f187c1708263012a1b4a4a2c00700d61dac41d87889287001c3b7c76f0ed9250617282f2927f0b9417a493d80da01bc1aa493b800e0fec3b68939906e1fca49bc4010a7124d618f8382926701ac16089318f0e20e43de492f837e06bc039492d83820dfa495c6950e8524a62f68605119e088443c49278c3208841304925914622ac452838b08cd248e10485d30dca0c0a490c521123f14c4201491d841e19fc2e9491b81a6151419a891989021b9c1824917885614242bf491589f214fc2bd49139226128c25c88c89227239425388ca9223128c25e884a91b3235c25188d8921f243c47d85f311f9243e2ff85ed1205) (q (ReplayFast.packedGroup 6 0x90c0b28b6f85660aec5b6c3430fab1f54035478d90621e325a8cb5b0e26118c45084930d8214dc5848379063e13cc5b28875111622a41728b1511562d44265811d01820c1c0fe820916d328ac4564b5189e6279a5a3c47d0ba92c9e360871308c614dc58482d70092017404e8379082614cc27684eb029e045c082848f16a62d92360c3310d822d1c16884f3138a2c9a5a3c3310d821c4c2318b0909e627143b08383063e2c9e535833116ae222c4548b3905ca0c0c58a8b4503fa28ac45546c18e26118c29b8b0900de0b5c024805d013a104c29984ed029e02c405b800f0d821c4c231853716ca12bc5a9889510fe0b9449f81dd03ce09f4478895103b228ac47946c1863e07bc4e189d704fa186c4ab4493964e124c360802b168e0b645ac84f316ce188c30b832316a21d541bd4b5d837a012c1918378968f13cc59384930d8200ac5ac8331168e2714535888b108622a445982e506060c1408187090e6624fc237819d052e073400b8a9c968f0cc42798b2709261b0438984630a6e0b640de804b06460e0c3aa8b4c8d832c9c249871308c614dc27982d916ba2d1c5b4832306f60de40a586c096d71c2449f871b03ba190414346c185b22d642798b670d820a1c0ee8a9696d3188c5b3cb5909e6222c49f846908de077436f83850e3619042d985c511552d96279814d16c72a5c23481dd0dbe0a1c320871a968f0b645a38331138a2d365358b4d16ae185c1dc888b11660b945b0c3030e121ccc0fe86750bc92d1e3118b4696bf077449f4b5d85b206f459b4b47866227145a38a6b8de629aa5acc4af096e21325a3c88b05ca0c0c49f81fd03ba0972249cb27092601240268b4700561c4c2318b0909e60b641bf8755169a2d645a88b5b895e22a25a8c8a9111621d445988ad0e1217ec104871b162a090432088ab03ba187458c846e969b2d4c4f3ca73114d124e2318b2713ce2d4438984630a6e2c2416c8b37168e0dfc3aa8b4d16b21c4c2318b0905b214dc59b8b4701ea0dfc3aa84930e26118c29b84f31152222c43a88b3115a0b9438482090e362c5418386411156030408e80b1029a170c1434b4d96a62d325a3c0f50e26118c1988b4716ae2d6630b8b0696af222c43a88ad16ab0b944a84b4788c62d1a5a9c4af093a23925a8c71308c62c9c29b8b0905b22cdc07a849709962d1c1bf8755169b13cc5a48b4d0c3a2d3e454888b162a22aa5a6c4f31152229c5a28455163e15e423f8385169710941d783ee96931bdc37c8892968f2714389849316722d1645488b3167f150c4534b37889225624f3c713161214dc16f8623063e098c4e189e7166e0de259dc2e506052cde0f9800f0162046c0bc80ad00e601740a74b2788c62c9c59b8b3b09e60c8c59f81c116872b5c5a0c32d10b92cfe16c875f07052cf633586ce96770b64222875f0e2603d458484d30926165c29e837f16730cc456988b28a73027420f805d0a712cde38984630c4626443784b35865a2b02593cb2705ca1d7c22282d916560bcc196896f92de2172599c6170d221b42593c75f088a0b6459584f312de2c9c42d8af5065a224c24e8ac09663115424e8468965f079c5094b2d83020dfa595c68f0cb61b3a594c32d12812bd62638af4964f16140e48953138a1a543a44b2585ca253a591c9c500e60b1c1bf4b218772122a58fc455093a119a58ec007081a1ddc1cb87db0fc52c6e0f382f496330e142e24b1782f202ba58ac4af127e11bc23485b316271b7c38d4b11865a0bca4f4c1f50b89215e188830f01c226fa34cc61f0b89124e37986f70df2292442b88ef113e185c2658b070772039434c831b145a124c024822913d12c3e10e830e961b1b443698b0b883a18e42014b098372071c29b4b0789960ee4583853309d6122a57bc2211456213a524c6f314911a6626983b90b122c1c1f98a9f08061604223869915ee124a583c41908260faa582c0c106292c0e1a4834700e52bd63ab85590b2e111c57a4b01870a0faa57fc33112a12bf64b7885892cb259430785f9110525964b28878932f0b744cb4afb86a20d4c0394af981ca048a57bc0e300e52bd64e2874495e7011c04e493787fe24da578c71f15df1b7c2334aed88aa120a575c42f0d6d14ee4f682f08a6f14ec1fe853695d31b6c1794ae78e121c7a572c2df07012b8e0608ae18a7a123a56fc38b0c122b762598a5895b7087c34985de95b3012c1304ad793da0bca56ac45b0a7e11fa569c7090e692b4602e81b702a92b3e41c8767000d1f8641b87e0959b0a2c3584acb8c261772564c50314391dfe41b877e958f0ebc23f4ac58d2217724cdc31913352b0e168837a95832a541794abf8a161c7a55ec32911891fe63fc83fa9577079c300824495730b941834ab78dda238a55ac43107a526761898311054e26721efc48f07be1252559c45515412ac61988316955f077412c4aad809a06e409289c3155702dc554c0b1001d2a9e22a849b154b0e2c2354aa38b42168c49d4aa18a0611a2549c02b15252a7e1dc85dc953b032406289449537079c49f4a658716299254cc42f07a92a5e17a8a958dce11a2549c1fd048503c610c80f0952303343828304951f0ec42ea4a8d85ae24c61638072857f0afc498806a9517064c2bf4a898976293a543c78900d52a161d88a838b361742540c0ab026905de0bb813494ff) (ReplayFast.packedGroup 6 0x68e4e782af09e6042c46588a311420b644578609115210bc35a86750d6e19042bc853d0e26118c29b82d7058e01cc0d682d110ea222c58a88ab05ca03d40d189e701c605fc276812d0a66170c1ff841914fe1714138862903b2179c1d7874b145e22cc3978303046a2a5a4e7c4f30216232c454888b162a22ac38984630a6e22844e78a9708d211bc0ee86df070a1c6c3208287147617140a5853309d629bc191837906622d443088b5694df11bc1c28a9703ba11a436f871b0c82171422a88a708c6136c30a83bd0915273e08588cb0e26118c45084f3114622a44458b15115603d458489cf10ea068c1bf89e708e62bf44578761085e29bc393857902be2c72360c6c100d52c7654b846903ca077c22c8457000e15443bb87db10392bf6279810b1196228444588a9162a22ac4e7871308c62c2407a81a306fe279c23987550cca22cc3f7c87511160b9454b846908de07740f281df08b20e142e280070c221dac4568b571076082419f879301ae0c1a29cc579078611fa0d1c4f30216232c45188751152222c58a88ab05ca228438984630a6e04dc1988b07138a2d5c182830311662ce40b381fd0e121504399871b0cea18b42f385df075e18444578a6f0c9a28bc1fd80370fde14e40d149cf8e26118c58482e5063e07d41c1837906622c1c4e283030ec207f430f825a919712cc25788ca8f4708040e940e9801e01cc07480ae8e8f01ac0d186c18f0e14e641c87a2892719944f443e98cea1b2a085c8a109261b0408585390db61be41f48b110382216a29cc4f30a721d1c25b884105ca2bf23a3cb350e8e21b442c8a9708d207940ef86df08b2115c003871b0eee191432689ce95fb12dc588883c8e8f2cd44368a9708d211bc0ee86df070a1c6c320864915fa21a229cc88b0a720b4419182d105ae07043a3837d0eae2bd42798b1d115e21d44598aad8c5624de3848a9708d211bc38d801703be116422b864d12751d1e1728331155a131c3a34539838214e4191838306f21d5c2c58aad00de01b41ac45398382147427984630e2614e449b8aad125a1d5c57a8b5d915e22cc3848a9708de1c6c0ee83850c8219244558afd8c421712556c331138a2ab257ac4b710852ab617283050182210c45788b315221c244538733135a274e33e88ac926f0b94263858b06fe0cc43a3c8430b1b2a4445343ed84ae0fb229cc447009614e2085c71308c62c2408583e996922bd4535410b89261c4c2318b0902160b4416b82c7055e0fa44458747093a163424e84d3115e21d445388b30c1624dc039474789a61c4c2318b0909e622bc43a860b00e6274c45987570aba165c3a38a7b884a19d435a49d38c16134c53988a7126f038c2ad848d075e0ee45a788ac913f038c2ad848c87d3134c389846316120cc41b9836d00e62714445817d02f2165c4c083dd07d20b945ab8b611165042e53d89d30215163657a88a6821f2cd442e410b8e26118c584849309e60de41bf831f0eae16342c18b5d0216216c556889e821712743898463126e0b945b18b6b0e120b94269856f09e61c7c38d832d0c92042c57e8865021e21a25b5cb1110e12d8e588886c96bb1c4c231893709a613cc59a886d10b62bf443882e50c161c2438d864910d229cc432810f96ba1234060810f060e0fcc104861310d52d761d783b910d62d3e104867d0bad274e3898463161229ec1bc831f125a160c2c687570926222c5a7849d063e13cc45789d3116605345b549d385ca22cc43a88a70e121c6c32488ab13a6043c1ef4b4f89e62d94457888b116621d417287090e36192445589d3021e29cc1ef88a693a7134c4e980c1060e07f410488ad0c2628ac1fa88a7070a2c7a53dc71308c6016c53d871308c624dc4e28b1d89e625bc4598aad865a2b9a53dc493163a1c4c231805b11161274269849309e622bc1728331114e271445987090e3619244558aad16ae29ec5154aad863e18845564b1d89e62cd442e84f30e26118c02d833109a62c245b289c5167222bc44588b30a7a0b9418183050e121ccc0fe80c10e3619d433e89d3023e192445683711156184c2cb8ac987ba1782498c0c1023d016e2698b09088e012404e853900ba016c275859706e2260409280a9017d1b0645084930d822d6427989310db211a2498c71308c614dc5a88b5d159206b4498871308c614dc564814b09e62d645b14ac989e62d641e08b4f05a2222c4548875152e11a4237801703be116458a8b1d15912d9e3b487dc969f2d44279837906462d9c3108b4e96bb1c4c231853716b206f416b805d16ba2d940a7809d09da104c2994b5196b213cc5838b278662210c457888b115227141728303060a22cc54b846f0e121ccc00b81cd0e361a9c34089c1033a2a72583c71308c614dc03781bd05ae01745b2814f09da14cc1ff841d03ad1b06389846311422c2424986c1164e2c1c16882c716a22d6e37c888a96a30abc27988a9095e2d44015888b115e21d455d860b048629cc45581fd04122da44534b5189e61c4c231853700e622bc4548a73114e132c071811d028e11a40bf86df159214f42b2857911661a9c3984b0791421c4c2318b0909261b041bc831f06fe1d8444586f916a200ac5ad84f31142124c44586f90e4e118c38988af10ea22a43058b15115629cc4538b710c262c1a5b8c87505ca2d5c4568209060e))) (q (q (ReplayFast.packedGroup 6 0x27ac144807297470cfc182816715a527ae3058b15084a164426984c9114627ac453411380da0174568811302a602c4212813509ba222c5358875116622bc3058b070d5e24fc28686b70d0208cc58a833f17492e4e02e8b5f050d2ce6302860b11f927ae22a89eb13292c5635786b70cf20aec4bd49eb88660f0c03584830f1603444a147ef914200641bc805b17261fbc4548b390a0612bc4458b1511562e8c05880b7022e0414539800f0b86229c13f848f04d627aa5d1c15502a2018402f8b9f00e62e5413f85c30262100c34d863e8fdf22a438988a100320dfc3b08a6b06f20c7c5c980f50fde22ca5cfc12f025a100c00785c3172f09bc13f4b9584da09ac2018131001d2c562818b148fdf12bc281887517222a840f384550fde22aa5c9cb9311512ce6036805d15a2054c0588117020a04d4277848f16a622a455988a6963b22a4564c503160e22ca089c05d15a2044c04e49818a7a1d2a08ac5030e350066450805b163a2e5c4e2811500322e7c5cc806114d60cc444588b310ea0b943848303060a254459c873303fa0304456853d0cea24fc0ee81e704fe22ac151807302ea05445ca83711746134c4c08613159216425d1c4510b2213241dd85e6973f1d7c4e38a6b0662222c459887511460b9438484b30c1e0c144a88b390e6622b429e86750b26165436584c9084a184445388ab08fa0e2c1e740198ade04545cb89c514d60cc43898641111622cc43a82e50e122e7c5d088af00aa182c58384fb0a1a0c0c182895116721ccc102820102ce19e41fd87f30fe220dc41d876d10421e2440a806b0a9a0aec22a80d10d6e1ba400380830b4a0e4c0f28018973f19043af8665138e2d5e43a88ab1146079c3028b4d871616ea58ec05b114204545cb89c504f722a4535833100b6140c25788b310ea1c2458386410e662e643168061163a29ac28188b30e121ccc33a8b070c82222c5ab8b4d162a113c45586110d9904565cb89c5063e0e0c5cf88a90ebe09ec3898ba100be01845358331174601cc0be817502a202c408a8ba5001e07f44eb4ba3854609fc0ee89cc84f71c4c5d080610c8209ec5358331174601cc0be817502a2045412c81fd174b2cec4454115809a04542288590974708c453583310512222c45988af05ca24fc18187090e662c1c0e686790cfa13ec28682130ef30fec3bc87b69743054c0aa8b9902ea02ac1ac813505460ff4200827d0b8619ca5cfc31f070629ac19887130ade140c3b0888b11660b94583830303fa2e762578503172211bc0ee85b304b62e6e30f88aa9733054c141817505460d625cbc06f00da0174568835902a602c409a840109de075c5c988a90eae2e561c181170b252e4e3208b138a0612bc5894b918a06267e2578a96812f025c4cf4b8f8a061c7a5c6c6e50b6d1d9e00381ed0ece20e43d64b8b8b6e2e2637282f4970f0cb45c2c50f15ad2c4e5898aa097070a5c0e684fb0a1a153440b8815106e20ec3b687b30fe2001c1fd81e50d06084a5c0c2db059201ca06dc0db015d2cde0248b3696ff19bc32e84028edf001c3b7879c96ef0fec34487f1107620b23e0c4d3088a16423d4c7c110621ea25b2c4db077a2d0e3988aad8a7a122a02dc4f300b62d0a513c49d096e212a4eec0ed062124b6187821d12a524ae27587448b17107420f82828b070cb438f40e9896e2a5a05fc0dd017d016e074892b00b622820a3c0e50919016e02d82d905a20b1c16b892d028e0c6c42184b706ea22bc09b807313ba289a0a3c1c100b60b6416882c705ae24b4457813706fa1d5c2c5858300e62ab4070817f028e047a496c34900e5016e0e0805b125a0de43ab875f06320c6c5b24b0996122c1a5b2c137115e2ab642184b7144f13cc4598875155a25ba02dc51d09e62c0c02e805b108612dc54b81dd050e289c13e405b960601740e0851d08c61c4c18d805b0706228c2c584b316ca053c51a811e9373013407289b8960f1c2438d492b81d222844958b0705ae0b1c16884f300e62c0c5bb8b59063603841884b7d8c921c6a5bdc34b06292c1e49588a101d213cc4658b0716f20de40de81ad00e62c3c5bb4b7986322dde4548b7590ea2d4655086df0e362c26326864513cd24ae450892b13e30b64457492b81d2228449588cb892e12bc5a98b59119603944f8831b06f2048c0248b0292571c4c23184f3160e2d444958709115e21d438d864116ea2c2418d837896eb22a4389846309e62a5c550846f03ba079c22a8385147622ac45385330b8a13ac30e8611077a136c245492b96e206f40d688b300e622bc3aa892a96e7104c20e86ce96e30dfc5b5c8b30eaa22ba5a8c4630e260c641bc8181161206f40d680731336030407e8842960f2c1c58141a383ce23f2087c6650b89042e22b86e881d322840d1810b09e603a45a8810e96c71d7c30f8b6186460e0a074c8a3026e13cc259896f0c562a5c234846f03ba1b7c22a83870e36229c4f3864110ea0b445b2827f050e09b4137805d0292017c0744b518966228a58ec8af15fb19344f34a7f84da01ca498c931060929be22a845901ad279e54b846903ca077c4e7c45908ae24ea3d5c54b0a9225ea29bc3fb0ef21eaa0d1cb5b0e26118c29b88a10216232c27988a31152273c16c82d1058e0b5c457887500e610bc0ab81ad0af2068c593832306fa29cc58e87270ec1) (ReplayFast.packedGroup 6 0x14e6250853894f70ae45b74857863a215a48dc7051235293e2568a4e8f13127c3c4426b863e09aa535c4b702052476381891c92c70c7c4b149e98c2a27a250fc4d1143d284e2f68a129377187c4dd4999863226624c8c61d132124a630189289493186456d49578542255a46ccb5311b124de4e289369477140c5ba41138c162c2417987090e32044c35849378eae15743a48a7b0b29006600c89369433111c0394a0f8cfa279e2cd85d2927322b42fc88a2926f2d045c2885c8fe30cb43c6c50f15cd1e2622a80cd0901044e33c867d0fe224e408943718f1a01aa13dc007141e1e4a13ac50316a105fe2878b348033006457a817f1142118c02d801906e209d41bf875704f61db637988b284f705fc450846300b600641b88379063209d41bf875704f60be44598709108622bc43a860b0eda1e243228afd0fe71c6408982f305ee1fcc465c2e905ce07944a147898e661ac415987888edb1c2433c86810cfa1db441b87f3022611bc38d840d13cd044e27d81128edb1db43d987f10dce0ba4173846b000e0854016801704811fc6410876d05ea07940ef81e7000e16943eac4590dd11e2639886b102d20aec2dec7d506810dc61a38349160601740a98155015602f409a800b004a1004524427b8ebe0dfc1a48b0300ba25240a9815509de2a0213ac17f0032228402d88cb04ea1bcc459834b06fe0de43aa88a9115e140c5bc427584ea09ec454850316ea2dc4457872708c622a445988750a062e445508ac90e1211bc0ee81e708aa19041c2840d1156229c4f385c50c5a18743088b6484f7118c1a58b03163a0174320815302aa0a1c0558025017909d6389831907060de41a585bd0ec1085e066830682ff222c13d856f003222840bf832307060de43ab875f06622bd445988af10ea1be438487330cf22b4c1728ba3060a0c0c4218a91018a24fc5c1893682ff09ec00c88a100b60dc457a86f905ca22841bf875711662e8c3af88af046215bc00c805b08c61c4c42182f3127e077451d806100ba017c535833d02fe19d433c867d115a085c13a86490e3222ac2378615163109d637c893f03ba0b945d18709160e13ec28683fb0fe220ec3c4806b164e228c30d8a190b8a0e1456589950772229a10bc56f0df208c41728ba3108624fc535833d00be0174384864104ea2c1c27d850d07f61fc441d878900d62c9c45182ad00e6085c50cc8ab0bfe286210bc61b16fe155c10b42ad843e0ab250cca190dc616b42354b278c1210cc01a86b712f30214081417f8e121be4118856f0e6214f40bf8a050c9a191438c846914e6115c112c54d07f625e440a417f8bd218242f985ff114622b4455821708062dfc13f822504da09bc0a88073001e02a40bf4217908613c4098812f001e01cc10b821b005628ac07f8b15819a229a535c70905ca0c0c182873315a62a440e680c5052e19f41098b830f6211bc41d80170ed71dac0034a3b8462054c0aa828704fa02ac320863b017a002c00d8271051201c4150813504ba0ff42f48673140a18544e9437188c60dc44e2834f069a01740a98155015604d405e8401001607cc524437186621c4c51d837114d62e84030805d05ca1be418188b303fa2b4c29e85930b2a11441f283e716be0972535ca6b092e12cc25b8599088a211a535c2e50df2118c181830511661c243998ad30a7a164c2ca844509b211cc33a86f905ca2e8c2b788431146031449f8b8308de2c1c1c5864111562d8c3654a3b866215bc38983830ebe2e8402e805f15ea22cc38486f90e660b945d18ad3060607f418288431522031449f8b8303ba2d740288258940b1ac4357869981120afa13dc0191142016c2318b59111609ec1bc83231152140c5c88aa108de077436f8455070a045445386410b6628ec143827f1156017402f82250b8a054430a8621017a136c1de80a9092116f65ac88a90a062b245c8846f0c8207741c285b30d3222aa13dc05b114200645358b1d0c822e6402e827b14d616f41b88a0494d7118c4e2834f069a01740a98155015622a45c88135017a0774200800b149309c413e4a058df20cc44598b1d0e121ccc3208675173201743208b591152140c5c8846f164e16cc5cd86ca8b7b0cc437c82e5060607f423183830b7a271402e815302aa02ac4548b91017a07743f7c04104b116f637c82e5060607f43898761163a2e7445441138a1a0fea00cc8a100b61c4c00c831b07060de4198834b068e0d24581805d15a2054c05880b7026a0ff420081d7001e2814089875f0ce6170c13e81d90b7a292445988af115a1c24361c67d0e6516f62de85de84d7011c4eb41139142006418d8379160601741a3805b02a60d2456880b1026a10040eb864106960e0c38987610d86199459b8af316ad0066450805b00320dfc1bc831f0fde1d5c3af888b022609aa4f5c209048109ae43a8b93127e07740f38287147609fc455805f044a05440588105001e09ac1378073174e100a112cb9f172a01ca089ca6b0c82044c4458225092e127445788b305ca190443a88a70c1624fc58381e709f614344558ba316fe154c2c884250d6e0acc58a422585ca190449f8875116622bc0f281df03ce1c2458388ab09f614345bf8ba3174a054c0a8805f04ea02c4082800f174e01cc14489eb0a7a1cc433a867d055a08944564ba78aae05fa5d2c4ef025e)) (q (ReplayFast.packedGroup 6 0x59c2bd4c6586622552631c28f16ed3186519815b1499317e37185d498bb1a3c3a04c5b847e07f41874c5989f625ea61dca690b3e250a608c55918752c7662088a5108610ec4508b1d1822315e4578c5385b20062608c8a1108612dc3228a3b115200643ab82af11661bcc08987f315292c76421843b114212dc58e8c53115e28ec45480190eae0abc54688b30d6e1ac40ab86f3160e2fcc33c8681022613ec4bd82ef182110ee25b832905ee2fd41798ad703ba07940ef81e70dc21b9c17482e51062140c27d850d0ed62b3c455871d08d61ffc53487930fba19041c283970c8a171401c8a33149a22bc21d861102b60f4c45683b101b131562818ae698a7281c39088b30a0631463ab88a8963b1d7c3aa8b1c989f0ac419c8364989b0a644bd46518ca20fec4144c4b88ae119a342c6850e65312615b819b06d5311e25f88c68feb19e439945138fea144a622c50d1887193438d4be597ca0e5a620c66110e930fe1a589d8987b0cc41b34c3b898e164a61cc6770ba1198633088b0986f1ef41614af586062bd41824937926e2c8a61ac19b0ee930ce01681e9048900a602f80289863077c5e44c2f848a07341214c2d832603f2615c2150485108e030842297872ed45e18c298c96202a613c4b7018603f2612c64b0c8616cc3fc8777184711642354a7d8d621adc14b8a7d086d198633088a48faf1bac46d46618fae308c45787250cc222ac3028c149847182c60acc150e4930862208594983f00cc0c78102983b19c42014c1b8cce100a5f8c66917e1306637b89fc982f11142ca4c11806609125ffc33f067a2a1a3ebc843096e2ffc450875111661d6c457860b0eba22a45b187d718220acc37588ab03ce03a417a8bb50a022d944f94c158c8219b44558c1383ce2e2a3ebc843114212dc5b18331181a304415782b306f201ac19187d705f20d02608cc0b096e2ecc30581e715762ec407482f5005a1404607c83114d130360c58c0782ca03f25ffc843096e301c5fa8bff115e1d64454819f020629340168c0d06720cec5d2883105ea077c0f38bc8981b040c0168bf506d20ac411c82f5106227cc5e7877497ff1c9c1ad86a50eca15bc5ff8c0b8dd622aa604c2e705d207946044bff8c1612dc5fa81e7176a29641c980e905ee0bd4232832710622ffc5d289f29813250c5d24bf580662fd2603c35b108612dc459874f0e9a22a4457819f16120cc419280fd01821bac1888c059156300e54d888a9803065c2bf4b838d6e2e0c21a8a8697ff2f342348bdf97c22f7a5fec23f0026090a33dc76b12862a1c33d8a6897f70a3c3994bf9807209025fbc4390afd2fd60cd810297e7101c202846e97e319b447e4bef805a040a5f6c2b3052a0a6411f85b30d612fae1cb899497d310342374be7856600e42178243052e1ad25f2c02d002e09125f1c42b0a0215e25f0c469081611aa5efc773101e1452404cbcd0f0e0dc440488190a9a11544ca8469081614525eec01717b71dac3d84bd9858608fa5ebc6eb11792f56375890097a720542a64bd1856e066c1b44bcf8312059c07e4bcd88ae137c2344bcb8a86036213dc45508b209ec06c4bc98f0e2a1c3ee876b08b211a4235840b072d2f1e0ae815f0e6906a636081a8978b00cc15d843501152e0e35b86b108562e0a5e1cbb50b760e444054bc18c9629a25dfc00b01792ef633e86fb0e612eee05580bc977310942be4bb78afa1aac39b4bb58c8616742db4bb388ae13d42344bb18cf2190c3584baf87060df41a48a8c975b07f40608316975700e455d4ba9875e19d42ee4ba78a8e03625d2c33906761dd25d1c59b0be216da5d0c4390ed21fea5cfc0c101fd29d62588a74973b0e2c2dc4b9b89ea14043fc4b998e8619045cac6750d612e4e3a082ab0e892e16218842716c92e0e33c880a93971bf44e546c38df61b0a5bcc7750fce0ed2303c607071629625bac4250d6d2dbe334872496cb15042a3897a96c700cc0ce810296bb00e4306824496af040c07e803315392d4e016824096a3116406280a6966f11642344b3580d620cc3444b27885625ea58cc53d075e1232584c2b906d128be01c8a2e95fb00e425d8a2e95eb08141008a9c95b7256c1db40ad82e602b40794acb88961d4c2cc4ac9856a19144bd4a818e122b4c1b383650e3e057c26f854d010a277e3c8881c8e7b166439e859092d70b4c162807292230b4418f837891cb244447284ab109920ee41d896b108d20ee25384bf109520e625e84b9108d20de0248449013920c617382e912850106020809c904b15042a187f90ee61e2c3bb88218b3e1ba240fc8810c92221240dc2e50609204e56789430f5a29a432781ec8fb7196c20147898e0a1e223bbc7db0eed1f663ed87d88f9f1f6c3e747c58fb61f123dbc7db0f6d1e863ed87a08f331f6c3cc47838fb61e0a1fdc81b07f501ae40d806a800f206c00347eb90361faa3b8c8310ee11e0641887808b4b20dc2d24461906e11823d9c8370f651e5641b87948fcf20dc3f347f790761fda405c83b13bd1dae41d876a900f20ec41248059076202a3efc83b0fbd1f2641d87c88f0f20e43c348039072204a2d2c8210b491fde40f85a488c3200c230478f900e11823c5c80508c10fee3fb83fa80d71e3c03547878f0e01aa3bac78b00d5001e3ba80068ee31dc400347778eee001a508c7011421) (ReplayFast.packedGroup 6 0x7d44f482870caf008c377841b07510fa63018c0a84cb1c945b7866d030722bc2ff88aa827f115425b8aa114ea13cc09d88a90eba1c945b7866d115e22ac2ff8c1501fa21d406080cd05a2222c18c899b12a60e0a02ac0550b2a111c32b40558302254c0e38055069a210c44589d9114e12ac06680fc827321d419388a105a20b9437688a5096e322449f81dd03c601dc4578b6f0cd213cc13f846908de099436f86e308b2115c1c583910b661ddc3fc88a30c6e188c1f44077896e24fc0f182e5191217fc56f8139159e1dc43bd87fb0f3e2cbc234846f08ae0e442d980770326063c0c184370cf61aba03bc10301fa00fc0648077025604fa597c13b09fa040c612803f1257020404186b6827312dc22c80c516a211a409c80fc8d3706e449a417191621bb4452834b134a01543a28a3b06fe0c6c18c8a8d0aca229c59884f3188101564d28a3b063221d41a5874500aa2cbc458869b02e222a234dc5550b0a254c392869b183905c64d2834b0e8a28ec18c887500aa2cbc458831b108605c442e891f8dda229428280e882e322c41a5874502e226940de80730d2a1a6c646869d193e24ac48f4b2f82e22d040e08b2e80ab239402a88b094770d2c1be837b19f20a7a472c1e7181501564d2834b0e8a2d0402a8c6906fe255418d831905ae2a3445788750cae15940f388a911ca22ac51d84218dde229202ac1dd030206e40e081ad19ee0a7c0de884311520c6403984bd10ea0a2434a869b054a077c0f288af04fe09f402a842101fa2f142018c7d0abe229a64fc8b10dda0c5c18788a501820c6c18c84af108631040c080fc965f22a41a58a8d193e0dfc1bd855f037206f418c88e500e621d434a869d115e22b42f98a3b114a2cbc699c6ef1155327e546837f037a01cc34d869d054a100c4568061050619043378a13115524ae275892b193e1d02698c01507312b163088ac499ff33fc38e4d2f8ab21d4c3a04d2d810601fc2be4d2b98be11fa694c12f09e1349e1d8847e93f30e2c4fc4d2585ca0bc2690c0cd1a41348e16a86ca9a431bfc240848518de1b9c1d78675060e07f42e785e18bc222b268fc2e5152134760f182f09a370ec42424d19902a153a68bc19d0201345610282011289344e28385789a231c0c06684a907620c1c37384829a1f0cdc37f8b3a9a0b0b9468283649a1b13dc685c70d0e3d342638f871d081e341e27b8a689a0b0c0c11982f09a070cc40c083789a030adc0d0836a8a7f151429f897a99ff1b742da4cfd8eea33ee41882f2971b2e341784b2f8c922cba67cc16d062133de0de81ad19072c0c6414cf58c8e29a2679c38b114533c630081e7047d33be2a486fd0cfa1cc2676c339067625ea66cc5f719b133ae3228cea95930ad4564897b19d71c2c38e4ce98d0219e44bd48cb85ee232c1794ce78c5624ea672c01b004a097a4f1c42f0bea278a671c1f300be3386143827d0c7609c266fc2ab06ad33760fe85d699b717d466cc67f0d69335e2fa83b107a533562f586fb0cfa2a0a507c5eb141d2a1637e867d1509334e279871e99072a341bd4adf897e18241c58adf03c611ac371845719053346217857c999f0e2c4554ccd864e0d9a665c5750d69332636186dd0ba1331e3558b270e1e1cca662c3690e6e272c0c681a10d0219e4388897b17062c9c2078578998714f42be4cc18762175a65ac70f196932fe22a847e997b07f4110888b0dfe0cdc4f983028e73098413181fd044207d44568739115532ee19c82b506d12f063218bc099730e3c4184cb78146035265ac71112f532ce41882f4996303042464caf855e0962656c6e30ba132ae3888730964f10d459344a5819a129454886e709012e8e0f38ba299530ebc2424ca787621742652c39719471ddc3f14ca1885e183435a4c9f869a1a7a64ec6df18dd326e16e8382993302ec64bc0b3001d3256397857c94730ec451c4c93866a32460c68366991f0c1c181877102ca1e5c06b4c8d854e0aa43a14c8b8ed61f941d94c8983d60bd2170c6ff19110b3617082cc925b24b41c04c8985ca0cdc1824c83984a16d25c4c1e71712320a643c3b3190b1f9c5344c8383ce16e250cc5930b32157450c4c818dc21cca63fc31b16060c3c1888229129931f606580c7128931ee17582ed0ed528e62fe8a390dca254251cc70314712cf616d8443167931e62678c778ab2122a63ac209048531ce3848c71866e1bfc39a4c6f8dfa150c3984ba98dfa11fc5d4873096bb0aa41154b238b6a1b8c2334b1d89f61c7a4c9c49f132525ce15c89728caf1d5c4e286570e892a8624f8a7294fb12c421a819d138125f631986e8926f1adc3588435085625f232bc55d164508ee2588aa08227310408985e90c0a183c2fd860b114a210c45588a3115a22bc25b8657116624dc454823b1322228211dc32918920bdc17981e5047620c45d28364926f140c5c8893708dd195e5628657077222a4453850317222c7c49bc1dd070a043a32bc4450ea61a4460b86c90aaa198c32b84028fe70cc43a4443b87722b12089cc41163a2294421843b022622841798ad70dc21c743f980190c8a27c2089c8430876228425b8019055e0b6416b8a8d115e055c51d88a9126e22cc38486f3188a044c37382ef08d22d74122823f0e3200cc53e4c6d875e0f4a635c8ab1456228a634c37d07060b5c4e24c6782b6)))) (q (q (q (ReplayFast.packedGroup 6 0x2fe196853a80f7015c45081c703ce24fc445831b175d015e03d88a5017e22b460688a90bda015c1e089ab064e0bdc17981dd03ce078c0f582e505d220c443a896711161dac198877d165e2b04279850f11622864421819102060dac040803e94330cc402684d3063a32f45d288b30e9e215c03781c514312cbe24e84b7114e291c42140bf864e02fc43a8a3183ce0bda05fc07b114a0c9c05f8843032212dc17982e506ce222c198822114620c5a05fc057009a186c03d88a5064e04dc60688a909a60bcc1728b2f11160c74110831319ca02fa606c327136712bc07dc505158101ee02b8327136e07740f3887500f622b430d80fb1086013467b831d136504f61dc8c7681f70c9c17989b703ce21d403d88ad064e06441b3836b055e0cc402b861b03ba0b944458221062e0974060802b01f501ee4db81e710ea07ac0f181dd00ae0f044d583270dea17b460688a912ce04f4421819105e60dac174883118d21dac3ce877d00f600fc67e816501f5259e1938c6b06c904f602684cd027a222c18e8cf904b20b144b5896718f133e618e821d0432259c64c8124997b06541b582af057a098c31188ae981b17b44db81e710ea07ac0ee805713560c9c0cc836706d60cc46068843197a128c4538cf713430134268831d01ca04844c489a1017702ec0074cbd809a0664193836b055e0d9c14686f5197a33e409e888b063a09640fe85d30c4622bc33e86ab144605a42be4cf9864e098c18e8cf79282222a65ec04d055e066437a82bd011222bc2bf86230a16098c12e88b1063a07f4334888b0ba60cdc33a88b30e9a1b2a606c28d03320c9c25e8c0d0206020467e4c9f8102288a63cc31d01c2048a620c31d124d05b6092816d02412cbe1728b2f11160c741108261012e0492271c6ed11610e26146857f0af602240b4877480af26dc45186031356079c0f18c410b8e0ef464f88a500ae0c9c53b88a90dea0dac1b281850322065442184cf027a222c53188a7076217442ea82990422050e3d98774827b0c9c4a04057993e22940f586031356015c24b84a7097212fc45388a91086298c63c888b11660cdc63540578dea180c4d58c6903d6078c0f3832705e60b941748831000e1dac3c2879d0f7e1ed410885d3197a0e2403d8a870d72015c0c28677027a050c2718a6880f701940ca807b027a050c271812a997b16d435486b9011202041ea4c9f864e31f61c584b313ed31ae37a832706ce06140ca8cfd18d30a3c14585d29883079c43a81eb03ba228c4568c41055e0c9c17982e51062222c1108c691086064425f80fd06ce03045584c6985ca222c1108327165e0c74198831304b20d9c0708047030a065403982890ee931060f38875064e0d941b582f3066206444218b2f85ca222c563c221063a0c3a4e2c221063a28b24d8c74d136126d6372894e93571b9419382f293231d644da493983d633ea3e3c2f10dca16e235ec1e312851ae60f382c08cdb0a1c13e865b04e10ab60de82ac87cf1a3454f42738d1a177a132c2650dea1bdc37c86f3115a229c44588b304e622bc34885e9153e177c45182210c1e21d2139c60b0cda088443a42658bd209cc458826507ce22ac2ff86030bda181445788a3115a21d43768a49114a0c9c42e866905aa1ae434686cb153e17743ac874d114e2d141d78cbe8d730b5433481d71242018402e8725080601cc3a6812f116613c435c853d0ac232f44538ac70bc51ae636f8455114e0ee454f85e30cea088439986a3866e222a1f3c2730dd622c2132c27311620f9c43a8265115a17b460543e78c0a302a132c273116209940fe821f0442222c1728b3b060e0cc460588a1116217fc457875b05be0dfc1bd8953063e22a442180c507ce0fa637688a487cf0b9449f8c8903c616c456789870f8e0cba132c8a104e622c42f482d107ce07d40f988ab0bfe180c45788a30eb619a44da843f08920994365868d0d26100c0eb852100c50f9e45082d104e622c42f4825b04ba0c7c015884301fe17a4168825b063e210c18c888b04ba030406688a70cda22bc3ad89b507d2228c1f389ac8cdb18242ff8c6a84e719b413988af0bfe182c2f988ab10ea22b419488a105a21bbc4528b41003206040d681bd037201cc421821f14d600ac4c542ad835a01ca139c27306522282139c66d0bd21a8c45585ed0c0a22b443a82df0d7224e44548273084a112435e88b3055a2a7c45346bd8eaa27143a142ad8e12150c35e81810af909ce16f893911521b4436687550c8222cc58387090a16217454f88a7168a272c19886bd06ee06b40de8073055a087c139825a8d7b272c198837912220c644218d2111151ae616f835b0cea1a34349869111661c2439887330a7a0cc435e89ab0ebe1ae45a281d707722cbc00c8990978b130c2454b2f811a01cc0b68494935714f445986d306fe19044a98b0711522d1428183b91323122c26188a48d7b14f434886930d7a1114224837f168a01cc0b689e08d4719b42f48991115a17ec43a82df0cca07d44d5810f04fe18f415286a304e21d540ec86d307c6262a4d5c2df0cca07d4366810f04fe0f8c12e89bb0632255a4c8c35b05b2264433288a90dde22945a080190a0606040d681bd0afe01cc21289aa92731d7c22286d08cf728ac5ae8a9e8cdb228c49c86030c12183c45588af10ea0ca445082df0cca) (ReplayFast.packedGroup 6 0x1cc435385789b3707040894d998c060e2c25980769b2f19643924d958e6a0a643984d93806604026c8c06b1065095612a86ca9b1f0dc43cb80d89b1b079c6c14d8b8dc20bc26c4c64f1b0f141c3904d858e1201ec503871f0c9e13dc4bd4d8386520bda6c0c1e503be250a6bfc31b06211b0636081a48e7b149c266873c9afb27cc4a84ba385ca1c0c104830694bf17c42cd81e7174616e432083850da60fd41578a5e991b323418b4d7b8cd61f6a6bcc5ff0d6935de18f80470235331601a8d7697db150c6624ac9857a2b22300c60117d935de25d8ab49aa71bf46a949198e0a2462252c705094935d62568be297cf18345f34ce38016338a677c71119dd1986118866099b3132c50b401d86320072542c2b319b117ae2f58a848cf7184c33d4ab389622aca5cbc70d16392d461768b5094cb19745cb47ef85a61fba2f7c5ef14c9306624e8c1887cf185c1f34d738cbe30726b8c75b16dd2e5e0f88b969adf0ca45ea890c9873115c22c87770fda1fe41d98c389adb17dc15c823e973b166c2f78b9c9ad7190439040f380da011c0798122871f0e3c0f585b88c6f1ab431b4d698a060ca456b4d678cbe1c92656c5f5076232b42414d6584423582355c2dd0d551fbe0f987ee9ac708844c6c61b1319321e2a18541190d358630a85e280af078c02b499994ea21ba00ec999043a0b2c6b0801d04b5358603780511331277658189dd00e5357e298872481e300340784d5d81d612526adc431034215fa6acc4310af92a3e2f7859b151d355e03d8d089aab10c41ea4d538a86272c36f847e9aa30c4c0bc830e9a9f05f424a4d4d8e121cc2657c1dd195d352e0f9826298bf317c2414d498df60ce434387329a8f1c243614d458ff610e26a1c6ff17fe2a1c6a0c5470e69283e37d8a0e9a7f192408a4d3d8b3617ac2e94d3b809a098a355c04b04c518de59386ab0c6d34e601781029a6f15543a24cfb8d1a179a2c1c7090a16160a113c2270625014e02981228037047c00d812299cf21ec43f849910f930ee2878aa09433002400681fa8127096c049825e93af0cb419388c2930b1c2455f491f85720d923c5c3b10dfa150c2e886dd0e611dbe3ad897e8bcb186c1dc85e489f300e425d810283b70a8c15381da82e313344c241398cb62e5a095c1e705d20bd203dc70b0c8e1c7203bc46b0dc616d202bc5b3184a115c2354055935222c402a88a900f608c402b88a102561dbc4218193097a03f40b8888b0df20b9409c893f018a033464487510eb6078c3b88943116622bc03b891709f229a42ce873889f313e42a0857a8e7329a43c5870f0dd105c63b7884300aa22a425e819302560994081802b01fa030403d805711420b444d488b10b4e0c640b888b30de61ce445189d3115a166c48f81dd04b2098c0fe86250baa1d6c1e38b6f09e615fa48fc76f1086015445489a9123e22c24e9c22106251ce602b88a1135204ac0b888b30de601ec18c876f1086015445484bd03260994081802b05a222c41e089d7115e245c39c861b115a166c4e9867d03ba174c0fe825882e305c445849d393460bd400a86e705ce0ba453a89668edf01ec02b88a102560b444d488b1063e286461d804d19ce33ec4eb88af0e72186c456859b0edd1ce613087390442274a4ebc2d10eb619a431186d308922c0c1bd476f863e1dbc168867d0ba607f412c89d71a6b07cc690c00f1a1703741894cfb916222cc0b8c75102e1339e2f485ed04c2323e11088ac9877015445489a91162228c3768a5b114928664458ce705ca1be403d805711420c7c07a82d100aa22a42578505130e2cc449f838b072607740f188a308d2013422c825903fa323a4d0c42f0af1139e2ce8c3a825726a445880551152286409541418cfa174a095c055115226844218193097a0bcc17b80fd028215ec17382e903d6319c273812a99f30c7c67ac2dd05962c0c039831581c20c524d0c057114201ec02a88a9063e250444589a11582339e45289a909c52dee06e89888edf1bd437b86f3115a229c459822101ca2dea095c76f0255268624b84b9095e128c45188a5114e013407289a099cb19243904cbd8a160cb456b49a19342048c63cc1c316052b7e4eb800e80ab015445889a9865a04fe63581eb027e0bca496c4ff1a1504fe19686e113da20c438e84ff0a2233d202ac07b00aa17a430185ff114622bc222899080ab04fc4218055096e0fa209fc057114201ec18f82d11351015602b88a10eba01ec63c81e303d60b4437688a515be015417982e511160c644968baf068e254a02ac05711421bb4452813f00aa229a56fc4f30a52146c234846f0806116422b839119cd015602b88a10eba1bb4452872516de19c432f88af08062b7c2a988a3098e01542c488b3075e0ee466a88ac98f30bd437686e50dce22942db846918ef190460ac4f30e4901ee03d884310ea079c3028c151152064c25e82f515122fbc37286e705ce0ba42db85b914ea26aa60ac07b108621d40f3860500ae228417b832d11621d7437688a501d213cc60a407b80f621d2635c32d05ed2cbe27c85410af12b760f38605133f0e2c56e407b80f622a40f380bf1162267c50cc50507d126ae2068966933f079c03d88a9017e22c44cf83e892cf2b3c3ee8394817f142c05f407b80ae228403d875f0eba1d5c45788b11166192429dc32d140d)) (q (ReplayFast.packedGroup 6 0x1d5c07a89d91b36219239ec6f90e7a253e1a586ef11211cf637b875713b2388a21dc6db16210e9611d813d074a1cf43ab86f70df210ec37c875711f2156437689d906960d3c1a6889711222b744a98073111e111c47dc4c70b2d23e637b86db1636239a39ec13d04760e9437986d58db62c6c48043a5874a1d5c37c86f70dd610ea27cc7570dee1bd45a488e90696269469b86d48877227461f88ec874b1bcc375890c84771b6436d83a5087613e411d8b1110cd13e637a84f91c3213e470e84f911f61cf227cc8f909f1240e279846891f310ec1d286d90dd6266239ec43b074a1bcc36c88f914ea21c221dc3a5087622a436c823a887710ec70d843b1c3a10ec39e88fb827a1d441d284b70df21bdc36c8deb11ce225c1a589a50e8a1a5c2af84690ffb13cc330cc1d0e4910ee21d84f98dd623da21dc73d074a12dc37c86f70dea04f43fe86610dd6227446984f9087624223fec6f50dd62412330c3a5096e118c37c86f7027a03d436c86eb113a23b45158229055a11a427986608e7b1bcc5ea46d78c1e181446643a5874a229236ac69708050e9637a88ad0eda1be41d2888b027a13e44574525887215e21d2c5250dde182c1d288aa88772f9c21d8a2e8a4b1bbc3768e1c89f31d5434889a488772d8c27c818b15b50e9636b8df082e30e9433785c4827b21d437b86f51c1a35bc0b88497097e10ec45f88b9027a22d221dc171097e12dc37b86f51c1a35bc21d8525118e232446786d51666234236acde10dde2332292cd6f1c1a05c421d8329096e125c37b86f50daa1cf42ac87fd0a4a1d4c2228e148ffb378409e88dd0dde23ea39ec329141110ee25f84b70876231c37688d2887712dc24b86f70dea10ec7148e250dda237221dc905027a23b20b8c8a10db638440b841a3898e2c820b8ce0d0ade05c439e84630dee1bd46b78bab034610ec2ac87fd1bc61d043488de48ffb1bd437b8463087622bc3758b33120910ee7138de6834735bc706856f02e21cf45d586f50ffa240c0d18905087624220d1ce0d098e35bc2ac86f50db61d040d184450d22163c29682f3064e21aa0d1ce0d0ade05c439e81a31bd1240e37589051c2624223fecbab0dee1bd447688e911d6185c3488445049a1d0470f855518351cf623180f50db21b6c15c860b12e637ac179832917ea11a42358be109e61cf452681810cc11cf65f287df0fc21ff44068827086e145435b83f90ca905c67068d6f0db61cf40b883291c5638b44818e2f1c62253c46d4e318ab213042458b33077938be37a86ef16662372481c6f70dea1b6c71389029c5b1b6c46f82f10dde068a715c3290dee1bd436a85250ea611145048559098e3856669858e94131bdc36d8e231207253c473452591d6237c504890282e31cf437c86f70dea38346b78bab1c2a05c4292890511da2424599c6911a5d149637a85250dee1bb46f3417197561bdc37a817111c224144768a09899a04f20b8c6f502e214962ac87410dda38aa0b8c6f70dea235c5a488e911d6133429289b1088a05c41a88b331412163a70acbab1c2a389c2ac86eb11c22274482890909821844348848f0e920c2c2ef4e2b91ba1a4446f4e27877623a456288ea9c2b1bbc70a88dc9c471bbc46b4bab8e9e1d4c484473d8db6384415c873d1c460fa447f8bab11a51cf6305897305721bdc37a8e0d1ade388c713874f1c5215644ec8741066219d45848e250d6a060446e886b084a1cf2714c6ed11ad389e36d88ff1c12253a711c6eb1c453896263813c9c471bbc4704e1f8d22185c3644e0d9152383c36c8e0d116e21dc70f8e218476230a70fc6eb1bd622f2706ce0d10e938766f588fe9c1b38343758e169c371bd470ccdeb11f5385e6f588aa9c2b235c46f8e1387722b12708c32905e5383e45086ed1c1b38245744e0b8182040221dc6170875382619488b09c0f183c30588d09c0b199c21f86c89adf1bcc44486f3118a1bcc36d8deb1ade0bca5eac90d1bd62f52701cafb0e8a1d0c2b28e018d2a01ca51dca3b134937fe1468cfc9bfb07f46fdc331061912d625a8aa49bf31bac4704df78afe137c2a84df585720daa6f9c905065222fa6d3cda7113913b60a7815509da04d26f8c1e70c9216da6f7c8731bd6225a6f6c9ff091d275e4eb886f0652217a55ecabd121937ae0f38de98db60bd26f3c8c911ae2b744734de591f62b744674de391fa234456e88de92e70c9c4b94de18daa0ca451044078af6101c2be4ddf857a0da26eec0830d69376e0d08dd9857a0daa600c43518011f3e3e7832e960b07f45824dd7837224426eac319061d374e16880189ba30c641864d878c9a361a6e7c64d0e41373632685110e41372e3cc8b9a9b93150c4fe4dc78462044a6e2c6df1779370e6c08a689b83150c4bb459f8b3e074a6dfc1d9045536f606084849b771b742e94db98a5a1c9268ec8311a3a250a6dbc1a10f2136d62818db387162bc26d8c209060111ee23d85d49a07150c4e58d030af50c2617680c5060d0c0618486db060136be02d88b69b5b0ca462a4cd58716234a571c6e50dae0c0a556ccd5177a0ebc556482995c61cd21fdc3fb105219526d5c3290df234126d4c2f7127e369e194888c9b4b0a0c13e864103ba16da0d1c1a31109368e1948a06850b07c45bf82849b4300dc55a4d9f8102040a02bcc8900ae0bd26cec7110a82) (ReplayFast.packedGroup 6 0x36b44584cb7996a1ba206ac79701a931362828b3081f7263407d40eb81d6228260dcc6f0b961ba2075c0eb01ca030437688a7168a306445240eb81d622a25f3c86714ef0c9c4d78cb7189e37d208cc07f0d8103ae45980eb0222125c08c8a771106216443e8d2303320c9c2a184d112ca21e46ac878b19220d9c48a84070d06313253bc11901d6044427684d117ce125c2a18c1b067621741938a77056e385a60dc5431396354c39b870f0e220d5c35f819910d62fb61d8886097cf21940cc8327174326bc53b8367196e38324ffc4550a8628544e587370e1e1c4434389ff0d7d2abe4328c0d11ad046637681188d7f0da4203892505620ec45bb411981d621d426a83c10222125c17c8aaf06620cec5a288a7114a306459884f317ce0c5c1888117023205545688151044607540ec806100e604bc6b984030e4a1afc13f411989e603d408b811902aa054402f8061001e027c098840301aa18ac6e54aaf914e150c4e58737115a229436f870f0e2219f4343892513ff06340d089c597c232d2492c369080e15f415b8ba086af0ae43058bec81d703ac189811106220a9c26583bd1a9e0d5a075c4c509da03ac08c8117092e044426583bd098a1bac24a853d13fe054460d84f30e4609bc31f86750e621b7c49246bf8eca1afc31f40eb898a03ac276cde7114908b60cc898d06cd03ae08b811109960ef40758119022e08b402f800e845b242c276831700e208b2485c4ed02ea053a480c8ed1b9223823c6c32b0f190e1e45280c11831044645088a9070e386c18e8221092e26344e28e1d07763584710887111de23544808d5d0332180c485836b06ce245c6688ddb056a0abc198853f16922ed40888aae9c4b01544554e1b870e386c4598e21863a27144538e1f9c2a29461108a511395387618e8221009a186c13082af14a20d9270dc3870876386c45286ed129d386e18e822108c61354026861b04c2386616282d31aa201ca21dc31d044203945368b49044e003c0f980b7008610ec12c4e17935e32dc70a8d950ee935660cb8d589c2b1b841794e1381461e4c3cb880506e2365438487110a2d383e37382f28c0f181c5eb4387870e2282408c811106a145c1fc8688870f0e1c4544df59bea0dac1b38e0d856e2e926fac185032a1dd265bcd8105ed26be17482f28fd71fac3da4387870e32dc45984d1114a125c64884cb0782171c17c80f51bea21f42a18df118320ed44d780a299230cec64840a381aa028c1794df5892e132c1e085c7189e38341b58367056e0cec6fa4e0d831a06846facb79114e37c62a18cbe996f0e1c45984d1114a125c26583c10b8e0be407a88a7168a32da6f7c5431396354c58f85790e1e1c441da8405190932de22a8c1908fe1e661da87e50fda1f9c3cc8def0af6101c27a880b0e1e31bc4e58633067632dc3744def88aa0d7c4e58bb317c21c3c5344ded981a31544374de7981a21723abc775174a0ac41b44387870e379c4a785c71166229426288b10e122b9c50384f70a0e228c5a28d4d0c5a1d5c43a4deb852a288a6f4c70915ce368c2a18c6f09ee141c31687578eae33e26f3c38707d12e3e51a8150870f125c6f3888911aa181c48086eb157a24345c7850315e21c84385870d070e1d5c3284de79bc237964a78de398aa22c26f0c6eb092e37026eac1e505ed370643a88a30c0e22aa6cdc329110d181e0f386069adf06342bd4d5d844218642f14d2390fa21ec6e0885899f336545bb8730988f04345f24c3f816e003a60dc92102a12f9e08c8be5836e2672075c0eb015e27fc6ae4bd581d637b40574bab877a298a3b6c9a7001d026e37a88ad0df2026c44543d187a227ec01d413d8dd6225a04dc09b027a039436a876c96b701cc3f7800e8edb1db443a491f8dda21ea3b6cb5b0eda2eac1a5809b0dee229c0728d7e8eaf37d448f8ddb0eae33ac0c68c4c9757385c36d82f30dd6253a04dc09b10852d2618e822106192c861108cf896370b8c3694b19838606c40394ae98c32348a56dc11f024a038c02380729477233435e8774945f06dc03945378a6e06924e9cafb10ad26f602480728eaf0ae465046d5863a274a21dc09702350096021801b0242025c0128258874b18b46314113937a211204dc3a501361bd437c876d0eae044c36a8c3f1131044e37c811301361db41d2843b0eae1564445834b0e89282e3a78740941312dc62349a5944223aa4ccc5e71416177a04dcae916b6253c1d281130de603d4459874f027a156437689d9131a0d443a7809b15f526364508973864e217204dc52d125e165404d808f02aa054c6718bba874b1bd41d288ac89f31d4451d43a58df2044c3b684f9074a222a27cc8a915d21bd427c88ac929f382445044f9929e13e44a986d91c4235a44584953916e0ca4470494f8df2222c089813d09f20884452898d097a1b64375846b199e228a47cc0c1163113e627c86f511591cf616f837a8dab1bd437b88e889f31be4707876d11160e94089443b96920e96110834b1ba908ee37688c2827b1bdc453411390ea04f41d2811304760d2c37c8dee847704f411d83a50eae044c4ec88f8874b1bcc36a81138df204f411d876d0eae0e941ad811300b610ec4a789d888771bdc27c852311ad044e09e823b0eda03d439e846308760d344a9811288770e9409e823b0eda1cf421d84630dee))) (q (q (ReplayFast.packedGroup 6 0xf6643588dc845b08b442e43d788aa14e458f401190ea004409b8199131a2e82008c2f901ea0f64008894f116232446f18ae70a0e2d1445384a31c1e3404709848080230f6400880f50dda236445282f907ae32446278d01168a229c1b889fd0f2e028a1ebc8a511b22d1445389fd1be211541eb83c10f310f6600880eb07b2253c6f188a5115a285c1ef84b911450f7e0728491075e313c64888ad142e1bbc45888a31156361436b8da087b31bb445284af01d6039400888ad135a0f5e3758dc083571c246d18d4d1922383c316878b090100a64da85b8802322a44508029002202e442e898d035621d2008c01101d60f6414e894f07ad0f66376802885630e8430e83ea844723b44c2886482170c9c111402987b2042c46c88a505f203d4014410b856203ac072810a87bb23644588889114d0f6600888a501d60be407a84af053a00a643a8029114d0a760728121023e02444ce40119142004414e82b190ea229405c898d0356217214ec011053a1d8c43a894f01d622941eb80e505610f5e45881db114d0ac62fd85c709220ebc1de86ef156222c457384f308e222ac45783d907ae297a14ec01107d1088e0cc854309460dac64883670afa101c48a89ee83b71c242a184a315ce141c27b8d491a9a3244341897b03420dac0e5c0890af906ae0cc8ba082232b4c1b3819910dd00464508011020a118c075810b81ea13b405b80b1001e072c25782f91b5a22c443a85fb0052229c085833106760ce418b81fd03aa076408888af0cfa35b415c86b5194234f40f2843517910446334827f055e239411f410b81f62b8439a40fb8dc2239417a40118022228204bc0fb10bd0116461894f18a90046257801105f203d443a80299be2150c60c845513fe0cec19c8b310052140427a80451a5a2714088897a808b13d428085fb0762150c122824303ce07942e787310e1e29a43f08bea80530cec15b835d05622e92008c8a71bce03ac008810b01d6025c022802901ca0f742e380e501d62eac18b81fd14c60f6c0d588ab0b3617b42ea41ab8b8a2dfc2b083de808b03ac2e38bab012e01140148bd501ca076c4de4097805203ac5ea80e5023a06ac0db8073012e076e007822303b60c5a04bc0731b5a025c18b81fd053621d445885fb156217542cd805f17e20a1a04bc0970546017c13e402981d6171c5d58bd501ca00a4022829d001e075418b83dd82fa123a14ec04501ca03ac24889bd07ba003c1118317053a0aac6d68875116217ec55888af0cd21b32014c5c717562f54072811d030206ac0db807303ba0f840078223062e0cc41b3836910ea099415c81f1005222aa1f0c02707ea1094570857c82170ebc531401181d6171c5d5801107c2298a008c0eb0b8e2eac5ea80e5023a06040d581b709220ebc0398011001e088c18b8331012e0a8c2f48367129e2ac445786690c3a09fc45581dd0053042c1c989a2802312441ec83af0bd2171c6f985a70c4e00a4352801103ba042e2cd8dad142617444d186830722194c413882310621da4388810a9be712441ec8df300512ac633e85d10bae1b740fe8ab10d8537ce0fc88aa9bd307342ea40eb81d622ca6e5c1ef12d60962444c5431111357619388649a47003c0218953058a07cc5dcc21d04b103ae07588a893a31dac3d8821092ef11fc36f86e30e6a37f42ea40eb81d622824a9c043016e353c08d81ab00e504463418c6e81d725dc07581111aba1d8c4e884970996134446b88dd11c2254c2a1870915ce141c27b8d4d177a35246488a070cea1a0c46f864112f6188c0d08bb90d9127466ae89770222125c6918b3f05f203d44a78dcb115a22c46488a0715ce3534051840f09ee1a0c4e847c38f860b026edcb451b9722b44518d1b114d35764bb8d5d09a222924f7c339011232d44f7897a9abb25dc69186ed09a9353e02381b70235348e26288a4957b36b44764a2f835628ba4bbcabd12ee132c0608b3f188f30644534977957a25dc07549bf937e0c324bbc4cb009a118c18e8497062608646238aaf0a8625dc42e4c47988e2aac08d4abd822203ac55e8de690d730344354abd88c61354072831d157a02c43b6c0b70ed92af623184d5077a039418e83110626311c153811b008e353c03949078ae60d9a444cc550a062222482c66517020a1a103c9051be63152075c111092e03ac10388c5117622fc461894f18aa22dc26284d11172376c45a4207840e22a2467c36506ce0adc360486390c6160c470488995a6220e1af857a840f03ac088849705f203d410388891106366c4438c910e12315443d84c509a221f443c854318de0ec434184850f173424158c7950145081e075849702220be407a8d5d1a461e2c55e890711de238c2fd8e0f09a223541d8847f090636842a280a30f2e0dc4158820706ca0a642eb478b822203ac6ae8d23092e0be407a8dcb09a2259407a82f9092e04446918dcb09a21e2c46788e9120a37cc6f4478b8f160ca46d18ae7189e324428384f7168a1c246a68bbd0d0619444bd81e7056e37d669682448f1723b4469854307621e2c6a98ad508fe368434186870676383c4bd835f080d376e2a18e0f1a4d372e46e88e111ae254c3848ae70a86383c6488c6f0a0e13dc24086831b93202c3c980a29a47348c6e44d5d898a22940758d5d1b932af44868d618a062b5a6aec0eb1a47) (ReplayFast.packedGroup 6 0x1e5c06b806900ca319c6a1870f173521fe43f84d5078206ac19b82e5092e1bac49f88bb114e20d436a891b0342284243fc4cb08e606ac24b80970dd624fc45d88a31a1e0b8411880f510fe1164667846a917707ac455487f839a21fc00386030f5e07b243fc33710fe01a40328547031a319c6388cd106d21c3c16087c5173521fe06b87930f2e1e543b587e9041608341db877514062ad204bc097115121ae25085fd076234aa432c54309422682414c8291035025e04b88a0906b128c2a1833718e21b8436f870f0e220c0c48d847f0e6e15f414b85cf0c0f2c9c3448b77106a10b43c840978022025c432860710e6366c44388678e120cdc573890718e1181e43386ef0c0e23fc0f3894f1a49219e44e86ef112e079c6d448658dda025a085c67d02151f0e39b87350d0235d465a478b976e0da2246c0e30919181e19b86068d7f196460e45b9841217ec2eb895d07bb0ebc6584097812e22821ebc20913cd0eb6145828f070f32041814357811201ac66387c2853b0eb401383f0840f07a42dc41db848600f65fe803c812f06ac19b8011012e076c43d887d19ce150c1c386d518e21c3c3888b3b07ae1cdc14b850117362ddc1168cd083b7025c0d5801111b2076c10383dc83b70cdc46b85431236354c4e5829d06ae076a103c1ab012e2364375820684470a5c1814207866e2d5459d8a9b040a239c2a1891b06ae239435f409790ea025c0d58337040d025e43a8097095e229204bc1ab08e60cdc04b80f504461e2c45683b910ca03044d6486586020c140fe86e10e6619d42f3478b8dd6370445241ab8022222a04bc1ab012e21fc4338a771175025e04b88a08edb142465a4097812e134426281ab092e00443b6878b10e621f443c8543066e066463886e10606246c1b48d59080e0a2c65a478b8022025c26284d103561db444584970332229c35fc543066e2c2463886df0e1e1c4423f86bf0e6d1db624b885b10b2219443083370a8628e41ab891b1aa6272c0edc9f30e6e1c3c38888bf0605025e04b88bb10fe06ac5f340978356076c24b8097116d08b60c68db683b706ac0ed83370459076e0088891181a216a0d5c8a91142076c26280110eda06ac439887d110e150c63941ab898a06ac4358497066e150c63886df0e1e1c443c58d0f123611fc39b8357117f081434381a10d7d21ae19b84c50c0e23b20d5c49701ea224c44e85431b4e06aa3b6c6ed03b50eae01183aa8c0f0ca468241db915221d445080110d46125c00880f503b6223445b8b550c0e0f0426588b91be20ed43f287e7105e1db2303c497167608140fe8b55117e206c45b8137116a183c30388c30e12140c08a8ad30e66319c3168675170a179c2bf83af1b421d1a303c8b70c0e22d20edc4970022076c2e3886b0782132c46e889111ae150c63883570e1e1c4459d891b124a0814472c1a10d0d237626584970782171c36a88a690d72294008888b1bc2081e4a78d0483b7125c00881db0782132c103886b053a2372435c29d0da9081e10388e883b72594008888b09aa11cc07a81db1159218e1c88b1f0b77103c2dd48278bc617740ea8b5c8f33021c360478b841217ec6be8db115c62d1a0e5c08503951db62a189cb13e61cdc38787110606202c1028be30d111b566f889cb076a1c3c3888def0fca1404405468798e21cdc3878b348b730e4c2dc43d98dd21cac2e943878a8621cc43d833718e21b841818df10b9e1cda14ec5431aa627cc4a889ff1121081e07a82070996224c43e82238bf60cdc0ed4207911e21e419b896503b708244a88db112460bb44f986870a8e035c3c9879718f60dc415b8bfc82db02ec007411183de081a008c0111165042e2e986dd177903ae6e28480817708646e54011802222a2012c6eb11e10046450810b002203ac05d802502220e1c453411182220c740ed80c102da128c453416d87b2229a090c6751331044618e88d9053a1b5406083d88177042c00880bb024204442518d5d044504460b6854313ae04440608e0f0901044618e89d714e204420b6c8ed0b062192090c10b01760efc008831d01d6048425188d9122623b405c804d11ca1c24194882702da239c43589a48243042c05d801101d604840ed80c10eda01346ed476d83b6038406e80b9063a04940db8073043a372c1628259040f07cc00741db81720c7408f8d4f1339048614e8543063a081c3cc876d009a048406089010652076a3b6c8d31b5a231a14ecabd11ad02ee008831d01d6039414e8a630eda269c1de804d0176275c6f688628217042c45040bb931202ea090c31d104e269c61f812087b3150c24086df14a10e1e008831d131a387a085c0eb0022042c18e8025044226646a88cdf061d0096110831d01ca29b45a489a7004a003a085c6eb0dda004418e80eb070e1e2c08583d90bda166c0728a6306260ebc51e478b91b6303443443878dda0044075876d11b2229c2a186ed063a1e2c026838717ca048a3c5cc0b0a8622b418e85ed0f151db618e829d01621db2435c04d0c460b3450f886a91cb0e8431083f08f171e2c1d888a29113306424283b1118d21ae4e1800e82172abc1ec810b10b91db618e80e50eda0a72413c0dd016204823ccc5f907621e2e6de89768ca711241f944ed9526048a008c01111510f860b284808023004445043df9a5a090a103c20711b9)) (q (ReplayFast.packedGroup 6 0x229c24e872d13890416051833b06720cdc3bc89250ade210c42e88750a5a06ec10a88750c160ae419886eb11562aec67881fd020a00dc04188a30d6a19f439788ad062e33640608c46820b0ae467881fd03ce0cec19c8331150e2f0c26e878f062e04145c742158c1626bc15c836b0f32046435a8c2f0486091433e821503ca2f6a051c33711160cc419380a314ee21d418e82f30dc229e452988ad138a229a1abc60b0485028e1938aa514ee20fc193833b06720cdc492856f174a1e541ab85f30bfe18244288a5116f2213c423822101460bcc51586e70906212a1abc37110321ecc41f82f315260d5c37382e7132a11b4235821109fa29442a6810a955f1ac435a8409086d2a9615e819506d52a4e17b89a105e5287e51c8735179e287a541c191199927fe25b82f305ee1b9c4ff801708d529c625b80fd01fe0d7c5384a8183220c9c5358a7185e60bdc00989fe94c731ec1824a5f832203f23bcc779116127f636187370daa1b84388830508fa1532396c67d06621b7439685d3160a03aa4e2c5f30cfa0ce419b8a5f0e6125de24e872f0c5a37244fe49518e121ccc492856f12a20d941478a8092a31c24569873306ca0d9c2a589508ef322bc19489c506521de425b887f85e62b5c373850d05ee11ac675801710fd1de619b877911160cec19c8331065225dc4218ac7115925de57384fb0e123114564897694bf115417982f70dca0b9c17485d10ba611d41088bdd08d529760cd8dde938b1c2439989c50e3929462598851144e2bdc42347798ef222c251cc70f0e2223c250fc7330e6a1a0440441ff823206940ff89430f4d23c636f88f0942f15bc0964779915e1de4194870915ce311427d836506ce2f1c56447798ef221d24bbc709124a15bc33e85f306d625dc508c7990d691de619d833906521de450386450c9a2b5c6248c588ef30ae419d8339066e0ca438489250ade182c50386450c9a0dac4bb8ae7023213ec3cc86b50cfa1de44eb412d825a1cd22c5c50d0b150f7636a83dd060927fe4188cfd13ce37623c5c36506ce0af415a878a93df14a433887248d83057c36049e7831230d24ebcc2f185527163548364934b00e412149a1802e20c24c4cc49119f0bcc60482f6825b313c1b3815f119d039e675887e815f039c09680ae930b1c243994977865625a224dc4550936349a2fac3b10cfa17d467786b50d62174420484330b4225ea4a8c085051e24ca492c72706b6118c45b4905802e11ba011c023075107e60fc8904922b199436949138072183c12249078c8e1c6a2c5c64f0e35107e2c5841f16e6240615281d691e32f7c50d48e997f624ca472c9870206005446c48019602119a258c4b117662cdc6e145258f222d94400852491bb0a542e948d9896211bc2bf810301062fcc1e68439007e22fe3c1880091771f2c19748b781f62282441cd2d020121fe56b82f309f6303a426c943101a14523d6c39108dd082e5d9893a81f7229407d801110fe082c42688f716b20bcc3848ad70dce0b9c17484fb0a1a0bdc2358da3002e16cc4188acf14d21eb431681ed0e6631245d2420b910612c410585011581220e6d6885490ff03ec4a747c58026079c019803918610f1637382e705d22a940d5c76b0efa00fa07dc8a900221f0c07d81ab114a1404190820b833e29ac4a582f305ee29741b583370472082c1e243218022210a0d5c8a500221f0c56080fb81f600443e181ab114a004428084f5108621d40cf8a6b00561bac45587c505f20cdc687893f06420da40fe8cae878b1b9c17382e908d600543b58acf0f261f741cb83cd078a15f46f88ba68f8b067c52e8a6b0416322417a81e310fe0cec13d846b0f8a16b4696872d0dd121fe17a81e31912067c52e8a6b14061f1436f8d4104f51f16552846b007e16b43be86e90f031c3c405420b8dce0b9c1748aa508d60e4c3b5877d0f2600fc0328bcb1a5906ae07d80110f861f143c083371a1e06ac0cf88428357082c0d5478180221f0c10580fb108622940cf8a6b14ba2cdc0748b310afe004c041846f01b20f343cb8781007d1f5e00981e304f503ee00880fb1116343c10082050f861bac43f8a9b0fad21fe54d884f033e29ac0168b5690cf2cdc6c080e881f7004411883250f86210c4528265033e29ac07d8b63005a1bac45581e705ea20c43c78d410ead20d638885410e6916ee20585ba8f8b1c442a088830e691f0e25e8b5910911e3e198835d18b5173601b8d148023004445944798e120cdc2e6881b08f22b4a2e6c2e5066e1ba468785cd0e651e2e0c283568dab19f4664468783de086c12e4011802222a204bc7770f1d004600880971116253c4a040978dda025a1abc77512720bda04bc011012e0d5c44888b711c20ca443343579bca025e452809711410b862f68a82845b073410941ab86d206ac2bf420b8a8e35ba0d5c28b06ad025e0d58d0f012e229c19b84af0a8620d436a891b1be21cdc0d083b1052e1f0c3434097835612bc17080c11a1e0cdc43f8097046203d423986eb1052123c38787110a7a1cdc14b88bb04161cdc5cd878b0f8a08b433e836903960b023c5c5010e6e2e6c5bb822d0f15082e19b84af1a1e0b8459b8c6701ae22fc3cb820b06e206841b480890afd22ee45d893e8dab0cdc2a186d51be21cdc4f985cf060521fe452887f114122fe3bb87710ed6) (ReplayFast.packedGroup 6 0x18bc37481d105ce07fc4d7833906760cdc1b580a3023207945ed89d6830b061443a41a58f4a1bcc4218779034a11ba35fc7090de6285c3d2446f8de62b9c2798ad306ce14f40c087c0834b1e3442187a5025a1bcc269870900d2169c57384f309f6143450381a50d46229c32883ab81ca18b45708730834b1bcc19d8337030a1de442187a5034a1bcc19d833710861e944bb87310a7a1f040c0836b03ff0adc46741a58de621644bb81bb0e6214f43e0418591620694384878d046201a43d2856f030906963798779025a210c198833711160c744dd804710ad0656375812c830b1bcc0d2412d825a22920afc4fb189504b603487a5025a07fc47e875902be1bcc3d2812d03fe01a41d5846f064e0bcc1b283670dc206540c288e888df01a447e875914ee057e0af886883ff1ea409683ab0f4a202440e86bf08de20f4222886303fe2162237c75909660e2c6cc86410e4a13cc23746bf8de60c9c4db82f306ca0d9c4d78c7d03d61b840ca81850d7e1ccc1478a3a903b0d6c0f389b715ba207441e8863131920f63ac815f10c120763028759103a1afe22284d30eb20d941b382af0302271c2cb851b0a7a1cdc33a86bf0d9d202603488ae8f5304b403487a5109e214c3ac87a910121e923d4c15f10790b0631186d0825b0eac3d2856f11e20b0409688fe858323c41d587a50ade1ea416088b08f53363445842c18de601a43848329034b1ccc1b28367051e02145e382c10f520692478c0550f1a23fa096c3290e121bcc034812d12a10eae452806907561e9445588af116f1d6402a815f10b9218e3ac89c8903b079c4da80290b6e0e2c3208db910c120260348853064e31f4423844514ee07fc41f43ab8f4a0eac27988b10e12382438f47a58de61c9c1ad8011124a21221d5c8ab1c120eac42188a50d461bcc3bc88b106760cdc02a885d03761f0429e805510ba1c24379871d0c9e1cc457384fb146225dc43a88a7063a26e21d5c8ab1c121a8c452833906760cc442188a31162180c259838b0e122b9c5cb871d0a1a191c4bd8aa7005201d44fd88a710ea0ebc072831d075626fa3ccc80b17a633e2014c1e700511e2e1818305041e083454e47578a1a1942252c54309491cd62038d450af9028605080fc8e5303bc27843a5940e2b9c20784df07491b0631685e58b4217422e6c09b116d11d633586d288770854238442388b612021eec4df08b611fa1c3c4410cd6108a0ffc6231321009e013800e81470ce419d8a7701460daa06ac77101a907461d8849b0e5e17420afc6691b7103ee01885cc81470464122406980d2028c541815e8147028c38980690e4e118c1ad833106760ce4351809b01f6074425b8a8114e215bc1ae835f04ca030453589c503fe22b41ee838710e90f7619d833903a20d7c03484b714d62fd43e28bef19661d5a1c3c221062d07fe33e8bbd0d6a020c40441d193fe01a20afc0690de612dc52e89250ade028c3898a1e8243131c1de40a38d4a1bcc3bc40698de61a943bc85370d4a1de405189250ade10ec375812100ce01a415a8cbb0d02069445587330d621e945d884748243249435280a3108604843bc856f03fe0b9439681d114561bac68781fd115a22ac1c382bd02be059c06987350e6e229c36e86750d52179467985b4870f249435280a3108604842b7843b05ca1cb40e888ad1456343c0fe836902b61e6408c86b50cea26642f385e5075e0e1c45141d18cfa1b5439b847d0a7a229c26483dc82430484445415f80d61e441b887b5103a1e5c0af8a6f042600140e681d101ae218c65b44758e2230a21c3c4b307a507fe21d86a5014607fc3bc415b82b62f1c370830482c71a04102838682c3058c0b089f3060910ee19381210d4a028c3bc89410f1604f20afc67d13f904864218a2b046223c417c86a50ef21c4c492856f01460d6c360898d0a6e057c15e82b508ea22b421d88a7093a04842a5880888eb1c4c23a8c0a8a6f17fc605415f8d4a028c1b486c1124a0d6c4c68843145623c42b78537115a10ec45381210a9615240af80670d02069435a86b10e661e94204878082bf057c51c41218442048439b415f82be1ca45084a3984420c74399867514711b0635280a311e20d9415a89250ade1b04528c9f305e528e651689988a6f19f436186b50d621cdc38787110812021c0af8536945723c435280a30ef221d40ffc60b03fe302a478c6a50ef21fae02a8c0a8d830d9c1b280850d8111d633e86c30daa283c39b870f0e221b8417a88f103c611d425982110fd60eca36cc4550db11e2e193878a8b731c0c2dc4a038c062d321ebc70307ad214624c88508db31b6461c43dd8df60f72414c09b105127163848a3890d71c04435410b8df6042a36ac6fb0da911e637e847891131c04444489f895a36d22f8c70119590f5e2f883d690a31bf46f8481b81362ae224dc70109351f0e3808a8e8f1f070c6bb472d8136206a2fac09b16750eae264889e854315bc3e1421588360eaa103c2a11b7d07fe15c8369124a15bc0f38cf11576280c17a86e10dca0ba45e3820703fd0416023825881470cdc44580a306621de40828843063a08542f9846d94f222b210ac84310ba24940dd852d06760ce410a835d063a0cc453c8a53115a229c33e849d0d6a1cb42fa8425177a228c29e84d30b210856421831d04620cc453c8a53115a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e237800708c6169c45b86f0800f302c4588cf7000e118c07a841b15ae07b419284f309b2060456584fa8337001c453417985160d9206cc7450e8614f433a8481175a174a003c0d90442001c073c49f11e9001e06c8007027a1bac0c8855913b6282c15581210346039a090c2f30dce12d445140e7824203040bc807300ea039a0c8c025060223f209ec025070d036611080d9000e23dc3a684b7158213cc5b740d9800e00942ac8753166634bc3a281210d2a05e4060807300ea1cb406c80e7896e28c417982f701fe07ac1e240d98ab22ccc09080c10ea6317425b80d911621bac52f80e681b304f444e400788e6118c38984b703221bc40cd85a705f20bcc56b832505ce0ba4286818905ee27dc00b87770ee2001c3f187970f5e03641cb40e79a5e1a542ac875310d224bc70180e712da252227dcafb0d45048609084948323064419241218242123a24fc025060111be11088a8882b14043d643cb93b615641e5816f14160aac1aa43e185ca222a1e5c9db0ab2304449e8a0b0b2a1aec20a8450870f2424180c365056a0d9c0c489fe83db00941b3818103da0f04453849f15ae143417986e105ce0ba417b89f70e3a005c2d98ca483db1d4c222855911f5036606c8a3303d908de5cb86dd0b36168438f87570e39066e27d82370602066a11bc02506ce062411b430188de00942228753096e0d9c1b28181055e2b5c4fb84f3070a305c1c38b2b0aaa100a11bc02506ca250444d82b513fd066e2b78025034a1d4c11b83bb07960f84562836706ca2e5c0c4819b0602223c4fc889688df250442d43e1804a118c07a84d907960c940c083e108de347c447446f893e11541d886310a7a240c2c943e19a3e22621e5c941112508de23982368793059c2a7434599a6371a180c0cd0f120c042a7828b13bd0c960128366846f00941ad88b1114e0884454836706ca06040c48067115e1d4c697823713b20aac0ba893d00e508de2ac874110ba1a3c073896f09e2100a110c0251295039e2958c2080cf074c5cb8ac8804b069445981a50f76026c073833106b603d40128455093e0f840338191033e0d7c1e482f905e61b9456089f717c208dc3e9880d068a145414c829509be30640608311062e0c9411088a908de22b42f985d28793019c1b0835f033e066c0c88025093e026c22a83e10f76069417982e510b62254511874f1b7227dc5f086370c8208dc3ff83ca80cf009424f809b08aa0f840d287bb06620f241ae8a6b01fa2a844c980cd09e6005413286eb0cc222ac45786010e9e019c454460197321c92033c77900ce0a6430083c500ae1ac2330c74d16dd0f261e480248c6f22543dd8331113626c444c849f013611541f081a50e861a8c33a80750dd6225c2f6859b1bd6174a1e4c941093e1ea2012c7bb066200944ed88a6804b0cc43dd81a5096e18dc1b0835f033e066c0c4809b05e61b9437382e505ce0ba42358be114460bdc00b823705320a543b887770ffe1e5c3f680d901fe0f2447989b111ea0f2c2d980248c6f229c0d287bb01360cc41ad80f50f8220741ae86370d7e03f4060866111160994457878d086a288c14c829506220c5c1928221115a34f460546618e9a1d143a1853d0abe1a3c3fe857a8c6f1f0440e835d066206943dd8333066a24fc5358bb30f8a004c3308265115e1e3431b843512bd1986352874d11b21d143a184f30abe1a3c330481d92821ea60d287a88f830cc43dd89db115118de66880350c6d1eee07388b08f530dac14686bf193e29aa3d2c4350afd1e3635a857d0cea26023bcc35f14460d1421a8a0d0fb215fc3218b9a8c6f277c2a842a58c7a0a9434f447590de14ac47b426780d61eec1b888190eea1dfc0818bb308ea15441338cd1000600fa23ac37110322ecc08185510afa33444af801508d61b7c371863681cf069407388b285b7110c16d8474883735a445440e78652039c17c81a5096e0bcc56b86e105ce0ba428682f70d7e27dc38e80170b661dac0038acf0fa21ebc3ee8345072e0a54146841b03d90f860b483e08d7f057460345d9972e24ea073c32901ce13ee4a086be81cf12dc198894105e62b5c17382e909e613ec286850f10b60bdc4fb8017070a039c49d889b0c561d4c1c38d3708050f262ec85d307920eca35fcd6911291ace3a2853d0aba306403980c119191a8e3a987450e86157470043ab859a0eaa318c6f7197d106e30789a48797019c14c86b30d620f2c21b426984d2167a0ffcd9f06d5074e2868dce834b06940ff88b0834b069437981d306ce06240c08365010a01a423180f50e122b9c39984f3051e371c49941d3896e07fc0d2833911621e3417989f703a6279c11bc9a105ed074e25b81a515ce14343798a0706d6040c0408339067624942b78069138a24cc5d28bef149a08e411b87e1163a25ec03d862f0c622f241cb89f503a507fe379892500d211bc20d8231034a12dc034819106ce0dac081833b067207fa20dc6f3124a01a420d846f830a217220dc1a503220d9c4c488748757012c04e41ff810224ca0e8c02b1c150696379892500d20d6c704898d030b14b4457875916dd008e20d802281470654458878d030a1afc0c281a50e12210c09687a515ce13ec2868a0701461a8c379870900d2169c453865109920eaa051c8a30c1e1bcc22a8069025a169c3d2856f0ca2) (ReplayFast.packedGroup 6 0x67e04d83208023026c0088843115212f44508329033d25de36086508f571ccc398833d0f5525d604287bf13ce0b0a4b7c1e718d525b619489af1a4a2e5c0e98ceb1b85259658c821d1482266a485c009016e017c48549598c4634ea345c2990d15249618f81b9070106c649281b1059d255e1dc805292a31a443a0494b856a0ccc1b449498c321782261c4c310b124f6346863e925f18643ad82df0cb21a3436549279632048a340c33d0d022b342fa481d982a2a5a189cc8f103a0c4c0158b9e924b0b8c63c837a85c70c6c1be838305c62c0a487c4f31ae1241e060872c919f0c7c1b98315132d171e33e85f3076233742e3473b991e0c74189830f01ca1cec467425f863a323c12f490384b6087c03948fb85ba2bca14dc29b045522b62a38bc70af5171e1d885f90cfa17c40608dfb0da90a962e382a48bb31764456425f84be22b247bcc4111591c1e38388ac91eb359445646878d0e22b2413c8271159089e11388ac91e72c8445648f192ea22b2474cae91159233e4cc88ac916f358c456489993c222b244accfb1159220e54f88ac8cf719ec45643e787ce22b2139c273115921ae5d488ac90d331fc4564863949222b2430c5c712c9216e4f488ac90b326b44564229845222b210fc21f1159176e2ed88ac8437086c45643b9877222b2349c69311591a7634e88ac8d2f1a5c456468d8d1a22b230cc6191159185630a88ac8c37186c45646138c2622b230bc6171159213e2e389568d3f171c34f422f8b8e08ba2f3c5e71159177e2ef88ac8bc7178c45645dd8bba22b241ec5c7121d1a4634888ac877f171c1df46278b8e189a312c5c70c490ef62e383bc903b249c45646118c2222b2314c5c70c51200e16f861f0da51ff61bf837d05a20c8a20bc41708a11f8e01c89ea8faf067444147d39426005c2da47898f12033453047c58192062c07e40a3800e028a3e0c0ab01bd0dae1688382823304641b547bb8c0a1ebe54b8c7717151aee02680e50d76266c58c47ad80fe0f4a359c5030d651b1e3ba86c712f5068e2178b2f10ca150c284857d1ab2061c67481a30d69043658c810d133509d625782748f5327dc3cbc01705ed1de6026831f04c51d5e52c8a69072632ca363c02517691b060128a688d7b33a40d186b08d77132c57c42ad8eaa0b64156419f85ee067c07e810306ce0dac0b28081002637fa359c64914391aa638684f70e35058e19e8162855b0dfc15686950d961b3c3a4853d084a1b1c596857c8d0b13cc3208b06831f063c6c943cd8a0a12dc37c810301fa261c5d98a1b0af61aa41e680830192005420283970fba200c3c387690aa20cf434246a98a0a2a2a351c38306fa0d244cb46638a1e2cc2082c31d043204144e94653863a03746a789d28c6f1b9417944a1894210c42bc411986ca08fc122815d052a0462300c0251b0517960ce80330afe022412245d98c2e1a3436540318c1e1bdc10483b110d6048456a85d70a8a1b942d185a115c60c1c14c80d10061162631786e88a9f26bc2ec4515893a18c2270c2f701d21c645c5425f809a186c12f43ed89c21ba20bbc09b091616242af801081bf13bc0bb405381be1242018cda112f62a1c213876b00620f4a00dc01b00a5035e183830302ca035a11ac3ed07d508b611a822c81d71bf407544fb806e12d615d8242895b1d0c151863e893f14f468d446f806a345a20dc1dd1182098a1e5c5fd13490f162e688c4874b0aec159897a870f1c2c483432588921b42180c7090de62b4c3998365140e1aa41d242d38a861212133c71d0e3e103c3608650844319dc2f241ed8c9206ae6c5871c834b120423f80d316f1068e3988737051a32d20cdc61f122906461c584ad0c0629620c4c1670e59061630e8652827b071458c801082431bdc1d885f90ba903e66c8868a81b30d9c07c872c8187198c36940bd819a23b201fca690e1a3422003c1a5000e22ca012c1eb0d79001e003835b131a048425b8007004a067c454874f0a5a27bc0c28d670e4a19041b1818104ca100c2aa8b750b2900960618121004a03d406c80bd007d04c62b18d28807f009425b8b09000e069413288a901fa0da452e8a6b056a1bac01f88aa817b2c2443a84630e9e14b44f78d670806155469b836909e20d441a982af026201cc671805d037e02f448540d98242061406182f9096e22a4457874d16de03f437584f3115603a42348c670fae29aa061c12106b6030c0cf80d9031222a2061c0c3004a0da415a8a5d027a222a0c4c74f0a5a0f2c39240d9804a222c45383e11521030e09086eb030a222c45488af11560f8406c874d16de322427988d8807f00fc061816719a215f43568077171600540f181aa807f2ecc3c38a8704ce1dec5e18aa7002600fa09ec0250e5a29ac2fa893f019203140e6801312890486704800681b30b9404d80d901cf079449f40d9804a2f4457a40678c922e52003c007034a22ca003c221000e039c0038cf70336019c37581910e9e03640c4812115f6111c03a8055115e217409e852d037e290a0c4c0d919ee066c00380670e9e1bac0c887450a7a1acc03a88af027b12dc0128365064a31f431882b503122de206cccf70136066c00380670e9e1bac0c88455096e17b42cd80d906a60d440908a3100e6111c02a887505a6217402581bf12b1019e012813d06ca0c940c48067115d)) (q (ReplayFast.packedGroup 6 0xaec21a82ff0d6a15e435b8c19090218b4207845b0ee6203c12241a38a86068c5bc81a515aa327433c8ce9164e101c2bc85090e8d068e2a181a30e8e334207dc0fb0946150c37c860708161c4c032833d03b60f7c69682ff0402306424084850dbe117463782c30fca20b41da86891ab212846aa83f71022005c3bb42c383ca1daa122c5790afa065c28b41db8a860bec19e833f066e2ffc3c387bd03b60914240847f01a20bfc1618bfd04861dac1e381cf0af215f4374876d0e8d09163ba845d1b01076e19f833d0f0e1ef43bd833716f20b4c17f82c303b503ee032833d067e0cdc12287870f7a2f64032833d067e128c2a186f9048a102c17f8481090a117407d8b78848b150c2518a391be903ee032833d067e0cdc25180fb048a28e43b4c787186d1a6e3a385170af5181e2058065067a0cfc2a184a30df2033424287d716f228cc2a180cd0df2128c24283af00ca0bec18381fd0816120436f8c6f0cea17842f4833d067e1f5c03588330f6a2de422d86e3066e084c0e6860710ca33a420782bf1705181e2f486890c5a16dc30388810c3223f2303c6150c222212205c0650a86128c37c840b019a0bec2408485060e1b7c2e78c6e881701942a184a30df2102c2e5c2090bf611ec1ec82fb8dce0bec24043d987b20c1a23dc5430dc6172c23f43d988f60f622e5c6dd0b9631ba252c87510862284457885d05be1d6c34d40eb80ca150c25180ea8817019419b83310a86128c20580eb81d617cc17f810a881721d442188a1115e0b7c3ad89250fd6217203ec04d09a20492032c4a50a86128c37c891913961cdc4f980d301a21b7c388870f0cea0c0c23f81fd052e0ebc2e785e10c0e17a42bc80650f0e01ac0d28cb50ef61ed420583d501f600ec001821280cb150c37c84a313961c4439b870f1232034c4f98303052e1b7c23f85cf0c0e15e42be81fd0cea0ebc2f085e91452019451c8d2d032e0f542058b770ee61da435b880f1046145c1c5865480f301e403e857c9477021c2bc406580ca150c25189cb0e6e28e436f87110e1e11fc30383b50af21f943f3880b105e103c35b868887bf150c1ef8a398a86072a4f5c2b718e926c618c874d0d4627ac0da899706f51e8e18c82df0f461d741bd47a38eba27aa0d5c0fd136203fa01fc1ab0c8e0bc43e38cb9007d0bae22083a883c3250c27381e105d61e8a0f4c1e916a512d601984b4946311140dd84d30b3128ae1988b5494470cb450fce150e39280643180728f8718bc31689fc8d4f2c0c58789dc81f30ec42cd838b09362bb43e185d10bde27ec1e78167052e280435380f887eb188c22283f4942f18646478272815f03740588d4f015e01ca508c9af172e1c7c578872113da1c2c206897705e1282e0fe85de93ff1d0c2258afa93fb17e465349f78d1e31742ae89d893eb06fc03949518aaa25424f7c0750e0927ae58181c90d4527a616a8a3e85471094661408d850e09fc046816f05452406480828293c30ff4200867293bf08242fd80cd12b9276e3798ad293b32e0436749d7836a072403940d9866e03624e4c44507e5271e2258596937307041bf42a3854601ca47dc62311f526d6025825c928b103c4a2451b8a3614a420149458c5a19423f4c7e910310e565b383948fe71d4c1578b8106ca15743f945238a461464201402f876210bc66b8483090a00bc22e8545128926c603f81a8935b141454b48bb906222ea4d2c8f5191e29b41dd49a18c1221e2171c307162a210a0d8c1b105c50bf637282fd0ba92666264848a9323154440b88150fce202c1d9822093130ee4263848a92cb0ee45e249578b2602642c748fb888a1b4a208c463000e06521f8c3f307e2104420147ab89a6071c2cc478b8dfe1eaa1e6c19307991c16381878a8b8f1bec2e341a58e0a06923f1c35b18a505761ad8dd282b705740ad43898e020e2237ec5fd0fc5058e37f816282c31bfc0b0460d863e25920d8c31b036113ee3808d268977183427d42d38dfa0b4a237c4bb08dd0eae03683aa9153132c4ab4765838623ea35dc31b0d751a8e18c86a28ec31c4c704413d80de04f2249c61f092500463ad80108adf15bc3b047638ade1d8a26ac56f09a9136e2b784da89af15bc26b45358ade14d2299c56f0a651d7e2b78764889f15bc22744538ade114a226c56f089915a62b785688acf15bc2b3456b8ade15aa2cbc597115116462c888a88b2b165445445938b2622a22c7c58f115116662cc88a8838b071445441c9839222a20d7c1af115106ce0d988a8836b06d445445538aa622a228ec51d1151146e28d88a88a33146445441c7838e22a2260c4c11151132626488a8898f131c45444d389a622a2225c44b1151161e2c388a8888f111c4544445888a22a22c2c585115116062c088a88ab7156c454455d8aba22a22abc557115115562aa88a88ab315644544441888222a2291c523115114ae29588a88a5314a4454443d887a22a23a9c7531151149e29388a8837706ec45441bf837e22a2296c52d11511d763af88a8899f133c45447598eb222a23a7c74f115107060e088a88e9b1d7445444cd899a22a2126c68d049900463a68759002126061dc85e2827704ec17943c581361cc21c4c4a71a4d067e1c485071a0d00460cf801111861bb41e245cd9b2a16f2190c6bf1a81067e00888b1033e001c55b86ed0b99) (ReplayFast.packedGroup 6 0x2bc61e417d827a229c072831d024601340238a2d043a323c0be8072838b04f445380e5063a1324516821d191e07144ce8073039e05f60be83bd028d071602381c5024504f652388a6821b007c45040af863a03944d3801f131a02bc69140dd81ba274c45940af863a28b410e80ae81bb228c37a804701ba027c18e8231021a04f408d8123016602c424b88e310e20c9c4db82f30f5231f41738766821b011c04f823103aa02cc058810d12e6169c45282f705e612cc17387a90ecd075606e831d06220cc4329811b12e61702086c0b10213102c4554043858a2ee2020c31d05aa0084007821903de096a010c0431a95007e00f802104a20c741248109049d008618e8247145a008400f837301ba0f62010c247063a101c685810d048e0c7418a899704c2075423183f7003e003c18581f700420f9426a844b0c4900860108040848f087458c81d504961a8c1a58331003e07d410e8b19003e091c0fe835b003222c445983f70dea1d6c41e82c3115d092e00f821d16320c320eac24b03aa2292186c24707bd07560ea801f03e60c320eac01f063a075467a89c2862b0d2418a430d861a003a1b9c31d06e5101e0f7801e861b0374059830c8497007c125831d1a160f661ec81f3003d0dce4cd8926861b0c744cd8b190235092600f831d0492011c581830c858719f46dd86c2839f01342698122803f007c35181cf0c19098e37a8c5e849f011c185401f803e098c10e8b19063a0b0c0918047049e0c2e58183788587098c10e8b19063a0384185899706f1098e18e88cf04b2011c5818406803f043424b83f7063a007c2648c510eba134c267874d06e60de41988b03008e09641318219061617a408d8423114e2aac16188c711be171c47142c38cc60b0c43886d510d90b0e3318bec803f043418e842d003e265c16e88cf01c21a9c10c824f0236326426a401f803e0fdc216810d063a0de4581834b008e15bc13186eb0c49007e086831d05be0b0c3ad8b03008e096413182190616187c362811b15e6007c64b86f0885b0c7421682df12b110b6216837385ba0dcc42b442d89a21aec02683f7021a0d6c18e80f504620de43bc825906622c0c1a5830b0bd218840fe82190f1e15bc21c845b085a285409b84a488b7238c555845a887323ac21c88ee88b731344384439941e239a216c5430216237c626886c884f13ac2b344239212243446985c711d9102e02a885c880f18341bc43f7863a323c47983f704b2011c43443f783de323c18e8d3487bf0c741bc403f8e3e180c283871d0c8e00fc49c8d08836707140d9807287b307bc00743c3838a111c2cb43b5851624ca17dc21b13010b2e5c98072832b1bb40ca423d899a11142cc41a38f9e1fe20cbcd810ee903ee22286c880cb065c2c182d300ca0b2c075c1b910b9019617280fb05e6253c49f872700ca0cc407d82d3034603ac43a81e71a65076e22e80d10901068e18f82c30ade0df20cbc0fb116103ae16982e50df2128c07d8065067a0cfc19b85430346230c4708c4d183221bc17f81b901d6076c2518455047a150c31883310e4e140427a819712f60bec48482c3110e183c1ef42fb8d4a12ec2b78887063e0df211ec70f12fa31ba0cbc23d076a31bc3c087e481d70b4c07d8065066e068c46188e1189a21bc0dc833101d6065c484888705870c7c161423d8e561ba423d82fa834708f40d188a4847b160c11e42d390861be425185430786353433a8065019a0b4c40d8485076207f41d785e687871be425180fb0a862154066881b090212140fe86df075e31bc33a85cf0bcd0bee3198c8507690b4e2a180cd0fae12142a182fb067a0cfc5bc847b0b92173c1ec4245894618c458f83c30af108f6122823d0a062292165c065066e2282161c2df06f1091607d85430df23534458423d80ca0cf419f83370a86128c37c8b070af604ec2bc862d0e8e109c066842312f5073e1658b1883471c24032833d067e150c25186f908aa140c17d88511836128c318813b16f1065e032854309461be42e540fb81f621d403283371142128c2a1806506620cdc30380fb032e068c18f81ce83b704ec22a84670a7206920d1c845107e076c429419789461be411e86070816019419e833f066e0cc42a187270d4a068c51c813b086a13cc2be86b7032e190416182d3048a210a169c0fb10e90b0e3af8724848b375c42e423d81f6181c2058065066e0cc42f4893f03ba21d442188a1047a14dc457423d863e1d6c16f8963144a240a0edc75b05be0dfc0c0890f0af5073e43a88a1115e1d6c39e413b947615ea07dc60708161c4c032833d067e0cdc2a184a30df20bec07d860b0c1e073c5ff878700d62de40d288050ff620cc65f8ad50dbe31bc34483f70d3610e42bc813b0af9073e07d860f0df2128c2058065066e150c0e78c6f0dbe1c44387847f076a1f94122880a839f1be425185431a5a28e407d860f0c0a17a403282fb081619d439582c3047a073c22d81da839f11fc37483b5039e18cc3fb87e483b7150c2518065066e076c122c42d048a15e20edc5430946019419b81db010e15ec122c4f304890b0e0fe82ff19521782122c6eb0c0a2ce46b888bc83b7117422a8543094634b451c860f08161c4c0328245101a1f9c1da82d305fe360411e40fb8df2128c303840b0e26019419e833f066e150c07d81a307be))) (q (q (ReplayFast.packedGroup 6 0xade3ae849d08aa330446984d3088a18c430e84f310010ab60188753024e0cdc486408381061bac1eb88fc8107020c33483d70dd600c437688db0eb21c940d4c4f31661020e37583d711cd00c601884970df217ec10485d7075e257406084910062128c1eb84af0105049e2fd89228107388c4734031841217ec37c895d07ee175c49181650b46049c19980830062034423e81a905720adc1b087870e6906a65fe8243128634b43ba40838bf6248c09383f70dca08244ae86f90bae0ccc19b8165041217ec0d4808306e21e4440c87ed032e0ecc1e3894106ba090a0d4c35f05e5020e4f58083006e065c3f483b2832f37dc2be412796be06a44a0868107ee168c2fd8923041225740b286f90bae00b407a88af032e03441568127047d0ab614682bb0eea039c4a141978bf608c40cb82af051a0aec3c887ed07660f0421786290d5e190414386570b89049e1fb85a10dba17ec491820912ba059437c85d707ae00b407a812701a2065c14682bb04721e4415687ed10560ecc21786af058a1952156c5e114f617241d2419799421ad41d984350fda1e0c01e412783ca0fdc2d085a30dc61b7437285fb124608244ae81650df2175c1eb802d01ea36043b5879d0f26065c06b85e1065a11f4551812709ee13a2119c02b060d06a634086eb116225044508b410d0219942fd8923066200b437c81b9055a1f8c45980651a9a14f445288a7098a16e20cbc6f9032e0a3411941979942090c35886b50106102401e8655100e1df2016c2090bf6257442186f913be065c25e85d7061203241fb85a312461a64146869b07661bf401c802d07962a6400b85f6832f210c0cb81a9041217ec37c830912ba0fdc2eb89230b4600b425f83b30fca039c3b5402d8bf6082434c828d019210a41d987e50fda1dac3c8802d12f110a614680c907961da41b08a4a8797021452541a9841217ec22e895d07ee12d435480c90dba168425f803907961bf408182b3035217dc00b83d508521ab44bd84ff0e35065e27e85fb1086082425a86f90d520c244ae83cb0dfa032415981968d5317ec10484b50df20c241fb85d712ba168c34c83b301920acc4ad44fd8d021bbc2fd820910861a0435486f90d762384484800711860fdc3ae86e30b461684184892312ba175c19880c90d320abc14684fd137221ba27ecc1f08d22f8427e897a8d771bac34046a98dde12dc6fc469b8fda2d8c3c8445d8572082422e84b517fa17da34cc3cb17fa322a340c3d71155107e338875b05b2107c6b840a781a2029a236c44709b104f609e846c8b170e44577858a86731c246a483390601194e1578914851f1adc14786ae85c31bd4170460d888a183231ac62103ea1de21e7c3d31a620f3a319c2d90da511d628e84748c6311143d546259096001c46b4529938608ba23ac4030a5211d2307c6f51b75021e04387ac8c1b06cc2cb43418ff21f641a045e989ee367435445e18a0e310a00ac42f101625ec3f283b713f60f4c040801500fe17a44e085e08c0f130455642039b2a04ec54341418b46080c0a045f784121c0c4b8895d0b462a72017c3b1198a1c0468880cd041a083c01745e98c922baa292c68f13fe196c4fb44998276365429244678932119a1b5c74d06d513e618c84f9116517865b383988bab130424545cf9092130442545cb88fe202a2e0c5c10afd17262a08caa8863356c21885c189be15f22d8c18d03422a1a2a3c4f508cd14e648f88868a6f273c233451785322372284c295042113560d789f485d7111417544a9925600ea169c2d31095129621986b68943295c39243cd897e015c6cc41598326141417283cd01d2058454d8c8903c6261c5d98b3711b215fc61289430b6210d43408774814324ec3fc8b510f4202840ac8128853f17cc33e86f90d861b8436a830511f21cda0eac6f903a905860c5833f02c106d60da829f06f5121635288c10c461b2a1eec76b07b90fb63848a070c8e193c1788ae7127216ac1f68a68890719242ff8cfe890317cc49b447f8c6a25f2111c333044511ee59b876b120a24fa22ec91d041e0ccc571435798ce0cd4182426985ca206c2fa8165150e1dd43dc876b004a09a20b5c1a10f4900f601e835682c303240b0854702d5116e003812c8873241c08d442d8d5e0a3c15f4423870e1c6c32787f8845b050c116440b8a7a0e22203c70b0e1a29a2183c2af048508ce3c982bb04662a1c06b80d3060d0fde37c85fb12e10f9617687d487bf16cc49f43dd97fe2bd21ecc78916610eae2868be886e7232c38c88668623183c5fc430d830229aa09ecc8f0c3604f2185c4bf14950bee3ae88fa858b103420483d485871ac4357828d0d3109461968dcd065a24b4127c8cb19d629a2125c3b3049317442ea82970421091e17887c7171a0b9c1748797135507de30d82fa83ab17dc5a741cf89520ec41ee848309f6202c0658d18838b0294066846083331d744eb838082fb11241d5417382e613c209ec31906922c0c4cb8ad881bb188c06e410d85aa256206ec04d09a62722057c31d114e05f426580af077a323c51640af914e05f40cc813d063a29b464780e5092a14f42658331021a02bc52880dc8333229c072831d134e003c45380e5038a043418e81d512a6073c0cc885c83ab229c18e821d1459073e08688a7039e04f20bec13d02fa229c0c0810d039f) (ReplayFast.packedGroup 6 0x17fc0d08c890676029c1ef8a0c814f0b942578775150e0dc44a1879b08f6206422c84f50aa204a4053433b824e1172194c8a50a7a00441738c0d06522172173c411116509a61738269039a0bd2134c8a5181a217429e833b07ae22bc445853d0bea0d7419985f506621d2c33a8c0b000a000c2ff81e31af22ed421a826887af0044194433b85ce0bc40f18c0a865319843a0868f124106560ca88b284330ca46b088a483df213c1404105863a07bc10c8e1902090ce616a861900410ac63388d5e855b1d4c45940d9855a07fc32488af01b2360a156c32907ad07fe1948a1e81b3079c43a8329013616bc4d785ab0c8e193c32081ff097e228c22286a503c607ac0f384ab05aa188c22886cd0ea619d44598709067203643998ae70e620cec4e884df0ba61e620ffce1106520bdc19486e10e3a27b4173807b135e079c0f586011026137426f82ad11660ce44ed81ff17490ab619486e10e3a190451088af05ca01ec393875305621a4415687f30d9e1104201468b85be1d742fe468987fe100429941fb83f633820aac15510b905460a8885c8aa7131c2a985968893112458d41b981ea06e45a0463f840e18fa290c52110b90186030885c88eb11d442e46818e1231ba32bc10911a5147e28f885c81b30ca406c465586321a9a329c2290bbd18d62d18de88c6322444498c3b1081146e136863e895b235c066889082131bac08486ed095a22cc452845b11410426084851a8c53196449e8207112911de264855b08ed042637581090eb214b46cb4625896e20722fec1c71269146e28d8d708bef0e2c3e344ad895a1d64334851b0e4912b63ac868f0e82196434787590aba27642ae86590eb2112c25680728a13189445c41bb88c6028c4598753136e21740dd88b086af0e4c1c5850906ad11d609b84748b9b186c44145cb9b5e230a0f9c96b03e609f22dcc95111650fc6032887c837714b451841778996013431183e7077205dc1f8415b8136048c0ad8cd081e706ec42e4083808e020c07945a18a2e05a4502455989e6142c238853781722172294c7c505ca0bd464483cd00ae078c1428525153a149e4af80fe8a4b06744958a6a8207067449581028863077c49f435783c60b9404d80250eee1dac3ba87ed0f620cd41ab891b0bea2e6c1d98221042506861728c890bfe12bc6118a5903c61ddc03b86430c962e6c29b403b8bfe12bc1c58191096a308c0f180250ed61df401d81a108622f0450645098b660a12092c52710b9047e0d98125023e011c4a640298c0a00a20e0c1c110b913f633c8014850b049c358828b051a17d2137c26f050913a61988d46848f24e412341ff93ce07fa25ac42f09720f52251c7090de60ce4573833b19da01ac26f88330d121cc223cc2d10c690dd616b837883ef07dc454800e80370dd400d44618e16191408a424f972e074c12740138026060400c445d856a332c4a5445185aa23ea21bc1df05ce0bc2214c75d0c610cfe19f8a0488270c6c5d78b19068e0b1c1bd4409896a2a72106c09b097a22b420488350a82172414c8203027601ac3b585bd106609a41068688881329a4418809b097a22b4405820312ee03a441241b98fc606e442143f7906a15042e643f385be0c6418940c38882030a1ebc9af0c020f2a046c383011a0dea1e5cd571b12101a1e3c66b08050e96057889286cf118453443618bfa329a183c52904c10ac60f381e303d6166c2f6809b05d220c43b587bf105e1ec4158836506ce31a404286b885631a2c28485d2855b0ca42928cf6848309bc31f4239833a2ffa119c4b31b6507564098a2282b312dc032815881430aac34f40139722140c535801311b1005e36f870f08d62f8400b80a08313165c2c9841308a1049e14b82990be9048e0b4818882172234057887681a319f4016407f8e1e1fd201ec0cd032e15fc2e08817102a141c28181c50b9500c63a3807f010a090a016c02d006200f426486f907ee16e436e853d0ab21cc445940a98ab222ca041c1230152049201ec23307ae020c2fd8209007a090c0688238807b020c018802d01ea08242fd86f90216175c12086b5078e00f445f8aae82170f5c11980830572042c5eb88c2821700b401881c704660f5c0418239055e049c19882090bf60dfc3a68c51121a07545d1847d021508e647686eb11cd08ce0418233041217ec37c85d7005a03d4018823904821ac435a864d078e10dc45f803c84830aec6ee4239847224fa119c8a70bf60824041824301a30acc093895d02ca0aec3ba824101a23602041c083077e08cc4758031005a2d541988941065222e40e3875d12a908de222861d0da508ce11988af046e00b401886f90bf6082466082ad116a071c45782b1056f31945aa42b18eba1d4c45a847911a908de018802d09a611141588b5507ae0cc415688bd0eba08da156c2e51c2108de018802d117a260c4aa4233915e0fdc2cd823704660ab446d4237806208242fd86f90eba1d4c5d183f70bae1b7423e8731118a08dc47142338df217ec1048cc1006200b433282ad118e134c222861d07e608cc36942ad8df217ec5aa833107ee0b941048cc1006200b45888237055a071c4aa4237865208da156c05b10be28c445a4083877e00c401682090bf61be404188ed1212330446984d3088a0f5c47f82b10c3a23841f982b70056230c12182ad0ca5)) (q (ReplayFast.packedGroup 6 0x13e334804f0eb61bac712809080df229c032888a809f01bc30b875b02f2073400481a90e0e100c21f86671c0a112439285450d2610641f7804f036208ac2f141a980de185c3ad81a90bb63814201865905b217620d4c06f0c2e1d6c1cf417980de1d6c30b81a9073e185c0ec85db02f2381420141a980de185c2ee806f0c2e1d6c34681a8839b1bb4037875b0c2e003c0e6824d073f09cc0d4424d8c2e1d6c126843f08061a3432c829b85b21b2a126c61702121d6c12684030cce0e7c2a286d30d920a6c2ed81b109ae0faa0e6c06f0eb6185c1f381a9880610fc333863282df130c202896480df1bb403781a90dd61d6c3348091114a0424667898681231484392406f8eb61bac08488cd118e12bc03788790dae079c3d7406f8eb606a4463854705be186408486a507fa07341bd816f0aaa1414048806f0556113c3b7409186b62c6403988470122106c0744555837a28022a3c10906320c7c447884702b2151a0e6c8c7095e1374351837f0706223c198831f00ca211c26d88c902b220a42fa893f039a005a2a8c31f01d60e0a2a3c5211ae106a63ad86eb021206a449786590a8e23344638879095e079c40e4547914a1bac455875b021206a432c84a08a8b186452241a98352100a192c617064914fe19489488a6b1304054848e8a6301740a940fb8c2e03ea297c21502a914b629b812508e11246248840582f6101226ac41f09a912c62588a968a5719d41b8446788aa119a28ec3610786179c05483ba8097012c223805d013913d6030828689cb01cc4b589b481430f0c05083b289ab148420144bf8162003a25ac85706a201ca0eac32d00f631ac4b789af03c60752255c353076506be2c98957035e01ca166c10702a906fe0df842b0b290b0616682c088ff196c4ec446586760eb209bc1370a69018e09b8062829f053c42e415382a621720d7c1af10b906fe0df885c88bb14b442e445b8a562172215c51d10b906b60d6885c80bb017442e414b829621720a6c14d10b9017e02f885c816f02dc42e41bd837a2172058c0b110b902d605a885c884314bc42e441f8a6221720a4c14910b904be097885c828b051442e44178e4e15ba208c7270ec50d663938358880b1c9c2b443f98e4e15aa1f6c7270d410f7e393856c87af1d2c45943c38e8222ca1d9c74511650eb63a188b286e31d2445943698aba22ca1b1cc5111650d8634b88b286bf158c459434f869e22ca1a6c34d11650d461a888b286a70d4c459435d8abe22ca1abc56511650d5634e88b286970d2c459433b8d2a22ca19ac68f11650ca634888b2864f1cfc45943158eaa22ca17ec7511165080e4568202839f1c040e742fb8dc61b62174c6f307d903e638080f885cf166c3e942e3867a0eb2165c6ff05c50af6286858a856b1bdc3e142b18e0227f214cc4bd0f890a5e25786b284df1c041b042698c1212d208fc31d023d0916269860c82831bec0a0421988ae151a0edc6db05f906de200826e827b0c6409e41a987fe107a0d0c2df05f5066e26983c2832b0b540cd401d803e00720c6c31b062905e632c893c826312fc451412d88b62292083c08f082d028e05188a4820b01b469240d9815e23d423983ba81af135442e40cf8aaa22ca05cc0b9000e108205cc8ab01b222c400383e880db382403686ed014f2294003884280db3824193885d019e06dc02e806d00de03d41ad80a712422b440a980b7016202e406f800f00761bac084812d11661d3c2c987410e8a045c083869f044e0d52067c0f51c120654704832710ba029c06786ed0075033e490874f0562100c09885550595029e32f86ed114a00ec084852d10121c94035c74f116500ee0d48105114a029c01d888b095e026c2bd818d166e15e409d800705ca01ac3d480cf0bea0ccc2d887750fbe1e5401280d7048a2c7c2028396819f12bc0c6806b039a11ec2d8833302f101ae003835f08d217d43968a6f039a11ec3c9403b814e05ac08281a9114a0b9c04d84af000e13cc27a85010cc222bc4458c0b05ca078c0f381eb0bfe00ec0d089410b6616b42328a0d050a0d5c0ed82190bea1cb4067879100d625ec3f687b508fe0ecc2e8821284330d7419a86b108fe25ea0d4c9cd020b22940b580a7095e04140d484f3152d06a645284af05ce198460588af0bfe2f8c5da811b97661d5a082c0a702d608644528007108602bc60c81a9018222941738c0d10ba1984457800710860c74082823103ba302c0f5803b114601340218a2f12a62aa408d42199816079c43a416b843222c2053c219116214f44528c0d10ba0b9c05383d7115d029e60580a704d222942578a95114a0b9c0538007108609a414b842b0aea17fc257809b166e05ac29e8c8905d20af415a836906620a6414a87451a7a33c439d887485d3229400380a7108615140b480af161221d215ec09b0d8e0fe417442978bfe12bc59b816b181a217429e857f0302063415e8d790d6e19d4316864b0e96242c14b8bb312f50a5e14b867f19e221d418e8105191e3482174ca8712f61dac22b84e510410af615a83630eea1ea468e4269914a12bc04d82e7000e210c27a85010ae615c460585ff065221d405784550a8a09a415a82bd0a7e1b1c32182e908fe1aba134c26906d10ca615c8b0904d30cc43c640a7914a0b9c1348329115e222c45282e70e4e302c1728123181a) (ReplayFast.packedGroup 6 0x1264225845188fe100a0d7c05d02aa14c4058811701be06ba1f1c60503820d8c32483e306fe0fae1578a8d0d620da429543e383820d6c1a78a8d027f0064452411f8836046654680bb86d204ca056c00703820d8c05683230ffa15541c140ad824a001c0e08363099e14dc1f7852d0b3205441f180ac816f0b645b0406b86360ed2003c0070dda228405c8843023201ac00388ab016e227402a831d099e14dc114811e816f22840368007115601ec457813f0ad501ee70a8a2080d722c4450806d07d6001c26788ab0ad6120a003c11900f622844528007108622ac1198055063a01ac079845d095612d4023805d0a6202ec0aa80ab016e003a119c8a102e7106444540f986521864368407b80f6029c450407b9156046445088b100f6229407c82ad0aea22ba07cc4c90152229407c88af05aa05cc3b084510a1e08cc4514173888a05cc47d4451915e0ae426480a901e6164c195c42b08b6100a07cc575114901ee452807b055a22bc2ba88b080f722940038843114a01ec45880f90656143c1198ce5115e35ac22888a281f301b42c588af0ada0eec07c85ed125214fa07cc0af0b1622bc24e85850c8215bc07c88a28b1717fc324858489570da4255407b80f622c22b6c0f309a615b203dc575115e01ec2f6856f0cb619ac2dc840280f715d4457806d135e01ec5cb85850c82193c228856f0b1e127407c858b111d163e449858b92ee04122c2c9af171a1c8438e80250a1a101a2bac6490bfe01b44d78b8d1442074c0128406893f19245114229843a08a210bc09b05ca2a4410b80cd066207f41b8849f1291120e29688af070a120a2b8ca37050115be19488e885df026c17787170dd104fe195813e87d70cac4a041199c4a046215cc33507d506ee25b815f83ce1eea08cc56910ee046405c883e8233046443a411d89e6299c1f588ec823322ac08e815f0c0a03d403681e7023222bc084856b11c20ae40dd88d28573079c30285f682330ae408c415f81e6230c035845d0e4a1bb43208d73114a033c0f385931406134c45a411d91421c4c455815f114a133c29683850ad622bc241811d1b3515ae09280f3055a08f41f7415f914203cc455856902be134c2b688af103e15aa2b6c2ad088a165c2cc8369019e116c0ec8403066a27622b5c7131b3607b40f181eb0e421c7415ec50d0e16153a0afc569114222ac38988790c060e2c25982bd02be36643238a691b361f1c61180248ad32284455856783ce01b417b411d8ace22aa056c593023a02a4056456783ce1c4c4a781ec864b0c54192843a8acb0c642b182d10835158e1a58319161e275a0b9c1730b1d0b260708a8c848b0b245c083690489157e259817e828f02a40a3455d86fa15561a78a8c89eb0b4418c837887df0494267853707dd09c60c081bd035a03f406089be84db19c427a41f3801609c40f9414d86be13bc546853103620dfa0a4c2d10aa104e616c813904fe0a1c136814b029a052402e805f00e60dfc58b800e8a8f11743924545819e04ca297cbc9153a28ca139c2730b311466193859489d716540b986ce89871c2427b8541090d126e1bf85870d9d126633a802d0651125e1aa83ac884310840308154835706ac5e380fc842f1be410b43b5975e06b40de8c8286cb06f403942c786f60df416389d686a3072464d42dd85ba06c2187c1b3138e01ca114c351061d03960368dab0bea0ed41b24029914204b41ef80b901ca210c455806d15ce368c2078709013618ac3528029099e343459f8cf881cb18ac23986a5114204b41ef80b900da368c4218ae7098a103c01489410602225c19884a3015e039418b822900ea220424780731a02156a014c06d15ce13cc02a853708e20e14014806d10ea250450b888a891b07044aa448986d20eca243c8ad093110ee0d8843a889313241b4848c888702a41d9443f807209a21bac5dd07d60eea0e1c34b063621a40e1837488770ca418a83ac883b0d2c1d6441b86960d8c1c0441980da2502202c43b02a90f7e1ef88b087df14bc29643df8dda04b2139c1d90b2e1b3c27583df064d093630c827282e71a140b941d982e619042798b0703ab0424458417382120754215817303b222c20b9c2ad02f60754275842b0a32042422285cb02e604cc2a98597092e09344708b2911210936279805b14e623b20eacb0b055a093432d81d482e7275c1a6817283ab1074201417b8cca107432084f302120fbc20281d5119a236c259817b0c72100c0bf842a82f707541f788db119a0ab41f588e70832126c29e817a88330ab420e85b90fb5075632d841d03aa100c275817a83ab0fbc08484f30c82101420e86390652100c50984dd085607ac0ea440591a623fc470860309660e2c59143ef8a3235ea1f5c0a907850e7e05485d482e71d742c2817313ad093627583c2848328242598846845700b442041d98c8213cc4c741cd910e00b444e41b1869e0d3403941a98c4611143ae897e82f70ab41e141798c32323c12d417386760dc209bc75d036104ce1a583b281331d6c0278329078602642758d7081331d6c0278329075a0d3c167834d00e604cc2018109009e1d6c19483ad069e0f0c2b3834b059e0d3403981330dda24bc32c8d970c521b3c09b84870912025404c83830646047405b80b10482003a099c66708861b3a06dc17b02e50246201813301b5)))) (q (q (q (ReplayFast.packedGroup 6 0x15f4170802b169502be17e86691ae204e408e40a18bda0a8417e84f905a2052c35280a1109222441728c8906be14f405784f3027615ec382818106621ff2057c2d105fa0d7c29e884905b613e42cd87250c8219c432f85b508060e140a6835d037a0efc26b84ad11ae114c11a8888814313e40a586a50bda166c15082fd05a20b6c1298841015e05e420a8bb303ba078c1368c250bde16d444782fb070a11a42798c150cbe35cc12a80a084a713e40a586a50bda0a8417e82d105b609a4279872306be14f42bc857b084a06043fe81b100ba0274129828686bf166c17e83c307660a940d8805d1b4909a617e85ed09f2166c0a586a50e4a1904338865f0bde16d4050838501ca0b4416d8403108e09560a6835d037a0efc26b84530469052e16882fd115e19a46b8826904aa075c02e814b03621ff212ac2d104aa0b6a12bc02704ae21d219ac14d06be0d92086c35d0e52043212ac139066a09521a8c1ad06c90cce194888711a60b7c1924307837a10ea178c87b003e224216ec1b1035a0df216dc37b070606f40d842b996da298c54342738302062c1bf82af0901082e2828b37041509a617e834d08c9097e0068bbe80fb14dc03e425781d60c7c17e837d05ba15420ffc9e5060d072625e82990a4d05e650986410c49023e0e488b4804f023c013410d86ba2262072c4af0bfe14a2057c39303d6268a056c31d191e342c088825e80f712bc2ff838b0322308c10c826903c600945678bc10ef612a2013c8a1017222c445080ad000e22ac03d816b015e210c457860305aa01b407285af020a0bc44f6888b063a009c45140e580da106438e86e105e2077407240af82d602bc231806d048e0f2a072c88b11460c7408640af908607fc01f84b91ab6193c32388af00da1c7c4f686dd05e20e3c0ee85b301ca0f2c16a82310efe0f44445831d015e0ec40bc40e580da343464980e5066625ea03dc8a1115601b403d403f8e321c5401f41f3885a1ada013c4d1009a188c4ac8b7b0ab2270c01341c982ee22e20dfc4bd0c0a079c0748bb50a02046a047c3e908c6023c4504199895e26b208ec4d50e4902ee05c88a0815b15a443a40ab80e626f404e408f8076001a033c05d106d012629e83d6800f0124003806706c602b41d640678092001c1b181b103920b5c1c140498092001c033831f06c622ac37680ab0152110c1a781b1069a0dbc05d87250b2a197c04781f300aa14c45dd81548177015422e40ab86c602ac02a832681570d8c376831f03620dbc02a845d036a255c236859480cf019c003834b015638940e040678646019c00381c70157001c1b1811c80cf0c8c003804906c60dbc1a681b11156015422e81ae8093001c1b1804900ce0c642b1841b0176265a033c067000e02ac024406780ce001c024836300e30d440d84067800e0124038889d00ce02ae71283ea80cf3894003836d06de06c4198807100920b9418f885506c60174033844b15220274476825701520ae416d81bf0805019e003836d06de06c4198807100920b9418f885511561be41b188af152223b40548273088e234c18283cd00cd01c602480070aca02ac024800706c6114445782df08b606641c0807106760dc42c3836305be1b3c1b880cf078d116e0248451115e02ac00382df06c6116c4eb833b06e2126c0678d7a88b7001c18f83630ff911460558049000e22ac24f83eb86c60c9e168842a8157389405541d9893e22aa055c327000e06c40e48049069e265c1a6834b06c6017405583eb08960ae42ca81d903ad0fae003836300920d3c0d8832706a207244cb88ab115e17fc3248273084a1abc33a83c284e701742ca809d08b6094c143827d0c7619ca055c9970bfa01740e483310156112c0be82730b2a049426c40ab80ba265c45588af0c92210c1f5871b09e614c40aa80ab026a10044f081d687d71b842c6888a810707242678082864f22ac02a8007036207240da81250de106d602e85310f820552056c1b506f9020e18f8082809301244584067818214d4470404990ea01240338327000e0d8c09980ac864f22ac003804900ce02b41b1834b06d22a344b7842a815b001c1b180ad07660d8c1b480cf151a0dfc4eb8587064e226c19d89d9078f11fc1e3432786c60da45468b29085502b6056800683db112c0678327167a1142056c1b103920d3c54680f506c62d82033c8ab0c0a001c1b1864900ce0d2c0568055085502b61b183ea80cf0124455860503ce07b427080ad11490126024800706c60b1c0338843023e2272163c36310e620fc08fc31b038e047a033c049000e0d8c45582c710820d2c033842b093e214c23a89d709070cec20e44759156001c1b1834b00ce10ac24f895510a510ae0e0837e80cf18141b182af151a0b641b4885300ce0dc21f1c89b066a148a0f6c1e7065a07b2163c00706c60f8c163831b11150f8e1a5888a809322ac1f1884300aa01220cdc361075901264558887000e079c0e382f906c602b44708049023b0dfc2448a8c8093071c1b1834f036210ac546805d08ea01240cd88d3071612cc5ce83610239012627980a90b0223b404e849d0092335453343e39c4a001c17c80ad11560f8c43a442b83820d8c1a781b1069a2a340d7838287c707041b183e3085627c41bf442b83820be41b1834f03620d345468383064606bc215845b115e) (ReplayFast.packedGroup 6 0x210a0bec8af0d1604a4457884302fa1e8c445417d800e1bcc3ae8b29024a0c9c0e0833115a6347c29e85930982229a094c1d5115d042e00388ab05ca3224379859b0bda0ba408584f70a0e1c6450985b503c60e544b38683018a29846a6410b85ca001c38488ab0de6166c3748b07070e193c261848714d2321c0e282e10e5e0c1204cc8a5009f013c0088007025a026445782d90026210a04cc04f002222bc00381b918a9013e0088007115e04b443b88c10e2622ac00c804f116a253c44f404f8302001c38984110a0612bc0038b070afe190421289e88023004445240178922122a008c875095e22bc00388ab025a230400b804f0782180c1c58a5b0432308c04c84db0216222c18c83b50022215409489f913260c4c4cf841502b223b41de89770d060536245853d0789042e45588c30cd20044250409991560e2c45781290c82026400f888a8133230c0858011182a119a027c017000e04b446088af009e0264421814d11160c640c183b482b3001c38781a28133230425788af118622d4421866900220534242817d1039013e0038099063e007c44e888f0eb6013c561804d0c4607fa04cc0071156230c45a888d021619a4008804d0c460c742a1848511ee098433a85ed03fa183c1e24017800e04b425788af11560b9464480170716296c0c88c2303c602644a187cb10860cbc4fc41299b3222aa04cc8ab14b622840c18148802f0b9445584af000e322409686f30132210c0ac82f302c224fc20a8bb303c60cbc09480170f9616741f2802482fb1c9426a81dd0c7a09fa04cc00700ca04b40be808f063e026419c88ed03ee234a0bec00700ca04b4460817d063e0be446088a3009a188c0ff837b03070044458417d915617b42cd80070de604b446188b5117219a4008804d0c46132c242867505c2174c1d781fd053a097203ec31f00f905e654387750ed61ecc109830880fb03ac03e416f8eba0704092823c829b064c28284af11c904a63b9893b0f3e04a45a84143814a03f2080c309018a084c237814281ef1bcc172843101ce0f7203cc16f00f2259205fc33d12bd01e628f84ef02a1010e0d8834d06de01740eb868902a900f60c5819d0aee07ca013c37f035a06f42418072800f009c03c8cbd000d009e05f88ab00f2009c00380f7007a079c07c815f115d00f60af88af007a0d2c25e887509ea03e40c081ad037a077403989bf03a2010a01ec15f007a22ba07bc00700f202fc455802701ee040409dc1e701f10406013813b1156001c03c80bf004e03dc01ec35b007903e632485ff171500f604d84bd0c9217fc44583e1050a32245c581e30532281407c819d086a24ac01e810081f32a7415c40f781ea03dc118832301f206b40de837700e6120c45740f993e20d2c5b840f7897a22bc18a80f7030206b40de836f00e60cec1b8853d0afa109407c813b863221d207cc1bd035a01cc19d82d9062a1b3c335847f06de0dc407a888b0646100c18382c106ba0efc4518217114d03de16c831506fe0cc41a581b110ea222c1f0807500ba32240be8705114603e4301842501ed04e616d82d705ba2a3205fc079004e001c455813b029a079c05f81391085057e18a82d905b504e60f3860502be2dac09c414d829a210a0afc64917150536455813b004e0c6c601413b9c4a04ea0a5c33b0d9504ee01380070296053409d83151086229443a80eb122214dc03e81b10842113402e8764829b210c013831f10e9052e4558079004e001c421835b01d6006414b89f0827704e416d82d1107d04e616d80eb0ab9046e1a5831909ea06b40de822900e503de25e82e5191224fc14c80f701fe206c396846f052a08b207bc1e3019a0314012876b102e1f940cb83b701ee0f4a081c4bd0206067454e81c880f3138c03c410381fa031454e8943020610d42e08bc081a70d842ef40af83ce066203cce25004e001c455807911c212bc0698315121202bc42a81bf110e039444e834b063209c427a40af9156001c013807901a62384257831503062424086888703ce2ed405781c31426268c206811a815f009c4558079021a02bc443410d81d6007c18f8911113a0cc40d885f5008e07f421c826b0fde12fa069c8e106b6034c086811d8c0a079c5c482f705ea0e4c45d410d90aa238444382d105b60c6444e80e5115e0434199856f0c823662086c89d05ca215417a81eb021a1ff40d681bd08ca01ca086c33113de06c2069c149110e01ac057ca9b1139028619482d9064901e60508079114a22ac01382fd0376210a050c079004e0bf4455841301422a6c44840a1800e12bc455802705fa057a03dc4e70b6d01e601382fd000e22ac12b80a1013222bc0c1807910f620fc0728873069604cc0cd849709aa0bf439283351ae501e615088a509f201e42798521083e01ec4208403166e03a4315841517661b0203dc4f900f2107c2908099115e039404c88af05fa100c1728c8903360d8403d834f0786211c2e6842680f3222c04c88af01ca0bf4392865f0ce2190404c88af06b6100c1428d99108e04344258455015e14f40a681a5030201e421a8d2d0396022a057c28507860ecc33a8331140a034c39640a1800e095c150802705fa22ac2cd85ed014221ec41f817903ba07ac0f18bb3015e22bc31380e5184a21cc2f785b5069610740998879070a09cc33a853d14d6)) (q (ReplayFast.packedGroup 6 0xb946448709097a1bcc58383870c9e083426180c5101603f411c872c80ab078c02a4079800e003445580290c0a12f40f3812b11162c9407380f70bca13dc283871900f501de3b8873880ab00a425e800700aa015e06280fd0e5a03fc0ce80be80ab004445584e712ce16d2027c029000e019425e86f3115617fc32482e500aa0a1464480f903c6040a006c0571086013c014800700d603ac18d801f006a14dc20b82d906f20d1c581834900ba05540a7851f026a002400681fa809f015c421804f006a001c37d802901d614dc602888b00ca01dc172888711da0c7c48884c5066224c203bc0070e1222ac01480eb0a6e1bec2cd806505ca1ba403b8079080a1314453407980fa21d203bc8ab0052001c03280eb002213cc58383870c9e21d44888331060a20d40528366809f00441f4804f006a210c014800700d603ac18d801f0a6e105c16c8379068e2c0c1a4805d02aa053c28f8a35026a089c50c866c809f013c02bc6ed0069013e027884280ab001c38480291156192421785e9050a17840ad84fd0d5d013e602888b009e14dc07580110052001c03280550a7223b418f8149098a105c4318ada80ab001c0148065009e229c0758537084200a400384c500f21014279851f080603244578875049a0c7c10f8ada809f0044014800710f602640a486a5082d00d645280118052118c027803500220254003802908c6013c01a8011025a03ba01ac0af05f2015400386f3115600a425785ff08c604b45d980350a0a064c53a89871802286c48b86e7072622b467487330b7a0a54146829117621ac410585b30b3d00d601484af115617fc0038055009e118c0968057082a14945c5807703c607ac2d680891156001c3798029095e10545d98055031600d2044c8ab0052001c37984af0bfe02246cc88a310ea2ecc0578463025a1af46748543140a1ac44538c69116d02be04488ab00aa00a4072888a811302540784055915601540444095915602bc0144089800e118c09688a110860224078801f10e9022604a888b115607ac01484af000e1bcc2ff8bb3082a013c231812d128202240ac8c230b5a0f92078c8ab03ce025601484af000e22ac2ff8bb3176a013c231812d14b20e443fc87cf05ed013e04a8843009e00a428188ab095e001c583864f0c8e12c204ac00708c604b404a88a0809f001c3848463005222ac69f804e812b00a400385830052001c38488ab1a7e118c096807f81d6315a014c029114a001c014812d114201fc0788e250382025203fc8ab00fe04ec078c007005204b4712807f01df04744554057896e22ac02b86e708d60e4c2d988bb05ed01fe0038029025a01fc45040958fc622ba03fc87500fe38940e0815c80ff38940e088ab00fe22bc08482d90eba221c2fe8843012a042455080ef11da024426384450c4616642a98b0c812b38943ae82d90bfa210c25b81c10d460dfc00388ab09e602546cc8091088a06a40d08595055635ec2ab8358812b0424320840f0342234c301838b133e11ac0f181eb08ae1164426407f90ea025471281c100fe0c7c1b588b080ff210c25b88ab0bfe001c71286f3005204b4458888b0e9a151c4a083270c8219c432f832f066201dc20187cd00fe0e4426e87728193032400340ef896e295206fcd7f05920de206ec67513b103263848b7d115502ae0e3801f0636221c3a68bae811322ac0f18007004a1dac49d8bc10cf201fc5d886af01122ffa01ac6bf184e01fc49d4029915600a42b388a11c4a00d409280f3085222bc05584e281670aec2524035805222ac27180ab12de00d40b788ae806b138c0558843005200d445140ab805204ec45540359156079c01a82f48123195c4684035915618140f386e512260c44185838f051620c44ba402990ea00a401a8091115602ac3248713000e02cc4a78a068157001c05580b380fa07642714091805222ac0598649000e024405acda3114102ce00380ab0123138c0598029115619241ad8035099a001c5038b07065a13cc0268090816700a4271800706b600d423183e11086222c02680b30c3619d44418a0b059502ce45580070c9217fc142833f05ca22ac32485ff000e1bcc503832d160e0c14569807f1a3e031406484df0a9a144c40b80250b7502ae1ef823a806b00a401a88ab01e6138c324853b000d00d601a80b9108500d601a84e2812b26c44584035805222ac00387090e26288401a894e809b22ac00386f30bfe1924384859b0cfa351c2d08bbc806b001c38480290de622ac510832d038219242ff8b0709e6210c4518131009a00d426088a7012a222c14280cd0355025618c84f5191e03c41a3834916062d6c02e80b502a900d601480070e121bcc4558a210c9217fc58384f3114601344218131065a0704352809107c2222c6448285012a0854083805f08e2164405a853d03562e2c00783c50192078c10d867502f2179c01a843318d9025609886f302aa054c05a80ef0356037c066848f114d02460e0831909ea323c581805d0fde06d40aa8591016a025456f404d800e1c2445585eb0c0e229a014c875115e001c45582d502fa1bcc0c884cf02521114311804d01ba0fd41d7838507360e8c0cb8687001e02cc0148863012206cc03980ab00aa01720cbc59b0bda268c0ee8a3d04b904a60c88129115626a4079c0f307dd06460be81838176) (ReplayFast.packedGroup 6 0x5406cc00d00df00ec4504015809a22c400a806f016b00fc03e808d915e09d443a407d865203b418a8055053501be4458015007e01bc257807d008a23b4626810d07b2215203ec35501f901be257806f011e190458988b080df03fc4418355116201160bf835102b900fe00688a4800f12bc17286f302c2039c49f8b6303be001c19e8af4804704bc0a94015809a005400bc00d114a05ac022401580fa042c037803f00fa005c0118473001a03940a788af002a23842578bb30119005600688a5095e2ecc00a4023801a03fc09a82d1063e04a406c825b00460ffc2b8401789960ee400b403f80fa042c006803f011e22c415088a50a062cdc421888b10ea2d8c07b403f801a01f40798883007e05e407883ff07ce002c12f813b016a14cc20b8a8d05ae018c0d687fd02ea054201fc13505a204a413f803f0c7a100a047c00d026a0b440be812880fb023c03e806e81b304b406c407d80fa137420083fd01b60364046c47301ca053c45788b1002b003438485e1011a191400688a5111621d445184af02b6058c00a40e5801a22c42c180eb0fc6229206cc00d01fe0b4418f80d881b7132c0798883077203bc42c82a901c60fb44de80e500e503660948021075101f6006807d06b622c405ec05b114901f603e808f8c820034458808d8e120454452407d801a0a84200808d02b2023c0b880bd1b8e06b454683f909e2051414389010506081c03e85de817b160c61680bd1139023e200800d01fe04d41688129050e09fc0118a370bc60f6c047408d801a10040bb832302f2136c0c2841701b62a341bd808d06b20a9c03e80d881b7158406d848e830b0f8400680ed05b2025c0ee82f4812f025c0bec023050d05e6079888301de0aa40798883077203bc1f68827040e0b6413f41778802003409a82d102520a1c13f8023146e03ba0b8c3f110e505be128887481fb087c07e40d38a3a03cc069416d882e160c035415985a62102027c04f115d053e4578e071341036615585de800f001c297400381b2000a0a1c8030005030e0618002827706dc001413583ea000a096c479000504ae00383ce8253216c001411d846e000a087c1710005042e5bf8002820f001c1fd410583e2000a081c007128904064d2800281ff185400140fd91e2000a07cc8f5000503ce309800281e319ec00140ef96d2000a076c611000503960c280028193001c13340c5832a000a05fc493000502e60fc8002816b299400140af8b86000a052c0070ca1026600385a4812f043c00140959376000a047c98b0005022632e800280fb16fc001407b8c3a000a03cc007072d01de003839880cb19bc001405f874e000a02bc5c5000501563328002809f187c001404d8dd6000a01fc39d000500d61d08002805318840014025928e000a008c3630a8900363778002800f169c00140058b0622c2001ce25002222943768003000e00340028da300490016001800d000a004445288ab004a02e442180350bda00a201ac00700da00fc57340299156159c036864f0c8e192400383010662128c573807510ae0192012c0031141001600888a50dda001c001800d016a000c00688ab000a17b4003803f15ce01b44504005800e000c00688a11b46000c00288a1001a222c455864f0c8e192400386f30052181419b8985106a318c5bb8a690446081414982ed17fa0782002c005000600344508da3000d0016001800d000e00144218025007e253c5734025801a22ac32488af0c82180c2d7802510ee04144394025801a001c014841111d219d4340808f020a223c0bb8892801b001c1ef88c2800b000c05c80251119000e01a86ed1162001c384800d005212f437988ab009e0be41ad80030c0a079c09580f9000a1c6c1c388ad0bca01f432783f712f630cc14581e8800b22ac302803f1825000e027805710ea22ac0038029001a1c241ad82f900ee1c6c3278641070e166c37985ed009a22bc16c84bd06320154681842314d2202c45387b70fce080c29e800300fa20c404f80050dd20bd412480a503ba0ebc07f8287092a00ac02f80ed02d9000e2cd8003071e092a03bc8ab000e00a42cd86f30bda1c2425e84f70a0e00fc38e8a1305ce078c177832100ee0f145698d950d060d0201fc0290a0e13dc00888ab0c8e00fc38c824714d1015e006804f00ae21d203bc029097a001c00885430ae6050c04b40658052141c27b80070e121bcc45586490c8e00fc67c88790052001c29e854312ca21f202bc007005212f418c83b507e6105a02ac029000e150441a857b0662060427a404f916201e4006835b1116009600380290e1212f437988ab002201940b082e5191200942cd804d02161ba402784f70a0e00fc50981e3012e031418480fd08de083c2b9897b0d060f12027c2e5000e1c2445586f30052166c3748011097a042c6448161160e0e1c03e864f018a0c2422f846f041e25ea012c029004a013c27b88ab0c06001c01482e5191205840328709097a1bcc008893f03c616a43748057012d013e4558007160e16bc49f4025809e22ac003802905ca32240b080650de60044174805500f601f427b85070e322e2c27381e3004a01da03ec8ab000e00a43848b07070e193c106407b8052001c00280c502020cf4396405585ca001c45582e9005232240b0807b09ee141c38c8055171501ee45580070052))) (q (q (ReplayFast.packedGroup 6 0x32f4469402580aa004c18c804f026a0314012810f089d01be002806b002620e4037800d11bd01be1a5806e80f3003443d406f862a015416c837f03020d4419d86cf05460dc2035c031001a02da033c0391512210a01cccbd110d00c600288af02be0c8c027800780620142002c04d1162000c00386a5082e00140b68583029221d4068888a800f00fc00288b106b6160c03f4005800600fc003806b0d4a105c25786fb0cfa17cc2e482f9000a017c21789e300ce1ad442a888705760acc01c843f028231845198775058a0e3413d8831012d001618c800480d700fc231805100be22c4033c4630126210c43a81811499001e001803f095e0d6c003867d0be6017c21786b500ce222c06880030df6056c17182be80cf12bc0428081138229ac42a4007807e118c0288067000e2272033c35b0065001e42a8007110d01460098051115d017e00988a280af000c27d86e304dd014616f8050800b00141da4051826a22bc027808e806f013c18f88af05be000c02a813504fe213c12d403180060b7c0098055017e04d4143805f04fe0174427805104b9004e0268013116100a61428a04802700340098b871149004e4588003002600a401b85fb09a607041ad800d00620c6c4528019055e2a340c680e109d900c64458013006200a401b84d306b6012c01f805b01c5012e00180d1115d00de0968874805300a4458403586c60d2c08c842a8053004c0148023801a07041ad80228053004c014803710e900c603d81448053070400680d3001a21ec00181c1006222bc2f986f506b6012c384867d1a8e1cc40b480290c820b0a014c1350052015c01a88a48063039405740138006004c01f84af01ea0d6c096806700de221c44e81cd0bf608245aa8ba3024e0594018806b1212034433b834314f61f443ec808b173611ea035c67500aa0b6403d86cd0d96109464a831480cf004c075831b00d6019c20b834b01bd019e18d80eb05b20de40338b0280df00fc09680eb06b621d400c827513e10116167814b00e5004e009803f116212bc01b83c10a062cdc421887501d228744ea83ab03ca077c6518078806f00a416881350632096c355821d16060d4427a4013807e0d6c00988b1006712bc4458843002f004443a40139162000c1688231095e1bd41e0835b0a060574022888b108606041448ab31282004c2bd8265143a2ecc1d5846114fa048c5b28990802b05945b6401180061bd42fd80e7086208240168b5517460c240938165153a1dac4a18033033a1f44121819f0d060d0a001c04d01120054008800d002e22940378037115e2284458800300da093c43a409b8a2a0f245764089802e03f2001c0ad0005005e00880150386005c0088015000a22c4384832d003e003409b89690111005e458801101d6005401f835b00320b5c4344011801a22944588b870022005c04d80a7001a229412088b1006e22bc05d811310fd026e0068011114a22c400b801501e60284053803701ae22bc04d8875016a01b412740b5801a21d42e58dc68137003407980a10136229464780f901ee0ebc2848a2715da030409a831706a61392053c0d90023004445840a186aa194a008c01101332e1c01f401d865a26cc05b4011802a005c1a58011003a0d8c0cd832b06c6005404c8132803b007405a4011802a005c1a5835b007e028400883630336016c0e083630132165421e8402814304f4050808c802f01f400680a71142005c0e088b1001a00fc069c15d0127029c0944023817a371a00ecc8f01fe03e400e8319077627740808092802f005c069803f004622c2049c1110125008e281800d014e008c02d88a310ea210c01c830d1b8d034e00682a1002a005c09e83c1014e229445885030e12045402d887510860dcc6e387ff030209d45b183ab17ed02de65e88e0802b013400a88b101672ca40068b871121025e083870f0b11023e02a809680fb01f4458408990f6094446f407d8fe200fa01bc0ed016e0432011cb070c82023a00ac01501b6008c01b808900fa227420c88c280fb0034069807c811322c400680b700fb22bc452887500fa369c127407d801a22944b688a0806f008c06d801503820d8c03e8139064600dc195809901c6165426980b2806f0d84044803681c707041b180990b25034e076810c816f0ca4156805501f502ce08b82cc813307041b18369036a2a340d8842a806f18fc0694023801a03c444580db002a026c011803f11620b940e0835b001a1c2402d87e30032053c15782d7151a055c45788a310ea371c0b180f50036229c22a86e900b200dc045813b0131022e10081df047d01661c68994803713242ad80e30036062201bc7850f4e1dd40d3803708660aec059808b0c9a0162057c75d016d008e00680f101b6005409788b101e6051426981c106b600344528019151a11dc1ad81c1001a229400c8a8d00b622bc1578875114e093c30580af02a2019404482790046100a057c0af04ee02c40aa4151893a11543848057070a21ac58f853d0e322dd42c841458eba111416c80550da504ee32286790d6104be00a80db116207041ad800d007e04a602d8dc710e9036e06d8232821b0ca4156837481fb003407840a39c12028a07bc0a91311012e1b182d1064e012c0d840f1914203be03680a281b700540e080da81cb1d7422280c481b700fc0ae88b0802b) (ReplayFast.packedGroup 6 0x102c1b840078022000400280170aca000c00380130002001400d832d19d637341de8b87114a0e7c017825100060cb441f802110f9006e00b8001000a00d200bc003000e004c0008005002e0ef400d832d02fe373467588a5073e007c0118b291081008e001832d1652224c010c2f315ae1b9c0e7401f9652223a00dc00300020704009800506c60ef409c83230ffa05741f083311086222c4528a91073e229a003c001000a001c00d801306960d8c4518003065a26bc17b82f308861b844968ad70e3a229c28882b512ed006e0028007000200d2003c001000a001c118832306c602cc09c401780060ef441d839f0049002e16f8363002606c422581430da205ec28c4007915e0004002887500aa0d8c02780c5089606c42448044800b004400380050002000c00580d11a8e0cc400ac251002e222a005c09900061c2437a88af00061d7416c800b08560f8457f888a800f001c008c04d1161001e002800704a20042003c0030026001c239883b000a17ec38486f500220cb4503871f125a103c05280c902060ad431789850e62211c28b88cb0a9611f40c7877480230014000802280171d7416c80150855001e0028001000e008c196800a800f0044002800100be22bc00180130e121bd41de875d05b20054215832d0fe224b44538a07000e2b9c08185cf1685001e196870906160604003401580aa1d74198834916061ccc22580dc8023017c00280010022012c44d401180061d7416c8011066210ac1bf832d125a06045738a070616040c11540118006003e5aa888a800f00341a240058002001c00781c7009a001445880030be619f437a80130e1200ac43c84a707621b0c2f885d705fe21cc18d85c6800b22bc43a800305b201543ae804f018a001400f831f026a0084061844b04b6018c0f7400f8006004c003847310761bd41ad804d001e19f42f98011110e21e441f8985076233bc2f882b10442175c06680cb0b460a541088a050f62193440540118006004c00384731076003c37a804d0be619f4008884311a60ec42f886d50bae0304066833103fa374444e40118006001c0078013000219f4008832d12820054001801308e620ec18c85c711450056001888f0c6e0ac2008c003002611cc41d8709177a152c2a4867d0dea17cc4c2833106b6070427a80111082223c1d885f10562175c06385a3052a27442de80871a71004600181c10cfa057438485f300260d6c01486450c9a1e2c53487e111460ec4219812a801f000c0008013000e11cc41d88af001e0054196801110f22b9c50382b509fe1444052401180021e8c0068b290c61001e00080070022006c453400b80061c2433e86f5130a2ef44968ceb1b9a002a00dc003009a13240e3801b0156221c44e891106620a7a00dc6a5001a071c009835b005621ec00c82d700362a32015c00309d22442008c011009a01f2012c13104822122008c001009a001c0e08011110e0034049887a8023000c0e0804d0cfa004c1ad800d002221544708131138a0f143618bcd066205a42a684f5102a22743e4832f1281004616881c106b604fa005c1690449001e005800710e9002e009800b0262211c259800d1091002e001800f115e000400980111192002c43e4015800622bc084801311a6221c005c5f900150046001800f000222bc0848013077a00442fc800b110e1c24196855f15ce281c496887b020613040a6400b80060b6402a875d009e02fc06281350d96030c1c2842508960f54015809504ba0c6442782a9045e0a04005806280231d74084801311a621e40628b2908961954447400f915e00040028874800f007c01b40058eba0314225804f02920c9c581800680030134008800f000a0054000802502de22c2017c25110f100961a5801781d60c6c06f4001802620e400780150022017c001842f00260be435283bd10ea210c458843f15fa2a1404683b10002229c1858a3316c6062c0608787092a1f7429e8d1300ed0006000830b14662d8c0c58d8e802b0094008800502350046026800f000a004400b805f000610bc1ad8875150a222c00a8002802f017c013800309721bd421785f311620cb42858d8719d6343455f8c010afe1b740c3897b18d2336a008c00f000a004c1ad8839005e004421780170006210441f8a85002b08245d18b550976005200bc0030be600bc00b889d039a221c33f82091746039c2188408802f0d6c00b8033001a224200bc35b002d0046009835b11a6211c447801110f100be012805f1086000c21782d1026a08c42f986a500260d6c01781b100ea06f402e82870c82019435b828f0062113415f809d0316059c4b0402f9116000c21782d1026a08c42f986a506b600bc45380390c821abc0188675009100e6001828704fe017403082a507ae0d741ab8a7f080500c6001842f0be6334401e8578804f000c1688135063e03ac48881b1008e017412c884f04f9003e026800e803b000c18a82b6801f001400e800f004b32f4458400f915e03ac18a805505b2057c1bf834f0362017414380b9020a003c058800d008500760098839000a0094231801d00a2009c01c817f00fe2a2442a402788c60144013808d1211009e1a5831505b2009a00ec02508c6004c018801d11a621545278051007100960378025197a2422012c01300de0014035807f016e0c54012806680ff)) (q (ReplayFast.packedGroup 5 0x21d2002c24f007d000e00188b1007e00040368009093a21fa001c005000201b400189410749000e11888b1000a0034001803f000201b400485f30dea01a401d80a90992074c6758007075e122a004c04d001a000c01f800b001e0be4000803b002a027c00488af0dea005c1568021003a0ef400c806d0022221c04888ed096611541d88389086e007c5764011800600fc03688af00420ef400c8009055a007404f8875114612cc21b8a110f5214344a184070036153a007c00d0006000401d8015001222bc00b82ad00420ef400e8023001e004444e400f8006003401f8015000200ec00b88af00420ef40118009055a007403688610dea2e5c43a8013111e224c259800f00b210dc15e8a10804700142648052803b003405f82eb01890056026800d000600fc0118001007622bc37a801501de01b401083bd00320074443809111da12cc22a8b3107620e2426f809b1196205a00ec8af002a007443a402382e6000200fc059003d00760368dd50039008600282ad00aa091408e401f82ce035200ec03f000601b44d78b97114612cc21b8a110eee250c28687f9080e006e38e82b5114d006600284c9028d005e00680a2802b00140278040802722bc15680550932004c222807b0d91004e00188af055a28ac00f400f8006224c1d880c8801703d4002400780062e5c53487b305ee18d44a086370491000600088a0800b060c000c001000a001c0058363023d002e0018001000e001400983bd0016005400c800f002d0066005804d1139005e1b18013009a004600188d3039a221c47686750412004200ac001000a001c1b1831f00e20c7c0e3836305a20e02007c0a91331002e0008007000a002c0018017038e0d6c00a8331069e2a3400c800f00f1005600b801b002a21ca00dcb29000617cc0e3836306b610ac00682af151a0da41b886750d6a109405e8594802f000c18f8231038e0d8c00983bd004e0574168832d070206c44a0801705e1002e0018013038e0d8c1de801b00160d3c0d88a8d003a226c0f6844b004213aa00ecb290035002e001801b065a004c0e38363077a002c00f888f11360b6400e8675004214f40548893094e015a010c89b0676008444986631122133c1f1859280431324224830e803b01541b886cf019e0da400e401f80060824016867506e2033c05483690216007c468801111d5007e4ec801d88961104039851b0805002e00580f512820b1a00dc00b038e0d8c1ad81391116006c0d8834d035e016c09288df003a21ea00dc363091a22ba005c1c706c6013c18f88af00162b9200bc39f0105004600185f90dea0ec4253826303b60c0c09083310dc6) (ReplayFast.packedGroup 0 0x9a0004004806d0006001445840038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h3 h10 h22 h26 h28 h29 h33 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u86 := (R (R (R Z4001 u22 22) u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,Z919,(R u101 Z1901 101),Z2660⟩,⟨⟨(R u7 Z340 7),Z3993,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u86 Z1125 86),(R Z2193 u171 171),Z2815⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4157,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R (R Z1362 u28 28) u155 155),Z2340,(R u57 Z3013 57)⟩,⟨Z758,Z1657,Z2463,Z3355⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,Z952,(R u101 Z1941 101),Z2689⟩,⟨⟨(R u1 Z398 1),(R (R Z4050 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),Z2228,(R Z2856 u103 103)⟩,⟨Z596,(R (R Z1443 u90 90) u124 124),Z2365,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z778,Z1752,(R u57 Z2499 57),Z3449⟩⟩,⟨⟨⟨Z179,Z3943,Z179,Z179⟩,(R (R Z994 u28 28) u148 148),Z2051,Z2753⟩,⟨⟨Z493,Z4075,Z493,Z493⟩,(R Z1205 u22 22),Z2250,Z2896⟩,⟨(R (R Z675 u10 10) u142 142),(R Z1574 u29 29),Z2385,(R (R Z3258 u123 123) u125 125)⟩,⟨Z800,Z1818,(R u122 Z2584 122),Z3548⟩⟩,⟨⟨⟨(R u86 Z293 86),Z3968,(R u86 Z293 86),(R u86 Z293 86)⟩,Z1021,(R Z2086 u33 33),Z2790⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,Z1227,(R u37 Z2281 37),(R u57 Z2925 57)⟩,⟨(R u7 Z716 7),Z1614,Z2421,(R Z3311 u124 124)⟩,⟨Z868,Z1854,(R Z2643 u113 113),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,(R u37 Z1908 37),(R u60 Z2664 60)⟩,⟨⟨(R u7 Z344 7),Z3998,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1129,Z2214,(R Z2829 u39 39)⟩,⟨⟨Z577,Z4163,Z577,Z577⟩,(R (R Z1366 u28 28) u155 155),Z2344,(R u57 Z3106 57)⟩,⟨Z764,Z1724,Z2471,Z3384⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,Z961,Z2023,(R Z2698 u124 124)⟩,⟨⟨(R u65 Z415 65),(R (R Z4058 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),Z2232,Z2863⟩,⟨(R (R Z623 u5 5) u29 29),(R u26 Z1513 26),Z2369,Z3225⟩,⟨Z782,(R Z1760 u97 97),Z2545,Z3472⟩⟩,⟨⟨⟨Z185,Z3951,Z185,Z185⟩,Z999,Z2056,Z2764⟩,⟨⟨Z499,Z4106,Z499,Z499⟩,(R u86 Z1212 86),Z2256,Z2906⟩,⟨Z687,Z1585,Z2394,(R Z3262 u123 123)⟩,⟨Z804,Z1828,Z2600,Z3599⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3974,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u86 Z2794 86)⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R u57 (R u26 Z1245 26) 57),(R Z2299 u173 173),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z725 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2432 u103 103),Z3318⟩,⟨Z880,Z1863,Z2647,Z3647⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,(R Z938 u3 3),(R u101 Z1932 101),Z2674⟩,⟨⟨(R u71 Z365 71),Z4041,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1143 7),(R (R Z2220 u105 105) u123 123),Z2837⟩,⟨Z581,(R (R Z1390 u89 89) u123 123),Z2349,(R u57 Z3117 57)⟩,⟨Z770,Z1729,Z2483,Z3390⟩⟩,⟨⟨⟨Z157,Z3823,Z157,Z157⟩,Z970,Z2029,(R u37 Z2710 37)⟩,⟨⟨Z467,(R (R Z4063 u29 29) u93 93),Z467,Z467⟩,Z1187,Z2236,(R (R Z2881 u64 64) u184 184)⟩,⟨Z632,Z1553,Z2375,(R (R Z3232 u64 64) u191 191)⟩,⟨Z790,Z1773,Z2557,Z3500⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3955,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1008,(R Z2060 u103 103),(R Z2776 u22 22)⟩,⟨⟨Z509,Z4110,Z509,Z509⟩,(R u86 Z1219 86),Z2264,Z2910⟩,⟨(R Z701 u94 94),Z1597,(R Z2408 u39 39),Z3294⟩,⟨(R u1 Z827 1),(R Z1842 u164 164),(R Z2615 u179 179),Z3608⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3979,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1075 u69 69) u93 93),(R Z2165 u105 105),(R u86 Z2799 86)⟩,⟨⟨(R Z541 u67 67),Z4147,(R Z541 u67 67),(R Z541 u67 67)⟩,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨(R u71 Z740 71),Z1639,Z2437,Z3323⟩,⟨(R u86 Z897 86),Z1868,Z2651,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3754,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z945,(R u101 Z1936 101),Z2680⟩,⟨⟨(R u71 Z369 71),Z4045,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),Z2224,Z2845⟩,⟨Z591,Z1425,Z2356,Z3178⟩,⟨Z774,(R Z1737 u33 33),Z2487,Z3430⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,Z982,(R Z2034 u39 39),(R u101 Z2729 101)⟩,⟨⟨Z479,Z4071,Z479,Z479⟩,Z1200,(R u60 Z2240 60),Z2887⟩,⟨Z656,Z1562,Z2380,(R (R Z3236 u64 64) u191 191)⟩,⟨Z796,Z1799,(R (R Z2565 u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3960,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,Z1017,(R u57 Z2074 57),Z2781⟩,⟨⟨(R Z519 u3 3),Z4133,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u86 Z1223 86),(R Z2273 u124 124),(R u57 Z2921 57)⟩,⟨(R u7 Z707 7),(R Z1605 u93 93),Z2414,Z3304⟩,⟨(R u65 Z849 65),Z1847,(R Z2620 u179 179),Z3612⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3987,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u86 Z1118 86),Z2183,Z2808⟩,⟨⟨Z553,Z4152,Z553,Z553⟩,Z1341,Z2333,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z748 71),(R Z1653 u94 94),(R (R Z2456 u64 64) u176 176),Z3328⟩,⟨(R u86 Z909 86),(R u37 Z1885 37),(R u60 Z2655 60),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3701,(R u1 Z6 1),(R u1 Z6 1)⟩,Z921,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z341 7),Z3994,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u86 Z1126 86) u94 94),(R Z2194 u171 171),Z2817⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4158,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,(R (R Z1363 u28 28) u155 155),Z2341,(R u57 Z3014 57)⟩,⟨Z759,(R Z1658 u94 94),Z2464,Z3359⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,Z1957,Z2692⟩,⟨⟨(R u1 Z401 1),(R (R Z4053 u29 29) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1169 71),(R u60 Z2229 60),(R Z2858 u103 103)⟩,⟨Z597,(R (R Z1444 u90 90) u124 124),Z2366,(R u122 Z3201 122)⟩,⟨Z779,Z1753,(R u57 Z2503 57),Z3469⟩⟩,⟨⟨⟨Z181,(R (R Z3944 u29 29) u93 93),Z181,Z181⟩,(R (R Z995 u28 28) u148 148),Z2053,Z2754⟩,⟨⟨Z494,Z4077,Z494,Z494⟩,(R Z1206 u22 22),Z2251,Z2899⟩,⟨(R (R Z678 u10 10) u142 142),(R Z1577 u29 29),Z2388,(R (R Z3259 u123 123) u125 125)⟩,⟨Z801,Z1819,Z2586,Z3550⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3971,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1022,Z2117,Z2791⟩,⟨⟨Z526,Z4139,Z526,Z526⟩,Z1228,(R u37 Z2285 37),(R u57 Z2926 57)⟩,⟨(R u7 Z720 7),Z1620,Z2424,(R Z3313 u124 124)⟩,⟨(R u26 Z873 26),Z1857,(R (R Z2644 u113 113) u123 123),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,Z928,(R u37 Z1910 37),(R u60 Z2665 60)⟩,⟨⟨(R Z360 u136 136),(R (R Z4034 u29 29) u93 93),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1135 7),(R (R Z2217 u105 105) u123 123),(R Z2830 u39 39)⟩,⟨⟨Z578,Z4164,Z578,Z578⟩,Z1384,Z2345,(R u57 Z3110 57)⟩,⟨Z765,Z1726,Z2473,Z3385⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,(R Z964 u67 67),Z2025,Z2700⟩,⟨⟨(R u65 Z418 65),(R (R Z4059 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),(R u60 Z2233 60),Z2869⟩,⟨(R (R Z625 u5 5) u29 29),Z1516,Z2370,Z3226⟩,⟨Z785,(R Z1761 u97 97),Z2548,Z3475⟩⟩,⟨⟨⟨Z186,Z3952,Z186,Z186⟩,Z1000,Z2057,Z2765⟩,⟨⟨Z500,Z4107,Z500,Z500⟩,Z1213,Z2258,Z2907⟩,⟨Z693,Z1586,Z2401,(R (R Z3263 u123 123) u125 125)⟩,⟨Z811,Z1830,Z2606,Z3601⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3975,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u86 Z1050 86),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u86 Z2795 86)⟩,⟨⟨Z535,Z4143,Z535,Z535⟩,(R u57 Z1250 57),(R u101 Z2304 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R Z728 u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2433 u103 103),Z3319⟩,⟨(R u26 Z884 26),Z1865,Z2648,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3750,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z940 u3 3),(R u101 Z1933 101),Z2676⟩,⟨⟨(R u71 Z366 71),Z4042,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1145 7),(R Z2221 u123 123),Z2839⟩,⟨Z586,(R (R Z1391 u89 89) u123 123),Z2351,Z3158⟩,⟨Z771,Z1732,Z2484,Z3424⟩⟩,⟨⟨⟨Z158,Z3824,Z158,Z158⟩,Z971,Z2030,(R u37 Z2712 37)⟩,⟨⟨Z470,(R (R Z4064 u29 29) u93 93),Z470,Z470⟩,Z1189,(R u60 Z2237 60),(R (R Z2883 u64 64) u184 184)⟩,⟨Z638,Z1558,Z2376,(R (R Z3233 u64 64) u191 191)⟩,⟨Z791,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2560,Z3501⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3956,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1010,(R Z2061 u103 103),(R Z2777 u22 22)⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,(R u86 Z1220 86),Z2267,Z2911⟩,⟨(R Z702 u94 94),Z1598,Z2409,Z3298⟩,⟨(R Z833 u145 145),(R Z1843 u164 164),(R Z2616 u179 179),Z3609⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3982,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u86 Z1109 86),Z2170,Z2800⟩,⟨⟨(R Z545 u67 67),Z4148,(R Z545 u67 67),(R Z545 u67 67)⟩,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2329,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z742 71),Z1641,Z2439,Z3324⟩,⟨(R u86 Z902 86),Z1869,(R u60 Z2652 60),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,Z947,(R u101 Z1938 101),Z2683⟩,⟨⟨(R u71 Z370 71),Z4046,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),Z2225,Z2847⟩,⟨Z593,Z1426,Z2358,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z775,Z1749,(R u57 Z2490 57),Z3443⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3868,(R Z162 u3 3),(R Z162 u3 3)⟩,Z983,(R Z2035 u39 39),(R u101 Z2736 101)⟩,⟨⟨Z481,Z4072,Z481,Z481⟩,Z1201,Z2241,Z2888⟩,⟨Z668,Z1563,Z2381,Z3246⟩,⟨Z797,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2567 u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨(R u86 Z285 86),Z3963,(R u86 Z285 86),(R u86 Z285 86)⟩,Z1018,(R u57 Z2076 57),(R u86 Z2783 86)⟩,⟨⟨Z520,Z4134,Z520,Z520⟩,(R u86 Z1224 86),(R Z2275 u124 124),(R u57 Z2922 57)⟩,⟨(R u7 Z710 7),Z1606,Z2415,Z3305⟩,⟨(R (R Z859 u89 89) u113 113),Z1848,Z2639,Z3613⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3990,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u86 Z1121 86),Z2185,Z2810⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z4153,(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,Z1353,Z2335,(R u57 Z3010 57)⟩,⟨(R u71 Z749 71),(R Z1654 u94 94),(R (R Z2458 u64 64) u176 176),Z3351⟩,⟨(R Z914 u90 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2656 60),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R u1 Z15 1),(R u1 Z15 1)⟩,Z922,(R u37 Z1906 37),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z342 7),Z3995,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R u86 Z1127 86) u94 94),(R Z2195 u171 171),Z2821⟩,⟨⟨Z575,Z4160,Z575,Z575⟩,(R (R Z1364 u28 28) u155 155),Z2342,(R u57 Z3015 57)⟩,⟨Z761,Z1712,Z2465,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3811,(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,Z2011,(R Z2694 u124 124)⟩,⟨⟨(R u1 Z402 1),(R (R Z4056 u29 29) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1171 71),Z2230,Z2859⟩,⟨Z598,(R (R Z1446 u90 90) u124 124),Z2367,(R (R Z3208 u94 94) u125 125)⟩,⟨Z780,Z1755,(R Z2511 u33 33),Z3470⟩⟩,⟨⟨⟨Z182,Z3945,Z182,Z182⟩,(R (R Z996 u28 28) u148 148),Z2054,Z2755⟩,⟨⟨Z496,Z4078,Z496,Z496⟩,(R u86 Z1209 86),Z2253,Z2902⟩,⟨Z680,(R Z1579 u29 29),Z2389,(R (R Z3260 u123 123) u125 125)⟩,⟨Z802,Z1822,(R Z2590 u113 113),Z3551⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3972,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1023,Z2122,(R u86 Z2792 86)⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,(R u57 (R u26 Z1239 26) 57),(R u37 Z2290 37),(R u57 Z2927 57)⟩,⟨(R u7 Z722 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2427,(R Z3315 u124 124)⟩,⟨(R u26 Z878 26),Z1861,(R Z2645 u123 123),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u37 Z1911 37),Z2666⟩,⟨⟨(R u71 Z362 71),Z4035,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1137 7),(R Z2218 u105 105),Z2833⟩,⟨⟨Z579,Z4167,Z579,Z579⟩,(R Z1388 u89 89),Z2346,(R u57 Z3111 57)⟩,⟨Z768,Z1727,Z2475,Z3386⟩⟩,⟨⟨⟨Z155,Z3820,Z155,Z155⟩,(R Z966 u67 67),Z2026,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z424 65),(R (R Z4060 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,Z2234,Z2875⟩,⟨Z626,(R u26 Z1519 26),Z2371,Z3227⟩,⟨Z787,(R Z1763 u97 97),Z2551,Z3488⟩⟩,⟨⟨⟨Z187,Z3953,Z187,Z187⟩,Z1001,(R Z2058 u103 103),Z2767⟩,⟨⟨Z503,Z4108,Z503,Z503⟩,Z1215,Z2260,Z2908⟩,⟨Z696,Z1588,(R Z2404 u39 39),Z3292⟩,⟨(R u1 Z814 1),Z1831,Z2607,Z3602⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3976,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u86 Z1053 86),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u86 Z2797 86)⟩,⟨⟨Z538,Z4145,Z538,Z538⟩,(R u57 Z1251 57),(R u101 Z2311 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u71 Z736 71),Z1637,(R Z2434 u103 103),Z3321⟩,⟨(R Z887 u22 22),Z1866,(R u60 Z2649 60),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z943 u3 3),(R u101 Z1934 101),Z2677⟩,⟨⟨(R u71 Z367 71),Z4043,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1146 7),(R (R Z2222 u105 105) u123 123),Z2841⟩,⟨Z587,(R Z1392 u123 123),Z2353,Z3166⟩,⟨Z772,(R Z1734 u33 33),Z2485,Z3425⟩⟩,⟨⟨⟨Z159,Z3825,Z159,Z159⟩,Z973,Z2031,(R u37 Z2714 37)⟩,⟨⟨Z473,Z4067,Z473,Z473⟩,Z1191,Z2238,(R (R Z2884 u64 64) u184 184)⟩,⟨(R (R Z651 u69 69) u93 93),Z1559,Z2377,(R (R Z3234 u64 64) u191 191)⟩,⟨Z794,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2562 u58 58) u178 178),Z3505⟩⟩,⟨⟨⟨Z247,Z3958,Z247,Z247⟩,Z1011,(R u57 Z2067 57),(R Z2778 u22 22)⟩,⟨⟨(R Z514 u3 3),Z4113,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u86 Z1221 86),(R Z2270 u124 124),(R u57 Z2919 57)⟩,⟨(R Z704 u94 94),(R Z1600 u93 93),Z2411,Z3299⟩,⟨(R u65 Z840 65),(R Z1844 u164 164),(R Z2618 u179 179),Z3610⟩⟩,⟨⟨⟨Z334,(R (R Z3983 u29 29) u93 93),Z334,Z334⟩,(R u86 Z1112 86),Z2175,Z2806⟩,⟨⟨Z546,Z4149,Z546,Z546⟩,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2330,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z745 71),Z1650,Z2444,Z3325⟩,⟨(R u86 Z903 86),Z1870,Z2653,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,Z948,(R u101 Z1939 101),Z2685⟩,⟨⟨Z386,Z4048,Z386,Z386⟩,(R u71 Z1163 71),(R u60 Z2226 60),Z2850⟩,⟨Z594,Z1428,Z2359,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z776,Z1750,(R u57 Z2493 57),Z3445⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3939,(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z991 u28 28) u148 148),Z2048,(R u101 Z2742 101)⟩,⟨⟨(R Z490 u90 90),Z4073,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1202,(R u60 Z2242 60),Z2893⟩,⟨(R (R Z673 u10 10) u142 142),Z1571,Z2382,Z3247⟩,⟨Z798,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u122 Z2578 122),Z3545⟩⟩,⟨⟨⟨(R u86 Z287 86),(R (R Z3964 u29 29) u93 93),(R u86 Z287 86),(R u86 Z287 86)⟩,Z1019,(R u57 Z2080 57),(R u86 Z2786 86)⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,Z1225,Z2276,(R u57 Z2923 57)⟩,⟨(R u7 Z713 7),Z1608,Z2418,Z3306⟩,⟨Z864,Z1851,(R (R Z2641 u113 113) u123 123),Z3632⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3991,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R u86 Z1123 86) u94 94),Z2188,Z2811⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4154,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,Z1355,Z2336,(R u57 Z3011 57)⟩,⟨(R u71 Z751 71),(R Z1655 u94 94),(R (R Z2460 u64 64) u176 176),Z3352⟩,⟨Z917,(R u101 Z1891 101),Z2657,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3706,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z924,(R u37 Z1907 37),Z2663⟩,⟨⟨(R u7 Z343 7),Z3997,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u86 Z1128 86) u94 94),Z2201,Z2824⟩,⟨⟨Z576,Z4161,Z576,Z576⟩,(R (R Z1365 u28 28) u155 155),Z2343,(R u60 Z3060 60)⟩,⟨Z762,Z1723,Z2470,Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,Z958,Z2022,(R Z2695 u124 124)⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R (R Z4057 u29 29) u93 93),(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u71 Z1172 71),(R u60 Z2231 60),Z2862⟩,⟨(R (R Z620 u5 5) u29 29),(R u26 Z1512 26),Z2368,Z3211⟩,⟨Z781,Z1758,Z2541,Z3471⟩⟩,⟨⟨⟨Z184,Z3948,Z184,Z184⟩,Z997,Z2055,Z2758⟩,⟨⟨Z497,Z4105,Z497,Z497⟩,(R u86 Z1210 86),Z2254,Z2904⟩,⟨Z685,Z1584,Z2392,(R Z3261 u125 125)⟩,⟨Z803,Z1825,Z2594,Z3598⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3973,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),(R (R Z2138 u58 58) u170 170),Z2793⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2291 37),(R u57 Z2928 57)⟩,⟨(R u7 Z723 7),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2430 u103 103),Z3317⟩,⟨(R u26 Z879 26),Z1862,(R (R Z2646 u113 113) u123 123),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3746,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z935,(R u37 Z1913 37),(R u60 Z2667 60)⟩,⟨⟨(R u71 Z364 71),Z4038,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),(R (R Z2219 u105 105) u123 123),Z2834⟩,⟨Z580,(R (R Z1389 u89 89) u123 123),Z2348,(R u57 Z3116 57)⟩,⟨Z769,Z1728,Z2482,Z3388⟩⟩,⟨⟨⟨Z156,Z3821,Z156,Z156⟩,(R Z969 u67 67),Z2028,(R u37 Z2706 37)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4061 u29 29) u93 93),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1182,(R u60 Z2235 60),(R (R Z2880 u64 64) u184 184)⟩,⟨Z629,(R (R Z1524 u22 22) u29 29),Z2373,Z3231⟩,⟨Z788,Z1765,Z2554,Z3495⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3954,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1002,(R Z2059 u103 103),Z2770⟩,⟨⟨Z505,Z4109,Z505,Z505⟩,Z1217,Z2262,Z2909⟩,⟨(R Z699 u94 94),Z1589,(R Z2406 u39 39),Z3293⟩,⟨(R u1 Z821 1),(R Z1839 u164 164),Z2613,Z3604⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3978,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u86 Z1056 86),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u86 Z2798 86)⟩,⟨⟨(R Z540 u67 67),Z4146,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u26 Z1293 26),(R u101 Z2317 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u71 Z739 71),Z1638,Z2435,Z3322⟩,⟨(R u86 Z891 86),Z1867,Z2650,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3753,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,(R u101 Z1935 101),Z2679⟩,⟨⟨(R u71 Z368 71),Z4044,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z2223,Z2843⟩,⟨Z588,(R (R Z1393 u89 89) u123 123),Z2354,Z3168⟩,⟨Z773,(R Z1735 u33 33),Z2486,Z3427⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,Z976,(R Z2033 u39 39),(R Z2722 u181 181)⟩,⟨⟨Z477,Z4070,Z477,Z477⟩,Z1199,(R u60 Z2239 60),(R (R Z2885 u64 64) u184 184)⟩,⟨Z652,Z1560,Z2378,(R (R Z3235 u64 64) u191 191)⟩,⟨Z795,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2563 u58 58) u178 178),Z3506⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3959,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1016,(R u57 Z2070 57),Z2780⟩,⟨⟨(R Z515 u3 3),Z4132,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u86 Z1222 86),(R Z2272 u124 124),(R u57 Z2920 57)⟩,⟨Z705,(R Z1603 u93 93),Z2412,Z3300⟩,⟨(R u65 Z843 65),Z1845,(R Z2619 u179 179),Z3611⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3984,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u86 Z1114 86),Z2177,Z2807⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2332,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z746 71),Z1651,Z2450,Z3327⟩,⟨Z906,(R u37 Z1876 37),Z2654,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,Z950,(R u101 Z1940 101),Z2686⟩,⟨⟨Z387,Z4049,Z387,Z387⟩,(R u71 Z1165 71),Z2227,(R Z2855 u103 103)⟩,⟨Z595,Z1437,Z2362,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z777,Z1751,(R u57 Z2497 57),Z3446⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3940,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z992 u28 28) u148 148),Z2049,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z491 u90 90),Z4074,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1203 u22 22),(R u60 Z2243 60),Z2894⟩,⟨(R (R Z674 u10 10) u142 142),Z1572,Z2383,Z3257⟩,⟨Z799,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u122 Z2582 122),Z3547⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3965,(R u86 Z290 86),(R u86 Z290 86)⟩,Z1020,(R u57 Z2083 57),(R u86 Z2788 86)⟩,⟨⟨Z523,Z4136,Z523,Z523⟩,Z1226,(R u37 Z2278 37),(R u57 Z2924 57)⟩,⟨(R u7 Z714 7),Z1609,Z2420,Z3310⟩,⟨(R u26 Z866 26),Z1853,(R (R Z2642 u113 113) u123 123),Z3633⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3992,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u86 Z1124 86) u94 94),(R Z2191 u171 171),Z2813⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4156,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,Z1358,Z2339,(R u57 Z3012 57)⟩,⟨Z754,(R Z1656 u94 94),(R (R Z2461 u64 64) u176 176),Z3353⟩,⟨Z918,(R u101 Z1892 101),(R u60 Z2658 60),Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
