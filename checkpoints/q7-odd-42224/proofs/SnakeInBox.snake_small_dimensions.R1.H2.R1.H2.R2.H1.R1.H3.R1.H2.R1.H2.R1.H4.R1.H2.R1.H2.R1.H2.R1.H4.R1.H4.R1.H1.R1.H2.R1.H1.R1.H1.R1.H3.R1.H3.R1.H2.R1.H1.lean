import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (lf 8265006124671624773784) (lf 12953460897) (lf 7315693645)) (node (node (lf 9887652997286160605188) (lf 12886376500) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 127005875364007) (lf 15906480269) (lf 14093884494345342271550)) (node (node (lf 117108257235077) (lf 139653278580836) (lf 117108257235077) (lf 117108257235077)) (lf 1433647) (lf 136903762043093) (lf 3490077)) (node (lf 10404369013426501148690) (lf 12819292327) (lf 6913024035) (lf 3440973))) (node (node (node (lf 4630618117) (lf 14228185172) (lf 4630618117) (lf 4630618117)) (lf 55528088969251) (lf 55531042021381) (lf 1957999)) (node (node (lf 2214731785) (lf 1572931) (lf 2214731785) (lf 2214731785)) (lf 128104447402149) (lf 6107603027) (lf 3252619)) (node (lf 47832447000599) (lf 16040583343) (lf 104576584825608357357961242) (lf 3506473)) (node (lf 85837127663780156267462668) (lf 12819325083) (lf 129757943210180) (lf 3359067))) (node (node (node (lf 188423) (lf 12886179868) (lf 188423) (lf 188423)) (lf 125905692565667) (lf 40136939708425) (lf 1657385142991847472)) (node (node (lf 10109185061857406386195) (lf 15033172035) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 102816082665643) (lf 119311307415701) (lf 3260685)) (node (lf 13745439023113) (lf 106114751766673) (lf 139103322218709) (lf 3473719)) (node (lf 4228112407) (lf 139100906021037) (lf 130857387475110) (lf 3359079))) (node (node (node (lf 79791760533807327459983364) (lf 11274879016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 25841275035683) (lf 1679437) (lf 16712007896)) (node (node (lf 29138736029701) (lf 2064463) (lf 29138736029701) (lf 29138736029701)) (lf 59926403915789) (lf 122060287959190) (lf 3277079)) (node (lf 119307817394327) (lf 11363464596172608667668) (lf 122610245099679) (lf 3178821)) (node (lf 53328528793629) (lf 69823216705567) (lf 136355080093924) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 11275395112) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 680003) (lf 13429720636300764741676)) (node (node (lf 95118293082253) (lf 16912908340) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663461) (lf 909391) (lf 17114800353)) (node (node (lf 117110136348821) (lf 2064632) (lf 117110136348821) (lf 117110136348821)) (lf 4228243499) (lf 136903762043033) (lf 3178785)) (node (lf 120407060603027) (lf 31339772813353) (lf 59930162520101) (lf 3375445))) (node (node (node (lf 9463472261) (lf 2031751) (lf 9463472261) (lf 9463472261)) (lf 24741763391493) (lf 125908377182341) (lf 7449927727)) (node (node (lf 5436219409) (lf 1695936) (lf 5436219409) (lf 5436219409)) (lf 792726454291169416) (lf 102157552558725185994768402) (lf 3326211)) (node (lf 100615582834835) (lf 3288719405) (lf 122060556427418) (lf 3457325)) (node (lf 6936696433977169445004) (lf 1548349) (lf 1062977070777794724) (lf 3408225))) (node (node (node (lf 1237127) (lf 10469629980) (lf 1237127) (lf 1237127)) (lf 125905692598437) (lf 99135754491495030974873608) (lf 974931)) (node (node (lf 10403111059) (lf 2031811) (lf 10403111059) (lf 10403111059)) (lf 129205167022243) (lf 118761551593620) (lf 3260687)) (node (lf 31337759285257) (lf 1499317) (lf 139103053652125) (lf 3391803)) (node (lf 10805829783) (lf 139101174472885) (lf 57731273498665) (lf 3506535))) (node (node (node (lf 92919001325701) (lf 16644374568) (lf 92919001325701) (lf 92919001325701)) (lf 56628003282983) (lf 7315497029) (lf 8255135803)) (node (node (lf 46732801187861) (lf 16913170516) (lf 46732801187861) (lf 46732801187861)) (lf 97318390292621) (lf 1777753) (lf 3424537)) (node (lf 7969714099905612644488) (lf 1387141674136010772) (lf 53332689952801) (lf 3342663)) (node (lf 53328528777233) (lf 106115691405495) (lf 1925227) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 12214255623) (lf 1335431) (lf 1335431)) (lf 10699552938607316860963) (lf 1613893) (lf 139104127590605)) (node (node (lf 918828891648401540) (lf 117659958689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 57727112224777) (lf 1958095) (lf 16980582593)) (node (lf 7822230218758660702340) (lf 7449600047) (lf 1117015867454570708) (lf 3211559)) (node (lf 1286173) (lf 1531963) (lf 13134568226422340206660) (lf 3490133))) (node (node (node (lf 10000375941) (lf 12886147096) (lf 10000375941) (lf 10000375941)) (lf 29140078338053) (lf 1630279) (lf 140203773452463)) (node (node (lf 11879456909) (lf 15302393956) (lf 11879456909) (lf 11879456909)) (lf 1044931881915941000) (lf 51132995510293) (lf 3482023)) (node (lf 118209782161559) (lf 3288702993) (lf 51133398294557) (lf 3391797)) (node (lf 8117414155484147122316) (lf 33538661785629) (lf 108203214755541699262988326) (lf 3514795))) (node (node (node (lf 40133315338245) (lf 16644276252) (lf 40133315338245) (lf 40133315338245)) (lf 99517413499013) (lf 12175328519692063703106) (lf 1666398940256026706)) (node (node (lf 29138736029715) (lf 14227767368) (lf 29138736029715) (lf 29138736029715)) (lf 1053944579064422562) (lf 47834326425623) (lf 3408145)) (node (lf 84628054252200188107210772) (lf 1532087) (lf 9298167940976811278492) (lf 3195197)) (node (lf 12819095707) (lf 139100905971885) (lf 7047258185) (lf 3178861))) (node (node (node (lf 1155085) (lf 11543273516) (lf 1155085) (lf 1155085)) (lf 88859811084653856798556166) (lf 100344827939109294114897932) (lf 139104060407996)) (node (node (lf 117108257235091) (lf 16913186902) (lf 117108257235091) (lf 117108257235091)) (lf 130304007577741) (lf 53332287348809) (lf 3195163)) (node (lf 972865490711117960) (lf 1499191) (lf 12986944728738600517664) (lf 3457353)) (node (lf 106113677910173) (lf 106115691372703) (lf 109412288176133265261609002) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 589831) (lf 1089541) (lf 1089541)) (lf 11476983971) (lf 46734143692805) (lf 1135037413930598572)) (node (node (lf 1433759) (lf 12886425658) (lf 1433759) (lf 1433759)) (lf 89464347826474012186542088) (lf 53331750363153) (lf 139654889996480)) (node (lf 30238247673875) (lf 11745452199) (lf 1794139) (lf 3375401)) (node (lf 51129505521685) (lf 11585104751533025091626) (lf 13134568224772871192612) (lf 3424599))) (node (node (node (lf 13221666949) (lf 16912678936) (lf 13221666949) (lf 13221666949)) (lf 95119098552483) (lf 98531217821735768159698950) (lf 7449976913)) (node (node (lf 7674638256168252833928) (lf 17047224446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831877675) (lf 12544200348022960848916) (lf 3178761)) (node (lf 7895918115861830975622) (lf 106114751783085) (lf 12839352759550854397980) (lf 3522869)) (node (lf 4228128799) (lf 106115557187757) (lf 130857454854342) (lf 3424613))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 6641602578041397330052) (lf 1794243) (lf 7986798679)) (node (node (lf 46732801122323) (lf 2064456) (lf 46732801122323) (lf 46732801122323)) (lf 24741897609229) (lf 103367511432038939215052822) (lf 3391763)) (node (lf 88520954929301) (lf 1532051) (lf 69825498701911) (lf 3326269)) (node (lf 14966841503) (lf 34638576148527) (lf 136904835916005) (lf 3441009))) (node (node (node (lf 24740957888517) (lf 16644407340) (lf 24740957888517) (lf 24740957888517)) (lf 127004935774371) (lf 15906480325) (lf 14093884496544902529118)) (node (node (lf 86321931657349) (lf 139653010145376) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488486564) (lf 53332287332377) (lf 3375389)) (node (lf 50031738724379) (lf 11437512784544570728486) (lf 6913040483) (lf 3195211)) (node (lf 106113677893777) (lf 12953575601) (lf 1941613) (lf 3383707))))) (node (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (lf 8265006124671624773776) (lf 869299194305052832) (lf 7315693613)) (node (node (lf 9887797112474236461060) (lf 13087703092) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6715398561535624495238) (lf 663631) (lf 17114718399)) (node (node (lf 117110136316053) (lf 16644882534) (lf 117110136316053) (lf 117110136316053)) (lf 3288719399) (lf 119311441764505) (lf 3522845)) (node (lf 102815008792731) (lf 12819292311) (lf 1876069) (lf 3457357))) (node (node (node (lf 2483200005) (lf 14362402902) (lf 2483200005) (lf 2483200005)) (lf 29140078338083) (lf 97926681079912863791333380) (lf 7449960551)) (node (node (lf 3288473609) (lf 1597632) (lf 3288473609) (lf 3288473609)) (lf 97318121824393) (lf 5704933395) (lf 3260675)) (node (lf 47832446984211) (lf 8781505959783715651750) (lf 14967087323) (lf 3522857)) (node (lf 85837127663781805736230924) (lf 105015911211163) (lf 129757943210148) (lf 3178845))) (node (node (node (lf 319495) (lf 10469531676) (lf 319495) (lf 319495)) (lf 125906229436579) (lf 48933166948361) (lf 1657384043480219696)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 102815948431523) (lf 121510330671253) (lf 3162383)) (node (lf 18143619768329) (lf 106114751733905) (lf 139103053717709) (lf 3506487)) (node (lf 6375596055) (lf 139100906021021) (lf 1908841) (lf 3408231))) (node (node (node (lf 79791760605864921497911300) (lf 117659019165736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 30239321546787) (lf 6241787981) (lf 8523833451)) (node (node (lf 46730922074117) (lf 2064591) (lf 46730922074117) (lf 46730922074117)) (lf 90671650296583557193433100) (lf 118761685827734) (lf 3326231)) (node (lf 119307280507017) (lf 1387141674337476644) (lf 9371954918371161129118) (lf 3342661)) (node (lf 53328528793625) (lf 69823216672815) (lf 128108541542568) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 811075) (lf 139104127639781)) (node (node (lf 95118293049477) (lf 139650057355316) (lf 95118293049477) (lf 95118293049477)) (lf 22542605918217) (lf 1712335) (lf 17114800321)) (node (node (lf 117110136283269) (lf 17047683198) (lf 117110136283269) (lf 117110136283269)) (lf 7449468971) (lf 136904298930389) (lf 3277089)) (node (lf 120409073885339) (lf 31339772813337) (lf 55531981545509) (lf 3391829))) (node (node (node (lf 10000343173) (lf 2064391) (lf 10000343173) (lf 10000343173)) (lf 55528357437477) (lf 1026937276964839618) (lf 8523735087)) (node (node (lf 82209907429036952849055752) (lf 14228652116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1044931881915957412) (lf 1744981) (lf 3350935)) (node (lf 118207768879251) (lf 3288719401) (lf 1810525) (lf 3522861)) (node (lf 8117288054694580748428) (lf 33539064504365) (lf 1892455) (lf 3440993))) (node (node (node (lf 1368199) (lf 13892812828) (lf 1368199) (lf 1368199)) (lf 99517145063557) (lf 99135754527523827993837576) (lf 1007715)) (node (node (lf 1237139) (lf 2064451) (lf 1237139) (lf 1237139)) (lf 837765199746654370) (lf 120960574849172) (lf 3293455)) (node (lf 31338296188937) (lf 1532085) (lf 9298167940976811344076) (lf 3440955)) (node (lf 12819112095) (lf 106115557073053) (lf 7047274569) (lf 3539303))) (node (node (node (lf 92919001391241) (lf 16912810024) (lf 92919001391241) (lf 92919001391241)) (lf 56628540153895) (lf 5167947789) (lf 16980484317)) (node (node (lf 46732801122309) (lf 139652204838996) (lf 46732801122309) (lf 46732801122309)) (lf 95119232770189) (lf 53332287348821) (lf 3473689)) (node (lf 972865490711134356) (lf 11363464596172608667668) (lf 53332555800657) (lf 3375433)) (node (lf 53328528744465) (lf 106115691405487) (lf 7315742819) (lf 3539315)))) (node (node (node (node (lf 1597587) (lf 1572871) (lf 1597587) (lf 1597587)) (lf 11208532131) (lf 46734412161093) (lf 139104127590573)) (node (node (lf 9961593105864873607174) (lf 16644489270) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339370061833) (lf 53331750395977) (lf 16980385985)) (node (lf 7822230220957683957892) (lf 11879702695) (lf 1008925627905638552) (lf 3227943)) (node (lf 18143888236565) (lf 34638710399019) (lf 13134568226422340206628) (lf 3539285))) (node (node (node (lf 11074117765) (lf 117657945423896) (lf 11074117765) (lf 11074117765)) (lf 55528894341157) (lf 56630687899719) (lf 1144045712696983758)) (node (node (lf 10805715081) (lf 15436611686) (lf 10805715081) (lf 10805715081)) (lf 1400875) (lf 12544200349672429731908) (lf 3514795)) (node (lf 118209782145171) (lf 3288670225) (lf 53332555767885) (lf 3424565)) (node (lf 8117414157133615890572) (lf 1423171021246398492) (lf 108203214782563847118569510) (lf 3539297))) (node (node (node (lf 22541666164741) (lf 16912711708) (lf 22541666164741) (lf 22541666164741)) (lf 125906229502117) (lf 1679555) (lf 8523800679)) (node (node (lf 46730922074131) (lf 14362001480) (lf 46730922074131) (lf 46730922074131)) (lf 1417261) (lf 103367511432038939215151174) (lf 3457297)) (node (lf 84628054252196339615170568) (lf 1499299) (lf 9298167940976408625308) (lf 3244349)) (node (lf 14966579355) (lf 139100905971869) (lf 7047258153) (lf 3285391))) (node (node (node (lf 24740152582149) (lf 13087637548) (lf 24740152582149) (lf 24740152582149)) (lf 88859811120685952352403462) (lf 14832771277) (lf 2089087)) (node (node (lf 99516339626131) (lf 139652339056726) (lf 99516339626131) (lf 99516339626131)) (lf 103915460010125) (lf 53332287348761) (lf 3244315)) (node (lf 1269787) (lf 34638441930775) (lf 12986944728738332016672) (lf 3490121)) (node (lf 106113677910169) (lf 140200686117047) (lf 16040960235) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 1105992) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 55530236715013) (lf 1067481769849749676)) (node (node (lf 927837191354318982) (lf 16644522042) (lf 927837191354318982) (lf 927837191354318982)) (lf 89464347826477860678582280) (lf 6510223377) (lf 3187075)) (node (lf 47830433718291) (lf 16040452267) (lf 6376104027) (lf 3408169)) (node (lf 51131384569877) (lf 11585104751533025091610) (lf 13134568226422339960868) (lf 3473751))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (lf 99517145063587) (lf 963883583311200390) (lf 7449976881)) (node (node (lf 1204243) (lf 1597512) (lf 1204243) (lf 1204243)) (lf 58827831861283) (lf 12544200349672429617172) (lf 3227913)) (node (lf 7896026205551422750854) (lf 106114751783081) (lf 139103053766869) (lf 3359031)) (node (lf 6375612447) (lf 106115557187741) (lf 130857454854310) (lf 3457381))) (node (node (node (lf 40133852274697) (lf 100066832859176) (lf 40133852274697) (lf 40133852274697)) (lf 8412490009117514285188) (lf 1925315) (lf 7986798647)) (node (node (lf 15944596496389) (lf 15033172047) (lf 15944596496389) (lf 15944596496389)) (lf 59927477755949) (lf 119311441649815) (lf 3490067)) (node (lf 84122774184073) (lf 837769598329962642) (lf 53332690001951) (lf 3277119)) (node (lf 8191210140627843104918) (lf 34638576148511) (lf 128108608659625) (lf 3457393))) (node (node (node (lf 42333143932933) (lf 16912842796) (lf 42333143932933) (lf 42333143932933)) (lf 100617059377319) (lf 13758931085) (lf 14093884496544902529086)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 8707709976289488486540) (lf 48933972287513) (lf 3391773)) (node (lf 10404224882845128286226) (lf 11437512784544570728470) (lf 7181475939) (lf 3244363)) (node (lf 106113677861009) (lf 12953575585) (lf 7315742821) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469212167) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624741008) (lf 565315) (lf 7315497005)) (node (node (lf 86321394720901) (lf 117659824472116) (lf 86321394720901) (lf 86321394720901)) (lf 8486322024707295297670) (lf 647239) (lf 17114833145)) (node (node (lf 99516339626117) (lf 16913317990) (lf 99516339626117) (lf 99516339626117)) (lf 4228259887) (lf 136904298930391) (lf 3440927)) (node (lf 120407194837147) (lf 12282290327) (lf 57731139264549) (lf 3227987))) (node (node (node (lf 4630814725) (lf 15301927012) (lf 4630814725) (lf 4630814725)) (lf 55528894275619) (lf 125908377247941) (lf 8523735147)) (node (node (lf 5435957257) (lf 1572936) (lf 5435957257) (lf 5435957257)) (lf 128104984289447) (lf 6107619411) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 1450033) (lf 14832853147) (lf 3244331)) (node (lf 88521223397517) (lf 12550758555) (lf 127558718357668) (lf 3318163))) (node (node (node (lf 581639) (lf 13087506460) (lf 581639) (lf 581639)) (lf 99517413531813) (lf 99135754527527676485877828) (lf 1007735)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 129204227498147) (lf 120960776315076) (lf 3211535)) (node (lf 18143619751945) (lf 797232803100295312) (lf 121510330736797) (lf 3522871)) (node (lf 6375858207) (lf 106115557138605) (lf 7047274597) (lf 3424615))) (node (node (node (lf 84122371432581) (lf 125355600674856) (lf 84122371432581) (lf 84122371432581)) (lf 56627600613411) (lf 7315529805) (lf 8523833435)) (node (node (lf 46732801155093) (lf 117661971955796) (lf 46732801155093) (lf 46732801155093)) (lf 90673421238059478307651620) (lf 999917878962077846) (lf 3375385)) (node (lf 88520954912905) (lf 1387141674337476628) (lf 1843297) (lf 3211591)) (node (lf 18143888220177) (lf 69823216672799) (lf 136355080093864) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 11543830572) (lf 1597573) (lf 1597573)) (lf 2886000675) (lf 1614019) (lf 130307900350637)) (node (node (lf 112711552966797) (lf 12886392886) (lf 112711552966797) (lf 112711552966797)) (lf 57727112241189) (lf 1695943) (lf 17114603713)) (node (node (lf 6641530511650192507012) (lf 17047715966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243495) (lf 136903762026649) (lf 3359011)) (node (lf 120409073901723) (lf 31339772715033) (lf 57731139018789) (lf 3424597))) (node (node (node (lf 11074084997) (lf 2064519) (lf 11074084997) (lf 11074084997)) (lf 29139809902597) (lf 954875284410613892) (lf 69826438324327)) (node (node (lf 9731940489) (lf 14362869846) (lf 9731940489) (lf 9731940489)) (lf 1044928033423917192) (lf 51132995625029) (lf 3424517)) (node (lf 100615985504407) (lf 26941055115281) (lf 53332555817045) (lf 3178801)) (node (lf 8117414157133615939732) (lf 33539064504349) (lf 108203214782563847118798918) (lf 3473761))) (node (node (node (lf 1630343) (lf 117658213859356) (lf 1630343) (lf 1630343)) (lf 125906229469349) (lf 99135754527527676485877768) (lf 1007699)) (node (node (lf 1269907) (lf 2064579) (lf 1269907) (lf 1269907)) (lf 1053937981860438178) (lf 990910679573102740) (lf 3326223)) (node (lf 84626873552489231146975240) (lf 1482915) (lf 8265136760400524181660) (lf 3522875)) (node (lf 14966595743) (lf 139101174472877) (lf 7047274537) (lf 3359083))) (node (node (node (lf 684626317392527492) (lf 102266124582956) (lf 684626317392527492) (lf 684626317392527492)) (lf 56628540137507) (lf 7315628109) (lf 16980484285)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 130303739125901) (lf 48934106603593) (lf 3490073)) (node (lf 972861642219094152) (lf 12148056213) (lf 12986944728738600517712) (lf 3408201)) (node (lf 10625473221738958618640) (lf 106115691405471) (lf 7449960547) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 1572999) (lf 1597603) (lf 1597603)) (lf 11476967587) (lf 55530505183301) (lf 130307497500845)) (node (node (lf 1302673) (lf 16912924726) (lf 1302673) (lf 1302673)) (lf 89464347826477860678582308) (lf 6510223437) (lf 16711950529)) (node (lf 1237015) (lf 12819243183) (lf 1117015867454570648) (lf 3309863)) (node (lf 51129505521691) (lf 34638710399003) (lf 107598382910851810972958756) (lf 3359063))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (lf 55528357404677) (lf 98530627489893313900199942) (lf 1144045712696787118)) (node (node (lf 11879456905) (lf 2031808) (lf 11879456905) (lf 11879456905)) (lf 32438747504683) (lf 12544200349672429731860) (lf 3522821)) (node (lf 118209782210711) (lf 11215841098488869093392) (lf 53332555767837) (lf 3473717)) (node (lf 2214846491) (lf 1423171020843745308) (lf 131407277777095) (lf 3375461))) (node (node (node (lf 40133852209157) (lf 139648446742556) (lf 40133852209157) (lf 40133852209157)) (lf 125905692565637) (lf 1794253) (lf 8523800663)) (node (node (lf 29139004465171) (lf 15301640264) (lf 29139004465171) (lf 29139004465171)) (lf 59926672416811) (lf 103367511432038939215151126) (lf 3490065)) (node (lf 84628054252200188107210760) (lf 1499283) (lf 1826911) (lf 3277117)) (node (lf 12819095703) (lf 139100905906333) (lf 57731139051561) (lf 3375473))) (node (node (node (lf 24740957921293) (lf 11543314476) (lf 24740957921293) (lf 24740957921293)) (lf 96218610196643) (lf 15906513101) (lf 69827243663455)) (node (node (lf 117108525670547) (lf 16644833376) (lf 117108525670547) (lf 117108525670547)) (lf 130303739076749) (lf 48934106505241) (lf 3277083)) (node (lf 32437673631771) (lf 34638307581975) (lf 12986944727638820388896) (lf 3539273)) (node (lf 88521223381137) (lf 9371810785588751483038) (lf 15906726059) (lf 3416479)))) (node (node (node (node (lf 2483101701) (lf 1695879) (lf 2483101701) (lf 2483101701)) (lf 24741763391523) (lf 55531042086981) (lf 1135037413930401964)) (node (node (lf 1187857) (lf 16912957498) (lf 1187857) (lf 1187857)) (lf 89464347826477860678565896) (lf 123159329751244) (lf 3195139)) (node (lf 30238650343447) (lf 12819226791) (lf 6241869907) (lf 3424553)) (node (lf 85837127537679366701088780) (lf 11585104750433446215706) (lf 130307766132933) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 94568469331996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130211) (lf 1035941177349128326) (lf 1657385143260479568)) (node (node (lf 1812111379) (lf 14228676692) (lf 1812111379) (lf 1812111379)) (lf 10994520702001000833058) (lf 121510599237829) (lf 3326217)) (node (lf 1253401) (lf 106114751766697) (lf 121510733455517) (lf 3408183)) (node (lf 2080595991) (lf 139101174472891) (lf 127558852591782) (lf 3506533))) (node (node (node (lf 40134926016521) (lf 12886278184) (lf 40134926016521) (lf 40134926016521)) (lf 8412526040113556504708) (lf 1925339) (lf 7986667575)) (node (node (lf 29139004497941) (lf 2031695) (lf 29139004497941) (lf 29139004497941)) (lf 59926672416781) (lf 122609976533143) (lf 3211543)) (node (lf 119307280507029) (lf 1482805) (lf 69825498701855) (lf 3350935)) (node (lf 1318945) (lf 69823216705591) (lf 136904835915945) (lf 3482023))) (node (node (node (lf 42334217674757) (lf 139649520484396) (lf 42334217674757) (lf 42334217674757)) (lf 127005338443943) (lf 15906611405) (lf 14093884496544902398014)) (node (node (lf 117108525703317) (lf 16644866148) (lf 117108525703317) (lf 117108525703317)) (lf 8707709974640019669132) (lf 53332287234073) (lf 3440925)) (node (lf 10404368998033204142098) (lf 11437512781245968597014) (lf 6778806307) (lf 3260747)) (node (lf 123708011454617) (lf 12953559217) (lf 7315742765) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 10470088732) (lf 1106053) (lf 1106053)) (lf 8265006124671490523280) (lf 581699) (lf 59930162339885)) (node (node (lf 95117487743109) (lf 16644472884) (lf 95117487743109) (lf 95117487743109)) (lf 1384489) (lf 778319) (lf 17114833089)) (node (node (lf 117108525670533) (lf 139653412798566) (lf 117108525670533) (lf 117108525670533)) (lf 7449485359) (lf 123709622509721) (lf 3522847)) (node (lf 102814874558611) (lf 104465886920854) (lf 59930162520133) (lf 3277139))) (node (node (node (lf 78582687194285503361908741) (lf 2031623) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29140078370853) (lf 125907840311429) (lf 8523735143)) (node (node (lf 5436088337) (lf 1572943) (lf 5436088337) (lf 5436088337)) (lf 128104447385737) (lf 5839151123) (lf 3293443)) (node (lf 84023517546408279781031942) (lf 26941189365801) (lf 14967070875) (lf 3309867)) (node (lf 121506840682651) (lf 855787295844155546) (lf 129757741613220) (lf 3375457))) (node (node (node (lf 1122439) (lf 10469572636) (lf 1122439) (lf 1122439)) (lf 95119098552453) (lf 99135164195684672269221896) (lf 974947)) (node (node (lf 1220755) (lf 2031683) (lf 1220755) (lf 1220755)) (lf 129205167038635) (lf 120960776315028) (lf 3244303)) (node (lf 31338296188949) (lf 864788446912544912) (lf 139103053717661) (lf 3359035)) (node (lf 86441664369572614550798358) (lf 106115557138589) (lf 57731273498697) (lf 3457383))) (node (node (node (lf 92918464454789) (lf 126455112319016) (lf 92918464454789) (lf 92918464454789)) (lf 30239724216359) (lf 6241755205) (lf 8523833403)) (node (node (lf 29139004465157) (lf 16644735060) (lf 29139004465157) (lf 29139004465157)) (lf 90673421238059478307602444) (lf 122060220711062) (lf 3408153)) (node (lf 720660063086346376) (lf 1387139475112755220) (lf 53332690051105) (lf 3227975)) (node (lf 53328528777241) (lf 11732696719070832476190) (lf 136355080077480) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 12080701492) (lf 1204359) (lf 1204359)) (lf 6644097059) (lf 1630403) (lf 139104127639725)) (node (node (lf 918820095555379332) (lf 116560447045686) (lf 918820095555379332) (lf 918820095555379332)) (lf 26940786663433) (lf 1827023) (lf 16980582625)) (node (lf 7822122132367603810436) (lf 7449468967) (lf 136904298930329) (lf 3457315)) (node (lf 981886983952621714) (lf 31339638497305) (lf 59930162274341) (lf 3473749))) (node (node (node (lf 13221568645) (lf 17046757502) (lf 13221568645) (lf 13221568645)) (lf 55528894308389) (lf 1026932878448541828) (lf 131407411994799)) (node (node (lf 10805715085) (lf 15033958496) (lf 10805715085) (lf 10805715085)) (lf 1044931881915957384) (lf 46734814781461) (lf 3449251)) (node (lf 118208171548823) (lf 3288703017) (lf 53332555816989) (lf 3375413)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 108203214782563847118798886) (lf 3490145))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 125905424130181) (lf 99135754527527676485861384) (lf 811091)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (lf 1053944578930204834) (lf 1761367) (lf 3375377)) (node (lf 84628054144109948558278664) (lf 1482899) (lf 9298167940976811344028) (lf 3178813)) (node (lf 10671579287) (lf 139101174472861) (lf 57731273269289) (lf 3391851))) (node (node (node (lf 756683911430455428) (lf 12886310956) (lf 756683911430455428) (lf 756683911430455428)) (lf 56628540203047) (lf 7315496973) (lf 16980353213)) (node (node (lf 99516071190675) (lf 16644751446) (lf 99516071190675) (lf 99516071190675)) (lf 130304812916909) (lf 48934106603545) (lf 3522841)) (node (lf 972865490711134344) (lf 103366241058964) (lf 106389051217826615441096736) (lf 3424585)) (node (lf 88521357631641) (lf 106115691372719) (lf 7449960491) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 1597575) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351843) (lf 55531042054213) (lf 139104127393965)) (node (node (lf 1433745) (lf 139650191573046) (lf 1433745) (lf 1433745)) (lf 89464347790445215167578120) (lf 6510223433) (lf 139654890193120)) (node (lf 17044108140563) (lf 16040468655) (lf 1117015867454554264) (lf 3326247)) (node (lf 33537319477269) (lf 67624059232283) (lf 13134550210374361710628) (lf 3408215))) (node (node (node (lf 11074183301) (lf 16644243480) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 98531217785703672605851654) (lf 1144045712428351662)) (node (node (lf 11879587985) (lf 2064576) (lf 11879587985) (lf 11879587985)) (lf 32438613270563) (lf 12544182333624451366932) (lf 3547567)) (node (lf 6715326495144419672198) (lf 97318524526761) (lf 53332555702301) (lf 3506485)) (node (lf 2214846487) (lf 106115557187765) (lf 128108608413863) (lf 3391845))) (node (node (node (lf 40134925950981) (lf 94569274638376) (lf 40134925950981) (lf 40134925950981)) (lf 125906229436549) (lf 1925325) (lf 8523800631)) (node (node (lf 46731190509587) (lf 2031688) (lf 46731190509587) (lf 46731190509587)) (lf 33538124898341) (lf 103367511405016791359471638) (lf 3358995)) (node (lf 84628054252200188107194376) (lf 1532067) (lf 69825498701915) (lf 3309885)) (node (lf 14966579351) (lf 1564735) (lf 7047028777) (lf 3408241))) (node (node (node (lf 42334217707533) (lf 116559775957036) (lf 42334217707533) (lf 42334217707533)) (lf 100616656707747) (lf 14832738501) (lf 69826438225983)) (node (node (lf 117110136283283) (lf 16913268832) (lf 117110136283283) (lf 117110136283283)) (lf 6936768500368374268044) (lf 53332287332425) (lf 3326235)) (node (lf 32437539397651) (lf 65425170161703) (lf 15101272273) (lf 3162443)) (node (lf 106113677893785) (lf 9371806279240076607646) (lf 130857723322538) (lf 3359103)))) (node (node (node (node (lf 2483134469) (lf 14227767303) (lf 2483134469) (lf 2483134469)) (lf 29139809902627) (lf 46734412128261) (lf 1135037413527748780)) (node (node (lf 5435957261) (lf 139650460008506) (lf 5435957261) (lf 5435957261)) (lf 92919941079177) (lf 5839167571) (lf 3227907)) (node (lf 47830836387863) (lf 16040452263) (lf 6376087579) (lf 3457321)) (node (lf 85837127663781805736280084) (lf 11585104751532957843482) (lf 130307497435301) (lf 3539287))) (node (node (node (lf 73735) (lf 100066027552796) (lf 73735) (lf 73735)) (lf 99517413499043) (lf 44535120453701) (lf 1657385143260479536)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 10994736874783114616866) (lf 121510599237781) (lf 3178765)) (node (lf 18143619768341) (lf 97318390276241) (lf 139103053766813) (lf 3424567)) (node (lf 6375596059) (lf 139100906021045) (lf 1071984270166769830) (lf 3539301))) (node (node (node (lf 40134926082057) (lf 13087604776) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 1053962173398220994) (lf 16712016089)) (node (node (lf 46731190542357) (lf 2031823) (lf 46731190542357) (lf 46731190542357)) (lf 59927477723173) (lf 122060287959238) (lf 3227927)) (node (lf 88520954929289) (lf 31339638464533) (lf 123710025162911) (lf 3547567)) (node (lf 18144022470681) (lf 69823216705583) (lf 136904835899561) (lf 3506545))) (node (node (node (lf 42334217805837) (lf 100067638165556) (lf 42334217805837) (lf 42334217805837)) (lf 127005875314855) (lf 14832738445) (lf 14093884496544365527102)) (node (node (lf 99516071190661) (lf 16913301604) (lf 99516071190661) (lf 99516071190661)) (lf 8707709976289488437388) (lf 123709622509781) (lf 3473693)) (node (lf 10404369013426501156891) (lf 11437512784544503480342) (lf 7181492323) (lf 3342667)) (node (lf 8264866511433774596240) (lf 12953559201) (lf 59930565189677) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa400249f58d0627162f9863492430ebc490443f89e210fa4e1c041141126b600689c28dfb03a437e493989ee27d2497c03f1271244627789ac8c67196c48845638c1e2712139c04304e509c60218270895310242544423880a108a031c03f00c5018601f80608873011421c4437808a10da21ac0450869049e0208126824b0104092449d808e2842216c40d085901be023806e80db011c036448b8916127209cc049027104ee024813a826f012409b4319863224ba141c04b05050a160258284891f123c2b1442b881a10aa217c40d085d124624886328c6b124431a4637892218da21dc40f087510f6207843c9357123c4d5494f8092253a52bc62714ab15e42d749ad893e048426a46c98d92024a36ec005135a1b72529c173035d294613e83228d3b1a740024a4f80ce0aa23a6c63d0c861894199895a8e8f1d7c3a641cb8ff21d1a05bc0b703951f8e3fc87e2949b05f41ce469f82fa001434f86f29497155426f4a4982fa000c15f4a478942245a257c4af09651d6e02e8708887f15b421f84d28e13024c0f686c30fe21c221f3c3e70eb6024a364c7d30d911f063fc87c0948b0d9c38f8294895f193c2578596948704ac2704a41893e12d251fc491091a16fa51ec52309bd28ee08a838694730fc41f7809a92f30d0c4bc4a3780d602e251ac6470b2528ce32484b49463127c26b4a2f805a059a2a9c4970c85153e2a984550a9d28b608a84e094570454514c55509c1289e12785a2944b08e416182f694470c0c31f49738232054a35dc7ed0d751e664b98798829b03740a6489791e6197444b4a2186ca24f425a477f8a8e132a228c77f08a105361b287310299287e27c80e51435287611785d30539286e0ab873106c928662fc8670942f14ec2944a1589321132509c7ab0ae92846017806c941f013c10d82a8941b126c05186429417193425a4a09823a046448f4a07845e0d9a4f6c41713d9281602f8497089d1cce2aa84e68e3f1ccc38f4a03824219741bd4a018bbe1692396c4330b610d06201833986820ce404d4335866a1cb404949ff83ce15d2374c6e90fde1eac4f9c4fd13e5275627e89d48ddf1fbc37446b78d6e1bba362c6c5012527f6489876c86c30d84398815693f710cc4fcc5790b59246e48d83688d631ac438f49cf8c2e273a38ec7ef0e3927de23d85a693eb037c4ea49f3892e15d23bdc77b08a127c64ab89da93df055c38f87dd0dd527b62bc859093d704c427149e98ace05424f3c4170ba2166a4e5c0c913952796284866093c703a44f0c53513b5277e2cb864f096d276e27b89da93bb105c4b849db882e12ea4ecc90b0d2222e24eac1e713a9275e27d89d580be055a4e9c5db0b45274607284b68efb0e6c17383d7064a100a0afc15f05511a9622886a50ef9273e04682fe939b099c1ec837884330c6410c82d09397073c0c746ed8f621bb24e4c641088a188421885c0938f0eac49849c587820b1c17e49b18bb626c24e1c9b3049e0ab42d185a508f200bc21649c18bae125c22649bf8cb609ac1bc49bd8b9209ac14a49bb84d6173c14c49b98a76132a4dbc0e506d51e563fc87948eb71b243e9875a936b177c12782ac9367093c21485a4936308f42d147f78fee1fe439747778202132234dc69b0eee11424d7c6270ab219fa4d6c7f30d39081e24d86428403080404a82069357074c29385628d03127c26a467f8d02191433f49a98cce0e624d3c887045e23f24d2c31f062e0aba3c6c7ef0f19267e19e899e9347195c1ee837a863b0c7415747798c4e18f2380c77908a11ace359870093430f7445c499f84720aa24cec0fd1337151c26346ab8dc61144355877e92ff0fac4bf49998ab219f24cbc987115d2656348883893270abc10982b0932324f425b498f927a0da24c6c6130b451bee3fa86fa931709fc15649898e720d9a4c3c68f116d261613b82a893070d9c4c0c91b0b2d25fe1f6809a92fb09ec18ac3ef070d072e18a81cb013525ee19d827b055d1cce35887348dfb14d40d186fd0d5f1abc39983688e071adc38147298fba1ca24bcc33b013525de321859b12eb1f5c3dbc7f50f6d25ce35787aa92e3127c25b496f8af222ca4b6c6dd0de31fcc37849578aea1e2e4ab878a92d70cf412282a8917b22f400b47b98fde1ee24b4c24d06dd259e440896591121a4444349638cf225864a987a692bf0f7433e495d82a21cee39d87f90dc9256e04984510d8a1fcc3bc47af8f621eba4acc50d0cc1255e3fa87a892ab254c3ea47c58fde1f123a2c6b70e89254e3fc87f68f831f042d749518bb616ea4a7c1cf019204da4a6c5590ae1252e2a3867092931ff439fc7ef0e7d251e46c89458d2222924a1c7fd12831fbc3cc493f84d616ba39cc6b70e711cc639887f50dcd24f63c887369277086c15847e38fc6194249cc09300c61b0c3f886b8926f196c1be493581120bfa499c7690d9b024c35586cc9263089c1b1492f84320a12496c411096d24ae11783629253142446947918d661e4210ac2ff05f6085416849278f6a24963fc87c092471fe439d49218346067c03c817702ea247e00280930d3a1fcc36246a1800a1a7e350869e923b164c48dc7350f771f743dd49198fea1e2a48bc00508a21a7c3f6877a922b1abc39949138fea1cc2396c6c30fe21cb222dc45b002d244613786290b5d243e24a85370ae9) (q (ReplayFast.packedGroup 6 0x21e444382f510a102f61c6815702a201644e140ab93ea02ac05e82e08183128c08c80c0865b0cb403a82e6917b13e42b2838d03ce22f2170c69111060b8452c88ab1182229252ec4a3096923061c686671422039432b84f900be175c24b882f023a048446089bf06f222cc12f8a5b1162184c2ec85a30b76086c31083670fee19ea52dc22f082e27f61b389fd089d230602f84f910261d0439f88c10e1e1ff40f589c10cf6189c40640ab817a02aa52cc6910d0a22e2055c0ab05c1268600a8013001a1f1a170c38d0d22220c34288ab10262284453886f09f222e419786570cce28444d088c1140626fc4d183790232098c452805f0bae125c52c8a530d621e04365829d05c2190a529c49709f21eb437587ff0aea275c33d852d0a66038c312891691831d043a1870f0dda1ebc46088a493430e343338a110cae0cbc45388a11026078c0f586cd1342280c4df89a3108a20340a18229114a175c4e0829d14271c8c3ba49a1865e229c45087410e7e1e043fe867d0cf6155c2b4862508a2181432185d7114902ae4b380ab017b1a4434289a081570b4c1e8869111560e3434888830d0a13e445c8a1314b620841c686671422229c4508813108202f450189bf114a017c24b8a590666294c4eb80cf035a06cc0b9807107361d240554a538dca1bac0e586cb073601c45294a5980be0e344d1811d09f2211440680e314b128ce4678156817b199c32b84f90e7a1d0c39f8a330e921bb43fe86f5073619f40df851f0179296e1c686671422195c453881303ce078c0f586c901261b3437a87270ed2292450189bf134610e408c8143114a27043b581cb12a60e6c33e851f02f92926333873d0e7e1d243fe839b135219f433d851f0bde2922509c38d0d221a1445c86671422220c27c88a71026284c52d88210769296e1c686671422195c27c88a71142204c3a987550ebe28cc50189bf13460de421c811904c61a8402980e3114a29660ab88cf138128ce3a1873f0f5e1ff433e867b0aba155c31286c90d4a126c29985749427079c0f181eb076a1d443624a118cae099c3158a0986f2252433d49f58d2220c217ac34d07a225b41b781b305ea19c24b6c10501e61f32490c0e506c9244630189e691f3104420b88ff0bb2094c2d248db835a03341a68016919f1c3c37540bd82fa02f408c8150919b12544ad48c9800a1c9c15f48c58ede1ebc4604125817e05f44b68124918313e402f85d7092e275c22784b10ae920760f3853509f2207449c484587ba195c1c689a3108a0de245fc05f13811e8600a80130f4122f606f815702a2014c02c88bd0a6a15d425d8483080a21145198378917b230446d88f9108a1fd245dc05f09fa2702422c26710891a7e28f869e9147005400987cc91071a4434788ae8c8b1b94373892303961bec1bc86450346098c03a892090e70ad448f485f80b2014c49181cb06f21914422c263138520be0a9873b1345208e20c84ba9043037c348868f114a22bc29a81e713aa207624b86ef1425206e1978642902f190c407c71d0fb10c9e02f87190ed6203c226844f080e121420c89c304ce0c9c14d480f84c6087414c480d890a24cc21c48098bb2201e2d285a30ff311e42164345812a0d12363c07509321b1a3fac65706f1191613382b506f219141cc40c9839e032409d47f3867a100a3f8c37b06ca1fbe489873c8fdb0d641ab84588fd711ec26547e988fa11e426547e786ae1f9620684ca8fbb00d404747db91520b1c00688a905860b1c00987c68fa719744884017905a005a3e6c8290f991f1e40a87c68f63203c3d847cf904222f23d2c8230f491e8640387a08f3b20943ce4787905e1e1a3c2c8090f091d9e40687668ebb206c3ae445f903a117a207c04d081d123619089f48633012c18c443b891a10ea21ec48d087910e62428438886f121421b4435890a10d221cc407087110de2038436886b101c21a445f902e117a00ac01508bd0036006845e8027004c22f4017919a005a3e6c8c9002d1f1e45180168f63220c00b47a5917e005a3d0c845002d1e7646280168f0f233c00b478590be005a3b3c873002d1d7645d801688b3116400b440f881e005a229c453002d103620680168d531d7435447598eba1d6238bc75d0e2d1bde3ae86f68dc71d7437146bd8eba1af2049c7a5012500163d280048d471f4c35146c18fa61b02254c7ed09511c4e3f687128dbf1fb436f475f8fda1d9a380c7f30e011a763f9869c8ea31fcc3a846b58fe21ad20e3c75f038d009e3af80268e471d7c391472b8ebe1caa383c7ef0e0d1a9e3f786a68edf1fbc3b747058fea1c1236dc7f50db51b3e3fa86ce8e931fd43a446d18f621b42363c7b10d8d1e0e3d8879c8ee71ec43b946d78fba1b5a36ac7dd0da91b2e3ee86ca8f031f743ed47718fba1f1a387c7dd0ee117c63fc85f08a431fe429042118ff20842060c7f9018119463f486508e1b1fac32847078fce1942382c7e50ca117c63e685f08db71f3c2f845218f421482254c78509511b663c384a888e31e0423846d78f0611c2108c70d04211b563878210838f1c1c0e346d38e0a071a060c6d701811b4636d80c08d9f1b6406040ab8da202aa365c6d301551b1e36a80aa8d871b3c05540938d96024a35ac6c301251ab63638092804f1ad401346a78d5a009a002c6a700091a8e35180048d53) (ReplayFast.packedGroup 6 0x184443c807b044e0eac19789c70a321cbc39b8735022e072c37687910e52214410e82e705ca01c415b82b5036606bc0b980c5073604441f080190d6a1ab435f86a1094600824bbc349112520860b985550a511b463058670865b0cb434888aa865b007c4fa882112ed045e113838f136e1cd43948737065a0b9c172807f00f2039415b82b505721dec22886a10d9a128c0bb81170da1268645489a094df13ec03b47a1936e1cc44eb446b801a1e82041c041007e054a010c9d1004211ac04148218d222234410889894770f5433848f991f2138a410c69114760cbc437888309f203941c78821116208bc2e983670e6e1cd43c887bb13be105c4a24a3b94b2199c44184f90d2203941c78a6f14fa170c2ec88a51166017c24b86270c821f543f089530e461adc039829b02a60f5c12f8a3a94df1a44072838f14de29f6458822f06ce1cd43588a75143929ee2698679086229e631085b894ef0f541704a6f910613e434880e5071e29bc410886f0756287c53ac05f1149208644184f90d220e3c17083d510422102539c151145615c2537ca590cce220c348838f14de0d944e383a914e30b844374a6f8e6a29b445988a50bae125c1934a6d8e6a1e0439789530b9a189c32986410ad219e2535c75f086a0d9c2d68a698ee21cd24f7c38f13de2872533c5790b92164a52dc0df0a6a296c49c4a658f6e1db2531c7bf0b2d296e373891913b5294e11585929493105c22749e989aa26663ca86e4918b125c32087e10fb21f7c35b88c492ef1a4400f888d0692259a4a1c9750c7d23e609a88db891e137a237c46f0c8122f627c80df0a6a12d2451c32f10dd217e3338290908b17642d1474f8cce01ca393c5b90b7a0c7c31a46fd81b203ac48b46cb879e06ca361c6791286134a353c32f0c06125c4bb4645882e165a249c52d0a661142238c499092608a2237c7df0f5e15d21dac6250e010c9e38787810c8619042fc86210b4216e415fc41108621112148c655133101ce32986270cf5007e00f88e9107201cc44e40ab8242127c27c872f0e6e1e54376879101550a363b787d883a3097c14c40bd81ca0e341b387350d62017c4dd80e5071a0d9c39b87350dda1dcc358838d09f2087402f85d713ae0a644e081e304ce2032055c7d313d212d203bc5d5082e277a039c909116e1a2c34a88f70156259c03b83c700e6037c42940ab921a0e3447088cb105602f439e80ab1226271a05ec0e509f20f743338657071a26fc1bc890504be236402f85d7092e296c47f85d90b7616f431084310cf627043b787fc815703941c683dd0cce284427c86570e7a1d0c491873f12261d2448c86ed117a1ff41b3821d0cfa19ec10f822d0aba155c31280bd02fa159c52e40779212259c03980cf01be0dbc42988db006606ca039c8b7071a1a2c48683dd0cce284434a88f709f2195c47088cb105602ac0e889a306f2046413188d90bae125c14689530cfa19ec2ab862500ee01cc3028228851b13e41c686e5043a0c9a0e8c32f11c2232c41587410e861cfc3c086ed0ffa087433e867b0c4a08a430284950c86175c46c40ab916e1a5447b84f90d1624341ee86670cae0e3447088cb105621ec05589bf13460de4482811904c6236402f88f90bae125c227876b0eda1c3c4a9891914a619f42b384ba81570e341ee8667142213e432b874312461cfc37688bd0ffa087433e855d0d6a024c364874f0e4e1bd41da8a48803f007c44c86911135007e05588b5003e0f740a0c687121501f60e881d90a5101ee00688a2803f20dc1c688dd104e239c46388b50d0e1a4c48588f50cae199c27c8a110522039400f8141138e21443978737079e01f44a986ed0bfa181433e821d0451007e072838d0cce284427c865711ba209c4638879079a11c449181cb12a6268c1bc867d0cf6046413185570c4a01ec02c833303d6126c10e828d0dce1bac48986cb06ce11bc00f891680f7155c1c6865706f2098c4d1811d0232199c422822902fa08b403d83ad03ce1bf2146c3330936087437386eb12261e041b3828d0c8505f604986c90e4e1bd415f817d073d11c6072835d071a1cbc1b389a705c3184c338429191ce20dc45a869311ea1a1c48588dd104e231c44383c905c205044288a1900f908a62ab855d12b5087602c81eb02ad050627c86670cae0e341d780df03ce14d445e864502a2217c0ab407d865e0e343338a1109f2195c46e8827118e0874491895313460de433e867b0232098c2ab862500ee033c071813f028206cc42286a900e2126c22886cb0a661eb42ba4077871a268c08c84f900e62114114807c80e70cbc02c81eb0936055c37586cb00ee01cc48b407d871a268c08e88450d9a014c22884950a6601f420f86a708e10876197838d0cce284432b88dd104e231c10e80cf01a6038c0d981ad00e205cc361873d0e920e7c15b82b90d521a8414846c3871a268c422813f0282126c36142918e821cfc3fe867d0aae157422886ad092a01640f586ca843b1f54372832f071a199c50884f90cae23744638a630452087405e81eb108a270c39f882f0ffa0a4433e85690c85298e38c838d14c3235c52fc05f0bae0a72460c5d711ad22f629a81e7071a284427c86570dca1e243d388bd121e15c42ba873f0aae1ff433d86250aba126c4ad42e1916a1a4c47a838d05c20bd640e88d685c3))) (q (ReplayFast.packedGroup 6 0x165a58bc3250c811e8607287a0962b03744ea4a67845e299a589c4d50c9a0a4226cc43109b11bf629685330df92c4601d842c961f125c2eb8640961b16b43e487c50f061ff4269864d15a91d5e3ab83b28e770df439d8152961714d4584c49f096a134c48c8796960f0cbc52f47f181ca1fc2582c71f14bd2c0e3df872314bd15be072856e933313544cc815096031734135862706fa2b9c2d74aff83ce054257ec4770b512bee38787ac95f30f2444c4af78d22226257ac24104aa116a579c4c9069e0d34214840c95e324f41b24aef8a02137a576c76508692bae11b83669323280c56687d286830d0434a88b68adf0e3c117856f0c9e26441b34a5b886a1d7c3bd456f845e260a1a0c3410ade225457588ff0bbe296a575c8f70aa714d40f384f901be154a52dc86b071e0d2444449338b5e16b41348932868323dc29a81e709f2037c52d834095d30d9c539c7370dda1ebc5394a5b94b623da2b7c8f70a6a079c06f8ae90ade23fc52dc5df11b22074435456f81be23dc0f385350cbe2ba42b7886b14b62362499c933086915be57484f9105a177446c843d092e276c3c9878d0d6e1eac0a8856f022a04842aa84e511e12ba627c838d10d6177c1a0c8d9068223fa573c7710e812b9626284c715c700e42174ae1819604ea252c4a5094e245a56fc35306aa103256eca65089d2b6e33c8ad992aa18f256bc6ef0f552b5632a85590cf129ee32a879512a629ea569c38d15852b4627b84bb0e2e104c4ad4acf8b7a16e4141c31f05052b363c187428ff321143fc85a492c7258c2b6497189de25c2565c70f0f1d2b261c6888c958f0d3c1a687cc958b13bc5204ac387ba217c4a48a0287b70f744df89490e9d0f661ed83d90d592b060bc8a8a957f128c25b4abd836e070c2b847cf820a03cc3e74abb8afa1c1255cc4a30e092ade0db8152956b15ec2c84aa3823a2a8a559c77b108715f43504805900a210c4ad4a4d8946293249ac93508052ac61ee867a955f0f741cf4aad8c4a19ea555c409080a12ca554c483091218f2110c57d0441020e0418a8f12b5188e31185ac926b24d451c4aa7853a082c14d4aa584e60a6a551c3db06f529be53f8a6f0c021c02550c6010bf6163c22886a90946034c25b4a9f91c600540068013002d2a762aa867c953710442d346d39532270c362855d03c61b4a54cc3e507c61b12110c2210b252a5e0f48574876b190c1da849b0d892a561e483d310812a4e195830d06220a542c7863e8eaf00143ab4a91892a14cc2b64a8d896a119c25b45318d3a1c42290c4a102f214c45468520951f102420284b694fb199c5448a7d02a12a36250851b09692a2e250852d0aae148236ec49f09461b740934a7d8cce070c53e46b58d6a1b143b0869d094612d425b846708452a260dc81bb0cf92a1e333855d14f90ed6321863f092a0ed2542c66707be18ac33d4a6f94fe166c20e870094db007c4f8c86b004221a2383c6210b75185638387fc8bdb04142b4c25106dd0316300877a80431a4442e401f803e0084484889506920312237c1e70a6a125c237455391b20d0624b89f0818b031448682f18d1622da062c8b7113a222441c88e901ca0e3c44a882d11c61a5447b82f1064a0cbc195833310f60cb447f834112420d9c1d483ad0436100c42983ef1472022417f82f7036606bc30680c4868313e433380e5071e2384465882b0e5e1cdc39c89530dda1dcc3c885ed11b2017c40e89d71382214c0f1880d079601cc1eb8402865b03941c7822f06ce1cdc39a87910f7629bc46c42f18d2a23dc44e8889107223a4072838f05e20ea42a9836485e31a5447b8895113a199c444883911d203941c7882d11c60bc419688ff0aa6271c1b3887b0436211448285cd0c4e194c30a874f0cf20f5c2b483408c2b1ffc3c08641092e23622b4c82d0aaa15644788135087a139a2a9c4f90cce03941c788e1119620ac39787370e6a1ce44a986ed0ee61e443588781043a17b446c805f0bae275c4e0829b14da15a43b48438865b03941c7822f06ce1cd43588a5f11b10bc6474883909f2225444e888901ca0e3c41688e311c2232c2fc832d11fe154c49089c706ce0eb443d821b10a6185430682f108060fbc51c808905ee06cc0d780c585a20314005811085e30bc419c81b3035e03140c2800d0221154e39a878111b2175c2a945ed8e2e199c24f865510be156425a870d0cf20f841ef85330bda256a196c22f0ba60d9c52287370e6a1e443dd87810e2e277c53f85930c7e10743bd85790afa18ac38982728043007c196889b12ee0082541c7810e691aae2aa81178c4e194c33c4021910e20dc47380e5071e237441388c7116a1a4c47a84f900420ea41e683cf06ca21e44288737065e079c29a86ed0d661e443d7890f02a2067c25a871702ea05dc24f8117024e17f43554021916a1a4c47a86870042242a540c1cf035d29fe2fd857b0b251c5e250852d096915a60f186cd061a18ac32085690cfd1afe31285fb0c7d0086473883709f2199c44380e5071e237441388c70ce217e401088fd134e174c1b3872f0e6e1cd44a986ed0f221eec10e89df0b261074323864f0af215ec2be84b50a5a114438b86bf065608a43668a7d87c219f235fc3670e6a1e0431f8a45061e09ca010c5f911ce20dc27c8667110e03941c788df11ba209c46386d10c26) (q (ReplayFast.packedGroup 6 0x4f4613cbb7184b1a444354bfd8466180c5eb4bf587f20e1a5e0cb750a02177c2ee843d15c72bbc47c84550a462dcc57184c493f727ec597c8870716224a591c1eb16a127ee09e8bc10d2227ea42dc5790ffe2c8c3b88bfc90b3216c43f838d10b1216e1c5838f10b527ee5f388888627172c31386c285df2f0440a82f1184a002c12589fb1162177c5978bf50d3216944d68661005e109c28282b108760c4c14285b90b460bbc2f9861c97eb19b45134b2f8bbe092c1b78a49807216924fdcbc1184a0bc445c88a5069622744fd85dd0cc213a445b868f115e125c59781e712ae22ac5ba88ad0ab229242b9495783ce14d44ab80df13c12cbe4208a9517e9052620b84970ba21dbc3c687b9089e11140a48407090a10e45cd8717165d27ee44682f11172199c45985790c4e194c40a843d114a17441ee80730ffe1dc44fd8bc3115a097c45b868f11062dac27e84971156105c5914a498f4e1eac4a9876f149130965e0834d178d29262e8849709fa223432b88a71026228433383dd0e9e2a14543885f0cf619f445988ad0c4a17745ba8b251156016c5244c238aaa258a610c2790b7504ce09984e6893312642b9472d8b8e15e43964c1f8932113a60ec4150836245a60dc03908592f9e5f388389833105c24b8b4313b5305e1ea886e982b00bc1544c138c0608cc48d8bd698230d5409c435f8ba2105c3c687b917360d7c4f340118992131c23b842e801f003c00380110f8d303e155802d055d1a26344868b115d303644486911101302e4cb8bff8d2a2ffa604c6671801301e04481ae980b22241d5887a98070e041fc82ae98030d4444e4bff8d2223da5fec25f17852fee12782b097f308ec1258bc697ef1a1445b4bf5820a2fb25f9c34f069a04143e34bf187ba217a5f7c69111292fb6125836e97d7013c1584be994b222da5f3c38b11292f96348801697c722ac5f0c69111d12f7e1ee874e97bb220c47b4047808e012c1574bdb8cae2a643628bd98aba19f25ebc5790b8a164a5eac6130b512f4e3298a5697a3195409083dd06fe25241484bcf869e005a5e6c8890716225413b8bcb86aa005a5e4c8b90d222432178c68505e12f1e1a787c697832f044464bc586aa1f1a1bfc3dd06fd26564ca8830978715e42e285ae978322041c588308973102420284b8977f038402a8156977b01bc0b74bbb82d600ac0b74bb98b6e10f25dbc85d071e20c25dac85d17670e244464bb186a6103a5acc4fb0baa2d6205ac2ab016a0ab21a3c347175317744d2c27f0b7a1a0e026843a868f0d542ee8661175e09fc5d482ad055e269413f85bd09b60e1c1a9835107f2103c3418247012a0d1a5d7c27f0bba16ea5d6c24f047a103c2de4bab882e174432087d712321edc4ef4ba98bba198428285090a0213a413f8a3f008e2e9c26d838706a616ec2078621135a00b403382ab14720c944578841116220c445288ab0ba211ba5d3c27f109717742de446b909611aa3c5c78b0ad92e962ee8660961b193433c46c3886619542788559161a192c32786c29747237c305861100f52e8602f84fd02ad27de3268a9d0a51120624089f6973f0ebc1cd4b7196e20df25cec22f01a20d9a5cdc4b70c9e16422c7c58f1542128425b4b998a5e155c2b846d98ef61b6433187e2972f125c2b64ab38af62aca5cac6270b5d2e4e1a1833b1472026c5c8c12d070d2e3e098850309c52e3606783689717065c0cd8574971314bc2ab856c970f131c0678366970b05c40e4816c97071c4c3564b8181aa0d925bfc2250d412df6117859a96f707e40f8809a814b028c052864296f30294050857296ef227444d4b758a0219825b9c501098d27a615782ab005a01b227ac1e30ab627a40aa43e7871a048402f84f5092e2dcc0aa86e50dd61bbc49186b10e1e1e043d58a03089e18f459f8a930cee156c1f34b7383d60ccc0aa86430f021baa48fc26704c6247a5b8c28b02a52dbe0eb813696db086c2d24ae7822a10c427145b18cb6048427a843316da135c327837d15ce16c25b6c65b0f3e1d141be4b6b8a022bbc2718b3d03ae131c291848e851b190c146844e9413195c2de85b904be18845044b6981fa13324f2c5dd13c92d9e2c88a6594ca11125b2c0c903592d8e2ef866096c3196c13589bb088216c25afc5d90cc11e663cc856c96bb188456a4b5b8a56131a5acc4170add2d5e2e9822f05292d5620884ca96a71734314864096a318ac312895a969f00ac01b82ac969b00bc01d82ac9697177c12482aa9693125c2e58778968f17742df46838d060c841fa4b4589762d0e565844e95ef1dcc227443f8f5e10fc25947998f32134a4fcc5c50ca6189c4fc4a578b8a295a4fdc6550c4e27ea44ecaf711392d062d285a30c2210b259fc4970ae525764ae837a967b138c26f81d7018604da59dc7450f652c4e3a1873f0f061ff45894b39908a2c4658885a0966f00e422a842e966b14cc2098a910f171e2c2594b298cc62ca2599c49f09a52cc622285ad124a1daa597c75f018b17ec0624b2d8c4e01cc33f866304512cae24b85790c0210543bc89750b212ca6332895a964f1dd40678988964b1564114880d082a1112591c7fb10021ffc3db87730f02165c22786410436013c19282a8964304042648b1f805e05b258ec53b098d2c6e332867896331f143fe8678919b126c466493b9276) (ReplayFast.packedGroup 6 0x2eac31e86430c560cc459282290eda2c6420a87b70afa16525d5c7e10fae1ce43db83690b26166c068857d18392d9e33386030c4a15ec53f82b90be21ed258cc603046617443ba876d0e721edc1b48a7f0b36034460e414f8ab223bc24b85d10aaa0d7c1aa814f06a61f320a7c27f175204d408a85d1092e13f446f8829048e2cdc154809b009e00bc01580291756170421884db089a13243ba88e70d6e039460c8567029d0d7e2c18829120610f42f08c41026621e419e89a5141d019e46b867300ce13f42e888010ee6125c3d78b3f0296113c20b88e70822079c42885650d2e1dfc07a8353028f041c3e640679632235c45a814710f20d4444d8667022e240c13f833d0ba2125c27e88df10520d4c1aa87cd048e0aa40278067005e00ac014835f0c921954477813501362d9c2e08bab86362cac17b4b678862136c22684c90eda239c48c8b2381ca28d620b84b686bf199c08b8903092e13f441488dd104e231c33c8a870c421704218843b09b61134264876d0ede239c48c87ab01ca2a4438b8b23167d051e46b8b170c0608cc2e8849709fa199c1d5835f167e051c5b3836907ae1cd433e87bb14690d7e1d58603046617443d987a90f561ce43db835f06d2166c47380cf01ba1044484877f10a12d9e45a81dd03ce051c428836912121cd41e7878108060c943214b1991ae174424b84fd11be20a445a8b1910f208cc3018c41120609fc1c3835107ae28e41a9835511360d0c3e686670756019c154803700762b6431085c108622eac33e864716ce164c20b87bd11ce1ebc265852b0ad92eae27e880310021ce43d78369028e2cfa56ccad90cfd2c661a8889b0cce2ea412f827f1206194c3138b1917852ea619e88df10520e1c1a98a3906aa1f3459bc247149d2cae1e68908962f0d4444d4a5b86aa1f32507cc0f055608e43e6497b8292221a42dc5590aae296a412c4290b4d1fe62ed85bc8b1f0e3c4434149985630340a48c28890b2bbc242852311f112162808c3309890afe2808485057e1312242c50116e623e459b84c4829305244bd8c0d128e27ec2b28673104a1fe42c78c3d090a14045e086e380920134271448597c6010c18985cb0c4e194c24b84fd06e203945078a8f184e15e45958417162e276c42d84b716621de4320864d094612142fd83030cf2124c114855d0ace1b8c02d8127089e233c0a74a0f8b96189c24b84fd0f1e1c3c3dd87810c820c946138579082e283a2c7c7f9104a010c4a383130b96189c329897b181a125c27e89fb0aca19cc00788a1114e22c44568579188222dc4378bc11156039420b895710820f542c78325162e1de42fc8ba90f1e1c3c3dd8a0f889e283c2cb4ba993b614ac3384b178fae1f6448c87b70ede2c5c1af458f81ca19045d587d70fb208dc11289190b1e0d7a3fcc97b13f6177c1aa87f906a626b43e340478092011c40a4825928e25ec60689fb178a20941aa87f91751011e5fa8046975327ec4bd8947181a2f144128ba906aa177c5ba85cb092e13f42b286730d3222ac0728c090f8e08f45a047f98d220d4c3fc4bcd87f2303a3fcc5df0ff120965e686270ca60124412838706a22f0c1eb889d18071f143fe874e979b30dc18985cb0c4e194c24b84fd0aca19cc6018bc3115a1f0c3e48bc10f6e1dcc4558b1713d92f164a385cb0c4e194c4bd849713f61e243c7892512a61e045e185b30b5e1de432084310c9617e419286790cf615541eb8353070e0d540248ba909be2f143ce865f181d2f162ef89ad081a16824bdc947092e27ec12f804b04fe09dc21e81490ca6189c2e58bcd0bbe2ea44bd8bc50f121e3c49289530f0216bc3bc864b0bf219e4513855502661f1a5e2cc0d12f627ec5e686730aca251c0258ba917822f8c07285df0292172c13b825f092e13f45e28c098c4e194c127892d0b5e24943ea87790c8217e41928c2d0b5124b6327892d0b491f063e087a692f727ec5e6804b04fe10f44bd4bcd986e05244fd89470096097c6068bcd1807174424b84fd0aca19cc3298627187a2f0c3e187c9124a24643db87730faa1de458b8bc117c12c5e2bc85d101ca105c5478b31089e277c0228485162d2f3660689470ba227ec13f804b04be125c27e85650ce6228440988a71166194c3138ba917862f043e187c9115624643db877301ca105c4f6844f13be2c5e02a8a3f844a163a4d2c38509cd25ee4fd8c0913f6251c5d485df12f61a440a486270ca6269424b8bcd049e0e142d184e70bf227a62aa8ada92f7177c348835506a61fe64d68016864325ec13d833b186200b41554149985e2ea44d2894713f619cc2d585dd04fe28fc5d787f90cc20d542de8621009a136c1c3835306a20c8420781491806019c51c414996ea133c24b84fd027a22c445583f5029202543ec8b1713d12ea64fd8ba9128e30fc4568c45862622ca621c69111e131063018bfd12ea1de261fc691120a30f63488c3b862623c261cc27f0b7926964a385d1134a30de4588c278d2223fa4d2cc0d185604f44d28c26967316e439384570be62ce261ac513087616e439385f30b4230ce2148ade934b251c2e585c313f61fe44d289470b9630ba618c09700da25ea3fcc7f904fe30ba3fcc7f9185f22cc156c691120902d605a806d05591fe65ba89ad06aa2eb43fc4c2d805e0ac2615c38f18192d0e5a184b29853)))) (q (q (ReplayFast.packedGroup 6 0xab4459848111590ab619686550ca60ab2025c5d916be2dd46248c35009616f2240c5d916e90ab615685d916ea310a196c65309022d0c156832d17c61202196c38f065a12042ec8c6909f2237c5a18673167210c434888bf11b1237e072864911bd31a62408b430d2a2f742404bef86ce08bc613432d96861204348832d11fd2d0e24086530ce622cc4558b4311622d665ac88a49687265c2ec88ab01ca0e3c32484f9114a2ce402f84311382237e3ba876d0e72246446f4481871e239c072848110f2298611383670e6a1ac45304a9f8c8e2d0a530c32f14c1120654f8909116a0d741e68bef0436269c30985a705fe00d4240842c97df22d44738909079a31a447a84f901ca0e3c32483670e6e1e445f7852b18de0b8447e4c6f91ce31a447a84f90c9203941c783670e6e1e445f7852b0e6a1eec48486470ba628642c94c6d8ba6164a54fca9f18d723d4634c90916db1a4c45a4b438c06174c5294a9f91ce242407288b5071e0a1c09e835d0c9213e44478b77153e21e45b68bef0f261ce41b3821b134e184c2d385a30822170c46b805f092e2d0a5b6c52b080229b254fc325071e089c4e387350d622982447c65706a2224a38fc71f053920fe22e853b0a79207e44a888f0a8e20fa398c73106cd201647388510a8e2422231c57108c615ca2a2c5570aba08a4402882b0a8e207a29ec8e910a6151429e8a9e88d7151c29d854308d52c4e4788b7311d1237e4e8836708222db2454c8a911bd25662ee895891c7156458948a991c622a2633c9ed12eb25d431e48e38d22238a632c7b717f9318e1e08670952f126c54b4c6187620d923b4c6a90ed131561258c5498bf14245b14a5780da0aa20cdc26b14ad065e0cd81970ae124c61d8893084e72e0c1394c5d819e281a62dc64d022d31665ab822104e5315e5a8877a95e7040c2868af298ab03fc1b742118afa0842629c1530e62281a35dc22706d5018603086bb0d592dc61238b7098a308bc1c48298989f0e244df4c4d871224c2625c11906f921d64f6887498932dd43414c478a0a1a0a622c9e70ba21ee43ec84970c7930fe0e08150987b29fc3524c338712224a618c7fb0cf530b63988150910b19544424bb3976622024a1c5d31286299a615c92512a627e408b8431149530a6515867c983b039441b4c1994be125c40b48d591aa174443248fb915e229462288b888eb11d4245486790ce174c2e688fa90cf21942e2886691ab174c2eb88d4981b14243414c0980ba28525fac1ad036202bc04847f587ba1fd2037c48f012a07340378168947f03945758a3f06cd2fbe07284b497d7034c52e4bd186660cac11446398cca155c33c86390ad92f1634e871104e52f0634888929287189c4a14bb997de224a5d6c4170d4d2eae21484ca973b062c0d74b7181160bfa5b3c72305392d8616082f68dc31b24370812696a308b410f86a0966b08fc1288016826f137c59e81d70022002409b4ad1871208bc2bc865b04d60df439e87410f6e1ac43b88b510b2d1c1e12f8706951f062c2944a4d80d6059a495c4a114991a9e11586a690b713dc59a47f187161fc236ec40710b5102620486dc8c3f0e2449540c181a6030230cc61908ae187a1f3c5d507cd1ad654786b48e9b2aa43a644b989722b425a9c38d16e123162eb88c496a3173c5b04a4d8c9a2932549c5d3152511be27d846e8d4f175c35344d78cb2135a5a6c405183927de32489f6966b174460c4471890e11c2466c48916a1120e24188cc92bb0e2c4ae491f8086247a580c4f7166919a632b8b008a4319a42904229890e08a242dc48710b52d063338bd092af13ec4ab47a1871e1e82424c00b1681129620484a48dbb010436e480590922012363c1e90d8d2cde1c78b9c964b176c5d64b1986562d4a503c389140d2b063348ac08fcf0d643f345b1871a16c2545c33f166d27b62e389ec86ff195c1bf42ef827a0bba406c66515151f76022880c8b1f163c43447cf82121f3a03dc8df00f5188e0258bb8887b11ec3ee404d809a10f221ac4a109461aa43b48451086a188a38fc71f06c5135e2768433093e15e42e384170b2e1ed43de87950ee61e4426b844b096e045402780cf02d92c5e391829494b71f8c3da4a4f919e055209dcb85027502ce059806e93f704842798afe93230c945f545b184d616c24bdca830c8524d620d82370b2d16c62e785b0859f15e42e38592829715644c84149879624d2033c9fb02922c5c0a4897b13f6163c434806711fa052c167489b849e08f452d443b86a6296a167c8ef1052235c21d8313120609fc3fc414b9136199c0a4897b13f6163c434806711fa22d42b28673027a053c48182cf022e09dc40087ff0ee61ebc3c08a4f11ae13f424b85cb167e1de40a585f91536113a527c24f14b5226e0a4858f10d227ec2b2897b116a019c47e855911de04f4339814f059e1554414843d13490b3e1c8867306a60b3a1afc61305fd0b3e1aa88df10521f34127849114720e1c09a809b06be0b3a248c343149d0b3e127833b07de0c8c154802f0b4e17d416786130d2d0d7e127863709220cec2f982a9005e169a0a7c27f0bb60d4c1aa83210b761f345d68635169a17cc2d4406791ba209c46388b511ae125c2e880670aaa1564477835f0b560d4444d859510f20cf40a745958c0608cc2ae85570ba2125c27e83ab16ce) (q (ReplayFast.packedGroup 6 0x2eec21d469590520e1c21d828117760fd60fd81f30135012e101868b0d22012c48686531209012e01082030d161a4402583f5107d012e101889100961a2c348869511ed2996264802f002123de33085dd0b860084486886b107223fc47b88d90cae08bc24b8895106604c447484e30c8a13dc20b843114c922463458691107f20fc486404b80421a2c348869516be012c1fac5091071012e5af85d911220fd40258bb096db2db44284bc9849e08f43e6498d849226325c9c50313392da60b58171025e01ac04d4203840622d2318c63116f5234e2a38b6884072fdc10148d191a213ac27b88d291a3239427888d0969f01940b842038406225a4f2c649082e13dc25948979172195c4464891912e195c32a88908407080c4f288b4816f01a413f8387164e2d3c05b8166935b176c4d649e5804220c445c86530caa22cc4f288ac907717740264835814608a2101c2031169191632385d50c89080e10188b6906704c448342038d1e080a1fac83b0caa20ca101c699040622cc32988b8840720d45c98bc90a1204c433084e30b6e0e1c1a88a7309c22c844d581d907ea123c04b85231776080c07c816d005206c41ea8bcd90ba2f8c5ee88a511622eb44374bc9915a195445c4907971e2c84539483580422f2441a88ed0a1204c402684e291db241c329865511d920d641d865310692f265af85d900962e4c5d8cc0d16712e4e010883080972d7c286804a829f09fc1aa814e96f71a0c2e0414781ea051a5b7c60f00f52db629f854900f52d5630585a6964f09fc2de8c0f14e52c8e1cf82b305ed2ba62ed89b3153f09fc29eca730ff111ae255846b0a7929ce1aa8bb0947310442d04a0f875a214a212c429084a117c009801508192726485810d8d0e2422010c9c9121200844e4890b0d0e283a061c0c30219283e4e488b4920f283c4834a2b84921692507c65911e5272617880211791264627d8b229307150c4d04137826e138a4bfcb6f09bd25e61ea85470ce2247626d84c50c2e10ba454c8a912f123e64548b9291bf22a45bd400d91520032009c8a900250ce64548338802b22a400a488f915228e205bc8a9016d2196454897e813722a404d4863923a0d8a40fc53f13411c7e19587dc8b2b225432e88f0829321041d68b76804300840a48908865b0f5c33f42ad941e21e20a4c02116da05220a7c5db103d052645480210cae224c3298903055a21a413f8355065a23d427c80e50ce604f41ae86490c8e019c45a8351029e2ddc47e83530f9a001c46b8497082e2c8c2e889570f261e3c3c688510e721adc38787bb0f021eac49083670b2a16444e483ab043607742fc8325029221e2196c02116da194c32b86550042239c4498903055a21a413f88ef06aa22d438f80cf01ba21443bf83530f9a001c01d802f065a0aa238fc02111ea1c7c5bb88b50cae224c3298903055a21a41aa867311ce235c09e835d0c8e019c0a788fd0ba2218c1b287370e6a1bb43d787bb0b2a079c4288805079e0d4c33887cd0bf2041c2c884110efd16561ae806709fa240c13f8827118e23740a88b3f022a16545d4887890c709fc1aa83ab075a21e4428833d06a61f345458247020e0aa424e877e8e3f008444744ff82a228ac59f44db898a00e4263432d915225e41fc8135070d011e29d854300f5008632b8021112a008432b84fe8043194c01089050ca6008434888b280430cb41568655004214146238ba710c5008638f827f0bba00841968673027a20fc5d7804704fe0d5434c83210c6a16f426d8353070e2f3422d483f8caa23c238fc021055a21aa010c13d065a00842ee827f0e3e1a44274835d0c9222ac0728baf06aa188440f88af1162229403385d1082e125c59187930f1e1ce4387878106ce113c320821b1321207e5928731935a02d238fcc490b790086156802089ff1a444464481807200d40d8432d8ca630bc1568ba5004221aa15fc5dd0bb22192156c35d055a0afc4d3865511de0cb4255838f11ae120427f88f50e3e201406e873113a91c7e32a832d057e235c477848109fe23d424b84e9055a017c48488fd0ba60d744d388b5071e191c38f8a9f0b2621e42fc83cd0ce11c7e3df87bd0e721dcc1b3844f0a8b033c5aa44818caa0cb415f88d712120ab447e85d306ba269c25588ef071e120429588050a82037447a836709fa079c53944818c8e131426380cf0822260a15fcc0b027a19cc32b832d128e017c15684ab071e159427e8497057e120446f854516d6207c21880dd13aa233c45f4545865a0a1c4a3805f09fa0afc1c782ad092e120446f850111aa1a4447f822f06a22ddc38f88cb0a56125c27e8565095619cc323883f0a7a23e42f48431117e1dd43b6876f0e461edc3d58a5f0b2e15b4199832b082a151246fc32d071e195432b889111e2151c1a8884d16ee1c7e06e81e7075a286a240c28711aa12042808b73098a033c208844f0eea1ce45f744818caa310a15fc6730cae1954143832d128e125c27e8565055a23541c7888d115a22c445b8501045e0afc2958547108203740f38ae8857f0afc5938b72855b12045bb82ad065a12ac1c789090e3e150440288f501ba0eb41b287370dda275446b471f89022ddc15688b5071e235c02f85d711be2d0c43c8227065e1c7a5a1c3cd05c1237e1d583ad10f229dc4284481911e0ab619686550ca6) (ReplayFast.packedGroup 6 0x19ea641c67f0cfa19944664a5d81b229722b4c0ff0ad1320663f89be9293199c3fa89490cf901de27b807698ff1cfc3fe87410ee209ac2e6867500e531ce27b8c7298fb0d5c63b840e98f714b44664c798d062a7263acc75137d31de1e182e10a7e152404582550ac6003263ac6270e7e1ff433f4c738ba601dc20b84970eda1f5c2278641088a017431586270fb931662e9860317fa31620cec4a31441027e29a80e9188e12d437986ad094607a40c08575013e067252ac26b14a931c61178a0701b203ac2588ab30b2d31be18183789643090c12b87cc945b28b41bd4905964222bc48284e9042222344558841116a142460688ad114a1564585888118d2156429a843f10be316a634c3dd18b70d2c44c4b0b914a22ac42e888d148203a4585879308661ce44598a07153a22c2623c0e906ce12d42518b50976303a41b24905920a2c8628688b48e9b125c3a64acd806a10ba482c8af042222d44828bb5110203ec56688b6920b217445b88b5042214244468c0d027a241444080fb159b0f4c54fc34f06de0d343e3825704a22f32482c8a5115a22ac40988a1114e06442748a9f116624145664a9f915a2c8454f4a9d8bb22a72592c571176215b23b4c43118121c22141c769086d084e2de85b904260a0a482c3e307ca156413584330b9e1bf43cd87950e1e1dc43d38c090b661c2454c862d12092b3621989bf159a1bf254ecacf0b7a002c109880888e311c422248f7811623da108c2111171213e008803b09911e0e26b890084231e0c10888b5174a213a514c4eb11cd262e49289530b5e192c08b491d98b61352469c1010f8d218e13f85db164a262a419c1010f99084610888ae8c47192c431421186921a64440885d116a1e0c33085c30c4620cc456855914522d7c45888a50d0613c41a8889911a621040a4891d0cd608420ccc199167d24761aa835309b61f1a108c667092e08bc40988a1114e14ac29d8543172e258c4d087a70f661eac310862b0c4a072c4a987390ede17dc2e08a8706d20acc12f80d501ce0e74108869d02f22d3462386c491a72294458854711a61044353886f123a28ea311c8b50f0619842e1888110ba204c45088a7027a22ac1a8889914522d7c45888a5082e13dc24b80770c461db43d487fb115a113c5438a850ab2017459f856d0a6a1c22514c783109d1f1621889f90f8a1ff45148116909f013447d89eb1159211e4278313108d188e2e1813113d610c43118445070e0d443b583d7113a254c27086671539260e29d8982988f01742274b8183821352599cb811665310e0a483649477151c51d4c3194e627aa585c0e9161507be61881ee986b08ec12587a483df07bc04d4c3180d607d40b346758c9619d42d7478391721e0c45788b3116a1424456831311492fde3828c3097df244c1b24bb1814e1c22520c53501d229025d4c66706a2226224cc1e909312cce5a88362920b15c4231852d0e011bf62ac8b32895f123c2734077882e1edc48c822f0b2e12bc03b857b0afa1bf2257c4170f6e246425789da8f070d243c1484b81de03fc3e647838f0622d413f8c0d10951e0e48288b511021e0c28684e9117222b445788ab114a2ce64208559093e03a429a84b50f1a1eac5cb47838a1a30343c18b2190ba22bc45588a5116e0f544378a2f175a22c23c1c8b90f0622ba580c8030e720d8a3c1c8810a1a3034456885d153e22da21fc49f0ff6200448c8783087d2a7e455849f0ab2229440988a109d2125c2eb8b01145e22c411784170f1614ac29686710bf231144f3862b0f6a1ef43dc87950f5e1f643408b3f036e1d32517c5d91671279607680f9002d26ae07680f90f49241628488b491ef06cc01e85490855224611d824b0f9922160108885111520fe02781668eef04c42818b8f1642103a34ac27f135a2a7a323c61705fd191643d83cb10a514f62fc86131146190a139c04304e50c561fa8281062902de13f80b70a790b9e13f8386840710a43bb407f84fe23e2025c60500fe0b9a010c04b040600844818653139100860258203021a0082246c27f11f20aba23ac069002102e621482550b4d0086025820300421a4c484402180961a5c0258021106e242c32a88ef0d2a235c28188e709d223d432b88930262080c41484970c8a1234323888f07f60fe421d806502ce00e40188037017211d42d34647809623d401088371216195c449865511de04c41018829070e10ec14085b709ce15544d583f50042012c41b86571126195447781310406192441f856d0f52246425a80cf01d2059c4288029079e06a2322c04b0406125c01088370cae224c32a88ef02620d7432388fd082e174432283fb11221ef42c885970c06269c43c886904fe2ea2448c6490ee61e4422784b7009e033c0b34645809623f401088370cae224c32a88ef0262080c1ae8387087609fc43489a70c8a1ef43c889e513c620fc0fb8850891b195c449865511de123432b88930caa23bc0988387112209fc434448d826220a444783fb08760e0403285bb02ce123401c85a09123195c449865511de04c4414838705020fd432b88930caa23bc098843b0bae125c41f88910f1e0c9c192832f08060f3443c48918c9212cc25a8411019e28bc2d2483f8a5614d442883cf01f206cc01481668d2b012c1018021106e242c32b88930caa23bc098869507f6))) (q (q (ReplayFast.packedGroup 6 0x5e4241819309ee22920c9c53512c615d40f4819304521ab425d841f0d4107d6003806f116a08442748509181a22b4452855903ea22041df8a95113214d4634843f10bd07d64528b39114a0f0c1ea889910de0f7447d85dd145e22c430188da800f01bc2448881009213a4003404980de22d45d2804911f622b2024c06f116a2e94459862710262284108866116c622942e188b1092e319c2bc8c410bf618044378049108214d407489e310b61e243c7878d124a1e043d586330c8220d463d404980de2e944598b63116215e433085c3114a1d0440a88131142229c02481f511321f1c33383dd041201cc3fd87b715720dfa003c06f116a122444082110a12303445688a50ab2127c47d84970bba28bc45884170f1614ac33885f911b60f7444c88d30a6a21bc420835906ae001c3e348d3846629e4622400781f2234c0b0800691b7156424b85d114f22b62024c6611076138c09780490e820d5c0fa845911b507d612381f4800f03e400349058c16168a47bc20b04e1234e034824711ed1da607584210e8624f425d419d81b206723a1c0eb15d512261a6834f18aa1f1a0f7c34d10960dbc1a78890807b30d41b74007848e01a4045803d000e07bc47b442b81b22afa0f7c1ef08560cdc4e744878912121c33f4211842222323a0c12b0cc21bfe41d84e28c8f09e42de437f8e0a24d452341f587aa2d8c03480f901162e140b8803d03ea026c19b8647085505a619b8b6080df22bc34c837f116a241403788ad02d2220408184c711f62d7c337884f06dd05a603788b510ba0844446837f120a05a41ee889906ae1bfc07888d28dff0d5c3a088b1098e132429d85430dfe26823a0c2030e8505a65da899d115a2174446876902d203c408087c706ae22640a4885f10061ce430f8741116105a642e8bb5133a22b426384c902d214ec2a188b1134208bc37f889902922c0442f46ff86ae1bfa3b4c8ad137e22ca3adc55909e22e5a0b4cbb510ba22345168741116501be1bf88b504222234482816907ba226403780f102021d361ab87c680df21745b984c90a76150c4d0835700de22c437fc6ff0e870d643e346ff882200ec01a88a50ac61a9c437406f840601bc3e3416990ba0844482837f116a1bfc5d98881133a22340b480cf01e204043e3835711320524333853d0e5e187c1b588b10436089c43786130e8505a642e8211120a0dfc45a86ff176622044ce888d16e614ec2a189a102d222640a486670a7a1cbc30f88b10406182c037835b042e1d0e4228a2d116501be095806f148514f6491895318520dea0b4cb730a76150c4d082110dfe2ecc440899d108205a43978357126221bc26483590a7a1f1a0b4c4c904222234491837b022a0d5c2708359091e1f1c0e6802f02d11d06341871e8dff1b8c0818b73099219bc1b7834f00760d34206453d806a00ec2b1437f8d3222ac29e88ad0ab222d41bf8211111a0f7444c834b110221745d983e307ca04f437f88b30e8222c442e85d3115622b427588131142229c4528683092e105c03b8b0b0eda1ea4227875b167d1d061088c788e3f176410987270c16211237fc4eb0ab2204c45088a704d617343e0872f0f121e9c3da87d513162904548852b0a5a210463883c3116219c417085f911460ed229ec8b506fe084444683dd11320d2c440885d17660f8c1f289050a7a155433b8a43114a155c2aa88ab1132217444688131142229c27b85d7092e1d04459871f1162176454e843114721eb437f87350f1e027c4208c7d10de228c1138b0f06ce1f843ec80eb01b21c8c3b782951812247a3a0c5d709ee226440988a1114e16ac135804d09ca0454568837d11621cf43a087430df6244c48c87810f5e2c3c04f88a310820d5c63b87c68a7b22ac45a837f042222341ee88990696220442e8bb307c60f9440988a1114e04f429e88b3114a13dc2eb8a9f0a5614d4299852d10820f0c33885f90e9a1f5c3ec87df00ee1dbc3d788b1167e1da454e4a9f9156217440988a1114e13dc2eb849718f61ea43d6807718e622c229ec26b0a7a22924c5c7a70f121cbc2b68b250936311c35647c18c4e262a29ec5cd0c4e125c3e0852b0a6a21041e186710bf214f463388b08a7b0b8429e886f11461f841138b168f83125c27b862712c631ec32587c086ff0dfc34c4a2d990231d21bfc8b511562174108888d120a2a7c5168881190e15542ac88ad148619841a585c311320dfc4598b5f179a0f441a685690f8d0dfe2aa826b0c4e31fc3a7837f0ffe04543b884e5086216ca643c53506962264333867d10021ebc4528c7b89ee2e5a4dfc9af10061d144df4c738bb22a742188a38953f22d44208a2d110203ec54a8a9e945b084448288b5145a321c45288ab09ee2ed442e888d102622844538c75092e22cc63988b10bb22a742188a390e821ffc1bc87070cfd31ce24b85d709ee01dc20b873d0eda1ea43fd844f06f62e5c548867f00ba06dc63d4a2d914a22ac27b8559115a15545da885d111a204c45088a71902125c459871f1162176454e843114721d045164a398bae1c3c3c084450a7a28e2516ca2d11191c7e24b85d709ee15642ae8077082e31cc3b6844506661c7a643c8b50422223442e88ab176a229427b88131142229c63a85d7167e22cc3d387a91246254c03b83790cfe22c412f86210bb216ea642c8cd1652) (ReplayFast.packedGroup 6 0x2d643f888b11082052c44c83dd150a0f8435686df024d052e1e1814a8ca322bc21188ab1062039427c88350f52194442e89af084620c445a80e5090222c41b387370f221ae2240c3a9042222641d5886f04920b8440f86748423177c1ac83570f8e08441278675090219c2328c8ab1062039445784f9084620d4373821d16b222c43288761108119461d488ab1062039441a87fb0dce204c453865111320f7454283e106ce1ab439b86df0f222fac5628127824e29d40a946519062039441a871b1312052e1ac883109761044328867505c2052a328c81516aa2bd40a5c8a30103297c4524063800e22bc211814b106222ac27c80e5116a0204352852b0a6a14cc29688410512018c44c89210e5e1cdc4a986ed157d018e42e86a50a6a2104295821b01ca0f0c1ab86710bf212044588225046e08cc437884d0c1e26843288af100c5194632884838906200a031c23310de08dc112853510820f0c27c80e510262284453864d0cc60d944e8899109261cd42c686bd0d521e0405d87c7011626fc0ee8a1b141a018a144c227182e0a22352c0e517de1ea43fd8a470f26120e39c8920810322d445780070846052c455883107520204295828910ba120c44c8667075621bc17088b1044a08dc32887fb123221743338225046e19443fd87b70a5a14cc27c88131142229c550858b15661c1425685910ba222922c5cab90b1610aa328c4f901ca204c45088a70cf6217c33e8625111a159c249895d02321aa2241c8af010214d4420852d0a6614ac1d4821b1026228445383910ce20d5c24088b1044a08dc11983b30ea61d5435086a50946198c2bd862517ed0a26117822714e222c2040c8af000e108c41884f910262284453828910ba020444c866707560eb432887890f1a248c0e589530f562a1c542867b10be19f4312888d0aae120c4d18379023215d410581eb02f91946437885d043613e407284bb08221944360c8b10d73276c45246518bbe2f52040c007106222bc211828910ba13e407288131142229c3ab87890f261e344a986b70f56020442081e71732055c2ba890f003a126c24b88db00c6198c34d86b881031e441c883a9115e086c40988a1114e001c418819106ae241433885f9090222c41128237046621bc1d9884d0c1e1d4c3aa875913421a8436080810a32128c22886630af61942040c78d0f561e3c27c8495083a15d436b81eb010112062ef860b0c2226840c583590f8e12042d24905843619d440f88b1046621bc2b1835901161f1a40fc5df12091d5e0038831115e108c144885d09f2039425d8beb0822009440f88010f5e1d5c4d7c84103ce24462ba849711491d5e1c888131142064448888b1044a08cc3ab49118436280240fc4f9096a193425d80730cf6217c52388b30c4222343d388a51246105c1bc88b104be2542144c21b09f2039440988a7045e089c458886f0c2621144598289153612ea33ac549103d0a2631385cd0f121e4c3c7892512a61adc3c089af00e619fc10e864b0cea15744998289161d108e418835d00cd052e455814b08451fc6376876193aa2292211c8af000e20c407289b70e6e1ebc39789530f22291c29a88410a6614ac27c87170e6a1eec37688a1114e2afc44c83c30ce20d5c3b0886f06a222343f8811d08451d864578007106203944db87370f5e1cbc4a98791148e14d442083d50a561cd43dd867105c217e4458870d93ce22920a5c8ab0296217445a8a390e5e1cdc39a87391246254c37687910f5e1eec54f888d000e20c41bd811d115e03945238535108214cc29584f90e2e0ea445088a7157e226433883570e1a108e48888b10da218444d0818b13ee14a44e88555084619f43b086630d35244648888a48847204c45088b10da218444d0818b06b214a43e385550032320c21181eb167d2afe40988a10cce19f446d856702ae016c452470d90de21041d488a1114e0e4433883b3109a0b84307875511622684352818b0cc615ec4fb870c953f254c5d4885e948f13e438b88131142229c25a864d0cfa19ec2ae862b0c4a120c452857503d612e251cc007106203941b3485f8cf601cc3108baf1165052e455885f0295236e33d88db0cf9052e0038831115e204c446814b117f02f4452485f800e20c445784f901ca0d4444c83670e5e1cdc4a986ed0ee62a1c542874f10be08743ee88bf114925c643783a91142229c29585350a660b841d988b10eaa174c61e46b596f20552254c4a90fc5000e27c86b50006049c2ac897108c6108a516c4a30fc526264c48792944f183c16382f8939f31dc22d49bf8a7e2e724c5c77b0c4a1b6a49ec41d097524c629984950ae923ee2ee827f0555236e2ae88cc91a72fbc3d4484d8a92211e30b8670906b244c1b34741803a0394117805900be087c35a46478cca155c33e4007800e22e2244c0d915e210aa21fc5dd0c8d107e02e891e800f001c45742118c16289a003c699000e01bc10888ad116a256447d437f8bb61692108c00700de140c02488b483eb183c1e082c70ac60be419f808e83d3211c426404980922bbc2718b6303ae123c0c9c4550a762b92003c699000e22aa024c83b0cc1001e45a806f0422229c4508813000e0ea40fa8049174a220445983bf07a22a54313889910de199c1ee807310061fec400874712321ebc4d4839b056a0adc15c817502ee)) (q (ReplayFast.packedGroup 6 0x4da461cb750aaa20ec577413796ea2d8c41d8136917f09245aa48918c2e2dba430cc2d06c91cce3998b3e90bf08f415544ff89fa13fa42bc23716fd12c6299852d09621f3a107cabd0399082e107820b0b2502be0d880af035921361a48886906708cc4f3481f8a6624f2225ca4f089520360728a208fe306e461f4461918e209c46e807b08c2256a3e7c40b0b2d1f0615b89a888f707744eb421188f608423d0cb110b450de6118836a84df0de41bd826f04da270a3c2c4f312991d8609084f30ec102fe06880bf02a11d8e3338175173d1d864718a028eaf0d5c3ab436181ba0d823abc359081d1b8e371854706ae1c1a3a9c10b01ee1f32242c6e309091d062e585cd10c10a2632b82888e63008400147078e0e131a01fc045007e1132396c9531246199c61489a28e4b2cd443d470d8216005a383c4c509b603d420646fd8a0204da378c50115c51b861b7834d0f9d1b7e0788832883f00ec206405780ae107a36bc101169d1b3e284850f110a001a360c8f1026220e235eca49100d06de0db837a84cf248c13383788cb3248c0de837a83eb158c01881f483df21a441b81ef110d10d62ed898c81b7127c21a402781b6009a08fc4f3023d192632b86588b17196c2c544eb89d629022c4c4eb0b1110d632484348d7300845354487890e321229ec0210a7901de2ea8076804f106c01344f58b96319a08fc11f09e91a961f18a108ceb194c3e041f588ae07d232cc3dd1291012628080488817102c55940b78bb602da328c24f149116662e28c408b17172452a45898caa1bf20cdc653033516161e08a2689db196439644ad8bb628aa240c53f14ed10260fd8a4c880b00841bd439580420de21c9c47b159903be07f80ef002d0e462ef824d0e610c2657389f8846b13b44ee414b954e2a9203cc85301e6052a02ac05f0535009e03c823500aa009c53142bd80560aa215dc251047e1f32122c89110d108ee15d82450476092c3b342bb90ae094411f87848513248c4a987f50e0e19ea121c2430b45052e0a58852842300d4216420592da21420e6c0410dc1052e08280168267125c4ab4127881610142cc88c28007000c34c406389f2039438b8beb18ad000e0018063000e22bc21188ab106213e407288b5024e04cc420814903ce14d45f78204826722641ee842307be0f840a5885d0cce0f5c41888ab09f2204c45088a7026622c4119886f07aa073429585330a5a19c42fc8289122608441c98920851314b42998237044a217444684f901ca204c45088a70dce1fec15d8151051204542048789070e1f8c13f896e857707ac2b388cd0cf10a263eb86e7046e089427c80e502a2055c20489d11322163449780a30769084611b82250cce24642c586a11566262a0e6c233046e08941f083df0cce13e407288131142229c35c87890f261e3c48c87390f0208140f586c5066a1a7425187e3124216142c48395101a0ed2099c19111320f7444684f901ca1204490872f0e6e072c4a987910f5e04cc108414b915620c427c80e51026229c0a588410292310c0f38a1b0e6e1e443a0414b845e22c410d822710de184c42288b30b9a20c445584f901ca0a24295867516aa104425d878f114a1c3c5024127915e108c41888ab09f2204c45088a70722049c42081e70a6a052c0e688b1044a08dc1198205122613e407289190e2e12d425d8beb147e1934327841d0d421c943bd86250db60c2415e41cd90ba14d40f384f901ca08140e68bee840b1ea448841cd8bbe0ec44c6886e8297210445588af103a2292093c391115e108c41888ab09f2039440988a1114e06441e18359024e21740a58357116224143e38225046e08cc338886f0c1e185c1a8808b1342223428c89bf07ca0f8c0ee8a8f039a081404e86c513861bc434e815102fe128c36786e6824f20541178227051222c4437867506ae273a029c6171341000e0318007115e108c455883109f20394093852b0a6a210445a84ad136e1cbc39a89530f76000c42e805311320f74446813311621c342fc8603182e19c2099c3531132199c34a88b3009a189c08b8ad50aaa159c4568a1b0266013c3e389a51369014e1e1814b0d4a22c2001c007106222ac4578423095a26dc39a87bb0e6e1ebc3c886ed024e14b4295806309f2039440988a1114e087415d8899003e0f741ef83e103ba1b3436286ad0f42286c0a887630dbe014c00185d314dd12b64558007115e108c09388b50a6a2104295883101ca0ea4256885d0902194445846a590620394328c6710bf20d9c39a87bb0e1912b645588af024e14b42998063000e108c41884f901ca229c32888b10ba615bc25686a51132199c1ef83e106ce1cbc39b87e30dda1e442bd821d01051a960038831115e13e42e9856f084614b407288131142229c1c888350dce1c6c3eb821d15260d9c39a87bb12e229bc197871115323162328c3a91156049c29582bb11320eac53842bb915e001c211883101ca204c1a88367111a02ac45f4127915e018c0038423115620c427c80e5106a22d43d487fb0ca226dc397873703961e44093885d135e0644108889902961b02108c4f917d612ec25a88131142229c54283e1114a125c20c857503d61b1425c86f10d3a0aec495414b87860842093c007106203944578423136e1cdc3c88ac509f22fac41a87fb0e361b9c40988a7043a) (ReplayFast.packedGroup 6 0x197c393450781ba2bfa257c9eb0262141c257497f92fe138a186c68b0f8d07260e4830c937f274c186428985120c3247dcc21061910d621a830c8b5723ec186437f86fe0c3221fc43f061907a62d581e890c7218c186421384260c324dbcc79061926c6517830c935b2a74186407f80fe0c324a8c95106191a5634a830c829f053c1864991964e0c32476c5ab11d90b9e173830c862b0c54186498995d20c32256c4ad06191236246830c816f02dc1864985935a0c324b7cb7b061925664ac830c92db2e9418648678b56219a3fcc7f906192026404830c868f0d1c186495f94120c32393c7270619255e5a3830c929b2d7c186494994f60c32495cacf06192116422830c864f0c9c186492794a20c3248ec9b106190a06140830c84fb09f418645b78b6e0c3213cc279061918be317830c84ff09fc18645e38b56178a2dac5b5061917662ec830c8bb7176c18645dd8bba0c3218cc5ab06310a162d582848b83170418645bf8b7e0c322ddc5bb061916f62de830c8b7316e418646378b5618da2f0c5ab0bc101362d5804c8bcb16ac2f24903871a314a416c3ad17611ad60f586b490530384575400f801e20b4348882891ef126c199864291c72a8c10e89cd0fba22ea179c02105e5078624b8b890eb6156429b85730932078446681430c8122ce11e898482c30fd40b0897c915f062c5fa41cf835a100c0e788a890bf23340a1863e85e71a14348800684bb0bcc019825c8ec701a45fd46cb84ee217a35ec503098d12a601084a886c313f402f836084cf0f8c13346a78cce257a0efc11d03be0542269c6bd06dd092e125810b06dd133629a89fe861b30bc481428387c21d8a0a2c6d1085226e4006411b81fa1b2a040c565004202044c488b681030a1c5db86030ba6046c52987bf0e46089c418832f0101046e2b286030ba60cbc1438bb71062089c45a88b702361c6439787a70f6a255c14e83670b3622e439880cf12da0514208892a82371e541978287176e20c4113811b0e6a1ac4040411b8af215f43278287176e20c41138021102622841b380cf01c225b40728685115622e45b984c1115a1334279855908221a9c26a84d302360a0a049c12101ca00843c4879312461e5439c86b714060df4518836702a605443f8830d16a60074050892f012610cc38a828a8fc7008433387e290e704ac27148158cce0e6c4d4817502ee21ca3f3cbbb177904ee00884c9001204ea276c4ed124e0b3a3b7ca0f11111c7e029886e88bf117c00a800d00261034262428b851623da378c6550f2a254c48e44c18aca19cc39888a5132222b418988b30d0620c440a865f0d321bc445887270c16168421484bd09822b7c3f3898d11311bc62b2867313221a0c32f88a5115a1a6441880030e8a1adc39c842309d21c7c3b786f10bf219c44b683668edf0ea41b1471f862622cc21188310042204c453822f044a217461c888d0ec204841f283e306fa208c4a646f1862622cc2ac80210de21744010864b0c9a0d9c2c987b50f7a1e543d784d5027e2cfa378c5d1092e29e456d442388462fa22d9c62904d216ca242c05d06660a6a037c68f0d0a19842ec85df090a1bc442e871f00de1a0a378c8a5129222e445788b3009a0c4c5b588ac83a31c8c0e84485915e22e445288b3009a0c4c24288ac8dc70f74396420f8cce2ac2037c8af114a252441884fd1172140402f806f06e2195c1c6896f16d6226421889c10eea1dbc35b87ab041e21043718698841f27540f380cf16b627ca037c501111a01bc45885d9090a1a6453984db085219ac2d0406f911a252441888a500be22bc27e8501099e160c378843113821dd43b787390d6e1c8c3d5820f00de2202107c83100be175c14384fd114e08bc5db8b3711c62e1c19583330a56083c0a9896d116d0a561138294936b1a3c3428730935f159434c49a1901e01524b7c3dd0aca0dc409e8b6b0a0210c44b749918a021414398482380b607ac0aa45cf81ba27ea029c60f00a5038e071882280ab173c02a498193020da2398c73111710bbe1778ac910b9252644b8948931b22345618ad305de2172037c8b70d0a0a1c44b883106922b24037413b805e04ea4c3c3330656256a44bc987116e1a140038349112d06fe1f0839b037e19f24c5c23307560d8a4c4c685000d01be34788b9112e01bc41888af10ba262c4c488ac931720c445c88af112e22345b58501069610c45bb88a507ba25ba4c4c8b9111a25c65618c5a92df1cb43b588ba92db039406e88ab0a8e21024aec67b038a19e24abc2f1116925365c1827086170f7c1cc830b0cf524de39c83688b23115422e861a857f248c1358936828719e433f83051651000e27985590caa133c3d9879f114a1a0c3ad849706262cfc45981e303d6050c00184d48287200c3df877510262284326864f0a3a19e431088cd08ce11b40a1844f0b22017c15f85b88287170c2dc40038ab21ecc27988a5167e079c420831311661d6c2958497099e1a0c2b286550eea04840a1888d0ce62e9c1a4835310ba22042eb8003089e1044265810701ea1f1a4a4c0070042220249ec9f3114924ae5b984cd115a13a42ac8b3f1149244643c869110dd04ee09d816c8c6322c4437822b10b9072613e86308273072409c490587d222da0e1c1c30809238e117829c91b70d544d984588c1b18342d141378a02))))) (q (q (q (ReplayFast.packedGroup 6 0x132444288d11216214446b8b7711ce23bc33385590a6a125c4b14571831a0e9a253cb510d59048e253812309a9029e05387090ae113663e98838814f029c2b8419786ce065c1b1437584be0dd426c85be944f07843848b3e94470efc57c40a7814e15b250ac33d0bbe092417c82ab06322112509c02106f927664ec890c942303e4076878690c70d4c1aa8786816f02dc094886292ab1de44aa874e941f072c04049c382ee05e447047a38d0616e229cc5390d361e8a4dac4230d05266e04a8a0e931b040c4c3ca6502e1149e293848e930702ac1b34979844e0e3c197895a8e0f0374383495b94be284c45d493d815a0aa2499c3c906dd0b16162860f05f124be35086ac923f0e341ed49178e62220234bc06710390206040869683cb02040f24061810201820f0c08103c109ce04082728127020404940c58102031247ac081130d050e04081428963020425848e18102245a3e7c0810f9d09be040826e80af020402b40638102018a0e6c081039923760408b2888170204205470981021c2204fc081013d036e04080da91a7020451f433581020cd236cc0810db1229e0408b4c8927020424948a181022f6a1f3c08107cd21be0408b2c90c3020448f44a58102129225cc0810971217e04089329067020455043b581020ed21ecc08107b11b4e04086d29047020454c48158102256a409c08114dd020e04080828d37020434d470181021c02228c08108a11b3604086cc8d93020436446c581021b123bdc0810ef51ab604086ac82fb02040be47db8102270a3b0c081125d1d3660e88e68e631a444da46298c5222aa396c4fb01d20d7424b806711a61332393ca85150e125c222844f00ba1f7216dc4970c4e2d2416d8640868b02641a2471f865e2c141b54707871e0cbc1138b050d7518a634888e6865318a419486408d4f1ebc4f946999552217a34bc3af102909be32d826e8d27195c39640938716024a1b0c38f06c11a3e34587268617199c18541bf8cce06fa0dbc38b10c101de0dc81b680a7014c03b43c388aa0f0a133c65704cd1a3632e87608cb3195c32c41c189fa07022e7c38f162916ce1c585ce823707dc08d45778b9a16ca242c5d70909159627e88228abf180c419420f8cae083a2a8c6570d4d153e1c589208a9b159434b45118aca144228bc5650a2d07fe2b281fe8a9715942a845418aca153228ac5650a95144e2b285148a1f1594289448b8aca122a100c5650401123e2b2848e8a1715942a741fd83fa23d2282c57711e913fe2af88f48983150447a44818a1e23d2231c68d11e9108e28288f48783142c47a42f38d2623d2144c47d15f9014e02988dc83eb187c534858a82931a3c179408181022382001c68f0005020646e8691114d014e470888311ba23842b280038d221a140014049825e076a001c0030d31001e1ee82888007014c47a88b9116a008400384230e6220c40248b770006151c0a4850113361c1c06783650e5e0d4c04041498a8e13040a480cf098d05264568423106207d41b24003884622e4418884101ba079c0a4850107822294456888d0626000c1a386b7174221720a4c83103ce037421188a1102622e41b287370dda1ebc23181491159118e01080dd06ca1cbc4a98a870e6e1ebc0f3866709e6156456a8a1b1732118c5bc88cc829320c427f88a48103199c446898d07ba14f445640498042001c47a88b508461cc445c883106b20d5c1a887c7111a020442080dd0782012426d886f1306183c0a443c18a0222b400186b713f502062a384c10e0d01260108007106223d402988b9116a108c398806f11620204119885d0782012445643c181ba0dac0fac7390005052639883c1147607d2029c8b50042001c47a87311172014c1d583b116ee21042a384c106ae1c1a029c8f5117222d43988021000e21bc0298149090213044bc41498e6221bc38f8a3a80a721bc1d48731116a22e4010800711ea05240fa80530a76130426d87ec83eb1cc463185430a76260c3ed81f50b0a0bec01983590e9907d645a873111ea008400388b9098201bc4588c63130614ac418884103ce037421181f506ce1cdc3d7893c887b0d6420641f5843608bc2b1885d016210f40fa84c88fe31fc45ec433f936230344a64337867e0cdc04d415f87ea09ec0af897c941f04b43f34a0d869e040c286836f069a107c264419f82f2067a504c94d181a26b24f3cb0313cd23d65ee88f4940b107c60a48158f822052501c66f080528061f1862b14460e520f2c15702a607944e145318fea268c13881190a611a7e1d68362873f03ac07480d911921a7c1cf4295865e0a524ffc3ad06d126f663287c28dff27cc57d88ba8383016c50a40a38a021bfc5ba406184d60e24010837d189e07044de8c51060a028c030416187ea28dc43287f2801f003c0b041cf801e073a4fcc00f15e5107e007841e91b7003c46d4707801e1c1a3f2c00f0fc901fe007807e87eb003c1fa49f7801e2da218ac00f06291236007848c816f003c05b48a9801e22a247cc00f11f1237e00788de93bb003c56f49d3801e2bd23f6c00f0fd90ce60078338881b003c2064459801e116222dc00f08b5114e0078452911f003c4474865801e219204dc00f013520561d7881493a330c40988bba939f0e241b248af8bb2169235dc3b10d750f0e1e188ae9383157454485708e4f) (q (ReplayFast.packedGroup 6 0x10ec5bb8c0f140a170c46b8037111e17845e482a90b4e013c05783ab121219b4343840305e6242c0ee8067143d02be434814106aa0d4c21d8a050052303c2f08bc90b4e21e43098908806f0d445bb843b028e2a2c24888fd10f2086c2bc841707562602013c34910d222d40a0802903d220dc48480af070e009c1aa83530876030c09a8a05006e280c2a381ff0981030e1aa83870272100c50182f3079e144c0614027906e02bc4438909013a12ac41b8827118e235c0a388fd0af2171c1a88b7708762a2c248803b10f2086c01b83ab0a56280c02388050d0e07742f480dd12160da44c080270e6e10541ef83e10d66067c40a414786aa10ec5e48490815f242404082f2804f03742bc82330b8e0da40138a0f0e5d020644383e916ee0fcc4858667111e0f5c48484ab00ce053440187fb0e721d1c3db808110f20f340df83ad10a220140fc8089036602bc0a3817304722c8a0dfc39b02e602bc42880dd06c902be1e6854703f2301a040c3e916ee0fcc4858667111e02741eb89090956209c46383ab17fa0e6c47e81730102214440283cf03f206bc05780ad1166051a040c3ab01ba0de4040414f8ce61532061c4db0186131a0a6c3d707e61d3c485414191ae00a40f48869116a22a41f88349110e05341c381350281053619e887911520a9421d838512120134343890b04ba23bc27184e709fe125c28b8599136623f20a0c8ef12121a1c12e890a805322d443481e9106e00a443c88d7029e053447e8619063606fc1a8827f069210ec0a080370076305201bc43b099600dc15e41bf84fe22a419d83f1070e04d44b786871389053643481e9029e23f418d8381069200a443c814f106e242413f8887037e0e1c08a835116ee0eac1598671079e1a1c1fe82f30552214448581e700ce013c0a642b386a205061598140870321a40f4814f11fa0c6c014887906a220dc1a4835306aa10ec20f803709962724159cb7711fa242429584ab05661304402873703ce1a9a0dfc35116ee0fcc485888f013a0f5c47e888700420eac48482b3037e1cba159c8871316019c17941bf8cce072c4a9839907360c2c0df867b0cfa0acc15c81730c42155428f8a170bee118218dc1e910d200a443c835116ee2134473823307561d3448d855e805309fc19e843b048e0aa4014831b16560bfa18dc383111e10ec19e827f048e0aa424e8837121210ec19e827f048e0aa4014802b009e0e1c08a835306920e042ed88fd11ae170c1a883cd0c1e2244179868708060bdc4dc84fd12160774168831b11ce019c2e084170862112a1c1c27f151610ea1c0c33d13210a9e27580e9131d0a7e3d4891909d507f62fe881483d321a400788b482df05e40ba881482c7077459f41598c2602e2096c3f507f60c8a03fc3f11721003e03f8691001e236203fc8d7001f01fc007813112fa0a7c1fa816f02ce14241c0400f80fe003c0f48129025a22a40ac816308be2f240fe87cd0bc2264a0fec45f03d204a403f8bc911fa23bc09688a90436003c12388790bc2180c607825f09d905660f4807f0436003c153838303fa05642468b63109e1a2c231448d854e0e0c0f48159025201fc10d800f11de0d4c21d841f049e132424688fc854f01fc01682a70cc210ea246c4d711cd0e0e03f8171006e07a409688a90252003c22f87cd0706264a22fc45f0545118e3488c3b11e61e0c475445f8d16003c3488c3b121910ce22d845908a6152c22f43838f9a08f42f041e992fa0fd414f816f03d201fc4be83f5053e059c1c0c037087507a6274829f0a1a07a4240429f80fe0a7c035888f070d07a64be83f502ce1a2c00781e911ca0c4c47541e986a62764007838303d214d447680cf070210cc2ac8b088707284418989aa83d307a442a438180fe00dc06387a485cf24a446b42a397fe02da12ec31305e5057e1a88b7682bb235c18988ee816f0bcc484407f80fe02dc15482b102be0e141c0840302de059c32f81fb02ba169c336890882bb197c2f0800e816f01fc1a88349001e22a447c81f3025a0a940b380b70d1607ec2d2815c83f700e44ee415d819e221c19e88fd10f207245bb40b7915207cc03f812d02ce033c47c82a5067a0d441a4800f016e040407c80390b4a07ec329815c83f7222c44f890110fa07261d58c1282bb0d244b288f904be0cf40ae8c2711f90576007862706a22f0c2bc87cb0f861ce43db8bfd101621c4436883d10ee199c1d68ab90e0a0da42508857018a21d205bc8f9054a097c19e835306aa0d2400789dd0f621d9c43185a50042189c3ce89bd178501fe03f82a311f101fe0af835506a601a403f87870d1610ea03fc35506a601a43ae800f00fe1e944e88509087501fe31385cb0d862ffc21d400f84fe01fc00785ab055201a421d400f80fe003c1538990801f0d2400781fb012a0d541a980b702620b9c0b383f3006e29cc22c84ae816f0d4c1aa800f03f6025c13f896f016e0fcc1c1863502ce00dc22d40b784fe25bc1aa8353083e003c0fd8097091a177405b807f05ce100c12e8a3702ba05c401b845b08a618d4245846282bb05742828511091611cc265400f891a177403f827f111e0d241aa835305ce107c0968131013625bc0e48621001e10ec01b8171110a2422444c88910f6157c474488585e6280c2658510801f04c424685dd06a207f40fb8159001e) (ReplayFast.packedGroup 6 0x23bc17389d087e70fb42b8403584aa169c01a803687e32b4c1f4c34b16ed090617988b4802b095c5634013848204e2006c015001a004c20743a987920d341a7884b16420dba1a3c3a9027108d64078b0e816308ac2ea832f092e02c2088c8d9092e133c341843f0ab219cc27881110b2a225414384ab093e26c447f85d1082e1e2c295853510a60d1c48c87b7046a033c1f883f303ee2d941f443f38956143c0b643f1878e0f2c44443e983ee13c40b3804f00d2113c00b876b12a62fc41f0c35916ed0d1e29a885309e21e5c3b6868109b2113c08a81f713ca20fa088c11107be0d1a088c11107bf1a2c5ff890d06262362088c5dd02220ff44c8411184fe17741a8889d001e20e41e9868b06922ffc19e83f9080216f4486896700ce13cc602838706aa312408888e90a56127c40643d98af2185408b43d38bba26421e6c0e50ab2127c32a84f90d1a04843e9809301560f944cc879b12820d9c25b8a8d11a61c5c0f587810ffa163434c4249849204e2142c99305090f0e41d8b7487530ea445b43b9912e20c21d4c3c5069a2ffc1d4834f166a0d3c255836f0dc20ee21d4c3c5069a142c1a785ed07510ee608584bf08650ea622984590a290e5e2ad8b80870b0f744d442658b0209945ca4383885227721c0c5f30b710df62ef833d095a0924158802f10110de650a813886bf079c06f84cd15ae0542191c65707ca21841be431b877204e2167c2cf05e3123c22a852315c90b3e04a81f303ae1f9a15ec40d0b490ace1a7834d17c90a86348885284f70f3409c42778af2105c20e80da84bb1d7c06242078bfe181c38041c9839215d20e7c5571635072628d8572836b14b425941898966128c25088e082db24244b6886a82d70ebc3338b9f0f82270a0a3c3d9072902ce0b580b302d9051619882068237001c46b8945000f001c314402797c6239a003c007028a009c3488147030a151c08d8869186603f421d8035099506161ae858f106d051e143814700520d740bfcb2f106d051e1e785471726046c0fb80fd001e06b4064840902ce01a43f58090804f0f3c2a38691004d05162a38145110204241e9825c828b001c1ae8145106222d417888b900ce220a0a2c8b50a1a2672003c007079e0f4c13d412780062202003c2770d22001a04bc3930995001e0038096816b13f441b40b18c06205c52f40978a8e009e44381c90369001e13b817f000e009c4a5406d84fa0aa2013c6910d0e151c3f480270da205145fa877f084a16741e181890fca01b45c9811b0d06024404b863506a62ddc058825f121623bc18985be8163242c44988ef0ab21922036c5470fd2009c0a28bf50da21dfc21281890fca06141e1813900da06cc048809701620d4c34383f7080501b62a386d10d221fa43bf8425163a144c0a2859f0b3a1a1c0e781f9080201b415880b5086221a44bc8836816b051c4a784e6804f16442a381390c36132c2f985f50d221a1c2a38411072610bc0d981b1023600240f888df07f610040e7818f06460d44263825f129e125c274851309ce10c4026892711aa11143ba8723052a21a2003c2770d2203d408387cd04ee05fc09c8127000e0d5c5bb4007820e03f4067835d0d0e0eac47e890b016a125c4a585f9054221a4013889307ba255413c80068543089c197897b06d5001e33385db12a2001c31087d50c7902d62e188fd0bae172c4348279047a02d2093c20901fa1a1c1ab8b770ba2262c39a87810f761cbc4a981cb124608cc2c18603024e0a84167841b075600841ae8827121620dc18584970c860cbc013853111250a96014889284ef09dc13dc27b11010a86119859a84f7000c45a42778a8e042412ec4cb0dc200ec4a584790b3e10ba11dc667000d05fe179817e836b0424265417f910622d2060c28712660d3c11d40bf91c2114406086f7072e02fc0da817e838f078c1f281c683ff0f74333839b104215420e3c11d0cb215740e341e9940e15145be41d38a0613820e7c1d30a4d0726084834d06de0d3c20f41bf80b61f6a0cfc7130d59006e00d802305310446201800f039e22a40888031150105662348465089d05362f387a2828f132c0a289dc828307ac3ed4139922221ea086c5d90b4102be0988503120d02061a7834d048a1d4c1b74029869222d40868027921621a40f48029028222d401380af11ce20dc4848139079a0bcc04084030876221c0f4883710d2009c13d88b511be214406e82f300ce00a40a080af11ce097c1a88b77075a051c0ac88fc828f2f4c5348364827309ec05789090c6e242c473883705e6020409c83cf11be100a09cc35110f2221c428883701ba02bc4738627004209dc13d8b770596199c0e488fd027205342fc866b028e170c2ce88d7009a131424b851313d226920a6c6710bee011a0a3c8db174504e605788e70cda04e41508825087504e644d85a2815f24240af8687110e09ec12f890b015e0f7c1f088d705e6242c25588370626013428b88ef027204d4271413992160c4c477804d092e172c27c86670c4e008441388c70136027436684df0aaa045c4b18adb0ffe124c3b885eb0b5d02be41b88d70b96242c44382f3092e02bc4aa83a9075a0eac21d85f910a22dc443c40c3849224f401b40af80ce120c3a74037879a0d7a013c349004e221c0f4874d11ce21a445a8141005220dc1aa835106a6))) (q (q (ReplayFast.packedGroup 6 0x111421887fb0fae1ea4010813b020614244f5413b892e113c02e813d06a22ddc3938a85150e04ea0a4c0530eda174c27b8417092e113c02e84450f521cf41c481490c56189403b86cd0fba124c3ad40778042070c03b8b3e82930e24029876d0ba613dc20b8497089e1fec3eb873d045e00846228b0f039e17ec300828f11ea0f941ca413b8ab2289a07ec13d07722ffc07e80ff0c0623c428488d9092e2eb40b681178c4e13d207ec13d077203fc04fc4cf11b2040c5d6811110d501ce039809f0d2200440398509090212ac4ec88ff02060cfa04fc8970d9d01ce039869100e600442558897122d01ce45b88ff17fe276400884ab067e189c026865311b2232c415813d09ee125c18988f118be138c43581150d82225413580fd12ce0e241ed82bf142619a437c87190e5e1e243d387d50e7e192c2bf8b190ffa01cc08b81cf07ca027c23040fd84d6189c2e580ff065e2c3c3ea8a4b0ce9004609e8be30022259c1dc8a0d079203f44fc88fe820730ec46c40fd8b0604f41dc850d0a9900465f182f10b06052400888b70a1a07dc07e8986802305244ec894717c614340818287116e2ffc1788583059e00841ae813d054200445bb876f0276133c27086c1112a0e2430f86e30e5d04ee3338497116e232c41585d5045e160c010850d11e21a0c61d84f106f6187c4ff8895019e261c2ac81dd07ea15cc14087a712a62d742e040118542251c5f1850d020627640a488b717fe232c41582f10baa008400888f106f604ec1a888948277160c1b88a07019e04ea1bdc4f103ab1cbc39b873512a604b63d7878103c100460a4894717c614340818287116e2ffc24b82f10b060b3c2ea8b7509c22bbc09783510bc604542da85b7112a00441d881d480230e242c1802106720c6c096840307ae21941bd86d70e7a00444898c5c83ab075422542f197c614341788691128e2f8c286810305e22ffc4ec88ff129a0c4c02688f110e627ac1018017112a0d5c1c4851e87bf09ac08d82950e36244c62642f1916e01bc45841d595063132064c0c9074e0754570401b8712006a081cbe302060bc40a488b685e31a4443589590a1a2ffc1ef88f118be028c1e1812f05e1040e286813d12ce0ee45068103079221ac5b1847507fe05c2096c3f5058204b22a6ca0d07fe26321e1c3c315dd149e07e82a08a470f1415041e583be07140f280a50ec10c160f580a502ad046e1d8811b0541012e197822700950c0e5bb822f0d3d0a861508850838b071431f8303060a0e52251ca01066a190a210c689078226d44d843d1929a1a3c1c0884486c313f43748156868f089c0f383b106c10ace39e87f48037172400d4285850a0aba06bc4a301ae12d2129c2530796169a11fc349112903fe11f83b901fe0aca186c34d179d03fe11f830d01fe265211fc3d1047e0c341a78347020a302c210884102662292210c3d1181608fc186834f068e002c3488947026601e21e8c34f068e08fc61b830d00720944005813d0b4a169c1e58522847f08fc5f142a1854221021a3c13d061a08fc087834d17ca2fca186c30d01a60d341b78251069e2f9213bc42104ed0c361a6830d04a22f1a0c4ca7f0b36277c2cb8601096215f40c4430d86de0f4445b423f847e0f4406988b6847f08fc2938685068d08fe18684cb069e08fc1b7454b93e62b5c5d0430d81ee042c293834d0619149e2a5852707a20d345e3810b04a20dba2a5c6910a4f149c1a787248a8b079c3c28ad713f5149e1a6852701a60d3c386836e8a4f26bc605452390720d0403c451f87b62dda23ecbff116d0df617783b8847f08fc20f413988f211f42624035806a04e2169c37d0271030e0618138800f0b4c003411b85a6046a01bc0370271146e4238138858b0b1409c40b9817204e21a2c2d30689142e2b48138866f0cdc09c416182c204e2282c2d30c6105a60b4813889ff224409c44ed917e04e226dc60d02710aee15d813889b3318c09c4435886a04e226bc585027113065a58138897f274c09c44b785a6228a257c7f302710ce619c8138895b289409c449d8ac604e224ac99f027112464b581388113022409c4087810e04e2176c2ed02710bae175813885d30ba409c42c7858e04e2246c2d30c39121630781388117022c09c42c3858604e21eac3d502710cf619e813884b70b4c12d425985a60962048c2d301210b3616982cc85970b4c1654215842a04e217ec2fd02710bee17d8138811b023409c44838c2e04e217cc2f902710bfe17f81388797184c09c4247848e04e211cc239027108fe11f813884a3094409c425584aa04e21e2c3cb0271034e1e28138817f034c4b9402581ca193433184b7151a009405f431198062f4a187c09903e627da160c2c10271071618783110729070e0e281c285ef0bdc09c44658d361f4430444638cc62ab2030cb1f0165006e135858b045e1f2c39c87450e46281c00d806088c32c3c2428bd108bf1c24498425d84ba10e2229c691106d0f461e8813888a327d441b444b8c06206a219cb43027107b624b86c9045220543858b3f171207b2129c25302710b861708138872f23fc2ef886a860f190c183863c84d317343138497093612543ca892512a6073c21986750cfe19e4134864b0c9a198c46e85ad0e020e5c57644338b9a189c24b849b092a15642ae885f0afe08a436e857687ef) (ReplayFast.packedGroup 6 0x16e42f9868e85ab027c48442cf81160d5c1ac8016859b061c00b42cb8986306a140c3dd02dd081e48a8362801b00342e0417996ee0eac4b3400b80160d6a04cc45d01320b341f9417785020b2a030c8ef0a0604c403084c880a30f74333872f0e6e1cd40e587bb070a2e7c3e082cf056a05dc0ba8179114e166c30382d50f9e081c02886c6877308cc07489e10762263a0f7c967079207ba103c6c5102a081c55a40558d2201521cac089035d0ba60d782e9074d0e461be88b48703149c35e437d80aa22da1bac5d907020432184c627041e200c3ff87450ee20c244d1436d92a61e5401081210ab213cc1b684d50c422c321b6c795124604842ac868d06ea284a139c4fd00be08bc2e980dd03ce173c4f7854b0dce1bbc29b87b70f5629fc5e88b3e83af199c27e805f045e00841b3872f0e6e1cd44a986ed0ee61ac43f88a8502a6087445d829909a209cc2be87e2832714045b984c5019e10444fe412783ce152a037c4c9109e0e4c24e4055824e296402a88ab0772064c0378501078222944568683062617642de834b0692097c44c8b411119064e52c80551156220c45281d7062622b428081930bc619820ebc883077229640eb88ad069222341be897083af0ee444188a5116203fc02a88ab0a0225b40eb885c85df2c7422541d781620d24177419380aa22ac4528313115a0f0c05181d70326112a15fc6f10dc9080627181d70895043e4ba859a80c7039448c80631069041607986e512a62572079c4fb00be2adc4eb408d811a0bfa02ac0551102000c45b405581e6043c15f8055020a03cc44b84ab040222dc1b6824d0cda26fa1b6c897116e0efc3378a6c857f041402a8421129904160798105021f2a5445b4105916222941c883b881e70d2415f836d07720afc02a8897095604142ee834d01e60d3c0878651116222941c8c133132d041607f8391116214141dc82ef10ba03fc25b810487230afc02a84ab0bb2168c457847918350afe1b783b906920bbc07f821b17f2217425b834f069a1f1c12b88b1020b180c4f388a481e7041407987c680ab2fa445280ff00aa22c430189ed0f721f645a4899680ab0ee41a482ef111a015445288970956177c126839109a6097c4cb849708c22a54511837b16761fd202ac85d069222941dc80ff096e189c2e5804d111a0bbc13585b100aa22b438c871d124a254c15f87d9072a0454587864b08461aac27242438bb216f42dc892b063e0f7c2f9824283cb03740f242a189fa238a0c8c1910a81043e0c8810e84030644100408f8322023a0d4c1a9054106be0d782a0835706ac15041b183620a820d6c1ad05410f561ea82a083e307c4150408981120a82045c08b0541021604282a081f303e41504107820e0a82082c105054107e60fc82a083ef07dc150447d8a8e0a821ddc3bb05410f3e1e782a0878f0f1c15040ed81da0a8207ac0f5054103ce07982a081f703ec150408d811a0a82239c5490541062e0c582a0834f069c150418383060a820d2c1a50541061e0c382a088c319cc4d7444b8ce6123a1ffc6730c6d0f7e339863487b31a1c4ec416f875e05ba06dc64f01b50f361c583cc87a30e241ef42698ca609a21bbc65307b10dd61bb8374878b0f8c6374161867a0582059c009016500d61e5803486bf13e41af40c3867a030a049c4ef0125010e29a804280970ec402543b58bb20f421ccc5d3089509963298264836b12840da43958cb624fa1bdc4f90999048e32e812281c713ec0714321801e0c8215dc0ff05750ae607f82b885df0bbc45a43378c1617da059c0f101650a0e2a1851a837f06dc0df8a1a848f039c06a88e0848b1a1c5ef89d883db0fd428186df13ed068e122836e812b14d427b870701d20ec41978227004227fc39787370e6a072c4a98ac10f5e1ca43c0828306160ed454b804b0bfa07b2021c0df03ce068a020c0410086284c4084087812a0cdc043824705fd0cfe0cf8270837b11cc2454125837a049219dc2c70bed001e06e80e5000e0a82178c967165e0d92173c4eb13c60b9a15cc8b501a6142c56341b383660a82128c7f50fde20b210cc94711ad030629f82a0805709441e480c1005600c4248833d04320bda085c3dd0d2503de07b810b0f490ade15b82b911c10b3e2bd85ff0b2505be1cc8b9f056a05ba147c41311c1082619d840281430284384401180221a2c45b8685002105b634480108277008432b887e82530cdc12382f68227091c0b4410982120a8207ec68b13b102ce09480b2813f1a2c0084073882e0da44c087370c9e1e4451a4011802212ac03987310d22225c4b3407393b211f400880730226027c4358bad11b1027e07e88b7013e05b207ec0fd12ce08cc3018627188a2362089c9d9116e232c415847d002201cc07e8967004204ec14785790b8a189c16786611076236408184f7092e105c27a88730bf217ec3008113009e01a422780170ed61db4104895312321edc0e7842b04eb24d44704113867a003c01084ab0226091c154825f06322f0c17c87c30c8a24644f14113867a003c00b8239092a0c6413a82f907ea27dc1e28112859f1424081428f916e070e088816d91e214244b6413b90d6232c415847d13b2004403980fd12ce236402987c3027622540cd8148827711f44ec801100e603f44b3882b119621ac46c80530eda174c20b84f7092e)) (q (ReplayFast.packedGroup 6 0x108c10c84170b8e15e41c8802d067a020415c8967054a24242f0849700d603a429a89e310b61e3c02787bb127501ae13d800f067a07dc2018285009e01ac22788650ed62ddc4a982448103086427b802680f327fc3fb820e80c3014446b403d8fea2a1419f402d805a0e445ff80f7007a020411f403d899200f401683910846259c03c84ab013e018424b83990fb2045c41c80670161045e211822b0992046c103806708a103de01e802d0722027c030830d08460e340584079805a00f42118be3175a251a01ec391005a2ffc0a289f1005a13241c884230c0601e408b85d1007a1a4411f403d8722045c24b809f06e2195c09b8683007a1a441a5883911e22ddc2ac866716822b6c12f862112ad00f608b831302060f241a6834f01ee00f208bc8d907920d341a7824b0eb901e60168be3128e13240a289f1005a0e442118497022e25b4348811111e2142441c8133078e0d3403c41178846180c08b84c8828b00b41c88bff005a05144b384c9084605ac040886b11b2225424b8599033f177413f8c490b7905ae264802d0722051404f896700a2108c119860306e2020441588cb10d6236441c8be7092e13f42cc896d0bba1404478855906da048434686e50e5e1e9c3da86b507c60f941b388290b261ab40688842828b00b41c88bff12ce018404084230992125c2cc8391005a01441198603119623a44358111082e157c62284f70f7a1ee431586250ee61e443d787d9088a06d40a2854081030e44348802c80c3251c01640518846174400188d8805b0e4448482f300c2259c4bb84c9072201844b3842311ae0efc028822b0c06125c19786430fae1edc2cd841b082a1f544a981cb050e209c46380fb005a0d2c0b58b7680c3108c30188d7092e0efc028832f0992190c3eb87b70fc21ce43ec87d5050e179c11581c5121212ac08d894318da313410386af0c96193c4498185019e01842ac84f1129101460e289090722020417988d7092e13241528869038a242425583bf104e231c211860312ce08cc08d8599033e20dc277805116ee07842cd859314fe105420d864b0c9e15f42a1853f0ab213c41b9852f0816091c22f812286e713c42648559084608cc32b85270eb61e9c3d58795040e0dcc26a454386ae1b7a0f0c2a50992195c43488d7077e209c46387b50f7e1ef43dc89530e721ebc3ec8369019e14fc27881e080a3108c46b849709921664152823310d207141df8827118e199c02889ff07ba033c07380d50a7e0a4429388030a5e14dc3a382708a7f0e4403688ee8a4f0a444b0875a833f108c24b84c90b3208cc32b860300ce13f41b182070c461cbc39b87350f561f643fe89230dda1eec0a2830700ee166c2c988a1083615f40cf869c89df0714484847d07220f3c41b83b983ee149c04bc0970365071647388d70722108c48481c5175a0bca0e2c90907220bcc47388d70722108c0e2835d034604cc0f741c591ce235c27b8497099213bc2118417077e231c1c8860312ce0714119855f106e31143de87b9077207dc310862b0c4a1dcc3c887af0fb2111422781b5028a10c4027853f0a22133c2a0c4390fba1d942ae8a910e0114fe434817101da09e42e044ef89920e4448484230c06235c47389ed0f721f645a482f281030f240404453829e132218fc31f07bd0c36229883880f301e45f6830c83470f1c1a68205069e068a182c09f1329071647384f9027a259c3a68827118e132403384230466180c152802909de1cbc39b87351246254c37687910f761e0438b8593060a0714409864b11411496001886a8a3f0d4c07643af82561f320b5c3af07ba0e140b5820e84e30ebc15b838482d717bc0b5419f989604641388565033d146e31686da8a1b097c03f41098e02208a069c0d30212142e1b782bb869e0aea282c1a5074d13ee08387cc88eb148c19c818306b2022c0d4402b81fe27c41a5802b158d04fe08a813f0e6507260a881190fb61a84182849b039203121fac83911b2017c27e8423140e240c39b81210ee623c445d84310df9096e13585790ba608bc5038a450e5e1cd449287bb0b1618ec63640ab89f217142bc83670e6e1cd405587910f76207c38b8a7f0d721dea07dc83711ae0e3460c402d878e07dc07d834b06de0d3412d802d0066059c0d981a90a4a272a036c503109e11d41878171115201b41fa43f383e20fca277c96702fe1d341b344eb88ea213c15844e5813e0a92268c90907b20e42266cc2510d1132618e839083df07bc484431d87b203f44844285863a0a12261c6a9092503e61ac845a81db03e407687cc896f144c57244a78fba1d7c062830681d7105c27b87930f7e06d4062885700e603ac0c4408b81161f3217fc2ff05f20224045831914ad0e1e60883868943108c2bc88670b25127613b84ba8127209c47789671126024c473449190d2259c38388d6827304e4572448f81a60202240c0ff057220da22fc9370f3d03ce4668b0e817f13e402f80f3017a02fc25342e983060ba21cac3d7111e027422f8486824b191c092408d89060232176c18b072a06bc432828f85da0e9a071c4f901ca00843ea87d712a6246441a81cf14ba12ec0718223051d024e072809288f3015c14e409381262b12230c1f70366059c0d480c11395108e61b88fc87e707e404d43c185f60be4019808e877f23f42e888d68757) (ReplayFast.packedGroup 6 0x3a40758535095600044d38837118e13241c88423014e0d445bb8667075a27fc153872f0e6e1cd42e988ef0f2a2b043c887bb0262204c4ed82e70eca30ac18a80a0814f00b4240896700ff03ac2558001118e224c413813680a712ac016848112ce03ac0008827118e108c03f805311ad028641b84c901d60fdc21b858880ff03ac255800108461324016848112ce04e461985d306a22ddc0108827118e1db43eb87fb150e0284296853300fe13dc20b8497089e0a4c02e80f280ff20dc01684ab072212044b380eb000204e461981f7028a03ac05085330a5a242441b802d099212ac1c8848112ce000409c8c3306a22ddc01087fb150e2a143eb87a90e36108c2e981f7134e09ec41388c7072a100c19283390d7e01fc40a825f052e0fdc2ac8b78814300b426484ab0902259c0758001027230cc1a88b7700421fec5438a850f521db421185d3104e029c27b8417092e15d4050844e827320dc255839103ee03ac000802d0902269c4b3890904f6209c46384230272224c1a88b770ba60524296853302d6244c3db874306ce0364258416b804203ac264871b0ff62a14543816b08060f5c447809d090d05ae0168423064a0ce42868b56829303ac25580010846132409c88930ba600b41a88b770cce12044b38021104e231c46b84f7082e125c029876d0f521fec22789c10aea2a1402e8708814f20dc255839103ee03ac053814594520fda053c837005a13241c8835116ee12044b3802101d61fec5438a850f5207dc41380a70ab20fda09cc0eb095600044638827005a12044b3813791ae045e07584c90846014c0a487c30335044622980ea818b148c17483388153108c11284c910ae1a7447080c50c4a118c35f863d0152208a07bc02d098a04e41c982fc81eb022444740eb85460e4206dc0f5020e005a055c0ff091d023607a84fa8103131c0fd84c480e728f4022c20109bd00ae27e805b03d628cc0e040018722133400084c9072200b4211833d005603fc4b380450bba000c41588cb11d220e427c806701ca23640288111082e125c0998081089e1114027843905620abc3b2821b04be09fc3a88073106a225415983b2810303943ba80eb0ed9011601580010846015447488390aa600b407f896710720394264806709f2232c4158627084617141c8833d0a46236420b849709ea18042fd8081112a022c0af84f90042132421180f7150e2a14022408b80b607ac08b4081892e108c264862709ea17e407284f9005a0dc404080ab05fe086c0b5402b89920e44016833d0002108c463882711ce0a940148909106e13e401588d7082e174409981a312ce05fc07283cd11de036c295852d0a6603dc09b8b770116086c039816b076618940a2408b84f6023426b808a82d7108c2e8802d00e631141d985fb028b1d642494137892e195c543820f0aa223342b3805b022f055c467844e81ef039440187fb01d71ce448c87b711a62e6a06dc4c908460f3407284970ba2105c27c8657005a276c42d87890f261e3c3c6805b1246254c0e3870f0f021eac25184450c720972058c3590f9900ae4738001106e13e401482a5104e231c2648391005a108c2e286270056105c24b813309ea068c2fd896702fe039404084930eb202ac1d982f109121ce407540ab89920f74058408188461324313849709ea17ec30084170b8a15e427c86570976216c3c4879300b624944a981c70c6601160e78814805713244848627005a0e4413d8001106e0a944738827118e0cf421180450102259c015845708ba12140c88670810314d406f81e70b8a13e41c580ab0ed2089404040458992189c41b84f9005a242413d8029054a209c46384230346259c0bf80e5079a02ac477821b046e0894046804516ee135c5b6808b80f6062c29484d90ac20bb40fc83fb010f026c16083a6810314d404088bd09761c5c41982770f96249435b87450faa0792040c5c50af21e243c9878f0f1a249435b87810f5618cc0e440458992189c21185c50af2195c333820f008a1fec3ff85330e0a1dc406d40458992189c21185c50af2195c333820f0ff61ffc48c87050ee21272000c391099a009c02284c9072200b415c89670002000c0e140018846086420b8045010200b415c89670992231c1528909077e125c000853513c61e3c3c6870f0f021eac2228a970eb62e242ba856d087206ec2534001892e13241c883bf005a09ec2118417067a07dc20183d701162ddc000866711de144414880871002013c57b408b83ee0d5c43283eb01da02240b081bd03650006016833d04f607dc20183d7092e13241df8827118e108c20b82b912ce00845bb808b009e113c3b5876d0396254c48c87b7150e15443238463150a10ac07b8001044a062207bc42b0992199c0168423073e207c4ef823711c1022e0fb827b00d603b40b384610256022a043c1f702e203b4035c279092901160138219009a108c2e3857909920e44040802d0572259c010841700d6125c31384f5166218042fd8045080e1a4427281030a1221cc043853513c61e243c689250f5618cc54b82290ad9021e26486270846125c27a85f9005a0cf415c89670a4607dc20183d701622ddc4328089010e12b400b40b1884615e420b80210b8e132431384971662101c02284f50bf618043338311041e09b43fd89190f6e2ae40da827480d7)))) (q (q (ReplayFast.packedGroup 6 0x12042478893071a01841ed83e880c300b407f8893090213241c8848f01d601841f888ee80c303ac1c8802d01fe224c240848f071a00340f388d709fa017c03086e50ed61e9c4ea8155117610c409f406186962ddc01680ff09920e4424782870bce12041c6823a80b31324211850302621f145c74051801e140c05983530eed00361c8800d118e1a44465400d805a148c07584c9084603cc028800d014e11f41a4809712ce019c0108691104e00a42e989a700b228645eb89430f6a1efc1958333124a254c39c8265150e20a459b892e80b300b4028800d0d22029c1a480290846174c23e882712ce008404b84c90cce03cc075806706e204f400080c50bf213fc28c8353011a131c4dc841116fa1ed43df87b912a61ce439187d9150e2a144148b3700b223dc34e86ad0afa12a4267851280830224447400d80a203cc0068bc1071a13240758051001a00b405380970cce11f407985230846195c1ee86a500c2259c33885f900fe248c0e589530432010455187f51346191c231808304c604640be407f8e5e1ed406c4061814e00b4069400d80a22f040798051014e00b404b8061018a17e426480eb0156019c4b3807f001a000c413407f89920f7407584230e9e2554401849b0e721d14414826e801b00b402880a7012e13241ee80f301d602ac0338061018a121424185f912ce108c09d8219092e0034397876b0f4e1ed43ea8829060e0294401874500fd029626480eb092e18f43128643060e13f4000802d150e191c09b83350a7202942338c1e801b03ac24b84fd09920f74333802d0846248c0e5895315461fd44d18a850aa2083c323846304be04642aa8621001a285c0b98aaf041a232401e88a701c2022a030c02d0156259c21185d100c10316028802d014e11f42918670812f11f42918b7700aa13641ab84ff011a0bb40c583fb051e06c203fc7f5041614c2028c423005a045c00088e9069224244b380f30042014404b886b045e174c26480eb00ce20ac09e852311b213f402f849700fe020c60c832506560d4444e8667018a14040c9846b00e617a421886ff117607740f1876b0eea1db420181cb12a61ce43db83d7166e0884323817c818b108c2e9802d0a4603ac26488f10a4e1d6c1eb87b303a2052203fc0eb092e03cc08b8909000223a41a489670042014404b886b00be13f4211822f0ba61324033882b0c0217ec1a8889d0cce01fc4788501032601cc218895b0c762f444b1407f81d6125c01084c9084615643ad89630f6618ec03f4097899203ac00088e9012e067c44e88d90206189c33384fd092e308c1e140518846045c1a4890912ce20ac07584c9018a014443585d3045e034425087b50f721f643bc856b04d103462118117000223a41a4890912ce0314028886b045e174c295802101e61324075806710560dc446c84fd00be125c0418c1906560d4444e8667032623c41a981d701b60344070811f0c9e132c636841115b9047e0758423023e1b1434e857d14b60882028c021099203ac00088e9012e227402888d90cce125c0cf86270206230c56d40c58a56108c0168117000223a41a4890912ce03cc26480eb00ce17e423685fb0a7219942ab851d027221ac062889d06ee108c11785d300421324075882b000223a41b888d909fa017c24b819311e2075c08f80d101c2051452f829906560ccc31d8bc502862aec3fd4149880607c41c341458846132438c87210fc61dcc2c3844e818b2414062413988461324016833d06ee0f4a09bc0eb005a15d4183864303d60cd401f8818818b148c16781330366031406d82c305f5022604482148253089442b86a30db1045e079813d01d600b42648423022e04e40558967112a24244358be7026e025c44e8ac311e214041844097805a0cf429182cf095a036c04b81f103f20fec04d82c102260b341d34097805a0cf429184ad012e100c0d4846b07da061c1d1812908b504de484886b099203ac01680ab12ce25b42ee88d909d2140462488f1087e1564561836d01b62ddc3d38163026d04e60798117084600b448480ff12ce08bc26480eb112a0e3409c866707ba2b0c47885010a7a1cbc3b58b8700e610c445d88d882732254016890901d620ac291800108462ddc09c813703ba07c40fc813310ca026c2fc82c1074e069c58983e711b104e601680ff12ce225409e80eb019e0fd209bc02d059e148c0d4818306720e8420141338a4607c40fc833910ca026c160850505f503ce050845101e6029a08bc00111d103ce23e802d0a460ee206cc5d303d1029e00080268107108c2e980eb066623dc02e87e100ff1c8c50e40598e221b1402c83330295014e06c8366800303ac25580010846174c264802d00a603fc4b3822f00420e44348882b1196029c27c80e5071e15bc20e807f06ce1cbc39b873512a61bb43c887bb010501fe0af807e814f0e44182805281430b5441c4083950a2a1c10e871714fe205203fc39100a61a44016805301fe259c07584ab000220ac4658895022e2362029c0eb0846014c03f813311ad01fe02980eb09560004143807f0692163c4b380eb0956000421185d300fe014c27c813d09920084117874d0ade20d420e86e70ff608741a88b7714fa2a141b387370e6a1e443dd871714fe020a03fc02d0722242413d807f12ce0d34102850a80a700b4240896700a6) (q (ReplayFast.packedGroup 6 0x67e1dd818b035d06661a4837d01ee312407e8189004e0662000c3830001066e1ba8000802b00540004199848600020cbc337000106565d58000832710840004191931200020c4c3b50001061e129800082fb0954000417189da00020b5c2490001000e001839682cb1304000416385a600020b0c4bf0001057e1e5800082b710d40004157875200020aac379000100d601a8000817302e4000415180061192009c013000104360868000829b10cc000414b85c20002061c0c3000105265e48000806f00dc00041458ec600020a1c289000104fe5048000827726b40004139930a000209bc5db000104b64df80008253134c0004121923a000208fc7f90001045e3658000822720240004111908a0002087c9b7000103de2ec800081e70dfc00040eb915e0002073cc5f0001038626d800081b71e8400040d996420002069c807000103465aa80008193080c00040c5884a000205ac92d000102ce412800081572e8c00040a98ca20002053c849000102964b4800081471b4400040a1864e000204bc9b3000102263058000810708f4000407f849e0002037c257000101b6213800080d7184400040618852000202cc5a1000101562d3800080a316a4000402d8bbe0002013c24d0001006e34a8000801b00042ed89b3049a0d3c1a682bc8007160c000c3910002231c34888cb00030004013839100a200b4001801b050e13241a48967001a03ac211882700aa20dc0c2806c80ab132431380eb104e108c00d85c90692259c117800d06a22ddc33383ad00b223bc2ac8ad506ee200c3fd87ff0e721edc3b8836914ce29fc13280e70c021292016c391005a014634883910142108c26480030692259c00d800d01d60e3c415827311b100b621184c90722000c1a48967003608bc1438021001a03ac413802d106e0d445bb83ad00a223bc2e9855911ae13c402a836900c220043d781990eb5018647784c90cce03ac56a86210299015607584f1001a0754264402d904e000c21184c90692259c00d800d01d60e3c036401b8052006c02a80eb09920134081850100e6011422a8ae480370e44014819f1849000e00080270006225402a88928007000c03089670722006c04f802d0d2200341c484231072037412d402d87221a441c880a10722027c035886b11e2028c1e184dd0df9006e21180030af201844b384c9001a03ac413802d071208bc2e4825b0336189c06e87cb0f861f240fa801b0e461edc3d784971376165c2218b8a805b000c264839101d600b4434833d022209ec037883711ae178418988ef0a0613ac36f80f104720ab41628319008e03da037c4230006132408885c50c4e03ac413806112ce04ec006813d03ce0e2c06e806b00de2ddc46b80b500fe1b9439787a70faa141c5df83671732243c5a48119044a17ec470406f801a259c06e84c9075a083c3fb82f080d71324075800d09e615642d98121057d000e030896700d6224c001889480d701844b3839100d601bc3488391013e0034075883901ba0fd2037c06112ce01ac1c484c9027600340758423011220dc037830316ee1cbc33383dd1246254c20282910cfa0454477855503a501be044883700d6108c264806112ce04ec48485d301d6209c1178389001a01bc477855911ae13c404b89530106033c5038737025a1cd204bc00d01d61cbc3d38196810703ac278802d0992242424b85590846174c413822f12a6020c3ad87a90f5a025c3db8781008e19ac53f833b0c4219fc0e7863d0c820f9430088f4812f1ea43db87b30e7200b421184d90bf20362041c92301d6125c01684c90846174c1178389001a14ac29b852f09b217e404184cb08222df408787bd119a1ebc03b406f805a0e4413d82830a060d5c57286df00de011a044c4c900c2259c413806b07120034075842300db09cc46b406b80c2259c1c88097099201844b3800d01122ddc1ee83ad0cce03ac4348909014a20dc03588ef0ab22fc440188010e8e1ebc1cd82190a4e13c40ca8b3e80d700b4264839104f60cf4075850300da1b7c0358239058a05940ad8047095e138457281d908aa112a052c4c901d601844b3813b001a02245bb83dd075a199c0f3838b01ba2b0c1b288ef0e5e1cdc29e89230396254c376821909d21fd41858385177e08340df408980c2259c1c88089012f027c02a88390716132400680eb10d617745ba88f10b660db43724089872200b418d800d01d621a4484833d06ae0a0c04488370dbe14fc24584cf012e26e427f807b058e032420483c0812f0e44016831b072610bc0898160811313241c8802d063601844b38909050603ac006813d0716037404488ef0a8a14ac25b4089801a01844b380dd071603ac0f384c9027624244138423099e08641df84fd092e01fc372872f0f4e1f540a8815703be2efc1b3890f1732046402d8225119a23842fd863c80ff03ac2648391005a125c00680dd0716079c434833d104e248c03f89f306c21ecc3d6805b0e72071c3c083670946086c2fc84d7008e136203fc953124603ac24b84fd001a03741c581e70992108c016852b0a6e14bc26c85f900fe1b9c37586ef12261e043d5882906ce18f459f80a90cee0464202407f924603ac24b84fd001a03741c581e70992108c000802d02a2055c0ef8bbf0232016c20584a30fc21ce4094836680c313241c8802d01fe) (ReplayFast.packedGroup 6 0x34401981a903060e9422581970c4216d4317864109ce026c3ea87e1022a02744918739080a014c191403b80320ef433880c1012607dc2eb8389092e000410881a90306112c01d8053074a065c31085b50c5e1904273809b0faa045404e89230646101201dc4cf09ee195c39787371246254c3b987910f5e01dc01d4099885a0964068403180d602ac06080308127024c3384089877a000409b80890ce202ac1ac814901a6029c0a2809911510226335809280bb235c022800112ce242445a889311ce209c41b817f0e9a01ec02e8869044e260c05e407b87621cb202ec13700ba2db4044809280bb0ef4000867101560d640c581490fda03cc01c8211036100c61de80a300f6062c0cf81ad00621fb2022c00112ce242445a889311ce231c0af815b029a09ec434852b0712235c27b85d7092e024c0228b7707ba199c29388ef0162004410d801302fa03143e685550aba02ec09584e7086201740748251106a015c3b6844c80bb004c0be87cd018e09ec0a68b6d03ee0172062cb9712c21542058c3dd0cce149c1c486a511ce13dc4638827106e1d3402f80bd0a9620bc116821f028101160008967112624240ad88690712235c45a814d0a56239c022881d106e02c4477829f0eb502c613d815f0022004c0be80b08127000402cc05908ee036a022c001121222d40a6815f16da11cc1ab81330676036c2da804501da11d401a80f8808b22d40a680c10a5620dc28b8045012501c60d681b302e601c43be40af82861452056c40f042502961b7806f002d025e052834d069e02a4206408782be0f24338818708ee0b2c285407d879204dc1a680a5004e0d3c054840d01e501760b0812b00b900ee338852b155611cc165803a80bb139c06685b503520bac0cb403b8bd219c429580010822084425981a90c9a060c1d285f70c4218bc33d867901360f8c238809d0fb90046338800100aa084423b842d059600dc0178401067204bc0b3400d80fa07cc0978561031a076a005c1f903e2219404340078012002a002c4e3019625fa000c0070022242412084d11212003446b8349000a02bc34180ad0156125c47784f112ce00842ac803b16ee199c02e852b0002011c4b180550c42085c06a405d801a001c064843a80770d44006c90900760034120403b9212001c0ab88b4802b0f6445a400d89a2235c4848967092e0014255811b1126231c41388b5001a02ac083803b10d22304197801511de033c58786430c4a181402e8b77077a19c4295875b0f661ce4626405d8ab20e2433383dd17e21924293880304c614bc0784015800a24244b383890956046c0038503002a2ddc085872f189900ee48488b50156041c46b88c7104e001409b812d00b2052406280970bd223bc01d855909e22ddc33383dd17e2149c40188010a6e1d1c3d7849902dd00364848967116a235c24b8893118e209c00285190a760034477855900ba21a44608389065e033c58786430c4a17e430281070ce20ef45bb8bf10c92200c13180f18e72091c35d40cf865e0e2411384f10ab21f543f087df12461e5439187af024601dc23c829480bb1a0c22e88b5023e0c7c02e400d921214ec22e88b5112600140038503002a02e435e800d16ee033c434866707ba0e2435d853d0e5d03562fb81770b8102be0578006815b001c29d835306aa032422c4091819a032c0d58167015a0242064c101032902e623e8380801b04dc006809706b6020c05c4097800e03c42818096817323ec13c83df062e0aaa04bca43061e0bba01dc137012e048421e8058802b001c28180150192051a002c90902be02e421d8004804711f41ea814a800b22d4484815f02b6001c1ec814d05e6041c295853b021a209c463889310d2235c02388c11866125c2f4819916ee199c1ee86a50a4e23bc2818045021610c4397876b075a0d8c59983650436008c10f80d500aa001446484110e2a0e14224874b0e7e00ea0ccc90902be02e41ab80b0828f001c28187570089043600e896680bb04dc00385b90b7623ec341827d03d900ee01089cd00ba0a2c0a3401586b20d5c0648458800f001c1be80150d22001a00ac00706fa00ec00a8838807703dc624866103121a3c0cd803b13b90056003837d01fa001c08680148323175c60c410d86fa03dc62483ab0cc1005600380f702220054088810d01ee06641be8bff02422dd4033841f06b22ddc44a8ac311e100566248212800f00541b884ab121211440c882a5116a0d2446b89670b1e049c003811b044e1c7a093c15f029a02dc083852b01ba049a083c47d079e19c2030c061020e132a00ac8c7002a134200ec15f017206d40c34015921222d41798909003a00541a68ac70ea6018405989b90155007648488b5106e224c0dd84ab02fe259c08d88d7000e03ec09b801d043605241b581bd8e5e08ec1f040fb92ce20dc255886909222304113832f100a0f3c50c80fa803b001c27e84970956046c4138287026e03cc0968097082202ac29d801c807b1fb45bb401d8fda2ddc1ee86670476257c397876b08620dac223801d0446016c01e838503fe0ad440187450a6100f632b874b0e921cfc3fd8aa3007906ee0ad81bd057606ea0dec15f0172056c02a81b5037705fc4b388b5106e02dc43488d7029a017c295847d03ce03741b041b5869e0d3420641af815a0bda0d3c227160d))) (q (q (ReplayFast.packedGroup 6 0x69c1138034800b000446b80110956145c18988ef009a001200bc00111ae125c2e58627104e12ac0a6852b0046079c40e835f06f611bc1b087a700b6248c15280010ca6047400b4023800205340af8b6d08e6036c2f2833d02d605c41088036803700043298627039e125c5a4803f0c820ca430285fd066221bc40a822903722cfa00bc3c50669004647380010022013400d890900220dc441b896711ae0a941c78287024e12441a9847d002d006e5c7815c802f023403089dd099500464738001029e00444b38017009a1d0446b889310d20c4c1e888ef029a140c03940178002189c41388c711ae239c44985cb0626125c00b88ef0172006c5bb83dd0cce00244aa88030ffe18142fe87470f020a0419886408037150c0008503009a01cc35e40178002057c011827b05060cf40b5803701660be404783190185004e00086530c4e073c24b8b490c820ca430285fd066204244374011829e05fc0088967106e235c473889310d2004c1a381268027239c07d8022802305fc0a7801112ce209c463883711ae239c44981e70026046c00085cb092e189c0f380dd09fa194c63081b714361cbc39b8735023a016c4a987af0f02073c4878779065207f2009c00111ae0c4c477814d067a05ac295804713e6135c0b887a716ee12f408540118002053c46b88e7112620142e58497020e01842fc80ab0ef21f544a980090079001e0b583f3000e06940b4400b8002068c48f83e880132f7c00040078776002a000c00706fa001c348800706fa001c07b80010cc200ac00380f7001219842748193000203fc00888e90a6a20e446c80df03ce125c4f987a90f5a246425d841101d6009c4f8832f0bae0282004c00701ee0004330802b000e03dc009866101fa064c00d89670022002441c85250d2e2362009c00717fe001c4b3801700260024008883911b201ec07e4013802e000400389670022058c09d843117fe00245f3883911b221ac45d88cf127100460088349000e03dc000837d0cc2004c015cc0d0b721a3c22b85f301b5004e003837d002203dc5ff866101fa006c4b38001002620e429288d900ce089c1978979032210c42fc868f08ae036a009c00706fa004407b8bff0002198428784cf09d203f400d896706e200241a8889d0cce20e429288d900ce00ac009817d179500ae24b805f0bae0394010800701d6044420885f90116113c146876b0eea1db419589530d6e24643f8815308560732008c00700220df400380f700020f1c1a68129069e009c03780ac8023001c1be801700222ffa00bc00701ee0004330813f181a1a3c0c48457033601fc2164011800e0df407e8001000e259c008800917ce20e446c80e5002e04ec435843112f1005e44a800706fa03dc000801700fe02a409c80eb022209f4108806d005e12341f982b108ba0ff405781b2802f001c000896701ee044c10d808306ce06f400b4011801220e4003800106fa058c08784cf027610c44b380e510b220ac465889510d623642eb88bb00561dac3ba82670d6e02fa004c00111d1001e003834918d622d44b3800700520044113800111ce231c413832f008a0d445bb8179001203a429a82a713fe00ec39787370e6a13dc0e587910e52148450580d7096a12ec025864f08320adc17282e3073a17f403a8175138612e413086d48013001c022851f1212259c0008011000e00a4113832f008a0d445bb817903ee0f6433388d70bae125c029847301822db4335852b050e00241eb888f0a4e23bc098835302ce019404c400983ee24241e7800706a200440148287000210ec2018009068a063c0d4821100660152029c3cf0ce217e432187d50fc2072c39c872b171a01c2022c001106e259c0038029050e06143a68a61002100d641a871a8023242412088b51212001c022843b000e09ec0af8029050e000401a817d08020ce40088511133501164b3800700520a1c00088e7106e061417a8001106e259c3a68909029a2db400088e709f214ac003802911ae0d542eb849700be05840688411168900ee00388ef07ee04c418a4007800e31aa018c34f069a03bc0524019878e025a00ac3eb0411001e48480151212224c00088e7116a001c0ab807d010e20dc43484f9071a0cbc46b8517092e175c02f834b16ee2b0c477834f01b200642fc864302161f5200cc0550822113c085876a800f224c32b800111ce231c4138967008a235c00c8b7702f20f743338031027a001c4348389138e175c39780951246072c4a989a307362fc4092400780322ddc449804502f2000447388d709ee259c4138137007614d407480c50aba001c069821b06d201e439b862b0c4a1e443d78a97097100ee45a8031026e00640228909079e07dc049806b0156030409b8001000e034c041814901da0242018c045003205e45bb88d712ce224c32b800111ce20dc0bf874d1586153c397873712461bb43b9823b054204dc43440198002239c46b84f7008a224c4b38909116a195c463805d011221a41138389065e175c00c853501d20ec45228835033a288438d87a90ff6193414e89c100ad006646b88b5011221a42eb832f12ce0e2411383bd092e000447384f70cae231c41381f7006219c42958b6d08e60d5c0768099003223bc24f85590eb61e643c587b308822d9a00cc019077a19c4060809303ee175c1c484970076) (ReplayFast.packedGroup 5 0x144b38013119623a4007801512260d444b381791241004e3488004801f000427e85cb0c4e008441588cb11d2225400a80e5122624641b283670e2e0b6c16b821b044e0b7c11882230faa1f8400186b7016a00942f88a2d0986038a003c0050d2220e40028691002200344b3800711d2003c39683ad1801003e000800512ce003434888e901ca004418988f1119620ac00380670b96125c31380210a46004c4358351113a199c0078b4912aa2b6c3f083d70aaa1adc23d801a801f000402f80e509fa172c007853308d2056456584ba801f00042fc80210c4e039433381050a4613f424b80170a96258c0ee8555001e17a400d83ef07f2010200dc001009a100c19c813509cd005e00080e5004214ac296801f02a207741f9857f118a275c18083330dce1ab44898ab916a20d9a009c523005a0d4419e816b0642045c07083f305a212bc07a82f6800f0004033800512ce1a442e5862711d2039400381e70a6a2074237834106c221ac192804f02d60ac2003c001000a259c0728691112a232c415806709fa172c24b83130042001c435805f123e09ac05e873b045a087c08e81190d3a1a8c37a875502f60ecc4e78a1f0e5e24540f582670da5001e000852302aa001c2fc889d07ba2552007c0010c4e2f4403187d7161d0036000804d000a0034007850100e60202008c947000900360008005009a0034007c6910205001e0008523005a0cf40b5800702ca100c1588319035e2192006c50100e62cf42634005816e272400080110956053c41388c712ce235c2e58497000a005c006800f00520d442f28227065e2ddc0bc8667012a07dc029866b00b1003600088c711ae13dc00b801512321d2448986fb092e172c31388270ca6224c009800d01d214d41d8836901ae12ec25a8a0b0e2e08c411184130c9e258c13886a111c2157437985fd0a36060416c81a0802b00042e5876d0f521f5c3fd801a802700041978c3304d619044078294801b000409e88d7092e172c3138827001a14ac00988010ffe1ebc3c08575172e1904194855d06621c22009c001001a11cc2458b6d0a5621a40fb83cf11ae0c4c47785cb118e209c004801316ee1f7c00a87af07fe2e5c0cb8555059203b40118343146e02141d78408804707dc432809b074a0122006c00110d207dc1e788d7062623bc31386710bf202ac5a487d512a600245bb818b001a14a44548555065a100a00bc0010956057c0a68017001e00aa00bc0010956008c0a6815f002e0a1c015c5e500b1005e000814d04f6057c434833d02d600dc17c847f0632030c1548069011d001600888d712ce053c25588370e9a019c00b80050052)) (q (ReplayFast.packedGroup 3 0x1c3ea4009827a00141ae89f103de05b4073800e80072ee400182a30002189c002821900121a44000800504d6189c41b800b071a2074473801d065e26845874009800217341358909107203fc1c6805f065e08d414d40038546000400289f104320d2c5bb80270012200c3ff87030f022d242fc8003069a24cc1a7869100aa00e43e64003800200144f88219169217e431385cb092e190401389091072000c00680ff16ea014416d82dd17c6010c00c400792a60022002c005000e03f2007c691001b040c0004007800e027c0024007800a2ffc00384511071001e0038011001a00144b3800f00f62f82007c06709fa) (ReplayFast.packedGroup 1 0x72200041a4800480030c74001800700022252003c003000a1a440ab40018002001415c8009065e189c48488d9006205b41db8b0f16ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h60 h62 h89 h92 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,Z807,(R u128 Z1652 128),(R u56 Z2765 56)⟩,⟨⟨(R Z268 u5 5),(R Z4019 u32 32),(R Z268 u5 5),(R Z268 u5 5)⟩,Z961,(R u101 Z1941 101),(R Z3236 u64 64)⟩,⟨⟨Z481,Z4157,Z481,Z481⟩,Z1129,Z2252,Z3456⟩,⟨(R Z625 u5 5),(R u89 Z1378 89),(R u57 Z2503 57),Z3674⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3922,(R u1 Z42 1),(R u1 Z42 1)⟩,Z868,Z1732,Z2806⟩,⟨⟨(R u7 Z339 7),(R Z4065 u32 32),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1000,(R u57 Z2070 57),Z3322⟩,⟨Z503,(R u71 Z1175 71),Z2299,Z3514⟩,⟨Z677,(R u89 Z1485 89),(R (R Z2588 u113 113) u122 122),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3965 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z897,Z1822,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z410 u25 25),Z4089,(R Z410 u25 25),(R Z410 u25 25)⟩,Z1051,Z2158,Z3376⟩,⟨Z548,Z1222,Z2367,Z3577⟩,⟨(R u7 Z722 7),Z1535,(R (R Z2646 u113 113) u123 123),Z3784⟩⟩,⟨⟨⟨Z163,(R Z3987 u100 100),Z163,Z163⟩,Z918,Z1905,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z454,(R Z4128 u62 62),Z454,Z454⟩,Z1095,(R (R Z2219 u105 105) u123 123),Z3427⟩,⟨Z579,(R Z1309 u25 25),Z2421,Z3632⟩,⟨Z762,Z1569,(R (R Z2694 u100 100) u120 120),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,(R u37 (R u1 Z1677 1) 37),(R Z2778 u62 62)⟩,⟨⟨Z287,(R Z4032 u62 62),Z287,Z287⟩,Z971,(R u37 (R u7 Z1974 7) 37),(R u128 Z3296 128)⟩,⟨⟨Z485,(R (R Z4165 u60 60) u62 62),Z485,Z485⟩,(R u7 Z1143 7),Z2259,Z3469⟩,⟨Z632,Z1396,Z2548,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3934 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z876,Z1758,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z344 7),(R Z4069 u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1017 u92 92),Z2086,Z3327⟩,⟨Z522,(R u56 Z1186 56),(R (R Z2325 u105 105) u125 125),Z3531⟩,⟨Z699,Z1500,(R Z2593 u122 122),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3969,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z903,Z1841,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z424 65),(R Z4098 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1067,(R (R Z2167 u105 105) u122 122),Z3386⟩,⟨Z560,(R u121 (R u89 Z1265 89) 121),Z2375,Z3591⟩,⟨(R u71 Z736 71),Z1539,Z2651,Z3791⟩⟩,⟨⟨⟨Z181,(R Z3996 u60 60),Z181,Z181⟩,Z924,(R u37 Z1911 37),(R u57 Z3124 57)⟩,⟨⟨Z459,(R Z4138 u62 62),Z459,Z459⟩,Z1105,Z2223,Z3434⟩,⟨Z594,(R (R Z1313 u25 25) u58 58),Z2444,Z3651⟩,⟨Z773,Z1580,Z2700,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z833 u25 25),Z1712,Z2796⟩,⟨⟨(R Z296 u69 69),Z4042,(R Z296 u69 69),(R Z296 u69 69)⟩,Z986,(R u101 (R u71 Z2000 71) 101),(R u128 Z3303 128)⟩,⟨Z490,(R u7 Z1149 7),(R Z2270 u100 100),Z3500⟩,⟨Z652,Z1447,(R Z2562 u58 58),Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3945 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,Z881,Z1765,Z2850⟩,⟨⟨(R u71 Z363 71),(R Z4073 u32 32),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1022 u92 92),Z2135,Z3335⟩,⟨Z529,(R u56 Z1198 56),Z2336,Z3564⟩,⟨Z703,Z1517,Z2618,Z3763⟩⟩,⟨⟨⟨Z154,(R Z3977 u60 60),Z154,Z154⟩,Z907,(R u37 (R Z1888 u5 5) 37),(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨⟨Z443,(R Z4105 u100 100),Z443,Z443⟩,(R Z1075 u69 69),Z2185,Z3393⟩,⟨Z569,(R u121 (R u89 Z1274 89) 121),Z2379,Z3599⟩,⟨(R u71 Z745 71),Z1544,(R u56 Z2659 56),Z3810⟩⟩,⟨⟨⟨Z247,Z4003,Z247,Z247⟩,Z940,Z1931,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z470,(R Z4145 u62 62),Z470,Z470⟩,Z1118,Z2228,Z3443⟩,⟨(R Z598 u92 92),Z1341,(R Z2458 u64 64),Z3656⟩,⟨Z787,Z1585,Z2722,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3915 u100 100),Z35,Z35⟩,(R u65 Z849 65),Z1727,(R Z2801 u120 120)⟩,⟨⟨(R u71 Z330 71),(R Z4050 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,Z994,Z2029,(R u128 (R Z3314 u120 120) 128)⟩,⟨Z496,(R u71 Z1167 71),Z2276,Z3508⟩,⟨Z665,(R Z1469 u25 25),(R Z2566 u58 58),Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3958 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,Z891,Z1791,(R u56 Z2862 56)⟩,⟨⟨Z386,(R Z4078 u32 32),Z386,Z386⟩,Z1032,(R Z2142 u58 58),Z3351⟩,⟨Z541,Z1210,(R Z2354 u62 62),Z3570⟩,⟨(R u7 Z713 7),Z1528,(R (R Z2641 u113 113) u123 123),Z3778⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,Z911,(R u101 Z1898 101),(R u57 Z3013 57)⟩,⟨⟨Z450,(R (R Z4112 u62 62) u100 100),Z450,Z450⟩,Z1082,Z2195,Z3403⟩,⟨Z573,(R u121 (R u89 Z1280 89) 121),Z2388,Z3604⟩,⟨(R u71 Z751 71),Z1564,Z2675,Z3828⟩⟩,⟨⟨⟨Z264,(R Z4014 u60 60),Z264,Z264⟩,Z947,(R u101 Z1937 101),(R Z3232 u64 64)⟩,⟨⟨Z477,Z4152,Z477,Z477⟩,Z1124,Z2236,Z3451⟩,⟨Z609,(R Z1363 u25 25),(R u57 Z2490 57),Z3663⟩,⟨Z798,(R u128 Z1641 128),Z2753,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,Z808,(R Z1653 u92 92),(R u56 Z2766 56)⟩,⟨⟨(R Z269 u5 5),Z4021,(R Z269 u5 5),(R Z269 u5 5)⟩,Z964,(R u37 (R u7 Z1962 7) 37),(R u128 Z3246 128)⟩,⟨⟨Z482,(R Z4159 u60 60),Z482,Z482⟩,(R u7 Z1135 7),Z2253,Z3458⟩,⟨Z628,(R u89 Z1379 89),Z2541,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3924,(R u1 Z43 1),(R u1 Z43 1)⟩,Z869,Z1735,(R u56 Z2807 56)⟩,⟨⟨(R u7 Z340 7),(R Z4066 u32 32),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1002,(R u57 Z2074 57),Z3323⟩,⟨Z509,Z1177,(R u101 Z2304 101),Z3515⟩,⟨Z678,Z1487,(R (R Z2589 u113 113) u122 122),Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3966,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z899,Z1833,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4091,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1054,Z2161,Z3382⟩,⟨Z551,Z1225,Z2372,Z3578⟩,⟨(R u7 Z723 7),Z1536,Z2647,Z3786⟩⟩,⟨⟨⟨Z164,Z3991,Z164,Z164⟩,Z919,(R u37 Z1907 37),(R u57 Z3116 57)⟩,⟨⟨Z455,(R Z4129 u62 62),Z455,Z455⟩,Z1097,(R (R Z2220 u105 105) u123 123),Z3430⟩,⟨Z581,(R (R Z1310 u25 25) u58 58),Z2432,Z3641⟩,⟨Z765,Z1571,(R (R Z2696 u100 100) u120 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z2784⟩,⟨⟨Z290,Z4033,Z290,Z290⟩,Z973,(R u101 (R u71 Z1988 71) 101),(R u128 Z3297 128)⟩,⟨⟨Z486,(R Z4166 u60 60),Z486,Z486⟩,(R u7 Z1145 7),Z2261,Z3472⟩,⟨Z635,Z1397,Z2551,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3935 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,Z877,(R Z1759 u100 100),(R u56 Z2815 56)⟩,⟨⟨Z360,(R Z4070 u32 32),Z360,Z360⟩,(R Z1018 u92 92),Z2117,Z3328⟩,⟨Z523,(R u56 Z1189 56),Z2329,Z3534⟩,⟨Z700,Z1505,Z2594,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z904,Z1842,(R u57 Z2923 57)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),(R Z4099 u62 62),(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,(R Z1070 u69 69),(R (R Z2168 u105 105) u122 122),Z3388⟩,⟨Z563,(R u121 (R u89 Z1268 89) 121),Z2376,Z3593⟩,⟨(R u71 Z739 71),Z1540,(R u56 Z2653 56),Z3792⟩⟩,⟨⟨⟨Z184,(R Z3997 u62 62),Z184,Z184⟩,Z926,(R u37 Z1912 37),(R u128 Z3198 128)⟩,⟨⟨Z460,Z4139,Z460,Z460⟩,Z1108,Z2224,Z3436⟩,⟨(R Z595 u92 92),(R Z1314 u58 58),Z2446,Z3652⟩,⟨Z776,Z1581,(R u37 Z2706 37),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3909 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z840 65),Z1723,Z2797⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4047 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z987,Z2022,(R u128 Z3306 128)⟩,⟨Z491,(R u71 Z1161 71),(R Z2271 u100 100),Z3501⟩,⟨Z653,Z1449,(R Z2563 u58 58),Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,Z882,Z1773,(R Z2853 u120 120)⟩,⟨⟨(R u71 Z365 71),(R Z4074 u32 32),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1023,(R Z2138 u58 58),Z3337⟩,⟨Z535,(R u56 Z1201 56),Z2340,Z3566⟩,⟨Z704,(R (R Z1524 u32 32) u62 62),Z2619,Z3764⟩⟩,⟨⟨⟨Z155,(R Z3978 u62 62),Z155,Z155⟩,Z908,(R u101 Z1890 101),(R u57 Z3010 57)⟩,⟨⟨Z444,(R Z4106 u100 100),Z444,Z444⟩,Z1076,Z2191,Z3395⟩,⟨Z570,(R u121 (R u89 Z1276 89) 121),Z2381,Z3601⟩,⟨(R u71 Z746 71),Z1545,(R u56 Z2660 56),Z3823⟩⟩,⟨⟨⟨Z259,Z4004,Z259,Z259⟩,Z943,(R u101 Z1933 101),Z3211⟩,⟨⟨Z472,Z4146,Z472,Z472⟩,Z1119,Z2230,Z3445⟩,⟨Z599,Z1347,(R Z2460 u64 64),Z3658⟩,⟨Z790,Z1586,(R u101 Z2729 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3916 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z864,Z1728,(R Z2802 u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4062 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z995,(R u56 Z2031 56),Z3318⟩,⟨Z497,(R u71 Z1171 71),(R u37 Z2278 37),Z3509⟩,⟨Z671,(R Z1470 u25 25),(R Z2567 u58 58),Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,Z892,(R Z1813 u100 100),(R u56 Z2863 56)⟩,⟨⟨Z387,(R Z4080 u100 100),Z387,Z387⟩,Z1041,(R Z2143 u58 58),Z3353⟩,⟨Z545,Z1213,Z2361,Z3572⟩,⟨(R u7 Z714 7),Z1529,(R (R Z2642 u113 113) u123 123),Z3780⟩⟩,⟨⟨⟨Z159,Z3982,Z159,Z159⟩,Z913,(R u101 Z1899 101),(R u57 Z3014 57)⟩,⟨⟨Z451,Z4118,Z451,Z451⟩,Z1091,Z2205,Z3408⟩,⟨Z574,(R u89 Z1282 89),Z2389,Z3610⟩,⟨Z754,Z1565,Z2677,Z3829⟩⟩,⟨⟨⟨Z265,(R Z4015 u62 62),Z265,Z265⟩,Z948,(R u101 Z1938 101),(R Z3233 u64 64)⟩,⟨⟨Z478,Z4153,Z478,Z478⟩,Z1126,Z2238,Z3452⟩,⟨(R Z620 u5 5),(R Z1364 u25 25),(R u57 Z2493 57),Z3665⟩,⟨Z801,(R u128 Z1642 128),(R u56 Z2754 56),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z809,(R u37 (R u1 Z1666 1) 37),(R u56 Z2769 56)⟩,⟨⟨Z284,Z4026,Z284,Z284⟩,Z969,(R u37 (R u7 Z1971 7) 37),(R u128 Z3291 128)⟩,⟨⟨Z483,(R Z4160 u62 62),Z483,Z483⟩,(R u7 Z1137 7),Z2255,Z3463⟩,⟨Z629,(R u89 Z1381 89),Z2545,Z3701⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3928,(R u1 Z45 1),(R u1 Z45 1)⟩,Z873,Z1755,(R u56 Z2808 56)⟩,⟨⟨(R u7 Z341 7),(R (R Z4067 u32 32) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1003,(R u57 Z2076 57),Z3324⟩,⟨Z515,Z1182,(R u101 Z2311 101),Z3521⟩,⟨Z680,(R u89 Z1490 89),(R (R Z2591 u113 113) u122 122),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z901,Z1839,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z418 65),Z4092,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1056,(R (R Z2164 u105 105) u122 122),Z3384⟩,⟨Z557,(R Z1231 u120 120),Z2373,Z3579⟩,⟨(R u7 Z725 7),Z1537,(R u56 Z2648 56),Z3787⟩⟩,⟨⟨⟨Z178,Z3993,Z178,Z178⟩,Z921,(R u37 Z1908 37),(R u57 Z3117 57)⟩,⟨⟨Z456,Z4132,Z456,Z456⟩,Z1098,(R Z2221 u123 123),Z3432⟩,⟨Z583,(R (R Z1311 u25 25) u58 58),Z2435,Z3644⟩,⟨Z769,Z1572,(R (R Z2698 u100 100) u120 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3902,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z823 1),(R u101 (R u65 Z1692 65) 101),Z2786⟩,⟨⟨Z293,(R Z4035 u32 32),Z293,Z293⟩,Z974,(R u101 (R u71 Z1997 71) 101),(R u128 Z3300 128)⟩,⟨⟨Z487,(R Z4167 u62 62),Z487,Z487⟩,(R u7 Z1146 7),Z2265,Z3477⟩,⟨Z641,Z1402,Z2557,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3936 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,Z878,(R Z1760 u100 100),Z2817⟩,⟨⟨(R u71 Z361 71),(R Z4071 u32 32),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1020 u92 92),Z2122,Z3332⟩,⟨Z525,Z1194,Z2330,Z3545⟩,⟨Z701,Z1506,Z2615,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3972,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z905,Z1843,(R u57 Z2924 57)⟩,⟨⟨(R u89 (R u65 Z430 65) 89),(R Z4100 u62 62),(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,(R Z1072 u69 69),(R Z2169 u122 122),Z3390⟩,⟨Z567,(R u121 (R u89 Z1270 89) 121),Z2377,Z3596⟩,⟨(R u71 Z740 71),Z1541,(R u56 Z2654 56),Z3801⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4001,(R Z189 u100 100),(R Z189 u100 100)⟩,Z932,(R u37 Z1913 37),(R u128 Z3199 128)⟩,⟨⟨Z467,Z4142,Z467,Z467⟩,Z1112,Z2225,Z3437⟩,⟨(R Z596 u92 92),(R u89 Z1322 89),(R Z2456 u64 64),Z3653⟩,⟨(R Z779 u32 32),Z1582,(R u37 Z2712 37),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3910 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z843 65),Z1724,Z2798⟩,⟨⟨(R u71 Z320 71),(R Z4048 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,Z992,(R u56 Z2025 56),(R u128 Z3309 128)⟩,⟨Z493,(R u71 Z1163 71),(R Z2274 u100 100),Z3505⟩,⟨Z656,Z1450,Z2564,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,Z883,Z1787,(R Z2856 u120 120)⟩,⟨⟨(R u71 Z366 71),(R (R Z4076 u32 32) u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1025,(R Z2140 u58 58),Z3338⟩,⟨Z538,(R Z1203 u32 32),Z2342,Z3568⟩,⟨(R u7 Z707 7),(R (R Z1526 u32 32) u62 62),Z2626,Z3775⟩⟩,⟨⟨⟨Z156,Z3979,Z156,Z156⟩,Z909,(R u101 Z1891 101),(R u57 Z3011 57)⟩,⟨⟨Z446,(R Z4108 u100 100),Z446,Z446⟩,Z1080,Z2193,Z3397⟩,⟨Z571,(R u121 (R u89 Z1277 89) 121),Z2382,Z3602⟩,⟨(R u71 Z748 71),Z1546,Z2663,Z3826⟩⟩,⟨⟨⟨Z261,(R Z4005 u100 100),Z261,Z261⟩,Z944,(R u101 Z1934 101),Z3225⟩,⟨⟨Z473,(R Z4150 u60 60),Z473,Z473⟩,Z1121,Z2232,Z3446⟩,⟨Z602,Z1358,(R Z2461 u64 64),Z3660⟩,⟨Z795,Z1603,(R u101 Z2736 101),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,Z865,Z1729,(R Z2803 u120 120)⟩,⟨⟨Z334,(R Z4063 u62 62),Z334,Z334⟩,Z996,(R (R Z2058 u100 100) u120 120),Z3319⟩,⟨Z499,(R u71 Z1172 71),(R u37 Z2281 37),Z3510⟩,⟨Z674,(R Z1472 u25 25),Z2579,Z3722⟩⟩,⟨⟨⟨Z87,Z3961,Z87,Z87⟩,Z894,(R Z1814 u100 100),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4086,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1044 u5 5),Z2154,Z3359⟩,⟨Z546,Z1219,Z2362,Z3574⟩,⟨(R u7 Z716 7),Z1530,(R (R Z2644 u113 113) u123 123),Z3782⟩⟩,⟨⟨⟨Z160,(R Z3984 u32 32),Z160,Z160⟩,Z915,(R u101 Z1901 101),(R u57 Z3015 57)⟩,⟨⟨Z452,(R Z4126 u60 60),Z452,Z452⟩,Z1092,Z2214,Z3424⟩,⟨Z576,Z1288,Z2392,Z3613⟩,⟨Z758,Z1566,Z2682,Z3830⟩⟩,⟨⟨⟨Z266,Z4016,Z266,Z266⟩,Z950,(R u101 Z1939 101),(R Z3234 u64 64)⟩,⟨⟨Z479,(R Z4155 u60 60),Z479,Z479⟩,Z1127,Z2241,Z3454⟩,⟨(R Z621 u5 5),(R Z1365 u25 25),(R u57 Z2497 57),Z3666⟩,⟨Z803,(R u128 Z1647 128),(R u56 Z2757 56),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,Z810,(R u37 (R u1 Z1672 1) 37),Z2772⟩,⟨⟨Z285,(R Z4031 u60 60),Z285,Z285⟩,Z970,(R u37 (R u7 Z1973 7) 37),(R u128 Z3294 128)⟩,⟨⟨Z484,Z4161,Z484,Z484⟩,(R u7 Z1139 7),Z2256,Z3467⟩,⟨Z631,(R (R Z1392 u92 92) u123 123),Z2547,Z3703⟩⟩,⟨⟨⟨Z61,(R Z3933 u60 60),Z61,Z61⟩,Z875,Z1757,(R u56 Z2811 56)⟩,⟨⟨(R u7 Z343 7),(R Z4068 u32 32),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1012,(R u57 Z2080 57),Z3325⟩,⟨Z519,Z1183,(R u101 Z2317 101),Z3524⟩,⟨Z682,(R Z1497 u125 125),(R (R Z2592 u113 113) u122 122),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3968 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z902,Z1840,(R u57 Z2920 57)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R Z4097 u60 60),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,Z1058,(R (R Z2166 u105 105) u122 122),Z3385⟩,⟨Z558,(R Z1232 u120 120),Z2374,Z3589⟩,⟨Z728,Z1538,Z2650,Z3789⟩⟩,⟨⟨⟨Z179,Z3994,Z179,Z179⟩,Z922,(R u37 Z1910 37),(R u57 Z3118 57)⟩,⟨⟨Z457,(R Z4137 u60 60),Z457,Z457⟩,Z1102,(R (R Z2222 u105 105) u123 123),Z3433⟩,⟨(R Z593 u92 92),(R (R Z1312 u25 25) u58 58),Z2439,Z3645⟩,⟨Z771,(R Z1577 u32 32),(R (R Z2699 u100 100) u120 120),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z827 1),(R u101 (R u65 Z1698 65) 101),Z2788⟩,⟨⟨(R Z295 u69 69),Z4041,(R Z295 u69 69),(R Z295 u69 69)⟩,Z976,(R u101 (R u71 Z1999 71) 101),(R u128 Z3302 128)⟩,⟨Z488,(R u7 Z1148 7),Z2268,Z3483⟩,⟨(R Z651 u69 69),Z1408,Z2560,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z879,(R Z1761 u100 100),Z2845⟩,⟨⟨(R u71 Z362 71),(R Z4072 u32 32),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1021 u92 92),Z2126,Z3333⟩,⟨Z526,(R u56 Z1195 56),Z2333,Z3563⟩,⟨Z702,Z1508,Z2616,Z3762⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,Z906,Z1844,(R u57 Z2926 57)⟩,⟨⟨Z440,Z4102,Z440,Z440⟩,(R Z1074 u69 69),Z2170,Z3392⟩,⟨Z568,(R u121 (R u89 Z1271 89) 121),Z2378,Z3598⟩,⟨(R u71 Z742 71),Z1542,Z2657,Z3803⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4002 u32 32),(R Z190 u100 100),(R Z190 u100 100)⟩,Z935,(R u37 Z1915 37),(R u128 Z3200 128)⟩,⟨⟨Z469,(R Z4144 u60 60),Z469,Z469⟩,Z1117,Z2227,Z3439⟩,⟨(R Z597 u92 92),(R (R Z1340 u92 92) u122 122),Z2457,Z3654⟩,⟨Z785,Z1584,(R u37 Z2716 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3914,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u89 (R u65 Z845 65) 89),Z1726,Z2799⟩,⟨⟨(R u71 Z321 71),Z4049,(R u71 Z321 71),(R u71 Z321 71)⟩,Z993,(R u56 Z2028 56),(R u128 (R Z3311 u120 120) 128)⟩,⟨Z494,(R u71 Z1165 71),(R Z2275 u100 100),Z3506⟩,⟨Z664,Z1457,(R Z2565 u58 58),Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3957 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z884,Z1788,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z368 71),(R (R Z4077 u32 32) u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1028,(R Z2141 u58 58),Z3339⟩,⟨Z540,Z1209,Z2344,Z3569⟩,⟨(R u7 Z710 7),Z1527,Z2630,Z3776⟩⟩,⟨⟨⟨Z157,Z3980,Z157,Z157⟩,Z910,(R u101 Z1892 101),(R u57 Z3012 57)⟩,⟨⟨Z447,(R (R Z4111 u60 60) u100 100),Z447,Z447⟩,Z1081,Z2194,Z3401⟩,⟨Z572,(R u121 (R u89 Z1279 89) 121),Z2385,Z3603⟩,⟨(R u71 Z749 71),Z1553,(R u56 Z2666 56),Z3827⟩⟩,⟨⟨⟨Z263,Z4008,Z263,Z263⟩,Z945,(R u101 Z1936 101),Z3231⟩,⟨⟨Z476,(R Z4151 u62 62),Z476,Z476⟩,Z1123,Z2234,Z3449⟩,⟨Z605,Z1359,(R u128 Z2478 128),Z3661⟩,⟨Z796,Z1605,(R (R Z2748 u113 113) u125 125),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3921,(R u1 Z41 1),(R u1 Z41 1)⟩,Z866,Z1730,(R Z2805 u120 120)⟩,⟨⟨(R u7 Z338 7),Z4064,(R u7 Z338 7),(R u7 Z338 7)⟩,Z999,(R u57 Z2067 57),Z3321⟩,⟨Z500,(R u71 Z1174 71),(R u37 Z2291 37),Z3512⟩,⟨Z675,(R Z1473 u25 25),Z2586,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3963,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z895,Z1819,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4088,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1046 u5 5),Z2156,Z3372⟩,⟨Z547,Z1220,Z2365,Z3575⟩,⟨(R u7 Z720 7),Z1533,(R Z2645 u123 123),Z3783⟩⟩,⟨⟨⟨Z161,Z3986,Z161,Z161⟩,Z917,(R u101 (R Z1904 u69 69) 101),(R u128 Z3095 128)⟩,⟨⟨Z453,(R Z4127 u60 60),Z453,Z453⟩,Z1094,(R (R Z2217 u105 105) u123 123),Z3425⟩,⟨Z577,Z1302,Z2415,Z3620⟩,⟨Z759,Z1568,Z2688,Z3831⟩⟩,⟨⟨⟨Z267,Z4017,Z267,Z267⟩,Z952,(R u101 Z1940 101),(R Z3235 u64 64)⟩,⟨⟨Z480,(R Z4156 u62 62),Z480,Z480⟩,Z1128,Z2250,Z3455⟩,⟨(R Z623 u5 5),(R Z1367 u25 25),(R u57 Z2499 57),Z3670⟩,⟨Z806,(R u128 Z1648 128),Z2760,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
