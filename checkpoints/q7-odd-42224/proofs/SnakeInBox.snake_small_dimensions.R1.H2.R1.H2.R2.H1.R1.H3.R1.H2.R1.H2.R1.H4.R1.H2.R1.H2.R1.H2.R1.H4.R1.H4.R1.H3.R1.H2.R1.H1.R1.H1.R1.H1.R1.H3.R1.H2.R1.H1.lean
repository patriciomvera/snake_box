import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2380983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 15301640259) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833759) (lf 9076870067985174806694)) (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 30238650343447) (lf 16912539772) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 1108003719927611542) (lf 8389615723)) (node (node (lf 990895282651873420) (lf 123156845821996) (lf 990895282651873420) (lf 990895282651873420)) (lf 1548349) (lf 8265145767599913156766) (lf 3195139))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 15435874383) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197744825) (lf 15638241449)) (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 14832738501) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 14967087323) (lf 2072701)) (node (node (lf 14966579351) (lf 15435874356) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 123709958095056) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 14362214486) (lf 128105521160329) (lf 128105521160329)) (lf 55531042086981) (lf 9224444023324234498218)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 1712209) (lf 2007219)) (node (node (lf 50031738724379) (lf 125354795368476) (lf 50031738724379) (lf 50031738724379)) (lf 9076626847213796245654) (lf 68725987057741) (lf 9445872513900345000124)) (node (node (lf 6644080675) (lf 138550679928886) (lf 6644080675) (lf 6644080675)) (lf 864795044787617948) (lf 1876069) (lf 3195163))) (node (node (node (lf 9739988966106397196292) (lf 3277149) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167038635) (lf 17046683760) (lf 129205167038635) (lf 129205167038635)) (lf 15638077637) (lf 139104127590605)) (node (node (lf 29139004465171) (lf 12886007872) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446953) (lf 981902380672499858) (lf 974951)) (node (node (lf 51129505521691) (lf 123156577386536) (lf 51129505521691) (lf 51129505521691)) (lf 94905178124558541550665754) (lf 1008927827197264028) (lf 9445881521099734106334)) (node (node (lf 29139809902597) (lf 13893107776) (lf 29139809902597) (lf 29139809902597)) (lf 96111964126363120197550110) (lf 1892455) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 917571) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751483038) (lf 57731273498665)) (node (node (lf 918820095555379332) (lf 3178861) (lf 918820095555379332) (lf 918820095555379332)) (lf 95119232770189) (lf 1679437) (lf 140203773452463)) (node (node (lf 84022336846697872777953286) (lf 94568200896536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550856883) (lf 5839167513) (lf 8523833435)) (node (node (lf 2214846487) (lf 138550008840236) (lf 2214846487) (lf 2214846487)) (lf 68723839311931) (lf 6510338141) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 16913129596) (lf 26940786663461) (lf 26940786663461)) (lf 1153027620231151800) (lf 7315742819)) (node (node (lf 2214731785) (lf 3252619) (lf 2214731785) (lf 2214731785)) (lf 4228243499) (lf 14832738445) (lf 974899)) (node (node (lf 2214797321) (lf 139648178307096) (lf 2214797321) (lf 2214797321)) (lf 11437260579116744491030) (lf 14967070931) (lf 1711436586065690684)) (node (node (lf 35736342749209) (lf 102266795671606) (lf 35736342749209) (lf 35736342749209)) (lf 68723570745373) (lf 140752589652176) (lf 3244303))) (node (node (node (lf 73735) (lf 3457357) (lf 73735) (lf 73735)) (node (lf 8560118005452542083208) (lf 126458870415456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13758931077) (lf 68727060930661)) (node (node (lf 10134659219) (lf 10200743943) (lf 10134659219) (lf 10134659219)) (lf 26941189365801) (lf 15101206733) (lf 2023603)) (node (node (lf 102815008792731) (lf 139648446742556) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719513) (lf 68725718556701) (lf 2089087)) (node (node (lf 12013838499) (lf 13893058618) (lf 12013838499) (lf 12013838499)) (lf 35738356244535) (lf 13134568226422340206628) (lf 3326235))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (lf 837765199746654370) (lf 127556637982856) (lf 1135037413930598604)) (node (node (lf 29138736029701) (lf 688135) (lf 29138736029701) (lf 29138736029701)) (lf 97318524526761) (lf 6241820693) (lf 8523800631)) (node (node (lf 85837127537679366701088780) (lf 138549740404776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 103916399648939) (lf 1826911) (lf 9445881518900173848766)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117051) (lf 108203214782563847118798918) (lf 3457321)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 688207) (lf 100617059377319) (lf 100617059377319)) (lf 35738356162593) (lf 7584161893)) (node (node (lf 385041) (lf 3285391) (lf 385041) (lf 385041)) (lf 130303739076749) (lf 5167947789) (lf 1144045712428351662)) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 696345) (lf 16980599019)) (node (node (lf 6375596059) (lf 12885426228) (lf 6375596059) (lf 6375596059)) (lf 33539064438813) (lf 6510321697) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331913224) (lf 15301640276) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 565315) (lf 7181459499)) (node (node (lf 5436088337) (lf 3375485) (lf 5436088337) (lf 5436088337)) (lf 7449600047) (lf 663631) (lf 811091)) (node (node (lf 101715094446217) (lf 100066027552796) (lf 101715094446217) (lf 101715094446217)) (lf 11437512784544503480342) (lf 16846119067) (lf 141304224768237)) (node (node (lf 53330676293661) (lf 12214460470) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472891) (lf 7181492323) (lf 3490065))) (node (node (node (lf 1122439) (lf 3342673) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 126459138850916) (lf 58827831877675) (lf 58827831877675)) (lf 15503909063) (lf 62129722466349)) (node (node (lf 10403111059) (lf 11275395112) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 1008921229322190992) (lf 1859795)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 101717040758936) (lf 139103322218715) (lf 14093884496544365527102)) (node (node (lf 12013887651) (lf 125356808634426) (lf 12013887651) (lf 12013887651)) (lf 35738356211743) (lf 134706081112293) (lf 3490077))) (node (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (lf 59926672416811) (lf 876621) (lf 1135037413527748780)) (node (node (lf 46732801122309) (lf 15033171975) (lf 46732801122309) (lf 46732801122309)) (lf 97318390276241) (lf 5839151127) (lf 17114783959)) (node (node (lf 121506572230805) (lf 102266124582956) (lf 121506572230805) (lf 121506572230805)) (lf 138001528610971) (lf 123710025195735) (lf 141304358772929)) (node (node (lf 125905692565667) (lf 139650862661696) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117039) (lf 131407277777095) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 15033172047) (lf 127005875298467) (lf 127005875298467)) (lf 1441187619047604256) (lf 13282160193960349040680)) (node (node (lf 1302673) (lf 3441009) (lf 1302673) (lf 1302673)) (lf 8707709976289488486540) (lf 14027432133) (lf 62129722695729)) (node (node (lf 118209782145171) (lf 13892780056) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674136125460) (lf 6241869851) (lf 17114816731)) (node (node (lf 10671579287) (lf 688180) (lf 10671579287) (lf 10671579287)) (lf 35738221977629) (lf 141302345490653) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3260743) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222823) (lf 17046683732) (lf 101716705222823) (lf 101716705222823)) (lf 1630403) (lf 15906726059)) (node (node (lf 11879456905) (lf 3473789) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 1712335) (lf 2023669)) (node (node (lf 828746454143238280) (lf 13892812828) (lf 828746454143238280) (lf 828746454143238280)) (lf 105015642742935) (lf 68725718605909) (lf 139104664395965)) (node (node (lf 87046201075363972919787536) (lf 123157516910646) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 106115557073053) (lf 15369789603) (lf 3227927))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 96218878664867) (lf 15435956326) (lf 96218878664867) (lf 96218878664867)) (lf 13356277897) (lf 110016824881924623630434348)) (node (node (lf 14161240211) (lf 12214255623) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 102157552558725185994768402) (lf 16980549861)) (node (node (lf 981871590655615122) (lf 11274936360) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576050203) (lf 123709890863261) (lf 141304358887615)) (node (node (lf 29140078338083) (lf 139650460008506) (lf 29140078338083) (lf 29140078338083)) (lf 34638576148527) (lf 8707908163813707907236) (lf 3178789))) (node (node (node (lf 42334217805837) (lf 3391845) (lf 42334217805837) (lf 42334217805837)) (lf 90671650296583557193433100) (lf 1679555) (lf 69826572574767)) (node (node (lf 83572884127876) (lf 15435874311) (lf 83572884127876) (lf 83572884127876)) (lf 864788446912544912) (lf 122609976533143) (lf 16577650871)) (node (node (lf 121508719730829) (lf 11543371820) (lf 121508719730829) (lf 121508719730829)) (lf 9224227824150620029082) (lf 123710025162911) (lf 141304291655872)) (node (node (lf 125905692565637) (lf 1597524) (lf 125905692565637) (lf 125905692565637)) (lf 140200551866551) (lf 9076870068535266394278) (lf 3375405))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 15302418532) (lf 56628540153895) (lf 56628540153895)) (lf 7084410014100092207262) (lf 1908841)) (node (node (lf 95118293049477) (lf 3457383) (lf 95118293049477) (lf 95118293049477)) (lf 103915728511147) (lf 1925315) (lf 140203773485287)) (node (node (lf 47832447000599) (lf 17046757502) (lf 47832447000599) (lf 47832447000599)) (lf 3557187619) (lf 1108007568553853078) (lf 8389615707)) (node (node (lf 8117414155484147122316) (lf 125355869110316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026805) (lf 9371954918371161129118) (lf 3219847))) (node (node (node (lf 872488965) (lf 3178813) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447494) (lf 15436734566) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 141300197744817) (lf 128108541542568)) (node (node (lf 927837191354318982) (lf 3391859) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 15906480325) (lf 13577312604388730732592)) (node (node (lf 1677910037) (lf 126454038577176) (lf 1677910037) (lf 1677910037)) (lf 30239992635415) (lf 14832853203) (lf 68727732019293)) (node (node (lf 14966841503) (lf 917556) (lf 14966841503) (lf 14966841503)) (lf 33538661785629) (lf 140752589668572) (lf 3244301))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (node (lf 6789194545579406164104) (lf 138552827412566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021381) (lf 1941613)) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 62128917192781) (lf 2056439)) (node (node (lf 10404224882845128286226) (lf 126454307012636) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653869361651826838) (lf 68725987057693) (lf 9445872513899808129212)) (node (node (lf 2886000675) (lf 139650191573046) (lf 2886000675) (lf 2886000675)) (lf 1135012671898730652) (lf 59930430972003) (lf 3244315))) (node (node (node (lf 84122371432581) (lf 3244383) (lf 84122371432581) (lf 84122371432581)) (node (lf 102816082649251) (lf 139654889193596) (lf 102816082649251) (lf 102816082649251)) (lf 127557309087940) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 1597575) (lf 46732801122323) (lf 46732801122323)) (lf 62125695639569) (lf 6241820755) (lf 974935)) (node (node (lf 51129237069837) (lf 125355600674856) (lf 51129237069837) (lf 51129237069837)) (lf 94905178115550791936065562) (lf 1135030266232520860) (lf 9445881521099734106302)) (node (node (lf 55528894308389) (lf 12885590080) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405495) (lf 61029942616163) (lf 3309863)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473717) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 1597552) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588483047582) (lf 7584161895)) (node (node (lf 918828891648401540) (lf 3195245) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739125901) (lf 6241787981) (lf 1144045712696983758)) (node (node (lf 84023517438318590189256710) (lf 10200973336) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388643) (lf 794711) (lf 8523833403)) (node (node (lf 4228128799) (lf 139649520484396) (lf 4228128799) (lf 4228128799)) (lf 33539064504365) (lf 53332690051105) (lf 3293443))) (node (node (node (lf 2483134469) (lf 3408193) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 17047347326) (lf 57727649128487) (lf 57727649128487)) (lf 1153027620231151792) (lf 8255283307)) (node (node (lf 3288473609) (lf 3449251) (lf 3288473609) (lf 3288473609)) (lf 7449468971) (lf 15906480269) (lf 1007715)) (node (node (lf 84122774184073) (lf 92369446043676) (lf 84122774184073) (lf 84122774184073)) (lf 11437512784544503578662) (lf 16846151899) (lf 1711436586065559612)) (node (node (lf 53330676293663) (lf 105565330604086) (lf 53330676293663) (lf 53330676293663)) (lf 95509714816837451367415836) (lf 1859683) (lf 3260687))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 8560118009301034123400) (lf 15033303136) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15369543813) (lf 62129722662957)) (node (node (lf 10403094675) (lf 10201653272) (lf 10403094675) (lf 10403094675)) (lf 35737416622125) (lf 14027432081) (lf 2056419)) (node (node (lf 120407194837147) (lf 94569274638376) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 68725718491165) (lf 14093884496544902529118)) (node (node (lf 15235063971) (lf 12482936890) (lf 15235063971) (lf 15235063971)) (lf 35738356244511) (lf 13134550210374361710628) (lf 3391773))) (node (node (node (lf 10268778629) (lf 3342687) (lf 10268778629) (lf 10268778629)) (lf 1053937981860438178) (lf 127557309087880) (lf 1135037413930598572)) (node (node (lf 46732801155093) (lf 1106004) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783085) (lf 5704818709) (lf 7986798647)) (node (node (lf 85837127663781805736230924) (lf 139649252048936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103916399648923) (lf 69825498701915) (lf 9408965512754617893054)) (node (node (lf 88255274378863047984037892) (lf 126456722931776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691372719) (lf 108203214782563847118798886) (lf 3522857)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 1695828) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779502624) (lf 62129454227497)) (node (node (lf 647185) (lf 3309935) (lf 647185) (lf 647185)) (lf 6936768500368374268044) (lf 7315628109) (lf 62129856946281)) (node (node (lf 100615985504407) (lf 10201096216) (lf 100615985504407) (lf 100615985504407)) (lf 837769598262853778) (lf 794649) (lf 16980599003)) (node (node (lf 4228112407) (lf 1597492) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 6510223393) (lf 3416479))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 15435874388) (lf 101716168335525) (lf 101716168335525)) (lf 581699) (lf 8255266859)) (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (lf 11879702695) (lf 647239) (lf 811059)) (node (node (lf 828746454143238280) (lf 102265050841116) (lf 828746454143238280) (lf 828746454143238280)) (lf 105015777091751) (lf 9224371956933029675162) (lf 139105067180253)) (node (node (lf 35736342700049) (lf 13893025846) (lf 35736342700049) (lf 35736342700049)) (lf 103916399599773) (lf 106993846205060452603936802) (lf 3178773))) (node (node (node (lf 1237127) (lf 3195219) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 15301738596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486466157489704943750) (lf 68726792429613)) (node (node (lf 12013723795) (lf 11543085063) (lf 12013723795) (lf 12013723795)) (lf 62126769446959) (lf 1728595) (lf 1859763)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 105565532782744) (lf 123709890977949) (lf 14093884494345342271550)) (node (node (lf 8338730055520019054755) (lf 126456320278586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956087) (lf 130307766132901) (lf 3178785))) (node (node (node (lf 11342585993) (lf 3309923) (lf 11342585993) (lf 11342585993)) (lf 26941055082509) (lf 876635) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766673) (lf 6376054807) (lf 17114783927)) (node (node (lf 121506572230797) (lf 105564659515436) (lf 121506572230797) (lf 121506572230797)) (lf 102816351084699) (lf 140202833862875) (lf 141304224555201)) (node (node (lf 95119098552453) (lf 1695811) (lf 95119098552453) (lf 95119098552453)) (lf 140200686117023) (lf 131407277777063) (lf 3260715)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 15034081376) (lf 127005875364007) (lf 127005875364007)) (lf 1441187618913386528) (lf 15638257893)) (node (node (lf 1433745) (lf 3457393) (lf 1433745) (lf 1433745)) (lf 8707709974640019669132) (lf 14832771277) (lf 13577312605488510992464)) (node (node (lf 118209782210711) (lf 10201235480) (lf 118209782210711) (lf 118209782210711)) (lf 1387137825643986964) (lf 6376087579) (lf 17114816699)) (node (node (lf 12819095707) (lf 14362001460) (lf 12819095707) (lf 12819095707)) (lf 68723839311925) (lf 141302345490641) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824393) (lf 123159664394326) (lf 97318121824393) (lf 97318121824393)) (lf 1728707) (lf 16040943843)) (node (node (lf 14026940553) (lf 3506557) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 1695943) (lf 2056437)) (node (node (lf 101165338640520) (lf 10469670940) (lf 101165338640520) (lf 101165338640520)) (lf 7010591510958326464662) (lf 68725718605853) (lf 139104127525053)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 15772475619) (lf 3277079))) (node (node (node (lf 13745036271621) (lf 3490133) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816082665643) (lf 138553901154406) (lf 102816082665643) (lf 102816082665643)) (lf 15638077639) (lf 139104127639781)) (node (node (lf 7748434236364146507923) (lf 12214919222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446957) (lf 14698602707) (lf 16913440996)) (node (node (lf 981886983818403986) (lf 13892911144) (lf 981886983818403986) (lf 981886983818403986)) (lf 67623924883483) (lf 139103322218653) (lf 141304358756543)) (node (node (lf 55528894275619) (lf 12885450816) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705591) (lf 9003056068993060733092) (lf 3195173))) (node (node (node (lf 9887797112474236461060) (lf 3424613) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 90673421238059478307651620) (lf 1794253) (lf 69826438324327)) (node (node (lf 85771907383428) (lf 15436144742) (lf 85771907383428) (lf 85771907383428)) (lf 864788446912512144) (lf 1108007568553951430) (lf 966760)) (node (node (lf 846763051944411276) (lf 13892943916) (lf 846763051944411276) (lf 846763051944411276)) (lf 9224227824150619963546) (lf 140202833862815) (lf 141304157438144)) (node (node (lf 774711505958748292) (lf 14362001475) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551866543) (lf 8781695141208057757862) (lf 3391789))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 15435874371) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548590) (lf 62129454243941)) (node (node (lf 112710479093893) (lf 3178857) (lf 112710479093893) (lf 112710479093893)) (lf 97318390292621) (lf 1925339) (lf 131407411994799)) (node (node (lf 47832446984211) (lf 85772107743256) (lf 47832446984211) (lf 47832446984211)) (lf 3557187603) (lf 9076798001593970114710) (lf 8389615675)) (node (node (lf 990895282651824268) (lf 126455380754476) (lf 990895282651824268) (lf 990895282651824268)) (lf 35738222026797) (lf 9371950412022486253726) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 917583) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197695665) (lf 1925227)) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 13758931085) (lf 1007735)) (node (node (lf 2214797335) (lf 10201464856) (lf 2214797335) (lf 2214797335)) (lf 34638307581975) (lf 16846135515) (lf 68727732019261)) (node (node (lf 999903581552459926) (lf 16912449588) (lf 999903581552459926) (lf 999903581552459926)) (lf 68723570810925) (lf 1153045214564942032) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034123428) (lf 139652339056726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953940565910645915652) (lf 68727060930667)) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (lf 8781505959783715651750) (lf 12396716473473078771788) (lf 2023651)) (node (node (lf 10404368998033204142098) (lf 10469900316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653868811560468630) (lf 68725718556749) (lf 9335178535360133824700)) (node (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (lf 1135011022429847708) (lf 59930430971973) (lf 3277083))) (node (node (node (lf 92918464454789) (lf 3277151) (lf 92918464454789) (lf 92918464454789)) (lf 129205167055019) (lf 114362498449544) (lf 130307497500845)) (node (node (lf 29139004497941) (lf 1695751) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446929) (lf 5704933397) (lf 974903)) (node (node (lf 51131384569883) (lf 126455112319016) (lf 51131384569883) (lf 51131384569883)) (lf 105016045559987) (lf 1135028616763637916) (lf 9445881521099733975230)) (node (node (lf 55528088969221) (lf 117660629778496) (lf 55528088969221) (lf 55528088969221)) (lf 106115691405487) (lf 57731273482279) (lf 3375401)))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 100616656707747) (lf 16913031292) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 62129454243881)) (node (node (lf 918828892453707908) (lf 3309933) (lf 918828892453707908) (lf 918828892453707908)) (lf 130304007577765) (lf 6241755205) (lf 1076488969238724782)) (node (node (lf 87421443301523) (lf 100065759117336) (lf 87421443301523) (lf 87421443301523)) (lf 12282388627) (lf 712729) (lf 8255135803)) (node (node (lf 6375612447) (lf 12214255668) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 6510338129) (lf 3318163))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 14362001492) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1153027620231119024) (lf 7315742763)) (node (node (lf 5435957257) (lf 3187075) (lf 5435957257) (lf 5435957257)) (lf 4228243495) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 101715094462613) (lf 94568469331996) (lf 101715094462613) (lf 101715094462613)) (lf 11437512784544503578646) (lf 14967070875) (lf 14020088513050138345532)) (node (node (lf 35736342732825) (lf 12214362166) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 6913040483) (lf 3293455))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 8560118009301034107016) (lf 138553498501216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026932878448541828) (lf 68727060930637)) (node (node (lf 12013707411) (lf 10470088732) (lf 12013707411) (lf 12013707411)) (lf 62125695688749) (lf 123709085556881) (lf 2056403)) (node (node (lf 102814874558611) (lf 11274715176) (lf 102814874558611) (lf 102814874558611)) (lf 106115288604825) (lf 105181121531399715726983244) (lf 14093884496544902529086)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 13134568224772871192612) (lf 3440925))) (node (node (node (lf 11342520453) (lf 3408225) (lf 11342520453) (lf 11342520453)) (lf 1053944579064422562) (lf 127557309071496) (lf 1067481769849749676)) (node (node (lf 29139004465157) (lf 14362001415) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783081) (lf 12544200348022960848916) (lf 7986667575)) (node (node (lf 86322065875085) (lf 11543150636) (lf 86322065875085) (lf 86322065875085)) (lf 105015911276699) (lf 69825498701855) (lf 141304359002337)) (node (node (lf 95119098552483) (lf 12885819456) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372703) (lf 108203214755541699262988326) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 14362001487) (lf 127005875314855) (lf 127005875314855)) (lf 1441187619047702576) (lf 7047258153)) (node (node (lf 9961593105864873607174) (lf 3375473) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 6241755149) (lf 62129856913489)) (node (node (lf 118208171548823) (lf 13087473688) (lf 118208171548823) (lf 118208171548823)) (lf 11363464594523139899412) (lf 1794139) (lf 16980598971)) (node (node (lf 6375596055) (lf 647220) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 12986944728738600452128) (lf 3449251))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 917588) (lf 92919941079177) (lf 92919941079177)) (lf 811075) (lf 16040960235)) (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819243183) (lf 778319) (lf 679987)) (node (node (lf 84122707067016) (lf 105563585773596) (lf 84122707067016) (lf 84122707067016)) (lf 101717107859607) (lf 1810525) (lf 139105067180221)) (node (node (lf 53330676293649) (lf 12214501430) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021037) (lf 15504023779) (lf 3162391))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 138553766936676) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14027382981) (lf 68726792233005)) (node (node (lf 14161207443) (lf 11543830572) (lf 14161207443) (lf 14161207443)) (lf 35737416605737) (lf 5839167571) (lf 1728691)) (node (node (lf 120409073868947) (lf 11274838056) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 139103053766813) (lf 141304358953151)) (node (node (lf 1351717) (lf 12483166266) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 9003074085041039229124) (lf 3244321))) (node (node (node (lf 11342651529) (lf 3342691) (lf 11342651529) (lf 11342651529)) (lf 59926672416805) (lf 12175328519692063703106) (lf 69826572574827)) (node (node (lf 86321931657363) (lf 15301640199) (lf 86321931657363) (lf 86321931657363)) (lf 106114751733905) (lf 122609976631495) (lf 16577781975)) (node (node (lf 121508719730843) (lf 11543273516) (lf 121508719730843) (lf 121508719730843)) (lf 7010609527555859234970) (lf 123710025195679) (lf 141304291885280)) (node (node (lf 125905692598437) (lf 1695939) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309487) (lf 131407143297191) (lf 3309867)))) (node (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 15301640271) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421873) (lf 128108608659625)) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (lf 8707709976289488437388) (lf 15906513101) (lf 13577312605488510992432)) (node (node (lf 6715326495144419672198) (lf 117657945423896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363464594523139899412) (lf 6107586587) (lf 16846250171)) (node (node (lf 14966579355) (lf 15033172020) (lf 14966579355) (lf 14966579355)) (lf 35738221912093) (lf 141302345474257) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 125358687682646) (lf 101716168335497) (lf 101716168335497)) (lf 1859779) (lf 16846282987)) (node (node (lf 14027202705) (lf 3539325) (lf 14027202705) (lf 14027202705)) (lf 16040452267) (lf 1827023) (lf 2007267)) (node (node (lf 101165338624136) (lf 117658213859356) (lf 101165338624136) (lf 101165338624136)) (lf 9076653869361651925158) (lf 68725987057749) (lf 9445872513900345131228)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 15504007331) (lf 3293463))) (node (node (node (lf 22541129293829) (lf 3490139) (lf 22541129293829) (lf 22541129293829)) (node (lf 102815948431523) (lf 139653412798566) (lf 102815948431523) (lf 102815948431523)) (lf 14027382921) (lf 130307900350637)) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (lf 62125695672337) (lf 14430134419) (lf 2023543)) (node (node (lf 981886983952621714) (lf 11274977320) (lf 981886983952621714) (lf 981886983952621714)) (lf 94902964506261946789871642) (lf 139103053652125) (lf 140204578693311)) (node (node (lf 29140078370853) (lf 13087801408) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 9003074083391570215076) (lf 3211559))) (node (node (node (lf 86321394720901) (lf 3457381) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307651596) (lf 1925325) (lf 69826438291503)) (node (node (lf 1237015) (lf 917511) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 999917328870719638) (lf 2056315)) (node (node (lf 990878240020267148) (lf 11543412780) (lf 990878240020267148) (lf 990878240020267148)) (lf 9224218816401005428890) (lf 140202699612375) (lf 3162371)) (node (node (lf 1368103) (lf 14362894422) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 9076843046387410583718) (lf 3440941))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 15436636262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548574) (lf 7047274597)) (node (node (lf 112711552966797) (lf 3228009) (lf 112711552966797) (lf 112711552966797)) (lf 103915460059301) (lf 1053962173398220994) (lf 140203773485231)) (node (node (lf 47832447049751) (lf 92369177608216) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 712789) (lf 8523833451)) (node (node (lf 2214846491) (lf 11543642156) (lf 2214846491) (lf 2214846491)) (lf 35738222026781) (lf 1843297) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 1695856) (lf 1384489) (lf 1384489)) (lf 869299194305118384) (lf 7449976939)) (node (node (lf 2214731789) (lf 3539315) (lf 2214731789) (lf 2214731789)) (lf 3154468903) (lf 15906611405) (lf 974947)) (node (node (lf 2214797333) (lf 138548666662936) (lf 2214797333) (lf 2214797333)) (lf 65424633159703) (lf 14832853147) (lf 1711436586065690716)) (node (node (lf 35736342749213) (lf 17046683700) (lf 35736342749213) (lf 35736342749213)) (lf 68723570810909) (lf 140752589668560) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 3342667) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560081976655523119240) (lf 125359358771296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15369609413) (lf 68726792478765)) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 12396644407632502292496) (lf 2023635)) (node (node (lf 10404369013426501148690) (lf 138548935098396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288719529) (lf 51132995575837) (lf 9445872510601273245884)) (node (node (lf 11476967587) (lf 13087752250) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 59930162274341) (lf 3293467))) (node (node (node (lf 9731907717) (lf 3293535) (lf 9731907717) (lf 9731907717)) (lf 129205167022243) (lf 1044949476048404616) (lf 139104127393965)) (node (node (lf 46731190542357) (lf 1695879) (lf 46731190542357) (lf 46731190542357)) (lf 91882494582086001678942224) (lf 46734814781461) (lf 8523800679)) (node (node (lf 85835946946058649289785356) (lf 11275206696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105016045559979) (lf 1135030266232406172) (lf 9445881521099197104318)) (node (node (lf 29140078338053) (lf 123158187999296) (lf 29140078338053) (lf 29140078338053)) (lf 106115691405471) (lf 61029942616103) (lf 3408169)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 17047249022) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 7047274537)) (node (node (lf 253969) (lf 3244399) (lf 253969) (lf 253969)) (lf 130304007577741) (lf 7315497029) (lf 1144045712696787118)) (node (node (lf 100615582834835) (lf 102264782405656) (lf 100615582834835) (lf 100615582834835)) (lf 12550824099) (lf 794709) (lf 17114833147)) (node (node (lf 2080595991) (lf 12482723892) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 6510338081) (lf 3326211))) (node (node (node (lf 4630683653) (lf 3473729) (lf 4630683653) (lf 4630683653)) (node (lf 10920940888539839889416) (lf 15033172052) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1153027620096901296) (lf 7449960491)) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (lf 7449468967) (lf 1695823) (lf 1007667)) (node (node (lf 101715094462601) (lf 10469408796) (lf 101715094462601) (lf 101715094462601)) (lf 11437512780695877238806) (lf 14698569883) (lf 1711436585126035516)) (node (node (lf 35736342732817) (lf 13087719478) (lf 35736342732817) (lf 35736342732817)) (lf 106115557187741) (lf 7181475939) (lf 3326223))) (node (node (node (lf 581639) (lf 3244369) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (lf 12027664488512300269574) (lf 68727060930605)) (node (node (lf 14161191059) (lf 11274616839) (lf 14161191059) (lf 14161191059)) (lf 35737416622121) (lf 15101206673) (lf 2056371)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (lf 105565532897448) (lf 105180088500219139439820828) (lf 14093884496544902398014)) (node (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (lf 35738356211759) (lf 13134568226422339960868) (lf 3473693))) (node (node (node (lf 92919001391241) (lf 3490145) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 745549) (lf 1135037413930401964)) (node (node (lf 46732801187861) (lf 14362402902) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 1761367) (lf 17114783975)) (node (node (lf 103914386186389) (lf 100067101294636) (lf 103914386186389) (lf 103914386186389)) (lf 105015911211163) (lf 105784551419033653416149022) (lf 141304359002305)) (node (node (lf 125905424130211) (lf 138551351017536) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117047) (lf 108203214782563847118569510) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 14362992726) (lf 127005338427555) (lf 127005338427555)) (lf 1441187619047702560) (lf 7584161833)) (node (node (lf 1187975) (lf 3408241) (lf 1187975) (lf 1187975)) (lf 8707655931444491223180) (lf 100344827939109294114897932) (lf 62129856913457)) (node (node (lf 118209782161559) (lf 10201194520) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674136125476) (lf 6376104027) (lf 17114816747)) (node (node (lf 6375858207) (lf 1695796) (lf 6375858207) (lf 6375858207)) (lf 35738221977645) (lf 123710025212113) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 16912449620) (lf 128104447402149) (lf 128104447402149)) (lf 1614019) (lf 15906726115)) (node (node (lf 11879456909) (lf 3441021) (lf 11879456909) (lf 11879456909)) (lf 16040468655) (lf 909391) (lf 13651140118577370775602)) (node (node (lf 101165338640532) (lf 13087506460) (lf 101165338640532) (lf 101165338640532)) (lf 100617327796375) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 87046200935750735069642768) (lf 117659958689846) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021021) (lf 15772459235) (lf 3211543))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 10994736881380318601250) (lf 139653278580836) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 15637995717) (lf 110016382146554406048989228)) (node (node (lf 12013756563) (lf 1105972) (lf 12013756563) (lf 12013756563)) (lf 62125695672361) (lf 6107603027) (lf 9224480056518695862450)) (node (node (lf 837756402579759250) (lf 13087604776) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064422427) (lf 139103322218701) (lf 141304358887647)) (node (node (lf 29139809902627) (lf 138550948364346) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956063) (lf 9003074085041039229092) (lf 3277089))) (node (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (lf 59927477755949) (lf 1695949) (lf 69826572574823)) (node (node (lf 86321931657349) (lf 15301927012) (lf 86321931657349) (lf 86321931657349)) (lf 797232803100295312) (lf 122609976631447) (lf 16577781943)) (node (node (lf 121508719730837) (lf 13087637548) (lf 121508719730837) (lf 121508719730837)) (lf 9224227824150620029098) (lf 140202833862871) (lf 141304291885248)) (node (node (lf 125905424130181) (lf 688195) (lf 125905424130181) (lf 125905424130181)) (lf 105015911309471) (lf 9076870068535266394310) (lf 3326251)))) (node (node (node (node (lf 873787397950718084) (lf 3440955) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 15302516836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691389105) (lf 15638257833)) (node (node (lf 1433735) (lf 3539313) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 14027432077) (lf 13577312605488510795824)) (node (node (lf 7896026205551422750854) (lf 123155503644696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387141674136010772) (lf 104576584825608357357961242) (lf 16846119099)) (node (node (lf 12819095703) (lf 15301640244) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 1153045214564942032) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 101716705222821) (lf 126458199326806) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 16040943787)) (node (node (lf 936845489248239752) (lf 3359103) (lf 936845489248239752) (lf 936845489248239752)) (lf 12819226791) (lf 1958095) (lf 2007251)) (node (node (lf 1269787) (lf 123155772080156) (lf 1269787) (lf 1269787)) (lf 9076653869361651925142) (lf 53332555767837) (lf 9445872513900345131196)) (node (node (lf 2885984291) (lf 12214730806) (lf 2885984291) (lf 2885984291)) (lf 139100905906333) (lf 15772442787) (lf 3326231))) (node (node (node (lf 22541666230281) (lf 3178845) (lf 22541666230281) (lf 22541666230281)) (node (lf 129204227498147) (lf 16912449648) (lf 129204227498147) (lf 129204227498147)) (lf 15637995657) (lf 139104127639725)) (node (node (lf 29138736029715) (lf 12885426183) (lf 29138736029715) (lf 29138736029715)) (lf 35737416572945) (lf 14698569875) (lf 1040503)) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665770) (lf 1135030266232520908) (lf 140203773386943)) (node (node (lf 55528357437477) (lf 12885549120) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 9003074085041038983332) (lf 3227943))) (node (node (node (lf 95117487743109) (lf 3539301) (lf 95117487743109) (lf 95117487743109)) (lf 90673421238059478307602444) (lf 1794255) (lf 110621361578709332567638062)) (node (node (lf 30238247673875) (lf 1106032) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 1108007568553951382) (lf 8523849851)) (node (node (lf 990895282651873428) (lf 117659287601196) (lf 990895282651873428) (lf 990895282651873428)) (lf 9224227823600260169882) (lf 140202699579551) (lf 3187075)) (node (node (lf 30239321546787) (lf 15033983072) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833775) (lf 9076870068535266164902) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p2380983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5413c825384a620221abc5b11215094e45587fc82cb0d6c1ab816500ba016c04885af011e081c1918027004a00a4002800104a625320b2c09100ba0d6c1ab808f00b6081c191816500b6024402e85af004e009401480050002094c4854165812201741ad8357011e016c103832302ca024402e85af004e0094014800500022664129c31b10161e5c43e825282cb024402e835b06ae16bc047805b040e0c8c07e8027004a00a402c80050002151c18d85b102ca094e2e585cd0c5a09543f787830fba181c104416586b6023c048805b00ba081c19280ab0152009401480050006000443c887d0f261e5c415885908260e1c0b2825309da1fbc26a87830f6e042a2a3c09100ba16bc047805b040e0c8c1938027004a00a4002800300022014405880d0f3a1e5c3cc88a110fa216c2e585cd0c5a09543f687ef0efe1e0c44487b70fba042c10484d5156a181427687230a8e19622d7c005000216b42d7820904aa1f2c3ee483981f604e22d8c4d902750d5e1ad808f0122016c02e820706460c9405580a9004e009401185b115e620e44a5896312ba254c18d88090f2a1f341ab85350a9214fc4b489610db2198c1dd87730e8d0d5e0b5850f07020d5c1d3896112a225a43b98715160f1b64331873e9073009401380a90156023c048805b00ba081c19283230b622bcc1ad81fd00b220e4484892112220bbc582c1f50c42091a41cc025004e02a4055808f0122016c02e8207064a0c8c2d88af306b607f402c88390bd12bce1cc8af3062a2bee53f882a8bd317a451881f512f917a62f4862104922be61a689e2907316c41ad808f0122016c02e820706460c940fe80ab0152009c012831b100e20243c9879510561f3441c8af38732104a41cc0fd00b220e442f81f515e317944b9485f8bca27a241cc13f0152016c0528091011e00940118059000a000c00085e90c42091c124834d13c223844b982e9014615d40b5850706ae042c12987f38f6e1f2e45787ee8aeb27844ee85350a9214fc4f789e70db2198c2eb85df0d961b442db8447090e15d429945e993d2260c1a685e88b6316c44cc45e985de090a2d8c50706b6023c048805b00ba081c193832501fa02ac054809300b2001c00280030002042c3db87bb0f061e243f787e11072094c12a8209089e0d5c2d8862f0fe6104c414879d110217a42a6c60b134513661a6899086b7023c02d800300020d6c08584d9074613c2239c091000a1fbc2398af289b3023c048805b00ba081c19283230002000c1ad810b09b202ac0548093004e0094011800715e2104c41587930f961fec403816b04fe0c5428c862d08ea20f43bf885f0a9927e64fc801e8a9b141c2a6864f13451536285854c95e3023c048805b00ba081c191800100060d6c0858327015602a40498027004a008c02c8007000a2be4578883f0f061f7457d8208960716b430385ca95f703f4283891b15f62c0630586fa95ff23ac50980a295f72bec4b34afd8c061bea57dc13b069a27b257cc001011e016c001835b15ef13c40854af58ffa214e455887a8ff3271c46e801e8fe7242c4c8894d0bcb0d3409d44f18a0e266226cc0ab015202440478027004a008c002800308de11c426c8391028e095c3e288910fe5136626c831510121e543e687fd02d6124c13f44d989e209fc3ff87970f9e05ac2a3899886b7023c048805b00ba081c19180ab0152024c01380250046001c002800300021edc3dd87830f121f043f7883f10a61f841048af108e6051c579835b072202ac0548027004a008c26c816b0f9e1e5c3ff827f09e319444d144d9811e024402d805d040e0c8c19380ab004e008c00380030926151c13f87f90f3a22842f284f109b1179635b85e50df511ce239814104ad2bce41f87c10126023c0038003028e094423a4af187460c5440487950f9a1ff40b5827f092614643168474840f001400180010212081c3dd88910fc12bbe45f874c8fcb2a743f2489591822252576c3db0e9d2bae04a84750f4e22bc41f4ae98e1e1cfa573caa908352a861e98aa1082921be438886e95cb2a9c44b4ad595c6225240ccad5117d1e6e3cd881895c7230445f4ae18b6a18742fc4adf835a106a56ec5690e952b6e0e48ad9861a007a56bc8c5102b22ac40a4ad5918220a2569c5590aa6121a568c79b101d2b3e35b872b11422b3646088b0959715243954ac991421ada563c1d50bad2b1641d8ac3812a1e443d74ac183ba0c5a55fc3a5157b07a418b4abb82a6007a55cc1cd044909c61af872904e2105255bc1e3062d2ad626a86b695672a1c45b4ab186020c62557c059017d2ab614e8299038e09b2555c417155320ac553c8b511652a963708a80954723044404aa186562a7e4148a9d9182204254dc00b012a1e0445787a69533002c3c2c7870f092a5e2e48a9590162a4e44e887c95230bfc18c48338f3620ca547c5510aae121a546c0990136100a545c00b08ea1e144548840951312142b24a878f2a2022542c7050e512a0e00587910f1d2a0630386fa94ff22d4403480381de0c62173c09505ce1e94456880294fb0ecc1b7829894f71c5c38c848694f30ee42154a778906007a53ac5550aba121a539ca2d0a1628ba538c9bd0c1626fa537ca490c16292a536c50b145929ae5348a510c16294a534c6110c0e2962533c9bb0c2226fa532c2db0829) (ReplayFast.packedGroup 6 0x21565bf834b168e26344cc8147015602a402d808f0a3a21543c9882b0006000420c83c916f92d1e5a4880d0f32216c28e88070f2620ac0a3813f015602a402d808f004e0094001800115b610641c0839b07060f1c0a187c10f061edc084810b07a613bc49d8a37139628e4539871506f21db42ad8b468a3b051c02d808f004a00a400180010a0e042c3db87830f82051428e851909d92dfe07e805902752df60a187c106471e0c3db832296f70e5c1c1897096f31d3c5bbcae311612dd61f883f301452dce12581c50499225644a888096e30f8c19f4b6f8422028a5b6c39b124d2d260a3805b011e009c012800300020c7c18d838305fe2d240a14b6b87362b6a5b4c397073626225b3c37916cb0c44187801e96c707bc1244b5f8aee140a5a8cb35129d051e0a3805d0042016407e805b120e2d445af896696c316d42ea4b5f92a6057c4ae813b026a0d2407d894f019e1b9437d860b12ca2c9c5aec50712bd2d6e33185d696a301740a38b5112992d0637086e312ca11444af414780b62d040a3890a96b31bcc200833e96af128c250873c96ab1b84371892308a224725a9c2150491051e5a881469683051c5a08b51873202ac0548027004a2b6e18f8adb100d2d3e387873c969b297c530870f0cc61b6439e4b4b8dde1d925a4c5af02112d1e3608740968b2c5c234846b088e13425a1c477097212ec2268464968303f402c8021167a04ea59fc71b06fd2cf61a5898d0dca057c4cc813501f6033c28386fb1336153459389a09677141c4cd4b2788a21bd42804b0b81120a5a56dc7931056106a43dc6ff0ca61ca229fc611166908ce382872a840f13b4356872a82cb17d43b5414782ca03f402d8027004a00a40108233122a232c488890b028e180c30f8621124a248c49086e10b5a2c0c43b887d0f3a1e5c440880b0bd62ccc33b890d12520d1c1f786f306860cfc1068ad8828f016c1198911040e051c1a3890d0dca14fc0fa8b0a8a7f016c119891b00b2016c1198911040e0bbc1238147068e24343728165004a009c05280fd027e242c17f8b33100a1e74408832b078e20343cc885b1232232c29f891f124a21ec05181a50af22cc243dc2131602248a0a3c05b0466244410382ef004201640148025004e029407e813f121624644658915049609340e281f512422c6c051887b121a08541f6814707020e344878adb16130cfc361837890f71b94584414780b6232c054808f004e0094014802300060004491822516060c8443d887d02121e543cb87b70f9a202c3c1816b063a1f0428c8301028d2c6e58d8213121a2c9c4914b3789ba2cc6283891c840f016c119890b040e2422588c27f16221ca2589c89d117108ce07e8027004a00a402c8b3102760d2c26c89ab1666202c3cb887d0466187c31089eb160627a2119cb310466278a578c1ed05d2082c123423380b2009401380a501fa04fc598816502760d2c4d586e509b20bfc59988050f3a204419583c711c2278428789e70466028c0d285790bd3141c4f24233804201640118029004a009c05280a901fa2bc4598813b09b2057c17485e904662cdc15c89e909560e04589854913de1b6433182970bbe129404445e995e22cc40128059004e03f409d84d9069626ac599880d0f32216c40487950f9a1b9413788590bd12ce6106830b06812cde109821113d62c9c4d54b358dca1bea599c2ff06352cc607e80590bc92cbe1f786f30ec52cb628788f29657007c594c437087211a2593c2ff164b16b4303831b152a172a58ac6e50b9b0bfc19544ab85260a5425580888a7f02a402d808f004e009401480230006000458a853f0b9a13b2591c3e701452c7658e83eb16431b241a14b1f803e0834185833a963b0fac19d43598c9618441ac4b1b85da08441254b198f2e202a58bc4b9097611aa58ac53f162705ac3e687951012215c18e86b509d92c4645c8af5913a1ffa578c0fd00b22bd45784b0f8dc22c02586c50f12f92bde17680a295eb03f402c82070b612bce44b87c5916a21e2376c99d08e7143c4cc420782ca02ac054805b0126023c01380250046001c001800107460c7c40288090f3a1e5440887cd0ffa05ac13f82790a32124c316847508e6210c3c187890f6e1f14084810b028e1bb4103435984fe2bd42e74207860e0d64195416582ca081a209c78d0f790c9e235846909321132103c05d12ba023c048805b00ba081c1938005000600044b386fb0c1608243f087890f760c8e283810a82cb0c8c0b2435788a211aa192c6f109fd0c8e0128027015202ac047809100b60174103832506462bcc19380050006000437d854d04121f843c487bb15ed059602c8023004a009c02d805d015202ac07e81fd011e02441038325064e0c8c0b2841306ae242448882ef160a2c2e4908b098fda249255ac6030c3e172c2d6892286af016402d805d01fa023c0488207064e0d5c42fc13b069a21664f687ed8c221bea391c4510bf90d5e02c8023004a009c02d805d015203f40fe808f0122081c05583250646059420983570636202440687950f321f3442d85e980b2029407e85e9027e02a402d808f004a00a401180030002217c310813b069a2784470897303ea091c17480a30aea13b40b585cd8a0e14741c6810b028e16be3db88af0f81104e1ad8357073a104c13c882b0a8f22d43fd435b8746)) (q (ReplayFast.packedGroup 6 0xbfc37289e10702127c02e8091000a000409a80f5003e0c8c4e283ab12e60e944f78715170e2cd41e3832b041212ae30589ec864700940138b33100a1e7440882ff0dca278402e80a501220164002800107160e3c4b989ef0ab62cd43018af1014615e42d1876d13da27c430583db04120caa128c059014a03f424f8027004a00845bf834b069a0c7c4d589e1100a1b9417f82510f3a0d54408832312e604d41d5c3b316ca03d400f81ed04ba0eac1ba837d078e1b2c19581fd03a5127e2f289dc84a3050c07e805b0126023c013802500b2001c0018001095604ec128834b069a278c18f89ab138a201440482ff0e0a1e743ca881b116e0d8c394872b0a0e18b42a28539093d12ae07e805916fe0d3425589e68a9b143c4f3449f8f22042a128c14301fa02ac02d8093011e009c0128029004601640038003000204ec1a5834d13c60c7c4d589c513de2014404880d05fe2cd42ad879d0f2a1e6440d87fd10b6141c08589e50f6e1e0c41f854d0aea127c1df897304f209fc12886ed06c20f1c1ed89f10f6b1db4386c5770de21d92376c6ad0e1a13b424984748aeb190c13f89730cc627a430889ec8a9b1bf4387836107b627c224fc7450d7e1b645938a6a84b30c2c56c420b82d2008402c8029004a009c05280a9015603f412c86ed004201640148025004e029405480ab01fa05a412c899311ae15344c78b650ff60e044cb813b026a03d400f820b073e25b40f6825d07560df4365871d0e3e074c2438239010e0a4a1d5c14902da15d4051420b804201640148025004e029405480ab01fa05a412c813b06962634372899311ae04d407a801f133215344c787fb0702265c0af805b011e000c00089a50e2a156c5c383c7083220ac3c988790a0e1bec085899b0c061ed43bf8823075609bc5ce820b014605242bc81810b42127c045420b84160ad41234b9d932607bc4cf8327160611444d04b8796ca2e1c1bc88558292028a3dec6630bae1b2c2db8a750e891e360f682428a9b008402c8029004a009c05280a9015603f40b4825900ba016c048808f000a000c000813b069626644c686e5060e0f2420c88290f3a204419585070df6042c2a687bd04121e343f147fb82d2008402c8029004a009c05280a9015603f412c86ed004201640118029004a009c05280a9015603f40b482591326235c42a898f16ca265c02d8091011e00140018001027604d41a5899901ea106c4c6801f10561b943c987fb0a0e1bec085899b0c061edc3c187ef170625b41d98af104ba028c0a4857906fa1b0c36684fe90ab05a401080590052009401380a5015202ac07e8259028621544d2870502760d2c20d898d10520c1c1e4879d10360d8242ac169004201640148025004e029405480ab01fa09640a188550dd92e6e3bc874090ab04ec2ad834b1332106c4c68829060e0f243ce881b06c2141c385899b134e15dc3b685a284b304ec1a58adb07020e6c1c1825911ba240446d87151666201c3c9882b11ce015c4718b350832180c1e9846b08d2240c24c84d10ab61db43a086d9089909661cb839b070204ec1a5825910aa2c5c4d98b438c062cd242acb4310a92e663f689be9687052409a80f5168627044d7896f0e2a2d9400f8b8f84ba0df25a1cb33166a201c3018793165220ac5b28419078e0f4c59e837890ab028c5a189c1135e25bc38a8b6505d2096c1be8135029a05b442a801e96872ccc59a88070c061e4c594882b16ca10641e383d3167a0ddc1bc8263029a007a12cc38307360e045bd89d7171e04ec1a589a91666202c3cb887d100e1e4c41589c9138e156c09a89cb01ea141c00f89cd04b2028c2bc85a30eda10641e989d884b307b412c820b05d22bc414a8b050c06190c2e789d0967b1c5438d8a6290bf143c47547bf962e18845a1457585d20a4a0b4c14301fa02ac05480a5004e0094011805900422cf40b48574864703f4055805b0122023c013802500460164002800300022ccc40487950ffa2e0c57c83230fdd15d602c80fd0ae91e463df84750f22211a2bac5e5126912ae2878af882d3008402c8023004a009c05280a9015603f40a18b3d16fe0d2c1a684d913561b9417f8b33172e0c5440489c507020e9c1d1879513de1f3438a8169026a25cc4ee88e116ca2784255837906fa0aec051885f13c627a431081f50ae92e5e180838d06292e5650d850f14252c8e1f28b229727143c50d4b9192de2dc44b94b8f939e143c4e54b3d82760d2c59e8937119a24e449789311666201c3c9882b15b60e041cd8383072e251c499892d0e2a2d945c880a3171e0ddc1bc825d15752e4612d8377171f0f1c20c4b3d82762e2c59e44ab96ca032c00f81ed04ba0ddc255819b171b0ba40514b8b873214760b3851d063d2e261db8740970f03d400f830f04c605be1bb816f06fd2e161fc833e90ab07b4149431582ce0c5428eca870f99050e02e8855129a017442a8143101a1e6442d851d12b92e0e13c827f0c5a095a5c0c4c90b512df63888713090d2d9e1de874090ab215402d890b028620343cc885b0a3a246a5a4c27f0c9e24925a3c8cb122a2b6c20c838107360e0c1e38927121e1c545b3485581fa016442a85b101fa01640a1880d0f32216c28e8af995f204ea0a3c6e31459050e0a3805b011e009c012800300022ccc18d810906021ee40a187870f85) (ReplayFast.packedGroup 6 0x2c8c12e8b8706ea1bf40a4816d01460bac394864305310d66382836306c209541ed863112d61adc378857709a613fa18acb8b074e254c18a834905fe253a13cc6af0e55098e056805d129a016c48388d112b6255c0a180fd015602a40528091011e009c01280290046016401080050006000409d8359125615d41de8263069225444a7895d06021b9459988051012202c406879d0f2a1e5c3cc881110361ff443e885b0a0e042c4af87bb0f121f8413c838b129617941e384210656082458189630db2198c39f87470e2229d213cc05b0002000c0478029004a017405680fd12ba141c08587b70f0620fc3f7895f004202944ab88d112b60ef41318951028602ac0498091004e008c003800506ba252c13f82790c8618b43768361078e0f6c4b5876f0e1e27d4378876308561afc27f82b70afe028a1aec26f0bca0f1c1ae83610c6609522f2c8d112b6179428789608bcb156c3b98a790b460bac2d8c579014515d64a688d112b6255c4a9834f04b22b6c1c1839712a2252c38a83810a3b05a4051835b82920fdc1bc435991a2256c4ab8b8b172e254c4a8834916ca2c8c38a83b1129e0ddc1bc82ff049e0d6c3fd894a82d3096c2d841678a1e2572084c25b10a902b60568381004e016c0558169004600942ba8359124e24444858109120a0ee41d789090f7a243a084c0ad0702016c0b48023004a009c05480ab0aea24440a18091011e0014001800102ce2e5c3e687cf121e1e543cb83ad10121ffc4848b3317061fcc084449f85da109c15f824a815b00a4013805b015602b40b48021004a0d64493851d11962454485849f16ca0964487890d071e1b945998809101620343ca87970f321ff443e885b0bc914763018621124a1f44490449f80b605a4485802100b2008c0148025004e029405480ab015a03f40a1857512220d64493851d120a2464465891510f20d1c4868b33100e2024405880d0f261e543cb879910da1ff443e885b156a0e941c78909121e2c8c24f837906ea1c7438f825b090e028c04381a5030215a429a85590b2a247a55ac05b02d21b942f2c91b00b605a40108059004600a40128027015603f42ba8359124e2444049808f000e000c0008507021624743db85e50f0620fc55a890904fe191c32a847509af135c29c84ec956b232c48a82ef160a249437d860b12462c9c10784dd003d21e64858ab5074a242443c891a956b242c48d8919119621e42878909123e1ef44878b2308521dc449289290c9e1bfc58847bd86020c7440487950ffa2d2228ec90b074e14721acc05b02d2008c0128027015215d4488814312160d641d883bd121e2e5c482435980b605a401080590052009401380a50aea242c4888919119624541ac8ab5120a098c48783010f7a187c3108923164a24823dec9151196246455a890504c6243c3de891a84c72d9413147bd956a241448c891506020e2c484831b10161e5c43e8507123a2aec3de85e4956b24644658915071a0e8c487890916ca2c8c38a837706f21fee12d825d0ff50d6602d81690042008c0148025004e029405485751216244448c88cb122a050c28e890506b218844908ab510fa1e5c405831d05fa0c04131890e86b305a402d80210046009401380a90286242c28e8905119624541ac82fd16ca096418e890f121a2014404880b101a1e743ca87970f32206c3fe887d10b62b621acc16900b600840118025004e029405481430aea2444485851d120a2464465891504c6243c180831d100a2024405880d0f3a1e543cb879910361ff443e885b06b20d1c4868ad995b2246a574c7ed12412b6602d8169004201640118029004a009c05585751222246448a81430126023c00380030002141c085891d0f6e1e0c41f8abb15b21ef4484827f04f2190c31689f50dda24a41ed83608f7b07d43de4ad980b600a4283891d004e016401085e495771b642f2435980b605a4485891b00b2008c0148025004e029402d80ab01fa05a42ba8911004202a40a1851d120a0d6448a88cb1232098c487887915762422131cb230e2a0ddc1bc814d0292007c13180a29577016c0b480230052009401380ab01fa15d448881430126023c003800300020c0418e8805101220343ce87950f32206c3fe885b04fe09e428386430c5a042c48e87b70f0620fc3768361078e27d449483db121a1be419f49f58ede2ba243cc8cb122a0bbc1268b73049607d400f89211636141c59b891d10f21be437a822486b31ae435f86d91236248443c82ef12120d6449248799232232c5b9824b1636028c283891d084e0fb40d182251047114428247fb9576028a2bac05b02d2050c05580a9014a009c012802300b200842ba890a8fa3192455a8af30d451efe41f84748f230c1c1e483608bcb245449083271606114449145759232232c48a8b8b120a2b6c1c0839b07060e5c493890f12122d9438a85750292127c051860304b62cd448685b187ea0dda2bac91511962d9448c837d06f22d1c12d882b01461e4c1fb88071666243224fc149029a028c578801e875715ec3b242518f321f42105c9f50f7d05a607e805902d2082c2d880fd00b209442f288e086470fec1fe80a284a303f402d808f00b2000c000825102760d3457c850702161eec3c487e10a9a008402c8025014a04ec1a68027069626ac5998af90a0e2794402879d1022))) (q (q (ReplayFast.packedGroup 6 0x22f40518835022a203c09a8c1781ba0c6260ac34d182a0bd403787bd085e04f41f48177078930561a684b917fe0bb403a813b00a6304e08a80a2982312e448a89111196247453d84cf0de2303e5ba876498072d142888c030a0e24742bb85a698072d141378c05069a300c17a82ed181530363b383c515121c6c5a5cb4b0d19302e2d384bd0af6028c604c05300a204ea603c5070b4e12f42bb857b11de028a602c9ed13561b9437d85070c06182c4f289eb00ea0d5a601c721069a10b421783e9078a05e43b48bff097a169a3b4c06f017d1d9e3b486c30ecd300638d8a7b0ab20f125ffc34d085a10bc1f483f107e60f14051817717fd2a2623e8a8897ff014c028813297fb0fa42164bfb8d4e17225a2c50f1689177e2ef86bd0bb12fe6329864f14a511e623c84810abd2fde10986890bf12d1628889e7168a247a5faca4b17e7185c37d4bf197ce2b622b3c5071475158e2b3847b0ac51ece03687b2968b14d41d28a4b0c9e1cbc45e8835101e23cc4ff87210a0e28ec5f886fb0c0629bc30b861108a22584523834d00ea11ac5a2849b05ea2eec2b34bf1874a1aa437286e115822afc4dc8a4912c2291c5f7c21515412fb65f3831897d703f427f4be991ba028a5f3c809040e1caa5f2c63f04d52f8e36c81f70bad2f860f6825d05252f7e12e81d297bb01cc12547518d721af43a84bdb8dfe1d3a5ecc08103092f5e456877d00152f5610a8bd380ea092a5e8c6b90d7a186c2fb4bcf88ca0d7423647a191521e825e6c6ef0b7a1b5a5e5c5010a06136c2c14bc98e0a150c3954bc7873627c2423c84708e92f1654f84169787078c3098230972f16b430487ff172e17225e0c30107060c625dfc2ff065d08ce1c78232977b0e245424bbb80ea04f45b98bb981ee03d400f472d8d5e1acc3968bb790fa17225dac07508d12ece22887cf0bee16ec2434bb185fe1fea07fc10101fe2a6a43cc38910f12c660f18b3295630e3c55847e996321fa25d7c71d0e3e121a5d6c72915ca1a8a5d5c3e702920dd2589c2f305d6028a43ecb1310f92ea6387873114712e9e3d38094863b2a5418e4ba5878e10b25d1c19d02b92e86416881514e91e5e3cb87e8973f085419e4b9d8dca270a420c84108e92e5e3e287e69717045c2804b0381a22c0a5bfc117067d2df61e3833c96f3202c3cb887d0b921a9c37d4b6b8dc229725a4c6cb0d7618842eb4b47822e0d2c19f4a8f8c3a175a398c70f141e28ac5be87110e62143c5478a4e8e631c3c2838a450d9a1cc42888b3712511cc63878731141e28ac5be86cb0d761bec53086030c22295c22385d4951f2a3c5c04b378dc21b9452e89c3164b045c5934b1b841a0cf2430c3850829210e430878988ea1e244214b11810e0a721ecc20107b20caa581c19902b92be636c86cb0b6e2a3c39e4af18896176a3cac80910161e543cb88b710fa1cb435585c895b30e2c55d4acd876a098414d4abb86022b023c1c5b50c3a1e0a55ac117068204dc09d803504b12a862da86f508a2186c2fe4a758dd6080c19549f585b6193c43c49498e0a0f6c3748b790e5121e638283c90e5221b6554841490c7012c026832e90b71bdc37c88559466212e2838a3e907f172435587288fff1824101822c8ffb0bfc1cb8aa08ff70e9418b47f3894e18e424347e181961f4629381588f7b0bd41a6842c8eff02c411682ad012a1e943bf884b098d1ece0fb824881e7002c079877d115a1eca3ddc1f903e2007a3c3c5790c67045427f45e58c66179449f87870f7624f43de89448f9f15c43e6c4db09f51ef637a84510c0624e449b88cd0c22185c4a0892b0b6a17f4107821312761444482807508d611a4267844b0146007c2bc84dd09f51eee283893a8f3b044c051479987a610523c9cacd10351e3655983588f0f250c30589448f0707bc2eb47538bce1d323a8c2150bf918ce31985e5127d18ce31986fa8e8f00ec01f81350e8713e423246338c62252436e86e10dc61b944a1893d126215dc3198905022e1bb622885028c67144449d46318dbe1bea2f2c50f127515d61808383062d135e2d685c886c722bc3c0435d8c3e114a1acc6ff0e510c56180838f063a098e5598728840f22ac45b416d8eb21a3a0a1c6350d1e0b0c15e8376815b114459386d10bf9024e0ce852d0b05023e3a986a50ea10176385835e80b71aa4357874e80531aac35780278b96009654a8316804722ac42b4021901220343ca8799116e216c103400785de1e32002c6e907b60cb2001c7430d761d1a000c05d00b602b448388d112b6255c0a180fd015602a40528093011e009c0128029004601640108007000600044a6826312d204ec18a892b16d6254c1a4894f12ba1b94599850f100a20343ce8799117e216c09a850701ea042c4af801f0f6e1ee43c18787107e218c26b856f000a0e041d2838f129625445b28b2304ba0ddc36686fd0e3a1c7c38d8b27090e25ac4b2848908ea19ec3a5400580520094056805d129a098c4b4805901fa008c01380a90286016c483813b062a24ac0558b6b12a625741a4894f166620343cc885b09ae0004001808f0a0e042c3db8783107e1fbc4af850f12c204d44048795116e1ff4402879d1142206c17f80a501260244003816d12960ee4002416d84fe191c32a8474800b2344010895701ea007c372895b000a09bc1ac895116ca) (ReplayFast.packedGroup 6 0x2e7636f8b9c9887143c288891e988307541234c3f83c6260a61ec50f130130ee17f8a748acf143c2b34207840e08ca61cc109053130de2938c3502f6020c5b24c358a4a149c1bc4c3388ee11fc2af4c318dc61b944db4c2f810205ea616c5111252243437f82ff17d930ae05f84a901021592226c4370899307e283897e982b0eb41f4842a9827271c5698932981f014c028813511952f9e47f8a0b144e141c4038a40968b2d1460a4bab8c2e27b25b7c45109f52dae18d87e904592d164d584ab16692cc638e848695ef020c0b98b6506f9178e1e3837689cf1ac427385ca8bb3044427f44d583ea16d42ec42cd859a1eba255c60311c227844ee850f0a0e14444f389e5122201d416684ab13d5134e3a7874d0ad2178c35b84d309aa279408b84fe95bb0cfc19e811316dd2b1637f8be690a30f8c1e242c9808203ea059c2c90a220e9429a80b313da249453086ff0dbe1cac45e8835101e214455aca590a0e290437d860f12ce0d3403a813b027a045c06e8a9114e1214628785071496290437d86f508a21f3c47f8a0b144e0e943908603059a21d403a80710aca2ecc24389670d0a18fc5608ad901460bf44ea83af1755065e37a8ab48167141c29a82c9032e1c84059850f149e28ec36f87af17e6187c4b047af8dea114443a855f0e97148c29084fa8c7b0854550892081670e94327872f116622d444b88b1118222fc283850f0c9e23c450c8a4f14921bfc059446f8dbe2daa16ec0750275065e29a83a50c9e1cbc45988b5112e22c446088bf059214442c3819705ba237c4ef89f10dfe11bc4f58507016511be28882c9032e0b744f886df17e6254c03a88e113c2277430f85e9059b1bd422887cf10ea11ac5d984870b2e133c3428c130a05065e2c38535074a193c39788b3116a225c45888c1117e204448a89291192245c48c86ff0dbe2fcc4838507123a02cc49186f50c3e1144562887501fa18f45d940b38dbe19dc305874b0e9a1a6c34e819701660b3404a87af104e21ac428856f08de131a562c919122a1bd430f84510f9e21d45d984870c7617f40fe8215177e243243ac4a10936118a337c6f508a216d42fb863d8a060d5e3398adc85bb0b2416e85070a6a0e94327872f041618f445e8835101e09bc3908a4513fa1bfc36f8bf312be01d41a6813d027603241ab8a8901f6010c0208bcf0982167424d84cf0cde21d41e28b23085a0b1c5d686030c22177c51e4875885210bc0cf8af686af01d41a6813b027a032406e89fd074a15642a9817702e203dc243801f15620c644e682fd0e3a099c1be42dd8592082c31e835705b9082e390847708fe28ac2b286df17e6256c03a834d0416209607b813c8c7b014c028890302761b7c1a68bf311a10d5e50786df06ae0f865f9895686af01d457e8b2885bb14d41d2864f0e5e22f441a880f116622d444b88b1118222fc164863d00ea0d3409e80dd15220d3403a813b022e04f43278721138623644d886ff0dbe21d43a5874d032e0b7434e869f0c0629c4260835685bb0f1c13782c705ba0b34213809502ee1eac1e2889106aa20941f048818c3e114423484fb087e134c27648758ce619dc4de86f50c3e11445d984a108d11e3e1f683eb014518f629a83a50c9e1cbc45e8835101e18f456286f90692045c09d813700d6037412c8ab1063e0cfc0ee83e312a118f629a83a50c9e1cbc45e8835101e22c446088a110221b9417f886317622fcc37d8abf0632079c0ec896b12aa182c27280ef01c6002c37f8c230f1e1adc312882710ea16ca164c535168a18f45988c1f158a0b244ad895711a2141c403895e85931b943b883a517e6289c50588ff1856126c2678a7b16ea0b22403c7710de215dc2d3849b099e29ec60742c985fe2b0440388b50fce201446088811022077461585970ece1d9433986ef14b2183c1644c2b8b4e15dc5ffc50714812b161d2894f17fe26fa2f7c507136d0b26372850710c6080c53a85ef065e08b411784330966113c0c980ab05922b123cac795062d30a60f481dd12c5309e17f8ac0984b1b343b04b5f8de22d7a611c95715a624aa610c4370872118a60fcb310c7a30564a989ab18171b945f8cbf313d92cc631e8b45074a14d45988bf112a627b45ffc64f0c2e1cbc45e8835101e1bec3548ac097e31bcc13787210ee20d241f784290fc21b3c19f811717e212fc25e876697e309bc3908c010a0e27f23f0c3ef06921dc4214842d0de61d943b185970af60adc60580b9027a04ec0bb80c9078a2a243f080fb06120dfc008826a96631bcc31e8b450a220e9429a8911120e1dc41f78b310eca1bf438d8bf1121d2cc62bb8b308c7b2d14288826f0e422ffc3798c150c7a245448888cb12320fbc1a38c1f0eca1c6c53d8559078a10a260fc57b085a307617a8af68c7b0d2c60883ef0f7a10b4176863d0b2e302a31ec6f30ece1d9425f86cf0c7a0cf410a868c98370ffc20080a29833133c2d34c158ee22444608c34b0a0e2794606c075180b045c09d4c03869623844ee86e30dc227944f58ab5842a2ad25ffcb450a222ffc3b8859d180a24425ffcc0309362d142cb84b90a2209bc3908507182230544f288ef069a01d4267813d17fe2dd4176842902ee303260ac49b0b2e12e41d2826f0a6a1c843788c1513ba23844f689ab14f6193c17f8075099e1d943b0872f0586)) (q (ReplayFast.packedGroup 6 0x9841bb4207840e20220bcc47913c22774569812f0a6a0f1c4f6824107020ecc0bc89c506021c1411988b1117a230441a881b101e0d7c5588317049e03ac0ea8911052e19744f4861103c61bec4a986dd180509064f683c713c2277456988e10aa614d412086430fe619744f486110c6227c41fc8c1b138a0204180838f052607543ca424191c227844ee8535048227141808705071e08cc45888bd118220d440d880f06be0c5c12781d5052911e6097854d180e2cb417982eb07721c84619847901461e3c621834918561dd42144c2b8de6044c19f825901ee01ac0994c21920e078c4904c07965a301a607c1f51241301e097854d07721c846198b458ace310c08b8349084e04ec038878e95ef078c52947d384ba007a3d7c45113d51e9638e86350c721d8c364837684832b4c130871d05320ecc57b420b812a1e9445687d2825f02cc5a287af025e082c1208be78a222422120c53504823174288890d05fe243c5ddc5070a22247448283a701de2e1c61686fd0ee20fa43864241848222ce288890c8483090417783511166312447f48b38a6a0bbc60782f305fe0ee42ac8bb9116610a43b885070a2224944878c4f04652ee617982eb0772028c591814906f609841428ad302f6006c00980f88483090428888ca848309042cb48078136026420645978a2224945f989068483154c2ac85350e42165c4018241116629e43b885070a2224944948915123a243c37f823307b6201a459c3c716ea141c28889251252245448e890f0dfe08cc403c8b1118222fc3a686fb0ce619dc30187db1245200e28889188483154c2cb83b9164629e4213859d100610dc21c8c2104821192401cad304c21c741bd837702e62d940f982928b2f133c0398c2a825f14d4105812f12ee23544bd896f130e0bfc2cb892d170e141c37f897f100e262a2cbc5971166200a5a5c6830ec522ce4bd88d505da0bd41a68075014604ec08a8c1e8b2f23544bb859710072fcc4a54597869a2bf45dd412f825e082e3728c31173a26bc46d89b3100d04be3908535025e0bbc6078803151231742cb8c5511ba141c62d820a8b2f04bc179880311661c84544853505de303c1758597177231522cbc7710e36301c2cb8b4b0ecd2ee617f8c5118ae1bfc2f28b87874e03bc5f648b3883e302462548038a6a04bc1778c0f05e60bac163815f10062ee462a8507170e1dc45f38c070982165c3b38c61116a22cc1198c5e98c319cc44b86a117e6182c611868312c92e1e2838b86981f289c5f9895a977304bc17782eb05e6200c1dc8121181e028c5dc84390a0e27f462cc1150af213f2607c8e3181d2ad62bc84fa90070f1c211841f18120b3459180a318aa068c0cf85a70276117427e86fb0a0e2ad430b895e859b12f425c85a6825f1c8429a82cd025e2a2423b8803075a141c62c8c550416317462fc8dd18b5317611988bd106a203c2f280ef1561316e4e388071399082e17f85071766313c1054c59869a01d409e813b019203ec0f98afd0499200e213842b069a1dc462a853505fe314462b8c59117a20d440785e5074e200a62cc6ff0a6a1cac1d385e498af2fcc4b54c51928a29841d380ef0dfe2fb2097c2cd02420ee4628812f11c6239c607cc0f15a605c4130837a98a30b341dc8427069a29e43b88c5118ab26fc629cbf3129d3146283834d170f14d417f820b170e313e45888c1102222fc37d8bf30c061844305895f12a225ac4b289630e0a001407e866e970f08cc626420b93aa2ad41ed8a60825f1c842a982cd14f2167462783b9084e0d342cc87710a0e04bc1058b8689fb13f43638502970f2b4c628871d01ee2e1a097c437087610e44fe8465025e13f2628cad304c21c741bd837702e605240a68b65052600dc3dd8045026a1194236811f08a2188a627c07118550b363908421059a312c00a8053001a014407d813498971c8423b8a8916ea2c8c5d988bd106a203c2f283a701de0c6455882ff13512ece29a8233182627641d3847f8dfe1caa166c2cd00a6014447f88db02760d3462442cd8ab2141c3908421078e14d423f82cd135e26cc4db89a916ea1c1411989c31162230445f874d0df619cc3018a710fb71bd45d942cd8a0e0f1c29a872105fe2ad462588b1117a230441a88111036203c19588630df62fcc30186110c160b34382838f06be2ac418b81bf054e03c410481eb0fba22bc3ed42cd9392271c4e6895113a601d41664c4b846627244e38b7513b21bfc393864913a2312c626cbf312a1312e1a6862117752ad617f85070a6a27545f38a410e0a0e3c1198a61116222f44608835102222fc407832d0e9e2ad407e85690ddb1bd4376447f8e4210841f48b230417082c513447788ee11fc2b24421899e01c405f8c2b010201fc29085a7084204ec09e80c901f51ebe62180b3187a2d143d782ef188f311c3728c44977305241bd825d050a2ee40bd4c4991a222463728bf28f5f311437287ae8f5722443d54c458a1e26e23d7c721168a1ebc2b183b9084e0d346234a6f8ed61a2405147af988a2cb43908c3316ea2e7437d850f0ace180c3d78a6e988b1c842b183b908f2025c04d82f300e2020405f849b0abe148c293852102f603d407b801f188a311c36e86e50dc230c45b789bc988f143c5facbf512c131161a681ed16e6001c149861f15710dee1bd86cf06e9) (ReplayFast.packedGroup 6 0xbd41768179014609640898069027511de29a80b3025e054c4b9800902e21c841a48429078a307c184897306920c8437c8117172105e64b9834912f6235417a817915b905c61f18c5d12e1056e00487210ac625ec46a815b0ee216744c589870dbe2fcc4a5817917ce0d1c0b8878f15ba109c18483c482f31be460f417180de1da409e84a9007602320adc0090e422f9c1a4842d10a210ba004cbe702e205e4212853502be00244bd88d512ee056c4a584771879056e17a82ed02b6028c07a80f702262c7a0bcc17917cd11de3b8898b066f30b44c3417982e214d40af80090692109c0bb8c3d0ee2262c4c3813d0dbe2fcc03a894a82e32f9c29a815f00120d24216842902ee25dc46a897b0e42056c4a58c3d130e185c318898b18021f820adc34905ea0bb40518113026601a411d8259067500264bd88d512f2234c1e383ef07c61e3c4c58971014a1bfc36f8301071e08cc45888c1103622fc02e83610e9a2f6c31782ab0322146c04a87a7115e1f043f78145001209520a9c12f0a6a05c40bc815314f60cdc0a987210ac60bac1798c5b08ee0d54184815b084a317c0cb81a58a0e144448e41978df2046c19f415b8e42158c23b833705d60bcc0a983ad18b60c2461a85650936141c28885a7123a232c2d84153866e0bcc17582ef0e4211dc2b18349032e316c051811302a62a242cc8137034a149c065815a95131c842b1833705de0bac1798c5b08ee0d240cb80a302a6044c544853515a52a26379857b16b21b3c3b2415382260d240cb83ad06122c2419f833b02a61bdc10f81371103004407d45258a4a14843b24421894e12a414c4337866e14d453d88810dfe0cdc21087210a6a0eb41848c350aca129c254829d03aa144448283a701de1cac559831e91030cdc29a888114f731743d74881866e10843908563075a10ac3b88511125112ae029805512061bcc1a244218a6a0fbc1f184ab14f60f8c1f783c70e4211dc54485630a6a2ecc45888b7118222ac45f885709561bfc36f874d17b615a421085070a222474482892500e61be407786771102248a210c3ed07d60f8c62e8be8866f1c8423b85630a6a0d2419b8427085a0eb43b8859d08422b4e2558a7b8dbe20e662e84d38df6275430b8950895731744ec44218692065c2838075027604f408b810f13fa2f3c02180fa866f1c841a4819708ee158c210878e832f0054029800d00a220e20bcc3c3066e14d40978171126a0e9c23c81790e42158c0cb8953075627c425582fb056e31744e285070e3627942bb876a895714d40978171126a0e9c0cb8953075627c423c81790e4211dc5448563013631744e285070e3627942bb81170ed6140c228868c832f0cdc097817108f205e447089dd0e4211dc178834b15ba09640348196866f0cdc1e1c51112210cde19b89530a6a04bc0b88935074e11e40bc872108ee2a242b183ab13e231744e2850706121c6c4f28577022e1dac281834508a20b0434643ab8dfe1b7c3958507116227944608117117e134c37d861513d10cde2888911025e05c423c817911c22774390847715120d2c1d58add06120c2c12c83c303e601a41218211066e09b4099803b05250eae1d5812e88f31be42f443ab869601bc0cbc5070276045c4f2417982e224d429a8179138a0c043828b8682f304bc1fc89f1032e05e44a941978dbe2fc20bcc6df09561bea0b8c12f08f205e41dc819705de0bac1798c5b075605c425f84bd18921dc43b341718ab214d40b88a7b0ee2314253dc9c7046622f441a880f156203ac48a89070c2e2fcc31886e31252247453d870c938f14444924171869210a42cc8c2b02e2028a1d5c19705de0bcc62d83ab097e272462487710de61c6c3b148dd822e13f21d5c19705e6316c1dc83ab11c62b4c46e43ab8772065c17782eb05e6316c6308349084a301c2ac80a31772271c61986f314f60eaa630c3b9032e0bbc17582f318b6301c21487710b32317c04e8171177230ca62fcbe901460c240298055067505c608981a502e204da62dc423083e30ac166878e9857014c02885110276232a5f4c9c917d1065e1dc8535032e29e42138771068e0d246248c2b18a308cc45e8835101e2ac40758c4b924a24a461689069893289c5158c2d12b530ae2888c2a986727644a88c2d8c2e18c2615c90f122a2b4a603ca0b13aa2b4e3ca8ad2832f0f1c1dc8535032e0c04382838f046622c445e88c1106a206c4078361156204fc06e80eb02f60204603891911961e3a603c349027a04dc02881170f1e141c50b419787c6065c3d7c511121d065e1f189c911ba1e3c390842082f304bc23c89e113ba2b4c0bc819689a71b7c37d85070c06183c4f2866f13d505e60bc82b5025e14d426982f1017227b44a986170f5e27141198507117a279441a880f156203742888911022e04d23d7c3f90c6227c2269c3c711c2278409785351836028c4f883f70346067c37f86df138a08cc18088b10a0e144446089e51222228445f86f909fa1bec26987ae980701d409e417988f227844ee8ad3025e05e40cbc9ed032e2714596c3090fe70ecc120419793c227745698559025e14d411988bd106a203c55880eb1222065c4f886f314f6141c60889e512a615dc5f9876b0dc21a0c4f5419791c2277409786df0c622fcc305850712a627ac4f2834b032d1e5618482418e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x120c1c7870506022ac44028809118222ac40d88a1116e0d841af86fb046604fc12784e302fe0a5435b80f50512170c5f98a5314161eea097c12f07562dd41e18b9d09a5140e1e183ab16ea2e7409783c70772190c24fc4d309070c04382838f0e5222f441a880f156211e61c780dd09d205fc119813f117a0d8422ec8351041103630a86fa880727543f689d087870ee41d58b75069a2e741e180a3033e0b721e1c34d0df6180c03a849e875704bc1e383b9013602640408bd9081a060406e80f5027e0574296850f07561dc42d143ab9372273c17f8705071e2ac41b08375900a097e460881a825f0ee439083e916462e740408bd9025e060407a80f714fa097c040812f05122fcc37d8a0b0c2a1eec5294289929e255c4b38b350f7618444b1425f8ed22f840fa849d003e120c33440b38166097c49a85111222152462e83ab1389097e12f89c506ea02cc137850f13ce11e41e1425f87862784470828900120ecc4ee837504be06040598b2d02a2121c0c287210b621c6c3bb850286eb143c4f385c5051202cc0048375056a0024390840903461ddc2d1437591c2278422e8c1a8513100c1e1423986120ecc59681090c52021c144848702a20dd2084c239052e04223aac081025e18a60c281810082053407c41eb801607ac3be88ad0fb1100e20189c50a1e279c059826f0eaa11e63c284790466141c45e89e5106a045c40786fb1562037409b834b1756254a23cc38f0e0a0c044ef89db0a72151427484e31562201440488c11156228445b86b70df61ca431485c308ea20f445688890cae2fcc23c47858dba1b7c37186e113e227944f581170aee0c9427e86d50d9a05960b283448eab100c28789e7016623844f0800908ba306c4f886df17e211e6608895288bb026c04c84090eaa1d6c0b8440381661e141d5c9350a920e9c23c830911c20024390850f0a0e279c4f2811708060cfc1a2834b12a60eac4f8871b0aee168427f84fd0ed61374228845d0582087c44081348807143c4f388e113c2100a3c2c3b3016623844f089dd00121c8428789e70b8a2cb40bc8297030206140a885b1090e1c6c24e87770b51171628789e7016623844f080090e42100e1fc83f507ee1ddc3aa80a2816726ac059893501de0bfc1d38319101222ac45b85490dca1cbc01086fb0c86171421f860313d2177c4f681f517e6254a059c0b307850a5e1d98087080504261d98109030a06041498151029a18e407c8487006a127405f423987660a54588829d04ba0984041801f090e2d940a6871f06f102ce4d580b3052e1e144e286e50a0e27944f687a7046622f441a880f0df62fcc55886110c16254c06e89e913d601d409e823915411e9e1c787050dca13a45588809115622dc37d8bf30e52180c308860b12a6190c4f489eb05e2135422387a68f832304564478593ba278447082970f0a097e1d98087050a020c12f478593c223844ee83b300121c840c281810b62054438d871d0eee121c281cb810a990a5e17f86e50a0627143c289ed052e021c28389e50f4e08cc45888bd118220d4408880f0df62fcc55886110c16254c06e89e913d601d409a8aa101fa07f419747a78a0e279428789e7071e1c1417f86e511c227844ee84e909c62ac44028809118222ac45088b70d6e1bec5f987290b56170c301860b12a6190c4f489eb03ea1f6c55084510dea175c16086bf156a028a14bc9c513da143c4f386e50012141c4f28297046622f441a880f0df62fcc558860b12a603744f5807502fa04d422886f50f9e2c0a14bc50713ca27141c7870505fe1b9427484e31562201440488c11156228445b86b70df62fcc39485ab0b86180c30589530c8627a44f581f50bae2a84228829717a2084c107863f04d91e1628789e70eb302042678071017d1d5626785a88a070ecc47089e113ba0024390850302f21ddc38d85b117b2061414884068b630ecc07a80f7003e2d942b1c25d06ed05e61d981790ac616c404380830512097a2d8c3b3187206022b1c3b301022f6414c80f501ee1f4a281c50f13ce1b94004850313d9101e0848087080d140e47089e113ba1bec5f9861112a616a44f481f50992133c203c3b302f20424201c0830516097e5b2837b06ee0544598410987660604084829282f30ecc14e808102f108fe38e837682f30ecc14e82951622020c12d825d04c22d94051801f090e052407a810d09be036a059c0b3056a26ac47089e113ba00242038179151a100c0d1819f0a1e279c28385a30b4227943aa84c9064a140c17d86d10daa137426d845d090e04d409d80f7047e08e400f825f03a5101e15a88e113c2277420380a305e2054a254c89112a511de332865d090d101e1d9819b0302021c142808316ca2ebc1be4405828a002c3c287c2816726ac37289e113ba0024059840502f21d6c3ac850f0a0e279c4f285a10df627b426486030c161f6c4f54405876626ac05988e113c227740048405064627b40408bd9025e03d43dd8b350c2227a2202c7210eed05e620380a1080905c626785a082b713fc36885f8816702cc0a9cc0b12a504be1d9818106de0a4a059c6e50012143c4f388e113c21bec2d185a9034601d426789ed0146184415f8b0513d100263908535016604bc0a9897312ee23544bd80090ac6056c0b8851112120d2423b87711316261c36f8bf31296) (ReplayFast.packedGroup 6 0x142c50b485d86120fe459f47438e861682240c311061e120242bc303060a2a62428c6df08de08643ec481d8e3e20741bc484982920fdc1bd484586120fe441ec71b06ed20e61d682eb05e6209a41ac9630c92259a413cb23014605241bd4821861e0df22ffc2ff065917ee2fd86c50bfd20760aa84809037284c12e82610026204600d87ee811300fc044477d83161df23aac3b30ea914761d9851c862b1c1418a401f91fe007a407c8f310212026480880e9007232c404480191b6200a3fec8e110011fde46b87fc8fdf23ac4fc47eb91de1fda3f0c8fb0fdd1f7e46687ea8fb723dc3f047d992061f7a2e2c8d10fb512ce46a87d886bb12ec1ae448791ce121a21cc057087110ce02a85c4844312ec110404f896610cc027448791c6121a00ec01d090d004e00984868037006c243401f9416007a408c9ff003d203e506801e9013245400f4803935e007a400c9dd003d1ff64c9801e8fef27f400f47ef940e007a3f5c937003d1f86501801e8fbf283c00f47db92ae007a3ecc977003d1206240801e887310e400f443b8876007a21bc437003d10f621e801e8fa7209c3fb47c9904e1f2223ac86908e902564348094801721a400547c790d21f1a3e1c86910cd1efe45488868f7722a43ef47b991521ee23dbc8af0f7d120e45784828f6322bc44547ad906a1faa3d5c83510011e1645587848f0322d43c047a9916a207228fc8710a3d02d643880b4892f227424b47a7913a226a3c5c89d11051ade45386b68f0b229435b478191461ada21ac8730869147e42e851e892f212424b4475908a11d205ac7b1016902563d680948eff1ea404a400b8f16002a3bec4b10efd19be30d866e8eab120461b474786962b7207fc04b01fd1a4e01987468d231ba43fe451d861214720a1c4bf02851a3e36f8b368d1b0e7c4fa432796520c9a345c43d15f102b637a80ac8d03256c611467f8dde2fda26ac61d09a919a64e48c128ba3197c56645b38c0e135a1aec43906b905a61848168800b0c1c0024209809a082221ac4350b6515be25b867e889f12dc3404445896a15ba030c431088901260248060809f013c22744c78962131a262c4b10989042e025810a84730fe411c44d18972134208fc053023d0476029811c8b8b0ae455c422380aa088a10fc055043d170e25f868c843b015410e422580aa08922d8c56714e5160e25e858289c310ec2704597897e1a2a2c2c4bf0d1d160625f869088f312f42c24453897a1602110c43908a504be02a822081670af45f24093897a024a003c0b30012001c097847889a7133c05144a38b5a17aa24fc771085911e628785070bca152462e8a7b1392273c4e683e113b21bfc36f826d05fa0bfc4d486f90692045c19f813b107201bc3c743e18ee205b62bb85a2825f00240b680b3075a04bc23c83e30856109c1a385111886241c3b883e1124911e60978007016614446218905121a152417f8bba87d71bd422885f6825f02cc1d6812f05130d241f18426825f001c144812f0dfe141c1f58931136e0e9c2a480ef04da1cac35a89bf116e22ac42b86fb17e613b43018a71129e10fc23bc45117690fae37f82ff04da17921d5c7ab01290d8e00583630f6d0a2635486a50dca24c4136c549170d04be05983ad000e1c842878507025e0eac60a877117e904be1a68427025e2c8c1f4806f148a04ec09e84cf022203ec01d80be821319cc3b54007800e200c08442398de61c6c3b541098212001c05983b9001208e4144826d0856109c3b883470a22312a1f0cc2d125109b61dc83eb07da1e3c0408181030a032c07c815d00220104242826c8513042405983b9168908e60848007016600241f182390a222452084c0071006001c45980070dca165c17f810907c2001c05983b9001211dc21587710a222494494890f0dfe0e3c1ed828908f2190c3248ab1124220140fa88c1052a206c127805c89071e040054477877211dc5ba83f307e202040c081850196057407c8485002207cc1364477878e0bfc37283b90a222494494890f0dfe0a2423c8ab1100a101e37d829791821a4c577410987c2001c05983b900120a5c21584270ee20d445ce86fb0a22245449281090c22303a1f0c007188509b6136829287870194121429787721d545914259903a22d4461417981ba05fa003c009000e05b625c84bd0b422e4a097c42f084e0fa43ba400781660ee40048721025e0d242178427078e0fbc1f183eb07da1e3c0408bd9030203d407b815d08f6121424085310a5e2ab400f82590c8605b433487bb0b720a4c0e6800702f211bc24f41798dee17e42e886d6800f01bc003412f81660ee4004812f0856109c1a685b10ee22e740bc8c55052e2e7417f84d30b860f6c1d5cc5714c10a5e5ce8297173a315214bc6430a0e0a5c1d5828918990eae17f89d90e0a0e3c6278728852f29844ea828987b6120a0bcc1790a0e0eac14489af136e0a5c1e18181030a1b343618531026204b427f85c508ee2c9c2cd84a30c4611b2144cb9d05120f845054289852e101c1e181810a62053459a8477051218a630a861714a50eae26783aa8b8b2cc41e145b181660ee40978427069a311a281c61516690eae0408bd9026202fa0bcc3ab02f10f0e2d8829703090eae50589af1122255a097c0b3077200241e383ab16ea2e741e18503025e0c042e1c70508f2)) (q (ReplayFast.packedGroup 6 0x78c1164c8387aa0f5c57546458c8a320a642c2d3114e2bac641c7010e51320633c867515d531fe01a8041049131f636886c5171531ee1ac83d3155531e61cf841498ef0c2c37b8219068931d63a286cb0bad31ce57d8798979713f42808bcb0daa068c0cb4c71827a032408f4c6f8e0e1c245754ab583c62ad2636c419153e17fa635cafb063131a6325869c956f0bfc55b4c6787e2170a632c2f5085d21c6438832e98c70b0c2e14ba185c20f4c5d0879898c32b5c4ff4c5f83e207e453b4c5d8b6a17f262dc3d10356105a61fc389187d314615c8c5098af31544048563861e158a62ac311029a0de2627c6e901de313a628c1cd04d5313e1cc83d310e5313617f83d306592dc61848b708f0f1b54364878681a7034c08f44d38b4616a42bd84d298971abc3a6479d86921e3c19e833f04361e72624c30b061a10da16bc1df05ae192c5cb4ae795ce1cba623c6870ec530fe1cd898e91732a4c45c872895cb1ca4572869a987b19240f1872918732acc18b4c378582087261ac361018e1f261af83610c5a05143e488469867046426e8b2695bf0b8456f41298252185c51a8617138d30ae35f85d49477114451d4c1395422742537c56917b504a653781290a22144c51786fb0a1a1b7c2d18a2d0aee28e21e5c3cb082e061c1b04bc394822a8452c43d9860e0f62094c1290f5e272a167c2cf07aa10525aac6f70b7a08642fc4129825229be48d891911961bec62181a50dba1b7c37286e1125224344918b550aee13ec2d084fd0d9a133c08d8c1b14dd04a609485111332304c51a89e30a1a28b42898a2f0e422f0c3bb8a3117e61b743708a330aee16d4228861b0b421f3c45a84c91021308e1c4838f132122361ed874c8caf195c23a888c982b06cc20d4c138c62144c51c8771145d210e33a874c8a9f210c2a74c11831e0d82607c5450c9a1c9a431c86311b1302e25884b70d35301e2da861b0bad04a60948b9097cb136c36b4b9192ba2de6288890690471bd441140ff865603fc1964ad98106011a094c12911d7249c2888a36829728a400e801300362022094cb911396246c5f28c011236052c51a863107022ea451c89990252278c59a89b50a2614341f78a2f0e1a28b2094c2e1178628c436c873d0cc625f456c81dd101629fc3cb882b025208c20a5ca350c62000c321891b175228e43a086d9146226640f18bc313c62de456c897d0cce197c4cc830111d6284c18b831b071a03740a5893a9787078c17085750706202c53f879710562f0c094c12908352f965f28c018c2e28d25f2cbe517ef18c451c4811942620425f2c76d176b144c5174b91972214445f28631176923de38987111232004c47b4bb5976a24a25f2c61712492ed6621816d0349052e0c2814b17692f465298bcf8cc22eee513801d0026006c00f4bb98c2a294a5dac08116ea10aa5d9c6e513192ebe3f88256972314445c848f792321c4438988f697232e444924bab8362105a5c8cc2d12521db46214861879a21825c3ca610eda292a2e3c66314a510f621d843d0dad0ab616882ad056208b42e3869c94171bd430d8a0a96cb198c36c874496631c2c0ca8b3096b3062c0c6874e968b1c2c2b68b30967f1c2c1ee86790e992bce4ad8af2966f19cc2fc4ad387062b4a579c013003a006c2e24a0f879a283a40cc3bb15e50a3e40c841682970a3c58981850302032c0a5801301f12cc61ef874e9653111c30d85d4963f028404c82fa95ab2b5434e4b118e22196c3a24b0995f60c5a408c01310212be61e386730ec52bce217842907da2c4a4fac9e113e92b4e5e083cd15a52bbe57d84148fbf004c3ef4add83ba30fa569cafb082d2b364148ae3011d2b263c5880a95730f541eb877e956b16b430485c8955b198432d89f9932e27e2546c1df0b912a2631a85c294fb26cc00e80130036200253dc5c914e72bcc34e4a0f8e1627fa506c5f70bfa0b042c24a0b88a216d455085f70582161410e8635038a175a503c0e301e22a2a501c2b70b8527fe37386770e99238600988e093fb21c418d456b8ad615b457549578026255a4fcc01d0036004c3fb49f5803a006c00987fc93bb2b5c3a648e39392238a4d7c82b14fe2b024c9c0eb063105e609f817892ef1b4427f48e392ee238a3fac0fd0009095627e84ff00ae136c26e801d0875002e317800b0fea09524bbc74100061c4438986670025255e00d801d096516be0a285af021524de22885f7122b1b4427d486185aa218247bc01d0036200a473c45108c9238e3a080030e221c4c33388e1803a006c3fc47df803a006c3ef4811803a204207fc20103fe03fa46ac1df172d2336466892d070a24ca466c387073a25c2460c09905ed22fe374832a916b1bbc34185f6915f291c30a8960915b25644aa8a9a91570664068811e91530ecc0408292914f0b4c3228aea914b07f419780fd047b04d411e813690d72b0c43548a38d0616ec320475b8b521d6c2d048a185e20ba462f489d861209740f6820d03a61b141a0833d02260fd4051806f05e2090a44dc3e3075a0d2444e842705d62c4c089889a913b0bbc1a6842691370c2419d833f0d861bdc1bb825d043d222e12e823f0039090618882410035222650d85131231219e4338a1a910f133c05f48838d760de2440c8030a1a1faa439c2ff0bfe0c64438ca7f102521a638f853290cf) (ReplayFast.packedGroup 6 0x18145a88605192e34c2699cb35137d34c659a89bc9a5f18146964d25984a344c4164ba1974227c469289a69a5b11bc37d4ba18dfe27fc5d088c305c21f1465d89e890fb25344b1896912ce25ac4b2887d12a534ae26b89ea8cf7289453089a3141219ec4f644d7932227a44d58a7509ad34a652889a1163226f233dca590cf626fa453c96312ce25ac45389649a4f07c4205829a9a4b3094414882b15c61f1426b8a571a471bfc4ff472d87361cbc45e8ad1062e0bfc39689ba9a43268c68ec2e11299102e32e8d1c8523097400b801105c60ecc18780870102007459183230b7e208438e819b0a3a102c15f82c30522190268fc6670cbe007268ec665003921f61cd887c8c1b0ad468e46058c0a3134528860d14a53136304861314b118164b189670c0a259253ac2ff189a29d268ec83908152b6e32485ce835b03940d68ada9a371cfc25387409a331a943944d1787b622fa68aca7f154e09e418c4b8f81da215a2b5c3bf0cc61c4c3a242e38766054438f8481171d0b4617182d10ad5344e30b8d1190a617243538bf2907b0fa441e4a738cee29ca2d9ca930b65343e0f3885690f72a1c45b887a9a1b05440c04095812a224a685c3e504ca0dda410c71d104118e638f815106f108fe31c823e9a1301f40c24d078aee176626e85d89a0b295c1e989ba8a83150439741e185c228d20ebc1e103ae2a62681c349067d082e10581b697bf0c3c2de81ed17bd331e1d983788bdb18242f64c4d8f3621fa564c6e9189917b62d686eb04062c6456485ec966f07f459b486982a221a2615c6d11855148638c8520913b005c44e4155802a0552338c4bb097e17ea335c66b08fa19c2642c2e519090d5e37a8356855b184c1564029873600a2290c4850a41320625b8c8083ff01340ff44d3859a134a2b5c4b50ad51c8e1a3872289af183426b4c578766315a44ec34b1139209e1d78826915b233c456488b861e222a49cc61d12712f261ca8bc898eb1b6463a4c9d8c3632720aac71f02a92f3e1788cc697171be45c54b298b6a2ca2428c85117392c4636c8b1092f7196c5e745c78b8e261a451c717114522d62dd88b492af25ec4ab4089894a02221aec05706b9088602b8220910f02044434d01839a087a67fc60d05c208b24fec2ff01d627f41974cfd84b60dda67dc22d0fd31fa418b4cf984c20df267bc383079221ca67ac65f0e7d2f165e285cc99e7047c09d40298c9200a2678c3bf0cbe000a40ec07f006e0a0405f426b834614a42c1415582aa0c4400c800f090a2074135837c99df02c4057869e8d8b1b1435c85d699db085437b8c5c87870bd41e14ce787c60c2419e4cc783e60f0a391c61f0dee085422887230bfa0bd41768ce68e47085430f8cc70e451ece31087b2998f1b4c36282150c3e331a675c6210ba9338e324864b19c6269262ec61d18b933a632d873e99cf1b4c3c7819701453396184821107ea0cf2671c3bb12d9338636a84fa99bf07a43258cb899bb16f410785f899b70d040cf833c863b192c0f4831d1971336649e83b912fd335e03e817a99ab014c02a8340848b091465682f89173192445c8cba99a7091401b824a99a307cc1264b1b86162c6a44ac8950d39333e31f837e9997332c4d28ccd87162622665c38f072625b2664c64f06b1331e65e833d049601cc3c7435788a20fac1ab84fa8cfb1b9c1ea867d0e99229e37f8649114d33164f282db12fd330e4f182db12f933064f582db130921f6324887d197532fe228846884d70aec1354cbd80a201541254cbb8c9232e62d686050b9132de25f84bd0ec132d603a824c996715cc38c8764806b04dc01a813a996314f4395403980721132657c30b087132b612280b90491327e07780e5123532361d3839913dd24e62da81f703de10e42fe47df92721f7a612c39b16430b8420a433b96420cea15fc2bb057e074a5f2c7190de22f925afc4bb097a12fc3788c250a090e461c88360862700741894aa592de07744a743138036004c243831308790d0e1a682f505da1e3c05181130685276637789d88a7714ec646479d8dee1e724ecc68907e21d8a3d7c7af154a274a3d7c9cb0f5e254430a850f0a0e14444e789cd121e114459a86fb13521b7c08b8b5f13b11ebe4e587af0c3e327c36e86e30dca27344d48451042a31f42fe4b5386962d4a64fcc9f0df532ae0fe824699530d2c089813a994f1eec3bf4ca5854a0a842f540e181c20c62651c5b50db21752609c617182608544a848e1939215544704235846a119a650caa11399327e30889d4982718446094c9d8b6a2a8461b83ea98cf1b643a048e18aba2382292c3ef08511486290852518ce1d8264dc4511933045c5af4c978dc2325630786fa99270bfc18b4c918e02191c39448a78c0a2e8243ec87d06b10806172864d114d07fe10081ff153504762bb84fb09fa1b3426e811d033e1d9256acad50e992e864ff867715a919ee10183d30dd21bfc17f839b0b9a2e841148813117a231c53f87290e561d345ed8ab71582124c33d85170cad08a617f883315a21e6c114841493bb1ba42fe85f703fa19cc4ee85cc991f2b8c4ff4c8d8e061caa114c32b04520c5a645c6ff1026205455388c50e56162c5ed4c89882a106c62d83cf036a2baa241cba70efe120c42b80df0631135e32481e309ad00a60f185cf005222e2643c2e10c26))) (q (q (ReplayFast.packedGroup 6 0x110c2208d4910261f9c44b88c301fe1a8c3a7892305a21d64524402f90ee2b8c01789a11a46269a017c87f15a221dc25689bd14ba34a437f802e895b2b8c54e8c3b1a46270a22fc331002e0044171801d0c860ecc148825d104205245c6888b078e349c52989ed12ce20e409f83e30526181452c89bf03aa16b44d18a750b910cc600b801105c600741d9829104ba20840a48b8d0662259c1d9801700220b8c12e82911a4e18a44d18d4f055e1d246964331802e0044171801d07660a4412e882102922e3444585bf1a4e0bec19882bf84460abc4a6422392c6259411181d51976253443f839b15a222e4357831684470f1c12e830f0526074c15f82c704462114453437194a2078c4d043318662005c00882e3003a0ecc148825d104205245c68d3111150cc61b8845f09590ca619886a9065112b6157819513190dc615783b3002e0044171825d0522349c4cf42af832a04fc2de82fb0766005c00882e304ba0a44693830f055e12b40ea81e3053627a44dd864307360bfc1b883c71a0a1c6c2b144ad83760c3c1d9825d002e004417182911a4e0bec09f8195055e00a4256448d90162a1c54988b7107d00a63148b35137e26ec1cd80290c921cb4689848d116e237c39444ad8766005c00882e304ba0a44693813f13d20abc4f681951356117e3098b3488b700244f142af827e34ec0ca83b3002e0044171825d0522349c17d895d12a6253c17f839b1a76233c4aa89590b7a097418781bb002e20d44b382af12d61c6c1bb83c7064602941b881d5062e20145438a9d105a22dc20a84170e521cbc3228d1905a61c0c2a285ff03122baa1b8c29303a60b1c0fe8415105220ac54e8aa71a320caa157c2ff07361bfc1e986e918f60d6445888bd153a2b8c4198ad115920cac3a68b59082a2a4418b80c3055e0b9401688ac832b34ec1d9801700220b8c12e82911a4e2d441d9825d002e004417182911a4e21140ca8a53185a295a0cac3b304ba005c00882e30522349c422819514c21b7c5dc419585f61c841d9801700220b8c12e82911a4e0c3c2de821903a61bdc0ca828d0db60dc416381d5108a04fc00c89db0c92184c00e87e516aa180422b845108b612b427085350dae1bf43938d11116d0dc61d9825d002e004417182911a4e211469d899f13462b544a6419584ba0a441d982990dee08642de82fb0e42005c00882e3032a108458c801d0e3a18d428e8b550c02117c44341958766005c008825d061e16f410c829105321bdc4248845003206040c280f9032a0fd41b880a302862d5430086b1068204ac28f46b18262147e22d80be832b1bdc10c8c77025a0cf209fc29104ba005c00882e30766006441c813f07c6226c44580f90842061209fc25d002e0bec69d8839081e04fc4ae8007129904fe0ca830f04ba0a441d9801700220b8c69382fb107220f4207813f133e269c4c686130dd21bea09fc017027e001c4da41958766005c00882e304ba34ec1488d2712ce26fc09fc629166900be09f82ff0c2603740c285350526075414c86430e4e352445b8813112e230c4298c0b15b634dc218802f0d4e2fdc07f832d1252030c3a7819503fd04fe17f861301ba05ec09f81850a6a0a4c0ea82990c86057c09087271a9222dc45d8813112e214c6058adb1a6e10c401786a70d622fdc431832d018603cc54181ff0882065428f884697f7257430a8a30963310842af4ad5934e281e309863093bf184c12e839b1a4a0f1c2b186fd0e5230f445b86b310a634da4edc8450c26192438e87950c820f1c3398d4b0d3a1bfc44b8ad50f8a2fea306c25d05220ecc14c801700220b8c00e888b1146183246fc6130c921bf435587030e020ddc2e483c710fe349456889e311be277c4ed89ab140e2c62539c61314e62ad268fc4a703012fde35986a706552abe38e871b0b091f9615b85848eb71ffc3f28c3a85f7005c00882e305f61d6c68f8a5e8eb70bec12e801705220ecc14d81ed00220b8c69389670c5234cc422863114c10bee1d9801700220b8c12e82911a4e0c3c17d871b108a0ddc1fe8b8d0eb635044b1475b802e0bec187825d07661c6c1bb83230522211400882e3155e347c14c80bd0c222cd44da850f1372156c3ad4aaf8c223512351c2990526190c0ea86a30462130455742fb8766005c00882e304ba0a4469382fb1aae0a6217dcd5b0c2e2fdc6ad86170766005c00882e304ba0a446938d59051a07b40e58d51061e35745318b3d06ee0ad417d80b9017a357c226801d0c821604473c50711ce29126afc011003215743a281850d7e03e42838a450d1e1bea6aecc2d1ab70ecc00b801105c609741488d271ab207b44b18d5312d535661d9801700220b8c12e82911a4e0a6c6abcd1f14aa354c5314d5593d2354e30886309aa30ecc00b801105c609741488d2710722f8414c8d1f14aa298c69f89689a9f18a453088451a65353659a898c9a97295c69289f09a9329fc5538b190e4e351e06e85350309351659a89c09a87294c6a0c891137534fe30a863097732fcc5dc86fa9a7b0e6c4d54291802e004417183b3010e0a444454d3b841e2f7a5a8c9630766259c308863112d621145a84b8d802e2f841788b8c9a7310345284d3785320a4c32181d50b9134d669a8c97134134d60f18d3495ef259c57b89a29a63349c6984d35992e2942698cd2f07f2) (ReplayFast.packedGroup 6 0x1fa4118483d8d5203941cc8c6b15bd20862e38a5e8eeb1aa4338cb090835189635286a9073630f22c5c97d16ca28c225fca3d0cc625fa256c5c70e890b8e1e684be84470c241a040c585c6031451482230dbe1b9451589b30eda12b225fc383082d12f61da874489770f2420a44b981de2f02257c6f906122d1a168c39714c90b360da82e50835076e1d18a90818b076c51580c513c22e543b882cc83b7031439084b9097a1d240ed8775132e284c00485a0857f0bbc00341db932e284c0628009142612e425e85a5172504fe34c8414818b04fc168895b1042288c06289b3042a187c33840c5932e289c2c589c90e0a0afc50f86490e5222f456888331162097c18089f311ca12bc1e488791522324c1e5836105ca0b4c01681db018a2a6a15fc8211446265c168895b097612fc30e85b50ce20afc2fb81fd042a1bbc4d98a2b07a618945e24821961e289a2c5c8211456162c1e989b3145620f45118a27107f182c318458b932e208451586ff144e0b444ad858b051e27fc511883d13661ba463d8bc50c9207f44248a1e907b0b4441e895a8b17265c4108625136628ac37f8a2705a2256c41f86490b16287c23f88b115c627fc511821510931874338483f8dfe289c168895b088222c457189ff144620f610a8671106b180c318458b9456289c4f988e5095e193441a81ab036a162c29b820119022b3420a4835881e20d2312c40f0c4a20d650d8721097212f43bb85a68c4b28ac3748c8b0c49208625e84bf047226cc37282e385a2256c37d860305c518962e681fd144e1bec301860b0c491e86326872e8eb7020c0c1454b8c9a152c39747598c9e1ca2396cb8f063d0b4639689b305a224643ac8a170a0e284a3acc4bb097a2372396c6e517e6289a36dc08301ee0612358c1d710811a8e0e6821c8d3b183c59a467b821e0d0215fc6e1057e18963388a228c1b1be45bf45eb8ab60edc00145cf87322eaa2dfc0490f421dfa256c4ad111116ce48a86008b2f06d4561451f860e345a256c4bb097a12b2111c4bb097a12fc36e86df0dc21b943718a2b144626cc50b876704462d7c36583390c01135e36f8a80823b1bc408e44ad91ba219a22fc1e3045d11061cd8358857f1b8437282be86630b6457542e3962e01d448c82d18a22284a15fca23042a26ca157c2ff07a622fa148c5b513b9088e3798cb6804b00942e441cb8b66202a0cac79915520d6209fc39b132d04c666f81e9004900be66d8ce5014500a601482af1a760ecc00b801105c609741488d2701f200ba07fc62912cd03e64cf8615129900be01482af032a3532014c3b3052209740148849171a211400b801105c6349c6974029805e11f41d9801700220974148830f003200a441c883d0532108424e859701fe2c8c05f818500e203e207fc25d07660a4400b8839052607140178299093a10840088019084e0b1441380bf030a04c407c4029805e0ecc12e8291005207b45c6829b0292347a014c01701fe0ecc148801105c6097469382fb005e00a44a78953076604fc16383c704ba259c11181cb0536129c0c280dd129a0e6c20a827995f62a4209fc25d17c20a4c4a981cb0446259a07fc02905f61c841d9801700220b8c12e82911a4e158c1bd871b02922e344a9894f12d60f4c07f829303aa21f207fc2c7114d00a617d83b301fe00a409f85630e3619ea014c0ff05f60ecc00b801105c609741488d27061e06ec14981d513da00a44d1413f81fe089c1d9801700220b8c12e82911a4e0b1c09f829b0c86294c52c89bf15ee2e5a09fc017058e0f1c07f83b300220b8c12e82911a4e075419840ff8766005c00882e304ba0a446938d350766005c00882e304ba0a4469382fb01fe0a64321813f05c20afc4ef839b1376294410182ff0fd233fa09fc2270c0a27a44f589ab1a5632e42d682030dd60f1c43b856315461c6c2f5867713e103fe1d9801700220b8c12e82911a4e0bec16382bf01fe158c38d813f13d227ac4f8864914e504fe17d83b3002e0a4400882e304ba349c16382bf061e06ec01440ff858e0afc1e38d2b073630944158a7f154e0c5c18f8d4704f100be17d83b3002e0044171825d0522349c00e888b0b7e208438e83c702922e34017829b053219040ea82c710720ad433980ff027e18142c0884506620b44695433194b226fc529875b13450b4615f839b184a20ac4178a7f0f4e0c5c34e82ff0c9226ea15fc99f134226343248b96827f00bc12e83b3002e0044171801d104205240ca860c81ff09741d9801700220b8c00e882102920a44017829910722e342df888b05f6349c4a982bf12cd00be1d9829104ba005c00882e3003a20840a48b8d11160f1c17d8d27061e0cc422f802f12c6254c41c883d027e0a4c4b5896503aa03fa017c3b30522097400b801105c600744108149171a0cc422f84411a4e0b4401744418766005c00882e304ba0a4469386050c2604fc4f442d187660754149883913d2078c4c8402f88be0cc432183b3002e0044171888b078e0bec12e82911a4e00bc4c882af13d62e8442284d6805f117c00b801105c6007432183b30522097444583c70c4a0bec693830f037620e441e813f07c600bc59140ff99761bfc6478876805f00bc4cf89bb14a2295c61d86ff18c100be052802f197234dc2e78a21137a26845198a0511f2297435986a70d56)) (q (ReplayFast.packedGroup 6 0x2e7408b89030d1e30cc376843b147215e4225806b15aa239a424c6df10912eae36f8ba18a1e28e21a1c21506852d2e38b8b4a972f2a543f44b95842a0d0c1254b938b6a186c55083eb00e20b040514b8f976e1ca25c6c71b18a92e1608b8b7095b303dc56c4b5b8db207d45ad4b7f8036200a5bac137027a045403780a296df0f3c169841496db112c26e843a96d3004c00d801d0fb52d9e13088a296c70ed439f4b618d4a32c23aec6a903c60b843098cfa867f1b3c366833f0eba13fa53ac21506962d7c05186d313e71a241ae44578bba115c2eb42ad8d4a1aa426780710b4229d409a4231822e15dc27e84ff0d9a27ca054c61305c208c401386a9062e2a1c416880b0f4e1e5c08e8775164202a40c582ad0b7d21f638d83b310f90426084869e96bf33544ad874696a308345b14b4783ee01f402340278d4e1aa40134b4181ee018c09e4add80e2028a509c11d120e249c56e89251426248259ec39903621dd24e4c38107320e5c1c189051212243c014871506121d0468d873f0aaa197c4e44add96da244243ecbd90a39047608e86e110f9047608e86e50a2226d2546c70f0eda1d82515c1a514590d76300835d0bf1047608e8215151a1b745158add165f15dc58cc61f08a224542fe49c58d0616ec3004935926a308c1cd89c4926b2c644f74933926a0e641c189328a4b1dbc2924b2394860e3c4e64a818d961aec366870f0e362a044f78c2313892c661c189d68ff30e0c3fc4b1793c60e0c4e54b098aaa157453e4935938a0e3449a4af98cb6177256dc6e10dc628fa41ec6d3042a17f466981568be70fe418483448b4b08540ab8c5c899b0edc1bc4157861a32ba08ec6df023a055c4b586e30dca257c4a783ef099a1dc42bb870d0d9a20f2266c1570a2625820abc11d081e2a342f98157099a1694372800915f2103c00487710d4a1aa40a3870d0e3628c44e5838f187a28d243ec51114651696546811d099a1dc42f9815702da1b8c51e8a2d01d621f41ff44cd8dbe055c52b85f3147203ac43e8a6082af17cc546811d081e28ac3b886e515b61c5c38c81570eba0fbc1f983f111b629f405184cd136a00242d2415794562b6c38c87170d761b3c37286e10be62a3408e840f0dbe1b7456e8b090012204451989b509561dc42bb87670d12055c2d34b09823a2a345158add15b61c6438b86bb0d9e1b9437086df0dba14445844b138036007a584c7710aee1d9c51989b510221a2425581570b492b76371851114592b6e08e8a8d145614445844ad59542133c10d80a28be72a3408e86dd0be628ac3b886e10dc61b9456a89c114b6290c1f785770e1a1b345b74ad58dca1dc43878ad50aee1c341f783f307e2236c60c80a295ab1c3c37187710d4e1aa451e8b1707fe078c30a8557145a03ac18d880b15261fa42e48ad512fd17ce56d85111625055e266849d0932028c5b0811b0be60d1206bc7710dca1b8436e86d915ba287c58b85770e1a1d841f783f307d226f42da868314fa154426d8be50a66035c0ab4b178ee21b8c37086dd186228fc1f78b2f19661a0c56f4a1f8db2155c50f4b1396121c3c51b4b098ee21b940a3870d15f30fbc4da4adf8026006c00e87ea95bb156c5b34adb8dbe298c424c46f0b6a1b8c5228b9d0dba186c550845118662834428865b10912b5632183bb00052b3600d8013003a203a562c61714b1119e550805508a2186c2da84db09ba10ec408844b165212742ed803708cd2a6e00d801d152f004c3f04a1f8cc22d3a08ec11d0a22257241ec6e312be1b745a084fa823b14444f18a2b151a047428886e50dc2051c51a86dd0c4a28cc2bb84510dda13ec3e78053136a28c436a86bf0d9a137408d861b154222d410d821910222bfc265843c823b144437186e1024228d441e8a37145a047451944d386122e12246c48d062d0ffe3718a40823b1db4387870d0aee161c22886ed023a014c1ff8a1f09a52a362898511145d21160fe8c86903726d449d897d139615742aa881b10892a0e61e8a4a95030e6c1c188bf13ae2cf418486d694eb14d406e8bec94e70e0c4a84a65877e2d92515c6df1453144451c4a2780a6015c2804a2380a6015419d4a1f945e156c49d4a1b8aaa204250bc1c50439284e35286a9187927ce02b857713c31c3460c895a93bf18b432b49db90162a1c3d3882d0d422be420a49c98036121c009843c818b30a456e894a805f03140174029818a00a2391c0c50e45270e0628c1c8817031420542fb818a0bea1a1c0c506850c4e0628312936703145e5479d818a1e7240cc0c51031004e06280128037031400d4241818a09024cbc0c51625228606288a0913b031444e4255818a095241cc0c51071209e0628826803b031400e489b818a226a3c7c0c50f1d256e0628c1a864703141914919818a2dd23a3c0c50e8d1a2e062868a8a3b031428e48e5818a2c8a051c0c50145237e52d839b13d501b60368449197d22fe69e89c08843021c14984210082061245dcb6913de0e944b944cb80ce1124265846c917332344a3839b1269229e5e38a62911703143ca8241002610f23a8c61f08a21d42444c5b51622283205dc0bb017a092a295c52b0dad221e562831690fb1a9c35481e30c26192454b831a90ef154c433c4db10d11fa635387e89093112c65147e98c96184c546433595420cd437642318d52) (q (ReplayFast.packedGroup 6 0x29d41ae87b3179e19cc51e8cc512fe184432581e914f5009e18d80d7004e0164033840f0dca30c44e081e107c10c6e06b802700b2019c3b886e3023a1b741f7833306920c6c08b833f0e190c6e013805907de0474371806701ae1dc4199834908520c6c35286a914862904516826d19b2193c1318ac086671dc41f7840f044e2474493870d0e36246c004812881af009c02c80670ee21b9436e80d7186215dc54685a70b461a0c24d855114f9035e013806700b21c3c06b87710dc6047435483ef0e1a290448e8a3d0692046c0f18a2306660e0418b8b9712fd0c6e1a483810851019e3728067058626e20f0c0091369019e117802700b21b741f781e100cd0b0e28789b4845b0eec58341e1822e340c0a7c6d51649046e1a485248153004c00e8b7e80cf1b8c2b38a2c804f016437286e300ce046c01389e5193626aa013c11b00ce1b94013814f015227044dd8625137d02a602c8c9b015105b608b86ec829f1b7436f86e500b2019c013811b0152053c113816d138208b40f08aa484ab1c5c38c801c83c3114464e81e10f9e102a116c6e500b21a9435486dd062e2a1c45b87290c8607862bb84510c361f3c27d88b51856111c53e416d80b20d4c054414f917e045c18d40a98dc6290c05486e30d4a1aa4516826d127a0e6c02c816d03aa07744bf8c310dc607840a785530ab22b7a0a7cc3103c2186c2da86e30dba29041708617045a301c2ef86bf088e112c56f85730b4211542fe82190d7614cc0a787ea845b1a943218665175a2b7c26085730b41078630d8683116a19745aa85df0896116421c810f01ea04d20b6c6a50d520e6c2c386e30dba0c5c4058a870f2e22dc395854503c216d430d816c83c31aa418b8a87105a202c3d387970dc623b43398a4105c2185c59087750efa1a820b6c5f903fa29041708617045902a651e86251481009e08d806700b21b9436e870f0eda009c2bb87610d0602a408b816d0aa2155c53e40a98aee1db419284db02da155c0098254804f019c08d81e10dc623b450a8a2d058628f430a81e3004e110c05483fe858701643b6870f0dc6170436c8a1f14820b0c0ea81dd097e301a161c61705c2016437186a90dba0c5c54389db105a130459085a7078e15cc5a58ade83c301643b6870f0dca1b741cc8397070607842bb87610d060b0c4988b090b450b0e387876d0e1a15dc1c183990702045c1fc832516f619a435f88e283c31db437186dd186224f44bf89cd0ab633c41fc85eb1966199c56f411b8236278c2a6811b82361b9435481e10586132c4dd89b9117e27040f18c3916c1132e16181e10b62046c03380590dca1b7c35286a90dba045c18d850f149a2a0c523431b95020e6c18d42c383c216c408d80670dca0b0c62244ab86ee0de412d814901450b0e11382c30a1e22bc50c88f1148e078c01384430152292a161c11700b21c3c39086df07020e5c1c184cb0a1e26044e783f906120bec2558b8d0586203a265c3990bc9078608d81e1146228dc3128a3483c316c408d80670dca132c4da8a2f022e016438786a70d52114459286ed18fa18a435f8a3103c60c5c4058a930b92190c2bf873f0d1e078459e468f8d5228c40f1831710162a4c2f283bf12fa1fa451a457f80b21b743ab8a350c0207f43ae44cb8b621b944da86dd0dbe1b9402c806707320e5c1c183810e1e1c8459286d50d7e136c40d8b17127625f43a283f905f6199c255888a8237046c3728c450236159c033805906a7045c2288b251866186c55086ed116a136c02a821b043215fc21d80a30996004a18dc935117222ec48083f918ae0b0e28e814781ee018c09a411b80ce1b940a389b502361afc592411b8dca26d402c8451164a186c55088b50432119a033c11d12360474371891d00b208bc2bb86a700ce248430a82271842046c43f85cb0dca243448888c9122e1b74221845109f6249450986bf01521db44e4411b823a1b94486822706a6244402c86dd15a21eb42ba890f07f20c2419e88451249019e117811d0dca2434371891d0586046c08c805308a2186c5508ad50436086423580a300ce200a161c11d0dc6247402c822f0aee1bb2117c11d0347310c48d41979742293a02ccb9d0dbe047449481a306921b8c5228117120604ec02c896b176e01bc3c740598dbe04744948b9d03460d243718a45022e04dc06e813b00b2240c35482c3032e1a3c52b861503c60c6c4058797045e07f458e8adc8d1f2e7436f811d12521b8c52281a3022e0d2416181970276240c5c9419786920fb43c3819686671dcc40c42c38dbe047449486e3148a2e7408b86dd069211444d941a38dbe298447388490dbe2eac08e89290dc629145ce811712061b74347845118661bb436881a305861804428833300690b0e16180a30b0a01c4267847d026a1194021844c9093239c1e386df023a24a43718a45173a045c36e884912d6229e1a58215006a2f1462e48498dbe27c435286a91092229c5318b21105629fc55383190e5613a451c4bc582ae0d025d5c6df1756293a473c6df023a24a43718a45173a045c5db88e712d52ede1a582150675239e5ce86df023a24a43718a45022e31dc4f889030d521b74170861711ce295c0f1868f18661b5421d834500d607f409a80dd16d5239e5ce86df023a24a43718a45022e31dc5d58a4f0dbe047449486e3148a) (ReplayFast.packedGroup 6 0x20b41e585fa858716dc57c428f8b6e196c5f1427390f62afa030c6a700c2143c4da89e3146e09cc13ac39b133109ce37f83d304e61cac2c48591051e2f6a139c8b1117a2b8c41986a117b5024e17f826c80c3059c28780750a16278c16183d302422664139893b00c20e041db8093139509ce1e983990b9e20a44158a9d14fe2b2454881b581fa037409a40618a1e26640b380750a16278c16183d3024224ec03089cb162e024e299880510522cd42ba82e30976180c0ea858f058e32ac40d40618a1e26642d889e305860f4c50889f711d2059c06d809301fa17fc4098817153a205453f8829118a20644be8397036a324c62d8417082a079c0f4827504e6163c2c8859305961d3c5618c6f106e018424b481980ea1c8417d87ef029e07cc04180470ba21124408875b82a215543ad40938e2a024c51985af961e28d2299c3830e160bfc1e98a9d04be2b8c5648361168a1d3c063851b0b5d12d625b84b5011d145e1db853282cf059c5fa42298dfe0f4c11482ff0736206445e88c705aa1cac1ac85170df62fcc3a685450c4e185432b419b86ee066c1be484992ae2c444c1484583620e8420b405b964e114402d45cd8896177a0adc813118617fc2e6874d01fa07f4339815a8337066c0ac481b8e16147c56b874e90330f4c11488c717b51cb638a83b701ea0c440a6837d04c205ec0bf80870aaa006a2d9c311029a33e400d44a38e2a0edc5b285550aba020c0fc85d10025059e0b3872c8887080c251441998960caa16cc39901de09e420b41b5836a0b6420c43298d920ca20f2c1e508850a465718a9d05210ca617e86d517d60cb2148c4510dda016e07e805a82cf16c40b385b305860a4428783288523325c1e9850f133228dc51986ff0dea114430d82908b67059c353850f192e28cc135832997f61bea135c6d91415016e37a8329065a07f4357805b0e9a15a433985b281271bb459380930daa09aa3adc0f70eb51ef603587bc85871a9c16147f98d92338206dc0f501b501361d0804c8b2f03bc54841ab8356165a026caab08fd012e025804d065108a61cd822881b70c4408880da85ab0e5c4d782d48a67054429945f78bfa17dc0e28c36816302c410547e98cc61692221c4430b951f961e983cd1351036e26e80da8f9b03dc09a47bd889607e456c47b383aa180c12646a78b621d1c35347ad842a1bdc30e893916a51e1e528862108d22d4422587e08efb01d41a5862116a211a42258b2b0eeb043c09d475d8a1e28c23a3c34b18191aae0298055013a027c5118223081104e608780f50271009635786ab00491a9e3538bf483a7093c0e94147828e028a396c50f13c51aa629784e083af20cc56881d68d4f059c287854d98021bea135c26b06f111be0a4817a83af0e6423780e183ae0c14070446f859e116420b846f08350e1e1c3854c868b0c241a246a18b1e105a0abc6d502ae2e2a347c6d90bb519a60f6824305d20bc4051462593360e6449e45fb882e105405782cb041517ae07b80f5101d172603781328b4b1c545b1457f8572340216fc415082e0b7c10545258db22e6a1a2c3450a4901460288adc8acf00540a68c2f01450d161a281cd06ed1536499898e8a6715540bf42d5872e0b5420a4525868a0ddc15c821e89970d2c10a86f7073a0e1c4b6898f17be0c241118cd5005e043c5e787f6897f03dc3fb4499818603ca125c34b042a1bdc03a861f16a6092c0ea82c7062e105417e8b7c88df0b7c55c4459834e06bc3bf41d783ae102a22bc3b516c9102e396831687ff25341cd896887c32dec4c7838512d90f0e3fc87f686a71574042818486871de439f433f987e24d44d2433394e62532156c7150e7d08c62fe85fb0b761f92117c0f501ee20220f0c0f501ee1faa0a7c0f501ee1fba08ec8330829046e0ee857515f6218206bc6f704360fd41a24067982230d2013c6dd023a1b84372802715b611bc49189bd00ce29241188771004e1b840338a4908de1b7408e892315b61b944de81170aee13f402b80d714b2296c27f86cd0d7e1b5436889eb11be0ab44ad87470ed60d144b282c10c4a170c10f8a510c6a071422b40d78aee045c27f86cd09fa015c3b689e080cf009c37080598a1e28ca013c6e5023a1b7402c802702361b740a7821501ae019c597805880cf053c06b80590dc6047436e891d0696019c1f78771176e1ef4511811314e9053e06b802700b21b8c08e89071936257a06bc02700b21b9408e86dd01ae046e618811b1219036e0a680da81af078410a80d70dba08bc08b834b029d035e06b802700b21b8c08e86a50dba2474521895f0696085403383ef19ce2edc58d8a23067a2c8c087811314ea0d0c369831b0fd60f0c41e835d07fe28f401e86030ce619243b484c115c9019e371802712be047448e805900ce279206bc6e501ae1b7402c8c31023a2434013811b929e114403a861f08ee22d4235849914fa15f43e640d780b21c3c01386e30dba08bc06b876f07de0d2408d89d914460eec216834305ee02e4602895e81af08bc36e80d7022e07841a58215029f053c1a0431b842a1ecc2d241e1804e2584013816681af08bc01380590dc627944af80679482019c1e383f9139a0e0c10a834b00ea187c5a9824b03aa0b1c577857480cf1b8c013895f042a0d2c02c86a70dba2edc511833d1636043c08986d30fd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd419fc6fb0a0e182c4e68c1313a50cd616f83c706120cd41a584af0bd61bec283860b147d0cd60af83c7061204fc38a828f0e921bec28386030c2e182c308895f12ca216c4b1860d164a16d419a845118660fac26d8579141a056466742df97e6241c37d81478c1618440a3424b835e106a09fc511006304fc52f8031124e0a3c5808a5b049627042838a4312021bec29f860314aa0a9603a8aa108a211ac1098c590b9d092e5808a5b0df6141c3088a4317de29520c1c507148504fe288813f13460e6c125847f0a6a00c43a4840f0eee0a3c49282a50df6180c27485a30ad201d45ed88c715c620cc5688183082a0c7c4df82c703aa0d2c12642a5827e2494018822984522ffa125c13f13460e6c5048a2511fa1bfc0188227051e161c45888bd15c620cc56885110a0e249452082290e9a105420b82a5015e2d64105877f05ce09b4687840a84530f1c1e683d313aa12bc4df413f8dfe08a41cd824b0df60f5409f8440849714441e983cd078e08a41cd86ff00621d2412589a9136226b446c88db05be11043538753181e191423f8b010c861924498896f0a7226f468283b303ea320c30e85b5014a175c36086bb09550b7e1e980310452092c48686ff11622b8c37d85070c06299c53889b708ee2a84337844b041e0444400424b879a0f1c1cd824b0882192458082df121e274c4e8834b0dee0c6c2f542df87360f1c1e6824b1602110432482188347248c0d18920849722f44198ad10df6182c3088219028e092c4e942298a221bfc018822912160b7c19f86fb07aa1ca409fc3d7027d0f5645888bd15c620cc1bac74d0d2e105219fc40f067d0b7e1ba828f05be1bec301861111ae24bc4b6899f076600a403a87bd097e2cac430887a86eb0e7c16d886d0ea50b7e37f83a10d4e22c445e8ae310661d3420a82cf8d2e1bea114c03107a60f341e385070df6182c308822913a61f9460989cc8453263410cc5070612216c0a3834b095e0cf410a8a3e828f248c31e81a4806300c44b4811b97e6297a018c511043223143a4840f0eee00c45048a2512ce23f4428839b051e161c167814708fe1bec4ea85450a7213a430a830102362f041ba82de84331d242078777118a00c41e689d50a22051e3a4840f0eee23140188a251412259c11489bf11fa21444a2828f124a1bec07f860f0a0e29645208bc301b61144026c11700aa086410d801f18b2051a018c39b051e161c1ea8bf3119e256401884070a220132203c39b0dfe11041eb84150d321bea1ebc40710510f5628883cd17e625441e9894f06120f1c147890707aa0b6c4a586fb0c1618444b2896311ce24ac1d98b2d0c721a045c08af287ab2fcc48383d3129e256446783d707aa0e6c37f828f0b0e2c044b286fb0c0618444b185b511e2239c10580a50a0e257c22883eb1542316416080550145239e37f86a70a0e239c45848f1883620a428388e795c6257c471c1170cdd23164d188bf97e62532345c6630d162d6a45cc55310d122be332865d13f1164e07b87da835306a42c948ad8cc2255a445c063017d0dbe1b7817a831b063410542cf916222f45718833059e2f6a43fc35f0607070c104404d8dfe22c445e8ae310661d345ed8415082e19e40c682e5041500c61cd86ff01de152413686a7009a345435a8303060a22f445b81af034e20ac5688023082a0c7c27682d3006222b243dc029030a05fc041814d0fed219e0a6817f10c3154c2ac85b38b661c7400d42df8dfe0d7c4ef8358859f0b3c20b818d05bd2096035882490a31bfc0eb88bd0d4d20de37a8936903701bc09e481985b631a225fc0f5097d1ee626084648ea70e7c66446a787422b2a350c5390e5517ae37b8b9e8b9f133c051459383662e9a2c7ca9d15c6147c59b874c8abb0544579428f8e92103c147411989ba046427f45258aba14922c4c86b088914ce2aa88668a4b19843a244978e2a2e22198cc9106610a5632f8261052911262aa8d0c868716dc2eb42918aba199c3a2428f808e0a3c5da891a851f011c62141a38dee085457041978a26068a030c6030bb5011e0cb8061008e279c35389b9149a28bc2d8899d0dfe0f4c1cd818315c62f6c2b482911492059c59a4183900a22c454884e908fd059e1e98a9d15c61d4c15740c187a6105c2fd818916b22b5c564404780c226740308a2f13ce1a9c4dc83d305fe011c4e7870b07062d0c59a85b1018224fc0778c4f063203f44028a9d15c60abc3a681fd0bce060a060c0610d4e26e40b380c1148e14fc52540c193ce26e436c86210b6203044c083bf16b6198c365834281832cd452582db0c161a4452481fd1541011e03086a713720bfc51789e702ce03045238047127e03bc6278399063203f42d88805153a0abc59a81fd0c06181c0c1c0ad1491011e03089e70d4e26e41e988f11432059c090815f008e26041cb81e9192620145438a9d105a17fc20b81890bf5011e1db80750e5a00a42f5880f03e6020c2e8804708922b340a885550305030603a89b905fe28bc4f383d311e228640908621092e141c2d8828f127e03bc62782d9063203f40d38805150e04d454e882d055e10540fe82c70542091c22c81f70f7203ec060810a851f1b6438a83b701b614942aa855d159a196c2db828f0bae07bc407449793ce0e641cb893f13021cb401487bd101d0b8e4028a8704be) (ReplayFast.packedGroup 6 0x4fc0a18c2d0e2a104c2ad83b70c62180c305861107ae12e419f80b7876e1c544c289830956102c03a85170892055407b80b709650f5e1db855b0e2a09bc168894d1342267c1eb840b00ea145c22484bf01ee02de0f7820f011602dc12344b9876e252c39680290db61712238c0690f99104e09c85e487ef068c3a4828f027e04e4482855b076e1bec29f81a50c06182c4908923162211442da86f514190cfe396802916ca1b6c3ed42df83122d64357832c859f0c1c3858005167e091459887e308260d84063810a848b0c1c385887f0a3d04e60a18139105220ac54e8ae314fe141c37d86170c1618440d1805b031b03bc0c6405b9216235c4cf899b129a2684550805b08ee083c5b641a38df6185c08c81a2831b0e64548407988e2194403c825704f904e608c8143027203bc1cc8415082e2c840d3818d118e2b4454881a3834624320c6c2d305ca0e640778119051e161c0a184b50c621a5c047874d0d5e1c2418c88050a0e2a74222886310d504e609c839d027e30b40c686308273050c09c8414831b25340a2c24512d904e609f82db1a3a25b412286308233050c16f811902720634414882b105a097c5718a7f059e0fdc071833f0df61c2c1808575141e2f0427286110e9e1d341af83610f0a19d40df81910a3605143e38434859f0cfc283870b141e1d3c2b48386831b04e40c683f7059d0d6e30e855c866b180c305861113a615744e842cf82860b7c167834b081e105416387870df505e65e0817906c1051e25a897111a6051a0c6c139059e04fc0c683e10df60916301860b0c221a020c6c2cf05be050c09f8415058e0b6c31886030c161f9431e896c828f1c2c0c6874e82730b7c167834b0232050c09f828f0e92103c38a85e50c620edc1ad86030c16184409c833510b60e5c12286ab19ca037440d80a282730c141a5860b0c22051c4c1892d130a01d409c87ac860b0edc1da892c859f050c167830510522b8c19f85070c621c2c50786030c2e1d3c3a6896512be0cce2b48673106d0c161678119051e161c0a1830506660fde1c1833e8667105420b8b2105ca0b4c4ac88cf12a2082c0c6870b06021d3c12cc25907950c1616781431a3a10545f98332859f046409f828f06121c5437d86170c161844182892b11a225944b183f707ea156c1db86f70db216d40518b1108161b5c2678af30a52168208cc2df02860464167882910562b8c53f86310a0e0cfc305870b0e9e15a425c8387933605b44d042cf85be0b3c1a58119070e050c2078415058e18c43c3c6030c161f943c381f519690b3e16f8119070e050c167841510522b8c37d8507067e185c305861112be1c2c4b288e312c50b3e170884912a220143858ae3059e1d32424c2e112a212e4690418d882e1054057818c82b71ba40ad433185960cc2258c6f7096120f63248d128dd71bdc453402f861200ba221c6eb08851fa637987e888ef187c23b4387881e0e1a2c9c6f90b2515ae36c856a82b71bd40ad4331873e0cc20b3c02702cd119e35f846682cb1bcc0b244b1868e2e52058c4b10161159e1d98566805f335401741ad873206b2410c02718d904a611381289003009c439475b8766219a304c3b30eb5110e30484428cd3005c33447e986962d7a3a9c6c9107901960328b468d471bd458c406d8c3e01b22ffc02719ed17ce01389fc85230efc1484449876e112214ac3b505290d6e184835a870f057c1c345b3876616ca266c71509990c6e364831a8b270d245c2456b8aaa15aa2c0c6f11a0d149601385fe8a3b009c5f944d38db21fa20cbc587032d0b0e36c82c281af0c2406b44cb8eda287a203c6f30be50f5637984d285f71bbc5a542b98dde271210cc5c1104105a615c86a2828f1c5439081470ab60bec5b281690a3a2f6407a859282d3005429241478e2a05a418484071282155c2a886d90cc61f7c13085b706fa066c32080d90b021bdc36b41198df604641cc83d51216182c26589a082331bec3018309028604fc147840f0232051c1a5860b0c220cd40778801082a20ac10c885b14fe0fdc1fa8cd5063e028c0ea806f0ea632b2400c60b0696180c38a82c7197a1e1c1da889d0fca2d9433181f50aae15442ef82950026006c21b47e58696180c5ea8a6a8f0f0b1c1a58bd5198109161a58309081e09bc168882b0432216c53f83f707ea335418f80a303aa01bc1228753867204ea340c99f0c7b26842aec5b516b50cd61a583090a0e086442d83f707ea3354051806f0276045c4cd41198c061c5414782a50c2e182c308896512c61bdc36c85b5129a03bc19a894b076a2d943318b071946175c2cc844b03e2141c2e2811912bd0cd616888291056141c5718a7f12be0c6408b86af0cdd0a9630b890682870f4c0a1890d17e6068e152894e8287050c1e6833e8287157419a83c7027e0a3c3a4871506121bec301860b0c22050c1a584af0bd608844a18075076e31543c3414386121c544828923034624842ad83b718aa085437b8143127231d22aec3cd067e0cd41e3813f051e0c2418286fa8a4b00343ed44ab9092260c205c6d90a49101e4a08b6512590f5e36c8aad0e890c1638a86170c2224ac4b1855b099a0edc36c852516221572071c0e3060a0c621eac61712990cd61e98335121a0f54152c8db051e1bec283860314ce29c415289b687ab0f4c6294335879a)) (q (ReplayFast.packedGroup 6 0x151629d8415082e069c6424533860207a41c5831689af098441c8298898f009c485439d83620e7420d44bf8ae62a321b3c38f19990aee42e857f080d071e45182fb038e09a61b382bb04d112f64a989910973009c5f844b78c0610421eec3dd13d112d64f4899107bb009c42c42ab87ba0d7c155874c881b009c2064483819603340264411804e1bea13cc7150e81094e10686688367084c4f941a9874a18c43d98316812b12dc04a856e824f29ac37d4109878e10440844123824604940938800824712ac20b812304f104661e782cb18f1037e2888a37176a144406f89b50966144451a85771332009c25a40df8a2225f41cf89f711d2284420781210a2628d4661868d133212e408c882b14fe2a4464f81270246037c41041198d1a0e7c5b782d1083606a41e881b30f96120c1298118897322f44198ad10836049c54844b58df6182c51982150d4512ce2868a2c868719741a1415583e60552161c1f50585122e29a807702d5104e1e48bc915522112074c23315662ac206fc64f073e1444573841b082620ac158854714fe2a9c39486450d5e1c0c18c87fb0a9e03a406f81d9092a2a645d7827c88272b9c20d882b105e2a9c3d387290c8a1a7c381848b0a9d095e0de81ea837f14d420941199922193c39787290232125413e827f037e095a241cbb103b2120a138c705073e204c54e87a9154e20a413844839762079c24144ab882e2a7c2924487804e1fb2238c38313a9115e2b988b882ab028c1788154887b136c2be84fe88272aa439743cd87f20cf21c8caab0e510cce2ad83c0851f2d5c3308ca280cb112c032427b8c7e0af42e140b7890e006c05b4255928e156452641d78e1e1c6c4eb41198e061c0408c41af8e2e1c6400982551625068e1e489be82332bac6428c1480f7151408c402b84fa09ec015807a828718fc628414181220ac4263869e8233195439740d78a8a1e82060c7030d41013638e8cf8806304e44d182df018204e401889d50e160f3451288fd1412013436f8c9703ae2964463861b0a0e1d343a78333148100c609c8749051e0b7c19a803101821b7c11386fb192e180c2838a5917862904135845100aa086c62c85cf01ad0306026803102720b7c14788fd144a259c06089d5079a1c2c08c898706b629644d180ef17822b4c4028a87035e069c571882d0346105208cc139144a23f42c3850713461c2c1e686df060203bc5e08ad3100a2a1c0d781a704be2b8c416839100ba1d3c20a8141053e1622060c33502720a3c16f803112ce01d431086d90b8204644d180c10b8e261c3458b5b03ea050c2ce85b90b6e177c2ab855108d6006c2258438818304e451288fd009a0cd436f82df051e161c2838a410df608a44df8597189e0b644028a87031206bc54e8ae3105a0abc20a81fd05422f0c1d580c10bce21943848445011d08a61a58c04823304e4114404d82320b7c018833502720a3c3a48945044e325c2838a5917862904135845118660132171c0510f990466018813905be170414781190b8e259c3108945130e156c1df81f518e9046614782df02720cd401884130a0e1b7c2e085870df6179450488fd144a259c5208075134604644ea870b06020b8c0718bc10aea037407881d9027a2f5c1a58885137e030430c41198ab61b6438a83b70e8a04644bd4413878e0f341e989bf13aa1c54184894512ce156c1db840b0c4201d45888c550c72004c00e84871655059e01487e081831b7c37d8167100a20a42cb80c082eb0c3c2a9801d0e3a099c1bb817506fd0fde1ba831f81e2079c18f43759532215c0ec87fa85bf0b7c09c8a5306ea00c469f83350dbe04e4147894512ce156c26b8a590df6180c283807514821bd422884770f9e0c9c07b803f026a06140be83b716050dd609c83750732268a1f0c9a108a2266a1bacd3f0272259c1ba84d714b2187c4d180ef189e2a4407e88050a0e2a7452082af03fa02b21ebc3a1073226921bac16d0272294c19a86df02721d2437d86070a0e216c30180ff14d629043f2821508a208c21b7c34b05b90cfe00a800d10050b7e51886df05bd05b609c89be81af035c0b6433582722492147c6df051d035e08b857908a2035c028846a85bf1bec3088a3480631b7c01842cf930a00a42d987e084b3037454841a393fe19f417341798a6e056e32a8647108d0556040836f1151051e374858e828b1bfc013880514fe2b8c537815a82871c5425e413f8e2a115a022c045086d04e6288804a823315c429940d981b21aa205bc013003a10f202dc6df027d012e36f8143185a02dc0258829153a097c57185070df6068c29f860b00b60abc0fe811907060b3a08cc9d319422742025c0b7027204641478587028604fc2f2855b02aa051c12c81a30c62051417f83350e160e0c16f8b6f0096231c402845d02f10cd619a897085bf1c2c1c1837480972b8c25a8a9d0096105420b82e505be082a12cc13f023230b43a4894f0a0e1bec29f895f0c16258c1358964828f0e041df8415082e25e44b888d312de0b9416983070e16082c12c814682ab09bc16d83e1082902de61681390232050c09f828f0e2a068c1fb8155105220ac54e8ae314fe179428386fb0a7e156c1db86030c16016c29280fd067e0e5c25c80b70e5a00a45b284710fb50cfe17f840f0632037409b813500ea0d3a0aac3f7051e) (ReplayFast.packedGroup 6 0x1bc42bb83d10162042206dc71d01ea03dc3f081ef061e1c6c03a812d021a09245a888ab08660dfa045c71d00ea01645248135027a0d2c06d810d044222ac08f846b08d202642ce84c90115043602c8a490aee21dc54d85590992111c3a140db80b2292438e80db01aa088422b846b09922a6a032c71b14b2268402c871d034e104430b896500ea292430188fb00ca03d40a680db062204d4110837f021a11ac13285ce80cb11f438d8a591342016438e81a7024e104430b896500ea2924535860302de04d4032809902920454110846b08d21674045c44b011605f20b7c71d01ee1f84187826702dd019623e871b14b2268402c871d034e104430b896500ea292447d8135027a0d2c4de811f00ca1bc42bb87e10ed605d434381710145019652c89a10e3a016452488fb11222594032806901461a1c208860314d607dc2db844b0bb611b435c859b0ed505561e880b080cb268452c889112ca009c37d806514d5049e0438a5b00b2292438e81a7081e268446f812111f60ecc0b380290eb61f84041818508de154c2ac8a33006219a40098a5d04c2049c2cc815506ee1b243b586350d0e0a6414d80a305e2317c1b84127834e0164524871d0766059c014875b0fc2020c0c28559081e268404388df146604840188a5d0c7226f42a9801304c223ec0aa87a50536317c0934155834e0164524871d0766059c014875b0fc2020c0c28559081e268404388df146604840188a5d0c7226f423788fb07f61a8c0aa8964834f069c0e18942834f29644d08701034e26f438e84af10a9069e0438a5b081e250c4d088df1442281447c82cf14661524077859705b2345454381a7105622dc2c042cf810e268420788df066620ac53f82ce86670f3c1e8808714b6268420788df1442281447c824b117a2b44167c5971465070e0438a5b1342103c46f871d0242288450288f9146600c42a480ef14ba34541fc882b14b226f431e8ab30b2d021e4d081c3086a021c4a183990665021e4c283b50e3a0164524855b02ce06140bf808701060b3a21ac9a1072e0cce519871d024200c452e81c300b229243b6871511f6141c51f87b50aee306419141c38e3a04844d089d307060ccc0e18a3300622974378884a866726844e983830e3a048402c8a490eda1cb20e1c4350d5226844e983830e3a048436c833303862ea2199c9d30d1609bc4d08383081e1c74090805914920ccc396443580b229243a284bf0d52132c21a44bf890a12fa3a2c9a113a60e0c38e81210e5b070c52e4333969e0ccc39f468b8e5a297402c8a490eda26144d0841114b20164524860314d6185c34589648e5b1c744d083830242070a38ec71d14651c7e382839288bb016452486d908b91aa652c86a913411c7628889228e132964380c51d12c91b6e0fc85dc8c0b0eec67a437186e229422c8c02911f616421b8ca590c9217044d089650c0a0dc401246b7869a300a359c3bb16c90b8617081ba8d5f05fc213819913851aae03a834d0499199e217842905e62392209c9a107021d0413c80030826274c333838b1309164e2c98a3e82cf03d407b81668d53121c52846a786020e3c18b45c9829213322dcc1e3074a194c30a802485130ebc14445918102020c04388e50fc219a462a458196de092a262c70b15d90e4e1c9875888bb155c2a8841319d22a6a21ac65b1535104e389871115350ca638286ff13a60fa452e4303813202e467942a78de21d8a138c42f08520fb44e141c3806228ca0ddc1b10732106a0b1c34b021e0c342e487e882c31b945108a0511f20c1c1e483890e0a1bec00080b503a6143c1388511117a29244c289230d4e06ec4a140b58e0a0e241e483070dca1bec0e988bd0e561ca4249800110262a743d4882906c20d7c20b85190c5a16440b0854e80031c141c486e50df6074c45e87290e56124c1e48307065a0cac09288291062097c1b0835f031e031c28c82a7038618b43e48a8b0f6e2bac209816102c61f74426800104122fcc11584c5016904961e483070dca0cac196870507121ca439584930976105c1508699045602bc09281890b220b9c105853b0661074e1e483070dca20cc3cd845d0976105c195835f07960a84057822b194e0c0a0ddc389024226840188a5d0d46259438283070dca288450286fb0a0e28fc2bb858114b229ac53481f50f7a1f840dd85b9086a1e6c19481d2886b1c1445e82330182303c32284e308ea10d435b46a38dca1a865f98a588d030d843c98728859f054416741278dca049a33ec3b3030119d628880308cd31c7c38e8a9a8cab01dc13e463980520ecc1fc8309165a2e3431c8a9682f31cac0bc87288ca301d430f82488b9b16d45474501992201ec0608840808f009c26d84fb0f9e15f402344a58c4217320dec52d1745044601f84a50899017626e81110a01002e155802d07b6001428f805d0e9a030c0de800a8c8f270c5d2463d96de152c12583d10a89092e322853b0a962bac642824a8b1f1c5c62345898df614ce01386e31335123666f8a950a65009624680250d662e3a2bfc70b111909ce1d2827285070de4141837e8adf032c1bc455d8c9e0ea439743e58e3a1b5a19ac33512350f3637983cc83a70c1c22e879b06560d7c0fe81d287bf1aec36083e519f90b961ef836103221d3a169c2e505a6082a25fc4bf18c632ca156c3b10559))) (q (q (ReplayFast.packedGroup 6 0xcfe006833e89030034240461f801a265a21bc00d086d18760068b2a8c37003453b443b801a10ea300c00d107117f60068826800f003400345f9801a1e3a2fbc00d12b50c8e00683228beb003448c45f1801a1d522f5c00d11c9028e00680a282af1524397403582ae045c1a480348b6f104430185db0c5104360d982c1021216dc086847d090a00440e2815901322c7c58545e1804e025c37d45cf801a0ecc24d84a7010605244cb8421053a096c40e80a28b9b1fbc09c801e8b870e9c548427b8bc2280a0d9c5e104f500c60d980308b7b173401842bb8bc20aea2ddc6510061071e0e380308b6f1784544428f851e00c20a3c147006105160a280308b6b3374018459b8bd600c22c9cced00610d6e1ad8030846308c401845918f5a00c21a2c5e1068916062fb803084d709ac018452195c200c218dc31b006113565b3803089971d4c018446788ce00c20b2c16500610bee17d803085730ae4018447788ee00c2258c4b1006112fe375803086bb0d74018406d80da00c224fc75100611176376803088af222401844518bc2313221ac723006110ce4118030882734ec018435786ae00c2204cc5d00610fae49c803087cf178429043e393ba00c21e1c3eb00610e4e506803086e3328c0184341993a00c219fc79d00610cce51d803086532ca401842d9980e00c2167c8a300610a9e45a803084cf282c01842498cfe00c2114c4d500610896337803084472f3401842218f0600c2056c0ad0061087e550803084372c9c0184217842e00c210ac21b0061084e1098030841f17d401841cb841e00c20e1c451006106fe344803083531a0c01841a78d0a00c20bac5bd006105c610a803082df17c401841678dde00c20b0c6f5006104be30e8030825b187c01841278c3600c2086c5e1043d04262f085c281b7178411240cb8c0200c204fc5f9006102762fe8030812f1784535408b8b7600c2032c5b50061015e2f0822080ab178409740538bc2188a00bc3e90e360a9a00ac2ff157a07a40e5400d80ae1b9400b800d002a1fbc37d860300aa014c28388ef015a00c430588fe80af236c04f808b06aa015c379809d012e102403240978196302446d80570df2025a065c8db00ae1be400b800d002a0d24440405780ae236c02a8017001a014c00a87ef01960d0436a8a270a0e23ba065c0170692144419f405781160d5400b800d002a1ff402b83c301b5015e00b800d002a1f6446d805710be23cc3f785111196141c64c88ee812f005c00a800d1101022e46d809f013a025c5f4808b0195036e33a87ee8197005c04f809d012e032c19f851115fd032e0298055080e240c111834b11a230b447f408b91b6014c02a809d012e027c5f4840701160f8c4818017002a00343fe8017001a00543f7813911fd022e46d80658df223bc2868a230dee00c436e88cb069632544684059819606f2018c9a1004e00c43508964806300c44de810d1466042438e4031821a036c06e8a3300b2292401889eb00ca1dcc045871d134223ec2088507147e2b144b28075027603f408a86471001043601889eb0e3a04344d040db806227ac38e89a101b604361a6870881b7268438e813d082201d4562896480cb28cc52d805914921c7401889eb134223ec00480db13a62964086812d02c2297437f8127130a0eb444d8065137a024c4a1412780b2292401889eb13420024086812d02c2297437f809901420b1c04588fb0c9e0d6445e87ab024e250c1d78149104e0604127865482c31dc42bd85a2825b00c44f589a111f6270c380410d80b2292438e803113d6268428e8965069a043452e877117f9043638e803113d6268447d8007130a193c28e8965069a043445e8ad10dfe049c4a183af0512109c4de88e505fe01bc0d44127806227ac38e89a10126141c2c989bc821b022c02c8a49006227ac39483590652127c52e40db81b61c7401889eb134223ec00389850e0a009c52c8393117a2b4428e8965021a26f45d886fb03aa180c355410d9342296428e89650e3a00c44f5834d0213141c6068a3e81b71c144d0803100120164524871d13d6009c47d80db130a29641c981091162130457185a90b4214743b88423084a15a44b28a5d138613140d089bd027608ec19d4109858e1c144d0830101161c7401889eb0726193c45e8bad15a2185c4b2834d00ea305c09e40db934200c44f588fb057e1c22045c08b14b6036c519408b80b2292401889eb1342009c3b9808b12ca042420986d91a71042602c8a49006227ac3b9808b12ca0e0438e89a111f6156c22e894314a20e8c1c6898513a6226c28189bc81b70e0401889a100120e941d3838f130a250c03289d281171c7401889eb069a0e044d088fb085e10a44e182ef07ce26141c589d2810f0d341d8842f08520bd447240658e3a00c44f581670b220612018ca590062274c0438a5b02c226f438e89a10822185c4b2807504522152018ca59010e296c09389850c9e103c02c8a490e3a268446f812111f62154519803114ba15dc03283c706460b440df817080cb103c4d0808711be0164524871d02422154519803114ba1c6c386871b14b223e44d080590e3a04840438a5b081e237c0d3815f024e261466084110c2e259403a8a4914d6180c32780650116037451980db02760d2c4de8a9110162a1c28387a7105a28fc16881190836) (ReplayFast.packedGroup 6 0x28d401388e913ee1bec3018611146201d403284bf136a02d451b8b5b12fa0b44414882b153a29fc29281b51781048e4cc83830b2226d41e481228b2328d44cc8591090e28c22c8c593038612ca25fc4bf021e16423a2c44b0fdd1506259891a838f10e432d873f038e0b620adc15b0a811d0e2a88557102118b615689ca8c0f168c24d8100888b155c39e4245860e1c2c12283610fc6146c3e18444872b0f2437283070e0a20a4415825f154e0d7c1ca872b16022cd431684930c0e195a1cac3950a751cd62bb84fa8e4f05840e1874a8d4b192441e88b70e4e1a943f6473387a6048a396c3af08551c9637885770ec9174e42d85d28e4715442ab852a8def1d24298460d822e087c0e184fd042a1bda2c1c117069204ec01a80710bf21832296c52d0b0514c6288853114711806530851d134d0e861d08600816b0e8405a41878742061a33fc3a10cfd05e61d0817880030e84000412587420492169c3a105a514061d0850084970e8412542a387420a8a0adc3a102b51c761d08a8a86630e8419842e787420b9a2fdc3a10bf506ae1d081aa88b30e8422c420b8742082a0ffc3a103fd1c4e1d08c8880cf0e84033470f87421f22386c3a115d5195e1d086568a9f0e842a74475874211d2384c3a10f111b9e1d0884687570e841d544b78742210222bc3a10efd08061d0820088732ea421c86e7192a115a21cc4390db20ca421c84b70e261c4436586d90036007402281270ba9115e21c8ba90d961b6422b8447106a1752007c00f003207ea361c44719d5174e0b8852088af10e425b87130e221b2c36c801b003a2bcc0228cea88731c4c5568735096e174c38787330d861c4c38886610036004c00e843908ae170402f8bd0896f12dc389871113f21b643658aad088e177225bcba90e261c4436586d9096e006c00e8013086e20d42ed470181de26d22e6c0a1118112de36586d90cc212dc2eb454592ba14c66168a3488e319d409c8471134514ae4fa801b003a004c2e645298a5214aa297c52f0a621b5a0aec53102b90e861d085448df301d409d842d022a18f2350c4cf0201151635085448deb070c23146a194221a8428889168d431a8450a850714211a8609381c3043e01941e182c10dea1a8437bc57901460144267846a8deb070c508845d022a028c028846b0d13143c2674545943a2894308841113290e86344899485470e842a2424587b609120a0c2a302811a06382868085571c2c15542e58e160b9215fc40f057d1bbe1a6881a8aff1ba42bf44c58dd213122c3c349181900361a3800c8ac3161c2b0455f8b0e157a376c5870ef1169e2c3877a89a3161c26845838b0e160a229c58708a504062d381008b43168408045a38b4604022cfc59f020116a62d481008ae315c408045538aa604022a8c551020116762ce8100899f133c08045798af204022bdc57b020115ce2b981008aef15dc08045998b3204022acc5590201155e2ab810089931324080455b8ab60402375c76d02011b763b881008d631dcc08046af814202642fe46a983860a9a2d6c6d90b591a8e0b081c301391a862878a108d171fec1d282628d13009c5808a248d0b330c51a468382a2331a0a3c3db028d120e2418623068518061cd8a7f154e038c64980c101ae19143584391875a180414942818502180205ac39b016a1042174c2f105d2028a005c301071e1c14013823301d2221c4588a9d04be2b8c00541d38696043c1ea41878e0a21e43408391030e0b4a05ac70503a6000405a88bd10261cac53f84e9156119ee186867a8cff049437d467d84c2197414d466f8ce6032a32cc1cb0b75189e3108af0896304b403a84b08be7128424d846c8bdb0d345e945cb80ca1b5a2dfc6010c3e0a140a4867c82af0e9c0ab45b1871e2a12080c101133901760e1805c8b5b198419444eb82ea216c18586d689cf0c041c68316865f181c2084101865e25840808a47004e1fb45254101945e144448f810100be292a22fc5eb06f11146037813a866717e4216432f8a3a292a13bc455185613fa0f2c6d919d1064e1a684230c7a040e089833a820328bc28385b10666058423b821f00ba112c0e5880e81570d2c2cd40958226028a02fc0271601013e1c7866f13a901262e08af712ce289447e8451009e259c22885ad0b822bdc51288fd00922ccc402880b153a1e5c54981e5012901264b38049156e201402f880a809303c44b3820308a216b417f85c115ee009c51288fd02021e5c549878b0ffe117c04a8ab50b96139c22182770156204c313848f0f020124392879f0f621962080c0f112ce11442d685c115ee289447e8817012a1f9c3e284eb0b95025610182ff004e0cbc61d81930ffe117c15180ab0b7d017e4b38a9d18762a8c22182b104060bfc013832f032611442d685c115ee289447e8a090f2e2a4c3ff845f156a172c27380ab0c4e123c3e08c6f0129013e10185ad05fe009c07585f3166617b45b5810302022014405804f15461e5c41d8ca508be017c56142f585ea1da20cdc01904ba00a40cd466f874e0e944a28029130d19ae137866a84e30c3c188801e801b00341384087801a021a334c00d0d5d199e006866689af003426b4045801a011215fc00d057d1956006877c8ca3003443e4647801a2dd2258c00d096110d600684348c7b00344e14639801a3122311c00d18bd)) (q (ReplayFast.packedGroup 6 0x1ee434d412b82560d2c0c98165085a17e419c8450832704ac006834b0c7a1074089833b047632a209bc34b085a32a431e412b8326084409b836f0256044c051810f096208142778057041a141c3f7804308ca142c26742058326084409b820d09620d2c03a813b1952043c08b80a300ae1fac0218a2d0d12119209bc34b0dde025409b41938696064c03a824283d30e2c18e41c1933e29544e8898317f20c520d1c99f14aa27444c18bf90b6105961a5824300de0cca0b1c027177100b651a80270a2224940e08a5f00b60e6c530850f0df6180c2838a410de215dc2ec802d128a15240778d1501d2204c4ea8163137e06341158219150e00844b388b7087e055c32185df03de07dc00f402d8382016c530850f14be009c47e8a09073600b42838a410aee1bc437d86030a2224940b2880510162a1c54e8af5105a22dc060807b0a0232443df86e70fa6068c4ea871b02c626fc11582190232259c2e080750c3207a407e81150a4a16bc1e383d103fa08143b583310e1a106c05280a701462e0c15b8c4083d301d42ec84fd09fe04d436886bf01ee007c0f785d70bb6190c22a872f0a6a16820d1c165150e22dc4168805153a1444492850f0382016c5308a5f004e23f4504802d0a0e29042bb86f10df6180c33f82330b6226fc29a864317f2045c46e82770b41059628889250a1e070452f88fd14120e6c01680e307ee140445888bd04be20cc0b289d506022aec3828bc112ce0f2c06e8c0305960d2c0d141658382297c1cd8a09005a23f41fb8501117a20cc4588a9d0a222494287815f00b629840138507148215dc37886fb0c0609bc207871b02c626fc17f8a911926309c08c80dd03aa259c4528075048e0b1c63c841b078e0f44105876b014a0adc17c4163822e0fe422e84af192e259a086caa707ee1402016c02d0382016c53085070a1e15dc520402d821a00b44df8511124a045c5ff410d82c6275401689bf130e070402d8a610a2224942078bff07aa0d2c20382390e360c241fc86f30bb223740b282bb068a0ecc08641638a22249401689bf0a0e290408b81c114be058c180870504da25140f4801f03d703dc22c41638602070452f870504da251402d8a610de6144449280f502c6259c208860f00ba2ffa0f4c1c10a1e016c530802d137e1bcc28889250a0e29042bb811708ba325c4b3834b167107060f581c103d2143c5c341e98a22103c3a482df08e219d42b786ed0b820e641cb89450ab607a20f5c5110e6210e416f41c183d6143c0e041eb8a220b7c33a856f0b820e041cb85c70e7d070653081c10aee2ffa0e0c5a303d62984207855b0a0e29042bb872503821a844df8323005a09bc1e041eb94c212240f5850714821bc42bb87610c6a06a4208873f0db2025a244ca610907141c520843d8aee168a192c4cf014507ae2ab8551177507062bb86a10bee1c92056c4cf0b5100b650488fd130e02b419285c1146a06344a2843d13aa0e0c5e085750822038c0ea8603005a297c21c86d9052215ac1a18bba805b00b4208838305fe1b9405a87050c1e07ac0e084e909ca2b3a21ec0ad146a06344a28511124a0c944c38029087a016c53083210f7a007a21ec02908721b6425182910ad616cc00f43258dca1bec10c85bf14810c8638d83b301ea31541fd83fd0acd0abe49282a18a2228d210cc603012e03fc10c81250da2136c26e843b078628d4036851100260b7c0d48a608433025c0e1816109f628d428785110aee0b7c530412582ea072c35140ad815a03462878a34815b1b9437d85bf148220145718a9d130e03441e98ac9055e03f40fe80ad04e21d3404786ff0ad2297c10c812484e307f430186730bce05843a541258c062904115896703ea2d6c362897681a31b9437d85bf1482201454e898714c21bc42bb80d104e2049452f8b87169909c63018097038624540cc412591fa2a1c45b882d0dca1bec4028a9d141204944ea839b0b7e08ac4b38a41130e170451a8511018224942ec8271003e00a42f280930a92055c077862b0cae123c010427183ea1ef425285e50c86055a0ccc1990d4508ae520860f0c522f0c0ccc45d03fa03f42d740d18b7e290453085770dca1bec54388b7105a201454e8987141223f4190853504562e1c52f839b024a1cbc39589d50c861bf4315870301a2259c07f860f0c2a135432b83410e4e122400e40d194821bc430182ff0dca0a8407e85af065a07f41e3876b01a2025c0d48727038621d45dd40d1978607d40d984a504e20ddc1bf83b301a206643e842a18de2180c192843d09fa1afc51a8511124a01d42f981c3026a15945dd809702ee120a115c5350b7e290453085770de21b9437d8a87116e20b44028a9d130e282447e85fb14be0e6c092872b13aa1bf439283c70646149458a8415082e029411582a103120b9a2fdca610c062ea42ab85510ec22eec0d4863b192e025c5ad8966815b180c04b80ac8b7f141c51a445980d604d2165c39706320c5c20a84170bf603b40ec82cb153211622b7c6d905bd12b64a289870b7e275201dc17f00760602066c0cd0add0c160fb862683d31c5418284ac804b194c0f480248e97019404f45af804e2efa1fbc0e307ed06d64e580ab9332009c2d78a350156048e5f9895c815728d44cc80270246246c0da83c7079226d41a580ab063616463f68a30836b) (ReplayFast.packedGroup 6 0x144448480c503a6262c0e8821b022a08ac1a6827683a707344b9897d0a1e03ac2bb82c90e2e1c6408084c912ad074641f8986818b07344b9897d03a2262428780eb018a0e0436a86cd09b625b400483670b4616a44b885790992133c0518d0b12ad07464be8be703a624b4062822301d607344b98087130e1c5407580c5070207344b9894b04321b6411b873f03a21c9c616898b0de20f9a10cc9830432252a0e9c97d17ce07344b981d304d209da0e9c1cd12e603ac08a822b069a252c0e6897303a608644c1422b839a25cc0628381085e18f413b422392e20e344b640eb961a07344b986dd131620d4075421182c213ec3fc86d10d9a032c106c16906ed03ae07581cd12e6261c30586dd044503ae0e689730d621b7411181c3130e262406281cd12e6185c308894b1306019410f83c30426050c4b68ccb074e25c449685fd099e01cc23540c5841a25bc372897d12da0bfc10880c513121bfc283897f01d62a442088805150e180c54e8ae3116e11fc27187c1130e16ac305823906ae13dc0cc40eb81d609da062c20d12de25b417f897d039a25cc28786b10456165c5488317125a03ac0e980c4845708444028a9d045607344b9897d0a1e144448486b1042208344b7834d010e0ae416e421192fa307c4c5897d0422262439881cd12e608444c4876f12fa143c16440eb92da25f40e6897301ba03ac35b8908859315dc39286a10be908464b6897d039a25cc004850f0dba10f2102c5a30b5215ec19241cd841a25bc0e689830a7e261a0e6c205039a08344b786e512fa141c4bf898700b6262c10882c912ad08464be850712fe2c344c3820d12de1b94264844715fa0842164c2c916021aa2164c20d168625ba108c20d12de1b9458086f4840b261c0e6820d12de103c372896d160225f45f3805b0a0e262c4bf81670386011a0e6c1cd12fa261c09c898b040a25c4106896f0dca14fc5808bf30a0e260c4a5897f0db201940e8830509022f920e6c97d130e04e44c5820512e21c54106896f0dca2c34375853f1602260c36c81cc831f0f4419640018dca0f241838829153a0cb44158aa704be1c141c4800106c21ca4395818f018e0e5428c84930e1d08164b6820d12de08144c4897511a6084405a4205961a0d5416485510aae156c4ab897d119a19d44c582050dd61c441aa840f0cb61b641e0873e85930b244c342cb8a220b7a164c2c9131604e44be42c992fa1bac2d18577183d04ae2ad812a8577145c07b848085731fd44b8428983521daa13bc94b041a25bc3728bf3130d074e36c81d2833b06742964269869a0b7211dc7bb08ad08e6106896f0dca182c3088225130508de21c8c66846710e40f4422b866e252a0bac171025a05d2111c631131503862a583a70a76038432284b6841b261c106851d12d90866206896c840b08144c14211804e0842017c34b10b604bc0b8867b005e0fac65642119602261a106c94b12fa044c5f3420592da121c4c341ed825a04920f4c6d90b95078604583e483a710e41de873f0e8215540e8c65b1159073639f873d039a15442ab8956839b1cec388848502ce0bec0d482cf0ec209a40e880190446073415c84f509c10716616860083831b742164175868e0fb42fc863d17b904ae37587408037198432d801a812b15442cf403182e2216c03f84ef06961fa42fb86d3067600c404a411d899e02fa08bc9990227141c03f40bb933219d44d3407f8e8e040c4f280bb00fe0e5c4cd407f82560d2c08189e5017604744e683d50226045c0e987eb06121fa438d83f9070225fc3ca88a100fe07cc312829d03c21a0c32884a715bd04761c1899a822f02ec095810313ca0d2c185820d079a07a44e6838512fd02ee0c98a3d022e0d2c09580bb041a0c2c1e689cd03d225fc0e28a40822f02ec185820d03d225fc095834b0de62c6c0c98a3d020627940ba8a4105b6184408e40bb81760d2c09586f3038219ec21b8043022e04f20e0c1c102e107160e2899a817702ec3018588823b0f1c1ae86731032047444f41e982560d2c379867b022e1fa466d8bcf04a61faa0e2c301026107064cd8193065e28f205dc12b00ea02ec3f4830d06161fac0e087e90da6040c1a58171049216ec26581f305f102ee03a834b038a05c405d846c838b01d40e0c05708d1064e03a84bf00ae1952095c10313ca29140e0893d1336064c51e812b13ca0e5c1cd838312fe290c4e684d3027e1bb42ad4193820627940c9899a8383266c08189e5148a0e640954193948a1b7c09bc7ed005904ae33a8a2c822f01a403787eb06161fa2088c06919a1040e03a85870222143c1a58117020618f4095813d040a043c0c982c9051207bc0f680dd03aa12c409b86b1038a07044cd81e9148104de1a5813d026e00342fc8177015907162838110832704ac1a5813d0082081408781110a0e1faa08bc12b040a12c408b8057041a043c022823708d104461a58111038a064c3ba87ee832704ac1a58192838b04ac1a581c516e618f4081c3ed020508161a5813a83d325fc4e68165860207a2088c34b0256161c3108193145a142c16e8165022618e42308111089a0bd423d84a10fd2072623c85a082cb0d2c258812b0b0e18840c980570c060b7408784650fde133c0e481ed0fd2059451c41938082300a0b2c057146a28c44cc897d0cee192c66f88531132)))) (q (q (q (ReplayFast.packedGroup 6 0x1146360888283570bfc4df418f820e063a0adc1ab02b511360278966888722cc4da422d866e28c2062c22d01890e161c280c483eb07d406242b985720312088c111018909be45780c483cb079406241a384de068a0e3c26f038d0c8619080c481bf09bc06f443d84de1732210c67d0189066e0cd80c485070a0c06243918722031220cc26f0d090ba617480c485030a04062400f84de003a114c2290189104e3f980c48817104c06244078cce03121fbca6501890fb62e780c487cf135c0624237846e0312129c25301890b0e16180c486870d0c062404d809a03120a1c26f028504fe09f80c487cb134c062435b86b60312148c29101890a5614a80c487c3182406243df8f7a03121ebc5b301890f5613788ba879b10840624029805203121e2c56301890f065e780c4877f188c0624241848203121ddc61f0189001e00380c4816709bc05943b997b203121dac5d101890ece58280c481030204062428b85160312142c28501890bae17580c4811b09bc046426184c20312146c28d01890eb632f80c4872b197406242f984de19b2041c0830189097612e80c485ef0efc06242ef85de03120fdc26f03f50bce13782f685e309bc17c429b8536031214cc29901890bb633280c4853b0a7406242cf84de0f12164c66301890abe1da80c483e707cc06241f983f20312143c28701890a8617880c4840b0bcc06241c1877203120d7c3b3018905de51a86b1170e0b2c4f6404f855e268c0d78177005a27b41a681c114be013c38d83e901a2059c16741c1805a07044f6404f94c200b44f68103137e0bfc02789450dfe09b451a41af934600b44f681af14be0a8449281c182ee021c06886b0835f268c1508925009e251401683a713da040c4df8411012e28d42a485970a0e143c5438a41116e06bc23f8a6082ef28d44e389d502ee070453083db146a0e7c0278945069a268c1c680ef0759070651a850f146a1d240e08731073e1b741648bfe835f1b742bb82c90d961aec0d786c30992129c2cf41c194be0e7c36e8a35081e268c004848282ef28d44df839f0206271a027c04f055d04565fc8358809f013c1a6839e809f28d428789a3005a27b451a804f02ee109c31e85071482045416e4177809e300c4d1802d13da040c4df82ff01ba0e040bb83af063227544028a9d05ba03f40028a610dba081417681c0809f300c4d1802d13da040c4df80dd078e013c1c083ac809f300c4d1802d13da040c4df80f701ea03741ca8a5f009e0eb640083ab81fa0b721cac9a3005a27b408186b1072a08ae043822b05b90afe15f80c4873f08644f6433386660312116c4390459096e12d80c4872b1dbc10d4293852603121c9c70710850e2e455811f0132117a027c04f003d0e26198890a870b187c53c436f97e6268a1b3c9e3027700242d140c98276032409e43618a22278c5d48511145a0b2451c40e1954e03821afc1c307250b9e0e18161013a0f0c0fe867308310a9654e8ae30a3e1d340fe866e853f18541b341758d6603120a3c4c70fd9005e00b86eb0d6224a4092c3351221005e48580170db22484057c487124902a60ba8124802f005c49280a90e7a10e405740a9804e249437d8b010c222484330865b0152246c0d2857109b605840e184fa815f24846a98ba8802f02bc49285570ab60d8447b89051236181464f80c507460a7c32d8635124218440a38631121e069400b8928853f156c482855711ee02bc1b08605018a0e8c64f891b124a0ab4487814786020c644028507123a009c16489290c621c2c5808603054a022c21a8161028e2432057c92512220cd44948ba9015e246c0d286f10aee1d8402f81a8815f244419a8ba906c21cf41b08911066a24a449280270b4615cc054866115d1000618383c907121c140008417097602bc1b7835f07960a7c173436f8dca207c12f8815116219fa1b0c55106c10d9e26386fa86c3155c054435d96ca03121aac4810dad045e08b898c83eb18840fa86aa83730eac3eb81b8868b1c4431a863f0e7e1b041bb417982f2185c2df425585fe0e9444385350b45080e2a9825482f307f4101861702f10cee0e18a3c8673193c34541f183e20312103c2070d4d0cde288892082f32f0c314415b873e32440bc870302b61c4a199c439160d0c6e0fa80c484ab0c6c2ab82548637052c2ad87de859f1b740e082cf0ec9049618d859a817713c437289910666266c1cf80bb13460cc448586fb0c061fb45808bf3133e25340328305024a01743fb40bb8de202ea199c9910dca1c8435c86bf1346266402d89a70666141c19b84fb13350cde58083e086672664287857716750cc62888998865f1c6c191876a864b1b6c062431d8ab227e218ac71b07d21d8a185c51112150bee1d680c485eb13042d442cf8af618f215cc5f10abd09a61eb8268856b169406242698a8609a213bc3fb06ed09a60d88ae68473184c1fd87630ce606fc44a8442846f0eb41ef421b869a086a115c429085e201c0cf82b5014504c61c083bb02620312111c3bb0189086e214842f07e618f210cc02d1345079621c855b14c9074651a89e303a20ef40e68a3103a7121c4cc41d193c61dbc51c86df0b22278c35881d10c422c3c2858197145a1adc092814e83a3278c3b78a39185a25720e6c439046e102c50d80eb8e220792062c97d183e07344b980eb12fa) (ReplayFast.packedGroup 6 0x3dc031807d1a12157c2ce813d084a02fa04dc1a7056e1a7422e8426806f0c2402a8025009603dc0308777075e00dc4df89c1136a1474004894f069a01a43348132806f03dc02a8025009601843bb83af0c6a11ec04d8a5f061e02cc01b8d5314a900de188830f06121b3c36086d3014207dc022803712d2175409a869d01a605bc3fc40a18d821b4c22585dc81370bf402a8025009603dc03087770c6a11ec36086d304e60e9404d8535001218c44438a310c062b1a04dc3af0c6a0c3c02a80b301ee1b043698d0902fa17f401e803f034e0adc2ee869d084e0d344b14061861e1b3c364821105121d943b580b30d0e123c242847d075e1b742fe855f1a11012e02580a10aa61564009840f0612015403080bb004a03dc36786c9013611ec108828901972c3c01640a18612103c02a806101761b0436a802501ee1b24369812110d205f4042803d007e01f400980cb0bba18d419780a081971b54434817d010a004c184840f01761b3c36482df08f608442f0828880c31b0402580f70d9e04841db82bb06a6156c0958013162212ba025c04b057603dc1db83530026103c090806108f60b7c37680ea80c3012c15d80f7076e0d4c009802506121b3c3648211051212c458082188097103c012805501ee0c2436786c90d820bf436981210176012c23d821103f1012e20783d505be19d418282d4804b0c24030840f00aa012c05d80f701960c440d08025033a00b2012c40f07aa28dc51880250c2a11a20d0c30900aa012c030840f0176032c18886c10da600b40d0851d060a25720d0c0f7033b147428785770af6047c283813500ea257a065c04b0612018420780550176028623d809b881e0f5401682db00b6103c0b68a370c9e0652025c30900c2103c07b80cb027a0d3c15d83b706a6004c090804f013611ec02580a116220b7a050c47b081e156c37681cd05bd026e07b82bb076e0d4c00986cf0da608441468757013602840c2817b0e6e0dcc32040a1876e01f40d080a281370edc07b821105760d4c009828d0eae1b04367812b0da6026c050826509a2114c32087370d260612065c2bb01ee0edc1a9801300c600cc0c2817b08de156c0ce82390145018602a80f706121b0417e86d305020ebc15c836505c6032c0c2803d007e0184358849680c311ec14d81eb038a08c44a682730df601844b1423185362fca0f5c44d0b6e268a0e2c1c512d1032e07b828101f20b8c187836506120ae41d786c90da6156c2a98599034211e40f584f90e5a0c5411880a3056e0acc58780ca846311ec14d809b043a1bec301860b04610c564d18a5f001228d207cc3af01f217aa0d0c0f7034211bc019813485c70d9414080f706220c2436482110aee15ec36e811f0e5a0c5415b82e286cb143c4cc80f705020ae41624303937e14744a742c592ba147451a42b9869a0a4e034813c8503264414086c10da60c141ee428d8d9e1b043d2873e85030c241a7882482fb06141b5817c84230c8c1b280f986da335a02ac1af010603dc237817b06e607cc18480f907c20eb41f380550422028a07cc1af010603dc237817b06e607cc1848055014603e40c2836d051a00dc041829305020a664c8845b13dd0a0614083850b3a02fa149c5270abe0fb425e428d8146020c0f9840f04230d3c5a041f98b4e1d9202ac0f903f206bc04180f7030a05ec293837308de07cc1b686cf0d9201541f080130ab20f341f682b70976048423d82df0979015607b81af010605ec1b98211075a0152108c6cf0da60a643204055861206bc07b808308de06140bd830f01f208e423d847d006e07e4293837303e60db4090828d0c6a0b1402a855f05be0a4c1c28599026a22ac0e182108537009c374898c85271b2418189e8847311f404d83730a4e1b3c36486d30d0e128411c86410e6e157a07cc1af010603dc0c2817b0a4e0dcc23781f30d920a6c1c884a700260ed41ca82b901f20a4c2af8303824208e423d82df12a6281c4f6423981360c0c2cc84a081f3026c364899101f218c423d8303094208e42cc42b9810603dc0d7817b06e60e4423781f30612028c031834f02790a4e04181af01ee05ec1b9829b030a149c2538013072a0ed431a830907220a4c163864306da1b3c36489e91376295424a819508f61e943b582b90b3107ce17481f305250f8636786c107c20a4400944b98972254a16ac9b512ba0f4c16a44bb8b4e1d8a14cc2b7053108e618486cf0d9225344c689a31a4226944cf85a70c9208e205dc98d01762692258c027176512be16f847a89471b7c25e821900b6048a250c3230b1d12564f4839b14a9124e37284931772258a249c5030a7e1132247cb0f13d905b64d5816d13690c0e343832e833f032418140d391560df41bd819f01a50a8e1778223085d092e41688b716de152c12583d1054507060e085e488f711ec514892883a30e5c0e8447b88f618044b5447b934e089c013844d08f61fb452b447b88f628e42838a45091311fc225847688f7089c23d44838746165a23fc16108b107461d181d10bc902a61a380a888f7113402f89a688d3184422641ad83aa0c6c16d81ac832701fc277819284c71ad435682630631119624a854e88c30c04382833883cb0bdc19986ed03c903861d38a7f01c1078e3d781e309cd11761a6894c83eb0bbc0fa4459825a01d40f6805d0c39)) (q (ReplayFast.packedGroup 6 0x257401789b507a6011434b86990e9a2ddc220404587a61bfc36f8799032a0a5c4144035881e02ac4e5803512ba01141cf8079083226641cb8089066a0b7c06189b507a61a44208879903fa180c34a860b1052019454e8ae30d4614940d0808e818720fc017408980f226641cb840f073e00d46a98a31161e1434399818a80f3036405589cb146e0abc061803512ba1c5420780f31462162c18d80790e460a841618089084103ce2078d53073d036605589cb146e0abc20780c3073e1c5436f855b0fda162a061ca37018602ac4e583b7081e1d2437681cd0a260b7a061c5e50a260b7c061840f0e9228dc05589cb006a257419a80d9073a20a457180450dbe266437d850b0b1a01fc51689b507a61a44138808e81b31bb41f24045808a030c016c02d1461030e163803512ba28dc05589cb081e106403cc74907ca04fc18d82950dda1c8a022c40f0c6201145188611073d01164cc87490156272c51b8715006a257436c80450cb619844088631081e0e7c3058065060a120406189b507a6180c0958a2d0a2a0b2432186df13ee23a40e8850d0f32042c414882b105e079c0ec8a9d15c6151c53f87a70a4a0e4c03e869f020a1c74079867915321fc403c40c380ca174c42d85850a5e0af41fa837e808b28dc36c86310c0600d44ae80ab13961c54207899901860e7c30585bd06b608841b881d503a20114188810b136a062c0c985d310b613bc00b80b303d206b406c85e5076e0df2085cc731925030e4cc803512ba28dc05589cb0e2a1d244fb88e9081e1bb415a873d0e7e074429a83b70a26179419a81b1037620ac418850b14fe21bc03f8595136a01f42b683d30956324c06180ed021607641b141a189e628b201ac6df0e9200d437d402d9332121c016419d8aee11ea0c5c95d145a26d40e18592830b1c1441488b1082e105439585b105a614dc100417782060d340bb81690e922954358822a82d305a42f281770dfe040c4dd899f02fb0bfc1368a3082d3267c1a6816900ea20942088a31064e025c283833a82ef11ec10d875d0db905a6301816882e71474529416f9122294a0b4c411133d05060b1899e82771bac0e44133830a1792086c0710279039637f81dd067103460b48640806b185c07289ed0c2e268c301860f0c2e18a40688a3501ca089c01a810d14bd04ae0b0835e821b1444283801714821834135403591fa2824032847b0dbe089c37f8035074a14c42838033124a2904461860d06ae1afc1334035844e001c1dd82050a62141c4928a41006a00fc13340f98d7a1aec17386a3078e0832073c0630bc9039630b821881a3185c06840d78d8e1b4438582a481a70f6c002851f05ca0aac2bf84c509e6179c12240c187361cca05dc215013d0286225832481371bec2868611147902462b885a2810b1444259407d933226d40e88a9080c3039c072899880ab27a41658a30806b00d419f404b8bde26d201fc6bf0d7215e4319403b8e86141c0154037836a278a015c5510aae2b7a011c925124e193c16d891311920f54019882b112e31e420d818b007622f456887ab063e038c1ba87a3004609a4166845705520ac401584c30d3d008e01d88bd15a20c7c48988c901c60dd442787d5116e008c3d582db006620ac63c841b0316225c3278037036e115c2a48c9f0552098c276827d0922050201bc03b117a2b4418f89131192038c1ba888f0f560b6c019882b0836225c3278675012233bc053827d0c5e00da01dc2db1192244c019882b18f2106c0c588970c9e19d4322872f01ae03040ab870908ea14f43eb8893036e02446778037961e113a019ca7f021900964f2850713c5007e188830f004a1fdc3f7801f0a0e1fac21b851d161e11dc2e24025804a012c1b240258096009415d80f7076e0d4c00986cf0d82156c0958497162211ec0bb86b11aa90096025802501ee00cc01f803701f20a6201bc30f00aa1b3c3648025006e1dac05980f7006600fc01d804b05320ebc357837b062a05440b9801309360184212888b01462c3c0df4061809603dc0128033007e1b2401b86cf05320c3c02a876b01660ebc21382b7168217f201bc0f7004a00cc01f804b053201f401b806080fb0d3407b8025006600fc030c06108e6154c18e406188f603dc0128033007e012c02a82fd00c228dc287806382be080a030c535074a002444381dd12b900fe36a886902fa0214009403b8096009407b807d075e03e4214834d06120d3c01d803d858a266201dc50f061203dc07c86cf0d9200943b2847b0066012c02a803b129a04ec4b4403b82be00ec10185a2807712c41b781dd0a3a09544df403781ee0a4a019c8250066190c07b8055004a012c030847b00c60c2414d82fd006e0e941ac86fb117a2b4418b81d50c061b043698af10cd500de18480f700aa0094025806108f60a6c4c8836f08b900ce031803701ee0154012804b00c211ec36786c105fa1b4c320836906e600ec0bd8535006600f401f813d0bba026c4c8845d133e077c3528314813709cc0048a3080c7012c4f78a5f01ee01540128061104a0d340e24037804a012c01b806300fb26444f789e30a1e0d9a031c03700aa03dc012848508fa0ebc07c842908560d3415b82f31a1202f42af8100806f0c3c02a80b301ee0094025806106121ddc1d7806301f217f401b809b1319018e1d7848508fa) (ReplayFast.packedGroup 6 0x1792041c0830bc903de07b85e4835b0edc2f241a9875e17920d3c3bd0bc905460a885e4829305242f2414d829a17920d0c7490b09066e3b5847a832b1d8423d41938eca11ea0c7c76308f506363b3847a831715ec23d41858dba11ea0bdc1a908f505d61fd847a82e30ff423d416787e611ea0aec3f108f5056e200847a82ab15f423d414f837e11ea09fc3e908f504ee1f7847a826f1d7c23d413587f211ea095c76f08f5048e0b3847a82371c5c23d410b8de211ea07fc6f308f503d638d847a81e704ec2d44033874a00ca070c50d06c1037e1a686f881b3049c3064049809e012206ac6d9051d033e187819a81970bec20340c7887205d202ec16100b903060fb84a4816b013c07f40ab859600b2053c6750059026601689e2811f1cf415a8557062502263a0873f075a00ea03cc2ff003e000c01381d905a220a44158a9d14fe00cc1968499152100de17f801f0006009c1e48705006e20a40c284170796062440f8815065900de38283c905fe000c0138a9d04be00dc19680c70f21018e0018c93150e20b45b788b710162bd417f801f05b60b4413f867107a2029c0ad820a809b000c6498a87116e201412f8a9d05fe009c1e48705040e1e445de832d0a3219340334037806e1a3412b40358a9203bc001818d150e0084218824a805315cc23d401f8a2200b2001c04d000600b42888031002d000e02683990bca0e0c1cb8121003e020400180290e2a1124031847d076a0f5c1df861b05be03dc23d80790069018e1cc85e5003e0e5c040804d0706000c22487150242103c05583990bca013403180798062156a031c39707060e642f2804d003e000c38a8027026e01e2001c081013204841c0800311c20ee40c080f502ba06f401883f705be11ec37585a2803f048402683990bca0e5c2078063009a0e0c1cc85e5003e0e041cb800311c20e6c01381d707ee100a001c3ad005a00c42ad847100060116375847a803f048402683990bca0e5c207801f008a022420940458732179400f804d0e2a04841cb8381081e023c0a8814901460114055c47b0ade0a44295408f8732179400f804d072e048420784cd01130c8c031c47b03ca0b7a026c3990bca0e6c1cb8381081e24d40148089045e013404780ab016a018c0bf40b5805205340a488090146020c12d81f2815700a4117808100de0ee4150817b017e054424d814a811f0ffc1cd851d14bd018e0188062809b103c49a83990bca022400f839b072e00a41c0802708fa1214130804d07ae0524404808303e6046c1ff4089873623aa01ac2f7003e01141dc803480f30bdc1ae89d1045a00a400f804506ba2744116801f13a208b419080350fb603dc1dc403787920caa01ac0a306461722018c50f005b2664065802c805f06bc2f2402d881e0e7c01b85e5005e00b404789990db228dc01a847b13ee23a428e895d006226d405a89cb005201e419083df0fdd01e635f891b032e01e404240318062127c2a04037805e00b404789990db228dc35f803508f627dc474840f073e00dc28e808912ba272c03c80b5010a26d4018891a811300dc207839f005a00bc0478999004e1b6451b82750d7e1b04044803508f627dc474851d12ba102c03c8085123600c403a89b505fe092c0678815026a229407e88ab076614941e3828280f3059c0e18734806f103c1cf802d011e266436c8a37006a11ec0b389f711d201e4289895d1236142c516847708961162017c40f006e00b404786d9006a11ec0b380ab12ba037c48d802f08ee01740f68744805f00b404789990156257436c803508f6037c48d802f136a0bfc03a812700ca09240138a3704ea1b04044816713ee23a42078a2d14da0e7c20c80c10a4219cc06a818f01b22a1c5488bb101ba07540ec8135048e03f417885250b5e02941e7823b04110366327882d1132092c20d811901621a7a06ac64f102e2a7440a87a71052092c34f82d1083604640aa40c18c9e0bfc01381fd039603041e380cf047a22944558813102a0dfc2a38aa70496093c32287290e5e09f43818464819f03740a78a910bca2a1c12540c385fe009c414882b153a29fc12c88a481830b4454f8b1481572664207851d073d023e4cc840f073e009c091802d024e0224032803508f6059c18280c10156204404785b50fde137c1aa81b4815700b409380ab06360d0a055c02d006a11ec0558a2d019e030c0e340cf805a01941828127006a11ec0b381a90b6a1fbc2e989b513ee23a451b80df016a246c4e580750622078406a80cf026903060168127006a11ec2d68329088e0bb424e80df123601d4236408f806a11ec0b3802d011e10240328305024e02ac5168089036a120436b852909be148c1f585db08aa142c2d0408f806a11ec0d4802d00ca0c140448167081e083c0e587ef0182204426f808e8187142c37540c1824e01941948447093a08d42ed40ab805a049c0448065006a11ec0b3840f038628d4153851d12ba0c140f687ef08ce023e36b8311006d022601a847b0e3600b421c8a370e2e1c6440889cb0d7601940938329088e190c2ed8bbd03aa22f45688575133101e617080e11055011612d82768063059c1a58171006219ec04c806f0782094c3f74035805a086401a804513321bdc36f8b01018214340c54045866a103c1cf86df0df600d44cc839b036a1bfc36f86170c16))) (q (q (ReplayFast.packedGroup 6 0xd4055813b068e07ac31e818b031a017c0e840c38216080a057c2ef01ed02ae055803480b302040e480590265019e0c280f50352064c36481b280ab06a4215403580aa00d40b18330806b007c0068493006a01b40fc89c0806b00d40618906806b003405786530926007c0c2840f01e2253c09d8349085210b41c082c7006a2534033895d12a20024382844d0c220bd45d640f1815e03c44d185b9001903c600f84930a3a26344cc858316750396006849301ca007a057c493001a03c4057890a81ef070421540f1803e003407280f1030a03dc0c689bf069207440f586cf023608141758109067d03de0c2818b077610b41a489be81e30614243898d069207ac10283bb161e0cfc0c586cf03a1039609d84b11731038e0c285a90b461324014814a8187242c28e89248173048c08d817b031d00d60c28349027610b421480ff036e10f407a830916e200d4110810f02b1026e091806903ed014e05c819e803f12d400f800d00a6026c0a3804e8137014c00680c30136045a061c05301860032055c04f0156003206fc0290b3d033603a8c7105b9030e29f804e815712c43f6402f805e08340f482e90146020405540b58c2202d204dc487009d014e029805580aa0032029c0990a22014c14f800c80a7003430a840d0df6004e3708013096100e62d4803b0072014c0bd409781fe06540c986a1029e056c051403581fe03d401a813504220dfa041c045039901b600b892680ab1134243894c806b03d40df402d81ea033a009c6e30a6606741c3400d8eba294c4cf8013045600340818921004e104404b84350135003602a800c802700344dd899f0026295437f817d005900360168013045600d403689e9068e06140f5800d05de18f40db818b01ea0742036c0350456007c0368920806b267c01386fb012e048c11689bb010600d44f481850456004c52a802d069a05a403a82dd036e032407a813f01be064c0c5811e8107267c01a822b0822180c04b822d13d20bbc1a685ed00ea044406481cb0fb500d6518899f0026295401688f5006a294a02fc6cf023609ec2cd402d946208ac0168113045900b64cf8083124200b402f89bb05fe004c52a83a51462264c54388b7133e004c52a83a50229020e02f801314aa00b4041805502d2017c02a81a913a228c44dd805f07b6267c17f801314aa00b41d28a0111ea294c5fc846106b2252434081e703b222f428d819115a2038c2024083933e26ec17f801314aa258c0728a5280bf017c1164067830a04fc0d4842880bf267c0138a3100be03dc6a186fb12c6141c51e809708fd017e0338a31133e26ec17f801314aa00b40138a0111ea350c4b180330a0e1bec4098a3d0c0622940858a5300be083c36886a280cf26ec033899f0026295401683a501ba2a4454388b713d2058c4b181a3035205a2033c9e9133e058c35b8962805b28c4287802c809b05240e2402d933e019c00f8921081e00b402a80c3009a274407889bb02e6007c0a08920809b267c01780f5078a03340a180830099033606680f70fb5050e017817f0266053410d4083805e06bc0d88b69048209843ed837b010605240f940c3805a030c4e880f11376294c4cf801f124214740a0c11312c503c6016899f0026295450088f5006e294a061c40f00aa267c00f892102e205d4051808102c6258c15080ab899e1da2033ca3113d2004c52a899f057e01360b18962806f0f2400f838f0e0a0c04055804d030e00dc32680f1178217fc07488050a72097c03340ab80062c841d0882a80ff064c215818b077501b603f85071461011e091800302f6022c0c7809f078e030c1684013828627a40188a3114a6050c4f480ab008a2ea44cf801f124205044b184110c16141c0918a3d03ae11fc0e1817b00da011c009414382de1d74358409d8386058435e86c1013a0f0c1f181430bc505de31b86350785033e18780ce82a305440e481810bd60a2c1bd416f9462143c51883371462267c0bb81a7070203bc0b74177845605dc1164199833a0662115c14112c502462a8809082df28c44cf8507147a160c4dd816f12c6037c1e38801069a0eaa110c02903a106ce07a818d06ee064c0d981228437020c3ed421988be0524051421182860cf2107c40f00aa00b4587850f0a0e083c51e420d81ea05c410641e981ea05d40f4420f8386067427d420d805e05241bc4209827603fc0c74207831618f2101c19d03250806188830f0fed07e64d28103081a25a20fbc18f085a053c17941eb8276061421641e984b60dda0f2c96903ca290c2838a3683cb295424488ea83bf077c47541e18d7e1374182843a83bf184452a861712d228dc3058489030504f603a84bf13820d340fa813d05ba032406e80fd03be07f40e585af1012204c07b8a7f03b5077e2dd8c7f03de2022080c19d020100e643a803883af06740858194837f03fc0df406f80de01a60b3815d014501060348243008204f20e8c0ff0276064a01cc463007211aa04ec6bd0d7202720e6c19d0b4507260408180838f15a407e8432838b0604142837a837f04d40c740cf805e0974067815106f901ae03580f7027906f603984cf010202fa0ddc18b0145057e0af8560836f057c16740fb82be03ea046c15f011905660af8158830306042f2417f82fe17920dac55b0bc906c62ac85e4835f154c2f240818102) (ReplayFast.packedGroup 6 0x274221404b80d6012c221406b825a0d3403a80c900d618740488658813b013c0968083044e013437f82bf074a193c28881a50e52243c00288b08107019451b89cb12361bfc1ed850d145a05840e183e28033266420782270712141c00c404b81f204b425881a90096020c04e864301560bfc05a86b7022e03741d2878d063102d60a081a48157027407c84b10352012c04181411675027607c84b10352012c041812d044e013c026864f0dfe02d417f83a506720d640ea88bd019a02ac568809d1522069406e86b6816b06a41c480b504020d3403a811f05ba03241c587f7012202aa044c06506ad020e0968065146e266437f83a50106190c39488b1117a2b8c5688a9101ba1adc48d808503da00341ab408385fe0e9437f812d009e193c19c835903aa22f406680ab15a20274548808501ba1adc48d404b881e089c02582ef011202a40268083020a001c4084083835206bc0a8406f8a46057a00fc065018202fc1e180bd019e085c557401d8182019405f83c3017a041c0bd81fd0b5e03f400f8135003a01bc04140f98a1e03e209ec40f001212b400340f981f212c42a6895c81f3143c07c4115844e0132072c123029e039207cca6d0a26047c48d40e1828204f2040c0c1017e04f418780f88097070408a82ef01c20a74040804a828301940608010827b058403280c10386160406640e1822a0382098c0ff0261039610980e4808303040204027804e21c45d8413b937e309c2264135811202a40a5407f830a03d409f82fb00fd04ce4b48c2d14bd04c6043809b016d04ae09580c4825f077c59a412794be077c31841258146062c0cd400d83c2003208fc4890019013602681e4806f013401b4117827a0032050c0a10019045618d800c82270b24006411186b60032087c33300190316062800c821708a4006410987ca0032083c1f10019031e063800c820b09bc006401b80360032080c233001903ae075800c81ff10e400640d981b20032079c4bf001903c6182800c81db16b400640e58a420032070c5bd0019036e112800c80cb019400640d786e2003206ac0d50019033616c800c8183049c00640bf8682003205ec21f001902d6060800c81671a3c00640ab96920032054c3950019026e32d800c812307bc006408b88960032044c2ed0019021e330800c8107177c006407d809a186203bc6d9001901be223800c80c302a4006405f801a04bc18d82ef069a0934037842c80af07d400640558c9e0ea41ac4053827e0152026c5c1001900664a680191335012e0e086c10d7608dc10c4049838201341dd40398a22049200cc4d908ee11fc0218c0280230f0c0bb86a305820682002c1c315c62a741ed84c5000a035c0e3400d801a1b7c00c400d8022003401c840d08e500e6006803903a61132020c123011605ec04f40398a1e004201acc9f00f9007e09184db02aa070c282401980ee1bea00ac50f0131004600f8035003200e4008800d0092069c03083b10f5e088c0278ba9030a0054061842d0c7a062c0c9812302ca010200ac185015601a2008c01f007200d400b8103003201240068185010e069c3d7804f05460e045d48011018610b431e818b0326048c00a80419676266200ac64b002a1c040b24011806a003400f80190072005c0818049034e2ea40c2815d083a014c0258091021606742ec864703ae181c07d89f90022010406d817a8097007c01a80190072059c025801680a705740b38185002e021c02487af0546040c0278ba900960244085819d0c8e075c041860701ba1ce404483128097040c0664049830a319403480b4807300d400f8019009207ac0c28ba903a2062c10482b7014602f407280c30b5200ec05c805700710126024801f006a06145d480e500bd012600f81850032039401a842d058e02cc0068ba90186088c029804b013601244a689a319c62352024c3b10f5e0c1c0988049146902ce00c801f016602d60c284288167007c0c28069003210bc05e813b00a604040424053817a007c0c28101006a005c00c805280cf18f40c5819280ab0614033820700a902ae042819d0d4102260b2817a803300d400f8019030a0d3400b840f01c1006600f8019069200d400f8185002e2ea409d805f8186021200cc035003e06145d4805f01860d4401a805f003e02245d48185001a02ac00c819281572ea40c286c90d72048c05983b10f5e02ac4df848d131902ce3a0873f007608fc055804a8033012c0068035003e017c5d48185031e00641d8818b011202ac05c814f007602b405140198052062c00f805f006a02245d48185001a10ac15b82f3017a02d400c80ab017200ec0794019868a02fc360845106ee056400c80b2817f0ab468d82f8816b06d40794089806a2ea400f8185044610ac1dd818b03261ae4085808880bf0d4400f818500d21a8400f84b1006a061420f815d00d2059c09f83c7081e00340ce8029015a06d43d7805f009502ae05580bf016a28d205fc0ab016a01244d140b585ae123422e40ab93aa0b5c4a84077816a003202fc05f060e0484052895d133228b447489f703c60e34402880d153a0944196832b07b2041408381b900a2133c0ff80bf01e603b4245405f8a0e1ebc2588121014a257c476899b03c60e340778805101a200454e825107b2014426780bf01e601dc29a816b031206e201ac01f030a)) (q (ReplayFast.packedGroup 6 0xadc04f400d8002004400480230019004600b8010800f03b4060807710b601940898007018e035c050806f0c720402007c07710b60c340078101019a137c00d400b83f610dc0594009801600040048019003e02640098027073e006406c851d16b9009e01884bc802726441cf8019129a00c40098bf2801700040048019003e002c00a401980ea03ca00ac099002a006200fc0010012040c00f80d9004e0b142838a410a3a257a013c0191331008e23981030a1e0b1200fc01f0012143c00081030589007e0048001133211cc00cc0d916750026004801181320c2c00c8197073e004428e8b908023026400881a480130024475401d90b601940a780ba8013000400c8009032e0e2420781850121006601c801780020024030801907110026030803c800b01142a88026800303e400080050012005c0118045003a007c1cf812301fe01dc01481b50e7a026c01383128047011409180ff00ee044c011873d0aa2023a00fc017073e0114084801f00530264258802918a6030403284830822201430b8507153a00fa014c4b1117d005e04c80110bde004404c80210a0e04440228017025a0e7c00e80ff13ca011c0158adf004f00a42d140178132005c2848a2a80432cec04c401f80ee06d40d68278803b03fc03b80870889002607c8001000a0024022812300ee0304076801f003a01a40ae84cf0042087450b81cf019a04c42a880de80430074022812301fe01dc0328041013e0c4c09b8094803f011407f8077076204fc13c80eb018600ea004c00d0256011409180ff00ee019409680d5001200740b380690c7a03c4046807302390076022812301fe01dc0c980b900520c4a008c1ed00d5002602280ff076204fc033842a800b03e40008005013205b41cf8139095202641cf813900ee1c8403280f10a2201b4283847f13c90016000800500ee03842a2802f17fd001607c8001001a01dc002834d00ca03c403a8c03019203ea002c0f90002003400b86b10012144409684b100ee01944da8999006a20140428011000a18b2006c6b101fe01dc0da81a70e8100260888007013205b41cf813902a5001e35880c4800303e403284b10002001c004800d004228dc4e08969003a0e8c61388050a0e2a7400f8a42803b00844e08a37004e165c4028a9d0a0e00745214027824632341c6807f13ad008618182c5074e009c2cb8507100a2a740104027874e0b142cb8805153a141c0328bf30822257c301819880430194520801f81820662006c009000e0004113804d01f2007c1d38227001a165c01383a70b2e2a1c45b854901de10440108c910a76157403d807d08621efc25b4027950e22dc2a480ef074e00840ab843f0c86042a006c0e5013206140278027001a170c54388b70aba14d405681bb0b45009e04c8185024601fc02f89cb193e246c0748535039a0212004c0070002002409386ff058a024c1814009822a001c00180010dfe002404c80931355002600380010962013c0048055117a2b4400681db003f26d42838511136e047c486400d81ba1adc64f40098dfe015c00480931165002664f86ff025a01944da80831236170c2058085100a00345718088800f12c446280531331000607c8001000e00b4004801f073e009c28e8032803f0e7c00f8027825e270200fc39f09622fcc1cf809912a62554467894f006e2544283801f12bd00260168007000203e4013840f00ca03040248a37009600240bd83c30305012e0c280e3015a01a405c4049818201941d282c5006614744df813b100a2a740cc8bfe80670b14060806512aa233c4a780330a0e204c01fc19912bd009e07c840f024601fc0118027001306bc0d880e700122042011c06502f6046c0548022804f061401385a2805b00044a684b106dd009e0e08185031601641dd806901ed008e0688040800f000400384a28017000c25c4007800212c407c80070016049c1d282c50046193c28e863106b2253c28388b105fe257c54e825f15c6050401380d312a1009e0d4808080471bfc0d5844d137e282447e81dd0c6200cc0bc85071186009c52080fd01b500664e3851d16f1002e0008022800f000407c8019004604cc060840f058a001c1dd802d06060b14005802f985a2d72016c03f01c1002e09e8a0911fa0e3c1ed800b0a0e13a452081451521008e4a68c2d1345006607c800106a20e2400c8a370a2201b200cc40f0032008c004812916f1008e06080831369006620780cb003e1504003800908460122000c22701f20064025805b005a000408f839f009a02642f780990bd2141c47689fb006e2732000c099088623ac0118099044e144448889131192243c01b8000805b016c072812d044e019407a809d023e00b41ea839f009a026401285ef05b6193c09081230a0e23b44fd80630066079c415889700f2046420d83c707a202c4105869f014a19cc092402d80ea00b401786c1062203c430e409d80b6026404e80238a22008c488409d813200b40d2806b824601940ce81c3001a13ea02dc09900a71444485811f1675012e07c8019025a103c0c2806b022a014c027804b0712024402d89b4812300240e681a480b701944e5891b0e3e02144588a9d0331012e0c282ef015e06f403440198032012c0018039023e0092001c003014d00e601c80988097026402d8990803312c4035804b0032) (q (ReplayFast.packedGroup 2 0x133c045846c801b001c00080110012044c00c80ff00ee216c03280c101da033405080d7020e18e421b810100ba137c05b8021001a0094001804502f6043c1438640801b00c425c400780020044004800d069200640608007001e008c358801300e2133c086846d008603ea009c85b00ca17e421682f3042a) (ReplayFast.packedGroup 1 0x8c97089a2c3c000c00d000e00040088019001203fc03b80650182003c00a84b90062000c06c8045003a001404b84e1031613ac02880a30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2380983 : (runProg 6 (evenMask 217) (s2380983,get4 s2380983 0) p2380983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h44 h58 h60 h64 h80 h90 h100 h106 h120 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2380983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,Z4091,Z922,Z922⟩,Z1598,Z2646⟩,⟨⟨Z287,Z3784,Z287,Z287⟩,Z1103,(R u101 Z1898 101),Z2832⟩,⟨⟨Z499,Z3936,Z499,Z499⟩,(R u57 Z1242 57),(R Z2220 u108 108),(R u57 Z3110 57)⟩,⟨⟨(R Z702 u80 80),Z4010,(R Z702 u80 80),(R Z702 u80 80)⟩,Z1500,Z2430,Z3319⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨Z967,Z4122,Z967,Z967⟩,Z1639,(R u100 Z2689 100)⟩,⟨⟨(R u71 Z330 71),Z3833,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),(R u101 Z1936 101),(R Z2884 u64 64)⟩,⟨⟨Z546,Z3954,Z546,Z546⟩,Z1341,(R u101 Z2304 101),Z3158⟩,⟨⟨(R u71 Z749 71),(R Z4029 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1516,(R (R Z2483 u80 80) u108 108),Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1016,(R Z4143 u120 120),Z1016,Z1016⟩,Z1729,Z2748⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,(R u71 Z1174 71),Z2011,(R u121 Z2934 121)⟩,⟨⟨Z609,Z3974,Z609,Z609⟩,Z1391,Z2343,Z3207⟩,⟨⟨(R u1 Z821 1),Z4048,(R u1 Z821 1),(R u1 Z821 1)⟩,(R Z1547 u90 90),Z2541,Z3443⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3746,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1058,(R Z4164 u120 120),Z1058,Z1058⟩,(R u100 Z1856 100),Z2796⟩,⟨⟨Z446,Z3910,Z446,Z446⟩,Z1200,(R Z2112 u106 106),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z656,Z3992,Z656,Z656⟩,Z1470,(R Z2377 u106 106),Z3258⟩,⟨⟨Z878,Z4069,Z878,Z878⟩,Z1574,Z2594,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z4095 u120 120),Z940,Z940⟩,Z1603,Z2651⟩,⟨⟨(R Z295 u69 69),Z3810,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1108,Z1905,Z2850⟩,⟨⟨Z514,Z3941,Z514,Z514⟩,(R u121 Z1274 121),(R u44 Z2227 44),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z710 7),Z4015,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1504,(R u44 Z2436 44),Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z4129,Z971,Z971⟩,(R Z1655 u80 80),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z339 7),Z3854,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1143 7),(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨⟨(R u44 Z564 44),Z3959,(R u44 Z564 44),(R u44 Z564 44)⟩,(R Z1362 u28 28),(R u101 Z2313 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z764,Z4034,Z764,Z764⟩,Z1520,(R (R Z2487 u80 80) u108 108),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1020,Z4148,Z1020,Z1020⟩,(R u100 Z1751 100),Z2764⟩,⟨⟨(R u65 Z415 65),Z3895,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1183,(R u100 Z2048 100),(R u121 Z2938 121)⟩,⟨⟨Z628,Z3979,Z628,Z628⟩,Z1426,Z2348,Z3211⟩,⟨⟨(R u65 Z845 65),Z4055,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1554,(R Z2563 u58 58),Z3449⟩⟩,⟨⟨⟨Z181,Z3756,Z181,Z181⟩,(R Z1070 u69 69),(R (R u100 Z1868 100) u108 108),(R Z2800 u120 120)⟩,⟨⟨Z454,(R Z3921 u106 106),Z454,Z454⟩,Z1209,(R u44 Z2130 44),(R u57 Z3012 57)⟩,⟨⟨Z674,Z3997,Z674,Z674⟩,Z1478,Z2382,Z3262⟩,⟨⟨Z882,Z4073,Z882,Z882⟩,Z1583,Z2615,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,(R Z4114 u106 106),Z948,Z948⟩,Z1614,(R u60 Z2658 60)⟩,⟨⟨(R u7 Z305 7),Z3823,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1121,(R u37 Z1912 37),(R Z2857 u120 120)⟩,⟨⟨Z523,Z3945,Z523,Z523⟩,(R u121 Z1280 121),(R u60 (R u44 Z2239 44) 60),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z720 7),(R Z4019 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1508,(R u44 Z2448 44),Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z996 u28 28),(R Z4134 u106 106),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 (R u1 Z1666 1) 37),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z343 7),Z3873,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1149 7),(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z586,Z3963,Z586,Z586⟩,(R Z1366 u28 28),(R u101 Z2322 101),Z3186⟩,⟨⟨Z774,Z4039,Z774,Z774⟩,Z1530,(R u57 Z2499 57),Z3397⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z4153,Z1032,Z1032⟩,(R u100 Z1799 100),Z2769⟩,⟨⟨(R u65 Z424 65),Z3900,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1189,(R Z2061 u120 120),(R u121 Z2942 121)⟩,⟨⟨Z635,Z3983,Z635,Z635⟩,(R (R Z1444 u90 90) u124 124),Z2358,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z854 65),Z4059,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1559,Z2578,Z3456⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3763,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1080,(R u37 Z1876 37),(R Z2805 u120 120)⟩,⟨⟨Z460,Z3925,Z460,Z460⟩,Z1220,(R u44 Z2174 44),(R u121 Z3037 121)⟩,⟨⟨Z685,Z4001,Z685,Z685⟩,Z1489,Z2409,Z3300⟩,⟨⟨Z897,Z4078,Z897,Z897⟩,Z1588,Z2626,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z4118,Z958,Z958⟩,(R (R Z1631 u28 28) u64 64),(R Z2670 u36 36)⟩,⟨⟨(R u71 Z320 71),Z3828,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1126,(R u101 Z1932 101),Z2872⟩,⟨⟨Z535,Z3950,Z535,Z535⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2285 37),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z742 71),(R (R Z4025 u90 90) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1512,Z2464,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R Z4139 u106 106),Z1001,Z1001⟩,(R u101 (R u65 Z1698 65) 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z366 71),Z3877,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),(R u101 (R u71 Z1988 71) 101),(R u121 Z2930 121)⟩,⟨⟨(R Z596 u108 108),Z3970,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1384,Z2335,Z3203⟩,⟨⟨Z783,Z4043,Z783,Z783⟩,Z1540,(R u121 Z2523 121),Z3425⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z1050,(R Z4158 u120 120),Z1050,Z1050⟩,(R u100 Z1848 100),Z2777⟩,⟨⟨(R u65 Z431 65),Z3905,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1196,Z2086,(R u121 Z2977 121)⟩,⟨⟨(R Z647 u69 69),Z3988,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1461,Z2370,Z3246⟩,⟨⟨Z869,Z4064,Z869,Z869⟩,Z1564,Z2590,Z3488⟩⟩,⟨⟨⟨Z267,Z3776,Z267,Z267⟩,Z1097,(R u101 Z1890 101),Z2815⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3929,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R Z1232 u120 120),Z2214,(R u121 Z3041 121)⟩,⟨⟨Z698,Z4006,Z698,Z698⟩,Z1496,Z2415,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z909,(R Z4086 u106 106),Z909,Z909⟩,Z1592,Z2642,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z4092,Z926,Z926⟩,Z1600,Z2647⟩,⟨⟨Z290,Z3789,Z290,Z290⟩,Z1104,(R u101 Z1899 101),Z2843⟩,⟨⟨Z503,Z3938,Z503,Z503⟩,(R u57 Z1244 57),(R Z2221 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z703,Z4011,Z703,Z703⟩,Z1501,Z2432,Z3320⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z968,Z4123,Z968,Z968⟩,Z1641,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3835,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),(R u101 Z1937 101),(R Z2885 u64 64)⟩,⟨⟨(R u44 Z550 44),Z3955,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1355,(R u101 Z2307 101),Z3166⟩,⟨⟨(R u71 Z751 71),(R (R Z4030 u90 90) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1517,(R (R Z2484 u80 80) u108 108),Z3375⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,Z4145,Z1017,Z1017⟩,Z1732,Z2753⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1175 71),Z2025,(R u121 Z2935 121)⟩,⟨⟨(R Z620 u5 5),Z3975,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1392,Z2345,Z3208⟩,⟨⟨(R u1 Z823 1),Z4049,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1549 u90 90),Z2542,Z3445⟩⟩,⟨⟨⟨Z178,Z3753,Z178,Z178⟩,⟨Z1060,Z4167,Z1060,Z1060⟩,(R (R u100 Z1865 100) u108 108),Z2797⟩,⟨⟨Z450,Z3914,Z450,Z450⟩,Z1201,(R u44 Z2118 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z661,Z3993,Z661,Z661⟩,Z1472,(R Z2378 u106 106),Z3259⟩,⟨⟨Z879,(R Z4070 u106 106),Z879,Z879⟩,Z1580,Z2595,Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3568,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z944,(R Z4096 u120 120),Z944,Z944⟩,Z1604,(R u60 Z2652 60)⟩,⟨⟨(R Z296 u69 69),Z3811,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1112,(R u37 Z1907 37),(R Z2853 u120 120)⟩,⟨⟨Z515,(R Z3942 u90 90),Z515,Z515⟩,(R u121 Z1276 121),(R u60 (R u44 Z2229 44) 60),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z713 7),Z4016,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1505,Z2439,Z3325⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,Z4131,Z977,Z977⟩,(R Z1656 u80 80),(R u37 Z2708 37)⟩,⟨⟨(R u7 Z340 7),Z3861,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1145 7),(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨Z574,Z3960,Z574,Z574⟩,(R Z1363 u28 28),(R u101 Z2316 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z768,Z4035,Z768,Z768⟩,Z1525,Z2488,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1021,(R Z4149 u120 120),Z1021,Z1021⟩,(R u100 Z1754 100),Z2766⟩,⟨⟨(R u65 Z418 65),Z3896,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1184,(R u100 Z2050 100),(R u121 Z2939 121)⟩,⟨⟨Z629,Z3980,Z629,Z629⟩,Z1428,Z2349,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z847 65),(R Z4056 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1556,(R Z2565 u58 58),Z3452⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3757,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1072 u69 69),(R (R u100 Z1869 100) u108 108),(R Z2801 u120 120)⟩,⟨⟨Z456,(R Z3922 u106 106),Z456,Z456⟩,Z1210,(R u44 Z2132 44),(R u57 Z3014 57)⟩,⟨⟨Z678,Z3998,Z678,Z678⟩,Z1479,Z2385,Z3263⟩,⟨⟨Z887,Z4074,Z887,Z887⟩,Z1584,Z2616,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,(R Z4115 u106 106),Z950,Z950⟩,(R Z1627 u28 28),Z2660⟩,⟨⟨(R u7 Z306 7),Z3824,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1123,(R u37 Z1913 37),Z2860⟩,⟨⟨Z525,Z3946,Z525,Z525⟩,(R Z1282 u90 90),(R u60 (R u44 Z2242 44) 60),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z722 7),(R Z4021 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1509,(R u44 Z2453 44),Z3331⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,(R Z4135 u106 106),Z998,Z998⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2720 37)⟩,⟨⟨(R u7 Z344 7),Z3874,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1161 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R Z593 u80 80),Z3964,(R Z593 u80 80),(R Z593 u80 80)⟩,Z1372,Z2325,Z3192⟩,⟨⟨Z775,Z4040,Z775,Z775⟩,Z1534,Z2511,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3699,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u5 5),(R Z4154 u120 120),(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z1817,Z2771⟩,⟨⟨(R u65 Z427 65),Z3901,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1191,Z2064,(R u121 Z2943 121)⟩,⟨⟨Z637,Z3984,Z637,Z637⟩,(R (R Z1446 u90 90) u124 124),Z2359,(R Z3236 u64 64)⟩,⟨⟨Z859,Z4060,Z859,Z859⟩,Z1560,Z2580,Z3469⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3773,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1088,(R u37 Z1885 37),Z2806⟩,⟨⟨Z462,Z3926,Z462,Z462⟩,Z1222,(R u44 Z2177 44),(R u121 Z3038 121)⟩,⟨⟨Z687,Z4002,Z687,Z687⟩,Z1490,Z2411,Z3306⟩,⟨⟨Z902,Z4082,Z902,Z902⟩,Z1589,Z2627,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z4119,Z961,Z961⟩,(R (R Z1632 u28 28) u64 64),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z321 71),Z3829,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1127,(R u101 Z1933 101),(R Z2880 u64 64)⟩,⟨⟨Z538,(R Z3951 u106 106),Z538,Z538⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z745 71),(R Z4026 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1513,Z2469,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,Z4140,Z1002,Z1002⟩,(R u101 (R u65 Z1703 65) 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z367 71),Z3878,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z2931 121)⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z3971 u106 106),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,Z1388,Z2339,Z3204⟩,⟨⟨Z811,Z4044,Z811,Z811⟩,Z1541,(R u121 Z2525 121),Z3427⟩⟩,⟨⟨⟨Z152,Z3713,Z152,Z152⟩,⟨Z1051,Z4160,Z1051,Z1051⟩,(R u100 Z1850 100),Z2784⟩,⟨⟨Z436,Z3906,Z436,Z436⟩,Z1197,(R u121 Z2102 121),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩,⟨⟨(R Z650 u69 69),Z3989,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1467,Z2371,Z3247⟩,⟨⟨Z873,Z4065,Z873,Z873⟩,Z1566,Z2591,Z3489⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3778,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1098,(R u101 Z1891 101),Z2817⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3930,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R Z1233 u120 120),(R Z2217 u108 108),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R Z699 u80 80),Z4007,(R Z699 u80 80),(R Z699 u80 80)⟩,Z1497,Z2418,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z911 u90 90),Z4087,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1594,Z2643,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,Z4093,Z932,Z932⟩,Z1601,Z2648⟩,⟨⟨Z291,Z3793,Z291,Z291⟩,Z1105,(R u101 Z1901 101),Z2845⟩,⟨⟨Z509,Z3939,Z509,Z509⟩,(R u57 Z1245 57),Z2222,(R u57 Z3112 57)⟩,⟨⟨(R Z704 u80 80),Z4012,(R Z704 u80 80),(R Z704 u80 80)⟩,Z1502,Z2434,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R Z4124 u120 120),Z969,Z969⟩,Z1650,Z2700⟩,⟨⟨Z334,Z3837,Z334,Z334⟩,(R u7 Z1139 7),(R u101 Z1938 101),(R u57 Z2919 57)⟩,⟨⟨(R u44 Z553 44),(R Z3956 u120 120),(R u44 Z553 44),(R u44 Z553 44)⟩,Z1358,(R u101 Z2310 101),Z3167⟩,⟨⟨(R Z754 u80 80),(R Z4032 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,Z1518,(R Z2485 u80 80),Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,Z4146,Z1018,Z1018⟩,(R Z1736 u36 36),Z2755⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1177,(R Z2032 u36 36),(R u121 Z2936 121)⟩,⟨⟨(R Z621 u5 5),(R Z3976 u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1393,Z2346,Z3209⟩,⟨⟨(R u65 Z840 65),Z4050,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1551 u90 90),Z2553,Z3446⟩⟩,⟨⟨⟨Z179,Z3754,Z179,Z179⟩,Z1064,(R (R u100 Z1866 100) u108 108),Z2798⟩,⟨⟨Z452,Z3918,Z452,Z452⟩,Z1202,(R u44 Z2121 44),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z662,Z3994,Z662,Z662⟩,Z1474,(R Z2380 u106 106),Z3260⟩,⟨⟨Z880,Z4071,Z880,Z880⟩,Z1581,Z2598,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z945,Z4100,Z945,Z945⟩,Z1605,Z2654⟩,⟨⟨(R Z298 u69 69),Z3816,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1115,(R u37 Z1910 37),(R Z2855 u120 120)⟩,⟨⟨Z520,Z3943,Z520,Z520⟩,(R u121 Z1277 121),(R u60 (R u44 Z2233 44) 60),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z714 7),(R Z4017 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1506,(R u44 Z2440 44),Z3326⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z992 u28 28),(R Z4132 u106 106),(R Z992 u28 28),(R Z992 u28 28)⟩,(R Z1657 u80 80),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z341 7),Z3866,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1146 7),Z1957,(R u57 Z2924 57)⟩,⟨⟨Z575,Z3961,Z575,Z575⟩,(R Z1364 u28 28),(R u101 Z2317 101),(R Z3183 u58 58)⟩,⟨⟨Z770,Z4036,Z770,Z770⟩,Z1528,(R u57 Z2490 57),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,Z4151,Z1022,Z1022⟩,(R Z1763 u106 106),Z2767⟩,⟨⟨(R u65 Z421 65),Z3898,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1186,Z2052,(R u121 Z2940 121)⟩,⟨⟨Z631,(R Z3981 u90 90),Z631,Z631⟩,Z1437,Z2350,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z849 65),Z4057,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1557,(R Z2566 u58 58),Z3454⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3759,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1075 u69 69),(R (R u100 Z1870 100) u108 108),(R Z2802 u120 120)⟩,⟨⟨Z457,Z3923,Z457,Z457⟩,Z1213,(R Z2142 u58 58),(R u57 Z3015 57)⟩,⟨⟨Z683,(R Z3999 u90 90),Z683,Z683⟩,Z1485,Z2392,Z3293⟩,⟨⟨Z891,(R Z4075 u120 120),Z891,Z891⟩,Z1585,Z2618,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z4116,Z952,Z952⟩,(R (R Z1628 u28 28) u64 64),(R u60 Z2662 60)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3826,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1124,(R u37 Z1914 37),Z2865⟩,⟨⟨Z526,Z3947,Z526,Z526⟩,(R Z1309 u28 28),Z2276,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z723 7),(R Z4023 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1510,(R Z2459 u64 64),Z3333⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R (R Z4136 u106 106) u120 120),Z999,Z999⟩,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101)⟩,⟨⟨Z360,Z3875,Z360,Z360⟩,(R u71 Z1163 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z3965,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,Z1375,Z2329,Z3193⟩,⟨⟨Z778,(R Z4041 u106 106),Z778,Z778⟩,Z1535,(R u121 Z2516 121),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u5 5),Z4156,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u100 Z1845 100),Z2773⟩,⟨⟨(R u65 Z428 65),Z3902,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1193,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z644,Z3985,Z644,Z644⟩,Z1447,Z2365,Z3244⟩,⟨⟨Z864,(R Z4061 u120 120),Z864,Z864⟩,Z1562,Z2588,Z3471⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3774,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1089,(R u37 (R Z1888 u5 5) 37),Z2808⟩,⟨⟨Z467,Z3927,Z467,Z467⟩,Z1225,Z2207,(R u121 Z3039 121)⟩,⟨⟨Z688,Z4003,Z688,Z688⟩,Z1494,Z2412,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z903,Z4084,Z903,Z903⟩,Z1590,Z2639,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z4120,Z964,Z964⟩,Z1634,Z2677⟩,⟨⟨(R u71 Z327 71),Z3830,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1128,(R u101 Z1934 101),(R Z2881 u64 64)⟩,⟨⟨Z540,Z3952,Z540,Z540⟩,(R Z1313 u58 58),(R u37 Z2294 37),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z746 71),(R Z4027 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1514,Z2475,Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,Z4141,Z1004,Z1004⟩,(R u101 (R u65 Z1704 65) 101),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z370 71),Z3879,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1171 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z2932 121)⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z3972,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,Z1389,Z2341,Z3205⟩,⟨⟨(R u1 Z814 1),Z4045,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1542,(R u121 Z2529 121),Z3428⟩⟩,⟨⟨⟨Z153,Z3739,Z153,Z153⟩,⟨Z1054,Z4161,Z1054,Z1054⟩,(R u100 Z1851 100),Z2786⟩,⟨⟨Z440,Z3908,Z440,Z440⟩,Z1198,(R u121 Z2106 121),Z2999⟩,⟨⟨(R Z651 u69 69),(R Z3990 u106 106),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1468,Z2375,Z3253⟩,⟨⟨Z875,Z4066,Z875,Z875⟩,Z1568,Z2592,Z3500⟩⟩,⟨⟨⟨Z284,Z3780,Z284,Z284⟩,Z1100,(R u101 Z1892 101),Z2824⟩,⟨⟨Z493,(R Z3931 u120 120),Z493,Z493⟩,Z1235,(R Z2218 u108 108),Z3105⟩,⟨⟨(R Z700 u80 80),(R Z4008 u106 106),(R Z700 u80 80),(R Z700 u80 80)⟩,Z1498,Z2420,Z3317⟩,⟨⟨Z917,Z4088,Z917,Z917⟩,Z1595,Z2644,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,Z4094,Z938,Z938⟩,Z1602,(R u60 Z2649 60)⟩,⟨⟨Z293,Z3795,Z293,Z293⟩,Z1107,(R u101 (R Z1904 u69 69) 101),Z2847⟩,⟨⟨Z512,Z3940,Z512,Z512⟩,(R u57 Z1248 57),(R u60 (R u44 Z2226 44) 60),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z707 7),(R Z4013 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1503,Z2435,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,(R Z4125 u120 120),Z970,Z970⟩,(R Z1653 u80 80),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z336 7),Z3841,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1141 7),(R u101 Z1939 101),(R u57 Z2920 57)⟩,⟨⟨(R u44 Z559 44),Z3958,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1361,(R u101 Z2311 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z761,(R Z4033 u90 90),Z761,Z761⟩,Z1519,(R (R Z2486 u80 80) u108 108),Z3384⟩⟩,⟨⟨⟨Z87,Z3670,Z87,Z87⟩,⟨Z1019,Z4147,Z1019,Z1019⟩,(R u100 Z1750 100),Z2762⟩,⟨⟨(R u1 Z398 1),Z3886,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,(R Z2033 u36 36),(R u121 Z2937 121)⟩,⟨⟨(R Z625 u5 5),Z3978,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1425,Z2347,Z3210⟩,⟨⟨(R u65 Z843 65),Z4052,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1553,Z2560,Z3447⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3755,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1067,(R u100 Z1867 100),Z2799⟩,⟨⟨Z453,Z3920,Z453,Z453⟩,Z1205,Z2126,(R u57 Z3010 57)⟩,⟨⟨Z673,(R Z3995 u120 120),Z673,Z673⟩,Z1475,(R Z2381 u106 106),Z3261⟩,⟨⟨Z881,Z4072,Z881,Z881⟩,Z1582,Z2601,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z947,Z4102,Z947,Z947⟩,Z1606,(R u60 Z2656 60)⟩,⟨⟨(R u7 Z304 7),Z3821,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1118,(R u37 Z1911 37),(R Z2856 u120 120)⟩,⟨⟨Z522,Z3944,Z522,Z522⟩,(R u121 Z1279 121),(R u60 (R u44 Z2235 44) 60),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z716 7),(R Z4018 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1507,(R u44 Z2442 44),Z3327⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z994 u28 28),(R Z4133 u106 106),(R Z994 u28 28),(R Z994 u28 28)⟩,(R Z1658 u80 80),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z342 7),Z3868,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1148 7),Z1958,(R u57 Z2925 57)⟩,⟨⟨Z580,(R Z3962 u90 90),Z580,Z580⟩,(R Z1365 u28 28),(R u101 Z2320 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z772,Z4037,Z772,Z772⟩,Z1529,(R u57 Z2493 57),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z4152,Z1023,Z1023⟩,(R Z1787 u36 36),Z2768⟩,⟨⟨(R u65 Z422 65),Z3899,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1187,(R u100 Z2055 100),(R u121 Z2941 121)⟩,⟨⟨Z632,Z3982,Z632,Z632⟩,(R (R Z1442 u90 90) u124 124),Z2351,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z851 65),Z4058,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1558,(R Z2567 u58 58),Z3455⟩⟩,⟨⟨⟨Z184,Z3762,Z184,Z184⟩,Z1076,(R u37 Z1875 37),(R Z2803 u120 120)⟩,⟨⟨Z459,Z3924,Z459,Z459⟩,Z1219,Z2170,(R u121 Z3036 121)⟩,⟨⟨Z684,Z4000,Z684,Z684⟩,Z1487,Z2404,Z3294⟩,⟨⟨Z894,Z4077,Z894,Z894⟩,Z1586,Z2619,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z4117,Z956,Z956⟩,(R (R Z1629 u28 28) u64 64),(R u60 Z2665 60)⟩,⟨⟨(R u71 Z319 71),Z3827,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1125,Z1931,Z2866⟩,⟨⟨Z529,Z3949,Z529,Z529⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z725 7),(R Z4024 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1511,Z2463,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1000,(R Z4138 u106 106),Z1000,Z1000⟩,(R u101 (R u65 Z1692 65) 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z363 71),Z3876,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1165 71),(R u37 (R u7 Z1974 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z3967,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,Z1381,Z2332,Z3198⟩,⟨⟨Z780,Z4042,Z780,Z780⟩,Z1536,(R u121 Z2519 121),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u5 5),Z4157,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u100 Z1847 100),Z2776⟩,⟨⟨(R u65 Z430 65),(R Z3904 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1195,(R u57 Z2070 57),(R u121 Z2945 121)⟩,⟨⟨(R Z646 u69 69),Z3986,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1455,Z2369,Z3245⟩,⟨⟨Z866,Z4063,Z866,Z866⟩,Z1563,Z2589,Z3472⟩⟩,⟨⟨⟨Z247,Z3775,Z247,Z247⟩,Z1091,(R u101 Z1889 101),Z2811⟩,⟨⟨Z477,Z3928,Z477,Z477⟩,(R Z1231 u120 120),Z2209,(R u121 Z3040 121)⟩,⟨⟨Z697,Z4004,Z697,Z697⟩,Z1495,Z2414,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z906,(R Z4085 u106 106),Z906,Z906⟩,Z1591,Z2641,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3593,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z966,Z4121,Z966,Z966⟩,Z1637,(R u100 Z2683 100)⟩,⟨⟨(R u71 Z328 71),Z3832,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1132 7),(R u101 Z1935 101),(R Z2883 u64 64)⟩,⟨⟨Z545,Z3953,Z545,Z545⟩,(R (R Z1314 u28 28) u58 58),Z2299,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z748 71),(R Z4028 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1515,(R Z2482 u108 108),Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1007,Z4142,Z1007,Z1007⟩,Z1712,(R u101 Z2742 101)⟩,⟨⟨(R Z386 u80 80),Z3880,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u71 Z1172 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z2933 121)⟩,⟨⟨Z599,Z3973,Z599,Z599⟩,Z1390,Z2342,Z3206⟩,⟨⟨(R u1 Z817 1),(R Z4046 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1546,(R u121 Z2532 121),Z3430⟩⟩,⟨⟨⟨Z158,Z3742,Z158,Z158⟩,⟨Z1056,(R Z4163 u120 120),Z1056,Z1056⟩,(R u100 Z1854 100),Z2788⟩,⟨⟨Z443,Z3909,Z443,Z443⟩,Z1199,(R u121 Z2109 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z652,Z3991,Z652,Z652⟩,Z1469,(R Z2376 u106 106),Z3257⟩,⟨⟨Z877,Z4068,Z877,Z877⟩,Z1569,Z2593,Z3501⟩⟩,⟨⟨⟨Z285,Z3783,Z285,Z285⟩,Z1102,(R u101 Z1895 101),Z2830⟩,⟨⟨Z496,(R Z3932 u120 120),Z496,Z496⟩,(R u57 Z1239 57),(R Z2219 u108 108),(R u57 Z3106 57)⟩,⟨⟨(R Z701 u80 80),Z4009,(R Z701 u80 80),(R Z701 u80 80)⟩,Z1499,Z2427,Z3318⟩,⟨⟨Z919,Z4090,Z919,Z919⟩,Z1597,Z2645,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2380983 ok2380983)
