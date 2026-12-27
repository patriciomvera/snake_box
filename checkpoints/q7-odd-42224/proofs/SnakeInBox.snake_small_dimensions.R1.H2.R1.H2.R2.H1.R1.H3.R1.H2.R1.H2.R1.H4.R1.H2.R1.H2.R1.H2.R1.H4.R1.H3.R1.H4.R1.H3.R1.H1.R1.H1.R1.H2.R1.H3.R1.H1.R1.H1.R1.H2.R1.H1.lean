import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2271586 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565330604086) (lf 155653) (lf 155653)) (lf 11208532131) (lf 3837283095438648967176) (lf 69826572574823)) (node (node (lf 112711552966797) (lf 15435874383) (lf 112711552966797) (lf 112711552966797)) (lf 1342104577880973346) (lf 62128917192721) (lf 8523833435)) (node (lf 118207768879251) (lf 132504104607913) (lf 15101305051) (lf 3178801)) (node (lf 990878240020267148) (lf 69823350956091) (lf 4353900032388126785574) (lf 17046757502))) (node (node (node (lf 4630585349) (lf 12482895930) (lf 4630585349) (lf 4630585349)) (lf 94569275629700) (lf 8560262142083443769480) (lf 140203773452463)) (node (node (lf 927837191354318982) (lf 139653010145376) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125901) (lf 712787) (lf 17114710238)) (node (lf 84122774184073) (lf 409636) (lf 105784551419033653416149022) (lf 3293511)) (node (lf 10671579287) (lf 35738356260913) (lf 62129454243913) (lf 10201530392))) (node (node (node (lf 1122313) (lf 131954281152576) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 1679437) (lf 132507192107217)) (node (lf 11879587985) (lf 7449468967) (lf 531476438915268630) (lf 3211529)) (node (lf 7969822190145161560200) (lf 12282282134) (lf 53332689952801) (lf 3244383)) (node (lf 35736342700049) (lf 581699) (lf 128108608430249) (lf 10469965852))) (node (node (node (lf 110511187370117) (lf 983107) (lf 110511187370117) (lf 110511187370117)) (lf 468400752277356552) (lf 8707854109071898083468) (lf 1007667)) (node (lf 85771907383428) (lf 11215908654132681310224) (lf 8255152219) (lf 3244315)) (node (lf 51129505521691) (lf 4501275802401721630746) (lf 843875) (lf 10470088732)) (node (lf 106113677893777) (lf 56630687899719) (lf 1941613) (lf 139649252048936)))) (node (node (node (node (lf 1106053) (lf 12214460470) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 128106595147973) (lf 69826438291503)) (node (node (lf 385041) (lf 983119) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 132505178579145) (lf 1941725)) (node (lf 100615985488019) (lf 450611) (lf 123709890863261) (lf 3178813)) (node (lf 2214846487) (lf 69823350956079) (lf 130857454854342) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 126456320278586) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 876635) (lf 1974385)) (node (node (lf 3288473613) (lf 16107110512) (lf 3288473613) (lf 3288473613)) (lf 1062946280693907596) (lf 5839151123) (lf 17114710238)) (node (lf 119307817394327) (lf 34638307680279) (lf 140202833862875) (lf 3244363)) (node (lf 18144022470681) (lf 35738289143856) (lf 8121098345) (lf 100066027552796))) (node (node (node (lf 22541666230281) (lf 13423370312) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298467) (lf 6241755205) (lf 1085498367919587536)) (node (lf 1204243) (lf 16040468655) (lf 118761685827734) (lf 3162383)) (node (lf 10404369013426501148690) (lf 106115288604825) (lf 53332622835744) (lf 3178861)) (node (lf 87045020344130017658339344) (lf 1630403) (lf 128108541313192) (lf 102265856147496))) (node (node (node (lf 110512261177481) (lf 13422420040) (lf 110512261177481) (lf 110512261177481)) (lf 101716168335497) (lf 778319) (lf 549504032302579762)) (node (lf 30238247673875) (lf 106114751783085) (lf 14832853147) (lf 3211553)) (node (lf 414348759850500108) (lf 1532058) (lf 6644342821) (lf 12483354682)) (node (lf 123705863905425) (lf 127008023060679) (lf 16175177963) (lf 1409091)))) (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 2751766533) (lf 128107668906181) (lf 132507192090855)) (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 132505178579089) (lf 69827243663423)) (node (lf 7895918115861830975622) (lf 3959873587) (lf 1826911) (lf 3326269)) (node (lf 6375596059) (lf 69823216705591) (lf 1071984270166769830) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 12885450816) (lf 11074183301) (lf 11074183301)) (lf 30239724199971) (lf 1794253) (lf 62129856716849)) (node (lf 5435957257) (lf 3288719403) (lf 671812) (lf 3227907)) (node (lf 119309428007061) (lf 531458844581576726) (lf 140202699612375) (lf 3211601)) (node (lf 53328528793625) (lf 106115221553312) (lf 8121032745) (lf 13087506460))) (node (node (node (lf 9740061028098951421956) (lf 14362001475) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 8486322024707295297670) (lf 14832771277) (lf 1085498367650955440)) (node (lf 10134659219) (lf 1450033) (lf 119311441666201) (lf 3293455)) (node (lf 102814874558611) (lf 105565532782744) (lf 123710025212065) (lf 3244399)) (node (lf 106113677910173) (lf 4899512325) (lf 7449960547) (lf 109962437656616))) (node (node (node (lf 1207006483456303108) (lf 126457259802696) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 128105521160329) (lf 1827023) (lf 8121147447)) (node (lf 47832447000599) (lf 132504104607919) (lf 6510321755) (lf 3211559)) (node (lf 88521223397517) (lf 4362575931) (lf 59380608024612) (lf 13422878792)) (node (lf 8265006124671624773776) (lf 1646665) (lf 16175177901) (lf 1695916)))) (node (node (node (node (lf 1597603) (lf 105565599039546) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 8560262142083443769540) (lf 132507192058031)) (node (node (lf 1433735) (lf 139652339056726) (lf 1433735) (lf 1433735)) (lf 97318390292621) (lf 132506252353681) (lf 572024230805094462)) (node (lf 2147688470) (lf 3959840787) (lf 53332690001951) (lf 3350935)) (node (lf 3468267126628559306774) (lf 69823216672799) (lf 8121032807) (lf 117657945423896))) (node (node (node (lf 1122439) (lf 13893107776) (lf 1122439) (lf 1122439)) (lf 10847144907794660253730) (lf 1794243) (lf 508967238280806448)) (node (lf 2951695242168969035784) (lf 3154468903) (lf 52232641372183) (lf 3293443)) (node (lf 7969714099905612644488) (lf 12349530278) (lf 9371954918371161129118) (lf 3195229)) (node (lf 53328528777241) (lf 106115221553312) (lf 62129453998121) (lf 117658213859356))) (node (node (node (lf 84122371432581) (lf 15435874371) (lf 84122371432581) (lf 84122371432581)) (lf 26940786647049) (lf 13758931085) (lf 974931)) (node (lf 86321931657363) (lf 35737416572945) (lf 119311374549144) (lf 3277079)) (node (lf 120409073868947) (lf 67624059232299) (lf 1013431976714764448) (lf 3252619)) (node (lf 123708011454623) (lf 112713432342661) (lf 16040960235) (lf 123156577386536))) (node (node (node (lf 112710479126669) (lf 14362001487) (lf 112710479126669) (lf 112710479126669)) (lf 8560118005452542083208) (lf 53331750395921) (lf 7986798679)) (node (lf 10256632915856673923090) (lf 106114751766673) (lf 6510321693) (lf 3326247)) (node (lf 121506572181645) (lf 1423172670715281436) (lf 61029808365639) (lf 15033491552)) (node (lf 6644080675) (lf 57729259986953) (lf 1957999) (lf 16107536496))))) (node (node (node (node (node (lf 286725) (lf 12214362166) (lf 286725) (lf 286725)) (lf 11476967587) (lf 468414498119122952) (lf 62129856897071)) (node (node (lf 918820095555379332) (lf 15436734566) (lf 918820095555379332) (lf 918820095555379332)) (lf 1342130966160039970) (lf 101553310987325458780586000) (lf 8523833403)) (node (lf 100615985504407) (lf 132503030800529) (lf 123709890977949) (lf 3244337)) (node (lf 990879889489035404) (lf 35738356211759) (lf 4353927054535982366758) (lf 85772107743256))) (node (node (node (lf 4630814725) (lf 13893058618) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 8560262142083443753096) (lf 8855513644349823500462)) (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 130304007577741) (lf 745555) (lf 2089198)) (node (lf 101715094462613) (lf 4026941476) (lf 105785658228184424664121374) (lf 3342663)) (node (lf 14966579355) (lf 35738356260897) (lf 66527500755017) (lf 139648178307096))) (node (node (node (lf 13745036271621) (lf 12885884992) (lf 13745036271621) (lf 13745036271621)) (lf 127005338443943) (lf 5436448837) (lf 132507192107185)) (node (lf 14027071633) (lf 7449600047) (lf 122060287959238) (lf 3227913)) (node (lf 1269787) (lf 106115288719529) (lf 53332555735073) (lf 3277151)) (node (lf 53328528744465) (lf 680003) (lf 132506789159081) (lf 139648446742556))) (node (node (node (lf 110512261111941) (lf 1597560) (lf 110512261111941) (lf 110512261111941)) (lf 101716168335525) (lf 1695823) (lf 811091)) (node (lf 85772108734596) (lf 11216124826914795094032) (lf 6376087579) (lf 3277083)) (node (lf 51131384569883) (lf 4501284809600976371738) (lf 876643) (lf 11275395112)) (node (lf 123705863938193) (lf 12027664488512367419458) (lf 7584194667) (lf 12215222326)))) (node (node (node (node (lf 1204357) (lf 13893025846) (lf 1204357) (lf 1204357)) (lf 2751766563) (lf 119311039013063) (lf 110620845065368920025317422)) (node (node (lf 385055) (lf 1695864) (lf 385055) (lf 385055)) (lf 129204227498147) (lf 114912724066449) (lf 1933532)) (node (lf 118208171532435) (lf 483379) (lf 15101304989) (lf 3244349)) (node (lf 4228128799) (lf 69823350956063) (lf 130857454854310) (lf 102264782405656))) (node (node (node (lf 10000375941) (lf 131953878499386) (lf 10000375941) (lf 10000375941)) (lf 30239724216359) (lf 12175328519692063703106) (lf 62129856946257)) (node (node (lf 5435957261) (lf 139654083887216) (lf 5435957261) (lf 5435957261)) (lf 1062944631225090188) (lf 6241804357) (lf 3162371)) (node (lf 101715094462601) (lf 34638307581975) (lf 140202833862871) (lf 3260747)) (node (lf 35736342749213) (lf 35738289143840) (lf 7584161865) (lf 102265050841116))) (node (node (node (lf 40133852274697) (lf 1695811) (lf 40133852274697) (lf 40133852274697)) (lf 127005875364007) (lf 7315497029) (lf 1085498367919587504)) (node (lf 1812127763) (lf 11745452199) (lf 122060220711062) (lf 3211535)) (node (lf 87421711769747) (lf 105565532897448) (lf 53332488618016) (lf 3244397)) (node (lf 87046200935750735069642768) (lf 1613893) (lf 131957033337000) (lf 105564391079976))) (node (node (node (lf 110512261243017) (lf 13893173320) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160359) (lf 909391) (lf 8523817079)) (node (lf 47830433718291) (lf 132503030849709) (lf 14967070875) (lf 3244321)) (node (lf 414364153214640154) (lf 12550750362) (lf 7046996005) (lf 12886007872)) (node (lf 123708011454617) (lf 7896134315035445444742) (lf 132507057873069) (lf 1597612)))) (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 335909) (lf 128107668971721) (lf 140203907735787)) (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 132506252353737) (lf 69827243532351)) (node (lf 7896026205551422750854) (lf 3691405347) (lf 53332690034775) (lf 3244351)) (node (lf 4228112407) (lf 69823216705583) (lf 130857387475110) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 13221666949) (lf 13221666949)) (lf 56628540137507) (lf 1925325) (lf 62129722499121)) (node (lf 3288604689) (lf 3288719399) (lf 6174687300) (lf 3252619)) (node (lf 119309428072601) (lf 531454995955236886) (lf 140202699612319) (lf 3244369)) (node (lf 53330676293663) (lf 12953518256) (lf 7047028777) (lf 109961632350236))) (node (node (node (lf 9740205143287027277828) (lf 14362894422) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1384489) (lf 15906513101) (lf 1085497268139327664)) (node (lf 10403094675) (lf 35737416622121) (lf 123709622395033) (lf 3326223)) (node (lf 120407060603027) (lf 1531963) (lf 123710025179345) (lf 3285391)) (node (lf 123705863954589) (lf 4899512325) (lf 8255299691) (lf 11274936360))) (node (node (node (lf 86321394720901) (lf 131954818023496) (lf 86321394720901) (lf 86321394720901)) (lf 6789194545579406164104) (lf 1958095) (lf 8523800679)) (node (lf 30238650327059) (lf 106114751766697) (lf 53332555816989) (lf 3227943)) (node (lf 121506840682651) (lf 35738222026781) (lf 57181181870116) (lf 1105999)) (node (lf 1335331) (lf 44535120453701) (lf 132507057627309) (lf 14362706006)))) (node (node (node (node (lf 873787397950718084) (lf 12482797626) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 7969930299079227113608) (lf 140203907735727)) (node (node (lf 1433759) (lf 126458870415456) (lf 1433759) (lf 1433759)) (lf 130304007577771) (lf 8265082710607389065360) (lf 572024230804963390)) (node (lf 1677901832) (lf 4094058533) (lf 69825498701855) (lf 3211591)) (node (lf 10805829787) (lf 96111964126363120197550110) (lf 7047274569) (lf 123155503644696))) (node (node (node (lf 1237127) (lf 117660629778496) (lf 1237127) (lf 1237127)) (lf 10847144912193109418018) (lf 1925315) (lf 508967238012370992)) (node (lf 9731940489) (lf 4228243499) (lf 531476438915366982) (lf 3326211)) (node (lf 7969822190145161576596) (lf 12349530262) (lf 1843297) (lf 3244381)) (node (lf 35736342732817) (lf 106115221553312) (lf 66527500509225) (lf 123155772080156))) (node (node (node (lf 92918464454789) (lf 15436636262) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277372964) (lf 15906611405) (lf 974899)) (node (lf 86321931657349) (lf 62126769446953) (lf 123159866572952) (lf 3326231)) (node (lf 981871590655615122) (lf 67624059232283) (lf 1013431976714698912) (lf 3187075)) (node (lf 88521223381137) (lf 112163609419970) (lf 15906726059) (lf 126455112319016))) (node (node (node (lf 112711552868493) (lf 14362992726) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123400) (lf 62128917192777) (lf 7986798647)) (node (lf 10256777031044749778962) (lf 132504104607917) (lf 53332555702301) (lf 3195179)) (node (lf 720662262378037388) (lf 35738356244535) (lf 61029808136231) (lf 15436144742)) (node (lf 2886000675) (lf 57729796874309) (lf 62129856929895) (lf 1409144))))) (node (node (node (node (node (lf 286739) (lf 13087719478) (lf 286739) (lf 286739)) (lf 11476983971) (lf 468418346611163144) (lf 69826572574767)) (node (node (lf 918828891648401540) (lf 16107044943) (lf 918828891648401540) (lf 918828891648401540)) (lf 1342130966965370923) (lf 101553901283135817486237712) (lf 8255266875)) (node (lf 118208171548823) (lf 132504104607889) (lf 14832853149) (lf 3309873)) (node (lf 1302559) (lf 35738356211743) (lf 4353927053985891008550) (lf 92369177608216))) (node (node (node (lf 9463472261) (lf 117660227125306) (lf 9463472261) (lf 9463472261)) (lf 25841275035683) (lf 630851) (lf 9372026984762365821102)) (node (node (lf 1140957193) (lf 15436021862) (lf 1140957193) (lf 1140957193)) (lf 792728653582860428) (lf 679955) (lf 2089182)) (node (lf 119307280507029) (lf 491556) (lf 105785658223678075989245982) (lf 3162443)) (node (lf 14966579351) (lf 35738356162593) (lf 66527500754985) (lf 92369446043676))) (node (node (node (lf 22541666164741) (lf 139650862661696) (lf 22541666164741) (lf 22541666164741)) (lf 127005875314855) (lf 6241787981) (lf 132507192074449)) (node (lf 14027202705) (lf 11879702699) (lf 999917878962077846) (lf 3326217)) (node (lf 10404368998033204142098) (lf 106115288719513) (lf 53332622934096) (lf 3318163)) (node (lf 53330676293657) (lf 811075) (lf 131957033582792) (lf 11544100904))) (node (node (node (lf 92919001391241) (lf 17046683715) (lf 92919001391241) (lf 92919001391241)) (lf 128104447402149) (lf 663631) (lf 811059)) (node (lf 1237015) (lf 11216124835161333678096) (lf 4501428942933745877018) (lf 3326235)) (node (lf 51131384602653) (lf 12550750362) (lf 811043) (lf 1409159)) (node (lf 123708011454621) (lf 12027736546106405347394) (lf 7584194637) (lf 12483657786)))) (node (node (node (node (lf 1335429) (lf 117659958689846) (lf 1335429) (lf 1335429)) (lf 2751766563) (lf 128107668906183) (lf 110621361578709332567638062)) (node (node (lf 1216014783430770704) (lf 17046683727) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 129205167038635) (lf 132506252353741) (lf 2089087)) (node (lf 118209782145171) (lf 417827) (lf 14832738461) (lf 3277117)) (node (lf 6375612447) (lf 34638576148527) (lf 1071984270166769830) (lf 105563317338136))) (node (node (node (lf 11074117765) (lf 12483231802) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 1695949) (lf 62129856946225)) (node (node (lf 2214731785) (lf 17046683768) (lf 2214731785) (lf 2214731785)) (lf 1062946280693858444) (lf 6174687300) (lf 3187075)) (node (lf 119307280507017) (lf 279253416822489110) (lf 123710025162911) (lf 3342667)) (node (lf 53328528793629) (lf 35738289045536) (lf 7584161833) (lf 105563585773596))) (node (node (node (lf 40134926016521) (lf 1597519) (lf 40134926016521) (lf 40134926016521)) (lf 6715398561535624495238) (lf 7315628109) (lf 8892402629997261095088)) (node (lf 3422740499) (lf 16040452267) (lf 123709622509769) (lf 3244303)) (node (lf 102815008792731) (lf 105565532897432) (lf 123710025212121) (lf 3309933)) (node (lf 87046201075363972919820304) (lf 5167980613) (lf 1925227) (lf 11274838056))) (node (node (node (lf 6198790635083801870468) (lf 117661166649416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521160357) (lf 1712335) (lf 8121147495)) (node (lf 30238650343447) (lf 106114751783081) (lf 122060556427418) (lf 3277089)) (node (lf 414364153214640140) (lf 12550750362) (lf 7315431461) (lf 1105987)) (node (lf 123708011454609) (lf 8486430125394151096454) (lf 15906726061) (lf 13423181896)))) (node (node (node (node (lf 1335443) (lf 12214796342) (lf 1335443) (lf 1335443)) (lf 2751766533) (lf 119311039013001) (lf 132507192090799)) (node (node (lf 1695889) (lf 131955757547606) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 123709085524113) (lf 69826438225983)) (node (lf 1253401) (lf 3691405331) (lf 69825498701915) (lf 3277119)) (node (lf 6375596055) (lf 69823216705567) (lf 1908841) (lf 10201194520))) (node (node (node (lf 13221798021) (lf 109964048269376) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 1794255) (lf 508967238281003088)) (node (lf 5436088337) (lf 4228259887) (lf 753732) (lf 3260675)) (node (lf 119309428007049) (lf 531458844581478422) (lf 140202699579551) (lf 3342673)) (node (lf 18143888220177) (lf 12953518240) (lf 66528037642313) (lf 10469629980))) (node (node (node (lf 9740205152083120300036) (lf 15033172035) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 26940786663461) (lf 14832738501) (lf 1007735)) (node (lf 10403111059) (lf 62125695688745) (lf 123159866687688) (lf 3211543)) (node (lf 120409073885339) (lf 34638710399019) (lf 123709890896033) (lf 3309935)) (node (lf 106113677910169) (lf 630853) (lf 7449960491) (lf 13892911144))) (node (node (node (lf 95117487743109) (lf 13422755912) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123428) (lf 1712209) (lf 8523800663)) (node (lf 47832446984211) (lf 97318390276241) (lf 6241869853) (lf 3260711)) (node (lf 121506572230797) (lf 4094124061) (lf 59380607778852) (lf 1695879)) (node (lf 2617548835) (lf 40136939708425) (lf 15906480301) (lf 15033794656)))) (node (node (node (node (lf 1089541) (lf 13087752250) (lf 1089541) (lf 1089541)) (lf 94569275629730) (lf 8560226109437932765320) (lf 140203773485287)) (node (node (lf 1695903) (lf 131956428636256) (lf 1695903) (lf 1695903)) (lf 95119232770189) (lf 8855378520966094717072) (lf 572024230268092478)) (node (lf 17593863946248) (lf 4026941476) (lf 69825364451415) (lf 3227975)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 7047274537) (lf 126454038577176))) (node (node (node (lf 1368199) (lf 123158187999296) (lf 1368199) (lf 1368199)) (lf 100616656707747) (lf 1925339) (lf 508966138500743216)) (node (lf 10805715085) (lf 7449468971) (lf 531476438915366934) (lf 3350935)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 53332690051153) (lf 3277149)) (node (lf 53328528777233) (lf 1597507) (lf 132506789404873) (lf 126454307012636))) (node (node (node (lf 110510650499205) (lf 16107044931) (lf 110510650499205) (lf 110510650499205)) (lf 468396903785332744) (lf 14832738445) (lf 1007715)) (node (lf 85772108734610) (lf 62125695639569) (lf 1794139) (lf 3162395)) (node (lf 981886983952621714) (lf 4501284810151336230954) (lf 1013431976446263456) (lf 3219847)) (node (lf 106113677893785) (lf 112163408068740) (lf 16040943787) (lf 131952670539816))) (node (node (node (lf 95118293049477) (lf 15033172047) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 53331750363153) (lf 7986667575)) (node (lf 10256777044239291965458) (lf 132503030833297) (lf 6241755165) (lf 3244331)) (node (lf 990879889489084564) (lf 35738356244527) (lf 4353927054535982596166) (lf 16107233392)) (node (lf 6644097059) (lf 44535120437257) (lf 69826572574827) (lf 17047060606))))) (node (node (node (node (node (lf 1161964990027153412) (lf 109963377180726) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 93469629776035) (lf 468418346611146760) (lf 69826438324327)) (node (node (lf 253969) (lf 16107823216) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 123709085556937) (lf 8255135803)) (node (lf 118209782161559) (lf 8855301943827497287824) (lf 15101305037) (lf 3326257)) (node (lf 2214846491) (lf 69823350956087) (lf 131407143297191) (lf 11543969816))) (node (node (node (lf 10000343173) (lf 123157785346106) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 876611) (lf 9372022478413690945710)) (node (node (lf 2214731789) (lf 139653412798566) (lf 2214731789) (lf 2214731789)) (lf 1062946280693907620) (lf 6107619411) (lf 17114710238)) (node (lf 101715631349911) (lf 1499191) (lf 123710025195735) (lf 3195211)) (node (lf 1318945) (lf 35738221944865) (lf 57731273269289) (lf 11544002588))) (node (node (node (lf 40134925950981) (lf 13422362691) (lf 40134925950981) (lf 40134925950981)) (lf 100617059360931) (lf 7315529805) (lf 132507191877809)) (node (lf 7674638256168252833928) (lf 11879702695) (lf 122060287959190) (lf 3326221)) (node (lf 10404369013426501156891) (lf 101717107875993) (lf 53332622934048) (lf 3342687)) (node (lf 53330676293649) (lf 1614019) (lf 131957033582760) (lf 100066832859176))) (node (node (node (lf 110511187435657) (lf 17047249022) (lf 110511187435657) (lf 110511187435657)) (lf 101716705222823) (lf 647239) (lf 679987)) (node (lf 17044108140563) (lf 97318524526761) (lf 14967087323) (lf 3178785)) (node (lf 270233571774644236) (lf 1532074) (lf 7181492323) (lf 12214919222)) (node (lf 106113677861009) (lf 12027736550504854511682) (lf 1639371844329750604) (lf 12886310976)))) (node (node (node (node (lf 1597573) (lf 123157516910646) (lf 1597573) (lf 1597573)) (lf 303139) (lf 128106595147913) (lf 110621361574202983892762670)) (node (node (lf 1187975) (lf 17047347326) (lf 1187975) (lf 1187975)) (lf 102816082649251) (lf 123709085556881) (lf 69827243663455)) (node (lf 6715326495144419672198) (lf 417811) (lf 1008927827197264028) (lf 3309885)) (node (lf 2080595991) (lf 34638576148511) (lf 127558852591782) (lf 10201096216))) (node (node (node (lf 13221601413) (lf 139650460008506) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 1679555) (lf 62129856913457)) (node (lf 3288473609) (lf 1433647) (lf 753746) (lf 3195139)) (node (lf 119309428007063) (lf 531458844581576742) (lf 140202833862815) (lf 3178833)) (node (lf 35736342749209) (lf 35738154827808) (lf 8121032777) (lf 10469531676))) (node (node (node (lf 40134926082057) (lf 1695939) (lf 40134926082057) (lf 40134926082057)) (lf 8486285992611741450374) (lf 14027432133) (lf 1085498367919390896)) (node (lf 369322658980085779) (lf 16040452263) (lf 123709622509721) (lf 3260687)) (node (lf 120407194837147) (lf 101717040758936) (lf 123710025212113) (lf 3211631)) (node (lf 88521357631641) (lf 598085) (lf 7449976939) (lf 13087604776))) (node (node (node (lf 1155085) (lf 123158724870216) (lf 1155085) (lf 1155085)) (lf 128105521225897) (lf 1695943) (lf 8121147479)) (node (lf 47830836387863) (lf 132503030849705) (lf 1810525) (lf 3326241)) (node (lf 88521223397525) (lf 12550750362) (lf 59380608024644) (lf 1597575)) (node (lf 8264866511433774596240) (lf 8486466157489704943750) (lf 16175177933) (lf 1409103)))) (node (node (node (node (lf 1597587) (lf 139650191573046) (lf 1597587) (lf 1597587)) (lf 303109) (lf 128107668906121) (lf 140203907735783)) (node (node (lf 1302663) (lf 14362280022) (lf 1302663) (lf 1302663)) (lf 97318390292645) (lf 132505178546321) (lf 572024230805094494)) (node (lf 18143619768329) (lf 3959840803) (lf 69825498701911) (lf 3326271)) (node (lf 6375858207) (lf 69823216672815) (lf 7584161895) (lf 13892780056))) (node (node (node (lf 7231862348606289805445) (lf 12885549120) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10846928735012546469922) (lf 1925327) (lf 508967238281003056)) (node (lf 5436219409) (lf 7449485359) (lf 1761367) (lf 3285391)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 8265145767599913156766) (lf 3178845)) (node (lf 35736342732825) (lf 12953452704) (lf 66528037642281) (lf 13892812828))) (node (node (node (lf 9740205152083657170948) (lf 15033983072) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 22542605918217) (lf 15906480325) (lf 974947)) (node (lf 84672462880915) (lf 62126769446959) (lf 123159866687640) (lf 3227927)) (node (lf 102815008776339) (lf 67624193466427) (lf 8302034753247350751392) (lf 3342703)) (node (lf 123705863954585) (lf 565253) (lf 4501501009324950700074) (lf 117659019165736))) (node (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 62128917192781) (lf 8523800631)) (node (lf 47832447049751) (lf 132503030833321) (lf 6510321741) (lf 3309863)) (node (lf 121506840682637) (lf 4362575901) (lf 1892455) (lf 14362402902)) (node (lf 3422855203) (lf 44535120453641) (lf 1080994218401956012) (lf 15436447846)))) (node (node (node (node (lf 2483101701) (lf 109963645616186) (lf 2483101701) (lf 2483101701)) (lf 92370051022980) (lf 8560262138234951729288) (lf 140203773485231)) (node (node (lf 1695919) (lf 15033368672) (lf 1695919) (lf 1695919)) (lf 130303739125925) (lf 8855446076609906966672) (lf 572022031244836926)) (node (lf 2147688456) (lf 491570) (lf 69825364418591) (lf 3260743)) (node (lf 14966595743) (lf 1581121) (lf 66528037642343) (lf 131951596797976))) (node (node (node (lf 1630343) (lf 126456722931776) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 1053962173398220994) (lf 132507192107241)) (node (lf 14026940557) (lf 4228243495) (lf 531472590289027094) (lf 3178761)) (node (lf 7969822190145161576584) (lf 101167352037526) (lf 53332690051105) (lf 3211615)) (node (lf 53330676293661) (lf 565315) (lf 132506789404841) (lf 131951865233436))) (node (node (node (lf 92919001325701) (lf 16107724912) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277372936) (lf 15906480269) (lf 1007699)) (node (lf 83572884127876) (lf 62126769446929) (lf 6376104027) (lf 3195163)) (node (lf 1286173) (lf 4501284810151336230938) (lf 1013430876934635680) (lf 10201653272)) (node (lf 123705863938201) (lf 1630279) (lf 130857723322538) (lf 11275272232))) (node (node (node (lf 112710479093893) (lf 15034081376) (lf 112710479093893) (lf 112710479093893)) (lf 1400875) (lf 62127843385361) (lf 8523833451)) (node (lf 100615582834835) (lf 106114751733905) (lf 12839366271999406604316) (lf 3309867)) (node (lf 990879889489084556) (lf 35738356244511) (lf 4353927054535982596134) (lf 1106040)) (node (lf 3615787041520735256611) (lf 468418346611163204) (lf 62129856929839) (lf 102266795671606))))))
set_option maxRecDepth 524288 in
private def p2271586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa44f44a7b8db21b3e367808c92d7001c4b586d48e2b1c541cd48e7883a21aa215c5210856239c39f46af8d5e001a53cc05b04e529de28886a894eb043419d4a738a521a92538c57114df199419042eb85fa0bac0504a6d85120d9a46bc06711ad29ae1e584ac94d30a2c10346b1828a001c35886e094cf12542ab47278856182c393875d0e9d299619c824111a9139e27386a494c7116c22e82a894c300ec52fc03d0681297626784c694b7186c3274a59843609ca52bc107098929560508a53807600f419b4a1990462862528c28d06cd293e30986a2949b08241534a4b84261e12524c45108b6193a523c5d90d451af621586bd0ddd1b9e373808c87e715141f984ba839302340e486e78d921d6c3734a458bf2192a138c2710835290e30e86a28e2b1c5404646cf8ea61b3a520c4b90b0126fe33589be947f082413b4a3d8612263a51dc47507be107251cc4e906d128de3378671101928d6413882f0a2e209246bc49711ad28ce03b817a87bb0f1c1ee4a31807600e43b0893d0ebd28be2de86170ca128b60d383b69457184c2f5864e9453028417483b6944f128425642ab80fa086c155492786760ce40818926944b139c26149a98cd626a2511c45508a21062510ca210b76168c3ed4a218fa21694438490985fe242250fc107027d287625084be9437196c18f4a198ed2028250bc0e5142b14442634a138bba0a4a508c3cf0b6a26c2507c219047e0a241034a0d848618642c54a0b860601a413d4a09894e144c25d4a0580ee2812503c93312aa28160ed81828d571d6c355800694070acc31b4a01848a27fe035827a93fb03a408d46c38eb21b0a4fdc6170b1127e61a1890c93ef0bcc1d949dd93ba0c7a396c72d085527d610985ad04c127ce111834093e30c2419949ef88fa10124f6c2cb068127ae1e784b093d301ac20f49e78cbe12ba4f2c0ed01d223224f1c213121d26ee1e789ba93c311ec20349df8642277633384ae93b7144426549d981e219f41984365829a0d924ebc3e10b01275617c82e90141274e17088bf917e0232365c6cb011927461f089cf8ac215f24e6c1a302b9272e046872f0eb61b224e4c5f51331271e1228338938b128425749c388f6152a4e0c10d067926f61b989bc937f19c440b47298e5210aa4dec1b7075526ee2b0856e9373041c26449b78a7e04622d5c3cf0b5615d24dac1c50231265e06a8996936713e44d649b18ae6198c25849af879e23ca4d6c3cf096926ae083833a935319b445349a7820e26961a3833a93470b441d849a18602194a4cfc5c30ca526761ec802b08c1266e3368671114e25cc40b472b847a0ce235bc42b0d6e1caa4ccc0810559265e0d0815c932b18ec1ff85f907be164a4c9c28d0555237e0eb88de9323041c19e498f8cf608bc19742218b3a08bc12d421d843a0034110498d89d2056a4c5c1e705fe26261a483b8930f02341ce87158d9e1d4c38a4985833e260e06080a09303184c4bfc5e90c9125f6308858892f7149c261497982060282177c2ef014125de1f4858892eb0c1417880a08e4b041c26342c981820b2405046ad8d5a1c942154973820e246a4b8c6010a2e19524b7c5610ae125b6198832f01ea08d411988c892d71d74357496985be120431e496787de17041f5496586d213ac35449638bb21894166836692c302bc05683ac92bf173c2e8856e92bb068c275853892b7128425e469f880602c41ff469d863e199c25846558d3e195434e49598d060d724abc65b0cc21a6a4aac0771265254e33b8391066125460f583ba929f0b9c139493d89a624f2499c937126525363c5894b86160c824a4c3e90995251e393842a928b170441f494386e20c924a0c52b0d4924fe10c8272927b077c09c46bd8d7a1cb249dc5170d3524e60cd8368926f0a1c1b349358c361a8a499c8db014124c6243855e925f142c0ef892d8926134c2af492b86e21f92494c27b040209f2493c2410141249626981df027d248e48787c692030bdc480492186ee0c9248fc6170d45244e26984d11225247636c871f8ea61c7a48dc3e9099124662b085990ae5245e00d8915878e0f2420f491391e62242488c309065d243e184832088bf0a94153845f010524361208336921708f419b490985da0282483c421083e113c1ee490583d604e2481c4ef0d1524062f8865291ff0fa42c746df8eba1b7a47ec8fd05e60bdc42048fd8fce0c043fc48fb89f212d237dc75d0df523e61a482f304e523de249842091eb0d2442148f3894212c240ec81d0ed2006a478c4d1112d23be18086508deb1d4c37a48ed8346056a475c3910d35180e30185fb11d3023421586cb11cf1d7439348e589f206fc2a348e38342035408748e18a2e151a46fc1e90141237604680550d921d6c35f48db829a0da246cc67b0afe199419946d3811a1af436948d780ee031a128c20504a123560ec81ed0141234e1e584b091a3084c18e48cf86160c7a101c2ad0552080c14a48cd86160dc418f48cb80ee0ab2464c007011a1abc3ae86ca8d67001c358c6b30d61231e184831e918b039419848c387aa2306003842b0d621d6439448bf8d921d6c38041d383c6074c05048bd8b7e091413d48bb903e0f3c256443b8876006a45cc2350c0615fa45bc0f70a320e1445ac4bd0cce0cc2459c47709f6152a458c5a90b32228a457c5a91025) (ReplayFast.packedGroup 6 0x4625bbc5e50bc615b439686bb16eb129425849cb8c6e18f416089cb09052dce109894296e307141d5416d96da05b25b7c21306492db62d88b5f96be1a2a5b5c5f10bea2da64438019001e005c00d4b678cde256a5b2c2d1076d2d8e16d87e696c30e641cb86ca96bf17845aec21314e10836106857096b706c45acc19302312d5e4338aba96ab0c34187821116a71acc5754b518092070408f4b4f837a152a566c63d159a12043654b4d837e0eaa5a5c38105b60dc41d44b49964212bc59bcb39166d2d1e12d801f04bd2d1635786b30d9617fc3944b4389e2151a5a0c46508d618ea59fc445088612d242fc2db07590b5616a82bf0586096c2b686368e1f001c3874317862e217a59ec46508d2152259dc47709ee151259cc4af089212c259bc6b70e7a13fa39bcb210d921b3c39b87430a42128447984af089213fa59ac02316671abc3784b3182ca12ba597c4a30cd12cb61e183bf09612cae1bf83aa96530b4c1be83a8964f1cfc2904af18d062c6c5788118964b0b640e083ac964706bc0ca81189643128c26f84ae963f145c07e44e5894613c428a84e4963b1284252896b92d603f2578c683032a2bc258dc18b031a1a6a0e6c6e703992c6623584690d2d2c5e1e183c50cd12c56341851b15e12b3631e863708ee2b32589c6830726181434c4b1195f615d41ea86dc82db2c143ef406f82da12d403783cb006d2c2e3ea8b0a961f17e42c54b0d8bca1ca2585c00f0032005c3ac4b0987022b52583c2a313aa060c0bf80d3029e003c06f4b0595fe20b2581c6430d452c0630086730d2d2bfe1858aba95fb1524318865495f7178c2b1857095f3039408c4af7894613c42574af58c76150432a4af38bfa178c31b4af1872a1a6a4dec38113792bbe1118aed81ca0d02557c839155d2a8e0078aa295d70e241c586b895d315842ce857095cf1214356872e95cb179431e4ae38d060e0449d4ae181ca046a56fc5d90c452b760e281b70f752b6e4058019001e005c3f54ad989f212ba56bc68312752b563418aca95a70f3c2b94ad189e213dc3964acf8d4617842fc8636959b17f436e493b8cea24ea565c6730c021a62564c6b90e3a0f92563c67b045e1674562c5610b012b0e2d98ac1879e26c2552c00f15492afe2f8868a953b003c54e4abd8bc21a2a55dc21306412ae628a851b11d12ade02481c3023d2ad625280e9019d2ace3f887f90bde2a9e0078aa6956312942574aaf8032005c00787ce955b17f44604aab811a1d543054aa988ee23a22eac5d50507001c37f8282954f005c00c8752954b006400b881c9547006400b875c953708ac54d4aa190922a7e28886a4953b006400b88049537089c4f24a998cee0cba54bc61d0b112a562d887d89527083c548c85510fa2322547c4990ca52a36111833301ca04e4134813a95171b4c3a34a898c3a177a52ac2f505ce2952103c289043208f41034a7d868a0ec44ea81030675266e179898892cf294400b494780ce125c063491582aa0da2433c30d061e1aca1b2c05b018d0ba617482f906c9218e2b1866890bf1594334436586ca028242dc2130f49215e184833082b3056421c4853850e0a2439c80a0909f0aa415285eb0032003c10f484d89a22452424c67d14f9006e3be801a90671de442447918ebe1e42402c77f10651fae3b388048f9f1dac3f547b18eee1f3a3b0c77b0f611d763b0875c8eb71e043ad47598ec61d623a9c7650ea51d163b887448edf11bc4b3443f8eea10fa38cc7730e310f2601f83c8877b1db41de4251807a09421f7c46f07dd0fae23783ea87db11bc1f647398eea1ce21f3c46707cd0f9623383e487c7119c1f143e787820f9a1f2c3c107c90f8e1e083e2887f1dbc21f4019803210fa007c00f087d005e00b843e8037217c00d484990ae006a3c8c791003520ce431801a900b201400d47eb9066006a3e7c85300351ec642d801a8ebb1ec400d475b90ce006a3acc7cf00351d4e3f5801a8e8b212400d4739909e006a38cc84d003510e621c801a87930f2400d43bd877a006a217c42f00350f1e1e3801a8d771c6435d47178e321c5a388c7190e211c1e38c87068df31c6437c46ef8e321bba372c7190dc91b6e38c86da8d8f1c6436346c58e321b12046c7450119001e3a280068e431d1439046b58ea61ad2379c7590de51b5e3ac86d68e3b1d6438e46dd8eba251a357c75d0d5d1b463ae87388d931d6c36446cd8eb61b72046c6d101191b26364808c8d731b3404640078d72001a35ac6b5000d1aee35d800692db19e44b64927868e249a45bc67d116d1c9e235872692c711cc4b149158cd6266a483c915120d22e633d88b89417170c5054a8783d624b24c9c5ed132525be2cc896e92cf0f244b349538622254a306c46b0c19121623284848c1711ac305460f88d6183a292c4690a49148623485208a4711a4291448388ca120a506c5bf14190b2623982c8930b11c44c2406d807201b224ec46d0939126e236849a893f11b424f411180760442089c03b0225043e01d810e84a30b2c128424f807a093a311c4730c45093601e824c8a7311c429c43db878e0f6a312c4730c4914de238853687df0f241f743eb87920faa313c4730c4d0fb61e483ec94270b34509495d88e22572471c03b11c52a1624a80a095071804540c5610afd29fe295855894fb128407884bc93d3)) (q (ReplayFast.packedGroup 6 0x320e1bb8c8316de1f22641c37719061e2c0db831f06121ffc1228c9b95f20d02641c37719060c7a64cc377192f13e44ee4c8786ee321c1d44c9583760ebc16882df04fa170c4154c93815e261a648c347020604fa647c347117932360a0819d0279322e15a854b0a8e02dc0cb86b899131bcc35c4c878cda0ddc1d581ab037630f4642c2b7056615fa63ecc7d103d27ee2df89fa99070c243ff8c81848a31fe1a3833898fb0ddc63dc3cf0d3931e61a3899098ef19944684c758cca31ce1bb831e98e3085c61d4c6f84260b8a636c20f0d65316e30b8c5a98cf07846334c698c2225da2ddc6110b15105641684150cda19bc338866b105220943ff882f145220ac30b8595105a25dc2c5881f048a16ec3e444158b2a20b420a85a90b3216c441588290f920ddc49587ab0be20bdc6348c6b8c22192a634c5f10d1630e641185051871291617b8998882b20b452287c9082a16644144a458b6220b220ac4150446090c12287ff06120ccc40c882d10461da440d85a910560c041db83b311aa0d24413878b01d20c244878beb041e15ac35588fb0e120de220ac4150fc91cbe0f083b6882b20642ca882d10460bcc20a821b0b5216bc415881f0be2240424484970e5e192c3088619154a080c2828082882b2064179859504ea09dc1a480410f16046c2ca82f304ea0d243c583430ffe09dc07280f1104a28a44158901148a207c20a891a98cf07440504c6582fa05ec22e8084948b16bc4164a298b5220b2397c82d157e16a441546e3894220b44118769138a2b642778165104e2afc41585a916be04643e480e501e20bcc3ff834313f223541dd455190461da42a887e50ab612545144551834e07ac2a8878b0ffe250441280f1023102963e4837710320bcc184882d103620845f5890f0412083c052882b157e17c427782a7095e12d413f865f0cc6129425183cf07aa15b435d872d103e05862eb85c314890296487820f06122fac2d48a1102c21aac35a86bf0e5e1b8c63284af096a128c1ea856d014a06e40da81a909062d1431a40a5823e046402a80ed014a05240b44c6582ca13d408f8b7718c7015462fc0af016218f20b0c4a501d22ad42578161023126260ee89888aa31a8c352855118be209a2a8c8230ed214a42a888d50d16187c55285f50fc9317e351876905920d0c3e4821318be1eac630c4f913bd317e352819f0ed21a8c41181e10142187c5f78c5f09ce30e62868aa485930ed41d98c390591317e1a0833901ca0d141a1878b160e31760d3811898b714ac3504c59816202b42a44c57829e13b262ac98f045e19942bf4c5386120c72628c2f70c95313e107831c8a471cfc29148c98456089c464425784ae046a626c3330b0203941ef84c8989714ac2614c4987c22872622c309188a0ea2623c6770b1e088c4884c45865e095418e4c4385b2071c1d74c418a32144c4744c3f81ca0cf25e6c511179930f635c8c3b90ce0c7a61cc19d067530de1e7881e986b0f3c5374c338b5a30c6109825a985f08241924c2d8a3a19d4300869698570e241c588e8985318142fe88e8984f17344604295843601f415682a50bb60a52612c5970ce618044e74a838b2e2a0a4e8c6750c022742611c3af0c7a07042414c2184920d025eec6170b2528462da83cf1422083c258866309462f7260fc47b0a9130761bb83aa9837150431d4c19959619742be4c178c622aa433f8698982b0eb432a893b0366071c30285fd0d0223a45668aa9089a1512605c67f1815304e25084ba9823255c1974c0f87120b5c1d64b0d8bc62c32606c0cd01f1302e34088e89813219c1904c0781ca1312602c04118070b441394c018cc615f25ffc6810d2d2aa62408aa897fb03c44ec866709792ba61098ae897f711ec2dc863a97f3145c2a240e38cbe2f2a06ec0dd0016038a5fbc2ff07752fd6387837897e706e408c4bcd979a1a825f8c1b307552fbe16786a297db196425084a50b021abc38d83e297cb0b2c5f24beb842e0c825f4c15106d12f9e33b8be297cb081414942ef86060bba532ca6507712f8e184838706612f765bb856e94df084c5378bdc97c30f8c5efc71d0e512f76109857297b717945ecc5e311812f5e2498422950b15642af852f15092f56022811e97a70dd418f4979868a0ce419d824b12f103be07780eb11912f4618983150d5d2f3e30f86a2979b17e42be4bcb8cea145c34b4bc9896a2bdc1e688e8978f15bc5e2c663095928a651486a49787174433446038c7a18dc24084770c0528a62978a2897830c441c8898e977f0be44654bbd8c2a193a5ddc189032a151a1afc37f06be0eaa18cc319177312943344bb785820adc12d435f830e0d7a5dac5690cd12ece2b1856e9763181c2be4baf862203b41c74bad8cc616025d5c6130d412ea612d8ba784460ce25d2c7290aca1aca5d1c7af11d12e86169838907512e7e1eb821513612e761c8869897370e441b14b9985b22e5e0e083ae972b0b4431b4b938bfa1a625c8c46508d215125c7c3c3077e12b25c6c72f09052e2e232846b0c6908362b2820c97132cb44744b0782da1f2446687cb0faa1d8c46783750d161f143d285f50bda2c1c1db4b878bf615f25c2c32f15360cc25c1c1c10d712e0632f86850d0e2ce43964b7f80fa00da5bec26103ea097a1c7c38f06612c4657d8b1116f7179436e4b7981ce) (ReplayFast.packedGroup 6 0x10dc21a842d10fe23345528d511ace21ec3458d6989de27126b3cd510eea11bc21a809d012a10dc238842d19d235a41bb8aa31ad60a9c6b382ac9ad7354444382f70d161f542778c7c9ad311c42378ce91aa21dd421a809d012a0d9c1b4885302b601f415682d1075e071465781070f2d359e03e88529acb014c36186b89ac7071c3694d61845e0cb2695c21b1a5500ae10d802b055934de1888d369abf33041a04d5b9ab61fc26aec90313bd356e41c8d51110e11b423982fb0c9d3566159825c9a9f19ac6a74d57879e15d26aac0e50995354e109825c9aa310d45b587f09a9f32ac4474a9986120e1c54c4d4d8b26220a6a5c50d0a0a00626a4c637198618d26a3ca6d0fe131965368013001a02840a68c64866b1f742d888a885d70bac2f982a8865b0cd432d832c9a8b1a6c58d84df165a30a26a1c2491842048c19c4d418cca195c1974a17942e1a6a69fc6ab0d7d2bd657a83ac971b2d0457d866b0c6e342434c8af50bca19743408573077e0f3c3568b8c9a7b1f6416d889c9a770c244ec4d398bea17b400c484f855217cc427408582fa060405e80849a6f0e4454c4d358012004c3a24a8597d62a141904ab98c5618142a5854503862ae268ccd19157e1f8a699c5af1a630f3c64f4d2f82aa05fa696c5e90d1534ae03e82ac9a531a6c16186969a4f02343aa4d2585220d9a68cc50b0a1a34642828adb1a3e082410987c70fc60c041538bbf0bba193c32585c30935348e27789dc9a33116c68c4d218412347e27789de84db09b43254d1d8be20ab268dc2870549176e2ed83669a3314142f48ada9a2f084410586b29a2b145c25d8c5907ca014c689c6c50e4534461a2833a8dcf1b9c0e54d0f8d3217f45a44d0d92ae263a5f7cbef06812c3e1118b0e8bd70a342f586110bbd342e0aa84ec9a1316a431d4c1788ca305a5a4cb2d16912fb61e18bec963b0f0c58e4d0788de11cc2c64c158a2e3052661c46519852f265c78bc893972d044e5473788d21cda301cb410c052d262348b4897db198c5f64b4588d62d12645cb3d19150b562d682d499c719d46714c2988d630a2554c465155131062348c40916b19f445a4bfd8cfa2ff262ac67b18a92ae62348ab883430d0c0d04c2d868633b214ac00d05292f4e3408c2c97471ed45d1416d84a605b24b9c4d112e527462cb89d0948b17cc5224ab586162f4a53cc315156926ee17a8a788b37166c4dd44e58d021392559cb6b156531a62de8c6896d717b45b54aa78fe22a9a552c82315492a764458a9c8edf00fc3b743ef807e0fba1f6c03f07d934160c1817d00fa05443ad4d0387520ebc1be81c70d7133f6447800f19f92f5e2698bd6970f128c25286bb170d3406102824e970f1c8c39683e3170d33fe2b0859b15a50db6146836c87a70f4c10b857299fb223c00c80170eb5330e3198cc2853f17b4345429780ea002c01a8029052e0a7c1b480c708c205cc0ad4c018b420f8460084be94f3086c53c4cfb899610342634cf980c6296267bc24511ff170447f4cf58b82162a679c4ef13592a161078a8487d700fc1f54cf18a2e307a677c50d0d1533b61d983b505da319a675c23f0b152b162cd8ac499d304342654ce788fa071c2a54ce588fa15224ebc59b0ac2275a671c5171276197c25d4ce181ca287266cc43319b1300e1048c0299bf090419c4cdd84ea00a413d4cd585ea016c10d827c975b2eb425f4cc181aa33020d0c33b0672090466a82ff014206841b44cdb8ce60e24304869899b310f42874cd78bf21632669cba719a5335663383b099a7180433a8cc699a30e4456a4ccf8cee2d843658ccd8a361a6a665c5610b2e15c2664c6731505331e2b085970afd3316034827c99872aa431885d6998306840884cbf8b1610342c94cbd84920cf265dc13b004e04fa61ac5b3186932e61b883aa996f002c00a821e996b26cc43b4aa38f6e2a8a659c2db0751260e33583870d35066e0cd89829963222c2f785e9153916462e083e90b2132be2378471099532b606984ec995711cc23886a084af095c1994ca384260c3c1904c9f8962198c2b74a858ada2ddc25184b08aa30de418e40a5993e094c2a887e519461e2c54280a50ffd13ce27985150a8d32a633f8668994f091419e4a85950a20643f28c9f068627da652c22304e5328e64f8a8510321f94613c34913ed2e9607f833c94cb11ec2a24a118ac62e922a8c551192e209a4a8c6010afd1da61a482ff05da028419fc103067d154664f882d0aa216542d785a9103e20ac24989010fc915463b485510f151da65428819193e1f94371c34905e625422a8ca851032327c41187691946083c10b87e505e628442a8831f06121ffc1a18a648aa32a1440c86e30aa22092508c8231036208427785070a0212bc25a8aa5094a128c1ea8c268aa32a1440c882d1046206c410868b157e17d42f6882b154a2844293881f099a15444bd882f07be0fa4612882899470c8433286670ae2328625785e11205327e3e48213105a32762d88c9593be13bc5af4c8789e614542a24c8389f231f610989de98eb18843514a85905a320c4148c99104e166463e83f118ea0ddc40d8821064a0c7c1048213041e085c184830f10ce1f2464387ff0d5e1b044ee84ef150a1e2c0db811f075e02bc02a4a8590461da4410806b09a60d1c64a8aeb105e249c04981e91509))) (q (q (ReplayFast.packedGroup 6 0xf5c4358435063615a4107832d0cd21ce444186a9111e19fc3408be118491cf638e83e28e731f54239859104460914488880a865b21ac43d87d5053a212c231847108e62e1c44185911292088c12280e5065a202a21ac3d707aa0a742d4884b08c611c4239832115f6198443386a90e52223c590869a809f013c21a46ed85be0eb221ac4a1013a20e42388473096207dc1bb83cf1ae2128459c84af053a10d434d893b1a1d10d614e884b08c619fc34086dd0d6e1c6c39e84ff12e20f9467141f7813a20e414e884b08c611c4239831f064a0ea41d5866103ee0c3c01182df05ae1aa435986b91636223a027c4a1096e10d4411809d10720a74425846308e211cc2578b3909621bb43f88a6d009e0f5c39c8be906ce1edc13f837709ea0c7c19286610cca219c2b686a90e52223c236c5fd0bad013e25084b1079e21ac14e85a910fe0f2c59c87d5009e11bc231846d08e211cc00e8063083a106c2e084d311061e5c46c83a30742047c08c81930d52223c1c4860111ba02c431d48d990fe21ac236846f07961f54031841b09a61e5c00e829d1096118c2388473063e0c94433856d0d521ccc4478c2305be2baa376c53b19321edc3f88be907961f54237846d14da1ce403e821b079e21ac031841b006e036c26b44f3838e10de16f83ae886b02744668838852712045a7423b8e220de204fc223187d0276470880b16fa1bb44118cab111e236404e8367053a1f5404f8437195e21ec21a8d070b8208ec435829313361b8c0d38cf110fd10d604f8437110630ec14e86010faa212c4cd86e3034e077443f87b712e2145c5e584f307320e5c2a4867f155102763ea8435013e027421b836901aa056c0ee899b06ce30ee6a3829291b31bb441188e111b23006471836891b32df423784731a9a2384655888f1876202c3cb829d0b3e180446c8235195e21ec60088e1101632ac447804f08c6215c1cc890f023604640568c89803e237261dc797101611bc23880f1099621ea60ac6bb0e451bb6470880b08de11c418886ed182a1e5c4ec83311aaa21ea60ac8e11016231c3ea83750f6e1fc45c6c1dd13352df6470880b04462df45c6882296fb23845be87d5086e0d9c5f2899b03ba1edc371887f10160c24111846f08e2244419980e5182a131426889b310d5305643d847308e21a9c447880b072e0e6414e839f0faa013c4258463086e2f944cd86e3034e077443f85a90f6e145c279854909022aa44e98af296fb088c4058797171a208c5be887b01e227c25becb7d06d12e3618886ed065d2df6237847111c6132a470c29d1956223c3ea834311c2220c3008b7d0446331a5bec7d514df0d0c19c48e1938e1f5602787d490a70f8425d477580fa0602376c47108e60e446b8442d8db62b42027c04f15fe208a215c34503ba0ec2027c29d1116013c2db83531096118c1098afb14de277c1928b9f07aa0c84433870b0e5213d41bc40958a2e256a027c9e31016013c04a842b074604541cf82531b0110ae14e880b012a32ac44782db1096118c5cc8c3b075d08ee2378473040a164a04accab111e10dc21a842d07022a94470879704760d9c21a8437085a1fc46b98775013a025428581df17d235fc429423b886e10d42168cab111e0e04552836911c214ec445829d05b616dc2378473075e08ec05680b504be18ec11186011a9908ee21a838b0712212c231809d15d61b3c37681cb02be056c064820d9a2e0c92027c9e31016238429d888b053a0b6c2db884b08c610d421b846d08e210b423986a9111e19ac60a879710be069c0d781c1036e2a8c2858557041a21ec266886b009e097c5be823b0d3218dc31d86550cfe1a04223842a84770a7423186010c0a322411d420d8942222c4f1880b182a1e5c14e885f036e16dc0e081af08e611c4354888f0cd60b6c4258463041a179410984af150a2e343308d44841b222c4f1880b053a16dc5cf866b11c214ec16d884b08c618dc106860501de1cdc4ad4c1588e611c4354888f11c20a74129862908de217c60a84cf09a621ec43585cb13a216244414c15834e11b42388c150aae35a443d4c1588de11c452b48e191160a7416d85b711c221fc425846308e211cc354888f182a359c43d48e19956223c14e887f05b6212c23188e1075e071c61dcaeb1ada084461d48e1886e10d42168cab111e0e04552836902860e2c1c4829d111616dc43f82db1096118c1d184e5159a178434584ef1ace23826c0c35115f20cea6bfc07d01b6060a6bec65f160135ee36180529aa3145c47248e78aca07fa443c1a7160d193607284c0853b222c14e8d51110e11b4239864d05a211bc3f882f70faa162444185b10426246413083cb079e01044734d77845a097a6adc3470e550a766ad829d1aa210d421b842d1aea2a8c6bb84ef1af30ddc4ee4d779aa21a2a6bac50b0d1535ce1bb8aa291c3238443d4d718d4e223a5a6c37716990a764458d5b0fe20a7440588871aa211b4239864f05ee278c3ea429d853a359e43f8caf01ca041c4da8796853b359c21b8435085a21fc4668aa510f635ac4438cab111e145c1048d4f0b2a1dd421a809f013a025421b842d09de32642508b67154612ec072836717d229b41a0833b053a214c111826b049e00c43ea85bd0306097443581a707ee15226b7c51712ae0c826b6c3a3064935ae10489de9acf) (ReplayFast.packedGroup 6 0x35d45398da18bea319a4dfc0db137d32ae286800e94d713bc5354b9781b601644dfc1db0271213647a866f0cd607dc4df87a31132041c5cb88f50cd607dc3d1866f113216c41098cab079e21326cec7fd1b2b29b46824d4f91ae1e5a5cbc9a90fc12136426887691eb07dc6a787a111ea343c452867b1a222052517c497145d1da6122876891eb23d46ce88150cfa225c6a7877f03ee1e846ca8c751b260ee4352853511be278c3ef48f59a9e07dc3d0839f11ea2e5a6cfc9e3102936766a7877f03ee1e846ca83450591366e29a80a09b330c143294d978a621aa2124c80504920ce26cacd4f03ee1e844568677102a19d444b8d11820e34426c9c1e703aa0282628c5bf18a1364665c87c09b1f0f6454e4d8d802e1e426c5c13b0282041403280a09b13211c4348c6d0d71359e1c182d707512a260ed80a094370a3454445b985b616e412d8b0f1435353e4218d4f1acd361e0ed81371b0b036c06c88049b0723344164d8185de22f266bc34719ad24fe4dd82f5127e20126b9c5f9091d235e17e81db11ad29762958a5c818b03143254d6790861f7c10981f70f42196c18e83770f820dc46b387fb105a35c65288cb89acf0dc46a687fb105a036c06c8a6d100935363bf83710ff6208c41646bd8d7a072a66bca53107132be1f689b89957195c2b94ca781b601640a04a6f80ce29ba5fdc067014129be0ed814094370b6c5fd49a9868e329a47fc22307be335a1b2c5f519dd07de47f8cab03ee250468741f7948623fc1b281f7195625045378a36891f164c3b7858a88e317b454e4365943611c41b2848f1a1e250447f448f935222b21b2c8ff148611c408a8365091e25046574d4b9a9a0ddc1b887aa891f352c42143658a761e04422837706e21f0c4bc87fd105e283c3cb81e305ea01dc0bf815502a21d6c10d83651326123c67e48ff948632ac0fb866d0ce223fc6b3881106861cac1648d6d802200243b04d6791fe07dc3388a431ace29bc4074d6783ee290c65588ff14de31d43388767146e1964352853511be02841db81e115b21ea2537c24514dd23fe0fb86710cda290c32d88ff11360c7c407883d06ee0dc43dd87f5104e2fa4507836914a229846aa883291ff286c0fb86710cda290c47f883f10220ddc1b887bd0fee20a45368a511abf2fa453083690ec235563cb815504360bd44e4800e9a8f0dc440e48ff83ee19c452181150cb223fc1a688010ece0ddc1b887a90fc61ffc5078be90fd6351c4f58806993714142868ada91ff045452181f7195e091447f8c9a9a9b20641ba87ac9937196464d89eb1069326e5218245038a326a657c66f195e20ea0fbccab148607dc452867b102a35546a688429aab290c6a7c65b063e352e3bf837706e21f043fd882d14a229b43cb8be906d20bd4402815504362a742fa88ca83ef290c65581f71a9a205433e88970cb2352c63a85c107d22a5c352877f0a6a14c40508a9d00d2122c20e845708aa1a2a6a6c77f06860b220fbc65b063e210c0fb8115069a290c32c87fb06e220b450783770f821dfc5f488051a8e352e4f588749a8f086c2e0806319aa09f413c82c71a8b236c0504cb98a0a143454e41f79486045432d831f048a1dfc1bb837119721f043fd882d14a2283c3cb834106d20bd40fb81551a7317d454e41a18686294c0d04d0f9a1e19b433788929a1f225c33c88a49a0f06e43d64caf8cde19b451b8893048a32ba678c5a90b5e21ca657c371195e2092676c241014132e61b8882d195f357c1b44cab88e2196465589eb10ed32ae23888ad1352290c337889919ee26fa521c29d0fbe11c43f0866f0fae19b43ed86590cb6290c3528531161612bc19089270bea240a633c00f002e00643d84c65802e003c00c88329897005c00c8c3f801e1d8261dcc35106930b626683e91895308e30b85bd0c912f8646687c897b70b6c1d74b978cb62aec3ef4b7d80321d125a7c3710f9129f62f784890c91295601d803f0991281e35286a30a6a275630d80a085930b2435149799142142c3e14975856a30f24b3c223066d25566608368926714dc352492784261f12484c54b09be1492027c04f1a9523860278c6485d7013c17548df809e242246cc04f1a71213e027884e8337013c0cd4769809e1da246ac04f19d9068602781a0911f013c616488b809e319a441c04f12f10bbe02782ee801f013c0074017809e005a43fc04f12cd21ee02789d490d7013c52a42e9809e0ba200cc04f0031212e0278a7c9073013c4934823809e281a405c04f12e91fc602789548fab013c46f47b7809e23523cbc04f1265028602780a083a7013c0e9415d82f6060c274815c8e732574263447381020a945318031030511c6335829d0fbe19dc40a8673114a19d444b8cf710ea11be32c89ea88c7178c474444587be100a14ec213053910d62a384450a910a7632d832083ef013c01d810d1266201410d88ca813b0e0465c404f9116353c445809d10721f542378471009e21ec0fb8cab111e0e1c1c4838b1016269c3cb829d0746355408c429d853a212c231832d863e0c9433384b1004630f416f8b9683ef0cb414e85a908e611c4354888f013a20e41d4831f03ee198433286990c5a15ba196c29d1096118c2d4832d0962199c33184a3094a0c845f5856f041e2f6a196c04f053a16a443d884b08c611c423983cf07aa)) (q (ReplayFast.packedGroup 6 0xfb4086813311ae236c265895d0a723396282817c91af04cc09888d71b7201f46d848d782ba0d0404d824e8e2f0d041b382cb049d16e628b8b66887313e44e2439b81ca2d9a066cc8101990b560de8ce4819b16e416a883d108a1f2c41888370aee0c9c08a80cd11ae0fc4268883b0a2e37445b383e50e361c8c21c86db0e2e19fc5e5893b1a5217440c9839b063203e246bc2d518761f2a066c5b9107a21142bb8327022a30ec1f884d11076145c6e88b6707ca062439186db01f2033455d42d58b720b5446b4dcd9b8e0ebc1d582d915d5371e0d581bb0d713696187831e9af70ea405986e691af1f6446b8b6e8e431c8437b4d3d92ae0c7a46bc7d9022a0ddc1b887bb104e1fd453689371b8e36943cb83f10146235c03b889d1a7a16dc4fa8c33044632fc2fc86250c6e18ec4c985e5043e120c00e8d7b0e6536961bb87bb06e2209c3fa8a6d1b8e1354083884d06d2294419d8155026236946324dc78022002441944398a8e10d427886dc85ab10e426883f10b7215dc193811505aa369c6e1891d97e2326448e87b89b4f0ddc3e187a50f5e1ed43dc85171ba20f9438d871d1b8e151c21a84f10dba19fc42d8bcb0b62158c2e7857085ab16e421c8dcd1b4e1e043f082d517b622ac3fe88d70f2e378216ac1b3038e1ff416a8de1919a20ba16ac781111a0c9c1a9879711ae16c4455821318ee15cc65982d5130d369e2dc8bf109a20fc42bb8327022a369c3eb891d8a2e37445b383e5123a377a5f8c38b17e1377e07c80cd063d369e26883f10aee2e846d38ddf075e0eac04e82d9071620945648dd09bbf06cc0e38ac91ba2377646688249b4f16e45d084d107e215dc6ee83af07560b641c58ac91b4e37443f94ddd97420fc40d981c7159237446edcdd90fe5374628b8c129593119c5644dcd8b7210e426883711b9a1e043f0882f11321ff43cb893711ae16c4455821305b6096c1118cbf0c4a35a414f4dcd86e216e426883f10aee37343e987cd0f921f5c3e28517094212ec1f2871d1b8e369a6e6c3710b7213441f88577064e04546e888251036208451a8dcc9ba3045419385770b720fc42688dcf1ba2369e2688dd90a2e2d9c2a380e509de0d0419d803d1b4d37661b4815514a20d946334dd78bea1a2a6eac797002200243d84dd18746374c6e8846719c621e26e9c3c119c621426e8c3a3038e06cc63e84f70a7e1a6c32a8c0b0b62084c5db4bdf8a2e24ec6718a270a8a19fc34083e508862f7a6e7c7f30fd21fbc28b8dcd89422d9c25d8dcb87ca1c6c391871d0db6371c6e4c547086a13c436e867f179624ec2e8838b181a19a26e3c4a1074624ec57b8b390cfe1ca26dfcc99119a1eaa21cc4391b7d371635c8aeb05a60eb26e1cc990f85370610989209b7f32643d98c350f4936f615f89869b771fcc57187e4932f265c0be4db9919a1f926dbc7e11b6b30d443b44398b7210e465ec76915a62f823b4cb4f06e230d440f443989aa041c24e88db0ed204c406c80db197a294c1e484390a72132a3b4c1071842041c039cbe900e61d1461a875880e7002442680730ed2060c10e8db38a0a1434528800e9b6320746a388ce9b5b17c41544ad38b622344332830b103e084c5694da38a1a01fe03f81829ae306cc2a345b9990216e263cc2450b7e163a5fbc7d71aa21e9253fcd290e4e1a5a507c0d901b61ec22dcc89f115a16e444b85171086283c52ec8e50f81283e52e8131024a283a52ec843115a227c2dc889711ea290e571882c91eb1dfc3fd87971ae228122dcc10709a2227c43a85b9026223d4507c0d901b632f440245b99086134443a889f0b7223d64d987c08b731f7c1098107141e087447a88750fbe227c3bf8823197217ac45485cb0b71283e50788f518422a5c4024a0f8efe1da442688f5928620b23b4c1db0ed121361258d448ed30164039865b830600dc28683da8497092c1a0404f809e05f224ec1330675043608680d712ba33a214ec10d0e72035a014c029006a10720fbc8f50cda0a7468781f70f3a19c440889a714850f4e10786ae853b23d433881f7109a0a741e98a0f146e1e243e3852b099e1da462d865b069207ac53f855d08a22fdc24e465b91ea19c45078801146e07dc3c483d3099e196c6d1831e941f29741228dad18f2283a6cdc98b19ad29761e9829d109a23d433781f70f0a1f5c0838a5c952f054406b49a988061a7c028446f9b361a921e9c3d311ea19c44268a37053a1f1c0fb87890ed211bc403476989a20fa403585c113d22a5c210844f15b614c426143d3909a0a7447a866f141e0f4c1a28c7514a6364c1dc87690caf34443eb43d3941e36b4083829d109a23d4337866d03ee195c4d4891f18421f2c3ee87d90b5225cc3e8847b07a636c427983cf1a2536c61bb83710f4a1f143e48a5117d20da4530875902aa1e5c06d8da5161536b66d68a0e9b5f08244a14dad91ea19bc14e8c810fad283e14e81f70f0a283c3c6834313ee1e1a507c1f7053a1e1432d8a0f063d35563c983cf13c1344e1ff840707ce344c0284a0f86ee0dc43c187870f16283c5288be914c20da46aa87909b5717d415642c994a60b226d4c50d00f2060a6c6c00f003236326d3c131104536962868a049b47213447a867106ee368c29586a10c3a18846d287670f52326c3ea85589b4b14ac3924da38cde1ee43f9850b053e) (ReplayFast.packedGroup 6 0x167400e89270b323094092459d80fa0a92211c04f0aee32bc14e8107084601844dc8583879208041a0427d80c2041c02784c904fa2fea211c577195e0a740838139034e073c0ed84c9007e028413e8035084611d450a8548881f0f7c4dc4409928610242ce87c8843b013c2bb8caf043a103c4dc4409928609743e4421d809e15dc657829d020e04e40e781db099200fc050821d04fb0f24123c24706810876264803f014210241ef81a70b2a15dc00e85c70c52087401b817100fa249c04e8125105a27b41b5421d8c520074104821d024a02743cb882c824b15844b7857d12322cf430383bf07aa179c3a5874910ce1ab43408b2e812b18044f98582809f025442288a1009e269c1a38c9909aa1f0c13e812501b60364485875a921b0864139841385ce0bd4050427d80d6104c07f834704fa1cac3ad427d820601ac3c08347121a1ff466a821b0142090413c4029820601ac1a382ef04fa00a424b8838921b10443fe821b16fd104e1a38929026e073c676416781b603643b0412d86ee1ee2066c3471a8e24ac004805f1bfa0b9c10d80a9848209ca04ac095107a227c42a887d019a226c027890d01ca041c07f8129025a224426a8b670a3a147c20987bb06ee3694466831f064a244c330830d0046336c3598a910dc2371c0a483af0152059a209c83d10fa04540af8413104e1a0c1c08371013a336c6bd4e09907a0d1c19381151c121cac4194e0982be2154129801d1c120e2434a86930ac219a42bf830d061e3802704c87d07560ea405986e70ac23212209c779068e1fd4103879700ee0bd441980c708263352486c89f10aa21f444d8253064e269c448890d09aa244c25084af167238146ff87bb06ee369427a831f064a1984332830d0046336c703c6b30d5e1ca43788607046e16642bf4dff81b637fa702c34712152436448877910aa21f41a384d500d604dc25081a7121a380c3dd837713ba0ebc489831f064a2ce427a82d1004619944338209066e09f439482230b2a181c2bf4e039252368a700c6af0de208da6ffc0d91065025606680951bfe144428b883b020e13441f684ca9bff02546ff80e5020e20ec5b3884292cf12ec33189670b0137f602f80db125204dc6d1c1cf01412a263038bca925301940ed8136825f073c5444095825e37fc0728929012a23c2494c04f025e37fc01d80ff0206033426880e5128e04a44944c2b86d20d9c0aa828f0522319c6d187b0928f16e44494929928e145c6ee851708d201ac1f8834719be02840518929112a18042cf8c2b15d60ce438e822307c6160a615c6010a2e0d1c5658af51bfa0b443f9822304e6081c10d87b0928f0d1c4a38cdf0141251e05183c316ce21e449488950c022c0459d86550cfe1a04615492980d6170c1778947125209f401687b09bff26940274ced94a633b419b412f825e013a4edc65f13b537f632e868f0afd37ee64c87bc825f269c26a404f809e210c027889f009e04bc4564df99bee325c3e04df786ee1f02097cdf7009e13544788a43019a12740978367067234061658d009bef013c0668df7105a0e0434184d107da041c4edc9db0d3537de083849c9beb34a42a38545163637ce05a81c89be325740be4def8746151a6f6c6d71bbd37ae62c826087870f041e188510a2e12ea6d9cc0b0cd1013e02780cd1b6620ec6e6c83d108a145c41f84a116ce374407287e712e22064341830b179615e43344dc38e520f5c6044db38f96134461d4cab839e05ea027c04f007603fc0928cab114221f442a87d91b9a1f6443e811502be0d7c41387f50f2e29b45028db3106532ae6558dc3009e041c65580e50b7210b2655c04f0252049407f8deb0fc21ff46558d0596e620ba655ca6d1a0a29443ad8505195537ae027810701ca37ac2dc87d69bd7013c09281070076039459480cd09aa0fc46f68deb0702209451a8b669bdb1e5c50284ef138a3762594c5b90fe5013e066804f114221f442a87d9165237363dd820d86ee36941068ba11b992ca645087d910fa04540af835f1652209a6f4c0ad0dcd2ca64b887f486bf1a0c1858371013a2ca41af86e7070202cc1d4404f809e370c02787fd1bc21e043cb836914a20cec0ed807702aa04c40c187178a1a33f224ecde30e2d013e02780cd093936ee3de8db987c21eca65ecdc10f71127624e8dbf12e329b438b414f88ce0f04250851712e224ec32a867f0d0218246f4814e893b32643d3442d99321ee20a7c467075a10d46dc82d307c21c9a027c04f197a053c0a9c7c915c61f5a0a7c4d507e203341938dbb1bd60e041c58a35104a2d9c4e284ef093a0d0419d813102a628140be82471432053c46c868a82a713bc40d8821022a04c4099818302fa01f4040881d0192054c00b80f90b9a10b26f5cdd31bba145c571893b0caa20a4410865f0cfe1a0430086091b7237a60d981c71bcd32f66f18cbc9bcf2ce46054de5866e0b2c1b34db9875a10d42a482d915cd2fee01c8bfa946700440a88a33014132f6066871691771d4c6d18aa6821b32643d2404f867613440278de31979013e02780cd0e2e2f82027c10d009e378c6df404f821a04cc09880cd09a20fb46f18db9099614444ae817d009e13bc344828b0bbe17e432a86970702197c45d4de3868208141b3410d89a204346e088d7986a1eca29cc3770f4d043609880cd09a2)))) (q (q (q (ReplayFast.packedGroup 6 0x4961a3812482f70d1c0bd895b10de03940358125827a38146ff402980ce0d1c0148843138e019c027883f134e20ec09284390f5904961a3851702f620d4035839b024905ee2d183e1013904961a380bb121604f406d87ce8053019c6408067068e013c12380290f820a740838124805322941a38a53134e0fbc44b8cd3115205ec03585c3067600a4483417b868e334c4548a5310ea290c67f8cdf02f5091e0338347009e0d7c14e810713720cf41ef8223048d0d7e033804f134e0d7c28b83470e950d7e1a38a531bba337c46d80a10fe601940ed8a6d141e050216ec039027902562e18094853b10b428b8a5d0a2e1d2a123c2471bf505ee10488db05de1fec05085f1119502ee07f80d9027902763268966812b125c210406780ce20f43ec885510fa045410687bb06be209c3fa8a6d1bfe0272039c1930979019e03987cb012a019c20788190fce2c541858683107e20c441b811502be02ec41d8517094212ec5e58df51a5219a41ef85f909ee13c42e885930b1229fc47482230b2a0b740a9cc5904bd02ee0278107098e144405d80db01b230843e740bb809e0a74083815f10321a0c41b81151bea13bc61087cf00fa1ce40c0406780e61f2c2c1807310861dac04a883f009e054c41d851716ce03944268b9700ce03646a187ce80cf076c5b380e50272019c05d8835030613bc47241538f9625cc61d407380e60254452817b0f82054c06d80d91a8620120bdc17b12e616720bdc9b310e9054e0398d8311ea01ce0a980950fb601cc64c87a501b603646a1875882a705ec0a9876882f7054c0398095022a05ec4b8842c82f7036c06c817b128e04544b8c4a1042616c461a8b9f1ade0c9468a83a104c1251e6a18a0e82f7251c3b080e51bc5054e0838073012a054c6df80db01b236c4610891c82a702540a98dfb193225c20a9c10700e6013c06d80d90992378c1e4407380e605ec3eb81530a2e1f343e980950fb6013c193811517ee3744250895b01ca236c12589af0fa20f945fd871b0e4604e436d81a71b91239625083f3144d05ee03988cd0f92013c0bd810c80e701cc4728769812a0454193876917e22e8462188cd104228d441286cf12b61b646ef476987860dc44108a35104a256c6e884a10ed20fc46e548e580e6013c083809511ca247448d8ad2923b233441448e586e220a448d876880e7326404a811511ca01cc25b832711ae27cc1f8891c93e7235c1f88da680e701cc47249ed81461e5a039c09513e6025425b89ed0a2e013c1cd8a5f14da1e5c0ed813900ce01ca4f9c517064e04546e8895b08ce27cc5f88ba11bbe1b6462186ce93e712dc61a8dce93db236c027894701ca1fdc53689371ada1e5c0ed8b9714661d82472c09511ca1ef43dc897192e6235a472c04f11c9244e0a68caa91cb376c0bdc8db020e1274264824b007e02840ed813901761ce40bd4095822a025443e88550fb220f44898095107a23943ec885510fa08343dd8dff14da1fd2472c7d910aa21f408a88e51227209c106835e91cb1f6442a887d041a1eec3fa809d8ef21e5c50285050a1a29446324095812a210c04e89ab1076145c4d5883b0e972d9c100c0e50675025647280951b06080419381150e95080602781070992041c6df80db01b208041e448e5812a02744d58913112e145c47284230f81244e04e89ab012a0c9c4898bf701b603643ac8a6d0f89244e08a821d197a283c53687f28e97054c10e8ddc8b3b354444b440f9032352c4674409816e152204ec409013a1f2c2078aff1031103e3e5840f0b07320c3d6440f81b603643e78a6d0fcd0276207809d1b05108e06d80d9100a29b43fd440f8812048c04e8dbf01b603646d88201919a1f242d283410446080410287e5081e2a0c415440f8be20a9c1688c30813b1024091809c88130254421840901ca041c2dc883a8813025404e88190d0610243d68d4b192d102642187cb0aee013c08a8dcd107628540af8831106e2c0434b8df50c0e13dc27886ad0e92179c574409d8aee127204ac0950a2e128404e827d81ca12f204ec0950aee0274571849d105908766e884670a2e2d9c25b83c30942053c1c58389138a087427b84f104fa31646f38a8911d109f62d2824f8426098204ec09515c615dc04e849d0f91027608a83271ba2119c28b8b67096e15dc1f7804f029e169404e821d049e04e40d3854908ea106c1e588f2849f01044f9825e843b0e2c16c83a11bda2baa04ec3e115c615dc40f89710fd9025604a87d7112e169404e80e5085a37746ec8b28813b10b410e81a703b602743f9882514da375210ec7d7009e04e402081f18682088c6a94125942a2392060c72307c502f628a8b42812b041c2bb81251bf236fc04a809b0682378c1274095843a041c02784c907be0a7464c8409012a1efc13e813903e2030405e8d1d0f4d09f62bb8107009e132413e83ec843b15dc083804f09920fb414e827d0439102664c85a50f49087609c81f10126160c2bb800d049e0d02092c04f020e087420781250082167421187df0682088c10984088b3b013c2bb8caf024a018414e81070846378c4024423820e0d0411182478ac216642c041258846013c2bb8caf053a041c09c81cf03b6132401f80a1024a091c48b4125899200fc050812506820b1c165859d0ff50496264803f01420d0416382cb034e) (ReplayFast.packedGroup 6 0x10422248bb97ce03941c3857707da276c25841f189aa1fcc1f885171ba207c425f40018fce1fec64c87a711fe1fbc3f488cd0fca04c409981351532088c5f3838700c2094c08a84b709a205ec3f6829d0b5e23d4104820f042e00043fb88bb0ff211ec6898961080d22ee36d8a0d0b7e09dc2dd830311c222ea000c4b701ca15dc11a83ed0002132c2778df091eb16bc47a4947843608643f548ff805220043b3806119321ea43f188cd0ffe29b45f487eb0436036c03e89931936060c50281cf11cb0284304c2e71a3501860308946809f0e1c2d28609009d235e28b8a64909f285c42b484d8a2e0e1c4c186610cbe19fc340832f116e12ec32a8549058215ec23ccaa90c161c9c3ab84790da51dd632a869b0d0230a2382c6550d36181459d8c0a8ba32bf41d645a78942129407d459d9222374447f865485b317a4559416982a20db400b414f87be301a0a4c4f912e212bc37086b9094a06f40a4854b015605a2030c0610b3a1f2a033c0b7011a305c38282e280c3326403087a505b2019c1c38a3d17ce1ef407288d707e2246c0a787b88737241c01a841e842b08541cd424b84be2d1c029406185b20e1c01480610b4e1f4c3e687df0fae145c12584bf130619fc340891111ca195416084f715a21c9c4b38c1e827b0b04197406185b200a41a5838700ce169c46687c917ce05ec072884f0fa21f14536875901b6018409e45a793c60b621afc0db0ee90b6601487a9109a12dc57187ff05b22fa42e842d9822a00a43e3835f0b4e0b62426c029101a1ea4426812b02f61746014812b0f8e1d9c033834b0ba21f8c53687eb00c2036c6468a6f137f24dc050484d8052203401487c70ece019c1a588cd0ffe1f8c53682d902f61fac03080db00fa323453781410142069c143885f075a204c1688dac82f703640bd42d98e721f1a033c067107a1f6442687bb10aa21f4106410d85b206ec1d64067909a019c086497193be12bc2528d16821b1eb427c810d09a2271441d410d906a26cc3d64067909a019c08649678366358a46bc387188a0ddc46b484d909a251e3ec802913c6203a47ac9190ac92136014884d0f96251c3e3838711ea2f824a3c7c7070e0fc426887d7049612fa47ac0290f8e215c07284d50fa2213e3e28a6d109e036c06c8758909f29b41e787df0b5e1f2c0bd8759001201f46798a05030606040d381cf12ba05541d680a109960b4414383df109e0ffc23d87dc909b019c2cec02913c6200210ec5471be61512033c06700520e1c40a880910060e241c581150ba20fc4268880d0a2e128410e8dd10b3a2d9a2e8c3870e7105ee0808a9680cf00a403388371062200451e8c3b07e2134441d8dd107ca1c6c38e87510ba1019e033817b09a2169a3b4cc1507c9169e1f88577005212fc4f1880c82f700a44f1873880cf00a403383f109a205ec0a7c14f097d05ee0bd889286bf2054406821d1021019e014811509aa12dc39c8067144222942d3887480cf019c61a88708003339c5dd86cb0d720d7c36b800101f51ce661a88068aeb0f54513844d0ae91b6e0aa8ce48cb702d43734609845e16946868d611a822902027c387045e263c6868d6118aa0c4c18a81950c1203ec36a86d9009e1aba326c5ed002e003c3a24409816610222e8c5171276255c32a867f0d020cbc36e822b1676182a2b2c3cf0aea26b42b9844d09e219742b185651a821ca434c82c10de608e22cec3e515921c6c39181c70db637222c1c32f066203d446444bf896e374c6e8893b08ce0f9433f868117be1c6c27b86dc881f01f432d44039306195433f846b15550e6e1eb857286bf2e3c55886ae853b0f3c3f6425d8cd21a442bf424b8a2e1f1c3ef8387130619841978dd103e315ec32a414f829e338a0bdc11502f61344478880d0fae16941c3806682f7201c3e88875070e2884033412b870e0e043ff40bb879e2462033c22f131e358462a8d410b020c544ab846b0c120f0428d80fb0daa1b645e8804f8d9e0b645a3402980ce320401488a1115a019c45389a711321284027804100d621dc2d183e10976101429e84ae809f00a40278067108a228464c87c3068e02ec09580db119a1d6c41782070ff904ae1a38781028232340ed80a10ffa09043c0879705ce20bc6d7827280cf00a442288a1115a1f840278067025622640bd8db5008200a44568845114232643e187fd0b62084c4a1825d105e088c0f8834082f722646da8c990f861e043fe85b10426250c4178a6d03e205ec3ad80d9152d07c61f884a10aee1e04446886501ca2d9c25f851307ca1c6c5888d4f115505ee06d8139049626fc6d1412b92e636da033c029115a1f8445088a70b4a013c03389ab02f601041098ba704b9019e01488ad108a1f8445088a70b4a013c033817b008204ac0f8417b915a1f844538c3510ee0fbc42287fd19321f0c3c082131286246441783cb083e353c2e3412583662caa033c7e1020e1274682402980ce320401481250f76226c44f883d10aa21f40338253064e05ea123cd7d097905ee1bb8da513ba0c7c19284fd09ea19843328667061a336c25880231c0d04960278067134e00a4448889b113e20f41a384a102f6147c09282470b3201ac1a380bb1c11091e3bc8371104e1fd453687971bfe29ba092c04f00ce00a444f84a110de168c1f084bf01ca049402083cf0805)) (q (ReplayFast.packedGroup 6 0x12d435d86b30f26198c250856b07aa1c8c3cc872907c633dc5d8879c855717b414682aa8daf071408f89b513be12bc222c01f0093083c58e404586ee0004596825306a211143c187b5038a047c05e8049008a238427b885b0b62278c53883210dae198443387490d32173c39448e1838a1c1455888e0888b0004596844513c61b5e3c48809038a047c024804504261b5c19048e193be345c6e24445864e00041298351088a1ab410087a08daf219c6e28aeb0a36255a100c20113691ab62778b6c888b0dc400084450d5a1e84444877f105a1e5c05181c50e0a151c6e285170dae328c07e89b48d5b0dc4000895d11c22e445c786ac91c31c14470878a92bb1a0428a8def0d351ab60008445042616c435683d5178a15ca356c5b104261c14000825306a2253c529879701461ab433f85cf0d321d261d08ba88d5b1ab4474874905a60e245db8af50bcd253e2d88b5c91c3277c4da84af0422082c58e44458f0e277c108820b136a12bc3828b1c805301344644001888a000442288a10052205c1848c990f86238418f48ff80d60f6401b48e1908a0dc43fe882f14da2fa43ad821b00fa264c10e836586ca33f2222c02900021f844f1881687b706ac1af41f18c023062030c219047e09da000c001107a00a44078061088a209c1b883db00d607c42e085c311362c2444e444580020f6c014880f061220f42228c730f75111600080610fea01ac5f48a6d1bfe20cc10d807d132600dc1ec8c6502aa14140c043db805200044078309107a018418f837706e21eec3fa882717d229b46ff883300be086c03e803707b6115c677435f8d7231c4192421d82aa14141af4001800223fc030844507220e641cb881911c210e410e87e691c3000447f8445072220641cb8399061220c441b806104a604543f3821d09f22ac448788fb15ee12bc011865f0cc6083c1ea856d11761aec35986af06661cb437e86f1050208e425fc6070bad0876536876b0f5a2fa43e780db043a13bc1af8a05029a26fa10ec21b00be1eb406d807d006e264c41b8115043a144425f83d9155e16760aa850509d912fe10d805f01b601f401b8835097e0f6c0d38a45138621022b2c599139d1116418883700c2094c08a891110ae238428b84391ba224ec07b86550b3a11142bd867f058220d42ca821d15a21be42b281f50471238642b8911106220dc08a884d11c213e4558890f11f6008c45d48e1861220c441b8beb117612945588b75121e0c7c2b486690d0619fc1bc871115a1213618481f506411c9e41f891b10691746278865505821742033c3ad00ce152a1f3c3870a2e0f9c608400191fe0e1c0008b4d0f821c9c44b885701ee1fec030851710c2222447f83871532374434d865515ae15ec33f8681058220b423c884d09de1512426c8e114da2fa4402805f0436036c03e80371bae0f6a382c51b1ae112fe02f821b081d019e1598066880722ec07d823114f5000647f83870002018408a8be7153203943938dd307ce37743f9842d14da2fa425f8a0f0f62253c02f821b00fa13bc09c89930302069c0aa83ad001e0b444e443e7870e23d428b884d07ce22dc6e88655038e0f84160870508051c9e47f8be701ca2a641c38c99000201841298115096e213c26384c90d0619fc340851112ba1954160895b097e253c27785d10f5e206c1af8a6d17d20f222e8c65511ea2b442e8870712ce18041d6840905c5174627b865511ea2b4439389670ba1256e1b487e4929f0e1c47a8a9917ce2e3c5588bbb01f622ec36c82310d9e25160e383ad016e152a25fc217121d0f9e1c38517097e374432a89570af60cba000c00111fe018408a83e7106e251426a883b00d6145c21c8dd112b61eb42ce80f707220e5c10e881909de29b45f487cf0436036c03e835f006e264c0aa83d9155d25164218831106e0c240308253022a12dc2688835064208242d783cf1366083c10b87ad16ea001c35788bb0dee215c4a98333072e2d8440c823908fa1a7c5368be90b36101c2bd87cf0bc202bc03e863b11fa0ab245dc6bb0d6a1abc36c80fb0116021c5dd8ccf0cfe2b421f3c00111fe01841c383e709aa22ec4788b4d0f82290c470c06b14da2fa4402821b00fa264c65c835f02aa036c6c78036917701841f384d507e223fc1c383090002374c54c88f50446243c10b88e1085a377445d8a6d141d238642684bf116e071c4b648bb80d610b46ee8a6d17d21ec410d807d006e264c20883d904f2319c09986da87cf23fc000806109a20f9c5f18a9901ca088c463877f06ee0dc43e0882d14da2fa4402805f0436036c45d43e789a212dc47f800100c232645f38a9901ca088c487821707ce1ecc466881f11c229b45f480db0e890f9e54c8be704a6045459683e7094a27aa1f3c38711ea16bc1f348f588d611a432a48e18f66207c5368be91a6a1d1402f821b1177103c099894f1c051c7e1df83c50ae50f9e1c383e70116021c28d81b31776260c60f83ad0cfe0b8c3838ad087cf03ec36a86d90dae1abc38f823104660f9c35c896113dd167628b89110caa11142bd8944888b145c48886550b3a15ec41f41f1870e2a641d48c5304460b4451f400191fe018412981150fce1fec3f487ef070e2a6411181f1096e134400087ed053a16bc47a8209042e22ec3fb84450b7e1fe423d899505be344a222c2790b1e) (ReplayFast.packedGroup 6 0x27252fc4a1064e02743348a1d0a3e303209dc4d30faa04ec0a0810317f529762f0896e948713f41ea84ac94831a3c2be48f78b8623da51fc3c1078a15f22d0c4a110a511fe1f086010b422f4c31d86370afa111c23f856711d128d603585c317ad288669b8b0f0d312856346839f06c5257601184b4928b16fc313420394c6117452482cd04051cd659b89e6879b0acc45f439589f223ec08f802107f90e4e2f7868a86c70f341b18001008a20f43c68831106e1cd440c868307220e4c1ca820f042e290435786d50d96070c08f894502311cd6022883d0002257442083cd04121e3450a87cb0e6a13e43d68be90fce23f42f88a6d147e0ab239ac83d13ba12d4558802307fa1cd46834a1584260f324f7c2bf0afd2576022883d079a0d8c418883710862bdc109895d10321a0c1c98395119e0d5410782170b522ddc64f8acd0ad2274c20486951a91257641e895d09de13e43d6868b06d2176c3f38155138717d4557495d80021e3441e883713ba12d455889c5004620ec39a87ad0372046408f854b1386151c0728193090220d428886951292237441f82bf198d1cd61a98a34879b011441e89df09f20c941908667144212c21b1c045079a000441e8a150f1a20c439a8363063e231c4ab853f042625721b1c045107a000450a83cd0e6a13e43c68af710820824418831b04261f2c4f788190d062c5434d87e711fa14fc2f882a7023e09fc00f820f14821ac41b149ef907a13e43d682090ed61f9c2f88a0c8e6b00043c6883d1082082441889dd095e12d4558831b0cbe008c34d851b04261f2c1fe81b90f5a290c40c87e711fa17c4153827f041e0d8c35986e113dd0ff625a854b023e02c459f83fd090a0154362873494870d4c0118a359062057c51a4a41863215a45ba4a3f80fa1f3a51ac20f17e928ce38583789187083c46148e18a1a141455743cd808a20f40008a150f1a20c457b83cd09ee28cc18f88c70cc2255c470853f156e257608c895d023d28ce022883d00021e3450a8843079a13dc2778af70d1617844a787cb146a206456b8ad5107620fc5198223048a24444004a35863620f427c84f710862bdc418883706a616a41bc8c9f0e1a15a42558ca90d6d253e2f0894e879b2bdc4188837095e271432f883b0d361a6456585110a3618142fe883f08f2152c0e18bc9079a20d408d80e51291285602280010f1a285441e4a3390621a0c56a869b0d32238441f853f0bf2164408f804b10692886185883106f21c2c50bc3d710cd238634c88e10d3511de23b8b44942b20c44ef8321121e1984333830d061e255c49d84b10a3614fc08f8119004225aa08ecc59023928363cb82fd119527ce020827693df128c252814493b729b43bc8c6502d2264c03e843a939f17b414682a6879b007c25784b50cbe128c34c86051852084c1e688dc937f141469748bf917e0b8a4cac3d50969260e27b84770a95238628d8c2880cf2bdc4604045808a227c466882d00ce13bc27c87c111c21fea4b8c05501ce34fa470ca6d17d229441b4880502aa375c00746d78cce0c3418789eb07cf1abc360805480cf277402283770f821fec4ef8213042e083c00087a1113e0714466882d10c22ac44d686af0d821dfc3cb80a300aa047a022c001008a1e6c43e8855119a209c033831f064a27743338b390962008c43383e715ba0eac1d7811f015e2baa1f3c73b0ef221f40af84ff09be255c57589ed0fe9019e000879b119a209c1bb87bb0fea019c1f3831b0dad1c1608f8c0507591b5e10987d9042e0824277877910aa21f43cb87f101460bd44c988cb0bc217d42f88c65113a13740aa85a902fe327c0d384ab089225c408f43e78f762334413877910aa21f419086610cce1e5c59c84b101460f5c433873b15d613fc26f869a80cf23344138ab113be12bc4e284b50cbe128c01187f506ee1eec3bc885510fa00043cd87970146083c359874115d61a6c5918520808b2cb402280670002326436b83e70f051b5e0e2811f16e20c7c19289b5075e0e1c12c895c87cf13bc00088cd0dae1e2a033c9dd008b00045968377008a019c3c187b5038a047c4da80bd07ce13dc4c1838706122a6448783ad12c22fac0fa82b313c90f9e4da80e5038a047c3da870513be12bc2a58547138a12d400f865f01620ff4288842d0f6623744a48cdb1bf5019e0228b2d00ce0dc400084f709e20f9c3c587c9038a047c0208983064e0e1c54c890f069a0eb41118c0287cf23841c38a9917ce23d41f381c5023e0eb44b0890f056622ee00f85d183ea27921f3cbe701ca2a64111838711ea0004193834d07ce0c243c387850f3229b45f5890f0412083c45d80c9094a2dd43c88569079e19a43c9867f00c6174413c851119f5238627884f711c2260e0e28b3d136a047c4ae8beb0642083c4c1838b163a12c44b8856918b21a4c33449838642083c5f581c5167a26d408f896112e2197c6668b1c92e327ac25880550ad21b0433489678cfe1b724aec667061a0c3c4f584b107ae1abc36086d500aa021c4a2cb1f18b1238627780010daf1e1c528836902aa100e6eb8d8c80cf0114596870512ba1b5c1c38a9917ce251403381c515620f9c20140678e0a2e44033440386122e445f584028daf000438288e10dae1e22470c045165a1c1436b8001156225745c8878513be085c10789ad095e))) (q (q (ReplayFast.packedGroup 6 0x18a423f8a150f1e1e5429d804d0aae265c16f82d7131a1e741228ab90cfe1a043c787950e692ae629d86990d3617e43168d310f2616443cc8a678a3e1cda32cc4a10cb10f6e1bb83da852f10c414b4a638b5e355a4f4c5c113d1114622884530d15196632c8b86829f19cc0a74a118bfa2ae2427c1f7109d160e33e8582852f024414b428f877e0a3a23cc46b08f1196e232865a83e319cc0f84a01878a28424f8c0091bf927b633a8dd0921b004c48649e989a227a24ebc1f713e1168633c85a0812b01a404a49d18cf2275a42bc1f710ad24460fb8910932f1e0c3c38a150f2a1e3c29d83ad132e1e741228ae30d322c6c2fc86050b261b9c01f89ec932f14ec4c6cae315951c7e23f804d142a155c4c682250f4a142c533422584261c7c112498d809a11fc3e287e9044b0b6c1d688f5142a14ec1098c3313ea258419086610cca0c3c58d8215044925ce3e0850b0ff61dfc53687971b0a28122abca150a761e543c282db075a292c4fa832112c2198434c8b1b0c0a1b9a23fc3770aae01344a8897308fe0ea416883470b2a22c45008cf092e716a43d049518b5216b43ef47498f4216dc3c2455786ee013447a83a9063e198434c862d0aad1bce03282728aaf29ec1ed447f90c222241ed409f87520eac16f82d703562632026ca1507020e1c379804d0f121ffc3d4807f8a16077c3f18be914da35fc3f5404d8de601fc02687490b520e043c587ab142a077c285838b071225441d08347103620844e389ab10522094300863b013e11fc23a8b01103e1444269855692a30e043c583471036094c4e389ab10522bd44124749809a1bcc03f85a9142a14ec4a883a1165e1d241a389a714a6271c4b98be911b6265c43589d0932f1d241a389c715fa1fdc57984a1013e2d245804973868e271c52989a70f4e1ef43dc8c251b76134c09d495184a60e2c1c48a150e920d1c4d38a53138e25441688b2f12e62fa44cb89d183be081c3cb8065140a01dc06380db141e12543b089d10e89265e3f987f70fd22bd24b9c7af0f7a2bd43dc49518a761d241a38a5316820ebc3738839814620e23a4c78317d2245446d8787126e29b452887911b1a002410d85f501421a5617a8998809b1bcc03f838b07120e0450a853b12a21e2c3d587c90a16077c53183810f9216dc16d89f51866088c3a4804d0162207c31d86010d2a20a41a0897301ca2d9c412474987020b6c61982230426206c410838b07121b2c58884dd0e920d04091899694c716dc53149518de601fc50a8951165e2ca43c28b090f49299e5f48a66965316a41d0839f16522cac05183a1042627d461980b1044618ec34a87490682039401d8107020603fc093812316ce0284615812c9657285459783a116820e2c1c48b2b0d952cbe28585070a021e9c5288aa296570e845a082131866088c5958b2f0e920d0401d812310452cbe1118b410fd22c441a080e5020e1fcc28e8b6696570da43d78b1109ba0d0408180ff02b52ca61a88339044630ca4a8c07f142a1bcc2d4838b071214ec4a8853b14c61e942858b0986d205443e28a6794da1d6400480db1045298e16d8b41075e37a44fa4951873e1e543c1878506a20da45298339029a0d9c16580a10146298a379c6f306ee1f541bb8387100620241c5838906bd1bce03f8a6706ee2ca44d387d514ce0d1c4e38377063e198458c830d04a60e241c38aeb0de608dc4a8859f1612224c14788f292a30c7c3328b2b051e23cc4a8889296570f042c08b0896530ddc18f866116321f5458f4b238b6e097a58fc377064a0e2c1c482130f9a0d7a533c3770faa0ddc1c58389131b1e543c7835e852318dc31d8447090501fe1c38381142a1e84416881500fe1f7c14887c10ff614241038d8485231f7c1c3881506ee269c44b82910fab0b7c211c1bb075d04ee0358347126e0da43ea813b1922034c0ad80a1131a13ac533429191122bac1bb84a110c212c4147c32514de0c7a03fc7a1070220b4444877f142a14ec58f87c10a160da40ef8151029a05541b3807f0142028c53184231a9901fe14782911b0a201403f8a9c963f2224430820c8dd71a6c59186ea961f06dc60e44378232046c1d184368d2706dc1bb811f086f0c7c192801f086d091e32a81f10cc21a0419884b90a41027e300865d0d2615fc04f824695eb167c3008389070e2bd2584c78f1902216257ec787134e1fca57ac4a1063e0c94332830d061e15fc11b8b3509611bb60e086ec8a1329b43bf891506ce2fa4143828d100a074c54e807d0a1118be34c862f07512b8e33f86810e691bae34c869b0c0a1cda112cde90396089435986ea8e6b197c39a4ad796a20e8c5758bd516ad29fe5368a7f01b6036400d4a7f94da29fa569c18300fa2012281c5031a15053e0f8814f066110de4338c3d150610da1edc3a907560b7c16b83da910f142c4434ac58a022c2a46cc017001e2df2326c7ed11b21932555c5071bad2a5e2fa8ada952314045514a89831a1b9a541c1af170512ce2b484b294ff05f40c1815100fa006a0fdc1fb047129ee1df83c50add29be011886694cb2e6418f8b550649298e16d8ba119660ebc1c586e68a1314240c141098212052c06b4a5f8b860bbc66280a09373133c4dc48f787de23da520c06502811bd62b083e109420c9c3348a5f158a336c18686d90dea08da04ec65d1482) (ReplayFast.packedGroup 6 0x276028820f1a7d011e1f081f7013a1bd2014c0470051022e52889151b19001600280b1019a2c3c04540cd819a360a058c0cd000a1a341cf838b07120e04095882d103620840fb8045029e1a4c21b853b07420e8c20a80e5023e2b8c0588829031a07c45a7418d819a0e04416838b0712053c1d180051042206c5a8821317aa30246e240cd819a0634045818d0cd6001450a80cd070e0e2c1c48b2d0396053c1d083a30232047c07281fd0fc61ea45f48a6d0fd601f44a389930a161d9c1b38369122a0a1c0a68adb03a602842fa818305ea00aa0fec53b0c5207c40fe8a6d14a222c45a08ae30162357c3de41fd8fde1fdc571859f016107c6122834081631804580863b01621cda0a7c0050cd62cb40a741cb800a063408a8b2d07120e2c1c3839f06a2072c40487c715ae0cb20e5cb2d0b520cec072843702320e945a0418d83ee033450a87c1039606343ef82db075a1f7c16d8005031a27d408b81f110ae20520f8c0050fbe0b6c6198223073e04541a88338831b07dc0668005022a28543e088db17d20d9c0c681cb8ff624545f4877f0f2e29b42848a5105ea201469c802a831b0e1c40a888910c21dfc1cf87df06a2084c19c8d0105960c8412480a1061a0c3c00e80a316a503360028b0f000a03343358b2d036e303c1c58377029f0cb418f8661163103361bb8005036e0eac1c58005036e303c430888906ee0ebc16f835e813f0efc1e285a90ae5022e59680050cd61bb447a8a150a762b8c375407f899a0fb2002c1f7000901365fd841a800b01fc026800514521a0c1b8862e800b013450a853b031a01fc47a80050112022c16b8b13181e18140e5881b0d3218dc3748af30aad001650a804d00fe033404f853b031a08941848857029e07f454c822311ea07c41b8881b10520dcc16f8005032a03dc34d8655104a19742fc862d0b2230dc2b74373942a013403f80cd013e14ec0c6830910ae053c0f88371105207f454c822311ea0eb428e865b1bd218ec2fc848f0b2616441ef8405103d07c647a83a907560b7c28e86e6829f180456a81f10caa12e42888825099e053a04fc04d142a14ec04f818d00fe20243ff86830e6907f60268a150a760634112807f0f921a0c3e98b130d362d3c1b940cd80fe1e2c341804d142a14ec0c6899680ff28540c6847f0b5207f450a850b019a077c03f804d044a14ec47a840105be0b5c184885715320394111840d0a3e2fa4536840f077a00140ca80f70d3619543d8865d0bf21804316856f0ec20f3c2c887448a3f088c42b851f032a03dc34d86550fe619742fc86010c5a1fdc2c8829d0add147e3f48857061223d4002440d8f8a2fa45368d7f0eb110060268a150a76063403f81fd11ea0eb428e8401011218140e586990c6e18ec37486ef0cfe1a0422386d10e5a13fc5c744018c52013450a853b031a027c11286bd00fe147447a80cd03be0e7c32d8de90c7617e442b8a9901ca088c206840117d229b420783c90b261d82207c1df00be036c10d893d081d10063fb848f0b2616441ef87ed053a1002206c7c50fb60d2c5f48a6d0b16164c3ac85cb081a32ea0feca15031a11fc2d4807f142a01340c682251532215c184853b03fa0b7c16b82230f4a1ebc3da8005032a03dc34d86550f7219742fc86010c5a1ef42b78591079e1eca0fec07f142a01340c682250f4a2a6411187af0f6a14ec1d6851d15e61a3c29d86bd0f7a14743da865b1bd218ec2fc8593091e0f7c1f487b3079e1002066c18d044a1e1403f8a15009a11fc29d85a90612215c54c82230a3e0b7c16b80cd032a03dc34d86550f3219742fc86010c5a1e742b78591079e1e4a066c5a90f1e1e54002c08d0da61b3c37b87470db203342d38239000a07d40fe80fb0aea36ca28fc07f142a01340c6822508fe1e1454c82230b521e3c3ca853b075a2bcc28e86bd0f3a147c347c0890c0a072c34c86370dd2155e3408b7a8a3f1e5432d8de90c7617e42c585930b820f7c202879280ff285404f818d0f5201fc3c44225831a0134112851f169620b228fc18d142a0134112847e8a3b062458d8661066111fe4b987a0848f3614569419186ee231a0c7c191031e255c198418d809a23d41bb809f009a231c40183da82cf0f542f28bc6819b18041238aca813f059c04f855708fe285429d804d073e1c7c6a583711452063416f82d70a3a20a4066882514ce1a3a28ec81b104226320c6c04d075a059c38f83711036208450a839f1a96027c2ab847f0a761af441480cd104a1a3c28f851d031a022430281cb0c7618dc34c86e9088e259a0c6c18d12a11a3e1228d730ca903361228347020e270448580cc831b0634347865b0c75254612283470d3217e44c8848e82cf2854026809f08fe155c4b983470b52254451f8207126e2a2428588db02cd2a2664087bc947f0d1c4e387f692a323d429d8601147e26320b3c9c70ef602840b38a048d7b23d43008acb0c7618dc51f86550cfe1a0422380b5031a1af238fc47f009a285429d83a905ae23d41b98d3c8aaf1c7c2ab847f142a14ec0268951169e08962db822492a30ea465982d70fa61f241b986830d351c7e2ab882d16961f7a2abc62912a21c7a23fc62908fd027e50a853b009a155c04f878b0d06265e3ca873596261a6c1b8837387560ea40598a88813f155c3c58373009a027a2abc7a10b52)) (q (ReplayFast.packedGroup 6 0x209c46d879714a2028c48a840f023231944c380e500f20b0c15f8425113a331c44d4639864e250443e85f28c5f0cec1a0835104d6099c32945f3808a0c7c31783ae8513250440785f307060e1431680e9118e0ddc3dd87f5121e1de41b38369051a0a1c1448155029a054463280a1085e028c00e8a928b0b307c02585848c5f0c2c15a840f1926047a316c8c7074604622f9c82706f6203a2f3c4810a95164e31d85490bf229da2c5c4750c79161654585248b070d443a545758bba0b343114521894612ba28ec6450d451426298859c8973023437f86cf0e861ae4361811f15ee12e42928281183e000c02a44b98d9e1d0c57b811f165a14942a48c1f11ba0084258865f0cc6330a248c87d091f071459e42fd89ee2652175c3cf11b90a5e48a8cfc83a7124417e81d280f301e4248877914da0bf417585f317d2266414b8832884f11a41fd442583e20d4419d4413832e01ca207c18b16b10fe62c2857f07f20f8a1fdc467182621e21e0c6a50a2214bc5b380a101ca2fba1c5c6a50d4614bc4ea43898cde304a1c0c4eb11d90b8e2fc86a885b31aa44b288ec851f17745f2428581120b0c31c863707f6120a12ac28511cd072e3e187bb0f7e1ef462d87b8821b02bc08f404f94de0c92022c0450cd62854002804f021a23340b5c38b1055013e027810d82d6094c12a8005036e0eac1d7811f071202bc171810d0e0505ae12a80450cd62854002816b03960a3c46687ab016220aa147c255036e26f41d58b2d104229943e441cb822a072c3f283810756221c3d341cb937a1f920b5c25502d6249c192416b84aa01143358a15000a05ac5b781ca82d709540db83ab075e047c057828f0be21a2c277816b06d10a3e0028885163d09561bb80450cd62854002839f009e352c106c92b0a160dc455f882a809f0834022866b142a00140e5804f0f7e1fe412a891516d509563df822b86d2089e536814d02a2006c0ddc009082634aa027c1bb0f4e142c6ba8d2d009d06ee2f882f70d1634840dd420d84a601143358a15129e35d4345885b1a3d053e53687e2825729b43b0410d851e1a72023c005091e14240a7810d041a0dc4023850b157e34b434587e5009f24545594047821a123c0a78005008e04ac284804f041a072c1b887a70f5617c417b8aab0376103c10d82d907ba28d2106c7bf0ff2077c285837114fe20aa0e5c7dd0f8a02c43d2414f86ee043646380470a120014247881309721ea4497840f100d013e2478509009e278c00288130f5224bc39c404f891e011433585b111ea001429d810d0972013c0a786990caa198432e867f0d020cc41978215032a08ac367808d0e861d342908583084a179c53d414f808a19ac29d81cb0d360ddc0a741cb808a19ac2d8810d11ea0014330865d0cfe0cc419782150456089c30587570eaa1b4c0d580f3075a001c12a83bf0ae5053e02285b1021a23d40028ba1075606ac367808d0d961d0c3aa860b084e10a42b18521042a053a027c0450cd6013c1e08ac6829f2f442c140478a1204ac2478047041a053c20782d9092624bc3d281cb0f4d103e0228401879e34cc2f083bd8d1613bc25a41bb9556273c3458d751521053e02280050cd60ddc490831f07520eac6d28c7b042e19840dd81ab029e1a6415b8d88841b0e7c1098921186a083416c892f1a961e9c2f88b2f0d150b663d980b10fd9083602285b1000a14740a7c49309a60ea41d582d1034e24b42ae85010a2219542fc82d90c9d011e095848f000a142447a814f0fba08340238c811145011e24780050f7e1f741a3885d008a23d429d866b008e01ac49280e5020e22542508b6715c6103c5a44047808a16642bb80050fba0d1c247840107da011c4dc8894841b00143ee88f506ee0ea41d5831f037606ac6408661077a228a0a7c85d16e608340a7882a8a130014247879f0a121e0c2858abf0f0d1426284848e82770044004879082570e1c2478005027604ac40984b90f52142c6ba8d2d0bde155e48a8ada89730014409837718f6201c2498803101208343e385c312021f8a09dc0050702123c09d882b014a0e2e3d5850b157e1f9209dc48f097200141c5813b0aae00140a7c7bf0a1615d209dc00506ee04ec0a783250426249c2f88a5115562b14345413b82be134c42e8885041a1f741a387f914a604ea1c5c005091e0e2c597851f0aeb1efc3fc81df14fd155e597851f9a5a1a2c2f88ab3122a1e9a28ec21318ee12142b883cf0bc235d43d9438b86ee0e241c58c7b064a21a4423877104260d7c41c87d0897300141c0848f0f161e7c25c87830a1300143cf837718f61e4c24987950f1e08343c285c312021e1a25ccd75122a17bc6c6850b1a59123e022866b142912161098c770ae510161978331046a08cc4f2416b828605aa066c549086a1212022c405000a22a4346839f03ee03340224405800a22a4202868d073e07dc0228493064a084c3ef81cb0ff511fe2f88a5115561a2c51c8a9c886f145c5fe440f8c0e1a62206c7f714da05a43b0440583ee1a341cf8363000a22a40668c7b10e9032e06581188803001443943c591c613b21decacb19b622fa1b9ca51122a2a72165c5670af9092633b8a20844b07dc1b141fd844633220e9c5f30ca5072e2e18900831b00d41e3414f89a60d1c03589a7138e23da066c3770ff61f04058c5f11ae9) (q (ReplayFast.packedGroup 6 0x9a615983a8812b1b3c04a88a900860a2444b84a103ee0e7c08a86a50a2209a4452842504fa225a134c897094207dc2b085970da1025602186cf0512045444b8373113e135c48f83ef0efe0e7c08a86a50d46186c30989b5135e039443a826b06760d041a88269012a108405084890a662a721b9c6cf112e0dcc5b787de8da31a9435185110bf21b421b9c77f07160c0c5398cb10cb60dca373c4750c691b4625e8aef0afd1b3e367855312821916322889c8d9f154c4a089dd0d2b13bc55f87f48d2724d405044ff89fe203a32dc497133d01fe265807f098d1916021885510fa0cb2316c8c7101d17ce4378c350fb1154e0e2839c89ff34ec448447f902634ec44a441386120c2c3ff42898512225a1d2c8c710250e7602183aa865b0ea416b83ab035e0cb21b2c06908390a2669d881482d7028c02a4043808a0454021878102d612dc250828906ca205c1bb83710f861ff441783a5122a1fc45288797095e12c44f58cfd09de0f2c43b848b08c10a26022804306ca205c1448413008a010c456816b073a06dc23f439d808a010c1b2881702d612dc08a87c3073a0e9648a836906ce176c6608cfd068217d45f2436582d603c4316416b8086011444c816b074a0ddc1b887c30ffa20bc528891506c90e960218045064e223414484130d120e9402280430512228427f81a7063e31ec1858877105e133449885db052d13fe0228043111a17ca144c045008622341444413808601144508043008a0c9c4468d75074b1f0c0db85f2873b233c4174289838a17ca0b5c043008a21943c0888d102e0dec417862d061205ac4508c990f861ff45f5864482d70114021837b105e231c1bb836906ce1f0c3fe828d1aea01e60aa804f8bea33f2021c04503ee0e7c08a80430942104c14481b7038a0e8c1d2832700f20c7c332830b13ba2cb434e8b39009e1c4c39d839d09fe0abc16182bf09be2d9c072833b06820d441228553104e05ac41485578b3e15fa2a9c1c5073e0454351828f0c460fe62ee836680f30e9414481c5036e010c1cf87c1113e1a94351852f1b0612dc08a8be9022201e21d2c289074a0e8c0e281c1036e010c0fb84a1082601141fc831f06120c2c40488030f52203c4c38d750d3a2ce42a985e1009e1ccc14243f985120e8c46388148513010c1cf828907420ddc1b88119138a039407884ef07f2155c4958415157e20ac567868a8aaf04542ab80fc8bb317e435145578c52147a1fcc9c509de0dc41bb87a90fc61ffc345829f0bea155a144c04308fe0a221b7c52f14e612dc212833b068209ac1f788a306a209a411182410c4610cc2ee85d906de35d40ad800b07ba0fe44e888728c5f12840fb86a50a2212f4072839f022a0a3c31785290cb518be08a839f094207dc3528511097a039414786a30c2618bc32dc8cd104d18be530833b068209ac1c5835104ce2acc547428f8d4a2984147858589d60da2147c33b06a20d04133826b0d46184c147862f0b0a11446324585951e0e2a147c5f1051e0d9a2a9c80f1026247c4088767101207dc2508413008a1a8c1c585f9014616642b0857f119a36f223fc8c70be6119c234838884d70cec1a0826b06a10fe620e8553083d01e625b8115084a0cec1a08351048201e21b9c9af10e901e61b380790bba188a144cd830086046407288c7102a12dc1cf811506760d441a08241084a01e43fd8a510d2903f61b3833b06a20d0412086bd051e1a8a03cc36906ce1a9435184eb03460a3c23f85368087045402183a300f22504463831f101a0c2c4128a730d460d9c1b485dd1982319c1a08aab17c901e60228043074a0e8c0e281c1035e07dc42a887d063e1994333830906160c3418784b11672261c1928023009e0b0c15f86b50d761ccc36c872301fa046c1fc889b123e22742b6828480870e7c08a804300f20dc409687f3104a29b45f487b102320394144880d14a2196c48a8da085132fa453687b1003a002442888790c8901e60218879118e17ca021c04503ee0e7c08a807905120e841bb83710b0a103c08f8119165a2bdc59e80e50d1e010c3ff84151056164c240898705860afc19d834106a20914663882880871a3c08c80e5081e0dcc08a80430f521efc3d3842506760d0424e8a6114a224dc31187bd04c6099c3548d970b3e180c29a8aa30bc2028403d82ac80871a3c2848115023203941158be903ee0d9c1b4814d00860abc16182bf044e0a3435e8c330d251af61b3828d084a1a5631186a28d272b6c3b387c70bea02844a38694844f1f8c2128cc70fed010e1b48b3d081e261c55b8043044d08ae40987f9084a12745b5822a8d1f18a435286a30a2214c430985471566240a1b9c115102a1f043fd882d14da0dcc5f488050bea2be432dc42506760d0424e82671a55161603c828906e20ddc1d0804512820e0c1c284910cb6243c08f8af70426007c34786930d7a105441585930b0a120446e46bd870a0e0c11383688d271a4c3df4227922a089c349c58511ba12042d48592844f1fe43ee8b6b044d1a3e31483fd0d4a1a8c27785310c262acc345465b82321fec1b8882d06ee1f045f48a6d100a0074430877f0c8b0c241c1836906ce053414380a10146279410783208c731a8c55f861319710a2603c88c7167a17ca03cc045128207dc1cf811510fa1de414483270c720ddc1b887bb0fea) (ReplayFast.packedGroup 6 0x22341cf81150042094c1a88503102e0804021804500fe02541bb87c30ffa22b40108b2510ca223445080b11156084c61a85a9173e217c16d832110ce1ccc5418bb705210086022807f012a0dc441787fd06ee1f0c3c087e10f2e013c0e28045012a01fc1bb87fd06e220bc3f087c30f021e5c02788ad136a0bd40518865111a010c1d6811f0042232c2f085f1115616a464f8d3305ae29c436783d70381008643282090642199c36b80210961013e17a87c300ee29b4450897903c605fc4df81510eb6086c6958993009d039e10b8c6c80ff02541cf807f1a9601fc04a80e7038a06bc495850b1556083414f868b0bc20dc41d381a7082a2a94294858b0ab5039e03f809501fa06dc1b880e683a714cc62b41cb84820d02073c04310be0254022881b104210544138119075a1bb408f82d701cd07061078970836f24ac2858aab053e0dc45398aa481fb02541b8809500fe083449580fd064e209c4158abf023213bc4ef84af1776111408f40fd80fe025407e81c5036e25040d740fd80fe025407e81b712820dc402183ad05ae1bb41e687fe836f025402183710ffe209420989d8835f0dc441340fd812a0dc403f80951256083440d88210ffe209c41584130a062afc5f584ef07f901fe04a8369036e01fc56e81cb0a7101fe0db81c5034e01fc530839f022a2fa448a81af0c5203f44a087f514da29443cb883318ca01dc28685f5065a060c2f9848b133906be03f8915036e071453082eb0c6629440d7868a836f01fc04a836914c2010c1cf8115036e14e449b8a510382142442f81cb06ee1eec3d283ad136a0b44072833b068207c413186230d520b640d180a112ca21fc03d8daa83972aac53986a510fe0e020e0c93706d21a9427581a30702028443f80d504d6074a0dbc07f073e04540db8629038224dc57c86bc8383010c03f81b7022a0e7c022862901fa12dc4a0885f064e0d4c3fa87ef03ee0eb437689b505ae039425c8341032a088c2a48631044d03f61b48cc101f906de03f891514c20c9c1cf81150556044452881af157e2be411541af89de14345b489df04122832088c91502be1fe428f86a30a1a184c553407f808a044404a804304b201fc0db81af038207141d387af0f6a1ea41c58d3b12220c2411a8491039501fe12c809500fe120c1bb8043075a0b5c37683cd0f51120e03f809504b214e408885090be21a2c27783770f5e1ed43d487bb0ce20c245f5848307f914261bb87be80ff096404a804300fe0eb437682d706ee0e2e3d787b50f52215c1848911121e2fac2e8407f812a096402183770f521efc03f885684b3044404a804304b206bc0e081c5074e0e2c407885510fa34ec1848503121e1fd444887d9041214244ed8a45113a1246542862e8717025412c8111008606bc0e081c5074e35d42f084250c661b441c584908da302541d381c5038206bc02187e3071716a453d838a8c672dac175462f8b520e2a23fc28d0c26177a175c62f0fe90966088839f022a0d341a98043008a0eb412c862910be1bb416b82eb08fe200c40488af023e0464248880f01cf1b3c0738195183e15243198c9f14e200841f3c20f07cd1b3e57b86c90d9612e435f8b11135e18e600f80548923142c2128aab053e2b6a23fca6d0086044442f83cd0a1635d4555829f0bc2109400b800f0e32215c08f890f1a6603b464443cd8086124442b811f1222243c59688ba85d7010c3f1847f0f89096602183ad04b2204c42e88850799096631c8043075a02c455f84ef023e12d44b082eb13be0084407825907f90bae25a811f171e010c24888571222243c28180ed0566007c17543cd90ae047c488850301da25841e646398c5e1f8c31c864593c61f1231cc49104a6010c1d68119023e03b44b088bf05662442317cd75084a0aaa03fc0e501e21ee462d807e8aa7154c351438b8c7a19c46998c9f167e0e2a2a9c07d052a0b341524503861207dc24184ff8422243a241c043164a2e1223fc911121e088c1048704884b14a428143c1807e132c3bb407f8a5601fa1c5c9cb07ae120c1978bd10e610dbe1b382cd0d510aae5b58ab30bd21fe2088c0951bee044404a839f022a0dc41a8882d0556225c1b7881512aa0cea155c1110fbe1fec0218941113e0aac31c88a88557071442f4111812a0e7c08a837706e21f043fd882d0556225c088836f808634ea196ca6d0659044640a88db17d218e408880fc855729b43bf8509055617d4196c79717d20bd4695842e855729b43bf8a9d02d20aac21d428f950a327a144c531098d016e02d821b006d0256022809510ca22340218b6f0fc20a2419688aa8513011404a855304fb228463d88770926170c48087fc812b154c1c58645084a025414481f7051e0e2c53086a50d4614441e080a306de09f41cec8cd10550dbe02183a9073a31ec1c482d7035e2b2213ec51109420e7c08a827d06dd109604a828903ee0a3c25085990ac21b421c5c629051e154c3178288851f1b3c021887910a20a3c1968894851f1b3c2a988910eee0a241c580a310a20e7c08a831f064a23345b78217104a1b5c570828e85131b3c02184251a76200c4048289065a11fa144c0950d9e28dc1448043084a34ec3b3839f022a0d34351891f071617e440889af0b321584403857f16de088c50587c6884b1b3c1b9c8c710190a262a9804309fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5439c41a1957a0c1445188b115ee06843ce82d50f7a01fc64f83d5081a07740c1868b0e72084c1e9440d83421e7418288b105aa1ef403f877b107e233453888290fee0824109840d140a11fc3ed43d38fee1f6c15189888343229c18288b105aa1ef41e9868b034217845ae87da87a7229c34587f7053e17d462585310d490b5618288b1035a229c55a826b105106f635c873711d106b627c81f7060a228c47d83d7136621c44e2889302ce2bdc4f38ab11102216416a879d09a20f4c0d681bd0e6a30a42a0863b0d3218d415a846287a707dc18288a3110221642a585470902144428d8c290d320f4c392881085ab13e40fb84af0cce279c55881b913be019c0738af30bfa322c34c41b788f6321c46b851709f6152416a81ad185206dc31d41299b2604a44fc447f922623920b6c69d01bb008c192407f860a228c45284b90fee01fc3ed80dd0f7a11fc3bd812b081a1e74010883f0dfe140a06ec6f300ff1fdc03f87bd01ba3264613883e80ff01fc45387f702da06843ce812b171a18ba0d0c8930ef6008441f888f154220420b6c07f0fee1dec0b6879d004220fc17981a10dea0eda0d0c79d004220fc17988a710520c2c19082090d160a7c2a985f501be312c2988cac82db036c28f8b8d107d01fe0fb830511462bdc3fb853b1102216434683630e5e01fc28b889302da260c2e7854b09f21ef439c82130fb6068440883090c662e343ce4633823e2a1431e8635015e30a20d0c7db03ee14ec50a8af7060a228c440885906860684414830b162618cc3ce811f150a2b3405789d28c67041c06c80db0c651ce6440885915f6370c4d845cf83ee14ec3468363060a228c397816d130601fc28b8893142a2bdc4408859090214f461489e7096a2ac425786990cce173c4148b1315521ae439bc0e715f5173e440885906a60f5c1e988111a22173c18f43d3921e0f4c5b045cf90b203744ef815f0ddd05b60fb807f0a7e12bc33385cf063e277c0dc8ab10a76285442c816d06a61bba398c0e70e1505b62e781c303ee0c14451807f0a7e12d42a0872f0a76285457b888110b220a40b68b1313a62b3431d844b1421173e3ce81f700fe14fc2578667034e14ec34683630fee2aec39b407f8e5e07dc29d868d06c6229418288a315ee1fdc440885916761cc40d387350112070c24084090f3a2b3431d85cf0e5201fc39bc99b0fb51cd66148697036e279c2a1c5430c751cc618288a3114a07dc59d872f0a761a341b18af7110221642a3854909f212043de877518521a5c341867f181620a43948397102201fc0d087da8e5f07dc18288a315ee1fdc4408859162a146c4148b3b0d7a1ef4095879d03622d6c5bc869b12ae19fc190871f81ce1ca235ec4f90d791c4e61481b70c6d1c162688a1e8dff037437a814d10f60eda37ac16f044d04ae06c80db025518361ba831c860b18343ed830508ff2bfc4144305860a349437a8915189617bc677430588fe20fc37a877b1a8a0c1439746f58f7a1834379cc830fb51bae48788108c1b11fc41f853b0ef60c0437988710b86183441486eb0fee2afc2f88cd90cb6192c49b82cb0c4d1bae3bd847f107e0c04379887111aa1bac1db460d8de621c42e1847f107e183418083750f7a1fdc55f85f109de1414286864b189617746b582a68de71fdc6798abe8ddf039c51946ed86920eca375c47f107e0d242e183010a761bac0f787f7157e17c4282850d0c96185462546eb8ef611fc41f860d0602222c3de83750fee20a42f8865b12720282306c60d0dd3231c408460d88fe20fc2c5c3430a6f0c041d9449d9116089c143817105510d86185836088ff14ec24e81f706ee0dc43de88290fee17c450a88a7157e1414286847f189512761cf853b03ee12743468362893b229c24e80210f39127646388110a7637ec2c583690d4a245429b8107134e12722c5c8811052162c1d781b31a06250c42c8c708b1720a44a182091bf61ba4463881105a2084c3ed87f70b161832374c88110b2233441486d70f3a37ec06c80db0ec229b43fb46d7864a071408c811f07560ebc0c980af003e25d2206c7f700fa020448a840c8da31a0c4754537834614da0f7c093013607ba367c0ed0352046235ec1ad0a8d18ce48587608c63084c3ed462f9052233441f460d868e17cc3b0829500be02a22f9c347047a17463798cd68b170d1c07f892919ad147e48e817b025514260aa840c8a07089c0bf44b98c5222c2248ca6d14a22fa448a8c3e89070ea412d826103160afc6f44471897a12ec075876888b316f46354105820a04e2222c06b0b8209e2033c5a913be085c107828f07aa2ac4033441583ee130c4bd853100010f36098812309910e9e27589cc805f00bc22c83dc8717036406d89e30eb10cb60fb830b0d0619a2080c101099103ee199832f032603ea138c27108310b6616c87e685d71a0c5ce42dd8bc234aa16cc5ed13850b2e34986a503460da2112c22510890a46069836884d70d9c2ba86a284c7145c26042598bf60b2a115c28d05d20aa2113c88b050e0daa106c0210f450806218843d0bed07c62508b67097603d43b441c1897a12ec07b8ac8836f1a5c32a82b5181506be11e890c81fb0f3c2d789b0816300ec16e40958746072203fc5b104262e7c604404f832a215a022c46b1a4e1832021c5f508e10086022807f10ca) (ReplayFast.packedGroup 6 0xd8a04bc1e500260024008809702ba1d4c285868b05460eda04cc0130012004440e8363007e037c466876b0ea61b8c1e6403b807200ec2678904807f004c0088009106600fc08b80b108721ddc26889b30ee100fe004801100261d7408b80b107ba026409881330716004c00880090f9e20cc1b181170ce2000448782090ea600fc0d981c706122bdc058803d0eda1dcc262877d17d614243b884d1088a1ddc4b6807e807f00f401c83ad007e0b4413987628267004400980090f9e045c1b186711066231c3a9890f04122bdc05881310002025c01e876d070a0e8c1d083e70efa0e2c2d485090ee21344222877700fe23cc2b6860281330f74009800900221d743b280b1022e05d409981a706c6004c00480110f9e00f401c821f01320eb416881ad04e5026608b821f016205d409981a706c619c40098009002220cc3e780010132025c047803d00720dec1f38a190efa0da41b3891502e605c414685a9087e17d41838209139209e457b82d10a12164c3b8847508221182183c90f06c5087e08b8175034e0d8c33880130012004441987cf0002026404b808f0ec600fc1bd8a1907ce0c1c009800906ce245410f828d139210fa1f3cabf0d1e1414499403f86c600fc01e8a3d10be1dec5ee877c82eb1d941f38099012e023c0ba81830102147450c86db14a210fa0bac099012e023c282850d087e147450c899302ea0db228ec0130022002446687ce898b00f401c8abf148a0bdc282843f04ee147451543e7835a0d8a1eec363035a1d941b18117038a0f364f18762838b00f401c88f8822f0d8c18483cd002604ec0588009002220cc08b84db07e207121e0c76d0ddd07161b1811f121e007c08c80e90eda07142888c5913c60f9a0e2c03b0781045e009813b07ba045c0048011106607143b581c3034e0d8c33880b1007a00e4487820909b6173c48884c50ec618c42a982768c630d8c3b687730b8201fc5f584048b9f0d8c193832b0b9e16a43be83b7076a0c041a745cf8b9e0d8c1938763069e268c12f45cf876e154e1798764898b0d8c3b6877304222a6a1eec3630ce202c4198833309b6004c0048011106604ec0e181b1057e0fc43b986c90d7e0d8c08d890f042618e21e6c0b1096e135a137c3e50e4208e208ec1c3023902c60588a550eed02c64e28013016204ec0048011106629543bb8363109203c44db416f81da06c408c40b1802600240088833007200ec0588139027e038457b816f09de09bc1c5c36300260e2a0b7c039007602c409c813f007e27141e687768163004c0088009106600fc01c803b034e02c42a3854b0a2211d42628777144e0f2c20d83cf0ee102c60b780b106c6004c008800910660c9c27784f909e21d740ee834b04df0d8c00980110012023c01f8039121e08243a98abf0efa14243b8890704de27241ee849f083514263b68773079e34cc5ba80e7161905be1b180130022002407088c702de07743e783691a8d0d8e530876683430084023412b811e0024555868b055a142c041407f834201fc44d812b107e14241b1451f83d612420d0c1a1025620fc1b183450dd106862e7807f11360d8c095883f03d6147c3ed81a10abe1a2c23a85e1114a16c42a98871150e228c317cb650c79068603f889b025620fc28f87db06c61dec28587bd04260dd43fb882903421baa2e7c36300fe226c26984cf10e2224c452851f0fb635a42a9c68b0bc2084c531451f86c604ac41f834900fe226c284c1eb076912461a483b488ff1a8c352847f14260d9a23fc01507020da2095c91d02561ef41bb847e82571fdc1b1807f1136077c285812b030605f4040807d0a1111fe3fb847f114617c4691868a88ff24741b18115008e229c314826a86c711fc2488363157e1fda1b1c07f11361e74010883f114a0d8c0fb888110b2228c458868b0bc229c464f8213042e083c1ea85690fb61fdc1a18aab1022312c18488c709ba29cc45384b908c6279c5588af30bfa1cdc273c699056a0bac2eb86fd050112e625586690cfe2b8c460816314f1124623f868b0bda1fda23fc07f1136220442c84ef0a0e140462585cd08c7277c25a85211562085c4614363914a0d8c3ed840d842632721e9c569095619a21b1c79d004220fc1b182f30fed0d8e3ce8021076620fa16ac06b020e1c144fc8d928343212c49b8d9280ff0d8c16a81a10f3a01fc27787f713be309c3184305868a0ed216ac07f107e0ddc1b887f70f7a20a42868490835b082448741a186c622941e9807f05aa13bc4ef8209034211743fb82ad05e618c20d0c07f09de277c18d83051146220442c88b100ce17340d08c4b0f7a139c0d688a687a71a2403f43639a4601fa16ac021107d068603f850d0a0a312c2e684ef060a228c4408859114a277c18d806680ff01fc452410d80ca335a03fc305114622c403f84f702cd01fe18288b1114606841e9820f042e2bdc440885900fe327c5ba8bd880ff0b543de81f70a761a341b182090fee084c3ed82f31392083c10b8305116201fc451888110b20f3c2b6856910e2118c2f68c4b122a20a4196810d09421e74206889288c70b543de81f70a761a341b183051162228c44088590ef62efc153879704fe20a43418b13162a0c645568d48821b07dc3418b13162a0c640de8acd03860432206c1dd069201ac268814087a70c144518af71362)) (q (ReplayFast.packedGroup 6 0x6400b800f0e310006233816103ee1a544348001037e1e54247851f106d06fe268842680031a5443481f71112119c0b0851f106e123c3ca806b0a3a000423584650aa60c1c44285a90c6a1fbc2f0815d08d22cf40df87b51a56241c12283fa8aa711ac23282d11a120c1c442451f88ce05843f782f30c59119e28e869510d20574234846703ee154c28f88370c3e2c64404865f02e612ec37988788a3f173c28f462186020eda2e7c2c50c42208455a87b48a3f147c40485cf01321fba2e7c5cf03ca1ed446383750fde24dc41046f3848a02c22a9c88908d2119c2a9838910f1154e34a8869111a14742a946959112119c23285af079e0ffa316ca2d16791476444856103ee166428e461f870e23d228ec46708d615f2124c5ed0a3908961c882488003089401081f70002011c3d1460d85ea0b9c05045098cb629742844605868e16f607f833a8a07079c52044e786861632174c34913fd0a661748619053205342814463876607543084101848a04021bfc2d707060eb2162c34305890cf60ba85de851f05c418085e902ea192a0f7c3970c0a280c48841b5823e046c0da89e4835734dc4a9823901d22cca0bdc30b0c1905ae2b081f702d60d7c1be8c85075105ae1bf81ab075505860fb8161107a008450a879b11421c843ec817b02d607bc31683470672337c35185bd02e507be2f887f482d7058439087d902f620f41bb83710f76209c0b587f482f720f4010879b0d1613bc4e2889103de0ddc1b887bb104e05ec3fa41ef907a00843cd831f0612269c407417b94da1414286817b13b6086c419416b8bda17d448a8c6482c305843ec889f02d622742db8c9502c2084c3ec416b8d2a1f620b0c16b0602058439a880e833b05cc008833d00822b82087c10f033a0eda0b0c30110aa21f448782090fea2afc2f884ef054e118c25a89e704fe158c1e7856d02c221ba0b5c89f0e5e2274379880f02d6203c44f88a10c5a215443e81ef095e198c4f38ab1121e0c240fb85a9150a083c23180e70bfa139c57941ef921e0c240fb885510fa13bc34585a917d6083c14787f507aa15a42f685f509721374632416b82d62a84448416b921e082412981150d461a9429a85310c4e05ac1db861f03de31944e487f482d70c2442a887d076e069c542890f17d6047c08c8d33041e03c407488910d5e11bc360816a8de71bcc39ac34307650b161b38369076a0ecc0cdc2c503351cbe3cd87210fb21bb6376862703aa1242392c3490a6d1c8644f8253152a1c161098c948d2b084c34a89de8dff13bc55f46f584263572098c13106cd1bce17987f48ddf0d2419f862685d707dc17546eb87621ba61b4814d0c4d11160b98c7e845f0d1c0b98444844327c408180a0815f08bc18481f7066628f40c982211aa60ad40578d6485ab0ed41d981d50c31002600482d48253002409446e380121bd236dc0091a8911be004846e893b002424e45038012140a115c00904550b2e00482ca844f0024113412f801204ba0c6c00903191a4e00486928d4f002452f469d80122832347c009104518e60048d928c6700246c5446180121182318c009140d189e00488de833700240cd462380122352310c009111d1876004888a8547002415142ef80120bba0acc00902b11866004887a878f00241e346178012245a21dc00908750ba600482e8885f002421746118012202a2f5c0091309173e00487b68b9300243cb40a1801202822e3c2c70499053e0a787fe8b8b20043d48d19102515de28d8b1b0a8d0d962e1849706c915d630d86a6801300243bf44598aee15d203fc45900fd17064fd807e84d715dc13545bf99ea01fa222c44500fd16f62bb8ade8493092403f45bb991e01fa2c8c97d00fd163e675807e8b1b271c03f406180c201fa2c4cc7900fd161e2bb8d0e8aa730b403f451d943601fa284ca2f00fd1316628807e88c3360403f443f984601fa212c9e900fd0fbe67b807e87db17ac03f43e9929201fa1f3c59100fd0f7665f807e879b31d403f43c1988e01fa1c5c97700fd0d8e634807e869f16ec03f4307923e01fa151c88300fd09e648d807e8487090c03f42518b0e01fa11fc23f00fd09161f4807e843f186403f41c58c4201fa0bec61d00fd05d6308807e82e7091403f41718b7e01fa0aec5c100fd04ee2bb85c8826716f403f41318aee0942095c5770c45037e2c6807e8163163c03f40978b1201fa047c61700fd00fe2bb83ee807b15dc313403b8aee171a01cc5770b89004e2bb83ec802322f403f4009807e025c01c803b007a004c00480110ea6023c5558425087d023e0d08780807b00ec01f801300120044285829f0ea500ee01c83630026002400881910eb900e604b83630ce20c2401f853b011e00f401c876d0ee6004c00480110ed602c401d890f0ea608245558083042e278c10789930ec610fc0e282f304ee1374280813b0256165455f85e10efa34c464f877107aa15a42e0807f14e619643c084b9095d02661db83b505e60d3a01dc363007e00ec008800901be1dac0f283b506920f3201dc3630076243c01f80b1012e0d4c3b581e502be0d8c285817d028629e41e0403b82be00fc518876b0ebe00ec3bb87711a660f3c2f08903144d025e1b180130012004440e80990ed6025c3ae811786ea231a04cc013001200446d840978132025c01f40b1918e) (ReplayFast.packedGroup 6 0x8ae33480f50ecd07e628b8169121e19c425b83c303f1089e49382fb126e18e41db41f98b5e085c10781f0836f0c041db81a70f0e1bfc2a341538f92206429b882a816b02d42a340298b6219c40ec816900060e5c1cc83870a2e00a40a980e38a2e12dc1e181b71592070450480e30bfa30a455484350a8a13ec0e441b78a2e12dc1e181b70392307a014c0290a2e19c40ec8169000607e40a9c15306562d9a0fcc517039a12dc1e1839707320e1c3a586c90e02089c11584bd097603d419582e5168e097c35783f703f215142a48669039213ec3b4422b8d7212a468b422787320e5c36487010d7e0e1c564826306560b94125402980060e5c1cc8387044e1b24380802905ca096a014c003072e0e6428b8671044e12dc1e18169065612f426084a900522b22113c51702b237aa014c003072e0e641c3802904c20564364870105c9076600183990a2e12dc33880f10786073425e811d066612a40ec84ff0ead076628b80f10ce2000c0e6833302d20e5c1cc811d011a1bdc4268238839b199c19484bc82d3128400185170ce22d9c4f68329065605a42cc825c81570d2405541698cba15e45e540ab83ba1baa001c4370a2e12dc33883c3116a24ec32a895701ee03d432f86810cfe17e419784bb04460b041ef857b01be11e42ca854501561b2404681c10ed21afc37b8449080e00a40288003047102ae28b867112761a0425b83c30caa19fc45a80f712ae0cbc160865f097615ec23c8545044617e41ef80df0b2a03d40b48c59080e112439483d1109a1aca053c0a70156152205ac0b50a8905a60438517096e0f0c49d865502b2197c340867f097611e41f285450e361c7436e8751089a18f430541538a2e054c0acc5170811055e1a1853b03b2189c1d9407b8232073408d407987aa1db2018ca51002a002c1b4893702b2055c06a80a119fa186419d807b0bea0d0c65b82ac804f29b40138433087a05a43ad807d0bda08aa013c69f053201e4371829714da02040bf8151029a1d6c0188473004e0ab41438453018e028203cc69f053236541138079093911de3a9863d08ee18da1ffc62b07fe1b86679868a8c5717c43fe43ff8c561f843de88450dc20ffc3fe462b8f7a211443b86e10b8618aa3dec7fd10ee1b842f482fb0f7a125c2e4882f06161dd43f085c30c96177452683208f7b1b842f486290f2a1eee3bb87e08f6f0084422471783be134c29646e18d3e2afc3fe469f8a0a1c5a315c5e90c5620bc4a187fd04120bdc15385dd0c9518ae2f4843d08661ff417b8a6d02d234ac3ad43ff96e62944417404587c215841e785a1143a27442be859b0d3e0ffc0ca82c112be18ac022410981fe036449481090141113e06d80d90eb50a0e210844f083d05161c8868306220a0c3598b9b12b21b84271837502891ed61b888c68f3b168c1f0857c82d70dc42cc816a8a3b133428e479b83b2147c0b0451d8926123c28e85750b9e05823cbc50b0d491e5617b899e8f0307640f680a08eff07941db455b8b86156a3bec48f0d491dee03482768ef31404243871288d707b40ec846a8eef22ac3bac7fd0be21bd2145c28b0bda0a9a38fc5ed152d073605681cc8003000438f41b5800206d20b5c00102d502be00080ae836f00040db44838002120a25cc001097106f600081bc8daf000436b477380022c32033c00100cd025600080948ee30004573476d80022302202c00108090f6e00083da80530004014476b80022b8a1afc00106bd1da60008c0a8ecf0004500471580021c520e4c0010391052600081488cb3000432c476580022a123b1c00113a51d860008d028ebf0004568475780022322077c00101dd1d560008b808ea700045bb41cd800207323a6c00115d51d2e0008b608e8f0004474473f80022c4239dc00117111ade00086b68dbb000436e472d80021cb2369c0010da51b2e00086ca811b000404646c980021b22394c0010e511ae600086b88e7300044f247358002261a397c00112d91c8600088dc8e331234296471383422aba231c46306091b462698695892a106a33ec7870ceb00843f34651891e133c261462d80021d0439f871d0dba187e1f182588b9f0764050451d892a07b40b040018a3a00022afc48f17551576243868a8ab7124c329400180021a544344559891e295a0dfc421083e113c0074001800222140df8abf0fdd11ae0508611043e1942232c4d303d614b20dfc13309de2e4424384930a020fec0df4001911200043e9846b08ca16dc31a85e10de915565c5871283e319f40f844058cf610120e0c67d03810a1615a8284812b062c04a418f8cee063a231c34508c5154e33c885284c719d413145038692140a080c4d10201153e33b86d080130d14004453b86860ed226ac53b09a9136e29d84da89af14ec26b450f8a76143a24dc53b0935127e29d849e82c315740b0454d8ab60582297c55902c114b62af816083d307a40b041ed83da05820ebc1d702c107660ec81608a4f149c0b045018a0205820f5c1eb02c1133e2678160899b13340b044d389a60582295c55502c1126624c8160892b12540b0449389260582294c54f02c1147e29681608a1714bc0b045078a520582247c52b02c112362468160890f141c0b04469890e05820efc1df02c1078e0f1816088cf142c0b044278a9a05820f2c1e502c10fee0ba897e837f))) (q (q (ReplayFast.packedGroup 6 0x8f429c88c6815f0fc406e87e306121fe401080470ffa092c3f287fb19321e9c5f5818f0d160b2c282850d092e2a9c21f89810b32170c05787c4831f32643d3824b0fca245415540ed81da063c28d8198849f0ddc1ed87d51ace0e141af424b81ba1ed43f1423d88ce077c34582ab0a0e063432086a0846f03743f189890c8906ae0ee849082cb059408c41459a6e0b044a980e906222fac3388baf13c6243c0fa81450c0e06aa110c8e3098d048e31b81230c6907b61e98c9e82830c545dc40dd81ba05041a181e98f8a066e20687fa831717846ae416b8942134c04988d302d5050606e81410f4e0ecc1da818b156a1f920c5c36903360d9a0a0c0dd02821e1c0c5833701ca04640d383b4831703741d983b5058e18720a0c0dd03ba0ed2093c44b088e101a091c0b70ec504462ba87810a9903760a087e70ff60c9c3f482130b622dcc0888b63049e30cc091848517b60c7465980dd031602b443382bf0e9a1cd2091c1410fce1fec0888b631866088c5b987e50cea1e1c29c88db008e1ff419c834106ce245407281070246049c3f98b670a221aa41b785dd014236a455341118cea05043f38b730fca084c49080470f4e04443fe41cb84462a040b94141828219f20dbc57d0b020b0411b41418f8a111408a87e702821f1400885610ff616641a381f706720cec11180e516ce1444171857e8283011c3fe413f82ba06da05ec5150d0202f469480b50aee0722094caf705fa0002057c927015d00263ef8009068627dc3fd40338066173c1dc405b8b9a1db2019c1ed0771002600487a1002b008442140098ff61f7c1a38015001200cc402805f043602a40eb8011002a201410d8009068e017c054812f049500ce3ef8cd7001203fc0e5812f0f8207a421c801080130054004884300220d1c02d80ff19ae01946c387c1087200ca00ac347021a005202dc347100a017c10d80a9027e04a43e08d8500fa08840a0805b0822335209fc80500be0d1c66b893f044605cc43a801107c212dc2c383470012210c66b8cd50b2a017c01984d5027e03945d6412999ae004410d822f068e017c21c8128802b005411e893f19ad063628385010a9905ae0508bfb03d21a5409f83df19c100ce01981e919ad00ce66b81f7002200cc269816b031a166412b83e104ba088c2c086650cc6159c2a9831f06ee2d2212ec257068e0bd41398209017506361a38091035e0bd40b98461174a26ec1398cf10e8a0824560416b868e05ac0b98ba5127d05ae2698875068e02440d780110252201412e8ba480670d1c2c68347006603fc04881af025220141a38141006603fc17a801101c201dc0b580c7092a095a094c2f5025105ae67f89d104123292094ccd500ea031c24a8128825b2ce459086dd0a4500d61b280350d4d00ce03281e9027d00464d383471b3620ec0088371104a0cec0818d5b0c0a1ec466b87f314a221ac03a821b025a0ab450789150d1e116c63340119ab60d1c2de87f304c20d1c086818d078e0044139833f0c1900463f9810d002209840198347015205cc0b587b9025e08840a08cd5082200e20b5c7f305ca0434008889502e6057c0b5826386ce0da41c0826282d705cc4128d9b1076214444b816b05be108c0b54011868e0bdc44b8295002109861a382ff112e0ca444a81710fe6098414b826504362e943d8429784c20b946cd883b068e181414b810d0f621ee40548a0f00fa016c110429585ca098417b8d9b10760d1c2f88605052e04343d887b901521a7414a426184320982194c7f3088a18a417f803900d6366c41d83470652335c04881af066618143d8807500b50cce507842c865318a417f803900d61dbc269841b092a335a17fc34719ae024403287f3035e335430287b084430d1c11042e59b3620ec0d088988533133c2ac42978b3231cc33683470cca0ce411185d90afd02a617380a884c7116435442618be60c0c66b42579b3620d408a8257068e26ac19d886d01ca097e54f8b6684af011c43b4129893200e2004c0090252095c6c282190ff5095e004825f10ea01ac12b81030c4e10aa004c0090f81095e1a389f90c7204da004c25f10ea002444b843900d607ac269825684bf344422289a501ca225c2c38c4884bb088c4e8425b8cba15fa12bc34707723244313412984ae090409483470206189c31c83b0825304a412b82410c720d1c086813e84af0d1c37785d0849710e43e0412982520bfc66b412982520d1c1d841d783d2075c050423f834208fc64c87bf0ff2092c155868b0a1a2da44668a511055092e48a839c847f08fc27784671af21efa11fc8ab0d160aac0fcc5070d49076624a80a0839b121c2808b68836f08fc379416984761cb20acc30901e219c425084b1143a243c08d81190046095c1fa80ad0e41054e0f5834906020eea071c1eb092102ae25480f5097900a605a81c90a8d000e0018391070e145c0ec802901c6056405587cb0f921f74113890e8157000c1c3839102d2038c0558819108205c44878841041223f43f385f1139e240434584511472238428740ab8a2e000c1c3839102d20764014867101c605641cb834902a6145c05580b5094212b41f981c081571c9405584f90f7d05663c68785036e1e7a071c003070e145c33881f907320e5c0b481d901c602d424081590c7a113431d8691039a12845b384f117d6) (ReplayFast.packedGroup 6 0x34606e87e306121fec13080010fd20c8417e8af7028e2ac4073870b06f203440a2c3910289051e3fd80dd0fc619c41848321041e085c13087e909de1a2c2f08c9f0ad212ac33480cb0cfe034635287fc81971db43968a790dca0d6c0658187028d019e06e87e30ff6278c0af830904c219c43f4851101a210c42208cef0bc20aac2d4816f0642085c1078af7193e15a403384ab0cd208d43b6872d14f21b941ad8146846b1f1400087e70ff603743f186710d0a02bc3f281230dd20abc30e83b680cf16a464f856915ee083c10b80671562279c05a8b4508ee06f415885d681a3057c06e87e306121fa406884ef0a0a2a9c0f4c5cd17d60c8410785211562066e17e876c81a3098400080dd0fc61fec3f4868b01a214c427587fd028a0e444ad40d18bc203743f183090ff6098400086710fd22a9c15585cd0b52019c19084f709e21d7c10b820f0e22327c3b683790ad229e41ad8140810b034434584ef096a02142b68d5c81a31784042c7fb010a1e9c068878703d215842cc80dd0fc619c42b882090ade0f5c1ea819b0f8a09843f48309041e08d456c84af0efa13d425c87fc846b03743f183f100021fa45f68659044608d43fc88fd036a170c4f941e9810a1e9c068826101ba0dd43f28c0104f1034600087e70dda07a2042c0010fce03743f182970a0a1a2c1008085058e24543c387e503ba0e441db8b030ff9021604280e50529021614b80010fce14143458201010a1e1c06e87e3061206ac13c898f0f890216218815f0ff6098400087e701ba1f8c3f4811503361f1418080850512131c3fe81450a4d021600087e701ba238c087800b01a2021214bc0dd0fc61fec1848671052e1e1c16388c505390b1e06e87e300021f9c4f187c5058e119c0f2852f076e147c31342c781ba1f8c184800102be09843f482c70ffa0e441cc83790e161c24366832115ee051c53c80e6858f03743f187fb00021f9c4f187c50ce2049c35286a30a6a17e431383b7034e187408c83cd06562a0214ec7fb052e1e1c06e87e3061200043f3815f04c21fa414e81a703ca187442b8145055e1ff419086a5042e083c288873918b2047a14ec2970f0e03743f1829d0efa119c29687fd0d1611a41558aa70bb609e466887e4853b03743f187fb00021f9c4f187c50612057c13087e9028a1ff4190821704f21014051846f05da0eda0a2c3090ce20cc45f5832105fa2bdc074820f01ce1db4385867f06f21a6c0a28698852f00043f381ab03d10a563fd80dd0fc60c24338833084cb090c1744127824e1fea130c0dd118e1f8a076c1b1073203b20ecc7810a5e14b428581d8849718a447e85c30c95049e2cc85a9060e1fe2060c59f0c0502be2e98bc280031fec05785e11a66092c2208127015e178400087fb0b5225a406e87e30ce21fa413284290ac6030431b82950ba617fc0a081bc81831fec00085a9015e17841328bb307ae2bec3f6812712d203743f1839f0cfa19c43f482db05ae1f14184820f052e1abc6d283a1066203d407982610da6030412c429780020b6c3e282d704ca1fb4057824b08ae049c2f087fb0b5225a41cf867d01ba1f8c338871b0d9622dc3f983e304b21092132c7ed015e092c22b8441024e178400087fb0b5225a406e87e3073e19f433887e9052e0b6c16b87c506122fac13286cb116e0e1411e87f3065e0cc43af842501e608cc35d42978496110409380af0bc200043fd85a912d203743f186710fd218dc1848295027a0994365413d870604f214ac1b3070a0eb2132caf70db9092e0008629015e08041258aa684ab12842d489690ce20f541eb825506fe0e0c16b86370c7a0b042a0832f062607c212acc410381092e057824b0bb61f92093c0af000200143fe86290402049c5238aa6824f02bc06e87e30ff617841cf867d090e11440c887a70e2e34cc3f640af815e03743f181910d16119c3d340af81ba1f8c18480af00020e7c33e87fb0ce21fa42d48beb024e22dc0d98385047a1fcc4c1891110ae13c426880e501e609e4264823307be09643b641278496000400287fd0ff603743f18671193216a412e830917d602bc1f887e9024e095436586d30dbe1c8c13282330d5e095c25284f10ebe051c12c80cf01ea0f8a132c56113ae160466383e30bf603d40c741278496000400287fd0ff603743f185a904ba0c245f580af07e20e7c33e80210fd2049c4eb891107061b2435c86bf00a6354c3e282610e6e063a130c0dd0fc62dd407a83cb084a1fca093c001000a1ff43fd80dd0fc616a412e80af073e19f4111812716ea278c48787c5041215b403585bf02ba09dc2fc8b9484bb0b7c0e384810b25049e09384f109ee03743f183090ff62fac00085a9015e1fa412e81bd0bf20dfc16b8542824f088c06e87e306122fac05780010fd22ac409387570f8a057437989c50fe5097606e87e30fd2088c3ab85bf0f89095e55886af12ba243a12ac8b9046a0e0c6a0423d977606661c28330831f0c244eb891103261b2c35c86fb0d5e039c12a4127838e179a057c6e10fd9000601087fb04961f9406e87e30fd21fe402387fd061202bc3f6829d0b5e06445f58b750f4e30d407e87c5041e1abc36089a907be063c2f0868b059613bc282850d014612b45538051094617340938000831f166c2e040af8ff2008402387fd073e19f406e87e3015e)) (q (ReplayFast.packedGroup 6 0x3572044c001129a022c0dd879f0e921e145cf80330e921e143c78c3506d2050c272873f06a62bec17783130112028c0a485c90f050c4e36080530d9635644fa42ef8a362cec35e87290d6e219c3868550837706ec5258c9d0f090b3e0c5896e8377022c2c5878c834b145c3418b00811723343c581a50f3e00cc0008a6d19321e0c46d8be901161e442fa81bb0b520e7c3c2835114960b6c5d441a5808e1e8c35185f90d4a0c1c1cf81f7062a16642b087930afe088c1a08339034a0d4417786930b861424104877a824b13cc092876105ae1ae214fc0470f1900ce3c780330f120c24167878d06761e8c189829f0f320d7c25081f706421dac5da88f286bf12841848beb03ee1e3c4e288c7064223cc59c84f502c6083c2b486690cfe1db419bc0f5019d0c4e184846706261e0c463832100020dd41048a4b0f160bcc4e7429f86be1e4c266833706761e8c167878d06de1e0c0f2852f0a5a1a2c288852708a2153c14f85f70bb61e2a1b7c35f0f261334167878d118e00041ba868b0f1617d42f689371b1a1e04293852e86bf0f3c1de83370f3e1e842d483cf0bc2327a19dc6a50a0e142c247879900020b3c3c683090c320a7c3c189c5118e0c84277837504121a2c3c589cf06750a7e233829f08050cee2fa8d8c859f0cdc3cf878f008e1ed43d1878b049e1e0c0008467053e1a2c2fa8d8d0a0e342a019c7a1066e1e7c2d480330f1a011c3d186a50efa0b3c28885830f310b3e0fb86a50d461df428885f90f322d9c0e58aec80670cec3d182cf0686337c01942cf8f420cec3d1877d0f321a9428886a3066e1e7c3c28b6701ca0d0411182cf18661e045b2433b8f420cdc3cf85a902ae1e145258ac30f260cec3c1817b06421e2c000866514a215c41898abc86771a340f28467160e1a2c4b18b650bc218f46658c3308ea088c1ee852c866f0ccc19b831306521e8c023878d06760fec14785950266292c560879286771e84233878309de0cec4e28799066e0c4c2f483290f46011c3c68a4b01761e4c266879b0c22193c2ee836702f61e2a19dc3130bd213bc19487a3008e1e34180855b135a1e4a19bc49319e61e4a194c32906660c4c4c0852917550cce345832d8be20002194c3291a5a0ca419686a10c7e1a2a196c3290a0e0e4c6c6432989de0c4c2af89c50f310c4e2808312862b0c1c3528a4f0d4617e418a8d8d0a621e641f082fa862b17bc677878313661a9418381f7091e1e642b086a30bf21e72189c4871b190bfe099838a84630e341188910856f18f415b863485f719b42b242ed85f60eca174c49308c90b96280848715390b8e269852e85bf0064007801707910b760788a1c859319ec62642c78a2e212214bc48708ce2a8a0b0c50b02c100ce01982970d49096e336825a80e7146403942b18cf20f845e685a0853b0bec00042978a16189a00dc01b0f810a262b083cf07aa196200dc25300361ea43768783062200041798a2d0b520c8410787af0eca2fac144811f023203a435786c118c50a564fb800085131ebc06e401b9b361e0c1a1800105e60b240ab87c30d06139c00d8cc90c023094580822317960f7c288827519ba1ee467482190eb904761cf82530002048c17982dc8037162c01c83f10b2a0c2c0ab82430ce61a0c58b8343073e094c2b0832d00020bcc14487bf052a181c00d88950a2e129c1d881a703a2078421a854919da1dc4072811c80370bcc1a183b10e5629d430e801b048233e214ac5610b2a19cc0e5857d17961a5c1ef88950a22130c4e0872b082e296400d42898ce62c5434186011626309411b8bcb02460f8c38e877284c32ad40524243858a0d0c164882f04860ffc55a87c28487090c25b8343059222ac0fb82c5105e0c2c4328157064e094c004859f0ac22fac190820f15ee037417e86590cd21d5434286f90e521cf40db424386860b246cd87a311320b14417830b063e0c840fb88650ac22fac10784a10cd21d541ad86bb01d6033a11bc51517fd08d6673847d09be1522112c1b3038e1b2a100c4f1095907be25684a509461db20e9c2c313dd061e62f8050818b031424d41598f46000c3cc4147848609ca093c009102903b6341822480031fec00084010fd903763b28d3280cf2bdc3b6405b841e016a000c0670fe635a43fd80dd0fc6019c3f9812701da000c00087e70d1617840a387f903de061c3c38d3b073205620c3c4d303d614b423a862e828f1fec03387f301ba1f8c076800300021f9c249814708ca1e1a0a3c0dd0fc60c2400087e701e20c8462e8621124d049e3fd80670fe603743f180ed000600043f385950b5216c42cc87f90f8a124c180846b076d03b603387f31ad2049c07680010fce1ff406e87e300ce1fcc550878709a607ac29681d908d22f3c553412781da00043f387fd0a02141c345820109260442076c0010fce1ff403387f301ba1f8c09384390f4e2a843c380ed0d16051c0e982010c2208da0a3c5e100021f9c0ee82ab0d4617e45b2863681db019c6b487f2810b144c0f84067810a13443c384cd04c203743f187e900ce1e9c1ba87e501a211fc3fe40d1837213e418489df01da278c5f5820f11f62bdc55883fd0a961d4c359856b090207bc35c406782be02142688787099a098400080dd0fc61fec3f4806701a2049c2cc85a90ffa1fe40a283630fca167455382ab19dd) (ReplayFast.packedGroup 6 0x21c07c825e819b0c34627407383161eb401087830f521ebc3e08da5025a05b40ca83f100a61e9400884a10cda1b5403981b301f22d9c29f89dc80e70ebc1d582b500e61b2a029c0210b4a310c14b86b30d561abc39986bf00a608b414c82250d960eac0cb80cc85330b4c6bb422d85b62f6c591822d044906563d987a903161eb40108783032a30d400887a4852f082c186831c832b1f043d985a303161eb40d082970f8504b63e0818b0f5a06843e187a900421e0c09687a50b4a06543d9801305321ee414bc2b10cca0c7a0cac18b0f5a06843e1879700421e0c269877d0f7200fc2508195052e02845fd84950d2a29ac2964297979e1a942838297154611a42964195834e075c5ed89350f7d04b63e0818b0f5a06843d480210f0619b41a38011025a134c035819503ae0c46648816b0141065661780a8825b062c3d680210f061ea400884a10f821f0c33687af0f6636e42cc8553056228740ca85670259062e0c5831106a60f7416283f70642083c20143dd8f82216c167431183161efc1ee87a50b16062c3df833303161efc19684ef07ba062c3df87a506020c4425a89c5079e1ee43d9865b0c610c463e0818b0f7e0f741fe87830f5213bc55887ab0cda2ebc18887a5060215843d787c30d0634dc334823309461a0c1888beb06421ac41048b9b04fe0a9a1fec7250f490f7657f87aa83171f04336818b0f4a006c3d582c50f520ff46638233080a1f042b085990f5e15cc4b783dd05123282202c7a50f560b143d487c10cda0ff4663823308070ab43d582c50f521bb43c1839f0f5e0edc0d388c7042e04641bc80e90e1d0ff62fc86010d461f0a16ac34505a9062e129885b03162ba20cec301068606721fcc1950a490f0e075811884fb22b4314827d07fe1f0c1bb8375108a0a741968333105e0be43bb87e107fa0fe42ad850110ee33f41e783c3073a082448c43f984fa0ffc3e18377108a0a74196833306ea20bc17c86290eee1f841fe83f90a1d0ff621984511492251432943f984fa0ffc3e18375105e28e4199427d84fa21941fc86d710890fe61ff87c30eea1f8455a88c7105e0b1440b427d8c5209f43dd43f7873e0c242e2419981ee0662114c23304521f1a1fac0210f250fce00f87dc875307dc2cc856107520eac64280b318dd0f6e00c83da871f0c445dd838e87db2004010878887c30f5c14443dd87ae26c21edc017001e00843c842ed8ac20ac2000c2ed000102a605480008407080c0004027804e00021e9c71f00010f463ca800085170a2c000403180620002124c24900010b5616a8000879b1834000406180c200021e1c3ed00010ef62628000835f06bc00043b994d200021d6c6090001010e021800086db0db400043a59a560002123c24700010e764e78000843b087400043998d1e0002015c02b00010e2e5368000870f18640004207840e00021b7ca5100010d7e5028000862b264c00042f9926e000217bc90100010bd622f800080ef01dc000407580ea0002150c2a100010a6e14d800085cf0b9c000428d851a0002179c5ed000101f603e8000855b0bcc00042a985520002040c08100010aae2fa8000854f0a9c000426b855a000210dc21b0001086610c800083d30bd400041cd85ee0002078c2f90001007e1af879f04d607a43df8253047e2104273881301e206e4487811f003e13e41fe40f1862a08fc42080f1112a0d7c3cf88a904d6139c409836f121e046410480e5000223f44e781cd0d1617841558d330a4e0fa4439436f834e0d7c135823f1082139c04cc099000103c61af879f04d608fc42084e7102607a43df80f10942046459883a486bf08fc1af426b847e09ac3cf835f8dda2102135c31506be09ac455435f822a0c540f487bf10ba068442082c5102603441a8c001126e1e0404c433b899e14ba19cc3d70ed90c560f487bf156a20aa170c041023d07a611f81e90c4621020f4c2e10f3e057c0ea834310260c2418a882b067218740f2833b03d21a2c5e786a515661444298884911290cee4548309073e21744558145063d0ce60ea82e100020d0c04c41e990ba13bc233850d0a0a07a45b4431583aa1ba40ea83b703c20bbe2e480008197197c33f84b11672008c06542e1847e06ac42041d5847e210204dc349013607543194287850e000213ac27304ea01ac01c42c185820b0c488404f832e013a152c2a5000106ee008865682b3200400887ca829319fc5c94143842605ea08ec9090a91022e2b086010cee309445c823707c61c8c38e87070ee618d431b848105c10226037803301121e7c3c483910d1a056442b80e50a9e14441c886831596213c1f484da811301bc3c483910d0600cc3468159109e153c288803309b601bc3c483910d061a340ac867712a61a6407285f919f60fa42658bc1081623bc3c2406f8f420096045878d0112139c045878d0112090c0dd879f0066167c012808b0f1a0224162878b068607dc5898b150c0206943cc8a750e561e44162878b023a05ec3c1402581161e3404482c50f160d0c129803303761e7c0fb82090286167c0a48b13162a18040d2879914ea1cac3c8800102460bcc2f0811d076200ac1568783034e009427c837500dd05261218143806616a40b9820906860004179827504e605740208d548113292c4a6836901121e8c35186a507f213ac6c680010bea)))) (q (q (q (ReplayFast.packedGroup 6 0x63c0228a4f02a60442026c04509260584026809282c30bc452d409381421e040b0404d808a1474527809302a60762022c195065a0134243848d0e321a9435189350bd6123c04781d70ca60ca402280210315051e01087ca808b16540a385870d1a0084022883a809b0cb43458307149e07e40ca8aaf07b6005c00c800f078e0f24352850b0a5224d402688d9091e05bc6334195865a1a940c7c4270d15062e6ae821307a21f2a0b7ca9d0b460bb20a9c4ef021b2714086414787ea20d2086c501090e319a013c3d7079e009c086411389a2044a0a2c21b075900164008005102504b6212880c80a7134403585c306c609140298415037d03a60ef801a81930ab41dd401d915a007419380c90f4603a40108845025a0d4413041438d9e028c0da813d98be1c82096c01d01921e8c010884513c61f8415680e902371dfc00d40e981921e8c13e88ab0b52007406487a304fa22ac0748865020305bc184832117d603743b2820f014603e439c8721023503e60e18c5f023d032606487e101d3278c00e40c98192094c07483f301f2054c42240f981d2094c1f983ff0036064400e40e98192007443280e90f6a03e4417824f003625e40ef844f1b3903e600e87b5071620ba07bc4d100a5032600e80f90036040442287b5105e03242f0868b06de1a7a064c01d04a603dc1f985a906122fac07c801b0202211443287b5105e0e2c227811500a221dc035810901922bec1e5896f04aa109444c40c98796007443282090ada25a4051810d01921d6c03e8036821b083c18481f701ce1aec35786b90e461bc41c2823d116e24443af83e304b208e2084c30917d616a45ba89b1041e1aec64f85e30bca1d7c0f740518b520f3c07e89e116ea083c07386af0d8201440e382350ee625a2080c0f901ff06ac00d40f9803a0c2412980f707e62fac2d4886509f210e447d8cb5121e12bc44c83cb041e0a2421240f787fe006c64c80e98dda2112013c56d0145007600e87e1102e009c1a180e90b19009e01387b70f45009e00e87e1102e366c4228de1003a1f8401388171b36211464c801b068e0e2c46d8cdf05de113c1e6810906be1d6c34483a481d300743f08243102d009e00e87e1102e009c3d18d9b108a378440b82f9003a1f84162884503ee00843d183470022075c4d788770063134c0358310804f00743f0881702ae1eda00ec027041a009c00e801b042600c41b8882f07160bbc227891503b636a467e82f31ab900c600e80270062045443282130b5a0b6c63b83af09060c746d28c35188606cc10a830d0d5e0c4a066c483075d00c600d83ff1155009e00e801b108a009c57f882e803b22b440b801d115609f43d1821308c62484422401d902e2dbc1bb8375108a20bc018836f07161d6c00e85b710ca084c190866510ce15c42f0877309ba33f457b855c8177079400d40ad82860292051c2c10c6e0acc15a8910813b0a2c13383b880a70574035813f0202185a01ac1eb0609006e01a87c100a61ea400d87ad09ce1e9442d8c9c810b219c519401b8036014c3d4803500421e0c0d087c3060e1efc22287a505b630cc1118369068203fc1c086a480a7278c0294055810a1db2029c053006a06843e1830700a600843c187a50f8219c400d830917d602743d9806b006a05740d087c304921efc02a87b90b521ebc051825d015a2a8c2c286a4815b19c418481990b52110422882ab0d1613bc22a8ab1083a0f7c1c48a09037a04f416b8c1b06fd028e26986a50a22141c6098aa307be0a0a04ec01b006a06843e182490f7e01544d787b880ab00d40d087c300421e943c1839f0f821ebc02a87b3079e2dd43be83cf0b52008412e847b01fa0274203405582ba01ac2688245082a0a0c55140538f5a0c2402980550641017e1e5842480ab00d43d2801b04120d24156849103ce18e4143814700be0bd2029c7a50f5a006c18483530f5e1e0c18f832100a61efc18083b7034e04641bc80e90e61014e00d83090f821e0c190831f06a61ebc5f580dd06f21c2c36180e701d227f408c80ad00a9006e3d580350f5e07dc185801b0f5a352c010878316e62fac4a18da50f4a082410780070dee014c3d4837b065e09a411c405382e60d1c66b810d03d209ca00dc7ab061600d43e087af073e2bfc3d2801b055a1efc199832d07fa0a3c10183070f060c7c55187c30a0206740a287a880731a1443140358316014c6a5818b0f5a008402387c3019a00d41b38369050e116405081a30d5100d61ee818b0f5a00843c1835303d2019405180350f521f0406687bf06122fac3d78039121e15843e0859903161eb445c830917d6014c33687af041e02ec1ea856d051219a425784e101f204b442b818f01ee03cc357876d0e36187a0c7c7c10cda1ebc35c8ba30e5e1c7430f412d87420e1406089ca81f322e42bf89110bf60e143a340bb8ac2166464f84b10bca196201cc5610b3222e41f880bb0b360f3c01c82090bc62dd413b8223031d03360c587ad0042011c3e183dd065a073434582cb09de196c4d687b2806b1f042cc818b0f5a008402387c30f060f7433689a7068e004417c82070c0a335c01f80450eba024413180350f65021e2898b4280a7231c0294073839a156a029c18b0f5a06843e187a900421e0c3e087af1b4a04b40b6819507e2014c3d28011019a1ad435786d900e6) (ReplayFast.packedGroup 6 0x82c10f8455083a01b4231824d0161006605a81330032094453e807f05bd0066006800f016a04cc1a78017016a1224099810e801b02d4099800d017e0d3c1088018817f04cc1028251024a29f400c400d816a04cc04b80b5026600340ba821f003212242f7816f0d16082c22a8a23083a01b431c81350769003e05a8133017e0874007834f0431003e09982210912003c0ba85e9053a192a110c133008a0fec00785ef07b2082c32986490b8e094423184d70831087605a813306c6086600782118912043e2f7829d0ca502fe05a813308760f241e38805085e02fc17f86f3043e08441268365060203dc050810f0996067c1db4211843e04cc02284630b120cb40b7868b00da02840af841d03a2191c1db40bf816a04cc0228c6700062b6c231858909ae106420f849700d902d605a80bf065a08344d98044841b04ec34540b5841a1f4405a8704841b02fc29b8045108e0d0c1a488070f26034409d8332817f02fc14785e9041a1bd43e8420d817e17a4370420b82e2268205fc0bf11b217bc199829d08ba09ac1048d5c817f01141058a9d186a2c2c0b8830101fa082419682f704d602fc24d420b808a17bc4d981ef0d15048602288408207040c09081ae840701dc00d42018a2203941f44069883e1064034849e83f307bc0fc41fb82a20db20a2cc410a7a0ada031c14d02a20f341c587cf00c605120f1c21904361f3a0a2c07d028a02840f18495018d0206040826a83f304ec55741d981b603643e7417f83b200720afc15f0a1d03860af80e08107057c041415b82be056a00dc17f003506060c0801a83c7078c00d41f588ce006a0e7c1cf003507460e8801a80ef01dc00d417782ee006a0bcc179003501f603e801a81b7036c00d41e183c2006a0edc1db003507760ee801a81b3036400d40818102006a0f7c50d003505560aa801a829b053400d414b8296006a0a8c151003500f6346803c83d31a34312401d8d4600720f3c50b003905f60be801c83cb14cc00e41df8a6200720e2c1c50039076630d801c83ab184c00e408f811e00720e6c6630cb104c61938130838f19ac34b409d843202720e1c1f705b906fe3928226836b19b42ab41b38b6a27820d1c4a30401066601383aa82c3009c659414f8606196a097c345067d04962f4833c82270ae40fd4109803e0cd205ac5b102c102ae15e85d4811b141c00e4027804e011e010803300461e82013c37700360dc4046804706de0454013837106ee006c046804703b601dc4df80ab08ce14340118a9c81570dc41bb801b011a011c5f481db00ee26fc1c58399048e0ccc06d8023047e10bc1e383c90efa16a43458a0f0bc2128425883cf16ba19343ac806b0da1011e0ed8077022a20b40558c3906be05fc06c83a7008e02be352801c811b0454013837106ee006c046882d0156008c0cc81f9154902ae179802308ce1a2a046c37700b30bbc00d405185f20282013c0470039008e0898023034606d464c839f165a009c2a380b5156206cc028805906e2039c09287030d7207541be83a9060d01462a381b3156202d402889110706039c35c4051836601440fa8257044a0e0c134405180420e8c257891110ae169c0fa82570da9009e0da802302262cb464c81f700420e7c27784f109ee0ccc0ea812500b20c241078213042e16a40288109118e15b42b484ab12d2028c01380ab025e244442b80f30da602343a387230dee02bc1f1857d047104be1d083850c6e02bc3a3412586e2369407381248227008c64c839f1286243c02c4023836a008c68f8b2d073e0ccc0ea85a916762bec048caf7064226c450b87288047326400d81b5004201bc1cf812f00460ccc08981d506e202446d2816d024a1acc10987cc804706d40978c990036068c1cf84ef0a8a053c1b78a4f03aa2cec5588b8f00461f245a78125012205b435940238b9a2ac45c7820b042207bc2e680230886019a0a7c5050a1a084c585412f804201bc0088b6701ca00844d2806e8227084c58487c880b3006c3ff83ed029e2fa43f582f901b601f410e86db025e244c1e9807500b21f1c1a58c35026e329c0898806836b2a7c0d141ab89de0cca048c20f128501d604883cd00ea086c13541a3834200720cec04503a900de10d803683330aac6774197851a177a0cac48f003903160628648831f2fa400d41838306006a0c6c29d065a05bc17c80a112720eda0c5c94b105901fe2f4829d00fd05be24b8d9882c316cc43a413b8a0a006a088c22109d9024e293833a80e7245400d4045865a0112026c1a11a6620d2022c0450a021a2a022c0450bd20134049868b08ce01cc1b78d4b02210116022801d009a1c4c3bc83928223011400e81a110321f2c18588d081270134022801d02221c4c2f780928223011400e85e9012706843708834809b01342f4868b053a024a086c9c51019024e1db87810a562ef2026c32d0d1613bc63e804d065a1572026cb0b065a0c042ad86e111b101161968093008a01340f58a4f031a044427784870032003c00b83c90ca20432088c04502c2013408882e90a161844050864f0ca6023c4c5813a809b01343454153956a1f22026c093008a05843c0818d009a293c243862116150136026809389321a942858692809b01340228a4f02c21e040c68093090e30d446c4093822214b424784d8809b124c022851d009a)) (q (ReplayFast.packedGroup 6 0x39c3b6877309ee015a01bc30b17d6210c12980d50ac219a401c834710620d641ad807900c207cc10781ff1232088c1e58ba50f9e01f401b4079868e033c19080e5041204dc054807183b6073c05040618d0e066a02ac34702e62e940f1822e800f210c2d48831000e015402fc4f9095e12d408d890e80ab210c2d482530f1a03540038561117220c41848beb01fa01540ec88c7121e2bdc17e81f30716073440c80390cd212c435b876d0dba0d6c2b68743019e03cc06080f507f210243654055800e15843c682531062210c06a830917d603f441a806b00aa206402f8da518a6083c35d8061094200e4334875f0d0e01e451340618b520c245f58da518a6083c35d872301ce1d042b088b907c60bec12c80ab0ebe0e3c014852509c61a1c1b0405f8ac20c245f5883100c2017c25080390cd21a1c1ab833101ea066a02fc8430b52158445c88350f1a20c441d84d100be069c09c80e506620d5c04a8669090202cc57281cc80c31584184820f046607fc1aa832e80bf260c2b088b9039a00e4334868706ae18b43b6833101e62aa408e4055871601543e7807d043623fc18a8aaf03f204aa02ac1fb0211001e129883110861e341848beb01fa20d400384f9087212d402f883a800f094c41888430f1a03541848beb01fa20d40ae806b02b62064003805503b207cc09f858f00c220ec2fc82d103e2271429e8d08800f16a41848beb01fa3694629820f01ce1aec00387230dee0f9403882390226028c1c6835d0d0e1dca038c6b50db21aec18489d7065e03ec0c985a7141200e43b687730ebe015e1ea8bc680ab1e340ad881904a620c442185a901aa0c245f580fd106a05740358057034e01540d6827705a20f340c280711076128401c8087058208c431d854103e1021e2d481c90902342431e85f90c1e179406f874f07be282436e4055834e094c41888430b521e3406a830917d603f441a8223151a275c19784d103120e341ab883b0392128407a8481016600e418b863d0bca015202bc2531062210c3c6830917d603f441a8057035a030a02bc78d04a620c442180d506122fac07e883500d60b441e68185039e015c19889d7071a0d5c038883b0942287418b826e80e31344082405790861e3406a898310620c245f580fd106a039409c84d11076128404380f50072015439682310d8e1b143698aa900e2015c05c40c384a603544c1815d00d60c245f58629010209dc11189d7065e03941ab80c310761284043822a818713441228421018604e207ec5a9079e03f45ba81a30366083c07386ab0ee61afc0c3415b87160764084814785e6056a03ac15100ea10ba029c053107500560a380150f9605860118010828f00543ef40218556082a00ac147002a0084420832d0de900560a380210022005441881608187030c24f41618b62084c048c9df15f613dc0484015802a051e0a38dc10022051c011816111520cb40b641618022008c0b0816d8d1604ec0f78a9d06de2dcc41641618046218416d85ad0426009c2f0804309ba05841d7863705861cfc1124147828e05ae641801082b705f40cb415583f21a2a0a3c78d15fe206409ac38b06de0764084c1f9018b0424062412b82aa060208dc20f07c104260ed805881d3144c3b940d3838a0072066c9c5112d004600880cd01761e0417c8260819b00441db816b070d02362d4810880ff0ab408d406582fa0072008c0cd008a051c0108033026a01fc1a380110942009c6d2816d00ca2714521892109ea2cb4107876d0b9a337c095801c80cb0044337834701d207d40b58cd702b6019403b8203035e060c06980db18f61d1203fc07f028e067410289c509de02bc345808d07a506760138372826b067409a8191102904d60fa868b05e60aac09a8a9c8063075c008834700610676129800882d7079c057415b868e05ac66b4147828e01fc41d4147938a13bc345813505b10356421866f0ce20562047c08f077903360ce8147033a1f2c0668027119a31ec3e487d105f2134c057836903ae079c046815b01aa2fec069813884170bcc585419d833a3704066419d881a210a066c0cd033a051e0a38784833b06742d881f516bd06760668843004200ca066c0cd0f9607d434582f305562c2c04684ed02aa2f82066c20b041a16c408a80270426067416d80cc841b03a40fa868b0bc20b6404682130a5e298c269883484171f7c4218213004e0c92062c0c705f203140c14205804e231a095c12b0889020615580808037055400d82a106d5074600e80af068614ec12181c50bd60eca0cac15706a105d617c8781076d013e02786bc812714040f5809282e30be41b3878105360eda076c1e5070e0eda04bc5cb07d603b404b808d0bf21b9c2a6416f853a09ac0bb83b6826b02340574119814207841db407b80f62c6c08c413386d205340504125876a07441c383b2821f078405040c7829a0da2062c0770141020e0d080c5010620ec09980450bd20fec23a890317f103161b181a1010705d42198835008a17a40628171186a1f2a016c2a9054e00b404140bf87861db205ac1d5003902c60dc854680ff0654057406d87c60bea02ec05d0916031a00cc2650c71005e1ed8aae801f002c047801c80170cb4005820d0d1613a41b48260801b2ad4416400b816a04cc006800f001600642c88017091217bc53e816f0d16) (ReplayFast.packedGroup 6 0x210c0938861055a00642cb805e8033049c48782090102006400f882c8053020400fc39d00e62a72009c0070342210c00082ad065a0ccc48180cd0052004c26d801f144a0824135845d02be05ba014c0070342210c199832d055a092c0a783d1091200ac01482948057001c0af802d087a0b3401e402986660cb41568d91013a05bc30a85dd04360284154843b0216052c0bc80d6800300043ef401999a2001a000c001000e0684421805913660ab401440018fbe21d400080070342210c156805902ba00641d8400190ea001c0d08843055a016400088f1087200a60ee83b08003001c0d0884300b200a415680010c5210e444b802b041207f413a402b800e068442180290002332c2f0817b105a00ac04d850300a100ae156802b05220382014c0ff1085000602c800107e5009e09687c6804706e41ca40178a9e08044a94011808a0fca004c1410d5e1db438d860700d9001e0048017002213e4003806f015e14440584007802213e401f8006802f002400b816b000e1bb416a80110f9a1f1c27c8023001e02341f988fb07aa248c2b68af715620a4c051804f0379008e27c859911f627741df89df06ea12bc10780a507c206fc1f94017800e005c16a8d9e802f001c02c82950fbd002600b8008803b0c2c0424017881a001c0088017003a003c0468023015e01940698027027607bc58540278d16009c010402383a2008c277813b03de2e3c0148adb1562277c2e681288053074401184ef171e07bc09d800f07e600dc0328d8c8047003c1f981f70d16178415582f314f6008c3c48adb1a6603e40398a7105fa201c3ff8413042e083c033880d094211c44e280390289008e34585e114f6003c1f980370d160bcc15585e1001e0fcc6c680a31a661e4c0338799094202bc28880ed0382069c053848118b2102405c401d8022005c00385610b32008c3e68785059e082410b820f15ee00a41f9803b0ea6166c2b7801d015e1f441e580530bf2144408f854905f6010451d4029865a05bc19940238486008c31485990ac20ab41d9802f1006015c16782fd15ee082410780810ea6166c2b78807039a0f2c257890307a600a4057402f848600bc277803f815e14442a381a7013100be2cc8561004618a434585e105560bcc2cd856f14f602bc1e58037055a0ecc6c68793005303b40ef81e1007e135c24f827080470ab401183f2802f001c07f81f7002e00bc09d81ef00ca2c2a00bc00701fe0b543e3830900221f3408a859917d6005c1f980fd005e13bc00e8ab10ac21f1c1f988b906122fac3e6839f0bf211640da82fb06ce08a43e48257071e1acc38d8123005203a41f1402f81fe0774345802101da02ba00bc00703ba0a741db40098012001c00b80af00ca034c6c8868b0086009e07681e5021d005e1098007004e18a400e845906ce062a004c0070022016c3148017005e0024034887509b626bc44b8cf30d16010c0ef811080d300743ef815d00121e84093817d1b221a2c155804300ce225c26b88f3079601a41ef81c280cf077c1e28074805f001c02d80170fbe00240088007055a18a440a801d08b200bc009887509b626bc44b84c303be010c1db868b02ee0aa2017c007055a0ecc314801108b2243c10482a701020a940218077005e02bc24f81df007e135c138405b873e0fcc3ef88fd065a0ecc1998d9102de0754136405986921f7a029c1a703620edc16880c0808f13e45588066804f22a40bf801d015e07546c8868b1962190c0f28118804705fc1db80af033e043a00fc90f024d005e07f87de802b014c41a4007802a004400380170046007c1298191024d007e00f832d0d1607bc09d8023016a2a7200bc017000e00541298161024d005e00380110046001c00b8861049d005e0038059008e005400380110046016c6c88861004e0e2c00b405b8022008c4308079004f20b41bd805b0466009c6b38309004e2fac6d286af044a066203cc38b00f207ec21d407980fa086c18a4059800e0044011805880eb077c1f44059800e0164023405b86f6244202cc0071b060e2c0a38d91002f031406d80d91009001e00a80111086001c00f832d011e07dc2cc80750f1a0164400801717e6007407285f903960d0200bc8431062005c345881909de07e4185832100ae2bdc17e8ab100b501660088015000e01d43c6801f065a023c47e8327069a01640dc8261023e243c0208209026209ca03ac01f04a601d40ac843900b101d600f832d011e23f402c84f911f627746ae83cf06ea082441a881900d6170c098827680b30cb434580b503f1001e0088015000e210c4188253006e0164030c4f908722fcc47d89df15622eec1eb820f12d501661298831108600dc17e8af703ee04542d480590ac2015c00b88190616233c19080dd041e073425780390cd21d7c36e876d06b61be438d80cf036e03ac1f14017871601cc1b7801680b3094c4188843006e200417e8af703ee04542d4805910320c2c1908beb0eca037410780f9106a0fbc41d84a1138a11c401c853d0a320adc39d4059871601cc0a3801780b20da416c8075002d00de2d48100800f004400a82530f1a001c4008159094210e44d7883500d6015409a80371031015e1eb8217123100de030884304a603542d48561061619a43438039106200dc02b4061868e0764081890a80af2fac6d2831d041e))) (q (q (ReplayFast.packedGroup 6 0x684421812700222c12006c00b000e06844218327001a02ec04c400d800e06840058843001a004617c83670f020edc1b7829b05ca1a2a006c00d00171034005400f842616c45cf801b0641002e005800703420484008800f005200ca007c00b000e0684008800f02421f2c418801310320074026806306d100763b2866709620f5c2b6801b803a0c92009c0070342002c2d4800f10621dac335830b16262bc45f583210eca01ec1078c9f163a2ed2008c0070342002c09080070b520684005830917d620c43b28c9f003e0f5429080228017004400780bb000e18a42d4801303ea1a2c2f0802100362c1c3e480350062002c668854f012e1444171401f801e001c3358a7106121dac0f6401380fe003e0078c7d0d5a003e0088013003e001c2d48ab1095e2cb44f3852102ce198c015803902ae054c4ef80e7005a0d9c00787288057004c25a83d70b52059c2908b2d0047001c55885a90cd600bc4ef40138022008c009803309de007c345802b0072055c0b881528073007c00987c7032a0982015c5a9003e13bc34585e1193e0f5c1f88013064e1b3c04c81a70f02047c157813c80470044596802313d6199c06e4023803e1f4413082ad02e9004e00985b10046007c0f58213015a278c1908305021a19942b885e1012615741b78ada8047004c27e84f50b62007c0f5821313c60c841828665061a0c3c40182150ae21db402285e31025004e009801f006a00c40f588c7138a0dd405284910fae024c005848706de2c2a009c01f09de00d401880230b5216bc04682e90025008e003866b09fa13d4277801f00560c2448788c7094226bc5f58163165a008c17483f3066e00ba018c1eb09221f1a015c4ef0056038c3eb402b83d61244005c0930015008e07187d0803f007c00381a1106219ac01181210b5200a4184890f17d600ac0b38031156200ba018c0070cd61a0425184b30cd100ae00381a1003e008c09085a90052045c1848beb118e243c418866b09ea13f40b1802b005e129406780e501ea20ec26780311a661c9a018c56d16e900be107800701ce1abc3b687730bfa05245798635016e1d2a015c3090b52001c0d088310cd615843008cc9117200ac2528141019e19fc079832b01ea1b74593865480571584107800701ce1db437e87730cfe0a0425f4029800e06843e588310cd620040ac8347135e23cc41a83d700d600c41738241015209ec104815d064200a46644023803e001c0d088310b62084c5608121106a134c487880106421994186830f042a15c435986bb0ee61c8c27a89c510760f8c0838c2504f1007e00381a1106219ac14f81210c5216a455a881900461f2c0168d33009a29c464f8217041e15a41ea814310020be40158173007613d4255801f005e00e418d8b31099a19a441d867f017d00ee4188ab1138a14843b6883b0b9a07a41f34039800e0684418829f0242008c2d4802d14e2085c107802b009a327c1ea85690cd613d4255802f0636059433480e50cfe1db413c80eb107500be1ea80070b520684418866b063e3694433876d0e6617f40a48285024500ae00381a110620a7c09080230b5200b46998a71042e083c0a18c9f009a1804664802b07c218d431b8029099a12bc05b82b3063e20ec0778164805b17942f187650cce0c3418784af096213d419c402b800e008c2d486011992309402b83df00520c7c1908765041e327c31a83e1079611d459882e1083500a6330830d061e2b2c15f8e00804716a45cf8b5d0426328c2f285e30eca277c18684f50ed9007e33581a90033103c5bc81490ed9004e0228872801f09fc236400b80421a2a004c3f3000e00040d080090f960cb4005800f0dc21f42005c00707e6002c199832d0f0a008c167820902dd003e00387cb0016015c19984ef1562045416a87c700060c243eb84d1001e045c48781bf0f91003e00387c700061f5c33587cb001616642b0833309de0cb43e681ef027602f458582c90b9a05bc11482090eda0f5448c400987e6002419686e08013002400381a111fa00041f9800f0026007c01185c50686049200ac0070cfe1a0c0b4401391fa0fcc0038835053e0cb4011824b002a3572007c725000e20d44008159065a01ac2e183470a2e092c2dd827b0bf21664111825b038d002600083f30802001c0d088fd00262cb4004800f000e0a7c041832d01a20552004c309000e2fac001866b0ac2006400f80d1063e0c8417e8af7041e032c004401f800e1e4c2e18089031a1e2a00cc007106a0a7c19680d1059e092c00ac68b03f208242ee82a68027001c00181a10026003c00a4013800e000c0d088fd0e4a16642b080070cd6068441a883b065a01ac2e184d1049617e417d857f07be088c1cd827680031f7c00381a110860ab40008861024e1e84009800f07e600644d98309135a13c427b801f105a00a410483230b560de42f187110ebd007e33b8b1505d6153c614853f0096047a00cc875000e0684421800f07e600043d0812710c20c2416388970032005c5f58c61041e0bf400f85fd008d007e0038677046e083c18484f917d62b6417e8ab113ce1d4c331804701ce1a642eb86fd072e0a0200cc12700021e8400381a110860b1c44b813f02ba0064416801f0436063c402401f855a00a200cc12700021e8400382c7112e09141c883c08027001c00983f30342) (ReplayFast.packedGroup 4 0x2c4c58a83190379004e040839d00e62b6a001c007000219ac00585a9000613e41498b8f1562068457b843905fa12bc4f386630aee00340098327185206f434c81d3002a056414f40158376139c3c24013800216a4001800d0016001c33584f913ce15dc25a83cb095e198c17e843913662bdc1498b8f156230a40de869903a60e5c3c48027100d0036641800a8007000c19380070002002c0d0800d00261f2c14f8159135e16e441a80e500d6005440c81a500a900561a382071bca076403881368027000c00080250006001c1a281dd076203c41c3812f04463324151400d8426252c0064003800e000400585a90c520684008801310621f2c14f800500060c245f5883b01fa20d4045806b02ba134412280f70736105400b828300fa1c4c18a881880270044009894b00220034009c0130f8e03fc3c44013842e002c00080070cd616a457b82fd165a0684463802f002a2dd42b481408023000400585a90426027c048400d8016000400385a9013e2bdc57d81a113620f54396823b06490006005800d19060002006c00b000e06844218001042630d443a818b05f20e2c1b4807302a20534099836f100a0e1c03b81e100ba2a72005c0110016003400381a1108600d46cf40118016003400381a1108607ac02c80c90fbd0036006800b000e)) (q (ReplayFast.packedGroup 3 0xad415d8af30c6e011c2b688e6802b001c000866b001616a458a8b1315ee00440d0876315e61d1a009c00b000216a40038af7000a0044001866b0342007417e80f914e2327c104820f042e15a40098017185200545898122802f001c000866b00160bf457b80030362006200ac00b0002001c33585a9002234cc40f87c915ee00140d085551852145c0918637104a32141f74013858a0dbc0638073070e020458540058022000c0038001001618a40d08013106200dc0024013965a00440018001001600dc03080110006002c00080370f8e0ab4003866b0b520bf457b81a1003a03e45388c9f041215a400987ff0d06) (q (ReplayFast.packedGroup 2 0x4600380010cd6002c2d4800300220014596801303421f2c17e8af70c52007407c8a71009a327c00a820f042e15a440c801705f230a42aa86350246072c31b853d190a00ea009c005064e000c00380010cd6002c2d481a115ee004c27c81b915b223ec14989e71166199c1eb8577002a30a434c8715057e) (ReplayFast.packedGroup 1 0x1800110ba06ac5c740018016000c004800d000e000400580030012068400740038016000c0028327002213e456c88fb17e6277c1eb8bbb0091)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2271586 : (runProg 6 (evenMask 217) (s2271586,get4 s2271586 0) p2271586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h10 h22 h26 h28 h42 h44 h50 h64 h94 h95 h122 h126 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2271586 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),(R Z1841 u164 164),Z2811⟩,⟨⟨Z293,Z4122,Z293,Z293⟩,(R (R Z1044 u5 5) u22 22),Z2031,(R u57 Z3117 57)⟩,⟨Z523,Z1226,(R u126 Z2358 126),Z3545⟩,⟨(R Z703 u94 94),Z1557,(R Z2618 u179 179),Z3938⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z916 u90 90) u114 114),Z1869,Z2850⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4152,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1112,(R u57 (R u42 Z2067 42) 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z574,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z2404,Z3649⟩,⟨(R u71 Z742 71),Z1608,Z2653,(R Z3957 u124 124)⟩⟩,⟨⟨⟨Z141,Z4075,Z141,Z141⟩,Z948,Z1905,Z2888⟩,⟨(R u71 Z368 71),(R u7 Z1148 7),(R (R Z2195 u44 44) u171 171),Z3352⟩,⟨Z598,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2444,Z3753⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),Z2683,(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z182,(R Z4097 u124 124),Z182,Z182⟩,(R (R Z996 u28 28) u148 148),Z1957,(R u57 Z2925 57)⟩,⟨(R (R Z491 u90 90) u106 106),(R Z1203 u22 22),(R u37 Z2284 37),Z3445⟩,⟨Z656,(R Z1472 u157 157),(R u57 (R u50 Z2490 50) 57),Z3898⟩,⟨Z798,Z1773,Z2753,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4039,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,Z1847,Z2824⟩,⟨⟨(R u7 Z305 7),(R Z4126 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1054,Z2049,(R u126 (R u122 Z3201 122) 126)⟩,⟨Z531,(R u57 (R u26 Z1239 26) 57),Z2370,Z3598⟩,⟨(R u7 Z710 7),Z1562,(R (R Z2641 u113 113) u123 123),Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,(R u37 Z1885 37),Z2859⟩,⟨⟨(R u7 Z337 7),(R Z4162 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1126 u94 94),(R u57 Z2080 57),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z579,Z1353,Z2411,Z3665⟩,⟨Z759,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u50 Z2658 50),Z3963⟩⟩,⟨⟨⟨Z158,Z4080,Z158,Z158⟩,Z958,(R u37 Z1910 37),(R Z2906 u128 128)⟩,⟨Z387,(R u71 Z1165 71),(R (R Z2220 u105 105) u123 123),Z3382⟩,⟨(R Z625 u5 5),Z1437,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩,⟨Z779,(R u101 (R u65 Z1698 65) 101),(R (R Z2697 u114 114) u124 124),Z3983⟩⟩,⟨⟨⟨Z186,Z4103,Z186,Z186⟩,Z1004,(R u37 (R u7 Z1973 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z496,Z1210,(R u101 Z2311 101),Z3470⟩,⟨(R (R Z674 u10 10) u142 142),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R u50 Z2551 50),Z3908⟩,⟨Z802,Z1799,(R u126 Z2781 126),(R Z4003 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z878 26),Z1858,Z2833⟩,⟨⟨(R u71 Z320 71),Z4140,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1064,Z2053,Z3226⟩,⟨Z541,(R u57 Z1248 57),Z2382,Z3604⟩,⟨(R u7 Z720 7),Z1566,(R Z2645 u123 123),Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4065,(R u65 Z69 65),(R u65 Z69 65)⟩,Z928,(R u101 Z1891 101),Z2869⟩,⟨(R u7 Z341 7),(R u7 Z1132 7),(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),Z3321⟩,⟨Z588,(R (R Z1364 u28 28) u155 155),Z2420,Z3690⟩,⟨Z765,(R (R Z1653 u94 94) u95 95),(R u50 Z2662 50),Z3967⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4087,(R Z162 u3 3),(R Z162 u3 3)⟩,Z969,(R u101 Z1933 101),(R Z2910 u128 128)⟩,⟨(R u65 Z415 65),Z1182,Z2258,Z3388⟩,⟨Z631,(R (R Z1446 u90 90) u124 124),Z2465,Z3821⟩,⟨Z787,(R u42 Z1727 42),(R u37 Z2712 37),Z3987⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4109,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,Z1016,(R u101 (R u71 Z1999 71) 101),(R u57 Z3003 57)⟩,⟨Z503,Z1217,(R u42 Z2330 42),Z3500⟩,⟨Z680,(R u26 Z1501 26),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3916⟩,⟨Z808,Z1818,(R u126 Z2794 126),(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4050,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,Z1865,Z2839⟩,⟨⟨(R u71 Z328 71),Z4146,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1105,Z2057,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u57 Z1254 57),Z2389,Z3613⟩,⟨(R Z728 u143 143),Z1572,(R u50 Z2649 50),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4069,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z940 u3 3),(R u101 Z1898 101),(R (R Z2883 u64 64) u184 184)⟩,⟨(R Z360 u136 136),(R u7 Z1141 7),Z2188,Z3325⟩,⟨Z594,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2432,Z3743⟩,⟨Z771,(R (R Z1657 u95 95) u128 128),Z2666,Z3972⟩⟩,⟨⟨⟨Z178,Z4093,Z178,Z178⟩,Z982,(R u101 Z1938 101),(R u57 Z2921 57)⟩,⟨Z467,Z1199,(R (R Z2273 u106 106) u124 124),Z3427⟩,⟨Z644,Z1456,(R Z2484 u128 128),Z3854⟩,⟨Z794,Z1751,(R u101 Z2729 101),Z3992⟩⟩,⟨⟨⟨Z288,Z4116,Z288,Z288⟩,Z1020,Z2026,(R u57 Z3013 57)⟩,⟨(R Z514 u3 3),Z1222,(R u42 Z2342 42),Z3506⟩,⟨Z696,(R (R Z1524 u22 22) u62 62),Z2606,Z3926⟩,⟨(R u1 Z821 1),Z1828,Z2806,(R Z4013 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4036,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z843 65),(R (R Z1842 u44 44) u164 164),Z2813⟩,⟨⟨(R Z295 u69 69),Z4123,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1046 u5 5) u22 22),Z2033,(R u57 Z3118 57)⟩,⟨Z525,Z1227,Z2359,Z3547⟩,⟨(R Z704 u94 94),Z1558,(R Z2619 u179 179),Z3939⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,Z1870,Z2855⟩,⟨⟨Z334,Z4158,Z334,Z334⟩,Z1118,(R u57 (R u42 Z2070 42) 57),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨Z575,(R (R (R u26 (R Z1313 u10 10) 26) u58 58) u154 154),Z2406,Z3651⟩,⟨(R u71 Z746 71),Z1609,Z2655,Z3959⟩⟩,⟨⟨⟨Z152,(R Z4076 u124 124),Z152,Z152⟩,Z950,(R u37 Z1906 37),Z2889⟩,⟨(R u71 Z369 71),(R u7 Z1149 7),(R (R Z2217 u105 105) u123 123),Z3353⟩,⟨Z599,Z1425,Z2450,Z3754⟩,⟨Z776,(R u37 (R u1 Z1677 1) 37),Z2692,Z3979⟩⟩,⟨⟨⟨Z183,(R Z4098 u124 124),Z183,Z183⟩,Z998,Z1958,(R u57 Z2926 57)⟩,⟨(R (R Z492 u90 90) u106 106),(R Z1205 u22 22),(R u37 Z2291 37),Z3446⟩,⟨Z662,(R Z1473 u157 157),(R u57 (R u50 Z2493 50) 57),Z3900⟩,⟨Z799,(R Z1787 u3 3),(R u50 Z2754 50),(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4040,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z866 26),Z1849,Z2829⟩,⟨⟨(R u7 Z314 7),(R Z4127 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1056,Z2050,(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩,⟨Z532,(R u57 (R u26 Z1242 26) 57),(R u126 Z2371 126),Z3601⟩,⟨(R u7 Z713 7),Z1563,(R (R Z2642 u113 113) u123 123),Z3944⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4061,(R u65 Z66 65),(R u65 Z66 65)⟩,Z922,(R u37 (R Z1888 u5 5) 37),Z2862⟩,⟨⟨(R u7 Z338 7),Z4164,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1127 u94 94),(R u42 Z2122 42),Z3317⟩,⟨Z580,Z1358,Z2414,Z3666⟩,⟨Z761,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u50 Z2659 50),Z3964⟩⟩,⟨⟨⟨Z159,Z4082,Z159,Z159⟩,Z961,(R u37 Z1911 37),(R Z2907 u128 128)⟩,⟨(R u1 Z398 1),(R u71 Z1167 71),(R (R Z2222 u105 105) u123 123),Z3384⟩,⟨Z626,(R (R Z1442 u90 90) u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3813⟩,⟨Z780,Z1712,(R (R Z2699 u114 114) u124 124),Z3984⟩⟩,⟨⟨⟨Z187,Z4104,Z187,Z187⟩,Z1005,(R u37 (R u7 Z1974 7) 37),(R u57 Z3000 57)⟩,⟨Z497,Z1212,(R u101 Z2317 101),Z3471⟩,⟨(R (R Z675 u10 10) u142 142),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u50 Z2557 50),Z3910⟩,⟨Z803,Z1813,Z2783,(R Z4004 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 (R u26 Z879 26) 50),Z1861,Z2834⟩,⟨⟨(R u71 Z321 71),Z4142,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),Z2054,Z3227⟩,⟨Z545,(R u57 Z1250 57),Z2383,Z3609⟩,⟨(R u7 Z722 7),Z1568,(R (R Z2646 u113 113) u123 123),Z3948⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4066,(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,(R u101 Z1892 101),Z2875⟩,⟨(R u7 Z342 7),(R u7 Z1135 7),(R (R (R u42 (R Z2142 u10 10) 42) u58 58) u170 170),Z3322⟩,⟨Z591,(R (R Z1365 u28 28) u155 155),Z2424,Z3691⟩,⟨Z768,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u50 Z2663 50),Z3968⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4088,(R Z163 u3 3),(R Z163 u3 3)⟩,Z970,(R u101 Z1934 101),(R Z2911 u128 128)⟩,⟨(R u65 Z418 65),Z1187,Z2267,Z3390⟩,⟨Z632,Z1447,Z2466,Z3823⟩,⟨Z788,(R u50 Z1728 50),(R u37 Z2714 37),Z3988⟩⟩,⟨⟨⟨Z284,Z4110,Z284,Z284⟩,Z1017,(R u101 (R u71 Z2000 71) 101),(R u57 Z3010 57)⟩,⟨Z505,Z1219,Z2333,Z3501⟩,⟨Z682,Z1503,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3919⟩,⟨Z811,Z1819,Z2795,(R Z4009 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4051,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,Z1866,Z2841⟩,⟨⟨(R u71 Z330 71),Z4148,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1106,Z2059,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u26 Z1293 26),Z2392,Z3644⟩,⟨(R u71 Z733 71),Z1574,(R u50 Z2650 50),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z943 u3 3),(R u101 Z1899 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z361 71),(R u7 Z1143 7),(R (R Z2191 u44 44) u171 171),Z3327⟩,⟨Z595,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2435,Z3745⟩,⟨Z772,(R (R Z1658 u94 94) u128 128),Z2667,Z3973⟩⟩,⟨⟨⟨Z179,Z4094,Z179,Z179⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1939 101),(R u57 Z2922 57)⟩,⟨Z477,Z1200,(R (R Z2275 u106 106) u124 124),Z3430⟩,⟨(R Z647 u69 69),Z1457,(R Z2485 u128 128),Z3866⟩,⟨Z795,(R (R Z1759 u106 106) u114 114),(R u101 Z2736 101),Z3994⟩⟩,⟨⟨⟨Z289,Z4117,Z289,Z289⟩,Z1021,Z2028,(R u57 Z3014 57)⟩,⟨(R Z515 u3 3),Z1223,Z2344,Z3519⟩,⟨(R Z699 u94 94),Z1554,Z2613,Z3930⟩,⟨(R u1 Z823 1),Z1830,Z2807,(R (R Z4014 u22 22) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4037,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z849 65),(R (R Z1843 u44 44) u164 164),Z2815⟩,⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1047 u5 5) u22 22),Z2034,(R u57 Z3123 57)⟩,⟨Z526,Z1228,(R u126 Z2365 126),Z3550⟩,⟨Z705,Z1559,(R Z2620 u179 179),Z3940⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4057,(R u65 Z62 65),(R u65 Z62 65)⟩,Z918,(R u37 Z1874 37),Z2856⟩,⟨⟨(R u7 Z335 7),(R Z4159 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1123 u94 94),(R u57 (R u42 Z2074 42) 57),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨Z576,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z2408,Z3661⟩,⟨(R u71 Z749 71),Z1614,Z2656,Z3960⟩⟩,⟨⟨⟨Z155,Z4078,Z155,Z155⟩,Z952,(R u37 Z1907 37),Z2891⟩,⟨(R u71 Z370 71),(R u71 Z1158 71),(R Z2218 u105 105),Z3359⟩,⟨(R Z621 u5 5),Z1426,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R (R Z2694 u114 114) u124 124),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z184,Z4101,Z184,Z184⟩,Z1000,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57)⟩,⟨Z493,(R Z1206 u22 22),(R Z2299 u173 173),Z3449⟩,⟨Z668,(R (R (R Z1494 u89 89) u94 94) u95 95),(R u57 (R u50 Z2497 50) 57),(R Z3902 u22 22)⟩,⟨Z800,(R Z1788 u3 3),(R u50 Z2765 50),(R Z4001 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z868 50),Z1852,Z2830⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4130,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1058,Z2051,Z3211⟩,⟨Z535,(R u57 (R u26 Z1244 26) 57),(R u126 Z2375 126),Z3602⟩,⟨(R u7 Z714 7),Z1564,(R Z2643 u113 113),Z3945⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4062 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u101 Z1889 101),Z2863⟩,⟨⟨(R u7 Z339 7),(R Z4166 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1128 u94 94),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3318⟩,⟨Z581,(R (R Z1362 u28 28) u155 155),Z2415,Z3670⟩,⟨Z762,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u50 Z2660 50),Z3965⟩⟩,⟨⟨⟨Z160,Z4083,Z160,Z160⟩,Z964,(R u37 Z1913 37),Z2908⟩,⟨(R u1 Z401 1),(R u71 Z1171 71),Z2254,Z3385⟩,⟨Z628,(R (R Z1443 u90 90) u124 124),Z2462,Z3816⟩,⟨Z782,(R u42 Z1723 42),Z2700,Z3985⟩⟩,⟨⟨⟨Z188,Z4106,Z188,Z188⟩,Z1011,(R u101 (R u71 Z1988 71) 101),(R u57 Z3001 57)⟩,⟨Z499,Z1213,(R (R Z2325 u105 105) u125 125),Z3472⟩,⟨(R (R Z678 u10 10) u142 142),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u50 Z2560 50),Z3913⟩,⟨Z804,Z1814,(R u126 Z2788 126),(R Z4005 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4047 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z880 50),Z1862,Z2836⟩,⟨⟨(R u71 Z322 71),Z4143,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1075 u69 69),Z2055,Z3231⟩,⟨Z546,(R u57 Z1251 57),Z2385,Z3610⟩,⟨(R u7 Z723 7),Z1569,Z2647,Z3949⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4067,(R u65 Z71 65),(R u65 Z71 65)⟩,Z935,(R u101 Z1895 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u7 Z343 7),(R u7 Z1137 7),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),Z3323⟩,⟨Z592,(R (R Z1366 u28 28) u155 155),Z2427,Z3696⟩,⟨Z769,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2664,Z3969⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4089,(R Z164 u3 3),(R Z164 u3 3)⟩,Z971,(R u101 Z1936 101),(R u57 Z2919 57)⟩,⟨(R u65 Z424 65),Z1189,(R (R Z2270 u106 106) u124 124),Z3424⟩,⟨Z635,Z1449,Z2476,Z3824⟩,⟨Z790,(R u50 (R u42 Z1729 42) 50),(R u37 Z2716 37),Z3989⟩⟩,⟨⟨⟨Z285,(R Z4111 u124 124),Z285,Z285⟩,Z1018,Z2011,(R u57 Z3011 57)⟩,⟨Z509,Z1220,(R u42 Z2336 42),Z3503⟩,⟨Z687,(R u26 Z1506 26),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3920⟩,⟨(R u1 Z814 1),Z1822,(R u126 Z2799 126),(R Z4010 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4052,Z35,Z35⟩,(R (R Z912 u90 90) u114 114),Z1867,Z2843⟩,⟨⟨(R u71 Z331 71),Z4149,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1108,Z2060,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2394,Z3645⟩,⟨(R u71 Z736 71),Z1579,(R u50 Z2651 50),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4072,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z945,(R u101 Z1901 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z362 71),(R u7 Z1145 7),(R (R Z2193 u44 44) u171 171),Z3328⟩,⟨Z596,(R (R Z1391 u89 89) u123 123),Z2437,Z3746⟩,⟨Z773,Z1659,Z2679,Z3975⟩⟩,⟨⟨⟨Z180,Z4095,Z180,Z180⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨(R (R Z489 u90 90) u106 106),Z1201,Z2276,Z3441⟩,⟨(R Z651 u69 69),(R Z1469 u157 157),(R Z2486 u128 128),Z3868⟩,⟨Z796,(R (R Z1763 u106 106) u114 114),(R u101 Z2742 101),Z3995⟩⟩,⟨⟨⟨Z290,Z4118,Z290,Z290⟩,Z1022,Z2029,(R u57 Z3015 57)⟩,⟨(R Z519 u3 3),Z1224,(R u42 Z2347 42),Z3521⟩,⟨(R Z701 u94 94),Z1555,(R Z2615 u179 179),Z3932⟩,⟨(R u1 Z827 1),Z1831,Z2808,(R Z4016 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4038,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R Z859 u89 89) u113 113),(R (R Z1844 u44 44) u164 164),Z2817⟩,⟨⟨(R u7 Z304 7),Z4125,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,Z2048,(R u57 Z3124 57)⟩,⟨Z529,Z1233,(R u126 Z2369 126),Z3551⟩,⟨(R u7 Z707 7),Z1560,Z2639,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4058,(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,(R u37 Z1883 37),Z2858⟩,⟨⟨(R u7 Z336 7),Z4161,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1124 u94 94),(R u57 Z2076 57),(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨Z578,Z1341,Z2409,Z3663⟩,⟨Z758,Z1620,Z2657,(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z157,Z4079,Z157,Z157⟩,Z954,(R u37 Z1908 37),Z2895⟩,⟨Z386,(R u71 Z1161 71),(R (R Z2219 u105 105) u123 123),Z3380⟩,⟨(R Z623 u5 5),Z1428,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩,⟨Z778,(R u101 (R u65 Z1692 65) 101),(R (R Z2695 u114 114) u124 124),Z3982⟩⟩,⟨⟨⟨Z185,Z4102,Z185,Z185⟩,Z1001,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57)⟩,⟨Z494,Z1209,(R u101 Z2304 101),Z3469⟩,⟨(R (R Z673 u10 10) u142 142),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R u57 Z2499 57),Z3906⟩,⟨Z801,(R Z1791 u3 3),(R (R Z2777 u22 22) u62 62),(R Z4002 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 (R u26 Z873 26) 50),Z1854,Z2832⟩,⟨⟨(R u71 Z319 71),Z4131,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1060,Z2052,Z3225⟩,⟨Z540,(R u57 (R u26 Z1245 26) 57),(R Z2377 u106 106),Z3603⟩,⟨(R u7 Z716 7),Z1565,(R (R Z2644 u113 113) u123 123),Z3946⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,Z926,(R u101 Z1890 101),Z2866⟩,⟨(R u7 Z340 7),Z1129,(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),Z3319⟩,⟨Z582,(R (R Z1363 u28 28) u155 155),Z2418,Z3689⟩,⟨Z764,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u50 Z2661 50),Z3966⟩⟩,⟨⟨⟨Z161,Z4084,Z161,Z161⟩,Z966,(R u101 Z1932 101),(R Z2909 u128 128)⟩,⟨(R (R Z410 u10 10) u137 137),(R u71 Z1174 71),Z2256,Z3386⟩,⟨Z629,(R (R Z1444 u90 90) u124 124),Z2463,Z3820⟩,⟨Z785,(R u50 (R u42 Z1726 42) 50),(R u37 Z2703 37),Z3986⟩⟩,⟨⟨⟨Z247,Z4107,Z247,Z247⟩,Z1014,(R u101 (R u71 Z1997 71) 101),(R u57 Z3002 57)⟩,⟨Z500,Z1215,Z2329,Z3475⟩,⟨Z679,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3914⟩,⟨Z806,Z1817,(R u126 Z2793 126),(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4049,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 (R u26 Z884 26) 50),Z1864,Z2837⟩,⟨⟨(R u71 Z327 71),(R Z4144 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1103,Z2056,(R (R Z3232 u64 64) u191 191)⟩,⟨Z551,(R u57 Z1253 57),Z2388,Z3612⟩,⟨(R u7 Z725 7),Z1571,(R u50 Z2648 50),Z3950⟩⟩,⟨⟨⟨Z87,Z4068,Z87,Z87⟩,(R Z938 u3 3),(R u101 Z1896 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u7 Z344 7),(R u7 Z1139 7),Z2170,Z3324⟩,⟨Z593,(R (R Z1388 u89 89) u95 95),Z2430,Z3742⟩,⟨Z770,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2665,Z3970⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4090,(R Z165 u3 3),(R Z165 u3 3)⟩,Z973,(R u101 Z1937 101),(R u57 Z2920 57)⟩,⟨(R (R Z436 u89 89) u105 105),Z1191,(R (R Z2272 u106 106) u124 124),Z3425⟩,⟨Z637,Z1451,Z2483,Z3825⟩,⟨Z791,(R u50 (R u42 Z1732 42) 50),(R Z2722 u181 181),Z3991⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,Z1019,Z2025,(R u57 Z3012 57)⟩,⟨Z512,Z1221,(R u42 Z2340 42),Z3505⟩,⟨Z693,(R u26 Z1512 26),Z2594,Z3924⟩,⟨(R u1 Z819 1),Z1825,(R Z2802 u114 114),(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z914 u90 90) u114 114),Z1868,Z2847⟩,⟨⟨(R u71 Z332 71),(R Z4150 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1109,Z2061,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2401,Z3647⟩,⟨(R u71 Z740 71),Z1606,Z2652,Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4074,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,(R u101 (R Z1904 u69 69) 101),Z2886⟩,⟨(R u71 Z364 71),(R u7 Z1146 7),(R (R Z2194 u44 44) u171 171),Z3351⟩,⟨Z597,(R (R Z1392 u95 95) u123 123),Z2439,Z3752⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),Z2680,Z3976⟩⟩,⟨⟨⟨Z181,Z4096,Z181,Z181⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨(R (R Z490 u90 90) u106 106),Z1202,(R u37 Z2278 37),Z3443⟩,⟨Z652,(R Z1470 u157 157),(R Z2487 u128 128),Z3896⟩,⟨Z797,Z1765,(R (R Z2748 u113 113) u125 125),(R Z3996 u124 124)⟩⟩,⟨⟨⟨Z291,Z4119,Z291,Z291⟩,Z1023,Z2030,(R u57 Z3116 57)⟩,⟨Z522,Z1225,(R Z2353 u62 62),Z3524⟩,⟨(R Z702 u94 94),Z1556,(R Z2616 u179 179),(R Z3934 u124 124)⟩,⟨(R Z833 u145 145),(R (R Z1839 u44 44) u164 164),Z2810,Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2271586 ok2271586)
