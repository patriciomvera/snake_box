import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2292763 : Store4 := (node (node (node (node (node (lf 155653) (lf 15906218149) (lf 6913024035) (lf 11544100904)) (node (lf 647185) (lf 532533) (lf 17248936145) (lf 13422420040)) (node (lf 17593863929864) (lf 8560262142083443769480) (lf 3350935) (lf 17593863929864)) (node (lf 2617548835) (lf 122060287959238) (lf 3277151) (lf 2617548835))) (node (node (lf 2483101701) (lf 1369129474381430800) (lf 4353927054535982596134) (lf 13423181896)) (node (lf 2951695242168969035784) (lf 4362592289) (lf 679987) (lf 17046683748)) (node (lf 119857371906194) (lf 7315529805) (lf 3277077) (lf 119857371906194)) (node (lf 10773348927598900822020) (lf 6241869907) (lf 1409159) (lf 10773348927598900822020))) (node (node (lf 1237127) (lf 11879653521) (lf 57731273269289) (lf 819252)) (node (lf 15944596496389) (lf 1613893) (lf 8523833435) (lf 15944596496389)) (node (lf 1302679) (lf 1712335) (lf 3178813) (lf 1302679)) (node (lf 100617059377319) (lf 1826911) (lf 14362402902) (lf 100617059377319))) (node (node (lf 92919001325701) (lf 531458844581576742) (lf 7315693645) (lf 123158187999296)) (node (lf 118207768879251) (lf 8486430125394151096454) (lf 17181958366) (lf 118207768879251)) (node (lf 88521357631641) (lf 8265082710607389065360) (lf 3211591) (lf 88521357631641)) (node (lf 97318121824393) (lf 1843297) (lf 10201366552) (lf 97318121824393)))) (node (node (node (lf 548883) (lf 4228259887) (lf 59930430971941) (lf 13087604776)) (node (lf 1302673) (lf 35738356211759) (lf 1071986469257216176) (lf 14362992726)) (node (lf 828750302635278472) (lf 876623) (lf 3326217) (lf 828750302635278472)) (node (lf 11208532131) (lf 999917878962077846) (lf 3285391) (lf 11208532131))) (node (node (lf 4630814725) (lf 11879702701) (lf 130857454854342) (lf 1409124)) (node (lf 14027202705) (lf 140750441873584) (lf 974935) (lf 14027202705)) (node (lf 6241361941) (lf 14027432133) (lf 3178785) (lf 6241361941)) (node (lf 30239321546787) (lf 1827035) (lf 12214919222) (lf 30239321546787))) (node (node (lf 22541666164741) (lf 3557187603) (lf 15638257865) (lf 12214362166)) (node (lf 10182836931262867980292) (lf 11953940561512599404548) (lf 893021) (lf 10182836931262867980292)) (node (lf 35736342749209) (lf 1712209) (lf 3326269) (lf 35736342749209)) (node (lf 127005875364007) (lf 53332690001951) (lf 15436144742) (lf 127005875364007))) (node (node (lf 110512261177481) (lf 101167352037526) (lf 1957999) (lf 13423370312)) (node (lf 118209782145171) (lf 40136939708425) (lf 17249067201) (lf 118209782145171)) (node (lf 123708011454623) (lf 12470404365078690807826) (lf 3195211) (lf 123708011454623)) (node (lf 6789194545579406164104) (lf 53332622934096) (lf 100066027552796) (lf 6789194545579406164104)))) (node (node (node (lf 1597573) (lf 7449600047) (lf 468429893160960036) (lf 117659019165736)) (node (lf 927837191354318982) (lf 69823350956063) (lf 1007735) (lf 15436734566)) (node (lf 7969822190145161576584) (lf 1679555) (lf 3211535) (lf 7969822190145161576584)) (node (lf 55528088969251) (lf 14564384921) (lf 3187075) (lf 55528088969251))) (node (node (lf 13221798021) (lf 106114751766697) (lf 1071984270166769830) (lf 12885426228)) (node (lf 3422724115) (lf 1153027619828400288) (lf 8523800631) (lf 3422724115)) (node (lf 1302559) (lf 13758931085) (lf 3211559) (lf 1302559)) (node (lf 56628540153895) (lf 6510321741) (lf 1597447) (lf 56628540153895))) (node (node (lf 40133852274697) (lf 3557072917) (lf 128108541313192) (lf 126456051843126)) (node (lf 30238650343447) (lf 918844288368394372) (lf 69827243663423) (lf 30238650343447)) (node (lf 35736342732817) (lf 12396576851988690042896) (lf 3326271) (lf 35736342732817)) (node (lf 22542605918217) (lf 105785658223678075989245982) (lf 92369177608216) (lf 22542605918217))) (node (node (lf 86321394720901) (lf 12282282134) (lf 13503516619794991923246) (lf 14362001475)) (node (lf 7896026205551422750854) (lf 468414498119122952) (lf 3162371) (lf 7896026205551422750854)) (node (lf 106113677893777) (lf 47834326425623) (lf 3342667) (lf 106113677893777)) (node (lf 8560118009301034107016) (lf 9445746397716005191888) (lf 109961632350236) (lf 8560118009301034107016)))) (node (node (node (lf 1597603) (lf 1450033) (lf 61029942616135) (lf 12215222326)) (node (lf 5435957257) (lf 11732696719620923834398) (lf 1007699) (lf 126458199326806)) (node (lf 1794205) (lf 1053962173398220994) (lf 3326223) (lf 1794205)) (node (lf 55528088969221) (lf 14564270233) (lf 10470088732) (lf 55528088969221))) (node (node (lf 188423) (lf 12953460909) (lf 57731273498697) (lf 647220)) (node (lf 369322658711633939) (lf 680003) (lf 1040507) (lf 369322658711633939)) (node (lf 6375858207) (lf 663631) (lf 3178801) (lf 6375858207)) (node (lf 88859811084653856798556166) (lf 14832853149) (lf 1695751) (lf 88859811084653856798556166))) (node (node (lf 79791760533807327459983364) (lf 34638307680279) (lf 549499634927362146) (lf 109964048269376)) (node (lf 47832447049751) (lf 98531217785703672605851654) (lf 572024230804963390) (lf 47832447049751)) (node (lf 53330676293657) (lf 14027432081) (lf 3227973) (lf 53330676293657)) (node (lf 468400752277372936) (lf 140202699612375) (lf 105563317338136) (lf 468400752277372936))) (node (node (lf 95118293049477) (lf 106115288604825) (lf 17114718439) (lf 1597540)) (node (lf 18143619751945) (lf 128107668906183) (lf 3252619) (lf 18143619751945)) (node (lf 123705863905425) (lf 531472590289027094) (lf 3227987) (lf 123705863905425)) (node (lf 1925295) (lf 6913040483) (lf 123155772080156) (lf 1925295))))) (node (node (node (node (lf 286725) (lf 15906218125) (lf 57731139264549) (lf 11274715176)) (node (lf 647199) (lf 532509) (lf 17248919785) (lf 13893173320)) (node (lf 88520954929289) (lf 647245) (lf 3178761) (lf 88520954929289)) (node (lf 3422855203) (lf 999917878962077846) (lf 3318163) (lf 3422855203))) (node (node (lf 4630585349) (lf 1369129474381381648) (lf 4353900032388126785574) (lf 1695916)) (node (lf 10805715081) (lf 35738289045536) (lf 549504032302579762) (lf 139653412798566)) (node (lf 1286173) (lf 6241755205) (lf 3211543) (lf 1286173)) (node (lf 95119098552483) (lf 549490837760467026) (lf 425991) (lf 95119098552483))) (node (node (lf 1368199) (lf 12953460881) (lf 7047258185) (lf 15435874356)) (node (lf 29139004497941) (lf 55530505183301) (lf 8255283293) (lf 29139004497941)) (node (lf 1826975) (lf 1695943) (lf 3195197) (lf 1826975)) (node (lf 127005338443943) (lf 53332690034775) (lf 15033491552) (lf 127005338443943))) (node (node (lf 110511187370117) (lf 531458844581576726) (lf 15906726061) (lf 12885721152)) (node (lf 100615985504407) (lf 8486466157489704943750) (lf 140754603065566) (lf 100615985504407)) (node (lf 106113677910173) (lf 6107619411) (lf 3227975) (lf 106113677910173)) (node (lf 101716168335497) (lf 53332690051153) (lf 92369446043676) (lf 101716168335497)))) (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 59930162274341) (lf 109962437656616)) (node (lf 1695889) (lf 35738356211743) (lf 1153052362329948336) (lf 15034081376)) (node (lf 972865490711134344) (lf 745539) (lf 3178765) (lf 972865490711134344)) (node (lf 1368227) (lf 122060220711062) (lf 3309935) (lf 1368227))) (node (node (lf 11074084997) (lf 106114751783081) (lf 130857454854310) (lf 15436447846)) (node (lf 7674638256168252833928) (lf 140750441873568) (lf 974903) (lf 7674638256168252833928)) (node (lf 414348759850450956) (lf 14832771277) (lf 3178789) (lf 414348759850450956)) (node (lf 56627600613411) (lf 1810525) (lf 12885426183) (lf 56627600613411))) (node (node (lf 40133852209157) (lf 3691405347) (lf 15638257833) (lf 13087719478)) (node (lf 1237015) (lf 13758963909) (lf 8188166236) (lf 1237015)) (node (lf 53328528793625) (lf 53331750395977) (lf 3162431) (lf 53328528793625)) (node (lf 6715398561535624495238) (lf 69825498701855) (lf 17046683655) (lf 6715398561535624495238))) (node (node (lf 110512261243017) (lf 12349530278) (lf 69826438324327) (lf 1695811)) (node (lf 118209782210711) (lf 44535120453641) (lf 141304358772929) (lf 118209782210711)) (node (lf 88521223381137) (lf 14765719748) (lf 3244363) (lf 88521223381137)) (node (lf 8560081976655523119240) (lf 53332622934048) (lf 105563585773596) (lf 8560081976655523119240)))) (node (node (node (lf 1204359) (lf 495430047092826150) (lf 486444291670442020) (lf 126455112319016)) (node (lf 1187857) (lf 69823216672815) (lf 974947) (lf 17046683727)) (node (lf 972878685320454280) (lf 1794253) (lf 3244303) (lf 972878685320454280)) (node (lf 55528894275619) (lf 119311441666201) (lf 3219847) (lf 55528894275619))) (node (node (lf 882795696314450053) (lf 97318390276241) (lf 130857387475110) (lf 548916)) (node (lf 5570207763) (lf 1597507) (lf 7986798679) (lf 5570207763)) (node (lf 4228128799) (lf 15906611405) (lf 3227943) (lf 4228128799)) (node (lf 56628540137507) (lf 6510321693) (lf 1105987) (lf 56628540137507))) (node (node (lf 40134926016521) (lf 29140413874196) (lf 1925227) (lf 139650191573046)) (node (lf 47830836387863) (lf 1630279) (lf 69826438225983) (lf 47830836387863)) (node (lf 53328528777233) (lf 14027432137) (lf 3350935) (lf 53328528777233)) (node (lf 216195324652584968) (lf 123710025195735) (lf 11543969816) (lf 216195324652584968))) (node (node (lf 95117487743109) (lf 106115288719529) (lf 13503584176538449985582) (lf 14362894422)) (node (lf 1253401) (lf 468418346611163144) (lf 3187075) (lf 1253401)) (node (lf 123705863938193) (lf 52232641372183) (lf 3178833) (lf 123705863938193)) (node (lf 1433773) (lf 8302034753247350751392) (lf 10469629980) (lf 1433773)))) (node (node (node (lf 873787397950718084) (lf 35737416622121) (lf 61029808365639) (lf 12886310976)) (node (lf 3288604689) (lf 11732696719070564040734) (lf 1007667) (lf 139652339056726)) (node (lf 1302675) (lf 1679437) (lf 3178773) (lf 1302675)) (node (lf 55528894275589) (lf 123709622395033) (lf 11274616839) (lf 55528894275589))) (node (node (lf 319495) (lf 11879686289) (lf 57731273498665) (lf 1695796)) (node (lf 1237139) (lf 811075) (lf 1007723) (lf 1237139)) (node (lf 423372451981025302) (lf 647239) (lf 3244337) (lf 423372451981025302)) (node (lf 88859811120685952352403462) (lf 15101305037) (lf 1105999) (lf 88859811120685952352403462))) (node (node (lf 79791760605864921497911300) (lf 30239992635415) (lf 1941739) (lf 12885549120)) (node (lf 84023517438318590189256710) (lf 98531217821735768159698950) (lf 572024230268092478) (lf 84023517438318590189256710)) (node (lf 53330676293649) (lf 15101206729) (lf 3260741) (lf 53330676293649)) (node (lf 468400752277356552) (lf 140202699579551) (lf 13087473688) (lf 468400752277356552))) (node (node (lf 112711552966797) (lf 101717040758936) (lf 16040911023) (lf 15436636262)) (node (lf 17593863946260) (lf 7969930299079227113608) (lf 3260675) (lf 17593863946260)) (node (lf 123708011454617) (lf 531476438915268630) (lf 3277139) (lf 123708011454617)) (node (lf 1925283) (lf 7181475939) (lf 10469802012) (lf 1925283))))) (node (node (node (node (lf 548869) (lf 1062946280693858444) (lf 59930162520101) (lf 105564391079976)) (node (lf 647215) (lf 434205) (lf 17248886961) (lf 139651399532616)) (node (lf 119307817394327) (lf 630851) (lf 3211529) (lf 119307817394327)) (node (lf 6644080675) (lf 122060287959190) (lf 3211631) (lf 6644080675))) (node (node (lf 2483200005) (lf 97318524526761) (lf 4353927054535982366758) (lf 14362706006)) (node (lf 14026940553) (lf 141300197695649) (lf 1040503) (lf 14026940553)) (node (lf 2214830101) (lf 7315497029) (lf 3277079) (lf 2214830101)) (node (lf 95119098552453) (lf 14967087323) (lf 1105972) (lf 95119098552453))) (node (node (lf 1630343) (lf 3691421747) (lf 7047258153) (lf 17046683700)) (node (lf 29138736029701) (lf 55530236715013) (lf 1007725) (lf 29138736029701)) (node (lf 14966579351) (lf 1827023) (lf 3244349) (lf 14966579351)) (node (lf 127005875314855) (lf 69825498701915) (lf 819207) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 531454995955236886) (lf 15906480301) (lf 126456722931776)) (node (lf 118208171548823) (lf 1646665) (lf 17114710238) (lf 118208171548823)) (node (lf 106113677910169) (lf 5839151123) (lf 3342663) (lf 106113677910169)) (node (lf 97318121808009) (lf 53332690051105) (lf 11544002588) (lf 97318121808009)))) (node (node (node (lf 1106053) (lf 4228243495) (lf 486445941139456068) (lf 11274936360)) (node (lf 1695903) (lf 69823350956087) (lf 1153052362061512880) (lf 819279)) (node (lf 972878685320454294) (lf 12175328519692063703106) (lf 3195149) (lf 972878685320454294)) (node (lf 1351717) (lf 15101272279) (lf 3342703) (lf 1351717))) (node (node (lf 13221568645) (lf 11879702697) (lf 1071984270166769830) (lf 17047060606)) (node (lf 1204243) (lf 140750441808032) (lf 8523800679) (lf 1204243)) (node (lf 14832378013) (lf 15906513101) (lf 3227941) (lf 14832378013)) (node (lf 30239724216359) (lf 6510321755) (lf 12886007872) (lf 30239724216359))) (node (node (lf 40134925950981) (lf 3691405331) (lf 128108608430249) (lf 12214460470)) (node (lf 30238247673875) (lf 13490495621) (lf 2089087) (lf 30238247673875)) (node (lf 53330676293663) (lf 53331750395921) (lf 3244351) (lf 53330676293663)) (node (lf 8486285992611741450374) (lf 69825364451415) (lf 17046757502) (lf 8486285992611741450374))) (node (node (lf 1207006482650996740) (lf 12349530262) (lf 69826438324271) (lf 1597519)) (node (lf 6715326495144419672198) (lf 44535120437257) (lf 17248821441) (lf 6715326495144419672198)) (node (lf 106113677893785) (lf 1761367) (lf 3260747) (lf 106113677893785)) (node (lf 8560118005452542083208) (lf 53332622835744) (lf 10469531676) (lf 8560118005452542083208)))) (node (node (node (lf 1335431) (lf 1450159) (lf 486445941139210276) (lf 139649252048936)) (node (lf 2214731785) (lf 69823216672799) (lf 974899) (lf 17047347326)) (node (lf 1302685) (lf 1794255) (lf 3260687) (lf 1302685)) (node (lf 29139809902597) (lf 15101272265) (lf 10201653272) (lf 29139809902597))) (node (node (lf 1105927) (lf 11879686313) (lf 1908841) (lf 1597492)) (node (lf 3422740499) (lf 565315) (lf 7986798647) (lf 3422740499)) (node (lf 6375612447) (lf 8707854109071898083468) (lf 3309863) (lf 6375612447)) (node (lf 56628540203047) (lf 12839366271999406604316) (lf 1597575) (lf 56628540203047))) (node (node (lf 40134926082057) (lf 1499191) (lf 7449976939) (lf 12885450816)) (node (lf 47832447000599) (lf 56630687899719) (lf 572024230805094494) (lf 47832447000599)) (node (lf 35736342700049) (lf 114912724066449) (lf 3178821) (lf 35736342700049)) (node (lf 468400752277372964) (lf 140202833862871) (lf 10200973336) (lf 468400752277372964))) (node (node (lf 95118293082253) (lf 106115288719513) (lf 16040943847) (lf 15033983072)) (node (lf 18143619768341) (lf 468418346611146760) (lf 3195139) (lf 18143619768341)) (node (lf 123708011454621) (lf 531476438915366982) (lf 3211601) (lf 123708011454621)) (node (lf 1417379) (lf 9445746397716005126304) (lf 13892812828) (lf 1417379)))) (node (node (node (lf 1089541) (lf 35737416572945) (lf 61029808136231) (lf 1409091)) (node (lf 5436088337) (lf 1581121) (lf 811091) (lf 15033204832)) (node (lf 1794207) (lf 5436448837) (lf 3195157) (lf 1794207)) (node (lf 10773132748219717271556) (lf 1008925627905540248) (lf 11275395112) (lf 10773132748219717271556))) (node (node (lf 581639) (lf 106114751733905) (lf 7047274569) (lf 14362001460)) (node (lf 15944596496403) (lf 1614019) (lf 1007707) (lf 15944596496403)) (node (lf 1319071) (lf 778319) (lf 3309873) (lf 1319071)) (node (lf 100616656707747) (lf 15101304989) (lf 1695879) (lf 100616656707747))) (node (node (lf 84122371432581) (lf 34638307581975) (lf 1941613) (lf 13893107776)) (node (lf 84023517546408279781031942) (lf 127008023060679) (lf 572022031244836926) (lf 84023517546408279781031942)) (node (lf 87045020344130017658339344) (lf 14027399313) (lf 3342661) (lf 87045020344130017658339344)) (node (lf 92919941079177) (lf 8265145767599913156766) (lf 10201194520) (lf 92919941079177))) (node (node (lf 918828891648401540) (lf 105565532782744) (lf 17114718383) (lf 17046683715)) (node (lf 13745371906056) (lf 8560226109437932765320) (lf 3285391) (lf 13745371906056)) (node (lf 123708011454609) (lf 122610110881943) (lf 3342675) (lf 123708011454609)) (node (lf 11879686309) (lf 6778806307) (lf 126454307012636) (lf 11879686309))))) (node (node (node (node (lf 286739) (lf 3288719399) (lf 55531981545509) (lf 11274838056)) (node (lf 9961593105864873607174) (lf 173727132581916) (lf 1153052362330144944) (lf 14362001487)) (node (lf 119309428007049) (lf 745551) (lf 3227913) (lf 119309428007049)) (node (lf 441380253823434787) (lf 118761685827734) (lf 3244399) (lf 441380253823434787))) (node (node (lf 4630683653) (lf 106114751783085) (lf 131407277777095) (lf 15033794656)) (node (lf 14027071633) (lf 106115221553312) (lf 974951) (lf 14027071633)) (node (lf 6241394717) (lf 7315628109) (lf 3326231) (lf 6241394717)) (node (lf 1368103) (lf 1810651) (lf 12214255623) (lf 1368103))) (node (node (lf 1122313) (lf 3557187619) (lf 7047028777) (lf 105565330604086)) (node (lf 10182728842672787832836) (lf 11953832472922519257092) (lf 1007709) (lf 10182728842672787832836)) (node (lf 1318945) (lf 1958095) (lf 3277117) (lf 1318945)) (node (lf 127005875298467) (lf 69825498701911) (lf 1106020) (lf 127005875298467))) (node (node (lf 110511187435657) (lf 531458844581478422) (lf 130307833036972) (lf 139650862661696)) (node (lf 118209782161559) (lf 44535120453701) (lf 17249067233) (lf 118209782161559)) (node (lf 123705863954585) (lf 6107586579) (lf 3162443) (lf 123705863954585)) (node (lf 128105521160357) (lf 53332689952801) (lf 10469408796) (lf 128105521160357)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 486445941139456036) (lf 13892911144)) (node (lf 1695919) (lf 69823350956079) (lf 1153051262549885104) (lf 1695844)) (node (lf 972878684850667656) (lf 1695949) (lf 3162383) (lf 972878684850667656)) (node (lf 29139809902627) (lf 14564384969) (lf 3252619) (lf 29139809902627))) (node (node (lf 13221601413) (lf 12953460911) (lf 127558852591782) (lf 12214255668)) (node (lf 1543675923) (lf 1153027619828400288) (lf 8523800663) (lf 1543675923)) (node (lf 120957017759884) (lf 15906480325) (lf 3326245) (lf 120957017759884)) (node (lf 56628003282983) (lf 53332555816989) (lf 548871) (lf 56628003282983))) (node (node (lf 22541666230281) (lf 3557187621) (lf 15638012073) (lf 13893025846)) (node (lf 47830433718291) (lf 13758931077) (lf 69827243663455) (lf 47830433718291)) (node (lf 53328528777241) (lf 53331750363153) (lf 3277119) (lf 53328528777241)) (node (lf 1384489) (lf 69825364418591) (lf 85772107743256) (lf 1384489))) (node (node (lf 1207006483456303108) (lf 101167352037526) (lf 69826438291503) (lf 1695939)) (node (lf 7895918115861830975622) (lf 468418346611163204) (lf 141304291655872) (lf 7895918115861830975622)) (node (lf 123705863938201) (lf 52232641470535) (lf 3293515) (lf 123705863938201)) (node (lf 8560118009301034123400) (lf 53332488618016) (lf 13087506460) (lf 8560118009301034123400)))) (node (node (node (lf 1597587) (lf 1433767) (lf 1892455) (lf 1409076)) (node (lf 3288473609) (lf 11732417495893667069982) (lf 1007715) (lf 14362116182)) (node (lf 1286291) (lf 1925327) (lf 3293455) (lf 1286291)) (node (lf 55528894308389) (lf 15101272217) (lf 10469212167) (lf 55528894308389))) (node (node (lf 73735) (lf 106114751766673) (lf 7047274597) (lf 13422362676)) (node (lf 5570224147) (lf 581699) (lf 7986667575) (lf 5570224147)) (node (lf 4228112407) (lf 1695823) (lf 3326247) (lf 4228112407)) (node (lf 88858040197222780681601030) (lf 15101305051) (lf 13422878792) (lf 88858040197222780681601030))) (node (node (lf 79790579942186610048679940) (lf 34638307680295) (lf 7449960547) (lf 13087801408)) (node (lf 47832446984211) (lf 98530627489893313900199942) (lf 572024230805094462) (lf 47832446984211)) (node (lf 53328528744465) (lf 15101206733) (lf 3195205) (lf 53328528744465)) (node (lf 468396903785332744) (lf 140202833862815) (lf 100065759117336) (lf 468396903785332744))) (node (node (lf 112711552868493) (lf 101717107875993) (lf 17114718443) (lf 819267)) (node (lf 18143619768329) (lf 119310502125765) (lf 3227907) (lf 18143619768329)) (node (lf 106113677861009) (lf 531476438915366934) (lf 3342673) (lf 106113677861009)) (node (lf 1925293) (lf 9445746396616225063072) (lf 117658213859356) (lf 1925293)))) (node (node (node (lf 1409359877) (lf 1369121227842846736) (lf 4353927054535982596166) (lf 1597612)) (node (lf 5436219409) (lf 4362592305) (lf 811059) (lf 139653010145376)) (node (lf 1794195) (lf 6241787981) (lf 3227925) (lf 1794195)) (node (lf 10773348921001831055364) (lf 6376104027) (lf 1409031) (lf 10773348921001831055364))) (node (node (lf 1122439) (lf 12953460905) (lf 7047274537) (lf 15033172020)) (node (lf 29138736029715) (lf 1630403) (lf 8523833451) (lf 29138736029715)) (node (lf 10805829783) (lf 909391) (lf 3326257) (lf 10805829783)) (node (lf 127004935774371) (lf 14832738461) (lf 14362001415) (lf 127004935774371))) (node (node (lf 92918464454789) (lf 279253416822489110) (lf 7315742821) (lf 117660629778496)) (node (lf 100615582834835) (lf 7896134315035445444742) (lf 17181958382) (lf 100615582834835)) (node (lf 87046201075363972919820304) (lf 15101206673) (lf 3162439) (lf 87046201075363972919820304)) (node (lf 128104447402149) (lf 9371954918371161129118) (lf 13892780056) (lf 128104447402149))) (node (node (lf 253969) (lf 4362510365) (lf 140203773485287) (lf 17047249022)) (node (lf 17593863946248) (lf 8560262138234951729288) (lf 3326211) (lf 17593863946248)) (node (lf 8265006124671624741008) (lf 122609976533143) (lf 3277149) (lf 8265006124671624741008)) (node (lf 15906250925) (lf 7181492323) (lf 139648446742556) (lf 15906250925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a961bb84a104c5 0xa2e06c83c90516 0x1a9e25b80d506f1 0x6c4210849f04c1) (w 0x112c0e281ee8d53 0x143c2c885388d57 0x13fa10fc087043e 0x15aa27fc00b0a02)) (q (w 0x2c18684f70b1e 0x2c27c84f68d5b 0x13d42c9851089ef 0x1aa227cc00b010e) (w 0x6c413046a9896a 0x1ac611c82ac8d5f 0x1462359c3b307d5 0x1594280c0870a02))) (q (q (w 0x108424f82648a33 0x164428146b5896a 0x1ade043805b0a1e 0xfaa35cc1b10841) (w 0x2ec07646bb878e 0x164c2b440ed8282 0x1af6043830d0a22 0x1a7235fc1430241)) (q (w 0x104234ec66302f6 0x18c2360c3f9086e 0x8fc30d46c384f2 0x5ec08546c5846a) (w 0x1b2611580908d8f 0x8ae11581c103dd 0x982365c1c104d1 0x1b3e25586cd848a)))) (q (q (q (w 0x6c15e82bf05fd 0x1b4e12282528da3 0x18da36ac2dd070d 0xa3426b46d7889e) (w 0x1b6e0e080908db3 0x6260f7818903e1 0x138236ec3c709b1 0x15a418646df87aa)) (q (w 0x7cc08a80908dc3 0x1362372c0750dc7 0x136a373c4950936 0xbba26dc4dd0922) (w 0xf7a26ec2f10132 0x1032374c1430752 0x6da22bc45508ae 0x103a375c1d10302))) (q (q (w 0x159c18646ed87f2 0x8bc04844f389e6 0xb3417f422f8486 0x8b4048406380c6) (w 0xbfe0718090845b 0x31c27885910a35 0x16242a7451b8016 0x9e415745678a2a)) (q (w 0x75a377c177047a 0x752378c1b10882 0x992379c43b0362 0x1aba37ac0390076) (w 0x15407e46af896a 0x1be60d884228def 0x108a37dc07b0409 0x13f42b646fd834e))))) (q (q (q (q (w 0x15b62bf84fd861a 0x7a22bfc44f091d 0x63412946ff8206 0x1c0e13b826c8e03) (w 0x129c351470581ce 0x1c1e0b6812e8d47 0x53c384c0550201 0x1c36073826c8e17)) (q (w 0xc32387c3e501f5 0x12ac329456b8ad6 0x1c461fc841e8ca7 0x242288c511010d) (w 0x108a113c237044e 0x12dc131471385aa 0x65c369471581aa 0x34406684f88e2f))) (q (q (w 0x199e14086668e33 0x99238dc34f05e5 0x69c138471d848a 0x15c62b8830c8e3f) (w 0x10a2365c2730d95 0x163c283472188f2 0x1c8e03581ee8a0f 0x2a2acc58f0ab1)) (q (w 0x4ba392c59109e2 0x1b8c372872782d6 0x1c9e03a87268dcb 0xdd2394c4b909b1) (w 0x10aa395c3630786 0x1232396c1c308f6 0x1b22397c3470682 0x111c2db46c9847a)))) (q (q (q (w 0xd1427147318b3a 0x12943514733868e 0xe961d283808d47 0x1b6a39ac1c104d5) (w 0x1b6e136826b01c6 0xc0239bc0e70709 0x11e42464739808e 0xa142f2473b8892)) (q (w 0x8fc13c82a68e7b 0x1d0612286ae8e7f 0x194a3a1c1970c51 0xdcc2114653894a) (w 0x14562c4851486e7 0xa642b3c567010d 0xe2616e83888e8b 0x14a628785910a51))) (q (q (w 0x61a0aec08702ba 0x14a404347478352 0x1d2627482ac8a53 0xab23a5c115045d) (w 0x1af23a6c23909da 0x1d323a7c3cf079a 0x1d2c156474d82ea 0x11de23b84de8e97)) (q (w 0x1d46020804304d1 0x9c23a9c2850bd5 0x9b23aac0410086 0x9d4155475781d6) (w 0x15a42c985848eb3 0x2422b4c30d08e2 0x14aa114c23b0452 0x2c0cf84f10b22)))))) (q (q (q (q (q (w 0x1616074826c89e3 0x103a3adc4b90995 0xf04272475d893e 0x1d8604c81da8ebf) (w 0x2a3b1c1b103ad 0x159c14b44f589ea 0x145628a80868acf 0x10823b2c2dd0851)) (q (w 0x104076476787f2 0x1ba61a286e881db 0xb7a170c2bf05c1 0xafc17142df857e) (w 0xf761a283dc85c7 0xf7a168c2bd05a1 0x10c0e543df868a 0x73602181cc8397))) (q (q (w 0x3ba078c04101e1 0xd041b040ef8082 0x1cb6225872c86c3 0x37206dc03901b5) (w 0xf416b40dd8072 0xb6601e82d885af 0x15a16dc03d05b5 0xdc02c4057806e)) (q (w 0x16e01b805a80b3 0xb22163c2b5058d 0xcf41e842c9856a 0x11c619f847087a3) (w 0x11ca1a8c33906a1 0xae41b44473867e 0x6e601d81b886d3 0x6ea0dbc03b036d)))) (q (q (q (w 0x9cc11541bb8076 0x1bb621b86ec8457 0x18a375c0370dd5 0xdc35b40638732) (w 0x15a619f85688d6f 0x1c62145c4b70515 0x9dc36d47198072 0x2e27d800a8db7)) (q (w 0x21a27dc513010d 0x145c043450f8a1e 0xc362b7830c810f 0xda2289c57b06d1) (w 0x15e41b445178afa 0x157e2c8855e86d3 0x143a2a5c5910a95 0x164c286450f8b22))) (q (q (w 0x14762c9851c8a1b 0x155a2a1c5930a85 0x164c27a45578b26 0x15be2c986e089eb) (w 0x147a2b1c58f0ac5 0x163c296451f8b1e 0x14ce2c785328a5b 0x156a1b4c58f06d1)) (q (w 0x1624005455b8b12 0x21e2c180868017 0x1422186c5830619 0x154c29345098aa6) (w 0x14be2a9852e8a4f 0x14fa29bc5530a6d 0x154c2a4453f8aa6 0x15462a985508a93))))) (q (q (q (q (w 0x6a15ec2bd0035 0xacc00d43118622 0xafe15f801a8567 0x6a2a9c5b10035) (w 0x19bc00d45798cda 0x15f6334801a8af7 0x6a2c1c61f0035 0x19fc00d45898c12)) (q (w 0x164633c801a8b1f 0x6a2c9c5ef0035 0x19cc00d45b18cf6 0x182631a801a8bdf) (w 0x6a30fc6570035 0x176c00d46358c96 0x6e33a801a8bb7 0xc6200bc0170631))) (q (q (w 0x6418c40118022 0xc662da83188033 0xb6216bc2b705ad 0xadc16d42d9856e) (w 0xb5e19d82d685b7 0xb6a16cc33b05b1 0x16f42bd42db8676 0xb861a182e08af7)) (q (w 0xb8a16fc34305bd 0x16cc15942e38686 0xafe02282be8567 0x15e22a9c0350aa5) (w 0x16f418c45798b76 0x15f62db857c8633 0x16222c1c5a10b05 0x17342c745898b3a)))) (q (q (q (w 0x16462e385908b1f 0x16c22c9c5990b25 0x17042f745998b92 0x16d62d286088b63) (w 0x18d22f7c5ad0c3d 0x16542ed46098b52 0x6e2e1801a8b2b 0x17ba2e1c4e90e95)) (q (w 0x19740fa81f7002e 0x176e32e81f70022 0x14ac2b58461033d 0x2420cfc72509ee) (w 0x15ee0f981f50af6 0x17ea30fc24504c5 0x128a31ac5e3032e 0x13f428984ff07fa))) (q (q (w 0x192e1e283c70ae2 0x129435181c70b1d 0x91c12484f68caf 0x19a60fb8016848f) (w 0xa9c11380e304d9 0x15e427c466d84ea 0x78c08642b38566 0x69c13280cb0216)) (q (w 0x50405d80f083c7 0xcec28c82da81e3 0x19ce0d487188cdf 0x19ca33ac0d50cbd) (w 0x5c2c94673835a 0x642c146798032 0x3b41c2467b802e 0x21c2c584708cff))))))) (q (q (q (q (q (q (w 0x5c00885ee8dc3 0x442da474b8032 0x19ea3b4c019002e 0x1240eb467b8022) (w 0x13c0ab81008ed7 0xf141e586bc8edb 0x10ec1fc84228edf 0xb623b8c4b50362)) (q (w 0x1b723b9c4fb0ac6 0xd2c3b746dd895e 0xf7c1c04775869e 0x5c304477781d6) (w 0x1de632780190022 0x15ca3b4c63b0ed1 0x103a3bdc35109e6 0xe1a3bec3f90876))) (q (q (w 0x4433c47778eee 0x1d2e32e874a8cf3 0x16223bfc0cb04e1 0x183c0088019002e) (w 0xae415d84a28f03 0xcfc19e84d48f07 0x57e294815e8f0b 0x14a6099813509b1)) (q (w 0x1e1e10e81550545 0x1e2619c833d07d9 0x1e2e01c803701fd 0x75a3c6c4010845) (w 0x840ec478f80aa 0x4dc07d479183aa 0x103a3cac14b0f27 0xa4c28847978322)))) (q (q (q (w 0x6040ec4799852a 0x6640ed479b83b6 0x55427d479d8092 0x1e5e1fe87968f3f) (w 0xfa23d0c6f50b4d 0xbca3d1c339067a 0x15b41da47a580aa 0x52c06880fe876b)) (q (w 0x1e9e11081d88adb 0x3fa3d4c53d0441 0x8843cd47ab81ba 0x144404384f50a7a) (w 0x1e6e0e3842a8a7b 0x1af23d6c079025d 0x13da3d7c5970bda 0x108a3d8c56b07fa))) (q (q (w 0xfec20647b3893a 0x1ede10585688f6b 0x1ee6107820b03a9 0xac23ddc0e90da9) (w 0xf1c26a42b18472 0x12c426c47bd895e 0x1f0625c87bf851a 0x1be23e1c1b103b1)) (q (w 0x127c35746f9896a 0x13d237cc4410df2 0xe1a3e2c24b049a 0xd9435647c781ce) (w 0x72417f47c986c6 0xbfe13a826b04da 0x4023e5c49b09ad 0xb5a3e6c0490182))))) (q (q (q (q (w 0x108420f81af0a32 0xb5c2b1856a8a33 0x91414682628f9f 0x8b6120822c8fa3) (w 0xcd23e9c19b04a5 0x158416b435386a6 0xf041c247d589ea 0xb5437c47d78196)) (q (w 0x1f660ac82a28df3 0x1df23edc2d306f5 0x12841bb477d832e 0x13523eec0d50e2a) (w 0x127420f47df8982 0x1f8e06583828fc3 0x1f9625f84c10d79 0x10323f3c1c704e1))) (q (q (w 0x125c26547e98582 0x1fb60a786b28fd7 0x1fbe14782910d79 0x10323f8c1970829) (w 0x51c15347f38fd6 0x1fde1d6856a8feb 0x14423fcc4a106f1 0x6a427c47fb8f8a)) (q (w 0x2fc27a44f9835a 0x8d424347fd818a 0x20063d983748fff 0x200e04c809507d9) (w 0x1f1a402c47909bd 0xe3c1c047c785ba 0x1b6625c86d8900f 0x10aa404c1630121)))) (q (q (q (w 0x11d43b2480b88ea 0x20260b88808901b 0x13ea407c19309ed 0x4e427d48118a66) (w 0x8241f783eb013e 0x44c09f810e9027 0x205e1468728902b 0x1c963928555058d)) (q (w 0x20661d783c507d1 0x206e092812907dd 0x20760738391070d 0x128a3d8c3fb0f61) (w 0x207e2b58513097e 0xebc410c3c507d5 0x92405f8252875f 0xb742184823832e))) (q (q (w 0x17d433c4431889a 0x31402581008beb 0x20961cc836a8cf3 0xbe621582f90865) (w 0x1c22077c14101dd 0x1ac0f8482782b2 0x20ae1e584d89053 0x20b625887990a22)) (q (w 0xa9a417c47d09bd 0x11c0f848319012 0xa3c23784d69067 0x5040484835895a) (w 0x9ac0e08831047a 0x2ec077423d84da 0x20c63d9837881df 0xfba41bc1a503e1)))))) (q (q (q (q (q (w 0x135241cc14f0766 0xa042ec483b8972 0x1b7424c8374907b 0xb14356483f878e) (w 0xfe438948418586 0xd3c1f644398872 0xd3c0ad83ee8e27 0x1d5e3ab80909087)) (q (w 0x1f3a16fc04505bd 0xde23e7c3c7078a 0xdf417d47e18fc2 0x4b4090484586fe) (w 0x7f410080ab066a 0x1cc00780310056 0x6400b858e801f 0x66c20841fd8d2a))) (q (q (w 0x1243fd4847858a 0x62c0e647fb809e 0x1a5400881fc9093 0x1e408b858e83fb) (w 0x114170484b825e 0xb8e02282e285c3 0x203233dc6230cf5 0x195c329480d8892)) (q (w 0x19be01e866e8caf 0x1eba426c4e9105d 0xae43e447af8be6 0x1c9615a87248f93) (w 0x1f3a11ec2730479 0x12cc3f047cf867a 0x1dbe19e876e8fc3 0x1d3a159c5530565)))) (q (q (q (w 0x12dc3ee4553867a 0x13e601d84f88e9f 0x20fa352c4b70d49 0xcf43ba47dd895e) (w 0x20fe15a88408eeb 0x204a3fdc0370ff5 0xcf432548138f12 0xd0c1a3842c8c97)) (q (w 0x10c022842c9083 0x1f3e15b87ce909f 0x192a428c0510e35 0x12c43e8464b8f06) (w 0x214e37386ae8fa3 0x13da42ac0d505b5 0x3720c7c195031e 0x37242bc5150a4a))) (q (q (w 0x2bc07f4859815e 0x5c4038812e90b7 0xefc1dc877880e3 0x45c0fd860890bb) (w 0x21740fb86188c13 0x217e043858a90bb 0x21860ab804f01fd 0x218e26c821109a9)) (q (w 0x1de2432c0790409 0x1ec03c81190c12 0x182642e8619025e 0xcb6246832d090d) (w 0x16a440481f30c31 0x1d82304c6090c9e 0x1d741294761813e 0x3f43fe85108ef3))))) (q (q (q (q (w 0x14c38d47fd90c2 0x217614085d48e37 0x91438a486782b2 0x21ae140866090d3) (w 0x219c151486d8c7e 0x21be25c86dc90cf 0x103a438c3bf0669 0xa043234873831a)) (q (w 0x21de191856890eb 0x21e624f849304c1 0x97a43dc3d505bd 0x180a12fc267092a) (w 0x5c409742678502 0x1904222860290fb 0x1a2c1d985f490ff 0xc5c187817b02da))) (q (q (w 0xe2c3444881862a 0x220e07f80cb01aa 0x51c44085df00aa 0x22161a18345055a) (w 0x1974443c2810c75 0x12e426588851113 0x1a4442084490d06 0x22143998694910b)) (q (w 0x73c0e588410906 0x193c348845d011e 0xc3c23381ff03ea 0xd1c272408f862e) (w 0x1b3431d4885868a 0x11c44146cd8956 0xa9444081f10bbe 0xecc2fa812f028e)))) (q (q (q (w 0xa3432e84ed0d16 0xc3c26583ab0d9a 0xd0c18a8317068a 0x1a5425c8841034e) (w 0xd1c1a0848d110a 0x80c047860f0896 0xc3c233820103fe 0x193c348845d062e)) (q (w 0xd1c1a18428811f 0x32c38f81d68d9b 0x15407f863b032e 0xab40a388810bbe) (w 0x183c26588870cba 0x1124241844b0d06 0x1a5425c86cd086a 0xd141a3808f09ca))) (q (q (w 0x119c0ff868f08ba 0x23e18b830f0d22 0x9cc31d877d0c1d 0x1a3c443865d0552) (w 0x934066826488cf 0x22042ef87250d9b 0x12e42658323055a 0x6640d884b50b72)) (q (w 0xb94376840d0f2e 0x1a3c1fc841708a2 0x183c3998695086a 0xda4005881e8e3f) (w 0x177c07d80cd01aa 0xab41d081471102 0x132c0c982510586 0x128c376840d108e)))))))) (q (q (q (q (q (q (q (w 0x113c341863b048a 0x1ccc34a84b90e3e 0xfe433585b9066e 0x193c25a84350d1e) (w 0x11740ff848308ce 0x183a1d0c08f1112 0x9443be81011066 0xa9444085df0dda)) (q (w 0xeac2fa812f028e 0x12e431d84cb050a 0x1cbc44484e90d2a 0x7fc101868f0742) (w 0xc5418b830f0402 0x23e311808f08ba 0x1a520ffc18d0dd9 0xd141a384b909ca))) (q (q (w 0x80e27487328403 0x4ba152c19703ad 0xba40eb407d80fa 0x1b741bb837504ba) (w 0x1fd41f543a1878e 0x9d43864467878e 0x119c44082a68907 0x13a434a84830d12)) (q (w 0x119e3458275090a 0x121624582390c45 0x23c1a0834708ce 0x1216276848488cf) (w 0x23c1a0834708ce 0x23c1a3848488cf 0x81c0eb471f8682 0x31429e825103b6)))) (q (q (q (w 0x3fc0a5863b017e 0x1a0c02a86f710c2 0xe041c5838f0196 0x16e41a18337068a) (w 0x177c38f868b0cd6 0x1cbe21a865d08ce 0xcdc3b687950acd 0xcdc2b347338b72)) (q (w 0x11ac2b747958b72 0xd4422485750d22 0xeb41d880550d06 0x34c1f583ed01fe) (w 0x19ac19b87950296 0x63c0ed40d3878e 0xa5c1f6854d013e 0x34c03f804f02ae))) (q (q (w 0xf1c21a866b0b72 0x20ec4318733017e 0xf1c31d820110de 0x1a2425482030d2a) (w 0x177c38f868b0e5e 0x34e32e825508ce 0x1ff42b288550e35 0x3142b684ff09f2)) (q (w 0x16e419b80551046 0x6b40d881a90cd6 0xe441c042018e2e 0x1c7e1a1834508cf) (w 0x12741b288470a35 0x1b741e3825d06ee 0x8042ef871f0d12 0x1a0c31d8717050a))))) (q (q (q (q (w 0x6c434884490d1e 0x12ac33585b90352 0x10d410186950972 0x80632e80d30c9e) (w 0x2bc416851d018d 0xa14132804d00a6 0xcdc1228717054a 0x1a3c34184b90b72)) (q (w 0x3cc21a84ab0892 0xdc61b884228a37 0x1a4434783f90946 0x18ec12282650a36) (w 0x10d425586dd0526 0x197410186950972 0x32c1c883828a37 0xd0c1a2824504ca))) (q (q (w 0xd141c543838956 0xe0c31d43438686 0x34c327851b0d12 0x75c01280fc868b) (w 0xa5441687fb0f8a 0x99412f88610526 0xcde33585b9066e 0x1a221c1c5390441)) (q (w 0x177c19b80cb0686 0x80c34a84b9068a 0x1974069864f0956 0x177c19b80d5086a) (w 0x1a5425c8201068a 0x12ac32e84350406 0x1a2a069c0d30c9e 0xd041a380d3090a)))) (q (q (q (w 0x15ea069c65d011e 0x22e2de808d0116 0xc5c14281170be9 0x2192046c30f062a) (w 0x17d4046808b034a 0xc3c31d8623050a 0x8fc3078315062e 0x23c32e80d30c1e)) (q (w 0x2360d8825e8117 0x13ea045c8870115 0x9ba02cc0590a0e 0x8e444440d381be) (w 0x23c1a083470912 0xdea045c6230116 0x62c0e5408f8196 0x8061fe81868397))) (q (q (w 0x1de2101c8110375 0x4941f5426f832e 0x148406441258252 0xb541ba430f8016) (w 0x2fc06284fe862b 0xfac18f83ec862f 0xee41df85da863f 0xa142f5861b066f)) (q (w 0x3fc0a5853c8683 0x2a40f7434390c2 0xa042f540a5814a 0xb3c1b540a9850a) (w 0xd1e140861a868b 0x1b8a048c08b0121 0x22c11744858116 0x146e04586e4845f)))))) (q (q (q (q (q (w 0x1b6a114c08b0451 0x22c2e1453d8116 0x16e6045866c8af7 0x89a00cc08b0031) (w 0x22c33442278116 0x5e04580168b7b 0x8b2008c08b0021 0x22c17f422d8116)) (q (w 0x170e045880885ff 0x8f22efc08b0ead 0x22c364423d8116 0x183e3a186008117) (w 0x10aa311c3ab06d5 0x69c134463b88f2 0x197616086228c9f 0x199a334c13701fd))) (q (q (w 0xb341b5466b894a 0x1a0e06580fe8cdb 0x9b4272837d06d5 0x1044160834108f2) (w 0x197c3238197088a 0x12ac14086630cca 0x9f424984a70952 0x18121bec66b01e6)) (q (w 0xdf61be86898502 0x195a1a2c3bf0689 0x1ddc21783b90cda 0xe3c16e84490f76) (w 0x12a434d86a30ca6 0x195e25282850bfe 0x69c103877f0685 0x211c41181db03ae)))) (q (q (q (w 0x111c02a86a1032e 0xa7424986570d0a 0x1a4c33e85cb06fa 0xd0e252869f0ca6) (w 0x5c00c80110b31 0x172e27488048927 0x195e00b80190579 0xfa2336c3450021)) (q (w 0x172c1be467d86a2 0x1d542e146858686 0x18ac274884d0d62 0x129c1be86850ca2) (w 0x17f21a1c3430956 0xd0c342868b850a 0x6400d4343894e 0x16c2342c0170022))) (q (q (w 0x1a3e00880170032 0x18b415682370909 0xdf427681750b9a 0xa142ff84a50686) (w 0x172c34c45cd894a 0x12a425384eb0dbe 0xd0e1be83430b9a 0x184a038c3bf00e1)) (q (w 0x18541be84a70b96 0x9aa1a1c4a50686 0x1a8c1bec1c504e6 0x172e329866b0686) (w 0x18ea2e6c1c10121 0x191c309c1c50896 0x129c25582810cca 0xd0a2e5c5cb0686))))) (q (q (q (q (w 0x18242f4437d86fa 0x172c142837d0c13 0x1d4411e437d8956 0x1944345823d84e6) (w 0x129c1a185cb0956 0xa0432f434386fa 0x10ca2e5c4a906fb 0x64c27f461588fe)) (q (w 0x194e23c842c8ca3 0xf64270466b8896 0x19c0b581128d17 0x14f63a8853c8d23) (w 0x1aaa0e3c1c7085d 0x642c84695845a 0x24234cc011002e 0x5c2ca469b82d6))) (q (q (w 0x1a8e22587fe8d3f 0x1aae0bb81650121 0x1cea1edc3db0121 0xd0c41e46c986ba) (w 0x1740b5810a8db7 0x80a371c4850dbf 0xeac1f542038076 0x45c37185ee8dcb)) (q (w 0x2a41a381f50eaa 0x197c32380e70c8e 0x1b6c25584a90502 0xa041c885d88db7) (w 0x172e2e586db0686 0x1a7e00880190d3d 0x1a7c2ca80710909 0x7d40fb81170eaa)))) (q (q (q (w 0xa142e785d30232 0x172c25583430bae 0x18940b685b880e3 0x1d4438682850bee) (w 0x1c425485cb04ea 0x12ac142860880e3 0x1382038c0710b96 0x64c27a434387b6)) (q (w 0xee41df876887b7 0x7260e482708b97 0x175e431856909a9 0x9dc36dc1c504d5) (w 0x1c3614085b48dc7 0x185a0a6c14d07d5 0x1d5428d471f8502 0x1c7c15086e50a37))) (q (q (w 0x18f41e3886f0dcb 0x1cbe14086450722 0x1cce05482830bcd 0xcec3b9472f8e5e) (w 0x1cbc140863e8eaf 0xd1c1a0851a8e5f 0x18c4054872f0c62 0x54c389472f8e5e)) (q (w 0x1dce25c84d68e27 0x7323bbc2830bf1 0x17920e6c271042e 0x62c138427f84fe) (w 0xfb410e877a8317 0x15a23bfc2a3063e 0xc7c3bf821b05aa 0x17c23bfc33b0546))))))) (q (q (q (q (q (q (w 0x62c0e6479585aa 0x19c41e383748317 0x76a0e6c2b70572 0xa841f547bb9006) (w 0x5723fec7290feb 0xfac1f48529013a 0x85c42447ff90c6 0x133c210480984d6)) (q (w 0x173413444cf892e 0x58434d45cd8ea2 0x2046140863c8d37 0x190a416c3910c79) (w 0x193c21148338502 0x1732327c375093a 0x7040f445cd82c2 0x89411980909083))) (q (q (w 0xfb2119c1a303d2 0xfe43204849813e 0xb4c13881a70846 0x342424855870e) (w 0x7d439381170b6a 0x1ff438f85e70756 0x215431e83c70506 0xa04301843f0e5e)) (q (w 0xa0c37285e68ffb 0xf1c1bb84990dba 0x1ff406580e70c7a 0x39c0c546e58502) (w 0xdec16a83508ffb 0x1fc294813707da 0x13f42b9854f052e 0x11ac1d883ad09e6)))) (q (q (q (w 0x21bc3de88630ffe 0x3cc3fe865f078e 0x195432d841704aa 0x18c414284b90b56) (w 0x179a372c86d0dca 0x172c28d47fd8152 0x1ff4140871f03ee 0x200c0ec45cb8506)) (q (w 0xafc36f809090ab 0x1c6c2b387e70262 0xf0422384d910c6 0x72416983850cb2) (w 0x95407383870f8e 0x45c2d685ab0cb6 0xeac28d83468393 0x72432f83c70ffe))) (q (q (w 0x1cbc07981230972 0x1d4c33285ab0cb6 0x172c37286050c62 0x23c32741c990da) (w 0x18c0c486d0811f 0x626035844f045a 0x23a28dc6e30391 0x1732047c43d05aa)) (q (w 0x1964035811102d6 0x44613b83c7011e 0x43a2e5c7050391 0x1a4404845cd84ee) (w 0x1ac39a85cd01c6 0xa04321808f0c6e 0x1d4413b8811078e 0x172c0e482770e5e))))) (q (q (q (q (w 0x196228dc51b0e66 0x23c06f80e30312 0xb8c32f83c70222 0x72413b872f0e0a) (w 0x18c43a986650b5a 0x72413b851b0db6 0x1914333811190da 0x8743c841118222)) (q (w 0x148c29287c50a2a 0x11bc15b83cb01b6 0x9343738039067e 0x23435488790846) (w 0x10fc14681b10d5e 0x128c268842081b7 0x72619f86e08313 0x1b9c26d84bf0f42))) (q (q (w 0x69c21644d18f7e 0x1dd4177451b88d2 0x173604d88488b97 0x214c046887906e5) (w 0x10521b9c1b1087e 0xa04317464f864e 0x1abe1e387c08d23 0x18ba017c02f05a1)) (q (w 0xe4440846df90ea 0x13440ad877e8dc3 0x1abc37044d1835a 0x134413046df8dbe) (w 0x1b9c26d84bf0982 0x134614586dd0fba 0xe8236fc1110dbd 0x132420a840f093a)))) (q (q (q (w 0x12e43ff8663032e 0x196c1e381230b56 0x18c432c844701e6 0x1b7c32386050cbe) (w 0x21b41cc83910222 0xe401d825e8743 0x8740a882a28dbf 0xf1c37c84d082a3)) (q (w 0x17b42fb85f1051a 0xe6414185e90bc6 0x134608883a10722 0x17ac370c2850c61) (w 0x13461d084d10dc7 0xe8426887770cc1 0x135c23484328743 0x97c13181a70936))) (q (q (w 0x1b96107826089a3 0xb741c480cb09a1 0x104422a883e8713 0x92c126875d09ae) (w 0x982268c49b093e 0x1be6103820b0f96 0x1f8a397c1b10ecd 0x10fc21286b505a6)) (q (w 0xdcc06d47338362 0x93427c40db851a 0x32c38d825f04c6 0xe1400e863705a6) (w 0xf2c2da83890702 0x1ca408b81f50782 0x18e4321887f0e3e 0x36c14685e70c66)))))) (q (q (q (q (q (w 0x36e317828301e6 0xdce13187d70e51 0xa041d0811101b5 0x140206dc2810c06) (w 0x11c42b4858d069a 0x18bc357863c869b 0x44414080db0713 0x1abe25c878281b7)) (q (w 0x1d4608b81f50bdd 0x1d440fb81190cd9 0x1d46318866d868e 0x1d423a9c4c90829) (w 0xe8a1d0c0db0742 0xe8437143a386c6 0xb0420a40db81b6 0x110416a88008743))) (q (q (w 0x1d4608b801a8dc7 0x36c31f80db10d5 0x190422184d081b7 0x27c1f744d18c6e) (w 0x5320adc15b0546 0x10dc388414d8796 0xe2614083888e23 0x67c206475d8722)) (q (w 0x92c12684d108ae 0xf141b984d7093e 0xb3431b84430f7e 0x1e401986410582) (w 0x16d400e8061034a 0x73c38f811703ea 0x12e431c86330b46 0x18bc14682830bce)))) (q (q (q (w 0x4443ae80db0502 0x145a1b9c1110712 0x9743d9438989fe 0x10f416a837b06ea) (w 0x1d76221845689a3 0x11a4332844b0851 0xf1c437883b09a2 0xe6432f865905be)) (q (w 0x19b42f544298722 0x36c3188429050a 0x21b408883730c8e 0x44602984f881b7) (w 0x36c32280db0ccd 0xdce191864e81b7 0x10a626083c509b1 0x134627a850500b5))) (q (q (w 0x128a282c04703d5 0x3fa327c24706d2 0x11a4244466d9006 0x1dde10684208ecf) (w 0x14043b785770cf9 0x19f60d687fa8aef 0x76a3bfc45f0995 0x215a3c1c055088e)) (q (w 0x55428847b38072 0xadc15d841e82ab 0x1f1e22e86ec8f83 0x7623ebc0650225) (w 0x45c2da47dd80aa 0x1f8e0fa812f00f2 0x1f9e15a82bb0819 0x5523cfc1490f3d))))) (q (q (q (q (w 0x14c40dc41498292 0x1ed41fe88790ade 0x1f141314155881a 0x10407580908fff) (w 0x72e10b81ca81d7 0x187a017c331005d 0x12cc21c421780e2 0x187e01e87568873)) (q (w 0x14f238ec0710e39 0x54119453d84ee 0x10ee21d872e8467 0x212a248c491099d) (w 0xaec3d844cf83ea 0xd0614083408e5f 0xd32371c4b30dc5 0x224007434d867e))) (q (q (w 0x15de3d18576801f 0x1cca21dc4b50875 0xc4c00744b5896a 0x12c43e58714801f) (w 0x1d5e08b85988e67 0x10323d8c1c504e1 0xec21147cb88c2 0x1340884801807a)) (q (w 0xc601882bc8223 0x354399851b04bd 0x1cce16282f08a37 0xdda408c40b05e1) (w 0x1fe438a484986c6 0xf401b82f28ff3 0x212e232848e807b 0x1d3a3fcc0d50ff1)))) (q (q (q (w 0x6cc38c474f878e 0x215e1308263036a 0x1656009800d0b29 0x1e123b3c76709a9) (w 0x1cbc20847858972 0x1f8e3f1861690cb 0x16fe33885bf0d79 0x1e22338c3a90d7d)) (q (w 0x1a1c2df46bf82b2 0x1e4e09987928b7f 0x8ee1ac823b1095 0x212e0a183a907b9) (w 0x1fe2435c27d04d9 0xd742bf47f9896e 0x17c0d2803286bb 0x17e3f5840e8067))) (q (q (w 0x4c00680150b05 0x1702116c22d046a 0x20423f5c0450716 0x9fc30b481185b6) (w 0x203e0cd880e84ff 0x21b61df83b90d09 0xde2335c1c50cd5 0x11ca15bc2b70572)) (q (w 0x1032239c33f10be 0x4cc334485f8646 0xb5421e84228267 0x10dc2c846698952) (w 0x6c402d45918b32 0xd9435382eb05b2 0x7c3e280c904ca 0x35407d80ff056e))))))))) (q (q (q (q (q (q (q (q (w 0xf4425482810536 0x158c28883ef0506 0x160427d851f0a0e 0x1e243c585150a9e) (w 0xa6e0ac83eb0272 0x32405980b10945 0x2c607d80ff003e 0x187a119c1bd0465)) (q (w 0xade1bb837501b2 0x1dfa1e8c3c706f5 0x150c14345078976 0x99410887fa8a3f) (w 0x2360d8808d0876 0xdea2c0c4410fb9 0x55c07f45998ebe 0xa042d246a780a2))) (q (q (w 0x195a3bfc5ad0ebf 0x1f2a32bc2cd0596 0xd941b187c9107e 0x1f2e25188470f93) (w 0xd2c27a804d05e5 0x1f7638d86bd0a22 0x7b23fdc0e1070d 0x17ba0f6c06b089a)) (q (w 0x4bc03c887f822e 0xcde19b888183ea 0x16b419b81f30d35 0x19d40dd48838c36) (w 0x3fc1038661071a 0x1e0c1d6836b03ae 0x1cbc160853100aa 0x1bb420a84f50e4a)))) (q (q (q (w 0xdcc2648797081e 0x208c2d5865b0caa 0x6ee0cb8445003a 0x176c0488359001d) (w 0x1174114820503e6 0x14c608c80790b5a 0x103c24b81bb0995 0x65c30d813d0a62)) (q (w 0x7d443f8147088a 0x176419b812d0c36 0xd1a096c61b1106 0x4b433141bb9102) (w 0x84406b87dc825b 0x10041ff887904ca 0x1cac21283c9093e 0x6c416a86e30cd2))) (q (q (w 0x18c219bc4470952 0x27c0ed412d825a 0x27e0ab804f07de 0x1d5a298c34f07d1) (w 0x19ba2edc1f50f5a 0x4d43524661840e 0x4d606880fb0f26 0x132a015c02b0155)) (q (w 0x193a334c4bd075a 0x7cc2e1464f80e2 0x13a4377853c8ceb 0xee40fb84928dc7) (w 0x17f433a85db077e 0x20cc33282850c56 0x9b2249c6430b92 0xf6c3cc45db84e6))))) (q (q (q (q (w 0x41436543db8da6 0x8fc15641058d56 0x2fc06680b88bfb 0xd414c854d09ee) (w 0x10c13885a90b66 0xa142c940b98082 0x16a63aa85a88c57 0x104085816d0efd)) (q (w 0x34009862b007e 0x3ea321c5a5002a 0x1b4a332c0d10296 0xd42d285c7101e) (w 0x83427d85a90b66 0x1a94250836504ca 0x3ec04a83e506ee 0xd406a813501fa))) (q (q (w 0x4d62d484ab0b76 0x1bbe0228041070d 0x67a3aac4e909c1 0x3fc0c081d108be) (w 0x110c0a38865081a 0xb2c19885b7025e 0x160c08c81f70632 0xeb439782650b26)) (q (w 0x30c06280bf0762 0x16942e382c1048a 0x54006801306d6 0xeac2d985bb006a) (w 0x16a4255813501aa 0x4c00d86ef0b82 0x543218595001a 0xb9c3ae85c68187)))) (q (q (q (w 0x1ef420e834d0c3e 0xddc0ab849906c6 0xf4414a86bb07d2 0x8342d98035078e) (w 0x21a406a824504ca 0x10ca09ac5a90956 0x163c23c80450086 0x165406185a5026a)) (q (w 0x34009801b0c86 0x3143e9419f802a 0xf2405c85c703a3 0x6cc434820d06ee) (w 0x16a406a824504ca 0x3fc00f84f68173 0xa640ab854d01f6 0x16cc2dd80350e8a))) (q (q (w 0x4e40a583ea85cf 0x6cc05c836505ce 0x83409a819f0926 0x1694122886904ca) (w 0x12ac00680130036 0x16542d480d50186 0xa6a05cc0150c86 0x144209ac5a90512)) (q (w 0x97c3ff82a3040e 0x7c1e18099026a 0x3ec07f83eb07de 0x2e40ac828b0d76) (w 0x16cc2dd803501aa 0x165400680130036 0x16a425580150c86 0x1bbc2e040b98186)))))) (q (q (q (q (q (w 0x11342ce40b98172 0x172430f884f10c2 0x9943de841d08d2 0xa4c14a84a10932) (w 0xf1c3a783d106ee 0x30e17285a901aa 0x4d623c804305f1 0x103209cc0b90b92)) (q (w 0x19b20cfc6ed0052 0x7c268428b82ae 0x16cc01a87930266 0x8436985a48537) (w 0x169217cc5a9003e 0xacc17c80fd018a 0x6c40d9828b0536 0x30c2c782e50272))) (q (q (w 0x5400680130036 0x354132820d06ca 0x16a425584a10e2a 0x153c0ac82988273) (w 0x16ec10680350a2a 0x4d609a80b88537 0x16443f0846909c9 0xf041b781350926)) (q (w 0x30c2c780d50272 0x5400680130036 0x164209ac5a90956 0x105c00a800d0026) (w 0x138424084e48273 0x11401f82fd0663 0xb04261840c85fb 0x2641f7844f05fa)))) (q (q (q (w 0x95c35b84a302ae 0xb942d485bb041a 0x2c212bc59d07f2 0x148407d83ef0252) (w 0xb9c0a480b18132 0x1f1410882b30016 0x126c122824b049a 0xbe412b82650d6a)) (q (w 0x4e42e3808d07f2 0x163c2d985bb006a 0xddc1e483c10186 0x2e41b6839d026a) (w 0x16a4255859501aa 0x5400680130036 0x172423c84e4811b 0xf04061858f011a))) (q (q (w 0xdb41ce813506ee 0x12ac2ca80d50172 0x34009801b0b52 0x16ec33e408d802a) (w 0x194a094c5a90b66 0x10c0da85c9089a 0x2c209cc5a9008a 0xbe4159800b02ae)) (q (w 0x934094859d0272 0x97c24d849f0496 0xd4046871510d2 0xf24061858f0b66) (w 0xdb41ce813506ee 0x12ac2ca80d50172 0x34009801b0b52 0x21a42d2408d802a))))) (q (q (q (q (w 0x9142d240b18b52 0x99209cc5a90253 0x12ac05881390536 0x55c1e485a901aa) (w 0x4d41bb808d01fe 0xdb41ce80c301aa 0x12ac00d85950172 0x5400680130b52)) (q (w 0x2c62668744811b 0xd4020838b0dd2 0x52c0ab80450b76 0x23410685c102b2) (w 0x16a4255826304ca 0x34009801b0b2a 0xd405840c3802a 0x1d22058c6e90b76))) (q (q (w 0x1cc40ec41358462 0x163c2c181350b3a 0x97405882090526 0x542d6800d0026) (w 0x2342e0838f0b52 0x65433940b18172 0x4d62d485b30b76 0x1f4c42b844b0b91)) (q (w 0x16a42d985bb0b8e 0x4e411f81ea8273 0x2c436781350b3a 0x55c0a38043007e) (w 0x6c0ac85ad0296 0x63407b800d0026 0x165406180f50da6 0xe2c2d484ab002a)))) (q (q (q (w 0x2342e080450082 0xaac11f827a807f 0xfc2d24043855a 0x116397840e807f) (w 0x1e0c378866103ad 0x1543b140b180aa 0xeb426480448187 0x171c1f5831f0886)) (q (w 0xd402087eb0782 0x63436980bf0b76 0x19e400680130036 0xe3c2db85a90b4a) (w 0x165404685c10172 0xc6200dc03f002a 0x46411c86fb03ee 0xfe08c8318806b))) (q (q (w 0x160c01a846308ca 0x169414285930efe 0x6c0068013002a 0xc6200dc5a90252) (w 0xfa01ac3b9077e 0x7dc01a812f00f6 0xa142c9858302da 0x6c00a800d0026)) (q (w 0x75a00dc77f0b4a 0x16b201ac1d5012e 0x18ac2d0801b0e9a 0x169400a800d0026) (w 0x105c170400d8ebe 0x5620b82e28027 0x124a00dc4790925 0x10ac249403f885e))))))) (q (q (q (q (q (q (w 0x11621684928083 0x124a046c4330925 0x105c22840b98892 0x4d622684928253) (w 0x124a09cc44b0925 0x7142494149884e 0x71623a8492832b 0x124a12bc47f0925)) (q (w 0xb74249429b88f6 0x6fe0df84928567 0x124a0e1c1c30925 0x1c8424942dd8daa) (w 0xb8e39d849285c3 0x124a173c72d0925 0xbfc24942f98f36 0xbfe402849285fb))) (q (q (w 0x124a18cc80b0925 0x1d942494363901a 0x109e218849286df 0x124a0e3c1c70925) (w 0x1a54249442b8c2a 0x10be3518492885b 0x62a218c6c90925 0x105c404418b882e)) (q (w 0x10ce36d8492882f 0x124a224c7b10925 0x19ac249444b8a36 0x114631d8492889b) (w 0x124a23ac6130925 0x14a41f541ed83da 0x182432344798796 0x11fe167887088f7)))) (q (q (q (w 0x8140f9800f0121 0xccc03c8115044e 0x1e32007c00d0656 0x34048448185ae) (w 0x8be006822e8123 0x15ea114c00d0451 0x342dc4493801a 0xc4600683108937)) (q (w 0xaf2261c00d0da1 0x3411342bd801a 0xbf600682fc844f 0x177a268c00d0b85) (w 0x34045451b801a 0x10b6006842c8117 0xc2290c00d0d55 0x3434d4031801a))) (q (q (w 0x15ee00686568a53 0xd0a2c8c00d0ce9 0x342424343801a 0x360068104890b) (w 0xac41548165044d 0x82404b8058820b 0x1d0409b86f3054a 0x6c4122807104ca)) (q (w 0x25e071809080b3 0x7b613b819503d9 0x9a2113c2770865 0xac613c808b01c6) (w 0x1122cac38f05b9 0xacc3fd459d8272 0xaa40b2822e8b43 0x169613c872282cb))))) (q (q (q (q (w 0xb7a219c2730865 0x9dc226842d00d6 0xbf60bb82fc8b53 0x6a2d6c1770fad) (w 0x16ce1c084e30026 0x16de31381f50ea1 0x189a2dcc44f1051 0x21341a145bb8b22)) (q (w 0xd743e384308687 0x70437f86ca86bb 0xba43b844318a42 0x8822e0c6c10de2) (w 0x26e04d853b0f3e 0x189c23184650d09 0xe44053817e88c7 0x1a141a2847f0b76))) (q (q (w 0x1eb408c813d08c6 0x7dc2db886d00f2 0x18fc31382850bf2 0xcc406d839c814f) (w 0xb3c23f85bb06a6 0x118c342884b068a 0x21b403c87ad0232 0xa142fc81f70b6e)) (q (w 0x189c31f8071014e 0x36e3c9882a814f 0x4f61a583b107dd 0x1fda0bfc05b0265) (w 0xcc63c488130762 0xd1619d833f083d 0x17ca231c23f0b49 0xfb40a3814f0926)))) (q (q (q (w 0xd1223fc33d0672 0x14ee038868d086e 0x1a322dbc0710f09 0xd1229dc53b07f2) (w 0x1e922ddc375093a 0x1e1434945c3888e 0xf5427385b28b8f 0x188c1f445b38d0e)) (q (w 0x172619e83390722 0x1a340cb84c9081d 0xdd424e833907d2 0xcf403885c90d0e) (w 0x1b1c32d45df8676 0x16cc1bd80cb0502 0x1a4c2ef80a7072e 0xb0419e833b0b6e))) (q (q (w 0xbcc177804700e2 0xce422385c30bba 0xb822d9c2e50676 0x1afc2ee85c905be) (w 0x49c2f984930cb6 0x183409c869305ca 0xce41f4853b0b66 0x49e3c48147067a)) (q (w 0x1134272837f04e1 0xdd43268687032a 0xcec03884a1048a 0x172629d801b067a) (w 0xb0419d833905dd 0x110c3464127824e 0x49e0388785024e 0x6c170887b09c5)))))) (q (q (q (q (q (w 0x4e42db869309ce 0x16cc30682e50a76 0xfa093c127014e 0x442bc403f8566) (w 0x13422bcc019002e 0x124e24984e9105e 0x29a1cac395014d 0x13ac053417582ea)) (q (w 0xe5e1cb80a689d7 0x29a276c4ed014d 0x5bc053417382e6 0xef61de80a682df) (w 0x29a273c4e7014d 0xd5c05343bb8776 0xf561ea80a686af 0x29a1ebc3d7014d))) (q (q (w 0xd7c053435b86b6 0xe6e1cd80a686bf 0x29a1c6c38d014d 0xedc053417b82f6) (w 0xf4e1e980a6876f 0x29a0b4c169014d 0x5f4053416782ce 0x5e60bc80a682fb)) (q (w 0x29a1fbc3f7014d 0xfd405343f187e2 0x29e1f980a687eb 0xf7a1eec3e107b9) (w 0xf841b043df87c2 0xe761f0839c86c3 0x16821f0c3e109dd 0x9e42d643f38726)))) (q (q (q (w 0x118e227846289df 0xc521e8c4af07a1 0x9d40b244af8966 0x10c613c843082cb) (w 0xada061c4410185 0x12b404742b7896e 0xe6c0bd83f6811f 0x12de1ea85be8883)) (q (w 0x12cc19e833b0b75 0x168615988068967 0x1832259c4430965 0x1a4c02a864d089a) (w 0xdec3c282f301aa 0x12a434684430966 0x1a1c2ee868105be 0xce41c68397072a))) (q (q (w 0xfc2179c33d0676 0x18e219dc3570776 0x171a1abc681024e 0x71434384e30952) (w 0xfc41db857906c6 0xbcc19d835706b6 0xfe42538344838b 0x71634681c5086e)) (q (w 0x1a4a179c4a50f09 0x20425284a9096e 0xc1c18180850106 0x8a41a340818612) (w 0x1a4c1eb82e3045e 0xd6c29d80810f0a 0x71431c81270d02 0xbcc27386928103))))) (q (q (q (q (w 0x20e3d180818102 0x196a042c3ab1049 0x1a4c04086bf08fe 0x21404141c58f0a) (w 0x20e1ab81c50bba 0x1a1c06a81e30bb9 0xbdc0d3864d04ca 0x114423a85c906de)) (q (w 0x1a4c0a3801b05c2 0xcf419f883b0f12 0x49c34080b90102 0x13241f440858a76) (w 0x21430684450fe2 0x20419e83390c72 0x20604182c10d1a 0x20604080710c71))) (q (q (w 0x20e24f825b0845 0x1ada042c1650eb1 0x20438c41278102 0x71604084fa82cb) (w 0x143a0f1c0810ad5 0x204043425b8102 0xb860408510810f 0x1402171c0810a29)) (q (w 0x2042b842f38102 0xc0e040856e85ef 0x13ca183c08109f9 0x20418643098102) (w 0xce604083b4861b 0x1e6219dc0810d79 0x2040af433d8102 0xcfe040851882bf)))) (q (q (q (w 0x13e21a2c0810e89 0x20441f43578102 0xdbe040881e86c7 0x159a0aec08102b9) (w 0x20439743b58102 0x113604087e48777 0x87a228c0810f65 0x204088421f8102)) (q (w 0x55604081548223 0x219223ac0810fdd 0x204356447f8102 0x12de040877a8967) (w 0x80a273c0810f95 0x2043e442038102 0xcde040833689e7 0x1621edc08107b5))) (q (q (w 0x20404d40598102 0x25604a815e8103 0x78a04dc557058d 0x13e6163815f8ab2) (w 0x13ee0be82430559 0x11c227ec3a907bd 0x1a40f545018b0e 0x143e1ea84e080d3)) (q (w 0xc02288c1750559 0x5f4048451586b6 0x1294394417d82d2 0x14ee11a857e8a33) (w 0x11ca047c3c7011d 0x4540454473841e 0x146e39a851a8aaf 0x163a2b3c1990ed5)))))))) (q (q (q (q (q (q (q (w 0x7f40fa8117001e 0x1644267400f8232 0x812007c1f7001e 0x1d1a0fec23700e6) (w 0x13dc1dd81910496 0x3340d484f4899f 0x15ae3e287ff04c2 0x374291851d0191)) (q (w 0x158c24040c9815e 0x35406881c502ca 0x18b400785fe8903 0x25407e400f850a) (w 0x8743e1409581f6 0x15be1e385cc8a47 0xa9a157c17b055d 0x4e402281c30a42))) (q (q (w 0x15c62348279047e 0x15e61e3856f10a9 0xfb429c82eb0f4d 0x111c2bc815d04b6) (w 0xddc12e85710bc6 0x3cc14e831506ea 0x165c172836d05be 0x1ef425283c710c6)) (q (w 0xa1a175c6dd052a 0x13427b8187031e 0x1134175849d0f4e 0x71418f85470a72) (w 0x15e40ae82e304b6 0x35c12c825d0b9e 0x17b422383c701aa 0x17ac14982950b2e)))) (q (q (q (w 0x6642fd404d851a 0xd5c29c822103b6 0x17b4088859704b6 0xb240cb8286830f) (w 0x13dc27f85450aba 0xbd40ed83230052 0x61c1a7856f0a62 0xd9413281a90222)) (q (w 0xa4c02683770942 0xf1c255828d052a 0x1362cb85ed088e 0xfa40c3c87705e9) (w 0x9841078111069a 0x130425f80d901ae 0x1b7435284db0dce 0x17b42238337009a))) (q (q (w 0x1361e384ab0b2e 0xdd416c85630a01 0x1b7426d8499097e 0x2741f4418f878e) (w 0x63c4018186813b 0x11a41698045086a 0x10741a683e9034e 0x984107849906ea)) (q (w 0x12fc35280d90dce 0x1b7c1b681cd09b6 0xf1c25586dd0982 0x15c00181b8830f) (w 0x14d419182f50222 0x21c15b844d0a06 0x10d41f4818704b6 0xb4c20e8045069a))))) (q (q (q (q (w 0x9841ba81a7041e 0x126426084bf08d2 0x136c37380d901ae 0x1b7c0e686a50dba) (w 0x1d3c1e3836d0956 0x125c20d87bc80af 0x4461b8818881b3 0xf1c24e80d906e9)) (q (w 0x446088826481b3 0x61e250825906ed 0x6261e3856f0f75 0x1120c7c45508e1) (w 0x1160d3825d0fb6 0x44204ec09d07d5 0x6c421f80d9030e 0x73602b83c70956))) (q (q (w 0x1d6c04e84610aed 0x3540ae42598a0e 0xd4416c83ed07a2 0xcec2b9856508d6) (w 0xade1e3825b05e6 0x175441281190af5 0x2e4022826501aa 0x11a40c3845308d6)) (q (w 0x97420e837a8593 0x61c06c84370222 0x97625583c700ae 0x18cc14982c90ad1) (w 0xeb41d885e704ba 0x1ef412c83ab0766 0xa4c14a83c70956 0xb9432084b900ae)))) (q (q (q (w 0xcea12ec6330b46 0xfa422a834b0746 0xf1c1d987130eb6 0x212419d42c98972) (w 0x11540ae834b01aa 0x1d6c1f5809d07d2 0xa5414683c70956 0xcf216cc0570526)) (q (w 0x51c3f142eb8a3e 0xb2416c83ab0bce 0x1ef402b82950526 0x168c12e86370972) (w 0xd3c17542f58c66 0xa341e382f507da 0x15c14a82930592 0x97431b84b90f7a))) (q (q (w 0x178a12ec6330b46 0x1074088404d809a 0xa5430f80d90832 0x3661e381870526) (w 0xf1c06a828b06f6 0x61e2b181e28223 0x232096c12d0bd5 0xdec16a81a705a6)) (q (w 0x15c06a81110e3a 0x9741e3883b08d2 0xc7c15b408d8956 0xf1c06c815d0e56) (w 0x3661498295051a 0x24c088c4850ba5 0x9143d086af01b2 0x12ac1e3883b04aa)))))) (q (q (q (q (q (w 0xa1404685cf00ae 0xbc43e42b784ba 0xe741d5836b0222 0x173c15b82e505b2) (w 0xa341b6808d0bb2 0x9143d086af00ae 0x12ac1e3883b04aa 0xfaa046c25d050a)) (q (w 0xdda088c09d02ba 0x97206bc36501ae 0x1c9c24242b78c1e 0x1e8408883ab056e) (w 0xa3414a829304aa 0x914079828500ae 0x23425583c704ba 0x1cfc31a808d0e7e))) (q (q (w 0xade12e8285011a 0x15bc05c804503a5 0x3642f881cd1006 0x1abc02b804d0bc6) (w 0x3cc12a82450f42 0x20ec2348285011a 0x136255825d078e 0x6240e984350089)) (q (w 0x11a402b88030ade 0x73425583c71076 0x88400f81da808b 0x147429c8447018e) (w 0x11419e825b01b2 0xa5414982550f42 0x20ec1428057051a 0x914357808d01e6)))) (q (q (q (w 0x12ac36983c701ae 0x45c2c4404584ba 0x11430081f50f5a 0xeac39f82b7009a) (w 0x23407982850222 0x97412a82450f42 0xa3414a82930956 0x17aa022c3c700ae)) (q (w 0x4441d580450376 0xa5414982550f42 0x3cc1428057051a 0xf1c12e8245011a) (w 0x7cc29440458956 0xa1402285eb068e 0x15c146825d011a 0x17940f98520809b))) (q (q (w 0x114026805782da 0x11612e8285011a 0x5ec2f284ed0d61 0x17aa026c0450152) (w 0x23614e84ed0556 0x232026c04d0bcd 0x9ec02780ff028e 0x17b412a81cf06ae)) (q (w 0x13e2f385cf0e3a 0x1792046c4ed0bf9 0x13ec0b4809103e6 0x13c2f184ed011a) (w 0xa4c04a80bf018a 0x1f4410b85eb052a 0x1342e780d50bce 0x1442026c0450b2e))))) (q (q (q (q (w 0x454117404f89da 0xfda027c045009e 0xfa04ac39506b6 0xc8417740a9837e) (w 0x78408440c7864a 0x9dc04582b101c6 0x3413b82a7001a 0xac421882a6801b)) (q (w 0x25c08640d784ee 0x704290827709de 0x9a2006c00d01ae 0x25e006827703ba) (w 0x9dc36585210211 0x340d2862081af 0x15f40d1862081b3 0x77c13b80d301b2))) (q (q (w 0x37c06b40d9801a 0x5ec1cb81128213 0x9dc04786248377 0x340d28013103a) (w 0x11cc3f041bf8866 0x6fc31641cd9062 0x6ec00686e3034a 0x23a0dfc0d904ee)) (q (w 0x6ec21981d384ee 0x68c31241bb84ee 0x36400681bb0b62 0x4242198013103a) (w 0x1b8c31640d9837e 0x163a0ddc00d0346 0x6fc06c81bb0dc6 0xa9a06cc44f0212)))) (q (q (q (w 0x9dc06b80e30116 0x35e06c822b0a42 0x9dc04b8103054d 0x3600680d703ca) (w 0x210204bc061106d 0x9dc39a40d7844a 0x18f4006837c81b3 0x40e1be863c801b)) (q (w 0x7fa006c7050019 0x1940e681e908aa 0xdec1e4853d0126 0x10e416a81a70fc2) (w 0x9dc31b85a9045a 0x38c06585a306da 0x10d426686410e06 0x426227800d0952))) (q (q (w 0xc042da81bd0149 0x19413b839900c6 0x69c12081ee814b 0x5405286370872) (w 0x1c0c06f836d04ee 0x2960328641001a 0x16a2020c4690081 0x1c0c071836d014a)) (q (w 0x42629e8109001a 0x70413b822d03dd 0x16d404781c68377 0x1ac03082df0c6e) (w 0x341b682770376 0x89c04786d680c3 0x37c13b80610377 0x424322870301c6))))))) (q (q (q (q (q (q (w 0x9dc0dd4061801a 0x42600681090c8a 0x19408480a50859 0x38c13b80610122) (w 0xe6c28a40618e06 0x35c13f40a580d6 0x44c0bc809102de 0x9dc0308397102a)) (q (w 0x35c0d2827e81af 0x1841cb811302de 0x8cc13f40d784ee 0x37c0b780d70b6a) (w 0x9dc08788150226 0x43206bc061072e 0x36404880e302ce 0xe5c13b80d700ca))) (q (q (w 0x6341d0406180c2 0x35e11a85b880cb 0xda2052c44f0149 0xf7a06cc0b701aa) (w 0xacc16e8381028a 0x2a609a80a881bf 0xa3c41a849109b5 0xfa071c46f035e)) (q (w 0xc9c20641098172 0x59e1a38616821f 0x107c211820f036d 0x124c39e417985ae) (w 0x10cc30041b782ce 0x6fe24185d28377 0xc5c27680850ba5 0x15a4129858d0cd2)))) (q (q (q (w 0x1ee424f83fb08e2 0x183c3cb8373081e 0x59c30e859f0c52 0x6fc31241c18c02) (w 0xce417b87bd062e 0x127c1fd839f04a6 0x1e5c1b9840f09aa 0x1804314860f0382)) (q (w 0xa1430e859f0866 0x12e40b384cb00e2 0x183a0dfc1b70c5a 0x59c31486ed047a) (w 0x6fe0df82850bca 0x59c22284370375 0x18a20ddc1bf0c52 0x13dc04041bf888a))) (q (q (w 0x1bdc07f80c5017e 0x6ac0d782710196 0x1543c181d7034e 0x18742cf84830ba6) (w 0x11bc12c408182ce 0x12e43de83c708f2 0x5d41de80948383 0x11bc19f409589da)) (q (w 0x174c04f84790aee 0x2540e086250906 0x18742cf82e50992 0x6dc31684b900e2) (w 0x59c22f8461037e 0xf341b141c187f2 0x139c2798249062a 0x211c31284390356))))) (q (q (q (q (w 0x1b040e086210102 0x117c0df84b907f2 0x180431482850bca 0x18b40dd860f0b3e) (w 0x174a040c071036e 0x144404282190f06 0xed2042c16709da 0x21bc0c487b908f2)) (q (w 0x1ca20e0c4b90f7a 0x75c103876f076a 0x174c02a8783013e 0x70431284790906) (w 0x18742cf80850992 0x59c038829d04aa 0x21622f84610972 0x15da06fc38f01bd))) (q (q (w 0x1ef40c487b908f2 0x25426480df0c4a 0x46404080850c42 0x118422f82850bca) (w 0x18040df86290c1e 0x59c038861d0b3e 0x6ec0db862d0972 0xa1411e85e48103)) (q (w 0x20630b808102ce 0xaa4155821509a1 0x25611782a6810b 0xaac1548169045d) (w 0x111c3c740df89da 0x5a611782ac82cf 0x1ae20c4c279055d 0x75a0ddc4ab087e)))) (q (q (q (w 0x78a00fc01f004a 0x186a0dfc4bb097a 0x205c30d41c189da 0xf041ea817b0c5a) (w 0x186425583f107ee 0x1efc0e0417b8102 0xf041ea862d0972 0x1cf20e3c0810c32)) (q (w 0x5ec0e380a702de 0xa1438385e482f7 0x71e30b81b707c2 0x7360db814307bd) (w 0x8bc2458149091d 0xe141c080e50026 0x5ec0e38347039a 0xbc19783290c2e))) (q (q (w 0xdac18982e50722 0x7e433d41498722 0xe0407283d30122 0xd7c17782d3070e) (w 0xb0430b817b0692 0x18a4221814906d6 0x90c055417b8722 0x3940b440ab82ee)) (q (w 0x5b439e41698216 0x5ec0e3834702d2 0xdac01782d1005a 0xe4417281490c2e) (w 0x1794027862c805b 0x186414281b7068e 0x13e312802f8102 0xb4312802f0c2d)))))) (q (q (q (q (q (w 0x5261428616805b 0xb6a0b4c5330389 0xd5c2b08851005e 0x30c2b681a909ea) (w 0x183c02a82a51046 0x110c30e859f0c02 0x20430c824503a2 0x6fc431402f8c52)) (q (w 0x203c1f3862d02ca 0x1b4c08081b70326 0x744255861d0b3e 0x20430c80cd048a) (w 0x18b432583ea8187 0x6dc22f84c50992 0x167c0c983fd081e 0x20430c82450956))) (q (q (w 0x5ee1dd836e82ef 0x6dc3168863078a 0x13dc0058165037e 0x33406180f502ee) (w 0x744221861d0b3e 0x20430c82450956 0x103c32885168187 0x1d6c1d883bb0946)) (q (w 0x3e41ed40f58972 0x3e612281d100a2 0x141c265846105ed 0xcec235883a82cb) (w 0xd9c0b283b107ca 0x12e40dc83f90946 0xbcc04383450a6a 0x3ec10b86a7041a)))) (q (q (q (w 0x1b3406686650502 0x9142558007017e 0xeb426480f482ef 0x63c0d9871c81eb) (w 0x3e42c684f50186 0x1ca441d82f305c2 0x2741f483eb10c6 0x132c23c84610c96)) (q (w 0x11425c80f50a0e 0x91425581d10886 0x186401781cf02ee 0xbe2cf861d0102) (w 0x13dc1b1804b05e1 0x1b3413082db0496 0x78c107846f0ac6 0x1dbc14983c509ae))) (q (q (w 0x30e22184ab008a 0x18b207ac14309f9 0x186431280450926 0x3e61cb83910102) (w 0x3e4086808101e1 0x39404a417782da 0x5dc0b680f9021a 0x4540fc8090812b)) (q (w 0x1740fd8582821b 0xefc1dc867b021a 0xb4c2cc405d822e 0x69c0d8842b04ae) (w 0x12ac022862d0e3a 0x1392086c0810c32 0x1dbc088417784ae 0x18b43ad8295018e))))) (q (q (w 0x1884223871b02ee 0x167c16982b306fe 0x20430c84530c3a 0xe0421583de818f) (w 0x69c0d681b1018e 0x20430c82170e3a 0x394065810d0c4a 0x42c065810d0c4a)) (q (w 0xee41df867b00ba 0x3cc14e8123077a 0x9e430080f902da 0x3c202ec0950c2e) (w 0x186438e81a70212 0x31e06586210102 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372529668),(6,100616656592982),(7,139650929770549),(8,128657491853445),(9,13423403111),(10,14362927207),(11,128657491853459),(12,128657491853475),(13,17114718310),(15,468396903785209861),(21,62870636617056572025176197),(22,120957823033417),(23,51988496171340670316224537),(24,108312969625746),(25,7231902892548143808645),(26,468396903785332753),(30,57179973951495),(31,1044953324540182630),(32,127554489802854),(33,1153027619694051480),(34,69825498636343),(38,702631366697082908),(39,14362705973),(43,106113677860892),(44,141574580498257781551788840026116446011396),(45,9740205152083120300036),(46,8154330169876241653852),(47,486445941139406884),(48,824251650809536564),(49,1044945627757355141),(50,887299843549888613),(52,70125113921492577663877265),(56,974901),(62,66498447125093785481117828),(64,1499308),(65,35667149065308140458106903),(66,140750441873565),(67,1823983139865886726),(69,106114751733918),(70,106114214789216),(71,55617339782617703767531593),(72,11678236816),(74,869295894696272025),(75,70124486732196270763614341),(77,1769956439830863876),(78,53332622934033),(79,31435650392684366317953041),(82,905332388095271008),(83,8191345279406278180960),(84,968384432145981542),(85,7674714813513627435144),(88,17281708413190526589696146536373886992),(92,15638012006),(97,11602029736067659326807038243826720089420366741510),(99,774702155881316405),(100,212942009174246711825828847620),(105,828762947891437715),(107,7416419875081774465177),(108,14647120164125271072791),(109,38387896309796545851760660),(110,10256777044239291965458),(111,12953518176),(113,4685941425712683933737),(117,968374536876777616),(118,12215058583),(119,14362542231),(122,17047478369),(124,977387233555488921),(129,14362869846),(130,1153027619828375705),(135,3837377684776262672452),(136,1967626492089252924174547663650822),(146,53332622417941),(147,21762362033678585266511876),(148,128106527785063),(150,105557411569692),(153,34636696854536),(154,128106594902118),(156,15637749862),(158,53331481927712),(164,1409053),(166,572010485164548127),(168,292768063391244305),(170,1204381815134998452523554919791654952472264744),(173,436899745752399889),(174,158470228893074475671022075910),(175,1463728159052103746),(178,15053092658833045274690),(179,328785315336847385),(180,1328587180855132166),(183,88521223381088),(185,88521223315552),(186,106113677893728),(188,443777057987330707907093976387748037460002),(189,36541956653704932575994937009244096943403619631108),(190,106114550341728),(191,653654103731903762788488708100),(195,1472735358306844738),(196,9445602257235738828896),(197,100616589459559),(199,1648378493828644910),(202,100616656707686),(207,3984965150914137309189),(219,17114169397),(220,10847144907794660253730),(221,495452590436704297),(224,141298787680320),(225,96218610196582),(226,1783450743219552262),(228,33551602663442038795665414),(229,12215189671),(232,454892702778204165),(233,453137137139603599034868752457),(241,1783483732595408962),(246,7416415369282788204646),(254,8707732492637753712773),(256,454891052705546275),(257,30829600855720030204313616),(267,34088551882774),(271,1807988106798641053702),(276,11879686302),(278,11879653534),(279,12953460894),(285,1153049061714403473),(291,14647012061241271173124),(301,1751925545827958790),(302,572010484828921908),(303,34088551759894),(307,11274821672),(311,3984965149811403989012),(325,436900842579345425),(333,16040452198),(345,118210990497894),(350,108312768168068),(351,109412279795844),(355,1459208065542299652),(363,179226167279687),(365,179227241136199),(366,972895730502123622),(367,14362935495),(368,1765436344710070278),(369,1805968741356404742),(371,11745435750),(377,1841997538375368710),(379,1837526928123854914),(380,1071984266945257574),(382,869295344202227814),(383,17181958246),(385,1769972933713297474),(387,1806001730732261442),(388,1751958535203815490),(390,1824016129241743426),(391,163423802475829895813851561988),(392,112710814679172),(396,129208186880102),(406,1153052362061488304),(408,980480551227206587906200436742),(413,262470491963644309505084358662),(414,14462819345579271913478),(416,14832631861),(417,1153061706769375376),(418,38083524784854321131028486),(424,1513254010118275088),(425,8707854107422362206348),(427,163424709428498568361369796612),(429,14027399264),(430,633902376551498977442360238116),(432,941364485729419361),(433,262473817026188621641226010630),(439,544517586435451098012144985769526446931986),(449,1747431843080552464),(452,222855202038946936513196244996),(454,14564384864),(458,14564270176),(459,14563876960),(466,995415928669397190),(471,572010485097168925),(474,19345137646807024857645062),(475,14832853088),(477,30529029805961730265759748),(478,14832345184),(491,140202699120736),(494,1004422578033639521),(495,1144036915529629793),(496,141304291393633),(505,968384431072108646),(506,9445732885816805687392),(523,101167352053863),(531,8781618563517892575334),(532,572022030372397118),(535,9445804952204587901030),(537,106115154387046),(540,463926292795432998),(541,495452590638030889),(544,77379369959587935748825184),(548,100616656568422),(549,574464024742419781414476505113),(552,25993897577256564964868112),(555,499958389490360388),(561,905329639316308121),(563,122060220711065),(568,1648378493627318318),(570,2576128490155725788161253572739078),(571,17181958379),(572,4686022498754461663263),(573,100059853537308),(575,2109620689871344523598971118075908),(576,10779734354274032176319467837779868041422905065476),(577,118210453495961),(578,11611119760),(585,17114341533),(589,869295345007591577),(599,463922444504809545),(601,262470491963644302907209203716),(602,67103352950386161659338793),(603,32039854998554296940249104),(609,70125667436400930001584260),(615,65964988037048598108723309725316333572),(616,106114550341789),(622,468414498119122961),(629,141304358510688),(630,17248559200),(632,247607956609005874137090015236),(633,17614380564842424918034215736241602564),(634,14499438098204019703812),(635,14647012050793696116740),(636,32039854976034099578814468),(639,15089733908562725355524),(642,8560081976655523119113),(643,7181475932),(644,3350793),(646,3219725),(647,140754602877024),(648,1153027619291373664),(649,1801489334743490578),(651,1837518131762454546),(652,8523595838),(653,968375087236718736),(656,106114550341785),(657,31435871632023757810442248),(659,3350807),(662,3252517),(663,3350821),(667,3350823),(669,9445795929614049452201),(671,3350833),(673,3219773),(676,3350845),(677,3187007),(680,3350847),(681,2576128491667288936085706539925510),(683,106114751733917),(684,3252549),(685,3285317),(687,3187015),(689,3252551),(691,3837377653436489867269),(692,33551602663466231138893870),(693,7971279148033941493983188487290884),(699,172881056634402425068398018199786461724678),(701,128657491828933),(704,3800358068347996520473),(706,118209849516179),(708,756693807639068712),(713,729668911339962396),(714,118210990096486),(718,1071965574308085862),(720,122060220735590),(722,70125113998057619821215897),(730,89070240825396),(734,119860459053203),(736,3800484182882397790244),(737,360328107062009881),(741,172881056776391677436787119654297764478982),(742,53332622581777),(747,2576168112700570624422408457125954),(749,106115154387094),(759,864780198695960640),(762,1053962173263609884),(772,106115086336028),(775,94569274712101),(785,14497120349),(794,756690502862282780),(805,1416263397510015110796392331513835558891732996),(807,65965413987461547400656257359443705860),(814,14496276549),(819,139650862661685),(820,7248552027),(823,3763523139640452431888),(824,14966554770),(828,328791912003870725),(831,999917878961946776),(833,83015275585544),(836,105564390989864),(837,140754602909911),(839,1053962173935091798),(840,12214345782),(844,128657491853412),(846,725163659357847616),(847,1053962173263577112),(851,436889297707253777),(852,4058752127206357917737),(856,140750441783456),(857,53332622442525),(858,4058752127205888016406),(861,572010485164728352),(864,56631627382820),(865,833258850064269364),(866,11879653440),(870,531454995149824019),(871,34088551882790),(873,30240126828564),(876,572022031244599351),(878,572024229395619902),(879,4161200135),(880,12885426205),(882,4353931535042644164655),(885,10846928735012479344649),(886,59380540940324),(890,64874877435911),(892,4686004453566807679023),(894,6161744002556537618502),(896,90713266470932),(900,328785314934104084),(901,3578997135614385790996),(902,89070240825409),(903,3579096243393221804052),(904,531485236082286662),(905,436900845800628241),(906,391847256133091353),(907,454893802491289620),(909,3837359656632314044433),(910,30240126844950),(911,1409089),(914,22972247214591635689095172),(916,69826907979838),(921,3837377671030823256069),(922,101167352111273),(923,999917878961954969),(924,8560262142083443769353),(927,106114214789273),(929,94561557094437),(933,1053962173263904832),(937,468429892825415716),(938,17114579137),(941,8523710556),(944,468418894219214865),(947,584377823914875376269286883422),(948,128657491853364),(950,436871705521192977),(951,2576128492272046993798200480104454),(952,463926291654434857),(953,69826908110910),(954,2576128492272047016320048250077190),(955,35667370430758769427734575),(956,3984965149811403948052),(958,486445391383273513),(960,1053962173263708200),(961,328789163828871193),(963,292768063391211537),(965,2147688455),(968,468400752277372933),(970,7379400247656378327068),(971,486445941138989091),(974,3837377657284981891077),(980,1819489437118480400),(981,688320655740185639014228967432),(983,386269332112014665571836854288),(986,486447590608248900),(987,33551602663466231138893873),(990,572024230268117079),(991,572024229194113079),(992,531485236149411907),(994,14499438109751106387972),(998,184665178854596613),(999,38387305919409498479984711),(1002,212947450041573385342862540804),(1004,436884902143983641),(1007,572022031244836955),(1011,59380608049219),(1012,887268507200036962),(1014,53332622417945),(1016,3984965149812410720297),(1017,486445941139406916),(1018,436900847075991615),(1020,391851654649405465),(1022,12886179868),(1024,531481937547378695),(1025,53332622319625),(1031,119989614136321549866778630),(1032,6612335433154843671788973482876936),(1034,972878685253345416),(1036,572010485097562141),(1037,53331682893845),(1040,572010485164761120),(1041,454892702174224403),(1043,3578997148809330630676),(1046,119307279974452),(1047,17181958319),(1050,572024229798092847),(1052,53331682893849),(1053,69826908110942),(1054,105563317248024),(1057,436899746289295377),(1058,67405547480326508163293320),(1059,3837377684774920298501),(1064,3837359656632313913361),(1065,4685936917165052977193),(1068,10256777044239291965461),(1069,144128933380644872),(1070,10201079832),(1071,3984965149814424313933),(1072,436871705521209361),(1073,572024230804963375),(1075,684600474036846640),(1077,864791745044611222),(1079,69825498636350),(1081,743153319124181090),(1082,105565330522165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292763 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c085806700f9 0xb3431487430d82 0xdac31082c10596 0x3e40b6805d005a) (w 0x25430b82790c02 0x1d0c2228752805b 0xeac1b582c10c52 0x9e43008617005a)) (q (w 0x402016c0f9012a 0x8e16380270046 0x9e06883cb0275 0x71427a880f0401) (w 0x1c74367813705c2 0xa24372405d848a 0x1f624e84f280cf 0x256362844f090d))) (q (q (w 0x31e1d4814307b9 0x64413280350901 0x15ac27a87c50422 0x1dc436682d70ac2) (w 0x111425581b10876 0x52c14a802681cb 0x3c60e185a4804f 0x19fa07cc71f0381)) (q (w 0x5242f2802d01ea 0x1c7c30d8081099a 0x13a431640f981f2 0x3e638f861b01f2) (w 0xf7a084c1490bc9 0xab428884d1105e 0x3b413d83850aae 0x3e408c8085022a)))) (q (q (q (w 0x20438f861b005a 0x185c027838f0212 0x103c1d883ba809f 0x21612880bf00be) (w 0x3e612d838303b1 0xb40e7827b01bd 0x42438f861b0102 0x186c0ba808c8103)) (q (w 0x20430081090e3e 0xbc0db862c8103 0x188401685d30c52 0x42438f861b009e) (w 0x18ba016c0810c2e 0x8443bb402f84ba 0x20605a8378809f 0xa2a046c3c50fbd))) (q (q (w 0x218c2bb40b58196 0x8ec01640df813a 0x42e11c802c8213 0x436431809d05c1) (w 0x48e17b8551052d 0x4ee32084430c6d 0x640088017057d 0x5261ad84408287)) (q (w 0x52e1e5871b05e5 0x1c420b6c0610c5d 0x20f42ea4177894e 0xd740c680688353) (w 0x10ec2f04069889e 0x16043c887d4836f 0x3542878696837f 0x127c1fc86a104ca))))) (q (q (q (q (w 0x12d20e0c1b10956 0x70426a83c1071a 0x35434b849709da 0x10fc0d881bb0d6a) (w 0x1c220e0c6630956 0x158c27b82d7003e 0x3dc07c41c38662 0x8240e081c302ae)) (q (w 0x35406881bf053e 0x1ad4212840107fe 0x171436681bb0d52 0x10fc255843b0cee) (w 0x1ea207bc1b70362 0x24c12d40f9810e 0x4540d080910a56 0xb40ea879103e6))) (q (q (w 0xa04141829f0bf6 0x1ad409b80390512 0x1aa40dd84010362 0xcea0d0c43b087e) (w 0x11404682d7027a 0x1904142829902ba 0xbcc17185650a9e 0x10943e080f701e6)) (q (w 0x1ad409b80390956 0xffc21f86a90362 0x4de0d0843b0376 0x198c14284930bf5) (w 0x57614986a10c82 0xa1430784850bf5 0x4dc04980350c82 0x1aa40d881cf02ba)))) (q (q (q (w 0xd621d81a1087e 0x7e0cb801f00b1 0x3dc331869d0d61 0xa0433184ed006a) (w 0xd601680350876 0xd601a843b0c81 0x1662e780d50bed 0x1812007c00f0ccd)) (q (w 0x130a006c647001a 0x1ac09a80a900c6 0x1c5a031c3f30566 0x1c437a81b1003e) (w 0x7cc016401f848a 0x1fe4169844a8153 0x4de24d802c81ef 0xb20aec2370059))) (q (q (w 0x68c01641a1846a 0x6960d2802c8347 0xb20dbc4650059 0x1dc01641bb840a) (w 0x1ee03d802c80ef 0xb20dfc2310059 0x1e401641c183ea 0x70e0fb802c80f3)) (q (w 0xb2039c0730059 0x8a4016407580ea 0x71e2de802c838b 0xb20e6c6b10059) (w 0x10bc01640338066 0x416082802c83ab 0xb20edc1fd0059 0x35c01641dd8a76)))))) (q (q (q (q (q (w 0xb604b802c81af 0x4600b80110e19 0x4200bc1570679 0x3c32240118032) (w 0x25e05985128033 0x11ea059c0ef0315 0x3ea0c5c29d048a 0x159a0efc0cf017a)) (q (w 0x39622280e50362 0x1234196809306c1 0x7862e680f88363 0xf140f2c8630769) (w 0xbf409b41e98852 0x7ce054852083df 0x1dc0fac0a90121 0x17da0e3c11b038e))) (q (q (w 0x3c083804d070a 0x13b427480ab01ea 0x24415682a706b2 0x71c0e180a90bea) (w 0x11ec08580bb0236 0xa1414e81f3026e 0x17dc1c883848157 0xab4274800f009a)) (q (w 0x42c33881210282 0xa740f9813708f6 0xdaa055c0ab050a 0x13416085f70722) (w 0x13a4222800f0fe2 0x42c39f82ad0bc6 0xa740f9813708f6 0x41e14285fb08ba)))) (q (q (q (w 0xdac048803103b5 0x1342fb83910152 0x41c2748593001e 0xe9c08f82ad0382) (w 0x11ec08580ab023a 0xa1414e81f3026e 0x1114042826e801f 0x51c12880fa8063)) (q (w 0x9b415386ed0196 0x432055c2730866 0x1c423c83030c96 0x11c2083c1e3048e) (w 0xed42c5805d0366 0x43404e808709ea 0x10a41e2808d0422 0x1760388479020e))) (q (q (w 0xb6c237804f09ad 0xf9c02d87af05de 0x14242b0810d02ae 0x59418180fb01fa) (w 0x128c1b28367016e 0x94c20284090816 0x17412480bf1046 0x165c2f6807108f2)) (q (w 0x118422f84c50992 0x81c07c405b850a 0xd3c0b3878301f3 0x203c005817a820f) (w 0x11ec1d8804d019a 0x64c13984cb0cd2 0x113c2fd81f100b6 0x165c2f68071053a))))) (q (q (q (q (w 0x93c0c6810b0972 0x404010804701f6 0x944142800f0b9e 0xa4c23682128237) (w 0xc1c06e82230302 0x149c29f84ff05e6 0x37605b85170a26 0x4760c283bb09e1)) (q (w 0x47406685db08f5 0x17b414e80dd0946 0x37606581cf0b2e 0x1141e381e510dd) (w 0xeb4410411d8972 0x4f4028811d01ba 0x404010811b0be2 0x165c038829d01f6))) (q (q (w 0xa1400785cf0972 0x17aa08dc24f04a2 0x3e1408285001e 0x1dba08ec4ed0291) (w 0x2a40be411f81c6 0x42c3fe84e9055a 0x1d543fe41218ffa 0x1dc0f381ba827b)) (q (w 0x17d415481b70212 0x11dc09e83d90686 0x4263fe823f09d2 0xe3c17d80a30399) (w 0x1174160848f0252 0x178c31a877d0d82 0xd0c1ac82430212 0xb4c23b868b0bea)))) (q (q (q (w 0xbfc26f846902ee 0x179c2fd87fd09d2 0x13a406384e28147 0x31e09080a30ffa) (w 0x153407d80bf09ed 0x4c41a2829902ae 0x1c540e880690122 0x8fc23185cf00b2)) (q (w 0x10ec0da81b30bc6 0xa742f68597048a 0x4843fe84e9099a 0x69c0bb879508fa) (w 0x17dc25483f90842 0x6c21b84690146 0x1662f385fb018e 0x9ac13a82730165))) (q (q (w 0x69c3fe80590bd2 0x17dc25483f90842 0x6c21b84690146 0x176a02cc5fb018e) (w 0x1a62c9818b0176 0x28e276817d0399 0x165c02d86690061 0x1642ff85fb053a)) (q (w 0x173c3fe80a90146 0x3e2018c5e7001e 0x159c3ce876d01b6 0x165c2228031018a) (w 0x12e425285fb053a 0x3c2e780590bfe 0x1ff405485e70146 0x7403481d08063))))))) (q (q (q (q (q (q (w 0x173c0e085fb0ffa 0xc42f185e7001e 0x20ec0d3804080d3 0x46c06e83e50e3a) (w 0x110c04288510da6 0xb4c00985f10272 0x17dc1c2838b071e 0x62c076804d004e)) (q (w 0x19a405583b10bd2 0x178c034805b0996 0x3d400785cf0062 0x42c05485e70146) (w 0x1642ff84a50972 0x17ec3fe829d0b2e 0xc613c8602801f 0x3a020c283001d))) (q (q (w 0xef4007404d82ea 0x16e0b7800e80b3 0x1812034c34f0185 0x112443540ab825a) (w 0x2ee139851a8167 0x3a020c3bd0081 0x12e43de40c78772 0x3b62a6829681bb)) (q (w 0x3a01fc1cb007d 0xa1405540f58232 0x426097800e81f3 0x46611f84ed0311) (w 0x75a031c39900c5 0x1ce201bc0370076 0x32c1f680ff0692 0x168415982dd0782)))) (q (q (q (w 0x114208dc38f0172 0x15438480ff015e 0x68409c802c8243 0x1cc0d281ba805b) (w 0x6ea044c089045a 0x19603b833500ca 0xe401d871d0b4d 0xee02985228073)) (q (w 0x20a019c0730065 0xad427c4053892a 0x20e14986f880ef 0x67a097c4a509a9) (w 0x111c058413187f2 0x43623c810c8163 0x6209ec38f0709 0x6c00c414189d2))) (q (q (w 0x52623e80188037 0x620b3c4eb0031 0x137c00c416f87ae 0x66270801882eb) (w 0xf820bdc4cd07bd 0x45c0074185899a 0x45608a800e822f 0x3a0c4c3bf001d)) (q (w 0x5ac007407b80f6 0x5c60b8800e82d7 0x3a03cc079001d 0x58c007407580ea) (w 0x5860b0800e82c7 0x552007c173001d 0x5240ba41558fce 0x68c0d285ee8293))))) (q (q (q (q (w 0x5d60e085ee82e7 0x5ea0c5c1170bdd 0xdaa0a2c387028a 0x1c4c0e4417b80b2) (w 0x67e252812f10c6 0xaa4156852104f5 0x696008874a8347 0xccc22d82850ed1)) (q (w 0x43a0d3c059076e 0x172c1f7866f0836 0x115c17982f70eea 0x71e18e8076821f) (w 0x654224842701dd 0x72e146862f00c2 0xa7414680b30c5d 0x79624f884683b7))) (q (q (w 0x6ea078c0f10a41 0x1cc199832b0056 0x2c439983568057 0x33406880d503ae) (w 0x4c0c7407380aa 0x21c2bb858b05ca 0xf0426a8863013a 0x21e23c8387070a)) (q (w 0x2c61a483e70ecd 0xfa416d83c5030d 0x11e406f40d18b86 0x180c36e80a481ab) (w 0x59200ac36d002a 0x154c179846110be 0x1752052c3cf079a 0x5443c380a700b6)))) (q (q (q (w 0x12ca020c3950082 0x17540a3804d03be 0x4741fa81990646 0x1e5c376840d0eb6) (w 0x42c245845d034e 0xd6c020863109da 0xfe421f85a30c66 0x1dcc23584690c82)) (q (w 0x2042514041894e 0x6ac162836300fa 0x18dc16a843909ba 0xf041e680a50082) (w 0x1dcc26c846b08de 0x10fc25385a30c66 0x10632083f90dba 0x5ec14181190c61))) (q (q (w 0x29426e82c1072e 0x11ac237864107f2 0xb54437877309b2 0x18cc00a8637087a) (w 0x10430184a70b46 0x10603a8090802b 0x242026c1710121 0x2e401f405b822a)) (q (w 0x62403d8108807f 0x11a401a801a80f7 0xeb41e280d48037 0x5bc11740358972) (w 0x9cc1534081855a 0x58c0fa40a5837e 0x70c34c40a782e2 0x198c053807b01ea)))))) (q (q (q (q (q (w 0x190206fc6410502 0x42206fc0df050a 0x10608a80a90082 0x16d202dc0a900b5) (w 0x24208cc1c1022e 0x3c084411d8292 0x3e08a809100ea 0x128a0a8c2670c09)) (q (w 0x1c6038824f098e 0x2b42f7803300b5 0xb0416184bd0966 0x132c28381930336) (w 0x19542d5805f0fe6 0x2a4007416f8382 0x18c4142800f80b2 0x5ee04485b480b3))) (q (q (w 0x16602c8283001d 0x2020c3c2850ba9 0x5240be408182ce 0x6402c81670102) (w 0x18c202cc05902ce 0x5ac02d408181f2 0x1ec07a876881f3 0xa0c07c81c30293)) (q (w 0x59e040885d0502 0x3340398199061d 0xa0402a870901fe 0x5f60ac878b088a) (w 0xec41fd815f0045 0x19a402f8415081e 0x141c0e387f282bf 0x420c7c66907de)))) (q (q (q (w 0x6ec0e181b701ea 0x5f40af81c5031a 0x18cc22281590f2e 0x1cc07f41a78502) (w 0x392039c44500aa 0x18dc25b80b90786 0x6ec244818d00e6 0xfac00d81c50692)) (q (w 0x117c23084c907de 0x24c03a81a708ba 0x1e2c317811500b6 0x6e140863302b2) (w 0xd5416588450b41 0x11c02a80110c6e 0x32c07f80f501de 0x16c20b826d0386))) (q (q (w 0x9f400d828101e6 0x16406f815901e6 0x20414181670102 0x224188401182a2) (w 0x3d402d874b022e 0x7040b7845d0386 0x1de200dc631050a 0xd640324073810a)) (q (w 0x3d402d874b036e 0x6c1d584c90386 0x69200dc631050a 0xc6c0e1806581ea) (w 0x1fcc02f802900ee 0xd4a02fc5070cd2 0x1d2c2bd80750312 0x11740e180f500b6))))) (q (q (q (q (w 0xd4a02fc65900be 0x1d2c2bd8075036e 0x2060e180f500b6 0x6c32c805f0756) (w 0x6e31882850d8a 0x2040c480c70349 0x6c22181c30cb2 0x16406f8631050a)) (q (w 0xb3c019401b8022 0x3d40e187690232 0x44141828100b6 0x5cc0f640118036) (w 0x6e13b819501a6 0xce0b581610121 0x3c202fc0cb0165 0x412040c8150116))) (q (q (w 0x58c026408b8282 0x4d40408112809b 0x15c155406b80d6 0xaa40df85d08103) (w 0x732040c1410102 0x4402b80918282 0x50405380428127 0x3d40e1869e8087)) (q (w 0x174413980428167 0x4404080110126 0x61c14280308087 0x42040c0430022) (w 0x10c04081870116 0x11142e0801e8087 0x2a40d1401f832e 0x9d40e781410216)))) (q (q (q (w 0x422021c0430022 0x1d40b883110056 0x16c059811702ba 0x1754142802b8382) (w 0xaa2021c0110086 0x4402181410216 0x58c0b8811c8087 0x1ca02dc1410122)) (q (w 0x16c0084075818a 0xb8404d87b480b7 0xf0400c40818676 0x164021805b0fda) (w 0x4aa008c0110282 0xd442ba850d00da 0x1c2c3b6818f08c2 0x20e40a783b30f9a))) (q (q (w 0xa4c0934019888a 0x16623584588087 0x3340dc86a702d1 0xd3c050405b8d9a) (w 0x132028c15700a2 0x2dc07d404d8e6a 0xfe12a803e80db 0x22e258833d0e51)) (q (w 0x1ae361839300d5 0xe02048c8190675 0x98a049c3a5028a 0x1f3c06c817709a6) (w 0x118401a80d503c6 0xfe4251875b0a0e 0x4425c80df094a 0x1c3c41d409b848a)))))))) (q (q (q (q (q (q (q (w 0x1dc392846b019a 0x1bb4042840d0326 0x26c1d683b10992 0x74425283f9086e) (w 0x26e00880df048a 0x3da03ec46b00f9 0x6a40818691051a 0x18f414680148143)) (q (w 0x1e40c5401582da 0x1e438640b38212 0xaf205cc109022e 0x4241b58079022e) (w 0x2a405140c58382 0x2a614186e08147 0x1dca050c0a10c61 0x28c05440d388de))) (q (q (w 0x35c32c400f801e 0xf143b084b68147 0x3c00881251036 0x35e241863c8153) (w 0x18da072c3c50219 0x1ae301863d00d6 0x4414e804508f5 0xe4404940ef801e)) (q (w 0x31c0e181430d1e 0x15c03d8011001e 0x3d40e1868e8127 0x1ec04980c50722) (w 0x394183409380ae 0xa1c23085470a86 0x129406f875b0a0e 0x39600884b9001e)))) (q (q (q (w 0x3941d5882d0189 0x24a078c057053a 0x29c153409381de 0x3be0e7827b0216) (w 0xaa049c0930055 0x11ea049c09303de 0x7e14e80df003e 0x1824022880101e1)) (q (w 0x4425683f9003e 0x24c06f8437001e 0x1cfc0e18780803f 0x10402b807b018e) (w 0x7e015801f00ae 0xac00f8057026d 0xeec392840c803f 0x55c021402b81be))) (q (q (w 0x33407d821701fa 0x3c008802b0083 0x2e005836e8087 0x15e00f80f301dd) (w 0x85a021c1930085 0x33418180fb002e 0x118402e8035017e 0x12e4252875b0a0e)) (q (w 0x44007824503a2 0x10c039401781be 0xeb41d884c9010a 0x3c0e88027002e) (w 0x5e122801101be 0x33402d8293042d 0xd60078011000e 0x1d6c283846100b9))))) (q (q (q (q (w 0x37c008800f0972 0x64c407800a8087 0xec426480730776 0x5c01a8043075a) (w 0x7440138045094a 0x37c008800f048a 0x102405f86d28017 0x9140e8875b0086)) (q (w 0xb1a00bc0df0022 0x193c209836f0ab6 0x129436980bf0776 0x3c12281d1008a) (w 0xe2201ac0df0022 0x94420184a30082 0x12e425280350326 0x9140e88027008a))) (q (q (w 0x37c2218011001e 0x5c1d683b10992 0xcea005c00f0016 0x1b341b386a7036a) (w 0x141c0218461019a 0x26c0e880270eb6 0x129400783f90946 0x91400884b901be)) (q (w 0xcec235812e802f 0x3ec35381b507ca 0x64c1c480cd0d9a 0xec426486ed010a) (w 0x26c2518017075a 0x74400583f9086e 0x37c0228027048a 0x4400784b9094a)))) (q (q (q (w 0xa7401c847b0017 0xa41634017803e 0xc1c1fd87b5081e 0x37c2a285470ab2) (w 0xcf423687728053 0xc1c16d885105c6 0x151c2a180290ac6 0x11425282870a8a)) (q (w 0xd6008800f004e 0x84012c0250201 0xec426480348083 0xd600780e5075a) (w 0x1c0c185170945 0x37c1638413033a 0x22a003c011094a 0x3c008815707ca))) (q (q (w 0x8c020841280b7 0xc1c1fd800700b6 0x150c2a485590a5a 0x12e414385450a8e) (w 0xeb41d88011008a 0xd4221800f01ca 0x25c07d400781be 0x29c0a4403581b2)) (q (w 0x5e02b80170386 0x14c360802101fd 0x3c02282d70046 0x8606f84370022) (w 0xb1402580250d81 0x92c12684f70042 0x158c02d80350946 0xc1c0f183030ab2)))))) (q (q (q (q (q (w 0x4402284b9094a 0xec41d680df07f2 0x117c02c4021801e 0x37c1fc80110972) (w 0x9cc02680a4804b 0x10600b8603006b 0xf041e385a10c21 0x1622025c00f0022)) (q (w 0x5fa00ec01d022e 0x156428480ed00fe 0x2dc145404d8aba 0x36c07683b5101e) (w 0xb1c209825100e2 0xfec17c801d009a 0x1ca443185d708d2 0x182c264804b1076))) (q (q (w 0x95414e84350886 0xec41d684b9094a 0x37c008800f003e 0x136025860a803b) (w 0x101c03880b7101d 0x19e4042807301f6 0x12c16d860b05de 0xeb41e383e307ca)) (q (w 0x4400780df0992 0x12940f185d70ac6 0x3c1d883ad0972 0x1b41c4404b8022) (w 0x3c00883c707ca 0x55c401810080a7 0x14c3948863076a 0x66c128807101b6)))) (q (q (q (w 0x12c1fd840f0326 0xeb4219801d0992 0x129400b8255053a 0x3c00f80410972) (w 0x35200ec0df0022 0x12e0078011009a 0x1622026c1e503a1 0x15e0dd80790382)) (q (w 0x2fc02b82490e01 0x110c0268043015a 0x118408580350096 0x74265850708ba) (w 0x129406f8017053a 0x4400f80410972 0x7401a859a803b 0x11ac091401d802e))) (q (q (w 0x14c097872910c6 0x2140c9807101b6 0xec426486ed0262 0x10dc40084b9075a) (w 0x4400783f9094a 0x211c0bc404b81be 0x15a001c3f90006 0x2b405f8253031a)) (q (w 0xf1c0018043048e 0xc0c29b8563021a 0x141c085816503c6 0x12c265846108ba) (w 0x10dc40084b9053a 0x3c00f83f9094a 0x7a2001c0df0022 0xd400183c5013a))))) (q (q (q (q (w 0x10dc400804b08f2 0x37c020801d07f2 0x129400b8255053a 0x4425c801f001e) (w 0x402487aa8007 0x18f42d086368003 0xf8c16d85c3003b 0x4400783c1078e)) (q (w 0x78c2b185d70083 0xeb400884a50972 0x13d2029c00f0762 0x158402a870910b6) (w 0xf1c1f28041003a 0x168c008800f0782 0x15409982968083 0xa1c2a080290a96))) (q (q (w 0x1ca443180df088a 0x1e5c20781990082 0xec4029845f07f6 0x3c22284b9075a) (w 0xa600884a501be 0x3442b18811020d 0xf1400e81e300aa 0x3c22283c1078e)) (q (w 0x14e2d1801101be 0x4bc431809d0391 0x141c23c846100a6 0x3c25c80290996) (w 0x168c00884a501be 0x6bc37586828053 0xb1c211813d0d82 0x129422287cf0c6e)))) (q (q (q (w 0x18f41e080df07f2 0x14e008800f078e 0x15438480c901fd 0x155429a800100a6) (w 0xc1c184830d0a4a 0x4400783cb078e 0x612a800f07ca 0x1243ce813303c1)) (q (w 0x12606f800f088a 0xfe422284c90819 0x1734028405381be 0x1dc02a81330676) (w 0x218c024806f00a6 0xc2428580010e52 0x12e41d683b1004a 0x168c14e82550052))) (q (q (w 0x7c0078011094a 0x614e85a301ca 0xeb4264807504dd 0x11140078197006e) (w 0x81c2b3402581be 0x11840f4833b0f3a 0x141c23c809f0086 0x208c01b80250996)) (q (w 0xc2228001032e 0x37c00b8255053a 0x12e400f800f094a 0x21643b640018022) (w 0x59419d852710c2 0x132c23084790a0e 0x44252800f0972 0x914319400381be))))))) (q (q (q (q (q (q (w 0x129415d82b90946 0x12e400086490022 0x65c23f40178022 0x16bc2198607088a) (w 0xc1415a8009000a 0x5c31980df0616 0xd400b40058002 0x181c0cb86c08013)) (q (w 0x37c31980050012 0x72000c001056a 0x37441d80058782 0x129400781d508d2) (w 0x117430180098022 0xe40058646802f 0x11d4323400b8502 0x158c16d88510186))) (q (q (w 0x4bc046803d03c6 0x11a41a4877301ba 0x68409c81d5091e 0x4425c800f094a) (w 0x5c30180df0886 0x37c22f84610016 0x18ba00bc45d0002 0x75423486310db2)) (q (w 0x3c0c284a50c06 0xca00fc0010022 0xd040ea80b30536 0x7c14080ab0382) (w 0x61422e80170352 0x5e0008011001e 0x2c2d580070c8d 0x6c410f40078002)))) (q (q (q (w 0x68409c80a10236 0x1e2c079800f0022 0x219c3b9808308d2 0x180c317828d004e) (w 0x3cc005800702b2 0x440078185094a 0xa8a003c0170002 0xf943b981550416)) (q (w 0xec431187bf0582 0x18c09d875b075a 0xa34022863d0722 0x37c30186310c5e) (w 0x425c800f094a 0xb9c019401f8022 0x197c1a08391018a 0x3c1408647008a))) (q (q (w 0x400381a9003e 0x7c34480170022 0x400b80070352 0x9343c884ce800f) (w 0x15a40f18067035a 0x1b7c3b984290f6e 0x12940078445051a 0x37c230845f0022)) (q (w 0x1c09682810c5e 0x5f400e40178002 0x1143df87870782 0x44007862f051a) (w 0xb04087401f81be 0xa8c311821b043a 0xf2c1f28391003a 0x1dcc28c863d0782))))) (q (q (q (q (w 0x18bc2d1828d008a 0xa04334801f0352 0x4b400b875b0f2e 0x129406f8007088a) (w 0x4400084b9001e 0x5e0008630800f 0x9c433815b043d 0x20d4317828d0042)) (q (w 0x3cc0058801002e 0x4425c800f094a 0x117c003843707f2 0x56a00ec0df0002) (w 0x146441a876f0992 0x5c31785a3051a 0x117c00384b9001e 0x7e00880df08c2))) (q (q (w 0x11a40bb87cf1075 0x12940078659012a 0x118422f845d0022 0x2dc1c4402581be) (w 0x1b3c10b84290366 0x440078045094a 0x4441e08466804f 0x4c23c8027009e)) (q (w 0x128c01282e5108e 0x2ac02282450cbe 0xe4264828110ea 0x129400e81a9003e) (w 0x4425c800f030a 0x37c003843707f2 0xec3e7401d8002 0xa343b888530ede)))) (q (q (q (w 0x44071800f01be 0x2004140862f003f 0x117c230801d025a 0xfe40008011094a) (w 0x7606f8007086e 0xa34010846b0ee5 0x12943ad862f0b46 0x1c00e80170022)) (q (w 0x1d6c3f486228043 0x6a430180150722 0x425c80170042 0x1c21b83f90022) (w 0x197200ac01d01be 0x11432f840d0722 0xa043ad81a90c8e 0x3c00880150016))) (q (q (w 0x1c21b83f90002 0x7a005c01d01be 0x2004317843b08d6 0x4b43ad82810762) (w 0xfe421b801d0016 0x129400080df000e 0x1a9a003c00f0022 0x11d40ed800b8196)) (q (w 0x242348773011a 0x11740c2860303aa 0x1e2c000846108be 0x21740ac80df094a) (w 0x2600780170022 0x2400ac16d0c05 0x2600b800704aa 0xc147821b0fb1)))))) (q (q (q (q (q (w 0x132435d83eb078a 0x4400781590f16 0xf041c887368007 0x3c36e85190c7a) (w 0x4200ec0110972 0x21a00fc00f0d76 0x7c31e839101ce 0x168c264801d0542)) (q (w 0x129400480030352 0x12e40038255001e 0x37c230845f0022 0x18da001c0170002) (w 0xd243ba860303ba 0x20d426483eb07de 0x129442e81591002 0x4425c800f030a))) (q (q (w 0xfe400b845f08ba 0x406f8003086e 0x5c0038255002a 0x56c26981768013) (w 0x20042bb80d50f9e 0x37c21b84a507f2 0x560078011029a 0x210c08f87f50a31)) (q (w 0x118422f84b9002a 0xfe440084c901c6 0x4425280df086e 0x5c0018009001e) (w 0x3a404485ee8007 0x197c0e0844901d6 0x3c055801101ba 0x754234829b0002)))) (q (q (q (w 0x3c0558011030a 0x1e40ba40098002 0x2fc129818d0376 0x37c02e80ad0492) (w 0x16ac22e800f0022 0x74c00640158002 0x132442380150352 0x12e40c28255004a)) (q (w 0x4b4230845f0022 0xfe400780ab0342 0xc0008009086e 0xa0406f800708ba) (w 0x11a40e540038006 0x46c08180dd0dba 0x56400084b90276 0x4400b885d001e))) (q (q (w 0x1b740028518802b 0x7e00884b9001e 0x4fc07f822d0a09 0x4d400f81db0196) (w 0x5640af8637031a 0x4442e80df001e 0x87c16988508043 0xf2c234800f0b3a)) (q (w 0x219c28c87730416 0x21740ac878b094a 0x7aa012c00f0022 0x11c09c83fb10e6) (w 0x1a9c07f822d0676 0xa3c0ed80cb027e 0x2e401080250522 0x180c0ca80150382))))) (q (q (q (q (w 0x1d6c1d883ad0756 0x5c42e81590f16 0x37c008800f000e 0x2d404040158006) (w 0xa4414781db0082 0xeb40af801f0332 0x5643c5875b0762 0x37c00784450f2e)) (q (w 0x48200fc01110ba 0x1e1c28c821b0796 0x32c0ed86dd10ce 0x12e400f805501fe) (w 0x4442e800f02b2 0x5c0018255002a 0x3e40624015800e 0xbb410181d8803f))) (q (q (w 0x175c1f687b5069e 0xe4431b863d078e 0xa8414f801f0732 0xec400e8291051e) (w 0x9543ad83ab075a 0x111425287970972 0x184301800301be 0x4400a8007002e)) (q (w 0x157c16b4015801e 0x11ac2aa817701ba 0x4400780770046 0x2c10f401d81be) (w 0x40c1e083cb0716 0x3c36e88670a32 0x2e008885d0972 0x5dc1c582e90d05)))) (q (q (q (w 0xf041e384d30206 0x4c06f8011001e 0xd3c23a402185ca 0x8409783ed08d6) (w 0x20d425288010016 0x7417280130972 0x10dc09883f9081a 0x1d6c1d683b101be)) (q (w 0x217400781590006 0x540008011002e 0x3fc057830e8017 0x2c02a88270322) (w 0x2004098840d003a 0x1bb43ad83ad0762 0x44252885d02b2 0xfe400b8003001e))) (q (q (w 0x2e06f8015086e 0xf1c06e807d095d 0xe641c886370c7a 0x6441d58801003e) (w 0x180c376875b0332 0xfe421b800b00c2 0x129406f8017002a 0xc003800f0022)) (q (w 0x240db80648017 0x2ac0ca84350632 0x165432f40098002 0xac07d80cb019e) (w 0x19640c9819b04a2 0xec41d685ab02be 0x37c008800f0eb6 0x21402f80fa8027))))))))) (q (q (q (q (q (w 0x51c0048013009a 0xeac1d681c10166 0x4406f81a90eb6 0x3c2d5800b0006) (w 0x1672004c0070002 0xf1c16f812f08d2 0x24006801b06da 0x12e40038255032a)) (q (w 0x3c055812d0022 0x12c3ad40098002 0x28a009c0110352 0x4c0068277011e) (w 0x2ac00486ed031a 0x95400780df025a 0xc0088001000e 0xe00582810016))) (q (q (w 0xc32a82810c65 0x1aec00240018002 0xecc008814f0fda 0x18ba001c001001e) (w 0x117c3c587ed00d2 0xc1f7875b0696 0x12e406f85d5029e 0x400783b30022)) (q (w 0x64408380a88007 0xebc23c80bd0966 0x643e683ef0f16 0x11141d984b9029e) (w 0x3c0088001094a 0x1e2ea800581be 0x60408080c10339 0x8c21180990822)))) (q (q (q (w 0xfe400887cf096e 0x3c000814f01be 0x59429781e30ab2 0xfbc35983af00d2) (w 0x41d984b9029e 0x12941fc800f1002 0x175406f84370022 0x117c23080070c5e)) (q (w 0x4406f80030eb6 0xe000800f0766 0x6f405d858502f5 0x1aec135845d0c7a) (w 0x180c1d982730eb6 0x440078001029e 0x141c1908004800f 0x41d988390eb6))) (q (q (w 0x1c06f8011001e 0xe31885d50006 0xc002c2850001 0x44017806a8007) (w 0x37c2218437001e 0x16d40708086800f 0x44252802d0382 0x261c885a3001e)) (q (w 0x35423187cf0df9 0x3c00884a50c6e 0x2e06f83f90b46 0xd3c3ba833d01a5) (w 0xebc35983ef0606 0x1d6c23084a50a0e 0x400783b30022 0x51c39f400d81be))))) (q (q (q (q (w 0x168c004800b001a 0x141c022863d0c06 0x1d6c23084b90062 0x400783b30022) (w 0xc317800701be 0xcf40d6825e800f 0xc0c169871b0296 0xf041e2838102ca)) (q (w 0x32c01f8637033e 0x11431e8391010e 0x141c22281cf0c5e 0x118425c84a508f2) (w 0x3c1d980110eb6 0x352004c0df0002 0x3c00884a50f9e 0x54c05880908017))) (q (q (w 0x2c172800d0252 0x42c3b8843b08de 0x11842d1862f0012 0x1d6c283847908ba) (w 0x129406f8007039e 0x3c1d980110972 0x1431880030002 0x261b680d6800f)) (q (w 0x1d6c22f846101a9 0x2431e83c7011e 0x425c83b303de 0x9d40078011094a) (w 0x1c00285a301be 0x1431840038006 0xa0c00040038006 0xc00286328003)))) (w 0x2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h22 h28 h30 h44 h56 h58 h60 h62 h64 h74 h89 h93 h95 h106 h120 h122 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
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
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1109 85),(R u57 Z2503 57),(R Z3980 u22 22)⟩,⟨(R u7 Z306 7),(R u62 (R u30 Z1513 30) 62),(R u120 Z2893 120),Z4103⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1869,Z3328,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z814 1),(R (R Z2217 u105 105) u123 123),Z3754,(R u1 Z814 1)⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z1206 u22 22) u56 56),(R Z2616 u179 179),(R Z4005 u22 22)⟩,⟨(R Z360 u136 136),(R u30 Z1609 30),(R u57 Z2928 57),(R Z4157 u114 114)⟩,⟨(R u77 (R Z647 u69 69) 77),(R u37 Z1908 37),Z3417,(R u77 (R Z647 u69 69) 77)⟩,⟨(R Z889 u22 22),(R u37 Z2281 37),(R Z3902 u22 22),(R Z889 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z1227 120),Z2657,(R (R Z4028 u90 90) u114 114)⟩,⟨Z451,Z1712,(R u57 Z3117 57),Z451⟩,⟨(R u77 (R u71 Z742 71) 77),(R u101 (R u71 Z1988 71) 101),Z3598,(R u77 (R u71 Z742 71) 77)⟩,⟨Z948,Z2382,Z3924,Z948⟩⟩,⟨⟨Z181,(R (R Z1363 u28 28) u155 155),(R u62 Z2770 62),Z4072⟩,⟨Z523,Z1814,(R (R (R Z3260 u95 95) u123 123) u125 125),Z523⟩,⟨Z785,Z2059,Z3644,Z785⟩,⟨Z1002,Z2435,(R Z3954 u114 114),Z1002⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u7 Z1137 7),Z2554,Z3986⟩,⟨(R u71 Z320 71),Z1558,(R u120 Z2908 120),Z4117⟩,⟨(R Z593 u74 74),(R u37 Z1880 37),Z3359,(R Z593 u74 74)⟩,⟨(R u65 Z840 65),(R Z2221 u123 123),Z3823,(R u65 Z840 65)⟩⟩,⟨⟨(R u1 Z45 1),(R u120 Z1212 120),(R (R Z2641 u113 113) u123 123),(R (R Z4011 u22 22) u114 114)⟩,⟨(R u71 Z370 71),(R (R Z1654 u94 94) u95 95),(R u60 (R u57 Z3002 57) 60),(R u71 Z370 71)⟩,⟨(R u30 Z671 30),(R u101 Z1932 101),Z3469,(R u30 Z671 30)⟩,⟨Z919,(R u101 (R u77 Z2317 77) 101),Z3906,Z919⟩⟩,⟨⟨Z155,(R u57 Z1245 57),(R u120 Z2679 120),Z4036⟩,⟨(R Z465 u42 42),(R Z1737 u42 42),(R u62 (R u30 Z3178 30) 62),(R Z465 u42 42)⟩,⟨Z764,Z2011,Z3604,Z764⟩,⟨Z961,Z2389,Z3930,Z961⟩⟩,⟨⟨Z186,(R (R Z1388 u89 89) u95 95),Z2806,Z4080⟩,⟨Z535,Z1822,(R u120 Z3299 120),Z535⟩,⟨Z794,(R Z2086 u42 42),Z3663,Z794⟩,⟨Z1017,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3963,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1149 7),(R (R Z2565 u58 58) u178 178),Z3991⟩,⟨(R u71 (R Z333 u69 69) 71),Z1563,(R u57 Z2919 57),Z4123⟩,⟨Z597,(R u101 Z1890 101),Z3384,Z597⟩,⟨Z868,(R u106 Z2253 106),Z3866,Z868⟩⟩,⟨⟨(R u65 Z71 65),Z1219,(R Z2645 u123 123),(R Z4019 u90 90)⟩,⟨(R u1 Z395 1),(R Z1658 u94 94),(R u57 Z3012 57),(R u1 Z395 1)⟩,⟨Z705,(R u101 Z1938 101),Z3500,Z705⟩,⟨Z926,(R u62 Z2343 62),Z3912,Z926⟩⟩,⟨⟨Z159,(R u30 Z1305 30),(R (R Z2697 u114 114) u124 124),Z4045⟩,⟨Z499,(R Z1761 u114 114),Z3226,Z499⟩,⟨Z772,(R Z2034 u56 56),Z3612,Z772⟩,⟨Z973,Z2408,Z3940,Z973⟩⟩,⟨⟨Z284,(R (R (R Z1393 u89 89) u95 95) u123 123),(R Z2829 u56 56),Z4087⟩,⟨Z545,(R (R Z1842 u44 44) u164 164),Z3317,Z545⟩,⟨Z798,Z2185,Z3670,Z798⟩,⟨Z1022,Z2482,Z3968,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1182,Z2600,(R Z4000 u22 22)⟩,⟨(R u7 Z341 7),(R Z1577 u29 29),(R u57 Z2924 57),Z4142⟩,⟨(R u93 (R u77 Z635 77) 93),(R u101 (R Z1904 u69 69) 101),Z3390,(R u93 (R u77 Z635 77) 93)⟩,⟨Z880,(R u106 Z2264 106),Z3898,Z880⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z1223 120),Z2650,(R Z4023 u90 90)⟩,⟨(R (R Z410 u13 13) u137 137),(R u37 (R u1 Z1677 1) 37),(R u62 (R u57 Z3106 57) 62),(R (R Z410 u13 13) u137 137)⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1962 7) 37),Z3545,(R u7 Z725 7)⟩,⟨Z940,(R u106 Z2362 106),Z3918,Z940⟩⟩,⟨⟨Z163,Z1353,(R (R Z2722 u21 21) u181 181),Z4067⟩,⟨Z512,Z1788,(R (R Z3234 u64 64) u191 191),Z512⟩,⟨Z777,(R u120 Z2053 120),Z3635,Z777⟩,⟨(R (R Z995 u28 28) u148 148),Z2420,Z3945,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z290,Z1437,(R u120 Z2837 120),(R Z4092 u114 114)⟩,⟨Z557,Z1852,Z3322,Z557⟩,⟨Z802,(R (R Z2194 u44 44) u171 171),Z3701,Z802⟩,⟨(R u93 (R u85 Z1064 85) 93),(R u57 Z2490 57),Z3973,(R u93 (R u85 Z1064 85) 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1112 85),Z2545,(R Z3981 u90 90)⟩,⟨(R u7 Z315 7),(R u62 (R u30 Z1516 30) 62),(R u120 Z2896 120),Z4104⟩,⟨Z577,(R u37 Z1873 37),Z3351,Z577⟩,⟨(R u1 Z819 1),(R Z2218 u105 105),Z3756,(R u1 Z819 1)⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1208 u22 22) u56 56),(R Z2618 u179 179),(R Z4007 u22 22)⟩,⟨(R u71 Z365 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4161⟩,⟨Z652,(R u37 Z1910 37),Z3424,Z652⟩,⟨Z891,(R (R Z2299 u13 13) u173 173),(R Z3903 u90 90),Z891⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z1228 120),(R u60 Z2661 60),(R Z4029 u90 90)⟩,⟨Z452,Z1724,(R u62 Z3166 62),Z452⟩,⟨(R u77 (R u71 Z746 71) 77),(R u101 (R u71 Z1997 71) 101),Z3599,(R u77 (R u71 Z746 71) 77)⟩,⟨Z950,Z2383,Z3926,Z950⟩⟩,⟨⟨Z182,(R (R Z1364 u28 28) u155 155),(R u120 Z2783 120),(R Z4073 u114 114)⟩,⟨Z525,Z1817,(R (R Z3262 u95 95) u123 123),Z525⟩,⟨Z787,(R u57 Z2076 57),Z3645,Z787⟩,⟨Z1004,Z2437,Z3960,Z1004⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1139 7),Z2560,Z3987⟩,⟨(R u71 Z322 71),Z1559,(R u120 Z2909 120),Z4119⟩,⟨(R Z594 u74 74),(R u37 Z1882 37),Z3372,(R Z594 u74 74)⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R Z2222 u105 105) u123 123),Z3824,(R u85 (R u65 Z849 65) 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1213,(R (R Z2642 u113 113) u123 123),(R Z4012 u22 22)⟩,⟨Z386,(R (R Z1655 u94 94) u95 95),(R u60 (R u57 Z3003 57) 60),Z386⟩,⟨(R (R Z674 u13 13) u142 142),(R u101 Z1933 101),Z3488,(R (R Z674 u13 13) u142 142)⟩,⟨Z921,Z2329,Z3909,Z921⟩⟩,⟨⟨Z156,(R u57 Z1250 57),(R u120 Z2680 120),Z4037⟩,⟨Z493,(R u106 Z1749 106),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z493⟩,⟨Z765,Z2022,Z3606,Z765⟩,⟨Z964,Z2392,Z3937,Z964⟩⟩,⟨⟨Z187,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2817,Z4082⟩,⟨Z538,Z1825,Z3300,Z538⟩,⟨Z795,(R u106 (R (R Z2165 u74 74) u105 105) 106),Z3665,Z795⟩,⟨Z1019,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3965,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1151 u21 21) u151 151),(R (R Z2566 u58 58) u178 178),Z3994⟩,⟨Z334,Z1571,(R u57 Z2920 57),Z4130⟩,⟨(R Z598 u74 74),(R u101 Z1891 101),Z3385,(R Z598 u74 74)⟩,⟨Z873,Z2258,Z3868,Z873⟩⟩,⟨⟨(R Z87 u74 74),Z1220,(R (R Z2646 u113 113) u123 123),(R Z4020 u90 90)⟩,⟨(R u1 Z396 1),Z1659,(R u57 Z3013 57),(R u1 Z396 1)⟩,⟨(R u7 Z713 7),(R u101 Z1939 101),Z3501,(R u7 Z713 7)⟩,⟨Z932,(R u62 Z2345 62),Z3913,Z932⟩⟩,⟨⟨Z160,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2700,Z4049⟩,⟨Z500,Z1765,Z3231,Z500⟩,⟨Z773,(R u120 Z2049 120),Z3613,Z773⟩,⟨(R (R Z991 u28 28) u148 148),Z2409,(R Z3941 u22 22),(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨Z285,Z1425,(R Z2830 u56 56),Z4088⟩,⟨Z546,(R (R Z1843 u44 44) u164 164),Z3318,Z546⟩,⟨Z799,Z2188,Z3689,Z799⟩,⟨(R u93 (R u85 Z1051 85) 93),Z2483,Z3969,(R u93 (R u85 Z1051 85) 93)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1187,Z2606,(R Z4002 u22 22)⟩,⟨(R u7 Z342 7),(R Z1579 u29 29),(R u57 Z2925 57),Z4146⟩,⟨(R u93 (R u77 Z637 77) 93),Z1905,Z3412,(R u93 (R u77 Z637 77) 93)⟩,⟨Z884,Z2267,Z3899,Z884⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z1224 120),Z2651,(R Z4024 u90 90)⟩,⟨(R u77 (R u65 Z424 65) 77),(R u37 (R u1 Z1678 1) 37),(R u62 (R u57 Z3110 57) 62),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z728 u13 13) u143 143),(R u37 (R u7 Z1971 7) 37),Z3547,(R (R Z728 u13 13) u143 143)⟩,⟨Z943,(R u106 Z2366 106),Z3919,Z943⟩⟩,⟨⟨Z164,Z1355,(R u101 (R u85 Z2736 85) 101),Z4068⟩,⟨Z515,Z1791,(R (R Z3235 u64 64) u191 191),Z515⟩,⟨Z778,(R u120 Z2054 120),Z3637,Z778⟩,⟨(R (R Z996 u28 28) u148 148),Z2427,Z3947,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z293,(R (R Z1444 u90 90) u124 124),(R u120 Z2839 120),Z4094⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1866,Z3323,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z803,(R (R Z2195 u44 44) u171 171),Z3703,Z803⟩,⟨(R u93 (R u85 Z1067 85) 93),(R u57 Z2493 57),(R Z3974 u114 114),(R u93 (R u85 Z1067 85) 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1128 u94 94),Z2548,Z3984⟩,⟨(R u7 Z316 7),(R u62 (R u30 Z1519 30) 62),(R u120 Z2903 120),Z4113⟩,⟨Z579,(R u37 Z1874 37),Z3352,Z579⟩,⟨(R u1 Z821 1),(R (R Z2219 u105 105) u123 123),Z3820,(R u1 Z821 1)⟩⟩,⟨⟨(R u1 Z43 1),Z1209,(R Z2619 u179 179),(R Z4009 u22 22)⟩,⟨(R u71 Z367 71),Z1651,(R u60 (R u57 Z3000 57) 60),(R u71 Z367 71)⟩,⟨(R u30 Z664 30),(R u37 Z1911 37),Z3427,(R u30 Z664 30)⟩,⟨Z902,(R u101 Z2304 101),(R Z3904 u90 90),Z902⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1239 57),(R u60 Z2662 60),(R Z4033 u90 90)⟩,⟨Z454,Z1728,(R u62 (R u30 Z3167 30) 62),Z454⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1999 71) 101),Z3601,(R u71 Z749 71)⟩,⟨Z952,Z2385,(R Z3927 u114 114),Z952⟩⟩,⟨⟨Z184,(R (R Z1365 u28 28) u155 155),(R u120 Z2795 120),Z4074⟩,⟨Z526,Z1818,(R (R (R Z3263 u95 95) u123 123) u125 125),Z526⟩,⟨Z790,(R u57 Z2080 57),Z3651,Z790⟩,⟨Z1008,Z2439,(R Z3961 u22 22),Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u7 Z1146 7),(R (R Z2562 u58 58) u178 178),Z3988⟩,⟨(R u71 Z331 71),Z1560,(R u120 Z2910 120),(R Z4120 u114 114)⟩,⟨(R Z595 u74 74),(R u37 (R Z1888 u5 5) 37),Z3373,(R Z595 u74 74)⟩,⟨Z864,(R u106 Z2250 106),Z3825,Z864⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1215 120),(R Z2643 u113 113),(R Z4016 u22 22)⟩,⟨Z387,(R (R Z1656 u94 94) u95 95),(R u57 Z3010 57),Z387⟩,⟨(R u77 Z682 77),(R u101 Z1934 101),Z3491,(R u77 Z682 77)⟩,⟨Z922,(R u62 Z2332 62),Z3910,Z922⟩⟩,⟨⟨Z157,(R u57 Z1251 57),Z2683,Z4039⟩,⟨Z496,(R u106 Z1753 106),Z3211,Z496⟩,⟨Z768,Z2026,Z3609,Z768⟩,⟨Z966,Z2394,Z3938,Z966⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R (R (R Z1390 u89 89) u95 95) u123 123),Z2821,Z4083⟩,⟨Z540,Z1831,(R u120 Z3310 120),Z540⟩,⟨Z796,Z2170,Z3666,Z796⟩,⟨Z1020,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3966,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 (R u71 Z1158 71) 85),(R (R Z2567 u58 58) u178 178),Z3998⟩,⟨(R u7 Z339 7),Z1572,(R u57 Z2922 57),Z4131⟩,⟨(R u93 (R u77 Z628 77) 93),(R u101 Z1895 101),Z3386,(R u93 (R u77 Z628 77) 93)⟩,⟨Z878,(R u106 Z2260 106),Z3896,Z878⟩⟩,⟨⟨Z88,(R u120 Z1221 120),Z2647,(R Z4021 u90 90)⟩,⟨(R u1 Z401 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z3014 57),(R u1 Z401 1)⟩,⟨(R u7 Z714 7),Z1957,Z3505,(R u7 Z714 7)⟩,⟨Z935,(R Z2351 u42 42),Z3914,Z935⟩⟩,⟨⟨Z161,Z1341,(R u37 Z2703 37),Z4065⟩,⟨Z503,Z1773,(R (R Z3232 u64 64) u191 191),Z503⟩,⟨Z775,Z2050,Z3632,Z775⟩,⟨(R (R Z992 u28 28) u148 148),Z2414,(R Z3942 u90 90),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z287,Z1426,(R u120 Z2833 120),Z4090⟩,⟨Z547,(R (R Z1844 u44 44) u164 164),Z3319,Z547⟩,⟨Z800,(R (R Z2191 u44 44) u171 171),Z3690,Z800⟩,⟨(R u93 (R u85 Z1054 85) 93),Z2485,Z3970,(R u93 (R u85 Z1054 85) 93)⟩⟩⟩,⟨⟨⟨Z35,Z1199,Z2613,(R Z4003 u22 22)⟩,⟨(R u7 Z343 7),Z1606,(R u57 Z2926 57),(R Z4147 u114 114)⟩,⟨(R u93 (R u77 Z641 77) 93),(R u37 Z1906 37),Z3413,(R u93 (R u77 Z641 77) 93)⟩,⟨(R Z885 u22 22),(R Z2274 u124 124),Z3900,(R Z885 u22 22)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1225,(R u60 Z2655 60),(R Z4026 u90 90)⟩,⟨Z441,(R u101 (R u65 Z1692 65) 101),(R u62 (R u57 Z3111 57) 62),Z441⟩,⟨(R u77 (R u71 Z733 71) 77),(R u37 (R u7 Z1973 7) 37),Z3550,(R u77 (R u71 Z733 71) 77)⟩,⟨Z945,(R u106 Z2368 106),Z3920,Z945⟩⟩,⟨⟨Z178,Z1358,Z2753,Z4069⟩,⟨Z519,Z1799,(R (R Z3236 u64 64) u191 191),Z519⟩,⟨Z779,(R u120 Z2056 120),Z3641,Z779⟩,⟨Z999,Z2430,Z3949,Z999⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1446 u90 90) u124 124),(R u120 Z2841 120),Z4101⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1867,Z3324,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z804,Z2203,Z3706,Z804⟩,⟨(R u85 Z1103 85),(R u57 Z2497 57),Z3975,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1135 7),Z2551,Z3985⟩,⟨(R u7 (R Z317 u5 5) 7),(R u30 (R (R Z1521 u22 22) u29 29) 30),(R u120 Z2907 120),Z4116⟩,⟨Z592,(R u37 Z1879 37),Z3353,Z592⟩,⟨(R (R Z833 u21 21) u145 145),(R (R Z2220 u105 105) u123 123),Z3821,(R (R Z833 u21 21) u145 145)⟩⟩,⟨⟨(R u1 Z44 1),Z1210,Z2626,(R Z4010 u22 22)⟩,⟨(R u71 Z369 71),(R (R Z1653 u94 94) u95 95),(R u60 (R u57 Z3001 57) 60),(R u71 Z369 71)⟩,⟨(R u30 Z668 30),(R u37 Z1913 37),Z3430,(R u30 Z668 30)⟩,⟨Z917,(R u101 (R u77 Z2311 77) 101),Z3905,Z917⟩⟩,⟨⟨Z141,(R u57 Z1244 57),(R u60 Z2667 60),Z4035⟩,⟨(R Z462 u42 42),(R Z1734 u42 42),(R u62 (R u30 Z3168 30) 62),(R Z462 u42 42)⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),Z3602,Z758⟩,⟨Z958,Z2388,(R Z3928 u114 114),Z958⟩⟩,⟨⟨Z185,(R (R Z1366 u28 28) u155 155),(R (R Z2804 u114 114) u126 126),Z4078⟩,⟨Z529,Z1819,(R u120 Z3298 120),Z529⟩,⟨Z791,(R u57 Z2083 57),Z3661,Z791⟩,⟨Z1011,Z2444,(R Z3962 u90 90),Z1011⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1148 7),(R (R Z2563 u58 58) u178 178),Z3989⟩,⟨(R u71 Z332 71),Z1562,(R u120 Z2911 120),(R Z4121 u114 114)⟩,⟨(R Z596 u74 74),(R u101 Z1889 101),Z3382,(R Z596 u74 74)⟩,⟨Z866,(R u106 Z2251 106),Z3854,Z866⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1217 120),(R (R Z2644 u113 113) u123 123),(R Z4017 u90 90)⟩,⟨(R u1 Z389 1),(R Z1657 u95 95),(R u57 Z3011 57),(R u1 Z389 1)⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 Z1937 101),Z3496,(R (R Z704 u74 74) u94 94)⟩,⟨Z924,Z2333,Z3911,Z924⟩⟩,⟨⟨Z158,(R u30 Z1293 30),(R u120 Z2692 120),Z4040⟩,⟨Z497,(R u106 Z1756 106),Z3225,Z497⟩,⟨Z771,Z2029,Z3610,Z771⟩,⟨Z970,Z2401,Z3939,Z970⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R (R Z1391 u89 89) u123 123),Z2824,Z4084⟩,⟨Z541,(R (R Z1839 u44 44) u164 164),(R (R Z3313 u124 124) u126 126),Z541⟩,⟨Z797,Z2181,Z3668,Z797⟩,⟨Z1021,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3967,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 (R u71 Z1167 71) 85),Z2594,(R (R Z3999 u22 22) u90 90)⟩,⟨(R u7 Z340 7),(R Z1574 u29 29),(R u57 Z2923 57),(R Z4141 u114 114)⟩,⟨(R u93 (R u77 Z631 77) 93),(R u101 Z1896 101),Z3388,(R u93 (R u77 Z631 77) 93)⟩,⟨Z879,(R u106 Z2262 106),Z3897,Z879⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1222,(R u60 Z2649 60),(R Z4022 u90 90)⟩,⟨(R u1 Z402 1),(R u37 (R u1 Z1672 1) 37),(R u57 Z3015 57),(R u1 Z402 1)⟩,⟨(R u7 Z722 7),Z1958,Z3506,(R u7 Z722 7)⟩,⟨Z938,(R u106 Z2356 106),Z3916,Z938⟩⟩,⟨⟨Z162,Z1352,(R u37 Z2712 37),Z4066⟩,⟨Z509,Z1787,(R (R Z3233 u64 64) u191 191),Z509⟩,⟨Z776,(R u120 Z2051 120),Z3633,Z776⟩,⟨(R (R Z994 u28 28) u148 148),Z2418,Z3943,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z289,Z1428,(R u120 Z2834 120),(R Z4091 u114 114)⟩,⟨Z551,Z1846,Z3321,Z551⟩,⟨Z801,(R (R Z2193 u44 44) u171 171),Z3696,Z801⟩,⟨(R u93 (R u85 Z1058 85) 93),Z2487,Z3972,(R u93 (R u85 Z1058 85) 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1205 u22 22) u56 56),(R Z2615 u179 179),(R Z4004 u22 22)⟩,⟨(R u7 Z344 7),(R u30 Z1608 30),(R u57 Z2927 57),Z4152⟩,⟨(R u93 (R u77 Z644 77) 93),(R u37 Z1907 37),Z3415,(R u93 (R u77 Z644 77) 93)⟩,⟨(R Z887 u22 22),(R u37 Z2278 37),(R Z3901 u22 22),(R Z887 u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z1226 120),(R u60 Z2656 60),(R Z4027 u90 90)⟩,⟨Z443,(R u101 (R u65 Z1698 65) 101),(R u57 Z3116 57),Z443⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1974 7) 37),Z3551,(R u71 Z736 71)⟩,⟨Z947,(R u106 Z2373 106),Z3923,Z947⟩⟩,⟨⟨Z179,(R (R Z1362 u28 28) u155 155),(R u62 Z2758 62),Z4071⟩,⟨Z522,Z1813,(R (R (R Z3259 u95 95) u123 123) u125 125),Z522⟩,⟨Z782,(R u120 Z2057 120),Z3642,Z782⟩,⟨Z1000,Z2432,Z3950,Z1000⟩⟩,⟨⟨(R u7 Z304 7),(R u30 Z1512 30),Z2843,Z4102⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1868,Z3327,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z809,Z2214,Z3746,Z809⟩,⟨(R u85 Z1106 85),(R u57 Z2499 57),Z3979,(R u85 Z1106 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
