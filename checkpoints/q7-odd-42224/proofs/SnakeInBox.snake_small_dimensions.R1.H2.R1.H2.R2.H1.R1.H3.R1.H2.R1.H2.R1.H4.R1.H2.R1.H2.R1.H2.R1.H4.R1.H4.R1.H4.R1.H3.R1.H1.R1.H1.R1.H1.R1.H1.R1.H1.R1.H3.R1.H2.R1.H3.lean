import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2462736 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087752250) (lf 155653) (lf 155653)) (lf 1053937981860438178) (lf 5436448785) (lf 3326221)) (node (node (lf 1695903) (lf 139653278580836) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 105784551419033653416149022) (lf 3522881)) (node (lf 10404369013426501156891) (lf 103916399599773) (lf 8389501035) (lf 3359091)) (node (lf 2886000675) (lf 680003) (lf 8523849851) (lf 1695768))) (node (node (node (lf 1409359877) (lf 12885688384) (lf 1409359877) (lf 1409359877)) (lf 130303739076749) (lf 1531270608053633044) (lf 3424537)) (node (lf 1543675923) (lf 29140480991253) (lf 6913024035) (lf 3277139)) (node (lf 88521223397517) (lf 69823350956091) (lf 139104127639725) (lf 3383707)) (node (lf 55528894275589) (lf 1035941177349128326) (lf 9372081034554964132026) (lf 13892812828))) (node (node (node (lf 188423) (lf 16912449603) (lf 188423) (lf 188423)) (lf 11879702699) (lf 16846135515) (lf 3309863)) (node (lf 46731190542357) (lf 1396149973036613654) (lf 129757741858980) (lf 3211615)) (node (lf 6375596059) (lf 140200686117051) (lf 131407411994799) (lf 12482723847)) (node (lf 125906229436549) (lf 1925327) (lf 1720444884832075838) (lf 11543429164))) (node (node (node (lf 95118293082253) (lf 704596) (lf 95118293082253) (lf 95118293082253)) (lf 4362477613) (lf 51132995575837) (lf 3506487)) (node (lf 47832447000599) (lf 105015911276715) (lf 197919140266084) (lf 3539301)) (node (lf 53330676293663) (lf 1581121) (lf 1657384043480219696) (lf 15301640199)) (node (lf 11141415048) (lf 14832738501) (lf 3293443) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 12482953274) (lf 1106053) (lf 1106053)) (lf 26941055131685) (lf 114912791199888) (lf 3260687)) (node (lf 1140957193) (lf 3959840803) (lf 53332690051153) (lf 3227973)) (node (lf 102814874558611) (lf 106115557138589) (lf 68726792478765) (lf 3252619)) (node (lf 11476967587) (lf 1728707) (lf 8523833451) (lf 15301640216))) (node (node (node (lf 4630618117) (lf 139650862661696) (lf 4630618117) (lf 4630618117)) (lf 8707709974640019669132) (lf 12617996332616565440534) (lf 3244315)) (node (lf 5570256915) (lf 1387137825643986964) (lf 15772475619) (lf 3473749)) (node (lf 8117288054694580748428) (lf 69823350956079) (lf 139104127393965) (lf 3506559)) (node (lf 12148056227) (lf 114362498449544) (lf 208915598884956) (lf 126454307012636))) (node (node (node (lf 1368199) (lf 688207) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 53332555817045) (lf 3391789)) (node (lf 29139004465157) (lf 104465887019158) (lf 1892455) (lf 3342687)) (node (lf 86441664369572614550798358) (lf 140200686117039) (lf 1144045712428351662) (lf 1597447)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 1148555359906676926) (lf 100067638165556))) (node (node (node (lf 918828891648401540) (lf 16912449620) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702701) (lf 105181121531399715726917660) (lf 3440955)) (node (lf 18143619768341) (lf 7010609527555859234970) (lf 7181459499) (lf 3457383)) (node (lf 53330676293661) (lf 175926223028256) (lf 811091) (lf 16912539772)) (node (lf 58827026571307) (lf 15906480269) (lf 3449251) (lf 12214362166)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 11068262641749675245580) (lf 5704933395) (lf 3391763)) (node (lf 5435957257) (lf 12148170915) (lf 1585320401457348640) (lf 3342663)) (node (lf 981886983952621714) (lf 139100905971885) (lf 8389501005) (lf 3375485)) (node (lf 15235113123) (lf 55531042021381) (lf 16980599019) (lf 94568469331996))) (node (node (node (lf 11074084997) (lf 1597524) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 1794139) (lf 3522845)) (node (lf 14161191059) (lf 99517749035156) (lf 1876069) (lf 3408215)) (node (lf 8117414157133615890572) (lf 69823216705583) (lf 1957999) (lf 10469212167)) (node (lf 11611185285) (lf 876623) (lf 16980599021) (lf 100067101294636))) (node (node (node (lf 9731907717) (lf 1695840) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 68725718605853) (lf 3391797)) (node (lf 99516339626131) (lf 1531963) (lf 13208364209916567371814) (lf 3473761)) (node (lf 14966595743) (lf 140200551866551) (lf 7449747505) (lf 1105999)) (node (lf 12282355879) (lf 5436448781) (lf 17047716032) (lf 13087703092))) (node (node (node (lf 647199) (lf 15435874390) (lf 647199) (lf 647199)) (lf 11879686289) (lf 138553297944780) (lf 3277119)) (node (lf 1261021641035644936) (lf 9224218816401005428890) (lf 15906726059) (lf 3391851)) (node (lf 53330676293649) (lf 12953575613) (lf 2056419) (lf 11543085080)) (node (lf 10994520702001000833058) (lf 778319) (lf 3383707) (lf 12214501430)))) (node (node (node (node (lf 1597603) (lf 12885549120) (lf 1597603) (lf 1597603)) (lf 11068532859376786243596) (lf 51132995625029) (lf 3277079)) (node (lf 10805715081) (lf 12282388627) (lf 6913040483) (lf 3260747)) (node (lf 10478164982626875818004) (lf 1564735) (lf 68726792429613) (lf 3473789)) (node (lf 55528357404707) (lf 125907840311429) (lf 17114816731) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 1597536) (lf 13221666949) (lf 13221666949)) (lf 7449468971) (lf 6376087579) (lf 3227941)) (node (lf 29138736029715) (lf 34638307581975) (lf 13134568226422340206628) (lf 3539287)) (node (lf 4228128799) (lf 96114251522628260181950494) (lf 8523735143) (lf 12080021511)) (node (lf 15369281669) (lf 1679555) (lf 1139548160517701820) (lf 13087637548))) (node (node (node (lf 24740957888517) (lf 16912449615) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622125) (lf 68725987057741) (lf 3522869)) (node (lf 1237015) (lf 11585104751532957843482) (lf 127008761233574) (lf 3375461)) (node (lf 14966579351) (lf 140200551833759) (lf 1657385143260479568) (lf 704519)) (node (lf 11208532105) (lf 7315628109) (lf 3227907) (lf 12080300084))) (node (node (node (lf 1302673) (lf 15435874400) (lf 1302673) (lf 1302673)) (lf 1466419) (lf 69825498701915) (lf 3408193)) (node (lf 32437673631771) (lf 106115557187741) (lf 15772442795) (lf 3375473)) (node (lf 105563922088080) (lf 869299194305052832) (lf 1859763) (lf 12885426200)) (node (lf 102815948431523) (lf 1827023) (lf 3326217) (lf 138550679928886))))) (node (node (node (node (node (lf 286725) (lf 12482895930) (lf 286725) (lf 286725)) (lf 1053944579064430763) (lf 6510223377) (lf 3162383)) (node (node (lf 1695919) (lf 138553901154406) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 105785658228184424664121374) (lf 3547567)) (node (lf 10404369013426501148690) (lf 139100906021037) (lf 7315742765) (lf 3391859)) (node (lf 6644097059) (lf 811075) (lf 8389615723) (lf 688152))) (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (lf 6936768500368374268044) (lf 12544200348022960848916) (lf 3490073)) (node (lf 1812111379) (lf 169328347856932) (lf 15504023779) (lf 3375445)) (node (lf 121506572230805) (lf 35738356211759) (lf 139104127590605) (lf 3408255)) (node (lf 10773132750418740527108) (lf 1630405) (lf 2072701) (lf 10469670940))) (node (node (node (lf 319495) (lf 16913031292) (lf 319495) (lf 319495)) (lf 11879702695) (lf 14832853147) (lf 3195179)) (node (lf 29138736029701) (lf 11437260579116744491030) (lf 125909249589412) (lf 3277151)) (node (lf 4228112407) (lf 106115691372719) (lf 140203773452463) (lf 12483354682)) (node (lf 8412526040113556504708) (lf 1794243) (lf 1720444884831944766) (lf 11543511084))) (node (node (node (lf 112710479126669) (lf 786516) (lf 112710479126669) (lf 112710479126669)) (lf 3288702993) (lf 68725718556701) (lf 3522871)) (node (lf 84023517546408279781031942) (lf 105015911211163) (lf 1925227) (lf 3359079)) (node (lf 35736342732825) (lf 35738356162593) (lf 1007715) (lf 15301927012)) (node (lf 11812520072) (lf 15906480325) (lf 3326211) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 12483035194) (lf 1204357) (lf 1204357)) (lf 59926672416811) (lf 1728595) (lf 3293455)) (node (lf 5435957261) (lf 3959840787) (lf 53332690051105) (lf 3211591)) (node (lf 120409073885339) (lf 139101174472885) (lf 8389501029) (lf 3449251)) (node (lf 15235063971) (lf 1859779) (lf 8523833435) (lf 15435874328))) (node (node (node (lf 2483200005) (lf 1695811) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 1540282755446358038) (lf 3277083)) (node (lf 82814444134824463330082835) (lf 169328347742228) (lf 15504007331) (lf 3490133)) (node (lf 8117414157133615939732) (lf 69823350956063) (lf 1135037413930598604) (lf 3539327)) (node (lf 15369281699) (lf 647245) (lf 1711436586065690716) (lf 138548935098396))) (node (node (node (lf 1630343) (lf 1695828) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 68725987057755) (lf 3522861)) (node (lf 46732801187861) (lf 100617260679318) (lf 57731273482311) (lf 3375457)) (node (lf 10805829787) (lf 140200686117023) (lf 7449976913) (lf 1105987)) (node (lf 11745419427) (lf 1679437) (lf 2089213) (lf 102266661453876))) (node (node (node (lf 253969) (lf 17046683732) (lf 253969) (lf 253969)) (lf 106114751783085) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 13745439023113) (lf 9224227824150620029098) (lf 109412288176133265261609002) (lf 3506535)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 811059) (lf 17046683655)) (node (lf 32438613270563) (lf 1695823) (lf 3482023) (lf 13087719478)))) (node (node (node (node (lf 1335431) (lf 139650460008506) (lf 1335431) (lf 1335431)) (lf 11068532859376786292772) (lf 6107619411) (lf 3227925)) (node (lf 5436088337) (lf 12148170899) (lf 1585320401457250336) (lf 3162443)) (node (lf 1286173) (lf 139100905971869) (lf 8389500973) (lf 3391869)) (node (lf 8338730055520019054755) (lf 11953940561512599404548) (lf 16980599003) (lf 98966515908636))) (node (node (node (lf 13221568645) (lf 704579) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 6376104027) (lf 3522847)) (node (lf 10403111059) (lf 846776247694688404) (lf 57731139018789) (lf 3424599)) (node (lf 1302559) (lf 69823216705567) (lf 7449960551) (lf 10470088732)) (node (lf 15369347237) (lf 876635) (lf 16980599005) (lf 102266124582956))) (node (node (node (lf 1122437) (lf 15301640271) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 53332555767885) (lf 3424565)) (node (lf 99516339626117) (lf 34638576050203) (lf 13208337187768711561254) (lf 3490145)) (node (lf 10671579287) (lf 140200551866543) (lf 7315726417) (lf 1695879)) (node (lf 15503581351) (lf 6241755205) (lf 3162371) (lf 12080242740))) (node (node (node (lf 647215) (lf 16912449622) (lf 647215) (lf 647215)) (lf 106114751766673) (lf 121510666272924) (lf 3326271)) (node (lf 1261025489527685128) (lf 9224227823600260169882) (lf 16040943843) (lf 3457387)) (node (lf 106113677910173) (lf 12953575601) (lf 2056403) (lf 12080021528)) (node (lf 10994736874783114616866) (lf 909391) (lf 3178761) (lf 12214517814)))) (node (node (node (node (lf 873787397950718084) (lf 13893107776) (lf 873787397950718084) (lf 873787397950718084)) (lf 130304007577771) (lf 51132995624981) (lf 3326231)) (node (lf 11879456905) (lf 12550824099) (lf 7181475939) (lf 3342667)) (node (lf 10478164982626875817996) (lf 35738356244535) (lf 68726792233005) (lf 3506557)) (node (lf 55528894275619) (lf 1630279) (lf 17114816699) (lf 10469531676))) (node (node (node (lf 7231862348606289805445) (lf 15301640259) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 6107586587) (lf 3309861)) (node (lf 46730922074131) (lf 1396149973036711974) (lf 13134568224772871192612) (lf 3539291)) (node (lf 6375612447) (lf 106115691405495) (lf 7449927727) (lf 12080701492)) (node (lf 99517413499013) (lf 1794253) (lf 2089087) (lf 11543371820))) (node (node (node (lf 9887797112474236461060) (lf 16913129596) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288719405) (lf 53332555702301) (lf 3359031)) (node (lf 30238247673875) (lf 11585104749883086422042) (lf 130857387475110) (lf 3391845)) (node (lf 1318945) (lf 7084410014100092207262) (lf 1657385143260479536) (lf 1106006)) (node (lf 96768164659336) (lf 7315496973) (lf 3252619) (lf 12080382004))) (node (node (node (lf 1433745) (lf 16912449632) (lf 1433745) (lf 1433745)) (lf 3691421747) (lf 69825498701911) (lf 3440961)) (node (lf 32437539397651) (lf 103916399665325) (lf 9224444023324234498218) (lf 3408241)) (node (lf 2617548835) (lf 1597507) (lf 1728691) (lf 548888)) (node (lf 129205167038635) (lf 1958095) (lf 3178765) (lf 139650191573046))))) (node (node (node (node (node (lf 286739) (lf 13893058618) (lf 286739) (lf 286739)) (lf 1053944579064422562) (lf 12396644407632502292496) (lf 3211535)) (node (node (lf 927837191354318982) (lf 139653412798566) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 140202699612319) (lf 3178821)) (node (lf 102815008792731) (lf 139100906021021) (lf 68726792478821) (lf 3424627)) (node (lf 6644129827) (lf 1614019) (lf 8389615707) (lf 704536))) (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (lf 8707709976289488486564) (lf 1531274456545656852) (lf 3522841)) (node (lf 5570207763) (lf 169328347856916) (lf 15772459235) (lf 3391829)) (node (lf 88521223348365) (lf 35738356211743) (lf 139104127590573) (lf 3441023)) (node (lf 10773348923200854310916) (lf 1630345) (lf 1711436586065690716) (lf 10469687324))) (node (node (node (lf 581639) (lf 17046683715) (lf 581639) (lf 581639)) (lf 12819243183) (lf 9224371956933029675162) (lf 3244331)) (node (lf 46730922074117) (lf 855784546461073558) (lf 1062975421309026468) (lf 3293535)) (node (lf 6375596055) (lf 106115691372703) (lf 1144045712696983758) (lf 12885426183)) (node (lf 1368103) (lf 1925315) (lf 1720444884026638398) (lf 138550008840236))) (node (node (node (lf 95118293049477) (lf 15301640276) (lf 95118293049477) (lf 95118293049477)) (lf 4362477585) (lf 68725718491165) (lf 3359035)) (node (lf 100615985488019) (lf 138001528610987) (lf 7315742763) (lf 3408231)) (node (lf 53328528777241) (lf 1441187619047604256) (lf 1007699) (lf 15436144742)) (node (lf 11812503688) (lf 15906611405) (lf 3350935) (lf 102266795671606)))) (node (node (node (node (lf 1335429) (lf 125356808634426) (lf 1335429) (lf 1335429)) (lf 24741897609229) (lf 5839167571) (lf 3326223)) (node (lf 2214731785) (lf 12282405043) (lf 53332689952801) (lf 3227975)) (node (lf 120409073868947) (lf 106115557073053) (lf 7315693645) (lf 3187075)) (node (lf 11476983971) (lf 1613893) (lf 8523833403) (lf 16912449560))) (node (node (node (lf 4630814725) (lf 1695939) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 1540278906820018198) (lf 3326235)) (node (lf 10134659219) (lf 103366241173668) (lf 15772442787) (lf 3539285)) (node (lf 8117414157133615939724) (lf 34638576148511) (lf 1067481769849749676) (lf 196615)) (node (lf 99517413499043) (lf 745549) (lf 1711436586065690716) (lf 139648446742556))) (node (node (node (lf 1122313) (lf 1695830) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 68725718605909) (lf 3178801)) (node (lf 46732801122309) (lf 104465886920854) (lf 61029808365639) (lf 3408225)) (node (lf 10805829783) (lf 105015911309487) (lf 7449976881) (lf 1597575)) (node (lf 12282290339) (lf 5436448837) (lf 2089153) (lf 105565196386356))) (node (node (node (lf 385041) (lf 786518) (lf 385041) (lf 385041)) (lf 12953460911) (lf 139103053766813) (lf 3522875)) (node (lf 10330320810210796666888) (lf 9224227824150620029082) (lf 16040960235) (lf 3228009)) (node (lf 53328528744465) (lf 1441187619047604256) (lf 679987) (lf 17046757502)) (node (lf 58827831877675) (lf 663631) (lf 3514795) (lf 12214460470)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 90673421184014633310388236) (lf 102157552558725185994768402) (lf 3211543)) (node (lf 5436219409) (lf 12550856883) (lf 1585320401323032608) (lf 3195211)) (node (lf 51129237069845) (lf 139100905906333) (lf 7315497005) (lf 3416479)) (node (lf 1351717) (lf 15369609413) (lf 16980598971) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 1597526) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 6241869851) (lf 3178789)) (node (lf 14161207443) (lf 103366241058964) (lf 59930162274341) (lf 3473751)) (node (lf 2214846491) (lf 69823216672815) (lf 8523735147) (lf 11543085063)) (node (lf 12148056197) (lf 12175328519692063703106) (lf 16980598973) (lf 105564659515436))) (node (node (node (lf 1187977) (lf 15302516836) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 68725987057749) (lf 3473717)) (node (lf 85771907383428) (lf 11585104751532957909034) (lf 130857387704518) (lf 3514795)) (node (lf 12819095707) (lf 140200551866527) (lf 7315529777) (lf 688135)) (node (lf 15503646887) (lf 7315497029) (lf 3187075) (lf 13893009460))) (node (node (node (lf 9961593105864873607174) (lf 17046683734) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460881) (lf 1826911) (lf 3350935)) (node (lf 1261025489527668744) (lf 106115557187765) (lf 16846282987) (lf 3539307)) (node (lf 106113677893777) (lf 12953575585) (lf 2056371) (lf 12214255640)) (node (lf 10994736881380318601250) (lf 1712335) (lf 3211529) (lf 12214599734)))) (node (node (node (node (lf 1089541) (lf 12885590080) (lf 1089541) (lf 1089541)) (lf 130303739125901) (lf 1531274456545771588) (lf 3375385)) (node (lf 11879587985) (lf 12550824083) (lf 6778806307) (lf 3490125)) (node (lf 10478164982626875768844) (lf 35738356244527) (lf 139104127639781) (lf 3539325)) (node (lf 29140078338053) (lf 12027664488512300269574) (lf 16846250171) (lf 13087506460))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 104576584825608357357961242) (lf 3162407)) (node (lf 46732801122323) (lf 1396149973036711958) (lf 13134568226422339960868) (lf 3244381)) (node (lf 2080595991) (lf 106115691405487) (lf 8523735087) (lf 12214255623)) (node (lf 125906229502117) (lf 1925325) (lf 69826438225983) (lf 13892943916))) (node (node (node (lf 9887797121270329483268) (lf 17046683727) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4362477615) (lf 68725987057693) (lf 3408183)) (node (lf 30238650343447) (lf 94905178124557991190806554) (lf 1071983720075411622) (lf 3424613)) (node (lf 35736342749209) (lf 9371810785588751483038) (lf 1657385143260282928) (lf 786439)) (node (lf 11812520100) (lf 100344827939109294114897932) (lf 3260675) (lf 125356405981236))) (node (node (node (lf 1302663) (lf 17046683744) (lf 1302663) (lf 1302663)) (lf 3959857203) (lf 53332690001951) (lf 3473729)) (node (lf 50031738724379) (lf 103916399665309) (lf 1941613) (lf 3457393)) (node (lf 2885984291) (lf 565315) (lf 137454121795762) (lf 1597464)) (node (lf 102816082649251) (lf 1712209) (lf 3195149) (lf 105565599039546))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482936890) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 14027432081) (lf 3244303)) (node (node (lf 1187857) (lf 139654889193596) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 122610177917086) (lf 3195205)) (node (lf 120407194837147) (lf 106115557138605) (lf 59930565189677) (lf 3539315)) (node (lf 11208532131) (lf 1630403) (lf 8389615675) (lf 786456))) (node (node (node (lf 2483134469) (lf 138551351017536) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488486540) (lf 1540282755446358086) (lf 3195163)) (node (lf 1812127763) (lf 1387137825643986964) (lf 15369789603) (lf 3424597)) (node (lf 6936696433977169445004) (lf 69823350956087) (lf 130307497500845) (lf 3473791)) (node (lf 11611185315) (lf 1613961) (lf 208915598884972) (lf 10469769244))) (node (node (node (lf 1237127) (lf 17047249022) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 1810525) (lf 3309867)) (node (lf 46732801155093) (lf 104465887019174) (lf 129757741613220) (lf 3318163)) (node (lf 6375858207) (lf 140200686117047) (lf 1144045712696787118) (lf 12886007872)) (node (lf 56628540203047) (lf 1925339) (lf 17114718399) (lf 139649520484396))) (node (node (node (lf 112711552966797) (lf 15435874388) (lf 112711552966797) (lf 112711552966797)) (lf 11215908654132681342992) (lf 105180088500219139439820828) (lf 3391803)) (node (lf 86871553228934) (lf 138001528610971) (lf 7449960491) (lf 3424615)) (node (lf 53328528777233) (lf 175926223028272) (lf 1007667) (lf 16912449543)) (node (lf 1400875) (lf 14832738445) (lf 3416479) (lf 105565330604086)))) (node (node (node (node (lf 1597573) (lf 126456320278586) (lf 1597573) (lf 1597573)) (lf 26941055082509) (lf 6107603027) (lf 3358995)) (node (lf 3288473609) (lf 12550840499) (lf 1585320401457348688) (lf 3293511)) (node (lf 981871590655615122) (lf 103915996946589) (lf 7315693613) (lf 3219847)) (node (lf 15235080355) (lf 55531042086981) (lf 17114833147) (lf 17046683672))) (node (node (node (lf 10000343173) (lf 688195) (lf 10000343173) (lf 10000343173)) (lf 3288719403) (lf 1540282755446259734) (lf 3391773)) (node (lf 10403094675) (lf 103366241173652) (lf 8634112179769926238370) (lf 3359063)) (node (lf 8117414155484147122316) (lf 69823216705591) (lf 1135037413930401964) (lf 1105944)) (node (lf 12148121765) (lf 745551) (lf 208915598770268) (lf 98967589650476))) (node (node (node (lf 1188959098322862084) (lf 786511) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12819226791) (lf 51133398294557) (lf 3375413)) (node (lf 83418980732527781374738436) (lf 855784546461073558) (lf 13208364209916567371846) (lf 3440993)) (node (lf 12819112095) (lf 105015911309471) (lf 7449944113) (lf 1695751)) (node (lf 15503515811) (lf 6241787981) (lf 2072769) (lf 12080144436))) (node (node (node (lf 647185) (lf 15301640278) (lf 647185) (lf 647185)) (lf 12953460909) (lf 139103053652125) (lf 3244351)) (node (lf 1261025489527685140) (lf 9224227824150619963546) (lf 15906726115) (lf 3359083)) (node (lf 53330676293657) (lf 175926222913568) (lf 1666398938913718322) (lf 10469212184)) (node (lf 58827831861283) (lf 647239) (lf 3547567) (lf 13893025846)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 11068532859376786292748) (lf 119860928987282) (lf 3227927)) (node (lf 10805715085) (lf 12282388643) (lf 1859683) (lf 3244363)) (node (lf 10477894764999764770828) (lf 9298023808194401632412) (lf 68726792429645) (lf 3441021)) (node (lf 29140078338083) (lf 15369543813) (lf 17114816747) (lf 102265050841116))) (node (node (node (lf 11074183301) (lf 786499) (lf 11074183301) (lf 11074183301)) (lf 4228243499) (lf 6376087635) (lf 3195173)) (node (lf 1220629) (lf 1499191) (lf 13134568226422340206660) (lf 3490135)) (node (lf 2214846487) (lf 69823216672799) (lf 7449960495) (lf 11543830572)) (node (lf 15369412773) (lf 1695949) (lf 16980484285) (lf 11543273516))) (node (node (node (lf 24740957921293) (lf 15436734566) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 53332555767837) (lf 3506485)) (node (lf 98966046916740) (lf 11585104751532957909018) (lf 130857387704486) (lf 3539297)) (node (lf 12819095703) (lf 140200551833775) (lf 7047094321) (lf 1106004)) (node (lf 8486322024707295297670) (lf 5167947789) (lf 3195139) (lf 12080283700))) (node (node (node (lf 1187975) (lf 15301640288) (lf 1187975) (lf 1187975)) (lf 864788446912544912) (lf 53332690034775) (lf 3375425)) (node (lf 1269787) (lf 106115557187757) (lf 16040943787) (lf 3285391)) (node (lf 88521290514576) (lf 12953559217) (lf 1859795) (lf 12482723864)) (node (lf 102816082665643) (lf 1695943) (lf 3227913) (lf 125356540198966)))) (node (node (node (node (lf 872488965) (lf 12885606464) (lf 872488965) (lf 872488965)) (lf 130304812916909) (lf 1531274456545771540) (lf 3408153)) (node (lf 1204243) (lf 1482805) (lf 7181492323) (lf 3211601)) (node (lf 88521223397525) (lf 35738356244511) (lf 130307900350637) (lf 3359103)) (node (lf 55528894341157) (lf 12027736546106338197510) (lf 16846119099) (lf 10469629980))) (node (node (node (lf 73735) (lf 15436636262) (lf 73735) (lf 73735)) (lf 7449600047) (lf 14832853203) (lf 3260711)) (node (lf 29139004497941) (lf 1396146124410372118) (lf 129757741859012) (lf 3277149)) (node (lf 4228112411) (lf 106115691405471) (lf 69826438324271) (lf 12214919222)) (node (lf 125905692565637) (lf 1794255) (lf 1720444884832075870) (lf 11543412780))) (node (node (node (lf 86321394720901) (lf 17047347326) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605713) (lf 68725718556749) (lf 3424567)) (node (lf 47830836387863) (lf 105016045559979) (lf 7047274597) (lf 3457381)) (node (lf 53328528793625) (lf 9371810785588483047582) (lf 1657385142991847472) (lf 1106016)) (node (lf 96768164659336) (lf 15906513101) (lf 3285391) (lf 126455917625396))) (node (node (node (lf 1433735) (lf 138553766936676) (lf 1433735) (lf 1433735)) (lf 3557187619) (lf 69825498701855) (lf 3506497)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 7315742821) (lf 3482023)) (node (lf 6644080675) (lf 581699) (lf 2056315) (lf 647192)) (node (lf 129205167022243) (lf 6510223437) (lf 3244301) (lf 12482797626))))))
set_option maxRecDepth 524288 in
private def p2462736 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188e31180f481db09ec07080ed0c4727cc31149f784f627d606382a493e71b5432b82a493e309ec15f49d593aa27924f7c28d056127b618482b493d7100c047856093d3159c2b585ad13cf1b7c25c44a1893e128444b49e588aa107a4f1c31b05060d944f0c8b51281277e2b2841e93bb037406d88ac93b7071416549d9881a275e20f89d58d561b5438d85a893a70a9c4e8c56d083d270e2d68965930a107a4a0c0e1057919360e6890c84d709cc135808484cf099c3268074913f059424a46df92821b7a34bc9370c45189628585a68c431c2c31045ef8bde1892302c60500e916d624c84ce8b63019c114453b8b1e173c41485b1108e1654409876d0aea1a5c4b280b70f5a16d4156887d10ea06bc29d845702d210343e380ad083e09844e1889e937f0c444454961815a0aba483c1b70559237633d88888d4b241c24a46978aea16d415746518d2e0ed22f8c16306d116ce46e86a48b6316c42d945e7891603ba2d9c58f0b2a204c423885f12c21f8c13e85750b9e20a42da887d0b66179c33c89d10ca20a9432785f10cca274c4df836693a715fc12b82610f8e270c16a836903ce05a411380670f59270e2ba89bf86320c6c16487fa8ca3031c3c745b38b1e16cc2ca8813108e217c4b087e304fa15fc3288667114a0a940ca89c3016e032c3e389bf0f59274606c858f0fc6173c414887d0c3e1e3c4e7c0c7139b05bc0774111816604424e5c26106dd27260b78368938f03bc4e2c0d90591270e0ca8571033e130444049bf862a26fa4e0c0c7084126fe033812f045203dc0f382da937b073416346998d7e177e1da85df0d3126ee033822a8223054c08849b98daa188a4dbc397098522be16582c701b20c6407783650bd722bc31045e98ca619542f485eb0e2e1b7c2d68563097126d618181fb045126ce13085131361257e2c3832f12be169a4d8c5870636169c45e8366935f010402182be935b12e42b185a691ef159c47b490984f624224d5c8b506cd26a60b7890b0b4d269e06382aa8d5f1c8435749a5815e110c087491b85ea246a338c0750672182437b8670934706e40f049a1813a02124cfc32706cd236e46d86648e3f23144cb46938e3e1c8432744f589ea15f22eac5d50d260ed24cec53908f617124cdc70f0bad266613284030ac1265e2c085a6932b09f415488c50b4d264e3858716932313b42a38253049a0baa4c7c08f011a0db24c6c40d0855262e24c84d09313163416a49878ace170a454c8a90545091e128824703c5261638b86a78e161a9a4c1c32f057926062b385a892f725ec042834f820a0d3c176497b83ee25ea4bfc5390ab11a5634a83b492cb0c4c4b2497d85f60bb24bdc34d05d525e61898977851a0aba4bac35306aa02124b9c1f905e125c62ca859b110d25be0fe82ea92730cf449c496d88f6170a4a8c2ed05e2053c4a8496b84d202124b4c3510591259e06882ae92cb0abc15680d10a75258e18c836a92c316442c983c892bf170c1a5c8f30e210d261a4834b010925760f1818703c9256e22a849492b30cec164495791b210824aac1b303c9254e46c82a892a3092c04244bf894612fa317c7150c5d253e15588fd91fa19424a6c59b05e523f62f388fc9297160428c85a69293118c4a3c5870b5125162b285a892870c1c15649418dfe1c6249fc1cd052e0b2a49ec27b054d24ee14682ac92730cfc04249378daa1c6a49ac245029e0212318c5ef0c6124ce136808492631bec36dc7150db524be0d482ac925b179c3668494925717a4367492988ba0472493c40d0841249624c882492471854313c70f0c4d248633c86498e2a192247fc8ff0d49247e36d85e70cf20d9248ec88d0cf1190e387864292370a3c15648319062006a48cc7571096021236ec70b0db9200640087430035245e0db82b4922b17a4353842492271f342e787e08c7f1bdc31f48f791ee0d9a488c8f30d95196e32d87210c39243e03a83b50c0a1c3c34a490d858e0b2c0ab80e6921722f41b74909864e22de45b8366920f19fc482c6d50da5240e24889018e2623fe38a86cc91fb19e41b748fb91761bea47cc8f30df123de2e088e391c61c7a373c70b0dcd198e2f7866291eb115c0b4849091e71c8438f48f1851a0b22477c5950af923b623d849091d71c9432fc70b0cbd23a621588e78e4a239638586b291c71c8433b46598bde1962470c0f111bf194446ec7150c3d1c062b785a90e02236e390871091b317b432b48d788c616a246ac7010add234e2068463083d234603a804f0c061c342f948cf80c208aa306c6910bcb01d42f2860c919b117424848cb833e0a8a464c18d03ad231e1c68420918b224c38b45ed8bda1aaa461c27d054922fe0b788be918322f41b448bf86d216a445ec67911771c5438948b9836e0ac2371c7210dc522de15d88b58cee22ce390865a9163062c25748af8e1619ea456c00700ea175c38786048bb7001c2ecc5db0bb122ae25c88a98caa229e37f86de914b09f415148a384f60a8a450c27b0549227e35683650d0317bc340489d8cf2226e38a86a4913302dc1594897800e0ed42ec87090d2d225605b82b0912717a432945e3800e17942f148918b0e169a447c10b05e1223638a86508c9b180c386864c911706bc156453b835206d400d43c5878a006a0e3c1c70a76134222dc3ff08b61252444c26106cd) (ReplayFast.packedGroup 6 0x2a4e2a885c4952313fc24d84b8951f103c224841e951b14d427f855a95170ccc2e148f991f2156a544c5910a3a16e2543c3210be12a16201849295070864109805b03da17542fd4a8181b20b3a4bdc81b12f529ee461832114f51bbe00786ee94ff010401f80f094fb23f44614a7b923a0da253cc39b0a62135253bc3290656178253ac58d064225b24c9c7d5132529ce16382cb02ae29c605680e694df05bc0b187a694db1fbc00c800f002e1bf2535c89b14c929a6357861c94cf24c42ad4a658182115c20f4a638b1a25b2530c4a30981297e2c68a5284a3135426c82510a8d29762df88e7084d296e2248453076929662c6832106ce238c5294a578a7a178252ac5350d0d294e29c85c08bcf0384206864f0cae1abc4dc85ed1492179c20f4843801e210a528c47908fe243a055c41101b602aa527c411083d29362e789958b9620a24c9c019002e003c37a497b8032005c00786f692cf0a440d682ac929b0a4438148c98526259a423c3ff121d139e27380070c8e07ca421c019002e2002377c019002e1bba41fc5cf104110b633086b7085920f62f580f490730c040308222906b21dc0cd8831906e213c3ae88ac905b0974280890e902f0c0446747eb84de0de23e8c1f9147a00623dcc29d1326005a3cec27b0e420a94446865c8efb167c2224765852a0d444a64763853a0a6c1e1475784fe0a042ed470b8b3e1c2c176474d8b360baa3a4c49d11a91cde49c8085020a0ba2221c4430b3e1c3e387873385360bc2390c27b05791c5613d82ba8e1f167c1e1870b0e1b0a74178470b821a0f0a31ac84b03f207ec00780170e09145e49585db0c6a194428b81a48e130c044bd47078b0e265200dc75f00351c0e3b487028dff1cbc37f46fd8e7e1bf237bc7470ded1bd639d86f48e0b1d5c41846f38eb61bca378c7650de11bbe39986ee8ddb1d8c37646e98eda1ba236ac7370da90f263a983c88ceb00f433a438780960e1a1bdc74b06f51b1e02488c887430fdc1d043ef8ea61b1a1cfc3ef073d0e761f7839c873f0dfc1cf439d86fe0e721e4c74d0791006600c83c8801f003c1e44017802e0f2200dc83900351c0e421801a8dff1df400d46fd8fd6006a37bc81700351bd63e8801a8de720d400d46f1907e006a377c79d00351bb641e801a8dd3211c00d46d58f72006a363c82d003519d63a4801a87870f0c00d4387870e006a1bdc37b00350e261c4801a87730ee400d4385870a006a1c5c38b003519ce33a86728c5b19d4316461b8cea186a300c6750c0117e633a85f880eb1b1c03a40078d8e001a362c6c70d891a3e363868e8bbb1bdc2ee46958e121bb231cc7090c71185e38486168c271c24309468d8e121a32343c70f0d29175e38785d68d071c3c34345fd8e1e17f2301c70d0c0518f6386863c82931a0c0a4464b8d06192a34ec70b0d3918ce38a86328c171c5430546078e2a181a333c7150ccd0f7636a83dc8d6f1b5435b460f8dfe183a35dc6ff0df91a8637f86e889d71c8427540ab8e4202aa2b7c7070add1a76382856e8c671c0c2b744eb8dde13aa308c6f509d5183e37984ea8c171bc4275443d8d7610f220ac6a108290f7634e83dc829318cc0a440ab8c1e02aa303c611015501d630580748c07180c03a45e18c0e01d2003c5e1000d17762ee800693bb01044ee497b852a25ea250c383094126461fd899091a300fc4684a47852a0b224dac5211369260e14189828393010c0e44415870210521c9c37d072512061f8848089070fc4241404f807e013a1cfc045073d0e76022839c880b0fb420240e38082038a506c351148d10261fa840881cf011c07348c9849223220ebc04903ad105e1c484168a8b0fec2a2454787f6151a2a4c3fb0a9122c61c588b0895f0e2c257448787f2121a1d0c387074109361268a0c934b048c4d24a4b93be16a2524c40d01c210aa177c2ef00e9266e003899b0c29284e2318a12948f166c2e44a4581c220222ebc5d7000d24d64a380f70e3a0b5c336c6830cd919963908664813b027449a496b84e225aa521c4a70325174e00381a50ba61c3431a48d58e422352520c0ff05b528fe0fc82ea947b16741754a3b84e202122ecc0ff000e176431449d193a20a921f3c3e507ce089a508c805142128e614a8301132528de14a89938b3a07ec17546539326194a162c04700920b1251ac1b3045528ce0d984c69427032c5094637861a0de2304c70f0c6d0bbe37b860885d30bbc2ba82e894630f9423849939326251a220c44108860bb2517c80b102611ec4044a2d80c2049a515c1b103c928a62c085a8944f01940d88228944b0e3405b84229447103420f40338066130a510c3fb07ee136a507c581141d0d0e1a283430109287e024804b09b524ce13a893286b30d5c1ac8084943b129426049378a2616ba355c6ab126e16ba50dc5a90aca107250cc40d0859150e1e3847083a7074c2a184d6942f128c26a4a1580a6268a509ca0f054928463a18084941f194c4c985a8941b13dc1004a0b83721302504c1a703f2088a503c1f90325281602a81e2925b16042e1492b8e1a174c00346898e121a222fbc7090bed1ace248892b0d651c4e49687129407032c2068a01854a27fe46c841e8da71b4c36a867f06d127f634083688d37161c22e85a8876b1a6c1da49fb851e0bec15949f981e617ac1b749f3818e)) (q (ReplayFast.packedGroup 6 0x14e418c8327101e1f9453c85790591258e23c8b830d961ddc403816f1585127e2af85cf0ffa172c409880b0eee2024517880702de103452e85391526162424f8b150e561c8c39486810c661adc4828279131a292424980d90fca155c4b182c8952705bc3a087ff10061a1c54984930dae1a045bd8605167709941b74a938e821ffc4018b83108e19dc5bd4a5d900e2024206877702de1d043ff880314ba1944346839f17021ae435786810d962dec423849294bb162429a8b1514ba1cac394839f0d0224143468b7b0926100c2f049db8a4a2df2368c36d16761572306c68106cd157e2e787fd0b96204c4058b7f0abe05bc3bb455f8e821ffc401855f08060ffc3bb8809100e10345c186770d962dec248844913b6183447287250da20cac549836c8da31b44487839f0b1214d452e460d9012201c3bb874110062e044c6839f01be18324edc40d0e821ffc4018539170a1ca439387250d6e1a84524898d0fca036406f890f0b12127c34e84d104f2276a5c2c539133a2c541958589121d2e0e40488070eee0ffc20187410ffe200c35788f31702263406f86d1073e14e44ce8b1506522dde2c48b768da31a4434685e514ee14f42e2455f89261b2c45986af11e6157c2988539101e1b4426d839b17032024403898b881a109a368c1c503aa1f9419389870575157e24986d70da21aec2f786cb11e61b8c2e2855f06320c9c12b82610fca1ecc4c5804d0eee201c07980f501b2031c47887ca9317078c0f281c503aa06cc407898b10192dfe2e58a2e96fb06cc5304b7b865209741b64b798a72294c2e2858914a12dde2c5890e96eb162c2df48478806211a5b9c0e116e325042b6842a96df272433b86af11e62db6215856512d910be1cd842e96bf09ec5af4b6b916a1c825b4c16901960dbc5b3c91d05492d9644d841e96c7159458a4b618a9a12e25afc0c70bce27d25aec2bf0cb603c25adc40d083e109c44d86b096b322344fa4b57818e1e725aac163083e16cc0774b5391aa193a5a8c42b14d203ba5a7c30b120d2d36148864c969705940774b4991f22c525a3c1b5035220025a2c4a309b12d0e3f285870ff12d061928b3f82c20da244ec16f018e0da444e89e4967b236415249f382de27ca59dc6bb0cf92596060846312ca252259cc369123a2aaa41ec0c3129e0dbc011883c965f09245974b378186255c07a861f111a226c1538b35805a2702599c1a1054d255e011802512ad28fe14d8a3e96630a7408482ec960b25045828a48965f06341004b2d84f60c9c15e4b2b835e0a3c17d82ac965300dc06a4b27851a23c41658319038a0db426886a10cf9256614a895892af255c1534b258232047409f805d0bfa1812591c1ff03252c8614282870bad1ace3598a489217242c2d744c5928606f418382b50af20a4c14884c50072200258fc3090f2d23ee4cb88fb0ab52c7613c89f4963718843674b19851a0c3c157893b035a2bca58bc8a70e32169a58ac47b0b7d2c4e2d388fb0ab12c462d388c5054529e635788f3084e29e42df49158182118c48a8948961f0c241574b0d8b6603c2585c2d7014e2c2616a82d709ca2c1e07f862d07692c1635b86609607103422a85a50e221c5c38d86af0d4e241420f8af7018e1f8a580c79111921b52378c7a901a61bc257fc79501a61bf257ec30f01a20aca57dc455122a169257cc40302da256a57bc455081a11ec4f2842b01d21242475c32f0506298c475894095cf11542d287170d4e1b74146893b055e065405b84b90ad2279245fc455117d245648a8716919f213c57346f18f520344378427384e6233a57ac137028a124209ac31f026a0da2579c0d301a21c12578c289093a18ca09ac13505ad0cb614180dd06592bbe398879b121d2bb614482da948315b42088a4095431a1c5668aa1121d2b2615682b505260a445644943837a250a575c2930dfd2ba619785c095cf1d7441b890e95cb05ac1b74ae38f4e0c3c3e1469982be037407944678d32119a570c13d05ad2b7e3d380d101a6006a56ec3ed07e2123a56dc2930df92b661c0837d08392b5e1f683f30ab11eee53f8ab3121d1ede3dd87350f6e243a56ac16b14f92b4e29984ce95a305ac2f0432d865a0af225eca91097a143434344ff8a1a13fc25a83b50bc6104405d8420959f216c00c800f002e1c0a23ac4750b852b3619b83350c092b2e3ab86509593034c400416782ce125252ac56114aa100c3024ac782d20da255ac433083e0f4c55a4ac581a2034c37f4ac388921242560c041007e03ca55fc30b06261e6255ec3cf079a10921c5c31106261e421c4c389071615f23a4c3b50baa178c34282890e920e4a55dc3ed07e2124a55cc3d30d0d2ade1ff8453091d0f4e20f83d308412ad62ef86bf08d12ace1c0837d08412ac60ae831f06d12abe29285b8955b05740a280ee8867103c219841e9557031c4614aa988f6038a553c40d0822266e4cd80e2827704e409d85c2954b0fcc1f885be9517163423f8a8a94ab15842ad83ff14a92a8e2c68331154314f42e04a9f88420e442eb44bd952212f41c786868c7f163418d828306d219dc459866511e6260c15d898905ae2a6c2e185c101b6037411e8181087203fc0e4863f0c552a760638a7a95370c8452f4a99855e061c01b80d10e05258614682c7059624341b88960952f14e42df4a958926) (q (ReplayFast.packedGroup 6 0x2034137895481d7127c40880eb0b02169c38d89050e2e1a9c38886af0eee202c4038af7101103ae0108b871025008640584c504ae03b4026836b0fca008413d86948043200c3ff8741093e20441b587e5098a03b4047877702de03ac12b804d004216f4270871d0cb20a9434ac7cb04c21ecc0d781e48b7b1ddc1b587e512822022075c65d116622ec33b84e106d1008607680210eee05bc262808f06d61f9440180eb0e3a1a045a0836906462342075c77701da03ac24f8811011e0dac3f287410ffe200c15e84e1864a13842258b8c8aa7160c28485a689c316a42d7858510591316076877706d61f9424f88111006131433b86790cfe22cc45d8905101605bc403845511c2260424a80c501d60af40488323064a2342262c777101612360b7836e81db12343fe80ed0eee0dac3f2880b02de0dbc33d862109c1123624685cd102512363bb849f10221234405880708aa1314586448d9016127c40885810b4e1c742f7877706d61f9434c849f102212342c085a70e3a196438888b306d61f942dd87770e821ffc40185530b7a05b40b2879706120c343e587b304f60a9415180c301d2065c390833513fd16f638d8905145e1242270ca4501e51236403880b093e204458e8743100a1734409858104ea09b4042813304de1ecc28980ed0eee1d043ff880308aa1694388871d0e2e1c6438d88f30bde1a9c35d890515f2138424680c713d9123607a8a8f091a16fc55b8b80891b16f4246855c89c32c743bb880b093e20443a188050b9a204c2c0826f0f66144c22a85a50e36241457c87190d761c44479827504da021409980ed0e821ffc4018b47125a170452984790a7a14d45c08a550bc2211c34a895b01d22bec1c784e0968f1ddc1b587e50e221c7445985ef0e4203c44f6c9ed0f952c76403880b0eee127c40884550b9a204c2c08b1d06f2056c5868777093e20444f684c501ea1a5c2d24b1d8b9a204c18c8b7110112c3640787ca91f3137c47c4ac98a16265a4a2c455101d03b607688088dbf1b7c4cb48e19176226c22a894513c903b6403877706d61f9407080ed0ffa23843e589ed161a27b4206849f1022279440549ed8eee02dc0608797061227b41578293168d2386070827b018e23844fa40ed900e1ddc1b587e501c209843d980ed16ae1f2c0d78ac90f2e058c58e40ed84c21ecc403877706d61f94070825706c603cc30e861f116622ec07687cb035e0dac3f2877701c2127c40881dd1016071422a8981057d03b606380ec9733238c4e44b9784ca20b6288882c90030a441498800972b05bc5c9c45509212dc624f88110b0216ec1b587e50eee03844058a2f12da1cac39486630d6e2dc25c8c5c3122212425c7c0bb018a175a47cca530a7223e25c6c45917112b261878ac8971716142d44b8588b22e0e28885ae96cf16a42d383d908961942587c47d08ee243a4ffc6050bc2175c3ab80b90549203e063880f0e3a1c5c32c86a713a1203e06389810b5227d42b289fe86d7202c1b587fd0eee2e1405b8807018e03043e58797051a2c3a2a9c49f0aa620421b5c49f10220dac2a9c455100d0dae3bb816f093e20445c58809056e1d043ff8803170616a42d785650b0a0dac36586d70d5e1a041b78265105a2d9c06f842a86d7127c4088b830b52158c2d7877702de0dac0e28809056e1d0440184950922100c2a9854b16ce19dc37184d103aa203a5c1c77702de1c7438d8681120a0dbc1328b8297171ddc24f881108b214441ff8b8b0e3624142478495145e05bc5c34b8b893e16bc4084b878b9a1ff25c2c36b03aa203c5c288068a0314045c34b8984ba20b44878b878b06169a5b3c36916ce0dba5c2c8090eee127c408840d08aa279435186ad0d4e23cc34086cf15f22e0c3fe85cd102628bc2c08a96970720243bb82b70e82200c0b7836906de12445b3c25d16cd2e0629e8535121d2756206845513a9240e48185a8963b0da42f580f2913b00bc01b81e086d720243bb849f10220dac3fe85cd102628bc5c087230e52226c35b890515ee201a1b5c8090eee127c408836b0f96201c20680c7113a279418c86ad058e196458e436b851a0dac1654b81893e20442c0892d162a0c642988539058e203c5bfc57909ad247e0d981dc898b127c40884fd0a26142c3d984c510190dae3bb836b051a0d843a1890d058e0394056831913de06540d781b70f6620345be84db101e126424f88110a32202c13084df02de247c25c4b7d8b8e094c1ae436b851a127c4088743074207541d282c703c60784405831904ae06bc0b7880706d61ecc28984550cf22db645d85ae96cb2d94366434b8696265a480c5a51202123a2dac4df0a7216d25b3c47b08fa19c2549c4550b5d29e6183893a94bb16e42b884c093fb2d9c4e4497993fa1caa4b1c551108e16242e0465f8cc2197c35b872516d923fe22b8a6511d323fc248455f858e0b2c18c80d911d217122abc6030bf6016a24fc5cb1026173c3fe880b0abe258c4bc849f065611fc0b0854f0926155c5c1867706d9153e36586d711e61a042e2854f06d925e62e58a2f101625e455b880692f3201c366889b0d961abc4058809081a0f4c05b87771492299406387e50f2e25e43e549638b9e1ff42e58813101611e44b18a790d9629744044a79891e11244034a5d882611e42c586af11e610ac58a896d01b2) (ReplayFast.packedGroup 6 0xe241e283c30b412ace29a8ab296ab23244978b9b0e05281e14d84ab034e281a32dc0f30cb60b0255ac09903bd280e22b8a0292c7167427882f28efb042c3be44a98b0e12a21f6c3ed12c52ace5598ab4964703045aa4a41881e2902577c01315dd2a9e1c08aa6815702ec055400b8022002a346c4ad1645123e2cd85970b32210a049c4550b0216a438888f3162a1abc206847b084e1c6c482896d047e26340a183f30082124424780930bc21a3429c839e8e930df43a44b8184ca2e22550caa515410dce1f68372956b0fc455a471395761c4a520c56514812d361f98b80908f0fb44234b0f87e22c3a4abc0cd12ad29461f88a508b5700442d54aef802a2d32553c041154d1f463cf8aee8e6f0be439b464d85361f42143c0130c9902ae14380aa8017167c0054b2385362c8a57ec29315f909ce18682729087201442148038b3a200a400c28f10010e8602583a095a70d9c1b7831d02e217822aac85f001e1552532c40f0822178c34883b5073a2b4a2d9c5b314c92f6e184870a8adf2504331856e96ab118c5aa4bd983f60bc25b6c2fd0e152d2e0708b4a9477144c5b6455590be006400b86e886e715541b9470b919224bc5cd86e8821b11ec582400b821a0a7400a800b078e1c2c51d82f080ab09d402a4bd78a4a08aa5eac33b17a70a541634bd18a1e096c2ad48c7892e15a446384c2896b066c25a49318a1e2f2c498897e979f0a540e8834d058d2f3605982c89797067c287890084870034017889d0072079426182430946075a5e4c1951345193600a864c978f06d44f7802f03c9055e1658157058d2e9e17e8ba6978b103423180c113852f0e18a87b49783105c2be4bbf8532039a075c45d02d203aa50dc89b1176286a5d3cba70b4d2ef6023804905952eee15a8bb9925e2bfa5dbc29301a20ac25dac16508ba03aa13bc1dd013609da1abc1d106ae0b1a58bc50b162e268a5d9c1dd0062078a326c2970c992ec61388051145526f614b89bc911f08044474baf80a60e5c1d44bad83aa0b2a31bc26f0c6d2eae1c6815387fa01341d440b38166054a5bec1d509ae0b1c165815716f92d2626f853916912ea602981b903c915460b484570aa123e62c0850b11f12bae15a82af035206d4575454b88aa11ec2c087170d9e1c942d2848f0a962c525d3c58700412e960d481b50dd12e8e29c84df11f52e861848b9f91922e6c497801a973b23245cd86f3125f0a444974b9b81a62d9247dc50b11f52e3613b81e49717030423186ab083d2e1e0ca81b7120221da5b8c595051e0bfc1764b6f8f2a0c4c5b1c8c916c60a4437e8aff16cb06d415a4b638f2a232415682af03522bfa5adc96113dd157e206855e8dcf1b9c1308b47949a209a373c7c50b961f1a2afc47b0dce14e40e2855e963b207413087be8dbf142c36f89a28dd70be426283788dcf14e440486eb0dce036439282c906322672586c2990e0529ae40e85cf10d1291627c8a3b84960802517c9d50de5287e357898c921b160423d890c93db1034070847b085629ac35848ff881a11ec0b288fe9347142c48049a1959a18144bec47f0b85240624c84df097115465b284908a9b160423d897d162a15442a6890092fb1c8c39488bb120a16942aa848e905b142c2c0882c92c302dc4ea495b95be27ba2d5c2990b5520b641685a48b570d0c2d58084921b11740b28902905b14e438886e310111bae23d853910121bac37386b70e4a2d8c21542c385060cbc16148098932137c26845ab81ca0b22254c265023216ac07e882c80ab01540f24373908e1544275422f82e20d8c16a817d045e22b20a9c15301cd070e14b83868137077404d81e080f3075440481c312b60dcc16382cd0af209e414b829509b20e1c010839b074a07840f1824701ce06540d8807904ee0d842e785cd134612a43d2876f0f4e1e8c3c987ad0f5611ec063845516b512a6254890d0fc61ebc3ee87d712261dcc3ec858d0a1e2c0a486c7070552195c44985ed0e2e1a6c434887308ae288a383c0cb017e1e0a254c7870f8621ec43b87db017e143c383437392b6075412984a909b2012c1d281e103c60dcc48644a983aa12a24adc1d509ae287c2bc890c838720240ea8a210016004400a829905960b1c0ab895b09b6135c1d284a303c2078c0e182451475256e0ea84f492ab11ec0b4858108ba240a2e3c47b16dd13d614c82c704a6171c16580b5095213d42a34373852e0a541b9838716fa06c403c8276895315e425482c70b8e151a404c80903aa0a34406c2cb008e2432404c1d5051a0b1c1658157008e02b44f782af12c206bc406880903c60e9426d8b7d03aa0a3416580471442258416380ad13de06bc157880d1012078c0ab834d00aa0212406c5cb06a20c5a404c28d03aa0b1c1658157048a02b4157835d05fe17423d0c28f12f91bbe3d086ee900f15942df447582962682222c40b0aca11d422248038b2a167c56747ff8496093c0c947b393be16923cbc4210e8715a425b44b5896a13fc2078420882b194420a858911a911462288b8a8e83159c2d34713846612542488095028e178234cc2350462134234ac1d5058d16f60cd85da898b05d4262456185320b1a262c1730109127e04780910ac10dae048808d0925041e083844481db17bc07840eb8e2616ba010c0ed009a127c40880eb00421ff4289850b0f66)))) (q (q (ReplayFast.packedGroup 6 0xe341d441ff877e0f041fc83b707f6161c2c08843141a217a0fec3f701060fec2bc828d052213540eb41d387ee0fec50b41cf809a271407941cb84f60c9c15d419186320c6c24785c8831b058c4f1418b85fe0ab2076c99f117a265a04ec0d307dd01a60e781cb00d202742e7881a813b173c4ca84ab0026173c3e6881510321d1411087b5104a208414d8539013a07345e782f3137a091c04383191046137c5e5825512621b6412d88f303a502762e787e709561f3441282210b2a0c1414d80150742207c04e818d078e12b45e0409d8a721ed423785b90a460f8c1ef882307522f2c12a8779009a1b8458e80c701c203b2034c1cb039e01a42dd83610b2a0c14255829b013a16e4237846d035606440c684ad03fe13ec0c582ea832316ec1b0829b0782020404187d510ae21444258855032229b41af8541147e1ef20d5c4a709ad06462af884c813b027442b8595060a214425587d5077e020c04083c1076e16ec1b0819114da0d7c193827b147e1ef4296826105cd06461db83c101060a6c0c8852510aa21342af884a832307340d5418b84a6152204ec361013a063414d8595095a15f41e381fc813b0c142ca84ab05360eec23785b907d207f42be818f0316064417582f1020a0d84009800d002a035c0988179013a2ad20fec015082d063611083050b2a0a6c00c810b08da0bc42dc818d03fa06ae123852c80d3072c182859509560a6c006801509ee088426885cb1102129c0d5857d0982148c28e801901ae01a227bc5cb10bd13460e581cf09a2172c44244d1839612ac26884f70b961f8c3e3854184f62f2c0cf88a889a3073426844f78b961fea268c4ab05360b1c18c83510fc61f1c1308bcb0c1a1b820e5c4ab039e0a6c42d888304421f143f081cb05f2209c27b887f1796067c26885410dc2063c32c88a3058e1fe227bc1cf1106216c11084ab0fc2072c17c88270a8a25c444387c504c2129c0d584c109860f8c29784ab0fc20be441381ab0d1a07343fc81c50b3a0c6427b459d8356129c26084ed078e0a6c4b185c9020a121a2a2c7c504c214e412a887f094e06ac26084c307c614bc34681c5039a24243fc42558a1e09520e5c4ab0fc2216c11087c5039e220c42087670536004c0e584970ae2129c0c884ad10fe0bac1788bcb09be0c6408586d900321b8c47983cb0a82209c3a6833b1272221c3fc80870a72294c2e281c710f61624528454197961b8432c819f0a1e098445187f906a2221c29c8254839712ac3f0885b04421f1414d84d110fe06ac26084c307c614bc278868d063207140e687f90396209c13084f793561c52268c4d10396209a268c1cf110612ac3f0885b04421f145e586e10cb2067c14d836111461fe40e682c706a21742255c2fd125d0b9e12381c5116d09565e584df14cd091e0d582768397216c11087c509ee073c441884110b21d9c00982f9125e1f842e6887b110e14e42a084ab04ae098c12d81cb063224e41ba825505ce091c5bc85c10df20ffc2b186e31262134443f81c50356026a173c7230db62f2c43f81ab00a90956006801510060b9c03180d7024d072e17c829b00261bac0e581fd05d609542ce85448a83216c14d801309be21fc0d584c300aa0e54260893909e214ba255c539125e1f843e284f70536156c37d86db179621fc0d584c309820f8c297887b09e20c6425544f789fa143c43f84d783561302255c5390ab61be4479899d10e5091e17c885b04421f1414d801304ae098c43d824712de1baa123c84110b21d9c18c8341110e25fc0e9c3ff16f101a61dd810b087e01a20e7c2470956073c26b8a21053600540e98595060a15f42e5880d132215020e9c1d310d10bce0ab8bcf0109074e123829b09ee17440e78a21140e12ac14d80130b36074c4ba808504ee04140c482f289ef21ec0e78015013606a43f088730f1a20345af87f8848f173425581cf09b2135c510829b00260e9427b895d048e062413a87368ae71154485454189560a6c2b985b9087e11bc00c81ff0e6613ec2a082eb020a0d7a114c14301dd08862cf8301002607e411089ad141202740d3896b045204145fc491d923a22824d6c30103f208845fb82e88b3f0c04009800d0b3e07e4110801917ee1cca238c6551126229c38b89ac87cf0f9c23849d3818e11542d2871d0e2e196435389d291bf237c077464d860208845048301002607e4110864d053625ac08282e905e202744018bf987ca04b2326c30103f208840d382288443004c006859f0602019c110864c940f073c5034bf7820a25aa47dc53911f525ae009896b14111ffe13d8940844307e4009800d0b3e0c0414d806700c2006449c8975095a1ccc2ce81550e120d7c3ff8253044213ea5fac0bf02c6253a034c12b025e025c0344bf3865e0aea2a1c3bd0a852fc644688bb13020a924b9c28f055d1d8e06487568b3f0c04085859f0ec625ca25ac0c7166612d41534bef818e107a2a3c0bb149d13de0e7819303ba135c13684f70a8d2d8e0898b628e9b0d043a64bed867a0ba25f5c40b083d2fa60ce875697cf042c0964be588aa109238fc71f05552f8e032822a95b70a4456d47b3913622ec3d94be19136274a399c59d0e652f7e0fb8222947b167c08582ec89e313c451e461985de18640714bdd91020c9c3fb4b8988c627622d0c157058e064c125835c8787) (ReplayFast.packedGroup 6 0x172c43444ad84c21232110c4fd0a2629840d987c2800b001411044ab800a24ca24bc0050c9911d60028474891f00142d543fb800a1312007c005001d005e002801684d700141354019800a00621a1c00506850d66002835887f300144ba4349800a0d221fbc00512a10fd6002870887df001449c4085800a02121f5c8ab05450f3e12e83668733149c0df8399098d0f0e0028a370f72003c1c443c184c223f44fa4039807200d409743bf89462a2412843b788aa142c1adc4ad13c90b0e50782a2848f0dd4164421f91b227d2101c15b01dd029e05380ff1246038a0fec491079e124a0ebc32106d1074e06c8083852a0b2a040c28d169d001642887810102215c34687ef109a0384002881b03ae020442b868d0fde0c9c1fb83fb09b6071442680eb01060b0c40240eb88f6197a040c84b03fa075c002881b109a1e040e987ef081a05bc23d808106320c8440282950abe0b2442a80d914e22d4407580c70fa907f60eb8005103621343c0816f12f226720e9c47b064e2924473899c839709ec06389fc800b00142e7885a81071fbc00283b71006075c2dd885b0106020440d835f03961f5459582ff03a612ac2dc41d7800a13dc42d41d3800a216c17f828f07820edc59582ad036e14b20d5c5350c1d06460b88b3a82cf100c0b340ed881a032c20f40a98046234204ec8bb14510016002881b10561d3c1fb83eb07f602743ea80a910ae074c34684db10aa1fbc0e2850b04f6173442f899710a21c4438e871b1166196448282e70e2a0afc45088cb0546201418c80a100561ef40cd82f70bae09bc1bc884d159a056c23d8a848153001440d85cd10be160405489970e2223cc54b885108f62132054c005103602a442a84fd0a261ef40d9826f03fe131a054c005103602743ea80a90b9a217a054c4df0932142c002874f07d616044cb85390dbe23ec3888b13033e1b8c47980950d322a5c529814704cd027607688550a16001440d83f707ea0fec0548195013a215c26d84d503b2173424b885f132e1c5c36e8247097502760ca80ed10aa001440d86df013a161c58b40a9800a206c48d880501da215428583f707f6173442f89970e2223cc054857903fa0a3426a81dd0fde215c12b832f11f102a6002881b10a2173442f891b100a161c15880a912da2132076c0051036074c0db85cd10ae217c2c080eb0152294c39188bb0b4e13f428984c10f7a15e44a140a9800a206c48d88050b76168c3a98319065e1fbc47889bd051a24ec0568377178e0f0a04ec48f10bd001604e87ef000a1ef4130819101da2152002c005013a1fbc0c888550a160d841fb808301020fe41fd8b2b100a0d6c2c385a70e2222cc054885709b6071426a85710b920b9c42f40a9813a1fbc0028b2b100a0c6c2c382830322215428585a70e22199416a82d70e2e1b74103829f10561d3c24c84df134612dc46a802d02fa02a40d1c0070c76068a0c8c3610b46020c04083f907f6027400281b703222cac1ad81ab03c217441d385c90ae2130a0d5c1b703a6020c0fe81d7031e0ab40d584c3043e07fe1d381e48323074c04183c1076e14bc13b81ab03ad03ae0db82b105220a4c0fe8a1507dd033e0e282e6814b0a3c45c409d87f60fe41e083bf076e02744218a0d0c35027600282d1014a215414681b705620efc1e083b7019e073404e86ef016e07fc4258b89109902765db809c819f0a340db82b1055a020c1e082cb015a033c18780d30406290c1f740cf851a06dc158889d051a06dc06a82b0814b07fc002868d10ae2c5c0ca884b109a2d6c4284005800a215c052868d0fdd02963ea8191100a161c05288550a16169c38e86590d021c44332827d10561d3c1f5831b13622284451813505ae099412e802b0336028c45640a5800a074c42b400590a2168c1e083b70dc221543ea8191100a09f426889470e3a19641518195014a13042978207118600ac38886650b0e1a0409a874f07d603ac1b3836f091a2b4c18e816902e2184c31c8605034a189c002817f02fa033c520870081d7168c1e083b70dc221543ea8191100a09f426889470e3a19641518195014a1304297820709fa230c01587110cca161c340813510561d3c1f5826504ba18143138609034a00140bf817d0e020b6c21d80ff06e603aa052c7d50322201413e84d1128e1c7432c82a3118600ac38886650b0e1a0409a861b10561d3c1f583f907f6125c2b887010b92029418c836906ce08bc42844d189a22142370c8510faa064440285870a16169c388866504fa1c7434081350e321aec32c8b170336068426f882b0e9e0fac4cc8781091a09744ff41918faa064430d468d83aa288230dc3610b4617420c8c3fb07f2283430d83fb07f228343f7819106d221440b787808c371fbc33b86791166223445d88a311420644015850110561d3c1f587210e2a02840bd85db10a22d9c2c28b850ca1183619b8aa08b3f144423285ae891f0f041df83b710860fe41fd848f068217222cec5130b4d152630d8a5a8a8b13f410a45418ec60aaa27dc565152d135e2ca85b881db142c076885f03220d9c4288679117616bc268c455109512b64c285a483230fe41db83fb032112ae147808301020f0417582ed040226940c482b2882f0bfc15743e9837a27ea1ddc1b117c50bce0d782b485cf0a0c5f94253861624ec5948976848f)) (q (ReplayFast.packedGroup 6 0x2a74010859516621ec414a834f0131129e01a816f018e0da44fe86770cf219ec2b3856d04f609fc14088f3111a226c310896d0b8627044d383811286273423f802d1335125e22983ff09290fb65a688fd07da23ea244c1d504ed0fde29c8b790b8a0fb612e84890da1047e5bd836d11fa11fc54a405f88fe2d3201ac0350642008408f830500bd047e19387750642008414a859506320bb408f8a3707da017e02f876e87db1654386810b0dbd047e19080210b2a0c9c3ba829506320bb407b8771023e1dbc383816903af115c08c862f0cf2272a08fc319064e1dd41908021052a16541a78b310133039c1644035806a026418a83030ede04cc3bb40998132047c3bb41338e0e1a3208fc11f11860fb4327411f8e5a1dec3bf80cd017a047c3958132823f09f40eb40998e5a1dec3bf80990ede1c1c0b48457158e19dc33c88f30c5e223444d811d05560a9401385670ada09fc14089870b82108c2f184790a6a0f5c1da4099806a165410389510e1a1e244ae84d711c6125c27e8521016e056c092811f0dbe0da433c888d01320aaa01ac77100be1dbc01a830507ed00d63b8803507ef1ddc444867707db23cc099ca630f09017e3848784806b00d43b7870708ae214456340358ee2222433c888d04c21cb43bd877f006a1f5415282ab04fe0a0447b819d0bc61d3201ac7710b4602dc0998195033e1e24034803508de11b449986de806b16542dc8a890a461b7c085800b094e04bc37f803500be0024261857907ed04ce066872d0ef61dfc099816102e207d613088890cf22234151875714ae23da099c59505a21cb43bd836910be19dc33c867f08f223cc324888d1136241415185670ada09fc3ab85c10c8a04cc2dc84fd04c214d429e81f5042504ce3bd877f088e11bc2368495083a1b7c1e684e30ca10266218815b0342066c0ca87710e5a1dec3bf83ed08a622b412b826504ba088c0f381330e46026447ccb77121e2d3424d860a8267097413282570e5a1dec3bf88fd013304cc0bc809903c922b6218815b0ef61dfc1b686770cf219f435788f311361aec222842109662a342ad86870a721a2c1cf87630f090fb64b48b7b06da09941f687230e52226c48288f9045e22b21f6c431088a107c35386cf092a08bc1f649698cee19e4479889b088a107a386c46f0a5216e224bc5950b46125c2dc85290a421b7c085812d00ca087438686fe92a316542d18497155e06fc237846d053a1bfa471c5950b7214a429086df029f042c253812f00c208740bc814f05d11afe4468be08723114c1c845df81c614fe14088e2846b08d42e0439187221852235c95108d61afc2ef85890b86170423f853f05dd18562b6827f05022704012892b0d0a0e4a1c8c56d04fe0a044e083910bae17d430a804f00d62aa41b549638d060e4a4aec5a3092e1654237846d053a1b7c37f852103f6289a4a8c58b08f2170a1c0c38106fa20bc4e0877a928701043aa89cf0e591c4e50c868b073d15061308a588237129428e8a0a8193125438980950a820bbc301862b0bf6040c08c811b01920f44107805c8cdb09ec50941d78d02196433681d69267129428e84c08e9f05ec0e4422f88fe1d3a0ebc58d03ae08bc452423586da125411a83ec91b303341c8893311b21092471c0bd11c524e60b8836d012a1252499c0cd16650fce1f983f10b89129e18284a684ab14e412a492384d22f7a48ec795062623245dd49098eae065c151410f85d6043c1784397872e131a2a8c45702d22e442b2855091fb2d345bb85c091f717142e1858b169923e605e8a4e821f055408748ef86260c543d7429d853a04245ec8016837f16541828aaf08da11bc03281bf136a003a471c4111401230623d88f4916f032c48e8368915706ec1594091812212522a8c58d0aa2008405b85a09153230451447b98082010c16045a1851e105a253c10b0f710b7e14788ee832707344de84a70b420b7c0c9435d808e012403e807f0a5a020c1ae43eb8ace158c1f5455f9046157c40f485f86d219dc33c88f3111a261c151485b828610aa42bc7cb14ea1f6242ac479158521463ea8678909b06a40da801a909722243e14843835206d437b482b835206d4382481b835206d4379480581261eaa401c8f3152d13ee35788f309f610aa326c52d0c9a0b32122c24503c51fbe0658a030ace27523eac88d11362742213c37f070220cc23d8426869b0d34166824905d51ef60088109145a02123dcc46d02551e0623d887281db115c07641d3903e11ec0ea86af11e61e042b2858d0856074c3fe478188f607544b685bf063214c45bf82c68d1f1a3c320476388f6262a3a9c041008a28643ac45418a820a8a117c22f06cd1d3e0b084908e1311ec384474d8a6a296a39bc0d9143d1cce56388e314e91c2620686ee8df32b84585465f83aa285432f46ef8196154236fc00f00321b7a1e1c3c907851bae4f385a68dc3166c598402980522c9236fc0170dfd0f3e19183ce845f05841174699890e1722346c16914f51366236846f14d9070e2bc81d509b22ecc0e1465f83aa070c5a2464d83a2021231cc1951149184e095812f029a025c0bc4609860a0bb20e1c299038516ae00b800f0032006a297c29512d111c623882a286b711541ad452d808e012416645279042173443e44f790fa13462e5887a898b02cc17644bb90d6) (q (ReplayFast.packedGroup 6 0x23cc2f6821d08ae1e642238655114e0f043fe830509ae074c1c887e716be207a1c8c4fd0b4601a41828295179e0e421e0ca63103d074e4108779018e269c32b864f0bda087422b8799062a111c32a88a70b2a135c55784fd10462404412881f16be074c3f343918652208c1c0c90103a62092194c5951512148c447897a854325b440f405f8b82017c2e1421d9446207a0fec36b01e507c65f8861e83bf1e9c53784631151073e0e2804d03bd04ce4468bf1054a11345654035806a174204cc78d00af024c3c24035806a218c3c18057013200840e781330f45073e1908783062a073c3df409982de0c0c18280990f7e1e8c18c8327095a02fc3f8867b052a18844e34057806a218c02b87a303e204cc01041f190c61e0c2ca809906320c9c3f8829503e102663d180bf158e19e444681fd0f462b1c33c888d0cee23cc03c8099054907f645087f080af00d402b81fd06320c9c19087f1078600820fec113006a218c3c1816f109220bc3aa85a3139219fc482886108f62a1433f89050cee23cc0fe846b0921015e01a805706320c9c19087f103eb008414a859503e32f341764057806a1e0c3df80570042073e43184ad0cee23cc531886080af00d43df886300ae1fc43c184ad0cee22cc13d894110c1015e2ca80350f06218c14a834f179e246404387bf095a19dc4798b1d02de20f402b88af13fa075404cc56714a6219a02bc7bf095a19e4446867711e605bc424882f0eaa02e402b82a1130e11fc0fa405791e61efc58e8849105e1d541518195032e12242ed85dd10ce14e4529899d0ac6162c20a851507fe1b4201ac0350f0e026402b4117881e104407f409981320c0c18a880b0642087204cc7c304c2026401083050f4e29bc10e8bf507820dbc18c832706560ca40ca8197033a09e4140867b0fea20c43108087179e073c5c6409995560c8444988dc80af00d43c3809906320c9c19087f500420a542ca82ed05d603dc0f3805707861e9c53780c70eba20dc42781170c3e271a08bc0c70c5e22343ea811713ea269c223844f08c2009c2b3856b04fe0a042dc85db09fa102a02bc319064e1fd419080210b2a0a5417680f706520cac06387c304c207c43d38a6f17ea0f041b78197033a0a0433c88310c5e015c08b41f18f86098419080210b2a0c6419387f5052a0bb408587c305d6031c3ae8837109e0e0433c836f02d629dc1c886570bda07c42ca82eb09e213e426b857d088e2faa1c8c9f517d2269a1c0c0c7111a1f544d38447033e16e443b851d0a4616aa04cc0350f0e031c3ae8837109e087404c880b15562ce42c6827d0c9e195c449816b02ba199447985ed0cf60b5c52f8aa30b86222421c88790bca1f0c47e89db0d9221dc240838f124d08763d38a6f116e0da43fa86770cf223cc44689f50ace294c03c88788133044c2ca85a3043a1f0c38680990226031c3ae88370b46223444d87d513ea269c2b6827f050206544e083d3070200b421885db0d7a11a210ec0c704c2222433b867911e6223444d89f50ada261c55988f6813319e432e86e50c3e1c8c3d385950e1a1d7c04c87f5165a036c06e83f502b60e44236810b037e08742dc43f584f61654063875d106e213c5bd836d04ca0e44218846d0216111447e8aaf07a62cdc41a86ad0cb224f21c8c595000a1d7c1c840998f4e16543868005018e1d7c14a83f500c202640ad81bf072316ac14e838103620f121c0c595000a1d7c2d5829d136a01941e2421d80ca087438741bf88da2f9a04cc36d01de095c06c82cb038a075443c8539101221dc0d98bd6806b00d40b78a9d0042129c04c8303060a0cac193831902de031c0df86790c3e1b340c884ad1286273455d8a770f22185c2ef41bf818e22343ea89f508ae09e43ca8791095a19ec31081be8133129c01a816f018e026439587230e5219642f7889b120a250c4e680f50702226c19380c70faa0e444fa4099894e0cac1938319006a05bc54e8021018e026426c86790c3e1b340c88943139a2aec53b80d90c2e138c2efc70908ae177a26cc595018e223444d87d513ea269c1c08a8f088e115c22982790ace15ac2b685b90e621e7c17589c109fa079c01687570817102c3284099894e0ca41958327063200d40b78a9d004216540638b31013219e430f86cd032212b44e680f51576036426c800507861bf400e88d0813300d40b780c7111a226c3ea809913ea269c1c08453095a067c33d86211286185407a44e3948e1e5226cca470f6106fe4e289cc8133129c1938319006a05bc54e802101321cf41e18734813300d40b78a9d0042129c18c85951662226c1c08327018e02640378087080606fc002870d07861bf400e806509c606544da84d914da042c304812d0af605e40a8877c89c7226c547888d0b2a1afc153844708a609e42b3856b0eae16e4175865109fa079c205c5350c1506fe44d8595018e1ec414a82eb037e111c2dc84f103e32cbc16341bf82de107c24a840b0dae15f42f784f9139a2cbc540409982de2a7401083190b2a2cc4063889b151e0ca419583270132001427183c30dfa00740df8bdd03361fb444d8329065629dc302864309fe07c42ed88f908a6151a1e1c5950e1a001414a8a390c12042c1e144e391362a3c44685950d7e0a9c223845304f2159c2b585b9169a0bac55284fd03ce182c487409982de) (ReplayFast.packedGroup 6 0x24ec05b80ef01b2029c16582d705b2061c2b6828b03da11a420f854901c508560b7863f16dd01362d080b707ee0adc147859502de09841b686790cf6192431080f5009a0efc2278089088e0ccc2dc84fd042a079c178815506be093c12243bf82de02dc33d862101de037433f8905092e215433b88f307e60efc2ca8391088e16e427e83ed125e11a21fbc5a1016e0a3c2ca816f04c20db433c867b0c92188407a80ef01b20fdc22784030112111c2dc84fd0da2085429c81e705e202bc49786f115fe075404143f782de02dc33d862101de036433f8905092e2b0433b88f307e60a3c2ca8391088e16e427e892f08d22dbc1fb82cb03aa1bc21c8c67f120a05bc1c841db843a076c18c8327064200842ca828f16e20bac2d080af05be2cac3d842df92760d7401b81890711076e034821d05be076c22b816f04ca100c1b6867f120a11d424941db80d2087416f844908a6115c20584310b1a105c0ed86770cf219ec479889b0c420fcc54585c1154614d43dd41db8b1a05bc1b6825708d624bc5b783bf08d2017c39585ef0cc603d4173804d038a076c01b81af160111a63cd80d101a60dea218c021051e115c20b892f165611a4156440b8862087216fc16f05be10c4048898f081624e2048c67b0cfe1884482809101e9113e13284030d4a0db2012c025009d0b7e16f802102de113c543858d172211d623d892f0f4a2e6c46486f288d7105c497893b065211a601b8b00889f19fc4828391086302dc20bc92f056a0abc0da81af05261b5220ac58d172211e424b8ad900bd102e58d80f487eb11fc1178b910d9a0f0644d89de85bf0a3c2ca82af125e2cac15680370daa02bc0588b7105e2291416f4391892a215433b86790cf623cc44d862107210efe020803f0086196a1c8cac1084a277c55e837d00bd0e0600f85568667165414782eb0b72079c2a24329851a26fa10ec06900161f6c10e829d06320c9c19087c900420a54182830305921e4c3d780d90543030413089cd0bd6123214ec16f053a1e4c369821e853b0c1447784ad048319dc4798856843b002c10e81f586320c9c19081f50f91087e46087d8843b002c3ed806902de1f4c3e78739037e111c2298449043a1b2c36b86cd11e61a0436d836d16f6098413288fd0f5e017c23f81d30ac6153c2e28b610fb9087600587db00d206fc22487db02de1f3c39c89c90cee1abc47987d908f61034215896d0926171406f85890a7a211a0a8c7db02de074c10287af04c20db433b86af11e6171429c87df02a20efa102c1790fb5074e0d98328837f06fc36b8681139106fe0b781ab892205e623d87d8823f0db4132811e82a30e6c3b187d882372b143b7406980161dcc08d806882030c4c0808aea82370c6419383210eea008414688f1058e0bfc20b82ad015a061c01b86fe80d3002c3c3877300d204043b7855108f61e12080c313125e2b12034c00b0f0e1dcc2d0802115d60c4c01ac76f0e661e12005c0350ef2208440e800b128a209a033c5111699002e08d81ab006a208440e8779018e002c03487fd065e0cc4199827d0b1a065418c8779103a0a7c0808823033e1ed418a8151088e019c27e8b590892114c0d0819b0fce031c3a288151032187c39181bf01de05e406c8aa70d460b3446a81d5124906fe0b6848b169a16fa0bcc6fb0c3e06840cd80c701de03d455389c1096623440478a5482a309f4063821f043904063fe832f0fce2aac32788f30541002e4108779103a031c00580698f32059422b87d50d9a124423d881e8017165416883190b461de440e80c70e8a205440c8113060a2cc4005806910460a7437b819b0342067c26b87b50a4214a41e1806512f61f9c218810b037e09ec19b833505da056c2bd877d02a205e4043860513ba189c2eb80ef02021044303861e823706ac18c8035104220743bc81d3088e115c3cc89a70c9e195447988a7040a1ff419787e70542208c1c084fd0a1e2f0c14f85b9048215d43da811b058d0a863fe858d0542209429c8b15103d0a86251865f16f908161828204848326f42dc80670aea164c0d882c90dee04440568612840b168c3bc80c7104201a426b8241040a1f9c2f3881e840b165414a820484831654153893d04f21f9c102c2eb09e20f0c5e7820083a700d440e8779018e269c32b85ed0439002e182800a823707545e588248017168c2ca8b3100d21bdc08d81b907ea002c2dc41ab806a20840e98779103a06ac3fe8aab0c9e23cc1e041ab840a115c3cc8447032a168c0638595060a01a42dc84fd0016208c0d0819f0f6a1c34290897b021606ac2b38b3d048106ae22484530e8a205440c82a10e561c9c32c89f504f215ac3ab82f10ca2079c0d54241833e1ed40d0819b08ae1e6418280c70e8a205440c85670aca162415289c114b6195425985f90bc61aec04f86f700ca06fc0ad862313d6013a102c0c70faa1c8c10e86ad0cb20e444fa40678e8e16e42c9859112f6019c2d889bb0482081400a800d01ae04c423a812e8653149452e403980be013c2c485d50be5002e2ca851d155e148c4bd810b00161bdc19485790072130a194c51d0a4625ec0858595155e0bc4194824b0c110a762ca819508de11b41fa89331046067c3da89b5053a019437b43f588de11b44bd41d3806a074c40e43918ace0a820e9c8210ef2031c4d386570c9e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c53787a7009a024401c87c3106e213c05386770cf222cc33288f30c5e170c05482c10fe902a6060858d05060cb416b8941131203f424081ed041a1b0408e84610d0d027601280a9013a1fd2054c0250b760d8400587db00d21e1c04881df05fa202c0898581106e213c14180a90cee19e445986651176260c19682d70b52169c06d843508be2c22054c0250b760d8400587db00d21e1c04881df05fa202c141858100721f0c3ae884f06ce0da4558825904be179436480a90cba1c8c4a0892d03ae120421b844d13ad02a62c086671176262410585a6813b00942dd836100161f6c3c380690122077c08980390f860a3404e86791176252c43b81b70326256a04ec5bb06c2002c01287db00d21e1c04880391095024618c8321064e202c3fa828f05fe0bf443d87a714de160423180c10b521c742f789c680730bec01c8321101501a601285bb06c2002c3ed8069012221ec02681950139029e5378368813b1e1c5cf893b056a062c1568a6f0fea008414980d506d219dc45980cf1139024603480250b760d8400587db0f0e2e7c0ef4069804a16ec1b0800b0fb60c64190832710161fd4147803480bf05ac302403986220c3c0ef887a806b24ec4788977058e00dc0568187003500961b085bb001600d43b9816f0fa61f3c39c809d0fc208d405389c90cee19ec33f88f30c42241442a8497004a03d4011803902f20daa012c3610b76002c01a877302de02743f080a7139219fc482802508060814249402586c216ec00580350ee6031405d816f013a08d43f080a7053a00944e486770cfe24140d58447092e215447987d30f9e1ce402f858914b6178c0cc81510fb9009601a85bb06c2002c04e87e10ee608d405387d30f9e1ce4034809100421634012844908a609042c6816f0fa61f3c39c836d16f6099402f872b0bde03bc07a802311a2037c3ec402582de0fd4012409180d200d42dd836100161ebc11a8773013a1f84053829d01521e4c0b787d30f9e1ce42ca870d0122111c224845309ae074c27e85210fba264c08589c90cee19e433d867d11e6226c31086bb088a03d421080230966266401c409181222722034c0350b760d8400587af046a1dcc04e87e1014e0a74054816f0fa61f3c39c80b70176031408080210b1a01a4223844908a6106c0e987dd03462bc433c86cd0e46047a034c16f089e01a433b86790cfe23cc44d8905082901a62c6816f172211e423f844f01762dec3028627171e03fc144817d05ba19ac33389050e4601a2080c0350b760d8400582350ee602743f080a7053a02a43c985950e1a040422384d70a42053c4c94101813a16ec1b0800b006a1f843b980a7037d02a60b787d30f9e1ce40608457043e0fd436683c10049029e3b9831906420c9c3e587c9052a0b2406c81f5060a0c0c3c982a10f5d02460b780a6804b05bc227839116f6180c2f98b9108f2024436b86cd0bde226c07a8025084902460b7844f07222dec24b811f0e5617bc05480f4806b027410781db004200d40c08235032a0404048893b123a05bc31f4091846a065404e820f03b6008401a80910203060411787ab176e27bc05b818d139224fc33d80d90c42273201ac78d020200d20c6c18d0f55076e107809d046a0654147818b055a1e3417e81db0f55083e04e820f0469062e147818a841f0c9c190831900420a3c0ca82b1055a02dc17f82fb05fa1e343fc87c514de1eac478845701b2273430f86210c5e19ec08e820f06dd08be3fc822f10e5091617e8b54846b16ec1b0804d0ba106b618782ad055e232401b81ad0e05038e14782fd15320ab2057c0410c31027602b80af08aa16040b7809d092a038c04a823481c72e5423d845502de2aec19583270b0216a438e87170bde1a9c560854714ee17dc30b80e3139a03cc062804e813b115404e86cc846b16a445e848c815f02bc02b422f88f60434524821d91ce261a0f0c62f0c3d06360698702815f160445f4069845e08d2026c069043a0134122828b03c209840b183690cee23cc33288b305821fd405782ff031902be0b183690cf2192433b88f30cca22cc057818d9016163414182e7065a26240c68a9b15460b5c2e181eb01fa072424086c50c8102be2ca828f0b420ab442681b7015e21dc178850f03ce084a0f0c16305821fd408987c306222cac4df81af082e202c13c829301aa00bc543867711660aec0e281e08583044c19480790f8621e41308a5906ca008433c82ff0db624ec0db8b870a1e21da145c319064e0c843fa8021049f0a342ca82ff16e2093c1754245809a08743d38313173d085650c8a6901e1075e06280bb01d20af41608567050a170411e8830809b0874034804d05fe0084048c0910303115c060832103ad024618987310f361e7c1c582ff00420c842c6816f06d219dc33f88b30cca23cc4828a8b0b82215410a87950506260c17380db13120b5c11e818103da03fc314862b0c5a176c1778a5b018a024210ac2ff00420e2c18980790a821ea20edc4570182075e0b78214809b01a40b7821d03b6013418c8327064200845b880f7048a03040eb424f92ee02bc16f4245851e16541758b710b4202bc16f8bb8809b05bc02680c108ae085656380a781220e42026c16f009a00842c683690cee19e433d867f0cca23cc44d8621120a0fcc5458a6310aa085415b828d12ee) (ReplayFast.packedGroup 6 0x2bb201cc0350aea0c6403782c50006008418f831d0b2e16642bf85a306c21a544de8357058e0b2406c8111074206340d58977056206540d781d9036e00e418b80e5002e021420383a9010e018c1c683e10252056c10b84551206286c30f80f3139a03141f888d0842f21e458b88768073213401c816f04c2144c2b941ab816e2b7c470861f139901be001806f004104ce04880b58a020d3c055c90f17022b9201ac0030632008418d8035004a1fec14682c70042161c039c87d02de11542d487170e361a9c482849507fa21d420689d5083a02dc1c689ef0d2a07641d083a8806b000c010831b063201bc47880d9004200d40388587035e06344f787a712c21e9201ac28d058e23c401085870b460d840388317006a25dc49d80b7015a00dc0c38a2e80e323c41468695137a01c405a80e5176e15f40db84af078e13cc34c407182260a3416289bd0712029c0da89ee80df0c7418d85870fda1fd40b784550b521c74340836f04c21ec41b28795035e0c3c57e8bba80070c6400183f1109e05bc037879f01820d7a037c84f004a21742cd875107620ebc1d5807300e201bc14782fd16620bac09987b7147e02ac1c4413382de2aec36688bb08aa1d441f8835f0b5e02dc28c82b310a606240e083888157034c45540a781a62bfc162838880db0364297406b81a60704159405b88be0e2a001c06b02c60c84035836302de05ac0ae8163004a000c02d405f85fa2cc44de8b9b0711016e28982d10eba20dc338823700be02442a9834f0d0e175434f85fb004e192437d806c804f085c109802700b5017e11b823f0a261c7438c864b0d76085c109855d004e0f4402d85fd0d3e01b2001c02500d6058c053836302de05ac0ae828f06320c8c001851300be02442a9834f0b4e1f441ed856705fa1ae435882eb0bde198c325889b03ce1eec4d78217018a155a02fc0e1064605bc0b5815d004a1c443578a490ea62864177837f0d86120c1d683b301c21034191816f02d61c4438e871711661abc2f786a714921d4c1ed81ab00be161422680c5171e2c840c18700800700940b180a702de05ac0ae875d0302000c02f40a78b362db43d640038eba144c14782dd106e0bb417580f703ce029c00180910aa60d3c3434003850a000c28987110e3a1c5c459864b0d4e085c109855702f6117c1eb82bf01d21092053c0ab0122154c05385ae81571c4438e80ab0c96176c10b8027042501b6036823f026501ae035846301820e041b5406b86da00941c0836f0cee19e43578649117602442a983bf0a2615cc2d3857f07860f6c03582fd0f4d01ae14782d106320bb417580b303ce0e4410b8213076a009c03543db804a0c9452480e109062864360837f0d0d0f0e18c82dd078600d2035c6010ce601ac02d43c386de19e4324831905ba19ec3108323064a0a3c17581e7042e084c01f8195113203d21dfc45f0a36242a035c06d00d60ce21c8c8f10fd100d601a87f48717146c2d7418383060afa1c0c26106db0c64190836d0cf20e04119836e86db0304470836c87030d94190436d88c618bc45d811911ae03dc2bf87a10f850d9623180c106ca0dae1b78679113622ec4ef88d686cb0634020846301820d9438e87170bde18c435380f5023a1094047801f07ae2c921b2c18d0082118c06088d70b5e277c35685ef0c6203d408e808f003e0f6c592418d831a1594591435f91c21b345c9432186422cac4978b0117361e421a7c45f170502462c28090823f047c4d3434d954a160442c4289851207ac4c4432d84fa2d4c4614329864e0aae066819d05550c9e48485da85bf004400486fe85bb0bf43d242d993ae1c041448b8e81d7038423d80ea843b087401287f110c20a7416e8326843b087416f807903aa0b640ebc28d03ad0b7e14e821d06c20094433832d05be0c9c16c853902de24ec4bb81a3065220ac4328b1d015a126426f8b26865b0094143821d064e0b641968976866712344908212865b21845798332843b0a74196832705b2009417f8861043a008216cc5bb06c2002c16c433392aa1e8a196c5bb06c21742195c3210f260c043d7432185fa0bec3c8421d86420caa075c0eb128208745b9432b973229d2193c02510c50c0e28d850907690bce226840f13ad0b7e012886885bb0c9c07085c685b300943eb42c1856a0ab41488af2853b00943c140a9836a02a2022c0450086134a06bc10905c6035c01b8838851724bc378413b801e00641c44137826e04ec2b382bc827b23cc4598141027a261c15e40cf871e14340674243881a2992044c171089d00fe01f8088819308cc064408981120e02120c3010f7908d60dc8242845f137c498421f860a0f0a01ac28d0069083e14a834c841b0a541a7420b86122d8a102c30b125d07d618382f283bf0a3456d41db817a0a0415241d7919220320e9c163018203ba0dfc269010906ae55684330f75068e0db893a833313bc25741938d262aaa02fc15d00bd06360b180c10202235a0c0c15d15a105e63d580d1031905461be8383096d053e1b78679107a037a099c4050ab9047e016875682031a5c07740df9176140409940db917a235a067c743084502a60d48702814f117c343409d86fe0e0c2674091889a16a2034c037009b02b406a4039835e06a40da86d4804b009403485bb06c2002c3ed809d10f60bfc405858d0f0e)) (q (ReplayFast.packedGroup 6 0x161c01083510265001e0348003004a1e540398007014e1e4459580210b0e00e2039c7a500d3000c039808f00d20a3449d89771192075c0ca81b701a6061c1c486ed0afe075458b828a811f0bf40108587117e2b8c130851306ce22f45d340738006023c03980ae807310340708283057a2c142b7865d0cc20fc41c1866711361adc16a82d70ea600e2057cb9f000e2d8a053c2610a260d9c33b8679116622ec3a08940811f000c5ce807385fa00842c388bf15c626cc3fa4071947619e2036cb8f153d01ae146888a80d30a345de403988720504274818509061b045c78ab8800f000c0b788bf06d2159c4f04003807200940018007110e0c6427b806d00d601a4409831106361f1c3fd84ad11e219ec06c862103a501b622b80c102c601b42068025000e211442e876b0fc62fbc29f87d514021bbc08886ad0cf21b3413e84770cb218c4064836e80d300e4089800706320094035881306361fec478893b00d225da035c03900da00940018007110e0c641b08b71049e03dc3fd80e100e100e600380250f5a01b42068003110e14ec42e8319007216dc27b816f00d61f8c0638b5f02221fec0398813063a09f453e89f3166e023c46840739662083414a821f01ce0b3c17584f1165d01ae3d68319014e204c18d87fb051a24ec4bb807303ad00e6036840d004a000c00388870a7621743b584f702de00e43f180c716be044401485b9088e1f54500867904fa064424682330ce100e601280070006221c29d876d06320c4c2dc846f00d611b4409855506361fec146893b12ee075c464803700720f12053cb31174a062a039c8c9030e029a036c007004a21d2035c28f110e0bfc17581e708822dc427b83611662048c23782b30aaa06540c481fb0dd21f1c373806b0666143c4404029860a0c5440987c704c229f2003c5cb000d007603689ce800f000c0398007000602bc3fc829705321c0c14a88110052031c13c89f50cae26e40558623063a00a4001801d10b2031c53e826511a1001e001800700e705bc43d40078052031c0398003081a044405787f9108221643b380b30176038c11f8233046e253c41e836f0cf21a04446889b03b627d454783d30ace15ac13f8897000e184431d84ff0a060692071c003108221643b380250ce20ce40c882650cde19e441e875716b102ee00180b5804a13da059c0c706322aac32b89b9138d02be0148003004a01cc5af84f68053172c014407182de03040e981e100a5018e1e480ae807f0a3457781b702f20ac201cc18f002a2f02014c0030fc221643b38063063202d447880d900e215fc2cc859700722b3c18e83cb016605bc01f87ab0182074c22b861f0c4218bc44d867b023a10942568191005100fe0b7831f063a0c6447880d9051a000c42088590ece103408981ad0f8a12b413086790cf61a044fc86490c4200fc4e680b7017603144f78195042207b416981eb112e112423b843c8167000c43d407180060c6447880b301b20a3416388590ece21ec0b780e310220c740728319056e01c2071c0030632038c3d087ab05421f1205ac025000621643b387f90646038427b816f016a03963d580c103a6115c30f86210c5e226c33d86cf023a1094256819108b600a205ac0030636091440840af802e04ea039c00310e5018e00185cb10e5014e22b81188073163c2cd88108007009401c80030fc6251443e40398072166c0298945018e213c41b875d1016230c18e831f00e5014e00180390b36165c2cc857f00a60adc3e987390f9e1f6c3e5899302de115418e831f0796240c2d487110e3a1c5c38d86650d0217bc35389050a8e12541b780af012a10344ea847705de18145878965171e18ac03140af82de0dbc04a80af01de03cc06288d0807303942068143128a031c42788370eba044405a8587063a2aac449867b0e2e00e205ac0530286039420680c7022225143ae8837109e0adc18c880b016a203c11684630f4e0a540a789bd0a5e172405981590eca0bb42438301078e08020a7c295137a14bc06c80b316461d9417687a7060209320a1c0e5081a000c3e987390f9e1f6c0b784550286161c18e831f13aa16a405d80c50e2e1c6c3538905083a12541e68af90bc2181434485db0726127416c414380061f6c02983190f9611540b78133852a0b2406c80b3031a0bb419582610a26242a072c0e5128a21b2072c0030fb102d6407844d01ca02d2088c147022102d60128671016a224c555407b80f60d5c5df864c816b19ec38b80b4815704e411440538006014c18e831f06361f2455588930e2e031c39e87e90fda251c048845f0a022e0456a890e80a7000c09983250646014c0a1894513ee213c41b875d112619ec38b80aa828716142c187d30e721f3c3ed816f08aa211c24a86d70d9a1a0445d80ab869e02aa029c00302660c941918053128a27dc42788370eba224c33d87170a020d3c0488b8115ca233a029c00302660c8c010859b06321f4c3ed816f08aa16a438e8681091a12b412b87af06ca1e4c195800516621bd40298a2a82671f244a287f4815716142c180aa82532e3c59081830c65044609c814316a10396407845f018e05ac132814e80e7224c037c67b0e2e04ca01cc501018e203c179845f015500d607088de80070c640128003006a15d42bf803910260c6c3fd802500e60b1a031c0ff03de) (q (ReplayFast.packedGroup 6 0x160423d840d01d603843598a49066e0cd40b686b90d621814331889b13ca0314094405385fa1e62000c16508c6030440c881501361b3424a88cd01461ab435386310e2e014c08e8949012216bc2d4814101160f442c183b50c0218b408180010a260172051c06f103d026e44d88bb1495023e18083fb03ee2fb203dc28d117101d60608b4a80e30874034c86b00061e3a032c33105aa08e42e040638b7e17141198b7680bf208c41387b50ffa1464448403586a20cec443821d104d00a62e58006803b147c50e4007800621a40148007000602dc01a80250fae1c1c06180b9003a0c643d180a7004220bc3aa8849040e017a00ec003006a00943eb87a3014e008441787551092081c00e805f8146026a00ec0030146000c01088610b0e1e8c4178755109200d418e831f10c601d428089470b4e18942238459089613f4432890f0366130426380870ae215dc2bc84a500be00741ca806280bf01ec48c4025835e27ba003c029016e000c434882f0eaa212401a82070fe22184070805f0e0e030c05c827b0f46001c010858706361ffc32e8661111a199c35b88a305aa0b5c0be802502ba023c2ec40258636026a003c00301460c04002859b000621a4430805f01c220bc3aa8863004a0c641918b310e0a06c40328923000e2464082812f088e01a436b871d092a1244280840307fe2c3a003c0650362000c180886904e2205c00384fd021604bc22380690e3a16ba02fc20700061f5c0d78b2b082e0ac4010830f04f20c6c3d18941116a17c2003c065036209c440b800710720f8c31a4029800621a44178755109200d410380710052218401d816f00be008429780a701b21e8c077845d03e1029e2cd829506a214bc18084c480bf017c04d4029800600d443480710fe200ec0b7802880e3000c417875510921f5c5958021014e1fc458c87a310c61174038816306320c7c47880d901de187c310862f117619ec254836e814f000c18d828310c22504459867706d2028e0b7886280eb09f4388871d0cca1a0432c836f0546099430289ff0c4e05fc0be88d505b6104c07f405f863a0c7c13e85871186014453e864f11260994332871700ea14042d38647172e104c21a805f05b606140f9409b84fa161c1b486770cf2199444688bb05aa0b5c46188a5128e169c0be84e5014610d40618516811f10ec21c842a8113026c0df81dc80f30c6c038c69b117a2b1a01ac0350b76000c3df87a310c612ec22e807080a3251c46288c2806b172c01a803980061efa01ac03500720144289850f10fd0146001805110d100e60018869006a0144001886506c22c74431808f13521f5c2c3803900410146001882f0eaa21241b0886300a201e43eb4051851a06dc1ab89ef04ee073457940358b9600ec02887b1006a02243e4408f8a3212b41308679135222342b388ca81131fe43d887ed0e7a1fa403cc16f095a144c1308679121626a441e888d08b2112c2b385830ca20a9405c8326806b000c3fc80350a2609845a189a880a3000c3df803b00f20144036c00310d101a613d86810cb217bc331836f114603cc15f8257032a073a028c06902de0da433b88b30f7219e44468003109220bc3eb8721114601b406e819704be0964028407180e212b2034c00310921d5441787d700d201b203cc0030f7e000c434800300f205bc1b48679117600d401085870b3901e618d8035004101b60b7848d0cf2223445d88a31142154c0cb819d0172176c2f18b670b0a0c0c44b8459121501a6192832304be138446288a3032e0146451819d13fd00ee0018862806b0bf4464882b058100a64308035114100965b58368803f06842de401d890a041a003c051036200ea001c025000e21f40b7800306d219ec3108679111a21143b6876b00da221c29d801f0f5a01e43f180c7003a27d44d381db13ee273c07a802904fe008c3fd80d90bae083410785f500d2021200fc16f00060da433f8905092e19ec3108679113618bc33b8025000e211442e80c108ae014c08e88f501ea2ab4044842513be10e400f804f11a217d42fe86830d0e01741c9849b0a0e07a429b84ea80f30c4c385406d8c36001e003808f022601e403680070742115c001816301820da433c867b0cfe226c3108905084a03d45d5849480db000c0038163018201b4268408f8006001c0b180c100da02d42e581630ff221cc5a585eb06d101ce30f889b00df0304469406d88c60da403683c10cf101b606d8368807f09ec13e87e4803b000c59c8020800f172c0018007007e1f8443d816f00da1fe41b48b390cf60084310801c80db21ec00181ca807f001c01f8945018e20dc427875d00da19e4446889b1176269c4fa834f0ada2cd406f406d928a1d74427883700060da41b3815d04ba01bc0c088930d4e27d42b6811f1381017e2c3832c807f000c3e987cf0fb605bc22a88bf06d2160c2c286791176238450d85af018a0f542ea86850a160e4a003c0070f56017c14681ad0f8a00e440888410ed21d9c130887b02de12b433c864911361b6c439803f15de103443f81790a1e27bc0ca80a91202084c04f888303d601b45d681d50d2a17d406c88af06b227e40628069810e013a02fc0070f5621ec0b787f900060914408828306d219dc459894110e500e61468bbd0b360d4402f4007853e000c03480070f4e29bc22a88bf0afe) (ReplayFast.packedGroup 6 0x173c40c400b80e2002a017c0ab12f900b64f4802e805709c41348012803706bc53c4007800e1e9c05a801b1016161c01687db04fa284c431401b80762084026801b0fb606bc48d401b80762084003802b00360cec0338177029a291a033c0070f4e025c3c380bf0076208402682f704de0a540ad8527048e0364080804d016a2b244cb887709fa28d200dc02b000e1e9c01d87f50f0e02fc45088930e2e019c04380b51142224c38b864f11e620dc3ae852708a2167c280801b0b021832033c03b1042013417b800704de02d401e81770296149c1748ac9132e21dc48f8119027500ae01d8821009a0bdc00387a704de02d41bc8527067616043fa866d10c5006e2c088a10f3a193c44988f30e2e170c2e084510b4e05140334007809a00ec410826f02260c34015880b0036001c1bc401b809a0014186816b011e042409080f1003500ae026803b10420c34089802b0fb607d44b38ade80571e1c13e802b0cd2224c05d402b809a00ec410826f00ee027c1ba802a813f09f405a8787013e224438e8659017727d4431409f809a00ec410830d04de0de4026803b10420c3413784fd02d602ec04f8876817706cc112824903b9027e28580b480ef09f405a85870f0e013401d8821061a044c137884f106e02dc461805111261c5c44884fd07b20eec03b80bb024a08ac11381a70366079c00d887705aa036c04f8505027e10d458340bb809a00ec31b882080ef0f6427e827d016a161c026830d0226213c41b831905aa0b5c0f384e5086a089c23386f900c22d5c03f87f4805709f405a8587063201341868207106e1d7406b806100ee01fc43e87f50056111c09580f702aa02ec16b801309fa19a412588930c720892015c27d0b0e251c02882c30e2222cc33288f30055035e13e85870262049c2238934807700ec3c3404d809a00b43ed40a78506029a042c28d019101363e1804d10ee02d40b78862809b02d43e185130f0e20dc3ae84b110c621b40638003081a149c2c0899713861c7438b845f0cb21a9c0878927032a06740cb8393118e1a1434e82811255001e3d3803d02ea0cfc19e82f9000a0184003812704820b8c00d81b11071001e00384470f4e001405a834110fa160401e808706761fd418c82f90b462b7c3ed88630a86013417082e5010a09cc27e83e5146214ac2d2843f0e2223cc52980fd0af9021613d80b7016a160441b875d032a0a9c3278657112622cc47985ed0e2e0af449685c10b4a05142198066809b20e41f380370109001e3d3803d00c200140ba82f90262001c56f80d6805f17a4154402d8f0e218c0018821016a2e843d385270b0200b443b850b030900b605a8863000600b4293858110422e843d381b7027600241c680a8805b218c00188211742060c43b81b7030200b4146807b06ee0dc40f282c9005e0132016c863000620840c083070f8602d45d087a7036e246c01085cd10fa16043ae8837109e1fd40168513178906165e2886c8303241c48b81a3046a06020c1c18310fa02d42c0849910c6000c4108ba10f4e21b4206806f0d461aa446a88a704f206141838bc50a321f0a0c2c0b517920ab20c1c86300061734410418185220a4c00d40b590f6218c05a883e82df1e1c0cf850b021e224c38b89970006149a087c9a70f0d024600a81f9000a043a003c0070121023e003808e8113001c044416b800e0fea0b1c00704d50576003838482b3001c1e24085800e110a041c007077101fe003834280fb001c1fc4077800e0d2201ec00707dd004e00380848023001c255400981fa130a003c0130022002404185cf0e061bfc2e686e90036001c03f807d00ee1d2c3a8803d0de6022c48c40838026002400886f701061bfa0a7c4c9033103265d680c882871a5406441418cbe032209dc221019104ce0e180c8825f13d4064412d84a20322094c4bf0191048e53080c8823f0754064411989921b1a088c4db0191041e26a80c88207132445840fd8946032207dc4c90741020e00980090022012e10e80290dd101261cf868f0391011e0b681fc800f1cfc00980090022001c02386e9068e14b2023c72f0e7e011c02480fb0e76020c009801100121c141668319059615e42c6804b1556193c47980fc800f1cfc00385bb06b9001e009800900221ba42e58769000e1d1c3ad873f0092004c004804700220b341a3876d0e0a024c3af40fd8b8214c426e8a5f0191001e009800900220874374800705bd03ee39f800903be2ef2041c73f00fe01f403b8049008e020c50840f988aa251a078c1b1124503962f0890f003e2a42071cb4d00c6156a06fc58505e5036e13e82da8193219c06d80c8805b0cbc28985870506265c4af80bb0e221c7438d80f901f603f433288f30c9612044c4828900ca1b0436186c903da178c34382ef00b21194131840107ba00b410c40db90ce173c44185cd10f22214049887081471a9c05140c9904a000c3c540bb85ae236c2d340918602023c096405b8aa6016c048865081730384063827b0d461ab445986590bde1ffc15f82a701e203bc055823b0046023446840a188ba24da015c06500560cbc4c182e713121704050817b09cd02ce23883eb0ad61baa057c58d15d102a623185a50e3603042f68424814f161c46a4075881a16cc03a40a38d9e23b2005c00b105101ce0398074813700043cc408b88aa)))) (q (q (ReplayFast.packedGroup 6 0x3ca04dc4771585024604880070136173c3d5409b81361e8a051c0fd00ee041c091409b812217342d1813e81231e6410e87ad00521dba03cc581030901ce07f80718c4e02d2036c017025101ae13e858708aa1c02012c06d0f1900663c6878308aa1034355841c801f00640074017800e005c012807100e601e4026809103e201aa045c0a3144501e600b81ad00f201ac3f840798b9e01cc0128017000e0a7c0f787fb0ff2032422a8079011605ba03cc581031a1fdc0f587f280e700940038783031e01cc3c64025802e17342e5804d004a02dc00381a700d601e401481f1103901e601087830f1a161c04d404d8fce1fc40018774802f06ac00b8025000e02bc3bc81e10b961e0c3c6804d00f102be00b85cd0b9e009405b80070f061e3c3c68581013727543c2407380ae1e3a00bc073036206ec04580170041022e14781bf0559005e0e98003004a01cc0d880d3000e005c0458827149a23ac40f408b8006026a00bc017000e074c01280730362034c00680b70b9a173c04580b7081a02bc0bc89ed110d02be2c383b6811721cc41987590f4a21d422a850b122a1ecc4af80df176a0e3c391847f08062d34057401780e606c40e980170006001c41d8761104617342e7888110fe022c4374017800606ec00381d9002e07c415641d9837615e44db41d3804a01cc0d880d30f46001c0e983610b9a29ac43581af921a2182039c29300e606bc0e9c81d00520242039c007004a034414981d3035e000c3cc8073103d074e001829303b2074c41341d9852606be0d780168363009400380d50362077c579837b0cea01342e685cf0dd21c0c04586f2804b076401241978f1a04f43b7402583e60874012886b00521e0a012c19703e6000c0128774832f07cc0018417037e065c3c681f30006105c0d88007004201e603c876e83e7001c3bc881d082e07c60cb81b10136209a00bc1ad0559003e00b800f0097012c37f41ef835a01aa0f5c50b1789078610e801a812301c440e4039812200e2015c02b0071077e4b3803880bf081c02f4025804a00e2035c06b007102260448038803b007401c4005800a00e20ecc1f50071075e1cc803883ab2ec401c41d3937e00e20e7c7eb0071058e0b18038839b28dc01c406180c200e20e5c21b007107260fc8038838709bc01c41c1845600e20dfc2fb007106ee0dd8038835f06bc01c41bd861a00e20d9c301007106c61878038835b0c1c01c41ab8042069e5958038834b07dc01c40ed88ae11ec076419d847a08fc38a4199844600e20cbc3110071063e0c785cb0f1d063e10e85cf0ef1043e087825d015505060088140831b06f401c4149838226da09ec7790f0611743c2840d0fde04a40db813d04ae09840f28039074e2cac51984c30eee13f42bc8587112a270a09ec16906de19e445d80a1007211742d784fd1302226c5b4894911ae04a40108565037a0fa451284c680cf23cc459847f066e2bd409e80670291062e0708b8f0e250626010805312e5061e20680e1085a25020c2c513162104de09b80388307194c452418181c2031c10a41778f0a000c430413181d60cd419b80e108f614e452484fb11ca18743658725156e011c09840ed91d203b2043c0c708f6103407580e1149209ec05c85e7066e2d4435a88e5054e10841e98127151e05b435d87250966021a0b8c1b30071053e285814e82df1fe406487f3168603044ec416b88fa216a083c4ed020d0206040803882c311542d2412982d61f743eb87d9081a001c0b087e308f61dcc10e89130a96160422a86a711ca2c0c20e8af709fa0e343658803025105ae0b087e3043a244c3ec87d70ee6001c0b087e30b02142c58141618ee6173401487cc82bf11740b4890a82ab11e45ba414b82c205c405a40dd82be0cdc06e412588ba227a06ec0dd027a11fc0a440958ab602542ac4011823e004204ac0950249050608f8141058d00e63b880390f7e052c3e285cd0f8e001c04987c0829f16042a68b488297173c3b8803980721ed2008c34500fe004450241458cae19542f688a70f2d04fe3d288050f59016e45d813f00b504c60988b1480a7051417a8052828b2c7c3fe413b838a0ae4217811082070bfc18587fc81931f24058c20b0f29023e08f8bd4810309bc0d9822503ba0464091406988aa031c4e9856712a6277a00dc06910522f6c040801b110d02064148145051a0204047830b040a21ac12989770a7602c405680c90afa053c08185b9077a04ea00dc7ad1052001c0a2814b00361f1a0a5c0a10e2e1a9c3c7886b00de21d20a2c86b0ff61e3c00188290b9e2f6c29388870f5a01cc43a413f83b60ca209dc3c708e504de0de812281cb0c7c59f403b80760392045c03b011502e601d80b880b700ec02d40638076018a098c03b16ed04b601d8242824f00ec25a41258076099a087c03b15a5040601d89a081e300ec5bc40e380761d2206dc03b0979035e01d8a82817f00ec34340bb8076179205ac03b0c0902ae01d85e0813f00ec250409780762342047c30b1275013604b804d01a2034c04786f6812f013400180d301a21bfc047c30f12cd01363b880030f6900ee424803b10b201343bf403b8b96217410e803a810f2b5c07140778b9a04b2032c58d00c9019e09c81368017172c2e7800a809b001c2d1800308aa206456e85cd0d962174479834c8077) (ReplayFast.packedGroup 6 0xac001878d0e5a2a4c38e86810c9605dc1e7819106ce0dbc4d8801902960c64010838f0bfa02b40f380268037003c094802b000200a4019400f830a0004014878d0002001c04980170252003c26f802b0e5a1dec285845515261c7434086590322076c00f8775023e0314010801b0305007e2858a930e3a19640ed86810322228c00f80de801f024c0038001002e04a4285802b08aa2a4c38e87170e32196431886a70dba1aec0a88999001e05a4065802d019e24a40d0805d0bfe076c396801e801f00ac00b8129001e00842858a930e321aec4cc87170dba054438e86590d0202cc0ed872d0037039400f810e801f05b401b807d0a16005c094802b15261c6435d89990e2e1b740a8871d0cb21a0405981db0e5a007c06f8775019a029c14a80d305da006c007810903aa020a025c0d10095034e066810b05d902b603e828f02a60baa04dc2c7177e0b32027c587111a199c45d88c305ae16b405b80f7022a111c095401b82da013c00d80128097034c025403780fa00da049c09b10fe024c3ee80ad000d03160668bd2815b1e244a28864815704d4048864d0026039c0e88560814f03340e64037853600da04fc01100a1025609a80128127024c04d887f012a208c08e80170a26219404f87888127005c04d887f0a2624bc3c480a701261bb415a80d3013e2192053c789002e026c43f851305260abc43280d1013f2e2c206886e813702542e78822812706d40d486ec809f01f407c8092803701f400d804e812b00a43c4409382da0414176408d85262532027c1a505d5008e07089f10cc226e432e889b111a09ec5ae893d01de008c046804f10d217d420689c107a6258a042c0c7081a03840c38a1903021ae44ab86590cc60e4c49e82bf0d0a08ec31e874e80eb080c1bc405f84fa09ec408808f0ff1014e20680b917dd003e007897a807314e438887190dc623cc35d81c7152e0254529403782da072401c810b05e1005647986af01c211ec00a842b0a62201a00ac6af1166038423d80eb027627c2000c00100550036287819f028a24f2000c0010f9a001c0068827128a1de2006c00100161f32000c017012600dc00680fd000e000455f88270a262a4c38b86a7036e051c149829100d61bda000c0070126003401b87790002209c0db85b70245003601b8015157e208c00b815300be1c6c4828779104e024c029800715f2115438b86a70e3a192c38886af0b0e003428788150e8a207c20689d5083a03141c780750fce0a344f78085023e02ac06c812f02220e6c1d2842903c611dc12b819501ad01d62068125093a062a00ac0070ef2030400a400d8ef202dc006809f000e005640f800108ae05940458b46801b00dc05b8015001a035455f8053104e161c40f89d5000d00de049811300ea24ec49780370dee02b404240758ef21f9c089892f013e001c03a881e81271de40038093013624bc52688270002044c04fc0d301a21bda04dc81f081a1de400380170e8a040c413851308aa2a4c00087110e2e1c6438d80530d5e1a9c482858713ca151c20e80c5014e027c04d847701d22632053c81f081a144c54987170d4e279405b8455083a161c38d89050e221abc1c78497079a208c0748a1901c62c4c26680a681c7132c053c0a700f61f9a04fc0e3013e07b4299860e82072934049c779000e14e409e881f08f6024c41381210206115c0b2858d0922244458a413d827a0a3400381a30abd04f60038779102a1d143f38131103d044e15a82af0526210a06ac11301a902460b9809081a7034c048413582ea0242096c2f9012104861898090823b0c2404840d181a20242085c10b012104160828090822f048404841098212024200dc353003503e61aa801a819b0d4400d40bd8b9a006a03ec59b003501ce2b4812c8003000c000407188ae047201cc29b007101ae07e814880c306e41cb4051851a050a018c07314d500ae039881c803b05c42614005800e01cc014816f0f1a0d8409e877b0e5a12c40198455000a008407c827d0b0e060c02887110e3a033405e86650d02174c09a819102fa05fc16a82db00d60c740388116800b00a41b0816f006605c43c68455053a006c0cb877b0e5a12c40d9800506320d441aa807d009a00ac030827b038213f42d787110e3a22cc32c82bb03b62284451817b019a174a002c02906c20a7400d816f032e00cc00281b302e2007437086ff03ae1b7c51e810b0af200c417484c10396079206fc3cf01bd06162e5801a82df00a40c7411d8182059408e40418082010c4f8873c82db06cc048415385fa0242039c78300530874014801a80cb019403982d6824b0a0c34e40a982ca030405487b3071a187c36680f502a604920afc5130e3d04ae04881bd0255051e26182b1071a02dc5f24025804a209a037c7f10fe601bc3ba413990c203843f840ab823e203202dc177103d00ce3c6851304c21dec39680330cf21bec1b3836f0272016c38e86590c960aac0ed83270bfe001c0af8191015608dc11f802707fe157202dc5130b5e11540034033911a016a018c579006200ca09fc2330ab5041e104847f06e502560a38094803721ac00d878e81ff06f4048401b800620a4003801b0b9e221a00dc01b128a1f8a079c16d093e03d206fcb410155032613e8587030900b623180cb005902d60ce855b046208cc38a40af812e)) (q (ReplayFast.packedGroup 6 0x1fbc48687828013001c00680bd000600243b388410f1a21cc43481310ff2004c055800300121e34094887310d221043b381310ff2004c001887310821e343b380fb10d204c43fc847b050e003c0198b0d0021004e001812906320cec4ce8193004100460018379025a00841648aab01b213ec327400f84da09d42478703007600d41ef84088013002409480030b0214e428985a70e2223cc58a800b8f0a251443040098016000c004878d10d221043b387f9026221ca004c00f0016000c29c809102c6160407f80510096022427e81c50232066408b80090042224438888b311e60b9c00c400f8252000c2c080ff0016014402581cf00aa13f418c803d14a6008401f804f0e45003608e8037023a0054017802d0af2009a005c0ff038601440ee805503a201fc00781ce801304b400940038006002400581848013173c001c0070006008c012800d00560174018800104c205a400d40038006005400440038022000a006c01d0086003200ec023002200360038003001a00040158025009a005c28984550b5e1c5c3538045008200544d9880100b100360228041023a24bc0068159070e01da006c29301a20aba001c007004602f400180570132008c09480c7128a1fe4439805f021a014c05c85e7001a249c19a8453054e05ec024801c80af008c09487f110d209ec03c8195001300241d180568007008c0208003038601440ff4043851a047c5398038806313f42898042805f0474016802f125e0a4c018815c802704d4048803d0025017600b8023800200160028128801b0034011401d801a0212001c01d000501660a38002800b001400140578146000a028c1710005012e0408002808f0294001404580d6000a021c1370005010607e800280130024001403b80c2000a01cc07b000500de0d18002806b2ebc00140339752000a018c235000500be48b8002805b241c00140278986000a00ac1b7000500460a08002801b12c4001c003000d002e10e80008007002c001821d0002003400b8129004e00543f8800d0386004401380930a16000c2c085390061005615b8003001a005c10e8001001604a40138783038600b409c8861005e2434075847b002a030c07f8319066e0cd430e86cb06f2011c0ad80ae805f0adc00680030272218448680eb002a03fc18c861d00e900b6001800d0eaa024c2858581043a126426f80390c49009e049850b0006160402b8161018e1c4438e87170e3201a457d835b11e617bc36e86bb09660df41c7840f082229fc01780f3169a00ec09f85c08017000c006801702520874000802700161e3443488410ece070c049803300161fe4008c11f002204cc0ab809a804f003400b81290006087401388690f1a00b40b280ed10e500b63c68001001a03fc00b8129006e1fe40168021006a2f3c4ac81cf029a0252016c0c7000621043b385390126137c24c858d04fa01043918727005a18cc350838f0832137c46c86bf033601ca020c0030b1a2c544394037801a005c094800310821d9c0498033810e21ca016c0c70e561c8c32c889b0db6049c3cb4013802606941744019962a1fca006c00700060874000801900661604049800d0c4a1c6c48287170d4e1c7431885ef0e22143c22e802d013e01bc0338037035e1e0a01bc6af084e11740b388f30b02015c5c5875302ca03040388569081e116c07a8059169a2a8404b81e909d500ce00185810126189438c86bb0e2e1b7438888f30dc6143c29c849909be2c5c5d18a97008a2c4c04e8bd1096e098c10483cd0c1e294400340198032001a00fc08b10e50066001800d043a00042e788690f1a23fc439400d800e000c0068093043a0004287802d023a24bc00f8019013e02c4019886111d600840c4891b01a220aa019c581043a11540b087110e3a1c5c38d86af0d4e24143a9854715f22bdc01988f30cca160406e895f065e0a0c23c80648067000401081891236034440d401980061604049850f0a720064018c86106962c5200cc09309be000c2c0850f08aa0584416814f15ce010c41980190fe500b60018581012604a40cf8625162e1c7432c821d00020324451815f0042023c3f880c70ee9006600187190d761c5c36e871111e61b8c2c080930a1e14e424c84df13462a5c0e3855b0ab20554083400d800e0034001821d000204744978019004f000c10e85cf0001007e08d8aea803305e400f400d806204a40138003005a00340638093033e08740008019006500360638093033e000c28782b7127a003432786570caa0df445988f3137217b445386bb00822a3c25c80f3016a036c2b18100805b04a4016800b10d100b6001821d0252009c04984df033e0004063802d0067002c3c0800b00be1fe443982a7023e00443278737059900b60948027018e024c0cf893d0bce002c4394019812604a40cf80030a1e08bc29c84991202095420183ff0db2096c35786e311e616d4022809d02aa03c4016839d08f62c5400c8062805b1a2c34880bf0176162423f8a96804f04a4005878c803f2d9404682ae801f024404a4003817a00040c28003000e05a400780930a1e0984015801b8ae60092001c00102de000a00cc56502d5000e000800f000e024c00d800304c2143c015804d004a2a4c38e87170d021b741b38aef0632012c0288bc913dd000e00d8001001e0984049850f000e) (q (ReplayFast.packedGroup 2 0x16001802b0012144c54987170d4e001405b89e5081a016a002c003000200a400480050072011c02689b30eed002600b8005800a000600080038b9e001c00480030f1a21a4060845702ca007c05e40038006002422e800b00da03ec05e85810a720284289871111e62c5443080a90f09002e004800b017a) (ReplayFast.packedGroup 0 0x1c0018001000a0092000c16f0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462736 : (runProg 6 (evenMask 217) (s2462736,get4 s2462736 0) p2462736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u124 (R u100 (R u84 Z2693 84) 100) 124)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u124 (R u108 (R u100 Z2257 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2263 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2266 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2269 100) 108) 124)
  have good : Claims4 f s2462736 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1072 u69 69),(R u56 Z2027 56),Z3380⟩,⟨⟨(R u71 Z331 71),Z4157,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1245 57),Z2404,Z3619⟩,⟨(R Z623 u5 5),Z1534,(R u56 Z2755 56),Z3833⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1677 1) 37),(R u57 Z3106 57),(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4072 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1121,(R (R Z2141 u44 44) u58 58),Z3434⟩,⟨(R u1 Z389 1),Z1296,(R u57 Z2503 57),Z3703⟩,⟨Z680,Z1557,Z2788,Z3881⟩,⟨Z884,(R Z1817 u107 107),Z3155,Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4099,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),(R u101 Z2310 101),Z3505⟩,⟨Z453,(R (R Z1366 u28 28) u59 59),(R (R Z2589 u116 116) u122 122),Z3752⟩,⟨(R u7 Z720 7),Z1583,Z2845,Z3907⟩,⟨Z910,(R u101 Z1896 101),(R (R Z3233 u59 59) u64 64),(R Z4009 u107 107)⟩⟩,⟨⟨⟨Z287,(R (R Z4132 u106 106) u107 107),Z287,Z287⟩,(R u56 Z1197 56),Z2347,Z3578⟩,⟨Z503,Z1484,(R (R (R Z2671 u20 20) u36 36) u60 60),Z3783⟩,⟨Z768,Z1606,(R (R u56 Z2885 56) u64 64),Z3927⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R u101 Z1936 101),Z3325,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4057 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1077,(R (R Z2061 u112 112) u120 120),Z3386⟩,⟨(R u7 Z335 7),(R u57 Z1253 57),Z2437,Z3635⟩,⟨Z631,Z1538,Z2762,Z3854⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),(R u57 Z3116 57),(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1127,(R Z2192 u44 44),Z3445⟩,⟨(R u1 Z405 1),(R (R Z1313 u30 30) u58 58),(R u121 Z2525 121),Z3712⟩,⟨Z700,Z1562,Z2799,Z3885⟩,⟨(R u84 Z892 84),(R (R u100 Z1867 100) u116 116),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4114 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2330,Z3528⟩,⟨Z457,(R (R Z1390 u92 92) u123 123),Z2594,Z3757⟩,⟨Z728,Z1588,(R Z2857 u120 120),Z3912⟩,⟨(R Z940 u20 20),(R u101 (R Z1904 u69 69) 101),(R Z3263 u123 123),Z4017⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4138 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1209 84),Z2353,Z3593⟩,⟨Z547,Z1494,(R u37 Z2719 37),Z3789⟩,⟨Z774,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2926 57),Z3936⟩,⟨Z1027,(R u101 Z1941 101),Z3333,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1097 u30 30),(R u57 Z2074 57),Z3403⟩,⟨(R u7 Z341 7),(R u121 Z1270 121),(R (R Z2458 u44 44) u64 64),Z3651⟩,⟨(R Z651 u69 69),Z1544,(R u56 Z2767 56),Z3873⟩,⟨(R u65 Z856 65),Z1732,(R u121 Z3136 121),Z3961⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4086 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1135 7),Z2276,Z3458⟩,⟨(R u65 Z422 65),(R (R Z1338 u92 92) u122 122),Z2541,Z3718⟩,⟨Z704,Z1568,Z2806,Z3897⟩,⟨(R u84 Z902 84),(R u37 Z1880 37),(R u128 Z3186 128),Z4000⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4119 u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1174 71),Z2339,Z3564⟩,⟨Z472,Z1447,(R Z2616 u59 59),Z3761⟩,⟨(R u71 Z740 71),Z1592,(R u56 Z2869 56),Z3919⟩,⟨(R u84 Z948 84),(R u37 Z1909 37),(R u128 (R (R Z3314 u112 112) u120 120) 128),Z4021⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4142 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1220 84),(R (R Z2376 u106 106) u112 112),Z3610⟩,⟨(R (R Z570 u28 28) u44 44),Z1498,(R u101 Z2736 101),Z3803⟩,⟨Z778,(R u128 Z1636 128),(R u121 Z2939 121),(R Z3941 u76 76)⟩,⟨(R Z1044 u5 5),(R u37 (R u7 Z1973 7) 37),Z3341,(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1102 u30 30),Z2122,Z3427⟩,⟨(R u71 Z365 71),(R u121 Z1277 121),(R u57 Z2490 57),Z3666⟩,⟨(R Z675 u30 30),Z1553,Z2771,Z3877⟩,⟨Z871,Z1757,(R u121 Z3143 121),Z3965⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4090 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1145 7),(R u37 Z2291 37),Z3491⟩,⟨Z443,Z1358,(R Z2563 u58 58),Z3724⟩,⟨(R u7 Z713 7),Z1579,(R u56 Z2811 56),Z3903⟩,⟨(R u84 Z906 84),(R u101 Z1890 101),(R Z3209 u122 122),Z4004⟩⟩,⟨⟨⟨Z264,Z4128,Z264,Z264⟩,Z1184,Z2343,Z3570⟩,⟨Z493,(R Z1471 u30 30),(R (R Z2644 u116 116) u123 123),Z3775⟩,⟨(R u71 Z749 71),Z1598,(R (R u56 Z2880 56) u64 64),(R Z3923 u107 107)⟩,⟨(R u84 Z999 84),(R u37 Z1913 37),Z3321,(R Z4026 u107 107)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4148 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1235,Z2385,Z3615⟩,⟨Z602,Z1529,(R u101 Z2745 101),Z3826⟩,⟨(R (R Z809 u76 76) u112 112),(R Z1653 u92 92),(R u121 Z2943 121),(R Z3945 u76 76)⟩,⟨Z1054,(R u101 (R u71 Z1999 71) 101),Z3359,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4054,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1073 u69 69),(R u56 Z2031 56),Z3382⟩,⟨⟨(R u71 Z332 71),Z4160,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1248 57),Z2406,Z3620⟩,⟨(R Z625 u5 5),Z1535,(R u56 Z2757 56),Z3835⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1678 1) 37),(R u57 Z3110 57),(R (R Z3951 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4073,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1123,(R Z2142 u58 58),Z3437⟩,⟨(R u1 Z392 1),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2516 121),Z3707⟩,⟨Z685,Z1558,Z2796,Z3882⟩,⟨(R Z885 u20 20),(R u108 (R u100 Z1846 100) 108),Z3158,(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4100,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),(R u101 Z2311 101),Z3519⟩,⟨Z454,(R Z1367 u59 59),(R (R Z2591 u116 116) u122 122),Z3754⟩,⟨(R u7 Z722 7),Z1584,Z2850,Z3908⟩,⟨Z915,(R u101 Z1898 101),(R (R Z3234 u59 59) u64 64),(R Z4010 u112 112)⟩⟩,⟨⟨⟨Z288,(R (R Z4133 u106 106) u112 112),Z288,Z288⟩,(R u56 Z1198 56),Z2348,Z3579⟩,⟨Z519,Z1487,Z2700,Z3784⟩,⟨Z770,Z1614,(R u57 Z2923 57),Z3928⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R u101 Z1937 101),Z3327,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4058 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1080,Z2064,Z3388⟩,⟨(R u7 Z338 7),(R u57 Z1254 57),Z2439,Z3644⟩,⟨Z635,Z1539,(R u56 Z2764 56),Z3861⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1704 65) 101),(R u57 Z3117 57),(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R (R Z2193 u44 44) u59 59),Z3446⟩,⟨Z410,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2529 121),Z3713⟩,⟨Z701,Z1563,(R Z2800 u120 120),Z3886⟩,⟨(R u84 Z894 84),(R u37 Z1873 37),(R (R Z3182 u30 30) u64 64),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4115 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),Z2332,Z3534⟩,⟨Z459,(R (R Z1391 u92 92) u123 123),Z2597,Z3758⟩,⟨(R u71 Z733 71),Z1589,(R u56 Z2862 56),Z3913⟩,⟨(R u84 Z944 84),Z1905,(R u128 (R u124 Z3291 124) 128),Z4018⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4139 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1210,Z2354,Z3595⟩,⟨Z548,Z1495,Z2722,Z3791⟩,⟨Z775,(R (R Z1630 u30 30) u64 64),(R u57 Z2927 57),Z3937⟩,⟨Z1028,Z1958,Z3335,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1098 u30 30),(R u57 Z2076 57),Z3415⟩,⟨(R u7 Z343 7),(R u121 Z1271 121),(R (R Z2460 u44 44) u64 64),Z3661⟩,⟨Z652,Z1545,(R u56 Z2768 56),Z3874⟩,⟨Z859,(R Z1735 u36 36),(R u121 Z3137 121),Z3962⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4087 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1137 7),(R u37 Z2278 37),Z3467⟩,⟨(R u65 Z424 65),(R Z1339 u122 122),Z2557,Z3719⟩,⟨Z705,Z1569,(R u56 Z2807 56),Z3898⟩,⟨(R u84 Z903 84),(R u37 Z1885 37),(R u128 Z3187 128),Z4001⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4120,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u71 Z1175 71),Z2340,Z3566⟩,⟨Z483,Z1461,(R Z2618 u59 59),Z3762⟩,⟨(R u71 Z742 71),Z1594,(R u56 Z2871 56),Z3920⟩,⟨(R u84 Z950 84),(R u37 Z1910 37),Z3317,Z4023⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4145 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1222,(R (R Z2377 u106 106) u112 112),Z3612⟩,⟨(R (R Z571 u28 28) u44 44),Z1499,(R u101 Z2738 101),Z3806⟩,⟨Z787,(R u128 Z1641 128),(R u121 Z2940 121),(R Z3942 u76 76)⟩,⟨(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),Z3351,(R Z4042 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1106,Z2124,Z3430⟩,⟨(R u71 Z366 71),(R u121 Z1279 121),(R u57 Z2493 57),Z3670⟩,⟨(R Z676 u30 30),Z1554,Z2773,Z3878⟩,⟨Z873,Z1765,(R u121 Z3144 121),Z3966⟩⟩,⟨⟨⟨Z87,Z4091,Z87,Z87⟩,(R u7 Z1146 7),(R u37 Z2294 37),Z3495⟩,⟨Z444,(R (R Z1363 u28 28) u59 59),(R Z2566 u58 58),Z3741⟩,⟨(R u7 Z714 7),Z1580,(R u56 Z2813 56),Z3904⟩,⟨Z907,(R u101 Z1891 101),Z3211,Z4006⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4129,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u56 Z1186 56),Z2344,Z3572⟩,⟨Z496,(R Z1472 u30 30),(R (R Z2645 u116 116) u123 123),Z3776⟩,⟨Z758,Z1600,(R (R u56 Z2881 56) u64 64),(R Z3924 u107 107)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 Z1915 37),Z3322,(R Z4027 u112 112)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4151 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1239 57),Z2388,Z3616⟩,⟨Z605,Z1531,Z2748,Z3827⟩,⟨(R u1 Z814 1),Z1659,(R u121 Z2944 121),(R Z3946 u76 76)⟩,⟨Z1058,(R u101 (R u71 Z2000 71) 101),Z3372,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4055,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1075 u69 69),(R Z2033 u36 36),Z3384⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4161,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1250 57),Z2424,Z3632⟩,⟨Z628,Z1536,Z2758,Z3837⟩,⟨(R u1 Z830 1),(R u101 (R u65 Z1692 65) 101),(R u57 Z3111 57),(R (R Z3952 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1124,(R (R Z2143 u44 44) u58 58),Z3439⟩,⟨(R u1 Z396 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2519 121),Z3708⟩,⟨Z689,Z1559,Z2797,Z3883⟩,⟨(R Z887 u20 20),(R u108 (R u100 Z1853 100) 108),(R (R Z3179 u58 58) u64 64),(R Z3972 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4101,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),Z2325,Z3521⟩,⟨Z455,(R Z1388 u92 92),(R Z2592 u122 122),Z3755⟩,⟨(R u7 Z723 7),Z1585,(R Z2853 u120 120),Z3909⟩,⟨Z917,(R u101 Z1899 101),(R (R Z3236 u59 59) u64 64),Z4015⟩⟩,⟨⟨⟨Z290,(R Z4134 u106 106),Z290,Z290⟩,(R u56 Z1202 56),Z2349,Z3589⟩,⟨Z531,Z1488,(R u37 Z2710 37),Z3786⟩,⟨Z771,(R (R Z1627 u28 28) u30 30),(R u57 Z2924 57),Z3930⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R u101 Z1939 101),Z3328,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1082,(R u57 Z2067 57),Z3390⟩,⟨(R u7 Z339 7),(R u121 Z1265 121),Z2444,Z3645⟩,⟨Z644,Z1540,(R u56 Z2765 56),Z3866⟩,⟨(R u65 Z849 65),Z1712,(R u57 Z3118 57),(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R (R Z2194 u44 44) u59 59),Z3449⟩,⟨(R u65 Z415 65),(R (R Z1336 u92 92) u122 122),(R u121 Z2532 121),Z3715⟩,⟨Z702,Z1565,(R Z2802 u120 120),(R Z3895 u76 76)⟩,⟨Z895,(R u37 Z1875 37),(R (R Z3183 u30 30) u58 58),Z3979⟩⟩,⟨⟨⟨Z141,(R Z4117 u107 107),Z141,Z141⟩,(R u71 Z1171 71),Z2335,Z3545⟩,⟨Z460,(R (R Z1392 u92 92) u123 123),Z2606,Z3759⟩,⟨(R u71 Z736 71),Z1590,(R u56 Z2863 56),Z3914⟩,⟨(R u84 Z945 84),(R u37 Z1906 37),(R u128 (R u124 Z3297 124) 128),Z4019⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4140 u107 107) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1213 84),Z2365,Z3596⟩,⟨(R Z568 u44 44),Z1496,(R u101 Z2729 101),Z3795⟩,⟨Z776,(R (R Z1631 u28 28) u64 64),(R u57 Z2928 57),Z3938⟩,⟨Z1032,(R u37 (R u7 Z1962 7) 37),Z3337,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1099,Z2086,Z3424⟩,⟨(R u7 Z344 7),(R u121 Z1274 121),(R (R Z2461 u44 44) u64 64),Z3663⟩,⟨Z659,Z1546,(R u56 Z2769 56),Z3875⟩,⟨Z864,(R u100 Z1750 100),(R u121 Z3138 121),Z3963⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4088 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1139 7),(R u37 Z2285 37),Z3488⟩,⟨(R u65 Z428 65),(R (R Z1340 u92 92) u122 122),Z2560,Z3721⟩,⟨(R u7 Z707 7),Z1571,(R u56 Z2808 56),Z3901⟩,⟨(R u84 Z904 84),(R u37 (R Z1888 u5 5) 37),(R u128 Z3188 128),Z4002⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4121,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,Z1177,Z2341,Z3568⟩,⟨(R (R Z488 u76 76) u106 106),(R Z1469 u30 30),(R (R Z2641 u116 116) u123 123),Z3763⟩,⟨(R u71 Z745 71),Z1595,(R u56 Z2875 56),(R Z3921 u106 106)⟩,⟨(R u84 Z952 84),(R u37 Z1911 37),Z3318,Z4024⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4146 u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1225 84),Z2382,Z3613⟩,⟨(R (R Z572 u28 28) u44 44),Z1527,(R u101 Z2740 101),Z3809⟩,⟨Z798,(R u128 Z1642 128),(R u121 Z2941 121),(R Z3943 u76 76)⟩,⟨(R Z1049 u5 5),(R u101 (R u71 Z1988 71) 101),Z3352,(R Z4043 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4070 u106 106),Z35,Z35⟩,Z1112,(R (R Z2138 u44 44) u58 58),Z3432⟩,⟨(R u71 Z368 71),(R u121 Z1280 121),(R u57 Z2497 57),Z3677⟩,⟨(R Z678 u30 30),Z1555,Z2784,Z3879⟩,⟨Z881,(R Z1787 u36 36),(R u121 Z3149 121),Z3967⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,(R u7 Z1148 7),Z2299,Z3498⟩,⟨Z450,(R (R Z1364 u28 28) u59 59),(R Z2567 u58 58),Z3745⟩,⟨(R u7 Z716 7),Z1581,(R u56 Z2815 56),Z3905⟩,⟨Z908,(R u101 Z1892 101),Z3231,Z4007⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4130,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u56 Z1191 56),Z2345,Z3574⟩,⟨Z499,Z1473,(R Z2646 u123 123),Z3778⟩,⟨Z764,Z1603,(R (R u56 Z2883 56) u64 64),(R Z3925 u112 112)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z1931,Z3323,Z4028⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4152 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1242 57),Z2389,Z3617⟩,⟨Z609,Z1532,Z2753,Z3829⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1666 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3947 u76 76)⟩,⟨Z1060,Z2011,Z3373,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4056 u106 106),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,(R u100 Z2050 100),Z3385⟩,⟨⟨Z334,Z4167,Z334,Z334⟩,(R u57 Z1251 57),(R (R Z2430 u107 107) u112 112),Z3633⟩,⟨Z629,Z1537,Z2760,Z3841⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),(R u57 Z3112 57),(R (R Z3953 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4077,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1126,(R (R Z2191 u44 44) u59 59),Z3443⟩,⟨(R u1 Z398 1),(R (R Z1312 u28 28) u58 58),(R u121 Z2523 121),Z3710⟩,⟨Z699,Z1560,Z2798,Z3884⟩,⟨(R u84 Z891 84),(R u108 (R u100 Z1859 100) 108),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3973 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),Z2329,Z3524⟩,⟨Z456,(R (R Z1389 u92 92) u123 123),(R (R Z2593 u116 116) u122 122),Z3756⟩,⟨(R u7 Z725 7),Z1586,(R Z2856 u120 120),Z3910⟩,⟨Z935,(R u101 Z1901 101),(R u128 Z3246 128),Z4016⟩⟩,⟨⟨⟨Z293,(R Z4135 u106 106),Z293,Z293⟩,(R Z1203 u20 20),Z2351,Z3591⟩,⟨(R (R Z541 u76 76) u107 107),Z1489,(R u37 Z2716 37),Z3787⟩,⟨Z773,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2925 57),Z3935⟩,⟨Z1023,(R u101 Z1940 101),Z3331,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1088,(R u57 Z2070 57),Z3401⟩,⟨(R u7 Z340 7),(R u121 Z1268 121),(R (R Z2456 u44 44) u64 64),Z3649⟩,⟨(R Z647 u69 69),Z1543,(R u56 Z2766 56),Z3868⟩,⟨(R u65 Z853 65),Z1729,(R u121 Z3132 121),(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4085 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1132 7),(R (R Z2195 u44 44) u59 59),Z3452⟩,⟨(R u65 Z418 65),(R (R Z1337 u92 92) u122 122),Z2537,Z3716⟩,⟨Z703,Z1566,(R Z2803 u120 120),(R Z3896 u76 76)⟩,⟨(R u84 Z901 84),(R u37 Z1879 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3999⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4118 u112 112),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u71 Z1172 71),Z2336,Z3563⟩,⟨Z462,(R Z1393 u123 123),(R Z2615 u59 59),Z3760⟩,⟨(R u71 Z739 71),Z1591,(R u56 Z2866 56),Z3918⟩,⟨(R u84 Z947 84),(R u37 Z1907 37),(R u128 (R u124 Z3303 124) 128),Z4020⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4141 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1219 84),Z2375,Z3609⟩,⟨(R (R Z569 u28 28) u44 44),Z1497,(R u101 Z2732 101),Z3801⟩,⟨Z777,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3939 u76 76)⟩,⟨Z1041,(R u37 (R u7 Z1971 7) 37),Z3339,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1100 u30 30),(R (R Z2112 u106 106) u107 107),Z3425⟩,⟨(R u71 Z362 71),(R u121 Z1276 121),Z2488,Z3665⟩,⟨(R Z673 u30 30),Z1550,Z2770,Z3876⟩,⟨Z869,(R u100 Z1754 100),(R u121 Z3142 121),Z3964⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4089 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1143 7),(R u37 Z2287 37),Z3489⟩,⟨Z440,Z1341,(R Z2562 u58 58),Z3722⟩,⟨(R u7 Z710 7),Z1572,(R u56 Z2810 56),Z3902⟩,⟨(R u84 Z905 84),(R u101 Z1889 101),(R u128 Z3199 128),Z4003⟩⟩,⟨⟨⟨Z261,Z4123,Z261,Z261⟩,Z1182,Z2342,Z3569⟩,⟨(R (R Z490 u76 76) u106 106),(R Z1470 u30 30),(R (R Z2642 u116 116) u123 123),Z3764⟩,⟨(R u71 Z748 71),Z1597,(R u56 Z2878 56),(R Z3922 u106 106)⟩,⟨Z969,(R u37 Z1912 37),Z3319,(R Z4025 u106 106)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4147 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1232 u120 120),Z2383,Z3614⟩,⟨Z599,Z1528,(R u101 Z2742 101),Z3823⟩,⟨(R (R Z806 u76 76) u112 112),(R u128 Z1647 128),(R u121 Z2942 121),(R Z3944 u76 76)⟩,⟨Z1051,(R u101 (R u71 Z1997 71) 101),Z3353,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4071 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1117,(R (R Z2140 u44 44) u58 58),Z3433⟩,⟨Z387,Z1288,(R u57 Z2499 57),Z3690⟩,⟨Z679,Z1556,Z2786,Z3880⟩,⟨Z882,(R Z1788 u36 36),(R u121 Z3150 121),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4094,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R u101 Z2307 101),Z3503⟩,⟨Z452,(R (R Z1365 u28 28) u59 59),(R (R Z2588 u116 116) u122 122),Z3746⟩,⟨(R u7 Z719 7),Z1582,Z2821,Z3906⟩,⟨Z909,(R u101 Z1895 101),(R (R Z3232 u59 59) u64 64),(R Z4008 u106 106)⟩⟩,⟨⟨⟨Z284,Z4131,Z284,Z284⟩,Z1196,Z2346,Z3575⟩,⟨Z500,Z1475,(R u56 Z2648 56),Z3780⟩,⟨Z765,Z1604,(R (R u56 Z2884 56) u64 64),(R Z3926 u112 112)⟩,⟨(R (R u84 Z1019 84) u116 116),(R u101 Z1934 101),Z3324,Z4029⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4156,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1244 57),Z2392,Z3618⟩,⟨(R Z621 u5 5),Z1533,(R u56 Z2754 56),Z3830⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1672 1) 37),Z3105,(R Z3949 u76 76)⟩,⟨Z1067,(R u56 Z2025 56),Z3375,Z4051⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462736 ok2462736)
