import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1647620 : Store4 := (node (node (node (node (node (lf 155653) (lf 1053937981860438178) (lf 9076798002144061571222) (lf 3440961)) (node (lf 14161207443) (lf 169328347856932) (lf 140202833862871) (lf 3416479)) (node (lf 1261025489527668744) (lf 69823350956091) (lf 2023603) (lf 1753174)) (node (lf 87046201075363972919820304) (lf 180325276237892) (lf 3350935) (lf 87046201075363972919820304))) (node (node (lf 11074117765) (lf 8707709974640019669132) (lf 104576584825608357357961242) (lf 3473749)) (node (lf 46732801122309) (lf 1396146124410372118) (lf 1013431976446263456) (lf 117657945423896)) (node (lf 10404369013426501148690) (lf 106115691405471) (lf 8389615723) (lf 10404369013426501148690)) (node (lf 1335331) (lf 14832771277) (lf 3358995) (lf 1335331))) (node (node (lf 9887797121270329483268) (lf 8781505959783715651750) (lf 68725987057741) (lf 3375457)) (node (lf 117108525670533) (lf 9224227824150620029082) (lf 16040960235) (lf 116559775957036)) (node (lf 2214846487) (lf 9371810785588751548574) (lf 16846119099) (lf 2214846487)) (node (lf 3557138469) (lf 5704933395) (lf 3277083) (lf 3557138469))) (node (node (lf 2214731785) (lf 3557187603) (lf 139103053652125) (lf 3539303)) (node (lf 100615582834835) (lf 139101174472885) (lf 139104127639725) (lf 117659958689846)) (node (lf 14966579351) (lf 106115489988768) (lf 1720444884831944766) (lf 14966579351)) (node (lf 11208532105) (lf 1531274456545656852) (lf 3506485) (lf 11208532105)))) (node (node (node (lf 1335443) (lf 59926672416781) (lf 14564384981) (lf 3375433)) (node (lf 15944596496403) (lf 169328347742228) (lf 1008928926708973726) (lf 3539325)) (node (lf 119307817394327) (lf 69823350956079) (lf 1728691) (lf 138553498501216)) (node (lf 123708011454623) (lf 1794253) (lf 3514795) (lf 123708011454623))) (node (node (lf 13221798021) (lf 3288719399) (lf 14967070931) (lf 3408215)) (node (lf 99516071190675) (lf 855784546461073558) (lf 23891640388) (lf 98966515908636)) (node (lf 981886983952621714) (lf 140200686117047) (lf 8523833435) (lf 981886983952621714)) (node (lf 10699336765825203077155) (lf 13758931085) (lf 3211543) (lf 10699336765825203077155))) (node (node (lf 112711552966797) (lf 1369121227842879504) (lf 68725718556701) (lf 3514795)) (node (lf 7822230220957683957892) (lf 106115557187765) (lf 16846282987) (lf 138550008840236)) (node (lf 4228112407) (lf 35738356162593) (lf 208915598884956) (lf 4228112407)) (node (lf 12148056227) (lf 14698586323) (lf 3522845) (lf 12148056227))) (node (node (lf 5436219409) (lf 3959840803) (lf 1826911) (lf 3482023)) (node (lf 118209782161559) (lf 103915996946589) (lf 8523735147) (lf 139650191573046)) (node (lf 53328528793629) (lf 696389) (lf 1148555360443678910) (lf 53328528793629)) (node (lf 1368201) (lf 990909030104334484) (lf 3424567) (lf 1368201)))) (node (node (node (lf 2483101701) (lf 11068532857727317475340) (lf 14564368537) (lf 3195211)) (node (lf 15944596496389) (lf 846776247694688404) (lf 53332690051105) (lf 3441023)) (node (lf 972861642219094152) (lf 69823216705591) (lf 2023607) (lf 972861642219094152)) (node (lf 123708011454621) (lf 1679437) (lf 3178765) (lf 123708011454621))) (node (node (lf 1677860873) (lf 12819243183) (lf 1810525) (lf 3539287)) (node (lf 117110136283283) (lf 1107989974220062870) (lf 24025874502) (lf 116558702215196)) (node (lf 10478164982626875768844) (lf 105015911309471) (lf 17114833147) (lf 10478164982626875768844)) (node (lf 11476983971) (lf 6510223437) (lf 3375385) (lf 11476983971))) (node (node (lf 148437157003280) (lf 12953460909) (lf 121510733455517) (lf 3457381)) (node (lf 30238650343447) (lf 103916399665325) (lf 1941613) (lf 105565196386356)) (node (lf 10805829787) (lf 1441187619047604256) (lf 139105000063164) (lf 10805829787)) (node (lf 1368103) (lf 14698569875) (lf 3391789) (lf 1368103))) (node (node (lf 1543675923) (lf 12148170915) (lf 69825498701911) (lf 3506547)) (node (lf 819742003801809042) (lf 7084401006900703232156) (lf 16040935598) (lf 116561118134336)) (node (lf 53328528777241) (lf 117111747289221) (lf 9408965512754617893054) (lf 53328528777241)) (node (lf 1400875) (lf 1540282755446358086) (lf 3359035) (lf 1400875)))) (node (node (node (lf 4630683653) (lf 130303739076749) (lf 6241869907) (lf 3178833)) (node (lf 46730922074117) (lf 30239992635415) (lf 1585320401457250336) (lf 85772107743256)) (node (lf 32437673631771) (lf 69823216672799) (lf 2023641) (lf 32437673631771)) (node (lf 8265006124671624773784) (lf 5167947789) (lf 3244303) (lf 8265006124671624773784))) (node (node (lf 1155085) (lf 16040452267) (lf 68725718605909) (lf 3211615)) (node (lf 99516071190661) (lf 11585104751532957843482) (lf 1925227) (lf 138548935098396)) (node (lf 8117414157133615939724) (lf 140200551833775) (lf 17114816747) (lf 8117414157133615939724)) (node (lf 29140078338083) (lf 14027423888) (lf 3490073) (lf 29140078338083))) (node (node (lf 11678236816) (lf 1466419) (lf 139103322218653) (lf 3408231)) (node (lf 47832447049751) (lf 139100906021037) (lf 8389501005) (lf 1474612)) (node (lf 10671579287) (lf 869299194305052832) (lf 69827243663455) (lf 10671579287)) (node (lf 11745419427) (lf 1531274456545771588) (lf 3375413) (lf 11745419427))) (node (node (lf 10134659219) (lf 12282388627) (lf 12913288357932669026334) (lf 3187075)) (node (lf 18143619768329) (lf 1564735) (lf 203417839091762) (lf 117661971955796)) (node (lf 35736342700049) (lf 5436399685) (lf 3252619) (lf 35736342700049)) (node (lf 102816082665643) (lf 122610110882003) (lf 3277119) (lf 102816082665643))))) (node (node (node (node (lf 141839281831940) (lf 1053944579064422562) (lf 1108004270019068054) (lf 3506497)) (node (lf 14161240211) (lf 169328347856916) (lf 140202833862815) (lf 3441021)) (node (lf 88520954929301) (lf 35738356211759) (lf 2056403) (lf 138552827412566)) (node (lf 88521357631641) (lf 180324605132808) (lf 3416479) (lf 88521357631641))) (node (node (lf 13221601413) (lf 8707709976289488437388) (lf 14967087323) (lf 3490133)) (node (lf 83417800140907063963435012) (lf 105015642841255) (lf 1013430876934635680) (lf 1245208)) (node (lf 102815008792731) (lf 140200686117051) (lf 8389615707) (lf 102815008792731)) (node (lf 2617548835) (lf 15906513101) (lf 3522835) (lf 2617548835))) (node (node (lf 95117487743109) (lf 1450033) (lf 53332555702301) (lf 3408225)) (node (lf 117110136348821) (lf 9224227824150619963546) (lf 15906726115) (lf 117659287601196)) (node (lf 4228128799) (lf 9371810785588751483038) (lf 2072701) (lf 4228128799)) (node (lf 3020201989) (lf 6107619411) (lf 3326235) (lf 3020201989))) (node (node (lf 3288473609) (lf 3959873587) (lf 9298167940976811344076) (lf 3211631)) (node (lf 118207768879251) (lf 106115557073053) (lf 139104127393965) (lf 123157516910646)) (node (lf 14966841503) (lf 1613893) (lf 1720444884026638398) (lf 14966841503)) (node (lf 1368229) (lf 990910679573217476) (lf 3522869) (lf 1368229)))) (node (node (node (lf 10872832132) (lf 11068262641749675245580) (lf 15101272279) (lf 3408201)) (node (lf 29138736029715) (lf 103366241173668) (lf 1144037465621479582) (lf 3359103)) (node (lf 119307280507017) (lf 69823350956063) (lf 1126035161941164210) (lf 139653010145376)) (node (lf 88521223381137) (lf 1925325) (lf 3522821) (lf 88521223381137))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 14967070875) (lf 3424599)) (node (lf 117108257235091) (lf 1107989974220161190) (lf 23891640356) (lf 100066027552796)) (node (lf 1286173) (lf 140200686117039) (lf 8523833403) (lf 1286173)) (node (lf 11208532131) (lf 15906611405) (lf 3227927) (lf 11208532131))) (node (node (lf 918828891648401540) (lf 11879702701) (lf 105180088500219139439820828) (lf 3375461)) (node (lf 1237015) (lf 106115557187757) (lf 16040943787) (lf 139649520484396)) (node (lf 6375596055) (lf 1441187619047604256) (lf 1711436586065690716) (lf 6375596055)) (node (lf 12148121765) (lf 14295916691) (lf 3440927) (lf 12148121765))) (node (node (lf 10805715085) (lf 3959840787) (lf 53332690034775) (lf 3359091)) (node (lf 100615985488019) (lf 139100905971885) (lf 8523735087) (lf 117660227125306)) (node (lf 35736342749209) (lf 565253) (lf 1148555360443547838) (lf 35736342749209)) (node (lf 1450149) (lf 990910679573102740) (lf 3473719) (lf 1450149)))) (node (node (node (lf 4630585349) (lf 11068532859376786243596) (lf 15101272217) (lf 3244363)) (node (lf 29139004497941) (lf 103366241058964) (lf 1585320401457348688) (lf 3473791)) (node (lf 972865490711134344) (lf 69823216705583) (lf 17114783959) (lf 972865490711134344)) (node (lf 106113677861009) (lf 6241787981) (lf 3195149) (lf 106113677861009))) (node (node (lf 9731907717) (lf 16040468655) (lf 53332555817045) (lf 3391835)) (node (lf 86321931657349) (lf 1531963) (lf 24025874470) (lf 117658213859356)) (node (lf 6936696433977169445004) (lf 140200551866551) (lf 16980599019) (lf 6936696433977169445004)) (node (lf 15235113123) (lf 6510223377) (lf 3408153) (lf 15235113123))) (node (node (lf 1302673) (lf 11879686289) (lf 139103053766813) (lf 3506533)) (node (lf 47830836387863) (lf 103916399665309) (lf 8389501035) (lf 116560312827956)) (node (lf 10805829783) (lf 1441187619047604256) (lf 139104999932092) (lf 10805829783)) (node (lf 30239724199971) (lf 981902380739747986) (lf 3457325) (lf 30239724199971))) (node (node (lf 1812111379) (lf 12148170899) (lf 53332690001951) (lf 3539315)) (node (lf 963857191877664914) (lf 9298023808194401697964) (lf 1007699) (lf 117660629778496)) (node (lf 35736342732817) (lf 14228750533) (lf 3162371) (lf 35736342732817)) (node (lf 32438613270563) (lf 1540282755446358038) (lf 3391803) (lf 32438613270563)))) (node (node (node (lf 4630814725) (lf 6936768500368374268044) (lf 6241869851) (lf 3375445)) (node (lf 46732801155093) (lf 34638307581975) (lf 1585320401323032608) (lf 94568200896536)) (node (lf 32437539397651) (lf 96114251522628260181950494) (lf 2015448) (lf 32437539397651)) (node (lf 8265006124671624773776) (lf 7315628109) (lf 3260687) (lf 8265006124671624773776))) (node (node (lf 24740152582149) (lf 12819226791) (lf 53332555767885) (lf 3277151)) (node (lf 117108257235077) (lf 11585104749883086422042) (lf 7449976939) (lf 139648446742556)) (node (lf 8117414155484147122316) (lf 140200551833759) (lf 17114816731) (lf 8117414155484147122316)) (node (lf 3020202019) (lf 1728595) (lf 3522841) (lf 3020202019))) (node (node (lf 1187857) (lf 3691421747) (lf 139103053717709) (lf 3424615)) (node (lf 10256632915856673923090) (lf 139100906021021) (lf 8389500973) (lf 138550545711156)) (node (lf 12819095707) (lf 106115624304816) (lf 69826438225983) (lf 12819095707)) (node (lf 12282290339) (lf 1531274456545771540) (lf 3391797) (lf 12282290339))) (node (node (lf 10403094675) (lf 12550824099) (lf 12913288357932668993566) (lf 3219847)) (node (lf 1261025489527685140) (lf 35738356244535) (lf 2056439) (lf 1736788)) (node (lf 53328528744465) (lf 4765294601) (lf 3260675) (lf 53328528744465)) (node (lf 102815948431523) (lf 122610110881943) (lf 3350935) (lf 102815948431523))))) (node (node (node (node (lf 1204357) (lf 1417261) (lf 1108007568621101206) (lf 3522881)) (node (lf 7748434236364146507923) (lf 1387137825643986964) (lf 140202699612375) (lf 3473789)) (node (lf 119307280507029) (lf 35738356211743) (lf 2056371) (lf 139652339056726)) (node (lf 106113677910173) (lf 180325276237832) (lf 3449251) (lf 106113677910173))) (node (node (lf 11074183301) (lf 1433647) (lf 16846135515) (lf 3539285)) (node (lf 83418980732527781374738436) (lf 105015642742935) (lf 15772442787) (lf 138548666662936)) (node (lf 102814874558611) (lf 106115691372719) (lf 8389615675) (lf 102814874558611)) (node (lf 2885984291) (lf 14832738501) (lf 3178773) (lf 2885984291))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 68725987057693) (lf 3440993)) (node (lf 117110136283269) (lf 9224218816401005428890) (lf 15906726059) (lf 123156845821996)) (node (lf 2080595991) (lf 9371810785588483047582) (lf 1711436586065690716) (lf 2080595991)) (node (lf 3557072901) (lf 5839151123) (lf 3391773) (lf 3557072901))) (node (node (lf 5435957257) (lf 3691405347) (lf 8265136760400524181660) (lf 3285391)) (node (lf 100615985504407) (lf 139101174472877) (lf 130307833036972) (lf 1490998)) (node (lf 1318945) (lf 5704884293) (lf 14093884496544365527102) (lf 1318945)) (node (lf 11879637129) (lf 990910679573217428) (lf 3359031) (lf 11879637129)))) (node (node (node (lf 1089541) (lf 11068532859376786292772) (lf 14564384921) (lf 3457353)) (node (lf 46730922074131) (lf 103366241173652) (lf 1144036915530088606) (lf 3383707)) (node (lf 720660063086346376) (lf 34638576148527) (lf 2089207) (lf 2064508)) (node (lf 106113677893785) (lf 1925339) (lf 3547567) (lf 106113677893785))) (node (node (lf 1122313) (lf 7449485359) (lf 14698569883) (lf 3473751)) (node (lf 99516339626131) (lf 1107989974220161174) (lf 23891312676) (lf 102265050841116)) (node (lf 51129505521685) (lf 140200686117023) (lf 8255266875) (lf 51129505521685)) (node (lf 11476967587) (lf 14832738445) (lf 3277079) (lf 11476967587))) (node (node (lf 253969) (lf 106114751783085) (lf 105181121531399715726917660) (lf 3391845)) (node (lf 30238247673875) (lf 106115557187741) (lf 15772442795) (lf 100067638165556)) (node (lf 6375858207) (lf 175926223028272) (lf 208915598770268) (lf 6375858207)) (node (lf 11611185285) (lf 14698602707) (lf 3178785) (lf 11611185285))) (node (node (lf 11879587985) (lf 12282405043) (lf 69825498701915) (lf 3391859)) (node (lf 118209782145171) (lf 139100905971869) (lf 1648386740300103726) (lf 1523770)) (node (lf 53330676293663) (lf 46734412128261) (lf 1148555359906676926) (lf 53330676293663)) (node (lf 1351817) (lf 1761367) (lf 3506487) (lf 1351817)))) (node (node (node (lf 2483134469) (lf 103915728511147) (lf 1008925627905638552) (lf 3260747)) (node (lf 46731190542357) (lf 1499191) (lf 12986944728738600452128) (lf 3506559)) (node (lf 972865490711117960) (lf 69823216705567) (lf 17114783927) (lf 972865490711117960)) (node (lf 123708011454617) (lf 6241755205) (lf 3162383) (lf 123708011454617))) (node (node (lf 10268778629) (lf 11745452199) (lf 68725987057755) (lf 3490139)) (node (lf 99516339658901) (lf 11585104751532957909034) (lf 24025546790) (lf 123155772080156)) (node (lf 8117288054694580748428) (lf 140200551866543) (lf 16980599003) (lf 8117288054694580748428)) (node (lf 8338730055520019054755) (lf 1513262256791060496) (lf 3424537) (lf 8338730055520019054755))) (node (node (lf 1433745) (lf 106114751766673) (lf 139103322218709) (lf 3539301)) (node (lf 47832447000599) (lf 139100906021045) (lf 7315742765) (lf 117659824472116)) (node (lf 12819112095) (lf 175926222913568) (lf 139104060407996) (lf 12819112095)) (node (lf 3691307043) (lf 1744981) (lf 3522861) (lf 3691307043))) (node (node (lf 1812127763) (lf 12550856883) (lf 69825498701855) (lf 3252619)) (node (lf 963870386419851410) (lf 9298023808194401632412) (lf 1007667) (lf 1572928)) (node (lf 53328528777233) (lf 13691822212) (lf 3195139) (lf 53328528777233)) (node (lf 58826892337187) (lf 1540278906820018198) (lf 3440955) (lf 58826892337187)))) (node (node (node (lf 78582687194285503361908741) (lf 8707709976289488486564) (lf 6376087579) (lf 3391829)) (node (lf 29139004465157) (lf 1396149973036711974) (lf 1013431976714764448) (lf 98966247473176)) (node (lf 50031738724379) (lf 106115691405495) (lf 2056315) (lf 50031738724379)) (node (lf 8265006124671624741008) (lf 7315496973) (lf 3293455) (lf 8265006124671624741008))) (node (node (lf 24740957888517) (lf 16040452263) (lf 68725987057749) (lf 3318163)) (node (lf 117110136316053) (lf 7010609527555859234970) (lf 7315742763) (lf 98967589650476)) (node (lf 8117414157133615890572) (lf 7084410014100092207262) (lf 17114816699) (lf 8117414157133615890572)) (node (lf 3557072931) (lf 5839167571) (lf 3195163) (lf 3557072931))) (node (node (lf 1140957193) (lf 3959857203) (lf 121510330736797) (lf 3457383)) (node (lf 10256777031044749778962) (lf 106115557138605) (lf 7315497005) (lf 102266795671606)) (node (lf 14966579355) (lf 106115624304800) (lf 1720444884832075870) (lf 14966579355)) (node (lf 12282355879) (lf 1531270608053633044) (lf 3424565) (lf 12282355879))) (node (node (lf 14161191059) (lf 12550824083) (lf 12913288357382577635358) (lf 3375485)) (node (lf 1261021641035644936) (lf 35738356244527) (lf 2023651) (lf 138552693194836)) (node (lf 53330676293657) (lf 5436399625) (lf 3285391) (lf 53330676293657)) (node (lf 129205167038635) (lf 1108007568621101266) (lf 3375425) (lf 129205167038635))))) (node (node (node (node (lf 1335429) (lf 26941055082509) (lf 1108007568553951382) (lf 3547567)) (node (lf 1220629) (lf 1387137825643986964) (lf 140202699579551) (lf 3506557)) (node (lf 88520954929289) (lf 69823350956087) (lf 1859795) (lf 1835104)) (node (lf 106113677910169) (lf 181426532859980) (lf 3482023) (lf 106113677910169))) (node (node (lf 13221666949) (lf 3288719403) (lf 14832853147) (lf 3359063)) (node (lf 86321931657363) (lf 135802505322647) (lf 15705333922) (lf 94568469331996)) (node (lf 120409073885339) (lf 106115691372703) (lf 8523833451) (lf 120409073885339)) (node (lf 2886000675) (lf 15906480325) (lf 3195157) (lf 2886000675))) (node (node (lf 95118293049477) (lf 35737416605713) (lf 68725718556749) (lf 3490145)) (node (lf 7822122132367603810436) (lf 9224227823600260169882) (lf 16040943843) (lf 1409068)) (node (lf 4228112411) (lf 1581121) (lf 208915598884972) (lf 4228112411)) (node (lf 11611185315) (lf 14430150867) (lf 3440925) (lf 11611185315))) (node (node (lf 3288604689) (lf 3691405331) (lf 9298167940976811278492) (lf 3309935)) (node (lf 118208171548823) (lf 139101174472861) (lf 1957999) (lf 138550679928886)) (node (lf 35736342749213) (lf 630853) (lf 1148555360443678942) (lf 35736342749213)) (node (lf 1450151) (lf 972894631594852500) (lf 3408183) (lf 1450151)))) (node (node (node (lf 872488965) (lf 11068532859376786292748) (lf 15101272277) (lf 3490121)) (node (lf 46732801122323) (lf 99517749035156) (lf 1843297) (lf 3408255)) (node (lf 972865490711134356) (lf 34638576148511) (lf 2023639) (lf 2080894)) (node (lf 106113677893777) (lf 15705260236) (lf 3383707) (lf 106113677893777))) (node (node (lf 1677795333) (lf 7449468967) (lf 9224371956933029675162) (lf 3490135)) (node (lf 117108525670547) (lf 1107986125593821334) (lf 7449665575) (lf 105563585773596)) (node (lf 10478164982626875818004) (lf 105015911309487) (lf 8255135803) (lf 10478164982626875818004)) (node (lf 15235063971) (lf 1712209) (lf 3326231) (lf 15235063971))) (node (node (lf 385055) (lf 12953460911) (lf 139103053766869) (lf 3424613)) (node (lf 47830433718291) (lf 139101174472891) (lf 9224444023324234498218) (lf 102266661453876)) (node (lf 86441664369572614550798358) (lf 175926223028256) (lf 139105000063196) (lf 86441664369572614550798358)) (node (lf 12148056197) (lf 14430134419) (lf 3359011) (lf 12148056197))) (node (node (lf 7674638256168252833928) (lf 12550840499) (lf 53332690034719) (lf 3424627)) (node (lf 118209782210711) (lf 139100905906333) (lf 140203773485231) (lf 138550948364346)) (node (lf 35736342732825) (lf 5704818693) (lf 1148553160883421374) (lf 35736342732825)) (node (lf 96768164659336) (lf 52232641470487) (lf 3522871) (lf 96768164659336)))) (node (node (node (lf 2483200005) (lf 103915460059277) (lf 6376104027) (lf 3342667)) (node (lf 29138736029701) (lf 34638307680279) (lf 1585320401457348640) (lf 3539327)) (node (lf 1269787) (lf 69823216672815) (lf 16577650871) (lf 1269787)) (node (lf 123708011454609) (lf 7315497029) (lf 3211535) (lf 123708011454609))) (node (node (lf 10268844169) (lf 12819226795) (lf 53332555816989) (lf 3277149)) (node (lf 117108525703317) (lf 11585104751532957909018) (lf 196819963920422) (lf 1277980)) (node (lf 8117414157133615939732) (lf 140200551866527) (lf 16980598971) (lf 8117414157133615939732)) (node (lf 1351717) (lf 15034097868) (lf 3473689) (lf 1351717))) (node (node (lf 1433759) (lf 12953460881) (lf 123709890928797) (lf 3359079)) (node (lf 47832446984211) (lf 103916399599773) (lf 68726792478765) (lf 123157382692916)) (node (lf 14966595743) (lf 106115691421873) (lf 2089087) (lf 14966595743)) (node (lf 3691372583) (lf 51132995624981) (lf 3178801) (lf 3691372583))) (node (node (lf 82814444134824463330082835) (lf 12282388643) (lf 52232909938719) (lf 3449251)) (node (lf 1253401) (lf 9298010295745849426076) (lf 679987) (lf 138551351017536)) (node (lf 53330676293661) (lf 712775) (lf 3227907) (lf 53330676293661)) (node (lf 58827831877675) (lf 1540282755446259734) (lf 3522875) (lf 58827831877675)))) (node (node (node (lf 13221568645) (lf 8707655931444491223180) (lf 6107586587) (lf 3424597)) (node (lf 46732801187861) (lf 1396149973036711958) (lf 1013431976714698912) (lf 100065759117336)) (node (lf 10404368998033204142098) (lf 106115691405487) (lf 8523849851) (lf 10404368998033204142098)) (node (lf 8265006124671490523280) (lf 14027432133) (lf 3326223) (lf 8265006124671490523280))) (node (node (lf 9887797112474236461060) (lf 16040583343) (lf 53332555767837) (lf 3342687)) (node (lf 99516339626117) (lf 9224227824150620029098) (lf 7449960491) (lf 100067101294636)) (node (lf 2214846491) (lf 9371810785588751548590) (lf 16846250171) (lf 2214846491)) (node (lf 29140078338053) (lf 6107603027) (lf 3244315) (lf 29140078338053))) (node (node (lf 3288473613) (lf 3557187619) (lf 139103053717661) (lf 3506535)) (node (lf 10256777044239291965458) (lf 106115557138589) (lf 68726792233005) (lf 116560447045686)) (node (lf 12819095703) (lf 106115624206496) (lf 1720444884832075838) (lf 12819095703)) (node (lf 100067236438178) (lf 12544200348022960848916) (lf 3473717) (lf 100067236438178))) (node (node (lf 10403111059) (lf 1482805) (lf 140202833862875) (lf 3391869)) (node (lf 1261025489527685128) (lf 35738356244511) (lf 2023635) (lf 123159664394326)) (node (lf 53330676293649) (lf 5436383241) (lf 3326211) (lf 53330676293649)) (node (lf 102816082649251) (lf 999917878962176150) (lf 3408193) (lf 102816082649251))))))
set_option maxRecDepth 524288 in
private def p1647620 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2266282856a884b1094211856a909b2134141489584ea0b5c29f81fd057d131629f84c1098a22542b44897806e043244ac501057d17362e6805086f3124c1bc83f08b9b165433c85cc8b3707f415e440586221c3a1ffc3ff09fe1012161c6650b350af616185050579224e238887a9123109421382c08caf1a3432b488f8a3e1522200c0e3080122361de83da91170ab415580e50fa9067e28f819e91130d741b0815f0f4d221e193832500b11ebe12b87a68adf1454264c56d0ad61324278456d8ade13ec2b646238c461ebc2a648858a92220e27983d88bbb0ef41fa419f8bba067c2a44881819611a4200487f8996080243ec1c703f6086a235c3c308d60fc243dc51f0ac11e8e114829c8c57032c1fa4585892e1614315467f8f4619fa43cc25106b521de14188758ea60f6a30bc4450a910e1e30b838690e7026c436c1010b7321b42dc487184b621be04d828290db19242f0828290d7117c1f2486987660e123d5c2af055a08ec3d5484f909e2172433c53f10292196136828e90c713d42a588618ca212aa42fc3bd06d20f743da84a890bb10f41ed485b89e60f6a42cc0d1019a15e242bc1d1055d21561b484a890a70ba4145485187b6213e31186490d0e1522426c4f707b51fee3fd83da9097102c28d484981aa0a7a3c0c37709691a160ed8780849b095412680588ca31a1432845bb8f5e16e22dac6770b6916362c685ba908f103c28d48458bfe0d3a2cbc59700a11dfe3ab81008bcb03543bf458f8bca163c2fe834e90870bb4420c0c3051904a60ae81288f0b05bc04a87848e2b138c41042eb85d61c5241fc43107c1184e3098386907b05bc1a747558a0a0a2a30ec7550c391d26298870e8cd70ef41ee87490c361a34335483b892203ea41cc09b106f05f407d4835813e20c2419c3690f3d20c621f882f86d20f82416c17d069d20ae206851a9053032c15648278826146a412c09b07b9041e08381ee9047076c15546158c6e15f61c3857d0c2920860248222840708d40d88202903f19242dc47318e6216d240ec26d055d206e0be87790a8d206622a840f07d5205e04d82888c4f1a34313481584ea0c74160478d8326095c1af45f985921e3218dc0510636166c33285f88b4b055c2b9c06d00b1029600180a50ae619e42d2481382ca0d3a408c3070699203e399867c846701b41198058901b0a7c14e80d703ae07542bc480b8cf615d2404c51f0a8d067e33b868283330664029819e900f018c030835288570574215848a900b0ef41f94803870601941c0480181360a0c27b83dc8fff14ac15a47fd89ea15823fdc6830c3f19dc30f47f986220a7a3fbc4f50a911fc63f8805902460cc416047f183f21fc23fac4d10425184630883868fe70b4416047f1865e0afa3f7c26d05190cde12e8286866b0cd419b80588fdb07440da47eb8902144c2b5432183f60b1218fc31f06411fa623885608fcf054416082c50f9f05543e747e5849601623f1c2db0aa51f8619982ac8fbf077419782a88fbb02b414647db88be0b9c2a947d986560cb402c47d7863a0ab23eac1dd00b11f4620887d08fa71d4c1ee47d1816e04423e7c23700b1171634085c48f9b145419d82ac8f970e9c1d2854e8ee314c42a745db8512160e2c185da858f14f416345838b061dc23e4c51f0f8f136c2a347c58e7212d23e1c4490f8314942a447bf89e61522342c6690d091ef60ed8277055d161e2c386508f770ca43dcc5150ad11ede136828a86430c8402c47b58ca219a431047a983ba1ea419287b38a020ac23d8c1db04ee0aa23d7c6490d0d1eb611887ab82aa01623d4c3250551161e14385870bbd17262c685c88ba719a42e947a7849e0162326c6810c991e960e4828a8f47160c321849a8f430f241f245858b0a19123cfc3bd07b91e76224854a8f3716a42dec67b0b79174634085d08f3309cc054828c8ee71dcc30e4797850a1e562ef87938b0e194425647918d8e094437a478f8e3217fa3c6c26f0515193e33b864e8f17144428d47898ed619023c3c50f0812146a3c2c29f01f6179434685b08f0701441c385970cf61842233c38d08cd1e0615582af02be03ca3bfc34f0e6a0a7a3bec45707c91dee22f85528ef31cfc1aa4777892e180c323c6490c8d1dd624b867f0ee71a0432147718bfe0d523b7c3c708051d7e13980b105191a2e3af868a8cb719dc32d45ef8b1a17ba3b6c43f02ee125a3b5c68d0d151da613682ac8ecf14dc28546578cae12ca3b2c6910bd319dc2f447638cee18aa3b0c4d10aa11d7e34685fc8ebb0a0c2f1c58d0bc51d6e1e383fc8eb303f43abc5db0eab1a042d947538b1217823a8c4490a911d3e2c783bb0e9b19ac27c459f81860a422c0c0510b02167a3a5c1c105011d261de84f88e8f1c6c34145898b12188a3a2c25d05051d060be87408e871cfc1a74741869e152439fc5ff0e7b1a0433f473b8822146a39cc64b0e6f1a3432b47358bfa1cce34685e4835f06bc25347318cee18022bcc00300a215d433d85968aef000c2bc85768e5f12ac396c5df0e5719a4328472984ba0a02393c25b05011c9612d82828c0b163430247238d021872390c05300aa0cf238fc003070e15dc33a86128e3b021c147471b8b0a17722bfc0030b0215fa38cc6810bb51c5e02882490b2a19e42eb471583960a2a389c0d507e91c4621b846b092d) (q (ReplayFast.packedGroup 6 0x1fda25dc73d0e4610f43df885c882f035412d809b0eb221ba1cdc25b0a3e035442486710bce17a4049873d0d2220242a4887b0abe105c1cd84bb089525ae43d868b105925a60de828092cf0ddc1fb490b81aa0ddc4b283f509ee0a8448584b492cb18b42e784b492c712041fe83ff0a060f3c078815f0ad525860be895f887a125a3c4c5610f12125a4aec0d506ee17724adc0c30ef9256604680990ae9255e05b83ea929f148c235894f0a9125562a48547073610d430944918a3e179c2f4873d0d221524248887a92a7143439d49518a1a146a4a7c73d0c5125362e7862091ff11a447f494b812605bc3bfc77f05112526288873a928f0a241408945812e19b249dc5970af615d4336808b050522660a98157113121d60c78185110e24ea3fbc09b0fee1a2434185e30c3e21323fbc09b0fee152443784f310e923ee13688fa92870c241858782909f0ef421e884e8eeb1dd42a44731869e1cc407f4941820203fc04680de8cb7196c321465190ca06dc25586510a9924fe2388473063524f640483070e85226644c82ac9237246c1fb493b849a0d6a498c40307fa058403c80f08cbf197c41645918bda17a43078691126100fe2c58591007d1dce3b983d890af096442b4939877a0fc249bc3c707c524d605d83e7003e0442499c82d0bfa189c3b5893187e613cc3f4492f8b7203ea39ac7350c6523c623485668cbf1e3c141465b8e460f6a2aec4b10cbe196c307869107e213cc2ae47558eaa15423d3c92d11e2221c0c287a706b524b60c7825706c124ae21f8929877a0f6c1f889278e4618a2492c09b0ce11ed63da83d8924705bc1ed861d8c3a03ea490c74d0bb122d61f988b501f5247e28685310a1524760b880fa9237183c32f48ff91fe159a48cc305122f05b41a7487382fa21ca3fdc09508921fec3e149158a1e10243ad467b847608f42b44235812e176c1aa80110cf506c611a81b0850b0714142491384fa049416048f9909223e445141b183620802488c25b060e0a7a487c1cb04de0b44145490d8e321c8c40040c7804a031a3ebc26d0555164e13a87d6808304bc09881470082164c2cb490b8b9e17aa484c3e5120f009c1ba490587860f1438f447787ea0fdc1e285770c2611dc2bd490381a6033c2bc426584ca099c2ba47798ef21532480c5b50c8923fe27384b08abb11c42ae48fd87c223341b2878291f70b7c14648ef877e10e44778548914b102c45248f98c1e17b247bc6a70fba002a47ac8e70d5523ce188826311661d9442448f1910e0d723a0c43d0e810c3e187830d0af523be341861f07b123b61e083dc828305040a58496827f0bfc1a7813f056d238e13180d111c50aee27b83c1057523ae35b82e90d8d185635a82e90d89112e30a844a91d302b4473c0bf001523960bc857a91c70c3c14f48e18a2a09b419482aa91bf032c42b431989c60e3a18bc319062e165a46ec177069d11361ca844c8c6f10cc24b439587b60e541ee444d8afa18dc226480b81361d122e6c80b01bd06062e68180862b14ac23a831491b7143c42548d98d26173c25848d78b421a4246ac0d508e222da462c09b1189234e268854e91a30c042b048cf851a06ac01280ad001523361df843307b50c5618a8560907b0c0441e48cb85da154a464c36106ba0c9c12648c58e8a0c0446248c785de1ada2c1c5830e8923163c7834e81df03bc20148c386120c2c2bd47938f261882460c655095922fe29583010fd122f626084f0917701e407948b982fa05bc35a48b7877a20dc1f988b58c4e16c2077c0ef09160ff2459c52b0fd122c61b484ac915f15fc456c43308760e1a455c3b3076222a241dc0d5077a17642f08627103e1624451883b07b522a623684750f0516561e080cd0b291fc61e083da8b6f172c2db47dd84e61f723e6c11f0f360372346c84911460be4340c4690ad519ee39881008cf311140bb812e8cef056403f80f48ceb0b5c022821a8ce709441ac434183f60d041c7467184b618cc14187190bcd10be2a0842e858f09d419982c68cdf09f413d800a8cdb097c13085768cd30eac1d383e88ccb00cc037465d863e192602c8123057918f613d82c48c6b14241f4463384b60a7a317c25b053918462bb84d90c2517ee16b87cc8b8717ec2e145af8bf616ba028c63d00a1000e33280028b5719d42d546078cf618422bac67b0ae9169e33d85a68b2719ec2c9458b8cf2162a03bc60700ed0076303801c8bab181c2ea45a18cee16822cec6810b39166634085988be71a042f944218c921082307c6490c5d1836324860e8b9f19a432e45cb8cd218320d4c68d03511656346859489f319c427c45a38ce613e22d0c66f09f1167633684f8884318d421045998c6610820d4c5cf0351053e2e5814e80ef168c03b45958b4201da028c59d00a1162e2ca80508af71664028401d8b160072001c57b00051f3613a87f086770cec3e647df84ea1f7a3fcc2630ff1227e199889e8ed314443b4487f847221fa453c32906bd2296240849c91470ef406a83f2914316b4161c2c300a1202e001880b0b51227e28a853d0ae115d62ba8002913b00cc0f747ad8196100a120c4e7048117de30385f68be31a342f8406d80da1eb23f2c2530fc91d36346874c8577047c15d43418a7e0afa19fc25300b1015e1a08057067d226e28b80ef05591f3628a84830f9a) (ReplayFast.packedGroup 6 0xa021e6c3cd085d1e6e03a811f0f36037a4ffc6e70dbe117c3554393892e0e4c24c49fd86020d3a4fdc275055d1646238859093f31cf444749f781aa24924fac1b710c925ee1bb83f08543068c15045af8b5e22b21acc18d06b125a6238880492c70f2c00548fb81720a4a440c0cb07ed21f60d6829090570b54146482992d215da233c26308cd1f9606188fa818f1edc06387ee8f8b144c4b1478f86ee1f1442a4757848e1e0a016c511005a20a407f472d84b60c1c14e467585f2224a267c1c1099e12aa31ec50f105517ee16a828a899f1cb439443ab88a60e3a1a0c4590aa50af6166892d063e061213dc43d0ef1088637d81fb8db21a8c3ac870682731e3c392406d8d1e157a022c75701f5001e16b800710fa0b5c0fd8007008a09ec2678123057a0b14036897b075604e20e3c7330ed62444093c8810ac1011616b81fb000e071c1104007800e049c16b8049008a0d0211dc1fb000e049c16b823b06820af40248123099f1f9443e433f8a6e1dea11dc0450cea01b4118823b02b60cfa252c70f11261c3211dc1fb000e049c16b81390c7a11741c7421984b62122022c1fb000e049c16b827b009201141c7831f066a129431e853f02b617ec1a2823b047e0864267467583f6001c09382d704f6071c43e867500920e3c252863d0476056c02c45db812605bc2ed466f8a6215062a883ab0aa5119e188829c86430e2c233412785ae049c2a0866f064127ce04687f093e311643a485529313008c02546678e362622028c0510ccd27be12e85e30e9518f629f863c93db07e410d49eb8a82049c16049e988a6154a200c3cf0801279e0e2861093cb0b0c2d680de93c7147c4bc88090a92136421a8782928b1c6439e8289050225144d749e1888a05dc238878893bf144441349dd881e1e2a498c2f905f615ac29e86ec8eb726041f240f1878e1d6c4988161104600140784923824e04ea217c127085d23be3a4844f0a9d21d604a892285770efc15d417b806205ea133c08d04cd0de621e851f0a9219f431383bd08e21a0c30f83d90d0e191c1bc42bb89e60aea28bc2e310e9009e283802681df145c077434184f60d022cac52311dd099e1338594913b094c44e43398a2a0ce23f3c3190d8d138602987e6880f145c203431989c20c624bdc53f12f5276e42485ef0b45248e224892293b310c41ec494d86d213ec2a8855309a210c43da885487bb0ef41bb8369096a25341ee49d786ee0ef41b484ad0c96194c313860d0b120fd41c183dd019600b4043811093ab1d3432549d38172073c14740bb882202ea0bdc3b302f60e142dbc5b701fd02ee002850f0a2213fc05d8035126a27464b980f4939f07f416249cd85a6265a4e5c2fb0ce116e62dc80d51239163e2c7862e9393143438749c786d6071425649c584b60354049816f125d270e2c0863f08f110a60b18429091523e623888f892e3026c4b8489d839a2272197c27503ba0cbc155402787c60f9401380790015270617384610aa926fe28483fc937b0b9c3d3487985ca21e20c2c35b06ba093c0c249bb812a20c24dcc2d50f4908060048200936f189c1f8454b86d2136c2a54407879e03b420349b5876605fc24d49b3876612624d8c2d7024a04ea4d7c97912a926b61b3836b0e3d26ae1b4895d134612b24d4c4710fd213cc1f8415f855e057c155486785a6219a4d3c36106b60cac0c249a58a6215ac2b3823f09e20e2c1c684c10a9e154417684649347183c32948f189620fdc27388f093430ddc06a891b0961267e13c80f28a97152c341864f095126761e589990a120a3a4ccc1c91317073c005467f888a05dc33f48858e461cf4442498188ba11441c748679332151a411c3e707ca0e941ba46858f4a23d232ec273015a0a3a19cc1dd06720aaa100c2770d09076e13b882280ff01fc4c0415984ea0c7416682ad055607740ed898b04a2095c02c865d02b2219c100499b861213ac2af465b82ee10fc32d49998a4a1bb24cbc7dd1322002c3d2c2710f49264605f8990932b0b4c1464623812a112431183da932714dc13782d50581263e35582ed0fba263c138800b11ea26460e78292931f1aac3ee828b051a072447a48d78a5622fc13188d6931b10c42a9498b859a06141ac49898d061f2211bc4cd046e08024c3c31d06b50c5e18b859708ea158232dc65b092d1f66043884e844f0ba4149415780b21f641af81570ad5017e2ba85770c7211f418082b506a2089c02f857a930b05fc1a482b5034a089c2bc4983858617043c1811f0a5a0ada4c0c15901e525fe04b802f020111fe23f853b0ad525f623881770a3e24ce22287748c2f147c30b47f388e224ca3d9c26f0fe50aa63d982a88abb0ddc238855c8ae705442b9497b8a820e3a11dc237047606d24bcc52109a6151a158c257049e221c02c80e5056125de43087c892eb03940894973822a054c088479587ca0f8c04383630f2a0a220a6c22b0936125c034814d0af525c61b483dc831f06f42bb4185831e061402c43ad826e04cc1d6804a913306341b04233865214541ae835b113208ca33fc67f0a9925b62fe882c8baf0f1c20483e484930c0c18285810b16175c4b6843508820e1c124896f8a42135c2a3496d8b16175c2a4854d0a42148c3c184df04911efe0be83548b4b18ec23e44c984ae093c28687d906ba16942644759887a))) (q (q (ReplayFast.packedGroup 6 0x244415b83150ac201d420e87cc8b5317642fe87251232023c271436f81420dbc3e982848b4f0eec279812689f3096c3a781c686eb11d451240dd869a24641238245114203720e9c08f0f61000e00180dd03a622821a2c17f06a601a424d428581420a1218bc7a50f320506005899911f5028e2c484f880e301c41ed84f3068a157c2d6822f058501c603880dd0b5216b42d382c3014608bc00c8374809f073401a804700561c54213404d811e23b2001c57f000615d42d680dd009e01340a083170a4e22b238ac4b706e6092c38a44e38bb217f43928727069a02840dc8247048a15e21e7c0210dc9038e28783cf01c6100a059c2ef006a02cc0238973022a00ac0c580590496138c1b9486b849627b2415c66d03720a02093c7330ed6049c31940a58346035c05247f18cfa152211dc23b05ae142428183c90796002c15f889103fa0e3a025c2ef0752012a0e3c307038d196e0bb84450e8516462c88632875710fc0bb878909e6196a1a2c3bd078203720d6c08f0fe104ce0d6800a814f14dc16d80a704fa049448982c503fa07e41a28133026e01241d547fd84fa04944e7838e8fbf02d413789948f630f0443b4139813e04e41a747ab80ca126a3c9c501137d1b4605386d08cb714ac32d86ed010e1db23a1c743111d0dd6441855e8047008c1ba46d184fa1b423b6c26f10551b4607186d0868b05541a24767836e12b206dc26f0ecd019e03380da884f011c50e43a5808e04f4099802b084e0e923b0c50301091c4618383010db91b461e78a168d5f208c01483e6804300843c5463792c6208a316c087106517de05e828f13a607240054585816e21aa1f9c26d0a221da415580cb03a20fca252c4930d6110b6313888111a10fce3c0837712350d0e1a785fd0bfe1dac38c87fd05010cc60a483f285e710b41e9413b8d9e22fc36a410587261c443c140db80d21262054c46d0c6d017e42685fe80431c3c38380210a22017c05480b9020a1ef4005405f8a2221944cc80e103c62072010c4110a22103401081050f7a036c36886f30de211c4510837700be1aba06dc411081a036c510813b033508c6053800a80431bd40108411081a066c06d813b8df611c41de8a150d6d0086010841101b61bec23880cb0a22201431687630b9e1a4445f86ed04ea04ec50882aa8277032c23888050ec61a4445f86ed0c52193417c87e90a3a12941b484a905b61d82010c0210de9017e04f892a8043008402f851104f20ab417c8411081a04ec0cdc6d50da61aa423885848277104406d86fb08e228bc35b40db881a1c0202fc51104f20abc0ee84b703d20432010c5110f7a002c01a80210a221ef414a810d0462066c156825900161bb42958165082203dc006805f117e1a3c2ce83bd0da6036c358405f881a1044376852b14561b543b686b308da11d404f843f027620d40de861b0c4a17c43a686050b920f0402f8130833705540cd83428463043401085110f7a09d44fd87ab00d6002c208840d03c600ac1b9838907160f4c253850b0a6e1c043b986fa8277103451586d50d660da43c98834804314443de89b30a221ef419886ed146a103408681651436060c12c85050faa0d0c151823103de002c0db83010a560734010870108e222fc3c486970d1e10c42fb864d056e045c09d88d305e50cc651a87df0f620cc402c44b7946a12da468c76b1409029600b80a48edb1db437588d10c811db637c876d0d6528460e8878093531dac313887b13521c0a502c6270e6e0fc42798561140a12d2349c0350166284225bc18300b1036e0bb847106ee14ac18088bf04ba1e2434b86950d26110c21b86050bee183c32385cf06a20adc1fb8175023201d406d85a90b5a181c16184e9045212da3d8ca350f621f540c189b3021926a61bb89a8946b00dc0c5810c91a31dac4684a11821a060c5084a3388e21c023eac7d5055128c62af899b09d222a2517c43f02ee1e242798a1491a314ac46847b586d21ed4256458586ee05dc21f8585127128b634a860f09270ddc49c406d89d21674036416d8a3e11c44478775129e1a1c0b6817f0c8e1e0c1d88492941f14dc507484d8e321c8c4264a2b88221be2499c177126525a638189690df928a62af85630a3e11c4381477b85de1dea4d9c035001505d60ba89b2944f125c1c984330c0d245e1858916927311c449c46ad8d6622fc3564a2582da125a3b9c471077a0de435c8177087e0da43b9849693c3147c4f04a238e061bf435c8a1f88e2287a50dc1091435288605380b300151a2e46e868b117d287e1de8a14943b04f4015846106e5286e0c587aa94330a3c0e78822942f04940424a15813e196a271c4e3044514ee29c853b071d118e1d78380874b0e942314a138326061c02c40e7821e0454073803700b128460c58058941f0b642a84a0d8a6215a24abc45f12ad066e02a819a930b05b44c24571891215c20cec5310acd05160a2879a82a704dc09d815300d60672505c2db0581224622e88908fc309d43f04a098e5e0a021c2c3af0709281e29e82750a15241e2058906846708cc3dd45178a2e23223bdc7490ef528160e882f90551280e03f82c091a7234c2554a0188aa0f8a483c48107f903c61e380f108052246060837107d51f2e448838e8ea725e40de8610885f1d4c4b8433f85b60cfa1f1c3e307ca1f2c483419f833e) (ReplayFast.packedGroup 6 0x2d607a830b060e03740be88c50dda14dc04d898d109a17fc2d9864306aa20dc05a84968167287c21f80b281eb03740be809b069e197c2fe85ff0c0213d427b825b04be09843b587190e4616d43f48561104a205c41b847500361732073c2290e2d037600186a2817b14dc3f140b5829a11c42d580b381be029613081d2814702d4113400380061c3a047c4db127901b628f83070e661dac051863307de21ea00bc51f04b60c1c03680a30bb219f439387251012223c00b808f087218440d185a30bde1cb2051c25b0e99000e00187068043199c3a540038dea000c0108057817a104439d850109fe2862025c75f0f4a262a010c6d90006012c3c38021060e015c32d84110d6e1cec05b84ff0176208a02bc4110e0611c418380570b2226a435c80cb0bfa02dc409810e8043000c02587870822008439d84ff0dc211c4373851f06ee24cc35580b707ca10c44c0888f097219f40b683091351012e001804b08221b6404e85010e75027605e85f707962862025c0030042104405086e5060e096c02586b702ee23742c785fd0bfe180c399876b0e32191c488870108e21fa406b85270a520d0c39281a3013a0e4c38f404b882202dc2c2895708be028c1e5867701ea014c0c18973026e04d401a804a8147104405b85850fa2043c2838509079600d40b284b700160d3c0ec81ed036a17f40f881ff0be21ffc37640a1878e143c48a876f02c2122c1c4844f00eb242449b4057860e164406c84710145013e0dc85748007000c37880210dbe0c1c02786fd00ae1b4c31e86f911261a3c39e831713c21ac417487c90d81015e00186f100421b7c183804f0dfa03dc12d865b00ae1be444986970bc617bc3928281053a029448840578042000c36f86f104b6013c37e8307081a015c2fe867d069a0d3c48c817f09221e8c4f140578a1e1bc437e851f09f1000e02780030dee0de431e86f28007013c07b80a1000601d4050863d0db61c0c1de805711ae1bb2053c11f00e3170c45640578fbe1dca00cc3070cb60062001c04f00e2028418380f701ba000c20e813b14461bb416b80b28007028412d830701ee0fb4206850f00ae10f444781d30cfa1a2434387330ed6169c30286470e5a244443b8919068a000a02bc40d01420fb418380dd004203dc35c8369014e0b5c02b40a180421b9c1bc863d0dc101d6183865b06f20062038c6f5009e00840ba8075020a147c038893306f211a4084850f08021b643d2814080e3013c03a8105021601d4010804f02ea0fb408280a101ee006621e888f0d0e191c1ba86830c3e0c1c28f867d0ed6157c34486050e6620441a2822d00e2165c27b826510ba00641ec4075809e00840ba80a1060e03dc06e813b00e903760bb813880eb013c010817501420c1c07b86b900ea107438186ed0b22032c06e86c90b521ccc313876b0e5a24e42578a2881bb001c5108111021e00d425b800b03f209f40928761058901d6027802102ea02841f686b904b603dc1b480a701ba1bb403a85d90bfa186c3938285050624644fe804d037a021c0b2817f0aea039c112859681bb1b440038a21001600d402381cd074a25cc015818b00b20dcc12583a71041029e18386c90b520704399872701ba2442050c021062e1b3401080a70dce10f4447867d0d061a1c323861f035a1a242f1876b06d220bc4da83d901420eec27b819b08d221ec41488c28337143c1fe4175881a03dc053870d021604ee21e830704b60de40e9888f0cfa1a2434387330ed618142f1864712221cb41a289190e4a000e050800282170de4084c3170da9041618b86da81c71e6400540b38d92042c38140a78dce0de4370404f809e1bea051c17711ba163c2fe86030ed6191c3f4856302ea149c1178104809f1bd402783cf060e02cc0bb8139014e028c08486d881470c1c0bb81390a1e038c36c83ab05aa11a437683fd0f260eec4cc828f010e098c29580a31061029e183817702721034053810994660eaa059c04f079e04ec05986b705da0422059c0f7016504ee1e7804f027600840cd86b705da1b620cdc05705b61ada02bc25b07da0c1c07b8056827703dc20680b302120bb416a86b30d5a1a5430784a482131aa436a82db145a04ea059c307083a1bb416d82d90d660424353404f862e0f3c183804f02ee04e436c40a7825610340cd404f879e008402786d9079e03dc05984270a6e029c38040b3879e096c183802101ee0fb4059805780ae1bb429580750bb217f43a289fd069a021c0b28243022a043c0f480cb01ce18cc2f385e90be61a4415a855f03e20902059c3cf0d6e143c18383ff019618cc2f3871901661b1c214c1c10e4d02ce07180070016073405943ff8a6e100c1ff8509085610a4505404f8db203dc02784278dda107620e83bd11ad1076295830704b601d42ec85fd0c821d1439489fd12320d34050808f02fe26142fa85f30bd21a3c48880030e59013e29b80a7009d042e18381098b22036406b84e3060e11c439986270ed61cb449c84af0ac5029e1de8369014e186c4c683d8814f189c249404f860e1034359841d0c661ccc02785a90d85013e00380a7009e2884005810902160734213441d881a0c1c07b80cb009e1b0c0e083690e4e03762f0871b0b12180402680dc809f001c0538a21009e002a038c29d00e20a7a03ac52b04b60c1c39985f10ed6)) (q (ReplayFast.packedGroup 6 0x1cfc3a8401d807a070c017801d1181047e4a681b705aa0a3c08f86ec82430ba40cd411f810e14ac131866a81bf1f2426d86830c9e215206ec037022902fe39b80bf0859036e39b84b510ae1d3205fc559096102b6223860681530ef44bd40858872152203ec0db014e1db403e8025001501e620f83c102410036006870680e305e42cb4069824a054c4d880850092140c1e887fc8033009403c81ab001500361a3855707aa02cc36c800d036e0d1c2ab800301521bb4351814100320a4c03480bf015901a61a38557000602a437686a302821ada00cc00d036e006403480a90dda0d1c2ab80030d46047c0a0852b01ba1b9c13181a3105a06b42fe84330e6617c43b587f90ffe0adc2af80cd00e1037635c865d10ca144404380dd105a1ef430080cb0b6a20da06ec8e70d7102a60348019001a06dc1a38557000609bc053828b0d4a0b4c0c586b880d300640068557068e000c03440a784de17ea034c30706020be4376826f036e0a3c145808705aa0b4416986a50dce1b2445c86b90ed210fc06588370b6616d42e286010262081c1aa40198032155c1a383d50166147c001869d0e82155c1a383d50166006418086cf060e1b3413a82f90a220aac001869d03a205f421e851f111e1dd433e855b0cad006628f800d036e00643a0817d087a147c180830706120c2c376826f03620a3c4b0849b010e11c425d88510bfe16cc1e087bf106e01a44f24019887a00340db8557068e0f54059800306f2223c33e86830d0e1dac30f8647136a006434f8865010e233405386ed060221ec21e888f0cfa1dac28f83010d0e191c4da86830c3e0f841b28a30814f10f444786870c8e0dd4341861f0d12172430281b7056609bc147828b010e0b44169885d0d361a641e081770cf2048409885c1040e0b0c184835080730c1c373400d8aae0d1c1ea80dd01be000c35280b30db200e412c827304de09c413686ed00161c44373852b0282003435c899105d220b436481ad0bfa1ccc2f887f9056a03340fb81f3115d00e62ab834707aa037406f800301661b64352817d00721bb4295814106021ae40bf86c9105a17f430086030e6617c43b585b50c8e22fc18a80a9035a10ec0da82630ff20ad415b80cd03ee029a0dac55f0ac205f42748a310afa00c42d68940835b0c04295882d0bfa1dac0be86030c8e158424d89b5076228c201cc557068e0f5406e80df000602cc36c86a5139a1ae40c5843f01be155c1a383d501ba02cc36c80030d4a05f417c83070dce144419782ad0556076c06581ad03321ae404a88370b6216cc2da86270b8a1804322896902620d5424d889b01da00e412183af00b2199400541ad84de0b4c467828a82ff072c42940df8aae0d1c00186a30aae0d1c1ea817f087a147c05986d902fa06c424d80df00d206b206fc96108e210f40be849b06160c24183851f036a152434486830b1a175430f89f31186165c2d580df106e03fc04a8959076222ac0a684d703ea08420dac3010dda243c36341b1887a27e432141ad8a921cfc3df417f887a147c2ab834707aa02cc36c800302fe0de42a486a10cfa1a2434186870ed6181430f8647003221ec2af8345069a245c34f8469045a09b420384e913321c7447e41a391c61d9418a417f8a3e1d0206ec0dd0e0d04ee376826d0a6e0b544c98175057d042e226885a81bb04ec06e810b05aa1bb408fc11f028310fc04a830102fd047e17686b6821703740be813b0282047c17c830706021bb44c981170346025421f812f0b8e17142da861f0c86042a0bac7ef00f605d20d1c26f0a6e0afc4c9876d00f605d4342411f823e062e04a843f02ff05fc46e411f82fa062c376852b069e17f42ff86010c0617c43b587230b6a191c18a88b30152047c14a87ef010e03ec3cd82b7057213dc13581f707b616bc06f411f82fa0d3c3018647015218042da852b0bfa1dac2af83150be21ccc37282630ff2119c15b822f0346033408f81010b8200c416141a382fa0d3c2fe85f10dca098c3ff873308ce069c295876b056e180c32380a9062a0264046811f0aee16fa0c5c26f0eda0a2c01280ad8f4a02b4005417f8c06191c0be817e828304ec0a082f9060e0c04376853704de264c15f876d00f605d448786be82eb1edc01281328283037409d8141131a141417586c6828305f40a081a302ea201c0c5834482eb180430185b50c8e1eac080414182ea1bb40be81ad107a0d4c295878908ea05040d8898e8283066c3d287b70282009447b41b18e2e08b4114855f0eca119a056c0ad0d6d06b6301864702fe068e043819b8f4a0a4c14681cf04e6002a0c5c9010201060e391885a82eb05d4137853703060a343d2890f05161afc01288d500161b0c03d807d0a1e264c162823701b5060e13785370a221fbc3db80250f4a0bac005807900f601f44fd82c501b613340d8417f893617fc30087230b6a04041bf83e082eb09bc0b6c08705190536007803e828309b4175413b81661b6209cc453079902ce05986f482170f8424d837f020101c608f84bf00e102ce05986fa821325bc3ab41058c2219b4045865e816702cc38340f588921d0a059c0b301ba1d6438640b381661bea05ac0d50b2102ce38380dd013605f446286ed01ea0c1c18580b505b604142ff85b306aa20dc0808063118616ac05986b6820b026c426843f0d6d) (ReplayFast.packedGroup 6 0x216291808481430974490874480eb20ac2bb406d8dd60b4c359404d853a0a7c0eb81d510b100e616982d10d4d00361de842f1015000e0268557001a000c46d80a0800701d401c800300da030437287010e0e02d436c40c18e021c1c2388377085a25b2036c00d00da013203ac00d009a155c03680a100060134006806d018201d437640c1937203143b640b385da265a03ac7010e0e070c47986b70dca09b44214039809a0c0437685370aae00e403a80b308120f1c50080a08167143c2ab83470db2212c0594075860e003403686e50a220c1c372870100ea1c1a036c40f00d901d613a80748073150c0998038817f1534051c4df09ae0e1a047c58b0c320ed203ac37708e20be415582ad03a2032c4b283f6809b01343864067812619c2026c00d009a000c07b80ef001a01342ab80750a1e211a02bc4310f2901360478003009a028c03380bf020a015a033c51f060e0c2c18486e10dc605f42388775088210d409081c5037a019a051c48f01461c040e986e481470c1c372404d811e00340518003009a07140de80f5018204160de81c50a3e1bfc416896b0bfe11b439e8809135e25e408240f5800604b4380406781ea25e426986890d0e206c2f1864700ce24ea096c51f06ee1c1c0be8471029a15743ba84e9088203d630989430cda15dc018808b10d90136001804d00ae030609d870680af147c37f89450bfe20b2026c00306021bb402b82f906160c2413a80f50a220f5407b834702421b1406081db1296013415686b5086201fc16b80af02a504861bb851f02fa2514238855d029a190c1c9849909d20ecc4a140f58a22147c37f817d128a0ab42ff85b301961efc07f803100ae1c5a060c05706120c2c28f802f00621c5c46185db128e04b407a872e817f04ec0e986e2815f02bc060800a811f023c38640a393ba0032047c00d0006028c04780f701dd023e051800d00060504001808f0daa1b3436b830701aa1fca047c00303f2023c45c817d132e1bfc37182d30c2a035437680bf0f91023e0cf81210276023a0cfc3070e221aac13782d31081023e37186b5011e18544cb41218dc21acc04780c302421b0a0a0c14102de1b6420781f50d6e14241e580c313320a3a0a0c1c70e021b94017803101aa0ddc183893d12160d3c26c84d303aa075c2fe862708ed028e006819f001a147c00189dd03f2028c36a86d706ee11c42ae817d029a1dd4216896b09d211042fe86411286019c3df40a38282028c23883f305f225aa051c26d0146081c359414182821ad4103c057018627d20fcc70712fa1c02062c0c50162002a0fac6d912b61ada0e3c6e50e020c1c06a8730833f10243c540ef8812143c078407588120f1c48a80ef0712108c03a41418dae1ad430a826d108104ee238896a81eb136407a404d8a3e067c44784f7009a19f2096c9470cda248207ac4f71412067c26984190895029e0e582e905260a2c13888e880af136c4bb40298052002a001c0570d4600342ab8347000603d4386806d88aa04ec28d405780ae1a8c00686d90aae0d1c07a81410dca0c1c053870100da17642fe867d0e4a0d3c447808702ca04b421883eb021e1adc0118677026905062ab834713be000a09dc4ff09f60f8a07ac4130005029e287851f078e029c0e384310fe1029e28f83c70bae021c07a406980d21174228814080af1a8c02b800c8073029c01c400d801a1bea099c2f9060204ea053c2f90e22264c137853705aa029c3b682bf004a01ec099408381060bca0f4c36d07c102461df8420803b024400e41d98a621f6a0e9c9f7073500761b5801c829b10d44a740a18812028202ec05d0299070e180868a82830b5c0a041b58a2a281a0d8c193112d06b62868a0c835714543f0418b85c21e92011c3a9004505ce0b7809501f5042e279810a824f111c26c8544817f203c3fc401793ee1c02006c00d002e02fc1b48173121a18a409386e512ba1c04287840b06d224342f3809b0e4a24442f080cb0b12100c1dd8970824f02fc006801702e6026c28888db0e020ddc093883282e70da400686a30826146c46d8701077a275c4a681c102e61bb4295825d0cd61b1c04f88c682e70b64363416783361aca06fc16f012a187441940bf802e037c00688db017d047e26184a6817f02fc38086d90dca03544ae89ab0c6206dc2f780a70ff21bb205fc7010db20ddc06d852b017e1bb430d862d0ed9036e1de83690a22036c02680870c961d9c43240df801a236c00b8701077a003406f83690dca1b6435181670826275c280811e82cf209c351412781b602fc30d40f5860e049c39240db877a20cc026861a81471b0c0bf86b2809b0ddc313862b01b5005e051870d0db2005c1b485950316200402685df0e361cac3418855138e1d4c2564017802e03d43724017801a1a8c209851f002e0ef4380850f09f2176433e872507ae223a07ac00d01bf277c351407182d601c2051c0a30e1a059c376830101ea037c35b88eb132d059e48781aa814706b4376852b06021c3435180df0d8e072c05186b70f86112433e86890e861dac302817302ce266c38b834c835b243c38681ab81be1b1a0d1c6a90337116405e418b8c4a187c2f1868310de205c404897904be09844f34127824e1762092c16f012a04943a8417782d623920a0c7fd0a7e0e3a092c5bb01f503d60b780f4807b)))) (q (q (q (ReplayFast.packedGroup 6 0x228c318858d02e6068a050c5690aa610942a080858aa213041c7407b899608e4278401580061d241f682f907aa03dc03d80850a1a0be41f680030e92028400a87070d6e15ac04a8469116d00563a482f907aa0bb437282fb119615443768453063209bc00a40a185f2000c3a483bd0ad6028423486b702de025445a40a185da27c2042c0d50dc90106020870080f709b428a876900f60aac33d80848083003c05086d905f20bec00187490dca144c020400f801e1c32021c043043d02fe2428138816b19bc2a884c5071d028617c800f01421c3436c86ed05aa09bc15f81ad0cde154c26587ca815b289c2cb40a18a6214f4377408d83a20f72007c003001e1c3a00dc06310d9003e007801b011901e63f58700803701e400d80ad0a3a14f4376809b016a0ef405040b58a06145448387008107132c26382c7010606d202ac0550672267c3ea40ad80f2026c00d851505f21fac2b5870108d202664198927015101e600786d88037006c03c409190e2178440f85d90e6e026c07d829b096501e60078079011b03dc0fd40818286052445a4045813621c406a804480f31bb429e850d001e0be436c86e50fd6026c49887010e4a11a42ec8627114500ee001870e8033102c3e2400f8032141417c803b001e1bb417f82fd0a3a13ec15582ad03a2032c040870702fa10f403c8548810300ec0408018810b15bc0f1848311762192040c51d11b6036c38040798cfa1a24302858d06aa03fc07d8063010e023404c857b0e2e0a3c2bb81f3036e09a40d4403b801e00e6376801b85f61b9200cc00f05f21bb417e82ff05f6006400186e904da272415586ed0a4a006c385817d087a15243ba86870c8e00ec382884f010e00e201dc70b087a0fb44da85810c7e11f41b485948037000c374826d0dda236c38283bd0ff61aec0bf86cb0dd209b44e482ab03a2136c3c74019801e1bb417d82f900361da406586ed0076006403c80810a4a072c06088650d6a1f64359407980062724020401984da000c4e482ab0ed200ec2a1834700f2020417a87ef00321eda040c00300db1da413689c903b601b404080eb0a16129c1c684c70ae101ee20a878a80f31da42a183d5068e03dc076807905ea031a03cc76901da000c036c9c903b6002c47381cf10c901063b4856b07f61e2a00dc2f905f600ec00189c90a4a006c371403b8006272407b87eb0ad6120c372826d0ed222ec155803983c6219200dc17d087a1a043ba4011819606aa007c00f02de004401c40158a7a27ac4898569057e0f4c43f81b30a150046102800f02de0be4001807b05f2003c1a4830300360354001816f007609bc03682c1057e045c0f884db02f205ac008808512de15342238782802319f434487330baa083c106817700e2005400882650541006e001816f02fa05e40b58177003601c201dc53d139a1aea00dc581058618ec23d820504de01b4090870f05820afc082811703e2068400d80a3010a0244343401b802202144b780ad0a99004633e868904ce17542bb820f002a0832007c01108920254020800f0456091c00884490566006c08481490181006e1158449012a1a242e4812f0262051c10485970b7a01e43114011801e00441aa85ff0e7a25bc2fe8627040a006c01d84db04f500ee39e808505f2000c03d8305114611e431c863b0c0e111c05a401b801e081417c800300f600441aa85ff0e7a0214301864700060c1400d843d12be02d42d2401b860a0c0c001806d001e00441aa85ff0e7a25bc04287230ba218042fe820504de0be4090870f05820afc08b81f104ce04140d081010ef2152405f84df09e61c7c04c803b07be006c105410184de0be40368121057e0814387810503fe0b042da84310202016c02c812302a21ad445286b28023003c10282f90006004403dc06d04de048416082bf0266049403d87a5025904ce0ba86e8825b23d443f87b8824b09bc0368121057e21f4082c26f00da048408282be8023003c115824700060c1409681090cfa1a2434186270b1a187c00883bd01aa0fd41ec837b01fd004634386470d06187c036826f0022257c2c0863f08fa05b44664109810a042426f854c817f00442c08085017d01b616986b680231a1c13782f9024201b42c082c10c7e045c23d809101461c3c13782f9024201b415f86830c3e1a240088125013207a2092c67d04de0be4090806d0582045c13382bf0b2e08142ba81a1020b21fc092401183e217542c68011010e026401f8104825b0c14007822b048e000c21e8439088e042433e86890d06189c2c685d50202270c45141018202048629e870e820316042cb8447087210f413782f900da0afc1c380a30a420484008c1f101f6040402e8211002206ec42c4125939215a2090c09907ae09942d0406d85660b4c03686bb0fd61ad2082c211036e0a42007c2f9007204142ff800f04560d52082c449012a000c39184bb111a0412007c00f0071041622485c50e7a04bc3a881170a3a1ecc36580f58d8a1fac361400f88920254007804186aa17fc391873d10b61d42007c449012a03d434486830b1a172430f810102620f84031800f0732010207ac449012a1d442a6885b0c4a16342e481010262018c007839d0081030609284f310e902462918439012100e601c890f0f4a23dc4c886a6816b1cf404285490a9a221429083970af9) (ReplayFast.packedGroup 6 0x6e40df808b0aee15fc4aa852301461c7c2208778807b0c14181824704921d1c01e403f89b60704255403d8e4e06e439381bf127500ee000802a8067155c4e488468057155c4e486fb0033211c383401785f224c42b4846909ce268200ac70d09b6070450440118e6a0d3a006c1c5031d002601981cd0055000601d800100120f5407b808c800300540068011087e02540b78001069e17fc42686d88023003400486d7002a05bc000804c801b000400a816f012a002400b800d000609b44e4812b07aa1e2c3868749134a12141fd83f90f7a247c08f84a70a9e0e2c232400d8022002400a809502de0004006843f012a05bc00086d9007e1b92006c00d0dad004600480031392005404a816f00020f5400b870d134a11a4383843f0eee0d3a006c0410dc5002600883ed007a006400180f700aa1c343a480090dda003436c4055807a005404a84490db2017c02e404d86d22434422403d80320054008826d0006272404a80df11be0f7200cc0f7009a03dc01e8019002a1c0437280030e92272402a86ed00c70b544dc807d023e154202ac00104c603543c2403f84b621b442685e7007d00f600a809502de0004386801788920d3c00b81830bfd005e01e834e802b1adc00a80030e92005c038806300aa0f5407b86ed011a202c2f08589103e17642f8825d052a026c00083ed00ca10c443b885b077e0adc0a288390e0d01c628a82db06660282032c0bd0dda202c2f08589103e17642f8825d07da0a5404d80010e0e20e44668145056e13cc4b840098a2a0ccc00440638d6e00540cd848f00aa026c2a180630bb217842c486ed04ba236c38083bd0e9a14b4297810a80c7202c37640178d6e015400a806308620d1c00080030e92005c04d884d0bce1b94383825b007e21ca031c055002a02f403886ed10161764399871b0c0217842c4881f0be2000c3a4855305de0d1c000801701361b9438386c7124a0344066862f02fa21cc466834b12fe018c122885913060b0c0d383950b820aea00bc45903361dc403280170dc9019628987eb090201940aa819d047e0cf2038c25b04ba1b72032c7eb09021c84032849e80ab015436c406587460ee202ac6b701660056386801507aa03dc110801500aa1b6428a83d501ee01942ff871910161bb429e83330fd615a4041856a80cb005436c805d91b600041a787f70862026c380805d0e4620ca02ec377077a0594314860b01520fd423480f9070a127a02ac01507aa03dc11080f7009b00643728001002e1b62020c87104b617644368733007f00c4017804c802b005438640398b6e0e0a00ac6b70072005401f82d30dda149406d403f8f6e1f744cc4039802a265c16986ed0002149437283bd04c6276a00ac001132e0b4c37685250e82004e383801191b61c02007c23d0555000601d83d501ee00041f6800f091e0232007c001077a0fb400189c905f2003c3a4856b08d206b400a809b07aa03dc00880090dda202c12e85d910ee189c21888050ee2032c260808d06760152004c56b035a06ac050807f02c20b6416380f3001221fa008c003002a003c3a48001002601041a4817902de026c1de89c905f215ac23480810dc61aac23f80110682066c22c82ef071e1bb43b886bf07220bf4405825d09a2177c1b781c10ba600fa009c0150002000c4e482f9001e1d242b58469077a026c45a80cb012206ac376880b04ba17642f0886d0c4e16241f8837b0f3d004623481ad0982153c21883771251000600189c905f2003c3a4856b035a005407b803900221bb417e82ff00ba05bc0be834900021bfc359848308b2031c3b8400182fa05e40b7880b0bbe174c2f08589103e17642f88295035a000c4e487490ad61fac24284871172021403882ef0b7a03d40e0825d013600041c784c1017e153c07e8431014a21dc1f082bb002607cc2bc4001872202d423080fd0ee227942688001007f00fc109405d802a0044376880b0bbe174c2f08647103e097417f82fd00720a5400189c905f2003c3a4856b08d20f5407b8079091e21cc41c8065086210fc2a98771118e023417c81ad09821bb4234848509ca01743f34065814a125403289e480bb0e4417f82fd04fe0d1c10282f1025611843b8805d09a2070405a821100c607dc056407980061d2406080790dfd030600187490fd61c1a05fc4c109de153c02c843100b602944f240b582560e44230805d0fea1dc2042c66f0109004617c8015001e00e405a80030e92272405082db01361adc21f884d0b66004441c40b58006272417c800f0e920f5401c80b501420b6407a82f9001e000c3a489c9014200540e088170bc2207c16d86b5002205ca05ac9c90ad606b407b87eb0107120c0418054807300e4007800305f21d2405a809181221b9205ac16f02fa030445c86ff017e0b6c05a40c18fd6059a048c01505f2003c0d684e70121010643885d90c4e1ccc12d89c90d19005602083ed07aa03dc00a808d882a254200ac041001e005406086cd0a2a0be400187490ad611a41de83ed01d61aa40b78095116a0104007801505f20fb406086cd01d61aa404a80cb011a0aa2075c51500061d242b58483035a03dc22c854f018f130402ac05509e103062868041001e005417c82fb0d9e030436b80d500061d242b58469116e025435482db017a114c05a40c181aa000c3a4856b08d2)) (q (ReplayFast.packedGroup 6 0x1eba01ec9c90ad500ee13881c90b3d00561b0835b03260c7a002c82307ce001400a402d805a1bec20889530e1e1cec3c389490a0213fc05d809d10461b9438687010db2021c055851f00160684338825b06ee036406b87250bb217842ef87330e6e1d34306872b09620f0c4e384e9101a26b440140398f021ce4255402d805a1bea019c8d90ac900b620889530e761e1c4a4870f0a0213fc27d80bb0e021b9404e8a0110460f8c1bb86d90e0e021c055845b089e096c238800b071e068425c802d0d8e1f9c1728550805b07043cb828706ce0dac2ec8905136d00ae13980b11431009e292874c803f11cc08c83f70ec6053a00ac01f0029008e29084d30a89007623883f6803709743a5401593a20442008c05109d9001e00380150aae01743bd8531040a00ec00886ed003a097401987870d6e1c0445c80930e8a006c436892f0bb21c6c17c803101a61cdc300878101ce0d2a00ec55700ba1dec07b80ef0dca1adc4e2870080230b645078553089e0c62004c6610961001e02e803b000e004400e80090e19006e12e8745125e1764065873714220aa2004c6ed002a0814013801b0012005410286ed004e006c04b808702fa1c0401582f90aae2724376852504ba0ddc01185050a0614e429d82ab0406012433481e703c6087a00dc17d0e8a1c6c300801b069d009e0198706802301740038557139200cc00a834701ee14f413a8333065e06ac0658011007201fc0cc88b9058e0b040fe8215042e13c444f846902c201642448389076e01bc01685b10b6a189c3228707092e009c222870c804f259c35940118aae272419981db035600cc20483c7036a009c25388950641001e01d804d000e1bb400886e505f600f4021817d0e0d00f638480410e05008e0be856b0ad211a427387750962110432c873d128a16744bc81bd1209004601d80070dda013402e840f0dca00f40048457007a021c3be83eb07960f24011804702ca010c38180d50021011e09a81290939010e17d802a807b013c4e540078076001c026805d00661c1c372803d0013024c35b40078a7a017400a834701ee001c16b8043081e02bc02b800b039a011c435805500120e3c0fe821b04a60cd4324400985ae0734023886b06e211740048635027a138402c405785ae09f4034405588a2248a021c01500ba001c057863705ae001c0e6804710d6077c44e833500b208ec091859b0eb500f60be804f007900ee02e85571392005407b80430f0e080436c80c50075013e06a87008087017400a80430dda013c0198055014e22e437282fb04c60d3c2fe873310921c0202ac6cd0dae1b5417d826302fa1792027c557139203dc20480f08087005448786d88077072c43240398a7a09d419981ab05ae280a008c2fb002100be0e6804280570974292834f0bfa17fc2f887190e7a0ad415b87450e521f042a381a5097a01cc20d80970c21006e17f82fd04ba160c00d8716802f0dac0178038802b007402e8017002a00ec28a8033117203dc100800100561c0435b86c706ee013c36c809303820a243bf85d90bc2177c01886270e6e207c395846b0f0212c407d84ab045e034c26a84dd0f05013e29885150066155c13680c510ca26740f1850b02be047c0d788ef098e12242b3403b803a017400b851501ee080400a82950aae0004386802b0d6e1b1c26d8445009e0314328401d8f0e017200bc01d002a1adc00b86e5009a00ec36c87010126096c2dc404d81ee03bc02e40178aae272429880010dca254437d840900c61c04376801701aa0ddc13188490bd617b42e7860f11e100f612d892e803b1c34363803b007a0074372403d802a1ada00ec4db088a1534341864f0d1216340b78779048a091c255801d0cfe12a40dd837f10b203fa00ac03d002a02cc29880710dda1b1c29880010df6117c2a784d1099e1b6200ac6c7002a136c3864015807a155c02e804d0a0a00ec00a80c310820a3c0db886100a9013601e805d0aae00ec02f80158db20a54386804d038210241e3801500ae218a02fc03d00ba00ec0be80330aae09b40618841133a2864204806d05f20d3c2ff873d00ab219c386404f8db201363868701009e05f402680550f7d01360be8247048a017c02685d90e36189c3008683069e151c49f831b09e60cc202fc17d09ea13dc2a3867d0d12189c302834f127e0cc418d404d85060a0404b81b9120624ec239805f009a151a02fc67d0d121a1c313858d0c8e0fdc07f837d0931013e12e85250a8e206c33e8689048e09142f886050bc604fc3a287290b2e025c045804e807b000401e85310166019436086bf0d7a117c19f854f0dda134417d805f0d86035410c89cb0bce1ccc043864d0bfa01e441686c480f320641b184a8808305f40204065800200f429880b30a8604ac03286df13fe1b3419f854f0dda01d626884ce80cb00f402e833f0dda019417d845f0a62017c38082190bce1c64214406581661b6202fc409078e0f8a02ec0010df500f601e86e4809b148c4b785470a9a13d4220804c80ab17fc3bc881b046a1c64220843509ea1484026c6130506022c03a403d8d8e00ec026803d0e19010606a8010807b05f401e834f0bfe1c6421486d8807b1b6401e8040809b1b1c386804d02fa0d3c2ff873d139a1bb429287c6809b0bec4e686ec808305f43df85ff0e321cf4393872512de) (ReplayFast.packedGroup 6 0x15dc08d8089078a01dc3188712803f0c3c00f857a805700a435b82630df61e1c38080090622017402980670db2212418887870e02179c2f585e90be6173c3488041112607c400c807109fa140427f802b143226643c087ed0189014e004870d0092019c36c404983160b843af80c50087266403040298df61e1c0048347009e1b6400583110ff2179c2f487190d22010c38680290fb6014429a831880871d1404385570e02224c021400b809e1b6438781d900161c340e084db0e5e006a01ac6a3001a1b9401a82cd0dda012437d805d12a61012024c035059a1bb4173870d009e1b6417186c70d460034372825b0a4a136c0e08369009200941eb854a806b1a8c0c68035125a061444c888900a6093c349405380761c3c0c6892d113209443d7815b02c60eb404380530c7a1c04238809880a701e4045808507420ee201ac6a3001a063437d805d016e104417c805b021e04543c386730cee00d41d6404f85be265a01cc6f500a61b940278039106a186c313863d0e0211c431e80a90e0100e601c8835009d00e6387825b013e18942f18039050e070436382e500c61c3401986ec801f003c3874053801a1bd2027c07900fa027c1b4863d0e0220cc04c83770c4211a42e58463011500de12882cb009e185c387832306b500ce30f86830c3606f40e2852504ba1e743a684d309b200da000c0010dea188439586250bc6024c43886e500661bb419b8855036e070426886c70f220b9443c806b1191014617389c10aa214cc29a838e80631954318851b11621bec038840900ca0024052401580620052023c855007a192a012c25d0049000e38780030de9010e038806f00f6021404183eb0f420e7c246805302ba04dc09a82e31311010613183110ffd00f61bb86270e6e23fc05440398072284c1958042807713244d3403986ba028c1b0403787820efc38f4011896a12c411788a909da0044331846f0c0d00a637d802905ce1bd2014c6f50072117c36c8029006d00e637a845f0d8e013437680750aa900de06183e90c6a0f2c4cc859e8063020402a4029818600ec1498097005100b617089bb0c421cac458803910a9003e194803d0ada141429c800f09e100960e08796801b003407487a9005a284c02c400d804a00c420880cb001a06dc01b86fb06ee17744d188b0806f00c401280e50f5e01e4070800d036e28ac4cc83690daa12b4329864f0b121a0c41a86b3008e26f437680510e0500c6012800d036e010401b803102061abc38089d70df501060f6800c806f009405682a70a3500963d48a13005a044c0168411004a01e2016c00d03c200dc44382a8804b1ea4509810d001a00943d48a13008214443de823100da074401686fa80db0abc40e8279019101060f588a6805b021c28887bd005a0f74382402d801a009411886b7087e021c380837708e224a2006c02d0e020104036800d00b31034089402f87ba1bea006c00d00da00dc0f2802e805b010400681d100b20be444381b1010e0f740164059808202ac28882ac808300340ee8058801b01b402080a70f5e0d5c006405981ca0a943c6805880db020403640ad86be25d43d740ab815602b40f7806d05460d7a056c50103ce0ac2055c27904ee26ca053c1ef00da00dc01740a592ce1c02040c24f142501fe040807e811f052c117808e8103221c040804080ff0d6c1ae807f0f5d028e19687ae81430d84035c223043a01ac3e7409d85c6145a027c2cb009e0d6c040831e812f0b7c3ee406185c20a4a022c25d0506176439988e3107621240228417061a01840c04091853212d2046c50f00e6146a00fc169003d00f62ab803c811712843834085893a1c1a041c4a30e0d02060cb870680ff0624383407d832a1c1a03dc4570e0d01e6209870680e7102c3834071881e1c1a037c1910e0d01b650981dd020e1ea2034c25105ba0d6a031c2cb00c5016e0c980dc80932754255403989a206dc3aa40338a6e0b3c024831d102a0d741278572806313fc2848a1303260c944454015859e0052017c88706bd003607282a880170d1c363879105c6269a004c3d5019601b40348411081e1c04351870701a6035406786e50a32164c1bb80390dda1adc0b8800b0e1a00343878329035a1da443c84e70db21b1c4f78008801b164c376837700ca01bc01786270e6e11ac4bd84b5096213dc0e884e905520abc443826d00b61b642bd8783012600341b38796805f0ddc037852b02e217643048641005e15ec01884e900660be4156876904b21b64049800d050d01be295831309d600ca018c031092a0ec43c183c308d604742cc8628806310dc2218782805f00c4434400b8d6e14442c986ed0e0e150c292844500161c3c032877480171ea428887bd0b260ca415687690552141413c81e704661eec005815705ee01ec45e802e807301a438089bd0f4e1f9438682e30db21b1c26d81c1007212ac0e8864b05521dac17c832911261c3a036c6fb019601a4380851b09fe144437280d50d46017449a8297053613fc2808823013a1e0404386d90eba1982034c50f08121dba032c46908e224543804063809e00540c3824c80bf02e4071405d805a1a8a02bc09312390156167801506ba095c18f4051887a1f02027c36106ba095418f404d8a6e0b3c2a94049859e261a023c2cd063a0d62021c24f06b501061b0835d064e))) (q (q (ReplayFast.packedGroup 4 0x24386800113750026004800f801e1bb4002800b01360da4009870d08920f84310861f0e561a0c01b803f0d8d004e04d8001107e0132007c0050016026c00786c706d2004c386800105ca21e4419897100fe0be438083bb0dca19c428780730f59004e22483e10c4a178c0198336801f001404d800e8017001404d83470d6e002c15e86ed002a1b940228012802b0af43768005013a1b1c007c3690049002e15e86ed04ba0014004870d05ce014401d81850e1e0be400589bd0fce1b9400d81c111f2178c380850f0061002e29a89e880131d64002c00f0dca1bec00586ed002e1b6412d878700121a8c208873b00c6005427f86c70e1a001401f81c1010e161a004c00b0dda0af435b86fb002e1b64049800f0dca096c004801900ce0be41ae8165125d006600586ed057a1adc37d80170db2024c00786e5059e0b2c38686c70e4a177c395803e802f17e4164804a801f002c37686fb0a22056400786b680171bec00b86e5001e1adc02789bd00161b64386825d013a0084363400f8f0e1c042888377001a1a8c004801902e2003c31887630b1a1a4402b80fb0db2021c02488650e1a078c47087d70cea1c3a007c51107ee0074234800e802f1bec3c387010012098c01486b70056272400c873b0d460ddc485817102f6075c0ea8017003e) (ReplayFast.packedGroup 3 0x1a8c01a86b700721b64004870d05c2062c3cc805f008500260028001006a1adc22486a3068e00e436c800d0dca18f438083bd06ee0da43da83d9036e186c2fc86270e6e1bb41fa8091004d000600086d9000a013c35b809507aa002438684490016023438083bd111a00bc04c837706d2186c310885f0c4e1cdc2e584d907ea12c4401808f0701002e004870d00021b64002804f0d6e0d1c4dd86210e5622c442a81b709a2136c363879100d20b74050400980021b64002804f0d6e002430d8627005a000436c82e1000a023403f870112ba1b92004c0010db2001402786b7012a00b404688330e010006002800b001e)) (q (ReplayFast.packedGroup 2 0x1bd400180070d461434002873b0df5001600280010dea000c00386a30a1a18f428d870100f20ef41bb8369087a0f6430d86210c3e189c39b803d0b961a0c054851d1006008c0938010800b000437a8003000e1a8c286870d0a62254c31e86fb0e020ef4023836909a200f43b8861b13b100061a380050002) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1647620 : (runProg 6 (evenMask 217) (s1647620,get4 s1647620 0) p1647620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h116 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u36 := (R (R (R Z4110 u56 56) u100 100) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u50 := (R (R (R Z4154 u56 56) u114 114) u120 120)
  have u51 := (R (R (R Z4158 u56 56) u115 115) u120 120)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s1647620 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1072 u69 69),Z2219,Z3616⟩,⟨(R u65 Z428 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2414,Z3875⟩,⟨(R (R Z572 u28 28) u44 44),Z1557,(R u121 Z2938 121),(R (R Z4143 u56 56) u120 120)⟩,⟨Z782,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3328,Z782⟩⟩,⟨⟨(R u65 Z67 65),Z1127,Z2299,Z3712⟩,⟨Z460,(R (R Z1365 u28 28) u59 59),(R Z2486 u128 128),Z3952⟩,⟨(R Z625 u5 5),Z1582,(R u57 Z3110 57),(R Z625 u5 5)⟩,⟨Z811,(R u101 Z1933 101),Z3401,Z811⟩⟩,⟨⟨(R Z270 u5 5),Z1177,Z2343,Z3758⟩,⟨Z484,Z1496,(R u101 Z2729 101),Z4008⟩,⟨(R u7 Z710 7),Z1602,(R u121 Z3150 121),(R u7 Z710 7)⟩,⟨(R u50 Z882 50),(R u57 Z2074 57),Z3446,(R u50 Z882 50)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1245 57),Z2375,Z3792⟩,⟨Z522,Z1539,Z2788,Z4042⟩,⟨(R u71 Z749 71),(R (R Z1658 u92 92) u128 128),(R (R Z3234 u59 59) u64 64),(R u71 Z749 71)⟩,⟨(R u84 Z999 84),(R (R Z2143 u44 44) u58 58),Z3569,(R u84 Z999 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1092,(R u124 Z2252 124),Z3652⟩,⟨Z441,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2430 u103 103),Z3879⟩,⟨Z579,Z1562,(R u121 Z2944 121),Z4151⟩,⟨Z794,(R u101 Z1891 101),Z3337,Z794⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1135 7),(R u101 Z2313 101),Z3718⟩,⟨Z469,(R Z1388 u92 92),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3962⟩,⟨(R Z651 u69 69),Z1586,(R u57 Z3117 57),(R Z651 u69 69)⟩,⟨(R Z833 u49 49),(R u101 Z1938 101),Z3424,(R Z833 u49 49)⟩⟩,⟨⟨Z293,(R (R Z1205 u20 20) u56 56),Z2348,Z3763⟩,⟨Z491,Z1527,(R u101 Z2740 101),Z4015⟩,⟨(R u7 Z722 7),Z1614,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u7 Z722 7)⟩,⟨(R u84 Z892 84),(R u121 Z2096 121),Z3458,(R u84 Z892 84)⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1253 57),Z2382,Z3830⟩,⟨Z529,Z1543,(R u51 Z2817 51),Z4049⟩,⟨Z762,(R u50 (R u36 Z1726 36) 50),(R Z3259 u128 128),Z762⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z2168 u122 122),Z3575,(R u116 (R u84 Z1006 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1101 u30 30),(R u124 Z2265 124),Z3663⟩,⟨Z451,(R Z1339 u122 122),Z2439,Z3883⟩,⟨(R Z596 u92 92),Z1566,(R u124 (R u121 Z3029 121) 124),(R Z596 u92 92)⟩,⟨Z800,Z1905,Z3372,Z800⟩⟩,⟨⟨(R u36 Z159 36),(R u71 Z1163 71),Z2329,Z3724⟩,⟨Z476,(R Z1392 u92 92),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3971⟩,⟨(R Z678 u30 30),Z1591,(R u121 Z3132 121),(R Z678 u30 30)⟩,⟨(R u65 Z849 65),(R u36 Z2022 36),Z3432,(R u65 Z849 65)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u84 Z1219 84),Z2362,Z3780⟩,⟨Z499,Z1531,Z2753,Z4019⟩,⟨(R u71 Z733 71),(R (R Z1630 u30 30) u64 64),(R (R Z3206 u122 122) u128 128),(R u71 Z733 71)⟩,⟨Z917,(R u121 Z2109 121),Z3528,Z917⟩⟩,⟨⟨(R u1 Z389 1),(R u121 Z1270 121),Z2388,Z3840⟩,⟨(R Z540 u67 67),Z1547,(R (R (R Z2855 u103 103) u115 115) u120 120),Z4070⟩,⟨Z771,Z1756,Z3263,Z771⟩,⟨Z1023,(R (R Z2191 u44 44) u59 59),Z3589,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1121,(R u37 Z2281 37),Z3689⟩,⟨Z455,Z1355,(R (R Z2460 u44 44) u64 64),Z3939⟩,⟨Z602,Z1572,(R u124 (R u116 Z3086 116) 124),Z602⟩,⟨Z807,(R u37 Z1912 37),Z3385,Z807⟩⟩,⟨⟨Z247,(R u71 Z1171 71),Z2335,Z3752⟩,⟨Z480,(R Z1471 u30 30),Z2700,Z3978⟩,⟨Z702,Z1597,(R u121 Z3142 121),Z702⟩,⟨Z869,(R (R (R Z2060 u100 100) u103 103) u120 120),Z3437,Z869⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1235,Z2371,Z3786⟩,⟨Z512,Z1535,(R u50 Z2770 50),(R (R Z4030 u56 56) u120 120)⟩,⟨(R u71 Z742 71),(R Z1653 u92 92),Z3225,(R u71 Z742 71)⟩,⟨(R u84 Z944 84),(R (R Z2138 u44 44) u58 58),Z3563,(R u84 Z944 84)⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z1277 121),(R Z2406 u39 39),Z3866⟩,⟨Z551,Z1553,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z4132⟩,⟨Z775,(R u36 Z1819 36),Z3322,Z775⟩,⟨Z1051,Z2197,Z3610,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1075 u69 69),(R Z2220 u99 99),Z3618⟩,⟨(R u65 Z431 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2418,Z3876⟩,⟨Z573,Z1558,(R u121 Z2940 121),Z4145⟩,⟨Z785,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3331,Z785⟩⟩,⟨⟨(R u65 Z68 65),Z1128,(R u101 Z2304 101),Z3713⟩,⟨Z461,Z1378,(R Z2487 u128 128),(R (R Z3956 u56 56) u120 120)⟩,⟨Z628,Z1583,(R u57 Z3111 57),Z628⟩,⟨(R u1 Z814 1),(R u101 Z1934 101),Z3410,(R u1 Z814 1)⟩⟩,⟨⟨Z285,Z1182,Z2344,Z3759⟩,⟨Z485,Z1497,(R u101 Z2732 101),Z4009⟩,⟨(R u7 Z713 7),Z1603,Z3158,(R u7 Z713 7)⟩,⟨(R u50 Z883 50),(R u57 Z2076 57),Z3449,(R u50 Z883 50)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1248 57),Z2376,Z3820⟩,⟨Z523,Z1540,Z2799,Z4043⟩,⟨(R u71 Z751 71),Z1712,(R (R Z3236 u59 59) u64 64),(R u71 Z751 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z2164 u122 122),Z3570,(R u116 (R u84 Z1000 84) 116)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1097 u30 30),(R u124 Z2255 124),Z3653⟩,⟨Z443,(R (R Z1336 u92 92) u122 122),(R Z2432 u103 103),Z3880⟩,⟨Z581,Z1563,(R (R u121 Z2945 121) u122 122),Z4152⟩,⟨Z795,(R u101 Z1892 101),Z3338,Z795⟩⟩,⟨⟨Z87,(R u7 Z1137 7),(R u101 Z2317 101),Z3719⟩,⟨Z470,(R Z1389 u92 92),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3963⟩,⟨Z652,Z1588,(R u57 Z3118 57),Z652⟩,⟨(R u65 Z840 65),(R u101 Z1939 101),Z3425,(R u65 Z840 65)⟩⟩,⟨⟨(R Z296 u69 69),(R u84 Z1209 84),Z2351,Z3775⟩,⟨Z493,Z1528,(R u101 Z2742 101),Z4016⟩,⟨(R u7 Z723 7),(R (R Z1627 u28 28) u30 30),(R (R Z3183 u30 30) u58 58),(R u7 Z723 7)⟩,⟨(R u84 Z901 84),(R u121 Z2100 121),Z3463,(R u84 Z901 84)⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z1254 57),Z2383,Z3833⟩,⟨Z531,Z1544,(R u51 Z2824 51),Z4057⟩,⟨Z764,(R u50 (R u36 Z1728 36) 50),(R Z3260 u128 128),Z764⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z2169 u122 122),Z3577,(R u116 (R u84 Z1009 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1102 u30 30),(R u124 Z2268 124),Z3665⟩,⟨Z452,(R (R Z1340 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3884⟩,⟨(R Z597 u92 92),Z1568,(R u121 Z3037 121),(R Z597 u92 92)⟩,⟨Z801,(R u37 Z1907 37),Z3373,Z801⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1165 71),Z2330,Z3735⟩,⟨Z477,Z1447,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3972⟩,⟨Z699,Z1592,(R u121 Z3136 121),Z699⟩,⟨(R u65 Z856 65),(R u36 Z2029 36),Z3433,(R u65 Z856 65)⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z1220 84),Z2365,Z3782⟩,⟨Z500,Z1532,(R u50 Z2758 50),Z4025⟩,⟨(R u71 Z736 71),(R (R Z1631 u28 28) u64 64),(R (R Z3207 u122 122) u128 128),(R u71 Z736 71)⟩,⟨Z928,(R Z2112 u97 97),Z3531,Z928⟩⟩,⟨⟨(R u1 Z392 1),(R u121 Z1271 121),Z2389,Z3841⟩,⟨(R Z541 u67 67),Z1548,(R u57 Z2924 57),Z4071⟩,⟨Z772,(R (R (R Z1759 u97 97) u100 100) u114 114),Z3317,Z772⟩,⟨Z1028,(R (R Z2193 u44 44) u59 59),Z3591,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1123,(R u37 Z2285 37),Z3707⟩,⟨Z456,Z1358,(R (R Z2461 u44 44) u64 64),Z3941⟩,⟨Z605,Z1579,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z605⟩,⟨Z808,(R u37 Z1913 37),Z3386,Z808⟩⟩,⟨⟨Z259,(R u71 Z1172 71),Z2340,Z3754⟩,⟨Z481,(R Z1472 u30 30),(R u37 Z2703 37),Z3979⟩,⟨Z703,Z1598,(R u121 Z3143 121),Z703⟩,⟨(R u50 Z871 50),Z2064,Z3439,(R u50 Z871 50)⟩⟩,⟨⟨Z334,(R u57 Z1239 57),Z2372,Z3787⟩,⟨(R Z514 u3 3),Z1536,(R u50 Z2771 50),Z4032⟩,⟨(R u71 Z745 71),(R (R Z1654 u92 92) u128 128),Z3231,(R u71 Z745 71)⟩,⟨(R u84 Z945 84),(R (R Z2140 u44 44) u58 58),Z3564,(R u84 Z945 84)⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z1279 121),(R Z2407 u39 39),Z3868⟩,⟨(R (R Z569 u28 28) u44 44),Z1554,(R u121 Z2935 121),(R (R Z4136 u56 56) u120 120)⟩,⟨Z776,(R u36 Z1822 36),Z3323,Z776⟩,⟨Z1054,Z2203,Z3613,Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1076,(R Z2221 u99 99),Z3619⟩,⟨Z436,(R (R Z1312 u28 28) u58 58),Z2420,Z3877⟩,⟨Z576,Z1559,(R u121 Z2941 121),Z4146⟩,⟨Z787,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3333,Z787⟩⟩,⟨⟨(R u65 Z69 65),Z1129,(R u101 Z2310 101),Z3715⟩,⟨Z462,Z1384,(R u121 Z2532 121),Z3958⟩,⟨Z631,Z1584,(R u57 Z3112 57),Z631⟩,⟨(R u1 Z817 1),(R u101 Z1936 101),Z3412,(R u1 Z817 1)⟩⟩,⟨⟨Z287,Z1184,Z2345,Z3760⟩,⟨Z486,Z1498,(R u101 Z2736 101),Z4010⟩,⟨(R u7 Z716 7),Z1604,(R (R Z3179 u58 58) u64 64),(R u7 Z716 7)⟩,⟨(R u50 Z884 50),(R u57 Z2080 57),Z3452,(R u50 Z884 50)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1250 57),Z2377,Z3823⟩,⟨Z525,Z1541,(R (R Z2802 u114 114) u120 120),(R (R Z4046 u56 56) u120 120)⟩,⟨Z758,(R u36 Z1723 36),(R Z3237 u59 59),Z758⟩,⟨(R u84 Z1002 84),(R Z2166 u122 122),Z3572,(R u84 Z1002 84)⟩⟩⟩,⟨⟨⟨Z35,(R Z1098 u30 30),(R u124 Z2259 124),Z3656⟩,⟨Z444,(R (R Z1337 u92 92) u122 122),(R Z2434 u103 103),Z3881⟩,⟨(R Z593 u92 92),Z1564,(R u124 (R u121 Z3026 121) 124),(R (R Z4163 u56 56) u120 120)⟩,⟨Z796,(R u101 Z1901 101),Z3339,Z796⟩⟩,⟨⟨Z141,(R u7 Z1139 7),(R u101 Z2320 101),Z3721⟩,⟨Z472,(R Z1390 u92 92),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3964⟩,⟨Z665,Z1589,(R u57 Z3123 57),Z665⟩,⟨(R u65 Z843 65),(R u101 Z1940 101),Z3427,(R u65 Z843 65)⟩⟩,⟨⟨(R u7 Z304 7),Z1210,Z2353,Z3776⟩,⟨Z496,Z1529,(R u101 Z2745 101),Z4017⟩,⟨(R u7 Z725 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u7 Z725 7)⟩,⟨(R u84 Z902 84),(R u121 Z2102 121),Z3469,(R u84 Z902 84)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1265 121),Z2385,Z3835⟩,⟨Z535,Z1545,(R (R Z2830 u39 39) u56 56),(R (R Z4061 u56 56) u120 120)⟩,⟨Z768,Z1730,(R Z3261 u128 128),Z768⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2170,Z3578,(R u116 (R u84 Z1012 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1104,(R Z2271 u100 100),Z3666⟩,⟨Z453,Z1341,(R Z2457 u44 44),Z3885⟩,⟨(R Z598 u92 92),Z1569,(R u121 Z3038 121),(R Z598 u92 92)⟩,⟨Z803,(R u37 Z1910 37),Z3382,Z803⟩⟩,⟨⟨(R u84 Z181 84),(R u71 Z1167 71),Z2332,Z3739⟩,⟨Z478,(R Z1469 u30 30),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3973⟩,⟨Z700,Z1594,(R u121 Z3137 121),Z700⟩,⟨Z859,(R (R Z2035 u39 39) u56 56),Z3434,Z859⟩⟩,⟨⟨(R u71 Z321 71),Z1222,Z2367,Z3783⟩,⟨Z503,Z1533,(R u50 Z2760 50),Z4026⟩,⟨(R u71 Z739 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3210 u122 122) u128 128),(R u71 Z739 71)⟩,⟨(R u51 Z932 51),Z2117,Z3534,(R u51 Z932 51)⟩⟩,⟨⟨(R u1 Z398 1),(R u121 Z1274 121),Z2392,Z3854⟩,⟨(R Z545 u67 67),Z1550,(R u57 Z2925 57),(R (R Z4075 u56 56) u120 120)⟩,⟨Z773,(R (R (R Z1761 u97 97) u100 100) u114 114),Z3319,Z773⟩,⟨Z1030,(R (R Z2194 u44 44) u59 59),Z3593,Z1030⟩⟩⟩,⟨⟨⟨Z61,Z1124,(R u37 Z2291 37),Z3708⟩,⟨Z457,(R (R Z1363 u28 28) u59 59),(R Z2484 u128 128),Z3942⟩,⟨Z609,Z1580,Z3105,Z609⟩,⟨Z809,(R u37 Z1915 37),Z3388,Z809⟩⟩,⟨⟨Z264,(R u71 Z1174 71),Z2341,Z3756⟩,⟨Z482,Z1494,(R u37 Z2710 37),Z3999⟩,⟨Z704,Z1600,(R u121 Z3144 121),Z704⟩,⟨(R u50 Z873 50),(R u57 Z2067 57),Z3443,(R u50 Z873 50)⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1242 57),Z2373,Z3789⟩,⟨(R Z515 u3 3),Z1537,(R u50 Z2772 50),Z4034⟩,⟨(R u71 Z746 71),(R (R Z1655 u92 92) u128 128),(R (R Z3232 u59 59) u64 64),(R u71 Z746 71)⟩,⟨(R u84 Z948 84),(R (R Z2141 u44 44) u58 58),Z3566,(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z422 65),(R u121 Z1280 121),(R Z2408 u39 39),Z3873⟩,⟨(R (R Z570 u28 28) u44 44),Z1555,(R u121 Z2936 121),Z4138⟩,⟨Z777,(R u36 Z1825 36),Z3324,Z777⟩,⟨Z1058,(R Z2217 u99 99),Z3614,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1088,(R Z2222 u99 99),Z3620⟩,⟨Z440,(R (R Z1313 u30 30) u58 58),Z2427,Z3878⟩,⟨Z577,Z1560,(R u121 Z2942 121),(R (R Z4149 u56 56) u120 120)⟩,⟨Z790,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3335,Z790⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1132 7),(R u101 Z2311 101),Z3716⟩,⟨Z467,Z1386,(R (R (R Z2537 u97 97) u114 114) u115 115),Z3961⟩,⟨Z635,Z1585,(R u57 Z3116 57),Z635⟩,⟨(R u1 Z823 1),(R u101 Z1937 101),Z3413,(R u1 Z823 1)⟩⟩,⟨⟨Z290,Z1196,Z2346,Z3762⟩,⟨Z488,Z1499,(R u101 Z2738 101),(R (R Z4013 u56 56) u120 120)⟩,⟨(R u7 Z719 7),Z1606,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u7 Z719 7)⟩,⟨(R u84 Z891 84),(R u121 Z2093 121),Z3454,(R u84 Z891 84)⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1251 57),Z2379,Z3824⟩,⟨Z526,Z1542,Z2806,Z4048⟩,⟨Z761,(R u50 (R u36 Z1724 36) 50),(R Z3258 u128 128),Z761⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z2167 u122 122),Z3574,(R u116 (R u84 Z1003 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1100 u30 30),(R u124 Z2261 124),Z3658⟩,⟨Z450,(R (R Z1338 u92 92) u122 122),Z2435,Z3882⟩,⟨(R Z595 u92 92),Z1565,(R u124 (R u121 Z3028 121) 124),(R (R Z4164 u56 56) u120 120)⟩,⟨Z798,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3341,Z798⟩⟩,⟨⟨(R u36 Z156 36),(R u7 Z1148 7),Z2325,Z3722⟩,⟨Z473,(R Z1391 u92 92),(R u51 Z2613 51),Z3965⟩,⟨(R Z675 u30 30),Z1590,(R u57 Z3124 57),(R Z675 u30 30)⟩,⟨(R u65 Z847 65),Z2011,Z3430,(R u65 Z847 65)⟩⟩,⟨⟨(R u7 Z314 7),(R u84 Z1213 84),Z2361,Z3778⟩,⟨Z497,Z1530,Z2748,Z4018⟩,⟨Z728,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3205 u122 122) u128 128),Z728⟩,⟨(R u84 Z904 84),(R u121 Z2106 121),Z3477,(R u84 Z904 84)⟩⟩,⟨⟨Z386,(R u121 Z1268 121),Z2386,Z3837⟩,⟨Z538,Z1546,Z2847,Z4063⟩,⟨Z770,(R u50 Z1732 50),(R Z3262 u128 128),Z770⟩,⟨(R (R u84 Z1017 84) u92 92),Z2183,Z3579,(R (R u84 Z1017 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1110,(R u37 Z2278 37),Z3670⟩,⟨Z454,Z1353,(R (R Z2458 u44 44) u64 64),Z3886⟩,⟨Z599,Z1571,(R u121 Z3041 121),Z599⟩,⟨Z804,(R u37 Z1911 37),Z3384,Z804⟩⟩,⟨⟨(R u84 Z184 84),(R u71 Z1169 71),Z2333,Z3746⟩,⟨Z479,(R Z1470 u30 30),(R (R u51 (R Z2620 u49 49) 51) u59 59),(R (R Z3976 u56 56) u120 120)⟩,⟨Z701,Z1595,(R u121 Z3138 121),Z701⟩,⟨Z864,(R (R (R Z2058 u100 100) u103 103) u120 120),Z3436,Z864⟩⟩,⟨⟨(R u71 Z330 71),(R u84 Z1225 84),Z2368,Z3784⟩,⟨Z509,Z1534,Z2762,Z4027⟩,⟨(R u71 Z740 71),Z1634,Z3211,(R u71 Z740 71)⟩,⟨(R u51 Z935 51),Z2124,Z3545,(R u51 Z935 51)⟩⟩,⟨⟨Z410,(R u121 Z1276 121),Z2395,Z3861⟩,⟨Z546,Z1551,(R u57 Z2928 57),Z4077⟩,⟨Z774,(R u51 (R u36 Z1773 36) 51),Z3321,Z774⟩,⟨Z1032,(R (R Z2195 u44 44) u59 59),Z3596,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1125,(R u37 Z2294 37),Z3710⟩,⟨Z459,(R (R Z1364 u28 28) u59 59),(R Z2485 u128 128),Z3943⟩,⟨(R Z621 u5 5),Z1581,(R u57 Z3106 57),(R Z621 u5 5)⟩,⟨Z810,(R u101 Z1932 101),Z3390,Z810⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1175 71),Z2342,Z3757⟩,⟨Z483,Z1495,(R u37 Z2716 37),Z4000⟩,⟨(R u7 Z707 7),Z1601,(R u121 Z3149 121),(R u7 Z707 7)⟩,⟨Z881,(R u57 Z2070 57),Z3445,Z881⟩⟩,⟨⟨(R u7 Z337 7),(R u57 Z1244 57),Z2374,Z3791⟩,⟨(R Z519 u3 3),Z1538,Z2773,Z4041⟩,⟨(R u71 Z748 71),(R (R Z1657 u92 92) u128 128),(R (R Z3233 u59 59) u64 64),(R u71 Z748 71)⟩,⟨(R (R Z969 u67 67) u115 115),(R Z2142 u58 58),Z3568,(R (R Z969 u67 67) u115 115)⟩⟩,⟨⟨(R u65 Z424 65),Z1288,Z2411,Z3874⟩,⟨(R (R Z571 u28 28) u44 44),Z1556,(R u121 Z2937 121),Z4140⟩,⟨Z778,(R u36 Z1831 36),Z3327,Z778⟩,⟨Z1060,(R Z2218 u99 99),Z3615,Z1060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1647620 ok1647620)
