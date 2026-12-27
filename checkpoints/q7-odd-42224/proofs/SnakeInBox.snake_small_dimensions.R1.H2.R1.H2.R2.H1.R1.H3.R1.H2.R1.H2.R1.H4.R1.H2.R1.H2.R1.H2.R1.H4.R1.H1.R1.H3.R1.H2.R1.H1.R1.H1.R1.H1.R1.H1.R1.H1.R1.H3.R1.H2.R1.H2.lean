import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126458065109076) (lf 286725) (lf 286725)) (lf 1053937981860438178) (lf 1744981) (lf 140203706269886)) (node (lf 10805715081) (lf 132503030800529) (lf 14832804045) (lf 3342685)) (node (lf 14832378011) (lf 12685058221) (lf 136904835916005) (lf 126454038577176)) (node (lf 11476983971) (lf 128106595131529) (lf 140203773485231) (lf 138550679928886))) (node (node (node (lf 581639) (lf 131956831289446) (lf 581639) (lf 581639)) (lf 8707709976289488437388) (lf 5503500310) (lf 3162383)) (node (lf 46730922074131) (lf 3557179412) (lf 1843297) (lf 10201653272)) (node (lf 2214846487) (lf 140200551866543) (lf 9150634525732254580904) (lf 126455112319016)) (node (lf 99517413499043) (lf 128657491869900) (lf 1085498367919587504) (lf 12885549120))) (node (node (lf 110512261243017) (lf 8781505959783715651750) (lf 1794139) (lf 3178785)) (node (lf 30238650343447) (lf 12752183446) (lf 1013431976714764448) (lf 13422878792)) (node (lf 53330676293663) (lf 106115624304816) (lf 132507057873125) (lf 126455380754476)) (node (lf 88859811120685952352403462) (lf 14832738445) (lf 8523849851) (lf 16107044931))) (node (node (lf 1433745) (lf 91880723694654925561987088) (lf 68725987057741) (lf 3178821)) (node (lf 119307280507029) (lf 106115557187765) (lf 60480119693382) (lf 16912539772)) (node (lf 15100813465) (lf 125358554316997) (lf 9298226494919463764140) (lf 131953475846196)) (node (lf 468396903785332744) (lf 62128917192721) (lf 16980476124) (lf 15033172047)))) (node (node (node (node (lf 1335431) (lf 139652204838996) (lf 1335431) (lf 1335431)) (lf 59926403964965) (lf 50583239802948) (lf 3187075)) (node (lf 14027071633) (lf 3691421747) (lf 1826911) (lf 3195245)) (node (lf 14832377997) (lf 106115691405495) (lf 132506789404841) (lf 94569274638376)) (node (lf 24741763391523) (lf 8560262138234951729288) (lf 1974385) (lf 109963645616186))) (node (node (node (lf 1630343) (lf 136355548954736) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 123709622493337) (lf 3293455)) (node (lf 46732801155093) (lf 12617949348) (lf 53332622934048) (lf 11543830572)) (node (lf 10805829787) (lf 7084410014100092207262) (lf 16040960235) (lf 139649252048936)) (node (lf 125905692598437) (lf 7315529805) (lf 1085497268139327664) (lf 15302393920))) (node (node (lf 11611021453) (lf 35737416622121) (lf 8255168603) (lf 3326241)) (node (lf 84022336846697872777953286) (lf 1531963) (lf 1892581) (lf 14228185172)) (node (lf 53330676293649) (lf 106115489988768) (lf 130307900350637) (lf 139649520484396)) (node (lf 127005338443943) (lf 778319) (lf 8523833451) (lf 13422420040))) (node (node (lf 927837191354318982) (lf 132503030849709) (lf 12839492372788973043788) (lf 3227975)) (node (lf 720660063086346376) (lf 103916399665325) (lf 1908841) (lf 94568200896536)) (node (lf 106113677861009) (lf 113263121064070) (lf 69826572574823) (lf 102266795671606)) (node (lf 792726454291169416) (lf 132506252353741) (lf 139104060407996) (lf 15435874383)))) (node (node (node (node (lf 4630585349) (lf 136354475212896) (lf 4630585349) (lf 4630585349)) (lf 97318390292621) (lf 121510599237829) (lf 3260675)) (node (lf 1812111379) (lf 3959873587) (lf 6510338079) (lf 3285391)) (node (lf 14832607373) (lf 106115691372719) (lf 132506789388457) (lf 105564391079976)) (node (lf 24741763391493) (lf 876635) (lf 508967238281003056) (lf 123157785346106))) (node (node (node (lf 22541666230281) (lf 139654620758136) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 136904298930377) (lf 3277077)) (node (lf 12147957909) (lf 1499191) (lf 123710025212113) (lf 12214919222)) (node (lf 12819095707) (lf 4362469408) (lf 1941613) (lf 105564659515436)) (node (lf 1368103) (lf 7315496973) (lf 8187953202) (lf 138551351017536))) (node (node (lf 139271) (lf 26941055115281) (lf 14967070875) (lf 3326245)) (node (lf 1253401) (lf 549471593488007194) (lf 1892515) (lf 1867911)) (node (lf 10805829785) (lf 1613893) (lf 132507057823917) (lf 12080144436)) (node (lf 8486285992611741450374) (lf 1827023) (lf 8255135803) (lf 15302459464))) (node (node (lf 3288473609) (lf 106114751766697) (lf 14832853205) (lf 3244363)) (node (lf 972865490711134344) (lf 139100906021037) (lf 66527500755017) (lf 105563317338136)) (node (lf 1335331) (lf 44535120453701) (lf 69826438324271) (lf 12214460470)) (node (lf 1044931881915957384) (lf 132506252353681) (lf 69827176546398) (lf 16643981391)))) (node (node (node (node (lf 1105927) (lf 16107995248) (lf 1105927) (lf 1105927)) (lf 6936768500368374268044) (lf 118761551593620) (lf 3178761)) (node (lf 3422740499) (lf 3959840787) (lf 140202833862875) (lf 3187075)) (node (lf 990895282853200012) (lf 140200686117023) (lf 136905372803273) (lf 13892911144)) (node (lf 10773132750418740527108) (lf 1925325) (lf 132507192074417) (lf 138550948364346))) (node (node (lf 79791760533807327459983364) (lf 16040452267) (lf 1117015867454554312) (lf 3195163)) (node (lf 116560313385109) (lf 3691298838) (lf 123709890896033) (lf 12886007872)) (node (lf 14966841503) (lf 4362469408) (lf 68727060930605) (lf 13892943916)) (node (lf 56628003282983) (lf 14832738501) (lf 2040024) (lf 14227767363))) (node (node (lf 253959) (lf 35737416572945) (lf 68725987057755) (lf 3326251)) (node (lf 17593863946260) (lf 104466222637226) (lf 15638241477) (lf 16107233392)) (node (lf 123705863954585) (lf 11953868503918561476612) (lf 139104127590605) (lf 116560312827956)) (node (lf 22542605918217) (lf 62128917192781) (lf 8389607532) (lf 138551887888456))) (node (node (lf 5436219409) (lf 132504104607917) (lf 139103322218701) (lf 3178833)) (node (lf 1270064574955216914) (lf 139101174472885) (lf 66528037642281) (lf 13892780056)) (node (lf 2886000675) (lf 468418346611163144) (lf 140203907735787) (lf 15302311990)) (node (lf 10994736874783114616866) (lf 6107603027) (lf 140203773386943) (lf 17046683727))))) (node (node (node (node (node (lf 286727) (lf 131955623329876) (lf 286727) (lf 286727)) (lf 1053944579064422562) (lf 51132995624981) (lf 140203706269886)) (node (lf 11879456905) (lf 132504104607889) (lf 16980353237) (lf 3318163)) (node (lf 14832328853) (lf 139100905971885) (lf 128108608659625) (lf 131951596797976)) (node (lf 1368227) (lf 128107668971721) (lf 9372026984762366017742) (lf 139650191573046))) (node (node (node (lf 1122439) (lf 136354877866086) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 6308806678) (lf 3211535)) (node (lf 46732801122323) (lf 29140413874196) (lf 53332690051105) (lf 11274616839)) (node (lf 6375612447) (lf 140200551866527) (lf 1925227) (lf 131952670539816)) (node (lf 125905692565667) (lf 1679437) (lf 8892402629997261095088) (lf 13893107776))) (node (node (lf 756688309946753158) (lf 1450033) (lf 6376104027) (lf 3211553)) (node (lf 3691192343) (lf 12282282134) (lf 1013431976714698912) (lf 1105999)) (node (lf 35736342700049) (lf 106115624304800) (lf 139104396091627) (lf 131952938975276)) (node (lf 100616656707747) (lf 8707854109071898083468) (lf 8389615723) (lf 16643981379))) (node (node (lf 1302663) (lf 91882494582086001678942224) (lf 68725718556749) (lf 3227973)) (node (lf 88520954929289) (lf 106115557187757) (lf 60480119693350) (lf 17046683655)) (node (lf 12953329809) (lf 1630279) (lf 1957999) (lf 136351522422836)) (node (lf 468400752277372936) (lf 101553901283135817486237712) (lf 16980476092) (lf 15034081376)))) (node (node (node (node (lf 1327238) (lf 15302656096) (lf 1327238) (lf 1327238)) (lf 59926672416805) (lf 50583239802900) (lf 3195139)) (node (lf 14027202705) (lf 3959857203) (lf 6510338139) (lf 3309933)) (node (lf 12684796045) (lf 106115691405487) (lf 136904835915945) (lf 98967321215016)) (node (lf 29139809902627) (lf 8560262142083443769480) (lf 62129856946257) (lf 12482895930))) (node (node (node (lf 1122313) (lf 138554572243056) (lf 1122313) (lf 1122313)) (lf 3154468903) (lf 136903762026697) (lf 3326223)) (node (lf 46732801122309) (lf 12617949332) (lf 53332622835744) (lf 12080021511)) (node (lf 10805829783) (lf 9371810785588751483038) (lf 1941739) (lf 98967589650476)) (node (lf 125906229469349) (lf 6241755205) (lf 1007699) (lf 126456722931776))) (node (node (lf 13758505101) (lf 62125695688745) (lf 6376087579) (lf 3178789)) (node (lf 100615985504407) (lf 67074169126954) (lf 1925349) (lf 15033171975)) (node (lf 10625612834976808763408) (lf 565315) (lf 139104127639725) (lf 100067638165556)) (node (lf 127005875314855) (lf 909391) (lf 8523833435) (lf 13893173320))) (node (node (lf 1187857) (lf 106114751783081) (lf 139103322218715) (lf 3342663)) (node (lf 7969714099905612644488) (lf 12685107381) (lf 66528037642343) (lf 98966247473176)) (node (lf 123705863905425) (lf 1035941177416278150) (lf 62129856897071) (lf 105565330604086)) (node (lf 1044931881915957412) (lf 132506252353737) (lf 139104060407996) (lf 15436734566)))) (node (node (node (node (lf 2483200005) (lf 138553498501216) (lf 2483200005) (lf 2483200005)) (lf 95119232770189) (lf 120960776315076) (lf 3285391)) (node (lf 3422724115) (lf 3691405347) (lf 69825498701855) (lf 3309935)) (node (lf 846764701211852940) (lf 106115691372703) (lf 136904835899593) (lf 11274838056)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 508967238012370992) (lf 15302344762))) (node (node (node (lf 40134926016521) (lf 139654889193596) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 123709622395033) (lf 3211543)) (node (lf 14295441557) (lf 3691397158) (lf 123710025212065) (lf 12482723847)) (node (lf 14966579355) (lf 532528) (lf 68727060930667) (lf 11543273516)) (node (lf 25841275035683) (lf 14027432133) (lf 2039929) (lf 139650862661696))) (node (node (lf 253969) (lf 62125695672361) (lf 122060556427418) (lf 3211559)) (node (lf 18143619768341) (lf 549471593488007194) (lf 1925283) (lf 15435874311)) (node (lf 12953329823) (lf 46734412161093) (lf 139104396091597) (lf 109963242962996)) (node (lf 8486322024707295297670) (lf 1958095) (lf 114248139091603012690067514) (lf 126457259802696))) (node (node (lf 5435957257) (lf 97318390276241) (lf 16980353243) (lf 3260747)) (node (lf 972865490711117960) (lf 16980091067) (lf 66527500754985) (lf 10201096216)) (node (lf 2617548835) (lf 57729259987013) (lf 69826438291503) (lf 13893025846)) (node (lf 1044931881915941000) (lf 8265082710607389065360) (lf 8523825262) (lf 16644694136)))) (node (node (node (node (lf 73735) (lf 16644866168) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 6375923735) (lf 3211529)) (node (lf 3025491222364862709779) (lf 1482805) (lf 140202833862815) (lf 3195259)) (node (lf 990895282450497676) (lf 105015911309487) (lf 136905372803241) (lf 116559507521576)) (node (lf 95119098552483) (lf 1794255) (lf 132507191877809) (lf 139650460008506))) (node (node (lf 92919001391241) (lf 12819226791) (lf 1008925627771322520) (lf 3244315)) (node (lf 1237015) (lf 105015642742935) (lf 123709622460577) (lf 548871)) (node (lf 1318945) (lf 106115691421873) (lf 68726792233005) (lf 116559775957036)) (node (lf 56628540153895) (lf 15906480325) (lf 16712007896) (lf 15033172035))) (node (node (lf 9961593105864873607174) (lf 62126769446953) (lf 68725718605909) (lf 3178801)) (node (lf 13745371906056) (lf 104466222637210) (lf 1062977070777794724) (lf 16643981319)) (node (lf 123708011454623) (lf 125908377215173) (lf 139104127590573) (lf 123157382692916)) (node (lf 26940786663433) (lf 53331750395921) (lf 8389607516) (lf 139651399532616))) (node (node (lf 10805715085) (lf 132503030833297) (lf 15101305037) (lf 3178845)) (node (lf 12550660251) (lf 12953559213) (lf 62129453998121) (lf 116558433779736)) (node (lf 11208532131) (lf 468418346611146760) (lf 140203907735783) (lf 126456051843126)) (node (lf 102816082665643) (lf 5704933395) (lf 17114710238) (lf 17047347326))))) (node (node (node (node (node (lf 286739) (lf 136353669906516) (lf 286739) (lf 286739)) (lf 1417261) (lf 46734814781461) (lf 140203706269886)) (node (lf 14026940553) (lf 8855234388183685070992) (lf 16980353229) (lf 3342687)) (node (lf 14832328845) (lf 16980091061) (lf 136905372803303) (lf 138548666662936)) (node (lf 1400995) (lf 8560262142083443769540) (lf 8855513644349823500462) (lf 105565599039546))) (node (node (node (lf 1237127) (lf 138553901154406) (lf 1237127) (lf 1237127)) (lf 3288719403) (lf 123709622493385) (lf 3244303)) (node (lf 29138736029701) (lf 3557064724) (lf 53332689952801) (lf 11275395112)) (node (lf 2080595991) (lf 140200551833775) (lf 7449976939) (lf 136350717116456)) (node (lf 125906229436579) (lf 5436448837) (lf 1085498367919390896) (lf 116561118134336))) (node (node (lf 900812294115631238) (lf 26941189365801) (lf 6241869907) (lf 3244321)) (node (lf 3691175955) (lf 104465886920854) (lf 1013431976446263456) (lf 1695879)) (node (lf 53328528744465) (lf 869299194305052832) (lf 132507057873069) (lf 136350985551916)) (node (lf 127004935774371) (lf 663631) (lf 8389615707) (lf 16912449603))) (node (node (lf 1433735) (lf 97318524526761) (lf 12839366271999406669900) (lf 3342661)) (node (lf 119307280507017) (lf 12953559227) (lf 57181517430822) (lf 17046757502)) (node (lf 15100813457) (lf 6912811079) (lf 62129856929895) (lf 138550545711156)) (node (lf 468400752277356552) (lf 101553901350691461298487312) (lf 16980345020) (lf 1867855)))) (node (node (node (node (lf 1409359877) (lf 126458870415456) (lf 1409359877) (lf 1409359877)) (lf 216197523944275980) (lf 46734747664404) (lf 3227907)) (node (lf 7674638256168252833928) (lf 3557187619) (lf 69825498701915) (lf 3211631)) (node (lf 14832279693) (lf 106115691405471) (lf 136905372803301) (lf 100066832859176)) (node (lf 29140078338083) (lf 876623) (lf 62129856946225) (lf 13893058618))) (node (node (node (lf 22541666164741) (lf 139654083887216) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 119311307448473) (lf 3178773)) (node (lf 10182981044251920580612) (lf 12148048020) (lf 53332488618016) (lf 12080701492)) (node (lf 12819112095) (lf 9371806279240076607646) (lf 15906726059) (lf 100067101294636)) (node (lf 125906229502117) (lf 7315497029) (lf 1007667) (lf 131954281152576))) (node (node (lf 13758734477) (lf 62126769446959) (lf 14967087323) (lf 3227941)) (node (lf 86871620378758) (lf 67074169126938) (lf 1876131) (lf 15033491552)) (node (lf 10625756950164884619280) (lf 581699) (lf 139104396091621) (lf 102266661453876)) (node (lf 127005875364007) (lf 1712335) (lf 8523833403) (lf 116561655005256))) (node (node (lf 2214731789) (lf 132503030849705) (lf 15101305051) (lf 3162443)) (node (lf 972865490711134356) (lf 139100906021045) (lf 62129454243913) (lf 100065759117336)) (node (lf 123708011454617) (lf 126457663250566) (lf 69826572574767) (lf 12214362166)) (node (lf 8560081976655523119240) (lf 123709085524113) (lf 2089087) (lf 16107044943)))) (node (node (node (node (lf 4630683653) (lf 139653010145376) (lf 4630683653) (lf 4630683653)) (lf 130303739125901) (lf 990910679573102740) (lf 3326211)) (node (lf 5570207763) (lf 3691405331) (lf 8523603999) (lf 3342703)) (node (lf 990879889287708812) (lf 140200686117047) (lf 136904835899561) (lf 109962437656616)) (node (lf 29140078338053) (lf 1695949) (lf 508966138500743216) (lf 126456320278586))) (node (node (lf 40134926082057) (lf 11745452199) (lf 136904298930329) (lf 3227927)) (node (lf 117110136316053) (lf 3691397142) (lf 123710025179345) (lf 12483354682)) (node (lf 12819095703) (lf 532512) (lf 68726792478765) (lf 109962706092076)) (node (lf 30239321546787) (lf 14832771277) (lf 16712007896) (lf 13422362691))) (node (node (lf 385041) (lf 35737416605713) (lf 1810525) (lf 3309863)) (node (lf 18143619768329) (lf 105015911211163) (lf 128658297356450) (lf 15436144742)) (node (lf 15100813471) (lf 46734143692805) (lf 139104396091565) (lf 12080242740)) (node (lf 1384489) (lf 1712209) (lf 2072701) (lf 131954818023496))) (node (node (lf 3288604689) (lf 132503030833321) (lf 139103322218709) (lf 3293515)) (node (lf 1269787) (lf 106115557138605) (lf 57731273269289) (lf 109961363914776)) (node (lf 2885984291) (lf 468418346611163204) (lf 110620845065368920025317422) (lf 116560447045686)) (node (lf 32438613270563) (lf 8855378520966094717072) (lf 8523825246) (lf 16912449615)))) (node (node (node (node (lf 188423) (lf 16913301628) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 6308905030) (lf 3178765)) (node (lf 1220629) (lf 29140480991253) (lf 1008928926708908190) (lf 3219847)) (node (lf 990895282853150860) (lf 105015911309471) (lf 132506789159081) (lf 123156577386536)) (node (lf 99517145063587) (lf 1925327) (lf 132506789224625) (lf 12885450816))) (node (node (lf 110511187435657) (lf 16040452263) (lf 1117015867454554264) (lf 3277083)) (node (lf 30238247673875) (lf 104465886920854) (lf 1013431976714764496) (lf 1105987)) (node (lf 35736342749209) (lf 106115557105825) (lf 13429734148749316948012) (lf 123156845821996)) (node (lf 56628540203047) (lf 13758931085) (lf 16712007896) (lf 1867843))) (node (node (lf 1187975) (lf 62125695639569) (lf 53332555767885) (lf 3260721)) (node (lf 17593863946248) (lf 855787295844155546) (lf 1892455) (lf 16644104312)) (node (lf 10805780625) (lf 116561924391109) (lf 130307497500845) (lf 15302295604)) (node (lf 26940786647049) (lf 62128917192777) (lf 68727664902236) (lf 14227767375))) (node (node (lf 11879456909) (lf 106114751733905) (lf 16980386013) (lf 3195229)) (node (lf 14698373275) (lf 139101174472877) (lf 66527500509225) (lf 123155503644696)) (node (lf 11476967587) (lf 119311039013063) (lf 132507192058031) (lf 131953610063926)) (node (lf 102815948431523) (lf 745555) (lf 17114710206) (lf 123159530176596))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055131685) (lf 51132995510293) (lf 3162371)) (node (lf 11879587985) (lf 8855301943827497287824) (lf 9298167940976811344076) (lf 3178861)) (node (lf 14832378005) (lf 16980091053) (lf 132506789404873) (lf 139648178307096)) (node (lf 1351717) (lf 7969930299079227113608) (lf 9372022478413690945710) (lf 12482797626))) (node (node (node (lf 1368199) (lf 139653412798566) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 136904298930389) (lf 3260687)) (node (lf 46730922074117) (lf 103366241058964) (lf 53332622934096) (lf 11543085063)) (node (lf 6375596055) (lf 140200551833759) (lf 7315742763) (lf 138549740404776)) (node (lf 99517413531813) (lf 6241787981) (lf 1085498367650955440) (lf 123158187999296))) (node (node (lf 1207006482650996740) (lf 35737416622125) (lf 6241869851) (lf 3277089)) (node (lf 3691241495) (lf 104465886920854) (lf 1013430876934635680) (lf 14227767303)) (node (lf 53330676293657) (lf 106115624206496) (lf 139104127639781) (lf 138550008840236)) (node (lf 100617059377319) (lf 647239) (lf 8389615675) (lf 17046683715))) (node (node (lf 1433759) (lf 106114751783085) (lf 12839492374438441861196) (lf 3211591)) (node (lf 119307817394325) (lf 139101174472891) (lf 1071984270166769830) (lf 92369177608216)) (node (lf 15101075617) (lf 98531217785703672605851654) (lf 69826572574827) (lf 139650057355316)) (node (lf 97318121824393) (lf 123709085556937) (lf 139104060407996) (lf 1867983)))) (node (node (node (node (lf 2483101701) (lf 131956428636256) (lf 2483101701) (lf 2483101701)) (lf 486415151055323172) (lf 50583239688212) (lf 3252619)) (node (lf 1543675923) (lf 3557187603) (lf 8523620447) (lf 3244399)) (node (lf 14832607381) (lf 140200686117051) (lf 132506789388489) (lf 102265856147496)) (node (lf 29140078370853) (lf 876611) (lf 508967238281003088) (lf 116560715481146))) (node (node (node (lf 40134925950981) (lf 138555109113976) (lf 40134925950981) (lf 40134925950981)) (lf 11879702699) (lf 136903762026649) (lf 3227925)) (node (lf 10182981059645083369476) (lf 103366241058964) (lf 123710025212121) (lf 12214255623)) (node (lf 10671579287) (lf 1581121) (lf 16040943787) (lf 102266124582956)) (node (lf 1026919682631049378) (lf 7315628109) (lf 679987) (lf 136352327729216))) (node (node (lf 112161729937549) (lf 35737416605737) (lf 14832853147) (lf 3309861)) (node (lf 100066162565254) (lf 67074169061402) (lf 1925351) (lf 1867783)) (node (lf 10625756967207516225552) (lf 680003) (lf 132507057823949) (lf 105565196386356)) (node (lf 6715398561535624495238) (lf 1695943) (lf 8255266875) (lf 123158724870216))) (node (node (lf 2214731785) (lf 132504104607919) (lf 139103053766869) (lf 3195211)) (node (lf 972861642219094152) (lf 12685107373) (lf 62129454243881) (lf 102264782405656)) (node (lf 123708011454609) (lf 1646665) (lf 69826438324327) (lf 109963377180726)) (node (lf 1044928033423917192) (lf 132505178546321) (lf 69827243663455) (lf 16107823216)))) (node (node (node (node (lf 4630814725) (lf 15436906598) (lf 4630814725) (lf 4630814725)) (lf 97318390243469) (lf 120960776315028) (lf 3350935)) (node (lf 1812127763) (lf 3959840803) (lf 105785658228184424664121374) (lf 3252619)) (node (lf 990895282853200020) (lf 140200686117039) (lf 128108474212521) (lf 11274936360)) (node (lf 10773096719422698307588) (lf 1794253) (lf 132507192107217) (lf 131953878499386))) (node (node (lf 79790579942186610048679940) (lf 12819226795) (lf 136903761928345) (lf 3277079)) (node (lf 14295670933) (lf 30239925518358) (lf 123709890961617) (lf 12885426183)) (node (lf 14966579351) (lf 4362469408) (lf 68727060930637) (lf 11543371820)) (node (lf 30239724216359) (lf 14027432077) (lf 2040040) (lf 1695811))) (node (node (lf 647185) (lf 62126769446957) (lf 53332555817045) (lf 3309867)) (node (lf 18143619751945) (lf 855787295844155546) (lf 15906709733) (lf 16107044871)) (node (lf 106113677910169) (lf 11953832472922519257092) (lf 132507057627309) (lf 13893009460)) (node (lf 26940786663461) (lf 53331750395977) (lf 68727664902236) (lf 136352864600136))) (node (node (lf 5436088337) (lf 106114751766673) (lf 15101305045) (lf 3342667)) (node (lf 50031738707987) (lf 12953559221) (lf 66528037642313) (lf 10201194520)) (node (lf 3422855203) (lf 468414498119122952) (lf 132507192090855) (lf 123157516910646)) (node (lf 58827831861283) (lf 696403) (lf 8523726942) (lf 16913129596)))) (node (node (node (node (lf 319495) (lf 17047519358) (lf 319495) (lf 319495)) (lf 8707709974640019669132) (lf 6308904982) (lf 3326221)) (node (lf 29138736029715) (lf 3557179428) (lf 1144036915530023070) (lf 10200743943)) (node (lf 2214846491) (lf 140200551866551) (lf 136904835670185) (lf 15302197288)) (node (lf 125905424130211) (lf 1925339) (lf 1085498367919587536) (lf 109964048269376))) (node (node (lf 110512261177481) (lf 16040583343) (lf 1117012018828214424) (lf 3326235)) (node (lf 1677910035) (lf 12752183462) (lf 8302034753247350751392) (lf 13422362631)) (node (lf 53328528793625) (lf 869299194305052832) (lf 13429788191944845393964) (lf 15302230060)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 16712007896) (lf 15435874371))) (node (node (lf 1302673) (lf 62126769446929) (lf 68725987057749) (lf 3350935)) (node (lf 17593863929864) (lf 103366643761306) (lf 61029808136231) (lf 16912449543)) (node (lf 12953329817) (lf 125358017413317) (lf 139104127393965) (lf 126455917625396)) (node (lf 468400752277372964) (lf 53331750363153) (lf 8389492828) (lf 14228774996))) (node (node (lf 14026940557) (lf 132504104607913) (lf 139103053717709) (lf 3277149)) (node (lf 119859250970779) (lf 16980123837) (lf 132506789404901) (lf 15302066200)) (node (lf 1351843) (lf 119311039013061) (lf 140203907735727) (lf 136351656640566)) (node (lf 129205167038635) (lf 679955) (lf 17114579134) (lf 15302557780))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28341504a3b89921eaa51cc99b054114be26484cb0b0d08062978200946f066c0fe821889170a0401f81f087fb0ff4245841c946b0acc2d685d6946717042fa4a318092057408e4a2f8b8a170c1c94a2d8d32181c00346638d2e198a515c0cf01e128a622f859507ba0e944db45bf8a3616fa456c8ad00b5289e33b8392944b0ba41574a238a62177a510c289056d287e372886d103d0f7e1ef8378921b0b0c160823b121924ae372892a943b17142e1885694370bdc1534a198152037a50bc45f0815233e28c88ce942b16ac2054a13818202f44334a1186020aa2507c2a3141b16bc2054a0b8a2a207a455c1c31155282607d82d6940f09dc1338068940b106c1bc46238c46016a501c0b70555280609980fe93ff030c15a49fd87ee102a4fdc1ad055d27e61ee84ac93ef19c41c949f5828e03624f9c03501bd27c621a85b893df02a420649ed81c607a24f5c51d0b5127a60e182be93cf06440f246738cfe184e1c986130ce52796026822093c706dc159412f825e03fa4f0c03501b5277e17881ff043d2776145887c93b706ec15949d98a7221524ebc50303d5275600e801f056d274e05482a493a30c2416d452d877e14b41d049cf8bb617641d784590a6a0e4a4e6c16904fa0d1a4e5c08700d118b600380ad0c0e1a6431649c98346002a4e3c57b0b4e27164dd83190936180a4e1c5790a86167a4e0c13b066926fe0c3829e84db09b403449bd89a2002a4ddc28304de01a24dcc553074126de2eb85ab0b8a170c2058409072602ac4dac3570cda1a6433046098c1219b41c949b38ad2123c2fb49b18d3a182a4d7c5c10bb126b6038806f066d26ae1fb841e935302a44d3c2a10b5e10324d2c5cd0595268e2d685f49343057c0b087a6933f10cc4ba499d83fa0b624cdc5ad0bb526664c38069132f03ec18e82da930f07ec4c3499583f625ea4c9c5310bd1264616b8153131f07ec034498d8cde0e4a4c5c1ab0dfd26260d582ae930f0c6c16c49858a6217824c1c49b0bfd26060d582ac92ff0c14155497d86420c8c034497b81f601a24bcc1fd05bd25de059893c92eb05840754973863a0b0230bc6170ced2456185891492e3123c2fa496f91060b624b6c88305bd08de16d82df025a08da4b5c26500d125a605882aa92cf120c4b2c2f30bc9258e444806892c307ec4afc32105b125760e3895b86360af24acc5171035255e28c85b492ab11f42f2495383fa0b724a8c47d129f0c142f2494d8a3e233a1f3c3e7098d252e241894985fe17924a2c51d1289251e18b831900d125160f8817b03e5250e22f84ac92830bcc16d493f863e0b0249ec483082d134e26983a0846f08dc03441ef833e07ba49dc2fd0bc924e638f84c90e410d861dc8360926f068415745eb8aaa17aa49ac8f10dfd24ce0d3827503e5216e2f084cb10b50eee1dd83b90bc1235e0d388d6926315342f0492f8ab61782496c57b0bf924ae42182ac9253171c2ed492783e2009c42181f2924b0c54160492383e222c40f94921885616ea48fc5170f51247635c886d0f51246e14482a292330c542fe49178386002a48ac30d00d1244e013800a920f071c483491183860af2487c231121b04b4034490b801624260e182c2920f0c4415e49058d5221b439f490384d601a2480c75d0d5a21b20d7c1f303e205ec0d748ff833a0aa247ec291056523ee21b88f98a3e16ea1d9c38b07120ecc1b048f787ee103247ac55104f20fac2d448f38aaa178a478c4c90e0123be19182da91db13243af46398d3a18e2475c6d9001523a636e800a91cf239c13882750f59239e398827f0e852396356800a91c7156c2f148e18352145c0f648df8d52002a46ec19b0015236e37f86a110d9236617a82a891af0c0c15448d58ab617a2469c4370b7d23461f5838a919f10c42dd48cd8a2616fa465c437085a2012464c6c90fbe01a2463c6b90015231635a800a91871ea40b6880a91830be42f248bf886605b407848bd8e2205b438e48bb8a2e06ac0f748918a8e224245cc5010b6922de28a85be916b0ee41af48b382fe0aa2458c17b001515ae2b58565115f016c1c988ad8c461a7433748ab857e0b0c09a80cc915311dc20b48a78a1a16d2452c4830bc9228e2a685e2914314342db489f8a0216da44ec42f0b75226e0d682a8913321ac156489781ea0b3244ac0fd08a5224e24485f0912315641d0488f88f6223623683a091170c540e9488981f60b6a443c0b7055d221610c888383fa002a440c049044118ae02d86170c5521fe191804900d121f60c7829e90f70124046487980761bd243bc5310bb9074e18c827f00d200ec0e9487587ee16c2101c28b054105f6110821d02fa080a439c1470669219643285b690e310bc2dc486f87e2130a436c4cd001521ae0d2800a90d3146c2db4867800e016c305869d0c45219628687d090c7001c307c60f0c192186145829e90bf0a2414f485d85120a8242dc46b08f20e8242cc09d055d215e00383930c1a1a5c33841d383e207cc0bd81d290ab171c2ec485387e20a042d34851800e185c30a484f80ea196e02d82630c421a6432d484d834e0aa2425c2ef05aa0872424c16502aa01a2423c2fb02ce0d12422c57f0bf9210e0ce800a908314240e581f0907f11cc24283a0907b06f42b584e29077031c2488839883e16bc15a483786b6104a41ac2570665) (ReplayFast.packedGroup 6 0x2a2e4e4822095132654081895392a6002a4cac39b132a0efc2434a8792521da43878795150b0a244ed4a7b880217541ca8455125229ea541c5d5080227140af827914f20bec1ca8455125229ec1a248758b820a2443a4995872a0e6c24383c10226265410e439b889e0b6a1cac3950736121a53dca7b061e1ad44a34a7b94f62a0448a86e5091e1b32540c791091e1e6a53cc3ef10f5271653c89c494ff09e453ec2fb069129ee51986e5122a1e6a4e2c9c514e61d224e2ca791389267e0128023133e1a824e2c3eb0e721aa4236888f0af2271439c8a6f0a1e1cfa53cc27914a30bec0b38348947f15e42a285a492f70bec18781ff108e0b74133827712f5240e4a3806904ce0d12332c3eb12050ee61fb840887470ee4388876b0cca02a4378809d074610cc0b080ed12db02ec4b0c2890569247e17788ef83fe0b621d1c665013a043c39886b90f461e843ce836f08aa10042ea87a712521e14177891f136e175c1d185ab0b82121c20487b3089e0e94256813b022601244b088ef00d1247e332879d0d6e0dbc22a8a4f1127028c055818b0c2a296a332c79d0d6e0dbc22a891b0316064c207840b0b560fec2eb8615800e0eb430a83570cbe19921dcc91f07711c1e1a884da87731dac1dc885d01521bc40208706820b041416f470785120274528899e8773115449487850e0e043c39885d50f52100417781a909b60ee4243844f0d7225b2383c53108aa177a087ca3f021e224c383845514ef290c3d9470788aa290c3834a7589921c7a539c455148529c63bc84c90ef522f636a800a8e0f11543838a710f062934394815f08aa09fc494879b061222f2538c28914b60d4440f85df10fa0a7c2988729030e144426d4a6f8b4e16a41df85290741224e08784551126290c4164a6d90422986264881894b313ac27b87d29127115452c467789921bfa2a0c0bb083d12ce26487a887e7158c449411186260c44034410f88aa044408783f30966297c52c8722896729643be43f387e619dc0878111147e15041f584b3053e0a2414586ed0ee61ac43b4816d08660c3c262849b137622f6172834489670fac250818f14ba1c6437388bd0a1e10cc25984c50b4e16a42268a608a8315042648a5d10be1de252ec18f0e3d288e013802909cd15062d98a5d0a82148453682890dda05b45114a6d90fa1c64535c4cb111d288e3b986b10e1a27743b4830f05ca0b6c1a280fb1375150622a85410b5a0a2414585dd0ed214c4187859f0962180a2a0c87d0e321a94447871f0a82167c1f884b11445297e144887c94bb0f4c2bc888e945728ac27e84f10e4128ae38a84f30fa5288e4a3860289731a9427e86c0896705b421984c5093626ec01180290715043e08883f30972043c38884b3063e27743c2490389d213cc2cf857b0f5512ce1f984b9021e11542ff85fd089a297c3d184b28ac30f4c1e88602821f0c540b68343068e17fc2fe84b1095e08cc2b08083021e03ca25cc3f3147e1bc418a85ff0df211542268a590e0617f4259c57908f60e82088c3f3147e044425c86f10d421be418a85ff0966126c1a3888d84fa240a25cc4b902da0c544e6834704d617fc25884af0ac112e635c87a308aa297c25c84b302d628aa25cc7a30d72288c22a84b9096e12bc515828114d20f0444685fa9457273c2ff4a238076273c48b82be939f0c941938068897303cc1cec09d13f9074e51d87a88223074c1f98a3f08aa044452e84b1096e12e422a8a5f073a273c02f803b1455273e1e689ce8223074c51f845514ba074c1f9845514be05b4088827d04d615842578a23139e29643f74a23804a008c3588a1d81d21f8e04e885c8ac313141e8849b00d20e76012802301e1044622a816d068e0d24187811114d21f8c494878c83a70fcc51f82050baa19dc13f8a1d144605b41a4847b022229a43f183d3073a16940e9856094d300ec0464a23943a09fc37c8a230b52169c1df888d8af22232530c3bf0af20e82511c5110dfd287613f83cd07e212e425887e30d42273e4a385fe8fc70d1c1a48317063201a40878a668cef0fcc3d1847b08da0e842a7c4cb0f510fce51f84550fc6293450e8a6107e61c442888a4f14b6061c1a88a2309b50fce2ea840108aa29341f9854f03a6293435187170e2628e452780ab0146063400386150cbe19dc4e785df0a7628ba0e9c27f0692043c0e98a67804a299601180e883a709fc2888a63068e0c5418b84c903a5298e1e983cd0b4d153e373827f14c60c3c2a74a63868a0b942a7c9290ddd0fce0b1815302be1b9c35086f904fe01a41f983170afe153c243844d0c01298650e8a3f0f521bfc22a8a4d02be24a438f879304fe0c3c1a34405880a16c252fca590f5929763818a598a72177a50ec45514b206340ca85db0bbe28e429d853901461fb43e086d71439296e2ed85ab0811296622a8a4e94af0fdc2104a558a722062529c03b1245293e4cd829e949b266c43e47e3947e1e9c3f186fc87e701a42bf85a10b4a143c1da83f28fc71f8c38e8a4f02be0d0c1728a4c949f0c3c526c9dd0f211f8e0af87e30d9a29343bb8289149e0c5c18c806904fa00ec1a4810f01d2294605d82b4949f057c22a834305ca24a43c84a4d862a2734525c2bf038e01a4524c0cb0581291e4068a458992202a521c5c10bb5290635a8068947f115451ec0a9141b)) (q (ReplayFast.packedGroup 6 0x1a405d8a648213040c08784550d6e1e743d086b90ed61e7c3d389290f0a042437880a91236285c20787a9030e16ac1fc835106a60d542eb853109b613a410d8243027e1c4401a89e1031628640f18145036e284a09fc4e90f421e7435b88e70a0627e429987ab027e05141c9883d115904263d3845512521e1414485d508020e5406881090f5a13dc1ee89f9094e04ec09187a909120ed412185930ac60c8c33686030c1919b638887a10d6e08c41598287036e01ac02d814b0c83188434c864086470bbc35c826504e601a44a983230c1b1ecc2b48a3a876b100422a89290f0a0bbc35c810d076a272410d43b58baa0bbc35c839508aa14c41df85d7090e1704227839b0f66044c190887e84370bbc441821a82130a2408785890212239c38887a913b628ea084c5890baa10043d3845512521e1417782890d721e843ce86b7072a043c08683b50e221ea42a881090e0e16ac2e18a17081202ac0518353145e19c433686970d32183434380070a7a06d451a410985de0422383c55105de1ae41ca8707132a012454547078aa21c1c4ed84ff0f550ed6200845512521e14177810d03ba0ed42d5840906a21ea42a8884b8352136a1dac5d505de1ae41ca84550bae14c41da8109821205740a8898f04390ed617786b9072a1c1c4ca839b0076121c1da887a8e0f0bbc35c83a306460c84034804907db212c08943a38f6617cc2b185a083bb14443d44103821e11541b783a30e0e077408183ed0e661cdc39c87430dd202a44478523141e102c20785ab07f2005c4a185d687db1154376845514a21be41f6888f09961b421f6c4550df218041f646f9947a1be2300c27704ce0bec034891501f60b740ff888e880b283c0ff840b030e086c2d58876865b018402f832c87db0a2449489ff0ddd040e081873f0e7229aa081c4550e0e057c21983ed04e2224c13b8267048622fc0818a9f0866057c22a89290f2e1c3c35a84f900d210143cd849b098a18044cfc3d50ac6164a202c5c10809040e1f6827104ce09dc45f82fb01a2040c55248bf8866057c45f8893122a115444784cf150d22fe0128023117d040e4cf888f020607fc16e4a2994861fea423c4cb0f251016144840487db0fb44234405877210144fe43ed8e0e0fb24dbc4c9150d0fb606882fb07da04344cf43ed88aa24a41f6843302be224c4a389150f2e1e6c2e085f30ad226d6541879491270f441e684c487db057c1f6803d10f5077608783a30e0e0dbc22a889303ba1ccc39b872d0e861ba4054891b0816103c2d583f9002e175c29989438a6e26d41c946ed8dda18560548a3883bb1754200839506de115453d8a950c2a054c0ee824304e2099c514806883bb18540838109027629ec54a836f08aa250c3508aa30d4a02a450c8a2903ba283a4a1ca7b08aa24a42ea840105f6040437787970f221e1c3c580a91286283c1ec8187152226da30aca7b152a115449485d508020bec1ca836f151e090c13882671452258c37787970ed21e443c3878b0e1e02a427c8a0f0816103c00b818b07f61852514c6c30d7a1b3436c86a10d4a02a427c8a0f0816103c00b818b07f61ac430ac28913aa18545144aa78c121982547ca7b151d2a8e011802711c21b4254ac2fb04ee271253dc5d508020e5422a817d152a245418780190d861af436686d90d621a84372828905660ad40548a7a952b24a435a86ef0f2e1da43c887870d661e2c4a380a905120acc15a879b14f7283c20785c10be6005c0b985d70b1615b44a18145142505f62ea840105f601840b1827700920434089844f090e0e641df884b02f9224e2ea8401072a043c1d1870706de115453d86a70e661aa4396874312521cbc5518a95154e2aa44494aab805603aa554c2e504d6258a553c4550e661a9c1b7827d1127224c3844a9588aa043c3a189290e5e2a54551c30f0e9217042f9856915431d0454bc4c90e7d29ee1d182fb152e29ec550827104ce2a8a552c95300d12a8e1b784551546006435e86b111261a92551c45512521754200839506de01a44a98a9f0e1e1e1c3598893851227f4449829e92a703ec4a94aa187462a5c17d8a928c4f1a4431348939126177a54fc9290ed12a7620d84e4952f057c22a8a7b153609c454b802500460e740744a978baa10041ca8455122a2a5a54dc2fb1533057c1a44a97950e24a4541c4c90f2529ee2ea840105f6057c13b803d009202341da8487089e0434089470788aa29ec541870705f609e41a049c582c60cfa383c455138a29ec5418707004600ac2ea8401072a2a5c48a894712521da437787910f0e1acc3c5879b05120acc15a80a9143217042f9891b081e05141168173002e284a54bc45514f62a0c17d827902c60d22541c72d0dd202a448d81870816103c2d583510bae14c439f850f09b51c1e4e28a7b0baa10041ca845504f20bec541870706812a4629882209323061c507410185f60e544ca81011321043622a809d021a283c20581870b5621d643b82208e0f21d435886a10152246c0c386d1081e1544287870690eb24544a38874950709e40b18a7894f7175420089c5072a11545418023007a29ec54889290e5e0b9454b8889911226ea54bc45512521cbc54ac2e51527057c19f4a91938a2a0c01e8a7b02be09e4547c2fb068921d6494876910ea1e6a541ca8312092a3608983c1009d) (q (ReplayFast.packedGroup 6 0x24a4296c28b0542100c27fc5c7051616c21d1c78500920a2c150809d112e0452084c10902061ae43d182ef02ba2662084c6b9042a040c35c87a302020c6c18e810900d1040e3b5810307450fb63d186b904d21eb43d0879d0d6e117c50b85ab0bae14c42998537043e19b40fd871104e601a20eec2ef03b90f0617780b9817204721d1c6f104570a244ff41038ed6040c11543238936130c2cd860284d309ec134806885ab03e4168422b84561e1449485c705120a8420185b084c3028c433422b8d720856177896e83bb085416c4125807a29e2081c1030ed61e7435b810103ba1e14494845b0249084622f892883bb08c435c87a305de07740348049010e28c408c809d01fa0b5448d8187043e1ea40ffc55d0a920e820eec2ef025a04c408c821105bd04962e38289056a0b2c1668203053e05d404b81250156076607c80070c1e18ea081c1030ed50426024810903b9043e1c985750cde1a74346410382060c8c081810f0e220a2435c87a303fe04ec4d0815d12fa1ecc2e085d713b617cc25687ab0b1607643d641ff82061ae43d18101045625f453b41d98f6617042eb8531074613fc3d4410385121e843ce820508b6118c081878503fe0aca081c45f13421e9c087871105121ae43d1810105660ad4115897d0f6628cc24484c1098610cc1ea879f09fa106c081837503b2101c48d422b85de012451881dd013a061c48d41dd85de046416a8218821f08ac0ee810f0645077614486b9040a0acc46e81b103aa03440f481eb0056010427481dd0f3e1eb43d483dd13f2275c253837902461eac41e84df0b2601d4130814b072b1974348864684570a243d0879d040a117c22d8463056607fc087878483ff171c165829f0bb205d4115852703f20e4c30b8658821f04044d087a705121ae43d182b3056a23740d881e903d600ac01d804109d21e7c0818a3312fa1eca081c48909860f545024101821e040c080873108aa07fc30a86e883ff11540ff815f06860b9409f872e83ff0c24494872e820b0efc1e0821c8203040c080810505f611540b38a5104ee0d0c18a867103fd08863c68a4083ff28a4088410582021e8c4478105123e0fb2082c7a302020414118888f020611541ca804906461ae417781ff063e1ecc11085310212087a1cac6b90f46040c22a8069063a0c8a0bec5790bf904160808455020a0bbc19141058f46223c0be8104844317042ee41058f46115432083228203040c082810108aa088413b82670baa10041ca845500d204442968a490c1914b613b85d508020e5417d899882030414081845502020886012802714861b9418a82c48203040c082810105f61154110892915261e4428186ee84430bec2ea8401072a11540888163009228e4527809d030e044c1108219089e14b2080c3090202121e0128027057910160548a0e8203175420082fb072a040413b89988203175420082fb0612040419f4105820a0fb63c2813f88aa24a2086c2ef133104162ea840102061ae408287b30b820bbc08687a70f421e7435b839508aa175c29b8533027e0e6c24383c10b82175c3d4853105de1ae44e48883043d04fe2e0831b063a28cc2f98069092612342b6806b115d043622a832305de040c3d686b90baa10041ca810d04f609a4034831d12a5043622a84050f6617042eb853105de040c2ea87ad0d7210041ca810d07da0e6c243813f13c90fb6177831b063a17cc03485630092169404483ec880b1ae40818455020a0c8e4948784820f154426d410585de0c7c4b74103821e040c39c8107111e132c39f410388aa158437683230ac2041c081810508aa24a43c68847111d041617d8455080a1f2c37a86c10152180444781ff020a264410c440588aa1be414489d508aa101413886010d4a1b0c35e86a1111e02a4291840f06a619b2202c2fb08aa1814350888f01521012302c2fb111e19044bd86048ac311544948323020e15843c686b51536099c13b806914861e6c4a389828ac3115417185610d8a223c0ff8a430dca1aa618782d88ce3290c372466d941e102c0c9818b07f60fe442b456182be19b413b8671061e158418782e31306240a338c66d08aa28a413b826705c601a448a89528cdb0b8c54c4641911e07fc082821c8c0b115429885d70b82223c2a4881e8647041c22a87a3111e24a43c282ef03fe041409f821f02fb15243d4413f8d7204264e487a8820b0bbc08241078206043c084873d020e140c37441078baa100408787310e7a1154494872f05ca1cd43548395020e0c3c09f824302fa1c2427e83230e860f7425385930912158c3024323861e0b94444417d861e0b94135827d12c504fe087845512521cbc398830f1525041e087873d08aa1cd43a483f70772123c185410182c6041c0804109827e0424138817c827f04fc22a83230c1b24a451e86ee86e3190402d432395360422185c4a706e210720bec455125204fc4db8792827f042409f827102fa1ac4352828906461b420bec5d5080209dc13382fb072a05f4552413f821204fc18586cd0d42140e05483b587ee285a185c5d508020bec086817d138a040209fc109061604fc358432393b60c3626486d48617175420082fb02be05f4544839b0092121c1df800b03fa08720bec5d508020e540be8914827f175420082fb021a0a240af8395067e0c34185817d056a) (ReplayFast.packedGroup 6 0xcca541c5cd14fa2a0c06c417182e22392548c259151f050c19b4a8b827a049c06c4a8987f2110c2054a878532135a541c5cd024e17d253ec1230be929ee1b8814e94f30f2c1e485f094ef0d3c2d844938b9a124c2fa487f8b2a16441ec887e8e3317342b685f289af0fec2d8438991aa1ea2151c2a30e4e135c39243858e320e82042c389070a021402144d78b6e178426b871e89b706b426d4a6f8e4629ae450871e85470a8c5284a65862626ea531c8a11039294640e84cd0cb9293e0d2865c948310c44664a3d83620afa151c2a3145d28ee2b485f0946b0fe422b840a945f222440d4a298a8e17a2444c4cd11d10a8e151894f111225243d24a1391421ffa444c6fb1112200c49887fe91131d643ff825b11121cec0c78a13119a254c3e64a1384b6222439d818f12a61f3421887070ff92826400898389921ffa151c983054527e61a483430626281a4c1c9f913051e8e3d183a0940b007400d80da93f3040c44489858e5e250e0c789d292770c1c2f446f9831e0a92151c2a30a03253c280876087c70f8c30486788a0324c43ae42a38546275c37c893b0e9e250c39585b704a613a44c285010ebd26164fc89850b2127e62b1856912321d9a49dc9d70bca0be43d4893b0b6d1be637c874a93bf15642a389c48a0314043ae49d784b60cca4e2c757074126de0f281e3030e06c415682c3013a26c605d80da93430afc16181350199267e3b983a0933306944634995847607424c8c5cd12e1263e2e686ec931b115c22e8a2684c305240c5819304c1260e2db86ff1277135c2f0487f8ace181a376c5690be50a8e43f82a3100e1c143cc81030dd923d626488249167161c30583668ddb1ec43b282f70eca22cc32e42a390fe23d43c2878f0dde1bb449d872f031e0a2405482a292f7208c264881a92df00c40a280de92a700d427d81e491eb21fc47a895312920a4408087a492c70fec20549539292253c3a7494392761d3a487c44b01f123d64a486f091cf211c3a248bf83ea0b2a43fc87f117e201c38281030f3122fe1448889117e040443e873a917f211c374408b859a0a8407a808a90ff21fc45f879891bb211c3a348bf8522276c45dc825115b132440e469380b61a4c24b48979116218a449c50d1039223e32e81a10551222e0b8865c90ff21fc444c3070bc922161ec88ae910303fc08c487f8bca0c1443dc8470e5521de28285b690eb225c08b4847849e0cca41ec2910aba160c15947cb852227fa2c1c1b70b051c1e0a383308df323043b54583836a160a376c7850f3223043a646b58b9a17d234ec1710c811a6e28285b48d330a444f146978e2e1c4c433469187e2131a346c24d0a6622ba344c2ef11011a0e3158684879f0f3c31a88668cfb066c0e182c3057e032c18d8069007609cc0f4467584f20d12338c28d051e218a16ec0fb063a0b72337c31f05b10b8e171826704ee245450480688cdb0a241594545843a15141d04669862e222a32fc6cd00151976370800a8cb31a8400546518d62002a326c6c900151926368800a8c8f1b9400546418d4a002a31fc6c1001518ee36283a08c6b1b0c005462f8032002a314c02900150f3e35e800a86db0f3c1b64369879e0da21b5c3cf06d50d9e1e3834d06cd189e32f86588c4b197c32846218cbe192230fc65f0c7d185e32f861e87271a0c1c9405b8d06016a003c691000d184634b864c8c1f1a5c31a460d8d2e18ba305c6970cd1174e34e85d28c0f1a744c640b98d3a02e2302c69d0d11177634e867c8b171a642c545d38d36174a1c9c6750725016e314805a8b17188402d45878c4a016a003c611000d16165318a6e8b070074509410f8796043a245c51d091515d62a589de8abb0a4415a452f8a1e23d2296c0411175070600f81c08193007406441bf803e06fa1f1c3c507c50d5e1a58356892f0f2c2ba43f58792125a1acc34b06b100e600d8038806f006c01b436780420d9a1f2c3c507c90f4e1e9852e808b008c02240438046010a1e6c3cd07e9033601280cc819f009406741d1804e074224fc3d30b09073e01381ce893b0f4c2c143d187a2127a202c3d1093908e61e98586840308e410043ed928e126c301899f09850f0650a85da87470c541a342d787ee030c20f421b8c4e016a10ac007136218ca109c45f0bb50776147828d0326218a081c0a90405040605482a08173182c003408b813a045a043ca7d011602e408186b90f46040437880a90c02021c0864109810e243a080c0b90116021c08186b90f46162c08687848117157435c821501161e142e38103020207743c281090f65077635c87a30746273a084c52d1485022e05c823102061ae43d18101063e0c7417787b300d201f4045811d013a28cc24484c30f4e117c4c883ec8173042437880a90c0202e408186b90f460bbc0ee845f0f4e05944cc41dd82121bc410982ef0d7210140c3821b03ba2212109c1090de202a430080b9025a042437881030d721e8c18f831b05de1ecc03488490b8201ec3d3845f080a061c43a40b982121bc405486b90f460404200829b0bba1804177891f078202e40268213074203f416b43c1843607741e045dd82121bc405481030d721e8c080840105361774300c2030f09177618d831d05de01a402480b88b3712642ff458b842226822b0c007032e181c34c864a821304242aec7850a93)))) (q (q (ReplayFast.packedGroup 6 0xb321abcaa30c0e190c5528357005a053c09080da86af2a8c3038609154a190c330814f117e0d5a47bc229021d14be1e283c70e6e1f941ba852f0f9120f65518a05076220f414889e315aa189c4f3483d85a61dc433a8223115d1e0e1118571107a19d23b9c1e5158e0a6c3b98aad11ed1dce1c781990c962a1c516467585a61e0c3be872d0eee1ac43b98ad30cea21bc4a3483d871e0e3441e43b1917e0ec44f0c29101820ad245fc9e1024227ca1d8c2d30efa1cb43c187770d621dcc3b78675062e2b4c54442d387620d243a482791059085e3db86bd0e66085c53b41f7871e188c31c80b901f20a5c0fb82d28a9f07042e3854f0bb5185e2bc85fa8a9f070457b85c708be116c231854f0a6a211c3d0879d0d6e289c16782450062094456381e504120644428829901420b4404b80da859f27dc16780a1014e218c14b88be859f289c5528121023e036c16782cd005a07d414c8850848b289c310861713ee18ac0a78245154a0284053804710c52a9606f89f31549189e1e583c7099213843f4454f83822bdc2a7891d15222a4c54a8b010602171c56b8a9115262a545808afd0c4d2b5e1e585f30ff1189e54a8a931522118c22d85c715aa02742018117066a03d406986270d762b9a2a7c1c108be2bdc56b8aff0f5a1e9c39883010a9d2bfe5488a93152a2c041808afe9603118c22d85c70e6e1a9c3998a650b0e086c293863d15f20284053886301f22bea57fca9115262a54231845b15fa2bfc04e89fb13cd189e4578a270006189c0fc82ce95ff2b544f38635899a18d257ec45b0b8e0e341c7852715f2027405080a713f61b3c08b858710c603d457dc29705a12be6502821b0c7a0b542d8829901f20b3a16ac5af07f60b5256bc29b15ae247257bc8550381153e2a785b315ee130c26083eb087d2bde24c849b0f460134440408784f2021a57ac24f0e0d2bce3c984cd118923660d688d895e3117c5214aef8516171c101829f1252176404f80a503160ebc43189f71437111c16641718f4a0a2c5498a951522080c14f8623013e02940b846258c4605c60c580b8817f02fc05080a702e102fe38c8a270c4a181c50d80be82e31d44355817110a12bb629285f295d714f41c9868a842f085c08e4add95ba202a574c74313f620623fbc2990fed02fe51386211506053c06c80df005a0fdc05f8ab08ae315c42f94ae7915e0d342104ae58dae1f044574ae386021cf2570c4cd0c8d2b7e26688ea95bb133432f43ed888628cc40442178092044410b424b85220fb4457824b036e078a339c67308c92a960168aa30c1219841ab88f687db00c401683ec943700c412e80df158e07940f180770332164c5568569081a16bc55242179436085c19f45d788c614dc2eb4adb878a0f242534ad9869e0d2c2044ab785220abc0d6872c88832754357428785362b5c3ee87b90d8e096c19785890b8e2adc19b87ff02862a4c2ec86230a6214e429b85330c0e1cec220830109960a1a56bc25b0b8e2adc19b8143152617642ed85390a6e14cc22d8ab915aa029c06b81e303ca007c0b985870c22066256aca05154622ba532c7370d4e1ccc45749e78fca1ef436788ae83830704387871b0dce1c9c081894f0e15240e1a48a650685160e01689e686470d1419189ba87db0acc2c182b487630c541a1420f87da240a0c4c1430b0d011e0c481f5041e08341d8804695a7126c24c806900922202568c5ab0b9e17443298a26959f218c563c1e502e6078a527c24f0e8d261652782a8878701341e147f7812e0b420e0c1c114a11bc63fb83a0838307043c785e5060a1d644ee83070e750a1e15187df009a046407f864d00ce017c1438ac685471f7c1d041c183821bbc2f286ff0bc2156c37489dd0dd60be442386f083830a8c0e089850f2e2b2e4988792930b1e342f283050e9a26144e98785031e2a7c3c9872f0f222b2c42d48ed91da1d72280c7ef0a0126e61f484c28fdf15342ac87ef0741140640c87e7137107060e08acf01521402567c1c1129e17841018ace956715545594acf8ec215343ae4a8987d6130a129c7430a9a1cfa0e0c253038202a44a785e505fe0c1c43d874e8383173453c8719038228145418a890c452aa6121834495132a8c53c85f50be62a242b383f71551094e27c894f0bca040c56987670bc2040c3ad8531159e1d3c17e872b04a616542c883d50ac6130c48c8ad095a72a7c17f81030e9d2b4624482d70e952b3e298825b020616543ad83d509861264423872b0abe152c4e2498585fa2612566c67113ed2b2e2ad879290ff165443f83e10c452b2614582cc958f06844f283a0958b2a2420586058ca61812561c29105a52b060d6880a957f08a42f94a7794ee0a443b64abd88ae12a255dc01d0036037255cc3c50796164a55bc13d15352ad6549821a9567156c40c46638cc60d5a557ca2d155d2ac65138851052e16c2557c66106ad2ab6016801703c92aa632986068cf70f6422e84a68ca7102c1d5840c8c0b184c33f846689af2a242c5867b07ee23dc20583ab08cd070601880df00ee01d402a8aa3140a13e42ca81e30b260794292856902e6135c2d78291053210340e080170172194a26bc1731546173426b8aa50c0a02e400b8191081e0ebc29f4aa58ca627fc0e04aa3869e0d2c2064a9f828e2a6e12d8336952b04f419a4a938492) (ReplayFast.packedGroup 6 0x75e15981d7053d1b262518a328d170524457452f84b214ba342c2a5053e029433846758856255a335c6230b0e02e4338809f054119962cc89188cc30334160458382c6054c08885828caf14542db46358a3e2482299c5330c69193e126868d115e18d62e185d88c4f0a940ee82a08c4b142c273461d811e03222cfc4ed06ca0de22c1ca07068116061ee84aa894b12942c94567866e17dc4b88141029215b42b385cb115e21fc22283af094d15c612f83388a4f1724293456b87ee10722a7c9a3056514f612683368a5f052419c45278b9622ba222c3e11109101e06189ff0b5e107a1e9c24f066108ce2d4859f04660f4a201c28902010fce28585b687db11bc2f243d9877e17921ddc9fd076311542f24393884e16d21c8c54b07410e3621385b886d70694154424586ca09121abc25b12a50c8e45a841685eb0eec1af42d58ed2171c3c042d382820cd2167c09d027603ca11ec23b047a17f2136c28104d90a662da85050a320daa143c5cd0f3109de0c9862484bb182c4fb42518166105a125c293052a02e2122c4f5037613920bec31f02f9085e2c085fc841f068432641f9891e17c20edc1ad14210646571873d15820aa20b8c3eb0862131a08fc2cb059a149c07c861f144d03561a7834b13de1d4205fc5950b220f841ec856a80a30aa40d088ea8007000c27989b5000613cc0e08051141213cc49a84f309f229b42e384f309fa13a405f82110206176435687570ea61d7c3ad853107d6167c26189c70ac612242f88766817f171c27984fd0422040c2ec85db0d561d443aa874f075e116c5488a93152a22bc31586230a4a149c33586850c7217cc16a836707ea1072028c00309e6282400184f3126a035417b81c10006035402884f3017d014627e84f309f229b410885c70f5217642ed8531075e116c1808051023d035600184f31412070400184f301aa24d42e384f909e613f42748a6d042205c40c885d90a6213242658a2b101a0fac2d4859f04de08e20c8c5c709d2176429884c91456203436a87eb07d62a2419185f90b3d05c63f386d10fa2202c4818a890ef2035e24482d681ab000c27989350382000c2e380d50bb613cc27c8a6d08be116c23188550a62171c27e84e901ae047c3cf87b30f4e0fac54483f30b3d047e2e38a9115262a544238a6515da1d2206bc53109e613f402880d715222a4c54a84c90e821fa436987bf0a6a22ba06bc4fd0f3e19943d340d589fa13cc27c85c7040a176c2ec845f08b6118c2988a6d017e1f943de805115d62bb440f40bf899201ae26688bc80a313a43e8881710160fac2bd859e80072bcc0e0800300a21bec2a486ea80a3000c0e085c700a21b1c3dc87dd0eb20a2c577806b0bb101460e0800301aa0cbc08187510eaa02fc3b0805114fe1caa028c5c70bb6118c22d845f0bb214d40c880a1014e014205fc1030b8e176c22f846308b61d5c35685d90a6614e439582fb017e1d9c1a1834904ee251a05fc7550ea2289c355832f017d035606a86c70f721f740b8875881ab171c08185db0bb21aac3a887550e9e116c2318a9115262a5431188af0c72149c57c80a1014e03e457d80b88007000c46d40578242049c2544047823e0cd2001c1c10006011c02b82f70d921f7c40189030eea0a4406a809d0b8e21d206ac85501aa0bdc40186c90fbe171c48187750bb60a443ee87b90b8e0ebc0358a1b0ce503564b782f710aa200c36487df0b8e240c3ba829113c21a642ed87dd0f721b1c1d78459115e01ae2e380598a4e0b2a02bc8550a721ffc39d81ad05ea21643ef86c90a721cec17a89f90eea171c2ed85390e7614dc29987dd0d921f7c3dc86c700b21ff402b806b04ba083c1f686728137110c519405793c20a442e38057049501664f0845912de092a02bc4450b61011e00181c10f4a0a1c3d28a950d8e1f745488a930b1618742e385d90bb60ebc31187b900ae14d412788af067211142238583008e0a6404d82d101ae0162023c0470171026e14c809b05a2035402cc20903c9015e3ff87a5152a1b1c3ee8a911526016c34583af0e7614f41c8852500ae027418089fa80af1b1c3ee8a91152a2a4c10d867f08ca051c19b80df03b613242718800800707042e3854f10aa000c02b85db014e028404e832f0b8e117c22d8463080e100c0fc853500b2189c028405985ee1f0435e87b7120629da028c9f700b201440188251159d0166303864300b20b3c12241f985ee2ba410b81f915d614bc3f041f98a4a07e42d88291156e1de202bc5c700ae176a0fcc5f305a507de3bc84cd0ca1015e42a832f0b8e117c22d846300ae14d40c881998c6a1f920c8caa3140a27dc552835700ea00c456381e501b608240c887f710c5015e17b819900ae0e3453c883c833306645518a0515d6149c54381f70062037c03a877283ef0bdc502832f03ee00b406f814f14f6190c11185710c7219d407c8ac283ef0bdc3c181f683330bdc54183b080b301640a78aba800724a42e381f90a72029c05085370a66116c2018627013a0bdc10b829b0726193c32b801b003e000c0cc81e08caf027417b8217156107e62e385db154614dc29c8533065e0a6c2e3845f08b6189c1c9861306ae195c327863d00aa014c018825d158e07940fc819905aa2ab420646278c4e1f921abcaa30c0e2a941ab8643081a053c2d7811f823e)) (q (ReplayFast.packedGroup 6 0x292e22a8b0085eb11d417a4a37860e2292328ca070ca120fe503864086d30da441f410586d20412018c369006122361b4888c87230da41c84a0786d228da094c3690251160e1b4858290eb0da443a49f986d227e2136c36904d9240e1b4890293eb0da4503467d86d219f21d0c369074104461b4811082130da408449cf86d2273a4bec36912f9251e1b4894693770da4525490d86d2243248ac3691375216e1b4885a846f0da411b410d86d2043245fc369122919a61b4866880d30da4034484986d22122227c369146e002a089c369146e197207fc113023a113c07f439b873622fa209c0a913e90bd617a84129637040c5794b19813e214258bc8a30ef12c3e1b48a3711d1224e449882a84a7094c3a3855110552c1e12985e2874f12a41d384aa8903201c24084710de128964e985af02ee103400b866b12f3097c5474571829215c24b5c3650839219e0b988668fcf0c044b447bf891e26aa362c7bf09ad1aa618288a489a72ba44fb4285850a0d2224ec30512d10e662b78aea86d31b1443687e683bb07744e942e38f7e188a16fc2ed055506b60d68a2485bb0524315426983760ae2120c0b712dd087e1848342843b060c0e841fd84aa22ba0bdc17b03fa195c3f342199582205a0fec2f307b2179423984d282f7133440e410594ee2aec034404d88620da2018c2ef001207f40268b1700620b740bd81048347200c3b087030a06203a0bdc2690aae0872082c2ef009a07f401882dd12d619bc58b839912f2068c24e81050e3e1ea408cc9d710310416184811880632c5c1cc82ef001225e40fe804d034600c417186a9043a08640828557030e068424e8119122a058c08e809d0ef2246c3ae411983fa0bbc026800905c608640bd824080632c5c177800903fa013458382df021200c40cd896b043e03ec08c403185de01344bc81fd034600c438f42df83fa2c3a018c03105de25e40fe804d03460b7c40c4b11856e1f52018c2ef001225e40fe804d034600c44eb8b1080630bbc4bc81fd009a068c3d48779102e06ec0184b1792f2134a588c2ef030e086417187a8877f19140a64119877e0462586cad9014602e21c8c17f0721085605580a3042a18721c8c2ef12f207f402681a3043e0e4440e4a3785de2c344ce496b801228dc139896a961b013417781fd161e2c34177800912f207f402681a304860b8c16f8b16961b01341778009146e09cc1188b0d16212c5e40c8b1706661c4258bc9d70f5112fe23b84be83ff1d844108a850ef9068e0d181ff043d15163b0825b0e150b7e0fe82ef05b20b7c098804d001225e41348544962b1c7412d880e962717044b84b1183fa0bbc16f4b0f82fe0862026c97900992c36098806896171eb43cf87b3154a1eaa1c8c55f0721013602684d28a8b08742ab854496071c545818720961325c43bb4b0785de26721ecc3d90bc50f7e01983de960b0d942724b038e462a94394497985de03f44bc4837885620da580c0a908152bfe51485e90ab2267a57ecaf9055d082614582d1053e08242ec4afb81fa04622f3c5430bcd2be63bc81a50ca12bde23985e495df28444de49cb8162272a574c1930316218a1b8c37102992b9e3ec82b711752b96520881c95af268c4ed4893912616d211ec23d058d2b1623785e0957300ec074462f954618ba33ec0090cf9159e24785668c9f097c32744d78792135a05fcab9017d18be1e48ac4805b006c016458385f6160a222c3c5088906d600f81b4879f18bc1e74ad38fda2b9234bc6a30d2d2436508890c91570024455487f8aae21fa021c51900850a66014829880a30c040284ab3816e19323f9c0b10cb11fbe2a387ee84a72acc12947398e720e821c5c7f307410db6014836c830306040e8403189de096c0ef402d806200b41c543d1889a0f42567c0bb027603b22e8c5d10b6113b6006862c86eb0f742768374958f068432342b783760ada3fdc7fb07412b0e552875295832a943e8463d84fa18f226cc4d908250da601483689577071c18d82be956f0bfc558c4850bcd2ab6264875c954b13b4546c56912312a0e508800a94ff123c53dc9710b56107253bc2c3026a0afa2f8c5c10be1245e48b82c2943723fc32e441988da114a191c3230831284601280270585282605b82ac93f7071c19282be922f009c48b412b8a7226ba066c12b019927ce2b985f293cb23fc32f49e3833a237a4e5c2eb0555271e37088ab0cb926d60ce865e92df0bdc15549578f56095c3a04241867e090443a495386120d02422c19d0cb914a618b8844847314a411c463d807e07ca112c149059605d411288668b9f086c31e88af01f2173c1664045808a03c248cc36509c122463f98890825304a44e548bf8c76002a45ac3dd094d0b1606582c49153032c07848858452089c271487582c621d23c6c78d107d21fe13a89e490eb054c034483d951a045a1acc01106b11fde2bd85fb027217f2346c07300de12aa2c2c5c30a6a176229bc25f0a6e1a320dac1b7036a219a15bc0c306ca10842d782b6839f14140e7438b8496188a021c43107d60e2c0218081010605c4262844d0b09073e2bd892d09ce134411d81ce8fd716bc21047df81860d9452b47bf8142029c05c47b7816e22a20ebc28903ae0cca3c1c1a71421142e28585ba8ee711642e285da8eaf14dc2ef46d38bb617641d7845913ed) (q (ReplayFast.packedGroup 6 0x1d8c3b3875f086e2b0c3b088a10eb9060602b8b3f030215d44188833085e20241fb87fb09ff13fc57947fb8e52211c5ca874885870b0c4ca82c08aeb15d43fd842f0e36211c39d8b5d04691fee11a872511ce00c4474457588022d442ba82348d6f2bc4412457595e2211c3a38b4f0d6d084e578882e83032cfc109872903022bcc4ee8749060e23cc4eb882c83031ca45bf86e505e6060418d899700d200c402481d1058603845188473090a1fec40f89c90ae9084e02b8b3f04261c9421b8a6b1605084e02b8b3f042608d44658a83108e2d92541c2f3114a10e2109c057167e1004109843712b610dc47388e31035084e109823593222bca109c213108e2a0a109c8470425060616c82bf046a0602109c2f304252e3e1b28b6c96cb10bc39d80310c992a0e3a080311505084e200843904261ade2478031130e074416184d5817626aa109c735154a1d0c450873e80af2cfc068805704261d3c3ce86b70f661c443d387ab0f622bc43d2842d09aa1e7a109cb3f04262e3a12cc333066a09641b8421380ae084c3b38ab596261d92109c057167e0ac406882130e521c8438b87130e4e0b4c2e08af10e3610b438a848f03f20d942b7842307bf1b4c30780988427015c59f82b101a2084c5b286e30f8e1fe4413880909e62dec21687db06ca107421083df0922026455a863696cb2d942478a3696cb015c06882b1167e084c269842d16d62e64412848f135e290c5498b650be12e660688a7b0d931b245214b5f8b8217c451d839894f72dac26a87d88d17211c3a044d5891e2d7a269c801100e1f743dc85c11486123c5bd82d303f2118422c841f0ade181c319809884272da426a87c70ff220cc109845f147216b42e185c50772177c051829f075a134a26acb6908020ac40688af1104a1fd45c1848f17190e262c2814b8d160f4a02bc4d50f4e1ecc3a78b3f0f56034424780570f4a10b43cf836514f5015e3d387b3091e1c4415889ab00ae052c398830708aa0e220a5c45513ba25943c2405793fa12a425380570c3a01dc307864502952e5e239848509961e8a5c8cb910e792e56018864689ab2cfc26a8b8f902a1d6c38e86cb0fc203445c9879117222e3c39e4b938b9a0a2c19a8a93008e2de25c8c0310cbd2e3e423871c89ab135439488470e922c0440f4b5f86ca2dec20e4a37803a00842114573878e0d341fb848f136625c42fb85c90b9615cc5c783e289ab2cfc15880d109aa10b451b8b5f0e421c2c38b86a30e2a0d942478b8d08452d7e4b3884716bd0f8e1e38337074e0f8c1248365021d135626a8b5b0b6610e41b78b3f056203445b5848f132225c42fb87950f161acc3c785ab0b92172c2b4857313560f8c5c7c14102922e3a26ac5b308720dbc59f82b101a213540188b910e421c2c38b86a30e36123c1fb8b8d083d2e465c48b6916d625c453f848f07ee17242e583c71356159c1f1814102922a4c5c7c5270436194c31b861c89ab13543204b8d85a6026431b82d30bee0cd42b9814904352e1e18d82bd046a0b621f1c337074e12ac12c83e29673008c59c44d5967e13545c3456784b613e42b34b8b96d629fc01083c70acd13565c5854b0ab613525c5c2f30bc52e26423873a970f211c46f4b8588e6045a5c1c7bf100d2d465a8872691bb290c46e87269703280c1808b7f908e1d222a0c9710b5615041614b7d813218cc2ee85f50b82172c2344b7b8b5e0ffc150829f0326062c3164b79866601d41b84b7785e223525bac73d0f222dce503865e88af12a41d384570c0d2dc62e4897081331874064809905412dbe5498b6906de05040a488b316db123c2b548b3878e22ca5b5c34d14fd2da600e8b678042295a12ec48f12e229fc1dc84a70b92172c1b383a504b92d9622c84610a4a275c08746c98d920cd25b1c9910f312d665ac871a96c302cc518810d16261b825aeca070c990b2e1658b5b0e510b2e1658b5f13ba2d725afc9910e5d2d6e4c8870e96b31f743dc86c70f1e0a2c2e6833510c2080c16683330326024258fc8c90e762c7c5184225866a2184101833303260892103c30705e6081c3b3872905971d244ee879a840f081c43d870a840f2d6438787090516173443082cb040e0cca5accb5915262d742e6833510c2211c249820314f217d40a4818b0d4e128c5ad4b5d908e1cba5adcb0d0c452d660c980ab05490986130820296af2bc432e4b5595e21f625a9caf1103921060e582c314ee03944204b5195e21c6a5a7c2f305de23725a6c44f0e792d2e089874692b71d8c4028af1105e0c1c179874513ba2bca112c0a3044907360e6895a958f061c0f2824f158e1d22048c09104492d2626783a0968f057407540ff809203fa5a2cb0f0e892d0e0b4815700d10e2e267838a968305740344b3f89921342420c26d108104960ae8124967b132c1c54b3385de2cca59dca11139e26ea0f7c1c303dd2cde01e8b36844b05041124b39807a01a259bc15d01e52cd629288f6966728c40864b3187221962558c55f15612cbe29188ae965b04f4335438b88e612141c5406b80d6205a595c02b06ed2ca60e3806889fb13f43e844d189a21922593c77911aa1cb242dc54d10b52c965038a82963f12142398b1e964728444364895912a0e124fcc57f00d1160e2c189f896431f644718734963f133c1514b1d88e60e82580c30711c5) (ReplayFast.packedGroup 6 0x14941ef841e8193032410e887a819302044b380c905e6265c5b5848f002a08144c380e5017626ac58f40e585e6261c102899701ca0bcc58f40e5891e113c01180eb02760e9c0728337153625c42fb85c911ed08764b3848f146e0ac40688b8916da26ac1e382d31526026431b852f043503263af88010f7e02ec064814b8e8200c445e40c9802a0f4c2cf8b6f1455020604087a70e3a03243c880d10fc21b2c2e689f30bea125412c40c98e3a1374465408182961c44040809d01621d3c30085650e9d02060a587110f3a1e8400a82b101021e1424780c90f4a2a0c3c285cd0f3a1e843a787310f6224a42f889af1476277423084590731032624785cd01a2124c4d581f9017615bc54380ed019204ec22b86328103052c36d814b002a123c04089670f4902064d580bb0101052e0a586c9029608742008015093a1b8c50b414b843a02cc18e8359029620ba18ec21d07fa1b944e58b6b091e28dc18e87650eaa0b1a18ec48f146e2dac20080d1063a02ec27643fd802a24f410e435992ce087611a835907fa0ac4068821d01622ad21acc3fd09ba0d6424e872509ca1d8a1acc3fd06b2120424e875889031c6c27984dd09010d6624e835887fb0ff4269879a8f6726443c7479b96262d8a269c2b101a208744e58ab4843b137410e84d30e350876578821d0e4d0ff611a85d507fa1c6c5c48767872219321fec01507fa0bcc4cb848f16da26ac1b280bb0e2a03bc5c38b38810303bc076808112191cc63c289dd0e6217342478a3b0f5a15543a4c48312751b6e58987b08297170424787250db61f0c3f885f1147615bc1698a930b82290c2ec846108b2052c57546e58e2e1c4c35182c70e4d1b263648b628dc725dc5ac42c78b82123c521846108b227cc2f882d30ade22bc0a482c680f301e4255467d8ab60bc424185e88903034405987b90c9a00c4240873a89db2dec20f4481849e063c43e81e5054a0a34147801b09d90c7626e80150562034433e831d123e134c177848114e62d82269c6c709a51206177880709022d8218ec6c901a21b8436f831d14f519f6279867d0b3f093c0c783d30b3e079233ecb6b0e8e1cdc2e08a430bb2123c1d7845916bd167e09d8aaa8acb027426e88c700621be439844e5813a23a401886f90e891236578876487fb0344158821c86eb1be43a342258516089218ec31d063601a459c8b4684c30cd454982d304c221821acc48f13562db451b82b101a20d642b9870a86b32db41e3848f135628dc15880d117190b1e2558079066d08765b6848f135628dc2b941af89960e82072c48d1579038610e82c6817f15a42704015802a06bc05f8b2901ca282c40f81ef0c8d02fe0d780bf0ece02c400a81af017e24ac3b340bf835e1ecc40a8831167e005441380e1101210b43ed80bf016619f205fc831104e202421687db06ca0ff427880bb01960394211842109c212442d784e5036226fc41387db06ca20c427886e50ff21f1c37181e9048609b441683dd017e0dd42b2859f075a2a9c1ac467d89e20d9440486e50f8e1b8c06889ad161600ac3cd837710c2080c00b867d07ff0ffc04784208cfb18b40b984e481c306bc00a8401087219f40708b288cfb1ecc02089ad0196191c4f4867d0e9220d4199882d0486251233ec1c3033619f40f4826506552ca64848646958f18fc552886911d506be0d78015167e10dc2db85150a3608624dacaa511d5086610c881892bb071c0f441af802a06bc4ae8ac701c226d2563c1af130200524dac9b5055925760d78b3f101a00544c080bb019603944ae842d0ffa26ac24a87a70d961f840688ac70f22173419a89f316f12b1e3d386cb0fc2034432f867d0e7a2b0e19a833300ea091c1b8495d90221d6c36687cf09e20d9421084e10b5e15a4272880f036209b44df81e88917257436681c3122219f418e873d00d220d4245880e9303242432f4973816a26043d449138f7e0ab40ce864c8a5b14b40f78912857b28cc48b87d8835f123c15e8b3f0f5606bc05d89ab0f4a10b4563879e8b472b0c20e41af857a2ca2092c0410d7226442fb89b314661e142b187ad0f62257428e897304da01a409281af07de15342d14b29802a24244634b15962620ba585c0b310d62574160831d00d12b1e1b28422857b0af4473c0bb11cd2b0e2d585f491cf123c2fa85ab083d0af615e8015167e239c216880113221e3c4ae8973119219340e1848b1366200a048c01305161734166833501220cca473c01511ce10e250bc9910e99239e05988e7135b2704074491786ca29fa473c023121521ae01d815d01d120ce0a88b40857b0af4394c0bb0f7d0af648b801480af121c59482bc802b015c4738815002a10bc40483f7093a20cc394809d142d1ca637282ad10d6207a00ac8e70e521ecc02b80151702202200acb3f11ce20c43d9881500ae100421c83f706de1274419845f142e0ee404e80151066209c39484f30ff21f1c06885db0bbe171c2e185c5075a1e6c30482eb0c320a9c56389ad00712a0e15689990f51293e24e89c995e21ec2473c8e715b9265640581a50cbd25ae1fb896a91cf015c4e582348ff70bac11a47af89460cd20c0c3330602293a02bcb3f00ae06043d78437161622843d4418180ae06043fd48cb908e2e423fdc8110ff6228440547fb962a0cca2bac30711e5060602b8b3f0302))))) (q (q (q (ReplayFast.packedGroup 6 0x123c5bd8a4308c2107c1698b7c8597060435481810906179417983070596285a0c0c1810f4e1c741ba83590eb50dd6058837505550d6606887a70d961f845c9884716e906060c0843706b2060400a84570db6060400a84570ed60d7424e874e88af10dc22b8481091a12ce5898806891b2d5458982451175120622b8437046a12043e882450917134440b4481908e17542648b21108e123c122874111e6235441084551169115e3ba817b086e1dbc423872d046a23cc3be8aa514e110e641f8708830300540c084390e360dbc10c825c84ef2e5c2f2418183021e9452784568303060422b420f86de03441fe418181620604423873b0602083c1534181816225fc0c0848106020cd413b84a311b9120605882a70302211c130873e83032bc40c0898488af005422b876b06ba1d3a1c5c38b0bc9115e22b84d10992115e00a80d108720dbc211c3fd039a20021fec1cd04b90f7e59e85e487a700543bb871d10220ecc52343bf81fa2e121ddc07706e10ece0dd84f315ae2a741344375908e2b8a1aeca8503a50d6638d8a750e2a2e3c390423585e608d2195caf305e62c5a03cc07500f10c6e1828af10e4d0b3e3ff87b305d60abc0d2864c84bb2dac5b68971078e0d9c2e485cb04ba199c22e8606858f194439642818bea268c2fb85c908820f2c349427794662072130c1a10c9108960db810e8433123c386871b03e317d42d682b316da137c2fb41cd891e28dc4b88a7f134616ac4ed841f0ae61dd20d4c77502f72bc43c0410593320aba077c1a50c81026600981730c5902065498276802b005450f402b82f603ba00ac02b0102005404c802302f626f4082417b808202d415681ab064504160408099005605ec40580410076008c0d488bd038604144c887948353123c0e6863f0162242405d891282f7008c43640998056020400a80ef15de0262077c0b501de0ab40128842824b14b41d94099813200540408a1106da0d64092880b06ea123c40c85690bed04961ac851d076502660408099101a1ff43e7836514ae02ec4c04099802a0204508802b01320864266812481330264493826d0502032c48688a88133144440b851104c100ae00a80810056142c45b80991015049631f89b511790266040809900760104040802b142205ec065812500d105ee4848ac7117902660158871002a020401588f9002a02040158a111216032c45b8125013222f440089e915e205ec1954099958e070c04c8218824b2aec11a40998a3607c2015c125148a0494408875b044a204c3d3801500561ff45218455101a02cc20a835101321f3c1ad880a813313c41b28b2b059d00ae2e0880d0f4e27cc36686cb0fc2020400a81a900560b1c3e7402b892a0ac406884f106ca0b3c52b802b01320de431b833500ee086a167c365063602ec21085af05420b3c19a431b938203c2112c01512ee0204092880d0d9a0894163c3591015089600a8081024a1e9c408875b0ffa06a424a83f7056203443e784f106ca108405d822500560de419a809900ee183c1df42258d9a03bc078809d0cbe05740a88203122201a418d8790835307344d587cf01760104077809d0cbe080c2458790824b06a411284b30f621eac2e086b90102123c09281cd01961e7c1ae8a3b0f5908961dd81a90102005411288e7016603b4435890c844b123c1128b6b146e0f4c05d8b8308460f1c16343d392122d5c32641a9835212cc04087ab091e07343cf86b906b21ea2092c48f039a04943cf43bb891e02040e5854083532bbc0d4435d80820d720f8c26d03e10e9e01180ee86eb205c28b81ef11790d7628e826d124506a60408a11002a06a402083590eba1f9436787bd01221e4c55d82f3132e01a459b815d016603c439487fe86b3010428b81ef001506a60d4881704c3245c3e841cd86ca168a0d4cb010399041e0d4851110fe0d7408341cd81020734130823505e617942f18473112229643f741cd846a0bcc0e6426184c220844ab8b8a84c3098418e8aa513221e2218ec9910f2d098617985e50bc6151c1b440c981921d020e6c511157628444cb806904da294a040c0150b720202064c735154a1d0a040c0c90102291a064c0c90102074a064c0c9010225ea064c0c9010224e2064c0c9016203240e6835904c202cc18e435981660396072848d0eb103961ac86c70f721f74403864d135e290c5038a9305a60ebc22c80e486b302745788b5707220dd2112c6b7100107360e680c901a2285c0598224839b032405980c9010207344c182f3013a0eea0e6c8bd00621a2a064c0c9091e07345198726839b005449e80c916b6123c389871701021c8400a871b16da26ac17980bb132e07341d3871506ce2ce433380eb02760d621d3c48f07330ec4185c3f706160ee2064c0c9073212743cd439981921b240648a17002a03444bb8225863a2da45b582b105a62a4c29783990b9a29e4112439996d21e2c540821b13560e2631b809886b32dc422b426195e21e643fa87c50dbe09843b2409184060244430431d96b21d62064c9cb01910876174874681cb0e2439d40c98102032455a80d10562087407282ef063a2d8453988ac863b123c18e8a33100d0c7657888ac81cb0ac406882d3108e2dac2478a370e8e1cdc2e08af1135e03942f8421d96d6123c51b87e90ebe1adc41285c1135e17c416980e596f6) (ReplayFast.packedGroup 6 0x20843be81bb10320dac47e8af283b72a4c19a812304b100c60d2852d00621a8c38987170e4e1c8c0ed870b0e3e290438a82c38c2a118c05489a906aa01420edc5c103b61762028c533063500c629681a513ae01443b0881914821f5458d803501521be43a180310585156e4d78aed15d501460288551908e1d0a1b5c2eb06d623aa161c9b10585153e01a89b68a83046438f452d8a16145e26986e68a17134c276c9d70e05139645588e883b71c8c38f853903b61c22270c03b01e5134626885a289a727c40d244d18bde13820cec19d0c9112ce28e88d081df02c407782ac8847262c21182ac891b116c2ed448191421bfa077c1ab01dd0876176821c83e307c422ec1a713c507c60f8870888af091c0fe44458452196a21bc1430c4506960d28adc88471fcc26686fe881f005c207441385d6286a1fec301111d0efe508889885d30ba444d41f78d461a5c14b85ce83e3068432041a58bda0cbc200887303490416082873e834b069400a81f0836f12141df402d836e00b20d2c1f7060a06940fb899505510f8e3028a14834b21cc0d243df813a0aaa1edcabf0cb50f4e28a855b109507de0488900834b005404886eb034a1c0c18281f6834b024400a86eb034a275c373830511fe1fca0d2c0150dfe024400a86eb060a0abc0d286588123024448e43bf8ab217a20fec58503f90ece0c78aea8717161418d43898aa209ee086827b0d110c6e51c82a108b62b32167c657103908661798218854f0fe41fd80f884ef11cc57d41f791461bfa048c01501221bec43987fc8123024400a81f70dfa1f843dd86cb102602a415085c10c2a16bc22d8463054a27bc4d780170ce22bb44fb41f790e607c657887048123005404886fd0ffa02a40818791141a11544b2417b8b5617243174091802a05ec0da81f110e6115400a86f70122259437741f1802a07c443986fa83e3005450680a902f606d456d80910dde0e2c0e6c6e90baa2cc20dac34f06961ee44f786f282f7007436384130d3d0266169858503fa0cca047c01312c2023c04c4015802a287a019c033036903960c680b90c46052412a833681330ccc19a866d00ea089c433401595ba03940bd801512e607da00ac277002a2c4c24789cb0399005613b817b002a2ad4068809903e107de0fb890084ef05ec13b80b312fd09de0bd81f7114a0bcc50b421b8ef61df4552876e83ef07dc0bd80998802034414489d505422dac336896110be023c04c41f185a6123c3b886af161217dc19985ab045201e420f821b071105ee0bd8277096505ee13b8015139205ec5b581f085032114153427784ee03941d981f704ee1e9424787dd0f721b1c2ea80150eb2258418d8091018e05243c7866d14fe17dc26f822d050220d43b3873a84ef0b3c13b82f313221e1213bc2cf04ee1ea2167c49d03ee0054167875103e3123c0f8854e859f07dc00a866d16d607c61d881d3091e0c6c0f8883b16da17dc0a48365045a0b3c14043b3860a0e4647f864c84bb17541c888e483e3123c0f8825c87630f2c1e485f687330bcc1df41f7802a07da1c5c2d306660cd412382550b0e188c1c5845d0946149c2fa438b941a02ac58681818ce2063414f40e581ca202c1c580e50e3a00543bb8181073222e4112880c8733229c407438b87a60396072891c86eb027415040e5830216e4072435d8e7228a439f40e5802a039421b8b1507662c4c3c0431b891e17d42d685ab0b92172c159883b083a17dc255822d09be0c2e2228497021e1a541ed862a81cb03940c0897685bb15a427142cf8bee17d42b6867b0a4d0a8e0518962850f0c1c2f542258dda16b44ed42198bca0f642f184730a860a8a109c743041f281c4754207860a0c1c39541d78e5606a650388e4820b281c32440e581ca06042dc40e581ca1c443d487a5139200543b5835d0e9e02c4182810481cb005407281a90e36123c10c843706360e6412e41a98352005406882070966075c109420781ca02c416780e50352081c40d830507bd081e00a80d103af123c0e98b6b15ae268c15981b70bee0f2c2fa85cb0b920ff42b383e30615073614385f481cb06a400a80e50e2e1c4c351871b0e16123c10c825d0bea17242e5866d061617dc116845d131a043c165858081cb06a400a80d101ca20144ad8af1105e0e2c4118245084503960d48015030203440e681d70f36039424789ab159e0b720e6c1d316d61f743ac848f107629fc4b881cd0ace19b42fb85c90b960dd20ebc1a903ae005410741d796d6081c0eb8753091e0ec411243e388ba043a1ebc4cb070906a600a81a907ae0c1400a80b115f90f5e00a870d0ee21db4357874b0122211c1acc2c70ed10b762478a9b0bea16ac2e485cb16d610741f185f6844b17d456b89a30bee129c45a85c90b960acc1eb82248597050416e41d3803a007c15c4181802a03440e987e10d961ddc38e87a70302204c5198847092a1cf45b987910d3209620c0c1d30f4e1c7400a877703021aa40eb875a83a70604216801505961dac388879f048a074a165c181002a0b2c1ac843796261c9a1acc42f085a0d6422b83b30fae09144bd43b3891e2dac1d98a3710762c4c4b88a7f134617dc3fa85c90b9610dc159445793221da41758af9110d0d662008359091e075c5198764886f159c1bac1b7050205241f1435981a21abc3b6874b0f02)) (q (ReplayFast.packedGroup 6 0x1c1405f84230dcd02fe2e086f70d3e134a02ac031145d013e05f80551636013a05fc1c100aa1d342e686ed11d901560e08055009e069405f809d015211f40eb82f304ae0cdc09d839907c5070602a81c1017e0c141998257013a117415741c1838a013c0d289d700aa17540688401060a11f40e080bf0276027419b82af04ae07c20e2c055017e027416f40bf809e281455180be833f04f434e8696817f013c4bc83b1034a128402a85d50439022e57f877880ab1624095404f8b1204ac0d284a1009e20d405f83cb12d2015423e808b11aa067c38c8792833f069402a84a10762074c199833504be04841b8408b8762074c399808f0e5501560d284a10116013c357877100aa1da205fc307066609342b740558b9a0f12027c1cd034a00c42c4812b13ae15cc0b0847d05e6015427484eb09ee20d421c849505e61d0439f873506ba06dc020827711be067c0e2804f00fa07b202ac58902560bcc0d2847d039a058428589d709420cbc2cf805504be093412e866d092a258405f81270bee15a427140bf8762074c179805b0caa0d7405f8399037e02740b9891a84bb0bcc4b4825c80ab162409581a50942142c1d885d5066e04841dd80550ada05342f985910b26190c31085c90b960ea42ee8a2708ce2b621ddc589034a1284095850b03a60bcc23e89930775167e0e98257066e264c1dd856d0b210eee09083bb0b2915ce587859e892b281c24a425d84ba1caa090c12114fa16b415a450b8b1204ac04581a508fa0bcc41a8b26817f15a405f408b8b12069425085d70a160ccc12f824d066a04ec41a812b0ade11f418385730b9a0a2c04545738762069425083350d66173a2b7c3b10e5e1a9c2b9450b8bae142c0d284a10b1204ac1998257049a0ec42b788d70e9a1aac2b945d7906a069425083b1164a0ccc126825f066a1a9c2e7c31b06e2168e09089aa8b3f20d43a2450b8a160694250833313ae093438b86a30e1e15ce18d86b48a171624285456f8e5e263c55043cb834a12840e686ef0b9a1bdc34f83c58e3217d418dc335066601d418d41cd8b12073409540e5832a03920fbc71703ed00ae020802a861702ac58642098b8e08220fbc71303ed06e62e081b8824b0f2c185402b805604921ddc3c50775000e0ea80028433259c10c4567860e2ac213bc2f304ed008601088b28aa311cc49743bd82d22ae214cc0b111c90136026829886bf0ef41af41cd906a0732285c12b034a0ccc12d82570e1211f417988d50e3d13be01d81e889c72a5c4ab43e387c61d7224ac8d50c910d761ae81b70e7d0f8e4ef85e886d7028c0f1c28f0541006e00d801f0d46096c27c81e2849723fc324412b834a12841b586df0f8a1fd4415841b025602a44bc821d837217d454583e2834f02a451282a082570dac095876482f7092c15a412b86d622ec095836b1056069425085690dda263c2fb87990666095c3a3821d02f6069c42c441b86d620ac36f87f51176069425085690bee0ccc19a812304be09341b840bf817e17cc2fb85ad08360ad21b5c36b0f821fb436b812b03aa07f6521845b08c6170451985f306660cd424a822903fa213a1b5c5c10be60dac2ec41bb890e26ea095c12b037620aa0dcc5c90b9606e21f1c5f30bea15b426b41bb93ae1c9a0dcc5ab07c504ae09581b90e461b5c3f687c1037606e43f687230dae1704269c1a5094210da0dcc9d70d461c4c38b85c11486175c22d8333066a29f4327412b825606e4536443783b617d20dcc12b13ae24e2095c12b086e1c9c36f87c50fea20ac277825b0ad2164c2c883a90dda17242e584e30c0e06e406f8338886f170418187230fda1f042ec8aed0b82176452183af08b6211c575412b825620ac3828765131e0ba64e587988257150409587230ec21c0c3f385508257275c385812b0e120ba44c7870e87e7275c38f40318062195c01883f3102e10dc434881887e70fcc0184437834a00c44a685b70fa213a4546438984561dea181c5c10dd9037e09e84368063069401884d310b6134c06f8031034a0c0c385838916360694130803087131c8c373843511720e2439043038e460ccc12b87090606238a269c71f01bf069406f8a41034a037c26980d10086046206fc1a50062037c285885b13ae1f52285c7d101bf134c0d280310a1600d405480d10baa100413080df0acb04ec23e81c08a170694018850b12a2216c2a283328a171d7401889510349134e269850b034a00c442d86fe8a2f0bb42f185e507b2150c23583a0896b11f449d4389931e2bcc130c47d12c908ce3a381030712274a018c03114c600c413085650a2e069438f850d0b6a185422a85ed135e14c4286810315e6132c11983e9096a225228bc5170acb09842b3856487132bcc0c383888acf0a6c06a85c114f202a450281ba8acb00c40d289f10cee1bdc37985c10b121c044d78a4308c6116c4238aeb0ade17ca130c03104c229aa021c4310532010a130c03111420982296c2b70ef109863ae8261108e1cfa18dc12306e1062609e8188806300c418d8a6086d71634199426186020984154431b8062275c53a422593961d720eec1dd020107fe00b8670837704044e9828d03260cd45498a91165900c601881bb0e4e20ac41282250f0106ee2e081bb0e461bb4390408f90be258419a885d0242023a0ddc0310376275c0ff41bb93ae) (q (ReplayFast.packedGroup 6 0x41e0a681aa8123118c22d85c1009e005425084370d76156a02ac41b00aa013c0e0801503aa098c16f87f50dbe1d1c0488333066a01d408387990b9a17cc53e8444812309d402081ef012223843c08765036219b216fc26303aa06ae00a84a10b82013c0d54263829a1b8443681c0829b170453c801509421704521845b08c60ccc19a858504aa091c53e814d06e2190c35d860683df14442198041096607bc314410785de041a02ac0550382013c381825990b6005202ac6f70de61a7c00a84a100aa1c1211dc181046b02ac0ca82a48303060443140918a3a02420e0c1c10ffd086e019872a83fb00cc384412183a60ec45498335024209620e0c04f002a12840e086cf0fca206423e82870e7e2b0c19a81230b45070600a84a10d9e1ef43f28055103906ae2f98333066a08a403a8a7d04c60e540a640558b82013c21b81fc802b17b41978015034a1bea015c02b00a9024602089328087010c048411f891a185423180c9866a0ccc09e84568087010c44440918086206a042c4df0571010e06480430c6a06ac018894d07220242021c08514ea021426480c9038219d440c811f153e02140218a44810b010c06481c10cea047c068836d010a086c38e872113661c8a10dc80b10322a7c08f41c5891e101a042c42b0109070608f81c106ba010c0d583e500621c1c12d824f04360f120e0c0c9038210ac2dc40858a260d6c04241c185be17040e0897107c90706018871b0192233c17840679342019c11d8660835703240e2842b119a06ac11a81c0812317b4197809105d106ae0d5880a838307140e080c90856233212fc99b13fd07160d5832f00621ff43fd845c838303240e2842b0382224c0d5825e85bf00c440341c18192070415ec5130b6d070606483f30a3e24840e041ab81922534021c0c900860af40d540438192047c06880430a810af623b883684330c0438441ab819229040e240c98356032444441ab9036032616f82190356047c15e839307322bcc1d4831b0a2a13242dd883501920f4c208892e8733145426485bb10d20e64064883510e6203a1ccc3d308222dda1c9c219057a14541c982de857b047c15e830390e6202a17ac76f04561d4a15ec2df057a06aa16fc2190cae071210dc8f30e7508660d5811f05be086457985cd05ea00c438d821b077625c438e421b84360bd619782f500620c0c22e83990753153424185e08733275c18dc991101d0c0e42d831b05e10bd617a830511450bd64a886a907320f2a178c9d70789086610c80310e36086c498847f08de0f5a10dc5ed09922c0a10cc21b05ea100413082f10f9e2a7c10c87d485e3100410c82610606203c57a874305e22c1a181c2610752096c27d803503ca063c264867d0191086e17688a312a2086c3ea8a9f0f9d086e451895101a20e34264821b06060adc41042df8356047c1e18af300620efc38d842309420b7a1dfc3bf07c6110c19a81470eb615d44ee873c88bb17b40488758888700c42e684430ffd0efe1df80310b9a117438d8443884e11d4221833488bb071440c8475084e173412d8337088704ec26084890be90f8e35483e28847264438e43e392a20f8a1f2c0310ff90f8e01889910ff90e661e2803107321ff21e5c0310f990f160188802878707141e1840104310f0e0e282bd077f206438f825b0e0e202a1d4c3990eb50c0e2f68b0306060e660a3848f0b010e361548a111162268218dc42708ea13642da42f5806217b4197875904c2024216fc71d057b109c17a42af935e290c1d784431669097622c821d8a7614d451341ab835622240d5881a83e3162c33c83e4835706ac0f882df102623d424782bc83e30b7c32b81ab0e4e06ac16f87d90062201c21388a7105623d427d8a8c83570b7c08f831b04ba07c410e8b130eee08ac3ad81ab141108760688a111156002a0f8c25d06360b7c08f821d09922c4c157884703e10c0e3e78777056e2032157cb13055e170436587bb101a0cd44f9838d0311097616f831b07320c6c16f811f04ba2bcc2648427114e0c0c39188210faa13d41b28035066a04ec5198489097e0f541bc4303931e275c390425d86360b7c12e84c9084e229c08f83030e4620843ea803509ea084c0c7824f03c90c0e41a83030295097618d82df0732097213bc0c304ed0e6621388b684bb0c6c21382df023e0e6412e870b114e22e43af89d707510eee21388a687532c443be439996460b7a18dc2df0cae2284018831b0e350e363428ae9013e189a1aec0310e350c6e4eb880285d300c43ac42df903a07141c6825e855f170453c42778fd627fa12fcb131015097621387b6843b2c4c38e41f18eb62b8c50141cd87d2155c1e141c1809e1ffa08fc1c1023e22220e0c11f103500ce2aa84b4805f00bc019411f8382047a0e2c0310ffd047e0e286e7023e22dc37f41c5823e1bfc45384ec823f00c437d86ff023e2284381411f823e23c20e0c5ed065e27c400a411f88562a9437a40ef875e047a05fc64d099a1ffa02ac8bb126a015405883be80ab17040d284a10fca1b3c21b402b80aa02fc0e080ef0382069420d81c509ba1c7c1b6802b039907b627887d0839b06942508a7913e61f445b4831b12d5071626e85c10e4e0db401587d909e20d94268402b8866147401541c1838206942508a79086e1f9c42386a6838317342e082e8817f) (ReplayFast.packedGroup 6 0x73c3bd836500e312242b5401b8036030c03882690fa501c617582b702961b541028071064225f442480d7037107764eb877c817b000c05e80d1071a0bac57981ad03ba1c8c4ec821883bb0c0432b8819106a1cfa0d6c58910d229ba05ec003017a0bac57981dd0cae1f2c3bc40bd817a2bcc0d681dd8f961c3205ec0bd035a1c8c41a8438835b16dc47f81218a2a192205ec86910e61c742c4812110d2013446781cf0e2a1f7c390404f866a0ccc09e8143034a196a001c003017a013c1808747108e000c05e804f020f1c9c06889c6809f041c06882eb035a2a4419a8333027604f4124804e835b0c0417580d116d20cd4199813d035a171c2ed846303ba086445588de83bb044c0a1813d00662da42c2824708ae2b541a680d314ad06b63c3878b034a1cba083c3010e8a211c06884e50e4902f608386df0fea1f143c082eb017a1e62083c87300560c045b48335066600cc09e814303de1db43b881a50e59037e1948849026206b420c899e80371f2c579400381be006c4178003011b21cc409400381a2041c370840113ae20ac19a83330276090c1278747007e0c9c18f89cf011a000c1f8846d147e1bc2083ca1b0e4d006e06f80d1145e21cc5b48335066604ec09e814300361eec3f086cd03fe0694124873d089e013a00dc335028604f409d833301a2006c124804f063e121c18f81dc809f00cc5b48401000611541dc85db0bbe2b641d685c30b8e1e2c457401b866a050c09e8333020e00cc0fe81d70a66013c1268a65109a006a083ca110666090c19a813b020e0c9c18f81f5139e023424c85f907e20e8429585a4820f0344508810700be19820ffc9e50e3902361cb808c83fb1c8c47f88ea83eb284419281f5139d0776337888300e1037e0ee86df0fea1f143c080c3135627fc15c833506660a4c113813d0286051c36280de83ef17fc190897d03eb21240dcc86f08da06e20eec02b080203440ee8b69066a0ccc019813b027a050c0a381ef0eda1dc40d2872d058e0b542ed845500061e0c38641ef96d2030c13b82d705720f1c1fa82270d0507763bf87cb10e6204457986dd05ae12242ff832112fa21245a281dd0b5a27fa0eec4890bb2176c29c845510de20a20edc333152a06a205ec291056a0acc4f08335066602f406982270286037c315863915a20b3407c82a7088e102a0ebc03304ae01d42c2824715a506e62fd8579074206b623d89b88353013c019864e834b01d401984568347154c1d040e1893e17f2053c3e10959012e2a984850bc100fe41585b30dc21004053806100be05941f885ff0bfa166c24485790af61bc423d804b0d2210fc01f89ab017603820cfc5030d961eec36687e10152100406882a1147216b414584630f22274c4d385d9030e005c298838b00a21cf413d81a282270f24089414d8b3617fc2fe84890af615e43af89c50ec61ab4053847b02ca05320c2c1a90e9905c62a286570eb905360b8896b0ea504ae3a585030eed006e00d87170e260282090c77d10d21c32089c3c70ad5041e2ff8489093626ac03480bb0479029e2ff85fd093627e2050c0330a66013c457864f151d00fe136803e811b11ec025888080eb118c02a40718bfa0b640c2820080ab14ec2ef404f88c61d5a019c5c5091900ae02a8335027a0ccc03a804f005600cc0d284a10dbe1e643e285cd0be617d4114814d0312037c05080a710c618e414b890f059901560218335027a04ec1998075009e00ac019812b080203442e08a43135e17cc22a845b08c614c42b182290a4a000c56a80a1014e279c02a81f70e1d015612185110b41013e0158033034a12840278333066a01d409e8107011a1b7c3b287c500e202a4124824703720152046c107066a04f41998075005600cc2e08a43135e17cc22d84630452149456a80a9011a1aac3a88456820f0ccc015810702261c9c1278b4a822700ac19a810705d61b7c09e833300ea069425081130e8e091c0a6809d0501041e19a813d066601d401580330b82290c4d785f308b6118c114852515aa027405080a7020e0484532824f033d04860d689e6820f0bac4c489e680e300ac01986df0eca1f1405489d30202269c1468017012219ac0c4833900e22862048c1ff13a5023605481d6806729e42e087f480570694250804f0baa024401981070b9a040c54a83b106660cd42f986ab0ea200ac03a8229011a06ac17141078f2e216c3c940338066076c5024033812200cc199804f034a075419a8075027a12840838121048e17540a681db813a25fa0d5c29703ea26920a6c3b115460232090c3b1060a23cc39786a70b9a0f6a083c075076217543e086d70f2e173418285f304520f7c046409184c20692046c1b909ae17d2019c1a5080200cc2ea80d10aca0cd2019c1a5009e02340198091020e1c2c0fe847d13a624c452e4107806602345488a9307620ccc19a824f027a1cac353873303ba161a048c7610e86250c3914033811a06940278205005602a4506845516ee00cc40c408d834a013c04685170e86211c391408d85da013c479820e80ab17cc02a85f4807f00fc046405595161112015c21b0ec100560e0804f15be005412c81c0802b02441318747009e070412986e100aa1c9c36f87f508360054250812103b610dc3c089a30b9a00ac3cc8765137e09ea048c14d020e17045218a790121)))) (q (q (ReplayFast.packedGroup 6 0x1b420a1ca110d6104ee17380df068609f445f412b854202ac051812a825b02ac4d38017054904ae0c0807482470c2416c410d85ca048c0b18875117e0432091c34302460d22093c0fb1281048e14188be823f0bfc54c401b87de018428e85a70472006a08dc2ff0bc5025603d8094810314bc040411988be177a089c47d1181030606080d9024620e2086c26f068104261a483430626223200ac0030029041e0e184ef167503be2e38291056a0b3402385d90bb6025c22380ee8207176c12e85d880fb063c03e409f813e078a03ec53900fa0a7a03ac58500ea00cc4fb40e188a2280206fc349068205a445f40d78a32234a06ac8eb099a2062027c04f053d02be2e08a330be60ccc4d7858d055d008620f841d018e008204ac5850da5024e06c80dd001a02bc04a80930b61034e01283a68193176c2e38792817b049c4b0407b80f6065434240a1869a0d3c2104091848e0cca046c9f70b8a1b4a03dc67100f501f62d685d880f70a8404f818080e311ec236863a8057046c03d8116800700ac001881f000600ac5704051844e0cca00dc3ef13d5000e00d80a900a2006c00189651635014622a8a0c809f0a2414587688037006c028801b00062554103804f106a1d82027c47d0bc21ab40258543138a12642fd857f0b2e2124261403f8fde14042a188188037006c01f404d825a0ca201fc0030606253c239830507b2178c2a383a080372544001c003003602343b2804d007e20bc0278ae50fb1013e40e84c9009e20ac01f882f059e1c9c12d8331028604f41ab818f0e8e064c0c587c50fea1b7c081866b15e6088c18f891f01c1013e01f882f015221a439386f9103a1b84119403f8f8a1fd436f803f10560ccc1268335027a069a01fc0d1020216241458799063e00fa026c76504561e0200dc00300360134027405190e61d6a027c873033e1d6a026c00300360134027807d00a210040688335066604ec09e814300e22da430a845508b6118c048843114820f9c2608499036a20644eb824d0e2e2cbc1c240918faa275c38a407180e201f2028c94d066a0ccc30a813d08b6118c0288b690f6a1f2432787d480a318542318657015210040688b69135206d41aa87e500a2206203ec1710665013e026887710d2233c02780a916d20cd419980710f6a1f2438a82490c4e0622038c0d502260cd40a1813d06661854231845b16d203244d4836b13a604041aa8177145a19ac3258249032d013e385875f119e1d4c27a80350d561d542c484a1066a0ccc548813d04920d941bb837906a607c2026c40101a2013406f80a902020ccc146828f066a04f40a189d3140a269c0da81d7002e0244516864b032e096c12487ed031101360268aad02020ccc2d6828b13a617640c3853104161324368873f04f61e4a026c40101a201341b7804f01be02a40808a39051a0a3c23189d3140a269c0da8070809f01341f5804f01522a8c054836f16d218542318101051a0a3c4e989a700e3005c557404f8eaa1aac3a88335066604f412181a5009e176429885a90a1e1d72027c72b0b8e0612026c04d01be013c19a8333027a050c0388b6900fa040414689a90226274c0d48017104219ac278888480fb2da409e87f1035220a2038c335027a0ccc3e486bf0faa0934050404d809a013c026840101a210fc5b48615066a115409d84c1098e1a44244849907d204042b585ad05160f1c08f807107420d940be878880e31e5436a810d0e81013e1a589a8809b16243aa86ab0ea21d8c3a9875f09e20cd41998885009e00d403e401b8006006c03880d3017a0cbc02680d70456037e3aa86ab0ea2076c3b0404d809a073c28d857b144624b43128853039225f43fb832880e301c406980bd886216e2038c071017a035e3a5876d0d5e1dc43b782c30ef902f611587530fbe1d7a038c0d3017a1d2c3b7877b0d620d940818af300e207da05ec4030b661ab43a9875f056e1f2c3858af30a360534190897d109206e42fc88528037034c05e80d7003502f619a813d0179034e43980d281af0fac19a8333027604f412180d70e961db43578771015218544d381a508aa0d443968a89039a28fc24c899e81af0cd40a1813d00660ccc250802b03dd034e3ad8403025502f619980bd0e961db435787710efa09340d340bd83a6100c3aa875103521d8200dc4a10056006c2648335066600cc09e814303de1de200dc40101a210fc19a813b00360bd41fb83650ad6122413b84c114961d2a00dc3890ebd000e00d83fd0e8e211c00140678a3216da001c01b020e006c001808d0f02019c572878115ce1c9a033c4130f961e6200dc003017a006c0338873108e0642033c0d300ce227c08c40678b6e13a42dc843103aa034403389d70faa1d0c01a824f136d034e2db84e90b7210c40ea80d110ee2284033873f049e153c3e8407d82760fdc1b2896b08420de424480d307aa27f422a84c280cf0c0415489a10342019c0e8401b817a000c00d807d03ba21cc3e586cd101e2bcc41a8b4c80fb01f4439877680fb075420080d110e61f2c3668af305d6035c34d85050af6073c3fb843b06fa17ec2fe85a7080a25f4084807d089a2bea06bc0c304d2203200dc0bd0006006c0ee801b0f962bcc4eb88470425006e0ea832f009a233c0e7801b0d621dbc06b81f70d6217ec2ff85790afe037a06bc1d5009a) (q (ReplayFast.packedGroup 6 0x95e1a38a4900c5044617b8167022103660b7815b01b106660e583a0811b0664046418983320622047c199011d04ae0cc812a8207066408140ef833203ba00cc1990031003e0cc800e810306640404075833201d2129c19910ad00be0cc802e81cb0664072424f83320eca04cc199013109260cc852684870664165423d83320dc211cc1990cd508de0cc88ae84670664575422f833219ca114c1990c11088e0cc861284430664303421d8332188a02dc19900b5086e0cc858a843306644fb42138332161a107c1990a6d05de0bb811083e709f431e887903e507be0ea8064811307c404481ee841707241004207834216e2100c1dd074107fe0d285e481b3008c03180d90b4d021e1978086821305a408441fd894210120fbc4c515b907d62618adc83e3130456e41ef897a2b720f1c4c715b905ae0b58adc82df05bc56e415582aa2b720acc15915b9056e0ad8adc83bb11ac56e416d82da2b720edc4b715b9075e25d8adc83ab0fc456e41d187d62b720e7c4b115b9073624d8adc8397126456e41c988f22b720dcc47715b905860b08adc82cb059456e41b588fa2b720d4c4af15b9069e2148adc834b11d456e41a1886a2b720cfc42715b9059e0b38adc8323109456e418f8086287a0c4ca4308b211841698456830b09cc132802280bb05140e389ed120d00ae015805d022d060e18a89cd037505de0bb815700c501ce03985fa82fb060c15f402980520b6a0bdc2e706120b644e8800712a604a6117812882ef04441a083110289037e17380de82e3030c1a3414d8196008a07fc9fb1676053402f80fe821309f45344007800e042209dc0070275053e0038582821b001c086414d800e20ca06fc00701bd052e003844e81d7001c07540dd800e03720a3c007166505160038b428287001c4464129800e04a2090c00704d90446003890281cf001c4fa40c3800e044204ac007139d01a6003897c80cb001c4a34063800e245202ec007046d00a600388be804f001c4364025800e030a011c00700d100662e385d912520824223821c8017001c005400f8b820252004c57f062e180a003c009001e001c0908028801f00240038019001e18fc2158144801f0064004800710e2003a00cc0190012231c0048641000e002432488a113ae23aa00cc0090032196432080230c92052c01288e5150a050a012c007005216e4003850d00ca017415588d901ce0a12011c025001200640118658804b050c0048289052223941708af28047057c00480270cbe017403280631192008c01280e9013a051c47282f9076a19720a3c023004a0dd4074411385fe197200cc009003218fc00382bd028d009e0038009022610c421a863f001f19640138641001e19220a3c0090c9105164668648822716e4003c0070db9006e26e801a80d72d2403540eb908201aa06ec9bd00d5036e43b806a81b315f403540d3839601aa061c4dd0cd10306284806a816b137429040938a0e01aa042c4e700d501ce2bd806a80e3133c035406f89ba0db2016c50500d5006600c86a4804f001c01386dc8053001c2db86dc804f195c36840198da2003e0a182b70619001e0a186bd0d86006400786ad011e1ae40a1800f0d5a0a24003802300120094150809d02ce009c014864c804f001c00786ad02860a241508009013a009c32c822b0285009e21480268053100c07486a0804f008c0128974801f01740328063001e232400380290d4210a405a8023004a03ac4e080268053050c02e806500c61f2c11082eb001e0174032806314062322013c05d00ca018c00788c904821ae2007c00f004e0bdc35c4027800e008c00480250006009c350400f8012003c46380030d42001c0118025004f1fcc0b080e880230edc1e6400f87ee100414d8007028616cc0048167001e196406182d708421224008802702261b8426084c3087e0e0c1b7814305ae12243608a890db2030c26084c307aa0dfc014858f0ac6288c042806a80530024298853911be136c368402788aa0e7415540118286002414d800f0cb20b5c244800702ce00a401384e90022027403786a5005a13cc27c80710daa1b642bb84e680df2624368402d8d4a12e427c8a890db100460a183f701861084003832f09420304206865301b2036c1b9806f0022053c3318644800f00240038143005a027442e8298805b00b400488c71382299c003402d800e050c007815f0046009450e400f82be008c0048025053203a2003c143001201cc2d9843d0802001c04e8ab302e1001e00481430cbe19642d98073087a030c069841f000e03740a386b912961b84251825f0285001e004865f0286196406185b300e610f4069841f0922100435e801913fe08ac15c85ad05260a5401686a5029a003c1e78007028a18c4049414d828606f40a5402d82861af4361802c81a7050c2d789fe801f050c006800f01b2246c0a386ad0da21ae417b898880e701cc0a680d3013a00244fe8ab281a702740b8814280e705340a1800901a6196432f86bd0d8600640618177028e20ec06c80dd095a003403982b902f60cdc113862282ef0024069865902861ae44b7822b0d590536004865f01a619640a6809d08aa105c32680a908be1ab44a786e0829b050c06180d9094620e2069c14d01a505c642e86ac829b050c0a687e30d590536004829b0532034a0a5c6d50992) (ReplayFast.packedGroup 6 0x10e11e807b042500c612684a50a7900b614588550b8e24a402c8860804b00940188480804b036c02581ad0b12010c48e8025008a00b4086814f15e6017c1208af1037d017e4ee8900809706b4031803111420192016c05f0b6e018c021891d0062143428d802d0e3e012c033890102220192033c0a914ba0a92031c06710c9017e06e8a128097010c48e815703c6048a022ca630b12010c042891c804b0094450881e808700940c74031804e21a406b887101b600c40128589037e207c5c787d0806300942d98043034200c415880250b7a018c1378045021a0cb2022c1a10b7a018c137816d00be00c415880cf008900c601881a101ae012c2df85bd00c609bc06680310342035c025816d0b7e16f4031826f00be00940ea811303ed0336061877880bf017c09a804480c705b4031859d026e07da025c0250b66010a018c03110e2284a018c025103e012c018891d0ef20bfc0bb404b96a6207a012c0cd048a092401289011142127440e845f044a0322012c027028a012c012891d108e052a025c0cd004a2474068824f103a21a438f804b07422bdc42381fa849f09241fb84fe849302fc438824591b603340128873123904265628109074108ee0fd823a840f060403b40cd804a081c45080dd0121019629686fe804b2284012828300ca17f42cc85b6804b009437f88690e3e036c03387d1019a14b20a2c8690e3d009606b80db0fa2051401283150e3e09143bc402581b6146c01241458a520512092c4030dfd03461cf8124819b249406680d0848707743d1409181221ffa11fc1fd0741002e11f800a812302443d4418f8b66063a020c0411209053e0a7890481ff03fc4824185830a2412043c08712090816102883c847f24dc482423b91e6241211cc287120908de2b3890484631d244824147828e2412116ca07120908a64ce890481cf039c482422391de241210cca31120901260248904841b099c48241fd8a9624120fdc307120907ce138890483d3157c482419b833624120f3c2751209078e17d890483c30bbc48241d786022412015c4730055074e145829f040600640c681951631074652a89ae810b0bfc042811a81bf07ec4824037806e037a0e4c22d0cd905160a283468313062449841c78ae20b4c199824d042503660f880890099024e0e8809301b106be10585e080b3118402c418983ba07240d74103838e17040c4810304860ce20e3c5c113e602ba0e2c8d512090706299823680db115417b806c837f284c401414b82962412021c81f00861ea204cc5511209024600186fe80ab1dcc048809908c201520abc279120904de02f8157026e01120c1c183028a0c5c135834083570d0c1a4832d026a08c4011419f85fa24120c1c34306920c640a1417982920cdc1698255043905260a08149043905c620483fb07f2094a092c579024a185a0b2c15502c905660ac80be812f1734144855d059a06ac2fa8493053e025c225819503b1056645282ff123900de01b813a82730a8c05c830b081e246a053c149014d04a600181c081d325b407441258bfa04e40fe400d801a004c0f0406d82c201b2091c1670691044e1e881e28217274409481228013002412781f4821311fc2f040f1952208e206ec19f0b7103461d186650b6d032e0e581dd03e901762e68ac8808309944ae401b801605fc068805d000e0494065804101d203c400d82c10676030c0e1810b0212075c4754041824a017401d81e702e1006e06e80cb024a070c02e8007030603440ac804101e210b400d834704fe20b44018af10225006e06183090676006c18e882c82b3056409240cb824a071c065412580ba001c092814306760b120acc1c302b1032e06582bb139a008a0acc18302b20372068c18301ba034432b88fb1582207a068c05d030603740df8125068e06c40e180c302f203420dfc05d000e09f419d81ba82f313ac16e864680bb00dc02e40d181ba060c4188aa50fae03444ac81f282b318fc48b8646824b07a402e803b02e1043e0d381b904a1031e0b58159004501d611d80748067117c01940c590c20b4c04ac18d10c601de03b8332810b1794239803e80f3100400a404d8bf617fc04a8069047e013203bc255048e084a036c0b106860d2408b813100c5016e0c8805383a2078a01bc26b028900be03b84a88043010421680f28003071424781d316d620e44b885f71346031c06285ab0b9617242b182b3083a06c4116836309be021409284e9094e014c10d805b0042092430c865507560dec0178037000206fa029c48f12e2172c0e98b6b0bee172441c80c713460acc11685ab083a137c09284a7095606c42b18363010a13a40628b1300a601e4346806d06f60eac0878223045208642ca867f0d0e11a41aa853f10c605cc0bc820c80ef01dc253405380a6123c5b589710bee01e42d585cb0b9210740928367094e199c30582210d1e0ebc2ca849684df05b41a34079891e01e20b7c1a7082d056e003816f02b609b60a1834084d309fc0b7834084c31494130426388aa176a11dc36b047500ce01985db14b6177c4cd85c3075a04ac11941a5834a1782130c4f1123105960b2802284bf156412c425d88e6253a10bc231042d09660e485e082df030c0b78006849f056c0b7802283af07540eb8170829f0bec0a7405980b2093a07ec3af0a4a08ca015c0fd0055))) (q (ReplayFast.packedGroup 6 0x784021c2290c9100e601c804280d320743de80ef0ef1000600087788067211c3d44031806600c4011405f8182034c0f5405188e2105a027c0b303721052022c1f10112055401140438bfe287a01cc1cd143d00ce18c8a1e80630c5c50f402f864a287a015c30f143d007e18a8a1e803b0c7c50f4017888e0762009c33d0215004603f8010800b0a2c00181c705420a7c306861100260012001c02710e6000c199824704aa1ef43678335027a010a001c003002e1b3c3de881d10e6027c08287930b8e0a2c54a8203008a21844948855014a15841d7817505a2111c23280f90c3e1a0200bc003017e005c23781fb0bc9005e1188237047d005605f8901002a005c015801d15b21ef422a8931003d007605f801d06d608d401780730656007e41a80d4803b007400f8a210d5d00be1458441018900ae0158017017e240400a8031006600bc01c81fb013100e62548289088219b40b9813900a20522017c9010062005400b802b006602fc0fd8455038a08e406a802f05160dac0968441038e218c0b982b30ef100ce02f80be8057005c05f8901002a00c4430802b10be0d62017c455014500ae11a82a510be013c04e876d0d5e0bcc0158033028212a422a808a802f02fc480801500f200c400188db00ee07ec169801710c201a40358455090a11cc01784a70546283c0558081010e00e406a80d106d100e60018b6907ba13e412d81df03ca00e430d8619017206cc10d4081810a26ac05d8080810f1c3c0438384810324fc462406b80ee024a00bc015017e2404018807703f601e400b81c50472028c06a80cd16d20dac09681c70f7a218a00bc9010062005403582d3017e01dc0fd807908aa129c1b4808701a2035433d8b6905462b6403c80170e1e071c066812d10c5005e29182a315b2062c0c981710a46005c1d2825307f228d414e80810ba21c3a035c2d300ee02fc51b89ab00be02ec15880bf00f2000c0358203019a0852035c0bf00f2000c46d893f00d5024e43080a280ef02fc51b82d300be0dac11a820680670a7c3388076802b00c405f890100661b7c3e28095046a00541b58a1f018a1e6403980930f0101ce1698072812b00cc3e286df017e24045a58799012a21841b5812d018d02563e286df0f322184169836b0101024e26a893e806300cc0188a5080e7025442f4031806624040508489017e01e4018807301aa185c2ff831f0f1a2b2a039c835017e24040fd8079006200cc05080a3090a01cc116831f04460e6a039c79309961e32035c085118901a65518ad90f0e027422a8146806302fc48080790066028400180b500e6035441a81fb06b20a2422080310de62a8c56c8787013a1154049821900d100c605f80bd014611542428473014e04e410e803109d601aa051c1fb038a1e4c11680ca806307240184073817e0284195866d003e01e42448073037a217c1fb8289017a16c4224885d00f217b4051823b01ca05e41c785d280f301e450f40cb838a192205ac28d01420a7c0c68359051a0a7c0b982b2814302fc1458861002a0dac0968a1f016a032c0508441038e033c062886303f605cc15980998ef202640db84cb133d033e3d78ad8814304b41b582d30406000c15880cd16d2071c30788630c3a0282066c00311b6080c04e8861059206340c581fb019a1c7c04c81b707ad03360fd80fe819702d405f812d06d61b7c3e28897038d02d605f812d06d60b4c43080d5016a1b7c3e28081018a031e4458560816b04b41b5823b016a24c422a8ad916d2031205ac6cf0f7a0312056c093143d01a60118069024d00ce05f845f0006176c3b9811914b616b42e183c106960eb419a83330442050431980ad0c3a2d9c0a0820f00662402056c9d50566089c0a4409381be257a043c31f044502160cd81c3020e29dc0c2405980b2295417288550f2501ee125875d065e230c00d8779010601642f6881d02760d240d581f310ba027403d40598106016440c827f153101660af89af0a720162041c183143d01ee1de815f023e0bfc0a1834302620812038c0a902b101660f9805880df074440e406780c21ffc36787bd02da019a036c009103a170403087ff0d9e1ef40b680670eba01b42ed406780ea021a031c0fd135d01762e081f8809b027c15280a50301002602681dd129201340ee89310012287c0308009143e01340ee893100c6019435a848908a603d402e875c80cb259c3c9406384ba01360c4804d00c60e842a981ae80c7002450f8543034a01863d481290ffd013602681b505fe179a026c3a103462ada004c06300c2154c0cc8065009a00240f785fe80cb01842a980630401018603181ae809b018412c804c80c3154c026c04d00c60e840e581dd01b10136031804d0396068c02681a90bc1013602681db0bf6165c2f0404d809a01943d4404d809a018c030800311b605ac10581f480c3018c0308109017d0186026806100c6154c1d0816501950136031820b009a07d2032c0631262097c12140638af217ec2a181a50af200940e680631386169410b81210046020c03281a900e201bc26580b506c20e1a032c5430bc1018e2a181cf0bc1017e1a6856a80b3078c1a4403b807603a2029c0c701e603b401d814c809706440498052803321844948019041206540c6822f01ee2142022c8610326062c5498a9501e100160cb80050159) (q (ReplayFast.packedGroup 6 0x360018011000a001c40e87bd0d9e040a001c00900020014005875d000e20743de86cf000601d4006826905ca00643c9400d800e207400881d10009000e008800b0eba1ea40308003037200fc37f400980220014005875d000e20743de86cf00120034007c00f0dfd0036003881d0022002457887ff002600040af80b3001a10b4079803d0c92030c0be400d8022002c3ae8007103a001400480151036004c0008a5d0e3e1ef436784fd10fa26bc145828d051e1dcc29d85350f26094c18482a5147a003200ac005002200940164009800a002c3ae8a5d0e3e00440008007103a1ef4367801302ce005440d807d1032002437f80750ffe06e402d804b0fa2277401a879305ca0c2455481e480130014003881d00161d7438f807d1032059c000806700da05dc0dc805b0166013c0f882e5001100560b38001000a001c40e8025103227643c982e5043d00460008005000e2074005875d0f7a1b3c0118011003e006c37f81d30f262aec172802902c609f419f4011802a1ffc011800100161d74003881d000a1ef436787a900061bfc05980111036122c01580210fa207b41b2801d0f26032414585c7008e080c430820907fe06540c68016803b007415f81b1160900ae4e087a8802300543ff800b0eba1ea400186ff01660044011c02300161d74003881d000a1ef4367871f14ba00ac37f8a4d08c201342c2808c805700ac3d48005000e2074005875d0e3e01f440c8001003e057c12b402b8e3e211c00240238002002c3ae802b00621ea401180030dfe058405981a700a600bc021403182ce007c1a38039028500ae009800500161d7438f802b0109004e38f8033000900060188001002500c60098007103a00143de80310802290c4d783af0a6a026c117403180161d7401886ff00f21de2016c00700dd004e3bc8013001601943ae401990aa14ec29a80188057059c01582e50685004e3bc8007103a00143de86cf002600b43d480550063043c009402d81660014005875d02be00b440c80810e3e09fc1a3803b006100b6005875d000e20742c4807d00b21c7a011c7ff002b002c3ae8007103a00143de86cf00e9004e3ff800b0eba1de41448007103a00143de86cf025500462178635064500160098011000e20743de8005002a170402e85db0ee6018a00ac007103a1ef402e8569015d0016005875d0026000c37f801502ba05440118011020a1e4c0028045005e001c40e87bd10c200b40c3871f00ae038c0204015802600dc40d800b002200540828793000a011440c8007103a171c3ae80030dfe02cc3de8861005a176c3b981870e3e11840f3802100be21543e8826104650016082879300161d740098011006e206c00a8401000e20743de86cf0b8e0a2c2ed8773000a1184023857115260702016c773005901160038068806f002c3ae801300061bfc01b80490ffe10bc022800b0eba004c00182510dfd0126003881d006e1e4c1088010806f002c3ae801300061bfc01b815d02a2008c0f080ac806f002c3ae801300061bfc01b80b3085e0144082889d01da03cc0978045082a04541c0835e808b001c40e813f0f2500de0088007103a02fc08282110f25004e08287930026264400840138f52004c0b1815303c600c40738340802700dc3d481e30686001c40e87a90f26171c1318012806f1ea40158036808713840dd403783c6010a008c00b0eba004400186ff021e00da01fc0b302dd00de003881d00161d7400880bf006e01ac01f4037817e002c3ae8007103a00dc01fc5490f2500de197806100161d743de86cf003a023c3bc401180161d743d481e302ce04143c9828b006e1ffc0dc803f068a055c073820d0542027408b811d026607d40228191002100fe3d48167020a1e4c01b87ff0372002c3ae828b03c600fc3bc80c300920dd408e403f80161d743d48167020a1e4c01b87ff03c600fc032c22b0dfd00fe0dc81a7016601dc0f84037800e207400585490eb9004e005875d03c600c4024811d013a080a004c35f01c20452003c0370ef2019440c80070f52002c0048071002a004c3ae80030dfe1ef4367848312ce02cc01f879304060144430842d14ba065406287d107fe0d940754065800e01943d44071800e1ea440d80251032019641a80128013001c3d48013001220d440c4037800e1ea4005875d0f7a1b3c047401383f601ca003c01305fe00dc3bc800702c6054c061826c806f0cbc005875d051200dc37f8071054100de03f806500f6002c3ae80130f7a1b3c01b80970f2501fe005875d05120bfc009811b03e607f40f48a9907421bfc1f681010ffd0196032894b0ffd0196005875d00ca1bfc00980a900fe1de40bd82030f2501fe03f806580ca004a03dc2ff00161d74009807b02b61de437f81ff00f3100c3ff406585fe020a009c00b0eba01e452e80130dfe274c3ff829f05160192009c00b0eba01e438f801305ce0212009c71f00161d7403c80810ef2021c0b480c3068227740098792810f002c3ae821f010b27743c940818016297c3ae407f801604943ae4079833e01ca036c1a700d901de0708116805300a407d80228017002c3d482f700ed012e279804b09f901de154817f0c9100fe01f85e080170cbc03b800b033a0ab2005c00b108e1c7a005c32f03ae002c03bc0b1016e0242039c5e30bca0f640fe8b1c80d7) (ReplayFast.packedGroup 0 0x9c000800500161d74003881d0f7a1b3c0088009000600343d4801b001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h31 h43 h44 h50 h58 h59 h64 h66 h73 h78 h92 h113 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4135,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1072 u69 69),Z2117,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u71 Z365 71),Z1227,(R u78 Z2373 78),Z3749⟩,⟨(R u78 Z682 78),(R u78 Z1543 78),Z2675,Z3955⟩,⟨(R u65 Z849 65),Z1860,Z2847,Z4048⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1128,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3382⟩,⟨Z444,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2435,Z3896⟩,⟨(R u7 Z710 7),Z1594,Z2697,Z3994⟩,⟨Z895,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2907 u128 128),Z4068⟩⟩,⟨⟨Z187,Z1177,Z2276,Z3469⟩,⟨Z499,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2484 u128 128),Z3916⟩,⟨Z768,(R (R Z1654 u92 92) u128 128),Z2780,Z4012⟩,⟨Z943,(R u101 Z1940 101),(R u57 Z3106 57),Z4095⟩⟩,⟨⟨(R u71 Z321 71),Z1203,Z2343,Z3632⟩,⟨Z576,Z1527,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3936⟩,⟨(R u78 Z797 78),(R (R Z1763 u66 66) u97 97),Z2804,Z4030⟩,⟨(R (R Z994 u28 28) u148 148),Z2031,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1083,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u71 Z369 71),(R u57 Z1239 57),Z2382,Z3811⟩,⟨(R u78 Z693 78),Z1580,Z2680,Z3980⟩,⟨Z865,Z1868,Z2859,Z4053⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4162,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1139 7),Z2262,Z3388⟩,⟨Z456,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u71 Z733 71),Z1600,(R u101 Z2729 101),Z3998⟩,⟨Z903,(R u37 Z1908 37),(R Z2911 u128 128),(R Z4073 u50 50)⟩⟩,⟨⟨(R u78 Z287 78),Z1187,(R u37 Z2290 37),Z3475⟩,⟨Z514,Z1447,(R u121 (R u113 Z2516 113) 121),Z3922⟩,⟨Z778,(R (R Z1658 u92 92) u128 128),Z2786,Z4016⟩,⟨Z950,(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57),Z4103⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1212,(R Z2354 u14 14),Z3645⟩,⟨(R Z593 u92 92),Z1531,Z2647,Z3941⟩,⟨Z801,(R (R Z1813 u97 97) u107 107),Z2811,Z4034⟩,⟨(R Z1017 u92 92),Z2051,(R (R Z3209 u122 122) u125 125),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4150,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1105,Z2154,Z3323⟩,⟨(R u1 Z392 1),(R u57 Z1248 57),(R u43 Z2389 43),Z3823⟩,⟨(R u78 Z698 78),Z1584,Z2686,Z3984⟩,⟨Z876,(R u37 Z1885 37),(R (R Z2881 u64 64) u184 184),Z4058⟩⟩,⟨⟨⟨Z158,Z4166,Z158,Z158⟩,(R u71 Z1163 71),Z2266,Z3417⟩,⟨(R u78 Z478 78),Z1341,Z2463,Z3906⟩,⟨(R u71 Z745 71),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),Z2753,Z4002⟩,⟨Z917,(R u37 Z1915 37),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4077⟩⟩,⟨⟨(R u7 Z303 7),Z1194,(R u101 Z2317 101),Z3496⟩,⟨Z546,(R (R Z1472 u30 30) u157 157),(R u121 (R u113 Z2529 113) 121),(R Z3928 u50 50)⟩,⟨(R u78 Z785 78),Z1712,Z2792,Z4020⟩,⟨Z966,(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57),(R Z4108 u50 50)⟩⟩,⟨⟨(R u7 Z340 7),Z1219,(R u78 Z2362 78),Z3665⟩,⟨(R Z597 u92 92),Z1535,Z2655,Z3945⟩,⟨Z811,Z1819,Z2821,Z4039⟩,⟨(R Z1021 u92 92),Z2057,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4126⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4154 u50 50),Z88,Z88⟩,Z1123,(R (R Z2167 u105 105) u122 122),Z3351⟩,⟨(R u1 Z401 1),(R u57 Z1254 57),Z2411,Z3866⟩,⟨(R u78 Z702 78),Z1589,Z2690,Z3989⟩,⟨(R Z889 u50 50),(R u101 Z1892 101),Z2892,Z4063⟩⟩,⟨⟨Z163,(R u71 Z1171 71),(R Z2270 u107 107),Z3443⟩,⟨(R (R Z490 u66 66) u73 73),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2476,Z3910⟩,⟨(R u71 Z751 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2768,Z4007⟩,⟨Z924,(R u101 Z1936 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4085⟩⟩,⟨⟨(R u7 Z311 7),Z1199,Z2332,Z3525⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1495 u89 89) u125 125),(R u113 Z2570 113),Z3932⟩,⟨Z791,(R Z1737 u50 50),Z2796,Z4025⟩,⟨Z973,Z2025,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4112⟩⟩,⟨⟨(R u7 Z344 7),Z1223,Z2369,Z3689⟩,⟨(R (R Z621 u5 5) u14 14),Z1539,Z2665,Z3950⟩,⟨(R u1 Z823 1),(R (R Z1843 u44 44) u164 164),Z2834,(R Z4044 u50 50)⟩,⟨(R Z1046 u5 5),(R u57 Z2070 57),Z3257,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4136,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1075 u69 69),Z2124,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u71 Z366 71),Z1228,(R u78 Z2374 78),Z3756⟩,⟨(R u78 Z685 78),Z1544,Z2677,Z3956⟩,⟨(R u113 (R u65 Z853 65) 113),Z1861,Z2853,Z4049⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4159,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1129,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3384⟩,⟨Z450,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2439,Z3899⟩,⟨(R u7 Z714 7),Z1595,Z2700,Z3995⟩,⟨Z897,Z1905,Z2908,Z4069⟩⟩,⟨⟨(R Z188 u66 66),Z1182,(R u37 Z2278 37),Z3470⟩,⟨(R u43 Z503 43),(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2485 u128 128),Z3919⟩,⟨Z775,(R (R Z1655 u92 92) u128 128),Z2781,Z4013⟩,⟨Z945,Z1957,(R u57 Z3110 57),Z4097⟩⟩,⟨⟨(R u71 Z327 71),Z1205,Z2346,Z3635⟩,⟨Z577,Z1528,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3937⟩,⟨(R u78 Z798 78),Z1765,Z2806,Z4031⟩,⟨(R (R Z995 u28 28) u148 148),Z2034,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z4147 u50 50),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1089,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3319⟩,⟨(R u71 Z370 71),(R u57 Z1242 57),(R u43 Z2383 43),Z3816⟩,⟨(R u78 Z695 78),Z1581,Z2682,Z3981⟩,⟨Z866,Z1869,Z2862,Z4054⟩⟩,⟨⟨⟨Z141,Z4163,Z141,Z141⟩,(R u7 Z1141 7),Z2263,Z3390⟩,⟨Z460,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3903⟩,⟨(R u71 Z736 71),Z1603,(R u113 (R u101 Z2732 101) 113),Z3999⟩,⟨Z905,(R u37 Z1910 37),(R u57 Z2924 57),Z4074⟩⟩,⟨⟨(R u78 Z288 78),Z1189,(R u37 Z2291 37),Z3488⟩,⟨Z525,(R (R (R Z1469 u30 30) u31 31) u157 157),(R u121 (R u113 Z2519 113) 121),Z3925⟩,⟨(R Z779 u14 14),(R u37 (R u1 Z1666 1) 37),Z2788,Z4017⟩,⟨Z952,(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57),Z4104⟩⟩,⟨⟨Z334,Z1213,Z2358,Z3651⟩,⟨Z594,(R u78 Z1532 78),Z2652,Z3942⟩,⟨Z802,(R Z1814 u97 97),Z2813,Z4035⟩,⟨(R Z1018 u92 92),Z2054,(R (R Z3210 u122 122) u128 128),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4151,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1108,(R (R Z2164 u105 105) u122 122),Z3324⟩,⟨(R u1 Z395 1),(R u57 Z1250 57),Z2392,Z3824⟩,⟨(R u78 Z699 78),Z1585,Z2687,Z3985⟩,⟨Z878,(R u37 (R Z1888 u5 5) 37),(R (R Z2884 u64 64) u184 184),(R Z4059 u50 50)⟩⟩,⟨⟨⟨Z160,Z4167,Z160,Z160⟩,(R u71 Z1165 71),Z2267,Z3424⟩,⟨(R u78 Z479 78),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2465,Z3907⟩,⟨(R u71 Z746 71),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2755,Z4003⟩,⟨Z918,(R u101 Z1932 101),Z3052,Z4078⟩⟩,⟨⟨(R u7 Z304 7),Z1195,(R (R Z2325 u105 105) u125 125),Z3500⟩,⟨Z547,(R (R Z1473 u31 31) u157 157),(R u121 (R u113 Z2532 113) 121),Z3929⟩,⟨(R u78 Z787 78),Z1723,Z2793,Z4022⟩,⟨Z969,(R u101 (R u71 Z2000 71) 101),Z3129,Z4109⟩⟩,⟨⟨(R u7 Z341 7),Z1220,(R u78 Z2365 78),Z3666⟩,⟨(R Z598 u92 92),(R u78 Z1536 78),Z2656,Z3946⟩,⟨(R u1 Z814 1),Z1821,Z2824,Z4040⟩,⟨(R Z1022 u92 92),Z2059,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4155 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1124,(R u43 Z2188 43),Z3352⟩,⟨(R Z410 u137 137),Z1288,Z2418,Z3867⟩,⟨(R u78 Z703 78),Z1590,Z2691,Z3990⟩,⟨Z891,(R u101 Z1895 101),Z2895,Z4064⟩⟩,⟨⟨Z184,(R u71 Z1172 71),(R Z2271 u107 107),Z3445⟩,⟨Z493,Z1384,Z2479,Z3911⟩,⟨Z758,Z1634,Z2773,Z4008⟩,⟨Z926,(R u101 Z1937 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4089⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1200,Z2335,Z3545⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1496 u89 89) u125 125),(R Z2593 u122 122),Z3933⟩,⟨Z794,Z1752,Z2797,Z4027⟩,⟨Z976,Z2026,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4113⟩⟩,⟨⟨(R u71 Z362 71),Z1224,(R u78 Z2370 78),Z3742⟩,⟨(R u78 Z628 78),(R u78 Z1540 78),Z2666,Z3951⟩,⟨(R u65 Z840 65),(R (R Z1844 u44 44) u164 164),Z2837,Z4045⟩,⟨Z1051,(R u57 Z2074 57),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4137,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1076,Z2126,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z367 71),Z1231,(R u78 Z2375 78),Z3757⟩,⟨(R u78 Z687 78),(R u78 Z1545 78),Z2678,Z3958⟩,⟨(R u113 (R u65 Z856 65) 113),Z1865,Z2855,Z4050⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4160,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1132 7),Z2260,Z3385⟩,⟨Z454,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2444,Z3900⟩,⟨(R u7 Z716 7),Z1597,(R u37 Z2703 37),Z3996⟩,⟨Z899,(R u37 Z1906 37),(R Z2909 u128 128),Z4070⟩⟩,⟨⟨(R Z190 u66 66),Z1183,(R u37 Z2281 37),Z3471⟩,⟨(R u43 Z509 43),(R (R Z1392 u92 92) u123 123),(R Z2486 u128 128),Z3920⟩,⟨Z776,(R Z1656 u128 128),Z2783,Z4014⟩,⟨Z947,(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57),Z4099⟩⟩,⟨⟨(R u71 Z328 71),Z1209,(R Z2351 u14 14),Z3641⟩,⟨Z581,(R u78 Z1529 78),(R (R (R Z2618 u49 49) u59 59) u179 179),Z3938⟩,⟨(R u78 Z799 78),(R u43 Z1773 43),Z2807,Z4032⟩,⟨(R (R Z996 u28 28) u148 148),Z2035,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4120 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1097 u30 30) u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3321⟩,⟨Z386,(R u57 Z1244 57),Z2385,Z3820⟩,⟨(R u78 Z696 78),Z1582,Z2684,Z3982⟩,⟨Z869,(R u37 Z1880 37),Z2863,Z4055⟩⟩,⟨⟨⟨Z155,Z4164,Z155,Z155⟩,(R u7 Z1148 7),Z2264,Z3412⟩,⟨(R Z462 u14 14),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u71 Z739 71),Z1605,(R u101 Z2736 101),Z4000⟩,⟨Z908,(R u37 Z1911 37),(R u57 Z2925 57),Z4075⟩⟩,⟨⟨(R u78 Z293 78),Z1191,(R u101 Z2304 101),Z3491⟩,⟨(R (R Z541 u73 73) u107 107),(R (R (R Z1470 u30 30) u31 31) u157 157),(R u121 (R u113 Z2523 113) 121),Z3926⟩,⟨(R Z780 u14 14),(R u37 (R u1 Z1672 1) 37),Z2790,Z4018⟩,⟨Z961,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57),Z4105⟩⟩,⟨⟨(R u7 Z336 7),Z1215,(R u78 Z2359 78),Z3661⟩,⟨(R Z595 u92 92),Z1533,Z2653,Z3943⟩,⟨Z803,(R (R Z1817 u97 97) u107 107),Z2815,Z4036⟩,⟨Z1019,Z2055,Z3211,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1112,(R Z2165 u105 105),Z3327⟩,⟨(R u1 Z396 1),(R u57 Z1251 57),(R u43 Z2401 43),Z3825⟩,⟨(R u78 Z700 78),Z1586,Z2688,Z3987⟩,⟨Z881,(R u101 Z1889 101),(R (R Z2885 u64 64) u184 184),Z4060⟩⟩,⟨⟨Z161,(R u71 Z1167 71),Z2268,Z3425⟩,⟨Z482,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2466,Z3908⟩,⟨(R u71 Z748 71),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2762,Z4005⟩,⟨Z919,(R u101 Z1933 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4079⟩⟩,⟨⟨(R u7 Z305 7),Z1196,Z2329,Z3505⟩,⟨Z551,Z1487,(R u113 (R Z2537 u97 97) 113),Z3930⟩,⟨(R u78 Z788 78),Z1727,Z2794,Z4023⟩,⟨Z970,Z2011,Z3158,Z4110⟩⟩,⟨⟨(R u7 Z342 7),Z1221,Z2367,Z3668⟩,⟨Z599,Z1537,Z2657,Z3948⟩,⟨(R u1 Z817 1),(R (R Z1839 u44 44) u164 164),Z2829,Z4041⟩,⟨Z1028,Z2060,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4156 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3372⟩,⟨Z440,Z1296,(R Z2430 u107 107),Z3868⟩,⟨(R u78 Z704 78),Z1591,Z2692,Z3992⟩,⟨Z892,(R u101 Z1896 101),Z2904,Z4065⟩⟩,⟨⟨Z185,(R u71 Z1174 71),(R Z2272 u107 107),Z3446⟩,⟨Z496,(R (R Z1388 u89 89) u92 92),(R Z2482 u128 128),Z3913⟩,⟨Z764,Z1646,(R Z2776 u50 50),Z4010⟩,⟨Z935,(R u101 Z1938 101),(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z4091 u50 50)⟩⟩,⟨⟨(R u71 Z319 71),Z1201,Z2340,Z3548⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1497 u125 125),Z2594,Z3934⟩,⟨(R u78 Z795 78),(R (R Z1760 u66 66) u97 97),Z2798,(R Z4028 u50 50)⟩,⟨Z982,Z2028,(R (R (R Z3183 u30 30) u58 58) u190 190),Z4114⟩⟩,⟨⟨(R u71 Z363 71),Z1225,(R u78 Z2371 78),Z3743⟩,⟨(R u78 Z635 78),Z1541,Z2667,Z3953⟩,⟨(R u65 Z843 65),Z1849,Z2839,Z4046⟩,⟨Z1054,(R u57 (R u43 Z2076 43) 57),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4138,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1077,Z2135,Z3317⟩,⟨(R u71 Z368 71),Z1233,Z2376,Z3810⟩,⟨(R u78 Z691 78),(R u78 Z1546 78),Z2679,Z3959⟩,⟨Z864,Z1866,Z2858,Z4051⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4161,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),Z2261,Z3386⟩,⟨Z455,(R (R Z1335 u89 89) u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3901⟩,⟨(R u7 Z723 7),Z1598,(R u37 Z2710 37),Z3997⟩,⟨Z901,(R u37 Z1907 37),(R Z2910 u128 128),Z4072⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1184,(R u37 Z2285 37),Z3472⟩,⟨(R u43 Z512 43),(R (R Z1393 u89 89) u123 123),(R Z2487 u128 128),Z3921⟩,⟨Z777,(R (R Z1657 u92 92) u128 128),Z2784,Z4015⟩,⟨Z948,(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57),Z4101⟩⟩,⟨⟨(R u71 Z330 71),Z1210,(R Z2353 u14 14),Z3644⟩,⟨Z585,Z1530,(R Z2645 u123 123),Z3940⟩,⟨(R u78 Z800 78),Z1788,Z2808,Z4033⟩,⟨Z1002,Z2048,(R (R Z3208 u125 125) u128 128),(R Z4121 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4149,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1098 u30 30) u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322⟩,⟨(R u1 Z389 1),(R u57 Z1245 57),(R u43 Z2388 43),Z3821⟩,⟨(R u78 Z697 78),Z1583,Z2685,Z3983⟩,⟨Z875,(R u37 Z1883 37),(R (R Z2880 u64 64) u184 184),Z4056⟩⟩,⟨⟨⟨Z157,Z4165,Z157,Z157⟩,(R u71 Z1158 71),Z2265,Z3415⟩,⟨(R Z465 u14 14),(R (R Z1339 u89 89) u122 122),Z2462,Z3905⟩,⟨(R u71 Z742 71),Z1606,(R u101 Z2742 101),Z4001⟩,⟨(R Z915 u66 66),(R u37 Z1913 37),(R u57 Z2928 57),Z4076⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1193,(R u101 Z2311 101),Z3495⟩,⟨(R (R Z545 u73 73) u107 107),(R (R (R Z1471 u30 30) u31 31) u157 157),(R u121 (R u113 Z2525 113) 121),(R Z3927 u50 50)⟩,⟨(R Z782 u14 14),(R u37 (R u1 Z1677 1) 37),Z2791,Z4019⟩,⟨Z964,(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57),Z4107⟩⟩,⟨⟨(R u7 Z339 7),Z1217,Z2361,Z3663⟩,⟨(R Z596 u92 92),(R u78 Z1534 78),Z2654,Z3944⟩,⟨Z804,Z1818,Z2817,Z4038⟩,⟨(R Z1020 u92 92),Z2056,Z3225,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4153 u50 50),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1114,(R (R Z2166 u105 105) u122 122),Z3328⟩,⟨(R u1 Z398 1),(R u57 Z1253 57),Z2406,Z3854⟩,⟨(R u78 Z701 78),Z1588,Z2689,Z3988⟩,⟨(R Z887 u50 50),(R u101 Z1891 101),Z2888,Z4061⟩⟩,⟨⟨Z162,(R u71 Z1169 71),Z2269,Z3427⟩,⟨(R u78 Z485 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2472,Z3909⟩,⟨(R u71 Z749 71),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2767,Z4006⟩,⟨Z922,(R u101 Z1935 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4082⟩⟩,⟨⟨(R u7 Z306 7),Z1197,Z2330,Z3524⟩,⟨Z557,(R Z1494 u89 89),(R u113 Z2568 113),Z3931⟩,⟨Z790,(R Z1735 u50 50),Z2795,Z4024⟩,⟨Z971,Z2022,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4111⟩⟩,⟨⟨(R u7 Z343 7),Z1222,(R u78 Z2368 78),Z3670⟩,⟨Z618,(R u78 Z1538 78),Z2664,Z3949⟩,⟨(R u1 Z819 1),(R (R Z1842 u44 44) u164 164),Z2833,Z4043⟩,⟨Z1041,(R u57 (R u43 Z2067 43) 57),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4157 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1127,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3380⟩,⟨Z443,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2434 u107 107),Z3895⟩,⟨(R u7 Z707 7),Z1592,Z2693,(R Z3993 u50 50)⟩,⟨Z894,(R u101 Z1901 101),(R Z2906 u128 128),Z4067⟩⟩,⟨⟨Z186,(R u71 Z1175 71),(R Z2273 u107 107),Z3449⟩,⟨(R u43 Z497 43),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2483,Z3915⟩,⟨Z765,(R Z1653 u92 92),(R Z2778 u50 50),(R Z4011 u50 50)⟩,⟨Z940,(R u101 Z1939 101),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4093⟩⟩,⟨⟨(R u71 Z320 71),Z1202,Z2341,Z3613⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1498 u89 89) u125 125),Z2613,Z3935⟩,⟨(R u78 Z796 78),(R (R Z1761 u66 66) u97 97),Z2799,Z4029⟩,⟨(R (R Z992 u28 28) u148 148),Z2029,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4115⟩⟩,⟨⟨(R u71 Z364 71),Z1226,Z2372,Z3746⟩,⟨(R (R Z651 u69 69) u73 73),(R u78 Z1542 78),Z2674,(R Z3954 u50 50)⟩,⟨(R u113 (R u65 Z847 65) 113),Z1855,Z2841,Z4047⟩,⟨Z1058,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4134 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
