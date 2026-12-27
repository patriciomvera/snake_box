import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274936360) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 8560226109437932765320) (lf 7449960547)) (node (node (lf 385055) (lf 117661166649416) (lf 385055) (lf 385055)) (lf 16040468655) (lf 5839167571) (lf 1126035161941164210)) (node (lf 118208171548823) (lf 106115288604825) (lf 16846151899) (lf 3260687)) (node (lf 53328528744465) (lf 106115288670369) (lf 7181492323) (lf 12214255623))) (node (node (node (lf 2483134469) (lf 117659958689846) (lf 2483134469) (lf 2483134469)) (lf 3837138962656239321096) (lf 1794243) (lf 893005)) (node (node (lf 5435957261) (lf 17047347326) (lf 5435957261) (lf 5435957261)) (lf 11879702697) (lf 50583239802948) (lf 17114816747)) (node (lf 7969822190145161576584) (lf 499771) (lf 123709890928845) (lf 3309863)) (node (lf 123705863905425) (lf 1613893) (lf 486445941139210276) (lf 14228185172))) (node (node (node (lf 1368199) (lf 139650460008506) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 14027432077) (lf 9372022478413690945710)) (node (lf 1204243) (lf 12282388643) (lf 8191327264458147414166) (lf 69826438225983)) (node (lf 88521223397517) (lf 69823216705567) (lf 123710025195735) (lf 3195211)) (node (lf 15235113123) (lf 125907571875973) (lf 9076870068535266394310) (lf 10201096216))) (node (node (node (lf 110512261111941) (lf 1695939) (lf 110512261111941) (lf 110512261111941)) (lf 270242368740163596) (lf 1712209) (lf 1007699)) (node (lf 1745053) (lf 105015777091751) (lf 1008925627905540248) (lf 3187075)) (node (lf 10805829787) (lf 140200551866543) (lf 53332622934048) (lf 3195235)) (node (lf 15369281669) (lf 8486466157489704943750) (lf 7047028777) (lf 1597596)))) (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 647245) (lf 16040960235)) (node (node (lf 1187975) (lf 139651399532616) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 5839151123) (lf 16577781975)) (node (lf 118209782210711) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 3227927)) (node (lf 10625756950164884619280) (lf 106115624206496) (lf 15772459235) (lf 12885426183))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 1679437) (lf 1957999)) (node (node (lf 5436088337) (lf 126458065109076) (lf 5436088337) (lf 5436088337)) (lf 11879653521) (lf 6174711876) (lf 16846119099)) (node (lf 1270064574955216914) (lf 35738356244527) (lf 995415378645057692) (lf 3277119)) (node (lf 8264866511433774596240) (lf 46734143692805) (lf 1062975421309026468) (lf 15033491552))) (node (node (node (lf 40133852209157) (lf 12885549120) (lf 40133852209157) (lf 40133852209157)) (lf 128654538793122) (lf 15906611405) (lf 16040927409)) (node (lf 369322658980085779) (lf 1515699) (lf 9076798001593970114710) (lf 69826371108926)) (node (lf 990879889489084556) (lf 96114251522628260181950494) (lf 123710025162911) (lf 3342667)) (node (lf 55528088969251) (lf 7822338331541218279556) (lf 9076870068535266164902) (lf 13892780056))) (node (node (node (lf 110512261243017) (lf 14362894422) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 12396576851988690042896) (lf 679987)) (node (lf 17044108140563) (lf 9076626847213796245654) (lf 6241869907) (lf 3252619)) (node (lf 10671579287) (lf 7084410014100092207262) (lf 123710025212065) (lf 3285391)) (node (lf 56627600613411) (lf 44535120453641) (lf 15638257865) (lf 14228357204)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 876635) (lf 16040943787)) (node (node (lf 1302663) (lf 14362992726) (lf 1302663) (lf 1302663)) (lf 3288719401) (lf 14698586323) (lf 1040507)) (node (lf 18143619768329) (lf 855786745484361882) (lf 6241869909) (lf 3195163)) (node (lf 106113677910169) (lf 565315) (lf 15772442787) (lf 1105987))) (node (node (node (lf 13221798021) (lf 109963645616186) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 6241755205) (lf 13503584176538449985582)) (node (node (lf 11879456909) (lf 126458199326806) (lf 11879456909) (lf 11879456909)) (lf 3691405347) (lf 47834326425623) (lf 7315628093)) (node (lf 102814874558611) (lf 35738356211743) (lf 69825498701911) (lf 3178821)) (node (lf 3422871587) (lf 97926090784102505085681668) (lf 61029808365639) (lf 15436144742))) (node (node (node (lf 40134926016521) (lf 123158187999296) (lf 40134926016521) (lf 40134926016521)) (lf 4093992997) (lf 663631) (lf 15638077617)) (node (lf 10403111059) (lf 34638307680295) (lf 123709622509769) (lf 140204310257855)) (node (lf 4228128799) (lf 140200686117051) (lf 140202699579551) (lf 3244381)) (node (lf 55528088969221) (lf 1630279) (lf 57731273498697) (lf 125354526933016))) (node (node (node (lf 1155085) (lf 15302418532) (lf 1155085) (lf 1155085)) (lf 4228243499) (lf 15101206733) (lf 2023635)) (node (lf 47832447000599) (lf 12416639145) (lf 8255168603) (lf 3350935)) (node (lf 14966579351) (lf 35738356260913) (lf 1013431976714764448) (lf 3187075)) (node (lf 56628540137507) (lf 468418346611163144) (lf 15638241449) (lf 15436316774)))) (node (node (node (node (lf 873787397950718084) (lf 109963377180726) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727112241161) (lf 1794253) (lf 7315742821)) (node (node (lf 1695919) (lf 15302516836) (lf 1695919) (lf 1695919)) (lf 3288670225) (lf 14698569875) (lf 8523833451)) (node (lf 17593863946248) (lf 1126002723126591642) (lf 12839366271999406669900) (lf 3211553)) (node (lf 106113677893777) (lf 1614019) (lf 486445941139456068) (lf 1695751))) (node (node (node (lf 319495) (lf 117660227125306) (lf 319495) (lf 319495)) (lf 1400875) (lf 3984911095072614285324) (lf 16040911023)) (node (node (lf 11879587985) (lf 139653010145376) (lf 11879587985) (lf 11879587985)) (lf 1532083) (lf 47834259308566) (lf 67077457805372)) (node (lf 120409073868947) (lf 34638576148527) (lf 69825364418591) (lf 3211591)) (node (lf 12013838499) (lf 125907840344261) (lf 495453140528414758) (lf 92369177608216))) (node (node (node (lf 79791760605864921497911300) (lf 13422362691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042125) (lf 1712335) (lf 130857723101360)) (node (lf 1286297) (lf 34088551858214) (lf 123709622493337) (lf 1148555360443547838)) (node (lf 4228112407) (lf 140200686117039) (lf 53332690051153) (lf 3277151)) (node (lf 15369281699) (lf 98531217821735768159698950) (lf 57731273269289) (lf 12215091254))) (node (node (node (lf 112159850864772) (lf 17047249022) (lf 112159850864772) (lf 112159850864772)) (lf 4058562945784431853606) (lf 14027399313) (lf 2056371)) (node (lf 84023517546408279781031942) (lf 101717107875993) (lf 14832853203) (lf 3326221)) (node (lf 35736342749209) (lf 35738289045536) (lf 1859683) (lf 1277959)) (node (lf 96218610196643) (lf 119310502125705) (lf 1925227) (lf 105564391079976))))) (node (node (node (node (node (lf 286725) (lf 13892911144) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 8560262138234951729288) (lf 8255299691)) (node (node (lf 647199) (lf 123158724870216) (lf 647199) (lf 647199)) (lf 11745452199) (lf 6107603027) (lf 17114783975)) (node (lf 118209782161559) (lf 864792845495894168) (lf 14967070875) (lf 3293455)) (node (lf 53330676293657) (lf 869299194036617376) (lf 6913024035) (lf 12214919222))) (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 1925315) (lf 15906726117)) (node (node (lf 2214731785) (lf 117661971955796) (lf 2214731785) (lf 2214731785)) (lf 12953460911) (lf 6174711890) (lf 17114816731)) (node (lf 1269787) (lf 532541) (lf 123709890928797) (lf 3326247)) (node (lf 123708011454617) (lf 46734412161093) (lf 1062977070778040516) (lf 14362001415))) (node (node (node (lf 1630343) (lf 12885450816) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 14832738501) (lf 16040960209)) (node (lf 1812127763) (lf 12282388627) (lf 9076798002144061571222) (lf 69827176546398)) (node (lf 14832345243) (lf 69823216672815) (lf 140202833862875) (lf 3244363)) (node (lf 8338730055520019054755) (lf 125908377247941) (lf 9076870068535266394278) (lf 13087473688))) (node (node (node (lf 92919001391241) (lf 14227767363) (lf 92919001391241) (lf 92919001391241)) (lf 486421748326416420) (lf 53331750395977) (lf 1007667)) (node (lf 1745029) (lf 7010591510958326464662) (lf 1008925627771322520) (lf 3195139)) (node (lf 10805829783) (lf 140200551866527) (lf 53332622835744) (lf 3342691)) (node (lf 1026913085091496068) (lf 1646665) (lf 15638257893) (lf 13423050824)))) (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 745549) (lf 15906726115)) (node (node (lf 1302673) (lf 14227767375) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 6107586579) (lf 16577781943)) (node (lf 6715326495144419672198) (lf 4501284810151336165402) (lf 1810525) (lf 3277079)) (node (lf 10625756967207516225552) (lf 869299194036617376) (lf 15369789603) (lf 12886007872))) (node (node (node (lf 1155205) (lf 105565599039546) (lf 1155205) (lf 1155205)) (lf 101716705222793) (lf 5436448837) (lf 69826438324327)) (node (node (lf 5436219409) (lf 139652204838996) (lf 5436219409) (lf 5436219409)) (lf 12953460881) (lf 14832804051) (lf 1144052309766652090)) (node (lf 1270064576834289691) (lf 35738356244511) (lf 1826911) (lf 3309887)) (node (lf 1335331) (lf 55530236715013) (lf 1062977070777794724) (lf 15301640199))) (node (node (node (lf 40134925950981) (lf 13893107776) (lf 40134925950981) (lf 40134925950981)) (lf 128655344124075) (lf 15906480269) (lf 16040730801)) (node (lf 1237139) (lf 1515685) (lf 123709622509781) (lf 140204578824415)) (node (lf 1302559) (lf 106115691405495) (lf 140202833862815) (lf 3178833)) (node (lf 6778298403) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 116558433779736))) (node (node (node (lf 6198790635083801870468) (lf 15033172035) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 12396644407632502292496) (lf 67076786634802)) (node (lf 30238247673875) (lf 9076653869361651826838) (lf 8255152219) (lf 3260675)) (node (lf 12819095707) (lf 9371810785588751483038) (lf 123710025179297) (lf 3309935)) (node (lf 30239724216359) (lf 468418346611163204) (lf 15638257833) (lf 14362574934)))) (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 12175328519692063703106) (lf 9224444023324234498218)) (node (node (lf 1433735) (lf 15033172047) (lf 1433735) (lf 1433735)) (lf 4362477615) (lf 14295916691) (lf 1007723)) (node (lf 17593863946248) (lf 1126004372998078634) (lf 6510321749) (lf 3277083)) (node (lf 123705863954585) (lf 581699) (lf 8634112179769926238370) (lf 1597575))) (node (node (node (lf 1105927) (lf 12482895930) (lf 1105927) (lf 1105927)) (lf 8560118005452542083208) (lf 7315497029) (lf 16040943847)) (node (node (lf 10805715081) (lf 139652339056726) (lf 10805715081) (lf 10805715081)) (lf 3691405331) (lf 52232641372183) (lf 8188166236)) (node (lf 120409073885339) (lf 69823350956087) (lf 53332690001951) (lf 3195205)) (node (lf 3615787041520735256611) (lf 97926681079912863791333380) (lf 56631493189671) (lf 17046683655))) (node (node (node (lf 40134926082057) (lf 125357211287616) (lf 40134926082057) (lf 40134926082057)) (lf 7315218469) (lf 647239) (lf 130857723298000)) (node (lf 1253523) (lf 34638307680279) (lf 123709622509721) (lf 140203773386943)) (node (lf 6375612447) (lf 106115691372719) (lf 8265145767599913156766) (lf 3277149)) (node (lf 6778298373) (lf 56630687899719) (lf 57731273498665) (lf 126454038577176))) (node (node (node (lf 1207006482650996740) (lf 15435874371) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4228243495) (lf 14027432081) (lf 2023603)) (node (lf 47832446984211) (lf 12416639129) (lf 6107586587) (lf 3178761)) (node (lf 14966841503) (lf 35738356162593) (lf 1013431976714698912) (lf 3219847)) (node (lf 56628540203047) (lf 468418346611146760) (lf 128108474212521) (lf 17046929534)))) (node (node (node (node (lf 1089541) (lf 12214460470) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 1925325) (lf 893035)) (node (node (lf 927837191354318982) (lf 15435874383) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362477585) (lf 8043744303020015894674) (lf 8523833435)) (node (lf 2147688456) (lf 9224227823600260169882) (lf 123709890978005) (lf 3326241)) (node (lf 123705863938193) (lf 1630403) (lf 486445941139456036) (lf 1105999))) (node (node (node (lf 581639) (lf 123157785346106) (lf 581639) (lf 581639)) (lf 3959808043) (lf 14027432133) (lf 17114718383)) (node (node (lf 14027071633) (lf 126459138850916) (lf 14027071633) (lf 14027071633)) (lf 1466531) (lf 51682885550102) (lf 7248511036)) (node (lf 981871590655615122) (lf 34638576148511) (lf 105784551419033653416149022) (lf 3227975)) (node (lf 11476983971) (lf 112713432342661) (lf 468430992672604198) (lf 100065759117336))) (node (node (node (lf 92918464454789) (lf 13423370312) (lf 92918464454789) (lf 92918464454789)) (lf 7315365937) (lf 1695943) (lf 130857454665904)) (node (lf 1253509) (lf 34088551858198) (lf 123709622395033) (lf 1148555359906676926)) (node (lf 6375596055) (lf 140200686117023) (lf 53332690051105) (lf 3293535)) (node (lf 11342749829) (lf 127008023060679) (lf 7047258185) (lf 12483526714))) (node (node (node (lf 253969) (lf 13422420040) (lf 253969) (lf 253969)) (lf 11879702699) (lf 15101206673) (lf 1859795)) (node (lf 100615582834835) (lf 12953526441) (lf 16846135515) (lf 3162383)) (node (lf 53328528793625) (lf 35738154827808) (lf 6913040483) (lf 1278087)) (node (lf 100616656707747) (lf 128107668971721) (lf 7449976939) (lf 11274838056))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338427555) (lf 8560262142083443769480) (lf 7449960491)) (node (node (lf 647215) (lf 125357748158536) (lf 647215) (lf 647215)) (lf 12819226795) (lf 5704933395) (lf 17114783959)) (node (lf 118208171532435) (lf 1531963) (lf 14698569883) (lf 3326223)) (node (lf 53330676293649) (lf 106115624272048) (lf 106993846205060452603936802) (lf 12482723847))) (node (node (node (lf 1122437) (lf 125356540198966) (lf 1122437) (lf 1122437)) (lf 468400752277372936) (lf 1925339) (lf 15906676941)) (node (node (lf 5435957257) (lf 123159530176596) (lf 5435957257) (lf 5435957257)) (lf 106114751733905) (lf 5704925252) (lf 17114816699)) (node (lf 50031738707987) (lf 1564735) (lf 123709890863261) (lf 3309867)) (node (lf 123708011454609) (lf 55530505183301) (lf 1062977070778040484) (lf 14362402902))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 15906480325) (lf 16040960177)) (node (lf 3422740499) (lf 12550824099) (lf 9076770979996205891734) (lf 69827176546366)) (node (lf 14832378013) (lf 69823216672799) (lf 123710025195679) (lf 3260747)) (node (lf 1351717) (lf 125908377182341) (lf 8781695141208057757862) (lf 109961363914776))) (node (node (node (lf 110511187435657) (lf 14228676692) (lf 110511187435657) (lf 110511187435657)) (lf 486415150853947404) (lf 53331750395921) (lf 811091)) (node (lf 954848893111255172) (lf 9076653869361651925158) (lf 1794139) (lf 3219847)) (node (lf 12819112095) (lf 140200551833775) (lf 53332488618016) (lf 3211631)) (node (lf 1368103) (lf 44535120453701) (lf 128108608659657) (lf 1278031)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 745551) (lf 16846266603)) (node (node (lf 1433745) (lf 14228774996) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 102157552558725185994768402) (lf 16577650871)) (node (lf 7895918115861830975622) (lf 4501275802401721630746) (lf 53332555817045) (lf 3326231)) (node (lf 106113677910173) (lf 106115221553312) (lf 15772475619) (lf 548871))) (node (node (node (lf 1351813) (lf 12482797626) (lf 1351813) (lf 1351813)) (lf 6789194545579406164104) (lf 6241787981) (lf 69826438291503)) (node (node (lf 2951695242168969035784) (lf 123159664394326) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 864788446912512144) (lf 990910679573217476) (lf 8255283293)) (node (lf 102815008792731) (lf 69823350956091) (lf 53332690034775) (lf 3326271)) (node (lf 2617548835) (lf 55531042086981) (lf 1892455) (lf 15301927012))) (node (node (node (lf 22541666230281) (lf 116561118134336) (lf 22541666230281) (lf 22541666230281)) (lf 128655344099490) (lf 8707854109071898083468) (lf 15906709681)) (node (lf 1269907) (lf 12349489316) (lf 119311441764553) (lf 140204578824383)) (node (lf 2214846491) (lf 106115691405487) (lf 140202699612375) (lf 3227987)) (node (lf 2751766533) (lf 8412670170696942895236) (lf 1908841) (lf 117657945423896))) (node (node (node (lf 7379382255801213173892) (lf 15033983072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 123709085556937) (lf 2056439)) (node (lf 47830433718291) (lf 9076653868811560468630) (lf 6241869851) (lf 3285391)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 1013431976714764496) (lf 3342703)) (node (lf 56628003282983) (lf 360328107062231048) (lf 128108608430249) (lf 15033663584)))) (node (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (lf 26940786663433) (lf 1695949) (lf 1941613)) (node (node (lf 1433759) (lf 15034081376) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 14698602707) (lf 1007707)) (node (lf 2147688470) (lf 1126004372998078618) (lf 6510321741) (lf 3326235)) (node (lf 123708011454623) (lf 680003) (lf 1876069) (lf 13422362631))) (node (node (node (lf 73735) (lf 13893058618) (lf 73735) (lf 73735)) (lf 8560118009301034123400) (lf 7315628109) (lf 17114718443)) (node (node (lf 11879456905) (lf 125359358771296) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 51682885648454) (lf 8188166204)) (node (lf 102815008776339) (lf 69823350956079) (lf 69825498701855) (lf 3227973)) (node (lf 11208532131) (lf 97926681115943859833552900) (lf 61029808136231) (lf 17046757502))) (node (node (node (lf 79790579942186610048679940) (lf 126456722931776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042149) (lf 778319) (lf 130857723297968)) (node (lf 1286291) (lf 30239992635415) (lf 119311441666201) (lf 1148555360443678942)) (node (lf 2080595991) (lf 106115691372703) (lf 9371954918371161129118) (lf 3211615)) (node (lf 11342749859) (lf 98530627489893313900199942) (lf 7047274569) (lf 139648178307096))) (node (node (node (lf 112709673787525) (lf 15436636262) (lf 112709673787525) (lf 112709673787525)) (lf 7449468967) (lf 15101206729) (lf 2056419)) (node (lf 47832447049751) (lf 106115288719529) (lf 4501428942933745877018) (lf 3211529)) (node (lf 8191210140627843104918) (lf 35738289143856) (lf 1013431976446263456) (lf 10200743943)) (node (lf 88858040197222780681601030) (lf 114912455614661) (lf 15638012073) (lf 100066832859176)))) (node (node (node (node (lf 2483101701) (lf 13893025846) (lf 2483101701) (lf 2483101701)) (lf 216195324652584968) (lf 1794255) (lf 7315693645)) (node (node (lf 1187857) (lf 15436734566) (lf 1187857) (lf 1187857)) (lf 35737416572945) (lf 1744981) (lf 8523833403)) (node (lf 10805780631) (lf 4362575931) (lf 123709890977949) (lf 3211559)) (node (lf 123708011454621) (lf 1728707) (lf 468429893160960036) (lf 1695879))) (node (node (node (lf 1122439) (lf 125356808634426) (lf 1122439) (lf 1122439)) (lf 3959775267) (lf 14832771277) (lf 140203773485287)) (node (node (lf 14027202705) (lf 139653278580836) (lf 14027202705) (lf 14027202705)) (lf 1466515) (lf 122610110881991) (lf 2089087)) (node (lf 981886983952621714) (lf 69823216705591) (lf 105785658228184424664121374) (lf 3342663)) (node (lf 12013854883) (lf 125908377215173) (lf 495453140528185382) (lf 102264782405656))) (node (node (node (lf 92919001325701) (lf 1695811) (lf 92919001325701) (lf 92919001325701)) (lf 7315365925) (lf 1827023) (lf 129757943038128)) (node (lf 1745049) (lf 30239925518358) (lf 1008925627905638552) (lf 1148553160883421374)) (node (lf 6375858207) (lf 105015911309487) (lf 53332555735073) (lf 3318163)) (node (lf 15369314469) (lf 7896134315035445444742) (lf 7047258153) (lf 12886179904))) (node (node (node (lf 385041) (lf 13893173320) (lf 385041) (lf 385041)) (lf 11879702695) (lf 8265082710607389065360) (lf 1859763)) (node (lf 118207768879251) (lf 12953526425) (lf 14832853147) (lf 3211535)) (node (lf 53330676293663) (lf 106115691389105) (lf 7181475939) (lf 11274616839)) (node (lf 127004935774371) (lf 8560262142083443769540) (lf 7315742819) (lf 13087604776))))) (node (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 127005875298467) (lf 8560262142083443753096) (lf 4501501009324950700074)) (node (node (lf 9961593105864873607174) (lf 126457259802696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 6107619411) (lf 17114783927)) (node (lf 118209782145171) (lf 4501284810151336230954) (lf 16846119067) (lf 3211543)) (node (lf 10625612834976808763408) (lf 106115624272032) (lf 15504023779) (lf 12483354682))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 1053962173398220994) (lf 130307833233612)) (node (node (lf 3288604689) (lf 125358553464916) (lf 3288604689) (lf 3288604689)) (lf 12953460905) (lf 50583239802948) (lf 16846250171)) (node (lf 1270046982769172498) (lf 35738356244535) (lf 1008927827197329612) (lf 3211583)) (node (lf 7084274890716363292816) (lf 55531042054213) (lf 1044961022799544484) (lf 15033171975))) (node (node (node (lf 22541666164741) (lf 109964048269376) (lf 22541666164741) (lf 22541666164741)) (lf 129205167022243) (lf 13758931085) (lf 16040927441)) (node (lf 5570224147) (lf 12550824083) (lf 9076798002144061472918) (lf 69827176415294)) (node (lf 14832345229) (lf 96114251527134608856825886) (lf 140202833862871) (lf 3293515)) (node (lf 2751766563) (lf 8412670172896167502018) (lf 9076843046387410583718) (lf 10201194520))) (node (node (node (lf 110512261177481) (lf 14362001475) (lf 110512261177481) (lf 110512261177481)) (lf 486421748326416396) (lf 53331750363153) (lf 811059)) (node (lf 1237015) (lf 9076653869361651925142) (lf 6376104027) (lf 3227907)) (node (lf 14966595743) (lf 140200551833759) (lf 123710025212113) (lf 3244399)) (node (lf 30239321546787) (lf 40136939708425) (lf 128108608659625) (lf 1695900)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 876623) (lf 15906726059)) (node (node (lf 1695889) (lf 14362001487) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 14430150867) (lf 2056315)) (node (lf 1253401) (lf 4501284809600976371738) (lf 6510321755) (lf 3162395)) (node (lf 123705863954589) (lf 1597507) (lf 15504007331) (lf 1597447))) (node (node (node (lf 1613957) (lf 13087752250) (lf 1613957) (lf 1613957)) (lf 8560118009301034123428) (lf 7315529805) (lf 13503516619794991923246)) (node (node (lf 10805715085) (lf 125358687682646) (lf 10805715085) (lf 10805715085)) (lf 3959873587) (lf 1761367) (lf 8255152189)) (node (lf 120407194837147) (lf 35738356211759) (lf 69825498701915) (lf 3350935)) (node (lf 2886000675) (lf 55531042021381) (lf 61029942616135) (lf 15435874311))) (node (node (node (lf 40133852274697) (lf 117660629778496) (lf 40133852274697) (lf 40133852274697)) (lf 7315267627) (lf 1695823) (lf 15906513073)) (node (lf 1728659) (lf 1499191) (lf 119311441764505) (lf 140204578693311)) (node (lf 2214846487) (lf 106115691405471) (lf 140202699612319) (lf 3195229)) (node (lf 6778331173) (lf 8412670172895966150788) (lf 7047274597) (lf 123155503644696))) (node (node (node (lf 7379454317793297612932) (lf 15301640259) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449485359) (lf 14027432137) (lf 2023651)) (node (lf 30238650343447) (lf 12953526455) (lf 6376087635) (lf 3326211)) (node (lf 12819095703) (lf 1581121) (lf 8302034753247350751392) (lf 3252619)) (node (lf 56628540153895) (lf 468414498119122952) (lf 15638241481) (lf 15302099044)))) (node (node (node (node (lf 1597603) (lf 13087719478) (lf 1597603) (lf 1597603)) (lf 57727649128487) (lf 1679555) (lf 7315742821)) (node (node (lf 1695903) (lf 15301640271) (lf 1695903) (lf 1695903)) (lf 4362477609) (lf 14430134419) (lf 1007675)) (node (lf 1677901832) (lf 1126004372998013082) (lf 6241820749) (lf 3178785)) (node (lf 106113677893785) (lf 811075) (lf 59930430971973) (lf 13422878792))) (node (node (node (lf 188423) (lf 116560715481146) (lf 188423) (lf 188423)) (lf 8560118009301034107016) (lf 7315496973) (lf 17114718439)) (node (node (lf 14026940553) (lf 126458870415456) (lf 14026940553) (lf 14026940553)) (lf 1499315) (lf 51682885648406) (lf 8188035132)) (node (lf 120409073901723) (lf 69823350956063) (lf 69825364451415) (lf 3342661)) (node (lf 11476967587) (lf 117111747322053) (lf 495453140528414790) (lf 10470227992))) (node (node (node (lf 79791760533807327459983364) (lf 139650862661696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267621) (lf 909391) (lf 1071986469257216176)) (node (lf 1745043) (lf 34638307581975) (lf 123709622493385) (lf 1148555360443678910)) (node (lf 6375596059) (lf 140200686117047) (lf 1843297) (lf 3244383)) (node (lf 125905424130211) (lf 98531217785703672605851654) (lf 7047274537) (lf 11275567144))) (node (node (node (lf 112710479126669) (lf 17046683715) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 123709085524113) (lf 2056403)) (node (lf 84023517438318590189256710) (lf 106115288719513) (lf 14967087323) (lf 3178765)) (node (lf 1318945) (lf 35738289143840) (lf 1013430876934635680) (lf 10201653272)) (node (lf 88859811084653856798556166) (lf 128107132035271) (lf 1049465172316979368) (lf 102265856147496)))) (node (node (node (node (lf 4630585349) (lf 116560447045686) (lf 4630585349) (lf 4630585349)) (lf 468400752277372964) (lf 1925327) (lf 893029)) (node (node (lf 2214731789) (lf 17046683727) (lf 2214731789) (lf 2214731789)) (lf 106114751783081) (lf 51132995625029) (lf 8255266875)) (node (lf 14563877015) (lf 4362575931) (lf 121510733455517) (lf 3227943)) (node (lf 106113677861009) (lf 1859779) (lf 486444291670442020) (lf 14227767303))) (node (node (node (lf 1237127) (lf 126456320278586) (lf 1237127) (lf 1237127)) (lf 7181131819) (lf 15906513101) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550856883) (lf 9076798002144061571270) (lf 69827243663423)) (node (lf 10805813403) (lf 69823216705583) (lf 105785658223678075989245982) (lf 3162443)) (node (lf 15235080355) (lf 117111478853765) (lf 495452590436827174) (lf 105563317338136))) (node (node (node (lf 110511187370117) (lf 1597519) (lf 110511187370117) (lf 110511187370117)) (lf 7315169293) (lf 1958095) (lf 1007715)) (node (lf 1286277) (lf 34088551759894) (lf 977398781112287384) (lf 9408965512754617893054)) (node (lf 3468267126628559306774) (lf 140200551866551) (lf 53332622934096) (lf 3342687)) (node (lf 125905424130181) (lf 8486430125394151096454) (lf 57731139051561) (lf 1278019))) (node (node (node (lf 647185) (lf 116561655005256) (lf 647185) (lf 647185)) (lf 12819243183) (lf 1728595) (lf 1728691)) (node (lf 100615985504407) (lf 12416524441) (lf 14967070931) (lf 3244303)) (node (lf 35736342700049) (lf 106115691389089) (lf 6778806307) (lf 11275395112)) (node (lf 100617059377319) (lf 7969930299079227113608) (lf 7315742763) (lf 109962437656616))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17d432e49e383f60b924f0c1cd044d1d4e18e83748e8b1d4c376c4130dda1d124efc053022d27761e085a693b71ae432f859a936f26dc0ef82330b4a169c2228029079127662c3868907b617942e349d783de0b624eac03700720b724e9c59b0cbe1ad24e8c5d3139f07bc10f49cd83de176411149cb857e0d2c18a49c9833e0a94180838a938f0bf44e2c2b90599270e043834913831c043b48728937f077c11949bd82ce02e404d49bb878612b24dcc587077a17942d349b783be0f142d349b58c6e1a0c32d89a306b6152c36e49b381fe026a4d8c0dd0fd126be0bb8376935b0ccc1ba49ab8542026a4d4c6230b12168a4d3c6750dad26961ab86d693470aac151809a934311e404d473f81720a0404d46e18dc21cfc209499f8af6166a4cec7730dc5266e34886b493330f6c4a8867b0b8d265e2fd86010b3126560b685030aa9264e24084b693230fbc05283ea931f15ec2dc498d8cc61b1a4c5c63b0542196a4c4c33d05b5261e33186b6930b03643eb4983877a168a253c4830a22129a4c0c3db099125fe3e5897d81c21eda4bdc58b0b4925e63a0841292ef1a1c173497586c20d8c04d49738a8e25c634286d892df0cf442b496d8cee130a49cc34d127125ae29886c692c3058418a831902ca25824b4c35f05cd259e3eb80d90f7125961ac835b0135258e0ff809a92c30a1404d495f83ae08ca4aec5870b45256e343836705cd25660ee82cc92af18ec04d49558c6e1b5a4a9c6a5063525461ed86890989253e348894d8c3e1ad24a5c6610d6d252617389478cda0c524a2c3bd0b4d250e0fd82c105d125062bd85cf0b3924fe1ab86870dad24f600c893b87320e6c2014939869e026a175c67305d524de13f893582ca026a14fc29f013524ce0ea82cc92630d4418a492f85760b32496c405080610ec1e7492b89021292494c68509851c463b9871090cb219400c49278f42223404d4925905e1e1c00c49238be60bfc0ee823292430a9c32d491f82da04ea48ec33d0d8d246e04384130dfa1dcc3a0491985ca0ba40b7810c922f123c262490f82d20344085490d8a561b0a483c0d50fc523ee0f785b891cb149428e842688e7123c25f405991ca1ffc239863700b2173444385cf110a07743cb885b01ba036c06980190b16169c2d2844507912396239863700b2237e2eb888684630d5c472405988e618dc4438907103218d431d862904621b64342888100b21ffc0f788e901e22412460c28f0c921914059c21f038a169202cc819110219cc3cb887d10b602cc04d80590f8a0bfc46046e5854e06441c54059910e03c447481e503e6016442382a705f60e2c3728177008a046202cc14b042221ec3ca8115022e05fc3f180870df61b843798059003e237c16d8327106204b418a48df8cd21294070887e8167206444082a911f6211c05988df121a1f1246fc2a900c60bfc46f490d910221f442d810f01e204540c1888311fa11ec2ba890d09bd02ce154881902ee02cc46f82ff0f8a23fe078811491d316e433382dc91bf221c3cb86e503ca083c2dc81d50af608dc2f88884846318dc443879710fa18ec1928231108e0d6c1a8809b10620aac15782d903ca07bc3ff82fb0dca02cc1c646e5910e243c11642318c7618dc44383250c52232c3ff88df11d20c8c16c81f103e6079416d879710f621643ca837706ea053c14780a7010e1bf437286e3121e08bc11888ff05fe1f1403680eb00360012487c1c503ba22142bd890e91ff08bc11882ff016e1f1432e88ff122b1854484c50b0d7523a6192879710fa23a246fc6290c6e221c192863b11961ffc3cb887d0be222142bd85b70b7207cc46f88e98cc60abc418836301360c8c35b850b121223fc474887e91bf0c9443d88590f2a0b6c19188df06ee0dd41ea814f014e1c1639e86f1810e1bc43824913832a069404d48e586020d6c153809b00c62392488c3a10949241e239863b0d0e241c36c490f8c3e166a486c51b0a42109a485c18306ed2426285879710fa144c44187e311a623f2483c357108e0d7c418831f0d2e21f43cb836701360c9435b850b11fe241648087c492070774478490181b21f8a47fc37702ee060c44188fd88f615ca47dc2fb070923e6078811691ef15ec47ac1cf0b3523ce00c820d01960ba2478c5f1055208dc05b865c91df002400981e28dd3001404386e30ee61bf2373c0050dd21b9a476c495099123ae045808d06d123a606e87c491c3001420986e70ede1d0a46bc481094511ce36a868710321b6c19286710f2e21f442d88e1108e0d6c1ac8351013620c415582af0d2e0c8418383090d6a1adc11c81230c2a142c32c88d70a1211cc21348e78c2a1ad2472c235046e06d410748e38d2e1ad2470c79510b221ec36a86db064a1a14440868710321a0c44388df110a0c8c338887d10b60dd414782970ffe17c432a86150c4a188c35a86bb084e1a5c2858509106204cc3f148df8646187c2bd85cf0b36166435a86bb03a6072c33186930d2a10c416d841301e61d2446ec0050de21bba46dc1330631236634b831f0d69235e31a86130cde1b5246ac6a10d46109a469c19b031e026a468c5eb040608d2467c831107a20dc1d384a0919b06dc124842388460062465c1ef0b72232633382d8918f03c425c48c5896e19a416d48c3877a12b2460c673059a034c06d81d50031) (q (ReplayFast.packedGroup 6 0x16e02d80be90cb1a9449848618ce6251a2e4c939013604b418844fd89fa1aa42e4885f858a0c622e4c6a90842216c16383188b8b171433785c890b704e42104845802a1dea40bc32506a222843fec531145d08c61ac82308fc3003c47947c3812224ea00cc7a900311e763bb87c28f271e0c3f0478f8f161e3a3bdc7a110c91dce3d287728ee31ec43b8476f8ef61dba3b4c7ad0ed11d8e3da87628ec31dfc3b0475d8f2e1d72213c79d084d1d3e3cd874e8e5f00cc397439b80860e6a1c7c791071d0f8622d83e087bb116c1ee43df88b60f7a3adc79d0eb50f6622983d887af114c1eb43d588a60f521ecc39307b10f5e1c983d687ab0e4c1ea44278f26109a00bc017084d00360068426802b0054213401990da00623e1c7c300311f8640b80188f1f211400c477390d200623b8c87500311dbe3f080188ed321c400c476390f200623b0c7fd00311d7642d80188eb7218400c474f90be0062397c78f00311086210801887370e6c00c438f871e00621cec39d0031105e20b801887330e6400c439f873e0062396c72f0e591c8e39787228e371cbc38d47158e5e1c52386c72f0e191be639786f888271d7420940878eba021a3a6c75d0eb500163b48004891b1dbc246471f8ede1c7a384c76f0e111cee3b7873a8dff1dcc37f47478ee625e2371c7730dc51cce3b9874e8e1f1dcc39946fb8ee21bea381c7710e1d16163b185848dff1d842c2448d8e9a1232209c7470825021e38180868df71bec04346eb8dfe021a002c6eb0009258e17c89629433291c52648f3802a23ca4dbc0371431258600689b68e83115c3a0493b812e2582496c93b12592a8e2e988f693331a244cc4949857e2522372c3010dc928ce2fa8a32905f20d4417499f8b9e267a4c4c2af1311248e034892283eb00e40fa41f7807207da246c395091916161cb85848c63115c318446988a211a21d9c391076518be22b862e8a7f115429f453b88aa14ea29ec4550a790ed61c883b487630e441d84057806a015a02ac03500a90f6601d83d887af00ec1eb43d580760f52235c45108d503e601b80f881ef00dc07b4a3788be28da54cc35f15311cfe22f873e937b11744de43c987320f22035c03d00d501b601e806c88fb116423e410d807e0432085c03f02150836020820c84170104105420f8082083a2aac45d0aa9126e1ce849a878f0e641e343cb87320f2a1e6c3990799164e1cf85928aa711742a943e187360f821eec39b07b9190622f864087bf0e6c1ef406f807a01ba51ac2871469265622e8994921f00fc4874aa194361ada54fc5470ae12a7634483db0b812a6e24080f1096d1c063808086933b00144ce870695331a1c35286de952f03c416e4a958cde16a2371c6e300092a4e3488a8c952307bc1114a8f8a8a05d2546c5130d6524de05c8936951719d42e14a89820e0b9a543c52b0d8d2a162a3847509a215b2541c54b0ae6192c36d46ef800a1614377872f0ec51d06209862f0e821dcc3b24a818d1a04241734a7f8cf21b6253ec03f00821ed434382ec8037006c3734a7b8206130251cc835147129e631a86d694ef1a443594a75887a112432c4a4f949e1b6c4b28a71855611ec32c48e594e223920dec1bd0d0104ee09d831494e70d4436d4a718d4a0d4415189a3025a0c4418a8673058a28d436b4a6f8c6e1952534ca69010d29b62af83e5096929ae35286850dbd061e043818714d31bec3b8871686db0234045836c94cf18f436b44c790720e8452f44c1898219c42634a598d120f6c26349c1868e270404347018ed21c024d3c4b30b750c5e31b89a7144d0c4618b8679062129365268a58879f0e641e74a65864a0e22472c351071120be41788e50fb5298e2f486370cb529860bb8388922715a40d2891312ca18ec36d496d8d0a151c268896d0db1292623a8a4894bf12042504a5d81fa130a515c1e51455296e314865a92c70b9c17280ff12c5296632d865d0892182421344f989f213dc25f4a57888610f41fe4a558c522432529c35506a6026a528c45f08ba2074401889d0db60c944eb4a4f8ace152c4d1865891bf237c2f085d5101926d62e687b90eee1f242f085d70f8a1f4c23a89b4949b0e641cd83fc91bf237c3ff4a4b8efe17843cb4a498b9a175c329863710a90a7e152829e8dbb0d941b3809a8db71b7433686da948f117c22c865a948b1adc521c6610941290624084b8947f17bc2d149bf80c226fa51ec6910d6d28ee2c38a2694731e1c04d48d58d4a20bc46a4a378b0e16243204a358c220922519c2a900ce08d2518c4870a5a12d2517c6910d8d28b633284b48e6b1dbc39a4a2b864a0b62514c0eb022d289e34186370b81289626284c7092a15523a4c7490825288e23383f0926b0ba417382891269288633d85ca943f0a5c1bd4a1d8a26128a50dc6610945286607780eb0dd127e61d389f8942f07ec48c4a1581e20b6a509c34f025a0c42508c3d30b751bf637e8086941f15ec2db4a0d9156282e07087f2941309ec1254a0784060b92479c6790cda004c06588f305d20a241734a058cf2280e0ee82fb0599280622385a893ff178c2d249fd820e0ba23a1c743082527ee06c87f293f315ec2cc49f7820613122adc55b022927d60f2821e93e716744f8c665094927be1d384a893db040c17349eb874212a24f4c0530235279e2f385a493cb) (ReplayFast.packedGroup 6 0x28ba11ec23d04c21f243e387c10f961ddc34b83210d6e1ad428985110a2e1f3c57e87bb055e186c3a48715056a0c2416d80c302aa04a215ac7c90eee0c9419e8a830fa909863e587bf063e1a5c35b85170a22144c35a861b16b21f1c3e087470eaa1f3c58a87751236027414e837b06ea028c192832d044a1f5429e81e504c20c9c3dd42618f921ddc15b868705da039c4c987cd16aa04244ab414d865605341bb423d847a09845d58ac30f42223434b8afd103e2ed4157836f1116218c34b86b1086a186c15a804d022e046c3a280a709da1c3411242b5954e2d3c452888b0f3e2c2415a4ac395a62eac3d0888d0d2e2bf440f8b4f154e2ed444588630f3e10d42878abb8c36246a15ac2af1116218c08d8115008e014c07380f115762d8443f88a311560c944b64261847a213418f8b170f3e222c5c48b150df61bdc34b86b50d6e10d437e88630c360a5c48d837b09d213b421b82b504c21b8a15ac2b501920c340888253044d0c2e06f8ac2847b0c2c34b8bb5177e2eac30a836f0d2e1ac428985110a2e186c11e87e51766225a11ecb1915e208f25e1c4850cd52f0613a826f043d2efe30f8baa829b05341844bbd84de1d025ddc8fd12c92d3e15780ef169d2ee64ef814f13d12ede33285ba86171a5c1858bb586421ada1d9c6350d421b52185cbab0c2a1a5c35885130a22145c30f861b176a21244218789047b1d2411e8bb7009a0a645a8822704a6073446e82b5061a030c08b423d8e920ecc0a78151029a045c1858309008e08f415a88dc976f1d2438d818b0767046c08a89e907652ed65c48b15162e2dac5b787e517672ecc06a80df0e9d2ece229845103b2162c2d485a5074217bc1f5887a970b115c5c2889e9763145c2888b6e975f1d0c2bf86e6975b1de43ef891a97571a5c19086b496d3151c5b44ba98a2628f25d3c2d704492e965858ba381de045250dca1b0d652e8614b8b3c973f2e7448d8179066e0dda5cec295066a0dd25cdc5e90d16163c10385c28d5f198435784a297330ebc0e889f2972f07bc40f4b95855e275a5c9c33d0d892e4619e830e971f029c08d4b8d8f6621dc48d4b8b8f4e21ac48d4b89853a2e1e0bf837a970b0cb43624b8182f603bc08c47458e8a14624bbc35712ed1c3616b83088767011c58c87490dc21c3439883b3094a24ac3348485170203e40ac8b8382aa0c225c0c04d008e2d8419d833912352dfe3f680d501be00625bec04d022d2dee22884550abd2de615e879296ef0e541c884a096432c841d949d593aa1e025bac48309452ce62bf8b3896e7185435889eb0b512dc62c385e50b492dbe5788b1912352db648885a896d7225c43787ab12352da6268857096cf125434049818d12260257ec2ef071a2bf41c34b6596c610dc3734a8387122a0c4d14b63838e079c10f4b6185b22acc16d4b5f855e0b6a5aec35705de0e1a5adc17f0dd52d66195875296af162c2d449e18bde0f2221bc04713c109860e3823d04c6098421b807296ab151c47e86dd0db52d4e0bc837696a3089c0d68224969f0cec16d40e981d204525a6c687056e0bbc1ab82e49697237424284a4908b22344224b498532089a5a3c4710ae52d1614c821e968711d42b94b41851e0e2259fc0e705cd2cf60c1837a96770d141a186fc967307242cd4b37838a2cd615b82ef05992cce06a80df12492cc60ac8114803b087c00e8224965f035406f879c965b0cb43a94b2b80a6088a582cb05055e2052594c5830b752c9e01b803502312c961ce839f0d012c8e22884550ac52c860238023044d2c7e3a38b1d894610c42524b1b962214ea58cc3950722129258bc17906560dda58ac29506520dd2589c7550a750d0634e8b0b06820452588c48309ce128a286c4830a1a14bc27a4b0f890212144cec99d01f10d0634e815b06812c3637d86fd0e621b8c24284a3094a10c41d94b0b82a2054c3634b0994d2062a583c45708aa1b0a582c395072e19aa581c4a5075e1b8a57fc80315fd2c0631485c295ff003400b80150ec12bf61aa89a295f7120c28684a286830d043634a3f877228fa57cc3b90bca168a57bc59b043e15e40f285c2908b00344224af583ca039c1764ac990962b22579c5cb11392ade0068ab695e300dc01a811695df11a4370874a95db0b94174816f15d7032c0864ae983061fb2573c81d002e003400a879295cb03543c74ae385120832570c69d12d5241e483875c95bf0adc1664add88ce118c56a4adb841a2b660da82cc95af1bac39d83d69573003455c4ad58a5e14d448d4ad3809a060408d4ad194421322567c485159b03ac0644acb890a128a564c017002a00343c74ac7953620e2562c0f113bd2b0e06a877a95830f442604abf93d21f8a09ec14901aa04f255ec18313d11d4e14b875295770cf4157898915660b6255cc017002a249255bc017002a1dba422c01710892ace0f58ab2956b1d6429d4aa786722a9a559c1e7136d0ea61d484a89563079c0e38222955f114c38283d8955b0c743ed4aab8b4e169422283c89553073c1134aa7855e07ac16c4aa58d0618f42e04a4d916a1774404497990d6224c3d386e892a711ec2bb494788f6197249dc691145e0ddc1ba86b702a6139c29d80a711e71bc43af48798d52142243ac4c109861a241ef48718b121a02436c2bf06be254a42dc6a910b60c52434c6a50625))) (q (ReplayFast.packedGroup 6 0x1b6c23d854b013531063318a14920f20d44834c3f82ee046a61dc32f06621bc461d850f0a2a1d2461ec6930c361ad261dc6b70d761a4c34a86211235252e289894b143930e60ce838c986f1d5429e4c358a1e14543a346e983d6079c3744c338426045a618c0f107a612e433482dc985f151c25f84c10cee125c085816f0db1249615d82bd124930b624088c69857060c614c5130ac1309e5dd86fc984b19a425c4c238c2e07244704c2181e20f4c5204c1f85ae045a60ecba70231306e1478658822701340894c198a1e1a5435b4c1789ce1d0260ac32502ee0e0a609c37506f62f7419781851235304614e818506f5303e299852d1235269632f859882e30d5c4d18649134a1b6c33c817112b529fe0b1816714fd303619a83371235302e012802d046530262648c0788fe128a602c50b0d6d300e32f86b294ff29fc1734c0186460dd25ffc4c5097e05c4065810a944b13042628a250cfe05cc5404beb97d6168a5fcc69917f12ff624084b497f7123c2564bf98d36246a5fbc0d90fb52fd607384c097e719942db4bf18d361b0a5f7c0f1142a19a425b42818cba194c140864097db086c08d4beb80620f225f4c3d30b6d2f9e0cc8be5854a0e32467c481093a233a50bc2bb05e2285a5f1c5870b8d2f86073852b10e92f7e34b881097bb0cc40be8376800b0b7416c800502b21c2c07b4bdb85120a2c36b4bd98dc61ce41ea4bd585062f525ebc2c702620c525eac1bb049126ae15489aa97a700b40724bd187aa1cec3a147058b7216dc0f6870507a92f3e0b1810a979b11d42034bcb8cc61b124d9c2f714a60b94173820913652d6630c8b5897930adc17982e8978f091c0e14bc585820b0c1cc4bbb85620acc3714bb38a8e11ca5cfc6a706be1a1c53c4b8b8d220ccc3634b858a621b0a5b8c0530bb207bc4e68ab105ba08940e68299136d2d5630f88f496970a2c1054b338b32199425047158612030c2ffc307061217fc09487150e911ab63f880df0d592b1e3ec80df0f2527c606f875c936b180433548d58902287219cc9f10b310ad619d83390dd508f611e85cd0bba17842eb82b5106e1ef441e883f106220cc4168785106a1e1c46a85130a22145c41d8475136a2104599882b15fa2d0c2bb88110a5613445634b338d220c8c35a861b0bf126d623a88350c6e2d0c3298543120f18943118ab891ab161c46a884114ee18543ed85a503b22cca46ac587106a1a0c51383db1072297c1d085a30b4e189431181e103b22ae446a839b09320af434044c78de2188430d85110e910ad611e85d70bc2177415a88a7115221fc19086970fd21ad430a8b7103b20c2a15ac697047a178426389070eee1f243e2832115fa1eec35787cf136a2d0c15a82610fa9241e34b85d70bc217742e68abb16962d5419086b50c2a241c2c3858911be22dc23a865d0ca60a8c32049078b4a07840ec89070b4a07640f08b7f08ea2d0c329852b0c521b0c3f98b5d81aa1d8a5aac6970b9a2d7419086b50c2a2d5446f88b70f62227423a8b4315061b4c3294b558b0e18dc34185a50b8619540ec82a304152d2e44c87ad110a293457e8475168620942bb852b09a22a6c4574b2187ea194a58ac69717692aee34b8513176929561908a3c949303543f844c7847a175c2f085dd0b9a131c3e887c50fa61efc2c38a490c6e289c1e883db0f9a120425a87530a560c9436d4a49965a1f52263c23d06421a5c35b83210a26144428b8bab0c2a1a5c2f085cd098e2924423885710a211d45a18a550ca52a3e31486c294931a5c5c48b15162e2e14596861b1719131e30a85d70bc217742e684c714922e2458a8b1716422a3c44d87af10e62aea547c683151d2c8630d8956949317844238a4910a12a3e2c386370b86194c32a847b04fa0ab24abc89317151cc645c888911661c3623a84d10aed1bde44183db11591ac634b86af8a261ada356c7f101aa1dc2263c5cd110a22ec52684750c6e194a11ec23d0f7a131c35788370d621ab43c388350d622bf440886210c3e186c419882d0f0a1adc289851110762d5454788408d5b198435646b193361aec420851316aa20ea357c6af0cc208f441b86b10d5b1ab425146b1847a1abc34a86930f7a131c41b882b171220cc41687850d76145c37086f7052e0dec1ba843702f201cc48d827104cd1abe11e88370f7a131c35b85170a221ad44158b89106620b43c282970c36187c1bd8375086e1b843a481790e62246c1398225043e014c0e38b21169517e65c48b9e898f08f441b89570d5e1ef441b88350f0e1f6c57e88110bf21c3430a86b10c3e096c12e883d044e087c02981e503de20c441f85ef0b0e276426385a28e1b1e1c41a8afd102220cc41687850d662a34288851710761bb43a48b550e2621043868a8f8e862e945d9829905222dba386cb39039e166c2d08667075e2e9438688dc8bf31e1c41a88370f7a2bf440885f90c362a3441d8b59107a2d544208bbb064a2a3a5ddc7bd0d8e1b1429586290c562d0c2b98571107e20c426f84610bc6161c34485c100a60f441f84a8f906a1e1c1c489a317762d0c2b9883108e2277c55c80e7025e2a3a5ddc52b0a922b1a5d9c73516ca121407584a513be2c825aac8350f0e2d545dd8a8296b315f447a4b558a562d742a38ac710212b0e159866a92af08f4191882a8e1b04ac56742618a56) (q (ReplayFast.packedGroup 6 0x195209fc015099101be09f802b80560aac1c6802b00de1e0c40e80df01c2036406a82fb05961e4c40f87f5028e20a4472823c828f1af43488a091046144c54681470c3e162c4124a09855623f41c4852b13e70c9451748f78bb632e2015c02b141201bc07080d905f608f43fa402b941201bc3c1881d127223dc412802b0711112e06a8ac6888f144c254402b93460a8c09685c9029200ac03c841b088e112c124858b036e16a247bc81d0f062394414806f0d22187c06f80e101b20bec035881f0fea17740e78a7711ee2a344f9882710460e8424f83a710322d0c23a85e908021c3429583d1096a2082504c06f0f0620745278811127228241c1814906220a8c0158079083609240db89c4949f0e3440e878310be01bc4d1838702d605cc0a4802b00f211042b98321142720a4411869d0e171abc3854a09927204b44d1838293c318d436d485f995210940c689a28c270aec5bc460f8d8e09dc36141138302044a2c8c0870ed509161a68245062510961c6838705562592125c6750db105163508a7880df01bc0a2850b0f06207406f80e101aa207c3c981c1036e051c472824b083610943078611149e149a125c24b14120a141c444fd8b52169422189e0828f20a451e8a770c3e2dcc412406f828a050c0a3850b0f06207406f80d901aa1e4c15d84fd0b22106c224843d162a2044472831114260d342e48829134602fc30982fb0cba196403785e90c81184e49788250c3e29da2c8c59115cd13f606f850b0f0613f44088bdf17691646285859110be20445ef832119b6336431a86130c2a1ae266dc6a119b328f4414485f8d4e217a66bc6230b49335630a8a8c99a71aa4099831494bb125c52e470b81c2207a07cc7010e1603e2668c8bd06662092667c5150d7533360298118838732cc17281c3050a0daa49fc6830b8a170433a858f127e31741054a6994d2062265ac52b153131464c689d69553177c5544c3b97b60bb2580c1e5160121e6099887882e31a1c0b84bad87262eb250bc011142d2c3e1ca8b0e94ff1a1c53f4139801e04e25e3c591178d309e35286a10d46249258cc04100861712586cb1916190dc61b88c3a981f00d46134add88aa2b725e8c455181d1ba601c86e895ab115456a4bad88aa2f4250bc013142d2c3e01b8b0e971b227c5c649bf8fca2eb249acca3126925864df896083af179c0eb4a7f86ce29fa18bc683062d2b3e2f28c508fc30acc567400980121f8209cc6a9027127e62e889f8976f1a1c5db4c4b8d0a312a4fbc68d13ed27fe2c389fe978f0b145e3450d8d36143257cc58715f128fe3128a3e955f00ec55747c381161f0a4fec68d13f9316e3468cb4965f17a462d430b81c20c2a55cc0d9165d2a962c68aa4924b20d455c43e1857224921efc04307c1005602183de801b22840068014999706ec1064c27809a011c6134cc9816e01aa663c6610d6930c60f78c30990f146c2908016802b228400b80150ec5216e06a893301be1d8a09cc139058e004c004842510b6321c18c4bf397e612e2662c66f0b492f8e101868b17c50a961528c7299870d2c15f82e499831a340684bd18a6214bc5e849bf8be626fa5f1c5e717c52466651891887bb010c1ee4cbf94a62a0404d406d816a01b4119435d857e07fc1ae82e4997b19fc25f4c0b80160094605802f046e169c13e8587041d32ee2c781fd0b8532e61d38338996f0e842d34cb5892e041c2644a118ba215ec5084cb385d205bc17243c9805e0f22658c6910d8532463f780df192132be071876e995b1a941af86d6995722343f3c0e10fcd32a61c6838506b23152653c0d701c61e72652c1d503b60e72651c03f00820ba2650c8a701c21fba5dbc1ff06ca0b92013c22f004e08d24f1c2c113c516fe5db84b8821b080c17440d181a204320d7c57b0d22246c37586170c56181c38f85bf035e07d264fc3350c5a1b1264ec4450cb9326e070876e99330c2c3f44933857624ca64bc0df0f1d32561d0892a992707545bf4c918ed203543f74c8f8fb2035464782bb158d323e3ec80d5059a07545634c8d8646253a3d0c7e90f42035450b830a879f11141e74c8b87b6100a644c4ad01ae0e62572cae50fb9321e1428248990b1e3c06a87dc99070d2c1c24ae583aa076c5724c8186b231fe31d86d698fb2cec37e85350d8d31ee3bd80d50fd131e622f845d0da931de304864098eb03843ec4c7380ce08da0b4c7010e26246c094869f061104360b4810c98e3150c35186d898df0b0410382e8805300a41e74c6d85820e6a05ac22f016a08ca4fec2c313f9075e2c381df03ae0e6c2e34ab785720c52175c7e7156d0b8e17582e298d7144c50e8a1b0cc22dcc3574a8788fe1984543850896cf1a8c3428b669403112c500492f83b224ba634c4210ee60e6c01f868511d9319e2138015002e0e741cd87730a8e1a1426484bf09a6042a619cc3305b931961ab838498c71a4c30b86b498c3199c2cd4baf8afa2eba62ec68318b926ce34589b298bf18d449f4c5d8c7e0d6436b4c558332315262dc6330b1a2a72629c2a718a53166319858d0b85315e4ec883898ab063404d4c5385f608ba628c58713b22d2c54e49a194c631244d04c4f82ee0452626c01f076928ee2f18a3a934b269435a4c4b8a8e1b52624c6370d061b540b986d6988f02940518562988b2edc25a4c438cb2) (ReplayFast.packedGroup 6 0x2466103891895a318dc2f48652958f02e41564a99802e1d72541c03f00861312539c6dd0db21b5c2a88a538c76026a528c3bb0ae1293e01f804105c5291e45a89f9116d28960ac811893db07944e8c32505c526ce0da820a935718dc2e148358aca139c29f435d891e20d200dc01b06b90a7e00d829e884b006c21249a38036321a4d0c01b18cd25d600d8cbe92cb006c4d04963803628920b8c01b02e1258600d8c429273006c62a4937803626ca49ac01b1355244e00d8a8291cb006c57e45c98036172200bc01b002d234e00d8a529143006c49b46dd80361b7244ec01b12e9226600d8964912b006c489489180362392446c01b12c521f600d893490bb006c4d1484b803624e2118c01b0461026e00d809a8777006c469406180c20eec645406d8bce01b20ebc02f095901b62c381d712c201b2280c5010d0120d626688c2903b147424a8878902f1584216856290070afc17447e795d60b9a3e4c69d17251e6617889588eb70f4c25a45f981be0baa22fc0f30dc511761728cc105c511662988992889f142c46b441f81aa0baa20ec1bb0415105627386b6811f039c25d401b8036023c22c845f0ca50f2e34689ec8287306c1bd401b80360f2c40e832310ba1e64227814311421a4419989ad0d8e1b144cd8a3d06ee17ec137843509ce2c2c053891a8797006c1918a990796200c2f8894d11310f2e54c885d0f32113c20e841f082a1ad435b8435028622843f3888d0a220bac61e85f9149d050e047845908ba117c32c86db051e338a09dc1850de102660f782de8037023c22c845f1096006c40182a70cb1006e425808f08b2117c04c801b112a196440e845d082a117c0a183cb0276228436d8c27064a116e15782d8879719b433a845b08be07940f78af282870a3c40e81431132187c0e789d1113a2de466d88a08287207410885e3113a07bc09d8a51114104ee5e9870b1069006e04c881d1096107420f84150eb6249453988a10036291c3e4813b01e217344258099103a107c20e84150eb6249453988a10d22291c3e4813b11220f2c3628ad1028618b4137889d044a17a4029887c828703bc2e6885d089e303c0a182228797291c3e48099103a1734425841f083a10543ad89250796088c029887d0bd217bc44e889909c3187c4cf43cb909629cc450813b0686050e0e68ad310ba113c0e389b68277217422782dd05be0d0c1a28c0f022d025e25885ba8037212c04c881d083e107420a85cd0eb6249456381e503ce07bc0f5889d0bc617a42ab887d113229cc450881d10ba1e64227841d083e105415c813b162a1f245c080970ce219b4344889109c22354298881701e2223418a8113096e0bac0a186eb0912006c1e540978aae116c22f85cb0cf6163c04b889111aa336204bc45b012e117426484bf0216035c2714b1588b6117c17e8b1511221a242e5857916a904ee15c869110ba1e6422d844f083a025c22f804b00a601443e48c7d05fa2eec3718b15018222445688689064a172c1c18675032e04ea563c41d083e10541478bd303de22742f185e9113221f45548053158d2f4e14785cd043e08940e281cf113217bc4e3887d00a61f22568c45b08ba117c4eb82d905b622740f280e715a11d6e40e821108b6117422f82af0eb6228436d8a510d0631e41928ca88eb70abc22d845d08be0cf4385898915c2275c0f280e711222b4444e40999096026444a875b1122107420f841505d6038446a888c8eb7212c52387c9013222545e9888d0a26286c30f875b11312f4e346845b08ba123c23984c9099a039c4ef887c81331164047845f0cb2291c04c87c8966f2f4c59a40998b9a0264450828f19b6187c44c85ef10fa014c59b8226962b1a444b58325162a0e0a53cc53112d630542b04a47883a107c20a8a78811f18545238211011e33842f18ce91096107420f841519de0c8466f892499df266c35a88a115322942674c29719d1339e1d385a0985f1a146174ce1883e10543134ca985b219d40f285ca94a320745398a51055e20d204cc45d08be339a047ca470422185404c808f19c232a44508a73175620d23adc41d083e105417582ef166a24bc01680d50eb52a6620e841f08ba105422f86970d22249454c88a099cf0d5c36d4a47948e200a66ec29b1235291e20f8415148e212c66e8626948f18546738899064617c45234ce7883e10542ca8626948f291c1478ce699db17c40ee8c5299d71d1c149829b0df933a61918ce788ba117c1ba899b064a1b6c4504ce585e22b7a670c45908be3382671c32506e93386156865a99bf29cc4508ca999b632a266ec5f1054e291a66dc691083a107c22c845d082a1acc28582eb033a15ca654c8950d2232a266cc88d01ae038c3ad4a7388ba117c5394cab856603ac16e4ca9951a32aa5bcc68318f12b463448ad096e719ec2644b15883a107c20a819705d52b1e3e48a7981b20baa385c2af0e15293e06c87c894470bec499435d99660d7404d4a138a562a6a4fac28f13e9282640285dd114d088613a826f0441050e0a184ac90d30144511470b867a0b62225c513143501be1a8886880571e0c40e802b033201bc1bf8939089501be015819d00de2044411869706421c2a42fc6791901112e4088321103a1e0c42f802b033a284a037c783103a00ac62a806f0622090c225443f8d4a32020a3c65b087e)))) (q (q (ReplayFast.packedGroup 6 0xd601a8d0a9b13145c30e86b29b0f147443c49f193e21f8a6c2cd210fa5360e30a86528e0704a438187169acf05e46b34d819ae21f4254cc41f0bf22a626bfc1cd038e1b9a6bec2750e8127c606a89f08ee7037c3b94d7b82a629a25adc17916b535e61c883970b3135de0f2821c9aeb014c1124d0f973a0ddc0a98d0e9ae722ec49786ac98e7036c069892f0edd27de0ee8ade93a317d449a8c730135200e34681031006250c4e8480389a61a3408189f71006250c06d80d3073906be3f787df0fd60e9c4fc83d30a6e14e430e8991035d35c606c87ee9adf0e4c1cb85b69adb12043ad4d6b8a221ada6b4c0cb01c935463eb81db0edd30d60ee8c34940f1a2c5034bcd804a00bc5e64d459aa2351435e836f023e1f3c43587a711260c8c51e85170a2230041bb829302f233726a8cd451aa220241998d5b1045359e0bf86fc9aa335446974b018e162c043624d6596fe25ee0ec897a9aa3351435e836f023e1f3c19b8335064628f45c48c3d0a2e35426b1c323147935864978ab881f300dc07c4d5f892e041c2614d5d80a617841134d5b85e224cc5bf4b3f85e22cfa6acc7df01aa037c1c74d5785720c4a1f6c3ed07e617541ec459f872e0e442cf886e95530a5c5544d55850e19026a9c2730b71337661e8cdc9aa314444ab4d2d808e046a675c4311a59304e5ee8ceb1825353e5ee8c3d19ba304a08fc11f13f5353602886e89a970a6c1bd4d498bb6265a6a3c5e70b4d35161918ba89a87036c68fc0d90edd283e2e78a0e9a370bfc4998d1e99ff0bfc4998cfe823f047c06c8d1a9a83034c3b74d1b85fe346a4acc2ff12b134fe22b84550d9131162ec83d318892f865f086c688cb18bc3a0876d08ca1bc21e0c3c10b5503de240848501ed2fd60f785d70b7a23a41e88bf4931f07bc4c7411f823e346269ec1ef0e1533e65e582d8823f047c19980d91a5e1f5a0e8c1d119f134ee0ec81e10ee11c1e38380f6823f047c69cc0d90fb132f63398cbc827705f409d4d37866634ba69ac03700720b7a3c9c1d90f2534ce0f4821e9a631a3c3624d2f852e3002696c4350b412d2e2e385c1036a2d2a4d3c1ef0bae314404c88c9134d34ae0538d2a9a3b18a40f285c49a232eec16c4cf9875e167267ac66b0d7e16e261ac1e103b21d823c9c1e10f252f160f78cf492bf30f435b8c350df9047e4fd8d1d023d24b60698403125a0be4491895f078201041cc493d932624f24f6c5d507a627b243ec5d510f924f625d83d310fd21f61e9853113d902ee03482f90be6257c2028403078224f45e280fb024202ec43e4803807e01040488093149e200c1b549ed811e27b2637c4790809047e08f8d1493a3034c06d839a92c7056425b4459988e089208fc9d1023e0bcc06980d901b603743f8896308b2039c6378cfc92c71a2c081896318de0e6a4e8cd1513a23462596c57b0ba62d5256cc3bd0bde0ff24e8c9d101b21f5c59687da93a326c42d682f315b203643eb80d90b5a33dc3f585311326274467c4ad9857e1a340818d1115b2200a695c0ab0ac5340615f8d009a531d943184d2783aa076c00c4d2586ee0dd4053829314d1348e0ea81db0ef5348606c87f09a3f034c06d877a823f047c68ec0d905f2346e4998cfc93db12d433086650d8e27b42dd411f93f6047c68cc0d90fb9345e0f081d900312b8e5718bc8823f047c68ac0d90fd9344e06e8804823f047c4c24b1d81b21fa208fc11f136303644d84adb81b21faa08fc11f15b612bc2988cf919ee264c4e8c0e701b20bcc15b82cd01a6036c3f8876f163a06d44e84adb81b22b6c34687ea95b703643f582f3056e040c5e482e705122b6a688c2bf10062b8c1734ccb8506332a687c37506ee0a745344d0d87260e5443385310969342e0518a689a03340c6804d098fe2341e1e987e29a0b00dc01d84ba963b114c1c984810a6225ac36486990d3618b458e845306f2205c682829507a61d0258ec17d030a2c745fc4d0586f2205c2b1829d15dd019601e80649a070bb40dd83129a030bb41898283041933fe06980db0f1d11663f484590fd533f606980db0edd33ee18f86b099f314c45fe4ad788a62b5a67bc037007629043d14cf5852e087a637c68b18dd047e06c868b01a6036c08f8bc9040e1dba679c60f0e821b0a5c1c49110f11c565c1871483870bc410182b70b1e07540e14cbf8b1e32fa48cc013123133c601785a699b717e400b8cda92b71a84351801681ff03fc4ad4a678d42299a677c2ab0cb933a60cf81910135338e23083f299c31a8c2a686d499bf080404d4cdb883e1e7266cc5f9083e005c3b449a18bf22682660c3b9002d234649a88d0817b194c05e8654997f081c2e34a8181361b745404ca999461b74446495f83f6257a438c8710785322e1928629190f14ac36d406580ca026a5dec5fb17792a2e31b85eb1515268e28d89a298cf17ac31b85c495172a2c62540278cfa080c2e3802718cd31f6350887098f310c41f54c6d8786169a633c2c318d9268e29084cb134617e420f839b08e5315624a8508988713442ba4c1b8bf2107c00b8772982b107c2fc801700310f162f085dd11090f0e1e283c3084e2f4e20f801707312e4e20f80170bf21dc25bcc61513fd2c562c58680927f0f6c31b85e9127d2bf6155847914312bce31b8c4a92d30afc4b44aeb87fa197432980430e7d) (q (ReplayFast.packedGroup 6 0x8e4342897310d6208c5a88c3d17ee1d2437c80210c3e22d43cc880916fe091c0e08017175e28fc07389df1105098e3c6818302fe05e415c8325098e0b3c1978b51187a2fdc4ab89bf171a34fc6698315062604b41314d3f90ce1e8c48d42638d0a151c36f8611134210a45b740738d4a334c5eb86d70626126c51a81c10d0100861338263004201ca69cca350dad34863088bd49847131c1988a9b01e214f4520875507261d1a5fbc5171663188435d478d98460dec263829b17ee0c145a88c3d16621aec310878c966330f45a883050a2e1e36598878c9a1f1a3c35286b5101e20a430f879911791e361a489c30f1a1c9a5fbc32506622c9c5a88c3d17ee29145bb86bb086633725fbc29b0de21d7c26385130a2e255c29e8b8d19ba2a6c3528bf6984709b41bd495d92ba25ec356461d96a2318c48d85170c3a1aea5fbc97310cd13d634a851109e92fae5a886b70d7629145bb869308661bb25d8c6a512e52d4634a8d6a898f0c8c5a884c7160e0c8c1968785105a28f42888517066e30f466e8d0e898f0c8c2638b5186ee05e41ba80a7160e1a4451e899b0d8a144428b826f0bf62dba263cb07098e0cd419b8333064628f461e8c8d0a22145c5a8817f16dd2d4661e837b164e0a6c66e8b6b0f322052263c4c702fe0cd419b8323147a30f45d844c7866a0cdc191837b164e287c14d88010ff628f4263899a960f1a4458340bf80ce02fa253c4a715be16746118598930b05dc4f4490197ee0ae44ac89848e332fac2d2411f823e155c69f893b023e2d4438c833312011c662ab88010e320ccc69087f49203240469c4d3f8d222c1c38c4d2185e634825a8cb510d222c1c08f85570e331a4451e85110a2e0dd41bb8c3d05360a4c585818914d21c643c6c78d0e8d2d46199893b1a72084417c83331a4124ee19187c70f821dd449d81af065a0ccc3de87bb16a21e643dc4b6d877236825a8c297066a0cdc3db87c70f8206bc08f8557143e266c51e80350c2a14446cd8b510b9a25ec55c4b518f821dd41138b51038a073446e84851572162c5b6492d81b21f2a0d7cdad1b5e24b469781af1a4b0c744c282ff01a624cc06c87db1aa227120d7c1af1b5e047c2ab8d351a7e0ddc6bd8d24835f36bc0d78d39125b1dd43e087c71259365e14b8374838717d432d41af9b2e0b3c17981af059e240417981c29a8b003c003879c9a4306bc0e1c1c31a41047e35e836f023e35143e5490185e606bc4804daf8666323445388250fa20bcc0d78901038622ea589cb070e8e2c4c6794dad963a1f2a1e5c2b705e60f2a6d5c2d905b607cc0f889b697df14c45f74da98cf6163c0eb40b7877a100c1fe80b701c601aa5b9c52b01ce2dca6bbcd771009369e1578a149b4b03845744da38992243c2844da18c4a16aa5dec99b147a10d42738bbc9b3f143c6cd4799857e1e626cec99b147a30f421a87449b37188430d874888d71bec3a5846a9b3318942d14c31910622b44118c31116d322635483c284c3098443c4c2581e230925f0c69d17c22622612cc251429075e0eb8c88995f035c6574d7781c21f5a6b0c487096d353607087f09a8303843f64d1d89ce121c25a4d0b87560fba66bc2cd05760c2a64ac0f11796347416f4bcd8b12335a20ec5870bc627fc2d1841d16f300c41cc49f78cee1a9c35483c3095925060258d4c8bff10d42ff41c386de1af434580d901a6036c3eb876f0bd6080c0e181d5016a006a480c9011a8a155c4fb8323056e03643f287f10d1625040e28b79133527de4808c8d1ae1250619182971a5e287c5ce8325066e00d46bb82e4925b0c8c49d49018f6e32346b0429d8baa173c44241af93ee0a7434881af064603644cd87d70c2a200e2f880db12f635020d7c36f0d7a35142d68c9f160e261440183df19ee24b448085d501b21fac0d78d6c925b136c2fa8bcd12590a7619185d7053a1a445838b9d056e35142ab80d9052e34bc50f86b5064a0cdc01a86150796089c11287eb038a07941728c9515290a763488d71160e175c6a285570af600ec685898f038a25041d68a3d18c6144414e403b807600e42dd429d973a175c15b8325066e0f2c4c781c512820e443a38cf70dfa0a741bd80a3044d27de4fb8d97991a1f424fbcd9713ee1ee26cbc7b7165a35866b087d09b2b18742cc4d93825a05226c8c82d0d3a2c12086c2f10d1604325e5cbcb1429363e26880149b1b290408c8053009a2b5a678c5f9002e2c92555ccf11555315e41f883d18ae20c26bdc14f1616198c16d415582ae05544c682da89eb120c27a4d5f926635426a7c37706ea029c6bd4cdd85263372496c0691259340e2ed8ce680370afc00d4ca98d0e32a248cc68b123133761918cdc98170c8c6a7446588ae1192496c0dd1259200e1798802975f0b046814adf872e2eba0e1c68b038529ce3438a728037328c00d41df83be302a11ec2110479263e1798ade8ba7174c4c74ca985f232a248cc2c11231009e339802695171a1454540618bda01826a3c5871a8d2b5e01d8ad699c31a346af4cbf8d0a33824b4c68712d1299e3418a66883b1a2c65f428385061072309c2b70c2508b6031822c9b1700fc084809a92771a443628d450aae362c1ba826f1275362e51e85110a2e1a4451786c506ea14e41378cdc9a1f0dec0bf8c0c97ef0c7c5fb4d0b9a1e1b1a57acaf50231) (ReplayFast.packedGroup 6 0x13d40d345fd80ea242a27ac36106c601d427a8783113a17f448588228bfb208434287d90f0617f227ac0751a6a0ddc1ba817909ea18463ef87e5071d17f62a383ff0da913d603a837506ee060c0bc8d3509ea247c435838e89eb01d41ba837702f234d427a888f10ce0e3a27ac07506ee05dc15c86850a8e207424dc6d50c6a098c213c525168d0ffe1dd88fd0a3a0dcc31a89a0834f069c03a87eb06ee25cc57441a785720c54669812306260ae403a8377030605e40d387a3111e219c1ba838f97ee2d4466e41a780ea1a144b986d90dae069c48f886b0a561844131842909ea33741ba432b8d02035424d42718a56154c2b0816d02ce142c0a441bf8d0e1b640df82ec84c7109c13141bf97b6083400981bf0d0213fc24d4263883e33c20d3c7a703062c9a05fc16d0a06154a010c271004102be22a8a5280ef223c69f4075898e098c05f807500ee0ca419580ae80ef01d403b82cf04c620cc41d83230e5101de03b826312ae1a3c41d83230d5d01d63c08077064a1a84351868f04c61e1c18f8329065601d408481a70bf22bfc4ad841f0e5e1d3c1c78b8916a21ad43788d9a834f1e1c18f80750852050c5a887df0ef21f9454a414388e21e1c18f81090cf2131c53e868f0cda19d424e810f0a4a25b429586cb034e0bb40738993100e08f40bb86b50c2a050a0d3c52508e2254c51f81a7047a0eec13e88e70cb1069e4a6880a821319e42638a7d0d421a8c347849d06de043c1788bb70d6e1ad428586150212069c238847505d6137c52841a78db60ffc2b9856d14fe069c39f84df0bea251a084c54b0d9624d44b040758cf2131c53e86a10d461a3c2a386db0c7618dc09f8d8b013a11ec02d80750a8e1b6c31b813f01ce18a4257868f08522cfc3bc87e50fae1fc42eb86b516a21adc4df850b0bfa15cc38281771999016e2a386db0c7618dc09f8d8b08f6041c08486a10d461a3c33682f113c624d402d807585d630141ff405b88f6151c36d8637027e039c20b8075189e016a3c3c679098e29f4350866d093a043c613878710721f6c417896d0a56264c07382e705e21fdc191823d02ee287a3c3cc27167e1f6a3c0c0770d421a8c13183250f0e0c7c194832b064e2b9c40d88150f0210a45a88a948f0f204461387db167e20e454d852b0f0e25b259fc5470db625b431b803f027d25b6238852507fd254e292847109be15dc1dd827d0412051c32c86250bed0ffe36d85730c760eea1b9c3bb0a4a23f209fc5470cda19dc4b6813e80ef098c2638077017f2104194832b098e210434b831f10ee227c3d98b5116ba1ada03bc263064a0ffc1b98329065601dc057c697063e2d4435b85130a2e224c43587a7152901de34b831f0d0e0adc2638a7d093a043c3cc89730db21b5c638852b0c6e18d467b86b70d6a142c28b861514a602bc1bd8177047a254c26f80770fd61f5c59f899280ef05dc5a8847b056e131c53e807717fa0e4c54a40778116306c4038077017d294e22989c397fa223a057c47b051e19745a8809d093a270c0cd80af0fbe1fac3f882eb0c3a35b422687ef07721f8a4e1c23d12a6137c66e85f50ff50dce1ff868704c60c944e1883b06e630aa394c183167a09b4394815d18511ca628984c706922fac39449c387fe0c941318a53138609b41918687056e131c53e849d021e1e644b986d90dae31c4045847b107214ac31b863517fa20fc417892506f61f6c1e9807702ee20c411e80bf0fed294e131832502b205744c989731071270e13188330f0a0ffc34382b7064a131c53e82cf138602743cc49718d0e1b64295854b1326026c0738c3a8f331b6436b854b14a50ffe3cc83ff12af0c9c67d882287ff1e641318325102220ec0c185130aca30ac295897108c2127408784dd107212040788a5f118e04641d083e507a201141ff88308f331e6467b8957063e1a5c194832b064e2d4435b8b0510362d7628b8a95987a33745c3891a92af1e641318325102220e43ed8a9b0a561b6436d86830c7618d441f882f184220c45a1818f033628e23ccc32512e502fe49a80be827b149403b813c84c7098c1928799123f224c0c18b228f33131c44f845308aa2ff45d8888e8f1b140c48f42638646098a20ec0df16b90dce29586d884c71e341b9817f02f20c1426382630cea1a3c35286a70d521ecc43b800d085210744e182731a1e1ad430f88bd147e22243c9c5e11ae9107619786fd16a230f43a342638f1a0dcc0c1817f02f20c1419284c704c612bc67b8b51187a2fdc61189c304d209c45fb8c3d16a21204257818302fe05e415c84c7021e0c5418980d10f261ed443b88290fe61d1c3a48bd70eaa1be429e802117fa185430f83d1117a12943cc80df083a0e844668a951a011e4e08784af05720c54068831302fe131c3c987d90d0e2ebc5cf82488f270ae418a8bd7021e12bc06883130f2629f43438baf0492037c211479397ee30f45a88481095e0ae424e88150e921be401086150c3e2094252879307422a54039426384c61e341b9817f05720c9426383130472255c43b88290fe622cc6698bd70d1a2d4461e8bf70e921be4010861f117a1e6440780df0ec6091c0e08baf002e039c51f89df1111255e19282630f1a0dcc0c1817f12ae2ba44b987ea92af0ae41928315021e2f5c4ab882101a21a1c5d7877292af0ae41928cd30626))) (q (q (ReplayFast.packedGroup 6 0x12ea419c6a71911185e34986170d6520be23c865a90431a4451786c5177a0dd240ec689091e1a0415d81d6902b14c425d481192fa1f9e49d87ca82871a1c0a147a18a9627823c3c6bb0a2a1d0a366c5eb050b1a0c4d5424d8cea16241268249050a0c52176c4b7096a03d456b408f8d0e1b5c33c808f05d9184630f89d28b27214c0e787f88b230c9c5ca453d83c207641ce450986460c8441544878922147c24344c7937207640f0839a890f1a8c284441583ba17c411b41b9836a06e4172429b87a617542dd4263856e0bbc172417982a228920b5c4570b2218c2084c0d118ea042435e817906460e541dd8263053605aa1cac33116a50a6e0c18b23164e0dc41c98395118e219a0b5c86b0f4e22b4078816a84c705fc6a54179821203446d283230d0a2c9c1bb8325064e05e435286d70c6e0a6c08a86850d4a123c15c86810af20c9436b862905ae098c2dc429b916e21cc44d837084c71a9415c86850dae18d436c854d04c618dc24786810b9a038420a859303ba0a6a20ac01303821e3418d429b90e236820bcc83b105a20cc1b8416b882a114c22a84ba821303440848323053605e40bf8c750aae1af4070816a882b1c043788759082a1adc35a8d9b090e139c25b44158cc21a5429e84b682d705ac1ddc32f052630020b5c779187a0eec2058621198e05aa14dcc7501c2352c1bb832f066230f42ab86bd053618841ddc7eb137e03c434a8487082a12da14dc6b50cc6198434a89d502d71fac3f280f10e0205ac25b41098996151c24789290d0a2a0c30883b313461e1c542856d02c6005423d8cdf1515041e4bd830a81a301d41dd81090d0e043c15b82f1142e034408388a481a31a1c03a832310c61e7c445810f12162cf4192826d05360b9c06884c7106e1a5c58b895e898f1a1c3528d3910d90ffe312865c87770424343807506460adc17883bb176e2a041ff88370d2e1ad430a89030d990ffe15b86870d4a0d7c36b82e506e7348418941078d0e01d408787a1056e0bc42a381071a460b32083c2b7020e338462d810d1b1d042603a88630f3e222c40f837100ea229440f8323021e042441b82af064e285416c88a303ca1a142a38a8b07660ddc3f48177084e069c42280150d4614741b9410980ea229440f832307fe228c07887e702ee1fa461e82b9114a218c44581090cde19c434184c71152204445386cd0b9e15ec35d86b50b321a542188744902307742f885a7179a2aac660830a8213228c3528073064a0d841b188c5124e14ac08447e780ea23fc45143718646060c1bd829b06e2242a1ffc4af0d4a01d42a3897318960d841b1892701120ffc3f447298e521faa3d1c0f10fd51e661618a888f0f132c54f478181ce14ac25d47738786366239fc20318cd1ca668484ba8d9b187c453461189962eca263c5431b0d01d6191805b80b6131c43b889f0f6601d4366460b87ae29022fec09b113a31fa27ac3af0b310e3e23c89e486e712542a68da286cf019c200432b8a9e1b6214ac3ef07e20e8c23541a788ea151c621416b8eb214f20a1c35f05c904f631285ef0ca5042624d851d11f9016e0b580750bfa016c2578cf706ee0dd40bc810910d6224c1c7410980ea0ddc0bf817902ee0dd425782b70d0e043c0848211052a04f4352835f062a0344680835f0d4a1a1c4aa413d96a212bc67b849d047a142c52f86b70d762ddc21986930d2e20cc48d410980ea0ddc0bc8375095e33dc3088687077601d41ba828f06ee05dc25782b7093a04241b3835f0ee61b741b985430d9e1b4c23d82630cb2182c19541098d0e01d41bb8177095e12740878c71034e04f4350814302122bfa09ec49d095e1a1c1dd81a718e20adc4b886d7011604f431a84f515fd016e2fe805b0e5201d469747299ab6202202dc07500b61f7c3bc87e50d9b0ddc1ba8179071d0eee15b873e86e7106409e405b856e1a1c03a849d021e016c1b286cd0e521e9436e83bb06e623f428e849b0d42306a394c6870e52003c01f80070022010c63484c90cee26bc24d4773856e1a1c394873f99460bc43bf472986ca1a1c36e83bb11fa142c28e849b0d1e1ada366c35f06ca1a1c2a387a510720eec34b86cd0e0a201a366ca1701aa1dca02dc2b70d0e131c24e810f14fa31c436686db12da1b6431a863b0d1e1a9460d83bb00b62bfc382cc0504791b363438c71056e131c53e849d0a8e152c0d386cd0dae1e6431a819b027a306a366c6a10286306a27ac2b705e21f9a0d3c2b70d0e01ca0b5c16b095e01d42638cf706ee0dd45a8817902fe060c0d3881510360e3a127cb4309be15c20d3c4af19ee03c46128a9b05be114c29e826b11e505ae0b580750d2e242c127882310d6224c0d3424f82d61a5c27a86a30d421c1436686cf049e1e0c3ec8ae70d6a1854213847111421962382c4f50d421a8c38288210f061f64573854712d91c16127816a89eb05ac34b830506de13d412788210f061f6434285470daa0a341b483bb02de1adc2858b6915e618d4213801511da2b9a127c2af0d2e01d41838375049e1ad227ac69700ea25cc44788671042069e15782db16a21ad435b84350e2905ae03a816b0d4a309c48588390fb620ec2a3837702ee109a0b5c1a700ea0dbc41c85fd10760ddc0bb8c4b09ea25cc146816b11d628e227ac6850a8e1b543ed8635084e20bc62a8924834f) (ReplayFast.packedGroup 6 0x153c19084870d5e22a20a0c389127218ec32a865902821b6a13dc83f0d2e226c43987b10f5e226404e86f10642254a138c1db01f6209c17d880d05fa1f4c41f8aa7169e0abc03781a7113621cc3d88b930c6a09c4192837d1132285416d82d90caa196404e81e70b9a118423c8aaf136e221c02383f084e301bc5c9863512be03ec41381db05fa1f4c4f088cd0a56106c458406f81f222dc3d884190fe209ec0378427107d0506295843c80df0ae444886a500de0d444328177031a24e40cc81410bfa0a1c34282710db5109e3f880f9116e1a5c19086af12c1106e54d896084f722fc34887f10836069c07d882703b603e445b87b104f628bc6588325067a18a441f8427087a196415182ab10ba17240968249001606dc0e084a901c213f422044a983b60e0407c88b702920384500844191520c7c45d443d88c219445308562884f106c1408655087a11041c08d9310b909ee45f87f10836069c0ed82fd0fa603e445b82fb101a14d4297842709520a0423788df04f512a63f880f9116e173413dc27b085203ec41381db05fa1f4c07c88b705f6203444d88730f5e29dc51e85650302096c30d825d043e07ac48d4427917e14bc214841b113621cc2308559050229dc51e85cd0c36251c12e892915dd069e3f88615034e038450d88a8834f03e40d388b684f7144c4b0407180e209920d3c513134104fe15c8133126103e63f881db034e03ec41382fd0fa603e445880f1131220fc15c82fb027e1ec40ce838910ba04b418a895b084e14ac07089931151069e45f87f101f6209c0ed82fb05fa1f4c07c88b1027e1ec40ce83891226217428e85250f422e4a09fc80d064a03c43d88c25142a0b7c46282af03d620fc1a8884b117e027429c89df15ad03e60ed87b10afe03e42cb88bf027e28bc362852b0c52069c1bf884b11fa0a5453841a784f6069a14ac50b0c2a29da0d3c1db05f603e42cb88bf027e28bc295880d05fa1f4c3d88389034e217444389df01ce05d409687f0827f0c943d8813f04f6069e2688475071215d42a4885c827f0c940ed80fb104e0bec40682fd0fa6221c46f8053027e0b5c112828f187e0e2209fc1db05fa1f4c17d880d13be221a07cc0fb104e20fc07c8325067a22fc4b9895f167e1fc207cc0fb104e20fc15784af03b6155c17d880d05fa1f4c44d87b10f5e1d3445f81a7002a221c46f84a900a622a45a78aa705b60b6407380eb027e226404e80f905291d3641f857f095e076c2ab80fb104e0bec40682fd0fa62d3c5538a2f0d8a1fc40ce80e1115208f42858a770bf618bc3b5874d163504fe3428547027e1b62337c15d096d165e1a88bb08aff1a3c34889ab12e622fa125c66f049512a62658c2e834f069c44a8a8483b7076c6b9426b84d62aba19cc6650945076e4d081db13561fc419c85dd101a0a9c61c88b70a26165a19ccd8501f6209c0ed84a90afe127c30f83388aff144428b89ab064a226c43987af134a19ac16d857f0afa03ac47083af094926962898511134a26ac192889b10e61ec43d782b105660b541578b03107e0d4442588bf013a1b144c682750dfa054c08a49a5864a21cc3d782df05b203bc07580f105620abc581883f0eaa0d4429d898d117d12a607d88270fe2076c56589ab064a21cc3d884a3095219a424183ad075e0b644d2880d135e22fc5f38898935f1b1430b8d7c934b0c9433482d9113621cc3d781e71349165e5468597095126ae34b8691107e0d4445f49718572280a0edc3870f620e1415181da919b1a1436b477185460e1222ec0d904790c7e30f8a8c84f706743f841db92721fc20a6c27b049103ee15b814d05de25c441f834b01f619b44e282e7037200b4065877081f705344b8883f06960adc3d889cb062626ac07d81ff05de27140ed80cd119903ee4d5814d12e220fc4e5834b05de0adc171845d01f60c7c4c749ab856e25c441f814d06960c4c1778ccb05c6271406581b7005a1dc21aac38d070e0d5414f497192e22cd40a649718d2e0c8435a89ab12e220324d5c14d056e280c30f88ba92e329244b849a58c2e23824d1c3230c3e26924d0cd4d115125c642a8d3b117521562ee86108bff0bcc15b801301f62b8c173414d829a215218fc0db03aa1dc2116c2f9058207ec1168ca8829b25c43f840c38d2e0c7c19382af05b60c240a686b50d6e030c27685fe92e3038406c88a900ea1f4a4b6c96d01b21f4a4b6c85500ea258607088a892bf1a8c3508b92823f127402dc05b023d256e35486a71725255e31186250bf12556233855e92a71adc6cf86b492770dd410f822702a209cc01a4611839e1842436c5d507a621b248fc91f01c2112c426491f8c2a187c429891f1276211a48fc6210c360384426851315960ea448f494784b609746ae493b8bde03544bd8c969253060402685650156089a48fc7891092210c06a80df15f61e3c0d588e081f32abc0f780f8877f17840f783d3188a0a6c51885bd0a66199c2c1858111920b7413b80f3077d23fe601859a91e7161c4f348eb987a2fdc5a88742878317cc1e04869838e073447040278bd6009c50340fd892e03f426243bf90d2246c37e84630dc6012c1f8411d823a032c5e743b7877e0edc5e948e7867a2f8225ec4bd07b9231e078848109722a6c16e8a1503de07ac0ae8b7d15ad21c62ec8d7490db03c46128bf31916)) (q (ReplayFast.packedGroup 6 0xb8e2e5806e858b1714037426b8b8601ba127c5c700dd049e2e0806e812718dc03740918b1a01ba044c58700dd013e2d683de802b16b400a40438bc601ba020c075088100fe1a886a5119900f615c88648067188c3294011854e17c432e400f8a222dd2003c089012602442138127058a010c01f824f0f4a001c03a877709a61304295854717161ed2003c78b000e003c008876f024e067412787a5008600fc01987630a8e1a1463484c90cfe19dc24d40338f1600441628127049e1e9401e8d450d2209ac0208325145e2e9409387a5008600fc29584c109a21e5c2ab879b0f221a4416286c500662c6c3aa87590ebe1c6c027818b0e02046c13a80491a21013e3ab873b0eaa049c3d28043007e14ac26084d10f2e18a458887910f36013c08d80a907da0e8c1d387470f5a18ac17187b084d7049c2ab879b0f221a4416287a5008600cc01f82af169e26243858123067a1f2458d80eb0a562c4413a87570eaa1d64260873b0e221c0426881290f2e0c3c027860502361d1c05483a307d901060938007001e00443b7819d049e1e9401e8d45012602440448043008200fc51c83e104d61304268879706da1ec434484c90cf619dc2e58a3506250db61628389051e0a9c3bf81ef10e109ae0938691000e003c008876f033a0b1412787a50a561b0c314826b0f2e13441c48387051e0bec3bf848706da01bc0f7821f0e1a142c51e825d14ed0db60218041007e25443448a2084d7049c5178007001e00443b7819d049e1e9401e8d4507c60b141c48387051e0bec3bf8a4b00a62e9c4ef403d807a00fc26981a305fa0482127c011001e001c127878f00ea2ae43b7424f824e001c00780110ede0364227819d058a00446a28a9b0a5612bc24e824f024f001c00780110ede0364048808901260044003800f087a0044003800f0032049c3348a1c824f0044003800f0032106c3bd836d09c6049c23e87a5008600fc2898c290aca14ac13587630d0a3022135c4610a56144c021803d007e128c23f898100de09ac4f5840084d70b142fa85ef0efe1eb44eb86c10ba508d60298a908393014c6ae89cd04d6088a093c01106da001c007876f024e03842714127802235140938111058a03ac003800f0032060c3c5817b030211f43d2836d00821e443cd83e3099a1dec57d82350efe121c25484fd0f6227643d68b9903921ba45b089b704da089227ec2c50f221e6c01989d703de089413686f10dfa1cf41ea85bb0cca160458f4487808217742eb848689530b1402087910f36088c0f78ab30f622e644ec87ac846b010401e82fb054e17d411a44878f5a27643d84127858a0db416d82dd024e106c27141278022001c00780191a8a11f43d2836d099a1dec55d8513159605ec3cd8181006609cc38087130de2060c3c889c1024e29dc2868d9a88fb00441b68007001e12bc64d84dc87ef267c011859886db0fdc008836d000e003c0488043007e121c3d284c10a5612a43b7868506161ed44ca8555094613dc23e44a9858a0b3c0218011000e00fc007891717fe301c3bd44878022001c00788d708810fde008836d1a8a001c0078019090e0fdc3d244878022001c0078019090e144c3bd4487808600fc260852b058a024c0488089122e1a143da8995024628e422e8a2e88fb02440448093058a048c51c866d150e1176192886087ef0b140088007001e0fdc220c30b0edd0fde54d80f10ab50db6008800f000e347a171c5e316310b163c1809306da0c14220868701220b141b58a4f0022003c003878f01120bcc23e42c58f0611041b686870f6a1a7401f8041058a0b8c19283f7145e1a343d2896b0f52067429b83050f221e6c61c82a70efe0c846ce8a3d093a142c22e44418f06024c048808900820044003803f001e184c5e48ca31a8a0bbc220878e88fb3514220c075087b326c493436d8f060244044809314720044003800f06da0d2c3c78011000e003c3b7801101b2351403a830a86db1e0c52782ef06da024c04880890022001c007878f00ea109e493841b81c20fde0088007001e1dba1b6ca4f05e61dda162c2ef0f05004e35286d70db2004c51a831306220b1c3c6401380260b143c68314850f0a34320427b81460fc2138c221033224e4425877084430e1c1c682ab1095023623c808d0bea196c63b838e83b70c9416d41a78bde260a037c7f100de25b20bac6950a1e1aca091c69d123903ee317876d0a5e14d423287410a2a15940c086f081f3187c0e788fe80df1fc403781a703b60bf43e980f9116e0bec40687b101f60ae44ad812302ea2e4c099813f19a60c6445f83251096355451787fd0a5622c424a88790a1629dc51e865908f2251c4434175824601bc07d895b0572069c0ed82fd0fa603e445b82fb101a1ec4122893907120c944d58351109622fc04e8a2f0d8a1ff429a86290caa19642e6846108f2221c2fb805307e616241f883a1155e16a40e28220824701bc07d895b0572076c1be8cd306262e4c12386ac81f720fc34b80fb104e0abc03781a703b603e445b8271117e0cf44c48ae1145e1b1407388b10a5618a4091837d06da195413d865882471a5c3d88287070221740ba812306420c22143c3890caa19640cc827b88fa0fdc1fd84c084e3076c07d882705f6203417e87d301f222dc41f8aa7169e1a5c0d387b104e209ec0a0885d025e) (ReplayFast.packedGroup 6 0x6468a87cf026220ec190802503560adc1d182e505d22bb41ab80e7117206ec40489df124e13f444141bb804a06ac00c83a3056e0ba4065841b1a4e314a0d5c025026220ec00c8d41114a224c4358823123222e4049843d11ce06ec153841b0bce237a012c131107600646a088a5112621ac0d58823123222e401281bb8032156a0d5c019040e2dfa098c9c5026206d45bf413191620ae400c81ab059a156c45c88b1003206ac6a088a50262233422e41ab8746330a012c93916fd00666a088a503560bec00c88b50b8a187c2e7857b107632e42cd87ed16fe220c0e285f5054a314c0dd81f90b9100660d582fb054e10545018025003117160d588b50b8a324c45a861f035635044528c530bea190444145c58c3e0c840d582fb0fda2dfc4cd81f911722174212435383ca314a0d5c809165a22d40d586150b8a0d4c45645c59a8222944958b7f074207645ab435390122cb445a85c510460bbc59a868d125e345c3cc89fd06a608322e2c1ab0c2a2cb445a89510bde35920d5cd150f9e350445285d7165a22d4449886b0f4e2dfc0d581d9166a208c0f7871b0b8a1e6c45c899b04aa01340238053161a1e5c14883430c5a094413c471b9a2a1f3c6a088a5165a22d45bf81d9166a162c456871b125617bc65b479b8b8a34543e78d41114a175c0f7889310d61e9c49a8685087e20ec1578aa705ba03ac341828f05320e240bb8d2d12f2071c46887968d072d94112804d0dd510fe21f88fd0025171668a87cf0bae07bc5a780ef1076026447483450c5200fc45c445d915a109c40488b5149a187c3cd88f5110617142bc891c826307144118d150f9e20244358893123220ec24080f10fda12e41e88131116a187c526895e8263208c68a87cf1a2e022402181310d06117437b495f98c2256e3cd88c68ab7208c68a87cf10123504452855b116a293430f81cf18c21e6c44188c70c6e22b24a8c1ef1a2a1f3c2eb888300a6088c12b8870927f17bc4a2493983aa07f420d8c52926f11040fe86cc833f10941c2819f0fa5156e021855a926b0c941a889d7055e20ea2adc0890126156c4988623126a189460a8cbf07b924d6044843d147e30543518c810bc617de3d785f69263239c04485c10b4a24a613e89b2924f1a444a688b4923b0c3c34149198d220abc190833d1312266c5a88bf70e29244e129830c8e7f0be439f863f00d20f7247ec85d0f69091e1238422804f080c17a82a71466203401348f384ee18c2473c04301120a12472c43d01261b5a46fc5c1028e189a469c325079523461578aa716e1006615d82bd0031131e06b84c6914322840c8c1910f5d23364978b7e8bff1a1c2ff48bf81261b5245dc41b058922de03a8d41114922c65118b7e86571f4c195809a8fe3018c09043698d0e32b213fc6d70daa195405e81730fe209fc36e836891531ea418a48a1913a0e141a98878913b0bdc44dc387071a0aac406489981e2262205cc38704fa058c05c809a84ab088c12a822486ab123c2138680800f001c1aa4271800e09c2110c0070441050600381408a7b001c29e474d800e1d321dbc007076d225600388e69123001c5bc45fd800e17f2380c0070e01223600389d083af001c0eb40bb800e02ea443c007150121e60038ce88c7f001c31f4875800e29ca14fc007053d1096003842490e7001c6524865800e25d22fbc0070bed05c6003817090bb001c49c45c7800e171a425c007126920fe0038b24904f001c4724399800e0e621cfc007073d108600384208847001c211439d800e0e7220bc007082d172600385c8903b001c43a480d800e234a3fec00711411b7600386dc8fe3001c44e47d3800e22623dac00711211ec6003888c8f5f001c42e47ad800e26f23d4c007109508c600382308137001c04d47a584fa082a3d0c5130d751e6e0e78d028f2f175c0f7821f04460a4460786eb05ba231c39d89b70f230f54594478b806e26723c1c8130eff00ac3ec4777899a12fa3b8c5d717891db63b7879d00ea03843bd43678bea11e41b3408f990e023a3afc2fb071916b631d83590db50a1e2d68286811b16b404645ff8b5a17fa037c8f300dd1d3640e806e804f009c03744c7898e01ba366c6cd00dd0a16142806e837f16b40df473f8e7e01ba394c5ad0e511c6e2d68c308e1b2c0403747019b5201ba37bcc9500dd1ab665d806e821b0434037469d940e01ba345cbe300dd1a266a3806e8d072d2c037467f923201ba320c5ad148d18fe468806e8c7b299c037463995a201ba31bc93f00dd0186030806e8c672964037406d80da01ba309cc5d00dd0a062d682808bef259403745ed953a01ba18bc31700dd17ae567806e8bd32cbc03745e798b201ba2f2c9ff00dd178e624806e8b9728ec03745c7926e01ba2e2c6f700dd170e57c806e8b8329bc0374597973601ba2c7caf700dd1636552806e8b0f16b446f457f94c601ba004c5ad0011156e513806e8aab26e4037450d933201ba27ec9d900dd0816102806e841308240374201840201ba0fec1fd00dd081e103806e87b70f6c03744a98c7201ba24dc63f00dd121e31e806e88fb18cc03744418b1e01ba101c20300dd10f6341806e884f1a2403742318b5a08c220dc5eb00dd10062f3806e87c317b403743df8b5a17da1d1c68b00dd0db62f2806e861f17a4037420d8b5a0832107c5ad041d))))) (q (q (q (ReplayFast.packedGroup 6 0x30323d3c06112811e660308d668e9f01845ad474980c2353a01ac06100691d1e0308cdc8e8b0184609474380c2302a38dc06117f11c560308ade8277018409d418780c2061a386c06114d11bf60308c0e82d301840b446e980c21ba237dc0610e291bc603089c08ddb01845b842b580c20ad2375c06116111b860308b3a8c73018448d463780c21d12319c06116dd104e03084128b8b0184370458d80c21bb22adc0610e8d155603087488a530184378450580c21bf2043c061010d140603086fa89ff01843a1446d80c21baa22bc061136d1156238856a88a71a2c10189fd07b911460d2880c881f27a43db440d83b2035c20b42f785ee2272204c66705aa16ea057c3890f5e191405743c78a8a15ba13ec4ff0a01048628285070d01047624080f10cd612e42d982dc816b07743e9835906ae0bec05a8933041d021617d82a70709018641d8060810707945a6407f832a026a030c45308aa1f9444589c300c21494428406180c2047443d80150242212403f88010e9e11b43e3881b09a629ea03fc40f00fe0214204840d01061f9444580610b8a2dac2ea845708a633b40f285bc82430184207807f010a102420680830fca222c08e887b0b8a2dac00a845700ea1f1c2698a7b197a206c5fa895910010476030840f081a1024042808300fe115c22983c7103604845b58451023904864118060823b04844248555113e01843f2888b00ea1f1c40082ff00d20f1c08e84d103ba17cc491823704fa083c06c82bb0b162d9c2d383b907ea14a42b645558fca222c03a87c70e3624040d74121878e206c268840108da200409087d310a111b6030845708a611462eb81ef0b790486268840105f60484583889f0d0a1b6436d84510cee130c082845d8c76026a090c4d100d2068c090838b02020a7a228c3c709a22c1c44f86d90cee1a8435184c30e1a042c23681950031100623b81a500310f1e2688ce10fca222c3da840100c1047626883c7023910062008823112d0f1e0308b07113e1a1425f849710e6100440088970bba117208ec3c709a2130408e83cd88ea00621e3c7e50f6a222a030c061112e1f94445845308a20f1c2ad887a878f0f1c3f2888b0c7211d21e3c3c7079a155443d43cd80c2225c3f287a711150f1e03087e510760f1c187802f07990f1e03087e511161154229858d078e00a431984d1138518ce3f2888b08aa114c20283db138516362228653012621422aac83b08ea0c3c3f2888b08aa01dc52940af8a8e1b6a03bc3db09a20ff2030c06110f601dc40085e10fca222c044845308a22c1c3a7883b113e1f1c21e80af07d6134c29283a114ba100402185a6880307842aa407780c21f94044840103ba2aaa030c63310020db4207840d08120214041807f0f3201dc21383db09fa07f441d84d1160e227c2c68525097e125424b839d00c21c32319c851081e01fc04280830812103431987c70f3201dc10887e5111601d431b88488c6718cc44787998fca1e62319c36d07b613f404485ed051618cc41d886b89aa152404d806508ee1012319c4d507b61f94445845508a218cc080809b00ca101423b85130abd2146583889e90771f9431c888a9047173c22e47e581c21f92404c475017e15041ed85e9076e0ff222ec57b08b91fb617789768e9f114c22885d08aab07643a7440386da02fc26383bd0aaa100c1fe81dd03c2037466447998f32222a3e7c4750cb91ed615b82cd166a0bcc42480750f8d1e9e22984510ab7176c2ad479b8a4a29ea3ccc45508a62ff23cbc56d0ad6059c0d2878781361ebc254865a8ee7136c0d1856a80e701cc0094577808624c2084c211021115d60a88d7a846b176411a441988321dca21fc351087d0bde17b88a08aaf0c8c5d0413182ca04c2003c2f5000d04f6237813c8a3f147c5c144e38aae138a26ec55709b906a62ab81a88a4f155c29345538aae154a00cc575003115be2b780188ae715cc00c45718ae200622b6c56d003115ae2bb80188343068400c41a5834a00620c7c18f0031064e0c98018832b065400c45418a82006228ec51d0031146e28d80188347068c00c45698ad60062265c4cb0031134e269801889a3134400c44db89b6006223dc47b003111de23b801888eb11d400c45678ad200622a5c567003115262a480188a8f152c00c45458a8a00622a1c543003114962a3801888e311c400c45218a420062291c525003111b6236801889b3148c00c419b8336006226bc4d9003106760ce8018817f135c00c403f8f6a067442e85ad0d4a32043398199115218ec01f80be8e37016c445470d802e107c2fc874e8c83109c1ed824e8c73144c5bd45d18bc2014c1f845c588a611442e8855b874e0faa22ec45308ae16da20acc630f0d0cae23185150ac90b264d4800c854b0cf438641f988de18e20ddc985047906ae351832a8263058c0b0894881d3109c1ed8bfe804b02240d340199a2a1f3c00c88b710a1006668a889310d635044528019004a0b2417782cb05f6208c2ad88b9123220ec074808900862aac2f286230b4e04c451f8bd5182a00bc09c86a911b60392074cd150f9e3504452802505de208c00c82fb0ab622e400786911012224c43587a7116a293430f81cf1b122e6459c8b5912be33cc4708b1302a603a2098c0251a82229400c82cb0112010c55585a709fa0e8449588ac804b) (q (ReplayFast.packedGroup 6 0x1e7c431810d0fd20bbc17d881f100a28240e78b5516b21acc3338ceb04720c941a283430f6205d4569863884731a4416c86c5145e07ac60b40718d22229c30f828f0f5e0a9c15182ab100a073c4a78321021a1acc3f488370702142c2e4812d047201c40a442f7811a10f421f883706421a5c17b430790aa201217bc94d114d09c617e810d114e187c046894f115610f421f88e3106d043619087e904e220da07fc2b701fe0434081873e82cb187c065c3230d7501fe23a8525080216b403f8018811b023459688a6811b0bdc4268165019621fc40285f5114e173c2bd808d0cba196c30a8629133e16e40e28352811b201417b884d05f6059404680cb10fe11e442e42f7811a201458e80d10f9505960468805163a1f2c15380d11099023640288ab011a0a9c24c884c811b2c743e58805019621fc04682f7103e1e7c431830702ca0dc44264165963a0c1c065887f011a0bec3af88db070a05940d44307819621fc45585f508ea1264116865b109a182414388d0811b0aa404642f791560bc44538c8d109a0a9c406838481ff0adc07f42e98bea262a067c5f5054e2862065c0cb103e033c42683e3117e237a11fc09d0f8d033e065881f114e08fc40282e9019e1f2a174c8a70196207c11f8d1b100908fe0e78770819f323408488aa8197229c06582ef05e20bcc18d884c81970adc45380cb109a0c8c30f8c8d0d6a22ac3478697106e0d7c1b483730285032e11f88a30d1a0f8c00a8b35104e0bdc0bb87cb119a138c4f488051a46032c06784c4847f229c2bd87c310fa22ac343823f109a0d5c13181e5053508fe3e1887d056e229c47788ab0d0e0f4c1f185cf0af61e7c50881e502860ba4172883701ce0c9436e85b7063a24f425c809d04ea19a43308309060e055c11f816a91df0bc4179831b900a0c6c3e5487d914e21f4646884c90fb1f0c177887d114a1fa2466c82708a223323e1c8a7103e23bc40288f511561f0c1e983e30b9e03c46128bf30d8224f247ac8a7103e23bc402886d0f8516760e983ab0b3923be0f78a108f87346c3e5416185f60ae41c28387053e1f0c0b086a7062224cc0a648eb864a3002470c1a50719237e40282fb11b61fa2003c80d034a001a46dccd701aa348a468c2fb070a0e1c0ca829e919b0bbc59a8385070e06740ca8b37053e23ba0fcc093061e07e413f86a30d4221120ddc6b70a161fa443f80d903761f2a42ec7d307091e6629284be8e9f034c3e544f9884e0f6c27c470f89a215b2235c52b0a8628bc45543ed832a069404d426190ba1fa209dc6a30e9a23942a183251215041e1b78121052e1e7c4cd894f0c2a18844538d2f143e2e7419b813b0a1e139c274817f125a2e2421b87990e9e11ac387873b076a09842f7810684c321fc029875b07d904ee30d86210f3e218c40d813b0c6d04fe15c80d90f96334c19286a9027e2cd4455881f17de228c24a8260918711d420248bf83de175c10888bf114e0f7c2e986291186195414781cf043d230e30a8aa2917f21fc45cc8b910d6277c3e548b990fe175c431886b0f9622d60f78053046a21c455881cd05220a6422b486b85fa1f3e06980db125e1dea123c325067a20dc6698bd70626091c42247b1833a0e22161c47b0cb108de0ce851d0ae508b62fa87ce80c71a1429286d880bb1a1c11682f9046e0174031877b0dba0b0c3d848518a8e1b4c3f3c84b0cb51cce31186251089165e0d287a882ff0484426817f021e06bc34883230d6a18541918297143e21440e285e482ff048442687e702fe126664688a68637014c554417f82fe218c15fc323104105fe021879f066a0cdc0bf887f00a61a4419186b713362e2421a861508d60fcc1d0895c82ff0afc1f180890f3e218c1918a3d147e211414b85e902fe228a15fc337066a1e7c43184e50d220c8c35a8b890a52206a090c5d70422282404485e110fe28fc2cb8845109a1734191899b0c2a16942d18733064a0ccc196881f106e0e8c15f86a902421a0418d849910d51cce697884c8b2f21342eb8211141217342f0887f116a11d4191879f10c617a423e86231146195c14788b902fe1f2c1ba89a9179a11f4199881f0b2e034c448417f90420dec19a83370f3205fc4cd873315ae10d468e85189173358c42648b7914618a42f648b5909a0c8c2eb884d0f3e218c458c69110420cd419b8c11115b14a4434489d8d4e1aa4422486b836e22421e3c0330ad6006427b8c1a80cb019426d810309fa0f6c260820910d5081626d8857034611d4187808900662272032c30f09b611d42f4842707b601dc27e85eb080a0ee4102801700ca13e40c983c6914b067441348a188ea0c3c26883db0f0e01dc2b5840514ae00a244fc20904c5227623a80190ad613dc44bca3f00191e1e0d281950f0d20265e68c6c8923124428d88c28eef123c21383db0eee0c3c404489381c222aa019c47d0065223e0d282ab07111d3621e88be87630ec439a84fe8e031c043a6488b83da2f42441c0a30dd510560ee87f7100a0c7402d406180c21052341c0610d0521ee030891890e70184468486980c2254a07dc06101f52146030893a8187018406143bf80c20efa424c06111d520ee0308aee90470184434437180c20dc2253c061094d206e0308d9a90030184470461d80c218723f2c0611b3911ae030846a8f8f01846d547b580c2) (ReplayFast.packedGroup 6 0xadc057884d020e22ac038808f0be217bc402887f07a61a1c69783250db21e040df408f827601c2046c0b3103e02bc08388ab017a01c433a86a30d421a943998845011e18ec046897b0b4a168c0ee88910876110c40285ff0cba2b1c11e408d811a017445180bd00e219d408388ab0d421a8c4228a3f10fe0f4c21480af0d4a142441b868f0166207c343884d0f3e218c2f888050d6a0a5c0a0837b0ea6186c5188c1102fa0ca431c408f811a01c433a810711561a8435188450d4a20dc39980af109a1b6c0b883250be21d4c402408d80ba228c05e80710cea041c45586a10d46211451f887f07a602cc40f852b0d9e1b2c047875b03ca199414d405d820e22ac059881f0d0e0adc0388163021231f402e854d0e66211404686750d9605c62d1843b0ca50236057884d064601c4059881f02c6041c455805d0a9a1ccc292868710ea09fc04686d3100a0f2c14b8b3d0f950236178890280bb02cc40f8163056e02bc4268107115601c40b8880503ba0bc45db88870552017404687ca82e30c8c343829706f605dc69783250db20f2c34786a50e09058e08388ab02e214940b14171815e213403885f1100a02cc40f85571a5e234c3e5416380e217c44028107115602cc40f8687015e21340a0c29706460dec0bb8d2f064a1b6c36c86470d1e30142b940b3815e213408388ab00e2218c08688a30d0a050429280b30be2030c4028837052e1a9447586d8816702f408388ab015e213408688a3028201c405986850a4a0ecc08484bf0986005423a80190ada058c0bf8733108a110c57541098cf6125424b87330a7a1692059c2cf10c61344269887f0f96175408480b3116a20120a0c171020e22ac08688a30d0a02bc4268863018620dc35286d906c605020b8c10711560434451855102e10506191814082e302bc4268323020e22ac08688a30d0a05063cf8863018620dc35285fd07762f7461e809d0a5221a434a85551036333a086c10d1b5904c619182970bae07bc1bd8d2f0776089400e8b63187a0cc4051816b0a0a117c474410d81e202bc4268107115602f4059c2cf10c60c8c0848805052e175c0f7822505ba0eec1ca86fc815f02f4431810d103e04c417d82fd100a1f2c2eb81ef015e05dc05988a301e20b7416f88e9023219a413b866f0df902ce09880af07020dfc05e810d103e0bec40288bf020e22ac342807f087e20dc19086970d6a1fa430a8140815f01c405e810d103e04c417d880505fa1f2c45f85ef020e22ac05780b311461a1421f8837064204fe34b870480ff134403f40b381e2299404c40af82620df43d7828f021a207c05e82fb100a07bc2eb82fd0f9601c408388ab015e087c0e28bcd044a21c4022887f016615442a7804f09ba2114237840481671b6c12588c0815f1ebc1478547015e02ca098c107115604c421240b3849602ca05ac5f1054e02d41c5413182620a8c1304131820e22ac42e81990fd1043608388ab05de319408388ab06ae1a1c13182ef017a01c415382a3055605c410681ab0501041e03881070d22091c402813f0bde07e440f82ef021a04c40dd42498a1615ca098c2ef104e320c09887ae83f301c409f85ef10fe041c05e82471172201209fc071027e07840ec8c7a827f041c05e824700e22f3409f82a3050e07e440285a512f619d433e8249166a0b3440f837d1a7a0c4c41b428785560a8c0388321021a1fa441b837d0b920ae4669824905031ccc4bd413f80e22f3408380bd048e20142eb86910d7a0a0414583210fd220dc15c830b12f6185431287330d6622740998cd30a1622a4143813f08f6196a145c3e30d22266c61e86150c42169432a865d0af218a423a85b7175a1b0a140cdad10fe041c05e8247100a175c03886bd00a60c1c30a899b04aa2cd45cb424780e2041c17d810d0d7a07742f88ced054e07e42d28655051628da083c84d020e20dc1968d2f109a041c41b831d065a091c03882f70bde25ec05e86bd100a10541e08bcd0ef60a0423a890b0e9d041e0388247109a0bdc2f7897b017a1af4083880503ba0f045e685ab0ef60a0421d813910890bde42682f7100a041e19186910d6e041c3f443078b562f341d08ce305010bde05e8071048e1af40ee85f10b562f34140843b0791091e426832303f318544cd417f8a3a1fa2068c5430e9902f66d68071017a0774037873301a222ac2e58093011a32fc42681f907b9034603880bd03ba01bc30a80d1109a0bec086899a81a30c8c4cd40bd900a01c402180d1109a05fc2e5809303f20f7465f87330b8215dc05e82a3056e0bbc43241f980e2022451f81f90c46211435185e30c2617da0fcc0930b96010c590895c82ff2014068884d00e2022402188ab0d2205fc190810d0fd220dc17782b9103e037c0fc82f7147e227412386c512d622da17bc07101a2213408682718112010c13841f980e21fa4190883701be0344426810d05de207c044804303f209c61658aaa83f30ae40388089008628fc23a889d0066091c422846b046d05fe455869100e2010c35a8615027725ec64c40d18f3e218c1b7832301a222ac458817e81a30a5c03888e703ca03443c9887e81a310f41b78071011207e451f862302762112038c8a700e22134191849911562c743e58307011b08440684071914e0bdc455894f011a0bdc45580710d2209c43e588a70c3e))) (q (q (ReplayFast.packedGroup 6 0xf7222cc665090a365425344438f5e2992118c231054e2724372845d0ca910fe2eb88fa88770acc5e1442f8f5e0e2220ec5e1165506561c38195070902e605c8384832b06543d74415833a13641064401886610bc1f942c185822c521f4c5ad07da15ca1f0c6cb0a8e1ebc32c43c98d42317a1e0c4cb17f50ed635288e4876716dc2dd827503e90e5623a856c87030c3c320867e83fb0f840fe437388ea02fc201804f15b1031e06380f109190da6266801486bf0fb41c543538a560062194c4cb0e0101a62fa806885f30a14049830f07ba0b8a119c55b186d01a603484db118500c61b380311119040e0698adb02061a3417c89431a8507ee269879a83ab07ec0ea8232863b09d4318430b8cbe16e20d0c4cb091e1a143cc41938342064c04d42ed88ee026a15fc477003107f622081fd0c810a1e2b9857108ea137a106c0bf08ea15aa08ec1ad0f6e03c43ef811d066630945e582df0b6a0afa08ec1ad0f6e03c44c487db05721de43ef8003095e1f7410687ef14061f5c08e87e9050e1f8c02981190aea084e10982ec850f100c05f804f016f17bc05b411d8fba06b43db80f113121f6c15c820d0fde280c3eb82870ef21f7c0018a9b0a5614e410982ed023a1f8c2e685d708ea0c1e3c385728427045c61986fd04260d0c16f411d835a1edc54d85390d2203c43bc87df0006047418386fd02320b4c113430786862f045e542ed9aba014c14882990dd6046208ec1ad0f6e2a6c29c80f10ef2000c50a811d118e0d0c6ae8d8d05a70a64375420d835a1edc07889890fba1f6c3ef80030c3e253c53b820d0bba073c5aa8b5918c233ac33284b70a6e256c31b420d85721edc3eb82fb126627146a880d7019a08343f44287835a1edc07889890fba1a443ed80030a1628f4359844f0fd2148428d82eb0c2a0ae430f87ef140616240d387d7128e1f8a132c2b1100106b60d6826505030c8c3ee4265800606b417e81a304970dbc123c321048d06b6348810f0fbe000c51e899b086a06b43ee82fd0346091c19e82af1312048c29b86fa848f1f7411087da836731cc3f741ad8d221de43ef8333104226b41bb86c50c5a15d4053870c81431a644da409788ea194a011c48901e612da001c5310046000c5fe4023936225fc0788815000714c46588003051612bc686869100460d0c04b82810142092c28a850f035a12c433581b30c020f5c0fbc73b09fd06b668284b705ba12242da83d70e721cf42ad87230c0a17ec13281ad03ee073437140978a620a2c1a1834515ae0a1c2d785b5012d008e001833d063a0bb416987db00460d4c15c8a030fde091c3f480d71abe2712169c0e105da0c74001830b0d7e0b4c1538a790a26236a169c5311a0a12bc68682ed0616000c1a183070a26143c28a8d7706521f3c2f082d3114e2d643a042ed863a000c1a1853105fa0bec1a980e1065235b428982ec86a7008c3eb4329900a2b143e5431d80060ccc18dc91f0fb90c2e2988cb082c305843eb430780060d0c1a283330a6229dc2b082810abe17ec0c3846301e2358431c42d3800614c416942ed850212042508a6d05d90a06140856085ef02242d2421b8436073455886e285a707bc2eb82870516025a163c0dd10d50a2e33482d3096d025e04b82dc850f14c433281b30969025e04b8cf48367197c2d88b8480ab36b406e897c8097344c3dc400397de14c42578d351a1a23144b586c9131a03d407986610d361a6431482d9096a079413a83d10b6a0b1423285cd0abe012c280808705da1c6c379872108620fcc3d38055000607da025c53112d61a6c69a84af1a1a1b2434c88c501ea263416c82750cc212d42da84650abe079431483d1058a17340d98c470095028604f80a10ac50a06054855e84ff18a416241b38a6225ac36486610d3212d41eb873b0ece18ba011c5310ef21f7c2f083bf004625ac46286c9131a1a6c34c80f501e60b6413a87a708ca157c025c3f308621d02011c4af07c60f743bc87df077e178429883450686012c25b89930cd21984332848905ba2e140f281e70f4e18a416281b308ce092c4aa83f3044e10c401188dd0e6e2d541da41b38ef2021c3b5862f00862d643f7404b86661f741a183450ef21f7c1df85e10a6203c407982d305ae1edc1408187010e11b440b876b0e362e1413f862f0cca17ec30286b504aa012c37381c7036509fe4b58345064a2e14298860f0ef21f7c1f184af07ba043c1b7875b096a12dc07982d704fe1f5c2f08281030e11b42b183e91afe088a140c5310496116213fc62906020a9c20d82c5040221e41c1426183460e2a125c5311a55001e17a82a7000e0e12123c691063d083603a87dd06421f6c1108597062a0e1418886a7029907e608a8883022d07460ad858d156906fe07880ef08da115c39d8790837724bc20e4135858e22a409a809a8357185c59c86b30cbe16640e883ad100105fe06c87d482c70424407414180ea283209dc1dd179904260848a0c82431a5c19086b882131fcc4fd87d500ea215c17d885a820f0f4c2bd83a71ada290450885b71322056c13a899702d502f615b8203196618fa059c55b1a51023e1088a090242239c455408d8baa2fa2039c3230d6901c60cd809a80bb02bc42680710646185402e8107115602cc40f8687056e1ad434b883706be01ca038c08d017a017445180b3103e) (ReplayFast.packedGroup 6 0x18c2688464840b101c268804e83b708240c9c2ef06bd05c602181398c4a05c209bc5250db504d6292874c821b0c3c2f6410183c20db44ee40fd875a290c6c440af8d22327c19a8820814316f41d285b6811f023c28a8a54811f0c8419e82af0d2e2eac60c848c80bf0fc462683ea807307bc10885cd0bba017c01c83c5011e22f400184750142214c3c380af0a16235c5048415023902be001847509ba08342b987d114262822050c05f0bba00e404788bd04220284070811c814306bc504408f83ca17340f78093058a0f441428675087a017c04784bb097214ac33481db08b9023e2ee80390422023c504805f01e203743e8408f83ca17340f78093058a0f44142867500be2ff4295874c807307bc044805f095e17340f28039059e0a1407e80af0142023c201800306f221dc22940a1815e03f40f7808903ca1734142805f014221dc42b80c3108234bc16b8a4107a20b1412784a908fa225c0f785e103d60c941988ad7013a026c09b88608143017c24085dd0bc217340f781e703d60794001869108ea0284520899307a214ac162862909521b1419982d1118e1efc26d8192815f0dbc07e81ef011207942e6828500be02bc20184750f0e0404086805f0bba07bc0f381eb090202844c9852b0492235a050c69105ae0b54362866b014218bc37f8764820307bc2e680fd01120794142805f0432081447c87d4815f02240018a3f015e18543118bab001a210409c88d5021a25140ec81e10ec502be012895d015e0e842898a5e81fb07bc04481e50b9a0a1402f84af0bc20f74162824f0ce619b44448003095218a407e884707da1a4436287c9064a20c41c483130c8a25ec51a40fd8d220ccc362405f83de079409a82170bba17341e287d1115e08dc26a84270c820b1407e850d088212a43b4810100be31bc04d421783ca07bc2f085dd08e60dec10b827f064626b213fc1ef0bc2079404485dd08e60dec34881350b9a09fc42787cd1102037451f88a308c60f1c1fa8a8c878f136c23a83c688c7065c3f5427f83de17840f284fd04fe211a1fac61505ed09fe2f0813503de079427e87c50b9a0224213826b0bba11cc1bd8691054a315c122c4a910f20bf4110413583ca07bc2f082cf026a091413f884709fa213a13fc1ef0bc207942ee84731a6e0dea122c5e10bba11cc1bd86910b9a214c11b8cd104fd03a626680e8846f17741e283db115d04d60f285cd03de04d41e285dd115e0f6c16286290c8219f433d8675084e043c2f0847306f60b3c34887c90d8a1b0c62b83250a56124418a413583ca07bc2f085dd08e60dec10c85cd011204d413586290d22307c36241358b9a07bc2f081e5073602242ee847306f619cc33684271102219c51f887b18ae08dc662897b12ba224409c8c1b08fa0914162813507ea0aac32b42378d2218543118a8d183611d43f58463046d0e6e2e681ef0bc2079404485dd08e60dec1cd84271102228c51f81a70c2a188c5d58c1b0fd6131462b439b83de17840f280890bba11cc1bd85cd049e179c263887f1102106434882a518ae0ae41aa88330d5225744ab80170735131e044824f0c82131c45144dd88ea1dca13fc27f0d89131628f81330a5628bc65883250c52218413542f792f6034c4ae889105ed12c600b85f90737107c1cd449980ea1f42239c5e10b9a239c44288af07b6024c162437b916622f427e888884f711041cf42618f9a01d4451415386020982010c175187a1ad435d86610a2a155437c872d02a60d1c03e826d0041054e2998962829f054c0a788c4815302a413d437786460ddc1bd83310e8d064e0c9801888b30c8c3d086210c3630643a24453864630641dd87430a2a2cc2036c453040601b21f2c5df074e2e6422c84a087571a941a886d6874b160444541ab8a262b2c0ba81aa86f3204c427800310ad01de23a85a1133e0e84187807685270bf40d1838683eb24cc65741b1891e12620c2c4cb08e505f63e584cb0f9901862ed859c8097057c2ad403b8bb605f4149803b039e07b410f403b8bb613741d3806102fa0a4c2bd84b106f2060c04083ab072200ec025897f020606140f982df05b203145dd8706830b1eec17f84c482fb13741d283910af6176c01d84e30b6e16e41f283e7155205f438e85030a6a187c19189d30e86072c0fa417d8bb613742bd84e30b6e0f941d28391007613c40d8871f0e4613bc2aa853502fa061423645358a6a1592277c57b0a9d06c62ed857b007613741c883a509c616dc1f284f107ce2aa42dc83ab036219ac277855b0a9f1864303899f04a230f2278c4f10d26156a277c4ef09d2157a0d8c1b1177607d2278c4f109d6157a29bc52f17e1138e26e8391074a138a29ac4e70ac5140e0be81850a09138e30f8c8d064605d461e80b280c313741d283910af6176c01d83d3142216dc5188275165a187c3a18323133e01840e5871f076513762bd85db0c3e1662262cc8f0fe912c613b8d528933132c44a4071831e01c224ac68d0581124648784c882ab05ec1a28154891b1bec4c4428b85160b72242c47508d60d742f78a1881d3123c07444778a0605b42a9440d83c21032176c3ed0ae215ac2a382ec88d702fc248415f8c0626d20aac0ef02aa14d40af44658ffa00620d7c075035d118e29589f319a5117e295875a88bb024c36f43178126106c36d83170a4a)) (q (ReplayFast.packedGroup 6 0x94c084880f04ae22f412a88570fe606ec177882904da09dc12c80471832143c0ba89470ac2185412e88890a5a17bc459897b0bd6175c4e740478212203c12a885703760bbc414826d04b221dc3d984ff0b1a1d64023807b009a044c07880eb0a7e208c5b28c2907360872023c8770b1a1d644148109101e1ecc149808103d632ac4118d5d043a20ec0238057100203c415882dc852721dc2aa88290f662e8c294425985320a44132825884ef10a428a832b0c42205c2b286b311122eac295842b0cc217bc42084a111560ef428f82c884db186c3498a8d1125099660c825b02e9096643b87b3171a03bc5c08047042a32ac13282dc84af187c1298109101e177443b87b303562832129c7f301c2094a12ac323143d094e084880f115601d442b87f3114a20a44f4800d80ea215c0ce824110ee1ecc44480b30e6222cc291851d0bd20032120c8770f66034a10dc47107fd084e3d481a5044103b6076860a839b17645f441c78f8a01d443f408b88f2296a018c08b071e0d9c01883ce8303005c0c041bf99aa16a20c3c813103e01d43dd4181883e17e43b6417982f20374653417981c6035c020416b8932214a0afc445089212b20acc2b706ae2d3405c89768263275c04c80e715821022088c2531756090207bc32310a903ce0268b4881a707bc2eb8cab000a034c07b8223168a2f0402381bf01320b745dd80f281ef07bc65581cd038e1b8c39c80f711920b7c2dd80f107a903de0e381ef19560734371827701e60b74077845705321a0a079c2770e4e1ce403a8667055e16ec1ea8a9b0d8205741a340d383de014c11a88b510e22ac40e6809905320a44373817908d9031e029841d044a095412b86b4816f0d1416b8212816703c44638a4105620acc1eb873911f2011c37140ab8a562072052c74902ba08ca051c52b0a92110c363404b81c61da200ec01d157626c42eb81ef016e007415789d706760b3c4ea82dd0e162a9c00280a30faa32ac34b80a50166012c2ac86b30bf605ac02680ab1839012e07880570aca14d43ab87550a2a144c063804a814b07bc2eb80d28147175c0f7801d055e275c19d82cf13aa2a9c2c8800501e6028c07b82af059e27543858aa70d2e25f43e58513151a15942fd80a502d503de2eb81ef154e0abc16789d513ae0cec079801d064a0b7438580050c52089408882b50e1204c43e580f702be05aa098c0f312f9044636d852b1a55028e0c380a3014e0892079c5d703de02dc00e82af13ae0cec19282cf13aa0b743858aa7000a18a465586db0a5602cc069c18102221414112821b044502ce0f7833b055e158c40b80b30a0214140b5874b0e22104434f860508d204a40298255061902de1c983970b7502ce0268d2b183901660ba8515137d007600e89b1003a0b3c34b8b05055e275c0f782dd0e1600142eb80590faa02dc45587f30bae13640ce80f1116a1cc202cc2cf0d2e2c140f782af13ae0cec19289d50e162a9c2c8862900b232ac1908c3d0d060a640b540598f7e1b6c2a387af0f621eda01bc48f09961a1429284c2803b0b3c34b8b0503de1c2c553801d000900d63d187b6803b0c845fb8c3d16a202ca002c00500b200d4292801d09a62fd201ac01d000a016426980350d220b4201ac0f310ae0074002810f03de00dc1988034816f0c9c4b7405982b203cc02c80370ba621bc3d58853066604c202cc0f302b2001400e805909b6096202cc5d703de02dc00e8859108e030c01b8831064a0ccc44486a500b22adc06c80d30f1909660ac804f000a11d42f7837307fa0e84495805c82b3175c0f7801d000a232c4748159021e03cc4278035865e175c1918297143e00d411240f38bae007400288cb064a0a4a060c4750bde197205bc3d30b7900de2eb88ca800b175c4658005065e10fc2c0865f03de23a40ac80371ade0c8c05b4057906a158a002c43f0b02197c2eb88cb03de23a40ac80370b7a35bc1638255000a087c5a2826d04b60964294873d00ae000c29b86c307aa155456e83e70a2a10e202bc5d7119607bc002821f04da2d1416388e902b200dc19086f0800b175c0f782c704aa10fc2c188e9006e16f46b7801d021e073400283bf01e612cc37186f5188e015a002c1cd087e160c33381ef0bae23a401b8d6f003a043c00280c101b60072060c0c1058e09740e282d5003a0ce43c78421082e108c4e38bab12490ce649782fd1a310b1e16a843f0cbe007435782c706350b562e98d71003902de35a8c190d6e304421a8638803b02dc00e81ef0bae03c4474401d816e07bc2eb8cab11d235bc21f85bd1196160c2eb81ef006e007413680ef02fa0f5439c873d0dc614a40238b8e82fb175c45a401d90e200745ec40b7816e1efc0f785d7087e232c32f8331065e0c8c35b8297143e08944bf8513006902de0f785d70422174c3e8843f0cbe16f41e882d506721f2c05b87c507a61f340be81a117ea24343ea40b7817e02da19cc5d70cce275c0f783250b02160c33287750f820cf419c87c4867b128c2eb89d703de0b740ac85110a2e12941f3822504da0a6431c43398cce0b743ba87c107c60ce428885170ab61edc39c819d07aa03cc4008b4100390b5621f866512fa0b5219ac25d04b6087a16aca1d0f950b464868bf484ff0f6c213824f0bda07943148cf8849320443df421988ea0c3c3c342178a4a) (ReplayFast.packedGroup 6 0x4e00987d70fba009c3ed8aad1b2e0c9419683270fe61f6421e82b705ca1f7400387e9040e05e2013c297000e1fa415c80dd01ae0b343db80e3038a010413d8d5d036a1f8c18783810c820a1402b87d8803f34bc1928297135a0ed43f94013800e011a004c3510025001e00387dd00ea1edc004801f0fae106c3ef82ff00c61fcc21e80ff004e1f6406187db0d4a1d342f188e50bfa11ec4284063893a06bc480811e804f007c3eb80070fba01d43db82ff00121f7c3bc80ff0175001e004801f0fae106c15380070fe610f404985c10756051c32d86150fb6032434b87d3151a11ea003c009003e1f5c49c800719fa1eda003c0070fb21a4400487df0ef2009c54680630fb61c2c3e4812304ea17ec07d4063803e1f5c4b88094804f007c3eb82fb000e1f6400f87d7054e002420d80b50cb6018c23a87db004e1f8a05ac6910c5212a4362832506bd018e32d847b0f520652013c11d001201a4348801f0fae106c3ef82a5055e1f245a78579011219ac3f78483074e36246a48b12800f007c3eb82a70012106c101802705ea1f8c11780070a2627bc031401f8422002405a801f0fde022406680e50fe6024c0b880c881cb084406680090086022424e869101ca1f6403482a5023a1f6c3f5813709fa09ac3f18aab0c5209140e286c50f6e107416b89de826f0ae4021821103ca0a0c18883130a0e1a9c17586250b86179417b87e3038a10743db40e5801212741d182b704c60bbc173820901ca1f6c4e28c7303c235a2072c49d060a0c843588a3d07da0d7c28582ab0b8e08f2066c00900860c9406687f30d221b1431480e50fb20d2c40687db05562eac30a865481cb1a4419286c50c520024044849d059e01a408e826b024e1fac14489b307b62aaa066c32511ce0d441ab81e50fb6116c3ec40c991ca18f435182ea803f02d400480cd01b6007c06481770346086455f87b68193032419285dd0b2a002424e8b55039e187c3338d03104e0e343f187d905fa228401a82da819317741b7837d0ffa091c308401f8a22145c2ee8595001212743ef877901ca0a3c15187af0c222d540e78b590c3e0fb40a583210cce1994113858d1a0616840ca8827003e1c4c3f182fd0fb21c5409588a1006a0322072c00901ca1f8c10c83888213073c30f8d0281cb06541c482fd02ee103a06dc5dd01f103362ee851301f102d63ee80b501ee1fba05ac0750f6e002424e87df0ef202241918c3d1a5e09545fb805b064a05443f980930b960f4405a83e307ba0f2c09b80bb88b21f6205ac0090fe6024c5a887df0fc604343f58481096a2a84289823280d310f421380578fe604743f5400980ae112c004406383ba1fba004c05700121f7403a87b70fbe018c3f5804f01761f640d680cd016a1aec35a8b510a2e198c349855b01b601a43eb40db8eca001447989d6819b002414040bb80c6013c3f580090fba01d43db82b705e60c8c00487dd00ea1edc24e805b0fe61a1c05a84db019a173c2eb87ef01761f5a066c0090fba127402d87f300ae236435a87db028625a40f280e70616264c3148cb4816b00243ee849d00b6015c3ef87e31a0e35b452086bb0d6a2d440ad85170d2608ca031c0090fba01d43db849d016a005403187d903f60c8c02d87f280c700243ee80570fc623643ed89f90fde005403a87b709a6036c06684c11202039c35a8b5117ee30f4331868f00c502d600487dd064602d206dc52b0a4a2e2c3f940cd800a18a42eb8131064a0ccc53587f2816b00243ee805700ea1edc269849d00b61aec3f9850b0a4a0e5202bc0090fba0c8c02b8aa080c700243ee849d00b61fcc03a87df0ef211641dd82db014a0c94031872880af00243ee849d00b61fcc30a80750f6e1f7c28b85110c3e186c3f7855b0eca015c3ec83bb0c62001440187d680af036c4c781dd03b217fc3b7402f82b608ca004c7df0ef2042401781b3005e002402b8691151a068c125894e805f015c00486910f6e00bc3ec86b50fbe1de419080d30fb61f5c15c8a030fde02d44cf89f9069a0d3c0e2888d0fc500be01787db069602d600480570d222a340ca402f9756002630a80b50c3e1fbc310861b0f6e015c24e87df0ef200bc07282bd019a280c16687d7038a175c06987d90012272c3ed80f3001e0d0431c8291047618b40f6833f04f100be016802f059a19f42d440b598e6025630f87ee80af015c3db81410fe610940c8819e80af1fcc02b814102b21f6202bc10f02821fcc02b8513059e058c3eb8a1b0c2a187c3f780b503ba17c467688f1035225ec04a820e82c71f7c3bc80d280af05040b183510fa60d5c3ed81a50fb21a5c00e82af06421f5c05a80570fdd058e0ca81418fbe1de4084c2fb05de0bf43eb87d901a61eda02bc5cf0af6187c2cc866b093e1ae2023c1f50fd10036023800d0306215c084880f0fe6015c45e81bb05de20a443b87b3141622ac28980d300862a8450d87b310ee203c41480d30c2a251c4bd8889016617ac459407b86421a5c55388ac80af058c00687f30bba21dc3d9861f0356224a006c7f300ae0424407814110ae22f42ee88770f66229441480e1115600341d383e500a6145c5cc8a29094d015e506807510ae1fcc02b87f307c601ea040c56b0ae6150426f407b80ea215c24e8109114a203c0dd8829048209c202bc109101e22940068828808f)))) (q (q (ReplayFast.packedGroup 6 0x1fbc01287d70bba1a1400988e50dae15ec31488fb0b72020c3ec402f804a1f5c00387e90cea00bc049810d0fc603744ef87b6805f00943eb8009165a1fba012c025005e0214009402f80260c941a883570fb62d7c3ec40258d0a001c3f4848f01ce009401786db098613241b48092805f004c34280e7004a051415380070fd215342a882eb006a00bc049841b028d00d62fa84cd076e11bc4c5840700ce026a017c0090fde15ec2e7868501ce154400387e90fc6005448b84cf0f6e00bc314863b0b72026c04e81e500121fbc2bd80130fbe01845a687d903e607c422b402f8d0a00243f7801307562efc3ed402580260a9c34280070fd20c941a887d306ae1f6c04e87d9055e0b640f280250a9a1b4c01a8037002a245c267802f0f6d00de00982a70836051c2f382ea806b17d4417402f85b2079400487ef000e1fa43ef84cd097a1f8c45d857b00c21f1a013c2fb03e90096342848f0986132426680150d9a19d43a640218026001c3f480250fb2009c3eb8021064a0d441ac87d30fb60fb415782db01ce00bc01b8034805f135c18087f08043004c01387d7054e00943ec80070fd2054c010852b0a8614943f58035097600bc6838316805f02fc23a82e9019e0bb2010c01300121fbc00387e90b5a1b6c1f686290126283c01087eb1a0e02fc1e64027802600243f7802705561ebc59687d30a8e024c36d40278026001c3f4802f0fb6009c33b86a30d420bac238852107d20f84367815f0ad20e22017c01300121fbc1a88b2d0769009e01287d9055e00243f785dd004a1f645aa8b2d0af2007c472813514560be2012c013004a00bc01387d6805f1a1c1ab82f506be217c5db402780260f24013854305d611c4292868700121fbc0178c810cea0f8430a8aa304120be2017c013004a0d5c0c94027804a004c1ab85ad03250096009835700121fbc15387af0fae151c36d8b2d012500860d0807f002900461098194801300940048011000e1fa400987df005e28f43f280270a16139c2748a0301ba28bc02087d70f6e0c941ae819500421f8c17787db10e61f62004c0090fe6022400f80070fd2004c01d802706aa1a043f584930a7a047459a87d8804f0aec013403b80121fcc3488011000e1fa40098403140a03743f187d70f6e178406387e30026001c3f480dd0f6e28143eb867706de1f7c3bc802713be07640738b350fb202dc01a8a2f099602aa004c01f002600243ed83210022001c3f48013003e002420187db0d2e1adc023850b06520f742e540118022009619087db0043004c00387e9057203743db89710fae1f7c013858b03b224fc59a87e30fb217844ef8035116a010c1aa86a91011004600387e90042185400881a70b16009a008c0210c2a001c3f487e300221fcc51e80dd0f6e009c2c581d912f616a42e685f107421f5c02989e90aba0fca008c0110fd6011c34280070fd2123c01382bb1629008600887eb00262eac4cd87db0fe61a140044011987a30643ef84af00421f8c1ee801113361ad435d87f30cbe1454209876b0b960a6c18e808c802312bc01083dd0fc630f460c80130fbe185431084ff08261cd43b580250fb20044348853119e60bbc4f64011895e0f743f185950026001c3ef87790fe60d5c2e585d51a0e017c230846700221f5c01d86290c621b6c13a852b188900ee0508a2d0399009600987df0ef204743f985cb10da0efc3db87d70be208c2010c4af187a3064009836f000e1fa43ef803b0fb2047406e87b7006a011428a84130ed600845d582af004a0b743eb81e519d900863ef8c19187a004c1b7803b0fb2047400387e901ba1edc2578035008a1454209876b0fb60ae450187d7004a1ad40108c40804b1854012809911e60012022c6b70d76261c33086971036285416e84b70e5a057413983468077004c177892f004f001c65787e88027009c3f787dd02ca015c022803b0a16009c3f780130af6173c3ee80070fd21f7c3bc8aa30b3616641fb81cb074210c403183c10c6e14641f187eb0ea2341c046871f0dce0ecc3018489158500ee01387ef002615ec2e787dd000e1f7c01d859b0b32074c031c43107620c8c61e405789d61f740398045812a009e02287d90fba009c00387e90fbe1de406e83710f6d01163ee8027000e1fa406e81790f6e060c08d804500ae1f5c17885f103a9015e01380070fd203743db87dd02f207642c58abd127e1f8a013c7dd0646004c00387df005e28f43f2802709ce2e2c3ec402f800e1fa43f98047005e0684265801508ea085c242402f987a001c3f487df0fd60dcc3f18d070baa015c35b86bb0cc21a543108041005e12e202bcd1d0c6e10b463c4047800e1fa433a868f0d461a8435a83c305d6185420685a8804f1f7419180070fd2004c3ef8a3d0fca142c27384e9145e0cb43ed8041099627dc0134041800e1fa43f583730eb61f8a013c48f0d1a0b040bc401f8746009a009c7dd000e1fa4009804708820aec00f87d705e2106c49b87d90fe601a4199811d0d5a1fac3148d3106a9007e02380130fba010400387df0ef20c8c6978c3d003e0c943ec82f30f6e155c5c483b50fe61f94205805680831f6c5568d9700820cb446c87d90fe6187c10388e70fdd015e34880af147a0cdc3da808709ce1dac31786c2808f001c3f481790fb901061918327003e1f6a013c0690fb1) (q (ReplayFast.packedGroup 6 0x185417782fd052a054c0e4809d01221ee43fd87f50fee202c157857b09ea1f1a048c2fd05de008402e802706de1e0c5ca882d0f7a1e1406940278c2a142c53b814b02be106c0f184490276024405780d903e213ec01341f18bf212c400b841f073e0b8a048c13b0296057c20d864d03c61834048818301b20b840e6414b83c6112423a81c3061e196c0f88627015e0a5409d814b0bcd07c618781f482bf078c22481f303c607e432d854b03e20bf401084490c4e183414a815e83f307c40f1844906fa189c30682950276060a0f8c1e30c2a142c0f8865b0556065453b81c883eb11240f181f38112188c14a815a83e3193c0e641d585f607520f1c1f303e20bec17786090c5211240358ae715fe001430a850b03c507ce32281cd03e3112430486150a1601ac0658ac883c729dc049415f82fe00340af81c902520fb423d84df0031075615381cd803e0e320e4c16102be026a0e1c5f508ea24820b9c41b027600340c1854b02e61f9a0adc1af004e04ec0ad41c180d606020dec037084506ee0a2817e8303060456441b9826e04d466c41b7823e00320dac50b14ed06b6437887b1079036609d809301b2052c53a865b035e060c006815f09ee152c10581ad0a4d06be09d8675026e04d40adc4b1024d052e049813b0f5e1e940b08441030605fc0938137026a056c25883dd08de112432940d9812604ec0f285cd008606bc53a87af01b21e940a581610576060c0bf868f023a05e414782cd05fa00ec10f81cf0f5620943e8883d036732ac5828aa70d0506be28581af0d1e047409b8135176a24920d7c30f0086024c09d850b03ca0dbc0c1800d064a054c0af84f7041606b402e852701861e0c16c82af119e20e20d6c4ab035900a61fe8029080906b622081bc81db0c3c417407780ea01ca02cc8430f1217740e78b9900b22d5430f8a77165a03446818511108e156c38a80770e7203b44274097861e025a0b8c62902fd02460488171001a0b8c06183dc835700dc64241a987a20f6c616884e834f0d0c08641a38a56030c6b6884e819b067456440878336021a033c5f508ea026c42581a300ce033410241a3909617d406683668343212c0e1419f828a060a046c629012615ec0464149828a026a00dca330035001e0a48006831f063c003419b8336001a0cec523000d06660cc8006832f065c00341338266001a097c12f000d04b6096800683271af41b541918d7a1aaa006c6d50019063636c800c83071b5c006417f8db600320bcc547001905c6243800c82d70d84006416386c600320b0c35b0019057e1ac800c82bb0d94006415b8aa200320acc49b0019054e1a8800c829f0d5c006414d8da200320a2c63b0019050e31a800c8127024c00641418da6003209dc43d001904de351800c826b1a8400641298d0a003208fc68700190476352800c805b0c3c016410d95e207e2081c5e1039100c615480308203084448040ff872e1bba07ec151029d034628b80fc80db034403640fb8eee2282074c6910d8902f617880bc81cf070412640e58bae08da071c089020100ce021803281c317c409d40df8bde2db206cc229125103560db814c80b7016c02e40d182061a2c25783dc819f150c00640b985de0adc13180b905cd03362388c9c819318942f2407f88d602fc1de84750bde2b644d484b1083219ec03f402d88ea00b432b8a8f0019030e292800c816f0dbc00380b701b205aa05dc5170c421aca05bc0e1114d01c6348847b034a223c05183250ae61b14285862914ee185403840b589520a24162408b864a1ea41be808b0d8902ce0c68006815f0bbc4138451032902ae23c8cee81432a4c02e4095806a2242043c57300d71474003406588ea08641ed84d100ca10142b5806b09f22bf2015c007114a02cc0154085904a000c457870b107a109c0aa8691151a021413f82df16e61b1a042c2b90bd2001c41283250686334c66c808508823242042c4290bda190431484a9050614dc2e4861b013a18ca041c825000603a4457407f8a4226ea03dc415000d01ce009805c80e311ec155865880d315043874063954627e43ff4061907a22bc44c882480bf173c2eb880a80b315f430c859a80af1fe403a8804808f01c40034045838e211a020c261109d00fe1c98bfd10cd00f6157853b0eaa1c442ad81290c0a2e4201dc03b001a00f44058691000e038418f8804805f00bc3fc403d800e00f406f80d5007d00f607082cb18d6201201dc03b007a1fe201fc58b0ec100f600380e1100a2aec01f87f6807700bc3dc403781be001a01ac0d5000d00be03a8d76805b11d42bf402781a20032010c4d9000d007e0ce8006801b001c006817e80270384003400981b2001e01787db00121fbc00980270fae2cb400f80070fb20d2c1778b35037200b40f1400780121fbc00387e900421fcc01387d70bba187c0e785a1074203743db80f316aa199c34886b319d62cb45ac850b0fbe047411c87eb06860d1402c83c0804f004c00380270fd100963bb81b0804300243f780210126173c314857b0b7207940098b4d005e1f643ed85d306a20582010c021004a004c01787db06a21b6c23b803c804b004c01283510fb600be0048bbf0fdd009600487ef004a1f5c2ee80210026001c3f487df0ef200d433c86a5005e1f6c07380dd0f6e1fb43ec80ef039e03cc03d40358012) (ReplayFast.packedGroup 6 0x23fc30b86b3075e072c34a8800810b000c01780090f7e204c02e80ed108e187c042884f0bea11d450980fb050e063c0cd8149034103ee035819d00422b2407bc1430ca5021606184d101ee02145d5882a81ef066c15f40ed8c3e23da042c0c30252047400680850319023625780030f12211c1ee85db020e023410188ba81cb07fc0f840d7861e09aa047c145011d00be00480d7005e1ee206bc0d701ee000a06bc0030026187c2ee81cf00ba2a8c09d80930212211c23a830f0cb60a3c2c740b7806e1db2047c15d02fd021614681630135020e08e816b033d018618780ed00bf051c081404d82f215ca01cc475061e025c01087968057054c0c1402585fa065c1c3838d02c21eba001cd81016e214c01282ef104a00ac00180d7016e214c01282ef104a0bec405804d0006017c09d815f078a1734085814b037220f42378d831755000e05b8853004a0bbc412802b05f6013402f880b00720f142e6810f000603940428082805702dc429802505f6013402f82ef104a202c01c85e1078a21bc3d5847501f6086445780f10056229c16f80bf06a60a2a026c0b710a60094177882502261a4402683250d8e14ac0748629011e0dfc1be811701fe11d423d87a9107a06c40304117816e214c01282ef02261a4402683250d8e14ac0748629011e0dfc1be810f022e018414387a900420b0a08bc8a7022602dc429802505de2094026808f00e21ea40d64113811e009405b8853009a0dfc1be832505f6202c177882502a6072441e82af142a22bc061815f08f603fe2b980210cb1023e02680b710a60094177882501ae02dc429802505de2094348804d064a1b1c29580e90c52000c457837d05f6202c00988a70a262a3430a85fb0cb21954230808f07f604c4187408f901621bc44283df00a610040f140838106229a026c08f0c36188405b8853004a0bbc41282fb1016013441e811301fe06ca047c0b710a60094177882505f6202c026883d02260c844cd815f003e05fc047838881ff009405b885305de209417d880b06421a5c43787ab03d603fc14c811683670abc3858a9702be22bc092c0c302fd045e5538b4f0a520abc0f381ef042a161408b866b05ae13cc18440ff816e214c01282ef104a2d3c17d880b06420abc34b886f0f5610dc5b181b303de049437480ff01e619ac27484f312261ae2092c0b710a600941778825055e04942458acc83d72a9c5a782af0c7213fc079829916ca03ac619411386421a5c43787ab0d6e30645d585150c362d3c056c4ff015a0a440f58cab16c902b6056843716c618e440080eb022502b614c82650c71013602680b710a602b4151810d803e0e22056c04d004a02dc42982ef104a0bec405814b0d2202dc429888f057204340eb806b033a07d2026c025016e214c177882505f6202c0a581f70c36188443787ab03e618541c48177033202cc04d8269009a118432c8629000a12a2026c56315aa03cc14c804d04be02b20f9c28f16c607ca0a5c0b710a60ae408e831502be05fc08a8179029610ba0afc629000a024a0a5c0b710a60ae408e831310de1eac1f6815f028a090c0c1817f0ce204ec2b480d3029507e6096801f085d07de05b8853004a0bbc412869114ee142c0fc810d816e214c00f82b903ee14ac051860f115e03c408641f98d222a3465041f7803e223c1c48573054611c40eb86a903eb1a9c66c4115823a05fc0c1812908ed04360868b0b022907ce00988a7001f144c223800f1596286c550843304b6186c21b880083af22a4096809a8377024c32d814708f6040a0b8c32509762fcc29581708297075c453408f816e06ec4294025816e214c0a58025107a1ea40cc8220804b07cc012886f011e052c05b8853104a20340cc889a829702dc0a5885283e7009405b88530172209406b814b870a0e1c05987ae81af02dc429886f064a054c41e83210d2e0abc5d58c1905b6188437d404b8332026a012c0b710a6065405b8853029607cc412804b10160c9405b8853002220f40d682af1a7a229c50a8025115d012e05b885303ea07243d481ad114e035c499804a83eb06945f241f3816e02bc42941f182ba0b920f1c5d10abe0f6429781f6820704ec04981c9035e042a077c05301d603bc07882230206342c374417381860632093c127001a0f72085c093030502e608f814f0171008614a802081972044013c07500b900860f184490042003433b8137026a042a010c6150a16008401380cb109d009e0b7802702e6070e0bf81bb82f21eba010c50b0042235c02e417382de009c0af838882df11240b9862303c601ac4ab8017083e0e7c1ce810b183606ec0e1410b883e12c40618129097e1324269817f02de06040a7810a837705cc311844900d62a640f881e3090224543ad8323064214ac56481bb120d07c622481730c4601ac01088448387010c0ad417383c611240b981b90042229c285800d11ae22ba0b9c4490386173414e85db078a024c0d781730ffd070e01081c3089207c40f1800d1102113c43f41f1826e04d454c41c38042070c1d3805c838718542858b3300b900360618129001906ee0a9817e830b030c094818482bf159c0dd83ec812305e4217402788ea078c01385ef0cb60aac14a81c8804f078c0e1802700be142c30a809114ee052e0b081c90f5e2382048c021064a01740f181c3004e))) (q (q (ReplayFast.packedGroup 6 0x40400141118272000a019c03300050386070800280df01bc00140898112000a085c5eb0005042627e80028087010c00140ff8d12000a07ec5e5000503ee4ab800281cf039c00140f9827a000a079c719000503be5e6800281db2aac00140eb986a000a06ec97b0005036e497800281af077c00140d1947e000a05fca03000502f63118002816f169c00140b583c2000a059c1d9000502962f78002811b1894001407b8b46000a031c5a5000501662c5800280ab17c4001403f83ba000a01ec3b9000500e62f98002805b0e8c0598199101a227c04d40298746082425480d6803722645a7898902461f24075803c803330941e886f6800701cc01c8029003203ec00d81d50006187c53b836f015e1e0c5df869100c6144428b802d039e17740848b391732167c5ac80a50f2a33cc3f0815701e500b607687fe8053006407d847500360dbc01c86910006187c057801f03aa01ec3c1805d14ee034428585110ad615cc268852b007e2a6c5178807068a17745518b591625006e039801b0072000c03a80ed108d006e03980550072127400c800301f601d402c80570bea00a401682b705e20e8c34e8203017a32cc00d83f9016900b601c807501f600a4268884f0032000c24e805900ae01542fa810f030e00b407885390352069c37b40298032000c30f81b5011a03ec001861f00321a4401c849d00ea016402b8055005217d402382a104022b94117408d81f6000c30f80190d2200e424e807500b2015c02a802908ea15bc295802d056e27cc34e402d80ea12740878187153602da014c5f500ea006424e8475021e0bc453b81870a1606a401483fd080a11141158657005a12a429580470add015601c8019000601d43c488430d22187c2bd894f133e29dc12881cb03a6144428b80dd100210ec07c88128073000c30f80fd00121ee40e785dd00721f146738054807303fc00480fb01de086406d805d017e083401c808d0a3611f466d40db81f603bc07f830f08ea000c07e80090f7217743e080190d22036c28585110a2e0c1c2958b5919e503fe00180fd00122cb43dc40fd81f6075407740b5816a064a07dc07300321a4418f800281f30714672859281e71634400871302561f82077c0190012092206ec62b0c0d02b61c48315015704b43d7403b85f600ea052cc610b36275438a404f864a08fc0e4402f8a2a02b200cc019000603f407d813b005e024c01580ab01de013c30f85dd039e03e46bc8b59175605d428a87bd0f0a20c407980ad02f60292055c13b012600ac30f830f00c202ac3d782ab05460584081810b02fe112434787ad01ba004c11e40dd81ba2a3402e40ab81260c3c055865308de040a07ec019000603fc30f80fc820f04ec049802b17561fda07fc0f5005d00ae08e802a80bf024c05981990f5e017a07dc003165a006400180fb005d03f62258d7681f7173c07a87fb0efa35dc289810681eb0bec153875f070a06640e44083806a06f2025c153023a012c1c4867310c20664189811503ae090c51a404b823a054c0418389031a059c02540ef804a00ba05bc84f03fa06aa04fc035016d01de0298af5083900be04f8077005d02962ee805301de046204fc09f12fa037404fc02f0006017400c851302c900be18d8018804704a40b940198032008c0ca802e803300bc17d8018804700640178161053e0bec0e64019804600bc04f801901721fd200cc0030c3e00bc052801902fe05141f683890c9615cc285803102421fda00cc02f02c21ebc00c40a58a56030c052880681cb030c403832502a6369c3fb40a5953635da04fc003004600bc05280e5013e05fc30f811f039e1774551815907da0bbc13189f50715039601180a5023e000c017809f0c3e05e406187af154606ec049810b061e19d41ee81db05c50296001802f013e187c052817f1546024a052c003005e027c0e7861f02f2030c3d780a5154604ec049806103060f7440c867505c6079420e40a5813e073c2ee861f02be2a8c630813b00c2060c1ee867505c6079420e8a971101027e30f81610392069404f8aa308f6024c3d780fe813f05843d7814f018605040a68325039e177430f8aa316aa15e403083dd05c6079420e88c910310066017832502a6053c0e487f70fea069423d82af0ae6006407f8021012619741ef8a1509a2201a011c023005e002405c87ba8047259c0178023003e0e240af81c2804700bc00f8003039e177430f832502a605840e4809d00121f043ba87bd055e0c8434b815f08f61ebc07f852b01861f344ed8aa705b60c240118ceb01ea13b40b4408d8a421152042c0c30f99019e08e8d56809f02e43bf4031823a054c15c81f9062900be009806700ba000c004808d038e00bc06184d10646187c23a89090ad900be033800900060174017808d038e187c130809f056e0bc40428475014a013c50d80310a16044c04d40a5823e080c0498cb30341027e03a808d0646187c3ba87c10f7603441dd884918c62d441bb84130e76029407e872517fa1d1c30e83d7013e138413381cb022102362ed83a71345019e0098066810b047c0724067805e000c03380c3010a211c2fa847509a203ec2b6408581da0172033c05d010a0024017884f011a17d423a80fb0226212c0d0822d0286051404980670c4d044e0c78179050d02160098084820f034430f8acb1666) (ReplayFast.packedGroup 6 0x1c348805d049202ec0078181011a004606e805a801f000403584e5007e210c6728813003620ac15c86a902660c6418a80e7064a02dc5438910800f000400980a08003001c0578000800f000405c80090d22000417780070026006401a8b3501b602d464c879d0eba252c4a38a8c800300243bf800b005a001c000800503de18a4008800f003a010c00f82af13ae0b74192817f02fa021200fc00b005a00143148023001607bc0038015046a21c400f878510720614069805c803f0a3c0a98a6117d900760058007000a18a40f787c5006220c415789d7152e0c940928880801f002c00380010022001431481ef005a00740078043003e008e3de87cd025200aa00fc00b03de175c002887104de031c33186ec801f001c41882b902a6047408a83148003002c0168007002a003c02880f50ff61ee40178697169e00cc4038185018604a402e801f01d60c8424b8001099204143d7401f8016001c00a818500ba2d3c34b832100021ebc0b080c3004605fc33a86490c8a018a000c00b055e0dbc00f8389064a07240278309013a000402483a909da009408d4033801617541e98da701e205c2017c0310fed003e016803b005e036c00787f70d2e00da017c0f5005b0024025802f06de1e0c009800b000a18ac0f780070022175c348803300ba144405d855b00a6031c3ba802d013231444d381d080a7002c3ca80d30f89012e004800b00a200bc00f877f0d22001c0ea87fb0f72004c4028c2110f6201c3fb80a300e20ae43d4810d03f202b418886750d521a9c06a80ed15fe19440254051800e01443ff402f8012002c029836f0f0607bc01785d90d2200cc28980c712fd014e348805305fa00da029c691007600de01a80db01d60b3400980370cfa32641cc8116805f001c40c8007120a002c00380510ffe07bc3ca88590b0e001431581550066143c0174051800e0bec49989f0809706742b94043801617541e985bf08120b6414d83250cca117c0bf402d801607bc370829900a20892008c0df0f81003e15c811d02a60c4c18a8a350229001e004800f015e0044005801f06de11d40528783000a18a407c86530cb600843d782ab0ae605b42a2800701f601e2008c0110033006459a40118efe007c03f81d508ea029440287b90ff600443fb887b005a15cc0ce802100d603dc57f402d81ca0242008c0a503aa007c15c801100621a4404580ad0d521a9c0168afe807b00f4226400f8012003a019c00b0bae28f419a8a76801f01cc005851300660bbc59a803501b6071405a8d5901d61e7439785d71296286c12d8d33001d00ce0058abb0086014c3dd87b90f7a07bc00585d70a26029401981c5043e0a3c0258ba904b629da029c51316ee0dbc0528783006600d400580b5016603ac39780d2806700cc07f4043807200fc05f867d01fd00ce01a8059006e0e7a016c67501a100a614882d2804b1c0c0c5400b804a00cc00580250172004c02e80890636144c19187a10c2a29141d0805e804b00240058013019600b4124878900ce01b40328029008a178434882b70746022402180c703ca093c13583d10c52014c07483a1064a09cc05b81c5004900a6071830f005a0adc1d1808908ea00a4068804700de142403080b3040e03745e380170042026c13e808680df038c187899b0c2a0374030406d856e0e8c101806d05e2042457640678026002c050802d856e0e8c177802d01b600d401b8083084220fc0c8834b19860e0c5ea80ab0621015e02b87b8804b357403b80a716161baa005c025001600ca02dc09f0355002e009800b0efe016c40940618026321402dc32300b5002e01280610016004c00480cb0606036c0d540658ff2015c4088d2500b5002e021800a803300d4075400b80e60064004800b003e004c0448065047a3644035819d004221ec079892508fa025a032c2cb0021002e004801f00e6004c044806300ca008411e8089016e0e8400989c701da002c49587cc80cb022403180210192007c3488013021e08f400880ed01c6022c0fc888f00f2001a00cc0730ff6006443d87f680330044165807300260224076800b06de002440380190f71018601f8089083602dc012801301ae018440981870202016a030c03f0836004c04480ed0026017403786150836266c1918cff049206ac00c81fd109d00ce04480930086018423a80f90066056a005c30f0216002c032406180c202240498111035d018609d80890126049a00cc0f11536006429c81a6804b01ec009802500ba025418d80750fea0c8c14b8375064a0364141806700c101d6012831b0026002403a40d982760224049804304d501d602e80750f821dd422c407b883600fc009805d011203fa030cbdf0d5d017e021807a804b03f404a80610276004c04480930086009402f826b0056044406c80f3047a185408340ff816e018c1d086150a26290c54640d785f602fc06d82bd01ae0e62030c30f0126018407c82ab020503f620d82fb017e288c01f82bd01ae0e6407f409b80f2026c09780068143032c18d4095812a185400980a080df00fc03740958112010c07e80dd012a01ea06fc39107262164029c5e100a60fba036c3a305e201b2001c0df000501fe03f800282331254001406580ca000a064c0c90005045e0df80028227086c00140c18182000a036c06d0005038e07180028203)) (q (ReplayFast.packedGroup 4 0x401380030f7209540bb800f1a5e054402e832317ee1f045a88c3d08261dac39585c50e2e0034003818911e601f40028348801f00041918305027d000e01f800d0002004c02a800301da016404f4003807200fc0708002801b0004009832312960172000c00b0002001c00b801300ba1efc3c48843001a1fe40698813023e003c02280150346023c0238011003215cc143847b08e2362c47681808033000403580cc8023050c09a81b6801f00040038475001e008404680bd030204dc06781b70ae60514023400f800211d405280c10ca6050c0a282ad0162003c564819d0079003e0678086801b00040058007002e004c02e87bf00aa038401f8003008a068c007808d030204dc00881b7001a204c61080408023001c0b781450c86011c040400f80020042001c001001e000c0e0400f8002001c23a800f0cba044c32d80bd030205140678069008e0a1a00bc0010635003e150884b008e0132003c0010016004c065884300ba003c02b87890492001c06985d70d22005c02280c703da07a44f48bb913be00a4375843701522c3c1e985b30cd603143c540178016000400980cb1086017400780570f1209240698187014a016c02c80b301ba02dc06880ef0c2a0e8400b899b094a24ac284847f00821aa408c400f8002015407080130196) (ReplayFast.packedGroup 0 0x4800b0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h22 h28 h44 h56 h58 h59 h60 h62 h64 h74 h90 h94 h120 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3988,(R u1 Z5 1),(R u1 Z5 1)⟩,Z950,Z1867,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z314 7),Z4106,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1165 71),(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122)⟩,⟨Z526,Z1437,(R u101 Z2316 101),Z3386⟩,⟨Z776,Z1649,(R u57 Z2499 57),Z3905⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4042,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z993 u148 148),(R u101 Z1898 101),(R u62 (R u22 Z2773 22) 62)⟩,⟨⟨(R u7 Z338 7),Z4131,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u120 Z1215 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3142 121)⟩,⟨Z597,(R u62 (R u22 Z1509 22) 62),Z2366,Z3505⟩,⟨Z802,Z1712,(R (R Z2567 u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4064,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1049 u5 5),(R u101 Z1935 101),Z2858⟩,⟨Z387,(R u121 Z1276 121),Z2218,Z3231⟩,⟨Z680,Z1569,Z2409,Z3663⟩,⟨(R u65 Z856 65),Z1754,Z2641,Z3946⟩⟩,⟨⟨⟨Z183,Z4084,Z183,Z183⟩,(R (R u22 Z1097 22) u150 150),Z2011,(R u57 Z2924 57)⟩,⟨(R u90 (R u74 Z485 74) 90),Z1372,(R Z2274 u124 124),Z3318⟩,⟨(R u71 Z733 71),Z1594,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3767⟩,⟨(R u90 Z910 90),Z1817,(R u60 Z2667 60),(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,Z961,(R u37 Z1873 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z319 71),Z4113,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨Z538,(R Z1470 u157 157),Z2325,Z3425⟩,⟨(R Z780 u14 14),(R (R Z1656 u94 94) u128 128),(R u121 Z2519 121),Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4049,(R u65 Z65 65),(R u65 Z65 65)⟩,Z997,Z1905,Z2806⟩,⟨⟨(R u7 Z343 7),Z4135,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u120 Z1227 120),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R (R Z621 u5 5) u14 14),Z1555,(R Z2380 u126 126),Z3610⟩,⟨Z806,Z1727,(R Z2592 u122 122),Z3926⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,(R (R Z1072 u69 69) u86 86),(R u101 Z1939 101),(R u120 Z2892 120)⟩,⟨(R (R Z410 u10 10) u137 137),(R u90 (R u74 Z1317 74) 90),Z2222,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z702 u94 94),Z1579,Z2415,Z3670⟩,⟨Z868,Z1760,Z2645,Z3950⟩⟩,⟨⟨⟨Z187,Z4088,Z187,Z187⟩,Z1129,(R Z2034 u56 56),(R u57 Z2928 57)⟩,⟨Z494,Z1391,(R u37 Z2281 37),Z3322⟩,⟨(R u71 Z742 71),Z1600,Z2465,Z3823⟩,⟨Z921,Z1825,(R u120 Z2679 120),(R Z3971 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u37 Z1885 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z327 71),Z4117,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u22 Z1183 22),(R u121 Z2096 121),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z551,(R Z1494 u94 94),(R u62 Z2335 62),Z3443⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121),Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4053,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1019,(R u37 Z1910 37),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z363 71),Z4142,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1250 57),Z2185,(R u62 Z3178 62)⟩,⟨Z631,Z1559,Z2388,Z3632⟩,⟨(R u1 Z825 1),Z1734,Z2606,Z3930⟩⟩,⟨⟨⟨Z160,Z4072,Z160,Z160⟩,(R u22 Z1081 22),(R u37 (R u7 Z1962 7) 37),(R u120 Z2904 120)⟩,⟨(R u65 Z424 65),Z1352,Z2254,Z3256⟩,⟨(R u7 Z713 7),Z1583,Z2427,Z3745⟩,⟨Z880,Z1765,Z2650,Z3954⟩⟩,⟨⟨⟨Z247,Z4092,Z247,Z247⟩,(R u7 Z1143 7),(R u120 Z2051 120),(R u121 Z2937 121)⟩,⟨Z503,(R u90 Z1422 90),(R u37 Z2290 37),Z3328⟩,⟨(R u71 Z749 71),Z1608,(R Z2484 u128 128),Z3866⟩,⟨Z932,(R (R Z1843 u44 44) u164 164),(R u120 Z2686 120),(R Z3975 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4038,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R u101 Z1891 101),(R u22 Z2760 22)⟩,⟨⟨(R u71 Z332 71),Z4121,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u22 Z1194 22),(R u121 Z2109 121),(R u57 Z3116 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1498 u94 94),(R Z2351 u14 14),Z3470⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u58 58) u178 178),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4057,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1023,(R Z1931 u166 166),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z368 71),Z4152,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u90 Z1268 90) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z644,Z1564,Z2401,Z3644⟩,⟨(R u65 Z845 65),Z1750,(R (R Z2616 u59 59) u179 179),Z3940⟩⟩,⟨⟨⟨Z164,Z4079,Z164,Z164⟩,(R u22 Z1090 22),(R u101 (R u71 Z1988 71) 101),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u90 (R u74 Z478 74) 90),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2262,(R Z3260 u128 128)⟩,⟨(R u7 Z722 7),Z1588,Z2437,Z3754⟩,⟨(R u90 Z899 90),Z1791,Z2657,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z4102,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R Z1151 u151 151),(R u120 Z2056 120),(R u121 Z2941 121)⟩,⟨Z519,Z1428,(R u101 Z2307 101),Z3380⟩,⟨Z764,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488,(R Z3897 u14 14)⟩,⟨Z944,Z1853,Z2700,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3989,(R u1 Z6 1),(R u1 Z6 1)⟩,Z952,Z1868,(R u37 Z2714 37)⟩,⟨⟨(R u7 Z315 7),Z4107,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R u121 Z3036 121)⟩,⟨Z529,(R Z1445 u124 124),(R u101 Z2317 101),Z3388⟩,⟨Z777,(R Z1653 u94 94),(R u57 Z2503 57),Z3906⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1899 101),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z339 7),Z4132,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u120 Z1217 120),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨Z599,(R u62 (R u22 Z1515 22) 62),Z2368,Z3506⟩,⟨Z803,Z1723,(R Z2588 u122 122),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4065,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1060,(R u101 Z1936 101),(R u120 Z2888 120)⟩,⟨(R u1 Z398 1),(R u121 Z1277 121),Z2219,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z685 74),Z1571,Z2411,Z3665⟩,⟨Z859,Z1755,Z2642,Z3947⟩⟩,⟨⟨⟨Z184,Z4085,Z184,Z184⟩,(R (R u22 Z1098 22) u150 150),Z2022,(R u57 Z2925 57)⟩,⟨(R u90 (R u74 Z486 74) 90),Z1388,(R Z2275 u124 124),Z3319⟩,⟨(R u71 Z736 71),Z1595,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3774⟩,⟨(R Z913 u86 86),Z1818,(R u120 Z2674 120),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3993,(R u65 Z22 65),(R u65 Z22 65)⟩,Z964,(R u37 Z1875 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z320 71),Z4114,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),(R u57 Z2083 57),(R u121 Z3040 121)⟩,⟨Z540,(R Z1471 u157 157),Z2329,Z3427⟩,⟨(R Z782 u14 14),(R Z1657 u128 128),(R u121 Z2523 121),Z3910⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4050,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1013,(R u37 Z1906 37),Z2817⟩,⟨⟨(R u7 Z344 7),Z4139,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u120 Z1228 120),(R u74 Z2150 74),(R Z3155 u126 126)⟩,⟨(R (R Z623 u5 5) u14 14),Z1556,Z2382,Z3611⟩,⟨Z811,Z1728,(R Z2593 u122 122),Z3927⟩⟩,⟨⟨⟨Z157,Z4069,Z157,Z157⟩,(R (R Z1073 u69 69) u86 86),(R u101 Z1941 101),(R u120 Z2895 120)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u90 (R u74 Z1328 74) 90),Z2250,Z3251⟩,⟨Z705,Z1580,Z2418,Z3689⟩,⟨(R u22 Z871 22),Z1761,Z2646,Z3951⟩⟩,⟨⟨⟨Z188,Z4089,Z188,Z188⟩,(R u7 Z1135 7),(R Z2035 u56 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z496,Z1392,(R u37 Z2284 37),Z3323⟩,⟨(R u71 Z745 71),Z1603,Z2468,Z3824⟩,⟨Z922,(R (R Z1839 u44 44) u164 164),(R u120 Z2680 120),(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,Z973,(R u37 (R Z1888 u5 5) 37),Z2748⟩,⟨⟨(R u71 Z328 71),Z4118,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u22 Z1184 22),(R u121 Z2100 121),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R Z1495 u94 94),(R u62 Z2341 62),Z3446⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),Z2537,Z3914⟩⟩,⟨⟨⟨Z88,Z4054,Z88,Z88⟩,Z1020,(R u37 Z1911 37),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z365 71),Z4146,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1251 57),Z2188,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z635,Z1560,Z2389,Z3633⟩,⟨(R Z833 u145 145),Z1735,Z2610,Z3937⟩⟩,⟨⟨⟨Z161,Z4073,Z161,Z161⟩,(R u22 Z1083 22),(R u37 (R u7 Z1971 7) 37),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u90 (R u74 Z469 74) 90),Z1353,Z2256,Z3257⟩,⟨(R u7 Z714 7),Z1584,Z2430,Z3746⟩,⟨(R u22 Z883 22),Z1773,Z2651,Z3955⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4093,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u7 Z1146 7),(R u120 Z2053 120),(R u121 Z2938 121)⟩,⟨Z509,(R u90 Z1423 90),(R u37 Z2294 37),Z3351⟩,⟨(R u71 Z751 71),Z1614,(R Z2485 u128 128),Z3868⟩,⟨Z935,(R (R Z1844 u44 44) u164 164),Z2689,(R Z3979 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,Z982,(R u101 Z1892 101),(R u62 (R u22 Z2762 22) 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4122,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u22 Z1196 22),Z2112,(R u57 Z3117 57)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1499,Z2356,Z3475⟩,⟨Z799,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u58 58) u178 178),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4058,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u22 Z1025 22),(R u101 Z1932 101),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z369 71),Z4153,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 (R u90 Z1270 90) 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z647 u69 69),Z1565,Z2404,Z3645⟩,⟨(R u65 Z849 65),Z1751,(R (R Z2618 u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨Z179,Z4080,Z179,Z179⟩,(R u22 Z1091 22),(R u101 (R u71 Z1997 71) 101),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u90 (R u74 Z480 74) 90),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2267,(R Z3261 u128 128)⟩,⟨(R u7 Z723 7),Z1589,Z2439,Z3755⟩,⟨(R u90 Z904 90),Z1799,(R u60 Z2661 60),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4103,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1158 71),(R u120 Z2057 120),(R u121 Z2942 121)⟩,⟨Z522,(R u90 Z1431 90),(R u101 Z2310 101),Z3382⟩,⟨Z765,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2490 57),(R Z3898 u14 14)⟩,⟨Z945,Z1861,(R u37 Z2703 37),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,Z1869,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z316 7),Z4108,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1169 71),(R u57 Z2074 57),(R u121 Z3037 121)⟩,⟨Z532,Z1447,(R u101 Z2320 101),Z3390⟩,⟨Z778,(R (R Z1654 u94 94) u128 128),Z2511,Z3907⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4044,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1901 101),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z341 7),Z4133,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1225,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z618,Z1553,Z2370,Z3524⟩,⟨Z804,Z1724,(R Z2589 u122 122),Z3924⟩⟩,⟨⟨⟨Z141,Z4066,Z141,Z141⟩,Z1064,(R u101 Z1937 101),(R u120 Z2889 120)⟩,⟨(R u1 Z401 1),(R u121 Z1279 121),Z2220,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z691 74),Z1572,Z2412,Z3666⟩,⟨Z864,Z1758,Z2643,Z3948⟩⟩,⟨⟨⟨Z185,Z4086,Z185,Z185⟩,(R (R u22 Z1099 22) u150 150),Z2026,(R u57 Z2926 57)⟩,⟨(R u74 Z488 74),Z1389,Z2276,Z3320⟩,⟨(R u71 Z739 71),Z1597,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨Z917,Z1819,Z2676,(R Z3969 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R u65 Z23 65),(R u65 Z23 65)⟩,Z966,(R u37 Z1879 37),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z321 71),Z4115,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),Z2086,(R u121 Z3041 121)⟩,⟨Z541,(R Z1472 u157 157),Z2330,Z3430⟩,⟨Z787,(R (R Z1658 u94 94) u128 128),(R u121 Z2525 121),Z3911⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4051,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1017,(R u37 Z1907 37),Z2824⟩,⟨⟨(R Z360 u136 136),Z4140,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1229 u86 86),(R Z2164 u122 122),(R u62 Z3166 62)⟩,⟨Z628,Z1557,Z2383,Z3612⟩,⟨(R u1 Z814 1),Z1729,Z2594,Z3928⟩⟩,⟨⟨⟨Z158,Z4070,Z158,Z158⟩,(R (R Z1074 u69 69) u86 86),Z1957,(R u120 Z2898 120)⟩,⟨(R u74 (R u65 Z418 65) 74),(R (R (R u90 Z1336 90) u94 94) u122 122),Z2251,Z3252⟩,⟨(R u7 Z707 7),Z1581,Z2420,Z3701⟩,⟨(R u22 Z876 22),Z1762,Z2647,Z3952⟩⟩,⟨⟨⟨Z189,Z4090,Z189,Z189⟩,(R u7 Z1137 7),Z2048,(R u121 Z2935 121)⟩,⟨Z497,Z1393,(R u37 Z2285 37),Z3324⟩,⟨(R u71 Z746 71),Z1605,(R Z2482 u128 128),Z3825⟩,⟨Z924,(R (R Z1840 u44 44) u164 164),Z2683,(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,Z976,(R u101 Z1889 101),Z2753⟩,⟨⟨(R u71 Z330 71),Z4119,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1187,(R u121 Z2102 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R Z1496 u94 94),(R u62 Z2343 62),Z3449⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),Z2541,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1021,(R u37 Z1913 37),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z366 71),Z4147,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z637,Z1562,Z2392,Z3635⟩,⟨(R u65 Z840 65),Z1737,Z2613,Z3938⟩⟩,⟨⟨⟨Z162,Z4074,Z162,Z162⟩,(R u22 Z1087 22),(R u37 (R u7 Z1973 7) 37),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u90 (R u74 Z472 74) 90),Z1355,Z2258,(R Z3258 u128 128)⟩,⟨(R u7 Z716 7),Z1585,Z2432,Z3752⟩,⟨(R u90 Z892 90),Z1787,(R u60 Z2655 60),Z3959⟩⟩,⟨⟨⟨Z286,Z4094,Z286,Z286⟩,(R u7 Z1148 7),(R u120 Z2054 120),(R u121 Z2939 121)⟩,⟨Z512,Z1425,(R Z2299 u173 173),Z3352⟩,⟨Z754,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2486 u128 128),Z3895⟩,⟨Z938,Z1845,(R u120 Z2692 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1895 101),(R u62 Z2770 62)⟩,⟨⟨Z334,Z4123,Z334,Z334⟩,Z1199,Z2117,(R u57 Z3118 57)⟩,⟨(R u74 Z573 74),(R u22 Z1502 22),Z2359,Z3500⟩,⟨Z800,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u58 58) u178 178),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4059,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u22 Z1028 22),(R u101 Z1933 101),Z2843⟩,⟨⟨(R u71 Z370 71),Z4157,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2201,Z3211⟩,⟨(R Z651 u69 69),Z1566,Z2406,Z3651⟩,⟨(R u65 Z851 65),Z1752,(R (R Z2619 u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨Z181,Z4082,Z181,Z181⟩,(R u22 Z1094 22),(R u101 (R u71 Z1999 71) 101),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u90 (R u74 Z482 74) 90),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2272 u124 124),(R Z3262 u128 128)⟩,⟨(R u7 Z725 7),Z1590,Z2450,Z3756⟩,⟨(R u90 Z905 90),Z1813,(R u60 Z2662 60),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4104,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1161 71),Z2059,(R u121 Z2943 121)⟩,⟨Z523,(R u90 Z1432 90),(R u101 Z2311 101),Z3384⟩,⟨Z768,Z1637,(R u57 Z2493 57),Z3899⟩,⟨Z947,Z1865,(R u37 Z2706 37),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,Z958,Z1870,(R Z2722 u181 181)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4109,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),(R u57 Z2076 57),(R u121 Z3038 121)⟩,⟨Z535,(R Z1469 u157 157),(R u101 Z2322 101),Z3424⟩,⟨(R Z779 u14 14),(R (R Z1655 u94 94) u128 128),(R u121 Z2516 121),Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R (R Z2804 u86 86) u126 126)⟩,⟨⟨(R u7 Z342 7),Z4134,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u120 Z1226 120),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z3149 121)⟩,⟨(R (R Z620 u5 5) u14 14),Z1554,(R Z2376 u126 126),Z3608⟩,⟨Z805,Z1726,(R Z2591 u122 122),Z3925⟩⟩,⟨⟨⟨Z155,Z4067,Z155,Z155⟩,Z1067,(R u101 Z1938 101),(R u120 Z2891 120)⟩,⟨(R u1 Z402 1),(R u121 Z1280 121),Z2221,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z696 74),Z1577,Z2414,Z3668⟩,⟨(R u22 Z865 22),Z1759,Z2644,Z3949⟩⟩,⟨⟨⟨Z186,Z4087,Z186,Z186⟩,(R (R u22 Z1100 22) u150 150),Z2029,(R u57 Z2927 57)⟩,⟨Z493,Z1390,(R u37 Z2278 37),Z3321⟩,⟨(R u71 Z740 71),Z1598,Z2463,Z3821⟩,⟨Z919,Z1822,Z2677,(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u37 Z1880 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z322 71),Z4116,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1182,(R u121 Z2093 121),Z3105⟩,⟨Z546,(R Z1473 u157 157),(R u62 Z2332 62),Z3441⟩,⟨Z788,Z1659,(R u121 Z2529 121),Z3912⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4052,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1018,(R u37 Z1908 37),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z362 71),Z4141,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1248 57),Z2170,(R u62 Z3168 62)⟩,⟨Z629,Z1558,Z2385,Z3613⟩,⟨(R u1 Z823 1),Z1732,Z2600,Z3929⟩⟩,⟨⟨⟨Z159,Z4071,Z159,Z159⟩,(R u22 Z1080 22),Z1958,(R u120 Z2901 120)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1341,Z2253,Z3253⟩,⟨(R u7 Z710 7),Z1582,Z2424,Z3743⟩,⟨(R u22 Z877 22),Z1763,(R u60 Z2649 60),Z3953⟩⟩,⟨⟨⟨Z191,Z4091,Z191,Z191⟩,(R u7 Z1139 7),(R u120 Z2049 120),(R u121 Z2936 121)⟩,⟨Z499,(R u90 Z1421 90),(R u37 Z2287 37),Z3327⟩,⟨(R u71 Z748 71),Z1606,Z2483,Z3854⟩,⟨Z926,(R (R Z1842 u44 44) u164 164),(R u120 Z2685 120),(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4037,(R u65 Z33 65),(R u65 Z33 65)⟩,Z977,(R u101 Z1890 101),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z331 71),Z4120,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u22 Z1193 22),(R u121 Z2106 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R Z1497 u94 94),(R u62 Z2346 62),Z3469⟩,⟨Z796,(R u37 (R u1 Z1678 1) 37),Z2553,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1022,(R u37 Z1915 37),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z367 71),Z4148,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 (R u90 Z1265 90) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z641,Z1563,Z2394,Z3641⟩,⟨(R u65 Z843 65),Z1749,(R (R Z2615 u59 59) u179 179),(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z163,Z4078,Z163,Z163⟩,(R u22 Z1089 22),(R u37 (R u7 Z1974 7) 37),(R u120 Z2908 120)⟩,⟨(R u90 (R u74 Z476 74) 90),Z1358,Z2260,(R Z3259 u128 128)⟩,⟨(R u7 Z720 7),Z1586,Z2435,Z3753⟩,⟨Z894,Z1788,(R u60 Z2656 60),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z288,Z4101,Z288,Z288⟩,(R u7 Z1149 7),Z2055,(R u121 Z2940 121)⟩,⟨Z515,Z1426,(R u101 Z2304 101),Z3372⟩,⟨Z758,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2487 u128 128),Z3896⟩,⟨Z940,Z1850,(R Z2697 u124 124),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1896 101),(R u62 (R u22 Z2771 22) 62)⟩,⟨⟨(R u7 Z336 7),Z4130,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1213,Z2122,(R u57 Z3123 57)⟩,⟨(R u74 Z576 74),(R u62 Z1504 62),Z2362,Z3501⟩,⟨Z801,(R u101 (R u65 Z1704 65) 101),(R (R Z2566 u58 58) u178 178),Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4060,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u22 Z1032 22),(R u101 Z1934 101),Z2850⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,(R u121 Z1274 121),Z2217,Z3226⟩,⟨(R u74 Z679 74),Z1568,Z2408,Z3661⟩,⟨(R u65 Z853 65),Z1753,(R (R Z2620 u59 59) u179 179),Z3945⟩⟩,⟨⟨⟨Z182,Z4083,Z182,Z182⟩,(R u22 Z1095 22),(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57)⟩,⟨(R u90 (R u74 Z483 74) 90),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2273 u124 124),Z3263⟩,⟨(R Z728 u143 143),Z1592,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨Z906,Z1814,Z2663,(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4105,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),Z2064,(R u121 Z2944 121)⟩,⟨Z525,(R u90 Z1434 90),(R u101 Z2313 101),Z3385⟩,⟨Z775,Z1638,(R u57 Z2497 57),Z3900⟩,⟨Z948,Z1866,(R u37 Z2710 37),Z3987⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
