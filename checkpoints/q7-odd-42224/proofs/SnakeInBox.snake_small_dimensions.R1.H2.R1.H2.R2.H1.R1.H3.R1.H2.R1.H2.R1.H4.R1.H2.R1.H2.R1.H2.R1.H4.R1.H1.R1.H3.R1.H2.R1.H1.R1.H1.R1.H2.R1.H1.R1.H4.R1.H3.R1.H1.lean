import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2295019 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116560312827956) (lf 286725) (lf 286725)) (lf 32438747504683) (lf 5704933395) (lf 3449251)) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (lf 434227) (lf 68725718491165) (lf 3473717)) (node (lf 10268876937) (lf 7084401006900703232156) (lf 195720318058532) (lf 3424615)) (node (lf 53330676293661) (lf 1646665) (lf 202317522370608) (lf 85772107743256))) (node (node (node (lf 188423) (lf 139650460008506) (lf 188423) (lf 188423)) (lf 11068532859376786292748) (lf 14295793812) (lf 3457297)) (node (lf 1220629) (lf 4228276247) (lf 121510330736797) (lf 3408193)) (node (lf 51129237069845) (lf 8523341883) (lf 1925227) (lf 3252619)) (node (lf 8265006124671624741008) (lf 1925325) (lf 974935) (lf 92369446043676))) (node (node (node (lf 110511187435657) (lf 15435874371) (lf 110511187435657) (lf 110511187435657)) (lf 7449468971) (lf 5839167513) (lf 3391773)) (node (lf 117110136316053) (lf 105565197238424) (lf 140202833862871) (lf 3293515)) (node (lf 8117414157133615890572) (lf 35738356162593) (lf 68726792478765) (lf 3539327)) (node (lf 24741763391493) (lf 15906513101) (lf 139104127525053) (lf 98967321215016))) (node (node (node (lf 9961593105864873607174) (lf 15034081376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416605737) (lf 122060556427418) (lf 3506473)) (node (lf 86871620378758) (lf 103916399665325) (lf 123710025212113) (lf 3277149)) (node (lf 10671579287) (lf 5704851525) (lf 7449960551) (lf 13422362631)) (node (lf 3154452519) (lf 1712209) (lf 17114710238) (lf 11543273516)))) (node (node (node (node (lf 1335431) (lf 138550545711156) (lf 1335431) (lf 1335431)) (lf 10994736881380318601250) (lf 1744981) (lf 3383707)) (node (node (lf 82209907429036952849055752) (lf 139653412798566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 483379) (lf 139103322218715) (lf 3408183)) (node (lf 32437539397651) (lf 1564735) (lf 1612353545167495206) (lf 3285391)) (node (lf 53330676293649) (lf 4899512329) (lf 202317387923504) (lf 102264782405656))) (node (node (node (lf 1237127) (lf 13893107776) (lf 1237127) (lf 1237127)) (lf 130304007577765) (lf 6376054807) (lf 3490067)) (node (lf 29139004465171) (lf 1396149972701069334) (lf 9298167940976811278492) (lf 3522881)) (node (lf 10478164982626875768844) (lf 8523341855) (lf 7449960491) (lf 3375485)) (node (lf 2886000675) (lf 1679437) (lf 8389615675) (lf 105563585773596))) (node (node (node (lf 24740957921293) (lf 13893173320) (lf 24740957921293) (lf 24740957921293)) (lf 11879702699) (lf 6510256201) (lf 3178785)) (node (lf 116560313385109) (lf 11585104751532957909034) (lf 9371954918371161129118) (lf 3539277)) (node (lf 6375612447) (lf 1441187619047604256) (lf 8389501005) (lf 10470088732)) (node (lf 2751766533) (lf 15906611405) (lf 139104060407996) (lf 109962437656616))) (node (node (node (lf 1695889) (lf 16913129596) (lf 1695889) (lf 1695889)) (lf 4362477613) (lf 53332555816989) (lf 3260715)) (node (lf 13745439023113) (lf 139100906021037) (lf 123709958095008) (lf 3318163)) (node (lf 14966579351) (lf 5167947781) (lf 7449927727) (lf 14227767303)) (node (lf 6912598055) (lf 5436448785) (lf 140203706269886) (lf 116559775957036)))) (node (node (node (node (lf 2483101701) (lf 109963645616186) (lf 2483101701) (lf 2483101701)) (lf 129204227498147) (lf 6241820741) (lf 3178765)) (node (lf 14027071633) (lf 1482805) (lf 139103053766813) (lf 3522871)) (node (lf 102815008792731) (lf 69823350956091) (lf 1892551) (lf 3441009)) (node (lf 123705863954585) (lf 936859236700815496) (lf 1007667) (lf 10201194520))) (node (node (node (lf 22541129293829) (lf 126456722931776) (lf 22541129293829) (lf 22541129293829)) (lf 8707709974640019669132) (lf 14899929286) (lf 3277079)) (node (lf 29138736029701) (lf 1396180759831953430) (lf 69825498701911) (lf 3211591)) (node (lf 88521223348365) (lf 140200686117051) (lf 1958123) (lf 3473789)) (node (lf 1400995) (lf 6241755205) (lf 8255266875) (lf 13892812828))) (node (node (node (lf 42334217805837) (lf 126457259802696) (lf 42334217805837) (lf 42334217805837)) (lf 16040583343) (lf 1549285556453179416) (lf 3211559)) (node (lf 2080579607) (lf 104466222637226) (lf 53332690051105) (lf 3342673)) (node (lf 4228112407) (lf 12953575585) (lf 8389500973) (lf 11543830572)) (node (lf 3557072901) (lf 663631) (lf 69827243663423) (lf 117659019165736))) (node (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (lf 3288670225) (lf 68725987057749) (lf 3391789)) (node (lf 18143619751945) (lf 139101174472885) (lf 1892515) (lf 3539297)) (node (lf 35736342749213) (lf 13691846853) (lf 140203773485287) (lf 15033171975)) (node (lf 22542605918217) (lf 101553310987325458780586000) (lf 3227907) (lf 138550008840236)))) (node (node (node (node (lf 2483200005) (lf 117660227125306) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 12544200348022960848916) (lf 3244303)) (node (lf 1812111379) (lf 1387137825643986964) (lf 139103322218701) (lf 3522875)) (node (lf 119859250970779) (lf 69823350956079) (lf 1892553) (lf 3359091)) (node (lf 123708011454621) (lf 876635) (lf 8523800663) (lf 123155503644696))) (node (node (node (lf 40134926016521) (lf 1695811) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 122060220711062) (lf 3195163)) (node (lf 46732801122309) (lf 1482905) (lf 105784551419033653416149022) (lf 3162443)) (node (lf 6936696433977169445004) (lf 140200551866527) (lf 893035) (lf 3383707)) (node (lf 2751766563) (lf 6241755149) (lf 208915598884972) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 14228774996) (lf 95118293082253) (lf 95118293082253)) (lf 3288719405) (lf 6376087579) (lf 3375401)) (node (lf 5838659603) (lf 104466155389082) (lf 6510321697) (lf 3490133)) (node (lf 10805829787) (lf 581699) (lf 139104127393965) (lf 12483354682)) (node (lf 94569275629730) (lf 1712335) (lf 14093884496544902398014) (lf 139649252048936))) (node (node (node (lf 1140957193) (lf 123159664394326) (lf 1140957193) (lf 1140957193)) (lf 106114751783085) (lf 68725987057693) (lf 3178801)) (node (lf 10330320810210796666888) (lf 103915996946589) (lf 23891640388) (lf 3457381)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 1076488969238724782) (lf 16912449543)) (node (lf 1333091880732491784) (lf 941365585509941392) (lf 3293443) (lf 12080144436))))) (node (node (node (node (node (lf 286739) (lf 117659824472116) (lf 286739) (lf 286739)) (lf 32438613270563) (lf 6107619411) (lf 3482023)) (node (node (lf 3288604689) (lf 138553498501216) (lf 3288604689) (lf 3288604689)) (lf 3959857203) (lf 105180088500219139439820828) (lf 3506485)) (node (lf 720660063086346376) (lf 9298023808194401697964) (lf 195720318058532) (lf 3457383)) (node (lf 35736342700049) (lf 40136939708425) (lf 1657385143260282928) (lf 92369177608216))) (node (node (node (lf 319495) (lf 12885450816) (lf 319495) (lf 319495)) (lf 11068532859376786243596) (lf 120960574849172) (lf 3490065)) (node (lf 15944596496403) (lf 3422871575) (lf 139103053717661) (lf 3440961)) (node (lf 10478164982626875818004) (lf 69823216705583) (lf 7449976939) (lf 3449251)) (node (lf 1335331) (lf 1925327) (lf 8523849851) (lf 94568469331996))) (node (node (node (lf 900812294115631238) (lf 16912449603) (lf 900812294115631238) (lf 900812294115631238)) (lf 4228243495) (lf 6510272585) (lf 3490077)) (node (lf 117110136348821) (lf 1531963) (lf 140202833862815) (lf 3342667)) (node (lf 2214846491) (lf 1441187619047604256) (lf 1024109) (lf 10200743943)) (node (lf 3020234789) (lf 14832738501) (lf 16980476124) (lf 102265856147496))) (node (node (node (lf 1187975) (lf 15435874383) (lf 1187975) (lf 1187975)) (lf 26941055115281) (lf 1810525) (lf 3522857)) (node (lf 117658348609670) (lf 103916399665309) (lf 123710025212065) (lf 3211615)) (node (lf 12819095707) (lf 4899512325) (lf 8523735147) (lf 13422878792)) (node (lf 56628003282983) (lf 5436448841) (lf 17114710206) (lf 109962706092076)))) (node (node (node (node (lf 1327238) (lf 139650057355316) (lf 1327238) (lf 1327238)) (lf 96218878664867) (lf 5704933445) (lf 3178761)) (node (node (lf 10805715085) (lf 139654889193596) (lf 10805715085) (lf 10805715085)) (lf 417827) (lf 123709890977949) (lf 3424567)) (node (lf 50029725442067) (lf 4362592315) (lf 1612353544697462822) (lf 3342703)) (node (lf 87046200935750735069642768) (lf 13490512069) (lf 1007735) (lf 105563317338136))) (node (node (node (lf 1368199) (lf 116561118134336) (lf 1368199) (lf 1368199)) (lf 6936768500368374268044) (lf 5839052823) (lf 3178773)) (node (lf 46732801122323) (lf 1396180759832051750) (lf 9298154428528259072156) (lf 3547567)) (node (lf 88521223397525) (lf 96114251527134608856825886) (lf 16040960235) (lf 3391869)) (node (lf 11208532131) (lf 5436448837) (lf 8523833451) (lf 10469531676))) (node (node (node (lf 24740957888517) (lf 116561655005256) (lf 24740957888517) (lf 24740957888517)) (lf 12819243183) (lf 6510256153) (lf 3244321)) (node (lf 1237015) (lf 11585104751532957909018) (lf 9371950412022486253726) (lf 3178833)) (node (lf 2080595991) (lf 1441187619047604256) (lf 8389500973) (lf 11274616839)) (node (lf 29140078338053) (lf 14832738445) (lf 139104060407996) (lf 11274936360))) (node (node (node (lf 1302663) (lf 17046683727) (lf 1302663) (lf 1302663)) (lf 3288702993) (lf 68725718605909) (lf 3309867)) (node (lf 1677910037) (lf 139100906021021) (lf 123709957996704) (lf 3342687)) (node (lf 14966841503) (lf 5704818693) (lf 8523735087) (lf 14228185172)) (node (lf 88859811084653856798556166) (lf 6510223433) (lf 3162371) (lf 117659287601196)))) (node (node (node (node (lf 4630585349) (lf 12482895930) (lf 4630585349) (lf 4630585349)) (lf 129205167038635) (lf 6241820693) (lf 3195149)) (node (lf 14027202705) (lf 1387137825643986964) (lf 123709890928845) (lf 3359035)) (node (lf 120409073885339) (lf 4362592303) (lf 16040911047) (lf 3457393)) (node (lf 123708011454623) (lf 630851) (lf 679987) (lf 13892780056))) (node (node (node (lf 22541666164741) (lf 138551351017536) (lf 22541666164741) (lf 22541666164741)) (lf 8707709976289488437388) (lf 122060220711062) (lf 3408153)) (node (lf 46732801155093) (lf 1581237) (lf 69825498701855) (lf 3227975)) (node (lf 103914654638229) (lf 140200686117039) (lf 16040943787) (lf 3506557)) (node (lf 1351717) (lf 7315497029) (lf 8255135803) (lf 116558702215196))) (node (node (node (lf 9887652997286160605188) (lf 138551887888456) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8781505959783715651750) (lf 1794139) (lf 3227943)) (node (lf 47830836387863) (lf 104466222637210) (lf 6510338081) (lf 3375445)) (node (lf 6375596055) (lf 12953559201) (lf 7315497005) (lf 12080021511)) (node (lf 88253503491431971867082756) (lf 647239) (lf 69826438225983) (lf 123156577386536))) (node (node (node (lf 1695919) (lf 126458065109076) (lf 1695919) (lf 1695919)) (lf 4362477585) (lf 53332555767837) (lf 3440941)) (node (lf 2214797333) (lf 106115557073053) (lf 1925283) (lf 3375461)) (node (lf 53328528793629) (lf 14228750533) (lf 140203773485231) (lf 15033491552)) (node (lf 1333091880732508196) (lf 123709085556937) (lf 3252619) (lf 139649520484396)))) (node (node (node (node (lf 4630683653) (lf 123157785346106) (lf 4630683653) (lf 4630683653)) (lf 26941055082509) (lf 14765695172) (lf 3260687)) (node (lf 5570207763) (lf 169328347742228) (lf 123709890863261) (lf 3277119)) (node (lf 1286173) (lf 69823350956063) (lf 1892521) (lf 3391859)) (node (lf 123705863905425) (lf 12175328519692063703106) (lf 1040503) (lf 126454038577176))) (node (node (node (lf 40134926082057) (lf 14227767363) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 122060220711062) (lf 3244315)) (node (lf 83418980732527781374738436) (lf 1581225) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 8117414157133615939732) (lf 864796144299262110) (lf 8389501035) (lf 3408255)) (node (lf 29140078338083) (lf 100344827939109294114897932) (lf 208915598884956) (lf 138548935098396))) (node (node (node (lf 112711552966797) (lf 14362001487) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 14967087323) (lf 3408169)) (node (lf 5838725143) (lf 106115557187757) (lf 53332555735073) (lf 3539285)) (node (lf 10805829783) (lf 680003) (lf 138554371817676) (lf 12885426183)) (node (lf 98967322140834) (lf 1695943) (lf 14093884496544365527102) (lf 98967589650476))) (node (node (node (lf 2214731789) (lf 126458199326806) (lf 2214731789) (lf 2214731789)) (lf 97318390276241) (lf 68725718556749) (lf 3375413)) (node (lf 88520954929301) (lf 139100905971885) (lf 23891640356) (lf 3539301)) (node (lf 53328528777241) (lf 127008023060679) (lf 7449976881) (lf 16912539772)) (node (lf 1384613) (lf 1008921229322190992) (lf 3326211) (lf 109963242962996))))) (node (node (node (node (node (lf 548899) (lf 123157382692916) (lf 548899) (lf 548899)) (lf 58827831877675) (lf 5839151123) (lf 3514795)) (node (node (lf 5436088337) (lf 139653010145376) (lf 5436088337) (lf 5436088337)) (lf 3557187619) (lf 105181121531399715726917660) (lf 3522869)) (node (lf 1269787) (lf 9298023808194401697948) (lf 1892455) (lf 3539303)) (node (lf 53328528744465) (lf 44535120453641) (lf 1657385143260282928) (lf 94568200896536))) (node (node (node (lf 581639) (lf 109964048269376) (lf 581639) (lf 581639)) (lf 97318390292621) (lf 120960574849172) (lf 3358995)) (node (lf 29138736029715) (lf 4228177943) (lf 139103053652125) (lf 3473729)) (node (lf 10478164982626875817996) (lf 69823216705567) (lf 7315742763) (lf 3187075)) (node (lf 2617548835) (lf 1925339) (lf 8389615723) (lf 98966515908636))) (node (node (node (lf 1155085) (lf 17046683715) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 6510272537) (lf 3522845)) (node (lf 98966516727957) (lf 34638576050203) (lf 140202699612375) (lf 3440973)) (node (lf 2214846487) (lf 175926223028272) (lf 893005) (lf 10201653272)) (node (lf 29139809902597) (lf 15906480325) (lf 16980476092) (lf 105564391079976))) (node (node (node (lf 1302673) (lf 15436734566) (lf 1302673) (lf 1302673)) (lf 3288703017) (lf 53332555817045) (lf 3162411)) (node (lf 1253401) (lf 139100906021045) (lf 123709958095056) (lf 3277151)) (node (lf 14966579355) (lf 5704884293) (lf 7449960495) (lf 1695751)) (node (lf 6912548903) (lf 6510223437) (lf 17114579134) (lf 11543371820)))) (node (node (node (node (lf 872488965) (lf 105565599039546) (lf 872488965) (lf 872488965)) (lf 102816082665643) (lf 51132995625029) (lf 3211529)) (node (lf 11879456905) (lf 417811) (lf 139103053766869) (lf 3473719)) (node (lf 50031738724379) (lf 35738356244527) (lf 13208400242012120989734) (lf 3375473)) (node (lf 106113677910173) (lf 110514274869385) (lf 974899) (lf 10201096216))) (node (node (node (lf 1630343) (lf 117660629778496) (lf 1630343) (lf 1630343)) (lf 8707709976289488486564) (lf 52232641470487) (lf 3211543)) (node (lf 29139004497941) (lf 1396180759832051734) (lf 1826911) (lf 3178821)) (node (lf 86322065875085) (lf 106115691405487) (lf 1941739) (lf 3416479)) (node (lf 11476967587) (lf 7315529805) (lf 8523833435) (lf 109961632350236))) (node (node (node (lf 42333143932933) (lf 117661166649416) (lf 42333143932933) (lf 42333143932933)) (lf 16040468655) (lf 5704851481) (lf 3326241)) (node (lf 1677910035) (lf 11585104749883086422042) (lf 1843297) (lf 3211601)) (node (lf 4228112411) (lf 175926222913568) (lf 7315497005) (lf 11275395112)) (node (lf 3557138469) (lf 15906480269) (lf 2089087) (lf 13892911144))) (node (node (node (lf 1433735) (lf 17047347326) (lf 1433735) (lf 1433735)) (lf 35737416572945) (lf 68725718605853) (lf 3326251)) (node (lf 18143619768329) (lf 106115557138605) (lf 123709823778976) (lf 3490145)) (node (lf 1318945) (lf 97926090784102505085681668) (lf 69826438324327) (lf 14362001415)) (node (lf 1384489) (lf 5436416017) (lf 3187075) (lf 123156845821996)))) (node (node (node (node (lf 2483134469) (lf 13893058618) (lf 2483134469) (lf 2483134469)) (lf 102816082649251) (lf 5704818709) (lf 3162383)) (node (lf 7674638256168252833928) (lf 169328347856932) (lf 139103322218709) (lf 3391803)) (node (lf 102265185861787) (lf 4362592287) (lf 15503777959) (lf 3482023)) (node (lf 106113677893777) (lf 876621) (lf 1666398940255895602) (lf 116558433779736))) (node (node (node (lf 40134925950981) (lf 139650862661696) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 14899929238) (lf 3424537)) (node (lf 29139004465157) (lf 12148088985) (lf 69825364451415) (lf 3260743)) (node (lf 121506840682645) (lf 140200686117023) (lf 1925291) (lf 3539325)) (node (lf 24741763391523) (lf 5167947789) (lf 2072701) (lf 117658213859356))) (node (node (node (lf 9887797112474236461060) (lf 139651399532616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450033) (lf 6376104027) (lf 3260711)) (node (lf 5838675991) (lf 855787295844155546) (lf 53332689952801) (lf 3391829)) (node (lf 6375858207) (lf 869299194305052832) (lf 68726792233005) (lf 12080701492)) (node (lf 95119098552483) (lf 778319) (lf 14093884496544902529118) (lf 126455112319016))) (node (node (node (lf 927837191354318982) (lf 138552693194836) (lf 927837191354318982) (lf 927837191354318982)) (lf 91880723694654925561987088) (lf 68725987057741) (lf 3457325)) (node (lf 1677893641) (lf 139101174472877) (lf 15705358498) (lf 3391845)) (node (lf 35736342749209) (lf 1630279) (lf 140203773452463) (lf 15435874311)) (node (lf 1333088032240467976) (lf 123709085556881) (lf 3260675) (lf 102266661453876)))) (node (node (node (node (lf 4630814725) (lf 126456320278586) (lf 4630814725) (lf 4630814725)) (lf 11068262641749675245580) (lf 120960574849172) (lf 3293455)) (node (lf 1812127763) (lf 12685058197) (lf 139103322218653) (lf 3350935)) (node (lf 18143888236557) (lf 4228341807) (lf 1646761) (lf 3424627)) (node (lf 123708011454609) (lf 1695949) (lf 7986798679) (lf 138548666662936))) (node (node (node (lf 79791760533807327459983364) (lf 14362001475) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449485359) (lf 6510272597) (lf 3277083)) (node (lf 99516339658901) (lf 1581209) (lf 123710025195735) (lf 3244363)) (node (lf 8117414157133615939724) (lf 1144019871287591070) (lf 7315742765) (lf 3441023)) (node (lf 3557072931) (lf 14027432133) (lf 1711436586065690716) (lf 139648446742556))) (node (node (node (lf 112160656195725) (lf 14362992726) (lf 112160656195725) (lf 112160656195725)) (lf 3288719401) (lf 14832853147) (lf 3424553)) (node (lf 84023517438318590189256710) (lf 106115557187741) (lf 6510223393) (lf 3178841)) (node (lf 12819112095) (lf 1613893) (lf 130307833036972) (lf 12886007872)) (node (lf 2751782947) (lf 1827023) (lf 14093884494345342271550) (lf 102266124582956))) (node (node (node (lf 5435957261) (lf 138552827412566) (lf 5435957261) (lf 5435957261)) (lf 106114751766673) (lf 51132995575837) (lf 3391797)) (node (lf 10805780631) (lf 139100905971869) (lf 195720318058532) (lf 3359079)) (node (lf 35736342732817) (lf 1035941177416278150) (lf 7449747505) (lf 17046683655)) (node (lf 1450153) (lf 5839167571) (lf 3350935) (lf 12080242740))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736874783114616866) (lf 6107586579) (lf 3547567)) (node (node (lf 5436219409) (lf 138553901154406) (lf 5436219409) (lf 5436219409)) (lf 3557187603) (lf 123709890978005) (lf 3359031)) (node (lf 32437673631771) (lf 9298023808194401632412) (lf 1612353545167495238) (lf 3211631)) (node (lf 53330676293657) (lf 44535120437257) (lf 202317522141232) (lf 98966247473176))) (node (node (node (lf 1122439) (lf 12885549120) (lf 1122439) (lf 1122439)) (lf 130303739125925) (lf 1761367) (lf 3424531)) (node (lf 46730922074131) (lf 7986470951) (lf 8265136760400524181660) (lf 3506497)) (node (lf 10478164980977407000588) (lf 8523341871) (lf 8255299691) (lf 3219847)) (node (lf 2885984291) (lf 128657491869900) (lf 8389615707) (lf 102265050841116))) (node (node (node (lf 15944059559941) (lf 13422420040) (lf 15944059559941) (lf 15944059559941)) (lf 7449600047) (lf 5839069209) (lf 3408159)) (node (lf 116558702772373) (lf 11584834533905444192282) (lf 8265145767599913156766) (lf 3457357)) (node (lf 4228128799) (lf 175926223028256) (lf 892973) (lf 10469212167)) (node (lf 3557105701) (lf 13758931085) (lf 16980345020) (lf 11274838056))) (node (node (node (lf 1433745) (lf 16912449615) (lf 1433745) (lf 1433745)) (lf 35737416605713) (lf 68725987057755) (lf 3195179)) (node (lf 18143619768341) (lf 103916399599773) (lf 1013431976714698912) (lf 3293535)) (node (lf 12819095703) (lf 46734412128261) (lf 8523735143) (lf 1695879)) (node (lf 6912532515) (lf 53331750395921) (lf 140203706269886) (lf 13892943916)))) (node (node (node (node (lf 1409359877) (lf 12482797626) (lf 1409359877) (lf 1409359877)) (lf 102815948431523) (lf 51132995624981) (lf 3227913)) (node (lf 11879587985) (lf 3959840787) (lf 121510733455517) (lf 3506487)) (node (lf 10404368998033204142098) (lf 35738356244511) (lf 1958119) (lf 3408241)) (node (lf 123705863954589) (lf 14027399367) (lf 1007699) (lf 109961363914776))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 8707709976289488486540) (lf 47834326425623) (lf 3227927)) (node (lf 46731190542357) (lf 1396180759026647062) (lf 69825498701915) (lf 3227973)) (node (lf 121506572230805) (lf 106115691405471) (lf 15906726059) (lf 3441021)) (node (lf 1351843) (lf 5436448781) (lf 8523833403) (lf 10469629980))) (node (node (node (lf 42334217674757) (lf 123158724870216) (lf 42334217674757) (lf 42334217674757)) (lf 16040452267) (lf 6510157849) (lf 3326245)) (node (lf 47830433718291) (lf 855787295844155546) (lf 6510338141) (lf 3244369)) (node (lf 6375596059) (lf 12953575613) (lf 8389501005) (lf 11543085063)) (node (lf 3020201989) (lf 1695823) (lf 69827243663455) (lf 116559507521576))) (node (node (node (lf 1433759) (lf 117661971955796) (lf 1433759) (lf 1433759)) (lf 4362477609) (lf 53332555767885) (lf 3375405)) (node (lf 1677910025) (lf 106115557138589) (lf 1925351) (lf 3514795)) (node (lf 18144022470681) (lf 117111747322053) (lf 110621361574202983892762670) (lf 14362402902)) (node (lf 26940786663461) (lf 6510223377) (lf 3195139) (lf 126455380754476)))) (node (node (node (node (lf 4630618117) (lf 116560715481146) (lf 4630618117) (lf 4630618117)) (lf 1053937981860438178) (lf 51132995510293) (lf 3211535)) (node (lf 1543675923) (lf 169328347856916) (lf 123709890928797) (lf 3440955)) (node (lf 119857371906203) (lf 8523358271) (lf 16040911047) (lf 3539313)) (node (lf 123705863938193) (lf 876611) (lf 8523800679) (lf 117657945423896))) (node (node (node (lf 22541666230281) (lf 13422362691) (lf 22541666230281) (lf 22541666230281)) (lf 3288719403) (lf 14430027926) (lf 3490073)) (node (lf 46732801187861) (lf 1482921) (lf 69825364418591) (lf 3342663)) (node (lf 121506572181645) (lf 140200551866543) (lf 1941613) (lf 3359103)) (node (lf 29139809902627) (lf 7315628109) (lf 1711436586065690716) (lf 123155772080156))) (node (node (node (lf 9887797121270329483268) (lf 14227767375) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622125) (lf 6241869851) (lf 3309863)) (node (lf 2080563219) (lf 103366643761306) (lf 6510321745) (lf 3424597)) (node (lf 86441664369572614550798358) (lf 565315) (lf 139104127639725) (lf 12482723847)) (node (lf 99517413499043) (lf 909391) (lf 14093884496544902529086) (lf 138549740404776))) (node (node (node (lf 1187857) (lf 139652204838996) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 53332555702301) (lf 3522861)) (node (lf 2214797321) (lf 139101174472861) (lf 7315431461) (lf 3424613)) (node (lf 53330676293663) (lf 56630687899719) (lf 1144045712696983758) (lf 15436144742)) (node (lf 1333091880732508168) (lf 123709085524113) (lf 3285391) (lf 105565196386356)))) (node (node (node (node (lf 73735) (lf 138550948364346) (lf 73735) (lf 73735)) (lf 11068532859376786292772) (lf 14765695124) (lf 3326223)) (node (lf 82814444134824463330082835) (lf 103366241058964) (lf 139103053717709) (lf 3375425)) (node (lf 51129505521691) (lf 4228341791) (lf 15436677288) (lf 3539315)) (node (lf 7084274890716363292816) (lf 1794253) (lf 974951) (lf 139648178307096))) (node (node (node (lf 79791760605864921497911300) (lf 15033172035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154468903) (lf 5839167561) (lf 3326235)) (node (lf 117108525703317) (lf 1384601) (lf 140202833862875) (lf 3260747)) (node (lf 8117414155484147122316) (lf 1581121) (lf 7315742765) (lf 3473791)) (node (lf 29140078370853) (lf 14832771277) (lf 208915598770268) (lf 94569274638376))) (node (node (node (lf 112161729937549) (lf 15033172047) (lf 112161729937549) (lf 112161729937549)) (lf 4362477615) (lf 14967070875) (lf 3457321)) (node (lf 118208171548823) (lf 139101174472891) (lf 12986944728738600452128) (lf 3178845)) (node (lf 14966595743) (lf 5167980613) (lf 1957999) (lf 1105987)) (node (lf 56627600613411) (lf 1958095) (lf 115457101795695841518534718) (lf 105564659515436))) (node (node (node (lf 2214731785) (lf 139652339056726) (lf 2214731785) (lf 2214731785)) (lf 864788446912512144) (lf 68725718556701) (lf 3424565)) (node (lf 10805780629) (lf 139100905906333) (lf 23891312676) (lf 3408231)) (node (lf 53328528777233) (lf 1035945575865442438) (lf 202317522370640) (lf 17046757502)) (node (lf 1400875) (lf 6107603027) (lf 3416479) (lf 13893009460))))))
set_option maxRecDepth 524288 in
private def p2295019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28f61f58588947728d414b4a39819610d251bc75900e928d633f89af0b7528ce0658a31895a10d210bc533042d28be0ea820f045528b62d185d88bd71c942f580068d5f1c84357460f8e42183a515c281015a18ca514c59f1111289e2d0887e944b142c511c8bf0cb128862d48a1f88f216ea361c6c3073518ce14b863301f128764fd8a1b91760d1a50cc2e1053d285e0e381f8942b2744509c9e709f5284614082ae941f12342304a0d8b22282e2de86f909f528261858289068622ec4fd4a0785020a52502c0d1019a22ca501c1c7129928061b084f88cbf12b421d46458c8a197a4ffc5b913fb243c2c449fb81aa168415642cf82220b3a4fcc3770a1519e613e827900e909d613a867900c127de2dc894f89f21be64a786f893eb150c2dc46358e4618d230bc61700c122661bb85068233059408c46098c12168406a889893e71a8c34589d893e3016c11849ef8a8e17fe2ff86a08c07180c32f46f580c21b2c39286148bff17fc37a48b9917207e232ec7230cb927b60fc89eb869622e645c865c8d7b1af41cd49e982f20d1a4f3c9410cb527961b0850293c7151c27d46e184de0d3235fc2f50b9107060e081f88bef1b841cd85f70d7d2786065895a93bf078418e82aa93bb079428546378dde18da4edc28311c123c60c888f093b3167c0f282aa93af09a42a589d58b520c2c2dc88c70689274e0108023055d1bd637a84fa93a307940f949298b22163449449cf91760d124e6c1e503e9272e0c389130b71109624a84248d3702cc14d45ed88ba045a042c08503e607e412180610c2a17b432486cb031600ec1f8462b8c361c2434d40bb800e02ec2f587250c55272625e8430938f12fc2f049c5862e0d1247ac8f50d25270e34387288c03180414b49c18e9226fe278800a937b1eb44ddc37b08610936047824d00e91ae62f686b9073526e62b384b10bb526de15682ab01b207a40f388b2936b09cc1f7858893670b4c22f85e89363168c2dc49af8e461cba4d6c59b0ace224a2eec16508be13222edc5dd0b16176a4d5c5af059126a62c685910bb1254e2c886d989fe1b5e45682948c0b1c8c36b46018cfe1a0c30086050e5e1b644a949a78b360c8415648c5918a0a7a4d2c20f05a1268e2c885ba934307fc168499f8ace15fa4cec37b08751aee35d839a93370a2418582ca9333030c4b7499785c20b4a4cac5370b85190e302864293270cdc19c8074932313042f2498f82220b5a4c6c20f05ad17f605f896e865f17f4361432d865a0cba4c5c4b10bb123a647482d084ef09dc03a49898946261e17585c6930b0cdc16849838aa216fa4c0c21d04461494104497f893a171a4bec49d12f70bf42e3497987e613b24bbc4a312eb0bdc2e3497388b2115c26f497186660cd403a491f923e1bf24b7c4a3083d25b627983a692d70c241694439898210e24b4c4ff0df2180c340829a92cf0bd42e3496585f6258e0eb829e8c831cb43204961926e0a6a4afc3c50786170a488c29b0cfb244433e46b58e121ad24aec30b0685256e1bd8436922317fc48849598b4615442dc49579192140a4aac5a90b75254e20c858f0b75254611189450b71253e38a8730929b0a0414c494b8532252645684fe80bb08ac11683cd00b90cbe1978074928f092c0ae80748c8b180c34046078c0e19124a2c7310ceb1c5433a49438e1e250639686f492631544498493f898210d2316c62d0c731c9c31c46718e5a19c249ec463083d232646486f492771d54005493988c6106a49bc8970d411d463a8800a8ccf1c9c33349358ed6216403a49338eba002a498c22309fa19cc37bc7230ded24be3ac800a8cd318f43848668925b0bc42e3492b8982178232ac7090ca924a647c8344924f0c2c45e49258d0e1962491c165022d24861e18370923f1ce4386491d8ad2158448dc0610736185c39386ba92330d742104917892e107a48ac4a30b8d244e463834c8ddb1bbc37649118d420d32487c72b0e1d2436484870c91f3175c39bc8f90e6d1c0639187009217125420f46918c0e1a42484c7390e6d241e38087230e79241637e850892070584070490182f20d3247fc73d0d171c8c34548fd87c2160a47dc5370b8923e639c869e91ef181c34246338cfa1cb431948f58e721ca2479c47f0b7523c60cd80748e331c642ca48ef80c200fc30a87250c1523b6061829e91d70b8c14f48e9841e002a473c4630b7d239623185b691c71adc30fc0610bfa187a470c1bf0529237e0e6829491bb1a3430187030a11236e15c87fa91b30a0c46bc1c7052923560c3834691a70a0c2de829711a3227439748cf8c0a1b62466c283052d232e463834691931cb435048c78d421cae396872a918b075c00548c38b3e070c0f284fb0a12230637988bf8e721bf245ec59f04c207941a182ab11771a7c343c7390d0d22e639186a2916f04a4091804b116b042408388b3800e01842f787270c2d17ce00385f18be617c2458c295115f13ec456c68111571c5437c48a985060a52453c281052d1aa630386a8914b123424f83a68dab1cb436a48a380ca019c19d48a1800e0e6c2f887210d79227e24a85c289570e94255489d8c0219fa44dc5a90b7117ee00385fd0bf5226634382ac912f1cb433e46798c2a1c9433c4895832e063c03a489383ca1422448c491094a0e9a447c1e90ad21422446c2690689) (q (ReplayFast.packedGroup 6 0x2b7e40987570502171c17f8ae10f4e225c0bc86a1068e0d3418b83150c552b76140830b15ba2b9456f8ae111c21fa2572c78515c72aac350889711c12b761408add158e2b7c57087b3015a0a5a570c0b3052d2b7e1858ada8cd3043c334820695bb0c2c1408795158e1e0405b829715b7225c3508aa184de0d1254eca9d103e2a843f8830b05122aac34f868713b2221c350894110ea14640e1885315b3151c4f24ad7889621d256ac44d153d2a86550887495a7221c556c4f10e352a8618582890f3a2a843ce8aad1116112c568c88309d21304567c44110f92ab6345873d0616166c2d78aad0bb2220c25684e8959b112c4414acb889a214a518ca310bb12ab6225879c953b2ab45638a9c959313c438a4ac785fe171a562c44109712b0e1f2891a95830dd42194abf8a522af6003866b040d2a7654e8aac957714dc55cc4ed07c21622556caad03e118b6087862d01b92ade2258804956b112c4424ab384de0d2a558c37d155f13c43634aad867e25ec1604aab84c20d12554c9090bad2a96190859b0512269c54382aa953b2a74552879d15361e1a552caa5103e2a6c3fa4aa5954a1e9454d87ba954f112c3db4aa586160a244f4869f0d0e2a864ec844d15412a8e225884e95430cfc1608a9b153f221c28c8852953b200443a8a9b85f6171a543c1e1153522f618485e483e322f40f88a9d153e2a842268a91150d2a863e087c5125a1f5a54fc7f10fb624b43ef4a9d8f3a1e1c496878a953707745024a9990662a5e1598808952b159c2a388c29527070c27d4a918a3209942a38a9105662a3c4034a9190622a3e0e18a14951b203440f892d0fe92a2e13285889513162432e8710950f209415987fa83e307c445e4a858386278a0f8c1f10f461e9c3c087a104c20a24185844d068a1eb434f868713b22a0e28c87b883e307c43df87c30f060c2c4f4844b0d4a1f4c36084ed07c2151c540c2690b1107c60f887dd0f0a0a2418589e9089a1a7c3f1868713b214643f741f184c207c43c4828906160d1434f86a50d0e1b044ec879b14f61e642248a7d8a321e3a0f8c26102f211341a686a30cba07c44088519103a070c4e841f184c205e41a686a50d821a8c32e86350d42250434f868708961134185871f14fa07c453fc519110d07c614480af14fe0aa407c81f10b8614dc27d4a7f81de29e253ec84f14f713b41f085470b1122f640b88bd100129e60e181f8917b1fa43e787b30f2a0a2438982b310560c2c0bc88bd09e221ca53bc59b055529d614481e104020aac2c582c893df11e40c0812282c31f2c3e388b281c705840714927907e217c3b888b28ee7097c29d891a8ed70a0439382970ecf225c344475f850a0a1c2f9427985b609e413e82cf865a0b3c03a47498b7e16e423684810b4a1af239cc45d05ad1cb60e387a08e4f0a04156472585020aaa391c20f0e25153e2f9854f0d791c860e189ee810b051c042471f8512249a38ec77300151c6e3bd800a8e2b1d1400547138ed6002a384c76f00151c0e3a4800a8ddf1dfc00546e98e9a002a373c76300151b263b383a68d8f00b400546c58ebe002a1bfc3db06fd0df61ed837c8d3b1d9c005437987a60d641bc464f8d3a193a326c69d0c9918fe34e863e87371ba41cd40618dd20182003c6e9000d1aee37486e68beb1c242fa46538e42194a317c7210c5d1ace39086b28d571c9c35d45ef8e4e17ba309c7270c25185639286148ccb1c9433246638d56198a33bc6ab0ced18a639186288c431c8c31046278e5a189a34ac72d0d291876377861c8c331bbc30c46238e2a188a044c71501111b0638a87128c8f1c54381409f8e72027a2cac71f0b2918a638e85948c4f1c6c2ca43bb8d8a0eea312c6c90775188e36383ba87371b041cd41578c8e055a04fc625013d1886313809e8c3b18a404f40898c42022230cc6230111018630e80608c2b185403045f98c320182003c5f9000d17d62fa8006810b0f4404249b78b3a26da315c26f0c5528160108a0491df007c477488f8b3e223a4d3c289134d07ae01181ea8adf0f5c2b744bb87aa12ea25cc3d509710db61ab836c807f007c01f403d803e00f21bcc02506f10fc61e883f081bb008406e424d87be0932021c02700850fe61ec83f887f70f641fd40e38052038a070c02901c115e61ef857889930f74264457787be15da265c3dd0995131e1ee84c6842f093c10b45ed825e17b22eec3dd0bb9240e014890294df0f741ec8a6e94e70fdc03a4a71898213a230dc61b00c128ee23f8a3a8bdf17bc0034a6f89ce2182536c8ab0a051a6635586988d271ce43494947811e251a535c4bf0bc91c6639c87188cdb1d7431dc1af001517c608780070be218ea197c20707360cbc3364a69895a10c2533c45b0bc928de1e483cb045d1bf639c86fd0a0d26be40a8a368cff26bc33f4a65838e1e0a531c52b0bc5298619882d094bf0dd421b464980c21854392864894bb15c42f14a3b816e28ea52dc3dd07b213aa52cc5670a11295e2d185ba8c570974138832b865618ac030461b8e12186a52ac28113b126be4d7895494a7168c1408a3a920b1ce44824a5192e201d413c8354949f22bc14c4a4d853219140f946858d561a144534a4b8eee002a51ac5a31469292622d8430948f28344584a45909a290e26084309483028414b44ab874212aa51fc0290015) (ReplayFast.packedGroup 6 0x2e1e2568a2c970b0c3c1a381430595277e14489de8e0f0a24068870697071d1c3d5891a9583032c5604b81830e0d3212dc25b06320d125bfc36b039213fa5bec28913b12dee19085d696f32c1c279893296ef1dc441f891a96eb09b42fbc1830699120e2fb848296e70bbc17687a28297052c1654b7188f615242db46cb8d960fc25b7c7e50e9e1f8448d4b6d84d21efa5b5c1b1045515862b08506838300cc0e041b5836a07740f94b6985562a1c1564b678982179a5b2c1830bf12d8e35983790a152d8601981c903f12d7e0fc81a503ed2d7629482068e0f0c7c15646f58e0e15ba36fc5810b12091437a83f0890b1b7c2424b5b90d20e9a5acc90909d212b42ec40f783f203dc1a64b5786222a825aac859074d2d4e18485e296a312b42f04b4f84ca09bc3ef4b4d86520c9c30b4b4b838e13ea5a4c1b909f52d1e0d1892e968b06041a34b4383e600440fb45658bde17cc30b85650d792d061888aaa967f0a2438c4b3d851228c259dc1b3053d2ce61e883d70b0d2cde17d82fd0f452cd612e8243048e07cc27b85808ca317bc32846e382ea0c3c1a3430d84b60c341a246198bde1b8c25c4185830a1862192c5af02a60c92599c3d707aa1752518c35b0e31186601b827107de1862191c5af09660c920f8c5af064615ac2eb405180a21f5c51885c716660a4417d82fd03e12cce19f82c0965b1f341d34a318f861f3c3c187c5125a28c43ec84410fa229c45964a318b5e0c842cd87cf05121e0c3e080b3052e1dac33d80cb01aa242451887d09663112c3c146558b5e166c1858289068e1a7c34386931212269c15589ab05962ca42ec85d7019a034412281a908b2043c0f586550c792cbe0598b04965b112c3e94b2b8a8a1af2594c31115a12c9e0e884fe964b1fc40eb871a96470a0c5704b218ace165c2ea49e3915606fc4f14b1f8a7213ea26ac58709aa176a58ec5630a721602192c3250bb12c6e0e185fe963301bc032827e962f24342c04b15837e151c4584b13926e0a52588c31113d12c3e184855f0bc52c36056817915fd2c2e438826f030e0d34584c6a1112e2362583c829074d2c16466831115f92c0e32281f896031134220884c95ff19f44664afd926e0d1a57dc2ff0b952be6323868095ef06fc4884af586320c6c2fc4ae795ce196a579c44110052bc62d7831113152bbe3ff83a695db14ac2bc4aeb830e05e43db4ae992861602573c94109fd2b962d7898a95af112c4404ad18b5e22da55dc35d09fd2ae62f186c115751196232846f0d852a762d78311068a1cdc45b4a998bc209442f24a75887a1e5a4c5c599131522de2cb85670bad101e0eb871480a32a7402888750f3a207c54c8407111622dc56849278b3e277245bcad70f39101e0598407159922d61b084fe880f0c842d7859b051213a425685d90e8223dc0e3829880a32a74028880d102e1e244b38a8d0fba0a0405981bf05321a0436089670fba112c40d899504ca2ae2162c44d0a322042149c44d102108163b38298840712bc259891a82e700ec0fc405185122a740b988b7116a171c2e18537124e1da441d88571056259c3f482f7037e1ecc05682930cf61a0433a826304ca0c7c18e861f0bf20a24111821f00a2012c1628203040a1b0c2f98a05080e027a493c3210b86171c1848291051202cc570867b0d0219d436082c105ea0bdc53a81bf124d2b7601981f4924f14dc18e831f06420c2414482650446087c162820315ba0124025844b124e2b7e20080cd013d2b763de8adb8bc62aee2af858094eb1fcc22087eb1322112c3f648b585122a4456d85c70b860bd417b853715761da441d88570fd21ecc0df80ad15ba0a4c344867b0d2629d41328289015a0a4c34086750cf61a4c111821f0092012c1018a050e4e162c45a82ca9577170c2e382f705ea0a24570867b0d0e2aec56f426384c601241114abb85122b8433d86870d2629d40df89fb0d021b0433a80b30a6e0994111821f0406112c572804900962aec165858b0ed6033406889269577041c08489279576249a572c7b70f7a29c43da4adf93f61fcc3f5844b14e21fb256dc2890b3616bc56d89670fd206fc56e86890e7627ec4ec89a70bb221bc43980cb095a256c425844f09d221c256ec897052625d405687b295b716bc2cd828915c219ec48485d907aa1a1c39281dd134e03442eb89d313f61a04301869302fe158c4d582cb08b2112c25c86e30dca199c30d820704c600dc0df81f895230a4416048b7916e2b6c49688010fb62a4422687fa95b722dc41587df15222a6e226882494f7112c41548b79536259c3fb417f8b3607842b582ab11fe175a0b9c78b125a259c3c287870512238434086c102e60c24190879f0b86178c29b855f04ca16020b9c78712ce1e14144879511c21a04360867b0d261a1c3c887430f1a29d44ba8781016e05cc45b847302fd22de34186430cf61a4c0918129020e043402480510c3e22dc36182030b620b220b9c9670f0a06fc14488e10d021b040b9817f8f32099453d41738cf61a1c144869312ce1e1453a87910e861e340bf81730c3e170c29b82650d0219d433d8693043e088c102811d00a20b2c2d986c2953b2a7456e88750f3a207c059830b15b6233256ec28115ba205c3c480b315be1f745708261037e225c48886a1030e0d1440d8309062e20844c884411031))) (q (q (ReplayFast.packedGroup 6 0x71c0f9442386ba108a618c53b186130ce12f8773123630c62d285b8985f15ac2b1891a985b0fac4cf4c2b8526150c40f4c29920e1432609c597182522662cc85671131309e1a6858903060fc2612c1870dc1308e2d189f498431be42df4c1f8526207c15d82bd05661f0c3c487f501662fe62a18bf8983b030c20f4c1b93620c5c465438586ea00bc1f0838510220e4460cc35d09f124be278892e982f15642e54c15886e05a6218816901c1304e2b38506982318543088054981b16ac6064c0f8632097c1a54b2b8a722caa101c567116e176c2d58202981b16b448d4c0b891a107a561c3ef1585301617d85c497eb1bf43794815838e25244524293902a1f0c14982bf0f110a4e149881b180a2fd2604c34b11761c9a602c8150a3a1f0a5f4c3eb0b0d2a5e0c080b7069a25be49b829691af151c2c04815902a25bc406826f0526206c46b82fb05fe1fd43d38a8d914a060433e48d78fba151c54648a58502235a40ac96f101a0a4c40d8815102e22942e2853715192a4e24685c6951b1f741378bad103a146440883eb0b121c3c4a08a92902b25bc4068293103620542e28c0510222a343d381811812171c2ab8559074e116c28c881d152e2fa44104a8d8b8a14b460488150b8e15645464c098b8a14b42ae8c078792171a602c2930892206a601c1870695300648f850697ff0aec3e14bfd866615e25fdc55f0bc125be4b782bd0f1125be149881b12de1f0c28e8bf492df25bc15987f492df2fec05080ad01661e9c4b7881697f70a4c40d8bfb103a2e8e2cf81e51406071c5d1867b0d0222fc45585090af613ea5fdc51917eb113c4084ba1838e13fa546c491074d0a4e14982b30fea0aec3e18bfb05ea2a3440b82bd0f122e8434088ab0fba151c5fa4bfb85262a3440b82bd0f120aec3e182b30fea2e8434088ab102a17142e38537093212241d3855717e92e860598a02951b0a4c24a89670fba16d419f8a8d05761f0c0df82bd0f120a042e382f711c21e9c34080ad0c0609940b98a4d102207945d04be98bca17845f3c2510af129b6059876a858b19140b9429397ce14dc4068a6d102e2fa416282fb05fe1fd43d380b705261f0c5fcc1c7115e0a6a149c51b05262072162ca6d102e2f9c29b880d0fba2fd437d88f717ee1fd415b82b90f861e240e18261142a0b1440e4bf7839a281a5fac7dd09f20d84408851d15261f0a5f4c5c714da205c5f38537102a126424e84890f4e0e9c2ab87dd17d220441b08bf50df613e25fac8f717ea1f0c15b82bf0fea1e2405981cd05352fd647b81c3089a1e2415c87f517e702dc14d4be98a3a14645f487c294db2f9c536851d17e60f141b84bf3892a106a536c49517ce14dc3e18a6d0f120ae43fa81c705020a5434088ab17e3140c5f7c35d08352fae2ab83a694db12542e38a6d053a242a536c7c30fea071c24a8be70a6e2fac17f87a7015a106c14d835d14da1a025f5cbe706022fac296855c97db1bec331817297d712541e283c1084a04cc2764be797ce227c40b4be78b8a20345f387f5056e0bec15c87c30fba1e241628be9975a20725f3cbe91032171440a8293103a146c3e181c704de0a0414a889d0d46271441084c10b86178424c84890ae20e9a149cbe70f860afc28e82930f112f9e1378beb0f122f9c3d38bad05fe1f725f5c1c701660a6c340889d11561a8c27d85470fba0bfc48087a697d310fc408851d0a321f0c40e826f0b8612743d38be708821e225f3c2b90fea02dc0f28ba297cb09bc18b89f313892f8e5e48580914b17142e3855711492f8634388bf174923760f2856711ba0aba5efc88f1409229640a88a497bb276445d834a97b712542e34bd98a5617125ebc5310bc52f5613781729243248420f4bd392be0dc25e8c8bf0a1522e645c834c979f0c545e6c177068d2f2e1a4858917931b043524bc7868e24dc5914bc58bde2f0e35883789783074414c4bbf934a1c6a5dec281062e0ab25ddc5671486222a2f3c5e70fae14745654a9784de159c2cb81e5062e0d2c28486470d49179e56a8acd015e167c0f285e710662eec2848a97038e2e8c501857b115d2eee38288f714062a5a5dcc4ad02da13a25d1c1c70502293202bc1230252053402b86130c2d179e220887d10ce210c3bc817904de167c0f28bb90cb21a7c0fb8b6101de00dc2f385090e0a1a4415782b117562e8a2f3c55f0ace222c1a584c10bcd2ee60f2859f117e26b4285888b06ea290a5dbc5090a0e078c471c8e306f1056e0ad80e0976b191c3464bb386e2106a539c4e909da130c5394bb1890e12fc2744baf8b22175a29fc53f1525034e20184051141033e06980cf11652eb60e182650a8e28525d5c28b051a17ba5d4c0c114312e9e2db85a50b4e1b0a489c9130b7d15ce2b985e2974b167c0f285090abe2d4c155490f9362243c2c04ba3862a0c4c30b4ba18a3220725cfc8ab0e6216e25cec599096217525cdc543038e16e44688294971b150c5c64b998aa22a4a5cbc2cb013a18fe16482cb0a4a043c31f86c2972b1e9417987da920309bc480416f820e05bc091491d8b1216041f783e512392e4e190828915ca23fc4fd4b9183ae24ca5c7c7fb0a32201a4fbc54306c227da568c2890642276447f8ad0863b0c7c18e85f8971b16a413789ca8bcf0c242f34b7790be2dda5c5c84f06f621e25c4cb4d16d1) (ReplayFast.packedGroup 6 0x7345234bff8d7a2ff62368c6095772aec20d4b878bd61ab41b64969883e106c050835d12d12d1e18985f8847b08f411c850895fb06f40e8875f0bde1d6605482968eaf06f42f94685838e140a319c195031a01d2291c45b14ce2ff42f040f592822e62017c02f0f86314431980f50b360aec15b880d0fea0c5c140868514da1c9c29186870d3e2352342c0e901da2bf414b40f5904203d45ff880c81eb00bc3e18c510eb203d45a3881a852723dc61d40f5805e1f0c07a8281170d03d6409880f0eae0a4c40f802f0d0a18cc04087c301ea30f43b9873511ee30aa61ecc51030e00bc3e183470d42225c615c297170f0adc3fa4adb8ee60d1a07ac63301ea3142515c1bb18751dce18a877308ce31a2408c5a50a8216e23b9c5bb0b7e169c3b946858d0a1a9436086a1128218cc01787c3185614744088589070e13e2342c633005e1f0c628834d068a30ac15b80f106122b6c3fa86850e2d18ce01787c318a21d643198bff101a30f462188191456205c5c387f505022b8444e86a3138a31b44104a2b9886206461e84cd005e1f0c3ac8409145631b6521851b0a3a0df2621c02f0f8631442238c6c987b0a4c40f8bff101a206c62881870c661d5c40788131856244c26b8c5497ff00bc5ff46338c6631445c387f505022b8434088ab005e1f0c615851d140220425c3c02f056e1f0a319c02f0f8631443ac88170c66206c5158b478a3614741be88111486310a515c8210a47166c40b881b005e1f0c6288293103e203c40982bb056e20343fa83170502115440c8c3d0ed60a5c065867b086a120e4848b8688ab0a042cd85a301aa27ec3b586890d1602b4395873d136216ec51685d708aa0edc29184828c6728ac5a38632991b0c5c631ca2d0e6f1cdc46a4b47805e1f0c149881f057620343ab880f102609cc12f8b47191a318c3b94b478e6a23dc5a34c8d8b7216fc61885a708ea246a5a3c02f0f860adc3fa828118a2203c4098295052e00645a38a048c67314401787c30576203415b8293103e1fd4140818714561d5c40788130c66028405880a5083e118c64686a1068e0c4c2a182730b7e185c39a85ef11ee06f414a4c8d85020a4c40f8757101e204c44b872b183e16fc2d38c8b84e61dce2a48772945700bc3e18c510526207c0688a2b10360aec15b880d0fea0c541408bcf08961a7c35088170d0e225c39587270b16307a515cc51005e1f0c515817505762032515cc5101a200bc3e18c51056e1fd414086331456028405987a7122e205a644c543183532060f081dd116510e62318422805f00bc21c4c1f852e31042dd402f983e1fd401782b31019307e0178c510526207c3ab88130502307c40b8c890142107c2318543186e31c437986f704e20974343872f1902168c2db4c8985262fe440f4c1f805e307c4064c878d0e22fc157850b190b032c52f4c8381ca3052640c1e50b3e0abc4ec80d1065531fe2a1891298fb2d7c45b4c6598ca1a8263cc26f13892d7e39f8647135924be5d58616887324bc40e438583ee2494158402f867e31440f68293103e1d5c4078813005e207428c88110a8610e4189831516be1e9c227881b18f20e1263dc46b123531e662880e516cf1ac41604b5f84de05e4489890108da120435086a50e561b04618858907da246a21cc02f103a09bc149881f0a86314428c881100761d5c4078813087207dc5af8b61142e1fd455086a10d461a944a0872b0c6a1b042c483eb07da206c5438b67102e1ac43d381790e9203e405185f296cf0a4c40f8b178a862802358c0c3122d10e6137865d0d460d121c2c44d102d00be628826f03ca00bc408803b03ee196434388bf135a208432e86a30a0a1d641be859f0a12142c2af837710320e1418482b11806032c21c881a870b31441a6818716ce206a017c26f03ca167c6288293103e1d5c40788130702150c50a81c903720e14189802f0d1a1cc435882af144b16442dc46b183ca167c06680d5140a17bc01b86b103ee0de451243858526207c2a1826f03ca167c58b859113b21a2434689410c06191c36081f70a160e142c44b178526207c2a1826f03ca167c6288b17104200bc352868d0e620d2c60182b10b6e05b440d80d508c629c440c402f8526207c2a1826f03ca167c30188ab0c8e1b040fb84f90a161624017835d06ea0f841c84b17916e159c58b4c77916e159c2a18b1698b30a0435488f70d2231641a24c75838e31ce45788a498e3071c50a4c6f88ce16fa636c51d102131463c48c51057e1f0a635c94f0b7d31a623a8c3298cf22bc5034c658e56308a631c46718c3169c2dd4c5f88ea31762a485be98b716ec2dc83b708ce1af262cc2ab03de0a52268c59b0b460a0462c82ab03de0a5433d889d12121cbc2684c598b461a24345872b0e7a13462dd84d11459315e3508897114931463c482b918a21fd262ac58913fa27fc38b846708ea16943548c4898a709bc0f94c518526207c627c1c7189b22942a188ae9897167c0f289cd0706142a624c345069a2f3c18981891235311e2d1854304de16e446389c497cb09b40c4834c92530c5c5f2856704de24a2622c0a1122d310e22388189883028449e4c3f85360a54058875e987b028405689170f4d30ee30b85f90bde1d7c05282969873150c0e38a13142d30de2a18b4a93fb27f42df4953838e140c4a98b9e986b)) (q (ReplayFast.packedGroup 6 0xa6c68b89a28c9b26344b6464b924a2742310c8070a86285230ec2e7036608ac13c81c70fed10362388c9e870b071c40340e39002150c137836101c620141f5858905631c3c4a08a0081c7002466e814107920e9c29585e10982200c07185a119ee00ec06a8384831711c423d854304de062c37986fb0dee1a1c331871103ee2d0c2c48d2507e1062e238846b08f6150c137840d056233540fb86590cba1a1c38882a90b121604010814507e2159436880a70c9a062a206c1c906d633d2158c01f05621c5c2c483f10d9e1b34692860f0be62eac347803d0802033430e42b1803e1aa4348834b09f2103469283f10b121c3438886210bd6182c01e80ed05530ac42c682a88c430a340538621007a0514307864b0315349600f86cf0d9a183c2f98bab007a033415448f98b4623e45504d1d86d6140268cc73b0bad3436691827a931f166440140f185ce083c02d80f11a0908a66718b4a81e30b9c4c6820f00b604bc6868beb0a6e08a4078898e97870f2409e40f184aa21d41738d1d1012286405e879d1596348c5e184f1110e07940784bc38b3e29fa078c80915962f0c12a81f71a321a3432384f1110e14242b3844b111603c44414d1981de0ac25e1c2551a3207241c088430ef2196434388bf09e2221c0f2859f13b2142c1588bab01aa2f0a68cca151a31347610781c709e234744434d238612269268ec2d106123472690c68712122ef468fca330bb11356351871109aa0d2a68ec9d1124a2952686c20f00b60b9c6864d1b8d9a0fc2365c6b90d95263e3eb898f04ed346627888869a2f0284231814084f717fc5504277801228bc13d82769a2b20c467ec7f719fa30da689c7d918ee1f521bfc3910a320dfa688c26f0f81038e0b18947049601d404680e30205343e13787d29a1b06bc1184d0b8b46262a684c7d3100a33bc4174d07850227ea682c1af0455016e4c6805a9a0720bc221882497d715645f54d0184de285202dc05b12d931860eb8c6099e71f4c3e484430fa104be4c6812f19e625b267fc8b7100d33ee1258cfa99fb0a0466889d899f709e419e412f841e0b9c4908cfb083604bc16b4cfb841e0b9c1b883c5035e27c267cc2e7134933de4a9878699eb150c2814cf386de128420d4cf1815a05e44884cef98ae0d12603cc070b8933b62c585b899d70f5c30b85ef04de2d0a674c32114ed339e44b872b13460a5a672c0b50ebd263617381131319338e2b38ae899c3176412385d499bf14bc1684cdb88ea16fa66cc72305a12e0e0e281b70be51926324818a81e303c4159883281e31dec078885319b231b426087d7007609bc45e8b83177732cc5214b83910e0df42cf81e50866032c1c249e7888e21f244ac9e713c903c628c851d110e1f5c0f280f119b6196433d869f18a6280c0d981c310121fc444a881f06162eea44ac77b10d2286417088950e36083c16b82d102c617b44c9811707ee12fc272489585c228643bd88690e362e0c1078339066e264c16b889507ee33762f684ec977707942cf826f0512276434686470a12142c1ba8bbb10fa33743dd86b1088221d266ec179068503c628c888703ca336c32c8c53038e20240e187f1036609bc0fb869f014203c450c895d103d336e2cf8687117e1424285855f06ea2eec43e80d516a60ac266cc87d088e214a66bc9a913b133564f581f699a7113c4414c4b838e0a042cf81e5055e1a2434689410c06191c62584fe99a31a4437d4bbd8b362ef2640c59f03ca280c57c850a95bf12342e146df80461b7a255c0670955029e0538ade986709cc61946df96721b7a255c02d0955247659c891c8acb0f5c2b2492f803e24ba1afc35706bd148e1d28522985f0f5c6174ac387a22b0a5dfc02319012e562cf889291bb166c46e40cf8042033a539ca5b14e516762ce86fc970f0d5c5c34b8385ce2efa069c35b01a50b763d78b82859f0b7416741618e96058256fc28d15bd2dce5b98b94999f030c38945158fce0e9a015c02b0a290dfe016837e86fb00b41be4ccd831217e2497c037006624ba102c281016608141574ccb93f61a442ca491f923e1432322c6450529332633181f2998f0c2c3b54cc58aae1712661c30b068d330650d8724964f0d8c5934cb98a9632e265fc86d074d254e2a18952895715e41be83f709d613940cb84aa997b0bfc2ab85c891c7159c61e89430de61bdc1f788bf0e22304c471854704b2160265dc029005a10da4a1c547187a250c4cf4cb98e5616fa65bc72b0b790d7e1af836311412f2e0c383eb17952d462af8b50996b151c0e68a4e929f253c2de4cb38a261782600cc010afd32c62f185e102d6131a635c421083e0d742318c6a924324842104caf8a862e7e5cf8ca0995b247c2c04cab837617ca63bc5a318ed243e2a1890e9953250c27d4ca785ca0b4a1b9c3c506e5329641582690fd1328e41882690fdd32862a184fa969b166c5a686170966176264fc5430b46327a52cc59714b1327e2db85970ace24143944a7594ea327664d8871088a21ba64dc44b088221e253ac79514ea1e6211bc18906820b240d382371165145628a837c99331bdc27d4c978f9e1f4c21e87d0992b02dc05687949927168c50f47b18f620e9a648c4951765323e4ec89fb0f3531a61ef83dd0bc1318617c88ec98a3071c14380a50531310e60c841a987b151c0e684fa9857) (ReplayFast.packedGroup 6 0x1a433c43a780d20e9a4a3c069128d29460348a50932701a44c9497180d225c2478c06911e10cb6034832c80eb01a403a4d1780d2024c005496f8b3625bc3ec8d158b3621a4445496f8b3620d43ec8d1305fe1ef42cd896f0fb1344e2c685c50a6e044a686c5a10fd534260348093126534162cf88309a0713c43774cfb889e214a67bc5a110f9108e211850099d306f42a74ce5895a176a5e9cbd30835338e44e872f1845337622688509923112c4394c69889e1f4a5e1c51b0a321f2251aca3505292e9e24a8ba708352a8e2268aa287bb028405983dc974f257c6484b1389e21c72322c58d0c8a07e24b7c58d015a25bc4804ae9883e21ca537c58d147f2c4c1a648698b1616345cd486190fa221c4dd885290b321d43dd84a1091e2d6a424c4a3091a127c3d843dd883e21d21ecc4f1147e256a034cae914de01a44304145862e1d92034c14510d20f641ee806909ca212424a843f10b129be5748443109201a628e806890db2f0c1a5483985d2172a2cec3770b391ffe18583448f9b06f461d4793831208be139834c828b01a40a2822e8ecb0354536414580d20adc0a2412d825a08c2034c0690f990f3e22b8c8a828b31a4436831718d221b464487ff18d205b443685a3079e05142dd846314dd05162cd85a30e521cd434389090d5223dc39285d7138a281c453824504e605121e7c1870f2601a415f87cc828b006441c8765079e0d1c3938725012e0514459c1a51165296e2a18cec87d30fa42c448dd86ca13e2432c549090216fa42ec1a7157920a65df82ae8c9b339414d44d584de2c621edc2810747168c5cd427785062e6a12cc18104de315c1a642278e7a1352038c227053d01a613b87ff00d2218443283db10b901a61d1825904ee1ffc03880690572067c52d425984b22184432885d04ee1ffc1edc44505721e4a12cc3db07ba096413b87ff05721e4c1ec83dd09ca125c66e43a384ee0acc3ff4277974e20a41d1827705020f6c1ee843110ba193406a88dc99bb110442c4c7782da01425e1cbc90b0d2e9e137827716330c5c6774ae990ca2172554c1bf053529de1858b44946f00f430785f8945f09844e848eb818623aa4c6c1890c3d25b60f282a89287028450c48e3851233a2432c3db07ba10c23f3cb8318b51b7e16f85c48d3b1cac2dc468f838e07d2327c311068d193643284f10d3918ce140831714ed1886355825704ce185a30ec179141115de0e688b087470af43c9439d84c206fc10f42cf938a09e646389b084d70a3406682ae84b310c442e41d5838e2d2c45688a88227071c36b8b4a80e713c40ea8073022608be15d882882270b3c15d88310ace0bac4bf882f056e1fdc41188270eb6024c3ef822f084e13cc08983a9187a04044a186f304d609641f5890911c60ca4101422f85760bac4bf882d0a3a340a039c1d5045e0bac15b82790b9612942bb85cd067e01c403987ff067a074c4d287e684f309e4175807300e20e8c1ce85cd067e0cf44d2855c8aef13cc08943df84d20402089c2eb074e044c0d882d6845f09dc049822e859f09dc13cc2eb180e171c248896c84ef0f7c1ee85e110d908be0ea82eb045d092e61e81cd0dad08be60385c509e61572080c5470201075615b880910d2024c3f881d3987a06ae37d88f717ed04065748c3c81c711c44894095868a231c4ac409389e20102046c8071016150c02dcce309f5010632683a101e204bc1738009041e016c046827914c228bc117822b146e14dc1e081b303ae15dc0718309065a065404a81410142032402080930202201c405856709f6167c2d18aa90de50406501867b0d021a1c4558a550a0621cc1b0885081c7083c173805b001209e411581d70356193411783c1146e04bc12982cf0c6602540a081010191024e3ec87cf0faa1f042d1859709f60a0437986fb0dee1c6447b872f0b6e103c4a6408d8c9a0b9c004820f00b633e40718947011a075413b823102222f0a046c00919f20b9c02d80f10c9a02340718947025e1f3c3ea87c50e961f2c17380e30496095418483a9041e08640d185431a2609fc03b8093035e08c41e48141014218743e080bd0f06074c35086ff0e1e0d2c4478589030e05d430f87d30da229c41f8843f0fa1074e3e387cb12821cac27d84f9003a074c276864f0fa611c45d3461d868a0dce49b88a681c7083c682408d83da19341d480f1025e0b9c004820f00b6068c08d808d03ae08ac1188255163214dc1e483c114320b4416b80a1025602f467d8993020a01dc071878b105613b4225882e8317111c41240e38612038c27d86fb0dee1aa43318711069607cc1b98c0303150dce50a879a83172f540ba86de81c7038c3cd887309da2b5a071c1c9061207941a2869f0d421a8c352868712821cac32e86c113b20aa427c81f7167216241468021070e0d5c5c385fb03162e9a046c0f10012083c02d86210c3a0e1413781c7011a202c18b8c76811b0b9c004898d041e016c310838501e218740e3859f03ca04bc32681b304620f041e483730a6e07b41158b1904de0b4416b8309128e264c0a0808d19ba342407187fb07220dd42858705117e1aa4386834b09ba1622310c2e7041e016c0788621045e14dc686868e924b079414086cd8c8a314a347cd231a291886173800900b603c44d282550c420c244a38d1515421a8444b872b052a)))) (q (q (ReplayFast.packedGroup 6 0x35424fcc1e513f136a60e18ad911922aaa6d3c0b7114d26360bb898c9b4b232c52b4da38042008c1544da19a261efa281c3b70a05367e6cf87e297231f7c5c8829e9b3f024c3734d7b8c1e0dac01e4cd78d0e242466b401b85360a5427f84fb050a0a1c00d8d7a9b3b1b3417485590aae171c24683a687bf159c1ef4d9b8b2222c26ccc43d1059365e0178d95838e31ca6c9c2e90fb536461a3869f0d42242444b89a90529363e3a08d8d8d522d5a6c5c4490ff536261378a9c9b0f0c245554d8589de107c5cdc48d17352bd635488f715e9360e0df8961155536063fa8af1100535fe17087f09ae31fbc020c04114952e0e6b8880695eb2bd43accb83050e1d6257ac25b1ada0d1c57a834c9afb232c6494afb89462bea6bdc3b3170d35e642487b29aef09b42fc4d7589a60d1a68ccb970c9d1bf62b386fc8cbf1c342c04627803202ea2e7c58f0cbd14262e785088adb15b43138d189ae7343c54e4b4784c22d1a32fc65f0bb101fe03f86489ae313c449d4d6f812e02ea57ac26d15e935b60b8817d0bf12e0e5c1864c9a8b1fb4049871c979b0c6c5e64d399a561fa2326c64d052934d643e8af1103d34be09786ee9a57024c3894d0392122bc25d0c36112822e8267bc237068933360e388b498e72d5c5cbc93711512d1e1a2869f0d42242444b89a911c12c3e3f58af781261c22548c26115ed263e2d7828306220b2c34b86930d2a227434f873b052a096c1a38323170633320a5c14b172d22b643b859910dd12ee42a8599109903f6009898f1015004e00982bd115a12ec15e88ad05761e0c07e86d9989e1e7207ec0fd0db222b415d878314ca305428985e3069e171429b8c7281fb22b407e46d9915a1b62434c59b11151b6615e8d648b1b05ac19d42a7861600ba009c8ad00260a9c15f84bb8b3e1e6a153c51b00250486189825f068903f62d087968027004c28f8d5d1a06004c07e858d054e1f5c3e4854314b61cd439788f70dee0a5c27c80a106ba0d8421087ce81fb21a454886d9084e0a9c3e481210fa613042f085710a262cb4219849901fa29c2090c74b0f8e17342c5858d07d62d1c017830b161e33dc17f87a103022d1434f86a10d4e1a4c44b89410dda0b2c1648297052a2c9c04c810d020e04840d385fb0976137a67bcc071ad61712587c58d1a461efc14a8269161d2d1e5a38d2305d2301c49585c48db3131436c4b478b1a0a543408b0f115609a427d87bf0a6e1b3617485c4854f09bc67782a70d9929be3d08d390f7d1b6628785e08c8b35ac3f640138a3234ac68281c70b1a0a5434086c107021b64366826f00461914009826f038e2ce453746cd8b1a071c36648699a6a25bc5a38d2f09de21a42c681c70db20a541b086811a8a22ac27d85370b862b7c6a84b478a3225ba434c86919ed2cd65c18b4694df09bc32286d90b1a0a5444e86a30d021b0430188ad14de2a8403f8147166a28da6b5c557074d2eee2608bba9ad3112441246d98b1a1b626b3cd67087a11244264d6790de110c425423782ee08da5f4c26f17d1340e6818a298b3628a2681c59b1a05289e2cd8a269acb166c3cf4d638a3614741be4d6183022c126afc8311abb13c44994d5b8d522a82699cd330e6935660558b829aaf03c438a4d558ab212942e54d53962622026a8c49f074d2166204884910b1353e1b783a69a9b127c6a5c48d197d352624989788fcf30c43f3490b825e002a099c4c1092a242c2e384e9026603126a3c12f0e3512ae25580749a8b16844374d43889a21d26a0c8550a3a1f6269fc871093a1eca69ec885093a1ef269dc5c70aae12445aa4d39892224ae2ab8b2c8873028421c48ad925622b428e851b089a167c428492b915a24ac28d8d269a6f12441d34d3391ee2382634c995022523ee1348b80915b24ac45687cf0b3e1f542268bc2915b039414882c1125616344568d2715c2071c34088ab09f614dc2a3854318d122b60728291058224ac28c8869067e22b401d844d10ea22940e386810c8a22ac13284fb11f61fa2693c59f10e5343611f891a92570394693892b1a1a34ae2cf87d49a1b16346868d298a86044a686c92b01ca0a442c682c1038e0a5434088ab150a13ec29b8c698b3e221c68687ee9737127c583496f8b3e34aa456c58d038e0a544568d36925734cc28c892b0fae1f245e9849518d124ae0e38b9b0a3234a44b780e50522163414a86810c0622ac69b844f02e6099416084fb0a6e3054289892b110634343f64d3790a6209454284fb11f61f8a686c2f50b892e6e28c80e50b1616346978d3500762e6c0e38d350522163414a86450d02099445582c119ee343427d88fb85ea23ea69ac5a10fa134ce2c6854319da1cd447b8297014231aa698c851088e21ea587c681113a1b043518587161e0d12697c5a1109934b62468bd29a57168443d4d278b3e16846934d29867e0394148859f0b420b04693c51b0a3a0df460a887a9a4b0bfc48a4d23839a071c3df4b8b88c6137a56dc79315b62e020b4c84f171605a225dc6eb097505a60b4895a9a2b113c4124d1381261ba24b7c59b1a2616342cd896f0fe62c543ec4a2b839628aa4b7c59b12de344e2cf851b111125be2cd87d912de345417a8d12943f162c50f489181261bba034c0691121024e0348092808301a40204beb80d22faa078c06901e104be034812e8cf3) (q (ReplayFast.packedGroup 6 0xc343e88d0b0e8223dc34882b90e961f1c3e08281052a2ef431988a7034a0364313430d817e1f5c2d1841f08c60ae43e0810300cb1ca42dd40478062011c03283170cd20c9c4dd41ef84c204be1a6810f99721a82032c04700620c5c0328669021e1a7c4848d0b06b5043e018804700a60c5c03286690b46046c555812f005e0c341a28bcd04da0ae4144831710061d4c3fe8d810962185c3a084150c72199c348869903ba269c16482cb01b2043a097c2b9025e1f6a032c053008e0c5c05f841f0942123c15c8aef18f21a7c11384ef100d011e18b8031008e315c5a2833d0f75011e18b806500a6046c018840901ca0a04023869f0d421a1c44b8da3177a18cc0ee81ef05020a5445381c51add07be42185a31461011e140811b15560cf43bc886710fa011c258802f1a6a16bc20a830d0c9e0d145e6874103ba07bc0c488f70d221a6414d861b00c22ef416482cb012e18f4335810f821e0e64103433d868a13441a340479a8e011a032c31700a600c4032833d005e16bc081867b11490cf665d890a80cb0a04023869f0d42040c44b85a311c21fc2023caab068a0d1c26887f08087356c39a40318062014c02187d1077612c418b874b0f8e1f2c2fe87a103022d14660869f0d421a9c3438909112e1bb45de898b0bb6036406d85ab0b5a091450388a7034a00642f981610d7a11dc1f384de808717f415c87a100861f02018c06500a60cf415c88030ea61fe43fe84b1062e17f41c687a50d3e1a9435381810d0e242437689a91316176c15582ad0b5616b42b5826f03ba036406d8ac309be11dc61786bd0be6011c018433d80ca014c2fe831712b61ed42588a4b0679045e168811705ad019615c80530bfa019418b838d0d3e089c5c1438d968a1e92113c68719ae28cc4b64103862e3482032c053044e174c021c31703020d1c34f86a10d0e225c5de88a70196028421b8435083e108422d84c900ca057c081838d0085174e2fe833d93821ee2194c68712120ab45198a2c864f06046be412f825e24ea0dbc0670679014e0298ae300a60a0441581b71066168c51d87a913c20c8440687c508e2342441987df1a6616ea0dbc0531056366402989e10f8a1d740db85d3137e20c40f284ad05721fdc193898f0a190c9e25682810e0a1a4451c82ae836f109c029882b13c20c24190880d0f8a0c9c194875d036e1d6c411882703ca159c22489050e1a30342c38b4f05d226944994c0d8ace0fbc1f285f9181a1acc5908379185124162b3890498fb1a2451c8726968f20c428c8d68963314246dd49e180a62784571c2b90fed10ce2b384331371286e33d8a0293c3014c4f087c5095a12c44168509143636e44184a1b889220aa4f0c0530f8a1d746dd81b7937e20c2029c1b70f9e0c5c02981811b6a0eea4c7c3750861134e394873512121aa46ba8a2c80a706dc02983bb09a612b425883171436363c3e84695985e30342eb4053836e014c1ddc2b90f81014e0db83170f9e1d2c3e387cb0d2a1f544f081770312325c22484d909ba1f244c786890d0e1a2c4a0869f0e7a22342ed8ae30ad615141b283bb0c2a1404308801500a52b8e2ed85d90b5a30ba4f0c1b70d2a1f543e78317192e11243e48a1b131d26f634f8346931f27845de4695836e1f3c18b874b0f96159c2ed87410e7e1aa43488647177a18cc06581e9068e263435b843d0d2a0de460948ff87fa100406e46958a0a0e041be843719e506de0db88ff0d2a0c5c4adcc57168923fe47f84b1095a0c5c0c08db512b60ae418b8807100634441a5869f133a362a4adc3170a1123fe47f826f16321a5247fca4b11fe0c5c0c0826f06961a7c3438909135210f415680cb0572256c40148ff862e06041408a971b2207bc660411782c6045a0dbc1b70f6623fc4c789bb85721e92284c50918fa16444ec498f895a12c43da82270f7211244de48ff836e1ecc47f843d0f6923fe3d98a4b0f7211241ec87ac8d2b0ae44004433920e2e5206fc0df086519a615c8808882b16bc47188ff0bb106de18b81b7082a00bc2d78d8d0e82176457884ad10de36c45ab4415836e0ae44008281062e2b8c69c435b8572200a0dbc1b7082a0c5c15c835b0a122e0a1adc2b906b62e0a284c68b0e7a1a3432381e50a1222da1adc3170a0a27644d685910e021cf467f41b7882a12c425984af07aa0c5c0728281137600bc2d78c590e82175c0db8da3134e16541ad84010c5a263a0dbc5af062e0a0457186890d0e225c34a869f119a281c16582c904b602ac0db85290cd12c3e04e8abc93770c5c1408ae309622c3c2568b4713760c5c1408ae30892367a6c7ca3917792d1e113831705022b8c6b8422784de0c5c52a85670d16089a20ac415168e00ba5afc2fd05fe1f6a5a3c3170b5e363c2ec495b900e256c6c54415882a0ae45c18a4b862e159c5af85da882b0c5c5a38415087a2c3a20ac317168e112420a83171b76024c525809308921b9a20acd230fc636b43f7895b01961c9c344868b0e7a1052525c519149536ee52a85670d161cf42ed44159282225c4d48415053136e64dd88249b6f07944714089975e0aaa018c031011136d605b8db386e60d1a6d8c69f0d0e28e44d34daf8b5e29a668f89a6933b2424343837b133a032c5344dad94aa1a2444b89411406105620a84fe9b570dec4f08a69855a29a44d44d51891a) (ReplayFast.packedGroup 6 0x105c14d42b18eba151c158475d84d2235a37cc47b0d551bae1bc85068dab11ac2dd46c58ace243a02dc1c30a8e016a35dc9a1043d05a61728d7e826f173419f8409010604dc40281690d330adc3e944b38306185a1c6c38d0d8505a609b8047110204dc2e6833f00621e64220844d02d221e2116c2890296269a108c1b1045904de2e6833f096501a609b849100d22fac10882308c9b024c362464b81261c5231ec10d03d612e435d86568c73014c5b486310b222d32319cda10f4118c65d58b688c5b003460845f586ae1402259c44b0965140e02384f10f3512ce018879908921e3c28e8783008e14643cd4407880e1e1222ec30906221e241728ca70b8a171c603845d19be0e9a257c559160d020e0188083105e29ec3c5438d819a17ea041c083071a00c43ca887110ea0c5c63288d4873311fc6d24083862e0e340188083089600c404180b31106168c453867b113a2424351872f0bae0d142bd89b081071e443c687430f321e742d1847114ae1ca439a868712121aa447b85d90966229c0418a06871b0e3443880310f2a17d4257802f0a060e643d9450390e20c443ca818702360bfc6528502895f0ba417587e9194a12bc3d945f5871a21c401885f50f6618b41cc802e8c5b1ecc43887950c5a0c2466c87e9194a12ba316c7b3015a0dcc5a245f582360e3443880310f2a061c2fa802f161619522fac5f5071a34aa313c6af06d9140e28181ed0ca917d6018838d0f2a1fa443888fb0d42225c34f8687177a177607588a68a0733bc3e744af839a33c21c6c31700620e343cc877110be140c257881b16462f1c2d782830cf6060c0ba869312120b2c0f885d908b2187c3758ac48a071edc5758db4895f02cc6a28373111910be2ab821304590e362258317006210bc3c4838d073332546b0438d895e06f41c6839911990e363a1878d0f2202e405585f50be618c41c6874115ca0c8c0f880dd0bf206241398c08871b0a0c1c644af91520e661cc867a885f00c43a1878d0f2210bc3c08c95030211cc5a2869f0d42242432088970daa04a414d8297002a16442c98285050e26a42eb84190bf612bc2b183b50d8510be0188503085d0e666818398885f00c43c2842f0bba1e24446869f12122b941cc45dd8062177421787808bbb1e142da8621037e17743c14621911a18063508897140d177603987148a0716d46ab43b18762140a018c0310bba03c60188835057e1f64442886b108a1df414080f10e6a1aa447b8c59179e237c184831306161fcc41086010f7a0604268460199f21bba078c0f10062222c41a88850c42186c23c86010f791886140886b108a1df4408861b08ea119c2fe86a1112e237a2fecbcf0bf9186e2a185be8c0300c40788601017e24f44458955104234bc3f946018062177401880f1111621dc442847110d621143be86010d42225c3958ce7140e16ec2df80b9015616942d38ce88c0300c443b8885089220d4078888b10d621143be86010e6a23dc50388a70156189c6a04601910a20d43be884510d611c42dd85a70c361fcc2d28955104216fc1408621076622443de80b70c01189e5e78be5166a3162310cbcf1916312230dcbcf08e216fc40885550bfb188462445d18ba21fca041c0190e4e025c041409b81361c62078c03101e2177615c880a8ba7215428c88888ba3269437740f18062221407882bf0fb220d413785fd151a1ef229fc30b19dd03c601882bf01e10e764a48a0681e321dc41a8281110a1f641ce80f10f7a09bc54b40f1906a16d413780f119dd0e763ec8835110a1fcc14088e1113a1a8c34088ab0cea180c130886b0efa30d43c9888d0a8e2f3c09081dd00c20c2c29f839d0cd608222b6c1e518a5142601c8bbe8473192c4ec4083868a0d1c3928083047222ca268c6a911ee0d343ac8d7681e30c2c41080f10ddd10b62d183170d0e24242688727085a28b20d2c5a305020c5c2b684d10cf61ca450388a71362295c00c80ab08d6153c0d285950d2218ca268c2810e3113261a283470242020c0b88432894316bc5948a9d0e8209cc12f86a911ee1a641a38297170a02dc324448f8cf61ca460f447784e610ce30b85f915fa1932217c1811b6910561408a3a87cf20ac17582ff005e329454e438d8d5223dc34c838c80630afc01843d58a8e0fac54043998b5e0a0418b86870d2624245de82cb0646176404e84590c590e362d7864f19ee22a2113c0b91781014e1eb83d50bb5011e18b8046806300c4417805305722012029c7d3062e343c67740478a12292a018c05300621f14023883305721fdc1408227083e118c0e38a3486b7150c2db86f90d090cf64d189d8844f20cc05f822708f21ea2113c0a114a5011e0188ae3006235740188047067a0a0441687c5106207941ad80a11406320433d8687044e10bc157435b80621f1441881e500a6011c19e8281105a10841ae81c709fe1bcc34388bf044e0abc21789dc867b1f146ae882d086620c2113c8bf0e321744449404780a600c43e282b90fee011c1848321101a089c050893309e206c441882d9190217744c74227883e123424f8b78808f00c43e282b90fee011c050893309e220c41138a1a808f00c43e2804700a50c3634389091a3e1c9a023c2b90fee2c646c288308063011c18b80310fae0c3419387a0861b011c18b80310fae014c20480e50236))) (q (q (ReplayFast.packedGroup 6 0x8bc40484850a36221a242c3170166210c3bc856705021a5424284410bb61d0439f844d11ee1a44323829917820ab460981bd019a2f12242c5ad0b56163c14085670166219c4218779026e1334256844110fa2b2c1c0869b0cf61a7c36986f30e1a0a6436584c90a8a13dc35c848508311b2e27c85810afe0d9413986ca8d371a1c37e8ac105591a5614088b70e821cfc3488647055a27ec60980cb14be21f2117c22f0c4512ce0ba84b2845f047c2a185a313621ca439a89090d5223dc59983170bae28b41a3856b095a05d44fb822f0c7a1fec4ce8af28c7b0a04570422f8eea2104403869b15c207440de875f187608b41174623808e04dc26682bf0f3a1d0c3c887870b46150c18b8281136228ec0a4447d816e0c9436d8741116e16442c785ab0b5a0a5c44e86a3068a0d1c139825f02e2246c1b2847d08310c9635488f70991047e2b385430b4626c43948909062e175a08ec2b7008d016e2a18269059d011e02d8137008e047408f87c1064a227435180e50b6a10242e7802f165e2c440b6895b0f41173e44a80710afb1e843df8d2304d233c2192cb230d3600bc0388d2284530a2418885af13d21a7c34389090e32269c06585ce823f04dc023805b023e00bc18885af023a13342048289045227a434f86870d26242438388e313f626ac1658b2903e217640d4863c845303942da87a10caa127463b417f916e241c44c411f912a01c417285c50b8e301c244890e823b016c09b80470f060c5c3e587c70e9613340bf802f05721f0425087d50a321f241b082290f7e04744a987a0823b0a242d783171b6a02dc0be8171119a19ec340889d0d26242435182cb03e2175c4e2810d023a047c34a857b0afa188a114c1cd15b22324446417f912a1e8415c87c1050202dc14b889d0d4601c444687be80e30ba436689490aae171c2448b2c80b701c46cb804700e2263c1928519026e2254148826f00b60e1467887b880b704dc44a805b04de071c1148cf10a6e1b343d1405b84de016a038c047026e0c944c780e507021024038802f0a3222cc18885af04de36241a2877510821a7c35186a505121a1c349865d0d8205fc4d582cb11c6269c5b08b1d03522c3a459c3110c33151c58d8aaa80e3225430c85c70b8a301c244898b1166243c08b80c700e1263e0238137064a14641c0898f005e36540178519070227044d0498f912a263c4ee89e10f461ee4366826f0a6e08a24f0c1c7016e0a6c44e86a30d021b04455860304de285c4888b3904b6007c0be8d6d0c1e2dfc01e49dd84c2277402d87b893bb06fc05b829b113a1a8c13089c4938336244ddc2b90f3526866c48b8e931f225430c85c70b8a301c2448d6b121d262e10c890f8aba14bc08b461985ca0ba468887db00b62e3a192c90f026e011c30c8325038e1a6c44e86a304de2d5c678802f112a1eb24adc49d00a1254e24e8ac68ec336243dc4619921e18643fd463197d61f8a30cc26f0ec220dc1928137008e133418b89c50d3e1a8435186a50d0e1a4c48486410cba1b045b08631005e16bc144870711c6269c2ec89fb0596077406684590c3118c61378761106e211c26682e5112a171c2e287ad08c614dc0bc80af0b1204a403e83af0c62346a47cc5c711f217124a4c499182d243e2268324921b29543b388a4921712241d3432589aa0c92482c361073923e62ab84890f61117644a8780864b011c22e82b91a220c943fd48b38fb622cc3664895893a261a192c9c511920c5c3fe87530ff204dc192802f112a070c479c7db0d9a0ba4459c5590aae171c2448aee912b279456c85370d9a1f6a22ec1370e861e343c887870f1e117444a83250f11225617285c50b8e301c24483a71b52155c3c24669861a19ea302c7fb0acb111c4014399887e1e5a116c17516c9011e11680470fae0e6418b826f068a1134429869f12121a1c2208dab10f90e6611687d70f3a13541cc43e384de33ba1ccc22d0cd10c9614485af04de0d1434f86a10d4a1a1c349890912821b0458e88e313be269c16482cb0bae17640ee832508b202741cc85450a8e0cba1ccc9e50b1207241f683e30ac908b6023822d188e0c5c28283990f961d2c2d185430b721ca439a86870d26242435485d7068a0d1c2b5826904e605d403086570c6600bc47182890b270b240d481ea882f0d5c27c43bb912a2f52116c5a307761f2c137822c877704dc2668c470e961e0c18b83bb082e308c0a4c5a30e521cd448486a90bae28b41a283470ad605241398648882f168c05b847f147623cc6d28ce70b260a1414387350e5e05f40b886a111ee18141a2829b0832097c00e8160834b150c0e38953082e291a023c905008e1f5445987c10f961f1c3a585a3062e069445b87410e7623dc39588a7081e16ea459c7cb0f8e1d2c2d182b90f060c5c45b87410e761aa439585a316e20c5c4e28121068e16ec618827302ea31ea023c04711f111ae1198231041a09fa116cb33121a2ce2023c5a30572011c3cd88b3062e2104431826f0b462714167869f0d4215242a586870d261cac3f785bb08d6242c116802e921701043dc49058fae011c44348f98b4609bc023877510c6210440383170502316455088f9059e1cd435085630a9216ec44b846b140e0a5c6ac86bc873305e41cc48b39202224e46388f289430a0c18884a09123345c3dd4417915e) (ReplayFast.packedGroup 6 0x2b46d9407380a601cc01783110b5e0a0c454867b0d0e27ec186887c80e71dec2d587bb00e6002a2d5c317065112c6158813710a6014c0418cd3038e014c1378bd519e2196c3dd8941092e2aea09bc1371976014c072848395623052215c95904ce1cd42fc88f7187d04de25882b100a604dc215884d109e0c5c2414137899a04dc4238837109a163e18b8454826f111c3e88a1b026d13560de81d102f202b41a386a1112e1cac14b89b118622ff4143854e8907004c24144b187b60ac2194c179015a25841a342b180a6039419482b1182a2ab41be43c792121a1c6d743298562214c4f38052864f0f1c20e42cf84c222e2158c08300a6039462382b1182a0b3c6b187c10fa60c5c19384d50f410b3e2c782b70a861d4c3fc87fd0ff626c41678c1b062e166c394872f04be0ca437b84b317560d8c27c42b1988e020c0298a1b056212c415b85088963173451387d30fa212c464642b18562163e3e08543183605e426c450990061114402450382f21e8226cc6b10f411356061892084f3150c13c8900890b10ac42784451099120e2588c628857113c2238878865f031420f408380a6173419f832f0026020c02384cd0ed2215c41d8875062e1154437842b114e281c05280b1037a17cc2a182cf1836097c116442b8026120a197c32f056e0eca1d4c2b710010cbe4e48875188e1f3a0bfc5cd139222b208fc26d0cd103c60d4823f065d01c60508c0a80a705fc15f850302fe10ac1d4811f0026173419f80f109aa1f5c24a8317090a01c401785af084a028405f80ff114e2c143d084e90cf6014c256890919c11096605842512be24ac44f44c98b5e0c5c0098a071a3219ec0b68b58890b1efc6918620829300d4284411f8a0605fc21583a90026173419f80f10292146c266811f09090526281817f08560ea400985cd067e03c426684c90f961d2c3e385431362052439a44c987b60ea208fc013023d0ea615f85cd067e166c018822f101212543e084c9100e14642d5826f062e173419f80310ffa1fe44e2869f0d4a28e434386931212022436088f3163a1fd414485af11c60b2c16485d903ba12b422c820709d21394335819b07360ea41fc44c992521f02117c4c9143608ba264cc470f8110ae0bf84c90855134e49b87588993004c02384d5091f0afc3e7442d9a561eca215c50307672724400417f8a0610b43ce83b30f061e1c0bf851b0f3505fe18b817f0f32123c3cb831713721d0439f86910c8e1c9c2158c12891f30541ba856718261c1438086910e7a1c9c51985da82ff004c0238795062e12542e381030f2e14743c783df02fe1e142d782e90f11040e6b18c1480cb168c2c7810308c60192216c7870026011c3ca84c90502168c21687970206123a216c3170f0e004c21684d30d3e295c26c83468b1f168c009841f0142163a264c01309910ece3c3863f0f3a2b240f68a6514961e6400980470f2a1e443c687430f3625a4251878115ea1bec3828717169613fc1d9818104de159c52c891117d2077c05480b5170d25a6009804712d21e52525c013008e1e5424a896983da29944b4463f8f0e07b4532863e8c97192c3c44a3b8b7e162423183e109c9255e0e1854712ae2aaa281c2b9056e1e0c38a85cd1aca140a51cc54703861a8435186a51282197436084fd03f20e1c2c44a1b8b2e047a31fc5a3195d0ede1db863e93f30094011850a93ef0a244f98b40901f05e44808b6d069914d640785af167913d629a81b109e9278617e85ca93bb166c3438909175e27ea1ddc1c3077527262cd804693832234329c6a10b27225c5fb456b8b220ab2029c6870d2624246d180531ada194c59482890b5e164c471408992121a1c2b581e1011126de17582e90f4509ee0e3827a8b33007c2cc44558eca11524cecb81184d0c36009830c8207004c081498f9b4626da4c5c3171109256e0098cc08dfb004c62c462d8b2e1bf22ccc0790c5910b62cc842c8ed7004c3b5406985fe01a24a9c5a113f1241e1e48a6e8ecb16843b248dd8026331a102c0130409236e0098a6c91930bfc6aa442f85d210ba393c0130e4d1c960098724878f0f1c1b848b385ca364a44cc54511b91b6e05586d3850e0a5a365c5810b0e0eb41f8469b84e619a60be834c894314dc2c0447d97560ab222ec18304e60d2a04ac269012901fe00f807e845318cc3e1411d839a1faa023c047023a08a428e851b10a10ff653e879a84531134023851b028b0afc3cd41378a3621ea08ec137023a08a4023845d07fa02cc0a28567062e0a04453867b1212339434d4145826e011c1fe851d02891176114811d089a04dc02383fd857e13343a1878d0f22128418b802f08fa1172114c22907f9188e226878687fb011c158c2b7045d08a608e8623026e011c1fe851d1ac60adc4e487fb0ace0ac43ed88f3005e08a43d2849d16be32f44a48aee87fb011c09b866907fa141415b8567062e1b2c2c885af13f600bc34388f30d3e2232365c31719fe332c39f82890d8200bc3ae88f28d2b14b427a4669856e200a311c0470b5b0afc15b87868b57236c3c74145828a21322c7c3170cd2229a207c40f114d13de6428c128993168c2a189b10e52242459987350e861e340a444858b46150c4d8872912122ccc39a87751082052618b83250291120e33d8897090631f2117c51b100d047608e80470c46)) (q (ReplayFast.packedGroup 6 0x4da046c3a709e6002a039c0e50189019603987d280b7020c28c805a80c31a7c35186a50d0e24244ee80890cba1b044fd856316c20a2c4d4828d0be612d425b85f90d7a15141f4405b80b6311c50d87d4808f020c28e808300c20254023808d00a6019401783110b5e235434f86a11212225c594811d00261764256843106f623643ea411d87b2201a032c05301060ba417583d9023a01942be411d9166201c47d8bc90ace1d72046c08d008f020c04a806100a603942e682e5005e0c442d7804711aa1a7c3438909182a0dec5148a6881fb27244794047808e0184172802f010614646b98880812b01840238053012a142407e8445062e0a4c15882ff023903f643c831701aa03f43b3872681fb281c45381cd015a1fb417f87b6812b0adc030804700a603f4284808d00e6014c0c38095005e2c2432740fd81060184023805305ca0bec17e802f062e03f432a84bb0fd627dc28c887a81fb05fc3e94095830e0ba417584450129019617482eb00c902563f588370f690236030804700a61f4c40281c71a1e31cc678802f05d61eda039c4450fa10186041851d0106014c28c806104f21f5c443826f038e2a546c48cf10fe200bc17387ba80c3011c19f808300a614641c08061005e01cc04682f900b608bc4ac888119462e02046c9a10f8101ce1888aeb068e256402d40618b9a018408d82e3125620243e08d1103860232030caeb062e0d1c350872b1846016e3eb8929110d011e041851d008e020c030851900a6016c039802f012a0bfc07e8503115903f613781c719e21d8204ac22f09921fba039c2e905d6173c032cd2304de33c44db83df0f71011e04180610a32016c009804700a60cfc43983e707be1ecc3f483b705d200ba030c06100b603f412d8073039a1fc40de81d1062e210c43381ed00a6004c148833f0b560c3401781f1060901862d180fd00a6016c0098291099a0cfc1428065005e0c0c18b8283029e1b8c10c834508ba097c4fa80950e5219ac34389d300c1025614185a30026150c4fa87290d26242418c88b080cb004c1428317012a0192142c5a3166624dc39d4065850a0b9c186806508a90a163f0858f00ca1faa12dc08300a6016c1c0827910ce210c3bc87d7038e09bc6398cf1005e1eec17387f10a8e1c845508b7504b60c6c30b861f0da20a1437d87170d0a16241d5899c850b071c47b866318a20a540e082850bdd09e6029801305220cfc2d18279005e0c0c188828304320f6c3e5874b0a86053c4fa86e3068a1174394825f0c2e1a4c48488b10cce0c664d585d7037a2d7213cc3db0f961d2c3e382790f420b9c3df8319012909e62d189f50e6a23dc354817906520d34607831b08ed03f602d8013008e21d402d80530b4627d42a187290e6a1a1c47b83170e4e306c07388a680b709e4041805b0a320ecc403849500a603942b3886903da040c401831701fa2774017870d0eba22ca434c0830702014c3e089a1005e0ba417588b30f4a1d745e4880e876709e4041805b0a32125415b82e505f600bc18b83b290c305e438f43b3845e1fbc3ea8bef12ad08be6c48b6d1539016e13c805b045e2022183c29d083d016e183805b005e16bc188805301060e042e683b30fe20be43dd8b110d3e2424594851d0fae21a413785d90c3a12b443043b3810614741d949598b5e257a1d9c5af06220ecc4ac896184de257c1a249598f420be43df43b38b5e014c4af8b10860f016c19f82190d620c1a02dc2e307661cdc02d87ba8767014c0bc83b3191205a21d9c08304d20d3435286c10d421cac4ac875d0ace29fa13cc08304f200bc1d9896105f627243f4851904d22a744394961876609e4017831100a625844e488750f660be404a87e892c316bc4e48b1110ea257e35089378e5627d213cc27905ca0eca495c7370f4a0b9c3ed473785c60b843d1427984f20ecc17189c90f6509e604180530a3a272443a82790f9d1a2e01d83dc8cab0c4439b44c9862207345cb888c8527200c18687b481fb173407e84c9051227ec14944c98b5e1a1c345869f0e7a17645dc864e8527216c41e876d100621ec1db8b29153a132432a874104e6097c0e881bd02ea0a4a479c92910e51446288851e8f5f1134400408380a6020c07287ae82ff21e43db87ed04c21872041c08302fe014a39bc73715e123a60e38b0311b122b65828d1901421094691417f890a2e9c0bf4891888e1ed225dc7d10f422c4406a869f0d0e269a0bfc17f0b9a12ec023884a87bb09844f58a7882ff05fc1ee4837815a2a423d7cc15155e0df22a0c38709fd0f7602383dc887710ec481846089ab119c215c5550a821b0a194c4d506510c6618c831b12b2073439a842b0d5223dc1a68c3f045918fe37b8c42859f070c167445985c223a20a7c3b70506004c2d1869f1462053a22ac7ab0f5e11543da43b782f202b4582414f85060c4400985a30d3e1a843498909112e1cac1658a2d119a26c44aa814f08b202941db46218fc6111c3f544b182f226f21eec44710dd04de4e487ce8107014c09b808319a6214a158c3170c022352041c13709621f5c158808300a601cc0e881bd0c4200bc188884310ce004c18687bb03e3125c32a818307ba19ec34389090e4e07c450243dd87ba2332310c137056212c43eb8073039a1fc402983170b55176e056876a8b571dec448830d82f2) (ReplayFast.packedGroup 6 0xc4659b87a3180e23e2032c06506220cfc072851b05810ede63682c086230cfc0728311062f1474160431195460df45218b008467151c1dd406580ca08cc566428d84de01f40f289d912da2e5466a828d051603442b4803719d508ce03e82b70466207c1448acf0fae13045218375076e32cc443423388120c6c5674065888208cc20480650f6a2a9c18d826f005e03f62a189d480cb08cc032807d089603f408ec44d0a32213a07ec1ed107e217c3b88d0f11020d140f2869f0d421a8c343872b0cba2764618811d01fa2d0c146828b11410196119807d062e09bc1a2869f0d421a1c338872b023a03f403285a913e9019641e885b18621ae4308876f0eda00bc0328af701c61fac4c9854b00ee16e467680150b220aac18882ac862f08cc204831b062e00ba1dbc9d9176a249a18bc5a900fa2582119c233056e1e82119c23300fa0edc01782b70e961f1c3e582890c120c5a1dbc07d056e18cc1d9c2690a960d1434f86a10d0e1cac194ca2513f508ce225844d06520b8c17c802f13ae08ca194c40906521a6418d84c1148600bc5e185a906fa0e3c27584e5195e04d459d4329856e1f4218dc9910982290c19c83370bc200b428984aa8633232c2dc40a7868e0d140ba80a6862f01f434f8729068a1b8c053431181a23432053c11d01fa30ca03ec047014e2ad402380a70616208419f807d11160c240728311058207b42268d4086230b942e38c070b8a122466f8cbe814f1104053430589320c0e2ac85c2814f0cfc053829105bb0394225844d058214746b1884d1486213a158c5b10e310a4e1fb84ec850b0c2c40d40a78882029a13cc5e30b8e299c136cc0704b7171429583a6849f14cc1278578814f0c2c0534217838607ca109c7bb0936220a053c07d06121024072844b005e029c40189911009029e10b80a7042629d2053c2e5014d085e43e89911105084e43e82e5180e17142e382d10a5e242a0a7c4730245029e16885e50bc6301c2628533074d01f6053804700fa202c422886b0efa0c4c18a814e83ff03f44504137842615e2053c0a7062a0c4c09b844b0c7a217c41f8771113a1a8c3978c31023a03f461985f716ed04de03e8ab7014f029c2c58591099a01f4184804706260c5412d863d0cf6227434386a30e5e274c08e8441026e07c44c8885a83e3169c2d281f0814f01f41848313062a029a0a7c63d113a1a8c39781fe814f13344c882171862047407e85b90882011c0a781371006216c0538c8b0c7a060c33e40a790b6029a12dc99115e5092600484410e11085e39a88f7088218f440142039732070c66486fa83ff03f4618811d03e3246c61985f680fb01f415341e9888221fa03ec30900fa07a4225885e83d3011c43589910882216a0e7c2d30bca04be22f8922814f20f43b6891a80fb011c03e8179030e029c1848441025d05fe22386e6825f1cdc2e8873703d2269438489a513221c72071c5e305a206c410b40158442087c00a8054814f01f41a08309062611040238179030e060c0ba814f045a12cc0a7854b040604dc16982d1020a07fc05380e301fa204408e86aa81c700042a587350cee0884608847b075e27f2053c0a701fa204437c85be814f1ca439a80a70cee17cc1108015043d01f603e847f02fe073c097407d82fe073c0f8854b01c61104023807c826f20fc09b884480fb0d3435086710612080c16881ff0442087c00a814f0d4a1b041898315182201f42c4420385860b8c03287bd13221eda0f8c47b0aaa244a0e7c26902fd06160e7850082ff05fc0578309008e112c22081f10d4206141a641f188fe19040918105132e07c20c2c315008e0c24161844b0882053c315817f089a11fc05783090466080c39a8607030a048a119c7bf045f14743f1420382fe11fc30d417f86260c540bf41f18fe607a63f689910fd505fe0238309089611040a782b70c6605fc0f4826f069a1a8439580fd186204745b7891b0c9a0b720f4c2b70c662dd401b826d0d4618d432e80f9054a07da0c2c105132d05fe15b86330826186c39a86a90dc1053e3be877113221db209bc9911079047623d8c5c81fb169c36a409589e60e9a044c0b903960a6a041c5f30ebe06ec14a406590320b8c3da406185560ab40f481e71409016e0e18a2e80a735442e34047808e147404140478106014c072809500c230541ba837b008e1f4c18b81870faa1f1c3a587cb182618b4380869f0e1a1cf422e8c0f04060f942a2899e808f014c072833f0582014c04a805b01fa020c030899915d603942e68c1506f604745148375008e0c5c1378065180600bc1e3869e80cb1734514833f04de300c34f86a30d4a1a9c34389090c5a197436088410eea2d84044863900ee00dc0c289b507ba27b402285370fde06cc235406180a6039419f82c1012a011c02985cd144e019418b8061088a09bc60186a50d821a8c32e869f0112242434386a70eda20f41378187067e2d8431c8077006e06144da83dd13da011429b87eb036608c4119824904fd0186029809500ca2c4c07e805b1332014c2e68a27012a2bac09b831704de24a4601886310f621043ba8060826f173451388790ee220fc42f898b1a1e01841a5411d9252220207ec095010604740298137139203f443883170b3609bc601869f0d0e24246d5411d80a6327404ac05b008e020c28c8bdb01fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c3508693112e1cac16482cb119a22a44aa85b9034e149404c84570162153a151c30906161164017426d815a229a133c30b1442231c5a2422f888a1f4a0ffc479021d04064aa88d1119900fe0808065067e039411787cf0f421efc0bc82a30fae00fc3e8826904ce0b040ecc2e517b6171c13c848d067207fa075c4470f9100fe0bc80650f9e1d2c3e387cb067e0394160826904da1f4c47d869f0d421a9434388bf0c822504360844f17861f542a389b501d6076401f42a3820208bc3d087bf02f209a42a5880f0d421a9439586c10b7e11e43e985811476157c26087d101aa2d4c0c2422f856e095c15187eb088e08ba151c2a30a3a074c22387fa8547074c4014267941200ba12bc0e5020507660508c19084100fe47d86a50d820f542a386a30c6a1a84320869f117e1a1c134859f0b12223c4da817901f2135c094804b11de00fc18a847d0c1903ae2cf80cb01a210dc48e837508d2142c07582a505460f9c0944185868e1a7c35086870e5633b42b585b8827f113c3f140838a9609a447d89cb0d4216442d388970e560a5c058808282030194080813f0fd206143df41cb830e072a09fc0650202076419f80e5027e0614160422d8d0e341a0c2c4a30a3a2f4a09fc06502020764400818500ca200408d833f1a7e21c44c3833b005e04fc43741d992f6128c110413f8616341c2c98688810720442dc85bf0b2211d435e8297014a020a080c101030e076409f87db045a0d1c16e86a1112e1772116c13f0fe204040ec87db062a0c4c03287e90fca1f843a7854304ae1a843c9822d0e6a23dc4538a0701621f3212bc8970e56229c62085be845b2e043c98772827f04040ec813f030a20220e5c0d505b906160e68a07113a1a8c47d413f830e04fc1a3869f0d421a1c44b872b039606145fb88030aa20ca20c2c6a10d3e1a1c44b81850bba1c9a0c2ccbb0d421cac408869f0d0e368c4a087fd0ff215442df8ced08c611d423380ef0836002c36180cd06ba068c0c285fa8397061c1a3869f0d0e368c350889700ca215c41d88010e4e281c0e580d10376099c12b843a827f08b409f831501ca32ec47d810f0a961a7c35086a504d2118c2338687112e1cac36089cb083e120c6768591014230541bd89d3114e201c3fc891c827f111442d883d10061db409f410f821e23ea116c06510ae1da441d8801027f04fc0e541d983b20adc3df41d983b20adc3eb41d980ca07640c383470d421cac11080c30aa224f42df4221856e1f3a0ecc309061600bc15b82e30f9e0b4447681ad03b1072e0c38b810d42225c3958a07114e20440dd81cb014a17cc2fd8c5b0b4e10ac4508475122504fe18a831304ce1dcc468822c8203019419f80e506360d940b68101005e0fa41858065027e1fa43f884970b5229c415b87eb0fb607c668389c313e904fe4eb82b70825040615b810108261fc2080c065056e05b419f80e502021fa43f68497062e29c43104101856e0b0c080880503e204fc44680e706e507c63b8885f107e060c0ba83130682185c333822d0d02227433a86a30e5e20442a585bf0b7207c41dc82210446069c104422d9456281a080c16d020208b424b8a7107662704401422d80ca215c3b4883b100208b44378d63148508b606a8d070ed61a2434380a50162225c1164101867e039418483411322178c2af83170a36152c22e8101100e0a042bb41018a96040422a87fa88bb040440144558b3a197a21dca07039630ea09fc13f111908b634f8083068a095c116441383a620221f4c88313ae1fb218dc065067e039418d83658f9e2d9c3e9431b856e0cfc07283171ac630543108269069a1a94360875d0abe178c18481d310120ecc40142dd868e04fe45d8726827707443ab408b827e022c09d428d8a1e147a136cbbb07d107fe263826d0bc107a62628434814f2fec5ca407d8abe2e52032c065008e2ad4032804703d2029c0328047101601f419f80e511b6032c1608d63086d029e0328047056e1f640238065089a215428c888914522eb43f980a711160bec2e285c71292155c2448cbe814f0194023884510d61df403e8aa10a86029c35080ef169213e45bf872b019a0d9461881fe823b2f241a240a780fa1bec37b86a90e5e029a077c69f0d421a1c39582ad0b2227d2032c44b00ca0a3408e4065851a0194077807d08960c3440240ef851a2b5c146806502f201f415b844b0fa6343c0f2834319aa1a7c077868712d90a362268441051a14645dd884c851b1104226806502f20cfc072841305820a341f4806502f211042268413051a01f420485e706360b72209c51d1ac62912146c07d0eda20f443d87d104de0d0c34f86a30d0e22fc32e828c87d3130452189910bc20df41288aed071e171427582e506210b7601785a905b90f9e025806085bb224c1a3423389221912032c2330522019403e833f01ca0b7431e8765113a1ed435188d50f6e0f7e1db83dd805a290a16ec3dd05ba326a1eec291067e03944bf849d112a0bfc2e182810a6e0cec570868111560c5c22087eb109a0f660e689e485bb0cfc148842705b90cee4c884c114e205742f08251067508ce11983d9156d0f6e262843a87b308cc3aa833f01ca0edc579423384662a9c03282fd12f617146038491078f14b41d3431182ba0cea119c06512fa0c4415b87a104662eb41ddca830f59) (q (ReplayFast.packedGroup 6 0x56a0abc0c3017a21cc032879a81ef0b2c47a85b8811b124c243808c81e7011c008888880ab1f5444481c30f36151c02a82b3100e007414088730166293a06bc8ab09f5015613281c30f3620c4032887303aa221c07a86a10cb603da006c7d507021fbc43188410eea039415e82b91062201c1308281037e23842a3867b0d02225c34386030cea22ac50b817f036a087c1118b1f076a01e4006823f007a183430586130cce17bc30a80550412042406b8171062a03cc0ab43178a3a1f52149c0110f35059e2dd84d50b71056e3bb88c48083010440e41198a8613e2070c2811629029605286d281bb117c08c40c5855e0aac0a880dc803b075418b80a10a32147400e82bd01c2031424b81991762352414984ed074e059c0ad87550ef62fe43a64167861225c400487550e9a08b438a40e1927e03840b38990818b075418b851d003a0af4062401d8a3202841c082c1017e03fc5d88d490812007441987f704f7313c3e2401d803a2bbc279893a803b100c4538681113a180c455872f003a1f5c44381c70ad9007613d87cb0f8e150c27c8ca110ca1d2400e862684f709ec184830b117a00bc09785e3049e0b62201c7a10f761e9439687b90f52150c680431f98622ff4432891b186619a20adc5e50ae6138453940fb81f6056a18bc31714d62f5c6a78420862f075423984670a3211cc1848475062e25bc201875510121fdc40387c11a22150c0f289d5063e1fd4231833711e229ca201c30906ca1f5c486888684f7100c2a1827a8807100c418447386120cc4199802f0a3a146415e8351122e11cc23aca4307161082239c4730eaa202440387c114e616a42a1828913b2118c65b868888e711d411687d108e61e82116c90d114a21ec116867a88eb1e0c486879a88e703542ed41d5892a075420f4467857e0c5a0eac1d508cd11ae1f387de88cf125444f841b06de0f1a22ec41b06de02520eac495074a0e7c44f85c70a6e157417d82e91a4a075425f8bb1141e03140c8811483ab202c410838103aa35021dac55304460ed427e445983fa115634088ab187910ee01d88e8885b366c5cf442584e207da209c5af16f5100e48687f687d306fc0f943e78aae12ba1efc2890e0e20a21e7c01317ea2d2a1dcc1e512da2e541578247125d0e0e50186811156180c0e38c81139a0e0c27f43b785720ece226878a83e330540f843a996a625b21bdc543129d0dce138825d12350ca635786ce863f2a8434f86a10d0e1cac4d182aa86370b4412785e2861b1e143258780854b051c03f425784e6097c324422f938e2f9c535421797fa0d141a38171186507f614188de817706041a6409b813602ea0fdc04710ee01943cf41f1888e20b20e5cb95034f15ec4e8417f84ca085a0a9c1c30f8904de1858b7c81e70c7c0a9872681cf130421a8cbb1486039c4c885e11146059c128807481cf13044c885e1066e14c428b857880230194072803f0022039c3e781370fa208bc07982fb1a4a0314212413781ce00fc00880650f9e03cc17d87c105d200bc1418d250f4205e4056801301ca1d2c3e5842702661f4c14b8aff0cf6227412f8273117e1a8c22788d50dc62f0c18485f90faa178c359855f0dd503ce60385c50b8e155c2468b2c81cf004401f80e701ca040c19f82b702fe0c5c5d340f186160c32073c06500e61ecc0bc883b10ae039428d82b70a3a358c0fd81fd1a4e21cc400884b192a0a04453867b0d02227434388ab0d462c9c073802f06162574139806081cf0ba42178c070b8e2d54244845b10e210c46b3407385fe232469d85c4802301cc07887d101ce00bc008833f01ca0a2418589fb0d0e1a7c46a87d301e6136416040f380e6039c017830b01e21f4414489fb0d0e12c2078c01100e61f5c073802f0b521d3419f80e5061627d439a86a913d20d1c3d081870fa61ac41db40eb821a11e450f85bf0556152429d80f081cf01cc19f80e5058201cc01f80e70fa201cc3eb803f1a261e840bc80d505c203ac28c8543030a0c2416885e3041a04da075c07301d5039e3a680e51a260b84194800a80e703cc01f821904ae01cc017828103e20c2c0e585a9034e0a940ba818701620294073883f10be1dc443c872706361a2434382c9112e1cac34f82951862048442e41cb9106072c43e41f181e601cc017825700220c2c1528373015a1eec3da85a903e10dce62282a4834f0c2c16e802101aa216c41e81a6854b0c2c46e802101aa034443e885b107a0a92039c0f3002201cc19f829101ca0c5c49043658a8631aa0bfc51d090901ce0bf80f3052201ca0bfc03f01e6095c0498291067e039418b817f0e110d06453889d0e5e186a079c2570a3a0adc30240118022019443a87cf10761da442b803f01ca0d0464a87b306ca00bc079830b034d0d960328d2a802300fc03287cf10ea0d041b2886f01aa2374017801100ca05e4216401180ca21d4453867b0d0e21bc06a8d07062a0c4c44e86a30d0222ac341863710ae0d3407c8447010223bc0088ca086cb01943e78341114e227439786a310761da442b80e506ca061c56d436585220cfc1ef8870868301941d441e9898a07a42304329841e0b5c08b81e9920607a218dc2830b52004c34b86930d3e1ca41a285b91916100c31442a5850616a446681010cf6227434986a30e5e0b2c1a283cf0b71069e14185a9068e) (ReplayFast.packedGroup 6 0x113c38e410f87ba043a041c009029a1ddc28c8763057a020c38a41578ec6020e2238082829b1dfc0a2c1e514b21bfc4a087050d2201b4035806311c626bc36f877b186e0acc3aa413388921c4a087c4470edd03ce40a875481cf111c4a987450e0a0ae447b88a50ea9035e21f8762811b122424c86c8810732ec3b7405581622f02006c00d10620af4041400d801a221c0238889011a07fa018c6fd15421cd43508bfd1862219444b80d6801b00c44408055001a1fbc17480471112301c04e8d6b0d9902761d2822e80ab207402a800d8432020c15f800d0a3d01560238889006222043f780550aae1564201405580aa00c4440889f10e61fbc403828301060394009886310821dd415f85c3060a1f542318489093a0c2c13783a70f72148405b8da711ba19ec341889d0d0e1a4c46786a30556277c1a181dd02e205f46b686170c5e199c47f820708320b2416385b3013a246c1b38bbe81af1d6435e408381061f543cd80f3057620c2041c1ed01ce1e6c018888100aa020c4188065008e21cc44481d5026634c2041c0311102020c43984950f36035c2138d31010600c44408873092a035c21382bb0faa049440e879b00aa201c0ea83210459035e439887b02b6106a041c0830062220428e87d501ae043c17a832b1216171a087c055100e1e6c0598a030d0222ac54287ee81af1264603835312f1020e66e879a8083150c505403181ae020c3ea80410f36043c2668055100e004c140814d106200c4137815710e62a5c3dc8145110e124425282eb074e1714531830919dd055e04187d5029a20c4137810f08c60154403886310821dd40ab888704361ee40c081ef1225086e0418157110e0154403828101ae1f540878463052616fc39a88f7043507be29d8549035e1a8444b872b0eb22ffa0abc055100e053404187d51062043c25182590f71053602082bd0f35051604181fe81cf07fc44340d780821e6c40e80d7057a20c206bc055100e020c3ea826f0a7d020e0208144809322bc50140418092221c02087b90106039a020c049110e0104041c2bb03fd010602a880710c621043ba8831010603cc0ab87ef0d420b640204049821e012402a8807015a02cc18b404980aa201c0f782bb0faa043c02487b909460bdc43985c50c7a14dc340838501ad0126648817b03de0aec3ea833f021e118c02a880710c621043ba849f091a0e9c1c28521114a19ec34186810d0e242432186030cea048c094832b0fde09940da854702fe0124025821f029a366c0f08aa50412199c5a6432b85ea33120a6c2810026285c61a8b61006e07845b4814d065604245df41ef821e0154403883100ca21cc25187b901e6113c137885103de33c218bc87309461ee2073c10f08c6015440380ad01cd0b662d488970e5602943f388a883ff150c0ff42938a9635c20ecc47112a9043e08781d90f35043e087844b15d107660ec85370a86170c443421b91c235c20ecc4cd00aa201c00982bd106200c402a8807057e1f5413788a503b233ba0ffc055100e1f541c2842c83df01541c28316835f09bc05d410f835e043c02a80c8821f06bc43980a103de221c238810e83df0afc3ea81af10e602842668055100e004c15e8831006209bc2e185c705022a5c29b87b903de0bfc3f741ef84de06fc6c1829b03b30c2455c8680835f02840d780bf0f720afc3ea8055100e0af44188385030209bc48841af8f361114227887b10a2106c1c58c1482b730541c5837c82af3094079412585be171a087c0550682201a075c2e90b8d039e02a8807106203cc67386a1120102360f682bf05250156159883108ea0acc4188047111203ac07381d9110e023407582b31062011c444877709ea015408787b908f2220420f800b053a13cc08b82d1138e0cdc2bc410f81d61ddc31d88ea80ab03ac1598831008e13d4087812511020ae435882b7083e106c02a829d06e20e7c08b4125821e1544159883101d613d42df87350e5e1aa430386f702ae0c2416882d905c604143dc89ef0302049405d80a10436108a0abc2b3106223544dd410f8fde043c07584f505c20b4418482b9056e1f54073887b0d3e1a84343872b1346323a087c0eb05c20acc41884f505a20c2415b8472811b1ddc087808d1101043e443846301d60acc41880e710f61ddc00581af11d61ee40c0810f018211143cd410f856620c4023888901d6286415c87ef03de0a4a073c10f01ce221a087c0eb05ca171c60385c5091a0f1a073c2b31062011c44482b90f36039c4408187052609bc2a1836502ae1ee423c891281d70ae440e82b31062011c444830b05121e6c14980eb1102039c43d89fb0d0e1a7c55040eb821e1fbc15988310f36207419d88870b520c2c14488631082235434f86a10d0e1a4c39582c90596056c07587b882b7056c23b410f856620c43cd833b110e11dc1a4888103fe043c3dc846302ae107a1a4c2b31062011c444829303da1e6c02a837d148634c219dc477056620c40238889103a11ec3f782b90f360a4c1308349110212544be833b0f72187443d434988f611dc4cc83490f7111ee23b82fb0b8e1714603848d1ad50d261598831008e222440e818106161fbc65183490d42250415c8a85052511de159883108eb21cc03289ba88e72a843ea44678a962a2a0adc0c302b5117e08382ca880708bc1d3415b85f2))) (q (q (ReplayFast.packedGroup 6 0xf4c1eb8506840b301c2e385571a9500c6627888a801300c400440798502071c0098c5102e617bc1388b88806301e43e98c4f0061078e198830483b716a413b403f914a1a04301867b0d0e071c0ea803f073907560e38904828b2834527407980f2051415f8798828716a44ea80f70632050c12b41a387560db419483f0801320140ea800910e201940d140098012221402381a3856620ba004cd53056620bc10180090fa503be13785431202244c35086a309022504395865d09f21d245b0862680132eb43f6882f0e3a09bc0188771107e217c0d18c610f6e2bac00483470d421a8c395865d17fa30c452d886501de2d841c64145808e080c4424031910600c440281e30fda076c11982e5005e051441780470062201415c879911062664575888504061f4c1428204846705144178047006220140ed82b90f32220c4cc8aeb110a080c3e981e30fda171c60385c51aa21234295890f0bc600bc18482058d16213c38f814c840707b400841db828a20bc01881db1009078e0a2882f110600c4402821905f6171c60385c50c8a12340edc87100ca075615c8798839f070c56c414580620acc4024129862e0b4208bc25f06260d2a070c8e3134e07ac066865080b70c24182403f86d6020201cc26507d100c60188871110600e40328799007e016c3db82bf0fa601940e38bf30cf61a043438603115603840a688b5109d03860e3877110be2dfc27f83610101016e3f682ff1192171c11985c4807f00c4438803900ca1e6401f82bf0fa500fe5fb81cd0d0222ac301805b15b200fa01cc03110e220bc15e8799089a213c3b8885f0a3a1f4c0e380f3029900c6441803100721f4c0238079857620ba01cc047105e00e46a88125005e0a0c634405783fa1a04301826514f100e6023882f06561fb44bb87b7057a1e6405681cd08aa0a6a018c883110a00c43cc8039005e038402b8053105e01e4008405385ea0cac0294079909e07b4687843a80af00e40178d250f6e00c43cc80ad04320a0c3b8885f029a14743e98113038e0a5c29b85450d061a0444e85c30b8a190c30186a308c60bd44178aeb1a1e314c094834303f22d840f1807900ad03864418039005e11643f6403f829a213a01cc885131200e419882df039d00e64428d9d0fda26243db80310f3220bc01f80ad006b11545544031857e1f4c01880e10fd900c669287b70062213c15e882f0026045c142802f04320a0415f87d30ee220fc42f826f11b2071c474867b0d02227401a80390d0e1a4c45586a30e4a277c58f895d03ba35b40b885f30c2e04243338207058d00c615c8805057e1f4c15e882f0ee220fc42f80311106053408b82851219045e10c80eb093e123432286cc806300c418a8313022e1cd46188bfd10ca0c7c26986bc822f23dc26887591ad902060f2828100260abc52a815113a21a3c11d8081146d03ce0f28281002602cc102894d1902293406a80d10cf61a041bc88bf0c061adc11e868f006e187a073c20f0126045a004c009054502760048d16801b0024006408d801219e2041c009128d01d60048a5080db00244c9406b801225c2031c009049900b6004832c8053002403a401d88fe16fa005c00b0013002400e851d00521b9a013c28906162f7200ec009004e32ec384801d0e3a111438a40278012007415e82b9127624cc03586e70dd2020c031802d004e05341fd81c7072215b41ae8ae680d70024014c01d0e3a00b40148443086e1c2200ec009003a07b4079401d8012023415e8715003a1b9c0168c15088e1c2200ec08d00121ba400e86ef029a00240a289ad0a6e1bfc4a08b4b056624ea00ec009011a0af438a86e900da01ac03185cd07ba0acc384893b003a03540e38935040a07940a6408d80121ba404686e7029a002449980470dde1ba404686e7010601b4035806304de09fc073871b03aa027449a86c900ca1c545d682b90ea224ec0ed81c7050210bc153823881cf09bc0f28009008e1bbc1ee87090a86080c50a8c7113aa1d440d9893b005e0ae4170871514320c1403280d5199e0c24381817903090236004893304de0e04041806307f2011c37783dd0e12039c08786c9097e13942758463011a05b463f871a813b141404e43178a0a13d2127c505049d0c16282831a85b3141434a400d937e0032155ca5d00190a4e2828d0484932f0c006422f8a0a148a116c5750019086e2b8800c83ff13c400641ef8a0a147a0adc5130019055e28d800c829b146400641338a0a15e2087c4ef0019035e282837c810700240418933029a1c4c0998009008e1bbc1ee876f02ae035a041c06b073e04cc04183c10792002415e871509ca055c3b1810f1976132a099c0090e3a0534389813302af020c1e083c5005a009c1c8414d81060f141e4841a826711243b1408381061d3400480f3857624cc02386ef057e004438a4083804e00240418933008e1bbc09981570e8a05341ee82b907e60dfc1ae80f2829b0e84036802d005214642bc8437073e05320abc06d00d6018c016802700ca24d41b78391077e106a099c1570e8a0ae43b18755050204cc694877a826700241d085c3011a127c099871c829b0024499804719621bba041c083057a1d12041c14d0ec6020c2e683a1073e01b40358063005a00a40ad89350a320acc21b8579003a32c20adccbb049105360048083021e) (ReplayFast.packedGroup 6 0x21fa255c7b310ea150c23c85be8953116c1c2419183360644014430184320c02253c34100510c461288310894b066c1a08008893b095c2e3415d82ba00a224dc32906fa02440c88a990051124e445838108e907162a8849281630714058894c81a303540688b6301791216445848505be0bc417a8821101611643f944859116171429b84850fe60e046a0814d05660994638880a890b0e046a08485057a1e7c0e3877d093621dc22680f30ba5126e4458205840a1712241c8350656120a24cc1c915b9125615c879f03f605e424a87bc892f0ae43cf449598c2002a249c1cd08591246068848910160aa418a848b856620d2244c0131421121e0e384858566202a212c0370849120e6a685c686bf02a41af447b888e21fa23bc30b051228721fdc0c307f511d611e8bd288e708f42e143db94920f6a21dc6c1115613f40d18588886f159c590857f07e312b421b42a3830e0794184806d17ba300c03b828b0d3e1a8c34388bf0cba0aa45a182a28443299c5aa418387e2336a0bac34b050a2d52071c43b05721e54023887704061f3c11087e90386038c40b82690a8e1da4239884b17aa196c3388941043e088c1da84fd04020d8c23a868b030605e40ba831c88eb038c185881688e708843f48465951e0532071c2210fd2038c17282e310ea1ecc232804710ee080c3e78901056b03d435040e3808e21dc15a87cf04421fa430c830901c50ad6023887704060ad43ca4109821204341f4446585721e52110c2210a6e30142a1887488c30a24185842b93e62a82110c43b0856301411088748857118443a85590aae2d5403987b305f6171c1a582b90f2a05ec215881705660adc41587cf061609bc0138bcb0865118621d82218856205c2d485b90e6a1aa41858aa10441115609985e0885710ac21dc2b3105510de1f08370885710ac0238876862f0c5c16b442b856620ac15b87cf0876179418485e10abe115415b87cf05c20acc415826f05721e5421d85e5061217842af8875086e10ac2e3853706962f8c601445584de2a842a18be2887710ec170872305ad064e0c9819d005110de1708436887734ac097443790ea1714603855716a910ce0a6884a886316a4469442f86361792215c6cd10e9108e23c8a3488270e742e34403850a0e9a031c0ad00c50fee13b841e87ef1ad437243f5808e1f12119c36d0d5e037203cc23300f100fe119803e828708cc0a140ef846603ba040c233010103ce11980f282cf08cc0b343f384662caa1b9c23306e50ee611983b887bf08cc1ef42a584660a9218fc233063d085e119821687e308cc21543e984662282030c23300c10c961198324829308cc0a443dd846612ca03fc23300fd0f5e119843287a708cc2fe43cd846616621d2c23313190e7e1198d6c873708cc3244275846609d211bc233046d0d7e119835e86ff08cc23243538466315218ec23318210b161198c48829708cc0a540d38466034a067c233019d0a8e1198bde845708cc5db421584660c72105c23316d10686119891a82bf08cc1cd413584661aaa098c2330c3d04b61198616825708cc30a40fd84662a1a06ec2330d7902f611985f8811f08cc315408384662812034c233131d018e13281bf058a2aa2028c0bd033e01a415b80bd0f16112c17c893303ae018c028808301fa024c27983a7079a0f0409e80dd06fd020e15184f3160d018e05e878b089604c43e28933012620340eb82f9031e065c014820b0456020c03181ff0bc62b4441a40519266075c17c80bd042a20b402881350256023c1b38460811f04ac098813508c2057c0d0808f16d5014610a80bd0f1610242258933012602f41a98051105a0d9c1a983a5073e24cc0eb82f903fe0c5c230855b025901462da8050842b02f4220878a8423110441640fd83fe0c5c27989f1074d01a605e819f05f2019438a81d701fa1e7403485c681fb03f405e80650e2a024c3c482b70f0616a429b82110d3a1a22108c289061627640ff40fd817a019438a80930f12084410a879d04aa03f210ac1d700d22782108c0bd00ca1c540eb82f90421067e3c280650fbd056618d8430822b0d040ce800881830d241be800b083e024423080c101860a740ac8115033e00a410a8a6081230df4048837087a30a141ec423387a2003411982b70ff90f463e5800d04661ff41eb83d307a20acc413826f0b3e079448f858687b30d2c1d343cf863617821e3c23d0b8d0ee62cf83b880c3167c03040f78b5203da1e2c54707b10e862cd8412873b08f469f41a1899a06821c8c4cd09510e3626684a6870b1334263400989d600221bfc4e700110df6274800886e31394004436f89da00220cdc19b001106760ce8008831f063c0044191832200220c9c19300110d9e25e800886a7122c004434b891200221a4c48700110d1e1fa800886830fdc004433b89c60022196c4c300110ca625f80088637130400442c789260022151c49b00110a1624c800884ff0fcc0044277892e00220cbc1970011095e24e8008847b1254004419983320022119c23307ae0f4c1e88013047909364528af9172908f62a18c00846708cc06b8847047a1e442238c1510b508f611e82bf0f9508f61e9801307ae07942868705047723dc452423390ce0f5c1e980130a3a1f2c1e781c7046614dc2a387050fca23dc36688a9102508e606b8c148467)) (q (ReplayFast.packedGroup 6 0xdf208ac4a700ce067c072838110160af42d687f70f8207bc68882ab023a20242a189d5005e04542f185e50abe1604387872b06060644196832900522bbc1a388e706dd0c0e404854307d6103208ec80b055603942d687c1057a1fdc03385e30abe08b42f2830317d21c5c354811d14ce0dc4577411d823a0c2c1a6802f0302261c3d2430383220cb4194802915de0d1c142836e833f039403383810612067c40484a710160af42d687f70f8207bc688830314720d12181c7f70612019c1c0830307d6047423183f9180e043c5778d2d0892200208ec5c30a6e047451e43f996be0d143d286a703021bb426f8b5110d90dc6224849f10010c0e0138067070212a4451810f06e20a14181437187f22bbc194834b06e112a6459810f180e171c1a58aee894f011c253419f833e129e15e87f6867b2d1434f86a10d0e1cac19e419f8a86067a206c7f90ea634441a9419f808e202c18480e500ce16b43e08d111542275435086a5005e1cac36083370b7e28f42c4846303220f841b74067971e1fec03387f70a3a1f04688819f0fea0c2c4e78136833f1fec03387f7008e202c20688090a3a1f046888459033e157c03a419f8bc22a3c01388b30d9a03ac6038557033d116629b854708571b34013440d8ff6019c3fb851d1a2210320f1c47903c510363fd851d0f82150c03a855f0ff6147403387f7008e202c3e085e3061210ac550859112bd078e0c08912833f116c5774115866e178c2af822d00eb32b45ca406785761f045c782bd0f0e019c4048075101604545d68026822b0bd41958c070b8e08bc577407583ca26b438286910cc636dc0bf802f004e22cc092832b180e2bbc1a5848d08962002033c2bb0f822e3c5d680270a860af43c38067100201d44a084f906ba045401782db03ca078c4058939193d045639580d18b52239420d40758ea61bfc4d680d080cf0aec3e08b8f175a0af43c387fb00ce01d2068c06f1015019e1eb8067101501d60f28c9f1016112c2208115100501be0f2859f0d121bfc32d8b95111e10942af80d10751019e013846308e211fc0cf87a516e6019c037819900e90f5e0f2840d086d092e17a824b004d0e1617a80268647171c195884885cb0b941e3418982ee06240964305870a0c8c0138977060a24521c2c323094625dc60e87f686470c8c0138433070a2eb43e7432386460e143e7882b004e038c40081bf0a8e32a4013854701c6099440089e30d02276c0178125147a095a1c2c2bb105509d62a382748647009c48a82f705fa1fdc182c2eb08b22032151c547151205ca13ac1cd09f9045618d842f022a01aa0b2c1650709067e0c9837d06de0cb42534185862a0ab20a8c8f70d520c9434d8121062a0f5a00cc151011d003e007801903e9021e2c0857f010e09d206ec13b01b905a623c89010d421cac30d408b83ca30dc4608a58804f009c3f884a90e9e022c3ef81690fc60aec15987bf0fb6004c0a68d2303ca30dc2a18a150de6097413888bf01a2022c3ef82b30fb60aec3df81690fc6009c3f8814d03ca30dc6688488827f0794244408b811612a422784a9097a1efc1378065008e1fcc0458187004e1fc43f087e3029a0c8c5c680ef005e1cdc1518304804f12a407281850fbe067c25e87e90f7e009c3ed8b4f1a4633c409f41698952113c045413f8f46128c26085c2804f12a4045813f0b6a12ec0b487dd095206143ef84bd0f7e022c0c3814d169e009a25dc1850fbe011c25480e5033e1fa44cc84bd0f7e1fcc04585c7180e171424685370a2a14ac5a7890f0bc61f741848c2517961a7c3f18687026e05320c2c18505661f6a0c2c1850f4612a4045844b12ee1fa20c2c4a9011602b415d87bf1a46280c33d8681117e180c455844f0fc605345ca89d10af62d2a045c185011612fc3df82b309761f6a0c2c4c50fe2131c25484c90fc6035c22381848993022c15d87bf05661f6c0e384c50fe212a4072874f070203cc3f484c108e5131604582b30fb60a0415d87bf098a1f8c0a68437186e1fcc5f086f2898b12a404582bb05661efc1c087db1a4611343f485430fb6130c3d18049815a0122261c19904ee0ef620d8bb3077a0dba0c2c7eb190612a2045c4c30fe21f7c02387f3095203940cf87e9097a1efc5a78543064613143f589d5063600bc21a80cb1206061421787a30e6e01b413b80c301150c8e19187f0898b130c3f885430fbe12a425e87bf169e011c3f980e5033e1fa44ea80d5005e06143d188eb04ee030c0d9841d142a0d740a68cf517da1f8a0c2c1791202061435283091571130e3ef84a901ca067c3f484bd0f7e08f41e3847309760c1c3ed44a9898a1fa43c282bf0f7e1d3c26182b90fb611243f1803f029905ae2f0816b0951130e3c284c3098a1fa415f87bf0e9e0ae43ed803f0976131e2e1810f06960a1428a443783ca150c2d189ad193e22fc38084630e1a1cf421b44c38f0a130c3f844c58f0a0afc3df84c50fe20af43ef82b90fb6348c25d85c315be127c28a8925021d13163c284c3857e1efc15c8323989e1f6a115c5a313ea1cc43608729121222fc2a185670b2e1b146168b9d064609c411544c189761efc3c284bd05761f7a25fc2bb057e1f7c3c284bd808e080c3f944bb8a6e31d211dc23b0df512de34088ab09f112d659b87ba8967043408381a089630a0c65a44af94b2) (ReplayFast.packedGroup 6 0x16a41858960814f118423a409580b6038c1598833001a0acc15b87c5077e03bc04a86f300cf22fc03380a710590256159854309f20d74499841b06920252033c42700cd016e15980f900ca20cc10882b7056601943e280fd1046016c077411582520aba02dc1e50b3e029c38286ff117e1a44331870d04d62504212849902520f7c154805b005d029e18d80a681fb0acc032814d153503e607c82b90f3a03bc15c82b70f060acc3c5854304de2754017833d00a21e0423f816b13fa16fc0b683e10e6a0dbc00486a9065a2a842f6896a81f30ae420340ef856e0ae408a8047081607ec3ec879f07f61ef40778855092600ec023884504de150c48089d511721a8c352802f0366072431a865d0d820fcc0fb858901f20fb407e40ef822a011c15c81fb07f61ef4204879f056e1f64422840b070203bc243888a822b0acc0df8833060a045441582b308fe1ea4150805117210456159882b056e1f1441a83d7029a0454412430585660c14419848782ba0f1a182c2b3106a0adc18287c489070b1c5834305886e00320fec1d70015009e0fe802680a7014c013420f841e009a10cc21906090c8e191802688ef120c0134423980a009a205c495004d100660b802687e7250c0134205840a009a073c0e7004d0cae195802681d703ac01343e792c6009a039c073004d0f7641c802687b7232401343cb95f6009a1dccd25004d024e049802687532fac013439998c2009a1b5c9a5004d0d9e5d4802686b308645a7408d811a009a19eca19004d0bfe35f802685f72594013405d80ba009a02cc059004d0896112802685f3155c01342f584321572179c2ff004d017e10c805e85db156401342e985d2009a170c2e1004d075e0eb802684fb09f401342e785e6009a162c2e7004d0a8617c8026851b0bb4013413384a204ca106c20d004d0a2e69e897484bb20b418d843483fb0bec60285c706960f9a007c1e5172a071c38288f70d22198c0078a028373038c400400f801e02020b2c2d305a2093c4d981650bd106ae1f5826f030206bc35286a70d821bb45f48a3d0abe14dc2f085c3095a2e2a0aec2fb004d049e13288d68213151c54540dd86ce0df2048c1b90f16011c3cf81ab004e03742e185570ab20e9c19485e50bc20df4048825102b903760dc878b04ba1e1c0fe87890506004c3a1878d08c6095c11e83d10f021e542908c95119a19ec34186810c86233c30188ab1132037420c836106d61e3c0a6851d0f061c641378a17186a044c2d981df07e604243078127024601ec01e40dd881610041ff80dd129509760d581bf804e301417d81be83fb06ac01382e90d9a06fe2e3855707a106ae0d58795047a06fc0a68bd2837f06fc0e985ac837f06e43c581ab0f2a11cc29b8269151e1e0a0d5c1ab0f1e053428e8bad0f0506ae0d58381073206e43c580470f3e0c6c2f085ad051906ae0d583c4837306e42e38257047a0f443c0832b004e06fc1598786837f0a0464a8cb483730bd401382f10f0e0b7c3c482bb0f0606fc2a388af03f9060e34488971b4d0256163809482d71d0c3c685430b7e244c39a826f0f0605442d6416788f20cf204ec09d004d045e140842281db19fc454408f9022059c2d381830589020e06a883d03ca023c32c867b084a12640768083037215b40fa882d01d2280c159880281db0354047865903ca1a7c12e8c3503ee200c07682b3022e20b2094c1e5093210942a18b49010609742b48580811f0354047806710f9023e45f8b950abe079452c84af0d0e2eb42f18027174a0a24140802f00d60cc40b5882d00ef01940714067975a009c2a1859f03ca22fc2858359111e29644fc868700ee21fc24880d5088e0ee424482af12da019c144802f011e28540fb81b30392121c3308a19175620d431b80a107ba03e203bc8bf172a157c34383a90a86167c0f288bf0a160d64447868701aa04a418489d905120a2c017833100da20b403b826f0106072450a4129975a009c34382a114aa27640358289025200ba150c0d50a86079445f859f0a160d644fc868704d607b41508d2900d60f2c50a81c9037217ec35b8379070207ba1e5c26f056620b20b5c2fb040a171c2f1816b078d04a617081288793167c64342a3838609941f582a2846323dc591404380860adc3c140438f3a118c1188043038600bc1ed8026846309bc2a18a15029a1e3c65484a6808716a418580430b75083e170800b041e1ce41c883c9079608c223ac0110f050fe615b87c487b70b84005820f0e72039a1dfc2b90f150cbe0c384770f6a099c43e4213865e0a14109432f96b6095c3d8430385120c844d5419f80ce01ac405819f06060cba08ac3610b460dea035c06b022a1e1a0cec59f17a101ae033844f08ea12a4401831b0bca01ac0ce800901220efc2f080e507f2056c10d83db15dd12a62238066894f150c51e44758fee080c206c0e505810fe603383810f0e035c0ac8564865f20241c0832f0fee04543c3806508ea20021f8c967004d0cbe40481150f0e0cbc1fc83f105761f021fcc2f5078d0fc601d823d004e151c13281c314f2196c4a08bf0865f200408a86228607045403383030f8210dc3c383810f5e011c3fb84c3065e0d24163810f15dd0b6e16d802686e3168c39787110e7a16dc2bf85d508c60fc2181c04705761fda0cfc067022a113c3c3411d88c6)))) (q (q (ReplayFast.packedGroup 6 0x9c15b87d90b6a124c172899910aa015c01788610299032e0728027056e1f64159883503f6032c035805d1332222a065c2b3106a0adc3ec8027108a1df4051c26501761a9436086a30cba1a844a086710c8201940e1854707aa2d841da84fd02fe049c10f826306da09140d485290d5a2e1c11986650256028c234816f0411031e46c802e816302341aa407985b60b4a036cc3708e23082035c057057a1ea415c819f01961e84137806d00d616d403c814d0f5a02c422c8a3d0e2e1c3c47b8ba117ee1ecc075810f10b102c629f802e80f3015c15c819f01961cb43d082bd124a1ea2035c057057201ac0cf406d80ae0ae40cf806b01961e8402b82bd0f520ae40cf806d0b860d2c2da8213021e1cb4492406d80f2015c15e87a9008e1ef42e0849b00f2015c15c82bd00da0c04058406d80ae0af43d480470f7a01e42e0853701961e8413782b9033e031c3d883c106de31c40cd819100da08b42f140c78a6e015c15e87a901961e8413782b9033e31c4087407980ae16d415c819f01961e842e384130b8a0d2c10982f9175a2fdc0a686810f5a22ac1e2406f838e061c032826f184a22e4350803b112e031a035c0cb01b61e8202ec5430386017202bc0cb0f4201ac3c080790f6605343d68057004e0acc132854703861ea40b9865b0cba250438884fd07aa0d7403780f50f7501be1e3839d053a107202bc0cb0f0201ac03c87b3029a1eb4037819f0582113c065828100261e840a687ad00761eac02b87bb0a86229433d86810d0e180c4558a170d0a09c41b18bef04160b1c1a4830905561ec203cc0e300d701bc03c806b004e032c5d687a080f301bc06587a105220b0403c80d10f76171c603822f0f622eb419540d18502032c69487a080f3032c14882c10502032c3d0824b0226150c3dd406f80f201bc11c80d080df032c3d087bd008e1ea403c82b3033e01bc04587ba80df011c3d483810ace032c3d08ad10f4e1b7c092853700de230c1958d7880f301e43d980e38f0211341dd40798f7a011c3d482b3033e1e0406587a1029a1eb401d872d00f21eec02b82a3070a0c8a02bc0cb0f4208f46968125005e015c17f80b185f20bb43d8407981961e8401d82810f561d1c2d1854301c61a2432d81f503ba03bc2318bef0d0a1bec47b80b100f103be2a185a306b616dc1b1873511ee01e2071c89712821cac14c8685087216da06dcc4f0f75032e15f82bb0f021ea410180470f79031e4a0801a8157036c0c2408f874a023a04ac027033d01de14180130b5201dc0ec84710e521cd408086870d2628c435488f7017202ac4e988a9046e330a03bc1d90e6a1aa43ff40758f3a019443a406f80a21d0c00740518166320401281c701e5010e20482190771009e159804301c6009c02882b9018d009e15980270086038a02ec5ff1849009e02e8065004e0adc15c8782804f019c01382e102ba0a84017806f096a01d407c8a7680eb0534224885280df0b84017802704ce01da02ec043004e29ec1df4043804e010c02e828d077e3454021805d051a057441982e1005e16a44fa87310d821cbc37b87350cc61ca4343851d0f8a208c1df8289029a0a4c0f2811480bb0174021802700ea03bc06182b3077e1d6c33680cb041e20cc15b802f0f8a113c412814d012a01ba077c2b307ce03ba065c0430846030617c8b9a80eb017415c8043004e0acc00583bf089e209422280c110590176005804301fa032c0ae8129183a11dc15b83f503ae172c0ff81b10a6e159c5688075005e095418b82d100ba058c0db412981fa032c0218b9b09e603bc07ec0cb0656354449680cb83fa032a077c0431265032e0218027019623ac1b3820f05660efc222882d083630541c58d14819700bc0218027056620cc1fc875b077e20d4227882504560532021c0470086032c44580ef05c20a8401787bd04ce009a077c043008e0adc3ec80270196222c00583990f7a03bc133802e81df07fc1b5830902cd032e021804702ba081202dc2f9074d010e006805b0086108c17d82d880870034013805b01960a8407782e1008503e634f8687026d010e01782b9065e010c20f40ef8572040c20f8421078607bc1c8838b1491032e02d806787ce002a02dc2b9001a009c061800b03ae0adc14e847500b6019c0658c150086083c1ba8187005e0c2c0f2819d1379019e005829d05720adc23a81b109e6030c006802700ce059416b8337025e115202dc42300b6171a068c7ad11221e02065cc1501ae03060f4845c80cf1184017405b85f23542013c02700b60a74033814d1241029e08782c7074d01de15080f90969019e077805b056e0ae4159802702ba0b84017829d014e0adc1df88330f8a0a240338077052607941578689012b1cac4a085431832034203bc0c1021e120c20f40678196035412e405b804e0b8401782a102ba0acc07780e300b60efc41987a90b5211fc15b87c500ce0534412836106f5019e2a185bd00ce1ca202dc0ef0572009c170802f02ba0adc23a80e300ca03e43ce402785660ae402d83c7012201dc013405b812a0ae407e879d01de016c07183fb0f7605e415b8475025200bc0b5826f0c3a21f40ac815b079d05ae18581370d0e1a7c559412981de016c07180c1025103f6077805b01c6030407e802f0253039c00540c18652030207ec0ef056e0ae404a847501f3) (q (ReplayFast.packedGroup 6 0xa8403541e985e601aa0c7c18f00d5065e0cb806a83bf095c035418d831a01aa02cc05900d506560ca806a83b3128c03541d785d601aa0eac2fd00d5073e17b806a83770bbc0354111822201aa018c5e1006106e62f280308357178c0184165865a00c20a5c21b0061052619b803082170ce401840f1866a00c2076c33300610366116803081a70cc40184081838e020201fc065007d033e6d1847c8157168405540c586ae08ca028c44d00a102e61f8806e815f0adc0b2406f80de20aa047c4030b8501ee503889d0d46048439786810cea0a040088269111a088c51f831500f6023c1cd4089940e2274397867b0d261a1c1408013061616a4076899b11360ab422b85490295000614080130522274c000407184822afa031c3091119008e187845e80230cfc0728291008e00c40318010802f0ca40184005802e001424680470062004403883cb07ba01ac011802e80e30014246807101d600ba038c0170a6e011c0188011081223640e38681113a1a8c02dcb750c0609bc6128bd516c210ea00bc005091a02442e382f305d201ac3c48a770d42225c03888a6800b00141d382ed093e170a002c017000a00bc03582f9008e00c423980f114ee1a8444b88a508ea040c3cb8443009f14743c7402384de2c3200bc2e9002a0e9c17c842a802b127c200400587960f6c02d4003816a02a41f44001833e194c037819f000a0a04446830b06260c54000889701121e4c05e400180de067c002831305020c543c980bd01121a0433a870f000207341408313062a1e4c05e80890d0219d434188cf04d22a5c1a68131025a184c01186671302000c05c804f002e106426e83ff07a614f400a85290b09000e0968667130202bc18e8395041100061898315017a18bc1408269152e004c0328001000606ec05781a9087a0312057c21f043a153418e408981121b6c655829480470a04009846f06fe136c29e85850a52149c00a866f0ce61c6444e840e800b011c01885930d422234185802f050209a454b806b072e0e4c002888d02421e4c1a683090312184c33382090046210c238854b0b7e251400a402385d609e2010c02100461222039c0730061027e162806a81330b8c035406f8372074c0374073841a2612037c027033e01bc425851d029a1f3c0e3892480df009c0cf806f0f2a011c01883810132027c43a807300d602bc29b85c3019e05d415f81ef0435033e02380cf006102be02380310702033c2af804700620afc3e781ef04de2294116821b0d0206440ba86c111fa0dba04fc027033e01bc05787948133027c013819f00de1e5404c8013008e00c441d83cf057e21bc14087cf04de229433d86810d0e180c39380ab0e4a285c06c81488133011c018806f0f2a026443a807300d6033e0d5848e81330fac2da8027033e150c04f883b0ed20a04216835303a206f412f80cf1a7200bc2d4889b01ee0c6439a818911ee17bc04c88a6819f20ec3b4806b028a12aa04fc06f0f2a027c013819f10ea02be627848e813f0c240238031054e178c17480eb17b2301c110406f808e00c441d876901ca080c013819f08ea09bc0e38c4f00de21d4039806b02f202bc0e7867b0d02227430188ab0d462d8450b8c3517aa2c7c1a180370486212c184814d085e2d2c0ef886f09fe151406780d3170e08cc143810b013d073e14880af053507261d583ad09f9070600985a9050628c20dfc31b006106de13080f50d420d120d9c261147202ea0a0c14100d5060e0c188e2836322943b388e283470fec035415d80ea20ca0a1c2810616226c0a183250e69043616482cb040e04340ae40af815e02b440040fb81f6107a0bac23d02e9067616482cb040212ca0cdc7c500ca1f3a0cccc4b104906161e4865882df32843eb416b883e030e061806a82cb0acc0b241678a5a0bd20b2c7c5008e11d4018416385661f140238031057211d20afc4710b7d05561b0815502b20bcc03580b7129505760af866a82b3171c1a5846b0b8905560e386d7039d04be24e806a81f334dc03540ef865602741ec85c681c7043c5cd40db8572067a05fc155010d015e02382bd1055010e05f806a8063015c0188043067e03e4031c1ed0581010e06d8877006220d43cf82bb0fb203bc41a85b5008601ac0318385040900c607180db10ee015c40582bf0fb204bc12c80571016229434088ab150a00c20a2c1510e6904de351872f0242219418f8315042d038e07180f98fb2350415f810308f61e7a071c0db10ee038c445847300ae202c07c87d90a3a34b40e983a881f3222c239853700ae31d440540db81b61e7c07c82bf0fb2015c0ea880a825f0af441a412985ce01aa07cc85501b6015c405877d0a3a053401f87d881b7112c06d806b00ca20d407c828b111503e60328835057603e208ac361096d03e602b880b0c7a1a044558c370fb1036e032883500ae202c226885501f2222c2a180db038e0aec3ec40dd86960372049c09300d503f64c4806a81f316d424240f384ee01aa018c06b00ae202c1dc803081df038c445406380ae202c242806310a9038e02b8c4f1015036e23f80b7028903460c08a9081970664035409d850a1002042c09d00d5015e24b848b056e1f6401381c301960394132877d00ca07ec02b888b01ea1a8432d870f16ea2a841a6890117aa0704233808503460ebc498405781ca) (ReplayFast.packedGroup 6 0x2c0b1819f00221e0c00e806f00061f5c11e847305f20bb4596801701fe302a001c74b0f8e150c09b8c9902a222740de8735114e21946188bfd0005007600487c502c6067c00880130e961f1c00580b7003a1f5c45382810cf61a0447b88bf115600dc01788dd007605b40be81710072223c1cf862f11fe165415885b31132068201cc163033e092421f8039021e1f4429b80dd011d00ee0b1819f006e00bc1858db480730454453403785d203ac215809d069600ce17c8b2c803b058c0cf874b0f8e150c0a2801c8013002c036803900b6077c0bc8009007e1024013854704c2070c167834d006e00ec019843b0d49016e0368039007e009c07a81b70e1e0c24093855f035500fe06d81d703bd00e615c806d0016067c13781c7124a2294677867b0d02227418983150d0e180c45586c10d4600840fc8b1f023e04c4368870b0ade161c2a086ca801301b4005806f001201940ef8091036211fc4c1872f0dee2a12004c2b900de00e406d806d001600fc0df84a5027a06e41288191005200241c780de807f067c01f86810c0609bc50b801f115601d461e805a80eb00fc34088ab199900e603780db007100fe0e38bf2807301b4005819f038e2fcc34088ab007200fc0e38bf30d02180c1308a17003e07cc21f86750cf61a1c0328547050202ac0f080d704c635ec05e403f80da002c0cf81c717e61a044558039087e19ec343802100b6071c5f9867b0d0e008401f814c80b7067c429803f021e01141a5801701d600c40dc831106f90116318808e8073071c43e876d007e0534087884d07a226544f2400b8072002c3e287830022066c0d187c0801707140e1803900da0984085800b00ea077c0798011033e151c061841d06ba13f437d866302e615b454f400b80da313c0cf81c503e201bc03f80c301e6154413081c3008a00bc04c800b02da063c0cb834d00521a840a486710d7501162a881c311361cd439886a900b5002e2a882610386050414f80450446254400586710b5206b4350802f1b0e0b420f8c06500fd077e048879c83b3226c18641c5807201b40e2810b83be024408581d78022067a0e2c06d038a067c00886d8838b06c40d1806e836310240ae8147804e036e627819e807300e40e980da821707542e34039828e042c01c87d6821701b4013819f038e2294072826f0d02227430186a303f207cc550834d04860a9201cc1df007101ce039810b0051051e0d880da80ff09840e1855101ea06dc350865b0e1e0d340bf81f90b02051c122807e836b07e40f981e1079906c60e2806d01ca313c2a187c70e96050c11440f1837e03c206cc2db03160364031419d859a25cc2f8411b832a063403980288223044408d40fd81e60d1c1a08bb280c7034c0dc835502ca0232000c04703ae03f42e28c0700020bd4343852b0d3e018c0d540ff81fe0df20ccc26f0d02227436086a315420c2418581ab005e157c250842a81b303640c9418b81a606aa0b5c0ed06a9042e085809f02220b4a06fc16501bd0566185881e82ab07640b54153964a0a7a09ec1bf006103c606981b881db03c40768028824b06fc21a400f824a003a08dc13d044a0b52036c06d1abd035e0e386d70d0901b606b851d00d9038e2a185b709ae15fa05fc5670e521cc445f89090d82223c59080bf116d01b63e2800f1066030403640d7801e20cc06087f704f6035c41282bf03e21e2a060c0c1057202ba060c027175a003200cc56707421d0439f86910c8e13dc4d3400f801e1fdc006801902aa1f1201cc1e90b8d003e01382b90072003c412814d0a3a02bc0a98359135a288c4e8400f877e009c007806f056e1f14151823d060e0f1a01cc1550f8a00e40cf802706b2151c06084651049030601c819f02aa0efc15c8381088e20b42888c1480730a040aa87c5001e01bc411875b0032071c0a6882501c60f1c2e385c501820fac0ec8b9b0a6e0d6446f85210a56366c33d868103561a4c301867511561b0418481b500720ed4131821f0b0606740f081990411038e007806f02aa1f1400c814d02b21e2c6968825114a1a04455818b023611ac07185c28237071c452868111562c7c36086750c060a442a3827506b206d408d803903f2087c16181e1070e08242c181998cce1bd20c5c00f00de076402181e9083a0d7413a415982aa0a442064155857e1e2c081882d0a3a062a060c00f00de171c06085c48033071c00c88971282031c22c84fa80331a2400c855f0ace06ac1848a5480331bfc5ca400f8032003c5a3406d989e1fda007c01903f61f140fb87f7001e20cc2a1806c801f07ec3e281f70fee08ec0fb87f703fa07ec3e281c70eb62d2c45a8459101a0794007890d0362157c18481aa803307f40fd87c503ee1fdc0aa883302b230dc37986fb0d0e23dc331801907021fdc3ad8281044e020200cc155106607ec3e281f70fee056461b86fb11ee150c0e3875b115233f40cc8437003231c20acc1fb0f8a05540fb87f7029a0a044198543038e209436b89e482ab07ec3e281f70fee071c1408159029a055441241598502071c5d681e502b207a41268113016e15ec52641fd83f607dc20641fb8a3a209415f83b283ef07dc6af4167980e059c2e241f783ee009c28e8bad0f8904ce0188133037107de1db88248237046c180413982360e32035c13900d504f609e806a83eb))) (q (q (ReplayFast.packedGroup 6 0x41534011800e0adc00280070006067c0e6806d0a8e2fdc33d86810d0e22ac36080210bea0f5403d851d10a5001603680030022001c00a801d000a025200ec06f00ca1124027401180da00ec008879d002b0afc0034011800601b4013819f0022150c23c85bf0e5e1bdc20b87350e521a1c01081508023009c0cf806d0006150c0088409002a1e343a1805f0619005603680030022010c1b24011804e067c2a1806f02be1cd447b8da700de009c0cf808500ee00ba003c0110f8a0174008801d0022058c0cf87c5000600d400d8181003e01bc00a82e9005e0c2c4ad82dd0f8e1d2c0a886f1050229dc34f86a10d0e225c14b88a9014202a405a81bd181617ac00386dd0cae008c2e18463093e2cb401881ef07021144055842900d20fbc26f403183d6052c01b82350b1a00c2011c2ed0065005600a85c5152600ca00fc01b0302058c0cf8449016e1f240a68da71b6a1a0c184830b0c8606ac3e1814f049e0ba4040401b83d2171448385c68023006c0368003030e00d4137803f0386151c00880bb059e1a8400f89410bea028a008c06d00ca01bc0088155033d006e036803f0036000c2a38181038609841a681b311721a7c35086a30d4a007c3498671128219743608263043e088c27e83b502fe1604120852900960d5c0d4803d0c1a182c33385ef026a04ac104828f0b66008a00dc035003600fc0ea8166803701b401f80630006067c00d80b701a1018e036803f0006067c0e182610a8e326435187110ce62aac1a68109024e088c0bb83e5048e0f3450b85930cb5006e0e3818104de06bc45c86a1003e006a01fc02700da00d40cf8199114900d601a803f0f8a017600881630f8100fe01a8003007e20cc3bc884300ba028c01f803510660044013880880bb00fc01a8833000603940ae805d0386151c00888090186246427e86fb0d5223ea02ec83301ca05740088809018607d40a9403f806a01b401f8169000500fe01a806d00060174032806f0022067c06181f500cd00d601a8163006a1f0403680030fae1d2c3e38543007e11e40a285be807f00d43eb85430f8201b401f81cd0f821d2c3e3807a807f00d43eb803f00d9017e21681d1037a004c14185a911361ca439a88f701360a5a01fc5430f82000c11480130e961f1c2d4830b13aa022444d831904be09cc0e881bd0e521cd40bb81890d0e23dc0b080cf012e229a01ac0350f3a01b415c803f0005006e44b894109fe0e2400d403f9012229444e86a30d021b0445581c70ef22f3c5f283e3035e249458f812102620564385856f024e021201ac0db00da000c01f87430f1a009c13081c30aa200d41a981e30e6a06dc1f286770cc60c540da8222807f0ae406d40358aa220446378c5f056a0f4a00bc0c90281000e02f81b9002e018c01a805f007e02440d5807d000600d4178819f05be073c01780ad096101f62e3828504b5018e01a800300be0e142e381b902ca0cec058405f80060acc001803500160d3c077403580060aec01a4049819604a41aa4037829606aa01ac03500060af4159819f00be1f5c0ef80ad14061a044558a8500be1f5c00182b3033e00d415e81df015a280c3408603038e012401b814d034e093201bc0370006017c159819f00261f5c01a82bd03be02b4501867b0d0e22fc031802f0e0e01242a281c70d0222ac58f860310861de40f78853088e05cc43e8373011e114c053406381b201f40c540498566067c0e382bd0092077a02fc0030566067c01a805f015a150c13686830c8601fc615806280ff000c01b82b3033e00d402f807f04da1a04455867b0d0e23dc14085430e96004c204846308da120404787d101aa1224223824902de079c27c81d1018a2e1c2d284050b29023e0df812501f60df2031c19f086200bc06982db00c603640c5816d049e048c040c10505a901fe00182b3033e017c0568bf880bf000c159819f057a1e0c5328c4c806f000c159819f006a00dc43a87d700be01d60288ad480bf00fc3ce403996fe020201bc19f0006036c3e7854308fe02dc15e8783088210c43e880f1005d00d600180cb006e00d407980390376030c0a0832706de0d0413f805e8073067c0018035006e0af40e6803900ea1f5c2a18c6680eb0a040e680750a8e09945d6814d10a6284c0b9407581e615445f780d680730a043c1879d0a8e09945d68c39029a035c1c4878e806b000c159819f006e00e403a87d710ea02cc01a4075833e00dc0e6828111be1a04455816f050215440894039806e000c01c82bd03bd00e60cf8551007e31d43c14037806e000c065812901e60df41b78165011a03f40b54037804e00e40cf80370fae21d40288d43153d01ce028814c806f000c065812900c600bc0cf8543006e06fc03980b3023a10c201bc543033e000c065812900c600bc01b807398ea1f3a01bc543050202cc2208431006e1f4202dc543189e226c3e782310e6900e6013819f050200fc3c18a650f3a1e542a18038807f0af40014039948e00de20880d6800700e401b800303da074c057819e8077004404a4039806e000c0818095006e01b4001801300220a040ef878d0e861e5c28e854302ae1e3c0a18377085a06f4186813702a2227437b87010e6a0a5c08c856117fa0d7a01bc2bf0005002604f807280070024001801d82c6074c3e0400b83a6067a001c0090f8a) (ReplayFast.packedGroup 5 0x2c8c33d86810d0e1a4c51888ab0882060c18189d3047e06a40148003005500a62a28539050600042d780050642060c181823f005100ae07081d11a39000e00083211402000a00bc059002d001e0008025057a001a014c1a90219001e00280070129002e0028084800f001c6278005012a077c003800b00620532005c03303be02b400380130002280c140867b0d0223dc343869311560084005802f0a6a071c58f80010b5e004c0028321134e238c18189df019a077455e810d0a8a0da41d881c9009a1892005c1df015a001c0e3800505b60f1c4298ba3088e280c43e8681182a180c0ad802b02e6095400583bd0692039c363400b83260d4400540078002001c1fa82bd000e001401487d70a8600043c18035004e067c0a6859b0ace00441b880f30c7d00d60038783000a00a43eb8027033e0044019c0f301960ef2014c385047a2a4c01185c8804b011c03640118002338c136400b841a094a004c009000e2cc43e740098002011c15e806c800f000402382bb00d9000e0008567051216bc2cd8693117e242400182cb1826177c1ff810706f20fdc25c40058002011c003806c800716bc59f40018016009c0cf80250022002c0008003000a02b40bd84790a8616fc39a860702460414218802f01a601e2002c0050022002c00081db005e00cc0044005804a0014017800b012600dc374400580220a0c001854311361cd447b8295037a029402a87330dda1cc4360872903821a4c34385a90002002c009833f004217bc002816d031a065401482350e0e04b41f7808700e20672002c0110006150c44d872903821cd447b80a505060a5434380210276015439886c10b5200040058035025200dc1aa8255094e1f240a6800507de27fa01bc2bb000100d6094830901a603b41a8802f0502016444d80f70e6a041447b8a4100d500960cf8025189e0042012c025000100ce094811a8013034c094835504fa0022012c2bd05761e0a008c00b004e0044012880900020af43ce8003002a00c40a68cfa80630a040e381e5174600c409f80e90106061434740318d121a344a086030c8e072c27d40258016014c00040118002004443a82bd0f3a112c001401f8fae01cc3ce401180220034001800b00020e142e282ed05f2171c09c845b0265007605b8a030706320433d8681004a1a1c30188ab00710046000819f0022007443a82bd00ea1e7200ec00b0002006e094832b180e03e42e340118002002c008801585761f5a008c2bb0035002e00080078566002a002c289042a0182000c06d00020adc003400180020014001819f039a09a430080ba8003001c15b806d00220014001819f1382)) (q (ReplayFast.packedGroup 4 0x1e7400085a30e860014013819f0116150c05f81d8802f001400d400f857a1d0a003c00308960004204804700da0014013819f000e000c00482bd089200741fe4007801e0014000804700da006c0038001008e01b4009c2bd0f39003e2258002800f001c0028027034a067a003c4090012000e0028001000e011c0368003001e21d405c832b02e9003e00180070002011c036800f05761f3a007c005028d000e000804700da0af40008007008e003c036800500060aec01380230026118c00b8005004e067c0e3801e802f001400085a30a861d2c2db872f0dee2c5c3e480bf0299004e06581290026005c01640138196004c0244023800a0004003804700da0aec013819f001e00bc14083a3000a009c0cf805b0f05007e00085a30081004e09481110119003e0ef80050002011c036809500060aec226801f025204ba001c0010006168c0028027082a067a001c1df000a0004023806d012a000c009844d00a2008c00786df029a0d2c17c8044804711340f6801f803e214a009c001008e01b4002801305761f5c011834b001d004e000804700da0aec36f87d6800700bc0018005012a071c063867b0d0222ac27d80050002025400982830b5e28c4349800500520252001c00308fe03040cf80b70201000e00085af000a077c04a80130506) (ReplayFast.packedGroup 3 0xb000e000c002800d0012009c0cf80010f2a32545d1800e8003001c02b8000801f001c0068003089e10ca006c00d0182067c0008025000a0af400780530016000400181c7022e1e740568ba2801f0004012800500a600040018025008e002c00280110026003c2d18c930a8602fa008c001004a002c00880148017000401280170036000c000801d15a6002c0178b93003221f200ec001000a0074013819f0b360cfc006801f00422ed44fc401f8002159c2a180030b46001405f85b701c61c3448484cf1641007600d8005004e067c018800c8037005c006833f057a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295019 : (runProg 6 (evenMask 217) (s2295019,get4 s2295019 0) p2295019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h56 h58 h60 h64 h66 h73 h113 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2295019 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4025,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1025,(R u57 Z2074 57),Z3333⟩,⟨⟨(R u7 Z340 7),Z4148,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 (R u27 Z1239 27) 57),Z2349,Z3568⟩,⟨(R u92 Z586 92),Z1547,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3787⟩,⟨Z774,Z1818,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4064,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1100 u30 30),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3395⟩,⟨Z440,(R u27 Z1353 27),Z2373,Z3615⟩,⟨Z659,(R u27 Z1566 27),Z2700,Z3854⟩,⟨Z809,(R u101 Z1892 101),(R u57 (R u27 Z3015 27) 57),Z3960⟩⟩,⟨⟨⟨Z185,Z4093,Z185,Z185⟩,(R u7 Z1145 7),(R u44 Z2227 44),Z3452⟩,⟨Z482,(R u92 (R Z1441 u91 91) 92),Z2414,Z3668⟩,⟨Z704,Z1614,Z2762,Z3886⟩,⟨Z876,(R u101 Z1934 101),Z3204,Z3981⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4119,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1193,(R (R Z2325 u105 105) u125 125),Z3514⟩,⟨(R (R Z540 u73 73) u91 91),Z1531,Z2463,Z3746⟩,⟨(R u71 Z742 71),(R u50 Z1726 50),(R u56 Z2807 56),Z3915⟩,⟨(R u27 Z922 27),Z2011,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1049 u5 5),Z2117,Z3341⟩,⟨⟨Z360,Z4161,Z360,Z360⟩,(R u57 (R u27 Z1248 27) 57),Z2358,Z3574⟩,⟨Z605,Z1553,(R (R Z2616 u49 49) u52 52),Z3823⟩,⟨Z778,(R u44 Z1833 44),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1115,(R u44 Z2177 44),Z3408⟩,⟨Z446,(R (R u27 Z1362 27) u28 28),Z2379,Z3619⟩,⟨(R Z678 u30 30),(R u27 Z1572 27),(R u37 Z2716 37),Z3873⟩,⟨(R u1 Z823 1),Z1905,(R u57 Z3112 57),Z3965⟩⟩,⟨⟨⟨Z261,Z4104,Z261,Z261⟩,(R u71 Z1158 71),(R u44 Z2234 44),Z3469⟩,⟨(R (R Z490 u66 66) u73 73),(R Z1469 u30 30),Z2432,Z3679⟩,⟨(R u7 Z714 7),(R (R Z1630 u30 30) u64 64),(R u56 Z2767 56),Z3898⟩,⟨(R u50 Z880 50),(R u101 Z1939 101),(R (R Z3208 u125 125) u128 128),Z3987⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4129,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 Z1197 56),Z2333,Z3522⟩,⟨Z548,Z1535,(R (R Z2484 u108 108) u128 128),Z3756⟩,⟨(R u71 Z749 71),(R u50 Z1731 50),(R u56 Z2813 56),Z3921⟩,⟨(R u27 Z935 27),(R u56 Z2027 56),(R (R Z3263 u123 123) u125 125),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1056,(R u44 Z2128 44),Z3372⟩,⟨(R u71 Z369 71),Z1288,Z2365,Z3579⟩,⟨Z628,Z1557,(R u116 (R u113 Z2623 113) 116),Z3828⟩,⟨Z791,(R Z1866 u108 108),(R u57 Z2925 57),Z3949⟩⟩,⟨⟨⟨Z153,Z4074,Z153,Z153⟩,Z1127,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3427⟩,⟨Z454,(R (R u27 Z1366 27) u28 28),Z2388,Z3644⟩,⟨Z689,Z1583,(R u113 (R u101 Z2738 101) 113),Z3877⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1910 37),(R u57 Z3123 57),Z3970⟩⟩,⟨⟨⟨Z267,Z4109,Z267,Z267⟩,(R u71 Z1175 71),(R (R u44 Z2247 44) u60 60),Z3500⟩,⟨(R u27 Z499 27),(R (R Z1495 u89 89) u125 125),Z2439,Z3696⟩,⟨(R u7 Z722 7),(R u92 Z1638 92),(R u50 Z2771 50),Z3902⟩,⟨(R u50 Z884 50),(R u37 (R u7 Z1962 7) 37),Z3226,Z3991⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4133,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 Z1201 56),Z2341,Z3528⟩,⟨Z557,Z1539,(R u121 (R u113 Z2529 113) 121),Z3764⟩,⟨Z761,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2843,Z3925⟩,⟨Z973,Z2033,Z3321,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4057,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,(R Z2142 u58 58),Z3385⟩,⟨(R u1 Z392 1),(R (R Z1312 u28 28) u58 58),Z2369,Z3596⟩,⟨(R (R Z651 u69 69) u73 73),Z1562,(R u124 (R u116 Z2681 116) 124),Z3833⟩,⟨Z800,(R u37 Z1885 37),(R u57 Z3011 57),Z3953⟩⟩,⟨⟨⟨Z160,Z4082,Z160,Z160⟩,(R u7 Z1135 7),(R (R Z2221 u108 108) u123 123),Z3443⟩,⟨Z460,(R u124 (R u92 Z1436 92) 124),Z2404,Z3661⟩,⟨Z699,Z1595,(R u56 (R u50 Z2754 50) 56),Z3881⟩,⟨(R u50 Z868 50),(R u37 Z1914 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3975⟩⟩,⟨⟨⟨Z287,Z4115,Z287,Z287⟩,(R u56 Z1186 56),(R u37 Z2291 37),Z3508⟩,⟨(R u27 Z509 27),(R (R Z1499 u89 89) u125 125),(R u44 Z2448 44),Z3713⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1672 1) 37),Z2799,Z3908⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 (R u71 Z1988 71) 101),(R Z3234 u64 64),Z3998⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4140,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1210,Z2345,Z3545⟩,⟨(R Z567 u28 28),Z1543,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3780⟩,⟨Z770,Z1787,(R Z2855 u120 120),Z3935⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2060 u120 120),Z3325,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4026,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1028,(R u57 Z2076 57),Z3335⟩,⟨⟨(R u7 Z342 7),Z4151,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1242 57),Z2351,Z3569⟩,⟨(R Z594 u108 108),Z1548,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3789⟩,⟨Z775,Z1822,(R u56 (R Z2882 u52 52) 56),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4065,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1102 u30 30),(R (R Z2168 u105 105) u122 122),Z3397⟩,⟨Z441,(R u27 Z1355 27),Z2374,Z3616⟩,⟨(R Z675 u30 30),Z1568,(R u37 Z2703 37),Z3861⟩,⟨Z811,(R u101 Z1896 101),(R u57 Z3106 57),Z3961⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4099,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1146 7),(R u44 Z2228 44),Z3456⟩,⟨Z485,Z1447,Z2418,Z3670⟩,⟨(R u7 Z707 7),(R (R Z1627 u28 28) u30 30),(R u56 (R u50 Z2764 50) 56),Z3895⟩,⟨(R u50 Z877 50),(R u101 Z1936 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3983⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4122,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1194,Z2329,Z3515⟩,⟨(R (R Z545 u73 73) u91 91),Z1532,Z2465,Z3752⟩,⟨(R u71 Z745 71),(R u50 Z1728 50),(R u56 Z2808 56),Z3916⟩,⟨Z924,(R u56 Z2023 56),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4033,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1050,(R u44 Z2119 44),Z3351⟩,⟨⟨(R u71 Z362 71),Z4167,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u27 Z1250 27) 57),Z2359,Z3575⟩,⟨Z606,(R u27 Z1554 27),(R (R Z2618 u49 49) u52 52),Z3825⟩,⟨Z780,(R u116 Z1847 116),(R u57 Z2919 57),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4070,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1123,(R u44 Z2179 44),Z3412⟩,⟨Z450,(R (R u27 Z1363 27) u28 28),Z2380,Z3620⟩,⟨Z679,Z1577,(R u101 Z2729 101),Z3874⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),(R u57 Z3116 57),Z3966⟩⟩,⟨⟨⟨Z264,Z4105,Z264,Z264⟩,(R u71 Z1163 71),(R u44 Z2236 44),Z3471⟩,⟨Z493,(R Z1470 u30 30),Z2434,Z3689⟩,⟨(R u7 Z716 7),(R (R Z1631 u28 28) u64 64),(R u56 Z2768 56),Z3899⟩,⟨Z881,(R u101 Z1940 101),(R (R Z3209 u122 122) u125 125),Z3988⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4130,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u56 Z1198 56),Z2335,Z3524⟩,⟨(R u44 Z550 44),Z1536,(R (R Z2486 u108 108) u128 128),Z3757⟩,⟨(R u71 Z751 71),(R u50 Z1732 50),(R u56 Z2815 56),Z3922⟩,⟨Z940,(R u56 Z2028 56),Z3317,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1058,(R u44 Z2130 44),Z3373⟩,⟨(R u71 Z370 71),(R (R Z1309 u28 28) u30 30),Z2366,Z3589⟩,⟨Z635,(R u27 Z1558 27),(R u116 Z2626 116),Z3829⟩,⟨Z794,(R u37 Z1874 37),(R u57 Z2928 57),Z3950⟩⟩,⟨⟨⟨Z155,Z4077,Z155,Z155⟩,Z1128,(R (R Z2218 u105 105) u108 108),Z3433⟩,⟨Z456,(R u124 (R u92 Z1433 92) 124),Z2392,Z3645⟩,⟨Z690,Z1588,(R u101 Z2742 101),Z3878⟩,⟨Z864,(R u37 Z1911 37),(R u57 Z3124 57),Z3971⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4112,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1177,Z2276,Z3501⟩,⟨Z500,(R (R Z1496 u89 89) u125 125),(R u44 Z2442 44),Z3707⟩,⟨(R u7 Z723 7),(R u92 Z1644 92),(R u50 Z2772 50),Z3903⟩,⟨Z885,(R u37 (R u7 Z1971 7) 37),Z3231,Z3992⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4135,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u56 Z1202 56),Z2342,Z3530⟩,⟨(R u44 Z559 44),Z1540,(R u121 (R u113 Z2532 113) 121),Z3775⟩,⟨Z762,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2847,Z3926⟩,⟨(R (R Z992 u28 28) u52 52),Z2048,Z3322,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4058,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1088,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3386⟩,⟨(R u1 Z396 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2370,Z3610⟩,⟨Z652,Z1563,(R u124 (R u116 Z2682 116) 124),Z3835⟩,⟨Z802,(R u37 (R Z1888 u5 5) 37),(R u57 (R u27 Z3012 27) 57),Z3955⟩⟩,⟨⟨⟨Z161,Z4085,Z161,Z161⟩,(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),Z3445⟩,⟨Z462,(R u124 (R u92 Z1438 92) 124),Z2408,Z3663⟩,⟨Z701,(R Z1600 u91 91),(R u56 Z2755 56),Z3882⟩,⟨Z869,Z1931,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3978⟩⟩,⟨⟨⟨Z293,Z4116,Z293,Z293⟩,Z1187,(R u101 Z2304 101),Z3509⟩,⟨(R u27 Z512 27),Z1528,Z2450,Z3715⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),(R (R Z2800 u114 114) u120 120),Z3909⟩,⟨(R (R Z914 u66 66) u114 114),(R u101 (R u71 Z1997 71) 101),(R Z3235 u64 64),Z3999⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4142,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1220,Z2346,Z3563⟩,⟨Z573,Z1544,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3783⟩,⟨Z771,Z1799,(R u56 Z2863 56),Z3936⟩,⟨(R u116 (R u92 Z1011 92) 116),(R Z2061 u120 120),Z3327,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4027,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1032,(R u57 Z2080 57),Z3337⟩,⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1244 57),Z2353,Z3570⟩,⟨Z599,Z1549,Z2594,Z3792⟩,⟨Z776,Z1825,(R (R u56 Z2883 56) u64 64),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4067,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R (R Z2169 u108 108) u122 122),Z3401⟩,⟨Z443,(R u27 Z1358 27),Z2375,Z3617⟩,⟨(R Z676 u30 30),Z1569,(R u37 Z2710 37),Z3866⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R u57 Z3110 57),Z3962⟩⟩,⟨⟨⟨Z247,Z4101,Z247,Z247⟩,(R u7 Z1148 7),(R u44 Z2230 44),Z3458⟩,⟨(R (R Z487 u66 66) u73 73),Z1461,Z2420,Z3674⟩,⟨(R u7 Z710 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 (R u50 Z2765 50) 56),Z3896⟩,⟨Z878,(R u101 Z1937 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z3984⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4123,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u56 Z1195 56),Z2330,Z3517⟩,⟨Z546,Z1533,(R (R Z2482 u108 108) u128 128),Z3754⟩,⟨(R u71 Z746 71),(R u50 Z1729 50),(R u56 Z2810 56),Z3918⟩,⟨(R u27 Z926 27),(R u56 Z2025 56),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4050,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1051,Z2122,Z3352⟩,⟨(R u71 Z366 71),(R u57 (R u27 Z1251 27) 57),Z2361,Z3577⟩,⟨Z609,Z1555,(R Z2619 u52 52),Z3826⟩,⟨Z787,Z1848,(R u57 Z2922 57),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1124,Z2183,Z3424⟩,⟨Z452,(R (R u27 Z1364 27) u28 28),Z2382,Z3632⟩,⟨Z683,Z1581,(R u113 (R u101 Z2732 101) 113),Z3875⟩,⟨(R u65 Z843 65),(R u37 Z1908 37),(R u57 Z3117 57),Z3968⟩⟩,⟨⟨⟨Z265,Z4106,Z265,Z265⟩,(R u71 Z1165 71),(R u44 Z2238 44),Z3475⟩,⟨(R u27 Z496 27),(R Z1472 u30 30),Z2435,Z3690⟩,⟨(R u7 Z719 7),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2769 56),Z3900⟩,⟨(R u50 Z882 50),(R u101 Z1941 101),Z3211,Z3989⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4131,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1199,Z2339,Z3525⟩,⟨Z551,Z1537,(R (R Z2487 u108 108) u128 128),Z3762⟩,⟨Z758,Z1734,Z2817,Z3923⟩,⟨Z970,(R u56 Z2030 56),Z3318,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4055,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1060,(R u44 Z2132 44),Z3382⟩,⟨Z386,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2367,Z3591⟩,⟨(R (R Z646 u69 69) u73 73),(R u27 Z1559 27),(R u116 Z2630 116),Z3830⟩,⟨Z798,(R u37 Z1876 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3951⟩⟩,⟨⟨⟨Z157,Z4078,Z157,Z157⟩,Z1129,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3434⟩,⟨Z457,(R u92 Z1434 92),Z2394,Z3647⟩,⟨Z691,Z1589,(R u113 (R u101 Z2745 101) 113),Z3879⟩,⟨Z865,(R u37 Z1912 37),Z3158,Z3972⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4113,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1182,(R u37 Z2278 37),Z3503⟩,⟨(R u27 Z503 27),(R Z1497 u125 125),Z2444,Z3708⟩,⟨(R u7 Z725 7),(R Z1656 u128 128),Z2773,Z3904⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),(R Z3232 u64 64),Z3994⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4138,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1203,Z2343,Z3531⟩,⟨(R u44 Z561 44),Z1541,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3776⟩,⟨Z764,Z1765,Z2850,Z3929⟩,⟨(R (R Z994 u28 28) u52 52),Z2052,Z3323,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4060,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1097 u30 30),(R (R Z2165 u105 105) u108 108),Z3388⟩,⟨(R u1 Z398 1),(R u92 Z1326 92),Z2371,Z3613⟩,⟨Z654,(R u27 Z1564 27),(R u124 (R u116 Z2693 116) 124),Z3837⟩,⟨Z804,(R u101 Z1889 101),(R u57 Z3013 57),Z3958⟩⟩,⟨⟨⟨Z163,Z4087,Z163,Z163⟩,(R u7 Z1139 7),(R u44 Z2224 44),Z3446⟩,⟨Z478,(R u124 (R u92 Z1439 92) 124),Z2409,Z3665⟩,⟨Z702,(R Z1604 u91 91),(R u56 Z2757 56),Z3883⟩,⟨(R u50 Z873 50),(R u101 Z1932 101),(R (R Z3183 u30 30) u58 58),Z3979⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4117,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u56 Z1189 56),(R u101 Z2311 101),Z3510⟩,⟨Z515,Z1529,(R u44 Z2453 44),Z3725⟩,⟨(R u71 Z739 71),Z1712,(R (R Z2802 u114 114) u120 120),Z3910⟩,⟨(R u27 Z919 27),(R u101 (R u71 Z1999 71) 101),(R Z3236 u64 64),Z4001⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4145,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1222,Z2347,Z3564⟩,⟨(R u92 Z578 92),Z1545,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3784⟩,⟨Z772,(R Z1814 u97 97),(R u56 Z2869 56),Z3937⟩,⟨(R u116 (R u92 Z1014 92) 116),(R u57 Z2067 57),Z3328,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1046 u5 5),(R u57 Z2083 57),Z3339⟩,⟨⟨(R u7 Z344 7),Z4160,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1245 57),Z2356,Z3572⟩,⟨Z602,Z1550,(R (R Z2615 u49 49) u52 52),Z3820⟩,⟨Z777,Z1831,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1109,Z2170,Z3405⟩,⟨Z444,(R u27 Z1359 27),Z2377,Z3618⟩,⟨(R Z677 u30 30),(R u27 Z1571 27),(R u37 Z2714 37),Z3868⟩,⟨(R u1 Z817 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3111 57),Z3964⟩⟩,⟨⟨⟨Z258,Z4103,Z258,Z258⟩,(R u7 Z1149 7),(R u44 Z2232 44),Z3462⟩,⟨(R (R Z488 u66 66) u73 73),(R Z1468 u30 30),Z2430,Z3675⟩,⟨(R u7 Z713 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 (R u50 Z2766 50) 56),Z3897⟩,⟨(R u50 Z879 50),(R u101 Z1938 101),(R (R (R Z3207 u122 122) u125 125) u128 128),Z3985⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4128,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1196,Z2332,Z3519⟩,⟨Z547,Z1534,(R Z2483 u108 108),Z3755⟩,⟨(R u71 Z748 71),Z1730,(R u56 Z2811 56),Z3920⟩,⟨(R u27 Z932 27),Z2026,(R (R Z3262 u123 123) u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4051,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1054,Z2124,Z3353⟩,⟨(R u71 Z368 71),(R u57 Z1254 57),Z2362,Z3578⟩,⟨(R Z621 u5 5),Z1556,(R u116 (R u113 Z2621 113) 116),Z3827⟩,⟨Z788,(R u116 Z1850 116),(R u57 Z2924 57),Z3948⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,Z1126,Z2185,Z3425⟩,⟨Z453,(R (R u27 Z1365 27) u28 28),Z2385,Z3635⟩,⟨Z685,Z1582,(R u101 Z2736 101),Z3876⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1909 37),(R u57 Z3118 57),Z3969⟩⟩,⟨⟨⟨Z266,Z4107,Z266,Z266⟩,(R u71 Z1171 71),(R u44 Z2241 44),Z3496⟩,⟨Z497,(R Z1494 u89 89),(R u44 Z2436 44),Z3691⟩,⟨(R u7 Z720 7),(R u92 Z1633 92),(R u50 Z2770 50),Z3901⟩,⟨(R u50 Z883 50),Z1958,Z3225,Z3990⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4132,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1200 56),Z2340,Z3527⟩,⟨(R u44 Z555 44),Z1538,(R u121 (R u113 Z2525 113) 121),Z3763⟩,⟨Z759,Z1749,Z2832,Z3924⟩,⟨Z971,(R u56 Z2031 56),Z3319,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4056,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1072 u69 69),Z2135,Z3384⟩,⟨(R u1 Z389 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2368,Z3593⟩,⟨(R (R Z647 u69 69) u73 73),(R u27 Z1560 27),(R u113 Z2632 113),Z3832⟩,⟨Z799,(R u37 Z1883 37),(R u57 Z3010 57),Z3952⟩⟩,⟨⟨⟨Z158,Z4079,Z158,Z158⟩,(R u7 Z1132 7),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3437⟩,⟨Z459,(R u124 (R u92 Z1435 92) 124),Z2401,Z3651⟩,⟨Z696,Z1594,Z2753,Z3880⟩,⟨Z866,(R u37 Z1913 37),(R (R Z3179 u58 58) u64 64),Z3973⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4114,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1184,(R u37 Z2285 37),Z3505⟩,⟨(R u27 Z505 27),(R (R Z1498 u89 89) u125 125),(R u44 Z2446 44),Z3710⟩,⟨Z728,(R u37 (R u1 Z1666 1) 37),Z2788,Z3907⟩,⟨Z895,(R u37 (R u7 Z1974 7) 37),(R Z3233 u64 64),Z3997⟩⟩,⟨⟨⟨Z334,Z4139,Z334,Z334⟩,Z1209,Z2344,Z3534⟩,⟨(R u44 Z564 44),Z1542,(R u50 Z2560 50),Z3778⟩,⟨Z768,Z1773,(R Z2853 u120 120),Z3930⟩,⟨(R (R Z995 u28 28) u52 52),Z2055,Z3324,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4063,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1098 u30 30),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3390⟩,⟨Z410,(R (R Z1339 u89 89) u122 122),Z2372,Z3614⟩,⟨Z656,(R u27 Z1565 27),(R (R u116 (R Z2696 u114 114) 116) u120 120),Z3841⟩,⟨Z805,(R u101 Z1891 101),(R u57 (R u27 Z3014 27) 57),Z3959⟩⟩,⟨⟨⟨Z164,Z4089,Z164,Z164⟩,(R u7 Z1141 7),(R u44 Z2225 44),Z3449⟩,⟨Z479,(R u124 (R u92 Z1440 92) 124),Z2411,Z3666⟩,⟨Z703,Z1606,(R u50 Z2760 50),Z3884⟩,⟨Z875,(R u101 Z1933 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3980⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4118,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u56 Z1191 56),(R u101 Z2317 101),Z3512⟩,⟨Z526,Z1530,(R Z2459 u64 64),Z3742⟩,⟨(R u71 Z740 71),(R u50 Z1724 50),Z2806,Z3913⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),Z3237,Z4002⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4146,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1233 u120 120),Z2348,Z3566⟩,⟨(R u92 Z584 92),Z1546,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3786⟩,⟨Z773,(R Z1817 u97 97),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3938⟩,⟨Z1023,(R u57 Z2070 57),Z3331,Z4024⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295019 ok2295019)
