import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2475756 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (lf 106113677893777) (lf 69823216705567) (lf 486445941139210276)) (node (node (lf 112710479126669) (lf 1638472) (lf 112710479126669) (lf 112710479126669)) (lf 127005875364007) (lf 468418346611146760) (lf 13429788191944845393964)) (node (lf 702645114753925252) (lf 8707655931444491223180) (lf 5704818709) (lf 1108019663920054450)) (node (lf 120409073868947) (lf 34638307581975) (lf 5704884253) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3342685) (lf 4630683653) (lf 4630683653)) (lf 11208532131) (lf 106115221553312) (lf 9076870068535266394310)) (node (node (lf 2214731789) (lf 116560715481146) (lf 2214731789) (lf 2214731789)) (lf 128105521160359) (lf 1925325) (lf 139104127393965)) (node (lf 87421443301523) (lf 11745452199) (lf 531476438915366934) (lf 17114783975)) (node (lf 87971467575436) (lf 106115288719513) (lf 12913153249393756520478) (lf 3211543))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 10773348923200854310916) (lf 117111747322053) (lf 7047028777)) (node (node (lf 14027071633) (lf 138551887888456) (lf 14027071633) (lf 14027071633)) (lf 129204361732267) (lf 1062963875027648652) (lf 16040960209)) (node (lf 18143619768329) (lf 106114751783085) (lf 123709622509721) (lf 8389615725)) (node (lf 10805829783) (lf 12550815914) (lf 6510338081) (lf 3326245))) (node (node (node (lf 110511187435657) (lf 116559507521576) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 56630687899719) (lf 8255299691)) (node (lf 15944596496403) (lf 59926672416805) (lf 1008921229187940496) (lf 1007699)) (node (lf 7969822186296669536392) (lf 1466419) (lf 14967070875) (lf 572022031244836926)) (node (lf 35736342700049) (lf 11658900736126696767532) (lf 6778806307) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 96114251527134608856825886) (lf 9003056068993060733092)) (node (node (lf 918820095555379332) (lf 1867876) (lf 918820095555379332) (lf 918820095555379332)) (lf 1035927981531652258) (lf 128106595147913) (lf 139104127639781)) (node (lf 1237015) (lf 3288719403) (lf 119311307415701) (lf 138554908639444)) (node (lf 1286173) (lf 531454995955236886) (lf 12839492374438240419868) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 15235113123) (lf 106115221553312) (lf 9076870068535266164902)) (node (node (lf 5435957257) (lf 126456320278586) (lf 5435957257) (lf 5435957257)) (lf 8560081976655523119240) (lf 5436448837) (lf 69826438291503)) (node (lf 118208171548823) (lf 1450033) (lf 119311441649815) (lf 16577781943)) (node (lf 2214846491) (lf 105565532897432) (lf 140202833862875) (lf 3195163))) (node (node (node (lf 40134926016521) (lf 92369446043676) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552453) (lf 117111478853765) (lf 15638257865)) (node (node (lf 1543675923) (lf 125358687682646) (lf 1543675923) (lf 1543675923)) (lf 102816082649251) (lf 53331750363153) (lf 15906513073)) (node (lf 17593863929864) (lf 12953460911) (lf 119311307448473) (lf 16980541676)) (node (lf 14966579351) (lf 102816283967642) (lf 123710025179345) (lf 3326247))) (node (node (node (lf 900803498022609028) (lf 138549740404776) (lf 900803498022609028) (lf 900803498022609028)) (lf 56628540203047) (lf 127008023060679) (lf 15906726059)) (node (lf 46731190542357) (lf 59927477723173) (lf 6107619411) (lf 679987)) (node (lf 32437539397651) (lf 3959840803) (lf 8389402715) (lf 17114710238)) (node (lf 87045020344130017658339344) (lf 35738356244527) (lf 15772459235) (lf 3211583)))) (node (node (node (node (lf 1089541) (lf 3227987) (lf 1089541) (lf 1089541)) (lf 1335331) (lf 35738356260897) (lf 61029808365639)) (node (node (lf 385041) (lf 102266795671606) (lf 385041) (lf 385041)) (lf 26940786663433) (lf 8560226109437932765320) (lf 15906676941)) (node (lf 47830836387863) (lf 4228243499) (lf 9002984002601856041108) (lf 974935)) (node (lf 4093911069) (lf 135801968320663) (lf 69825498701915) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (lf 55528088969251) (lf 55531042054213) (lf 57731273498697)) (node (node (lf 2951695242168969035784) (lf 117660629778496) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1400875) (lf 5167947789) (lf 17114718443)) (node (lf 118209782210711) (lf 35737416605737) (lf 9076798002144061571222) (lf 8389615707)) (node (lf 2080595991) (lf 34638710399027) (lf 140202833862815) (lf 3178785))) (node (node (node (lf 9740205152083120300036) (lf 109961632350236) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 774711505958748292) (lf 125907840311429) (lf 15638241449)) (node (node (lf 3422740499) (lf 126458870415456) (lf 3422740499) (lf 3422740499)) (lf 1053937981860438178) (lf 14027432137) (lf 130857723101360)) (node (lf 119307280507029) (lf 106114751766673) (lf 977398781112287384) (lf 2089087)) (node (lf 35736342749209) (lf 33539064438813) (lf 123709958062288) (lf 3260721))) (node (node (node (lf 24740957921293) (lf 109962706092076) (lf 24740957921293) (lf 24740957921293)) (lf 96218610196643) (lf 1646665) (lf 68726792478821)) (node (lf 10182981046450943836164) (lf 3984766962290204688396) (lf 14698586323) (lf 2007251)) (node (lf 87421711769747) (lf 12282388643) (lf 8389353501) (lf 3187075)) (node (lf 106113677910173) (lf 35738356211743) (lf 15772442787) (lf 3195205)))) (node (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (lf 2886000675) (lf 35738289143840) (lf 4353900032388126785574)) (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 468400752277372936) (lf 876621) (lf 15906480301)) (node (lf 47832447049751) (lf 7449600047) (lf 52232641470535) (lf 8523800631)) (node (lf 88521223397517) (lf 9076626847213796245654) (lf 69825498701855) (lf 3326223))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969221) (lf 55531042021381) (lf 57731273269289)) (node (node (lf 14026940557) (lf 117661166649416) (lf 14026940557) (lf 14026940557)) (lf 10994736874783114616866) (lf 15906513101) (lf 17114718383)) (node (lf 963870386419851410) (lf 11215908654132681343016) (lf 123709622509781) (lf 8523833403)) (node (lf 6375596055) (lf 4501284810151336165402) (lf 1144037465621479582) (lf 3178789))) (node (node (node (lf 92919001325701) (lf 1376296) (lf 92919001325701) (lf 92919001325701)) (lf 1026915284316102788) (lf 1026932878649892996) (lf 7449976939)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 33538124898341) (lf 14027432081) (lf 974947)) (node (lf 119309428007049) (lf 12953460905) (lf 745555) (lf 572024230805094494)) (node (lf 35736342732825) (lf 68723839311917) (lf 123709555343520) (lf 3309875))) (node (node (node (lf 9887797121271134789636) (lf 126455380754476) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127005338443943) (lf 44535120437257) (lf 68726792429613)) (node (lf 86321931657349) (lf 97318390292621) (lf 981902380739747986) (lf 2023603)) (node (lf 120407060603027) (lf 1499191) (lf 8389402701) (lf 3260675)) (node (lf 123708011454623) (lf 34638576148527) (lf 486445941139456068) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (lf 123705863938193) (lf 69823216672815) (lf 9003074085041039229124)) (node (node (lf 95118293049477) (lf 1736788) (lf 95118293049477) (lf 95118293049477)) (lf 819750800968704162) (lf 119310502125765) (lf 15906726117)) (node (lf 954848893111279762) (lf 1062946280693907596) (lf 46734747664404) (lf 16980549861)) (node (lf 837756402579759250) (lf 279253416822489110) (lf 8389304349) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3162463) (lf 4630814725) (lf 4630814725)) (lf 11476967587) (lf 12953518256) (lf 9076870068535266394278)) (node (node (lf 5435957261) (lf 117660227125306) (lf 5435957261) (lf 5435957261)) (lf 128105521160357) (lf 1925339) (lf 1957999)) (node (lf 100615582834835) (lf 16040452267) (lf 531472590289027094) (lf 17114783959)) (node (lf 86321998758028) (lf 101717107875993) (lf 12913288357932669026334) (lf 3227927))) (node (node (node (lf 40134925950981) (lf 94568200896536) (lf 40134925950981) (lf 40134925950981)) (lf 95119098552483) (lf 125907840344261) (lf 15638257893)) (node (node (lf 14027202705) (lf 139651399532616) (lf 14027202705) (lf 14027202705)) (lf 102815948431523) (lf 1712209) (lf 16040960177)) (node (lf 17593863946260) (lf 11879702701) (lf 119311441666201) (lf 8389500989)) (node (lf 14966595743) (lf 12550815898) (lf 53332689952801) (lf 3211559))) (node (node (node (lf 110512261177481) (lf 117659019165736) (lf 110512261177481) (lf 110512261177481)) (lf 56628003282983) (lf 179226167279687) (lf 7449960491)) (node (lf 46730922074131) (lf 59927477755949) (lf 1728595) (lf 1007667)) (node (lf 7969822190145161576584) (lf 3959873587) (lf 14698569883) (lf 140204243271902)) (node (lf 53328528744465) (lf 11658900736126696767516) (lf 7181492323) (lf 3309885)))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 96114251522628260181950494) (lf 9003074083391570215076)) (node (node (lf 918828891648401540) (lf 1884262) (lf 918828891648401540) (lf 918828891648401540)) (lf 1384489) (lf 114912455598217) (lf 130307900350637)) (node (lf 30238247673875) (lf 3288719399) (lf 1098997070630109380) (lf 2023543)) (node (lf 2214830107) (lf 531458844581478422) (lf 12839492371139302883356) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (lf 8338730055520019054755) (lf 106115221553312) (lf 9076870067985174806694)) (node (node (lf 3288604689) (lf 138550948364346) (lf 3288604689) (lf 3288604689)) (lf 8560118005452542083208) (lf 663629) (lf 1648378493627318318)) (node (lf 118209782161559) (lf 26941189365801) (lf 122609976533143) (lf 16577650871)) (node (lf 2214846487) (lf 101717040758936) (lf 123710025195679) (lf 3244315))) (node (node (node (lf 40134926082057) (lf 94568469331996) (lf 40134926082057) (lf 40134926082057)) (lf 125905692598437) (lf 125907571875973) (lf 15638257833)) (node (node (lf 3422724115) (lf 126458199326806) (lf 3422724115) (lf 3422724115)) (lf 129204361715875) (lf 1513254010118275088) (lf 130857723298000)) (node (lf 88520954929301) (lf 106114751766697) (lf 123709622395033) (lf 2072820)) (node (lf 999887088878043286) (lf 35738222026797) (lf 123710025179297) (lf 3195179))) (node (node (node (lf 900812294115631236) (lf 1409068) (lf 900812294115631236) (lf 900812294115631236)) (lf 10846928735012546469922) (lf 14362935495) (lf 16040943787)) (node (lf 46730922074117) (lf 2213825486369090469900) (lf 5839151123) (lf 549504032302579762)) (node (lf 10404368998033204142098) (lf 3959840787) (lf 6510305309) (lf 140204243271902)) (node (lf 87046200935750735069642768) (lf 35738356244511) (lf 15369789603) (lf 3277119)))) (node (node (node (node (lf 872488965) (lf 3277139) (lf 872488965) (lf 872488965)) (lf 2617548835) (lf 35738356162593) (lf 61029808136231)) (node (node (lf 385055) (lf 105565330604086) (lf 385055) (lf 385055)) (lf 26940786647049) (lf 8560262138234951729288) (lf 15906676909)) (node (lf 47832447000599) (lf 7449468971) (lf 1098995421161226388) (lf 974903)) (node (lf 4093878293) (lf 828762948696850582) (lf 53332690034719) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 55528357404707) (lf 46734143692805) (lf 57731273498665)) (node (node (lf 9731940489) (lf 138551351017536) (lf 9731940489) (lf 9731940489)) (lf 32438747504683) (lf 893005) (lf 16040943791)) (node (lf 819742003801809042) (lf 26941055115281) (lf 9076770979996205891734) (lf 8389615675)) (node (lf 4228112411) (lf 34638710399019) (lf 140202699612375) (lf 3211553))) (node (node (node (lf 84122371432581) (lf 117658213859356) (lf 84122371432581) (lf 84122371432581)) (lf 1026915284316102818) (lf 125908377182341) (lf 128108474212521)) (node (node (lf 5570224147) (lf 139653010145376) (lf 5570224147) (lf 5570224147)) (lf 1417261) (lf 114912724066449) (lf 130857454665904)) (node (lf 119307817394327) (lf 12953460909) (lf 1008925627905540248) (lf 69827243663455)) (node (lf 53328528793625) (lf 68723570860077) (lf 1013431976446263456) (lf 3309873))) (node (node (node (lf 24740957888517) (lf 117659287601196) (lf 24740957888517) (lf 24740957888517)) (lf 100616656707747) (lf 44535120453701) (lf 59930565189677)) (node (lf 86321931657363) (lf 3984766960640735870988) (lf 14295916691) (lf 2007219)) (node (lf 102815008792731) (lf 12282388627) (lf 6510256205) (lf 3195139)) (node (lf 123705863954589) (lf 69823350956087) (lf 1876069) (lf 3227973)))) (node (node (node (node (lf 1409392645) (lf 3195229) (lf 1409392645) (lf 1409392645)) (lf 3422871587) (lf 35738289045536) (lf 4353927054535982366758)) (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (lf 468400752277356552) (lf 876635) (lf 139104127590605)) (node (lf 10256632915856673923090) (lf 11879702699) (lf 47834326425623) (lf 7986798679)) (node (lf 720662262378037388) (lf 1107986675685179542) (lf 69825364451415) (lf 3195157))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 55528357404677) (lf 11953868503918762827780) (lf 7047258185)) (node (node (lf 10805715081) (lf 123158724870216) (lf 10805715081) (lf 10805715081)) (lf 10994736881380318601250) (lf 15906480325) (lf 140203773485287)) (node (lf 1253401) (lf 11215841098488869093392) (lf 119311441764553) (lf 8255266875)) (node (lf 6375858207) (lf 4501275802401721630746) (lf 1144037465621446814) (lf 3227941))) (node (node (node (lf 110511187370117) (lf 100066832859176) (lf 110511187370117) (lf 110511187370117)) (lf 1368103) (lf 1026937276696404100) (lf 7315742819)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 59926403964965) (lf 15101206729) (lf 974931)) (node (lf 6789122479188201341064) (lf 11879653521) (lf 1007707) (lf 572024230805094462)) (node (lf 35736342732817) (lf 68723839311901) (lf 1859683) (lf 3178813))) (node (node (node (lf 86321394720901) (lf 1490998) (lf 86321394720901) (lf 86321394720901)) (lf 127005875314855) (lf 468418346611163204) (lf 59930162339885)) (node (lf 117108525703317) (lf 130304007577771) (lf 1744981) (lf 1859795)) (node (lf 120409073885339) (lf 34638307680295) (lf 6510190621) (lf 3285391)) (node (lf 88521223381137) (lf 34638576148511) (lf 486445941139456036) (lf 3211591))))) (node (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (lf 123708011454621) (lf 69823216672799) (lf 9003074085041039229092)) (node (node (lf 112710479093893) (lf 1753174) (lf 112710479093893) (lf 112710479093893)) (lf 1035923583082487970) (lf 128107132035271) (lf 16980484331)) (node (lf 954846693886673028) (lf 1062946280693858444) (lf 119311307530437) (lf 16980549845)) (node (lf 981871590655615122) (lf 531458844581576742) (lf 8389238813) (lf 3227913))) (node (node (node (lf 2508919334607006007301) (lf 3211615) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11476983971) (lf 12953518240) (lf 8781695141208057757862)) (node (node (lf 2214731785) (lf 123157785346106) (lf 2214731785) (lf 2214731785)) (lf 6789194545579406164104) (lf 15705260236) (lf 69826438324327)) (node (lf 118207768879251) (lf 16040452263) (lf 531476438915268630) (lf 17114783927)) (node (lf 87971467526284) (lf 106115288604825) (lf 12913288357382577635358) (lf 3277079))) (node (node (node (lf 22541666230281) (lf 1245208) (lf 22541666230281) (lf 22541666230281)) (lf 125905424130211) (lf 112713432342661) (lf 128108608659657)) (node (node (lf 7674638256168252833928) (lf 126458065109076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129204227498147) (lf 53331750395977) (lf 16040730801)) (node (lf 13745371906056) (lf 106114751783081) (lf 123709622493385) (lf 68727664902204)) (node (lf 10671579287) (lf 12550750362) (lf 6510223393) (lf 3227943))) (node (node (node (lf 110512261243017) (lf 125355600674856) (lf 110512261243017) (lf 110512261243017)) (lf 56628540153895) (lf 179227241021511) (lf 4501501009324950700074)) (node (lf 46731190509587) (lf 59926672416781) (lf 5839167571) (lf 811091)) (node (lf 7969822190145161560200) (lf 3691405347) (lf 122060489244826) (lf 17114775790)) (node (lf 53330676293657) (lf 11658900734477227884572) (lf 6913024035) (lf 3326269)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 1581121) (lf 9003074085041038983332)) (node (node (lf 918828892453732493) (lf 2064508) (lf 918828892453732493) (lf 918828892453732493)) (lf 26940786663461) (lf 8560262142083443769540) (lf 139104127639725)) (node (lf 47830433718291) (lf 4228259887) (lf 972894631594852500) (lf 1040503)) (node (lf 1946378261) (lf 101717107957927) (lf 1826911) (lf 3326221))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (lf 1351717) (lf 1613893) (lf 1908841)) (node (node (lf 5436088337) (lf 139650460008506) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034123400) (lf 7315529805) (lf 1648386740300103726)) (node (lf 100615985488019) (lf 35737416622125) (lf 9076798002144061571270) (lf 8523849851)) (node (lf 4228128799) (lf 105565532782744) (lf 140202833862871) (lf 3277083))) (node (node (node (lf 9740061028098951421956) (lf 1277980) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905424130181) (lf 125908377247941) (lf 128108608430249)) (node (node (lf 5570207763) (lf 138552827412566) (lf 5570207763) (lf 5570207763)) (lf 129205167055019) (lf 1513262256791060496) (lf 130857723297968)) (node (lf 84122774184073) (lf 97318390276241) (lf 1008925627905638600) (lf 2072812)) (node (lf 1318945) (lf 35738222026781) (lf 123710025113761) (lf 3309867))) (node (node (node (lf 900812294652559497) (lf 100067101294636) (lf 900812294652559497) (lf 900812294652559497)) (lf 10847144907794660253730) (lf 15436677319) (lf 1071986469458690218)) (node (lf 46731190509573) (lf 3984766962290204688420) (lf 12470404365078758055954) (lf 2023669)) (node (lf 10404369013426501156891) (lf 11289668611578869858322) (lf 8389353557) (lf 140204243271902)) (node (lf 87046201075363972919820304) (lf 69823350956091) (lf 15772475619) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3293523) (lf 1409359877) (lf 1409359877)) (lf 3422855203) (lf 35738221944865) (lf 4353927054535982596166)) (node (node (lf 148437157003280) (lf 109963377180726) (lf 148437157003280) (lf 148437157003280)) (lf 468400752277372964) (lf 8560262142083443769480) (lf 16980484301)) (node (lf 30238650327059) (lf 4228243495) (lf 1098997070629994644) (lf 8523800679)) (node (lf 2213753419977885646860) (lf 1107986675685277862) (lf 69825498701911) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (lf 24741763391493) (lf 55530236715013) (lf 7047274569)) (node (node (lf 10805715085) (lf 139650862661696) (lf 10805715085) (lf 10805715085)) (lf 32438613270563) (lf 7315496973) (lf 17114718439)) (node (lf 963857191877664914) (lf 35737416605713) (lf 9076798002144061472918) (lf 8523833451)) (node (lf 6375596059) (lf 4501284810151336230954) (lf 122610245099679) (lf 3277089))) (node (node (node (lf 92918464454789) (lf 139648446742556) (lf 92918464454789) (lf 92918464454789)) (lf 1026913085091496068) (lf 1026937276964864197) (lf 15638012073)) (node (node (lf 5570256915) (lf 126459138850916) (lf 5570256915) (lf 5570256915)) (lf 26941055131685) (lf 15101206733) (lf 129757943038128)) (node (lf 119309428007061) (lf 11879686289) (lf 1794139) (lf 69827243663423)) (node (lf 53330676293663) (lf 68723570860061) (lf 123709958062240) (lf 3326257))) (node (node (node (lf 9887797112474236461060) (lf 123156845821996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127004935774371) (lf 40136939708425) (lf 68726792478765)) (node (lf 117108257235091) (lf 3984766962290204639244) (lf 14698602707) (lf 2023651)) (node (lf 120407194837147) (lf 12550824099) (lf 8389402709) (lf 3227907)) (node (lf 106113677910169) (lf 69823350956079) (lf 59930162520101) (lf 3260741)))) (node (node (node (node (lf 2483134469) (lf 3244381) (lf 2483134469) (lf 2483134469)) (lf 6644097059) (lf 35738154827808) (lf 4353927053985891008550)) (node (node (lf 11678236816) (lf 138550679928886) (lf 11678236816) (lf 11678236816)) (lf 101716705222823) (lf 181426532859980) (lf 139104127590573)) (node (lf 10256777031044749778962) (lf 11879702695) (lf 52232641372183) (lf 7986798647)) (node (lf 720662262378037388) (lf 1107986125593821334) (lf 69825364451359) (lf 3227925))) (node (node (node (lf 13745036271621) (lf 3219847) (lf 13745036271621) (lf 13745036271621)) (lf 10773096719422698307588) (lf 11953940561512800755716) (lf 7047258153)) (node (node (lf 14026940553) (lf 125357748158536) (lf 14026940553) (lf 14026940553)) (lf 96218878664867) (lf 13758931085) (lf 140203773485231)) (node (lf 18143619768341) (lf 11215908654132681342992) (lf 119311441764505) (lf 8255135803)) (node (lf 3468267126628559306774) (lf 4501284809600976371738) (lf 1843297) (lf 3260709))) (node (node (node (lf 110512261111941) (lf 102265856147496) (lf 110512261111941) (lf 110512261111941)) (lf 30239321546787) (lf 1026937276964839556) (lf 7315742763)) (node (lf 7748434236364146507923) (lf 33538393350181) (lf 14027399313) (lf 974899)) (node (lf 7969714099905612644488) (lf 12953460881) (lf 745499) (lf 572024230804963390)) (node (lf 53328528777233) (lf 68723570745373) (lf 6913040483) (lf 3195197))) (node (node (node (lf 95117487743109) (lf 1523770) (lf 95117487743109) (lf 95117487743109)) (lf 100617059360931) (lf 468414498119122952) (lf 68726792233005)) (node (lf 117108257235077) (lf 792728653582860428) (lf 5704933397) (lf 1859763)) (node (lf 102815008776339) (lf 34638307680279) (lf 8389402653) (lf 3293443)) (node (lf 106113677893785) (lf 69823216705591) (lf 468429893160960036) (lf 3227975))))) (node (node (node (node (node (lf 141839281831940) (lf 3260747) (lf 141839281831940) (lf 141839281831940)) (lf 106113677861009) (lf 96111964126363120197550110) (lf 8707908163813707907236)) (node (node (lf 112711552966797) (lf 1835104) (lf 112711552966797) (lf 112711552966797)) (lf 1035927981531660455) (lf 114912455614601) (lf 15906726061)) (node (lf 954848893111279748) (lf 1433647) (lf 117112149942421) (lf 16443547861)) (node (lf 981886983952621714) (lf 531458844581576726) (lf 12839366270349736509468) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (lf 15235080355) (lf 12953452704) (lf 9076843046387410583718)) (node (node (lf 3288473609) (lf 125356808634426) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034123428) (lf 1679437) (lf 69826438324271)) (node (lf 100615985504407) (lf 1071953480082866342) (lf 122610110881943) (lf 16577781975)) (node (lf 1302559) (lf 105565532897448) (lf 123710025195735) (lf 3326231))) (node (node (node (lf 40133852274697) (lf 116558433779736) (lf 40133852274697) (lf 40133852274697)) (lf 125905692565667) (lf 125908377215173) (lf 128108608659625)) (node (node (lf 1204243) (lf 123159664394326) (lf 1204243) (lf 1204243)) (lf 129205167038635) (lf 53331750395921) (lf 15906709713)) (node (lf 17593863946248) (lf 11879702697) (lf 123709622493337) (lf 16980541676)) (node (lf 14966579355) (lf 102816283967642) (lf 53332622835744) (lf 3309863))) (node (node (node (lf 756688309946753156) (lf 126455112319016) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628540137507) (lf 179227241136199) (lf 16040960235)) (node (lf 15944596496389) (lf 33538124849165) (lf 5704933395) (lf 811059)) (node (lf 1269787) (lf 3691405331) (lf 6510305365) (lf 17114775774)) (node (lf 53330676293649) (lf 35738356244535) (lf 15504023779) (lf 3162431)))) (node (node (node (node (lf 10872832132) (lf 3211601) (lf 10872832132) (lf 10872832132)) (lf 7084274890716363292816) (lf 35738356260913) (lf 1892455)) (node (node (lf 253969) (lf 2080894) (lf 253969) (lf 253969)) (lf 22542605918217) (lf 7969930299079227113608) (lf 16980484325)) (node (lf 30238650343447) (lf 7449485359) (lf 1098997070630109332) (lf 974951)) (node (lf 2214830101) (lf 101717107859607) (lf 53332690034775) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 24741763391523) (lf 55530505183301) (lf 7047274597)) (node (node (lf 5436219409) (lf 116561118134336) (lf 5436219409) (lf 5436219409)) (lf 8560118009301034107016) (lf 630853) (lf 16040943847)) (node (lf 118209782145171) (lf 35737416622121) (lf 8191327264458147414166) (lf 8389615723)) (node (lf 6375612447) (lf 1531963) (lf 123710025162911) (lf 3326235))) (node (node (node (lf 9740205143287027277828) (lf 100066027552796) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 125905692565637) (lf 117111747289221) (lf 15638241481)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 129205167022243) (lf 123709085556937) (lf 1071986469257216176)) (node (lf 101715094462613) (lf 11879686313) (lf 1008925627905638552) (lf 16980541676)) (node (lf 35736342749213) (lf 68723839311931) (lf 123709622460577) (lf 3178801))) (node (node (node (lf 1155085) (lf 102266124582956) (lf 1155085) (lf 1155085)) (lf 10847144912193109418018) (lf 15436792007) (lf 1941613)) (node (lf 10182981044251920580612) (lf 3984712917445207425036) (lf 14430150867) (lf 2007267)) (node (lf 10404369013426501148690) (lf 12550856883) (lf 6107602973) (lf 3162371)) (node (lf 88521357631641) (lf 35738356211759) (lf 15504007331) (lf 3178821)))) (node (node (node (node (lf 2483101701) (lf 3342675) (lf 2483101701) (lf 2483101701)) (lf 6644080675) (lf 35738289143856) (lf 4353927054535982596134)) (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 468396903785332744) (lf 8560262142083443753096) (lf 16980484269)) (node (lf 47832446984211) (lf 7449468967) (lf 1761367) (lf 8523800663)) (node (lf 88521223397525) (lf 1107986675685277846) (lf 53332690001951) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 55528357437477) (lf 55531042086981) (lf 7047274537)) (node (node (lf 11879456909) (lf 116561655005256) (lf 11879456909) (lf 11879456909)) (lf 58827831877675) (lf 14027432133) (lf 16040911023)) (node (lf 963870386419859607) (lf 35737416572945) (lf 9076798001593970114710) (lf 8523833435)) (node (lf 4228112407) (lf 4501284810151336230938) (lf 1008928926708973726) (lf 3326241))) (node (node (node (lf 110510650499205) (lf 94569274638376) (lf 110510650499205) (lf 110510650499205)) (lf 1026915284114751620) (lf 954875284611965060) (lf 1925227)) (node (node (lf 3025491222364862709779) (lf 138553766936676) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 59926672416811) (lf 123709085556881) (lf 1007735)) (node (lf 119309428072601) (lf 106114751733905) (lf 778331) (lf 69826438225983)) (node (lf 18143888220177) (lf 35738221912093) (lf 123709957996704) (lf 3195187))) (node (node (node (lf 9887797121270329483268) (lf 125355869110316) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100617059377319) (lf 44535120453641) (lf 68726792429645)) (node (lf 117108525670547) (lf 97318390292645) (lf 14430134419) (lf 2023635)) (node (lf 102814874558611) (lf 12550824083) (lf 6510256157) (lf 3252619)) (node (lf 123705863954585) (lf 69823350956063) (lf 59930162274341) (lf 3342661)))) (node (node (node (node (lf 2483200005) (lf 3277149) (lf 2483200005) (lf 2483200005)) (lf 3615787041520735256611) (lf 106115288670369) (lf 131407143297191)) (node (node (lf 1187857) (lf 109963645616186) (lf 1187857) (lf 1187857)) (lf 101716168335497) (lf 1794253) (lf 130307497500845)) (node (lf 10256777044239291965458) (lf 16040468655) (lf 531476438915366982) (lf 7986667575)) (node (lf 87971467575444) (lf 106115288719529) (lf 69825364418591) (lf 3277077))) (node (node (node (lf 22541666164741) (lf 85772107743256) (lf 22541666164741) (lf 22541666164741)) (lf 88255274378863047984037892) (lf 11953940565911115702276) (lf 57731139051561)) (node (node (lf 11879587985) (lf 126457259802696) (lf 11879587985) (lf 11879587985)) (lf 102816082665643) (lf 15906480269) (lf 1144045712696983726)) (node (lf 13745439023113) (lf 97318524526761) (lf 123709622509769) (lf 2072701)) (node (lf 10805829787) (lf 102816351084699) (lf 6510338129) (lf 3309861))) (node (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 56627600613411) (lf 1630279) (lf 7449960547)) (node (lf 1220629) (lf 26941055082509) (lf 15101206673) (lf 1007715)) (node (lf 7969822190145161576596) (lf 7084346957107568115856) (lf 14967070931) (lf 572024230268092478)) (node (lf 53330676293661) (lf 11658630518499585654812) (lf 7181475939) (lf 3244349))) (node (node (node (lf 95118293082253) (lf 1572928) (lf 95118293082253) (lf 95118293082253)) (lf 127005875298467) (lf 468418346611163144) (lf 13429720636300764741676)) (node (lf 117108525670533) (lf 1062946280693907620) (lf 46734814781461) (lf 1728691)) (node (lf 120409073901723) (lf 30239992635415) (lf 8389304397) (lf 3326211)) (node (lf 123705863938201) (lf 69823216705583) (lf 486444291670442020) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p2475756 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a8e27386ea8fd71fac2034aa182260e2254fc279064d249e24e892710491dce3b98006953b01541524a9b84ca0a5a54cc43108f52a5e2188600952b17ac1154a938dce17ea548c12f072d2a3e2d684db0a7e1742546c5b10bae1b143b44a8b86aa0d0c04e4a8982d60eea543c2c307811dd60b580070eea1eaa542c58d0eb9200e24e86ab100620f44174a838a96136c2e947d18fa220cc3da4a818e5604c41cb4a7f825614ba53ec36f14f70b1c1e04a798d26183253bc6f9078129d62cf859b12511ec63d8809494e704244f44a7184ba087a537c6a30c5507a604a81e90f631e3c41d87b08a6b1a4c125860c8a5f14bc37b853494db1c9c234853494d71dc43f74a6988121fae3f580948f2b20cc3ca4a678702148a28ec51d0c3129961d58420915b1c443898898914b229445685951145298e34c86d094c3192435a86d294bf00ec24a44ff8dca13fc2fe46078496179c3034a5d872e0e54093897294b709dc1ca48db8e1a236a52cc1090a412446351891c90cf2444320863510cd2446488885e929f0d5c4a74a5789ca1184291460d8c1a1bbc3034a5589ca148a529c64f0c0529462f38a3a949f19ac1684a4d858608aa525c6ed0dde09e435b862294930d6c03182ac938f1bb437789c68b1f13a42c7851e948f1cb43ae4a4580fe29124d3c6f3133a269c522c1fb03491dbe41d876f000d1fce41c87f294870c2c1c24a418226051251fc1090a451e1641c8784947b117c28f4a3b8e421ad43104a398d2a1d1a51bc5330a6a13d42dc480b90161272333c6670da528d612d839c946719bc3a74a318dee142a517c4ef0a76143a516c4c908fd145637f85108a1b1434378851494571394514c4310a05289e0328492944b043c08588fa941710c45054a2384b60a62510c1130e3e0e1a1a8c4610c310d061a8834101391e463c88094943f177430a4a1d8662107250dc4cb012a203441d878e94331a844f84a1784f60e5250ac1df0839284e32186049423096c22f8626941f0f345064805900a1272506c1d90831282e2ee85f8941304ac2994a0783ca050a4f5c0db13d528162fe86e50a05280e09583969403012c0a448db8e1e236a4ffc12b07460e5a4fec6470c0927ee139839493f3113430549f7846a0a6a4fac3cb082d201e40f877b893a1dec40349f384b618624f8c087060927be13083f9070927b6132861893d707140c349e980960512489c1f71225241e38e890693cf191c15349e58bf61b7c3a249e384ca18e414b425986de0f0a129c253001609624f0c3a50851102e04a840b0fd71e5441987ea93bf070c05fc0bf01392776226850a93b713c428949d98bce111c322860893af1c1c12684530c111dae35a87210da620042d8876a93ab1abc2f6862093a7169c27a852c93a3049c04e49cf89e2142a4e6c3f30eb9272e1a3809c93931a0c2f48602938f09ec31349c581fa14424e1c05b0892124a400c35d0692027218fc0bf063e02723b8c771100212724e0c5dd0bf526fe41e8772937b11bc326846a93771cb43a249b988d2257c37d8626936f029c052841a936b0a3c109826a9367196432f85f89363071c2b085b8935f139429049ad88fa02a423d47618dd2140a3afc7610dae1d7a4d5c739076926a636e86e30eb9269e379807f1339269635c83470da5268e38c83fd070d26863528758933f138c298499d9332266e4c3809c93330afc1e04997888e180a4cac4690a6d24ce0bb89329327200c24e49918b5a1c8c3b3498f87fa22d24c6c0fb0e0a262e277850e93130dbc4c3c173078526162ca875c93070cfc04e49818e5622124bfc6ed0e9525f613b839292f7152407d815c85770bac17a865d0575133e26785d892f307fc4bbc4db0a9617624bac2ad04420aba4b9c277013925c61a7824b055d25be12282aa92db179c301496b8d1e18124b4c34f0d2e1b524b3c725072d259625d874692c709ec15549618d6a1d924afc4690e4e14ca4aec72d0cf21d124adc3d70839256638384470c11255e139837107312556392876492a709dc1cdc3930df20e6a4a8c27306e20e4a4a7c345013925362bb888292971a5c3a4494989e2143a49bc7070df617ac49b8510928f1a4c1a984db0da925163d087a9907a1ea24a1c24b0ca60aa24a0c54901ea05823e5c83d0f9524fe1d2887e927b136c24a493b8bba18bc2fe49398e0e111c30186fb0a1524de07a800e926b1394281493389e60372498c3590d9924be3278888925b0d643694185838e0612495c3fd0eb924a604a849d0f22249e41e88028a0b1bec2828608924b0fcc20b492389de14ca490c1c501b604ca48fc1d9083924762c68758923713bc298491984ca185a48bc4ef0a59245607a84f30a1d244e104809c922318dc45f490f812a01443c7883b0f05243638e86170dce0e22485c07f06091e663ff8781812a1e043cc4909844a0a22483c2650709238e38e88e2920b1a4c302490383ca1062480c1df083123fe2ee88fd846e17ea47dc007012a1dcc41e87908eef001c3bac7770ee923e6084838691ef10dc47ac007093a1dd441c880491e70ca420b48f18e661d123bfc0070f021dfa477c733079e1d12476c0ab11d7025419d878f10761f3a474c20303e60272473c64b04f60ab2472c223001d238e13286170dce0e12470c1190b2e0fc446fc5210dd20e1a46ec4470a15) (q (ReplayFast.packedGroup 6 0x2dd638683ed0eb5201e403858696e300fc40587710f4e1fbc21e8503126a1ba436d84e716e2047c0db8b7383620eda5b8c045007e182c1fd83f912512dbe025847e96a717845a94b6d8bce1914302407180e221624cac72713292b3e3dc877713ef00fc4fb4a8d884e2a3440047b9845e097414a460b870a2b3c1c342418f72090225ac1e10ef90bb62f5860a85d708bc15a82ed05d612d403a4b6b8b5a1da25b4c03f04720a6a5b3c08300712d2e0e8841896831ddc59dc29b04260a62038c07111192ba604384c089ff0fec1c343d1819e0eea17aca35053101c6441884500e221f2159c70302d31a3c3a3407185ea2d84386807101d6038c39c874d0cde2c2434286950d2e12944358555046e180427f85fb086e10c42ef8b4080e31d343378697161221ac15983d10e1a2b6c2b78b2d046e2ba45028169086e10e43c88b3b00e12b6e02281d7029105a639c83ff06561d6c18b829480e308dc3868739138217ec03886e70dca177c4098b410f2205a41ff8ada85671c345968739046e28144e085fb086e10e437285e10bbe0acc5a587590eba0ff41ff86ab106220dc3e2878104de0ccc14a42b38ace2b84409880b0f221e3419582b300ea0bba17ac2f501d2037c447884d0e9a1d2c0cf866f16121a1434a86970dda12944358561046e1d8c4e08b658d6a222a5b0c63d16c22d8e381888896c318f4587cb090e8d2ab629f8aac96131a3c4444ae78e2226ba258c4db0bad0bd63a5870305ea18f444442f58e961c0c3a6888f05ea21fc5878ae685eb19bc5a788890d0a1a5434b84a510d615541e58331046e107414d82f5140a076401f84b116112d7e4fa886a96bb04241cb4b5b83ca10725acc71310f52d5e5aa8a250f2216640e981bc96ab1014201879096a708c42fd4b51836e050a5a7c04503c205225a6c3cd12012d2e2ab8589967a16225a4c295002e0a624fac3ed13e92d1e187875a968b012c14b4b438bca18623f1c0070fc52d0640587710efe1fbc1b4882908792cfe01f802305352cf625785028b131dec40f85889033155c3c787951032209c2d08935095e162259dc67310252ce62ab85a0966f074459ac3eb08312cce3c787950fde1e9421e8001007e047c0a24b31865e0fa420b469d8d3a1c0c3a74b2f904a1682596c739163e2c340a14b2b866e078420d4b2983a206e40a14b278b2a047a592c59511092c8e27284e7137f26fc08f4b0d8e7206e45864b218f1e1e443f7877309ce140c257843c963f06b40d7875c963b1ec40f64b1b8e7216645864b198d46188a537c25b14dd2c5e1f6875c962b0a342fe4b138f8a09ba588c25b155d2c3e39284270d861d92586c4010eb9294e2218a529617110c3228602941f0fb45074b0985ea0bb403a82b70ee21e22583c25b02120e72582c45f0d461882581c3f507ee1df2580c4cb0ee2203234dc69b0d12129257fc73907da261257ec86b0cde23f257dc8871322223a57cc73913092bde21885fc95eb1dfc579c5670ae6202a578c4c9098a2b8a4c2c71713092bbe3be87fd08c92bb638e82650c662bae2ee861895d318fc2188a0495cf0eac2124ae58d2e1d32571c5910b3224a2570c04503c6052256fc03f052d035e273810b01ad01c6199807105e92b7634a84a48d1b1a8434684a495b71ce43ad83bd0626198c56cc095106a1aaa56bc45f0a5d2b56234862115a71bec29649f5866227d24cfc58d133d2b3e1308ace95a316343b347ab8f5605aa567c25d14492b3612e822f052d2b2e3cc8466959308dc14d4ac78e320e12562c07f05f92b0e26f85d89583137c36a4abf948e106420b81af0aae16840558abd8f0220aa4c1c34d13052aee02f809c87270dbc1c983970e520f04161828494f70ddc53d84a4957314bc298872708d92ade38385e90e01205e1bb881691bb1c1c46e4aa983020f0a4c9c36f078120f602a80c49077177c37548398df20f0a419c5910b2a202c3bd87970efe20a62f086ea90471c1c305413982ca056c29e813890371bcc37f85128c4b189437a862883030604007481786ea003a11fc76f0eee1ee44028677047d205634384a48fdb1c7c55447e58fda1f923eac7ed0fa91f263f687c88f831fb43e047b78fda1eda3d7c7ed0f5d1e9e3f687a68f1b1fb43c647878fda1e1a276c82909d91276414849c812b20a404a40079052001a3bcc8330ef11fd641987f48f7b20cc3de47d990721f623e2c8390f891eee41c87ba8f4720e43d1479d90721e723fec8390ff91e4e41e8792902720f44c94773907a1dca408c83d10351fc641e87f08fbb20f43ee479b907a1e6a3c5c83d0f151e3e41d878e8fcf20ec3f348099076208a3fcc83b0ff113b640a84ec8fb3204427647d7902e13b23cbc81309d91276404849c86db1f641b647938fae0db204ac79701291e3e3c780948efb1e4c04a40078efa001a3bcc779000d29761d18a5c933b0dbc4ce48e18e3e238247fc63311fd26e639389b8956b0d4c2134a498caa2922303c6470c0d2ace2788564938715244e149c18c5e2702558c36f133125f61b7897c93470d8c4d149718ca225c24a3c64f128d292e3258a4a93b31c1c4ec49db8e0a276a484c3211211293e1918a4e955f177430b4aad8b5a1752555c72708d21882554c4e502261482513c469144d2a9e3d287958f2a02524dfc007137e1e82552c7250ed9) (ReplayFast.packedGroup 6 0x1172635c6b90ec931a638c8b550f22319e2cc875c98cb018c1574c6383ca280209ac1c50269318607d85490a19317e2d4876698bb0dc413f839898b7057c013816298b3002c1424c578056117262ac371001d314e1268245001d314623087170b2a185436f8758939b1c344e64c4f85061ca41424c4d837e02fa314c7270c9a11a43144c4b8e5e19c43a24c498a061b942fc4b938bbe2e4a623c12b0e5614f449149d18e5227423b7c76f0fde10ea4b1c3a312c5311607e800e98870e8c0938162988305940e08160987f1f143be4c3d861e0c2c30b4c3b84f61ca41d183949873190c2f387030c0530de35785ed155530d635785ed0c4530ce1a789f098631c143a54c2f8a76245a303c5e70d26092c3038605060a00c438384bd08ad30b600c843e94a3190c5284bff97fe1d125b8c46916e1265e383899698571ad43908764815302a405285c69853152c2a281ec984f1edc28f4c25869e1b32611c3ef07e21e043c787cf0ad215e4405833b18431cbc33a8744983f11842924c1d83c6051a60dc26104ba23ea60cc1c90265305e1c486190212117c2994c158e3a044c230838918271ba42914c118ce208c447a4c0f8e3a044c52b4c0d8226051a605c0e301d61dca5c7cb8f028d30263a284b3180f15a44024c05882e10745da83ef1807079c4944c01866e079c20e4bff8dbe17e230ec25b0c392ff61fa8bfb87ee24a25fcc4f3001d2fde015803705552fd607b80ff001d2fce064811a97e31e8c08d4bef8df61bd45044bed885a17e25f5c3d9082d2fa61b8872904fe0e725f3c5330a5a072406c813297cb16342e34be38a6628dc37f8a8097c3118430d40758f1e1e2403a4bd58e6a2f525efc4e50a3d2f764d4838497b7034408d4bd989de142a5ebc75f0e6a2b8a5eac73712512f4e3ee83e497a304242974bcf8a3e2f363728614979717b43804bc981fa14440158160978f1cdc3ac4bc5889227125e1c11314421ba42904bc188be149236dc6e90db6182a5dfc4610c29041e0f2841a8207040c004810693db11844f64bbd8bce189a5ddc1090b1a2ae25dcc6ff0a1d2ede025848092d719444b54bb587e22ece0ea841897630f3c43e4baf8ee61fec2314bab86422eaa543c375150d2eb61bb817707852eae11282d093970d6c4e54ba986de0e5a5d3c4630ffa20123ccc79908c52e960e081329747136c24b4ba18a162e7e2878b9d806a11625cbc03f01ce05225c8c6e30eb527461d08395072e0a044e842db8ce60b6a5bac4e909d623d25b8c72b0256248a5a0c37106e6003a599c111021a23ea582c36506ce1dca556c113071527b631c89ed0dce241a4f6c71d13d9298e1aa84d914c52a36383844713a61822544c5ad122d274e37786fb0a211af635e8764928f099414c48db8e2e16543ac48d38e2e147c5828758919f0ccc51248c38cf223f245cc32505051ebe1db80cf0ed70ed41db865d02d61ebc405470b8cbe1baa0f6c1ed10f90f46348835f8d0612920f6c1ed00e2220c42287330c6e190431e862d06be15d444488b907a21d14440888b110e19bc26d86cb0bae1dac351858d0eb2223a1e8c62d0e1a1c44385862d151a0f4245cc3d310d622044a3888686bf160c39986370c8218f45c1857511120d7c3a2888110fe221c259856d16ee2cc459b89290f021e4432c865d0ffe20ac3d48b75151211942d1888f0a3e2ab4442435f8c5a1c341af870b8e16234a1afc7110c5a0f441af869316661ad436584db16d622e2385c70b0e1a1c4446d88c3119e179c26d853f08d218844e9848d0d5e110c252435f8c5a1c441e8835f1667219c55688ca86bf1ad41af86910d062dac45c84b10b521292468c7810cfa19d42b6880a9177037c49a48298d461d621afc7210bce1ad431186cb0d9a137c18e835e87a3231c45d88d108d229420f6c1ed10f90b6e2ef88fc83db2114441807107a21034414878d0e6615fc2b685750e8a160c33c867503da038c07582da905301c41e883d30f1b2ad443543d191062e0c39985830e8a21fc2ba856d0afe2ddc5988b370f2224a43d4865b0cba19c459980e301d605ac5c8877283530fac0d4841885d70da441442db900a0b6c022833316810b6e3c682ea83db20145b881ed0156011459d829b028a0b6c11a83d10eed1ece18b830f052907b64098b71172e1ecc28181ed0dd206b40d4c1a9076d2e5e40987b316e22e5c01f81ed035605125cbc8130ee22dc43d987ef03da2e5c21e4b9b861e200a5ccc5df0bf127be1b189ee89ff0d8c08784fe972f27a40d58a008f6f1b9430c42418ede09023c6c8050f1a038c075877706d20ad41dd81b307691e364058b71035606b40d4814507720edc01f82b506d61dfa175c80b0f6e1e34402878103da0cac5b880e301d60bac3bb4b718292050c5008b70972b0a5412d8394972720142f0877697230da41dd4b3396661df43ca87ad1512140c375836906d61ddc0b5803f167e0ee4209814895131ba42738a88971f0e0414c4b8d865e0fd420b4b8b8c922e2639485ef04fe188a5bdc36316f52e1e32c8928970b047c0a34b83879e21fa5c0c363120d2dfe1f68a4696fb0ff43ad4b7b87fa0ef23e9c7d3067919fe33f882d893a20b21e8c36b07a12de6055814896ef0cdc0f0841c96672d3c36e86db0e221c4c38783b50a060fac3c78b331596203402584cd08fd))) (q (ReplayFast.packedGroup 6 0x13dc5e580dd02f212940d284bf0e9d0f2e43e83cb10d5369e6d384fb0a9a1ca46db88591b820d84007887d07da27d44d5841710d60ac419480830d2e0c0a6e0c5170c1e2e346e08d9f9ae22224440887d08621ce41f68b1b0eba105c20c80ab0b86367a6e0c5e70e0213d46dfc69b0e9d36f604281a49b4f14a40ab84fb0a9a04ac5d68be9001e0dbc6d38da88a5314a46dc4dbb976222326dcc575111936d6029800e8a5313ec2a6812b0e5236d437f836f0a5236de43e83cb1873252c435452990b2220427d854d0c8221f439c83ed0eba10642c685c3039a14a429b468f98721a3c22b8037142536d639483969b67335440187589b63054c1cb4daf81e636226d6c4f1196524ce1b78123126536ae0fd8da69b530a044cd4da780f60692140c72905020e726d2c157072d2dce27b812f01ba26c464547af96e61eba6a8c37309ee04bc6a880dc9b0f17bc6c34cff99fe223a294c45f0a5211fc01d815a9b4705dc06e4da188fa26b40264bc9825614f45e4800e9b3f2b2c23d4d9d88ce11f26cdc7050a1d366607c805303f605726cbc42d0d9e3656261847a938b1c1c22989c49b27114c1278822840f081c0fa809c9b23130c2404d8f82562ea2612c64b18492d9e07c8b669b1b14f44c64abb82be05940948aba9b1707ec04e48e79396239a6c4c0f9001d361e13f862692df09cc4b74d858d4616343b44d8180a60592030c0611b01360e030809c9b0307ec0b24d7f874609ec1cd4d7d8cb22e6a6bdca45133926f631589bd0c4535e632586b50c491a861a686a082d706c40b546a18d42242a014c27b00522d02241c50f0906144a6bbc17b094935d6257847a9ae735bc3044d718c8218f445e4d6f889a12926b6c5eb0e012dae35a8b6a9ad709fc1ca4d698c921b2a6b3c109028d28ee3248a3a9acb11242864d6386de1c026b0c69509a21b2a6afc6b9013935760db81469ab7096c1cd4d5984420a0a6abc1e5028d306660c852c9aab155c2d249058496179c4824d4789de351a6a9c5e70d26265a6a8c9b10a61353e2c6875e9a9b0924154802b004e14324e3c64d08d2271a6a5c50b006a143a5cec50b0a1e25945ce4d49817a030c1564d478a7623724a2c4f5196505ae067816b128a047a033c0bb00cd3516225800e996b17b465a4d43888e14326a0c4ab0b8d34fe1b783989a7b0f9c20b49ff8e560dbc4ff4d3b84b604241cd4d398efe1ffa3dfc0070f7e08f269bc4610a3d34d604181a29a6710b43004d31822e1dca3cfc7790f3e03c2697c7a715e532561ca8c95073534b660588189a5708941414071839a01c2694c1090a49349e60587909a4b1bb41cc4d2382460e62690c2630531280e3958a029a3f14042fe4ad395a618aa68ec1e70f01346e132838299af092466b4d198cf2270268bc51b0c31345629e89169a271bb43a44d1182120e0a687c73307a61d12686c3351251342e409832d1a130cd43c84d0786ce042c1c44ac786c62b1a682c8891a0718f442c438b863a0a1a1c1c38b0dba0e0a680c72904fe2fa40a7839499ff1c5c44246d98dce1b641c24b1396262c0a67ec5d7110d293613a8a4c99f708b42fd49f99516339234fc2470d3e27e267cc72d130933de67b841a99e71a2c6794cf783ca211267ac68d0e9d33ce34f84a499e31b5c3a24a2d809228b2677c63904ca118438f89070c32186c37287570a3d2b1e1fe8ac699db1dcc3e1826e99d72e9c30a4ce988a6206a673c6d309721b32672c8150605338e35886d099c318ec66fc431189133760bd81a099b71a143a64cd982e6066a66bc083060933563ae83190eb1334e022814699a3025441a4ccf859a0f02666c6830c09332e15f82fc999305ec1e14cc78cd20f02662c0c9028d330e34284a49983051c0a480c9023d32fe3ca87a5023d32f631988c29977312c4dd86770ad224a23d8c7b103d532e64d48906949b0dd42f7824314992b2631f8ac8996f13bc5f3850e9633096c58c48158d32205265ac2c70d0e1abc3364cb382f61592658c70713a6180a657c7050e8d32b60228c1c9957011c5164c918dde3242303c34f0c0d035e07180d69847103c6114c818e2e320246fc71f11bd2f0e38f8bc2955b1c7c5564bcd8e362f32648c6fb1921181e321860699530f4c43e4c338d3230ca06bc36701ad2a761a68a9c941718c45054c798ca631e2639c65318e5329e3928a5a94131cac5044a138bce284a4b5c70312d52c2e2f38b0a94a71a445294c8b8e56322a61bc649186d30e63478c38994b079c3be4ba38a962e8a651c22505092bde2ee863115ed328605d806a993f0b1c1e34c9d888e144264dc3e7083130561328c148a4f14ac293848e99330ddc006800915512f365e685228deb1bd43768604977b09ec3948bbc992f0dbc1ca4a9d84922a7264ac72b02692e9e2ca8591174d2ef63238bbc95032a0404e4c9386de296a648c50b0a1e00d406c800e991f0d5c02a82ae991b17bc13a862295d718c45754c8b89ee04bc29b4c898992171a1a8c6310bba0d42643cc4b181132162648480990710bc21a88f4990316544c286e10a3d31fe396875889f313e43804029854e00a41564c7d869a015463dc249055d27ee1b889fa8f6f1edc2914c7980ba112c2484c77911a0f4c435413581b604d263ac71507ea1aa43ad4c7380ba31c612682ae98df0f644ae4c6d8976) (q (ReplayFast.packedGroup 6 0x5560aa88869ab7106420b80ab065a1ec260fc9cb18e50e666ee839897f71dcc3e1826a82ab055443f4b258a3e1b946ad86188a53016407c8ddd02b60e660f7809c8237077c2ca84610a4a163c28f8c810dc213ac1fb88db02361a943d08d41102505561cc85291c220554084812b12672c944458881183e22120aac39902aa14a4702854d1c1a371445180fb12660e8c6ee895112a607bc70148a397f6222a44fcb251152384c3ae83ed113e307c4514e138dc21ce429088a29c23152444149a187ea02bc5ea89a11251383e29e88849c1b1654702888497f72204426888508c218d40ef8c510d4a1aa4640858f191235045fd4e058a7a220a6eec05f03f6056a6d8c1ef1b152626523888c8733262408483990a8637744424a499bba232a4c4cb7302aa0e640328a4907da21f41d1839b13122eb44a981fb02b603e47024a4982aa0e6403283a31b62056c07980f914921954007897504e60ca415582430796105a524c15507460e640328db102b603e4079897d13123814524809c9c1725f404e4db182aa0e8c6d843998a5205541cc8b729c131d6c63a86a515c5381e36f87530c2d2dce2bb884c873313ec2a6812b07462dcc07980f918aa1cac1cc8e0584e6003a5b9c4fb0a9a04ac2368b7306e60dc400783a300b2056c6d8c1fb03de254e4a9809c915322a458bc739162d2dce095872b07460e646d88b7304e6380e0ad8059001d38062e084189bd31a4c6f44dff86de0f041ca83211945089e1b7822682ab21fc0aa888697e3105c20c83370f6105560aa852906f204ec447888b10b2223431b8dff110a165467c83f70aea220c2a4888108c2147c516852509d62fc45814dff911a14f46fec575110537ee18c861a9bef02a414d4c039842300c50e4df597aa1baa0aac15510fd378630886ea9bbf07bc0cd4155910e223c0aa812b021214a444588850b2a1494573846111061524440415582aa221a5edcb8d17b5369605287b0844f37cc6ef415582aa223a112c2251bbd055611381550de60dbc6d2868c9b8b22146d5caff10f936966fa894b1b89055642c81550a5236926d3c7811a82202a6d2cd2f1b9e35de5438df91bbd2fce2728595130a1d7c39a87370d522fcc4524d2f90d628544264155844e05546d588590b8637d46e245c38e0a170a522cd770785229620d8d411bc60cbc230880282ab089c6f081550d1b369c42e41558a9a11c42948379027637d46e28df707da0fdc45288a311422b9c6fc8da5073a0e5c0aa8d2f148a067c13e809d02ea1a343a64df98dda252a697c13b02aa055c0d2819f0106021c00780c702f2129408d86571a5d37de442859515fe26143af88a911421b8439a87370d522b9c6f18bf383aa079c5f94df593ea21f26f0cde11be70f0c11283c102f61bb41678df1947212925f9cbd50f2a2cf43d28bf29bdf0cd420e4de587360c841e04de3883635042e383371601378629485c30dda377a2e1c3c3078205ec3a7866915b9089e11386f306de252c2e14227844e1cac1cb42278a52150c236872b02aa055c11386ff06e60dc41b785370b86373c4d88de30335089e6f082271bca373a6f6ca1d10d5089e6f0815702aa14a42a1846d0e5637942e182270de214dc4d8819e844f1cac1ce82270e0213d467a4de58e5608961ce8225078137862948de51bc2373a6f5cb4d10f937a654583049bcf21ac1eb884c9bcb0554294854308da2dcc6f0815702aa06942e18de38106003a6f0c72b1bbf0e741e08321050937762ca8ae69b97372c6e28c6f11922bfc453452990fe14a44434d3f992e21f2294c529074609ec394888f1a7e376e0958d7e9a7f22142ca8aff137a21f43708a591a7d37562ca8ae715fe042469f887c937b165413d87290eb21a8c1ca86fd137914a6294887e991307746444821904220dc2c5849b0d5514a6294888697b72f6c20e8419066e2c0a5edc1cf03b61df2294c60f06f204ec29484710a8615244478859110a220c2ca84e51bae2b9c23287fb0ffe1ff43d38bdb1bb607540f38dd5171a2bba6edcd410ace204a5edc73511b6261432f83f717b61baa6ecc1df083a35042e3833714352ece1fb8bb29baf16545ef4dd589ca07542088bf3130a159c59e8dcd8e6a2012294c5291b9a374e446857d109937461f6887c9b9f21f442683ed169937362948859109a37344358a1587ae0cc450a4dcd8aee220c6d5c70512952d7e3be8b03065e106a294c52916be36ac4474dcb919a2bfc4554b5f96be14a4307888f111a220c396853d110a165446d8dc9137615a42bc86591b6537265e58dc781f635ea6e2c87315fe21ba5afc88f0a522d7c6d5c87d110614f457f88849b4f2bfc4314b5f8a520dbc4c38b5f1105367e4308b5f8a7a1c142dd874f0d0a1a546d684a48b8721645af887c8a53223c6dc84fb0a9a04ac6d3852909f615340958be91b561c0c39484fb0a9a04ac3798da50c1e367c5b9845f0ace220443e8d0511121ce41f684310eba1d6c23d89b3098a170c5cd841a9b3f003c38185170c1e371442c8b8d1b3d37161e58dc3810606926d5c4fb0a9a04ac6d3812b17d204ac6d54dc182ee003a6d5cbad001e1bcc6d58da88a5313ec2a6812b0a52369e0aa80f301f2003c62ec72918b914a62948db8979722341ec886a8a5313ec2a6812b17d214a40ab84fb0a9a04ac3948da706e6) (ReplayFast.packedGroup 6 0x235444288830b2a3754573827304ee042465ec529001d2c9646480530746055423689a713bf222c44088850c5e11842ca8b249193014c0aa88c9197a277c237888900ca0e8c329896f0926112c0078b4102460e5a4efc15511120e8c032812b02c60e5c1cd86ff168209dc29889df18e532f602983a302aa11b44d388851147165445148c980a605544648be91111307e1d1812b029e255c6c44be98746019446a865312de003c07c8c41183d235609180f302c1232602983a302aa11b44d38be91192235445e8ca38b2a300e31a846116492fa60aa8053074611b44d38dc50ca20e8c1b78c93130e02744e5805f03f625d41578163049a048c0074b259a522c925f1c4dd0929269e0958be280a7221c029887e931706dc290411b81520a62029c0530236182451a85c381f6213208dc11b0b86371208dc0530236269c07e80f51315269e029811b134e2dfe5b98882934f03e4079898b91160dbc680800e8b87014c08d872b0b8603f407a84ef1682003c3cc89898bde222a2e1c12b00a6046c2e18dcf01f203cc0078be91115170e4418b7306de04ac4c480528913140c218822785662222029c85900a6371402981550e5604ac1138db9110613bc298858d10fa2dfc446422780a604ac395815510fa1ce41f689f50eba21ac2c685310de2252a029c05303be0554304857711061c14504850f143a13c4059ccf510d5014e42680530b2a02cc446872d0aea33e466a888307ee371c4468bcb10d6089c4dd435f813e2672059c59506de046c0aa85c31116220c4d781091b5207ec0ae80b30349014e426811b02aa222c442872902563544029888d06be2ecc5c685751376220c2b484b309de143c60189a710d50d7e1b7828117962a1c00780831b320274114c1731bbd089e2b484b31805014e1b789870e5604ac6a88227050202740fd815d00a62fa4007411b8236221a0a7c72b02562f8c5018161045211b208dc87f02360d7c0a7848901fa3714395812b146d122608d835f029e0554651898b1b762214244888c9317262c3798a029947046c1af81550e0a262c6e24c9d801e3166543886a97df177465e4a59888e193c246411b829e0d7c08d836f14062964442888d109a0f6c2444a5986de280c442888d1b92122208dc859029e0dbc501835f06f204ec2e188850b2a29645c68bb3109a046c6ec4a5986de0d7c2e1870507932824426435f87920d7c0a78dc502561cac6e780f9146f2d041cb43c9879228d66dc88828793220c0a783c906de0d7c4428595135e15dc084884d131303e40798df3001d0f263958d8e86bf053c0aa83c90c1e055443e8aff1b9e0d7c44243c991060dbc50188850b2a26bc2bb8109109a057c0f780ba86bf04ac62c8a0302c208a602d8b4081770dbc0b0815f1bca02ec04e414f90fe0d7c0a78229110621f407d83ed1bd62132114c14f06be0554441887d07da2bfc442872b025613bc4c585310e0a16344c4414f86be055444183c9029e03ec07e80f5109a003c11486098afa2232114c705045222143048a0987ae30e24d0c69710d508a6382836f0e5613bc3808531045226c41e343c986be220c1e48109025622142ca852109c62684446848907b6372442649a1910605546cd43c990b218dc1af888306de05541e4888d1342221424483db179635ec42649a18c1e1cac49184ef08be11b41ce825b0c3217742428888879321641af888306de170c1e48d2e914f0f5c50e47998e0a1c02304c1df0b2a10745d984190b8e35042b589a089131cb42ca85790ad231d463f8bb30d4a24a40f3841d090f02bc2e344858e0e32721e4c60f1bf20892113c72b044d0d7e43f835f029e05541e4885910fa1ce41f689f515fe1d7443588850b1a1cac29886f10aea252c44643c986be2dcc1b7814f01f203cc0078df31b710d7e1af887e844b0dbc112435f86be16542728a5916e60d7c3078aff0aea0f2437c86ed10b221f44468d7710d60acc3a788890cde23fa1e4c35f0aea2bfc307887d044e22321afc88516e605540958e1b10b218dc395860f18b20d7c04d8097034e07bc0ae803b0792121422f8487073a096c14c86190c360ca419885dd0d461b3c4358693111112163958d510256057402d803b08e228245f7852f1c2a1bc427a89b11c260e74444825b0bba0a6430c8337065e1e621e4c03b08e204ac395860f091214bc2c689b1073a096c651829907920cdc1978799114d0d7e0aa860f18b204ac70d88590c6e1cac6a88a3708be0d7c24281fb013a0e7412d827d0c32003c2ed86df0bba24bc444844b0c1a29e4304866f111a2f2c3a2448582ba360c02d8e1886bf055409588590c6e1cac51b860f18b2386c6a8822d146a05740e681fb090a0274395835f1c330e7413e800e890b117c42c8637090a24bc32785dd0c2a1a8c70c4a35807628d414b4e1b8e561bfc1b7853110fa163458b4e19845a094c4e08a8b0cde1b4270bc5dd0c5e1862304c7030c113856095872b14121bfc007822107390d7e3958037005e125c26185c70b1a14c437d86f109ea0d7c129899d030e068a1afc60309720d7a709c6090c0a110c679808b0339229e31686190dbe17743ae83ed0c9e229a62cc12b0e5611b45048a370dfe026c04b81ef02ba0e7462c806a82ab05544474e11905e1ab2706c4eb0192148a702c2130c31380e12189830549)))) (q (q (ReplayFast.packedGroup 6 0x200c41b84c70f0122561c38385183e04641308ad88d1b2f8c346813b11520fcc442859511291a3642c898d112e1a3402988a49a030e1c5dd8a46914b21ec30488a499d70a3453648a5827622a41f984ef109a2234445872719d6341464f8bcb1762291c4528a870b1a166400788b70a5a14c4008888108be04245168383070e0d9c60d4ceb81f613bc383850e931b014c44b868d10f60fcc4c68a0983be10643828a08931b26344264681895a1a02454c3f30a3a22a264fc72d07e638044e64c8189ca139c08e4add8d0a2b725e8c37702ee327c2524ad384ca18dc30d890d08be2f42557c265155d225e44b887e905b0c2c1878b9107091d4e2ee862f0b2224ec21884370ea61d6c70486a5105a2a4e0f3833508351d4e39a875319d5235611c88d494db1b8c373836506ce2a4c3ad85fd0cb2320a45dc2991692013a45bc46914da0424569489790b2220c5f183f3116e014c09d88850b2a261444b88ba96cf0c5c1c248b7946a22dc42c4a6f8f42047245bcbe30a2e0fcc346813b115222dc445872708d22b4c0848a6d12be163437d89a90ebe29bc1c24ad38e4e0e0c1c3825b0dc626a43ad858d0d462b4a4f6ca6d12be26c437f83c2916f2f8c1598883027622046b883f30a2e22a445b406181f234d202dc05b00c120b64e0893b086e1a064168680914b03cc0aa48518eba1d7c39a87370d52378c0ea8b668d1b221c346887e8d1f15ec5ea468d90b2014c347853d0a921a34428887b110a16541f981df139a1b8439a87370a3e22943af4851909e2124429885107e616544f6889591c232044c289a90ebe1cd439b88950709307e19b81db08352fce19883d7082d2fa60ea8d1c97c7014c43d468d910e21fc34780530d1a2bf244cc59511312bf643d8e0f0b2a2264446489584c224cc0f388a48d1b1a3c07d853d09f622543468d9f03de05cc0cf489580a61a3c29e854901f6225438288850b2a0acc6828889139a1b7c4a58afd0e9d226e0188458912b1c1444a86410e9e0acc4a5866f0d2a1a1444d886d094a08dc69989da8d1f1a3c44349bd927626f2347c8590d1e21fa0aac37702a91a3e029868f11970fcc43d4155824a055244cc72d13991a3e43f88990d1e220c2a188ca96ff34e423248cb88e2183c4a088848d1f1a3c44148c58d46353a347c68f0c822202347c053113221ec3478db90c1e1c0c44088b7911222dc450cae510d51a3e6dc888100a6226443d860f0d1e222445b8c388d1f226451c868e9133014c09d88a108e2150c44c88cb112e23125b3c1e70f022bca465c8971281226644c88ca9143219c029887b0a9a145c09d88a111152d761988bea966b10dc2598600964b1d7c3ad859b0dc61b7c39a83870bfa045c21c88f6949305ec0cf48b98c4e188411088b8946f02b43d8451d84ca18dc65c8d1b0db2147244fc3f304ca241c65c8d1b11c60d941b381b90d5204743d087a5113e1dca243c0ab090d22de218823705b617f42b985670dbe1b6445b875a93bf2bc423d49bd886218042fe84b30ace1b7c2ef85e10db220143ad83170f8a09b24d3c385070e045c60d49818d46096c31249419bae261423287350e6e1fec2b98812926727343af873515b1235621c85fc919316642c884310bfa1b7c2ef85730b821d6c409841b0f660cdc3c848bb8dc61cd439b85730ebe0e1445bc2611005228e37587550c2d225e2ca8985190226a437089070a422fcc44b48998276228c2a1889910c622a631b83f31141228e44a885f07e6219c450c265120e346c471836713521aa42cc811d0f421e94582889f8f2a0cdc5a4415589ee368a029c053111d053e0ea8b3480c3112c1278b6680a7221c43f805300c2376c1d188851afe0424450406180c2374c0aa889f0dda1bdc67a8061029e014c1d181551146017c0328dc5126604244be809d03de057c4a88dae914701840a788850b2a228c0848ae71105228e030814f113e014c1d181551192371244fc061029e014c1d18155146a228c08481271152017c032809d1926227a454c8a3024e048c08480fb074605940fd809d04ee324c44f8be91b96380c19f82a50492003a451c0fb0746058402c8a36829f014c0aa872b029e374a05dc9411889018643f80bb00c122862ca85210dc226f21c8c64718a6258a05dc0531bb622142ca8c3b06de2c5c43e406180c21c145bf80610dda014c0aa814f110a165423787050dda0e8c57f80bb00ca0e44084812715ce228464989a701390e4637686f3072d02ee5b185950e0a1bcc1d18391118a22a445f8a49086204244c388bb01750e4637683a30de61c145ae88b6829f0e8c0a780f3183d01861c880610e5611bc029815511aa165442688a303be01945f148d593020182249c065088e194c249439180c223544ef872b1b8a014c03286f907462c944c383910caa328e4e582ac93bf1cac02983a313bd2356030872b08de014c1d181551946019446a88890ca6124c4b78d449947018439580530746222c4408ca3110933d607d850e964b014c1d18155119122de573852508c222da464c6f9130e058c6f28d8a80c3014c0aa8b2500ca0184464846f110a21342ca81df17c7171c26186550929269e32a8be29193014c1d1812b02aa0e6c12d88c9134e117c70b888a80c3014c59280650746055446a8c1f19ea03ec030850f0dfe297267ac3a300ca) (q (ReplayFast.packedGroup 6 0x2114207834703ca10644d8868101d2038c07587bf0ae613f410a82170a021baa1a3c751081a103c42c8053108a07942ba888d020e08b41f683f307ea0fdc43e887b06de0f042bb884d130e1a5c43586a10286052401d8017056622241198b2309122204487809f013a0d1c190865505511a863a8840d020e08b42ba888d081e21641f6887d07e621ec02988450aee213434b886b0ace038c075857309fa0acc444823317261ddc003836d1b9a1baa34bc36f078629f40bd899d0d421292207c40d0ea2014c42281e50aea2234083822d0aee2264426840f083626c43a9832905260cdc435887b0d2e05240a3830501c601fc4ce87a7163621f2207c751081a15d44468053108a07942bb884d05160eb444c810707da0fd41fb899f081e038c0848cad028e2c0c3c882930eee1f7420e822f07c91a060f284190d0226c60f2890305ba106a340c1e5083605244db85770ae614043ae85990d01267e0f2889907ee0fd41f983ed1402281c570814916061e4414987f30f461f7420e899f046e15dc1f249958062115a083c751081a13ec0834753866e0cbc3a9489981d622624a5c2bf19c925161278de892831a4c36a48c989ee04bc2984107820e36e2462c04b0c820a6a428c6e10a051d4e30587530dc631a23a9cb050c151a062808b4711d5140639c87350e6e0f943f2880a820f221c5b98887154e041c42c81e500a6214444086550d020fcc1f683f707ea21ec43e836f175a0f0c4d882b311121404442854f026a16546eb8df30b8e117c00784c300ba1252280c36f130e220442c872b0ea6271c445893b0a0210e40a181490212243c1ce809f12e51d4e4a286850e9d1a0642c88810caa221c39f841b05662224340888b128222143a586ef1192231455546818832159c4e0875305c6171c3af86590d0125164a28df0919311a439386ef0de2271c313899510f6096c6884851910e0acc44484310c7617f450285e10bbe03ac0718af4881f0fcc1f6887b10fa0dbc1cd8df307820e5c1908c4e820f014c14583ad154e221c39f894b0dde1bcc3768703111234142b981070ae6159c1f983f707ea21ec2078397180204244948a070bbe347a083c1071192214419783371102250444588850c922aac3518bd70eb5252e4438aa703ca014c14583ad15e2106c1f983ed10f621f41b783c10786252c3a78c950d0a2eaa578c33118712a9e029884494db1a543a648c9886223242fe86df0eb921463a98850944f0c5430b4a1f8d461b3a50ccc211a1927b60548146937b26741aa890a933f2c84002811f0b2a24d46a0843c9267096c480c03b0551226601f81488f4f1e9c4c2875b023e0c3c55347a78ae61cd45ea8af3061e1e9c593875e912f1cdc2c8875c881f103c5ca468d976a342c602405380a6223a1e4cbb51842343460243998092306a029c053110d08fe12182750551014e029887e82ab1c144a4411d8efe1f5a029c3c900a62264029811d07922bf4346888d10f6327c44683f30afa213407d872d09de0a2c1ec8bb117960554543800f002201641248083138a00e4444842d0892220431d89cd0b2234043ad86e706ca0d9c1cc89b3047e17e21e4c053023a225c1e4887b07e624cc480884c9267047444b893287931c141e489338e0a33d427888b78e9e28e46614897916e047429e805310f622140ef8896916f213408e80fb0a7a014c43d88850e0a225c57f81cd10fa1d3c51c86850ef32924252469d973e2f6208ec883023a36e219fc58311190476441811d10fd055e352866482a718bc50f411d97c60fcc0a9873f0d1a0a2c09d8779110a0cfc16985771bf2213434e8889023a0d941b38363135221f42e08d1d083200443f183e4823b22141f98385070e04244998af30f4e1f044cf811d1902001400080c9047a140c218888102ae16343a988b682af1d7c18b8156933f024c2cc815692671cd42ef89cd133e1baa3bcc3f30b2a24cc5ee433f87e621ac549868d02761de42b982b3111228641c28387067e032427381150a0610b44de888b0c9a289a4dec5dd04d237d219fc1090a2e21ac1f989bd079627b44458267067e10e411d893a94330fcc37189a91c12163445bc8b7111526f620b8bb5066a0cb4553811c92670fcc2ca8897143223846eb875f03ce118418b893282af2bcc3ea8be90836121c19d4153910621fc5f18a6d16e6150c4408be3137a1a3434e888915e221f468e80f91b86054c0ab4af18c7610c41f98739158e2c6c4e6875b062e26cc5788af3090226dc3c04d1d950e332e5d6800e937b2f8c4de8a6d8a9a11c44428a1987e616544a08dd70ebe26a43098384937b2f8c2a187798d1a0acc28b83f3051604ec3bc886b1102222421889bd046608ec19f84e70192140a3bcc3f3070e1b8c3ad89a90b221b9c435888111120e6431d84310bf226cc2b982e905c230121ccc881111218ec536415784920164041803902ae370a19fc77f0ef21dcc3d2811d0126023c634873515e5055e0ab839908aa0cfc50c49bd8c7626f2622c24b0de9309e19f8cca9777077c1eb84188d1b1a34443489f87e618dc28e889e95b303d4622498d8c72118461348a997761d72346c68d10fd17be2f783750f3122961ed8418913321ec446889911091a363468858912f16541f989cd0dc61b8439a8737070a238428f875f0b8e0c5c30984c78d56) (ReplayFast.packedGroup 6 0x307c37186df0e6a0e1c1c288d504c209743558837106a1e0408a8006851f1c342ce875d0b1a0a36440854b09b6174212bc28d10f6095c44640918e1a18f4218875b13661d743508091166a12cc25585f909020a3c36c42578b7a1c3431e84ad0d422d7412b8881148e267c2c6884b03fe2a0a12bc70d0e5a1d6c2bf8a47086226cc2b6870d0eb6095c048c59b0b3e1dec5cd88030f6a024420d46a18e1a227a256c70d171a10640da8bf0851b1c342c1889d113e12b42ce88c10a96136c386863d0b0623642ce88c10c921a843718735070e0e140c8810904b6097420d89b9051a233444a8b248d431c3431e858311b216744608649183e1d6c3ae86a30b1a1a84466859f03222d7c20d87fd06520cbc23286cf012a29543378835022e2d4c3558777087226ca2cec70d0c7a307c2188b13065e167437186df162a0e122cec70d0c7a1d6c3ae89b30d5620dc3c081b90b3a0e1c6758382895b1c342c1889d113e307c2de8b8d083212b40e681cf118202542a584db106a174c2c6875d0ebe1cd435544ad8e1a105c2c1889d113e12b212bcb2f0126200a094c889108a217c34b88470b7a2f6c0948859109a07fc4bc8ae5110221ac31d843104ae0f2c3a68cdb0cde1a542528ba91891095e1d1870d082e10646ad87d1163e222c39c872904f634fa094cbdb10b20e8c42888810a96136c32a8065025225a46218ba31a0200dc12b4851962621445f1841890a310c442c83a30e1a16f40e681db039e28ac4428d830a8204ac475815f061e037c428875a9b07073c0ed84310c761f441968acb08f612ac69d4bdb8c7a2f6c426897915ca22044358431046e180461dc66f0e992f6e5f988a0895b0cbc2188c1f0c7a10645ed81cf0ffa28ac233847b08fa34ec14984ad173d28ae0c78a2a9627105c0c8841a92ef10640e6897691db195436947d194160b8457b433b8eb6105c20c830f01562c7c0f5c33b0fa207aa42fc33f108a1a5c42385bd111a360c396870d0f7e23b234bc88307e621ec1f6887d11120dbc4238c3b108a217c627847106de1a5c42c8d0511420f5c5ed878515562c4c11b83310872013c14d485f86de217c627c84d0e9a332456e485f90be2f8e1eb88a090bf1c3442f888108622f8c42c8b1311412f8e1b783a313fe103c442888b0bba313a589caab17b61e141f9823706622f8c2fe82950bc22c4a61dcc3b108d360e4cf8bca908f1c343a8840d00a603ac4234d8192ba22326bec36f0d2d30ee4448883117e0fb4422887d111a160c49e4b2f90262cbc6d9493d927a21aa42fc36f10bd22fe637888c90bf18bc31e863b117e30ec42f4d7b8afe19fa5e1c595178535de22084a49ad7011c23f4d65937612cc2ab8d7c9aa715a46a74d519376308425988069a9f19f433a880a9a8b051c20d8111065e0cdc69dc78f101a133269cc25b070534d634886029a6719642f186149827044c60941078e32041a697c6990da922a639c88a9134534ae44d850c9827304c51047a7872e04243d34d298cee2ff268fc55709d2147a574c4d50d322ba2688c43508f926060898b9113020e0a666c5e91999342e44d845909760c02680c655139625d2621c1f71885327e07e8d6498d3114c6344aab866e2aaa634c0fd0a1931962f386431426180c5788963806e003a094c54b00ca1a041d18963025211ba34bc54b074601944ff840f0d2d18762308a550a0204243ab861d0735313e23085010eae1852589c3f516250e660218398985303f46c0476b89661daa45ec6350c5e22f25f1c6370bba235411b8331114e2bdc14d81db009d2f7606e86f7072d2f5e33b85f897931ca413d839c978b15bc0b74b918e322e44510448f9b06123a0dac1ab163e1b8c1c341b1836a06c44d483869753037c5244a19865a2862569c71d15a52e7e31d8a968c671c743194b9d8e4a2972594c72916511a7e383869e94330f6450c43c987b20f224d3c71f134d162639685888a3b1c5c28e498d8e3626325cac70517392dc61458c28955f13bc5e441ed851607b236bc6d71c0d18ce3198aae968f1c5c6eb4b2986e235aa0b8c37302e1140638d8500964f15245e24b238e360d4258cc53b16e114163838504920b190c4824afd8c86354a34fc5eb0d3d232639588c885030dbc1404af58e4a2ea2578c7291b0d226e25e889a86430c846954ad582ce0f0a55fc13101392aae0ed841c954f2c141c34a1783b203a40a144fd89fa34ec24448ed8e5a1d6c07585bd11da105c1878abe91db15b42bf872d148e1d6c20b84190b3e0c3c50c88ec9087210c4ff887294232ca42ab8928940f1ca444545898e6a1cdc37085888f7f1efc3ae4a05960e051a4e3c8130f8526de37686ef09ca044c1c18a110a4526c62fc8b990bc21b6440987c304d90d1e0e883468f272ddc5c687910f26085410d8296933f0f6c5d8893d909a2a1c0ff8daf122512d60e884b492272a1c0d2819f01063702487c04b05311efe5c68419035e2fc23d3c411028d1d4e32a89cb0ea609dc1534171825a05c406e47538caa272c632809c8d431c9c56a469788de1a02094c65500ca152c15582af063a272c489812902c5024604881ea8d03195449e450189ca34da27ecc030c6a11843ab8bcc8913300c31a84610eae186a207c729142d03ae0758886868f07843c84107958e2c643ad40eb8ea2103402981070aea))) (q (q (ReplayFast.packedGroup 6 0x196c32e8b21087a1d8410f4071811e1c3407585bd0e7e01c415a887d07da1ce459b841708321d6c45080ab061e02440948d26856b01c41a7412986d20ad44d54071811e1c340758ae500e204a420b8419015607340e8886b065a1cfc2de884d01221d3406f8cdb0d2a1de2094c07107e604a443d4071875e01c4145808f03b203a450b83e5083210740a4810907ee0fd405388cb06de2f2417280cf0f221ea45e242e581d2065417282df056622244e0888a87cb023c0ec80e9083210740a483f707ea029c47540918e1a162440c875c80e3023c27d809115ca01c21a7ca0f10f901c639f813b069e01c442e434f8e7e0d3c038c3ed00e210621a7c73f10de01c450e409181222b9442c81d9011e37b217ac063018909c6138822a84ab15b45c985fd182217e2047c08f07ae228412b408f84aa0244047885917962234426872d069e1a1c34c84a505ea32cc2c689cd10f60dbc664434f950e0d3c1c9ccd7199509be543870d0eb60fcc43d836f14fa33242528ae9186600dc665408f811e09566dd821d95ca0f2a047c21d011e0a2c3868889109a341445082db0e9a1d2c66d82370cde1a5437884a511fe18042fd8555196610dc36f858d1b65023e4468bcb043a1c3414580eb109a2a1c047888104de0954019808306bf244c0d181f311d205ec545894a84df2a1c206813b05160eb438680eb04de0fcc43d836f14fa33242528ae90d3227c422283431516003c096839284df1c34523858d04de1a1c34c84a5067732cc17ac6ff199109be386872d0eb61a8c54380eb05ea222c13780df175a003c041830506862a2c4748cd885eb136c6b4426f8e1a1cb43ad8a4718ea1a941f2408f8e1a0874444857f0516341407585bd0862012c2b68481011e0fcc1fb83f510f60d7c69d408f8e1a1cb4523875b1366204c4078825099a023c0f08d450b41087627d82b31b762f2c12b821d036a2164125826f1099087638682b317961a4c6dd80eb03d61cb44268a87043a09bc44082f50c86222c63a833b148e1d6c35283e501be2eb40078083128a05cc0f9819a87cb2d3c2bf8a1086770fcc4de887a85eb012c32086930e1a29e437a842d090211f4261845f05ea1d6c35186cf06520a6412d8613064b189444542f5881a04ec14583ad07e621ec1b787a684df2a1c3278a790896110c0078bd106ee332210ec2b3179636ec4268a87049e332a0f5c2b3111906d642c8bcb0ca21a4c125834f060a29e425e8994822b001c159811482530dbc6274115911a160c08a82f5036a2114423893d1ba104560da8129108a001c42385bd1092215c0ff811507da0fcc42e885b150e0dbc53e8cc9094a2ba425e8451001e03cc0d241b58b06211c2de81b5108e211409481eb10b20cc42de83f307ee0fd46e8821d110a21ec50e8da506de04ac3958881073a1904511421d908e16f40f5812910b20fd41fb83f3066210742b68da5137628dc44086411a9e11fc14c8b3b0f92118413741eb908e21140f5821c85eb1cb438688470b7a1efa10ec70d148e10642c681cd150507ae2c18dd103d6211449e884683d7211c2de81b507da21f41f98845108e04a443d870d18421cb42bf856d0b060fd41fb85bd06de21640f58331143a2cbc4428da50c6e04ac39582f483d71c341fa83f70b7a21644268331143a07fc6d28a830b1a2f7c3ac8db30c2618dc14c4129911a07ac094828b108e16f408ac72d0b0604520f5c88d0252211c2de81b58e5a1c342c1841708320cd41968b1f0f6104a60038845108e0fb41f981b5025207ac448886f07461a4c4b8821d00b22d020f5c847108a0fb41f981b50252001c32881eb10da1a4c125834f14f20c942c1884f18660c140418456864b0d3c34986510a96136c03286cf0d02250c192861f150e0a220f5cd7d06de0e8c20785f30e1a15b42bf89bb0cde08740f58842843b0e8c328824b12e21bd402f8a5c83d721c443c867f0cb618720dac70d113a22ac1b783a313fe35f420788cd118213f446c412987da21f41f98845108e21ec145836f074627fc6be840f07ea0fcc2b689bb0e1a2214440888b1a9e187424487c9043a09aa08ac70d0675001e441888910be045400388a105a60f2c048c74b0de6313a003c11501221a5c0948007108e16f41f2870d082e106405581eb036a1b8c52187b087cb04540488697108e16f43868419036a356a08ac85f17c6024434b8129000e045434b8845108e16f41f28977110112b6445846911090f9658984191456360a147c2d317950a361a7886a83d702ac3ad8b1f061e07aa12bc3db1119045638684170832076c0e7882d11d50246094887a800f211438688470b7a18f412b873f000e21ec256811501221d6c3af86e30dbe1cdc39c8387070a235412e83e503721f7c3ed87771012045c2d040918e1a211c4228257000e16f443d81150d4212b439f80910dc61cd439c838504c21aac5e9882e81231c343ae858d108e16f4003884504ae21ec39f828d0e1a18f425681150b3a1a84218809113660a3a2cec26113de0cbc3d9838516920f9411883670fc50a3e3558831105e20dc3fe87dd08ce0f944d689a3161a1e0208ac63d0e1a08dc198829508360a6c13081b51b49001e42388450e1a18f42de8c1f10f61a84003875b0ebe1b8c36f8737070e0e1446a81b904c21e5441389a70b41001e147870d0c7a) (ReplayFast.packedGroup 6 0xa9e1ec81e5083a0cd461189028543011c058429d86e62a4210ec6550496111c53c41b79ade34d20cbc27b1af1050612282a681b720143988c0880e314e4544402780e2009c44740578b26204a013c057004e08740cb8057081a04ec0db8de715620dbc1e187250ece15840e38141013a29ec06d82a105f506de0cb836f1992009c4c987250539065e02b802706be06dc01381e50e961bc40cb8886836f009c57281b70836009c3a5887b067621ac198885886771bbc02b81b70836009c39f871310d6189416e82e313822e7c44588810c9626dc2568a3a832f1d340cb8adc856b330c3a44027804e223402b83db1099009e02b80271b75065e2d48cb281230b7417185fa804f009c6dc8886804f223402b8bcb150e06dc0488bad001e00440cb8859004e21ec3898b2b0c160d8402b8091150e2eb40078027056a0f0415f88e912250ad600880df006a06dc43d8713169e182c36d836706ca2cf43bf856d1016195c57484a4832f2a1c5d6800f0106092461388e9056a267404e819710f616c40b983610e2623e40e542b58492020c1a6890b107a2b1433484d70949065e5438bad078233241e1800f057e0b1c2528173010602741a68cd7097212ec41e819700a902462d4833a80ab0154124803880af01c444780910dda015c4b0888a80af015c25a871109ca129c048862f0bba187202bc4510b4212d40488489039a129c37784fb02760ad40c2845f00ae222c51d85511586167215ac4fb0b1a12c202bc60f012218942d08489039a13f425386ed09f604ec15a84df0bb2015c2a844b58b422212253c5a1094e221443d84fd096918965b1888c8c3b1bb43b387650b1a1a8c37686f30a422c1c30b45d798d602722d0c99108a1167639282b48123024427ec1d909111366481888681231d2c04844458e3e304a048c091111905ae0318490812311442538091036e05ac26d88f314c105ae0db8419110213ec09d81cd16d61544235888514a2222421889350baa04f42c68ae6812305ac26d8057836e222c3878419082e07340e881e1065211142c480570e8a19bc36a862d0c9e30f4048405790d62134399887d150e26745d6800f00fe015c062416b836e2204445870f0c6a106420b81d1088a162461e84d9009613f444285ad02d516262b686df0bba178c6bd874482d706dc20c81e103a218d4387840d027613643c8877d05161e8c1d6816b13d2302c2f2825f0c2e1a8c552416b86f2042408f8af501a205ac43e44a7894e11462288886894f16f40db80711322221420c84170ada07440f084a710f513f60e684610a0211fc2c684c30bad13660db8419082e07440f0844511d5133e348864f0d9505ae39981b7076e15b40b544b5822606dc5738a210706106420b8365061607440f081e51a5a0d1a258c4b10aa21752253c1130fda0e0c2d1830b157912260db841888a306dc48144458afe15b450c41b780e206dc44742a1872e0e7415083ac887b0eb41cb44378c4e222a1c9cc2b11150d7e5f1884c853b1d943358354836f13ec09d835f0a2e06dc1c9829d110e153c0f2887b0e4a10343b3858d15ce06142e3810908be130c3a586f3072e0e741d682a1053e09ec24a888b07cb1404440429d86be06dc388839310f61c94272840d0276317c3b387650b1a148408482b50d620f9425286f30d2a0e5c1ce83ad05420a7456043e58d6237c21c9c1b712fe0d7c0478766836f06dc446435f836e2214391888d0ece1d942d986b106ab29b425241b780e206dc44742fb89b20d5469741b7836e0d7a172c1bb131509be0d68b50836f0b940db80278e7e0f6c5d88bcb132621341b78ab1133a29f4543807f175a332447484a5001e135c4898035004e130417d80c4836f0b94392840d02760ad462f89910ece1d9404b84df110a163435a86b1030a2b9c44584a5021206dc23084a711020e4c20e891f039a213404084cf04de21641d68af516e10e4e2b6809f06520c3450c809110d61a4c3278ac085cb0b941afc575110d0b9643d83e710fa2644442811315ce160c2c6884d0ece1da417286f70d6232cc25242f58c662222048c09111110b9626a87690bae1ae447442b58ece1d942d88d5e84df272c17a41858e222f7a0a0c561030903ae49385a2812315b4625857f1251023e2c687ec80e31c340478071082e106405581d101d60b92038cdd100e22234047870d012210640e88417015603ae39689bb0eb615b42bf830f170d0246172858307ee0fd4172808f0ada26ec1d7826f012207340f080eb07261e046a740eb83c20fdc1fa82e5011e15fc2b6870d13761cb407585bd12521e5404a8c4b0cb6196441387591672139449a86eb02822162048c2e504de0fcc38680eb056a024406f887b109a21ac1b78cc906be021c53e84a485cb01c4446426f87ea0fdc047856d0afe09bc61082e503c224a2172c08f0afe15b450c841c84df023c38689bb0afe15b439683f507ee03ac17281e112521964435826f10990e4e06f836d909a0d3e489886a85cb023c4dd866f083a0ca4426886b150e0e4a15ac3f507ee01c4047841d143a0cd443488d1137505061fa84b50fe605044f48145003210f20a0c3f5096a1fcc1fb83f3028204343c9836d0c82000c21e4291972617f2048c08f0afe26ec20e8149014e0fd41fb88eb16062264500829305221fcc2b689291896)) (q (ReplayFast.packedGroup 6 0x221a106c20d110d07ce0f9888683ef07dc44341f983f2221a2d3c5a7110d082e10588868b97172c44345398a72221a2a0c541110d14fe29f88868a97152c44345c98b92221a2e7c5cf110d137e26f88868b9b173444344db89b6221a2d7c5af110d16c62d888868b5716ac44345a98b52221a2d6c5ad110d135626a888683ff07fc44342038406221a2a3c547110d081610288868a8b1514443484b86b2212a51dc359084d28c63938469086d1e4e383824b0f2528ae3208b6e9447044c2924a178af2301a2cecc4b0b390a8626482a0942709bc6334a118ad215e45d98a18820f0ff408349e39276278c23a8aec93ff117c21b49fd879e34f24f8c3731a4527b65038c96808b2b3c14c80450ef90c7618e8d5893cf1cb41b183d307fa160c4d189bb0ada15fc3d741978746065c473806508d52766167800e80530e7c1ac802893ab1c1c32886830bd22adc666860309e609144b149d186321ab24dec5eb001d14163838447151a141428941f5884607d440049b988d213da4dbcb650ec526ae089871307e6304c5c8838308be1a8c12d8613134f192c192499f8a7621e21a2c39f084609642128345189902ee05d846d188d26761f581cf083104ce09981c1084d26661d08424932b049c1cd440f8746103a4c8c113134505160868144817f109418e81c1017d09c61ba82c904e1263614b82dd0531262e2ca85bd1786044c20184050a4a148442f8aef09c611c42a9850a9303281c1ce497989de1c9c3804977846e2e7a4b6c4631685137629d852c82d7195426e816a92d3192c503827b086d222e60c85328f271e4c44540298052222a0cbc1971115041e083888a92c32754445495f9302222a4adcbc91115252e632888a928b3234445440f881e222a4a1cbbd111508fe11f888a8bdf17bc445460f8c1e37fa1c8c391111508963078224917322e444549419632222a140c281111524f662e888a926b2ca4445492b984a222a482c9051115239e473888a924f25b4445490f95e2222a485cd7f11150e2e307838a92132bf444548f9996a222a479ca4d111518a6314888a8c0f181c44548f1986e222a474cc3511152366509888a91a7294444548d191a6222a463c9d11115230e585888a915b2db444548ab9716222a44fcb8911152276525888a91332a7c44548678c1e219a44ac9d9111522464f3888a90f3257c445427984f2222a30fc61f111509d613a888a84ff09fc445446988d2222a35bc6b711151aee35d888a8d5f1abc445427b84f6222a390c72111151c9e393888a8c97192c44546478c8e222a326c64d11151916322888a8c93192444548778c1e2422143c60f050d0a1630782848513183c144462b8c56222a311c62311151886310888a8bdb17b444545e78bce222a237c60f08dd1afe30786be88db183c23646438c86222a43ac6830d9521ce1ac86510da921c6213842506960eaa0c7c18f028d21be14a80a7052d21b60258a9a8617012c46289e306160a5a42fc1e313d921764e080230bf1215e3098388822b009c08a485187aa23c23f1c7e30839213e052847e89271524249484b874a108a423c05918e105061398140908713bc41ec53d0a1d20de3278996904f1ce4495476b8b2215e440141d783ae334a2aecc21165d0c2e1858aca86371c8c3b242f785ee0c6c16841a987b219e45ff418b8c7a1efa067c733079e0f9c1b18713070e0edc0d484190e8a033c2ae818b0ed50ef61fe871906c61cb4563825d077a1d6c33182b90f9620bc355481999e60bb2404cd530e891f8e20b8295053606b418a8da48f7f19e411b89e48f6b148428f810d16fd1976387863508c219723d8c2e305d22312262c6410e220994230898d06be163c30d85970dce17942f186d907120c6408b84c48f4f156437547938bce27f205dc0650a7a0e8c395812b12ae02ec0b04779806212f422e4761849a323a014c64b0052103a27bc4f7024a14ca262ca2d12521e442628773008611fa394c4eb09d22dd46418bd68dc7006c06487768db71bb451846b5829603645d246a18e22221234bc3fd11511a0639c8b7c8cd7011c60e46698c72243a32ec1130cb72f346c285248c7f0fb41e786278e5a1c34523875b1aca105a30ec5950a49182e39283948b471d142598d330cfd168637989988b3b15e440244fd83be256a26cc2cf0781135e290851f02322bba25dc7590ebe0c345ea44b98c7e230a25ac2731c0512c63288940894f050c0a3801501e2033406586ea88a31cb41ed8aab0ae234a43a243b587ce2e02184cc4b184221da0c3c4f309e2061a16bc7330e8a0ed40d4841706120b5c47540538412081c029435f8e22118431a8618869b06b46ae42a7895e17e20e8ccd10d5901c6446887b00e21d440e88bcb054e21cc43a811303ca0d7a153c71309120cec1a682a708a112261f88b4a88a31144463434d83c237ba0e8c0710e462f2c1a681d110e90d3626c834d03ca221a1a6c41d066a308c44341d192062d6c6118ad1090d01c644682fb00e22f2c435887b115a16f43a8848903a20784442811306760d32244c8ad0b7a1d444428113083a0cd4196841907e20d32228c11306990d7e0a3841d0832029c1f783f111d50d363ca8781104e0d343a28d4f09d2155c290434d8dc21cc42d1852086770fbc1968bea80e31c8c0388a8f16d611b217dc0271105) (ReplayFast.packedGroup 6 0x24fc012c3590841006e2f9847109f6006c009888d0e5a01342ca85170e2611bc012811902260df4292885711b5009602685950e261ba200dc4470e0e004c44685170e2615f44268c6113162112009c01310b201341f9887f0036212c422401396c2004a00ec25b07022f041924013935201342018405003a01cc0098095106a009446d84b317a9009632c86aa803b1654389801b13521cfc0268403080a0ff41f98025023602a41c0825d15ce148429286e109d613a446d801d0ff620bc23286ab1912321424c882100461dfa00ec0a90f521f74408877302de008c11a801f003a0f8464284650ffa20c43558499009e02b40ca858a809f171c0ee858a804b16541be8403080a0ff41f98b550f1e1f3c02780770a42147c08b8381004a2d2414c877308ee085c2e386eb0d1e07a203bc095106a1e3c3e788110fba1ea43be86e109ca13ac27488db004a05bc35584990cc6162c03b82991836008c11a801f003a12041f0819080ef13ac3d484e902de13943ee879b0fe21e2c1cc801707121dcc0778a710a361ee461683e100ee11ec0c8c5c50329013e20284030f1e1f3c3c18b5507e6165457784d70c3a13ac1c088bb004b0a4c19e8235159a1dca009c7130b2a01341be801b13521cfc201840507e601cc5aa878f012a20443c187cf101a20d40128389052e0a5408b833d03262bbc26b804f17be163c370801311b61aac24c86630b16132c0c882f28327165404a883500861dcc0c9851f0dc21b9446d821f0cc61aaa0c9c5950a3611dc2e381e90ad615ec5ea88130e1612ea012c04d080610142ca871300e6025441a89a90e7e0e0457385210a4a1b8427584e911b62bbc35584990cc60092039c595161a37da012c04d080610141f9859507320a6c5868b550f1e306c40887cf067a162c03982f30326009423981918322171a00dc9a90e7e0134201840507fa0fcc2ca871302260df4290852510be0e2437084eb08be2d54577878f012a096c46d87dd0f9e20d435183250c5a21940258c1b13d2039c00f801b0d560f8c14d86630cb20bcc19e48658b2a044c389852508be01341be838904b626a429086e111b61a8c1928403080a217c04a88350f8e1b9413682130c5a1aac32c85fb0c86192c43249a9809a165438989a902260df4290852507121b8430988da935301342ca871313521ba61328637098e228c1bec6e906fa1482451c8a30711131e2ca86e5098e147a451cd17114526a602683f30925131e36f861111b5124e4228859109621fa08cc883108a216444084931111028e032854902c901365e185950e26237c4c2875f1352046408b86e10e6e1cd435183850a3e096c18b845f0c260c94263862d01461e3c04a84d717aa1e0c3e384af09020e64026800304d9028e2ca8713130a1cdc3af873511be04644d48385062e1b8428f8613098e096c351845f064a18b458a80a9090212bc40140a18142028c2e34b158b2a26143af86e10e6a147c23287fd10621aaa08dc595161a046a589c20b08512c362ca8486928f0cdc4a34b0b873e0d6421149ed873e09ec4f6445789aa115a4b6c113021e1df451287fd12d92c1e064811f0f421e6c0784aa7960a2a9c1c2810b04ba1dca538c777172608c41b28a7095bf08e456f4afd89b607fc2a585d895eb187c36748998d6e2262540c65312b1296e3958a5b15012bc623085dd0862140452a8b230c2a26b40dc83171366074224bc65509b6125a2b7c63b086217e466f86011732178400f80e50efe15bc2c0880a95d3192c13d88e895cb204c70843919216048c1c84acf8c6a2efa562c203013902961ec83310c6e099420e8b5d06760a645a487b918420fc405281d10f2234c448649b78b5226da4d2c65513492b0e2ca899c958308ec21a85fc957b118431785dd0e1e0f6433c85f90e8a312c37087311906045c2914ab7863616da29fc53f0ba128361ed8a0c954b1c345234a9f95161b4254dc1f9041a02724cdcccf13352a4626d8494919f0994025886d0cd22b3411a832b119d2a3e04c84e093fb081421345cf8b9e10a216bc9fd083202ac16b4a4d8caa2932546c7230b5a1d9a031c063055119fe25986590cfd09462f386af199a2724341866d11f20944111896285970b2c3364a43841a07e452148f18e0e33346b948dd89e2237226ec4ef0e4e11a426e864911e121d6357887486bb08341ae8426936f1c844db4a518e4e13bc5284a8994d610ea543c7f108752a0e08a888294f713542ec425180120034128410183120402443c88713310dfe373837f0c3129b63618a6c8abf157c38045638ac61c02536c5b10ed123c626d85450b4e11a44788d7709192986105815e8d3b13bc34e499789aa1742322c6450bce265a528c46909b903062ea80c10ba1293626d86d4949717442ec81c3041a290e04e88010d6e1b4a4dcc54b0416176216bc3cf05ad22a638c88a8933b1c5460144d78e3e135a038c28b00e121b631c886c836f127c0db41b18e3206c2443c3a103e90f361e6899c8e2f1c6c69b461d8e2e18722a1c54313711a0638c8680904f1c6441344d1873e1092267c4d1099d014e04c80528a6b194429a45bd8a92327a2a6c5bd0a99153e2de854e8aa716f42a944e18b7a13822dcc5bd0b7116de2de85b68b7716f42dd45d38ba6221a2eac5d5110d17462e888868bb3176444342098412))))) (q (q (q (ReplayFast.packedGroup 6 0xd4421140bf817e108a1a8c1f910010ab61b88d6c855714e45ec42a58c2a186418b826a84e712cc2fc424989b61742121c6a904c60fd463a86d70ebd05be326816e845717ac540421187da1062104c15b0a0107de272859511a107161d08844836b151c53041a781a6044c3ec4197953610a20bec12f02d714e44914163992a20e20adc58d0ba505460e28564829b17b433640c38caa092204bc46b0c55014e2168d94805b014c0b1820900be025c061813b029a001c44787250176220c27288890a2e0e8c0cb89cb09be11bc38d80c50ef205ac440846102fa00b451f815a805b02ec1d18151005a2c8c4ab800f04b627c20bec2090bb1058e061813b029a001c447872500a61d943b385b11abd0536029817d02c6052c0a684df0a8e17620a6c0c3111205341d1817d01fa03d40078163024e12d443580fb1bce0dc45ce81a7111d058e0a6817d01fa03d4007837101f6014c2a380c311120e8c2108163173a07dc44784b510d6379c0d3c95d033b30c4446414d82fa03f407a800f06e2084406188890176145c1d18379051600ec032805f029a22045ce893d19fe223c2ee863108c226742cd8aeb0c2a11f435486a5085e271c135417d80a6151c1d1817d00be067404e812703ee057a0cec17d00b20194029854701860e8c13b819d034e06d400784f313e21bb428741b58136260c13b837104860af41158d0b13a5067602c80650a8e0e8c0ff815f0a1a226c22c819d0732127c4f541a790d605f402c81b5111e030c44480531bce069c6c041b584ee0e8c3928ca713e231520d3c05900ca151c382850d12ca11620bec0530a8e030c44483a302c231040b2812303fe08240d3800f06e212d45ce886b1bce223c4ae888d0e0a05f428741a78746014c2a381610246002c0d389630a19069e1d180530a8e31040b28209013a09dc4e582a482fb1bfc37b8a5c8187030c1268059001217cc02983a3042e25c40be81a7024e07dc62d847702b6151c01a846514da1832061c5f30186048c0938217034d030e06180bb0a2e242c23785f300a60a2c10b8293001e09240da85470e0e24520dac883022a0acc0da424980ca152c54840c38746223c0618273001e0dcc091896681870e8c447872513e2003c1b8860a80a7014c0918127018619440d3417d874605f20d3c3a3139605f61498847001d030e0298127074605f404e805f0186069c47340c38176030c44783a3049105f605d80c3111e014c0938123074605f4124caff10fa0dbc2078ac30caa22020bec0bb0a2e0e8c0be806500b211ac440800f1586243a0bec2770746328a061c0c300a6049c09183a30e4a05f4124809d173a09dc4fd86f30dfe003c07e8bf70a2509260be80bb00a6049c28b8197034f017c44480bb0186014c0918517074611bc0d388811646096c1ad82ac834f017c1d185491386125400782731a9105f632a80bb0e2218b402981270212145c440819708c2196a061c053110605f40938123021202ec28b83a3034e0194329839112de11bc007824d018625cc15541a78e22145c235888114ae250a0bec0bb0e22220c02981090276001c447872515a226ba0b8c24910d5014e1d18951073609dc029884d02e236c46d7817c80a7014c4a6417d874602ec28b84a680a702ec485871b074625440d3800f06e603d41cb8725111e014c0be8daa80a7017c029815a834f077c05d890b0e360e8c1cd825b00b203f40ad81610a92220431a81a707c6254c05a84b906a2222225cc453049a00e21f1c7250c6a02ec230871b03861db4351861a834f02ec2b5890b0e360e8c44780530b2a31444a98d4119121aa435281a7125105c61d1884d07c614a45fa809d001e13cc0b844a782be056c032854c89331b9c36f83b688ef0e8c1e58de712fa14a2232c883022a223a210c05f0412058a05dc8850e5604ac1d18a030dfe02ec2a08b410a62316c2d7820912a502ee442812b121602ec1d1839b04ee1cac14e8957110632f45b943e3909a36bc6ee43e189be0312061cc73018631e21ccc3a319261bb437b850e82fb0dcc5ee817d1c150cf602c8c7a85e718d44404293874609cc0a089951395087e2308880842f194444441e988c21eda0eec6530a09064e10481f70139064619a832d0ef905be4c482751461046e3828703000d046667e85d509b61542077c58d0ba901de2a2807389b61762027c3f30c4d01360bf83c4803b179c19286211ab21bd200dc3a50049004e009888d00362204389872d11b6013420284030afa15d444185790ad2213435183fd10fa0fcc2ca801d0b8e130c2648b5512521e6c3ee865f0d4a19643a283df009e211408984a6809f195c43f81fd01f6013c0d2819f10b205ec0b9864105b612944008889097e190c367401d8026223400d88810e261cb446d804d0afa15d444185790ad22134351859506fa0fcc43f83fd10fa073403980a9161a078c42280fb009e244c42c886b19de1904564811b1112190c00e40738d460df43968403080a0ff41f98b5503d224a43ee81130cbe1a9432c83890e8a00741ef864b0c86216425c88888037004c44685751106006c444872d009a165438988db0afa15a42bc884d00ee100c039880280ef1c4c2ca804d06fa131c31788a30702184c292407387fa21f4351837d0cae1a94324801d0712044c42285bd18c235dc40b8cc8809f) (q (ReplayFast.packedGroup 6 0x1c5c29284e9022224a2049c0a90e1e287431d8115110617740498b2301a2107419a86ab0466270468c866f195e2232068c41901a202a4387863b022a220c23085dd0c2a1a8c02b8195111a1c143a3866f0bf210b414a865d108a151c36d8764852b118438786150d46255443d419588c218ec38785dd0c2a1a8c33c89e50466255455e887a822b13ec08a8af0815302a43e8841c8153015c2388a1d083202a40ca888484d719e4687419580ae11c423681950e4616b417d821b8a72245a0cac88f00ae11c44ae888309de14e42f98b95111902a623680a9032a06ce5468884832b21ec068c3f3111d02a605480bb108902a64318841188e2182050c6730cf6204a049c63b1581015e02b8bbb01a20cb402b83d703be1c3c31d88a705d210d421785dd012602845d98bb5037606cc2e3847315d6185405489c10ce6204c41789d0815308cc16f826b17f606543e180cb019a135c40940938e1e18ec2ee80a9054a024a050c5dd0c761c3c174843501a20cb419a877d0f8a1e4402b81df114e086c050878110560f5c21789290ce6270411982df04d61ddc38583f30b4a171c239861509ae033406a81948437177431d870f01a20cd419687811056015c0ef88a705d22bac591861708e6126c2e387570b49034627e8056812711cc30a40578c76015c1968093046e098c14a40938e1e18ec174843105e2015c19685dd0d2e106c0f28093086a086c36b8845017621ec1348383070a03445828a6e84371c3c31d8057065a177434b8bea80af0ba421784310bba18ec38780570c2a185c23984750576086c3e1837b01520b542c5881f0ef619cc4e0823304d60c2417182e7083602c41c0879086130dec20e8bb51a110b5633c83d913ca0f24119826a84371c3c31d82e90bba015c30a847508e6185c1788435085e10c418482d50f8e1f143e484eb0dd6086c3b980d108f2202c05481d5194911e62ee847889d717742ac84ed1026034c23cc6730cca270416c8c211aae1ba216ac70f0c7617741748431085e0bc402b8615061211d415d8617086a02843758559102619cc33289c105b20b546108b5b0dd10c26408855b10261cbc2c542bb86622b22050c21b160a09aa03ac591178d015e1748435085e18ec38780a1046e0b6c19882951592184c12f804908f2015c2e381d506f6074449480750f9627d439b875d08220aea050c2e9085e0c2417884310142126c0f286e889370ba4152841b05c61062152c70f0c7613ac24d85dd0b3a1f142c981d10eae1d541f985c70ab211cc3758aeb04360a922c9c70f0c7617742c983810b8e156c2ac84730dd6086c575459d90622c0c35644eb899202a62ab85c681430ba4217830908621984174843105e21c3c31d842f0612028417185dd0ce61a944e0823305ce13ac3e1882506f6106c1c087910b4a02a21c0c1bb07e2171c23982a486f707540f3879081430ba4217830908621984339863b0bba0ba4218842f0612198435282f1138208cc27587c3104a0dec2d2879101420cd40f380a9899202a4058437b8e1e07545da82a508e6171c0dd841886130b4c2f98c6f07b215a41848ae485e30ba421785dd0c761c3c2308b230c2a163c18b82f117de19e41e483d91382167411987c505490bc6387863b08c2163c174842f0862198416d870f0c7617741748431085e118430a858f16460c5c3308673138208cc21a82f105c60e042cb837b09d720442c5437b862e1f0c3c8826b03ce162c20d881d06f61c0c3bb438188c21c3c38b852509d61dcc5fd88e107022a4c3c842e385c60b744e042f18e1e18ec59185dd08c2163c1748435085e10c417883350e16084c4e086730cc11c2e38784610c2a0c5c2c786ab11c21a343c88773160a1c0e27584d68d571c3c2308615062e0a945fd87c709d6025429181b91a6d0bc6387863b164617742308615062e163c1748435085e10c433086730cc6270417882330d562fec27584d70deb034429146ab91c210740f380748cc31dec40f858a85d3177431d870f0bfa17e417082e90cf219cc33d866103be079435588130ace1ba4230858e8dd321144268883111a363444246d790d2218c42088491b1a2182355c1e703aa1c3c3c884170d2f0c64513468f862a09aa330c63b0cbf17742fe85f905d20b8420e40578bba2bac30a831715c61ab40e88057105d196e55b87688caf14e434b463183e62b1222bc4db08ad18ae45a8013116105860af8ca102c109fe4c4827f140e22ac04b422b848a08aa30ec88911fe2162305cc31110517b643d85bd802622122bdc5130af614322dbc72b0559041e39c81068af713bc2a944d986ea1362202cb6918350c8619083c08363074c20281b08ad71ebc4d1437d955a0df41c4454d8c7a1c4c132863315da341c23187fb154e1dcc582831904620e24437896c8a5315840e385b68a3f1b94394451b89de14e428745058a8a237226bc6610e1506f61f78b668363043c0d885990379006621d802100320522265c027000d131e52480f9102d12ee31d871300262b8c20185910eb6201418b86a90ffa341c1c2846706ca1ddc641804108f912e62e089290d4a31fa25ac5eb06ea1c02253c6f3177111de2c6871688cb1cbc398880488432f5c12a440f802a007c14b43e38e2618dc48c439b86ce2a8a1ccc4d509490e46400842686b719045a24351884a) (ReplayFast.packedGroup 6 0xb16162886a86031a2c4354083810621aa161c2c310d50bfe1a5886a811b0b4c046408b85a6022a168c2d305a10bf6180886a85eb0c0c4354087810e21aa129c2d304a50b8617f886a857f0c14435424f8d0e21aa11ac69910d508be127886a844f241c68d810915ae0dfa0d9c3d90315011638982650c6e341c02d81b3008a0a5c43787b3007e25b468d8389160a089a022c2651a0e08d411787730ff6011436c83830c32044c2314045845e099468382350ee60c641138389021e28941998044844f0c643f487fb004e1b9c1b1861908c61fb43ab81bb081106ce132804b10da233c3348acd046a346c199832b0eee0d343be418580960d6c14c898d05c21d120b7c44508be257a0aec5410ba9045e29e8116827b0afc435411789de24546a5800e81f70bf443540bd8e4e150c234864d02de270c00740a58b5e0e42035c06b044e02f46dc80a4817b016c351897f0ec9029603580a5044e045c05e87130c6e2134441813d1102131470780fa827b09941b1838903fa04244bd803b05320ca40fe842681f72214441872304ca0d8c1c4810901f613bc09e81b30bba222208bc06b0aee01ac3058608817b0ed443f40ab8756108a052c22706c61c4c132838900b61a8c18d884502262212035c265158e223c035888d04ca1c4c1b1838900d6016c35187690b5202942d6858d0c6e1d9444286ed022e139426b81850c221bac39e87490cde1a6c44489c110ba08c447b85f8814b0674441406b8e26099456389ef076a016c05280ab05760d8c1c48109051621fc441820b109a151c07d85d90a1a057424580bd005601aa055c0a50e260994563805b0c6e223c13283630712042448383fb158e27bc1da86a305762114683811301560f8c43583d31842011419981d085771ccc1ea85710e8a19642c28ae4815722bc45884ef0a721c8c2d68530814b1c4c1b1890704ca0e2456389ef076a016c05285830e660d8c17a886b057602ac42a820515690aee351871305760f8e3b485ad0b620d044fe883f0226214a17ac3d30afe30842b68ae4814b1c4c1b1890707f627bc1da805b0d46029411342bb8d4616443b488b10b1a13946f08bde814b21fc10587690b1a16b42d882bb0e661cfc4358c770ada029444242bb8682109a113c265158e223a055c3e7131d016e15d805b15f602ac15d805b0a821c4c1f18ad30dbe247202dc2f50cc2089c23782bb0156099431b871310fe195c03880cf0a96136c43e8a5911060f8c02d85888cc30aec05582650c6e1c4c1f286568ab3136c32786d4844f11bc15d80ab04ca18dc3898227119a2f84460854b09b618cc46b864f092a198401d88b30ab20a62330cbe107ca230232ec19314f5195e32b8884844f18cc1134657843e186a312c723111d104e40c886a881f35542e342cb909a1c1c29e82ca85770bd405582bb0c661894587888c857715d42be8883109a1c1c07d8843110a1314440813f888e0aea09ec53d09de1c8c491848508d902ae42280ab04ca18dc089890c8157211417a85f304ca18dc3898d07121a0f8c30d88e30bca18dc132813f061a043c05584630ff61ffc3b98781007e103c5bc40ab861a043c132863710da233c055813d012a104c50040ab815628042078240812b02543e9413f8cd22d245d7413d827e04f42078b8f061a28920fcc5a70ba9060e2d384f5119215942ea81f9030518ae38289ce8c4f136c3248a4285af0d8c1f383cf05ad167623081528b27298c43545918b5a1da22c5c5870e5a28444048be90839161e3968c7507ea189a2b5c557100d156e395821a8ab30ca419886d509db1a4c43541538e1e054a1e4c4db079113ae016887a82971a7428d84d50296174a274c6511889126e067887c88e715e41e983fd06c61ccc68785690ad50d4e1a9842287cb136c4dc43938e921bb4474433b94861b5467e85ab10010c2647486af0e4e11ac1924247848e21aa165c4ef19e9092e4c4800e83671c7460b41af849621aa0d5c4e11a92026405e89750511029661087450cde19e433e88891252027c05288830b060614426845f15fa0f9446940a58a8e1c1c63485d90baa245426a85b10b52003c252809d0be21ac4165407186f20b4c39f887f07b206cc184833b014a2d7420c885903560d1c03889ab111d06ae0d781ab11bd0d1e5f5833507b230846ad87810ae2161440540a590fe06cc052888107b21c4c610833b07e60fc444783930c6a11841a387451a3e19f4494847308f302b4427434788c21c4c36f86e114ce0d7a0edc1cd02b5029643f830905f60f641a381db0afe16144268d51111e21fc0d9830905f6136c2ec83930c6202944d28858868f0f642b6855b11061d143378679111224bc49c41db90fe0cec1ec8c2103660c24409877b103e11cc1a3884508f224a40ed8afd109911e60d781ab039e2b9c2c3447387b2106420e83f114310bee2a5854505c506ce43f833b05f621fc23981b3111d11ce1ec871307e61cb44dd8aa5124a106458f867d0aae2862217c393111d0f260c985d28703222431d888085f715a417d43098ad20cec17dc57907910bc6386859f0eb90ba653c886a85c7220c16fc02710890b561a9886a857715f4630884c854b2fd4426405b8e7e0f6c5e5884d00b6347214ac62b112506562778656822b042442f411194d610fa068c04708fe02b40a340a988c2))) (q (q (ReplayFast.packedGroup 6 0x30141978928852b0c0434b4197825e13bc2b1855f01ba1424464412d8e0e249c22985e70d6e1abc54d8d6f09e20cec26f86c5013a16ac2ea85470a7214242358197140e2d044a5812d0ac603720cbc3ab032d094e18e87371ab104960928160840b358c43e41958e1621320c1c87b002612b20c0c989192105fe39688da82cb00e4446402b81fa0e846148165118e00ac379851482d31c4c0ca4103873e296a076c70713b903a61fe88a881cb04f454d8658811f1794702406d858219b201cc2b7108a0b3461882b301da2134074808f00721544235806d0e9a1d2c33786ef0dda1d1c2b085d10d8e1b0431088bd0409023635b86cc80db00e46188169111e023c16680ed109a1c3445082b30aaa039201cc08f056e0b3461882b30b4e13d42b2839109861d343378039124201b4393853708be0eda036c295111100e607682cd093e1acc450839109be023427a85a70aca0acc618808f08aa0adc081818302fe264c1a2809d0592094c03680390301060e1c886b30e9a1b2433782cd18620adc422808f01da213415981830b9e0e7c68282ea876f0e044418889153222021c8cc3b0722023c61882b701da213442282b305d50e4604782cd18620adc26686b3056618b445e8a4285d703a4102c8830233222466f8880811f0b3426d808f0b4e14fa047c74d0232023c58586b2811f30c444184db18620adc42280ed109a03a4442887b0226050c0e6808f19f903a60748882823319bc15b8c310d66228415982eb040a0462175c169111e0adc42282b3114230c4337888308e203b4426870d0b1a2c2468280e91892221442c861d087213945a987b4840b187431340ed859a1acc10282eb09b603b467e42eb859a1acc102874d056e30c426686c9084d0ade35983e5027630c4450840d05662224441888109261d3411b866f173d03b62d5839081cb2224441887d110a220439c84e50862140c07680e505d61dfc2c0856f0ce6202a094c7390aaa04a43ae858d1566059c1db849907720dac2fc82b7190510f6503895b08791ace6188169111e0acc2dd469b8996220a32ec70d105104de0e086b50a3604da2ebc5470cb916ee44184cb10fd14d610589e0898f0d6452643778bbe19cc2fd42cd95ba1d320b4c1690e990ad64228883004e21fa14ac883141622020b4c69519b612942d4897f0ecd01861ba8377001e03e4030816910fe109c0cf8173100105a60b4836f081a1a2403080f90de6131c6de82b483ff0efc34d41ef8e3221ea0b4c08301f20694030cdb100c214d40fe836f0d1207f443f86f314720a5403080f90dfa12940bd81a3005e25ac0fd81ef02d101860ff81fb03de01840b4c2cd0df2175a030c0610de605a20ffc1fd10fd01860fe887f06de07fc0e685bb0d6601822ddcdb103de07fc14a81cd06de129404285bb0d670a3c3e545bb827a1a6a166c29503fe07bc07c86ff0de604ec44780070a1e14f42dd8dad094a113c40d42959b6207fc0fe81cd0d660a54166867b0d7a21fc147836f0cf61f2e20e841906620cd442d8c2310d11af637c86fd04f2192c3114535810614d2166cdb1059a1bf435986850cd90a566d886f9052a1af4447453582e214d2344c87b00e2223214acdb1059a1bf4359866d094607fc0fe813b052a1a241e88007116615d445746898d12001c43f4295894607bc0ff87510b7236c416686fd0d6619b40fe836f0dfe1be43798b2708da345434287510cde093c14a828f10f6004c4dd88cc8d671acc6d8458b87b2162a3c9c6790b0a01dc0e686270e4617743c947c3951217e23dfc12302c11216277853b0909104e223850508251ee64db888e8f6f07fc42647b38afa0af62e1850c84fb09f415e8a948f5f081442647a9874a21623cdca9b0f191e4e2fd85f9047608cc3b7478f84862b8a3c5c4af100d1e0e68f8807095635d23bec4ed11b11db6277899e8e771cec41d475f851a29323aac32f1a41074e0e989288e930f643df47478de60f0a04ac48701291cf63698ce7013e138239bca8f0d9d1ca6035887c828b03840a24413848e104a155c539055617642168d90899b176467e85a70aa102b605684cc8a9b18f42a6826515bd1c8e08680e102851c461ec8a1c8e1720044fe4703827a0b82374c5390b4e1a742ea86ed1536245c236889c8c07151426d87070c9e111c52c85051a8e2724252846f0d22230a232cc870af21192174c4ed05d2180c6588033126d1b6611a84a483eb07d4212406182f62eb462c8061001d1b5e199824f058e0bf231cc639177d1ab606687968be327443478616858b17c4162866c8d571944666469f8c7a10c412a44e989d221aa1a9c35310d51a6e4fc886a867b0cf44354699953e21aa34bcd9310d51a4e4c1886a8d171e4c435423f847e21aa343c8f310d519ee47c886a8cd324244354661925621aa32cc87110d5181e303886a8b43168443544b1896221aa02ac05510d514d6613886a879714d4435421d843a21aa169c2d307950186030886a8caf37a44354591920a21aa2c4cd4d10d5131640a886a891733cc435440999ca21aa1fdca9d10d50f8e34f886a876b31f4435434b85a62eaa1a0c34110d50d0e1698a4e86672a2c435432b94fa21aa18dcab110d50c164b8886a80ff01fc435407d80fa21aa160c2c110d50af615e886a85f30be44354303868621aa163c2c710d5) (ReplayFast.packedGroup 6 0x2eec586832d07ee286a0f7c89b034907261ed8a8283070c74312856a83030c74312821a82b313a42a141518caa136c49641338f721292062c5090a7d02fe27485628143281c37c83208017002c217409b83920542046c87d15f22212033c34901190136251809b05a20132005c0a1001611a422f8c310072220c5a388848017002c50387270bda00e2005c181093e30c405082b30c921d2c37781f70c421adc05f8067018a0e94141800b08ba04cc3628182826709640ac8490818b0284324874b0dde188435b8067040e1092033c0bf014219243a586ef0c4207dc0c08c3100ce0d64062829f084503166188039014219241598181093e1d2c37786210e9a1b0412c854f03ee1bc405f806706b207bc35b86a30aaa11c42488c6d0ef2002409985370b1a16d404e809f018a07343ac85c71a821cd458040678d6e127c159864905060eac005845d0e9a1b0c360842b00ce124205fc0a10c921d2c37786210d6e07dc3788181093e0acc6188039110e1d3436186c104b2153c05f84270a6e070c04e894d040102fe1c780be84b3123462b84948307108c21382070755060605086490302060c1aa41f78dde1bb421b41838d0a344c4b04181814219240c1861f1ac206020c1c0a10c920d5434283928303336c25240e38eda173c52840a19862028202bc35900ad0286050888111060acc444874d0cde3382050c8830142220416682b3070200e42aa874d0e9619bc58488590dde1bb4218864b0c022e642fc801f0dbe07dc2b98af3172620143c380e30ffa119c6d040a191020acc6b888830e9a22843378b09046e2a5a048c17b04b1015e1d281fd085500d627887050aaa127c44082b3111200d41c08ba110f60dbc01c80570cda176c0488553005a216451988fc8123103429c853d108a079404883f707ea10f408481430cd6037c3c8851301422fb2048c1e51206024420d4035911213c41f98039002622140c0888100ae1c9c5dd85ef02f6326401a800f01fe276a0c0c8890072004c44287050a7618ac21681810bba18bc51985f8830314ec0c181810ed9060e27887050cda21ec01c8183002622143938a2f12f214ec5f380fd102d19b65038d6286e31a1c005800d0496281c1b8802711061c343368c6f09c613bc4468885007225a42ca8a3c8cdb002c006824b004e220c3438799117d116e27785390c4a0c742728ab888b301fc0d040359136068c01a845b08b21c144b246678daa33f40f9833285f3068417c83c48cb7151c31cc5c30a1d18c62e188428c5b03fc5fc462788c211f22f2c58d0ad5173e0e485808b9305dc00745b98d4614fa2d9c087057d16c6079800e839705cc0e545ad939623b22d5c24f0d3116a628485428b3b1a8c2ce8502841f136c03b86550ba2070c0db89cb0cce35da0c4c189041d02260c480888337066c42641a1834221320d1c1a31099067e0cf884c83e707cc4264203840621320f8c1f1109901fe03f884c8107020c42640f981f2213207fc0ff10990806100884c83f707ec42641fd83fa2132079c0f3109903de07b884c810f021c426417b82f621320bac175109905ce0b9884c83330664426417982f221320bbc177109916063a885b88adf1d4435f456b8ec6223a2b1c767111d150e3b2888e8a7f1da444745358b62223a298c6bb111d14562d9888e8a131ae444745078d62223a281cb65111d13d6390888e89d31c9444744e58a76246a113c71d044d052e2a3814a8617190418544cd8bba2172167c71f059d065e1b9819689971c343ac44b1880620b215bc009056d07a638d81e885d31c1c17444ad8e362b3a128c64304a1128638d86388793152c1e444998e5a1d6a1bfc6dd06fd104e383841284fb091c13e42938ca20a4a249c64310e901f614684b080ab01f402a42958bd20a521f3c4ed09d10df65038ae885ef1c9c2a1429d8e560a72111c22305ed0d3e37b86ed0b922e82167c11306f90ade07a87be845301244a341eb8c6221320f3c0271106122c34b40b798962ed405b41b78b52223a0c8c6fb0a0e208a08dc72b026216bc298406197620f6c030884c816f15e42b482b6810b1c1c25081b681031c3458b40079bfa22344508883000e21f4169814f1bfa223401388450ace15cc15988890102079c042802d16b221ec69e836307ce1a340c883870e761e8c6404085911221646828b3105b624a2040c027108a326c50e807b90f600b442c400791062dcc03d8883004e211403080811bfa22344418027108a01840038db119ba01ec1e08bad001e0b3c25286951bfa1d34446400780f6220c013884500c202144c38006810b220c013884500c202061e08bad0592003a003c0071bfa07aa003c09d0102220c013884500c229144418027000e223c04e80b9016e37f444684a315ba338a03dc883004e21140308cc90236021403d899b0949046e6fe888d1106009c4228061199208a444784cb023636fa114c883004e211407c8229069e0184664800b07820d0c32d434f9106009c422806101f210e46d8834e88ab21dc17e4439827a0f02163c5c10ad50536163814c8773012c5008147019232fa1dbc4f51ac50e461b7843c868b14ec277864914a211a443c858d0212171c0a384c314bd0cee62587450cee17d43d38806863b16b4447430186b214d2175c4f10a8e143a160ccc9109906960d2884c856f)) (q (ReplayFast.packedGroup 6 0x17f427a8c590b52176c0c18283012d04664448119110221ec50582cd8a06056208cc73f09f61c24444863d0e260d845a984790472220408c84311416060c5cc85f90afe095427a87b9110a176c06380c9059a13e223ccb9f1101117662c85c8822f088421c81170349108637284e711aa1082107c75f00ca083c24b43c986060ccc29a83c88857136c2a584e902b2158c28485070a6a06dc6bb848e87d704ac22d41e989d20dbc16983950212096c0f443e9863a29fa1ebc113144211844e88bcc877f1ebc51d42f982e60be20fbc5470b8607da1cbc4ef0a7a03a21c9c1b7017d0e46213838f8b9a1b421b0c6a300b6140a1aec17303290d5629f85430c4a14a21a3c08703490cee001800501e10c861e1817301390c363898aa0861716342dc42f7884a07c41a0842285db080404e42d389d20e5a153c1e51206343c2b4841d061a0fac33a867d1a1908860b983c2822f01fc04e4037807222342c685af0b4e0a9c351872709de14e4396870701da190c2f384a511e2188c310868313920884295803705a621fc4e681ef10f6045c21e42d390021b32153c58d0072223439684ca852f1a8c01c888d0e5a1c3448e888509f61a8c15382d3052e082c422824902210a5e14b85d285a71adc54d85d4854f221427d86a30a8a151c42281110d6e2a6c67e82978d8a109a088c88100722234396870d0c6a1184265859f0b362f340a986150c36126408985e3062a21ec5858859009628ac31384a9022224a40578b3e84971c1c2c88858805f0bd4170802f0111014e29f85351002092c36984db00a62202125c53f0a6a20040db80531102180c32a84db0c921b44337861d0989014e29f831d110a1a842c6854302b213d423081cb0416151c2ec80530db5072e43d8a231089049e4408635085d047e4dd87af1476109c1ae88590652200416a83d310fa05cc0cf81a1078a1d1c07b85c301fe2394422808b001e092c25e84bf05da2222086c5830f5d023e29c86db04350126024885905a62234387811f110218d42308cf909321d7435186a50d52167c04788890bba0a5c4d68479085a10c44418547057a2294180887e811f04ec328830110fe0d1c1e5828d09da365a024c04905a62232024c049108a0a9c31b870f05e2147467c84990eba1a94354858d0b36049c44084611456012c31384a914ea204c40280af01a21e8459f810d011d049e26d860311060b8c2c1887f0f5e33f2024c2a70be61c3c09d82d3111a147467c84990eba21ec351858d110e21fc5ae84ed0092220449784db0c061b3c0e48a8306661edc5d8812703950126387863716ba1d742cf859b09321aa43528cf908c2168c1ed8049146e106c19b84ab14e9012623f847b009212bc53a42d3930a00e2153c8890bba261431b870f0072223424c875d0d4a1aa42c6859b052e0a9c4408461164626b412f84351906147c37a86ea854f1c3c01c888d09321a94351888917de177431b84db054e21fc16a86d10cde2d4c4e085f907ca33f411c84af108a07343d7872311e90a9e17d8c1f1656174c3db8844852f29d433b82a6823f145c2378859130a030a047c11f0eee118412f808f052d043e025810b021e044c14b830b1a22306a168c5070a850b3637c85f90a3e177429085030bc909de28a855280230044013860a83ff0f5c48f41bf88c6054a0b8c17b0949004644681ef00220a3c12b8083004e220c07f8dbb034a068c0df817b03fd03ee04180ff02e20a3407d83bf034507be40b887d019e2d0443d4011911a103401388830dfe1be437981ef00220dbc43d868907e609dc16680ff010606946a585cb0ac50b36008888d03de0dbc43d83f304ee0fbc244840d0d121be40ec841d0a86158c35185090a0614d402d82bb813a027c4754277911a07bc008836f10f60fbc1f98489004e220c0f2857d0ad22d6c07f827719d2222213bcc4b0af2204c4948825090e029c60685a4802322340f78027110621f41f48b3711de12cc008857d0ad203fc674881b111210b42248c4b11020e0449480471909004601388830dfe1bcc446887d1a9623bc259866f03de0fb459b83e900221be437e82fb0a722204442827703b215c448f87230576286434b85431112140c5c984ac84ef220c37f86f3111a21f43998d4b0a721a8437c836101fe33a440d8889085a0cec49d822483df009c44186ff0de6283420c890301fe07346748d4b10360bec0f742738c42060c235424b80962b22112c5030a85058e04180f9034904a61b7827702c6324a046cd2b034900d6446870d0d3602341c08889110232bc33789a115ba00d443e82d307da04a20fbc1ef0579077e20683f3072221ea046c08d007105561f9887b06de00b413d895b078618a409a40bb8e0a170c0aa80b2811b1a6c382808d108a079444480bb10fa0fb46db8418817711c405d829f03ca1c1429d8a2f17b2037c216814302121db4317865e8177079438288850b2a004c2e38d4110f60dbc14f81f70e9e0b0456e408d8d361c142a4808d04e6077c05d8885002621ec0168859114e30e205dc69b0e0a145c12582cd01761cac0958224849713bc59380e314a20bdc39388170496157a166c69b10f60fcc2a48a0904e50a7e4d08cae84e71c142e18949116d023634d887d07da1524382808d169a13bc31c425993661e0440589df1596184413941f789fa) (ReplayFast.packedGroup 6 0x24a441780a70be20cec0a440558022316412a82c1054a0cac1e184a508ba113c02a419b89d215f401388830c96140c13d8623128a0c9437786fb054a066c24188808337004409d847108d613a42b5852b0879062e0138883002204ec145837905ae0ea443e8c5904aa0a9421c807f03360a241fd818a833701fc32583b5031711740d140fb911a21fc04f80fb012d053633d84a481f7001c422857d09d6033c2e1887d022e03ec40b409f813e182c27d81c4827314c40a6411783f6045a04fc09f10b102de0258a0506b5027e446809f0afa025a04fc13910fe025c44481e50366009c441813b075a027c05b8dbb10fa2ddc2b48c4b0af22cdc0f940b789d2004409d82550c1e0b4c19581090786051c0bd81350076012c252888109a611042938a50813f06cc0138883002221ec0cd8c590442095404f807f016e0a943a181b30c7a07940138b53021e053c199822d057e1b5c11a84a502f6068a0a7c5690c0217ec2bc85df14d60062087c1e50c7a009c0258a01028e042c08782390f3d04e642c888d10fe071404b88890272211404b8889031615f41728dbb10fa300462585790ad22cc40a7892883170a3c0c542e58b860dbc0fd832b07860d1c0b84139874e066c09c88448337126c43d4139833615f431e874903f604e20cdc061180202dc43d41398b8618f43a48c590442095403f819b02ee36d409c41fb83f609520e2c87f000e025a065c00710fd025e01c8097111902fe17f8282812f02fc04b8b0b017e025c1ac84231112025c05f80cb085e0e941728a3b0f5e2a6c28481c50a7d0b9604b835905ca2a6c284853f072206dc26242e5812e0e9432c41c5908a21ec387858d063a22140898ae70396220c2308793110102fe44680bf10b1032e317842e817f02fc444867911fe10ba05fc1c505ca02fc06542e5812e0714065888905ca2a6c0acc50902b10b9629a834105060c740db88850b06220c0ac85070b3a1294440854514f5032e09d809705ca14fc2848a9b01950b9609d8535036e0d045328a9b0b9a142434c81ff8b561b620e2c845012e082c0ff887b038a1092141c7af084d07fe446885903fe2114444863d012e0a0c1b080528507025c10588890cf2220c4bb80731101083e687887c83ff025c3c6820b108906a63d7878c831f082c4cc415d8226063c52040f99536109a065c2d514c902d61d082f6812f03e4618888d041e21fc065888901f2025c05a867907b604ec0ff832d066a026c506826b19e21d14442840b0dc20b9205ac13b10f6026c05a888509d222042ce8542812f057443f888901f213ec04b81a90c5e0e042a2828282bb21fc10780cb0022222407c809710f60574337875f023222042368181110a16740ac415d91de0572107c88d10fe032c07c809700e2083a141c4db0a0616b429a85d083530f6433c87450e6230843c581a8841f04ec14180b5041d0a0e10783db03b22834244841d07de083c0ec813b05162204475809b008e3034442420f8022033c0ae40cb908a21fc04b84eb06f21a24446887f01960f6c44480f9012e0a2c16b820f10fa220410185850bba11b40c0888506be312c2b884ad04d22b92107c547041d032e06580f9807221fc4418027108a03e443f8097031300b434440f9812e21fc4418027108a220c016888d0b0606243db887b019e21f412a86f9102e16a407c8083013a05cc0cd4255844210e404e4189851a1edc03f805f07c104662818660812f216404b888910fe062408c8254816b151426d80b50ba109560ce863d075a095404d86a110f613a4141836f02b20e543518b110a0509561ed82550b0a2aac2b88c4b108a24a41f78a0c823304640ce818883e72cc4494411990fe062404b88890a8e07cc43d84e907d605642d48503032611bc2158118850721f41e683db189615c4555887d1662161449441f387b618f46258aab0e920d84067887d03e60cbc101805b03a209560e783f11149080e27a87b90cf616a42eb84a483e72aac20e8417039e0fbc2a181d100b613d20c4c097030f0594060c583110502d603b84db038606240db80b5030e141c2528d77046a130204dc31d08b613bc29c899703e6129404d85d5018206220f9c5070305061e2d585930949025e42c8889012e21fc0d98164812f025c43f82df110630c41d6888d108a00440c381f304060ccc04e8509087221f4477866f071e14fa0c3c8890c7a0b7c4228883186201dc440804b030e09540cf81a5010611746dd887d16ee23bc5988b370cee17dc69d848084ab222411882391862037c07b80ff169e27a4007810918b2116c6dd887d110a2cc4599418780ee22044448845002223141ad833704b609540cf81870a6a325429f836110f50956422835b04b618f406f89e9021e21ec2748394830f2114008819f034a020c44d845d0a1a21f40c38539019e144c09a8d2510f5057643e84390442027403f820308b2069407f845c823329ec2ec85d509be14d41a785a90139025e0b2813b111221fc04b8d0310b20f6411b83310fc5025e04b888301971edc03b81f6812f216443f87b7012e01ce2a58072812f222431e87b7023219dc04b82830bee17d411c88810842095451480cb0e821bac350831d02b90a0e440887b15ee0b3204bc6770e26025c2fa823911021a7c3a0839a812f18f41b083791102033c21889e310fa)))) (q (q (ReplayFast.packedGroup 6 0x4404780d790fa05340ed8080811f0cac047845f0c32096c1ce8589025e3272047c545185e12342d38d7680db03940b2803900da023c08d884509f602ba047c025011e1c9c32584ef0a72011c386872d01ae1a1c43f887b139a0fcc2c6849915721a8c0848c911a72188a047c047108a11b427785390e5a21fc43d89cd07e616345068917011e2ae4376889b124204dc0d0411b8c9611ac0238845110a21fc43d83f312bd035e43e887b019e21fa057c885111218bc023870d0bba02ba036c04701ca0594386872d00da0df4503827b01ae046c2358969134e1bec37e86a30eb216341ce813519fa15941cc411b8a7229ec0fc84a481af0594072804700da09ec01288450e1a00e40e6887f01ae053423589a70d461adc24c81eb07ea077c1fb8257123e070415d40d78a720734036827b004a192c02388450e1a0a343968889007221fc0a683710b12003c09788c903be2a12036c047108a1cb427d846d025201b4444862f008e1c342ee8039110a02be43f888108c212b4352878303b202ba036c047004a14e4277872b14f6046c299852d0b1a169c26584a50d46093c2d584df01ae2afc377806c8253011c2368025051a1cb401c812902a2211444281cd008e22242ee802510fe22042308b23095a096c35186a5015e07ac09e8326815f011c444862f04ae22942c28571083a2ff40578d6a82a30734023814d90fe21f46dd821082530094023853909de1cac08d852d0b1a17342d384cb0d4607fc36840e58602011c0b2872d0e1a03942a2815112220922072c845161621ec023870d09f62204094846d01ca22140898461022214943ab844481cb011c012853902d221f43cd80e50b4229dc65b4129804a0a340238129110a264443e879b01ca2262094c64b004a011c29c8169025221f4374814c8253135452541198aea2234071c0251141024e1d2809281af2f6425b869c814700d443f409f8e322d54523409383fa024a04bc7af00ed01be1fe89ef0d02225c4014025808e2224012806f0072025c446406f804a011c444806f012f0f744ae406f911a028c0124057988e2212012c025008e015c44486791a1e21f4637887f0f5e0a0c1ae8a3b065206841e2885900de0ac411b82ee804b027c422804700ae1cb444486790e1a15d42b48579004a08dc31e88ff05b636cc40285950b8216fc3fe814f08ce28aa012c05701ae027c44486791a1e21f442c8097073e009204bc88900ae19e4023809f108a26ec3868d0f10fa15e42b4872d0aea220c43d8013036222140718119012e22040ac823304760b7417382d9025205cc2ef86650d4e05b447d417383c60a820b6cd07021609b43358c3e8253011c38688891b6604a447a4159808e1c3444485fb06ee18042f08db3190604a625d810b0cd504664448679008e26ec2bc85690e1a343c39685750bba346426685f904660b640ab877b10262a2447a87ad1a0e042c0b682690cd62d5a071c04710f6004c44288890c5e025c1c0409f80ae035c023872d111219e438685751106170c04f82370c7a27042b4857905b618046d9842d0b2a383c28640d7808e162c43f4057808e222401a888d10fe002c2ee862f00ae216461d88fc80af011c01a887f111a015c42288890072002c61888830ae6038c11682330476046444080d710f613441cf81f10ea5046661d8a0a81af223401c8c311106159c023888d0072004c3868889006a21fc0058c311106177406b839b0ee623d43fd86a5037d035e61888830e6a1ce43a588f510fa1bcc56a80d681c722240058c3b1381025e277872708d214ec0718c991115009609481f30049015621383c302e62002023c097008e15f41354047812e09ac16088890366011c02a40fb92521e445438b98808f04ec16a8353008e0a2c1d5842703e208040ac809c808f0d4c16a813b10b20e7c5ac887b01f621f4399836309fe04643a1813b05aa0d4c42c839f01f621f45ac887b09fe0d8c39985750ad2220c2bc826708e218ec32c81cd03e20804217809d0bba0c1c28485f90dd60a8c29f842d008e08d412780df094a09dc28640478292050c023811302161e543cb4267885e177431789c1099a17e4375843b0fee1fd43e0823d000a099c1868796823315d42b4874508ca312c2bc866f0ffa204c08c882f0bba1bac0d38389070e09a44e8879102a6217c335851908c506660cc83c485471b4436684e1054616ca160c845012e09ac2be805503fa06cc3c640fb81f6196437c820104a90a2637c854284d722340d988a083f70424089876d110906ce0d9842e83e707c417641b380aa025c44481b3111a34642be826b046e21f442c81c586b2070e07d84270df220e410083c106aa0c841648342836706cc1458c3b0c3906ce04b8055014621641ac874b0dda03ea0cdc5430ac6109421181c3063d03ee2d484270ac6070c17640a38aee182a04fc05710b1024e2e180a280ab21fc02a809f012e222407d8189012503ee07d8096812722341ec8679000e13ec038809308e221ec0cd85dd0c5e34643a2823b0e621cbc2bc87c28337066c422409387b221140f286891102024c0cd418b831221fa02ac09700aa21fc07dcc31000d0156446887f01f6009c441809703ca027c14588890afa062c43d819b0bba18bc38780551b7621f45ad8419189615a42328b37187a1e743e285791026) (q (ReplayFast.packedGroup 6 0x312c35281570766126200fc025073e0bda001c081111a21ec03780b3081a000c00b88890c5e1774023872d0e1a00943388c4b0d4a055c4e084cd0c2e1a0410c823d07be1ef43f04017805e15e42b488890bba011c009872d0e1a01dc3bd880510261fcc3fe809f007a1bac1b283670eee005c21a8041003e24ea00bc8890c5e011c017801300ee118c00c837f1276005c0a34003881a01bc0598047005e2224396870d004a15a42bc80b5000618ec002866f0ce236cc2e080b101be050c0fd8880816321f433d808d068e05c40cf403d834e1ab40a140059112000c31d802f0ad202d42bc804700261cb403b802513760f7c3ef87e10fba1f943f987bb0ef6177c002809f003200f42ff409f805e011c0f185c1013d0016023870d111201dc012843b0bfe08f400282150fae1baa001c02f0ad202d42bc80471112004c396870d00ee02ec33887431b6620142df85c10fe61ff42338003003232ac25d400390161f543e487c1100a011c386872d111236cc06b80030dce17f401ec017003f007c0a44003808e1c34001840316ce1262001c003008e00bc44481b10e1a009465d826d067200f41c480b10dc6052206bc047005e2224396870d00ee009406b823d000a085441940d7808e222438685fd05221b9c2f0810b1a0e09b420183868177011c01781b100261c3401289bb07be1f7c3f087dd00461ff43bd846719561e545aa86a7093102d6023802f03621cb4386807706c61a044d180b50cc6135c0858b7b034e1eaa011c07711121f7c3f087f30ef6177c5cc85fb004610ea05ac047005e1a045638827062e1daa059c87b008e1c340378889005e18f400980b304ca18cc2a68adf1a0e0d6c35282310ad215e447a40b380de02cc023870d111200bc0d8863d004a0ff43408ac71346209c4f7889704ba042c3b583bd0ce2177c3ba82390bf502ce43e806f02760a2c01282d514ca02be0f88201011a027411a824f027a05c41e2409380ee22245c9876f0bf102360f882010682027409e819905e901be4228025016a21140408047005e01bc43d80130b8607f442c8885012614f4046406f810201bc43d806b015e21f2037c06f108a009405a406f80de02044228705004a07f42e181a50176226c4ed80b28177152405d406f908a01bc43d802f008e004c04085c303fa21643d488850a7a13bc55d889d107901be422888d10f602042e1802f008e1cb40fe870d015e15e40cf816710fa2dec340866300dd02be2e181fd004a0db2040c88300ef0464017406d85f20d02017c06d02de00bc0c3406d808e16ec017c02f004a01dc03685c30f6e151c09b8047031a1cfc08d836d09b6035a036c06d026e011c444863d031a0a2c03b872d0e7e00bc27d8025108a052c29c8545075a2214057888100960204094887b07e6044c5108b2b05e20e0c0a38367082a1012094c9350251052e0178077004a04dc0c688450102052c0d981590a1a023444d81eb03460c0c09e817b0811056601281588367004462c82a50a1a11242e483c2810322240368077026e063427d8047108a18f4396802513762e346258b770cde19dc40380810aaa155c43e89cd154a21ec1fb832b1a76129404384d5098210b46bb8bb711010636017887e80ef04dc036802f008e222403b887f137616143388b8d155615c44448047125211440e788a482db1c341ff86a9093104a65c182a510fa039409481ea81cf054443f407787b621fa017c025005e082c3c6402f80da04dc0b780e70a8a009442282d509b605b40c681b510fa2144337850d00ee1b442208a9b041a0c8c017418d80da222402380250e1a037c56d81b510fa0f542b88b2d0b0a312c4948077060e2a6a0b7c0250351039e09b816f108a01b444480470e5a22040d980e101ce06fc43e83d50ae2161462588f5031a08c41b483bb04320d6a0dfc025036b0c6c3cd41b380da28040e680250f1905be036816d851600941d5835282b33164152412381ea048c0da4089813202220a5cb8310f904de0128135853e2232094c13d050204d41e240e5834a067c04185c880db01b442c408f8e1a247c3c14081808e22241e788ef07da02045078677058e1062036c06d011e151c03284970892009414686551112059402380e50e1a030c22f842d10fe04a411f844109d60b5c43e867b102e2aa425241298bba18bc49d822d13e60aa2047c08f00da0594094814b026e0564023872d009313ac44283f3009104de0a5813702b3011c02784ea82970f6c08d4137808e1c3423681370b1a232c523413789de151c68a8ab90dda052a08dc7b703ed023e036837901ca13ac43f406d82ca011c0728025051a01b423884db0caa023c09b887f02360546422888510f60fcc0b7411b89f6046a09bc65509b611c4012828d09f6137443f811b808e222431785dd0e1a1cb443d89cd07e6126435186a50d9e19bc2fc84cd0aae12bc544408f80da19542a284db008e03944228025051a059401c8379011e04a40088885023609ec31f887d0d0e1624007813702ee0f0a09bc0470c7e21f4012825703b2283448f858703be0fdc4758109014e051a094c0e510fd046e023870d0e5a22242ee862f08de1234216893b0bf219bc33886770d9e1a8c24c86170eb2084c2cd89c70d1d023e44484dd0c5e177439586550a8a136c02388450e1a0094146803910fe) (ReplayFast.packedGroup 6 0x13bc0b48d4b10fa205c01a402f800221ec321842f006e025c3d78881005e10a408f846b052e0d24337801c806f00042f386430e0e004c44284ef0e4e041c43e8979096a205c1528ce8806b00042f3870712f1009600085050916191200fc01f085e000401183dd0c861cb4386857d0b0a15c44dd8c210cde36cc033858d1536175429c8859052e24c200fc87b085e0004321801f004a1ebc017885911020a5c08f866f126100be0008539006e1752012c0010046179c321801308e62164442887d09de1c9c000870713ae205c38040238496000200fc0010c0616f400ccd470001005e2f98000800b2c2c1d0853d128204ac15b893d155d000603b888318622234000857d005d000e021847c800300040238017003e00040118005008e01dc4418025006a000c4dd83cf007d000e44480030c5e177401a801f0002008c0178077108a07944e085690af213342fc8019007a012c6318231028e03243cf403d800600040118047000a00d4422802f03ca007c2b48579111218bc26685dd0bf20064238846d0e5a31d401e80410996171c35284c917f90106238846d1112011c0178077110616342ca8757110a054c277872b0a6e11d46b3403d808e2114011872d00ee220c0178025130a33dc55288850b1a1664277872b0a6e00f447540199112011c01780771512006435287ef02a605fc3fc84628007011c00080230006009403b8883000a00d431f803f85ca21f2001c005006a007c000802306f201dc441803f008e2114017863f03ca1cb443e80030096051c08481df130a33dc5958aa5065e16641dc4003808e2114444802f0c7e21f431e8b5303ca15e42b48077029e000c11c83f707ea077c040811501f500fe00f88890002008c023802f000a00d442281e50af215a431f80771106009442c827b10fa00fc34382a501ca010402483f707ea077c08481c10cd6051c34989290076192c2ef8cfb055101260178047108a008c3868cf7154a126418785990d4600bc01289a711d6117c6554041808e2114444802f0c7e21f40f28077004a053c440822d0c9a000c0ef81090382051c34989008007011c396802f130a000c552403f808e00d4422802f03ca0004011872d00ee220c1c08345110a05fc4c286a302a9007e0008023006a00fc01a800506f201ec0008023003e00d4023872d000a0de44228c75111200bc02381e50cee19c42b48743100a2d6c5d98cbb0f46029c5868cc0803f00d40008023003e00fe3a18047111200bc5c68c01176632ea00fc035000a0de403d802f006a011c42288890e1a0004011863f0cee19c4337802510b221f4330801f0d46126403a8bfd03be00f6084866a800b00040238005002f1cfc0514005805e011c000888900460014317801710fe15e443d86330d4a00fa00bc03d1112001431785dd008e0004011872d005e01dc4418035002e211442c80490a7a2fb43d94017800a00d40008023008e1c3443d83f3002e1a9424c403f808e090c017888907e62bb465c8ae304522e9a01ec0470002008c44486770ce20014396802f0e1a00d443d83f3112e31d4409837b0e86106201ac00110fd0016023800100461cb4017870d111201dc44180050c7a21fc01a8b530ad200f4422887b07e6004c24c8aa5110a16342cc85c10a7a010420d87b3065e0cdc2168258807b2224023802f00ee220c43d83f300262734595858d021e010201ac001000a21fc011887b111219dc33880470e1a00bc31e83f30932225c5cd8803100a06f4130831306ce2d245384005806a001442280470002008c396802f0e1a222403b888310b221fc43d83f30026221429e80bd070215a42bc87b3139a10b42e0849913620c3c20d4005806a00040118047005e1c3409d800503ca216443d83f3036233dc24c84b10d4604ec03b8883005e0094023828d0c96039c1a2873d11d500160008005112500d633780010046011c386802510b21984351887f10f60fcc24c4023808e00d4459401f808e1c3403b8883005e009433086a302fe31fc001c58d00810006071888d00ee220c001801f004a01bc01780470e1a10341bc809305aa1cb403b85690af2008c3b887890002291c66a803d00f200fc544804b069a24a42438172807f00bc2bc8569093a1f3444485dd0c7a011c396870d004a24ec116823111ea0ae42fc80c70cde1d0c15f82e10106003c161887d06d60eec06a86ea807b2224017863d004a00fc5b4834d012900061bc802f008e16542e088850e560002011c02f0af215a444485dd008e1c34396867118961a9401e815709320c440114001808e00bc2cc859500ee1dec3b8849d0f4a1fbc3e38001013e012c5008b07028d027e023802f0b2a22142c688890bba1c3431e8077174e220421d861909ca24ec13189b51acd024e023870d111200bc31e872d00ee15a42bc809f0ce2177c6258b530bf608e40408a4719aa008c58d83b10e76024c02580b119da1dcc08e8299161a1e42058c0d3019a27a2049c8890c7a00bc5a98077012603ec0698cac8047222431e802507be1f6c01187e700960d342034081808e00bc2c685950b82020402087fb009628046628772813f00bc2bc8569008e1c3439688050ffa36cc040c047005e16342ca85bf08ce28ac020c88514a22202000c001007e2e1200fc003003e216201ec8890bba011c396870d0ce2))) (q (q (ReplayFast.packedGroup 6 0x21fa00ec02700060014446887f02ce030c05087b70039000e01388870005009e00182cd004e0014171887f02be000c01780330f5e0014014803e806700144f6836f05c61c34503888d108a2164440872d0c82012c019818504b62604084814701c62c7c12d80ef086e188c22f86a301a21d6c18a8b1c806702443d784c506561294043806d034a068415f803302ee0412017c15f00061ebc014802f000a00fe0f68858805f02441b7802f198e017c252402f80ca024432480e9007e1d1c017806f132605dc4ec84a4813b01bc09d803e8007027401c800281430f64541406589b604541ae828304460f12021c50301c605a426d80cd022a04ca001c003004f001419f88828007000c217401d98b20db40b185b0800701940ad80a1000a220c5ac887f0d1221ec446888101ae21640138a8307e6030c396864100c2038c01a89cd0eb61a8c00180430a2e11ac21c801c808703bc44287270c46096c1c2838306ce2c140dc8a6e800700d407184330086000c240845f0986007418186ce8143056c0328005013a05c40d4815501de038c0b9846b01420d7414188390e8e1b0c45c80408143038c077862101420c920b9c7af014b150405285d4800710cc001415b813a05cc002888310fe21ec44682fb01ae1cb43db84db02b627320b9c09d07ca05c6032809d07560d420b7c4db05aa00d436a416989ea03bc281827281af0b7c43f406580ca05a434480d6818736ec5414065813a05a400288830c9621fc3448027108a04e401a806509b6030c1468af5055105a61df809d800a05a4065408b811602740ba81a082d3002c0af4167800a032a0afc00514690556441888d10f6279c43e401390f621f40098397110904ae0aa86d9025503de0db85d480570dcc27780f7025e322c01580dc81ff012407f804681ef007c00780f7032e011a002cc3100090576320804b08f905665fc801f1292003c2a981790a2a15920abc17b034100064de8000810b021400040ed81da00020aac2950001054e301800082a316dc000414f832200020a5c87300010526355800082870ba40004141890a000209fc413000104f613e8000827708bc0004139835e000209bc3e7000104b62ac800082571a5c0004129848e000200bc017048104961568000824712d400041218526000208ec22b0001046e00b867e803b0074000411991e2000208ac4930001043e0ee80008217005c10b410793aa000207dc837000103be2f3800081d322b400040e79a860002072c1410001038e321800081b72a5400040d78c0e000206ac3d10001034e00b85a280fb01f400040cf8ec20002066c4cf000103261e58000817b087400040bb999a000205acc69000102ce32b80008163271400040a79ade0002051c3e30001027e4ac8000812f314c000409585660002049ca530001020e4eb800081030c14000407b8d06000203cc245000101de126800080eb193c000406f88960002033c017087d017e3488000809f1134000404988a60002020c605000100fe3068000807b17ac00040378bd2000201ac4ed000100be2218000805b111c00040238ca6000200fc7070001001600f888d000a21fc011802d005e000450385e70e0e190c281889f0c42188c56c803508d613bc095853d138a05841c68978806b00042a48d42805f000443f802d140e179c3838643010a18fc43e804104a21292015c1c70b01008e43f88450022008c0158001140e179c38386430a0618844bc803d08d500ae000802310fe211400885e70b1600d4017860308d625a2011ca07006e008a002c88d003e281c01f822500021c1c00283a10092151c10581230056003c14b827e809300043838005140e04fc00088850b2a1cb42f3846b09961a8c3218620808f0004383857a8083000438384f11ac500fe0148a07044a00be00086430bce02144228859140e1c1c396870d006e00f4440804b0c82061412d8309086e188c252845f08d61a8c2aa84f11ac628ac23e85170eb621f420083d3095200bc2ae403d8002190c2f38085140e1c1c2238645139219bc2528d0f09e2081201bc0010c8621142f387070cd213b43be8881124e08b40258641085a0d6c23e825b13fd007e00f888c804b14f4092401f803e211443d802510fe1a2401b803d019e080c43e403d8d1200fc01e800109ea179c383864309da140c3be808504a6188a01bc00110fe1c1c01b8547019e21f4634891519390096217802516b221ec39680410a8e082c02383dd137619f433a857101de36ca023c0010a8e1c1c2e1865b057a25243188d430dee1134252846b0c862582020c57d0002004c1658884804b0094217403f800222542a4824715b2350a01ec0010e0e1642012c87b004a00fc01bc0010bce1c1c009888509de14f44e2803701d221f440b8978806f19a400040258002179c383864713ae06bc34582ff074a122c44882af04f209d402f8207013a2b64007812102be0bac29e85bc803f223400f80010bce1c1c43f887b0d120044067887d004a13d438084f309e2079c245800f02720f8c2524025800204ec43f887b0d12013c1ed8037004a00f43218150805f00043a28c210cde19f406d89270ffa10b46ce401f803e00bc000887b085e15f430188810096057401e8884807f0004301864309da0b5409686cc805f04ec14583ab005d00f600087070a72) (ReplayFast.packedGroup 6 0xd400f857d00ea050401e82a48067002c39f86888037000c08580bd00fa032414684b7035500665e780028017006c019818f003600cc00c800310f6002c440830110b209941b08045009b000c1af86e508ee14fa019c01b02ca000c00c801b00c60e4c00580330c6e2204422804b00d201ac57d88850b0611840a28627110628ac254804d065227dc59d877f0fee019a026c00b110201b42c6804d0d46014a036c53f0a1203e2035c003108a002c440801b003218dc3d78afb110a118451584c300d6220c2a8820880d72bec44287af001622040298cfd0d46163402640698006002c44084c505aa2bec44284611456130c36886a30a12013454d858d19f9018e005801b003200cc02ec0031102211443d8c1506c201160c188848067000c00d80190e1e002c4408859108a18d4585887b15f62214230811303960c2c5e64019803200cc00d88870006002c440887b04ca01144428cef0dce0d7a022c20b0149006600c801b02c90066001800b003200cc31b872d0e1e006c440884508c2012c515815d098612a4022818504be347c02e83dd028a308447a8813172e203c056405d8006002c00c851700661c3c4408461108a006c51584c3008a347c3d785d90aa213ec08f87b11aa10116001800b006a0b5414186d10b061a8c0884019800600cc31b872d0036002c4408885108a012c00c818504b60994131825f10f601141a6805d00c607343d78b971402051c07089be80c7000c31b81ed003e0aaa02ec72b081a0ebc1b787eb073a042409881d703290116001826510f61cac00588810e5a1c3c236875b0eba184c2c68a2b0436130c441810d19f90066001801b108a002c4408033051611b416a80ab0e560a0c022887d0032108a022c0030e5a1c3c2c188510ae2220c08d891d0435006601a878d06de073400c822d016d00ce00d803310b21ea41ac8b12806700cc42c801b1616000c005870f1102211443d8461181e11140e58757022100ce00d88850006002c42c846d021600e4446872d00660efc18083dd0b06220c00f853909de146c4dd8d4b020219bc06c8931008a14ba01bc079023100ce00188590072042c005846d006a04dc49886a3017e223439684cb0b1a086c060401b812a00cc00d888d133215f40fe401b806600dc30481fd10f601a400d8859007e0d8403140338c12000c01b803309d201ac005888d1102211431a8b0b10b2012c02e887d041e1ccc33a867d0ad2061412d826300de15d406f8883008e03fc036406f94022b840e9406d885a2d04240839d0b8a359a02ec4e903860dbc02e819a806718240358037081a223443d806d075600cc312819a80db000c387800b110218d442281c510fa32a4107836309fe15a4610866f0cfa204c0a58825105e130c1eb840f03c624a41fc8269070901ae304803700d300d416a8427039a07cc28486d10a7e130c5f24037812a36e401b404d80061c5c37284a0806f02544418037009a000c00583a108da311c02ac00311022b0c442404d809a015401b405f81be29ca02ac00300162234440884510b2219c3968055030a098c02f842d00d2037c0234069800615e42b4872d0e2a2b845008a130971017e001804b02ba120430985bf09950156446857d006a000c38a800b11022234422805510fa05b402f888508c205fc2ca8cab0af21a94054405f803e002c2778151005500f601e8129008100ae15280030e5613bc23680ff008e003c0278b41005604bc645802f0ac2037202ac32b0122316404684a5054a0d1a026c883006e000c085839f06b2039400588811586221414e800f019e020c37e8102806f02543048037110601542f64037809a18241d580030016219c446885910f62204422803f0e5a09940c28036809b220c44685ed009a15f402ac01f0c6101362be800306b2042c005887b003e0134239887d01fe0154152803d00f209c40428149023207cc2b7808b02ae02e436940558016011c07f8817009e015410081f309c20f0419186d2809b000c1ac800b006a032409c82bf00920b8403f887700d20aa2005c0950016223200cca9b083e1c0a005c0190182002a00cc01902a500b62a4802d00ea050a00cc88d0afa002e00c83e5001501162c6865c80170064005804d05161ebc0a98883008a07b41b78054809b01d40b74023803e00b42a2813f0a1a18b4285400b90b22c2c00c88590046002c3d784c709b601ec02f8cfd094a06dc026815480472164011816e803300646dc806a80c707d4144806280d7220c032c5490b86039a031c1c300bb107c02a4045800621ec422804510b1013664c809702f63264251802300c60134007894f00ba0aa41a583c480c705ec2518023007a09c41ba832106ae018c1a583c6803322342ba8018806f02bc2124019910600644468037007a007c032806b041e024426c8093094901ae33780fa80cb00f40948075013d010e2748124806f00b400f82a50a261bec27880d501f500a601682a500510066005840d003200da01fc00310f61ca442c40378bda00ce001887b108a2164442806b04ca016c08982cf195a346c2cb831914d100be01b84a48053007c28986fb09e204ac5fc400b823a0a94002c11d005a007c087851300ee2fe2001c00b0006001400ec87f000e00e2005c00b0007000c002888d1bfa010a001c003000a0074013c88d0392)) (q (ReplayFast.packedGroup 6 0x6c0048011000a001c0144011800a007c06440018016001400080c3004e05dc3db80f3033d003e002800b003a003c00980630007001400a8003051e2a0c003801102ca0cc420e81cd16ba15fc610856d035a03ac00b846d1102008c2808884802f01cc000401380161a24007c00500160074009801900c6005c007401b800200d41e4812c802f005400180170042059442c863718b200b42c1845f0046221400d821e80430014015400f80c6004c00c8017001e0094010802f802a000c236802309d20bcc387816511022214280846114aa163408480c5050a00b41b7839c805b0054001870f176221f42b6873301a5008e000854107d1008600580050002009c01040198002042c14683a302420cf40074013800a002c00e8019002e008c016885910f600d41b0801309b601d4365402d800a018c015cc590185008e00c80170046003c012802990b221ec009c3611102004c0224025806a01d404e4023801600140008017004e003c010c7b702c50066002803502160a3406480170032007e22b807c80330004001813900b200c422a82a8802f002c00280ca802b00144414013800609941b0804c800b000400180150b86018c002803904ae054c23680170c6e03d407e870f0a8e05940078881155615c4009887b188e22142308019114e2fcc61081cd003e13a453d80f705a2129200fc58517f9006600080030b8615c400f80350252034c0a7872d0085004e000800b0006005407e8063002e07bc07a800f0516170c1bc8071007e00d409482c30146036c143838b0025005e6188001002a018c07a80fd003e2164010810b001e00d401e40158006002c000801f000a151c28784e30a1a10b448a80b5001e129c28d8153002a18dc14580630e1e059444088850e2e11842c6852308f6042426181610ba60e9c0e681930e2204f200acc3110b20004002801f05d6042c0088001000a151c00f8143027205240534005800a0672009c08905f9001600080050afa170a008c00b0002006443f4005801600440028013142a21fa009c0010016000c38786370e7e019443f846d07b21c445ae8579180215a461081d51102004c494846104c637ea009c00b0002015c34440058afa0044009800300021c3c31b801708c2163c5168063002a00145d88061022d001600184610c6e1c3c06980050dc2165c38b401580061c3c31b858f0e5a05fc1218cf90b2a034c35283f70822369a009c0110516000c0058001005a11b44428c4709de14f400a8013074e02c462c8025001d008600580010033062442c40118022216400580010e7e062a008c011002a007c442801710b2000c2308635006a042c14680c9027210b4020847b0bb6130c50f84ac802f00040168880802b000c000802d08da00d400f862509de14f405884f71292144400780a70a0e0b12008c0630b1600bc42c40058006118431a870f01a61b7c39784ad06be098c0e8400180160ad4005800300220014010873f00021c3c00b868909d2054c440809b0c6a22142a1856308c21a8c2c68018802300040b240058006018c01083d9000213ec387801702a630842368881030218d444284610f0500060ce857d108a000c005802100c60f6439f801f09f61c3c00b801103ca240c3448071143a107415384e910b20cb419a887d020e102c610834d04de06ec2bc8a17002a037c00287850f3a03c4028804701fe031c05480a700020edc4424021826a002c001806300420f6c2b880230e1e005c0a981271102026c44284610052034c42c83ad0e6601740f4887c804706742be8021908a002c00188a1111a00840118881002e11b40c0888508c218d40318011005221641d6802b009628ac0ae81e90eaa12a45d8887d16ee2cdc69d40298006002c31a803b075200ca010c8450016018c00b801103ca008442c83ad00522204025814702120b4c015c00310b221ec01f886d04aa0884116807f0165008601a801f002e042c09c80c9017a02ec01e8049014e0a940ac401b806a01d426d812d0cce14d4199401780160ad40ce800b0006006c42287150e5a00ac0a9846d110218d401b83ad00c631d442c804b009e2214230899d0c4e28ac2cf84a91a762d3c19b81e11c1a008414d8b3b0e22005a027c01f0e5605ac02f851a806f000c422802b02a61c5444086350e5a1cfc27d801b0076018c1478c7518421d1433e8037110a1184047833514ea02a201bc0030216054c236801f0e5613bc2ad853902fa352c2d3800f000200da01dc0030216054c440863508da007c01a80c9026e04e4146803d085a0124020800f0bb605f4442862712660d7a015c00b0e7e006c422803b005e0eb403181e50afa05340148055003e1cac2778123005500a601a801f00ea00f4014403b8b16018a017c0030216007c01a807d019204e414680bd009e052436684e1013215ba00dc00b056a067400188450036054c4408635005e00ec442846100c621ec1f984448077000c396853900c621ec4e6885907e61634113402f8006002c00d8153110218d439f83a9005e2214344803380060324040842d0076189a017c00b00361cfc344800309de14e4076810b02a611b400f8035026e04e40208be7129200ba00dc00b075200cc00d806300b6014c2f64063801621fa02dc0031102219c396887b139a21642bc805b04521a943c740538066) (ReplayFast.packedGroup 1 0xa002c00e80630026000c002801300c6001c007800d0012000400d8011005d004e0058689000a003c03180070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475756 : (runProg 6 (evenMask 217) (s2475756,get4 s2475756 0) p2475756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h44 h46 h58 h60 h64 h90 h94 h95 h120 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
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
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475756 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,Z798,Z1569,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z288,(R (R Z4022 u26 26) u90 90),Z288,Z288⟩,Z961,(R (R Z1844 u44 44) u164 164),(R Z2777 u56 56)⟩,⟨(R Z487 u90 90),Z1125,(R u46 Z2135 46),(R (R u121 Z2945 121) u125 125)⟩,⟨Z644,Z1358,(R u46 Z2347 46),Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3749,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z840 65),(R (R Z1653 u94 94) u95 95),Z2641⟩,⟨⟨(R u7 Z336 7),Z4056,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1005,(R u101 Z1892 101),Z2799⟩,⟨Z520,(R u71 Z1167 71),(R (R Z2193 u44 44) u171 171),(R u121 Z3036 121)⟩,⟨(R (R Z702 u94 94) u110 110),Z1426,(R Z2404 u39 39),Z3424⟩⟩,⟨⟨⟨Z156,Z3940,Z156,Z156⟩,(R Z889 u26 26),Z1749,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z369 71),Z4112,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1053,(R Z1957 u110 110),(R u120 Z2888 120)⟩,⟨Z551,Z1210,Z2256,(R u46 Z3166 46)⟩,⟨(R u71 Z736 71),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u46 Z2439 46),Z3496⟩⟩,⟨⟨⟨Z185,Z3990,Z185,Z185⟩,Z922,Z1773,(R u37 Z2714 37)⟩,⟨Z441,Z1089,(R Z2059 u103 103),(R u57 Z2924 57)⟩,⟨Z596,Z1235,(R u101 Z2317 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z775,(R Z1522 u26 26),(R u57 Z2497 57),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,Z802,Z1577,Z2591⟩,⟨⟨(R Z295 u69 69),(R (R Z4028 u26 26) u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z969 u67 67),Z1854,Z2784⟩,⟨Z493,(R u7 Z1132 7),Z2158,(R (R Z2998 u90 90) u124 124)⟩,⟨Z652,(R (R Z1365 u28 28) u155 155),(R u46 Z2353 46),Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z856 65),(R (R Z1657 u95 95) u128 128),Z2645⟩,⟨⟨(R u7 Z341 7),Z4060,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1019,(R u37 Z1906 37),Z2824⟩,⟨Z526,Z1182,Z2205,(R u121 Z3040 121)⟩,⟨(R u7 Z707 7),(R (R Z1443 u90 90) u124 124),Z2411,Z3443⟩⟩,⟨⟨⟨Z160,Z3960,Z160,Z160⟩,Z902,Z1753,(R u120 Z2679 120)⟩,⟨⟨(R u1 Z389 1),Z4141,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1060,Z2029,(R u120 Z2901 120)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u120 Z1217 120),Z2264,(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨(R u71 Z749 71),(R (R Z1499 u95 95) u125 125),Z2466,Z3506⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3997,(R Z189 u67 67),(R Z189 u67 67)⟩,Z935,Z1799,(R u101 Z2736 101)⟩,⟨Z453,Z1094,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨Z605,(R u57 Z1253 57),(R u46 Z2332 46),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨Z779,Z1555,(R u121 Z2519 121),Z3608⟩⟩⟩,⟨⟨⟨⟨Z35,Z3701,Z35,Z35⟩,Z811,Z1609,Z2606⟩,⟨⟨(R u7 Z305 7),Z4034,(R u7 Z305 7),(R u7 Z305 7)⟩,Z976,Z1867,(R u120 Z2791 120)⟩,⟨Z500,(R u7 Z1143 7),Z2167,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u46 Z668 46),Z1387,Z2385,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,Z868,Z1726,Z2650⟩,⟨⟨(R Z360 u136 136),Z4071,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1023,(R u37 Z1912 37),(R u120 Z2834 120)⟩,⟨Z538,Z1193,Z2219,(R u57 Z3111 57)⟩,⟨(R u7 Z716 7),Z1448,Z2418,Z3469⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3968,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z911 u90 90),Z1757,(R u120 Z2686 120)⟩,⟨⟨(R u1 Z401 1),Z4148,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1072 u69 69),(R u120 Z2049 120),(R (R u120 Z2909 120) u128 128)⟩,⟨Z576,Z1222,(R Z2273 u124 124),Z3211⟩,⟨Z764,Z1508,(R (R Z2482 u110 110) u128 128),Z3548⟩⟩,⟨⟨⟨Z261,Z4005,Z261,Z261⟩,Z944,Z1818,Z2758⟩,⟨(R Z465 u26 26),(R Z1100 u150 150),(R u121 Z2096 121),(R u121 Z2933 121)⟩,⟨Z626,(R u121 Z1276 121),(R u46 Z2339 46),Z3318⟩,⟨Z787,Z1559,(R u121 Z2532 121),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z823 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2618 u179 179)⟩,⟨⟨(R u71 Z321 71),Z4042,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1876 37),(R u120 Z2795 120)⟩,⟨Z512,(R u7 Z1149 7),Z2181,(R u57 Z3012 57)⟩,⟨Z680,Z1391,Z2392,Z3390⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,Z880,Z1732,Z2657⟩,⟨⟨(R u71 Z364 71),Z4106,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1046 u5 5),(R u101 Z1934 101),(R u120 Z2841 120)⟩,⟨(R Z545 u67 67),(R Z1204 u56 56),Z2250,(R u57 Z3118 57)⟩,⟨(R u7 Z723 7),(R Z1471 u157 157),(R Z2432 u103 103),Z3488⟩⟩,⟨⟨⟨Z181,(R (R Z3981 u26 26) u90 90),Z181,Z181⟩,(R Z916 u90 90),(R Z1761 u97 97),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z415 65),Z4160,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1081,(R u120 Z2053 120),(R u57 Z2920 57)⟩,⟨Z592,(R u120 Z1226 120),(R u46 (R u37 Z2281 37) 46),(R (R Z3232 u64 64) u191 191)⟩,⟨Z770,Z1515,(R (R Z2487 u110 110) u128 128),Z3560⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4012,(R Z272 u5 5),(R Z272 u5 5)⟩,Z950,Z1831,Z2771⟩,⟨Z477,Z1105,(R Z2112 u97 97),(R u121 Z2938 121)⟩,⟨Z632,Z1341,(R u46 Z2343 46),Z3323⟩,⟨Z794,Z1564,(R (R Z2562 u58 58) u178 178),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,Z799,Z1571,Z2588⟩,⟨⟨Z290,(R (R Z4025 u26 26) u90 90),Z290,Z290⟩,(R Z964 u67 67),Z1846,(R u120 Z2780 120)⟩,⟨(R Z489 u90 90),(R Z1126 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨(R Z646 u69 69),(R (R Z1362 u28 28) u155 155),(R u46 Z2348 46),Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3750,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z843 65),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2642⟩,⟨⟨(R u7 Z338 7),Z4057,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1011,(R u101 Z1901 101),Z2806⟩,⟨Z522,(R u71 Z1171 71),(R (R Z2194 u44 44) u171 171),(R u121 Z3037 121)⟩,⟨(R (R Z703 u94 94) u110 110),Z1428,(R Z2406 u39 39),Z3425⟩⟩,⟨⟨⟨Z157,Z3941,Z157,Z157⟩,Z891,Z1750,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z370 71),Z4113,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1054,Z2011,(R u120 Z2889 120)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u120 Z1212 120),Z2258,(R u46 Z3178 46)⟩,⟨(R u71 Z740 71),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2444,Z3500⟩⟩,⟨⟨⟨Z186,Z3991,Z186,Z186⟩,Z924,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2716 37)⟩,⟨Z444,Z1091,Z2064,(R u57 Z2925 57)⟩,⟨Z597,(R u57 Z1248 57),(R u101 Z2320 101),(R (R Z3258 u125 125) u128 128)⟩,⟨Z776,(R Z1523 u26 26),(R u57 Z2499 57),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,Z803,Z1579,Z2592⟩,⟨⟨(R Z296 u69 69),(R (R Z4029 u26 26) u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,Z970,Z1857,Z2786⟩,⟨Z496,(R u7 Z1135 7),(R Z2164 u110 110),Z2999⟩,⟨(R u46 Z656 46),(R (R Z1366 u28 28) u155 155),(R u46 Z2354 46),Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,Z859,(R (R Z1658 u94 94) u128 128),Z2646⟩,⟨⟨(R u7 Z342 7),Z4063,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1020,(R u46 (R u37 Z1907 37) 46),(R (R Z2829 u39 39) u56 56)⟩,⟨Z529,Z1183,Z2214,(R u121 Z3041 121)⟩,⟨(R u7 Z710 7),(R (R Z1444 u90 90) u124 124),Z2412,Z3445⟩⟩,⟨⟨⟨Z161,Z3961,Z161,Z161⟩,Z903,Z1754,(R u120 Z2680 120)⟩,⟨⟨(R u1 Z395 1),Z4142,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1062,(R (R Z2034 u39 39) u56 56),(R (R u120 Z2906 120) u128 128)⟩,⟨Z573,Z1219,Z2267,(R (R (R (R Z3207 u94 94) u110 110) u125 125) u128 128)⟩,⟨(R Z754 u95 95),Z1502,Z2468,Z3519⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z3999 u26 26) u90 90),(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z938 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2742 101)⟩,⟨Z455,(R Z1097 u150 150),(R u57 Z2080 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z621 u5 5),(R u57 Z1254 57),(R u46 Z2333 46),(R (R Z3262 u95 95) u128 128)⟩,⟨Z780,Z1556,(R u121 Z2523 121),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3703,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z814 1),Z1614,Z2613⟩,⟨⟨(R u7 Z314 7),Z4035,(R u7 Z314 7),(R u7 Z314 7)⟩,Z982,Z1868,(R u120 Z2792 120)⟩,⟨Z503,(R u7 Z1145 7),(R Z2168 u110 110),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u46 Z671 46),(R Z1388 u95 95),Z2386,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,Z871,Z1727,Z2651⟩,⟨⟨(R u71 Z361 71),Z4077,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1025,(R u46 (R u37 Z1913 37) 46),(R u120 Z2836 120)⟩,⟨(R Z540 u67 67),Z1194,Z2220,(R u57 Z3112 57)⟩,⟨(R u7 Z719 7),Z1449,Z2420,Z3470⟩⟩,⟨⟨⟨Z178,Z3972,Z178,Z178⟩,(R Z912 u90 90),Z1758,Z2689⟩,⟨⟨(R u1 Z402 1),Z4152,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1076,Z2050,(R (R u120 Z2910 120) u128 128)⟩,⟨Z579,(R u120 Z1223 120),(R Z2274 u124 124),Z3225⟩,⟨Z765,Z1509,(R Z2483 u110 110),Z3550⟩⟩,⟨⟨⟨Z264,Z4009,Z264,Z264⟩,Z945,Z1819,Z2760⟩,⟨Z467,(R Z1101 u150 150),(R u121 Z2100 121),(R u121 Z2934 121)⟩,⟨Z628,(R u121 Z1277 121),(R u46 Z2340 46),Z3319⟩,⟨Z788,Z1560,Z2541,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3743,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z825 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2619 u179 179)⟩,⟨⟨(R u71 Z330 71),Z4044,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1885 37),Z2796⟩,⟨(R Z514 u3 3),(R u71 Z1158 71),Z2185,(R u57 Z3013 57)⟩,⟨(R Z699 u94 94),(R Z1392 u95 95),Z2394,Z3413⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,Z883,(R Z1734 u33 33),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z365 71),Z4107,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1049 u5 5),(R u101 Z1937 101),Z2843⟩,⟨Z546,(R Z1205 u56 56),Z2251,(R u57 Z3123 57)⟩,⟨(R u7 Z725 7),(R Z1472 u157 157),(R Z2433 u103 103),Z3491⟩⟩,⟨⟨⟨Z182,Z3982,Z182,Z182⟩,Z917,(R Z1762 u97 97),(R u37 Z2706 37)⟩,⟨⟨(R u65 Z424 65),Z4161,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1083,(R u120 Z2054 120),(R u57 Z2921 57)⟩,⟨Z593,(R u120 Z1227 120),(R u46 (R u37 Z2284 37) 46),(R (R Z3233 u64 64) u191 191)⟩,⟨Z772,Z1516,Z2488,Z3598⟩⟩,⟨⟨⟨Z284,(R (R Z4017 u26 26) u90 90),Z284,Z284⟩,Z952,(R (R Z1839 u44 44) u164 164),Z2772⟩,⟨Z479,Z1106,Z2117,(R u121 Z2942 121)⟩,⟨Z635,Z1352,(R u46 Z2344 46),Z3324⟩,⟨Z795,Z1565,(R (R Z2563 u58 58) u178 178),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,Z800,Z1572,Z2589⟩,⟨⟨Z291,(R (R Z4026 u26 26) u90 90),Z291,Z291⟩,(R Z966 u67 67),Z1850,(R u120 Z2781 120)⟩,⟨(R Z490 u90 90),(R Z1128 u94 94),Z2145,(R u121 Z2978 121)⟩,⟨(R Z647 u69 69),(R (R Z1363 u28 28) u155 155),(R u46 Z2349 46),Z3353⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3752,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u65 Z849 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2643⟩,⟨⟨(R u7 Z339 7),Z4058,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1017,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2817⟩,⟨Z523,(R u71 Z1174 71),(R (R Z2195 u44 44) u171 171),(R u121 Z3038 121)⟩,⟨(R (R Z704 u94 94) u110 110),Z1437,(R Z2408 u39 39),Z3427⟩⟩,⟨⟨⟨Z158,(R (R Z3942 u26 26) u90 90),Z158,Z158⟩,Z894,Z1751,Z2676⟩,⟨⟨Z386,Z4135,Z386,Z386⟩,Z1056,Z2022,(R u120 Z2895 120)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1213,Z2260,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z742 71),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u46 Z2450 46),Z3501⟩⟩,⟨⟨⟨Z187,Z3993,Z187,Z187⟩,Z926,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2722 u181 181)⟩,⟨Z447,Z1092,(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨Z598,(R u57 Z1250 57),(R (R Z2325 u110 110) u125 125),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨Z777,(R Z1525 u26 26),(R u57 Z2503 57),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,Z1606,Z2593⟩,⟨⟨(R Z297 u69 69),(R (R Z4032 u26 26) u90 90),(R Z297 u69 69),(R Z297 u69 69)⟩,Z971,Z1865,Z2788⟩,⟨Z497,(R u7 Z1137 7),(R Z2165 u110 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u46 Z659 46),Z1369,Z2382,Z3380⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,Z864,Z1712,Z2647⟩,⟨⟨(R u7 Z343 7),Z4064,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1021,(R u37 Z1908 37),(R (R Z2830 u39 39) u56 56)⟩,⟨Z531,Z1184,Z2217,(R u57 Z3106 57)⟩,⟨(R u7 Z713 7),(R (R Z1446 u90 90) u124 124),Z2414,Z3446⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z3962 u26 26) u90 90),(R Z162 u3 3),(R Z162 u3 3)⟩,Z906,Z1755,Z2683⟩,⟨⟨(R u1 Z396 1),Z4145,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1064,(R (R Z2035 u39 39) u56 56),(R (R u120 Z2907 120) u128 128)⟩,⟨Z574,Z1220,(R Z2270 u124 124),(R (R (R (R Z3208 u94 94) u110 110) u125 125) u128 128)⟩,⟨Z758,Z1503,Z2470,Z3524⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4000,(R Z192 u67 67),(R Z192 u67 67)⟩,(R Z940 u3 3),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2748 u125 125)⟩,⟨Z458,(R Z1098 u150 150),(R Z2086 u33 33),(R u121 Z2930 121)⟩,⟨(R Z623 u5 5),(R Z1256 u26 26),(R u46 Z2335 46),(R (R Z3263 u95 95) u125 125)⟩,⟨Z782,Z1557,(R u121 Z2525 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3704,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z819 1),Z1620,(R Z2615 u179 179)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4038,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R Z992 u28 28) u148 148),Z1869,(R u120 Z2793 120)⟩,⟨Z505,(R u7 Z1146 7),(R Z2169 u110 110),(R u57 Z3010 57)⟩,⟨(R Z673 u142 142),(R Z1389 u95 95),Z2388,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,Z876,Z1728,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z362 71),Z4078,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1028,(R u37 Z1915 37),(R u120 Z2837 120)⟩,⟨(R Z541 u67 67),Z1196,Z2221,(R u57 Z3116 57)⟩,⟨(R u7 Z720 7),(R Z1469 u157 157),Z2421,Z3472⟩⟩,⟨⟨⟨Z179,Z3979,Z179,Z179⟩,(R Z914 u90 90),(R Z1759 u97 97),(R u120 Z2692 120)⟩,⟨⟨(R u1 Z405 1),Z4153,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1077,(R u120 Z2051 120),(R (R u120 Z2911 120) u128 128)⟩,⟨Z588,(R u120 Z1224 120),Z2276,Z3226⟩,⟨Z768,Z1510,(R (R Z2484 u110 110) u128 128),Z3551⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4010,(R Z269 u5 5),(R Z269 u5 5)⟩,Z947,Z1822,Z2762⟩,⟨Z470,(R Z1102 u150 150),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨Z629,(R u121 Z1279 121),(R u46 Z2341 46),Z3321⟩,⟨Z790,Z1562,Z2548,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3745,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z827 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2620 u179 179)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4048,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1001,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2797⟩,⟨(R Z515 u3 3),(R u71 Z1161 71),Z2188,(R u57 Z3014 57)⟩,⟨(R Z700 u110 110),(R Z1393 u95 95),Z2398,Z3415⟩⟩,⟨⟨⟨Z152,Z3868,Z152,Z152⟩,(R Z885 u26 26),(R Z1735 u33 33),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z367 71),Z4108,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1050,(R u101 Z1938 101),Z2847⟩,⟨Z547,(R Z1206 u56 56),Z2253,(R u57 Z3124 57)⟩,⟨(R Z728 u143 143),(R Z1473 u157 157),Z2435,Z3493⟩⟩,⟨⟨⟨Z183,Z3983,Z183,Z183⟩,Z919,(R Z1763 u97 97),(R u37 Z2710 37)⟩,⟨Z436,Z1087,(R u120 Z2056 120),(R u57 Z2922 57)⟩,⟨Z594,(R u120 Z1228 120),(R u46 (R u37 Z2285 37) 46),(R (R Z3234 u64 64) u191 191)⟩,⟨Z773,Z1520,(R u57 Z2490 57),Z3599⟩⟩,⟨⟨⟨Z285,(R (R Z4018 u26 26) u90 90),Z285,Z285⟩,Z954,(R (R Z1842 u44 44) u164 164),Z2773⟩,⟨Z481,(R Z1123 u94 94),(R u46 Z2124 46),(R u121 Z2943 121)⟩,⟨Z637,Z1353,(R u46 Z2345 46),Z3325⟩,⟨Z796,Z1566,(R (R Z2565 u58 58) u178 178),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3666,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z801,Z1574,Z2590⟩,⟨⟨Z293,(R (R Z4027 u26 26) u90 90),Z293,Z293⟩,(R Z968 u67 67),Z1851,(R u120 Z2783 120)⟩,⟨(R Z492 u90 90),Z1129,Z2152,(R u121 Z2980 121)⟩,⟨(R Z651 u69 69),(R (R Z1364 u28 28) u155 155),(R u46 Z2351 46),Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z853 65),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2644⟩,⟨⟨(R u7 Z340 7),Z4059,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1018,Z1905,Z2821⟩,⟨Z525,(R Z1177 u95 95),Z2203,(R u121 Z3039 121)⟩,⟨Z705,(R (R Z1442 u90 90) u124 124),Z2409,Z3430⟩⟩,⟨⟨⟨Z159,Z3951,Z159,Z159⟩,Z897,Z1752,Z2677⟩,⟨⟨Z387,Z4140,Z387,Z387⟩,Z1058,Z2026,(R u120 Z2897 120)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u120 Z1215 120),Z2262,(R (R (R Z3205 u110 110) u125 125) u128 128)⟩,⟨(R u71 Z746 71),(R (R Z1498 u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3994,(R Z188 u67 67),(R Z188 u67 67)⟩,Z932,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2729 101)⟩,⟨Z451,Z1093,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨Z599,(R u57 Z1251 57),(R u46 Z2330 46),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨Z778,Z1554,(R u121 Z2516 121),Z3606⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3690,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z805,Z1608,Z2594⟩,⟨⟨(R u7 Z304 7),(R (R Z4033 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,Z973,Z1866,(R u120 Z2790 120)⟩,⟨Z499,(R u7 Z1139 7),(R Z2166 u110 110),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u46 Z665 46),Z1375,Z2383,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,Z865,Z1724,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z344 7),Z4070,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1022,(R u46 (R u37 Z1910 37) 46),(R u120 Z2833 120)⟩,⟨Z535,Z1187,Z2218,(R u57 Z3110 57)⟩,⟨(R u7 Z714 7),Z1447,Z2415,Z3449⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3963,(R Z163 u3 3),(R Z163 u3 3)⟩,Z909,Z1756,(R u120 Z2685 120)⟩,⟨⟨(R u1 Z398 1),Z4146,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1067,Z2048,(R u120 Z2908 120)⟩,⟨Z575,(R u120 Z1221 120),(R Z2272 u124 124),(R (R (R Z3209 u94 94) u110 110) u125 125)⟩,⟨Z761,Z1504,Z2479,Z3545⟩⟩,⟨⟨⟨Z247,Z4001,Z247,Z247⟩,(R Z943 u3 3),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2753⟩,⟨(R Z464 u26 26),(R Z1099 u150 150),(R u121 Z2093 121),(R u121 Z2932 121)⟩,⟨(R Z625 u5 5),(R u121 Z1274 121),(R u46 Z2336 46),Z3317⟩,⟨Z785,Z1558,(R u121 Z2529 121),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3706,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z821 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2616 u179 179)⟩,⟨⟨(R u71 Z320 71),Z4041,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z994 u28 28) u148 148),Z1870,(R u120 Z2794 120)⟩,⟨Z509,(R u7 Z1148 7),Z2170,(R u57 Z3011 57)⟩,⟨Z679,(R Z1390 u95 95),Z2389,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,Z877,Z1729,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z363 71),Z4105,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1032,(R u101 Z1932 101),(R u120 Z2839 120)⟩,⟨(R Z544 u67 67),Z1199,Z2222,(R u57 Z3117 57)⟩,⟨(R u7 Z722 7),(R Z1470 u157 157),(R Z2430 u103 103),Z3475⟩⟩,⟨⟨⟨Z180,Z3980,Z180,Z180⟩,(R Z915 u90 90),(R Z1760 u97 97),Z2700⟩,⟨⟨(R Z410 u137 137),Z4156,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1080,Z2052,(R u57 Z2919 57)⟩,⟨Z591,Z1225,(R u46 (R u37 Z2278 37) 46),Z3231⟩,⟨Z769,Z1514,(R (R Z2485 u110 110) u128 128),Z3555⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4011,(R Z270 u5 5),(R Z270 u5 5)⟩,Z948,Z1825,Z2770⟩,⟨Z473,Z1103,(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨Z631,(R u121 Z1280 121),(R u46 Z2342 46),Z3322⟩,⟨Z791,Z1563,Z2560,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3746,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z833 u145 145),Z1649,Z2639⟩,⟨⟨Z334,Z4053,Z334,Z334⟩,Z1004,(R u101 Z1891 101),Z2798⟩,⟨(R Z519 u3 3),(R u71 Z1165 71),(R (R Z2191 u44 44) u171 171),(R u57 Z3015 57)⟩,⟨(R (R Z701 u94 94) u110 110),Z1425,Z2401,Z3417⟩⟩,⟨⟨⟨Z155,Z3939,Z155,Z155⟩,Z887,(R Z1737 u33 33),Z2663⟩,⟨⟨(R u71 Z368 71),Z4109,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1051,(R u101 Z1941 101),(R Z2858 u103 103)⟩,⟨Z548,Z1209,Z2254,Z3158⟩,⟨(R u71 Z733 71),Z1490,(R u46 Z2437 46),Z3495⟩⟩,⟨⟨⟨Z184,Z3987,Z184,Z184⟩,Z921,Z1765,(R u37 Z2712 37)⟩,⟨Z440,Z1088,(R u120 Z2057 120),(R u57 Z2923 57)⟩,⟨Z595,Z1229,(R u101 Z2313 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z774,(R Z1521 u26 26),(R u57 Z2493 57),Z3601⟩⟩,⟨⟨⟨Z287,(R (R Z4019 u26 26) u90 90),Z287,Z287⟩,Z958,(R (R Z1843 u44 44) u164 164),(R Z2776 u56 56)⟩,⟨Z484,(R Z1124 u94 94),Z2126,(R u121 Z2944 121)⟩,⟨Z641,Z1355,(R u46 Z2346 46),Z3327⟩,⟨Z797,Z1568,(R (R Z2566 u58 58) u178 178),Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475756 ok2475756)
