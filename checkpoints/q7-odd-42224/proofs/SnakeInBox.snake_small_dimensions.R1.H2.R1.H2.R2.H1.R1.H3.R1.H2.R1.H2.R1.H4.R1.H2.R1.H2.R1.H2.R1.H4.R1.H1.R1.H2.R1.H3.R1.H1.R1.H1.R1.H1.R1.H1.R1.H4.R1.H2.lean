import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1862843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (lf 30239724216359) (lf 581699) (lf 7315742763)) (node (node (lf 385055) (lf 126454038577176) (lf 385055) (lf 385055)) (lf 8707709974640019669132) (lf 1712333) (lf 16712130791)) (node (node (lf 84023517438318590189256710) (lf 139650191573046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141673934684180) (lf 48934106505241) (lf 3244303)) (node (node (lf 35736342749213) (lf 17046683727) (lf 35736342749213) (lf 35736342749213)) (lf 12685107357) (lf 6913040483) (lf 3408193))) (node (node (node (lf 1409359877) (lf 10469212167) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 97926090784102505085681668) (lf 15906726061)) (node (node (lf 5435957257) (lf 125354795368476) (lf 5435957257) (lf 5435957257)) (lf 16040468655) (lf 1513254010252525584) (lf 16712016089)) (node (node (lf 10330573015638421438472) (lf 12885549120) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16577454263) (lf 136904298930329) (lf 3244315)) (node (node (lf 123705863905425) (lf 17047486590) (lf 123705863905425) (lf 123705863905425)) (lf 34638576148527) (lf 13134568224772871192612) (lf 3162443))) (node (node (node (lf 1122439) (lf 1695751) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 8486466157489704943750) (lf 13503584176538449985582)) (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (lf 11215908654132681342992) (lf 48933972369477) (lf 14093889002893577273406)) (node (node (lf 120409073885339) (lf 14362894422) (lf 120409073885339) (lf 120409073885339)) (lf 136352328122520) (lf 1794205) (lf 3424553)) (node (lf 15235113123) (lf 140200686117039) (lf 128108608643271) (lf 3162463))) (node (node (node (lf 79791760533807327459983364) (lf 17046757502) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 33538393350187) (lf 12175328519692063703106) (lf 129757943038128)) (node (node (lf 117108257235091) (lf 126455380754476) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 12617996333166656897046) (lf 3252619)) (node (node (lf 4228128799) (lf 15301640264) (lf 4228128799) (lf 4228128799)) (lf 4362575931) (lf 12913288357382577569822) (lf 3424565)) (node (lf 55528357404677) (lf 70922862583869) (lf 66527500738601) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 1630403) (lf 16040960235)) (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 1941709) (lf 17114783959)) (node (node (lf 118209782161559) (lf 12482838586) (lf 118209782161559) (lf 118209782161559)) (lf 1387141673934684180) (lf 66526426865689) (lf 3490067)) (node (node (lf 35736342732817) (lf 125358553464916) (lf 35736342732817) (lf 35736342732817)) (lf 12684992669) (lf 6913024035) (lf 3178821))) (node (node (node (lf 4630683653) (lf 11543085063) (lf 4630683653) (lf 4630683653)) (lf 57727649128457) (lf 125907840311429) (lf 15906676941)) (node (node (lf 11879587985) (lf 94569274638376) (lf 11879587985) (lf 11879587985)) (lf 12819226791) (lf 1008921229322190992) (lf 8523833403)) (node (node (lf 14563877001) (lf 15033958464) (lf 14563877001) (lf 14563877001)) (lf 12953510041) (lf 1794139) (lf 3490077)) (node (node (lf 8265006124671490523280) (lf 136354877866086) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823216705567) (lf 1044961022799544484) (lf 3178833))) (node (node (node (lf 1122313) (lf 14228185172) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 57729259986953) (lf 17114718439)) (node (node (lf 5704425491) (lf 100067101294636) (lf 5704425491) (lf 5704425491)) (lf 106114751783081) (lf 12544182333624451366932) (lf 140204243271902)) (node (node (lf 33537319477269) (lf 15302418532) (lf 33537319477269) (lf 33537319477269)) (lf 94905178124558541550665770) (lf 1843405) (lf 3244331)) (node (lf 2751766563) (lf 140200551866551) (lf 8781695141208057757862) (lf 3318163))) (node (node (node (lf 756683911430455428) (lf 100065759117336) (lf 756683911430455428) (lf 756683911430455428)) (lf 59926403915789) (lf 1794255) (lf 811091)) (node (node (lf 954848892909928580) (lf 105565330604086) (lf 954848892909928580) (lf 954848892909928580)) (lf 417811) (lf 122609976631495) (lf 3350935)) (node (node (lf 6375596055) (lf 14227767375) (lf 6375596055) (lf 6375596055)) (lf 4094124061) (lf 123710025162911) (lf 3359031)) (node (lf 95119098552453) (lf 11806208975238779502624) (lf 136904835916005) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 46734412161093) (lf 1071986469458690218)) (node (node (lf 1433759) (lf 10469531676) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 647239) (lf 16577650871)) (node (node (lf 7895918115861830975622) (lf 117660227125306) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396149973036711974) (lf 136903762043093) (lf 3277079)) (node (node (lf 88521357631641) (lf 15034138710) (lf 88521357631641) (lf 88521357631641)) (lf 35738356244527) (lf 15369789603) (lf 3162439))) (node (node (node (lf 11074117765) (lf 12482723847) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331913224) (lf 1026932878448541828) (lf 15906480301)) (node (node (lf 1812111379) (lf 11274838056) (lf 1812111379) (lf 1812111379)) (lf 26941189365801) (lf 5704933395) (lf 2089087)) (node (node (lf 32437539397651) (lf 139650862661696) (lf 32437539397651) (lf 32437539397651)) (lf 16711606425) (lf 1794259) (lf 3244321)) (node (lf 6644097059) (lf 96114251522628260181950494) (lf 57731273252903) (lf 3490133))) (node (node (node (lf 22541666164741) (lf 1835143) (lf 22541666164741) (lf 22541666164741)) (lf 102816082649251) (lf 99135754491495030974873608) (lf 140203773452463)) (node (node (lf 46730922074117) (lf 13087637548) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766673) (lf 14295916741) (lf 1148553160883421374)) (node (node (lf 10478020867438799912972) (lf 16644595832) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 105016045559979) (lf 1745053) (lf 3522861)) (node (lf 3020234789) (lf 140200551833759) (lf 1908841) (lf 3375461))) (node (node (node (lf 86321394720901) (lf 13087473688) (lf 86321394720901) (lf 86321394720901)) (lf 97318390292645) (lf 1925339) (lf 2023651)) (node (node (lf 47830433718291) (lf 12214460470) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 9076770979996205891734) (lf 3482023)) (node (node (lf 10671579287) (lf 1835087) (lf 10671579287) (lf 10671579287)) (lf 35738221912093) (lf 140202699579551) (lf 3506487)) (node (lf 774711505958748292) (lf 11806492703664571285536) (lf 136904835915945) (lf 3211631)))) (node (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (lf 127005875364007) (lf 55530236715013) (lf 1639370194860933196)) (node (node (lf 1187857) (lf 13892812828) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 1695943) (lf 206716307046488)) (node (node (lf 10330320810210796666888) (lf 136351925076026) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819292339) (lf 136903762043033) (lf 3424537)) (node (node (lf 88521223381137) (lf 139652339056726) (lf 88521223381137) (lf 88521223381137)) (lf 35738356211743) (lf 1876069) (lf 3375433))) (node (node (node (lf 73735) (lf 1597575) (lf 73735) (lf 73735)) (lf 8560081976655523119240) (lf 98531217785703672605851654) (lf 1957999)) (node (node (lf 10134659219) (lf 13892911144) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 14698602707) (lf 69827243663423)) (node (node (lf 10404368998033204142098) (lf 1695811) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711491737) (lf 14698569883) (lf 3227943)) (node (lf 15235063971) (lf 140200686117051) (lf 13208364209916567371814) (lf 3473751))) (node (node (node (lf 40133852274697) (lf 15436144742) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430763) (lf 647245) (lf 130857723298000)) (node (node (lf 5704491029) (lf 116559775957036) (lf 5704491029) (lf 5704491029)) (lf 12953460905) (lf 48934106488855) (lf 3187075)) (node (node (lf 103914386186389) (lf 1695816) (lf 103914386186389) (lf 103914386186389)) (lf 855787295844155546) (lf 69825364451415) (lf 3260721)) (node (lf 6778331173) (lf 9371806279240076607646) (lf 66527500755017) (lf 3506533))) (node (node (node (lf 95118293049477) (lf 116558433779736) (lf 95118293049477) (lf 95118293049477)) (lf 130303739076749) (lf 7315529805) (lf 1859763)) (node (node (lf 30238650327059) (lf 15033876534) (lf 30238650327059) (lf 30238650327059)) (lf 12550824099) (lf 48934106603593) (lf 3178761)) (node (node (lf 14966579351) (lf 15435874383) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 15101321425) (lf 3244351)) (node (lf 1026915284316102788) (lf 12953559217) (lf 16712016041) (lf 3342703))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 680003) (lf 7449960547)) (node (node (lf 9961593105864873607174) (lf 136349643374616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488437388) (lf 15906513101) (lf 16712130775)) (node (node (lf 84023517546408279781031942) (lf 105565599039546) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 169328817618980) (lf 66526426882073) (lf 3260687)) (node (node (lf 35736342749209) (lf 17047347326) (lf 35736342749209) (lf 35736342749209)) (lf 106115557073053) (lf 7181475939) (lf 3440961))) (node (node (node (lf 2483101701) (lf 10470088732) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 97926681079912863791333380) (lf 15906726117)) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 15101206733) (lf 136905708339416)) (node (node (lf 10805780631) (lf 13893107776) (lf 10805780631) (lf 10805780631)) (lf 105015642841239) (lf 1117015867454570708) (lf 3277083)) (node (node (lf 123708011454617) (lf 126459138850916) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148511) (lf 13134568226422339960868) (lf 3195211))) (node (node (node (lf 1237127) (lf 1105999) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 48933166964805) (lf 16040943847)) (node (node (lf 1677893651) (lf 126455112319016) (lf 1677893651) (lf 1677893651)) (lf 97318524526761) (lf 46734814781461) (lf 14093889002892771967038)) (node (node (lf 981871590655615122) (lf 1835075) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 15101239501) (lf 3457321)) (node (lf 8338730055520019054755) (lf 140200686117023) (lf 131407143526567) (lf 3211615))) (node (node (node (lf 79791760605864921497911300) (lf 85772107743256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26941055082509) (lf 1695949) (lf 1007715)) (node (node (lf 86321931657349) (lf 136350985551916) (lf 86321931657349) (lf 86321931657349)) (lf 450611) (lf 12617969311018801217558) (lf 3260675)) (node (node (lf 6375612447) (lf 15435874376) (lf 6375612447) (lf 6375612447)) (lf 35738222026797) (lf 123710025195735) (lf 3473717)) (node (lf 6778298373) (lf 70922862583857) (lf 57731139051561) (lf 3506535)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 1728707) (lf 15906726059)) (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 1679501) (lf 17114783927)) (node (node (lf 118209782145171) (lf 12482895930) (lf 118209782145171) (lf 118209782145171)) (lf 169328817504276) (lf 66526426767385) (lf 3178773)) (node (node (lf 35736342700049) (lf 126458065109076) (lf 35736342700049) (lf 35736342700049)) (lf 864795044787617948) (lf 106993846205060452603936802) (lf 3195205))) (node (node (node (lf 4630814725) (lf 11543830572) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331929636) (lf 125908377182341) (lf 15906676909)) (node (node (lf 14027202705) (lf 100066832859176) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 1728595) (lf 8255135803)) (node (node (lf 7969714099905612644488) (lf 125357211287616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711688375) (lf 8255168603) (lf 3522845)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (lf 69823216672815) (lf 1062975421309026468) (lf 3375445))) (node (node (node (lf 13745036271621) (lf 14362001415) (lf 13745036271621) (lf 13745036271621)) (lf 102815948431523) (lf 48933166948361) (lf 17114718383)) (node (node (lf 1946361877) (lf 102266124582956) (lf 1946361877) (lf 1946361877)) (lf 11879702697) (lf 1531270608053633044) (lf 140204243271870)) (node (node (lf 85835946946058649289785356) (lf 15435874371) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 94905178124558541550665754) (lf 15101173917) (lf 3309867)) (node (lf 3020202019) (lf 140200551866543) (lf 9076843046387410583718) (lf 3342687))) (node (node (node (lf 24740957921293) (lf 102264782405656) (lf 24740957921293) (lf 24740957921293)) (lf 90673421238059478307651620) (lf 1925327) (lf 811059)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 9076798002144061571270) (lf 3416479)) (node (node (lf 6375858207) (lf 14228774996) (lf 6375858207) (lf 6375858207)) (lf 33539064438813) (lf 140202833862815) (lf 3408183)) (node (lf 125905692598437) (lf 11806492703664705601584) (lf 128108608659625) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 55530505183301) (lf 1941613)) (node (node (lf 1695903) (lf 13087506460) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 778319) (lf 2039929)) (node (node (lf 1253401) (lf 15033909306) (lf 1253401) (lf 1253401)) (lf 1396149973036711958) (lf 119311441764505) (lf 3326231)) (node (node (lf 106113677910173) (lf 125358687682646) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244511) (lf 15772475619) (lf 3227975))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 13221798021) (lf 13221798021)) (lf 11879653543) (lf 1630279) (lf 15906676941)) (node (node (lf 1812127763) (lf 13087604776) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 6107619411) (lf 70927023726687)) (node (node (lf 50031738724379) (lf 589891) (lf 50031738724379) (lf 50031738724379)) (lf 12953395353) (lf 1794203) (lf 3277089)) (node (lf 87650737709102135901454371) (lf 106115691405495) (lf 61029808365607) (lf 3539285))) (node (node (node (lf 40133852209157) (lf 15301640199) (lf 40133852209157) (lf 40133852209157)) (lf 129205167022243) (lf 99135754527523827993837576) (lf 9372022478413690945710)) (node (node (lf 5704458261) (lf 11543314476) (lf 5704458261) (lf 5704458261)) (lf 12953460909) (lf 14564368581) (lf 70927023808577)) (node (node (lf 88521223397517) (lf 17046683715) (lf 88521223397517) (lf 88521223397517)) (lf 105015911211163) (lf 1679517) (lf 3359023)) (node (lf 24741763391493) (lf 7084410014100092207262) (lf 66527500755045) (lf 3391845))) (node (node (node (lf 95117487743109) (lf 10201137176) (lf 95117487743109) (lf 95117487743109)) (lf 103915728511147) (lf 1053962173398220994) (lf 2023635)) (node (node (lf 30238650343447) (lf 13893025846) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 9076798002144061472918) (lf 3514795)) (node (node (lf 12819095707) (lf 1835215) (lf 12819095707) (lf 12819095707)) (lf 4094009373) (lf 8265145767599913156766) (lf 3522871)) (node (lf 1026915284316102818) (lf 12953575613) (lf 16712016101) (lf 3244399)))) (node (node (node (node (lf 873787397950718084) (lf 3342721) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 55531042086981) (lf 1639370194860736556)) (node (node (lf 1140957193) (lf 116558702215196) (lf 1140957193) (lf 1140957193)) (lf 91277957943850287122169894) (lf 1827023) (lf 1693423836756508760)) (node (node (lf 10330573015638421454868) (lf 139650460008506) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12282388647) (lf 136904298930389) (lf 3490073)) (node (node (lf 123705863938201) (lf 15302656100) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956087) (lf 13134568226422340206660) (lf 3408201))) (node (node (node (lf 188423) (lf 589831) (lf 188423) (lf 188423)) (lf 1400875) (lf 98531217821735768159698950) (lf 69826438324327)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 14430134419) (lf 69826438225983)) (node (node (lf 10404369013426501148690) (lf 14227767363) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105565331456152) (lf 15101288661) (lf 3309863)) (node (lf 11476983971) (lf 106115691372719) (lf 13208337187768711561254) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 16643981319) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064422562) (lf 630851) (lf 130857723297968)) (node (node (lf 5704425477) (lf 117659287601196) (lf 5704425477) (lf 5704425477)) (lf 11879653521) (lf 47834326425623) (lf 3195139)) (node (node (lf 6936696433977169445004) (lf 14227767368) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 846779546229620890) (lf 52232909938719) (lf 3309873)) (node (lf 55528088969221) (lf 1581121) (lf 66527500754985) (lf 3539301))) (node (node (node (lf 112711552966797) (lf 117657945423896) (lf 112711552966797) (lf 112711552966797)) (lf 6936768500368374268044) (lf 7315497029) (lf 1728691)) (node (node (lf 47832446984211) (lf 125356540198966) (lf 47832446984211) (lf 47832446984211)) (lf 12550824083) (lf 66526426882133) (lf 3227913)) (node (node (lf 14966841503) (lf 15436734566) (lf 14966841503) (lf 14966841503)) (lf 12953559227) (lf 15101272273) (lf 3277119)) (node (lf 1368103) (lf 106115557105825) (lf 1117020816129425576) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 811075) (lf 8255299691)) (node (node (lf 1187975) (lf 139648178307096) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 1679557) (lf 16712130743)) (node (node (lf 118207768879251) (lf 12482797626) (lf 118207768879251) (lf 118207768879251)) (lf 169328817618964) (lf 66526426865737) (lf 3293455)) (node (node (lf 18143888220177) (lf 117661971955796) (lf 18143888220177) (lf 18143888220177)) (lf 12953559213) (lf 6778806307) (lf 3522881))) (node (node (node (lf 4630585349) (lf 11274616839) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 97926681115943859833552900) (lf 15906726061)) (node (node (lf 5436088337) (lf 136349911810076) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 14027432081) (lf 8523833451)) (node (node (lf 14563877013) (lf 116561118134336) (lf 14563877013) (lf 14563877013)) (lf 9076653868811560468630) (lf 1008925627905638552) (lf 3326235)) (node (node (lf 123708011454609) (lf 136354743648356) (lf 123708011454609) (lf 123708011454609)) (lf 69823216705591) (lf 1062977070778040516) (lf 3244363))) (node (node (node (lf 1368199) (lf 1695879) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 40136939708425) (lf 17114718443)) (node (node (lf 46730922074131) (lf 136350717116456) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 1531272257522516036) (lf 14093884496544365527102)) (node (node (lf 1286173) (lf 1835203) (lf 1286173) (lf 1286173)) (lf 34638576050203) (lf 1843413) (lf 3506473)) (node (lf 1351717) (lf 105015911309487) (lf 9076870068535266394310) (lf 3244383))) (node (node (node (lf 84122371432581) (lf 92369177608216) (lf 84122371432581) (lf 84122371432581)) (lf 59926672416805) (lf 1794253) (lf 1007699)) (node (node (lf 117108525703317) (lf 139649520484396) (lf 117108525703317) (lf 117108525703317)) (lf 483379) (lf 12617996333166656798742) (lf 3293443)) (node (node (lf 2080595991) (lf 16643981384) (lf 2080595991) (lf 2080595991)) (lf 35738222026781) (lf 140202833862875) (lf 3506485)) (node (lf 95119098552483) (lf 70922862583841) (lf 66527500509225) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 1859779) (lf 16040943787)) (node (node (lf 1302663) (lf 102265050841116) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 1695823) (lf 16577781975)) (node (node (lf 118209782210711) (lf 13893058618) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 12691900403601495359512) (lf 3211543)) (node (node (lf 10625473221738958618640) (lf 136353669906516) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1564735) (lf 15504023779) (lf 3227973))) (node (node (node (lf 78582687194285503361908741) (lf 12214255623) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940888539839889416) (lf 1026937276964839618) (lf 1941709)) (node (node (lf 7674638256168252833928) (lf 102265856147496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 5839167571) (lf 1941693)) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (lf 12282306713) (lf 6107586587) (lf 3440927)) (node (node (lf 2885984291) (lf 139654620758136) (lf 2885984291) (lf 2885984291)) (lf 69823216672799) (lf 1062977070777794724) (lf 3391829))) (node (node (node (lf 22541129293829) (lf 14362402902) (lf 22541129293829) (lf 22541129293829)) (lf 129204227498147) (lf 99135754527527676485877828) (lf 140203773485287)) (node (node (lf 46731190542357) (lf 105564659515436) (lf 46731190542357) (lf 46731190542357)) (lf 12953460911) (lf 1531272257522401300) (lf 140204243140798)) (node (node (lf 10478020867438799962132) (lf 15436636262) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 94905178124558541550600218) (lf 1843357) (lf 3440941)) (node (lf 55528357404707) (lf 140200551866527) (lf 9076870068535266164902) (lf 3514795))) (node (node (node (lf 24740957888517) (lf 105563317338136) (lf 24740957888517) (lf 24740957888517)) (lf 90673421184014633310388236) (lf 1794243) (lf 679987)) (node (node (lf 17044108140563) (lf 13087719478) (lf 17044108140563) (lf 17044108140563)) (lf 3691405347) (lf 8191327264458147414166) (lf 3449251)) (node (node (lf 86441664369572614550798358) (lf 14362001487) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362575917) (lf 140202699612375) (lf 3424567)) (node (lf 125905424130181) (lf 11806492703664705601568) (lf 16712016103) (lf 3342701)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 55531042054213) (lf 59930565189677)) (node (node (lf 1695919) (lf 10469572636) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 909391) (lf 206716776947816)) (node (node (lf 18143619768341) (lf 125356808634426) (lf 18143619768341) (lf 18143619768341)) (lf 1396146124410372118) (lf 136904298930391) (lf 3375385)) (node (node (lf 123705863954585) (lf 126458199326806) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956091) (lf 15504007331) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 12886007872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15637749927) (lf 56630687899719) (lf 15906676909)) (node (node (lf 5570256915) (lf 11274879016) (lf 5570256915) (lf 5570256915)) (lf 35737416622121) (lf 5839151123) (lf 70927023726655)) (node (node (lf 32437673615379) (lf 1597512) (lf 32437673615379) (lf 32437673615379)) (lf 16711688361) (lf 14967070931) (lf 3359011)) (node (lf 11208532131) (lf 106115691405487) (lf 61029808136231) (lf 3359063))) (node (node (node (lf 40134925950981) (lf 15301927012) (lf 40134925950981) (lf 40134925950981)) (lf 837765199746654370) (lf 99135754527527676485877768) (lf 16040960233)) (node (node (lf 1946329093) (lf 11543371820) (lf 1946329093) (lf 1946329093)) (lf 11879686289) (lf 972894631594852500) (lf 211114890608704)) (node (node (lf 10805813403) (lf 17047249022) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 1008926177527169180) (lf 3178801)) (node (lf 55528357437477) (lf 9371810785588751483038) (lf 57731273498697) (lf 3424613))) (node (node (node (lf 95118293082253) (lf 10201194520) (lf 95118293082253) (lf 95118293082253)) (lf 103915460059301) (lf 1679437) (lf 2023603)) (node (node (lf 47830836387863) (lf 116560447045686) (lf 47830836387863) (lf 47830836387863)) (lf 12282388643) (lf 9076798001593970114710) (lf 3547567)) (node (node (lf 14966579355) (lf 15301640271) (lf 14966579355) (lf 14966579355)) (lf 11658630518499585654812) (lf 9371954918371161129118) (lf 3359035)) (node (lf 1026913085091496068) (lf 106115691421873) (lf 15638241449) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 10200743943) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 46734412128261) (lf 15906726117)) (node (node (lf 2214731785) (lf 117658213859356) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 1958095) (lf 16712130793)) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12819292327) (lf 123709622493337) (lf 3522841)) (node (node (lf 106113677893777) (lf 15436873830) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956079) (lf 13134568226422340206628) (lf 3457353))) (node (node (node (lf 319495) (lf 1105992) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 963883583311200390) (lf 69826438291503)) (node (node (lf 14161240211) (lf 117659019165736) (lf 14161240211) (lf 14161240211)) (lf 35737416572945) (lf 8043744303020015894674) (lf 14093889002893577404510)) (node (node (lf 102815008792731) (lf 14228676692) (lf 102815008792731) (lf 102815008792731)) (lf 136352328237224) (lf 1843419) (lf 3375401)) (node (lf 15235080355) (lf 106115691372703) (lf 13208364209916567142438) (lf 3539287))) (node (node (node (lf 40134926082057) (lf 16644104312) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 876611) (lf 130857723101360)) (node (node (lf 83418980732527781374738436) (lf 15033794604) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12953460881) (lf 52232641372183) (lf 3219847)) (node (node (lf 2214846491) (lf 14362001480) (lf 2214846491) (lf 2214846491)) (lf 855786745484361882) (lf 69825364418591) (lf 3375413)) (node (lf 3020201989) (lf 35738356260913) (lf 57731273269289) (lf 3359079))) (node (node (node (lf 918820095555379332) (lf 15033630744) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709976289488486564) (lf 5167947789) (lf 135255098540210)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 837769598262853778) (lf 48934106603545) (lf 3162383)) (node (node (lf 1318945) (lf 16643981391) (lf 1318945) (lf 1318945)) (lf 103916399599773) (lf 1013431976446263456) (lf 3350935)) (node (lf 30239321546787) (lf 869299194305052832) (lf 1925227) (lf 3359091))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 1614019) (lf 7449960491)) (node (node (lf 1302673) (lf 92369446043676) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 15906480325) (lf 17114783975)) (node (node (lf 118208171548823) (lf 13087752250) (lf 118208171548823) (lf 118208171548823)) (lf 169328146415636) (lf 48933972287513) (lf 3326223)) (node (node (lf 35736342732825) (lf 15034122324) (lf 35736342732825) (lf 35736342732825)) (lf 12953559197) (lf 7181492323) (lf 3547567))) (node (node (node (lf 2483200005) (lf 11275395112) (lf 2483200005) (lf 2483200005)) (lf 57727112224777) (lf 125908377247941) (lf 1941733)) (node (node (lf 9731940489) (lf 139648446742556) (lf 9731940489) (lf 9731940489)) (lf 16040452267) (lf 15101206673) (lf 8523833435)) (node (node (lf 14563942553) (lf 117660629778496) (lf 14563942553) (lf 14563942553)) (lf 12953510057) (lf 1117015867454554264) (lf 3440925)) (node (node (lf 8265006124671624773784) (lf 139653278580836) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 69823216705583) (lf 1062977070778040484) (lf 3342667))) (node (node (node (lf 1630343) (lf 14227767303) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 48933166964745) (lf 16040943791)) (node (node (lf 1946329107) (lf 139649252048936) (lf 1946329107) (lf 1946329107)) (lf 11879702701) (lf 1531272257522515988) (lf 140203773386943)) (node (node (lf 18143888236565) (lf 15301640259) (lf 18143888236565) (lf 18143888236565)) (lf 94902964506261946789871642) (lf 15101239453) (lf 3522857)) (node (lf 24741763391523) (lf 105015911309471) (lf 9076870068535266394278) (lf 3277151))) (node (node (node (lf 92919001325701) (lf 94568200896536) (lf 92919001325701) (lf 92919001325701)) (lf 59926672416781) (lf 1925325) (lf 1007667)) (node (node (lf 117108257235077) (lf 102266795671606) (lf 117108257235077) (lf 117108257235077)) (lf 417827) (lf 122610110881991) (lf 3326211)) (node (node (lf 4228112407) (lf 17046683720) (lf 4228112407) (lf 4228112407)) (lf 4094124077) (lf 140202833862871) (lf 3522869)) (node (lf 125905424130211) (lf 35738221944865) (lf 15638257893) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 1613893) (lf 15772442795)) (node (node (lf 1433735) (lf 105563585773596) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 663631) (lf 16577781943)) (node (node (lf 6715326495144419672198) (lf 116560715481146) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 123709622509781) (lf 3227927)) (node (node (lf 10625612834976808763408) (lf 139652204838996) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 35738356244535) (lf 15772459235) (lf 3342661))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929608) (lf 954875284410613892) (lf 1941677)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 6107603027) (lf 1933500)) (node (node (lf 32437673631771) (lf 136352327729216) (lf 32437673631771) (lf 32437673631771)) (lf 16711606441) (lf 1827035) (lf 3178785)) (node (lf 2886000675) (lf 96114251527134608856825886) (lf 1892455) (lf 3473749))) (node (node (node (lf 40133315338245) (lf 1835015) (lf 40133315338245) (lf 40133315338245)) (lf 129205167038635) (lf 99135164195684672269221896) (lf 140203773485231)) (node (node (lf 1677893637) (lf 11543273516) (lf 1677893637) (lf 1677893637)) (lf 11879686313) (lf 14564368595) (lf 140203706269886)) (node (node (lf 10478020865789331144716) (lf 16643981379) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 94905178115550791936065562) (lf 1745101) (lf 3457325)) (node (lf 6778298403) (lf 140200551833775) (lf 9076870067985174806694) (lf 3195235))) (node (node (node (lf 42334217805837) (lf 10201096216) (lf 42334217805837) (lf 42334217805837)) (lf 90673421238059478307602444) (lf 1925315) (lf 1666398938913718322)) (node (node (lf 30238247673875) (lf 12214403126) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 9076798002144061571222) (lf 3457285)) (node (node (lf 12819112095) (lf 14362992726) (lf 12819112095) (lf 12819112095)) (lf 4362575901) (lf 140202699612319) (lf 3473719)) (node (lf 125905692565637) (lf 11806492703664705503264) (lf 15638257833) (lf 3162479)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 127005875298467) (lf 46734143692805) (lf 59930162339885)) (node (node (lf 927837191354318982) (lf 10469629980) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 1712335) (lf 206716776947800)) (node (node (lf 18143619751945) (lf 126456320278586) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973036613654) (lf 123709622509721) (lf 3408153)) (node (node (lf 123708011454623) (lf 136353804124246) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211759) (lf 15772442787) (lf 3342663))) (node (node (node (lf 1105927) (lf 1105987) (lf 1105927) (lf 1105927)) (lf 11879653541) (lf 98530627489893313900199942) (lf 15906480301)) (node (node (lf 82814444134824463330082835) (lf 11274936360) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605737) (lf 14430150867) (lf 70927023595583)) (node (node (lf 10404224882845128286226) (lf 647235) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711688345) (lf 14967070875) (lf 3211559)) (node (lf 11476967587) (lf 106115691405471) (lf 13208364209916567371846) (lf 3408215))) (node (node (node (lf 22541666230281) (lf 15435874311) (lf 22541666230281) (lf 22541666230281)) (lf 1053937981860438178) (lf 99135754527527676485861384) (lf 16040927441)) (node (node (lf 46731190509573) (lf 13892943916) (lf 46731190509573) (lf 46731190509573)) (lf 106114751733905) (lf 1761367) (lf 3162371)) (node (node (lf 86322065875085) (lf 647240) (lf 86322065875085) (lf 86322065875085)) (lf 855787295844221082) (lf 1826911) (lf 3244337)) (node (lf 2751766533) (lf 9371810785588483047582) (lf 57731273498665) (lf 3457381))) (node (node (node (lf 112710479126669) (lf 13892780056) (lf 112710479126669) (lf 112710479126669)) (lf 103915728511141) (lf 5436448837) (lf 1859795)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 1777753) (lf 3383707)) (node (node (lf 12819095703) (lf 15302516836) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 15101321433) (lf 3244349)) (node (lf 1026915284114751620) (lf 12953575601) (lf 136904835899561) (lf 3309935)))) (node (node (node (node (lf 872488965) (lf 10201653272) (lf 872488965) (lf 872488965)) (lf 1384489) (lf 55531042021381) (lf 1941739)) (node (node (lf 3288473609) (lf 15033663516) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 1712209) (lf 16712130777)) (node (node (lf 10330573015638421454856) (lf 12885491776) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12819292311) (lf 136903762026649) (lf 3195163)) (node (node (lf 123708011454621) (lf 16644833400) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956063) (lf 13134550210374361710628) (lf 3490121))) (node (node (node (lf 581639) (lf 647175) (lf 581639) (lf 581639)) (lf 32438613270563) (lf 1035941177349128326) (lf 13503516619794991923246)) (node (node (lf 7748434236364146507923) (lf 15033761832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215841098488869093392) (lf 1744981) (lf 14093889002893577404478)) (node (node (lf 102814874558611) (lf 14362001475) (lf 102814874558611) (lf 102814874558611)) (lf 136351657033880) (lf 1794261) (lf 3408169)) (node (lf 12013887651) (lf 140200686117047) (lf 13208364209366475784230) (lf 3227993))) (node (node (node (lf 79790579942186610048679940) (lf 17046683655) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26941055131685) (lf 876635) (lf 130857454665904)) (node (node (lf 86321931657363) (lf 125355869110316) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 12617996333166656897094) (lf 3227907)) (node (node (lf 2214846487) (lf 1835080) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 12913148743045081579550) (lf 3391797)) (node (lf 6778363941) (lf 35738356260897) (lf 66527500738633) (lf 3408231))) (node (node (node (lf 253969) (lf 125354526933016) (lf 253969) (lf 253969)) (lf 8707709976289488486540) (lf 14027432133) (lf 17114800375)) (node (node (lf 84022336846697872777953286) (lf 136351656640566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4093943829) (lf 66526426882121) (lf 3211535)) (node (node (lf 18144022470681) (lf 16644694136) (lf 18144022470681) (lf 18144022470681)) (lf 12685107373) (lf 1859683) (lf 3375425)) (node (lf 56627600613411) (lf 565315) (lf 7449976939) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p1862843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180e2ff86030b35291e0ba85370ae9028622980a1089928ae06985070f630c14394c66d09911c9e35483488de7199c36046ed8cc6199c2cf86dd93a20c0a128c5e50d3505660ec89a480ff0e941894001809a000436e404f80960f1c04b404b848e013a000c04b000201fa0abc62f04f9054e3d18460809f0f141aa401f8de61ca200eca6d0d2d0006128800101d6027c04e804f0132008c0108025003e012400e8a2b0dda225419688ef14ca1d9437987b102a6257c28e8517148e256a0a9ca650ebe1bac3c082c3121220f44ac893502b20d7c1b688d302ae054c0954159907a256449a83e9071a257c0cd838102b204aa161c36114dd054e53f81910e4e025c161824702a5291e523895c8ec30f2c1e6809682af0df453f80df00360794125815706b51c7e2b386890d99054e09f81530e3d055e09e81570ec2025a0acca7f02b20d5c09e8096950f15344284a8384960d6a38fc71f003529f6367898294770e041ab47d585e60f1e09e83c706ad1d86161827a876f0ed41db472786ae0d6c0b78a7c8ddb0dbc3764251809e0ce44b2415981be006c17c825106aa05641ae471f83ca09ea376c14b0e4e1bb43b0830a8003013400086dd809e22d2072c0e5025504de431854d10f90006000804b00ff013c439400194762a0c02781370eca1bcc3d88001151204dc3b286f30f6200043ea80eb009e01244ad889501ca2a1c09540038a9a261a000c7d5009601fc01080250006000452381010e1a1b7438f81390a5a132a544c95b0a3a257a543c19b12bd2a161e083c3012d2a0e02789650096013c540c33910e529d63fe84c8826f1f54025807f00460084001800106160c1c1b082e314ea04da53fc2fb05f2006a53ec2a5012d1f56026804f0faa22d253dc9c10d2929e631783850d5d294e2c685a494831a544e08a64947f0fc451eca2d0615287e33f86a28fab013c02587d510e51f5e1678a3e8fab2904026804f00460084012836f14a61f544b2830b0ec61bc43eb8a1f14c628f23eaca530ba229041b7809d009e008c0108025003e17dc2f889610faa258a529c04f107a2564520836f013e027404c802300420ce44b28a530616234c3af86eb0f020fc4369895f12ce18bc16786f70cb615ac325809694ef1a1c527c6490d951f562c0859f149e1f5253aca3901fd29ce3eb869514e31bc44044a6f871e0fa2536c9d507e129ae1c7891288831a04341844094d319c42d34a6793f60c1a532c2e3060d298e2c085d30b3d29861df868b0d95297e4e8859e876f0edc04b4a5d8fae1fec3d74a5b853e05bc04b4a598596025a52bc6f10ec51cae37a872a8e9f1fec3a749bd937a1f4a164c2c9012d295640987d294a702740118021003e0dcc1858a518ec2293e376872702a1293631385a6949718bc3574a49834604aa523c4fb148b12b42644a438d1213ba520c04b009e28ec4394a3f8c5e198251ec5ef12c528ee0278a2a94731c3451bc8110e3d28d63b088070e9928ce2668a270d3128c64018698945f18d43574a2986de28a41808a2d937e1e02515c333123d28a61b783e8944f2724401493d927a006a512c339066624ba511c84912d6025a510c74d100e1f52483c9071066006a50fc8b50bea258250ec56714371a243644a1985b2197a50bc6270cb5285634085e90d451dfe1c7877e9427189c3574a1193b21cf2507c5970cf928360ba81429417046c3b4c769102e1c52504c08308c21bfc40887a2940f1a042f686a2940b17cc3514a03896e13c23b9c6f50ee5205640b8814900b201c4024a018fba20023b6c8070ed927fe10285b893fb074446949fb8dea1d9a4fcc4b709d527de3af89f590261c5a3fec9e30ec91be627d895c8cdf1ff433740638106018c37e880f0df127ce2dc866b06291c1e3cb86e981061ba438349f183a20c0a4f7c1df060527b63b386990dea20324f5c5f313cd27a620784c893cf18ac2d349e583b20c0a4f1c6f30f61278627b8515098e12b44ae425b850609fc0db825a93bf14ec2a1847293bb276440049db8b020754102859d0b721f443eec8170fb91dfe15b820507d20c443bf89d9902e1da24ebc3ed13ab20144e9c8070f051b8600380830db6204437f46df800e1b8436f49d18ec6273e3fd87d6939b0b8c18247858dea1e1237bc93512b21bdc32289c712bd272e1df83c90715272640987ac938f14f42a484728def256449a86c90ce219fc343896512c61bdc2e885d30bb6258445a86270b4e169432d865903da11fc16d842f0a8a12a237bc6f712bd26ee043808907a51bde4ac89350dee187c31689ba9373106c4d9c00708c21b7c3ff87a48def1bdc4dc86cf12b224d4357854d0a7a152423989b306a20e2a37bc6c90d0e258c34588ef0d12257433f89650d9e0e3441e895907860f041dc80971212271c175869910021bdc3b483110626081407b88b5066621ca4e3c4f7135e129c0d2857c938b1bb43b049c3894e0b6c32f49b98c5e26e24dec813100526ee29e847293731b2433f89650d0e258c4dc868b11de1a2417189bb137a270640189bf90261d7a4dec95f0d5e0e241af8545112a256c06c83049377257434c89af09f615144ad49b98ba2176c32d82cf116926de04182bf0dfa203c3aa49b586fa0d4c13f49b38c8a184433886c89363174c2f08963042a22d2237c46f003526be4c884ff12bd) (q (ReplayFast.packedGroup 6 0x1fa4d8c5df1361083601e820c81ff00ec07f420b807a082a2c5c4050b15190624a864088470ffc211463f892a18fa2afc4930abd15862498560884b0ffc212442187fe1082030c03900c1017e01c805e887700fc21d4439807e10e221bc03f086d128624784a0820700ec081410180760402368c3c90da111062048440885f101c2174069808201a2254c497095104460218110821f010c087421d808a087210dc04504352ce659c89868aeb126c2ba44bd881612f2216c407085910c620384308ae7126c2b9443d881210f2329c49d0ca510fe204843e962f0a9c58b4a478936291a5bcc5810b712dde25680f709c11c0e38180828353001c0d4870c8e271c4c3be87f88da31a2c3684b7585d20b9c0eb86de96e708ec3934b7181ee244236dc6db000d296e102822c901320244e785a28eeb205c3ba40a98152296a5b7c66b0b392db62b286cc8fe3179434c466f902e19ba163c2d5058e025a3d1c24b06a91186230863f0f4620443f84b6b902a20023acc7590fea1cca409c7670d311eb629786cc8ecf2034401878710261d9c3d68a5794ae0c125b4c489091609fa3afc5090ebd2d9e021804510c21a2c1924b658c9619725b1c10909d920ce486883296c319dc3084b5f85e60df45ad4b5d85e62d6e127835496b319143654b5790ca076443f4b558902122432e475f81a61d7c4098b5390061a5a5a8c40f169f18ac2d64b338c12182c5a786ca86f3177c34c413d86f204f45994b4f8cea0d525a6c3b90d9d2d2e2ae8559141104f61dc8379059a2a3409e835906ae19d417c8b170d952d26324865a96872d0c0414b478a0a257a5a2c5df11692d0e37e880f0e5d2d0631581eb0b591c2e32686ca8ce7041c2b484ec89e7126c24b857c89db13b433984f2875f0ebc38580828e071fd438144dd89ba16ea59fc50910f92cf60ec88de96770b8c55b4b3989f62642299c53306ad2cde03a815a966b0ddc599c3b907f92cc632286210cb92cbe17185e103b22b92513c4ad09f6289c34b4b2d860e2cae3a1822a898719a4261859e965312b426343bd8a6214bc27543bb877a0eec04b4b2783be07444604b2585c627c2591cb230bca17644614b23916a176c4b14b21904e179441e42c985ae0b221e7c3cf07a2025a58fc7b510012c7624e84970cbd2c6e25684e29633163458748339066025a58bc60d04ad2c560f685a696270794125827a8daf203c36b80068f1b1ffc3c64b1185120c4237dc7ff0df5289e51384c4961f1a1c32485c4961b1a1c2ca867c954b102c357853115492c2e27884f3097215d2584c7dd0e792c1e18287fd098d2c16245807c96071a5c40188130f5a036452b8ab28f4f1e9c2304119860a27dc08c4add8b02175c5578add0b392c060908aff93ee0c1257ec2e506c20c1257dc2e306292be61b4830493af275c34b4af781a6048257ac4ad09f210542648a5d0b352bce2c3858913652bc633284c695df03cc07786e095db07645324aeb882a259a56dc41515b51d7e3af87ad15d30c1c52bc66d098d1d0e52b8742900f03dc18942d1886a16ea162c2d1058a025a38cc8070e311c7640681210deb1bd438e46ff8dfe020a180c2e503b20c04573c9f70241094615b825095cb2aac34c4ae385d60e3c4068773156d29c653887428de31bc43a14ae1820a02fa536c9dd0d3128c62568699144e131a3e9c7d304611d06403874093a7179c2d3425194da09423e9c9d30e811bae3e986eb14612b7e1b28ade8f4b1e942304adf830e0fb23e9c7ad0fa62b5a4fac9f50f592b7652a873e95b716042cd4ad9821213c256bc59f0cd2132256ac41514892b4e20a84cc95a3103c2664acf8a0e01740904acd8bd6169a565c0d309912b2652f8a88958f1414562c5d90d312ace55986969587077c4d34ac183a608c255fc36307d52af603d82828e371f3438d49c78b1e271a55dc36715710a061bf824f05012ae617289f0952f16342f58a96956f08141884ab58ba2166c2d1858103be076447085f111512ace4e08304956300ec01e8314955f175c102822a955b08142ee822c955727041814aa781a60c2a3dac8170f6907e617983b306ad07ce0f9800d03f12a96244860b08e52a7e29981428ef7020c1d8870b8e061fd43bd40dd800e037436b880f0e152a460f6842b0b51277e54888950bb2228c2ef88a10b1a1794443889f0ba222644498823153e129c55284f70a0a13fc285889b113a218c25b868d13be171c1098aa6954b208c44988991522174444f88950bb2228c2ef88a10b1a2aac45385e5110e2aa444782d90c4e196c32189c6953f2a4444a85d91146177c450858d0bca221c44f85d11132224c4118a9f111e2a9455488a71557192434385c5087a159c3644aa98da61a5a552c8991126208c27b850509fe142c44d889d10c612dc3468aa505b60b2c553c0970ad2041c2774aa58cbe277e32189de953f2a4444a85df1142179444385d1153d2a8e3228a989543189c4504a9f85b2189c3304a9d8c86164c2e24a9b8ac612e42754a998c3e196254bc1e70b4d2a5630e8a938b1e1692073c0e709a92a4634c889f151e151444d4a8f8a0a2252546c2dd059a025a545c5671132224c3648645138d1e86253857c8db31b643d0846095130b941b0830294ff16042ce4a6f86260c4407d8209040e1b820d4c8110db5069e0d380870351) (ReplayFast.packedGroup 6 0x16da5adc9f103a21d8c3788aac87070b4c1c183fc83a701742ee8205155a2d6c18a822f03a60ae45774c358d02172c2e28c338556086a4fac6830a2a1a8a3d3c4c913ea0472392c34b01660d241a5860102721c943d34c31819a061c5674c2f8e121dc2522c4fd148930b637e87ae965313f45944c2b825e05fc0a64c298c721962613c38d0d9d309625884c89847160c5d54b6b96d61b020aec39302ba0fb2610c297051a08aa0aec15d06950e8e17580f30745307e32286c8983b0ad41ce83ea98371a3c2ca82170b8d30660e486da982f0bac55b475b8eb60b0260ac85f12a62822609c2bd03160fc2608c50b12b5303e0b2834a981b017422a4c0b956220b2560c0511581071e0e381fd04552dee1888b7b062530260c586e481db03b408f4c0780a2076c1184c05846206ac1174c038836186a076c0ed045d0e8e1d183128ff725ac3fd4b958c4e2e52600c2b904612ffe3168b9097fb015c0c28120972b25dc3168019001e2e525fdc62711bd2fe61728b8e97ef0e343654bf5875a0eac37f4bf386be0e1455381d111952fc617382e903ae1b7c5da4bef80ae062c0904bed8456008c1174abf872a2afa5f5c03b0072047a23bc4770999208e205840d0cf9108e3d386d90dce1e24178882308451cde36d873697d32f742af4be788060ffc2644be583060e4c1f64be3856a0e441f54be18db61f0c2af4bdf830605a408d4bdd895e131a5edc0d315f92f660b081630d812f5e24a84930d792f5645c8bd4977b0d845de4bd5801e006400b879c979b034c0ec8bcc97a7174433047fb801e1fea56fc39515bd09be2cf87db0fb227ec4f183070cda2b2a05bc1d1154e1d8c3a78765173209bc135806f00da02da076c1fb01d60c9205bc0d305ca08fc11e82410f4a1e9c36f86e9096204c407680b697a3233419588c89723248c5c84bcf925214544934bcd8a0e2b5a5e5caa713ee2b3a5decafd072a2ef25c2c00f17092f2633f868512012cf60e88b3c978f128c3304bc58eca278c5654bc3807600e408e4bc1954e2efe3a18230977b28b41f6410d821a13c25ddc78b108a10dc18385b717731c043b14bb783a228fa5dac39d073e1b925d9c5810bae16725d8c4530b3e29543cd4baf8a2a24a25d6c7af139e167a5cbc62f172d2eae0ea859c9753061c44f47cf91e6006400780170f9d2e9e3da8714821b04342ba84ea974b264c0ea88da974716342f485a6974310542cf44398dca1e2c21c4b9f840a175c2c085ba95af178c20a8ad6970f003c5c34b7f801e2dfa5cec8d1060d2e6e46d871f11b92e6615c806b04dd2e5e46b862d1717003c5c54b95802e1eea5c9c4b1098d2e4600c8017001e1f325c7c0d306092e3631286108e97001c3a582429717005c00c8794957f0adc55f4b89874a0bac03f8b7b06212e1e00c8017120d2e1600c80170f7d2e0e503898a8ff700643fd4b7b84022dea5c0c80716ee0e342ab86cc92a30e844a84b7f8032005c3f04b7d847a1b825bdc1fd15dd2d6e0fe81c704591c1e248870708752bce340868313292b862f4858d090f16a42d38487085d25560ea823092a30bac1008310929b1a1c32685c49293266c2f088be84f70df403a827a928b250c4b8884f0dc125062538660927b19342c98610926b0bec5ad8016923b1fbc28187c891db0b8c407830511a326fc3b548b390fa142c4af489389da13bc346843e90e3163c33e484985e60f241ae446d85f60be423640e181c22b82422c2e705d21b7a41cc2f307920d52415c67506ad208e2c2866e902f0be41ad4811910e0764450480f85c60c4a3ffc2e3062117262e486710b991fee00b87f483eb09fc13d86210c56006400781f4809f0df4027436385d60d8a00dc85100351fbe40f87ee8fc321743f047cf905e1f3a3e6c8350f991fd6424893c8f9321343e447c190b21f023dfc8230f7d1eee42a87ba8f3f21843cf479d904e1e723cac82b0f291df641e877c88e721142394409808e1022220c499088110f624c843c887f126421f443b892210ea21cc491087110de24884368877100421d4439880210e221bc401086d11ce41c847280330064239400f801e11ca00bc01708e5006e4a2801a8fdf21c400d47e192a2006a3e7c8ed00351f3648e801a8f93250400d47c1929a006a3dfc89300351eee4a4801a8f3f255400d479d9166006a3cac8d100351df649a801a88db11b400d44098812006a205c40b0035101e203801a881b103400d46e78efa1b9a392c77d0e49020e3e48082800f1f2400347938f921e52371c7f50dc51e463ff87be8e731ffc39c470f8ffe1c3a3c5c7ff0f25162e408858a82a720440a946db90221b6a3c3c8110f151bbe40786ee8ea7203c3f74751901e1f023a3c80f0f211cd63c387468e5b1e1c3a840b78f9a02da384c7cd0f751c163e6879e805b1fec01647018ff61f8237ec7fb0f390a6e40b829a8367205c0d9458b8f9e162a14dc753053506ce39a81b282db1cb40b640b78e1202da041c70501051bbe37e80828dcb1c04041402d8dde00b2003c6e5000d1b8e37180068dcf1b9c003413d96f604f2577c03b15dd013e179804e88c312542304a31880a2bca3bfc4fb14610d8e1b1877e93b7175c4ed40638072018a5bbc4fd16ed2bde2848af6938f10344e34b7b85a62cd2140c625050129fe2e98a7e80970bcc025407f85d6))) (q (q (ReplayFast.packedGroup 6 0x1354242843082e302ec0b84ced873a18f435f4ceb88e21552522c40f148933a620f806287830f0432586ca99cf127424d86c899cb18243294ce390fa261c670c4fd132105c60b8811099bf033c029812099bb003410e426f8a0e178c1374b8581b2032c43c489991322e125b5caa907362daa154c97f0c5a187c5bf41c3854a0aa40e14cdb86d60d2a66cc473002e006420584090f92159c34484f509d6145c08742fd80320bf266ac1d1115533361718ae485fb005c007847305fa208a664c0d90efd327664e8314990b076417480c3060d319e26486690b351ec63d88912978b0424348851314051ec63d8890319922f14199886a978b319c5158919190a2f1434c46518d0e1942642ca2b199a2462633ca2b123232144358c67178b14245e24c858f62240c1998cc898cf1ec448188031392032c66a81df039e078c465838518ce243c4868831120a242c2a4853d098e13345c384b1095e106c6424cd5901a200c4fd89c906160c1c66a866d098e243a664ccc9115929c61158a710d3133265158919121233240ec85e101b2105428286ea99af19145304cd586be0dcc63388ca99a31b5c3c484208ca319441e086ca99971e0c40286969987027c3bd47b1945624644848ccb0f6228ac48c89090bbe0dbc661880d13f60c2c06c8cc88f6328ac48c890919a233241b78ac701b21054282880d100627ec4e487b099a70a3414485b899a3242448b891303b222b40ef88cb19a228ac48c8cd3145624645e285df0d2a200c4e4836f01b21054394c7291565334e2828bc499a328ac48c86d3123617bc31782cf1691333e33585e103b22aac34a4ccd8bbe2422665c5051993243c2a28912998f031c1824cc5860619ac2cf4cc394561a6448c4cc1839e1b7a65fc62f071532f62f38a52833b07642d14193833a064a65dc6430b26171a65cc2cf157932de1af86ae996b0d7c50941938326025a659c61f0d5d2c662f38b189963192434386c902f61b2a657c5db0d2932b655b82050cd616e2655ca7f195326f434c4ca790022b1a652ca010b79328e171830299430b3c32d4c9f840207f43704c9d8446047264dc0f70a0210d464d84e30cda19a418a8c3d0b75326e3de87b90ee61c0418a866b0b75326633f85ed0b99293e2b384eb09da12ec08781770d9917363248a4f161e17342ca82a90435325e33684e2992b14443418c53140605e42978574992703dc21a8b1a992330ec18a4c8f8ace14542764c8d840a2ab422285ba99171f742de4c5d8aae3172644c0cb030e2b9e573830a990f1bfc37286db108a030c1824b6f96de0c0a137c41504dd29d653a830a990b17f44d94c838be2173207fc0af01fd318e4df830a842f0bd434782170649164663184e4890f16442434a2b9456244a505ca0b101d02e627884eb02f202e40874ba38b1a119c3118ba318e731cc2d24c81895a137a63fc44d0b6e1f743cc4c7d8092115263dc0eb09d931e633485b698ef164c33e4bcb81a62f2a150c6610cb20a843294bb383b22eca5bdc66d16f531ce019842e97e717542c08bf298e310d42db478f8dce1e3a4f2c2e313c93166357861f18b12fce3db87b914aa1bf4380859f08a6088c2dd4bcd862a1da408e4ab5895a131c26f89c90f6d28ae2a2890f14560cdc19a832b10d622b447380d305c62fcc3b287630e36278c4e78ab506be0e1446589090a0e01745e6811d16b6245407b89171222316e2f489f4956b28ac2a2890f066e21ac19a88ad0656239c5f98763139e1d944f180d3121a1abc62d8613122a152429e8b29170e24443128ab513e92fce0698bf315da316c48a4c6f8a9a223262fc0d311d9297652e84c4956b31c455a4a2b945624342a4853d18bd28ae5158bc58a8a243a515cc6f122a240c5e286af145631ca137c0d304dd28ae63b85810ba20d7c0ec8909082a167c3ed87d913f6278c515830310d60b8c19888e698ef17e44564bc5922a1abc48489f5122212b41af8415178a21ac19c8521066222b435188e70bc6076434086ed05c6245c181858118eb19bc3ae4bc589f210542568bc5111a03340c38a450f661bd4618811b115a03dc19788e6978b0d7c1c488cb03be2f12639c5ed122d31c620a890898df1514637890e988f03dc0698c4698df24344e384bf0be631b62d385a518d700cc6344bc5978a2a9a634c485085d319e357862518b131962708ba702353166486853f18b130be21a8c2e98c71c243f14c618f060fa262dc6af0a7a316a62fc61f170d317661b86c898b724343118633170d1f4e3e983f098b3153c5c34a4d8bea293262bc31506221b8c0b38711020131563fe830498a71a0c28889f885570aa415586ca94b30a8c52c4c51819e00940908717137e2724183802b159531060f18306804b008c0128c408f470be43d14c4f85f604fc1ab4c4d81b2312252cc1bb04ad0b6e16d8a5898971a8c2f6843e98930dbc623c39b11d93116171839b0625310e4df89c9145509be0ec826f0cd619a4620ca75060d09be0ec826e94f729ec1824c3f840a2adc2de8c3d8e021dba57cc0cb15f1308e33386be8f4b185461144b5896612d44d9455b84a6070a07ac7a50ab61b92078c0f501e21b8261dc2ed05de1b6a617c5dd187619ac3348ab7185e137a61dc2050b761f943f187730e122adc33684de98730f243458b588c9f193c3654c378c72) (ReplayFast.packedGroup 6 0x25ac2568a5c83f30054234809308d6118c0ef8a7f12e61f6c2a689fb1132050c1b981f90b47328c47944d9893212740ea84d912f632e42e785ed0ba21a344ac897f12de13fc4b98699100629542d18545082a25aa26cca2109b2248c6a787db12b225cc56d854512d513662eb858103aa1264234809309362d344bf8a7f0fa225cc4ec87dd0a9a050c1ab81f9071a23cc1028c61062e16ec27b80eb09b213b44b74b4d893a126c5a68983065623cc1028bb313b61f4435a89d90ffd351e3098d47117207546a58cb912f635343ed8a550e6a200c6a98b1d055e32bc4bf832b155e23ca6a9c0950116125c24e82df0cbd35365d988b89a9722e40ea86131a9625ec6a6897f12b22ecc6a8c1d50fb61cd46a78923065623cc556805d066e21da6a7c72d03aa0adc1b6826a94430d7c1bd8923176628846a24d4d917229fc52a8803195d352e2e881d50bda25644bf8695100629542d1841512d615144b94d479a8e25ec6a4c5ef1971351e3098d490ba217e46a3897e9a93184c24b849d1432248c6a4897f163a0cbc15788f303be0db46518a3504d5352630985d31a8f1a544018a5503be29fa6a2c2b703a209aa6a1c96b0a0a25626a0c1d9176634fe4e88a889a7b076436e8bb29a77154c2a080189a73009424e849b0d92260a69bc51b173934d628a843c9a67059c08d4bbb9312034c43f4b13858e18c413f4a2d945a2732555c1d9134526f645d89890bc2263240bc9f7023511b652a8bb284f719ac188424b8b0208c4603805717762ed20d4c39b035107d626487fd15d906a65578a11167503fe06d80c9035203fa0f2c69505c62aaa0e1c9bd14c505ce17c824b06fa0d541ad81730386004c006846d058e07940fa427985c6201a0e1c24b00260034236837d05f201ec03a8019076e1d842cb881702e6013c1eb81c3055a09e430841e58496004c006846d06fa0be40f28b1304f601ec00c8597102e070c0b9809683eb09fc31881f4947f032c0c38a3e9a63146421e448989121aba697c3a5062134b629f854f0f9d2a0e06a884488db0df40a0846d150534ae06984c6818b03145c94d298cbe120c32d4d27939e29fa692c1dd1089348e30e86450cb9299e533880c9a4301e41414d1f81061fda68ec5d10cb5346e4e48ae89a3318742d34d1782820d5a305c60b06a9344e2a688f89a231c0c38881029a1b269c1cd88fa9a0f075c0e486de99531a1c2e485c50b2a2984328821a98c316046548baa96872d0c0c647698ed20c4a3a0c74118c125561c686cc88631bcc55b410f8bc6255205cc4b713f202e40bc84310016043a682c1d90b020b8c10283150ed61dbc52a86f10e023236646859e99ef175c67b4cf985762bba67bc581040a2bb45dc85ba99a3093c31086430c212e7601286a2888311045ce455b8b2e156a65ec045008e172265cc499093a1722211c3ff084502de1b980b6991b17746464b5b85c62d6a64fc3ff19f11646280859096f700f464f440388062dea078c03b01e103d624980f49697124c5a54c938a0233da644c3ff19a1173634385cc890f00342434c8386de322225ac403096930564c08c14821b1a440864c4b89f2324a5e4c63119712e760238c4a95f30b9457c4adb8baa2b6a56cc69115b1274e2c689d297171a046414b878bda287a2adc2f90ab51c1e01f870681c312ec0704b7f8c4e32f25bbc62f17f525362c9894c95d7235c5c54a45921a2e1a4f5c97f16fd11060238440887f011c21f491994562462302c671054a0ab430840739306003c03940258cfe34344c7802501a619fc3028d0d131e1a0c4cc802517921a044d584fd05c60c1c3ae87b51926259a3d3c2e301a62e7418a4605804a19fc686898f0d06266434089ab179218146838981118e1e9c2fb89ea8c0b009433f8d0d131e2f240e2868313321a044d589810ce218143d3840f0b5227ae57589a68f4f034c17184fd01ee12b43d38acb00461eac3d989d90f6a1bd4403831516ee324c08d820902d602740314605804a19fc686898f01a62f2417181c50d06266407b8681135619c410281d9062a269c3b585a913922912012c67f0ce234444638025038a07640e889a713d62392012c67f0d0226ac68888c7004a17744b340258cfe1a044d58bc91a22231c1028d0d131e0b8c3418999095a260442f89531a2e3414181875d0ec627643ee86f1156e0c54116828b01fa03ec04f86e50dd21fe430285890b0e1b7c32080210b7a136401246058fba19bc2dc86050c81341633f888506be344c6824d178cfe1a044d58bc91a22231c102888504561cfc4df8d05179219fc17183031a2b0d7c689c36d14962392688c67f0672221252ec4150d5e184c52e8ada9a1f093c1ad4d0d8cfe15144d04d0b8c4a1aba684c38f07d91d0e3a18aae98330c1418180d51831341e4b38aff840a2bfa682c3371261340e20c81e30b3d2bfe2ee8c9a84e314040aacaff023501ce4c18019002e1e7a017c073001600bc13a827106ae02b40aa81428aeb05ec29a857498f31ed43ee8c7909c5340620a84c899ff188c3574cfd8afe19a44f485a8887b011c21e4cfb8cf613aa168c5d50b020b4267cc413083226ca67bc5810baa10546498cf30b3d33963308ce50cbd33d61e486ca99d7119c6754cf38e121f622c8c43501ee16442db4cf189ce1b22677c6cb0d9213560bd85728863)) (q (ReplayFast.packedGroup 6 0x234a510ca2f11a5047e0b3811e943309bc4af44998a0e12624fcc5f3173927de46c889b13cf0e2451749c78ace1c7c18f84ec930710f458c497f925225ee19588f892ef25dc45a85d5118525de2f185d712c525ce26985ad0b4a06e433c858f002e11cc007882292df0174580496b94ee192418e85c8817312dc05c84f08cef2c9c59e88a889a319dc26885aa83d707ac2c689e68117022c69d495981162c4a164c08b059105ce04581729273022c66c42fd81160bf20c9c08b03250b6e04582da801f022c00740178116005a162c08b0589006604580188777022c1dd40a9811602a21e7c08b079d1d860458760926b022c542413d811604f2163c08b058d248e0458b0a921b022c55248f381162a3246bc08b138d013e045804e876f022c1db40978116025a45cc54d134121de52384ee9083022c2998017001e11cc411480989121abc2a6853d1132189444447d981162d7449a800f10451f461b7878b8a9a22923a6c50712bd1d162838d2a8dc3164c66846dd8a8a267a34ec35f060516764ae898504de264a279c32b11f912d605981391472040a24ec5f313e9126e2a8853f0a9e22621fdc4bb07f5125e1ca849689331054565449786c20fb2246c38f07d511ae3c5843688c703dc62f426b886a137a10dc1ab0dc106a6541830a812704744fb8aec8117125c24e808b012609ac4bb8463124611ac43b8339066222e4479821b03b225ec32c865d0d3a0abc67381a9130511ae13589770126022c49c8841091a125c24e86590cba17442fc85ed055e22e44bd89590b020174235896f086a14040ec82310e7a1cfc3a287b50fba26fc52a87050b7616dc6428bb30b3e340c22a820303fe1b7c2ff8479096a327c3f984df0ab21902235c09312b217e445c826b12ee126424d8c5304de25aa231c26b12ee024c24c849b06560cd419b88f3043622e443b897b12b22bfc137846288d312b45f984de8437024c2f6821a88c725bc629896a85bf03ac272426b8126127424b808b0be6196205dcb75154d02560e8830a8127024c0458497093a1962049c97f017625cc24b808b093a197415785d108d211ac231809304d6260c3698695101a1e142a2896b0a9a2264357835f07e205f458184f709e5024e24b808b093a197415783db08d211ac23188f305be024c3698695101a1e141f5835f0a9a22641b88a4b11ad024e0458469012a024c235849b08c612744c18a1d0d9e15144b783d312d61abc1c0874c80c3018437d86e488070adc55742df8936127416f43fb827e313c18f80be838f081418b40bb8116125c24e8923017622e416c865c828707a469040bb924617444bf808b08d211ac24b8463093a02ec47989730cba0abc16988d70a9a167444c89830a8a25ac0a186991002203440189d90dea1cd44e483fb038e21dc28b8cc912dd071e0e389391082123456080cd018a2ff426386db17ea100a1fdc49b092e15f41fd86ae828713dc28481428b3b125c045849d0cba126c36783f50d5d16561758d2e8177248c05d88770b3a16544b9459d8932126c27b85030a1216722cac4970116127432e82d311ae02ec43b85d108d211ac2318699101a200c4fd89c90a9a22642a2896b019a074457440bb8ba225cc05d84f70d3220344fd84970116127432e82d311ae11a42358463157607e652281c186f61aba045c6270382022c0fc89770c5e235c0ea897f12ee25cc2e886130a8a25ac4ac835d8a0a1054404869884c31a2452741c1811625fc0fc8627038225dc2f08613092e127432f82af05a6235c0ea835d12f629fc52a88030d3209844b9435d92ee178465c81fb12e629c4130c5451a8507060fc862f043e354a0a1c8770177068c279408b88d211ac5ca81f90382184c31788d7011617442f6895904c21a144bd81d50d26087c5d987db0f0a27ec39a8abb123202ec1c683b312460adc1b6823107d201740be897310ee148427940bb85e611a404a809306aa0d741c081430176005410e832484c317b4479895912f6235c0ea8bb305c62b7469e82611aa10b7e1c6839b14f9022e46b81d5043e184c04a808b092e127432f82af05be0cac479821b15ba25ea10dc499012a127434085c51972165410d46d183b208b20fcc62f03f1168e4f68af88b3b25bc4b5869113f10966057831483f322e40fc823504662c7212bc2e307360c420fcc8d71a9225ec309846908d62e540fc890d04b2095c49144d99a4e1d8a135c68b19cd095e2c081df04ae34fc2ce42599a9225ec3098497093a28642e8890d0b020b940ef83670dba16720fcc61303be1604234846b092e118c24e82570b3a1f644f181f9124628642fc895912fe25cc2a688990a8a25ac06c850515a507e62c081df04ae16743ed89fb06da328c0fc88f284af17544ac41f989361274368832f130625fc2e98a7f0da629ca0e0c61308d20254235849708c6127411d862f172e2e5412c825714b200540df81c11a8e136445c8d4912f607e450c8b1d12460abc13585a312fe174c369898312e628744b785450a9a25ac3a6ccc91131168e2348095012634e419786b107ae25cc1ab854d028509ae11d8613093612741af83510d9e077c4c1826b0da61d344bf89c5065e168a0fcc49b093a17e44bf81f906f60d4449186cf0da6260a0fcc5f912fe25642e8849d03f2248c369898312e628744b784ff0a8a) (ReplayFast.packedGroup 6 0x8640238097033204ac0328409042e05cc0f94071822625c44a1884f117e24a44cf8bf3006224a44cf8071117e1b4c2ed884f128625c40898caf101a1e144fd87350f26227c09480e302e62372038c8bf109e250c4b8811300e22fce48986d3195e200440687750f0a27ec3c9812480e322fc36985db109e250c4b88113195e20343c289fb0e6a1e4c44f812911ba05cc025c37d05e62144027804b078e066403885410aa6006c69780651afa0c7c5af479386de26d43c982e9198d26d660e887707da26d41f8457586da02522adc47b19110646179855a80d30424348843f15b2248c276867b0122021c0c8857502560c9466e806897c70dbc44e4031865a00c25c6c3ed07d6028c1598b4281c7038c06f801a95d32c7c34b40318062303a55fcc751511295e1c48a4a8ea30dfc525452387020fee35784890c3e1504697427f86be0db4129ca4b11b9083620a8bf282bb26fc4e48a56806324a427b8031021226844b88943109e22fc3698aa9101a1e144fd82530d260572018c20d09ee26844b88943109e22fc3698aa9101a1e144fd803104a7227c1b787510f263074574403189ee2684554880d0f0a20043ba88bf0da6213c4b88693022605140928913006205762a8852282531b4c1b682b706a607445c68c1d073e08c4093c09d168500c617986910062094c46e41258d520b941b0849717c605745a1839501460faa018c389024e144c0b9812502520fec018801a84a722fc4d08abf06a6244c1c6838104a609fa2adc55b04fd33fe4518c05886a225259bc03b007e13921e2c36d1a89094e1c08a3b06aa05041298553003101c6008813f166e025a018c691078e09fc1e2803100e1156e19281bb06a907ce18e81f30ab6022a0f9c1f3070233fc04547258c6a0b1c141442986de22221a9c36d056e0faa038c3810012025c392807102b600d40a0842919fe003a13fc32506aa0a8c10e403187020024018815b02820d4c2a9800f19fe07cc31282c704fd2e3615b83f0841b0cb410643e78f622452106c929181e13dc4d089711286213c45f86d30d2e20343c289fb041a261c1f38c1d0aa2227c3a8879315d321dc00e83ed136b0af45da48778302062437247939a0e06a23a8c2e9018e2aca21dc0a316850f9e347836112260bcc6c7420d93421b4c27b83e7041a2c0c44f420d897e1a4c2d78523028a1b4c27b8697101a1e1445f884f128625c4186811309ae257c106825107da125c46e838d0ea2244a106c5e50da61a5c4068785183a202c382873510ee2d0c15e805b014a30141178455041a10ec3c9873a90ef1b4c34b880d0f0a30744fd8801102a0e7c0b18bd90d861bcc3528ab3060618fc0648d070fe50f9e4d0836f113e0d84489836d11ba05cc6c982f306be12fc36984f70d2e200c4e4880d13f61e1445f869312be148c2f284d70212049c43b807507ce1d441c683ef055e18bc14189b5038a056c0608ae88ea30bcc51d8b5f02821cce2a98d2e87cf0d84489836f113e0d7c179836d11ba05cc6c9887701321b4c34b88031392203439a89fb10022054427897102260f9c1ef873302c62f6436186f30cca18e46ca82f302e6364c43b80750d1e29c418381fb01820c940ad83530a82154c697859317191cce3a8818d0d861b0439986650e0630846cac2ff098d364e008800900351d460c687330e5e1c0c3a8855f0d4e2f7435f82ff184110e62488438909700ec01f8b1b109506a60d483029b232dfc2428d8a9b1f14fc2a784cf18ee19f4239800f0032005c2064d8d881213d21fdc2f307f5362e5bf8627085e00cc4e94c0f8662267a53ac1d9082a29d25dbc2b7176d21de10c83c7012d1c960328071006a154c21642198d1e08641e2832485ef0dbc185410b981e1c9205fc2f70976042c43b80be80bf114c050805e9b130e145174d6d801e00646b64d878a921f3a6c2c54d1139360e31b8d389b0310544af4d7d81c635f26bfc551113d35f60cc812a8fb311cc3ec4d6f8c4e35ba215c42b01cd35ee2b886ce9af303644524d77865223fa6bac49f08ad35ce36484e70b8932862f78ca09ae315b43644d6f8bce2dfc32c865b090a02ae05584a89adb005c3f74d6b907624cc4ab896119821b926b4c00f002e00643dd4d6786fe1aba49cc00f1271359600387f69ac723743128d2e9ac3159c28b843f09d9357e2a489ea9abb19646adc0ab0cb535661c686390aae1b3a6abc5f1087d355642e835f06de0db41b088a511c62464317804f05aa01d413f824f1a85354e1df86cc9823142460845cf887a173a6a8c41512c9353e32685930b9d35362a6888a9207240c6a5c36f06c222326a4c361120d351e4928361121d240e4818369111d12d60b284b49a8715042a989ea9a7f153c6974d3b87920bcc1924d39801e005c00c87c89a5f005c00780190035349e24f865c9a4317942f0896099cf003c0f844278856109c23980170032101a66cc0170032003c3e04cb98c922872642c54917ff14f44f54bb38bc625925bac5d1161d2d3600c877c963b0bcc33e469d93f61a7258cc61f17fd2c4e1b7830496170f3c36686cb0ae22b063258096954b259c46389a704de263a546c7fd09312a164c3849913352a0e4c38a7d8a9a226a539c9a10a9a229a52ec89b11b2293e1c486af091218942a087fa8cab1abc32a861f172e14bc3644a399496)))) (q (q (ReplayFast.packedGroup 6 0x278c3c18727069608fc11e851311f2317c23183a313221a0c502895f09ee0b0c0c58aef0e06105c391842d15950b0e1618cdf19f1144e42789710d0a0cbc50288bf09ee0adc5f783e903061c0c39184c7085b12bc258813883d300c403a8253142621f40858ba9085a0e341cd839511f228ac179848903d110b613f80d31336077c18589c50f061d944f183e9056e22fc2fc832f11f2118c4c886830d46257c27b8ad2821705142918913072a1aa443e827f01a6266c0ef830b0ec6273c3b289e30eba1dd408583c7943222fa085c2e51336077c4a18971065e23e462f895f150a105433484af0b42185c085424f971e3494553421b82e621446978b79050201e423741ab8c4a093c13e41419a260bcc0d58a3b0282154c6598aea83d314cc2aa41ab8aa605cc34282f316be28ec0a087d881c326fc68d407580ea267a062c2e916e501d601886d310fa261c0698b3f0d2e1d9c018887d0da62cfc34b880d13f62f6c489880313921bd4400881513b2034c4278943018a1d7c6958b29099a1994257802b00ea23e412b8c4501e62dac0d58be080eb07141b688dd06de227c1af8851109e250c4b8803110fa0bcc1e3804f013201d4392899b039e1b7c3e28bb50d822f7c2af40af813e008c6434035804e203c0578034806300c44d040d58c3e01ca03dc0c918aa1712032ca5f194500d61f583ed0ffe028c144821a8063019419c899f006223e4494806512be01ec4898361006a227c06a85d10bb2177c4ce899b03d60e2c50940358aa200d203dc95f133e24a4369803111f200d4428806500f6154444f80d50ba217642ef899d133616343138a4d15222a5c0e2801b194603844df89af16a5035636982e307361a540f28801101a27643c289fb101e095c1f583ed060a02bc0d582890302028c06a894481c718b413b407b9252019e1b78d7e806b019419c899f006223e4171898712521b4c1cd884f12e201940898b470d2e20044ec880f04ae144c1af836f06da0d8444f88dd122601ec0b980e30036019c0f481ef00f200d45e4842c98f72c542174a47996634ba289c697101a1e141f583ed15660a24051815f01b22d0a070c4b70a260bec0828a4701c131d627689849883163c68c4c258356082a523ca4711252e4e3fe84cc96e703245b94b1381b631022e2c0c9184910c624a84930d8509de30f8d2e80cb00c447c82e3125222fc1cd85c500ca281c4ce8b3b0ed61dbc4df86f10862237452b862f113e0dbc4f2899b140a284c2f9868314d209dc4c8865b12be18e42ee8435187d10c610282b703a201c611585dd12bd01962188929117e267c03286d300e110c62188987125222fc01888f907361714503899d05c62cec3b589bf042e237452b889f01b22c4a10bc36d13e1071e369839b0bb632bc400880d038e1cd410b49dd995e277459d40ab8156196a1ebc54106e6223a1adc0c91725091e3d584c483eb036c20f81f482b7187c3fd413f9496237a06fc43d001901ee1c080df05f604fc627835b049e091c1eb815b00f6150400b4c238c3e2e5a5bcc2fb027e343c00b41ef8a82154c03c81ef0502003a5b9c4b1160d27ce10285db0b7a27cc2198c7a94eb08145bc4a2d840a165234dc289051a308c188453986de036451683ec83b7076c29c46758cea33ea2e2c03109ee171453a851f0a2623e445f8929113e267c4c8895f07361b4c2f2869b1002071c494899f0da613dc34d880d0f0a0e6c5f688dd133a20043ba8b73186714fc69f4b7392520e6c312859319a2190c489861105d60d945b94bf3840a0b424ebc36f13ad29d62e284f7006223e44948987113e0e6c5f985191a622644256895f117e23e44c3836f01b2273453a875d133627640068b3b13392fce45f85c517e6227a607c2bd03120fba5f9c929109e267c36984f70d2e20344a18971017d2fb615b837107d52b8606c89cc8db700ec01e83168b8b15442e2400d8d0217a400643d782de0f5a34fcb23135217744b245c5828a00c40898971109e23e445f8929073610c428c8d310d3e1a844c8895f14ae237415b836d03a2328c3ae8763138a27643788783101e2cec3ff83e901fa26741008b43001a016c087899a89bb295c46e443180620cf20dac5cb0b8a06d461941c78fba276410285db0862071c13d84dc85db105426242178fba27641cd8205156e10c40e38cad05da0bbc0b4863d02021c3438882170db500362c68c350b9600340da8ae0957f18d46b3492386220c4c07d8b7a8a73107c2cf443193b2205421841c3958e10540e14219882a298a10bc703057a2fb206ec30b1a060b9c17480dc806300c44d041f38f36114a094c1df061500c61968030824b0b9455f40318662267c49486d3117e00c403280718d2a17944af40659252267c36988bf109e250c4b8804b901a1e144fd87931afd00c64cf892900e22674018898700962d1c554404b9252267c36988bf0d1e213c4a189710226200440687750f0a27ec39a8793113e049448982f300ca04a446e817301c6012a094c89f070224a44cf86d3117e213c4b8812906a625241c6858d189e19f42a084bc80cb24a44cf86d3117e20343c2894312e2213c4fd8793113e044c4008775024a244c39a806501c6257c0b985e5025223720ccc539097902fe3c289fb0f2501a6406869480cb0e0417983c70d22042405f80691246) (q (ReplayFast.packedGroup 6 0x278606482e90609275e1b780d913f60c143368bb513ae22c40d484ca93af036405f83ff099504b6096835680d302fc034493380de053a3fec18907e106a60d48c5506091fb60c389d68c77061c066811a846f200440689d90f0a27ec62283ed139a2f8465141f583160072093c80d0d2d00e601c812680f728ec25f81f500f617dc59f8627179207b421784a3046e198203dc1f514761ac403d863b13460ce42fc832f10fe27d447d8d0d132603dc4b08c4b0f7a1dcc407463b80f628ec0fa86b10be227d419c832f1326202443f88fb1a1a118a03dca3b03ea20242fc832f13ea01ec50c84150c76141c069863d1726273231ec0d30a0e23dc56a87b313f62f6c5538a2b03be1d44464463b947607d42fc89f5065e286419c880913c224cc23c813781b204da23cc4f9139a1ff456a407b947607d42fc89f5065e0ce4404807b0fda21ca03dc5810baa1054514850701a6310c3b587df0f6e1e6c425847907360b8c6258c5f00ca0c4403d896d127e078c0e782090dbe2bbc6048059160111e642584150baa160447588f7086a2bd45a985b70142113431d863d08f22d2a514c4150baa1604434887b00ca10d427c81df10ce18bc16787d70cb6127c31c8c7e943328ec0fa833910e620243f649e1867221a2499c99515e621ec2f885210d451fb64778c4712b919de0c18a1888730b8c5c7424b89f22b520faca3b097e31b40fa8a3b1182092c06984390eca278c45a85138a0e2b4a21cc80917b62a9c51582430ced092e51d880903ea28ec4328331115614844608a070882230c2c088b512ee10540328b270cee090c515824b110e0e24289424b8d5207d451d833111560b8c2908c4d01b203ac57e875d0cde12ac25688bd0d0613c2121cd670a92189429e8bd483eb28ec25f8c6d048607d44998a2b0496225421c84df91a60e2451c4439947620244b081d9154e1d743ba86a9072a0b941a4834b13f620ec4ab80d3097e0b0c11e818303161ba438187cb0e4610b4092858112c610e450384df0a2a1672125ca3b101207d4121896103b22a9c3ae8775126628ac354839505ca0d241a58763139e1d944f1883b12ae034c0c3812f049628a415a82bd0dd21fb45ab89e1140d2d5e0ec896312ee16046a0859f0c02300a499c243147607d42a68895030e092c270ca3906fe234a125c243147607d44b081d910122a9c3b186f10eca1c6c3ae87b51076034c25f82b705862edc1ce839f0d6e1ad412585af140e13dc28a8bef0b3a10e4640424b873a076441d893312ae034c4b18977180e08c4115824b00ae07fc25684fd01e21382121ca3b101207d406984bf0a0e09bc02e8c6d048628ac1728b01030e33e2121c54d048622841bf867719052d363198aea95570d7c2a68c5a9297153444a46ed802e003c5a641f5947612fc4048c6d16ae14841988a0703ea23bc4b089630736161659d88d113c907d64048cdf10ae25e44a589a3155623f42f1841513ca1bb41cd82e300ca1d743b28763138a19a42c2858313b21dd44f186f1139e1e0c6228257033a08043098d0703ea2382683c415056e043c1f4805b02be2d0c67dc0d90995337e4048cdf07362cec3b589bf13ca273406c8cf98a9a228266fc5dd101223ec0ec84150b02167c3ed89fb061603646a64b57897e28ec6368873147612fc43f8b570bc6105466f87650ec6278c4e7859f0cd216044408a0709ee131266fc80906162e146684c6d8be6189c46b8c6c84871abc244861f0a7a35a20facd6714560d241a5824302ca02cc3a4870f0dbe040427c81f490130d7c1b7836d1011337629e889899a315344314c5b8d5e1224311853d11320dc457540df98b6037a0f9cc4303e5331e57f88fa82c7058c5a14c098306302226fc7bd0f6612b427e84df0ab2331a5f8c78517e1166e0d7820a880b0ffc202859a998f2ca42af40bb81762e3a62ac02b10892fc64fd8c13171e2fc45534be182be00d25efc9a90ba217544d286271792235c58a842f08ce128c1504bc98bea189c46b85a496f31abc29e82a896e719c43084b6b8a2e2d8a5b4c401080a16da5a9c4ad09f209aa59fc8d714992a5e2c085d717552a4625684fb098d2a1622584ca94771ac425f83db00e928660c586fe8fb300ec68847258c561982153c05d0bca08c212dcb6909162d54153825a8ca701744af45a19a26222a289ca4b11510f5e6858d4287470adc0874267854e194a03ac075125107a614a85b88277073c4dc410b86be292c35788cd07ae2c6203ac98700ea00c443e8943109e07a41af810b14ae0dfc317889f1752244c5ed86a9072a0b943ae8765138a27643ba88150e361e0c393834b07d204bc0998131055e04ec45f85f9065e196c47c863908c60c443628991035e157c34187c50d46257c36f84f719bd04ee43e8bdb0eca1c6c0698acf12bd042e43e835f11ba042c44f8ba907160d0c09d839b11f206c619788bf03a22f2c4af413b81a60b0c45f85f9065e23e41718c5f08c627344c8875d138a1a0c4ec87830d460c441f482b309ee257c06989cd0ec6273c3b289e3003e1c6c07980ef05c6213c4a189711602337c02c8aef0e06072c10381b10e4626746c8899b150a105425785a10276099c0a542c3856e074451e83e882170d7c43e80d3109e250c4b881450702042c4898bdb0d520e54172875d0eca27144ec87750e36) (ReplayFast.packedGroup 6 0x1744da850115ce032c44582f301d916d62a288be81db1a1402e89b50a0216d457380cb1142225c44f80ed0992228a4dac05d1326227408788938196318c39f46bb8d620f6c45d898500ea0174280854d1906226a332c39b071a0db40a086b107b6202403a836f100d16ae1cd838d0b56138435d81410f5214041218665100d090e45f82431151199602e8664900f151444f466599060764429894712ea19923d4c54513211aee03d89850a021aea2d5c25d00f616ac45a895b056e2cf42a88a3f112916ae03d85ab0a021aec2a887a9133622fc2f1805d17520af23d4c07b0b5614042a286bb80f61ac41ed88bb108e25a449d805d0cca29f403a45ab84ba261445e8ba5056e28fc2a8889c85bf10d44d442bd83aa16aa076c39d073e0e3421a850100ba178c16f87150e7a1e6422984550826128415e818b01d9128637787a909410b7e1c684350b021ed43ee82d10b6e07ec35d82df06491ff6228895e8fa7257c4c888f915fe26723c5c18701962ef22acc0f713b21ed42ac4665830e032c6418b010242075c33246738c621982332c719108a1e0c4da45b597d62e9c59b45b3830e032c51e83ec8b570adc3e94559992e201a264c51b140d02e628886830171043628884b718a614bc08644518a022642150cb831106341c1504417857a1ff21ebc033080d0a865c186b107b6220c018898d08a2189c46b82a1038a2cfc2d589d3118a103c4d481d111c62afc1eb8919114a0e5435480d915fa1d743b289d9102a278c59d88ff0996263425584ad0ce6265a150cb8308a21ac41ed88830062189c46b84170bea2f2458a842f08ce128c32c85b50541105e5c188830d620f6c018898d0fa234443ae89d908a22314264841711fe2cec6c889a8882f13245c188830d620f6c018898d0fa2344422886650cd2198c4b287630de21d944f1875d102a263420b89971b2226a421f869f0a9a2dac452855701b21b1426584c70b66112c11644178cd21d944f1875d0f6a25f442d84f9018a13142078411082e2dfc4d48b530ab228c2332cb8312ca220c35883db0062114433289970a2e1e2c56c8d91087d1e2e5c1896511061ac41ed8031131a1f4468887630de21d944f18451095604946c889190d3e153455f88a511c6036415b84cb098e112c11846738a2e0424348862715b213bc21f85570bce362c36284a3185119965c188830d620f6c018898d0fa234443b289e3095a13e468784c689932e0c4b288830d620f6c018898d0fa234443b186f10eca278c228897d10b6253c1ca8919157e15344718d91114a0adc4d4869f01b208c4115805500b607fc5da86df09622a141ad445197061ac41ed8883006211444d484c9118a17bc4d2866503be238c31787d71942128c3218bfe8ccb1e2c5c188830d620f6c018898d0fa234443ae89d908a21324462832d11fe3114075839b0ffe07ec3b289e3102a26944b28415135217bc68289970d1a32ec332867319f62292332c85d0956199444985570ac615a436289eb05b618e46944d059706220c35883db0062263426488c5065a23fc4d289650fa211e43398d788f172e0c4c688830d620f6c01887d11a221d944f189a512ca105427b8517132e12b426246739706220c35883db0a9a00c2264cb83099225922dac643190913265c189a511061ac41ed8031131a178c0ec87d1082a3464688876513c61e2c334841519f511465c189a51a3623fc3588b83110626342d785811a0a34d41ed80310fa221744b2843f17be10546928065132e077c33988e305b611443ae8d0f139911465c1898d0c5e1ac41ed888300621f441cd89d90fba20543ff8c4501d613b42ab85b50b6e1b143328d0f139a11443b289e3088e13222dac4ed0c7215e432e44518c5e27343b2870513c611442da86c50cca132a228c5b708a218e46934d3587b600c43e8898d0a2e25944cb8d259a1e11e268dcb83134a2e0c441832d1a0934662cf89d11a2134165c186b107b6220c01888c51a0a23fc1cd87d10b0934165c188830d620f6c018898d118a07642eb85811aaa34443b189cf1a09049635481249a230c2c687c0d90f152e0e6888b831a0f0f6c3588d0e97070f6c3588d11006231b403d83db0d62344c19888f5006226244048d07073601ec4f2875d13b22cec5c14d138a4200c2688c87d00f6151443c4d0f8a8a00c2683c33911751ede2ec85d312c100f601f803d0b751ace3ef87b70b6e1acc6404d059aa2167a66fc68f042a0c9263fc16501661f625ebc66717ad2ede1b780cd030e093c5da806b02a11da64628bb711c511f63b4863a8333133423e8150817b02f40cc4823801e00644114c6182be2f643338312883b107426645eb81b20dbc4e641eb8bd607aa62fc4311042223435481630d81316e1c0837f1111058e1f683eb0146058a01ac2ff006900be232802e86bb177c1ae402f810e00ba537c6db14dd06a61ff81a885870db41614c558d1a35ca623c5d718c12aae55f8aaa82830e040a04bb786da2eda585c68b161528fe1b78a3e87af0e241eb4c338aa2000a53ac5d714e92b760ec8adc980717746824ba38bd22e8a0d5c37f03552c763458b1c8ce7145c339469f843e1a7a5f0c54518652d5e3448d70969719fc3654af58d1634ea385c6870e152b563438d4e947316645bb4a299a6a110250cc54d0a9214f44448b5d1131))) (q (q (ReplayFast.packedGroup 6 0x2fa0b1c52d016a037424c86d3080620044068803102a1e144fd89c914aa0d4c23b818d02c60db426f416389be02d436983eb0862077c15983030de620ec0b1418d816a1b4c2ef8505082a17140c684cd098a0bfc261418d8a9a2244410818c835715240d5854d19b911de05a86d301b20dbc06b830507d60fb44f0851303c6199c0c481810d7e0a346b54353816a1b4c0ec835301ae11dc26fc4df112911de0ec85e10a0a105456b82f78986131206bc0d905ed017e0c08189082a14142ef8265056621dc38386fb089a017c25080d708ed1ade35784890c3e3372359c415144d052640189c9101a1e141f583ef02921332300c5490a7a1abc525861f15d506361f583ed198a028c0e781e303be1b5c3978755031a020415f440388061a522f8c87510de207405a86d3017e3342132cadb04ca08622d9c2bf0eb20632034c0b50da6178403444e1802200243f740dd89c22a0c270839b11ea26241b780b51276211c4b488790806256c06e85ab865a22ea270c39b09321ac42708d0d1a9a162e05a86d301b20dbc28988ee89c30e5424c84e1122a1ec463744e1893214b4270854d1142258405a86d30a0a1a5c4068975128e214c05f8533865a2302270c52d071a1264270853306da0d7c50c4533816a1b4c20186951006295440689fb093214cc0ef8c5b143114ce6628415129513861b780b50da6100c34a880d13f60364289830b03be1382296c0b509321b4c43f854d10c62e141b788730a27177c28284150d2a200c4e4872889331ac41ed8031147621e206ec0b50da61a544018a55101a27ec3c281d90f26333c06e8302885f0764667859e880717842ef832d11690b7e18883130412081c57742a183aa100a121c2f306fe2d742a4853313d503b63ea8110816b02d44cf80b516f202d436e82a1016a1ac41ed898d00ea03b4462824312322f6c3b289e3131a034c4b2850705be26945688bc885bf034c2894243816a03b446286b107b601d44c6835f12ca0a841bf88e30486269413fcbc918d62cfa121c0d30a0e077c20a812597260c2a076c0b50542263406989650a0e0d7c07684d712fa216c4a7805d04de049448c83950d520b945ed8b010eba1d943b181870306062c4ec87750e361bc44528349069604741c480b311c6090411e823f0cee1f640e98a370b1610b4337412586fe0e0447188a503a2320a076c0b5133e2de405a82a10486238c1c488a5030e032c2a28125123202d4172836112ca0a844cb850101da2c0402e88c4848704941ed825d03db15341c540ed816a049448c80ed12ca0a844cb8501131a12b45ed80d30eca2f244f189e8824b02d44cf80b516f202d435880ed12ca0a844cb850106be0dfc1c088e3114a061c065812503da15144c68d91095a057416189a9160e231421a866b17be1aca0f6c0b50542032c0c380ed0ed216cc0e28b3e824b02d41508381114a032c0768965132e140409286b70a8a26346c882df1569049605a82a107022294065818706fe03b43b48bc9167e12140f68545085d03b605a899f016a0a844b28997134a03b448c813f095a2a345ed40ed816a26940768997024a04fe2a2898c824b0a8405a8965095a12643e887b313f62a9c0e281df11c60b3c2a481ab17fd03b605a899f0a8a02d446289a512ca0a84137898c816b1ac409f80b50a22151409240b5827e02d407682a104861ff425f832f1866264447c80f7035e227a121c545027d06e634085f10d4504fe05a83db027e1d042fc89f4827f04fc05a41af830e032c505413f87b601ec3a082a1130a29f4065810d01ee312205ac0b504861a0c09f8511140904fe05a8243093a16aa05ac0b5100d043e4cd826f130d02d605a82430d62043c2888125940e06e2087c5ab016b090c28a89f5140e174403d8545054203b41ed827f00ba043c48c86a91312211c4b4898b03b219946a382e50b023504092875d0ec61dd437889cf0e4e0d2c116859f0c0202d429681af193d043e02e854d101201ec4c4889b030e043c09f42438542090c40383db10e21d044da8a0709a62dfa4dac6270be61f4c3428a0517c2224e2698a9290e315146364807917e01ec2a288ba8487090c15047a98b6a22ea3a0c6b100e91aee0ec85e3177e19960ec8a888b8322744458aff114516ae03d898684ff01ec4ad410f856e1d040874243848615144af82430a8a12fc6198ba90ffa22fc4cd889f04fe01740ec80cb15cd133e35782bd8c3e2f82121c07b11761aec4ad40ed8736090c07641b9887e3252076c3db0542044c1ca8919067603b415e868505e617cc5028627157e153c29f84d3099e16b42d288710372339a15ec6b107b631b403a40ed873603b4121c24300f60432121c545065e23e20a0c5f90d45043619788f481db044c35883db01da050403d810d12b5050608980ed0d620f6c0a083e107c6043403d89891176261c0ec85e300ba153411888931135050608980ed0d620f6c0a0810d8a2212dc2a286830d460cec179810d0cfa170421f41418d620f6c0a0880900e9050635883db00ea01ec2a689f5131222ec44d85d100ba061c15e813f8ea22362076c07b01da256c2a2895e81db19942d5807b07ca0e6c1c680ed0486050402e86bb0f52201c28080cb15ce076459e837f027d1aee4c481d90d7503b633285ab00f60f8c1f286b707362c9c35d85510b6a) (ReplayFast.packedGroup 6 0x2e9c5e1428d85e6337c1a0426182d6098205ec849017a2c720b0c1611a650a2638f868b0d9619145b68d39094619244ca86cd0ad612fc45e823f12ba01742ee85f30c5219841578bc1038a07442d38b9b0cf22d9c163427f909e25c4374879708721d9438d875d0fba0b8c0698b0102360c3c07782650cd21624628894484cb16fc2dc8449086d09860b0816718c9095e069843909fa03dc40b425185b617e4330423f8b3a22f211bc0f718c9089628a826084431244640896c83bb1b34365856b1581071e5748c80835714dc50641898c1a296206ec71f132d0346068841c817702d436985090d2e20344fd8a3b017603740d5416385e208fc39340bb81ba02ec0c480b50da6142434b880d13f628ec0b18aa7038a077c59f8cf881bb02ec10f81c701b9076e04f826519d1071e05a86d30a121a5c40189c9019a2f9c40686f5030e2fac0c4878507da1cac4fd8801102a2e3c5eb8bb6829303340a640dd831202d436985090d2e200c4e4880d0dea27ec3c28187019a0fb41f88beb02420e7404f82bf01ba1d5a05dc0b50da6142434b880d13f628ec05d814903572f6c6374149831202d436985090d2e200c4e4880d0dea1e140c380cd15be0fb45f58be712162fc445640bb947606ac0a48751031202d436985090d2e20344fd8785100220546098c1d038e10c41f583ed056e060c41488cf01761b920e3c0b514761b4c2848697101a06240d5854d112e22444108bf08357062405a86d30a121a5c40189c9101a1bd43c28187019a0fb41f88beb0242027c0d588b713ad06ae05a86d30a121a5c40686f5019a061c09081890f0a0fc44fd8225154d062651d835f03120dc4300418986be28ec0c486b68353187c44c41898a9a28ea0b1c1630a9a22220b1c2cf035607143af4127978e063201cc03902c600143138189016a1b4c06c8127072a1aa457e875d138a26fc40a878310061afc1f586950c720abc68e4127816a1b4c484890b1062241428280bf024d06260028163007202d43698693157e364434f8695101a27ec0c4418d98e6169a0c4c0b50da62c0c06b850513f9058e01c80b5000a1264369854901f222d42828b0281f3189c46b81628073062400280b509321b4c313803909be141434b8801101a20543c28c1d0a9a22246b38c5f072a223201cc189016a1b4c15b80f9112e22544ef85050bca094440687850e6a30741f5839f007207441184189800a126431388d70a9a221c2a48163979217d463d40dd81b206a439440db8a0a257202fc0b509321b4c06d886506a6017a06dc00504fe1262034c0db03ba0c2a02fc6950bca21ca002c00500be03e444d405f800a21e406e805f06de02d44c4893b108e25a436980690d2a16ac11b88f480d3177c4ad405f800a262449d884712d201a2002c00500be228407cc54d0931017e002816311f6037402f80f906de062207cc975128e214c1b780b50da608dc201405f800a058c47d80b50da60dc417180d9098a2aca002c4990a9a017c24c800502c6037407c836d016a277c40688030f0a27ec4e48a55031a137a02fc005038e03740b180f9016a1b4c02f81db0d2a177c26f41db816a1b4c400880d13b220543c286db08620fac1f680a303b631843338b11168505262a6888680bf00140e380dd016a126402f854d13bd017e05a86d31002276440a86db086202d43698801101a276440a878507da31845c6400586de071c06e816301f206240e380dd02c603e402f8149016a1b4c4ab883b05c6036429c8c4d139a2acc0c0875d138a13ec4ec878306220fac14488770e1e1ce408080050415052605a86d30ba61a54400880d102a1e144fd847680bf02d436985df0a0a105434a814910022034401880b13b220543c289c914aa1c1436d843100bd062606c89cd0eba27144ec88150f06062202fc3ed0d66017a0edc0a30d7e2f6414685b2831302d436984310db60fac1f6818903021a6c4db41c781ba058c07c80b509321b4c2c581c7101a200c3c289fb139229540c688ee838f1a542ef88ee81f302d424c86d30bc21a54400880d1006276440a89fb14aa10c407c8d4d0db6095c0e386bf0cce198c35286a70622076c0fe81d915da167c06489b8838f02d424c86d30bc21a5440080f913b220546a682570fba10c436d81c71006295411086670cc61a9435383110402118420d81d90b3d095e2a68890844302d436985e10d2a20043ee88150862126407c8d4d13b21b6c0e3880314aa203439a89fb05c6076412b8aed162630840fe80c90986001c33787f70b0618fa07cc0b50da6178434a8801102a10c44018a55101a1e143ee89d917da303c2c586db038e03e435f86c30cce198c35286a706260c440ed816904021c0c04187c70fd6157c491845b0c36101207cc0b50da6178434a8801102a03e4360836f080103e605a86d30bc21a5440089d90db620343c28c0f102a10c44018a550cce198c35283130622076c10081fd0c7e1fe43fb86e9030203e41f7800704420ffc2cf4401816a1b4c2f086951002276436d880d0f0a303c40a84311006295460e83ed03021c0c04186ff0f8e1fdc31f845d08be160c2af81db0a25071e05a81c708022e7a289cc3b12450d4e2f8880c82c71264296816306a614ca262c50512c10d4e05a86d3080620341a98cf88807348434a435392ea251c42980b50da6)) (q (ReplayFast.packedGroup 6 0x26844d6850901a60f6c4cc804f0d220c344a98981071a12fc089854914e614f43b380c502ba061c03986990e2e17f40b0863b01d6040c38680ed05c22e3c5838765095e007c4f1819902a503b64d68325068226c407c89a680df033437a806f0241035629e80d480df03340c386f50e5618ec0a68151013631fa027c0bb005e26644d080bb005e24041c7891b07320e5c1ed81130a9a229c0c380cd05c60dbc5c787650ec6007c4e7806f13ea145419d81b90bee26ac4b389a70a0e2b6c5808613009d01be01780bb12020e3c48d854d114e0dbc1718b8f137e200c3b2801f019a061c1cc8397135a14245808699009e189c4d385df12cd013e2a688a71ace152429e88e5160e054403984af00de026c2fe8c14805f013c27e84ad09ae02ec0178025071a1a4c06984bf022603b41ef81b1048602f63668b4b05e602f424c817102f20dfc4248111002a2c5a0d8c0bb005e013c07683df09be061c2d040ed897e013c27e80bb005e00941c686cd0aae12b406984d70d26319407580ed017a24641b08190831318bc46e40bd8d9a2d2c1798af509320cbc0de837f043a2c5c2e180bc81db013c06984ad09fa02ec0178025071a1b342ab8c6501ee2d2c0e388f881bb034c1d8877b0ef201ac528824e809f02ec0178025071a2d2c0278449169602ec01286cd0e3e15b45d480798c8a1cca027c02f009e01e41c6869312320d8407680dd132103b638f874d0e3e1a4c48c8bdb0eca1c6c0698121065e194c45f404f817600bc012838d00f203b402782f309320dfc1af81b1173505ce0e8832f117d013e012804e80f302ec0178025071a01e41af836d06c21abc51587ad16662e5a03cc02f071a1a4c03c8919071e23dc38f847680f30e34076807907de23da076c18701da2ea42a0838109121abc5998d2e81db1c7c6c2407987320e5c1ed802f00f202ec012838d009e03b20a1c4850c66294a076c38d169629dc31c80d305c62c044ce895f00b209fa027c04f169501e608984f70a0e287c19d8d5712ba08944af404f8e3e050a017c0d3005e13f402783df07ca01e43b3869680f3013c0c388a50a9a267a027c0d3005e13f41c6804f06be0f841b7836d06c201e434b880301332724594407989ae044c45288e31232313c0b987e103de269404c80ed00f1026627e80d311fe03dc08d87171392092c4b2404f805e0e3412b804f04221a2c366852f02260f6c05d80d3095a13f434586cd0aae3194075818914ee1b2c322821b0132244c4ce8bdb0eba1ed45a9895e843713f425680d3041f0b84583409994ee1a2c5b38325013207741a0820f046625043168b97172a003c00b8a4503be1f0417285d315c9062634586cb0d9a0bcc57a8b67043614dc0c4835684370d0457a82330d160bcc04c86cb0c8a086c1f88235090234ba0c4c84906fe062211ac94103b9086e17986450d1618b4155421181a60e3423088f8838f2db4201417584ae034c15f84fd0436124424981c6809f00bc12b80d309fa12b41c683db11fe1a2c36686cb0aae3194075804f0485026619282350681013e42e84d702262bd41a08235042208cc027837f0312212429b8175012e02642b94243923206461728b0681330aa44a0407995ea013e179835710721a2c36686cb0a6e05d40c482430ae500be069838d009e00bc0c383df07ca01e438f8997113a026455988f705c20b94345891116da1b2c1c083550c1a101203cc38d0176013c01783e507be062c0c180d3133e250c42789710d2e2acc400880d100619ac33682e305ca0b9c17487dd13f61bd44e48acb0ef62a9c0158299052a1b8c37387110f2e040c08e826514ee2672027c509132e1c7c4cf402f81a60e341ed8113005e265c0c8835f07c20db41b08be30d2e236c488880d02e6313c4fd86f50f92046c075807911ee1a2c1798b5f009e345c6c14079871a313c0b987c900f229940e282810aa6150469c4191805e265c1c6809908b5050e322841c813310e44df880314ee2654563895c809f0a3457a81910466050a017c38d0e3e21444cf8099094a0d7c1b7836d06c2227c46e89130faa013c5af82f31a2e00bc69744a5871a1c7c4cf88510d12034c1ed81130d9a1b2c585856d0ae21914697862d094a131457b811b009203ac1f882f30912154c1c581a709160b1c05644c582ba1c5a1f8c325068208d411986608437034c05d86971566332c26283f081330e3438f80d311f211dc04c835f07c20dbc1b68697113e237440689fb14ca07142a98541043502661cc8397071a1c7c42886890d9a1b2c53b85710c72192c4ce8097013209fa26fc4390eba1ed44ec82e3004a2e02262c80d05ca0a2c37a816119862bda10ec68b0d9a087419244c38c761c5c4e48a9089331b2c3d684890d5e1824155447794d623e2230c5490a7a117e20186cf0f9e15e422ec77f0ba22a8a201c6451b0d0aae2398402843b0aac10e81bd802a06f433e85350979116e47b868b0d9611263228991083b2db4202c5491a71100e00b882288032b1c4af43ef8e3e23e21e2c0d30be6259c5678bcb0e2e07140e88c4316a223921bec0bb097e12741978aa486a705843bd410f894a0b5433940778be6043c4af402f80ee1294428817306fa0b544ac8631189e2af4017801a851307441e28a35154d037605d80dd065e0a22178c49304410afe27e84d71096) (ReplayFast.packedGroup 6 0x1241e489130802200c4e48a9100dd012642884bf00921eb44c885550efe12045e940ad80a602643c089bf087223e204cc1c700a6044402780cd030e00bc1f482af133a23e40b8814d015a12fc0a2820f11f2013c066802f0226098404c80eb035d098625f84ab0972131c2aa89c90902200c33082378ba21a62107c6c70a5e2d542aa417192e203340c386130c5e189c46e899b188e0acc2e98699101a200c37a89c914aa18ec0908c6701e6076a0a6c85107b6051408981a7019a061c25f8049015b264407b84c280931a2436586cd0f5a192c2b88555012e12042458661015a1744024871d0d310446029899e8133149c5214053838e014c0a68549013214240668187005e0444253827f0a7a1a2c69c82ab095a083a088c5490d1604440b88c1f03df14f423941718a921594239857904fd05362a4868b0ace1c7c60f853d0556005c00c800f0cf60c8c6c641118d160532037c4c70cda2bc40c3802f100201bc40640998a7a071c0298111132e03340c3802f0552357c0b88645094e197415783e901321e02088c68b03dd01be3ba806f050e0d22029c11104c20f6c2a4826500a623dc11b88fd14ee1a1c3248cb10d920f4c2b282a505121f3a11bc1c7019a23bc2ec877e80a7071c0c385490a1203341ed805314ee1a1c3248cb10d920f4c2b282a5046e0a2630f893c80a714240e3802f00a60bac48b891101ee18ec38a871b13b2156440583170b621a6213fc6450c3e2a8c32e85d1055e1a644ea83e884cb071c066826511ee14f441785490f9e117c3b084a708b909962a48509038e03340c382650d0e1924364856504fe08de11b84ad1a7109fe53b861f0d5e0d4449e426585c6014a11bc5570aca08dc69c40538a12071c0668187005e11f407b896d127e2654029895c84c30f6c117425785c62c1a117c71f0ace1a2436482ad183e32e42a4821d07a605dc21f84f50cf612e4155421d8a921a242b38c1f0e3e135c1e6853d1271014e2848ac7100220344ec86f500a5044601781110d1207be2b38c1f1909014e0298120838f087444f81c7049e08741178a2b04ae0cbc52b8bdb19c21d743da82f110962f6c3b289e30e361d743ba80d3005e237445f8bef0586060c0f7425797b61d944f1871b0eba1dd4172830d01a600bc26b874d17862c1c57884af069612d408d897114ae23740c1818b03dd093e345838107920bcc24c4235878e266a117c21d038e1a2c069804f0aa615043b3822f1a5e01e460f86cb07a215ca117c5410aa6267c34c88511a5e09dc2e88b0b00f2356c55140bd8d160f2405e421d8a9a071c25f821d114a0cbc443889504de2a8445088d70a9217cc0c6421d81a614243b389de83df0b945788349069608f43818723085a2c1a0e3c02f017607bc012821d1116118c0e3889e843b02ec0f78025005e15342a98541045e08743228c1f09aa1b2a117c3db017600942a685410aa6148c17e86450c3e08d20f7c0d3045e153402785530a8207bc1c086ad04362c1c12784ad1321093e1ed868905fa191411acc1f0d9615c44dd83d3053e12a432e422f9116229421c89c113bd08763e784631a71086e17182e511cd04460888996842308f414d41ef8912291a0eec61f172905be0b783d2838f2a2c44e40ed8eba1d943da89e301d905ce4df8c43154e103c0e28173169e23720dec56f0d9906e64df8c43154e103c0e281d1169e236a0d8c4350bba017428380bb030606c44e48115040608bc39e87b501d9045621a84ad0a0e05d437487990f961ed45a984e30ac204545ee41b18bba1cfc3cd822f040605d20ccc5ed12d505e628a89c682eb114c22a8411094105c6345885d029b0f3c0ee4149940e17b43248cf10b9104b65148c990bf2192465e8a771716270c109876119620f4a088c46311fd040e21c805985c61d7458089d900a7016402982de81db12b421a84e3022a2ca206eca070bda192467885cc816f2adc61e8b9e809f14244cf402f805e0d7c0a4402f81da05141ed8111020600bc1a18cbe805f040c05d802f009e03b40c382571202033425684fd04c2044430980b712360dfc472814d009e061c12b80bb005e254c4c0885f05120a4406e4103805e02ec07680cd009e13f4256838d1a562c1c3d982e105ca1cac48d812d0205044607680cd030e02ec05b804f09fa12b401782571a562c1c48087b305ca27ec48d8aa71ace239419781d1118d03b601780bb114e03b402784fd095a0e3406986ad0221053619788c6822312242a08b0700e60b84172860b123503b602784fd095a02ec01786af0702246c062c0d3032102de02784fd017600bc1c683db135a04440a2818702ea095c1f18901029203b4309862f0c4e187c31688e50716269c03982f303be14a455380b70eca1d8c463871b139e18ec53f80c481db00bc05d89ad009e04440c382571202268406984fd095a0e3425f83db022633240ae8d2b160e174438b87b305c20b9431d89fb123603ac5538d6701da07144728a691585052605d802f0d5e122406a89a0822300bc05d88a7017600bc45c4103830e0522076c0ed09460fc2062c9ab01d6337a027c0bb071a00bc02789990d22040c062837d134102de06980bb005e254c4c0885f03a202dc1448aa719060a443b280570e360d4a081c35f06da0d8424486af11ca246c3d1862505e62102062c0bb005e))))) (q (q (q (ReplayFast.packedGroup 6 0x88c61240d5804e0bfc643407581aa22bc48f80ed125617cc1308075125a2dfc2698d9081db035445780ed066221b413789250a8a24a2085c64919e903b608580d5115e23a419d81a704c203b468941a78ba217cc2f6892b125a247c0ec89e50b021d743b187dd0de2273c64640ed81aa22bc3508d3100ea03b206ac91f0d26289419788e904ca17e4125810b034e249c43684bf01a611e429280d5125509963498a250bf22ebc12541a7834e2492131c5dd05a22c24116414b8cfe1ac42f9814b13f107ce273843c83b7159c60f40ed8b9a24b203ac10b01da076449581c503a223340ed840f0c56087c13084f7106a07cc49385150a22146448f892500ea21b419d85dd1616017462182d50f3635d433041f384c203b40e281d91256074446681db081e24a427b85210a36247c43689250bba10d402e81f281db098448f810b179e24a4290851b10da249406980ec84c3098c495887104c1098e12582610216287c498833111d20b8c19c88af13ca1d744ec87dd13ea281c493892d040a2adc2c08b9f14ea0c5426d86b90cdd09861258a1f0061092e494891f10da27d450386a3124e24b434288e90a8a24940698c4b0f7a27ec08589cc84872eb4125423381721444220422981ee1ed42ac8c791ab21392112caed0ec6273c37885e303b2160467b8aad088a167a076c4f9061603b45e5420f94be0c2203ac0751261076e2f98b4e838f2bfc4c240df942a0cac28d80de837321941af838510ce0b940e88ae4836b0b940ef8367060506ce05a898f005e22120d8c351054a09520d7c50b06f1069e28d8928833319c4502418b874e0d2414986be8307144421e41798bea1c920bac5ef161d05ce34381b482e30e3c60b41558ba61eea0a6c169101d04fe0ec8230825b13fc02982d08177125468f8640809f00bc089813f017622ec35880250a8a14fc2a78bd50c8a307c5a5817b0ae6013c05e40bb800604fc19780bb0ea21ac4012862f0bf20b3c29f865b0a9e191417e40bb805e293c358802507b6292c2fc832f01760dfc3eb84810af6155425489bb0f59043635880bc81bb1ac44fc4003827e0374001832f0b69013e19785110d16013c21f8a030a9e14fc18f8bd50c8a2d2a06ec02f027e000c45d830d0219000e001802f0f5102f628889f9140e10fc05c4003827e1ac4001802f029a02f4358802f01ba0dc40b8812c8297153c313853f12e504b60aa8187005e032c0a585f90259052e17186b10bee287c69b814b12be03dc1384155830e00bc4c280bb05c6032c07b84f702a905c61ed802f02e2144405d4171845e261a0a6c6b1004a00bc44d8889111617e405d809909ee144444e80f7029a228408a875d13b21ed413c838d12aa29dc2ab8cff09c905363138893093504b606589cd0eca1c6c0c3802f022605c41ed814d025a052c05d417181ee046c27b80ba82bb03ac476414d887e05344c380b9132105363588d37044a26120a5c9870a222642081c6cb02061b3209fc99f005e04fa001c551005e000a08ac1df1945044601281408207155c31c8590817b236405e88dc81bb23d447c80bd8bf234da05dc5f9143d02b60f18cc081330db4214402f815a0264017835f149600bc46e8371113d02b6404802e813300bc1af854d07f501be25c856d09dd012628485df082a1a646218802805f01bc2848049005e02ec06989a1015a02f445381870132231c16188e506fe246c5ed82e5138a2c043b387830d3208a41f44099809202ec03789a101a6142406a8099134d03562a484bf01f102f602480bb117102b62a480d50d5d02664b380778bbe1a6440189c915a501be02480bb135a268402480bb00de0df44cc8025097e0cbc51488c712ce2a942f983c5030e229c03b89ab0b1a2a742e5831b0cfa152c298807280ef062c0c1805d09fa02ec4c0885f0bba10d40d882b502ea30b408a406f817601244d08049017600bc4808463133212fc24e89f50bf22a9202cc1ff0365014e5008698809f066450381490c92139c18e86ce8093014c0278049038e0cbc25f895f117e08d403b8c3102e61c5a029c04f00b2014c02484bf02261494503405980a602ec02480250bda281c0a4864901ba08cc5ab8c551a5219e42c982aa80a7013c3a681c712be26740668187005e250c4b8810311f1013e024804f09fa141c0298a2902f22572029c049009e13f42838113145208944ae404f80a612b426b804f00921a4c0e380cd097e044c05e824280a7013c02481c7097e0cbc5148179047e257445e85f3186206e438b404f8092071c25f83db025a08bc2a4804f0c4e17cc46b818c809f061c017804f00a623bc31e88fa80a700bc231404f819a23dc4b6893f12ba265402c8ae08093014c088804f00de1e044df8099009229dc1e48bdb12250266029804f038e01bc3c187190c7604444288805015a23e43248cb101ee1a644c885d11ade2d5c4a482db0cb634a413b406f838e014c0278111030e051401784bf07d20abc04c868b009201bc53b4099805e071c0c383e9055e014c0a284bf013229dc343806f8c92083c3644049838e0334024815d0f0101260e380cd030e00bc1f48971133a0124309862f0c4e23744cd8c470566174c34c880d10061bd439589c914aa18ec0908a7f18ce098c0ed8165029501264b882af0d160c340e383db028a044c0d380cd030e) (q (ReplayFast.packedGroup 6 0x13dc009801100121f3405a8047106e210c01b804314062474196855103c6209c3df80bf101902c605a83950d5220dc01b8ab30d2e20044068775102a1e144fd872707d62a2412f80b0851b0a34009800900221e7c3e681db01ca0d0c417804710a204ec3fa802f103e0cb46a4882705e213ec090884c85e30b94009800900222acc34b80d90f7e20344fd8665157621544f38794851b004c00480110f9a20bc42e833109c2006c042808f011a00bc142c5451445076e00980090022006c0098011001204ec3fa882f051a0bc43e6802f103e1e7c0238045050a152442e832d104e14f42398ad503b602bc42685db0a9a33243df42f180260024008879f14c20efc3228b6d052b1524239428d827620bc146885d0da620d414a8329103d0a56417813b051a2174369883501ca0a541938826852b004c00880090fea20f42848013001200443f8880d13f6153457c87be851b004c00880090fea0cc419784e1107a31b41258826850b004c19884e1005e0cac41a413b80260024008813a84c3176c2d1424b84de2152114c32d104d04862b38b6a81cb20bc047808d010a20cc09080e4843b1fd401cc02f0071039602180450026004400482f3064a0ecc3e6808f011a021407284e1005e288c09dc54500350396021804515ea2184009801100120bcc19283b30f9a02d43698041106e210c01b8031065a04ec413851d03c6203405f87bf033603920f1cb210d2904864178321024104ee009800900221fd4017803915560012090c82f011a02140478833002203e40908a8706f62a7c41541218d22213434281210086011457a88610026004400487cd10ba140c41b8843006e04ec3df815d86de007209dc013002200243e68085011e0234017855114450486342885d0d1e02bc021804515ea218441b8843006e004c0048011103e0ca419687cd104e1b4c2ed8695101a02fc2a687be81f3004c6c940af82ba24b412580f9015e262c06c8261114503e609d815d125a03e419b89a881f303e44ca80af043a262a07cc1210276267407c89a303be078c114854d114610fc4b1837316d60a54282828c8453267409d815d125a068c42c856911e60ff4194833306be23f44618229165d078e07c89a305e21ac409d899d0a2e135c349815d125a21640f185570ad223cc1428089094e339419985fa850b0e3407c89a303be0574496813b022621641dd83b7012e23f410d8917050a29941b386a90eba23b43ba881506960d2436280b302ca090431f87130201078e0ef899d02760574496885903c615341dd88a311fa258c1b982950a0a3332178c13b133a145c0ae892d10b226ac2b3871f03c624d207cc0af027605744968337135232d431381c1122e0b9418289bf1006262c4ce854901f2258c46182918a0a1fc2146cccd11f9087610e8b230efd09964f68ae084970c5c470421d82760574199892c83571b2c366821d162e0d541ac82fb0355087600a82f903560d5a0f1c1a10f4105760f1815d0ea223820aec0af06da04ec089899d131600e44d5821d13521484198854d11fa0ce445188c3087e258c06c8ae103a21d943b189e3139e092c27c89950e3e159c0ae84ec849704ec4ce85210672230c56b89f9134508764ce836d131604ec08980391356078c11482611146099447e821d049505761c6815c84cb267461c82f084c315344ce424b85c6265425681ed81b22c1a0f1c91703c609741ed899d03da0a320f1c1e313562674470836107b604ec2a688a30a8a262c06c8afd137e200c12589a90a420cc44fc822f11fa268c4b184791329092e4ce862f0a8a262c11486990ba20984322824b0cc2128c14842618ba2196c125c2cf1645078e1b0813b022626742a2824a82772674132826081c3272407084cd17ba0d6c0f1813a84cb2674440802f125a09942a688a315f2245c2a4853d19b20a4e30f81c084cb09944d488810a1226fc40186990ba200bc49684bf0526267450983f9024d0c8e2f0831d8d320c6e070880285270a4c4d141278c4e235c0934317933a0afc178c54905210996440899d05e2099449642f1933a0bc413042ff895a008c69542f189e626744b18881066a230c13789a3196a0174283843f01a60bc44ca8af30a2a27343b2871b023a03ac27884ab13c61d12178c88101a625e442b802316510b7e3458d5285ab027422a42c387660bcc1aa42bf870a342a14dc0ad0eed0a562ef8962852706bc4b142918a7a3362146c5490a7a32cc66c427f8d121b2a138c1091ac1099601782618a8a262a125c039131508a62828962830f00943664121931602be2a2899c803b1b4c0c380cb15521fb4559801d101a0e7c1ce82e713f61bd418580af024105862ec8435045103b62c68acc80c712e42758a9b0ada00c2011c0f701a60b8c3d587b313b21ed44fd86f504f20c5458d8307023a046c0b08295193a008c04e8063010610d439d80ec835b0b94354866e820b12ec08284f083171aa41a58727025e04c45be416d8bda192465440b7886a02da058c18b004e1c9c1a586bf0c0e06b4058874a826b0db409440f5856e069c01781b50ec6273c378875d0fba27141b381df05ca16042eb8d3d0b3e00f409f87a5180e08ac23d83ff00ae080c0ff8c8908421e243c3878d0e8e1d4c32085b7092210dc377867701e203d41c9813502d9069e02e86ba81db) (ReplayFast.packedGroup 6 0x9419c88bf066e24a428f82db0aa2352c23b8a0506aa16144cd42db84ba153c29f8d631acd0b2621a8b1b19e62b6a163c9fb0369018610282e3062a2cec0b38aaf0da20a2c04f8060858b08142c082e301a61e9c5328cf7165a03dc079875d0ec610dc3ee86f10f2e334c36880570dd10aee25b82f10cf9002600483d684a3002412842b380120b220c9c009032509c600482da8497002416242158012101a0fac0090819072e004840a81530024054418b80120f3a0b0c0090ec104f6004893481d3002409e40d580120b1a058c00911e5025e00483b6812b002404b408f89fe2b12046c36b03150216284869880fb0dcc04a404786ce011c15d81f4808f0b941b38697101a27ec18181cb0f0a2acc5f280d507220acc1f54043801211bc5f083db00861fbc35880310fea202401c404387b6010a01bc009006e1fba021c0090f9a00de01787f508de2f82009c28d0502085412540118fde142400d85450fe9002600880090026006c13880130012004401b85150a3614843e4877d02c21fba01bc0e901620c34138808f011a02140238013001200443ce8037066e1fbc3be80430f7601f43e480b904de288a03ec0130012004401b82710efa0cdc3f7879d01622bfc21681608087004c004801104e21df419b87ef0f3a02c424e80df15fe1f2201bc009002600443ce877d0026004400480370f9a02d43cf80430f9209c44fc837f00fa1eea138c03710b9099e2d78266821716bc13840af821602ba0bac175015d05ce0b980ae81bf037c05740ed81da02ba0b6c16d015d05260a480ae85130a240574143828602ba222c5af0fa511062d785c0887f2a74057443b8b5e3392216c4c9015d07ae0f580ae8853364405744218b5e1a7a006c00d015d10766c580ae880b31dc05744039ade02ba1ffc5af12ed0fee65080ae87e31c2c05743ef95aa02ba1f2c983015d0f8e65c80ae87c325ac05743df96ea02ba1eac5cf015d0f3637080ae878f194405743c58b9a02ba1ddca53015d0ec665d80ae873f2e8c057439d93a602ba1ccca77015d0e5e5bf80ae872b32c40574383993202ba1bfcb87015d0df661a80ae86f32d24057435b983602ba1acc93d015d0d5e4a680ae86ab281c05743538b5e2c8a1a0cb0d015d0cbe58780ae864b28540574213842602ba190c64d015d0c5e32180ae842b085405742fb8bd202ba17cc687015d0bc634680ae852b1a04057428d8bde02ba142c5af0bf50a0634780ae84c31724057425f8b8e02ba125c5cb015d08a632480ae843b164c05741f78b1a02ba0f7c5af087d07b62f380ae83b717b405741618026004400487f5005e20d401b885d066a209c125803710ba02c41868047043e2bfc006885881d300dc0098009002203a40b087cd016a21820b0c03710ba004c0048011043e03a43e6804f0672207a074c037066a217203ec013002200243e680b117e61f944fd880913c9010e01b885d008e010c647404585c627bc0ef84d8806f0114004801100262a1c3df807d016221442a287f5006e1f34369879f0c8a287442684fb01c312b4020c2e306de07b201bc0130022002442885450fea01142fe8a870f7e20dc421803701d209840208cc9109a087427085090d32200c3b380e106e6097a020c8510a8a29e4020404580260024008801b0a7a0a52020c5d10026002402088550c4e235c09385a705b207c2020c5d1008a010400980090b3217840fb81db104d04ee2848161194d03e616c85f50cc103960e885db199901f607c854d00fa02c409d8697101a27ec07c808f011a0214009800900221efc1b78ae1050901f611480b102761a5c40689fb01f202140098009002220d40728a870f7e09841b98a650f2a07142a4807d050207ba072c835016204ec34b880d13f60b8c07c8013001200445598303038a09843df819f01ca1fd421c881f0666209c59789f110aa1e546348383169e0e342f389dd015d039641a80090022004c07c80b102760b8c55980e504c30304047808d010a010402180d90196288c40f851d149108a6058813b0d2e20344fd80130012004448382290fea2a1c3df836915c1057e0af83ec84bf21546c48794845303e400480110026241c07280b102761a5c40689fb0f0a0b8c07c804100260024021801115f20da440f8ab30a3a0304095817d034634243e6421d8082010c28b8a4883c7017452d41db85b208e209dc0130012004409d87f50a0a20f2058c82f03b61a2c0f188610d0a2174009801100121f34369868f015e1a440588aa9195e08a448e40e58a8e1efa058c82f03b61a2c4308691109a039400980110012078c3e683950d0a217436986a910022054360855d0d1e02bc676880d13f61e143ba8843006e0b941b080b115fa125c1a583eb0a06051c21d41e3950e002400880130f7e20bc0ed868510ba1a3c057869101ca004c0048011064e0ca441384e1123a09820edc0e503c6004c004801103b60d9c1b487950f7e154c15f854108e5076e07281e305ca076c41780130012004410e825f10ba0ca4270828d0aa21efa146c0470026002402180110226032c55984f71406247212fc1e3065620ba10ec0e503c60b940ed882f0026002400887f500260ca419584e110ba034c2848ab283c7076c0728343105e023c04680450026002402180110f9a0a3435883d5064a0b846a480b1043a))) (q (q (ReplayFast.packedGroup 6 0x266c09a89bf10060a82044c9a10c4e17d42a78be115461914055407190fa021c46e836d109e250c4b88070810f1d442a8889f059e18bc1ed891301a214fc5f0854f1662191432d85f51336257c0f784a90112021c0af811910fa2be44e081ae82bf33bc2b9868b07a61b3a08cc27f178a26ea068c3db134200c4369878b10f90076019806707b6000c01980d10c5e01e44d0899f023200c443e884f128625c400e8d7e823301e401888b3133d03461ed899f057a03444d788b305e2042401840d1857a23741b683db109e250c4b88551113e01e44d08031003a21f203cc2f9021101c6459801c80df0e4c0c083ec8067000c4cf8071006622fc03c806f0d5e261c4948a3b13420d7c0688b47125228ec4d081090ece1002068c9870d121a2c4c88b3911f212b412b4079806622fc4c380710006036444f80d100f20e24357410984520a340a9407991ba261c06c889f125228ec4d0899f0212266c2a985411a5e163c35783810bea293403c865b03ce184416582548213261c06c889f0d5e0e044898929147626842a081b5137e200c03c815f0ba2174c17c815281a3000c4cf806f8c4e266c0c48613130e077c1ae895e806701c44c38003133e01bc06c889f0066148c4894033930e036444f821f12520b941b08033133625240ec8b4715c900ce51d89a113ce237410b89bf1006189c08c89e7043e15042a98d2f0b1e16942d3803303e206dc03c861080df261c038892914762684017887d0006267c06881c503b207444cd88dd157e18d44f3891319d62bf43ae876513b2278c54889910d1205cc2d385ad03ee103c24284cd1a5e13dc0378109049d05ce57e89bf10060462068c98700e224a451d89a10006267c068880d13f629941838afd01ae0c2c47c82e11226227c1af868b079220e467a8d170c1a1cca068c987125228ec4d080d102bf2d1c34c41538d961b2432d8d5d02f6058414f818b07a5034610f85db129208a4201407181a2000c4cf815f117e261c28480d300e20c6c45f89870a1203ce3f8895e81a3000c4cf815f130e034419388f881a31424069825301a2189c150899a81a3034c2848253010a17440b989a105c60b64427894312e2196c31c82f71336284c0e0835f070a244c21c88dd0d520e943ae876508c623b43ba881513c603cc077816306921b145ee824117d21f143e186df01a2054a17bc0d30a12094c150c1af12bd094e406880313f627244e6835f1426266c6c084cc82e70b8c069817314ca27341af8a131336077c129417385b226fc0b98803132202142e882a105b717644af42a184520de46948b5704ed05ce07b85090eba26fc4ec87b510062e0418a8b1b010a16c417c415f90fa057c19988be82530dcc094415f8006267c038821f130e057c4cd894902e5061e30981c082e7257c5a384150d321bac40189c914aa0bda0afc071130e189c0e0891305ca0ec418189bf1006257c5a387f0823310040f6407183b20744180899a806b057c01a40038006261c08c807b005e268443e807111ba137444f80d9067222fc0c3899b157e05cc5158afd0eba2764198824f91f211dc59d418781b2076406b87650ec6278c4e7895f082a178c2cf8669099501c60018987023200bc43e80711336061c19c88be830f077c1b6807b13421a4c1278115030e23e2127c02f10fa01ec4d0876306621bc410f802f10fa23e4150823586aa34c41c1407186da261c017887d00f626840b98339117e074415b833111f22c9410287630de201c20c3c0d71512227c127891882e707dc19282fb1a620cc419c8173090e0df208cc929066e000c4c3887d05fe046416d8a13046904664c38119134225fc069892906be0dec1c289cd145623743ae876313b21bc419a83f3117e061c4a8856d117e0b8c4c3894312e2257c11a81d3073e0bec0a18d2e85ff000c43e8929130e213c4b8899119c60bfc4bd41199252261c08c833710fa24a419a8234834f0da4184411992521a4c08c891906f6284a08cc98712520cdc4af887d14260e141c386ad11ba227c08c81f7034d0ec61af8367145e2372180cd8911b9069e494830112be0b941b38929066a22fc0e880d906121d9438d875d13b21d8c4a189710e9a017408c8bfd05f625fc2d28b89081e01b401640038006069c5f042db866a24a20d3c693016a24a44af81a70d0a0a5434182db06030cdc43e42db8d2602d4494844507ad069e34980b512520afc46e8551113e0dcc19b887d0196069c19a88bf00ba0b6c4cd8623064a0bec26983ba85b7077c18587630de2178c11681fb03b60ec20d3c693016a04660658929066a22fc0e8807d00ba1d8c3788aad12fd000e34989a1004a0b6c43e83b71456000c2a8889f01960da40d389290232013a0d3c2bf17c104665d4840712be01741728301023213dc22880eb06aa07bc501400393420b6c349887d076e28ac46e83cf1252000c15b895f034e101e0a5899a879f0d9c26783f305ca052c4cd89ef0eba1f7419588f9079e0f5e19a88be879f2d2c31c8a7507310ede01289a10aa20f3c1db83b906f606aa1dbc3b712510f3e6b3862517c10ede4d082db10fa1a4c0278551113e032c3a8814b11ba257c4cd82b700fa01742f187630de204fa16dc025066e147c19c8331125222fc47c82e305b6237415b81d106da28141aa899b0e8627ba16dc33111f2) (ReplayFast.packedGroup 6 0x150c00041938a9600020c4c5490001060e0cd800083031534000417b8aee00020b9c51d000104d62908000824f145400041218a360002079c19f0001037e18b8a98818714f4000407b800203cc45b807b051a030c4c0822913860f8c21e826104260e5404a40c3818625f406f80f3116e0004061897d00f605cc4008815024e248409088f1065a21d40178134824f030c4be807b01e622dc000817310161c141468491091e012c09389750bbe113420a8134824f0b640938bc90a7a109a0b9c28d0d322aa42ef892112ea0b645e4853d0096109c09340f3818625f4248848f0bca03cc0b9844d081e04644b4841512ea01ec1cb41738186037c4be40f3818625f4382880b0fe2037e28280f2818701ec0bd8875018624840178969019f10b400040c382e622dc0bd887500f6255c061896904de25d406f800081870cac061896d00f614441aa40c382f621d40b988b712ae017447882e3126e116441f84930922123c28080f709ca1ef43dc86f50ee61bf408e8315089e115406980c3019e07f42f1878f084905ee3498337124202d44c0833102e601ec11a4173867221d410f8693066a248405a804f1301039e4f28bb914e901ee073895700f621d428380f3826a000203dc0f312fa05cc000895701ce03cc4be854512d213e44b6833700f5039e08c896901ce22dc079897d02f621d40178335124105ee079897d023225a40738173867222da073c493092a1244247817304421ef43dc89fb0dfa1c044ab85dd041a11542de80e712ea088c3358cb5060505ce079897d092a124424789570bba01ec19b887500ba11543cc87dd0b7a081419588f080f7255c2ee80f312fa1254248892100f600bc4c08875066223c41718c3f02cb0e340afc71f000104662a28000820b070448c40e981d22c7c04740f382ca16044ba866b0c4e057c45b80f312420704485817314260d7c1c288d513e21d744ec8105023221d20b9c80d13f62aec6c488d482bf05942c089750cd615fc0af8a4d101a071434e8a1282cb057c40087dd01ce17644ab415f8002255c56381358a8a25a2090c6d3073610c208cc9570217142c56241058bb61a6427b810512d2042c4b684ff12ad042e07989210bb6125424881ef178a23c41718c3f040a0c54075810b14061a244c0410b874a07044854105958e255a079c5db020a32bc07988010fba039a082c3db0da600044c0854d0a8a225c4b4802f199221d44b6810b045d03ce2ed8491091e32bc405870501e621d44ab850b181903ce65785db0922125440087dd0b7a081447886630926205435e89810f6a19a400081ef12ae03a4090896c81d313fc13540e7892212542db40dd91c6037446f40e383061a8a059c025140a17cc2a7853f09a62a5403940ab87c20f12046c0a30eae302416040898b0207642ee841500c900d6171869503ca29ec400880d13b21e1401a8312810f3594320407f878206ac0c980e880cf07dc33e4033843e013a00ec6270739006e11486c8800300cc29f8000800704f40de80948003000c019801b003a2374033807f11f2022445f8be108ce0b8c13b8001010d022649488f9133e21f40448551113e0dcc06589cd137e200c459869881130b64044899b0ba6012c5f040898ba2189c32d8be105b60c5a03fc8dd125201fc19388be80ff267c494821f00fe26fc40188b30111019e00d89290652019a044c0f3117d01fe55d808712260b841bd83b30382182c5f04067803a2374019801b00ce22fc47c82e3010e006c03388bf01c60006001899f0eba2764019801b12520224046891312a2007446e83670ec61d3c378877505c60744427894312e202ac2ca807f074a1aa40fe8727069608ec12080b302ca034469784750aa6227c09989b30db228243f38b9900020ae430c85e10461034610e83170c2102ae4d082f9078e08a45f08cef043a0d6415d81bf04a902361bd81c1091209da044c2e3003a23740e88003133e006c4948033109e25c42ed8205011208ac15c82b1010e1d744df89d90fba200c55b8315195e059c374881b0daa165435a891314ea07740e040898e7e26fc043c9f106e635fa038c58f1499019e199892880970a3416c861f062e196a018c1630119007600d8a791251006e0198003003a0af445f83db133e006c02588dd006226841cc86af17c215441c583510511012e4cf88bf00360f6c03389130096268417c822907320e5429f8cef01aa2f842a784b70cba101425483191375019e1e68be08097267c35880d11afd006e427894312e2006c369804b195d006e0388067134215446b3853f17c2227c489864505ca006c3458cef12be07bc5e2887d11662ea4065896e803726845f0864500e2359c4898551113e019c2ed88f9049e11dc3b589d90b0a26fc400899b15122be434c858f038a21f427b861109a210ac12681ef135e006c344810480e3176c1ed88dd06da0adc0e88031134215443578be10716191403888f9164a081459540718d1633d2018c1d1056e0f6c35886d3006221f451f8d7e803b000c4cf8033003a35fc04383db028a01c41c584ce80e305140388be107b600c435880891336174c04388dd03be16041b6861f0c8a1abc0f780ab13960d4447c861116c2019466686710b2e103c27b89af020a039c00d40ab84fe1b2c4d7868b199a23e2038c08711ba21f406580710112)) (q (ReplayFast.packedGroup 6 0x4644c741798a0a259a0a1c143023210720a3c5e512cd05160b888d11511028e30988f5196e039c2ff85d703b223d410282e3131e211c07389e50b0a18e43ae8763071a0a6413f89d90de219044c28315155e1b443fc80fd013e0d2a01ac90f006a028a063c2c71019028e1b083db05ca028c4c781f70da622ec1268189018609f4146878b02b608740c6800481471a4c17c8229038e1b2445d81af130a0f944c489bd03b2028c4ad4035806a0f6c0db8181071501be0ef8ccc806b00d4369898f00de191413e406f806a01bc4ad85d90da6263c487836105ca0b3c317865d12b60a84106898505f6028e27f8ae480df00d4369898f07b6243c45d824d028a01bc31382a104fa1abc4c2858f0c8a0e2c30882731a4608344ad83af011e2b8c47a406f921e00d436988bb0bb6263c1b083db0d260b944c481d90cca34f42c08ae515921d7430989d90fba05c447a868b12b60a142218c3702a5011e3228c1f03ca099a01ac90f05ca01bc01a8caf101a27ec10b866513ee262201ac06f121e22ec01a89890ba61a5440689fb036a297201ac0a306c2211c49d895b0bb2011c43c832d11ea0e3c01a40478d2a202c382880d0f0a0b941b08a7b12b617d4423893b1822011c46c80c30c56093c0bc865b081e127c23f84570ff6045c3228497131d028e1b0884712760abc16788d912b6176434a880d0f0a123447a832d10f23044023406f80de1e0c40280a280df243c03789bf1006028e143869480df01bc1b08afd07220fac1f680a3028e031c143c5d912b5031e57e80c7170a0d84172884712761a5401a880111ea1dd41808287068d0e4657e80c7170a01bc1b082e5071e0e4447a8301082e16aa180c84712760c0460c85aa878317cc0938b9c85431a241e0429f81620fd415041c7851a0e6400d8395037a0e8c13881c684fb030c13e429d853e0a745b9864e8783030c0d78c1f04f904b6102812c877708ac58482d0876f076c1aa839f01550ec6098813307390dde0f286cc85ef06bc275427d83121fea133c0d50cb9065e0cb81a5012906de3578489036d03ce049898d040a176c10f895b03de03cc4c4828504ce1fc4400880d10061f7439a8a5514ea18e413e865b055e0b4c11581d511b109f6309862f152e2362133c093131a13dc608887904ce079c12080b1038e19840adc18902b5071e0cf8213038d099e0d184ed0002041c0cf8213018602c40e3c0950ff6191c30f865a81e7071c3ae80f31b1223620e9c2130001071e4ec820515f6256c3ee89d90126263410285db108e2cec0b38d8911b207440798763137e1bc4401822b155a1a5434c828b0572111c1a585bb0b7a1fe42c386b50c8103ce0e882e306060dcc54140938762263c19b832b066a21e447a88bb05c6024c10280f30eba1d8c4ec86f1145a2cec48783ab038e2364169837712b601742ee814b0da207144c485f30c56310432d826704f9071e49d81d281e7024c19a88bb065623d419b887905ee03cc34181c685ef049c0e340f381260cd445d832b11ea0cdc43c83b1131e28144c489e515da0d7c065889b01e60bdc1c683a507fa243c157818715b90bde0ec82f712b5024e1958335066e21e41aa88f5117613dc1cf812712b600344c2805d131203dc04980cb1505074e0e9895a85ef0bdc59d43b18cfe0ec21d9c38d0b09071e0e3895a87630ec431681b78c3e06da1d8c6af0312030c3fd8645183e1b2c10683f50cb90bee167865b0bf226344ad83fb0cba127c2e8893b0d9e0e3450d898509fe10d41d788f5011e2004406880b13b21e14382844d08aa00ac171880f01fa1abc17d835f013e02741f443af8d161b221d1c1e50d8e09c432f439f824e10f20fbc92503ee044c214800483ef249402f89250da607dc21489890d2a203439a878512b601741d188d90c5e359c4878adf0499010e0618189008507de2f2895a836f030c3fd400983ee0c5c6208a950c3a18441e6800b036e002218ec02f12620c7453c88e4863b1424069839f01a60744284831c873f17442ed85e1134e189c50981f706be023200dc2f90035049615f8d2c811b16942d3840f038a049203dc07b011900d603d8034806301ec018406180f601820f1c07b03c5057603d815c808f01ec023402380f6008a1cec07b136502fe03d80be873701ec5bd439380f6321a1c4c07b075d03c603d80f083a701ec0e9438180f62fd21bec07b14110d9603d8422869701ec374432580f61c0a180c07b0dfd020e03d808285ff01ec37242fb80f629ba16dc0d314ce02120f8c30306160b9416d400b801600540f842f79422052a178ca6d14590b8644580d911e90b6e48780d911190b2e2ca831516e221aa162c89b171e218a021cb91002e00640078042858318d400c8ce6857b219c01788cc85771a240d7822309d50a860f286ce84ef1a240d78c1e84c30464214407b80f6255a12bc1af16c5094e0d786c880630dac01841e38bae0b120a5c5dd03c502ce0a580b280ff0ee403f406f86ca01ba096c5d5025904561b68114849f17d45a0424d82322a0a000c57d000106860d08000834b06940004195832a00020cbc197000109062b18000846b14ec00041a383460002117c50f0001088e28b8000844315ec0004213894e0002106c5790001079e2b4800083cb15ac00041bd8aca00020d7c5670001067e25180008337) (ReplayFast.packedGroup 6 0xbee06182fa85a30b9416842fb831235b2178c1af0035017e08c805e85df28e433042c7874227643ba87ff051e0b1a174c9a7016a24aa173cbb31349052617c8383029210f216ac02f10fd0b2643d802f13090af60c481811131029605282d4856b200434a42b385d60e9439342a786f6133a151c3ad07020e6c648427b93b21f742de85bb0c722fdc13d4299886a1ed43ee8c5d16a509ae1dc86ca84d30b4c00640478c42011a087c10f0019099623582fe84bf276c0064255962e0954151825e84b30e14006423795f20f9a01ec7b5096619bc295826a8057160440087dd007a12fc01c802a83d30a640f442198d161a2447b41f7872a0be4114865b0162054a0f0c39505f208a414681090566196a0e6c32b115506de2ed82f0818b0dac3548cdb02c60ec203dc4150a0a13343d987af0e56273c10c8adb03c2073430b82690762053a019c551124a0e1c0db400d801a00a61af80e2801b003408c88d9018a234c0068029119200cc08c88d904b2177c1328888806700a4464811911b201ec46688df006608dc406403391be003408c88d900f6233434c85d1006606240618b7711122bac06c81f684b30964454800d0232236403d88cd00660ccc46f804910cd0966006811911b2141401488c900f623343f88b2f101a237c11bc9fb00662b8444441bf88e2308a03dc1bf001a08dc01488c911a6141434b880d13f617ac03d4237837e003436988e5005223240c0888901c60d7c57080d90eca278c11b42418c8a18441a886ca846f0034061818915222bac13b88da8323030c611411f805e0012071c0c318461aba013c55701d10086010802704590376177825881af00ac04740af81ee2bea029c5db00a602662ed89fe811702c41fe4029811600a451c86ae805300340df80290652219c0698327115202bc46f8b3d0645022e04c835f037e00a41948867101a27ec5fc808a813300a419388a9015e026400640af837e031400640998fe2234a045c37b119500a60df800d119a00a436981470d16030c0c48aeb183e03740d784fb11b500a608c88d90052237c469800d0a0a28e4357835f160601ee0c0888880530644466800d0bc21a5440689fb100629540ec8829005201ec04c823680f701ec0c888cd001a178434a880d13f61994465880314aa07642cc88cf105212fc06b80051112239434580af085e2dbc181841f083621143f4861b0bfa316c67a808b107102be345835f107233d4322808b81162c5a014c07b0322233400685e10d2a20344fd8665119607642cc8029097e070c0028281015e2392014c8cd001a178434a880d13f6200c52a81d9119e20a446c8099085e2dbc1818029082621143f4861b0a7e17f4071407b8322233400685e10d2a20344fd880314aa1cd437a878503b2233c414802f013210bc6098237060600a4285805d054e0b9c42282b500f60e4c08f83ec813330cc04c4237860633145b782e705d200a42ad419182322364454832d0579038e0cd8aea81bb003446684710da6051c0c0868b1846222404c864501b21d9c11b8152818b141446940ab83b6038c0554033870e1abc2a08340801b238c17d80c5006606441cf812101ba0cac00640dd91c6064409088d9006622a406e88d304de237a0c8c8e306aa031647182fb01ba064427b81270242236c46c84ad0482070446586af06be0312120c8e305f60f6c5e8861311c6064409088d911a6049c46d84f701ba03dc1648bfa8323238c17d80dd065623240c88683004a236c07b82410c260c8446f811911b213f416488d286430bec471832b11920644012868311b60904061834084830bec06e811903821abc46c88cb06be0e94231419185f6238c19588c901ba1a8c2e8833511520814171832111be234c0f78c9b00ba236c08c88d90a0e034c5e680eb09da13c412084ab0682070435788cb06be06421a0c62316990c8647182fb066a22a410280dd0b32234c0f78c9b11b60bec46f80dd0226238c19580b904de2362180c1210d450bee06e8113057a06fe08c88d881bb238c433830110ce238c06e80b5066e233206ec86711c604d41aa82fb11b206fc45488e5004a2e7406e865506be022446943018662232217dc86711c60bec2f988df0a3e0d5419888c9037e22a429f8337119a02d447280250caa153c1af8aeb0c8a0ecc5a542fb91c6147c19b82fb173906fe19c88e28067238c19a8339119a219c05a803311c906ee356847105f20fc419083590d9206c40df8015068206ec1f784e9023212f217dc0b511990b461b381df041d0b3e11483d4858f0d1c333834c84af088c12b41a785ca069a150c41106f90a5e2c085d5174108be11784b70d120bda0d0c43d06ad06560d0819501290a1e01784bf000a00e42cc835f06da2ddc357424f84ba0e2a10ec9d91675023604685d11025071e0e885e515c905e61bd8189018632cc44c40bb8232226a050c767010900ae21a8581082a2004401880b0f6a1f7452a870516a62c6c16885b7014205a414b8603017500a601580290615051e0a388c702f2071c4d386270bea1abc0c4811914e6030c1af898f01b201cc0fbc58f0119071e4b381790232263c2ef84150d32200c4e48a7301b213320a3c179028e1a640e381d903a2269c4728a2f023229cc1af898f01b21d9a0e3c1470d3220344fd8a7301ae071a0bcc179038f)))) (q (q (ReplayFast.packedGroup 6 0x5241fb80b104d20fe42b8807f0d9e2464114858107fe04dc06982d082070cd40e6843d02da22f4081833710c9040e1ff8581086a19fc07b850102060e3413c876f0ee21c0438485b709ca18e42ab86c882070ffc2c0867f0205052619b814910e6052443280bd061a0434049867f0d26178c20a81370452076c1bc824904d62d5c3098d6d123206740df89d1157504de43281370449052605e830d021a024c069814904de078c0d181df0495078e114824916ae09dc5ea4149861a043404980d3116a2bb401f875d02da08a40a489d903f60dfc3ff81f3184d00fe0698cf7007e07640f1424b852e274453240bd866a230405e83370732068c593832b12c202ae47d80ab05c621fc0a5873f137e0c1a124c22903b634a205ec0bd066a230205ec13d066e02f411481db0426197a05ec3bf11f6087c34983b912320bac1c68ab70ed626fc1f980ab01c62c9c1b3830a8157087c186867f0d622eec43f80bd132602ac57f8960806f006401b424781862e42121c8e911ea00bc43441eb83d6262201bc017001e00da116c8950882218a108c4ad0b02105414c824683d70b5449541e9882a090a006cd8900190496092800c80f701ec00641e784ba09520ddc25d0375075e133800c808f011c00641c98ea2003203fc25d00fd002e12e800a83730afc00641ab84ba06aa0d8c25d0361068e53c800c82d72afc006416783d600320b2cb350019035606a800c82af0924006414d84e60032083c283001903ae318800c81bf09d400640dd8d12094a02bc0571801036e3ee8c210562080c0f4821081231d744ec8afa810b2be44e08084811f12f4507408b8fb61ecc06c8ad680c705ac0a6406185c620044ec8ab1101a1cd44fd820500c22bb2029c0dd011e088c10285db05c6022c029809101b61b4c0a38689035e09dc06f876f0e0216f421980630cea062415540df82ca2ada029c2e301ba044c10285db061a160453a81d900a61f943ef87730e6a295460586d114c6112c01040db812224ac04cc627023206043578925111e247c1af80d9052214143b3409185c603740478223040a176c0d180db012203ac3b5876f0eda26fc3808819013216f4331843302ce0e9455d86c5001a155c27681070496055c06f83fc82af023c06e82230bb6081406d809101d61dbc38085bd08661db440c80990cc6059c1d286c50aae13b4083876b137e0d0c171830d07b20a9406f80db012203ac3b589bf02ce2aec006808f01ba088c2ed82050ede1c042de84330eda206404c8663074a1b142ab84ed020e092c4ec88010de2055c510896082af176c34c8205088e08b40e2815682cf176c10280eb0ede1c042de843313b220043b589bf01ba068c047822302ce00042768213020e025405881b907fa0ed462c890f158e24220dcc35f070a2c9400641678bb60814075876f0e0216f401f80990cc61db440c80dd0346023c2ab81e70d8a02c41c683ab075a06e41fe40eb81ba068c171808f044608141868c0b062a2adc0758167071a0eac0dc83fd0162079c0f784ec8373023c26b82050bb60d7c1c2800d03a22c94072875d0ec61f7437885bd045608b404f844704c9036e06e81a305c6023c11182050d1206bc000848101b6255455b40db835e1a242ed876f0e0216f42198675077a09dc155409181ba0b8c0478223040a269c04881ef09da03ac06d831481230b8c04781e70162024406dc76b137e096a048c95310be03740d182e3011e135c08982050bb62adc1c683fd06be02443ae89bf0fba200c2de8699070a00344b3844716b50246171809103920c0a045c2e301ba023c11184d7022608142ed830d0372094434a8c0b071a200440687dd102a27ec5b4809913e6198c2c48557035e079c04886bd06be345449881a3011502461718303139a075c0484021840a29d40ec87e513f61dcc39a802115d9023e06d82050bb604640c0825f12b610d4652808e84bf08142ed84fb19921a644008c051915036e12f86af0232261412f835f056a264c0c081890186227469c858f01b2036c04642b586be039a12fc6130c4e18bc12f899284b7037c509406183b20086010806084a306e42ed8cad0fba0ad20dcc5db13b20ad206fc35f070a27c4006408381061d6a06ec21f061a1a4c19f409181ba315a03dc637070a0b4c12d405f80be01ec441405f83720bec30f81190302218c06b888500be21b40e08a7910d600345c280df0642219412885f905b2024421d432183a2069c3ae89d9065628b443440df83b6037a0dcc2fb0c3e046443c818110c6035c442805f10da088403d8883066a1abc0e0835510ca0cac1af886b10d20e9459d876b137e2b8203dc87305f6187c2fe811910f20604431818901ae221402f886d103a21bc35781c1057e0d7c435800d170a06e403d83210b1e21fa0dcc0d7110a017c43682fb0c3e070443586af10e6046443c85050852012c43f85df03710c865c2835f10e621e4282881d10de176403d81b910fe06862fa818c81af207435881a10312046417d88790c3e09dc55181f710f608341108873183e287c27c8671110606342ec80d710fd0686358811905f621e413b887b10e613e40d08883004a17cc2fc81db183e21fc43284350aae105423441a18ba20604431811910f20bec13b8cc910f504261cc801b051a0be41d181af037a042424181a11ad9) (q (ReplayFast.packedGroup 6 0x84195804709ae00f41ed80230076002c4b088ef06e600fc019822c8077135c1958023004200ec137804f8232024a023c355024e033c011829503b600f4012843d087e08fc023837301860af2023c0cf0126008c012803d164e2a9c3b289e301a62ca2012c02100061a4c2fc833500ea02d40d98025060100f62f9803d00ea284c313811907f219840c482210332063201ec02100061a4c05a80b30365008e02f802180061a4c19b8075016a00842f98d131739008619c802300061a4c09a833700ea0ba405a88c706aa01d40018693016a259c186807f02320224010402380061a4c19b8075016a0cc4480402191ea0b8c0518d3c801723bc4b0895d01ee081404889e48007000c3588021001627e4011811903d5008e3498003007a087c010833b00ba013c1e4891900ea1ac401180f500bd008e0018075007a008402e804f043e0cec18f83d10d260f2448c818b0426002c011867f008e016e11a819b006d008e3328763139e1d743ee8d410c2607642c081ef0d62016c14b887901ea075c31c86c700ca31d2005c003007a087c010833b00ba013c0c582130d260f2448c83d106320e3403a867f0d621a8409081270592016c2ee800b01061f944fd80230cca035417781ea8107016c04181eb0b02350403286130c72054a041c05b010618e43228065055615fc298867c81071b240a981bd0c3a00da005c03d00ba000c03a80210242016c2ee812705921a84349821f0676013c1e4891905ca0d840c58319071a19fc358810f00461f9400580650c72054c30986291a7a07aa005c4650afe160433e81eb097a18a400585a680470adc0e883610f0a27ec39a83e90aea08c408b802280cb1774638405d807a087c1db405b90e600bc4ad404f800601d4010867f16b21b340de8189006d008601e800300ea19fc198813506fe008402d805d03b22d642ee815f0d961b3431c81bd009e06243e78d39040a039c1ee83ba80bb19fc02d8b59007a04d41bf80210bba1ac44fc833111f608140af86cb0d9a264c31c8557037a10d42de8d690fc61c245a9819b1311016e1c6803d026a0dfc01085dd0d6227e4198800300ea19fc061805d04ee01942c081d9010623dc08c818100b5020e2c2807f86be0db40714065983e079413b86450bba264c47d843505c6081459d827b0ede1d7438085bb0afe085c02381bf0426021c308405d871a04d41bf86b113f20cc401e800300ea0174109819f02c21f3c6b48019001e005c6a4858480bb008409a837f0d6227e4198803d000601d433f869300ba05f40c1819501520ab41e5865d1232352c10d861305fa34f4075836311f501761c680010aae06bc02789931ad223ec617819b09f22622027c5dd0b02076402788f70f9e34b40c9805b91ea0b840f4404f85c6161405b8be3032634e2010c13506fe1ac44fc8331022600f400180750cfe20ec477896103b2175c0a28021145618e436486cb037a0e340b0858504260db41b78047057900f600180750d26013c01e8a81116900f602e81ef000601d4349804f007a19fc358805b01060cc419c813500fe0ffc45588bb045e2e7445e806516b202943664065871a019404a80a50d9200043258194814b06f40cd8bd4812b195c0cf86c9037a2f52032c8b10bfa307c032820d008d021e0ab809480cb10d417185810d620db40ef811500ca1d7420c89d90fba09ec18985b7040e082407d808681071ac443c88650242044202ec00300ea1a4c027837f026a0424432405b800601d4349804f0cfe1ac40f7805b00ba0ce409a88bd035e1b242768b9d0cae048c000405d8cfe21ec43281270281016e001807500b61a4c02786b100ba008a03fc6b1067204d44fc88c08047008c5ce405d8be617e4460405b8cfe175427c8210807b207419c8824804704d402f40038cfe000c16e80b1027a0dda001c00300460cd445a4023800620ec01e82290c721ac419588ef040a01744fc85f307820cdc27b812112ba21cc171809300b603dc069876f0f4e2f340118701038a089c67e89fe80bb00f41148003065623bc102821f0c7202f40a48a7512ba1f943b9805b866e02bc439403d8cfe000c349826b14c21b2c48c838d078604f405888ef05d6084c32f865d0be617e40ed8613017a22d455b846d0ed500ee4c98cc710fd000e01d803d017a17cc0018629033e1982001c05b0c8a00ec01e80bd0be60cd433f80030556003c00b80190cf208542d282c10b51000e325803d007602f42f9867f00060174109866080bb00f401d86270179016e01e803b017a17cc50b403d866a0cdc195803b07ee02c413483f9007a284c4608b27015500f60b682291af610f201dc10d087a040c10f816d0bc607641ed86b1066e00f41718205180600ec02e887b17e602dc1dd826301fa1f94145805b13f60e240da808280bb0434081843d043e05b401e8225066e0cac13780cb01261544116403d866e0cac086843d0206087c0b6867f11ee21a41378093007a032c2d0403d886a07642c085e30a0201745d8841904c6080c0ff88eb007a0d7c1858ae70eca1c6c382811d014a03c201ec82d11d61684092843503b216042f1850100ba2ec42098263040601fc094837304361d7469e8ae7007a18540bf818506f9043619a832b066e04340498137115609bc434413786560cdc0868093082a0cd42cc867f0d26) (ReplayFast.packedGroup 6 0x1b24338861106a200d401f86050d1605bc00080490dee10d427c849f07a605dc2ec86990efe202c060870518fa04aa024c6450006187c08c80150d9e1abc36486710c220d4401a803f0d16006c06b8243005e24bc09d891e806b263401a8924802b187c322800303ca0834551865d04e2005414486110b1e0a1200ac6450c3e083432e81e504e202c400180150d160cf200ac60f03ca191430f820d0cba02c414e81d7023209dc23886cb0d5e09040d883d3002a0bd404740478c3e197436486cf0d5e19c414f861106a205340c0824e807f03744ae80470d9e00fc493813d04260b7432e861f0079011e06e803d0c3e03740f2820d0302196432e81d7000e09c4058892706e20604003861f0006265c28286af03760a142c780d9011900fe00180dd132e006c3648219158e20344fd81810bd6001a01ec0c3031234e201dc1cb081213dc27d82f70f9100ae05a892e80530dcc19988b500660ca44554023882a0c2410787650cd2278c680401d8a0a0ccc45a400b805200ac00e80230372002a011c0c3031201ca00ec01d06e629ca00ec119131e008c46381d1003a0b8c18189bf10060a444b3402186da0082019c5df00dd008e0a38333126100861b98033000d007648080211262008c19488848013163c313828103da007418b80d100120d6c0f380de8057008c4424029800626b2012c1a503a5001e05d80250006229400389df0052222c14082f30056223c1bd832705860ca4486886300ce14240698811063500ae00380291116009414388a707920e62014c025097e00ec2cc802b114e047c447803d000e00a400188a50bc2277c4018a55101a1cd439689fb100220544ec83431122208417189e515da2c4c0ec80d3019200fc1d583ad008e2bec15181fd0dbe1d243bb83750f4a0ae4122813f0136061c136404783b20c3c08086d104561c4404f8324807f1ffc40781fd04021b7c37187770fe61c441ba81010f4a018c31f86c50cc61a9c5d58617073900f601d8003114a277c40189c909f612b417688948077228401284bf085100ae00381c9004a0be40148003114a277c40689fb000e0b8c592821706be223c1dc81aa8053000c45289df101a27ec012888700520b8c01588a102ce0db418181c5154203b2015c029110e000c45289df101a27ec01284bf0b32045408f88a703220782014c887111e0ccc443888f000e00a4171837b000622944ef880d0dea27ec1a184bf1122208443182c50a12034c1838a1305b20ff4450817d03be046c1ba80ef053500a6171800706f6000c45289df101a27ec40089d9004a0e3404b87ff05ae07ec0148307038a284c14688a10472077c0538191020d00a6069833310c5001e44680250006229400388a10052223c4ef880d13f62a240e2801c80532234172802b06be000c45284bf04b2277c014880d111627ec592803b0589001e015888d000622940038259018e277a003c88d05ca0d7c0128003114a2244410888f005e218c4ef8801101a27ec3328b131512278444381cf015a001c390873b007a1dd44ec82e5071e0c441058081058e0a3c09c86ab069100ae446802b114e038c01f888b05d60e940128003114a2244410836713be200440689d90eea27ec2ca82b302c627c403489e1047a1cdc2cd403f81c600a4446402b804a006c35784890a5e06a2012c02b004a223c481836d039100ae012888f000622944ef803f1142174c25f8039114e030c0c4889904ee227427d802b112900fe01f8047000622944ef880d13f6328c0e280c300e20af2023c025111e12fc01c88a70006229401f89df1002276444385db02e2014c446863901ba227427d8ccd01ca05ac408403f80062294012888f13be20344fd88010f6a12fc01c88a711161a2c01788631122208401f88870bb622540f7850504ae22742568c0501d20a6458d81690cd6162407f8304807f0094447802f10c600f6196888a80530d9c1728003114a12fc4ef880d13f60b1455c832d110d0096014888d004a00341b382e50006229425f89df101a27ec1628ab9007500a6012859915420702012c179004a221c1938003114a009444589df101a27ec450803b10c6223421c81b5005100ee1998886804b000c4528a8f111a000c45288a10ba600ec45380251116081402982eb13be18e440089d9156e0c541c6827f113a04b407b8060804b22340128cd705be01ec29788988077223400188a51142174c0db888b03b20ca402f82e505b5009645081d900062294172836715c9008e011835f0302229c1b980e28047000c4d68119131e008c18e88c6804704644c78003135a008c4d3804912cd008e08c898f005e24c40118439064e2402011c9670232263c00189ad137e200c56384288043000c0a389ac8017051c49840038006002c0d140038042000c34980228017008400186930016008e03a81190365002e023832b007a008c01081ef001600ec012896111de257401f80b90125009601d800b065600f40118021004a23ec47b823304de024a012c03b0016011c012803d164e008c010800305c608140a5873d0e7e27644df804f047e266415382ca809f0b8c0f7832b0046008405c80f301a60c1a01dc00b008e009401e8b270656008c01088c1115622d445e82330126034c125400b808e009401e8b270656008c00588c1115622d4649804e8017))) (q (q (ReplayFast.packedGroup 6 0xdec008805f0032004c00b401980be32cc12c837b030204640038c110d3220344fd8b8515f201f4456401798221a6440689fb046d00460078181000e002465980010c3e0464233801101a2012c11d841d065209641bd835f0016006400b8006803323d447788ab043614140e34017964e07c43ae877505660f9a008c00f0302001c0048cb304b20dec1af81190002002c00880070652005c00d88ef043614140e388ef0a0a0064455401b8036242406c83a5139a1d744df89d910062cec00e8698803703644e689c1158d005e2fe88471276243c4ad82e511ea03cc1d288bb002626242c08045036a185c3ae87630eea273c68180c48023003c0c0800700120ca4659825906f60d7c0c08007023200040058011002e22ac47a88f709f60066009802911f5005e000800b023206040038cb306be0dec12c8011002e036410d8305137e200c34c8ac70df1005e08c88bb130a004c4ad898909fe00ca008c011002e243c59288d11459005e02980d900fa0744520875d0d6a0872008c21f11ea23dc10d8cd509f62b92004c00f0232000c4c68011001223144b285070666017a009c61f08ce163c0d040098c3e0464001898d0026269435781b906be0024207839712ca141c2258b5b1aee017a004c61f0232000c4c680d9002606e40e881c11232069c3b186f10eca278c00f875d0eea0b94357835f134a216c4a785fd07b6000400584cb0cd212b425784b1002e00640188009074e0ea4499837c8033074415c806b02a202741184009825e1dd417281d1043e000c42d894f00620e941d3834511fe0bfc00480590dbd005e036802d029e054402a8051009a04bc0c7850d0f221cc2009c61f0232000c4c680d910b617f4000800b03b20a4c48c86a905ca0da40d3875d0eca1d8c3ba89e3139e004c334858101a208ec1a781330262132c20a841b083e0d92009c1ad0982167a008c00f0c3e041400783690026017c17281190006263406c81b9002e00444d2401786d20b9406c800310b6253c2fe858f002e0c243ae87650ec6007c4f186f118562f7426684c7081e19a454a83970bea23144b2805701b60a8200bc0030031004e00781190006263406c8013134a06e42c78017034e00660e281d1149a231200bc0010016000c3ae876513b2278c26684c7081e12ac2568a95072e265c2fa81ef04462b644628a2d11fd004e08c8003131a03642cc832911fe0ccc4e688c513f6056404589648023077c0118964801f000c007818913d5003e0d1800f06e60af2007c00f004206240fc400f801e07441728ae50312009408c827c801f06245ea86ed002e003c00c80130666017c008810b101a200c4fd89c900360dec1c38a4515f2001a00dc6ed14260af408c827d1ad20334569401385b2008400c800f002e085420481f5072e0a340098d690cc21f3c10980270666006a013c1c503be09640c08b05020d006e0078019002e004402f82e30346006c03740258a0a1bb2010c62d0232056c5ca81910c26077c1ae86ec80370b6c01040158c5a2e54006c5df0dd9000600681910c5a005400180c305522e5400c800f002e07d4204800101ae004400d85d10ba60cba00dc0c3023209f415e80cd06e60282000c015001a18b4061800f0032005c20481cb172a000c154811900020ccc15d8bd50bc2006a006c001001a046400180150186062415e827d13d600640078017039607d420480d9057600f427d8a91066627245ea88030d32176c1ef400d81ae009c0008025032e030c0068119002a000c0c482bd04fa27ac00c800f002e2f5407c82d903c235a43768155038602140ef81650f61009e08c8001002a000c0cf8213027a0e640af820d018609f401e82df13d61bb409d87ce8037030c15e827d003600f2006c0d70002000c08c80150186062415e827d13d61bb40668507052209bc18d8d6903a20032012c2cd16c9006e66489ea8003062400a80350232030c3fd800313d600040d78d3909f607940078019002e07d4106801b004a107403c81f704520b3c6b48bd50ba219740eb81fb055e00ba012c0150186000437681190ff606bc69c84ad0006009c4f5401b8002005408c80c3035e34e45c8868b00361f3a000c015018604645c880010d161a243e7803d00371fec00189eb09f6038415e40018036005400180c313d600d408c87fb001e006400b840903ea08540e58b91006e0094364803b09d6192c01e81950dda00042ec82110cae16946b44035806a000c06182a8806b010401f819103be00d2020c62d002a01040d781bd1a7213fc3764041802a046437b850504f900d601a8613007e174c655403f8c5a189c00a80c31ad100d60c8862d002a000c17c801b05e206f458c82a9172a006400780171a7207d4204832f059e05d42e881fb0dda2f5427f8034804b05ec0124035856e00be0ea8a70804b0054012801b002a000c0178015006a05cc13e4035802a016c13e402f805e017c11186f70186062415e803d009227aa012c189048d00563228015004a088402340258c8a00543678035004a04f201ac61f0c8a00543648181000e1b3c35786710c220d44345801b0232000c01a803f0dee010447f80498bb23322020c0150c8a000c30f81190d9e1abc36486710c220d4401a803f0dee13e42568181000e0124020892e8093005400d86450006187c08c86cf0d5e) (ReplayFast.packedGroup 3 0x203465740118002002c0018043023200ac0098099115d003e00480010016000c01587b702320034002811f123e000400580030056141420a8181000e0364519400580562494423893b000a30440ae824c801b24ac08f89888013000c00485d1001a0aa400782d90cc225940cf89eb009604642ea80131349003e001800d0012231400782e7001217440a1400f80061082006c009001a0d4c08c8429001a00240078d211181003e00680090bc22d12006c1190012003c0258015001e012c16c80090ba21984214819f001a35a2007c2d9001217442ec85d303ba19844b0819f00261bb2004c00f0232060400380091966)) (q (ReplayFast.packedGroup 1 0x1408f891f0a0a003406c8076801f0984000800b00060024015800f0c4e060408c80430d5e001c1af80110072211c49d8015002622ea00ac6d3017e) (ReplayFast.packedGroup 0 0xc30232060400380010016000c004802b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862843 : (runProg 6 (evenMask 217) (s1862843,get4 s1862843 0) p1862843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h48 h58 h59 h92 h100 h110 h120 h122 h125 h126 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,Z922,(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z314 7),Z3955,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1127,(R u110 (R u101 Z1933 101) 110),(R u121 Z3027 121)⟩,⟨⟨Z515,Z4049,Z515,Z515⟩,(R (R u26 Z1309 26) u28 28),Z2232,Z3385⟩,⟨⟨Z761,Z4130,Z761,Z761⟩,(R u126 Z1536 126),(R u57 Z2490 57),Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3897,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,Z1734,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z341 7),Z3974,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1165 71),(R (R Z2035 u48 48) u56 56),(R u92 Z3098 92)⟩,⟨⟨(R Z572 u28 28),Z4068,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1374 92),Z2268,Z3445⟩,⟨⟨Z802,(R Z4152 u48 48),Z802,Z802⟩,Z1564,(R Z2566 u58 58),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3918,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,Z1817,(R Z2830 u56 56)⟩,⟨⟨Z440,Z3993,Z440,Z440⟩,(R Z1206 u56 56),Z2119,(R Z3234 u59 59)⟩,⟨⟨Z635,Z4088,Z635,Z635⟩,(R u92 (R Z1446 u90 90) 92),(R u126 (R u110 Z2365 110) 126),Z3510⟩,⟨(R u65 Z856 65),Z1588,Z2623,Z3750⟩⟩,⟨⟨⟨Z163,Z3938,Z163,Z163⟩,Z1078,(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z470,Z4012,Z470,Z470⟩,Z1235,(R Z2193 u59 59),Z3322⟩,⟨⟨(R u7 Z713 7),(R Z4108 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u26 Z1501 26),(R Z2406 u48 48),Z3566⟩,⟨Z883,Z1610,Z2662,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),Z3961,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),(R u110 (R u101 Z1939 101) 110),(R u121 Z3037 121)⟩,⟨⟨Z529,(R Z4053 u100 100),Z529,Z529⟩,(R (R u26 Z1313 26) u58 58),Z2239,Z3408⟩,⟨⟨Z772,Z4134,Z772,Z772⟩,(R u126 Z1546 126),(R u57 Z2503 57),Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,Z989,Z1757,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z368 71),Z3980,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1172 71),(R Z2059 u100 100),(R u57 Z3118 57)⟩,⟨⟨(R u92 Z592 92),(R Z4072 u48 48),(R u92 Z592 92),(R u92 Z592 92)⟩,(R u92 Z1426 92),Z2276,Z3456⟩,⟨⟨Z810,Z4159,Z810,Z810⟩,Z1569,(R Z2591 u122 122),Z3689⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,Z1053,Z1828,(R u120 Z2837 120)⟩,⟨⟨(R u26 Z450 26),Z4000,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1213,(R Z2141 u58 58),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z664,Z4092,Z664,Z664⟩,Z1469,(R u126 (R u110 Z2369 110) 126),Z3521⟩,⟨(R u26 Z866 26),Z1592,Z2643,Z3756⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3943,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1095,(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨⟨(R Z491 u90 90),Z4035,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 (R u26 Z1245 26) 57),Z2207,Z3328⟩,⟨⟨(R u7 Z723 7),Z4114,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u26 Z1506 26),Z2415,Z3572⟩,⟨Z902,(R Z1627 u28 28),Z2675,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z948,Z1723,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z330 71),Z3966,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1143 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z3041 121)⟩,⟨⟨Z541,Z4057,Z541,Z541⟩,(R (R Z1363 u28 28) u59 59),Z2252,Z3427⟩,⟨⟨Z785,(R Z4140 u48 48),Z785,Z785⟩,Z1555,(R u121 Z2523 121),Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z996 u28 28),(R Z1761 u100 100),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z392 1),Z3985,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1183,(R u57 Z2074 57),Z3211⟩,⟨⟨Z605,Z4078,Z605,Z605⟩,(R u92 Z1430 92),(R u110 (R u101 Z2307 101) 110),Z3471⟩,⟨(R u1 Z827 1),Z1579,Z2604,Z3713⟩⟩,⟨⟨⟨Z155,(R Z3926 u48 48),Z155,Z155⟩,Z1060,Z1841,Z2850⟩,⟨⟨Z455,Z4004,Z455,Z455⟩,Z1222,(R u110 Z2148 110),(R Z3263 u125 125)⟩,⟨⟨(R Z678 u46 46),Z4098,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1475,(R u126 (R u110 Z2374 110) 126),Z3534⟩,⟨(R u26 Z875 26),Z1598,Z2647,Z3775⟩⟩,⟨⟨⟨Z284,Z3947,Z284,Z284⟩,Z1103,(R u101 Z1901 101),(R u121 Z2936 121)⟩,⟨⟨Z497,Z4039,Z497,Z497⟩,(R u57 Z1253 57),Z2220,Z3335⟩,⟨⟨(R u71 Z742 71),(R Z4118 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1514,Z2427,Z3578⟩,⟨(R Z911 u90 90),(R Z1632 u28 28),Z2682,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,Z961,Z1728,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z334,Z3970,Z334,Z334⟩,(R u7 Z1149 7),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨(R Z567 u28 28),Z4062,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1368 92),Z2259,Z3434⟩,⟨⟨Z795,Z4146,Z795,Z795⟩,Z1559,Z2541,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3914,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1019,Z1788,Z2806⟩,⟨⟨(R u65 Z415 65),Z3989,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1194,(R u121 Z2102 121),Z3226⟩,⟨⟨(R Z621 u5 5),Z4082,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 Z1440 92),(R u101 Z2320 101),Z3501⟩,⟨(R u65 Z847 65),Z1583,(R Z2616 u59 59),Z3721⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,(R Z1073 u69 69),(R u37 Z1873 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u26 Z459 26),Z4008,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u120 Z1226 120),Z2179,Z3318⟩,⟨⟨Z684,(R Z4104 u100 100),Z684,Z684⟩,(R Z1497 u125 125),Z2394,Z3548⟩,⟨(R u26 Z879 26),Z1605,Z2655,Z3782⟩⟩,⟨⟨⟨Z290,Z3951,Z290,Z290⟩,Z1121,(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨⟨Z505,(R Z4043 u48 48),Z505,Z505⟩,(R u121 Z1279 121),Z2225,Z3351⟩,⟨⟨(R u71 Z749 71),Z4122,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1529,(R u110 Z2463 110),Z3609⟩,⟨(R Z916 u90 90),(R u92 Z1643 92),(R u120 Z2691 120),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,Z924,(R u37 (R u1 Z1677 1) 37),(R u37 Z2712 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3957,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1128,(R u101 Z1934 101),(R u121 Z3028 121)⟩,⟨⟨Z519,Z4050,Z519,Z519⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2233,Z3386⟩,⟨⟨Z764,Z4131,Z764,Z764⟩,Z1540,(R u57 Z2493 57),Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3898,(R u1 Z38 1),(R u1 Z38 1)⟩,Z973,Z1735,(R u126 Z2784 126)⟩,⟨⟨(R u7 Z342 7),Z3975,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),(R u120 Z2051 120),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u92 Z578 92),Z4069,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1379,(R Z2270 u100 100),Z3446⟩,⟨⟨Z803,Z4153,Z803,Z803⟩,Z1565,(R Z2567 u58 58),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),Z1820,(R u120 Z2833 120)⟩,⟨⟨(R u26 Z443 26),Z3994,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1209,Z2126,(R Z3236 u59 59)⟩,⟨⟨(R Z647 u69 69),(R Z4089 u48 48),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1447,(R u110 Z2366 110),Z3512⟩,⟨Z859,Z1589,Z2633,Z3752⟩⟩,⟨⟨⟨Z164,Z3939,Z164,Z164⟩,Z1088,(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z477,Z4014,Z477,Z477⟩,(R u57 (R u26 Z1239 26) 57),(R Z2194 u59 59),Z3323⟩,⟨⟨(R u7 Z714 7),(R Z4109 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1502,Z2409,Z3568⟩,⟨(R u26 Z884 26),Z1615,Z2663,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,Z940,(R u101 (R u65 Z1703 65) 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z322 71),Z3963,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),(R u110 (R u101 Z1940 101) 110),(R u121 Z3038 121)⟩,⟨⟨Z535,Z4054,Z535,Z535⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2243,Z3412⟩,⟨⟨Z775,Z4135,Z775,Z775⟩,(R Z1547 u90 90),Z2511,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z992 u28 28),Z1758,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z370 71),Z3982,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),Z2064,(R u57 Z3124 57)⟩,⟨⟨Z594,Z4073,Z594,Z594⟩,(R u92 Z1427 92),(R u37 Z2290 37),Z3458⟩,⟨⟨(R u1 Z814 1),Z4161,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1571,(R Z2592 u122 122),Z3707⟩⟩,⟨⟨⟨Z152,Z3923,Z152,Z152⟩,Z1054,Z1833,(R u120 Z2841 120)⟩,⟨⟨(R u26 Z452 26),Z4001,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u120 Z1215 120),(R (R Z2142 u46 46) u58 58),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z673,Z4093,Z673,Z673⟩,Z1470,(R u110 Z2370 110),Z3524⟩,⟨(R u26 Z869 26),Z1594,Z2644,Z3757⟩⟩,⟨⟨⟨Z261,Z3944,Z261,Z261⟩,Z1098,(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨⟨Z493,Z4036,Z493,Z493⟩,(R u57 Z1248 57),Z2217,Z3331⟩,⟨⟨(R u7 Z725 7),Z4115,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1508,Z2418,Z3574⟩,⟨Z903,(R Z1628 u28 28),Z2677,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,Z950,Z1724,Z2753⟩,⟨⟨(R u71 Z331 71),Z3967,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1973 7) 37),Z3052⟩,⟨⟨Z546,(R Z4058 u48 48),Z546,Z546⟩,(R (R Z1364 u28 28) u59 59),Z2253,Z3430⟩,⟨⟨Z787,Z4141,Z787,Z787⟩,Z1556,(R u121 Z2525 121),Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1001 92),Z1765,(R u126 Z2796 126)⟩,⟨⟨(R u1 Z398 1),Z3986,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R u57 Z2076 57),Z3219⟩,⟨⟨Z609,(R Z4079 u100 100),Z609,Z609⟩,(R u92 Z1437 92),(R u110 (R u101 Z2311 101) 110),Z3472⟩,⟨Z833,Z1580,Z2607,Z3715⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,Z1067,Z1842,Z2858⟩,⟨⟨(R u26 Z456 26),(R Z4005 u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u120 Z1223 120),(R u110 Z2154 110),Z3271⟩,⟨⟨Z680,Z4101,Z680,Z680⟩,Z1487,(R u126 (R u110 Z2375 110) 126),Z3536⟩,⟨Z876,Z1600,Z2649,Z3776⟩⟩,⟨⟨⟨Z285,(R Z3948 u100 100),Z285,Z285⟩,Z1104,(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121)⟩,⟨⟨Z499,Z4040,Z499,Z499⟩,(R u121 Z1274 121),Z2221,Z3337⟩,⟨⟨(R u71 Z745 71),(R Z4119 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u26 Z1517 26),Z2430,Z3579⟩,⟨(R Z912 u90 90),(R u92 Z1633 92),(R u120 Z2684 120),Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3892,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z964,Z1729,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u7 Z335 7),Z3971,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1151,(R u101 (R u71 Z1999 71) 101),(R (R Z3078 u28 28) u58 58)⟩,⟨⟨(R Z569 u28 28),Z4064,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1369 92),Z2261,Z3437⟩,⟨⟨Z797,(R Z4147 u48 48),Z797,Z797⟩,Z1560,(R Z2562 u58 58),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3915 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,Z1791,Z2817⟩,⟨⟨(R u65 Z424 65),Z3990,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1196,(R u121 Z2106 121),Z3231⟩,⟨⟨(R Z625 u5 5),Z4085,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u92 (R Z1441 u90 90) 92),(R u110 Z2356 110),Z3505⟩,⟨(R u65 Z849 65),Z1584,(R Z2618 u59 59),Z3722⟩⟩,⟨⟨⟨Z160,Z3933,Z160,Z160⟩,(R Z1075 u69 69),(R u37 Z1874 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u26 Z460 26),Z4009,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u120 Z1227 120),Z2185,Z3319⟩,⟨⟨Z699,(R Z4105 u100 100),Z699,Z699⟩,(R Z1498 u125 125),Z2395,Z3550⟩,⟨Z880,Z1606,Z2656,Z3783⟩⟩,⟨⟨⟨Z293,Z3952,Z293,Z293⟩,Z1123,(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨⟨Z509,Z4044,Z509,Z509⟩,(R u121 Z1280 121),Z2226,Z3353⟩,⟨⟨(R u71 Z751 71),Z4123,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u126 Z1530 126),(R u110 Z2472 110),Z3610⟩,⟨Z917,Z1646,(R Z2697 u100 100),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,Z926,(R u37 (R u1 Z1678 1) 37),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z319 71),Z3959,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1129,(R u110 (R u101 Z1936 101) 110),(R u121 Z3029 121)⟩,⟨⟨Z523,Z4051,Z523,Z523⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2237,Z3388⟩,⟨⟨Z769,Z4132,Z769,Z769⟩,(R u126 Z1541 126),(R u57 Z2497 57),Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3899,(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,Z1737,(R u126 Z2788 126)⟩,⟨⟨(R u7 Z343 7),Z3977,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),(R u120 Z2053 120),(R u57 Z3116 57)⟩,⟨⟨(R u92 Z588 92),Z4070,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1393,(R Z2271 u100 100),Z3449⟩,⟨⟨Z804,Z4155,Z804,Z804⟩,Z1566,(R Z2588 u122 122),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3920,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1049 u5 5),Z1822,(R u120 Z2834 120)⟩,⟨⟨Z444,Z3996,Z444,Z444⟩,Z1210,(R (R Z2138 u46 46) u58 58),(R Z3237 u59 59)⟩,⟨⟨Z652,(R Z4090 u48 48),Z652,Z652⟩,Z1461,(R u126 (R u110 Z2367 110) 126),Z3514⟩,⟨Z864,Z1590,Z2641,Z3753⟩⟩,⟨⟨⟨Z178,Z3940,Z178,Z178⟩,Z1089,(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨Z479,Z4016,Z479,Z479⟩,(R u57 (R u26 Z1242 26) 57),(R Z2195 u59 59),Z3325⟩,⟨⟨(R u7 Z716 7),(R Z4111 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1503,Z2411,Z3569⟩,⟨Z891,Z1616,Z2667,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,Z943,(R u101 (R u65 Z1704 65) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z327 71),Z3964,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),Z1958,(R u121 Z3039 121)⟩,⟨⟨Z538,Z4055,Z538,Z538⟩,Z1341,(R Z2248 u48 48),Z3424⟩,⟨⟨(R Z780 u48 48),Z4137,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1553,(R u121 Z2516 121),Z3635⟩⟩,⟨⟨⟨Z61,Z3905,Z61,Z61⟩,(R Z994 u28 28),(R Z1759 u100 100),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z386,Z3983,Z386,Z386⟩,(R u71 Z1175 71),(R u57 Z2067 57),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨Z599,Z4074,Z599,Z599⟩,(R u92 Z1428 92),(R u37 Z2294 37),Z3463⟩,⟨⟨(R u1 Z817 1),Z4166,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1572,(R Z2593 u122 122),Z3708⟩⟩,⟨⟨⟨Z153,Z3924,Z153,Z153⟩,Z1056,Z1839,Z2843⟩,⟨⟨Z453,Z4002,Z453,Z453⟩,(R u120 Z1217 120),(R (R Z2143 u46 46) u58 58),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R Z675 u46 46),Z4094,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1471,(R u126 (R u110 Z2371 110) 126),Z3530⟩,⟨Z871,Z1595,Z2645,Z3763⟩⟩,⟨⟨⟨Z264,Z3945,Z264,Z264⟩,Z1099,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨Z494,Z4037,Z494,Z494⟩,(R u57 Z1250 57),Z2218,Z3333⟩,⟨⟨Z728,Z4116,Z728,Z728⟩,(R u26 Z1511 26),Z2420,Z3575⟩,⟨Z906,(R Z1629 u28 28),(R u120 Z2678 120),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1726,Z2760⟩,⟨⟨(R u71 Z332 71),(R Z3968 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3074 u28 28) u58 58) u59 59)⟩,⟨⟨Z547,Z4059,Z547,Z547⟩,(R (R Z1365 u28 28) u59 59),Z2255,Z3432⟩,⟨⟨Z791,Z4142,Z791,Z791⟩,Z1557,(R u121 Z2529 121),Z3649⟩⟩,⟨⟨⟨Z87,Z3910,Z87,Z87⟩,(R u92 Z1005 92),Z1773,(R u126 Z2797 126)⟩,⟨⟨(R u1 Z405 1),(R Z3987 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1187,(R u57 Z2080 57),Z3220⟩,⟨⟨Z611,(R Z4080 u100 100),Z611,Z611⟩,(R u92 Z1438 92),(R u101 Z2313 101),Z3477⟩,⟨(R u65 Z840 65),Z1581,Z2613,Z3716⟩⟩,⟨⟨⟨Z157,Z3928,Z157,Z157⟩,(R Z1070 u69 69),Z1843,(R u120 Z2886 120)⟩,⟨⟨(R u26 Z457 26),Z4006,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u120 Z1224 120),(R Z2167 u122 122),(R (R (R Z3288 u48 48) u56 56) u62 62)⟩,⟨⟨(R u110 Z682 110),Z4102,(R u110 Z682 110),(R u110 Z682 110)⟩,(R Z1495 u125 125),(R u110 Z2377 110),Z3545⟩,⟨Z877,Z1603,Z2650,Z3778⟩⟩,⟨⟨⟨Z287,Z3949,Z287,Z287⟩,Z1107,Z1905,(R u121 Z2938 121)⟩,⟨⟨Z500,Z4041,Z500,Z500⟩,(R u121 Z1276 121),Z2222,Z3339⟩,⟨⟨(R u71 Z746 71),Z4120,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1524 u62 62),Z2432,Z3589⟩,⟨(R Z914 u90 90),Z1634,(R u120 Z2686 120),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3895,Z35,Z35⟩,Z966,Z1730,(R u120 Z2780 120)⟩,⟨⟨(R u7 Z339 7),Z3972,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),(R u92 Z3087 92)⟩,⟨⟨(R Z570 u28 28),Z4066,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 Z1372 92),Z2262,Z3439⟩,⟨⟨Z798,(R Z4148 u48 48),Z798,Z798⟩,Z1562,(R Z2563 u58 58),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3916 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1025,(R Z1813 u100 100),Z2824⟩,⟨⟨(R u65 Z431 65),Z3991,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1199,Z2112,(R Z3232 u59 59)⟩,⟨⟨Z628,Z4086,Z628,Z628⟩,(R u92 (R Z1442 u90 90) 92),(R u126 (R u110 Z2358 110) 126),Z3508⟩,⟨(R u65 Z853 65),Z1585,(R Z2619 u59 59),Z3724⟩⟩,⟨⟨⟨Z161,Z3934,Z161,Z161⟩,Z1076,(R u37 Z1883 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z462,(R Z4010 u48 48),Z462,Z462⟩,(R u120 Z1228 120),Z2188,Z3320⟩,⟨⟨(R u7 Z707 7),(R Z4106 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1499 u125 125),Z2401,Z3563⟩,⟨(R u26 Z881 26),Z1608,Z2657,Z3784⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3953 u48 48),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1124,(R u37 Z1912 37),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,(R Z1282 u90 90),Z2227,Z3382⟩,⟨⟨Z758,Z4126,Z758,Z758⟩,Z1534,(R Z2486 u128 128),Z3613⟩,⟨Z919,(R Z1656 u128 128),Z2700,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,(R u101 (R u65 Z1692 65) 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z320 71),Z3960,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),(R u101 Z1937 101),(R u121 Z3036 121)⟩,⟨⟨Z526,Z4052,Z526,Z526⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2238,Z3390⟩,⟨⟨Z770,(R Z4133 u48 48),Z770,Z770⟩,(R u126 Z1542 126),(R u57 Z2499 57),Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3900,(R u1 Z43 1),(R u1 Z43 1)⟩,Z986,Z1755,(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R u71 Z361 71),Z3979,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1171 71),(R u120 Z2057 120),(R u57 Z3117 57)⟩,⟨⟨(R u92 Z591 92),Z4071,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 Z1425 92),(R Z2275 u100 100),Z3454⟩,⟨⟨Z807,Z4157,Z807,Z807⟩,Z1568,(R Z2589 u122 122),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,Z1827,(R u120 Z2836 120)⟩,⟨⟨(R u26 Z446 26),Z3998,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u120 Z1212 120),(R (R Z2140 u46 46) u58 58),Z3257⟩,⟨⟨Z653,Z4091,Z653,Z653⟩,Z1468,(R u110 Z2368 110),Z3515⟩,⟨Z865,Z1591,Z2642,Z3754⟩⟩,⟨⟨⟨Z181,Z3941,Z181,Z181⟩,Z1092,(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨Z481,Z4034,Z481,Z481⟩,(R u57 (R u26 Z1244 26) 57),Z2201,Z3327⟩,⟨⟨(R u7 Z722 7),(R Z4113 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u26 Z1505 26),Z2414,Z3570⟩,⟨Z894,Z1620,(R u120 Z2674 120),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,Z1712,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z328 71),Z3965,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1141 7),(R u37 (R u7 Z1962 7) 37),(R u121 Z3040 121)⟩,⟨⟨Z540,Z4056,Z540,Z540⟩,Z1358,Z2250,Z3425⟩,⟨⟨(R Z783 u48 48),Z4139,(R Z783 u48 48),(R Z783 u48 48)⟩,Z1554,(R u121 Z2519 121),Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z995 u28 28),(R Z1760 u100 100),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u1 Z389 1),Z3984,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,(R u57 Z2070 57),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z602,Z4076,Z602,Z602⟩,(R u92 Z1429 92),(R u110 (R u101 Z2304 101) 110),Z3469⟩,⟨(R u1 Z823 1),Z1577,Z2594,Z3712⟩⟩,⟨⟨⟨Z154,(R Z3925 u48 48),Z154,Z154⟩,Z1058,Z1840,Z2847⟩,⟨⟨(R u26 Z454 26),Z4003,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u120 Z1221 120),(R u110 Z2144 110),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z677 u46 46),Z4097,(R Z677 u46 46),(R Z677 u46 46)⟩,Z1472,(R u126 (R u110 Z2372 110) 126),Z3531⟩,⟨(R u26 Z873 26),Z1597,Z2646,Z3767⟩⟩,⟨⟨⟨Z267,Z3946,Z267,Z267⟩,Z1102,(R u101 Z1899 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z496,(R Z4038 u100 100),Z496,Z496⟩,(R u57 Z1251 57),Z2219,Z3334⟩,⟨⟨(R u71 Z739 71),Z4117,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u26 Z1512 26),Z2424,Z3577⟩,⟨Z909,(R Z1631 u28 28),(R u120 Z2680 120),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,Z958,Z1727,Z2772⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3969,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3075 u28 28) u58 58) u59 59)⟩,⟨⟨Z557,Z4060,Z557,Z557⟩,(R (R Z1366 u28 28) u59 59),Z2256,Z3433⟩,⟨⟨Z794,Z4144,Z794,Z794⟩,Z1558,(R u121 Z2532 121),Z3651⟩⟩,⟨⟨⟨Z88,Z3913,Z88,Z88⟩,(R u92 Z1007 92),Z1787,(R u126 Z2799 126)⟩,⟨⟨Z410,Z3988,Z410,Z410⟩,Z1193,(R u121 Z2093 121),Z3221⟩,⟨⟨(R Z620 u5 5),Z4081,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u92 Z1439 92),(R u101 Z2317 101),Z3500⟩,⟨(R u65 Z843 65),Z1582,(R Z2615 u59 59),Z3718⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,(R Z1072 u69 69),Z1844,(R u120 Z2891 120)⟩,⟨⟨Z458,Z4007,Z458,Z458⟩,Z1225,Z2170,Z3317⟩,⟨⟨Z683,(R Z4103 u100 100),Z683,Z683⟩,(R Z1496 u125 125),Z2382,Z3547⟩,⟨(R u26 Z878 26),Z1604,Z2651,Z3780⟩⟩,⟨⟨⟨Z288,Z3950,Z288,Z288⟩,Z1113,(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,(R u121 Z1277 121),Z2223,Z3341⟩,⟨⟨(R u71 Z748 71),Z4121,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1528,(R u110 Z2462 110),Z3601⟩,⟨(R Z915 u90 90),(R u92 Z1637 92),Z2688,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3896,(R u1 Z36 1),(R u1 Z36 1)⟩,Z970,Z1732,(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨(R u7 Z340 7),(R Z3973 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),Z2011,(R u92 Z3088 92)⟩,⟨⟨(R Z571 u28 28),(R Z4067 u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 Z1373 92),Z2265,Z3443⟩,⟨⟨Z800,(R Z4150 u48 48),Z800,Z800⟩,Z1563,(R Z2565 u58 58),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3917,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1028,(R Z1814 u100 100),(R Z2829 u56 56)⟩,⟨⟨Z436,(R Z3992 u48 48),Z436,Z436⟩,(R Z1205 u56 56),Z2117,(R Z3233 u59 59)⟩,⟨⟨Z631,Z4087,Z631,Z631⟩,(R u92 (R Z1444 u90 90) 92),(R u126 (R u110 Z2361 110) 126),Z3509⟩,⟨(R u65 Z854 65),Z1586,(R Z2620 u59 59),Z3727⟩⟩,⟨⟨⟨Z162,Z3937,Z162,Z162⟩,Z1077,(R u37 Z1885 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z467,Z4011,Z467,Z467⟩,Z1229,(R Z2191 u59 59),Z3321⟩,⟨⟨(R u7 Z710 7),(R (R Z4107 u48 48) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1500,(R Z2404 u48 48),Z3564⟩,⟨(R u26 Z882 26),Z1609,Z2661,Z3786⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3954,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1126,(R u101 Z1932 101),(R u121 Z3026 121)⟩,⟨⟨Z514,Z4047,Z514,Z514⟩,(R u26 Z1305 26),Z2231,Z3384⟩,⟨⟨Z759,Z4127,Z759,Z759⟩,(R u126 Z1535 126),Z2488,Z3614⟩,⟨Z921,(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862843 ok1862843)
