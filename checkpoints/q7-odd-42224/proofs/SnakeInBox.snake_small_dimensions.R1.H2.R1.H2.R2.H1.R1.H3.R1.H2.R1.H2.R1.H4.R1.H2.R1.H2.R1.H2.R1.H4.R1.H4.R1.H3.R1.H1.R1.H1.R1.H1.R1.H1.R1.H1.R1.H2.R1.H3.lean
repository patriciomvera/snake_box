import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (lf 125906229436579) (lf 1679555) (lf 139104396091565)) (node (node (lf 1433759) (lf 138548935098396) (lf 1433759) (lf 1433759)) (lf 97318390243469) (lf 999917878962077846) (lf 1024123)) (node (node (lf 100615985504407) (lf 589891) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 9298167940976811278492) (lf 3211535)) (node (lf 12819112095) (lf 4362592303) (lf 13208364209916567142438) (lf 3424585))) (node (node (node (lf 2483101701) (lf 10200743943) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 15906480325) (lf 7449927727)) (node (node (lf 11879587985) (lf 138549740404776) (lf 11879587985) (lf 11879587985)) (lf 4228243495) (lf 1008925627905638552) (lf 140754468831420)) (node (node (lf 972865490711134344) (lf 15301640264) (lf 972865490711134344) (lf 972865490711134344)) (lf 11437260579116744491030) (lf 53332690018385) (lf 3375389)) (node (lf 53330676293661) (lf 864796144030826654) (lf 132506789404901) (lf 3375445))) (node (node (node (lf 581639) (lf 16107044871) (lf 581639) (lf 581639)) (lf 792726454291169416) (lf 62128917192781) (lf 141303419363565)) (node (node (lf 46731190509587) (lf 126455917625396) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446959) (lf 68725987057755) (lf 141304224555201)) (node (node (lf 120409073868947) (lf 138552693194836) (lf 120409073868947) (lf 120409073868947)) (lf 11585104749883086422042) (lf 8302034753247350751392) (lf 3522861)) (node (lf 123705863905425) (lf 680003) (lf 109412288176133265261609002) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 10201194520) (lf 24740957921293) (lf 24740957921293)) (lf 129204361715875) (lf 51132995624981) (lf 1007699)) (node (node (lf 86321931657349) (lf 105565599039546) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607919) (lf 123709890977949) (lf 3260675)) (node (node (lf 121506840682637) (lf 16913465468) (lf 121506840682637) (lf 121506840682637)) (lf 103916399599773) (lf 13134550210374361710628) (lf 3440955)) (node (lf 55528357404707) (lf 1026932878448541828) (lf 62129722466349) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 1925315) (lf 130307497500845)) (node (node (lf 5435957261) (lf 102265856147496) (lf 5435957261) (lf 5435957261)) (lf 130304812884109) (lf 48933972287513) (lf 1007723)) (node (node (lf 7896026205551422750854) (lf 1753155) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482805) (lf 6510338139) (lf 3326223)) (node (lf 14966579355) (lf 4228341791) (lf 1071984270166769830) (lf 3195211))) (node (node (node (lf 10000343173) (lf 12080021511) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 15906480269) (lf 132507192058031)) (node (node (lf 1812111379) (lf 116559775957036) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 6241869907) (lf 8255299679)) (node (node (lf 32437539397651) (lf 16912449608) (lf 32437539397651) (lf 32437539397651)) (lf 3691421737) (lf 12986944728738332016672) (lf 3490077)) (node (lf 87045020344130017658339344) (lf 4362592289) (lf 132506789404841) (lf 3490133))) (node (node (node (lf 1630343) (lf 16912449543) (lf 1630343) (lf 1630343)) (lf 1044931881915957384) (lf 62127843385361) (lf 132507057856721)) (node (node (lf 46731190542357) (lf 102266795671606) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446957) (lf 68725718605853) (lf 141303419248833)) (node (node (lf 15944730714125) (lf 16107880560) (lf 15944730714125) (lf 15944730714125)) (lf 104466222637226) (lf 6913040483) (lf 3391797)) (node (lf 1335331) (lf 1613893) (lf 1941613) (lf 3457381))) (node (node (node (lf 86321394720901) (lf 125354526933016) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064422562) (lf 12544200349672429731860) (lf 679987)) (node (node (lf 117108257235077) (lf 16644522042) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766673) (lf 123709890928845) (lf 3350935)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 130307766132901) (lf 3375425)) (node (lf 55528357437477) (lf 1035941177349128326) (lf 68726792233005) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 5436088337) (lf 11274879016) (lf 5436088337) (lf 5436088337)) (lf 8707709976289488486540) (lf 119311441764505) (lf 8255135803)) (node (node (lf 88520954912905) (lf 2031683) (lf 88520954912905) (lf 88520954912905)) (lf 12617949348) (lf 123710025162911) (lf 3211543)) (node (lf 8191210140627843104918) (lf 106115691405487) (lf 57731273498665) (lf 3342667))) (node (node (node (lf 11074117765) (lf 1105987) (lf 11074117765) (lf 11074117765)) (lf 127004935774371) (lf 909391) (lf 1974385)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 6107586587) (lf 210014908956734)) (node (node (lf 10404369013426501148690) (lf 2031695) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691323417) (lf 123710025212065) (lf 3359011)) (node (lf 123705863954585) (lf 1153027620231151792) (lf 136904835899561) (lf 3318163))) (node (node (node (lf 40133315338245) (lf 94568200896536) (lf 40133315338245) (lf 40133315338245)) (lf 32438613270563) (lf 132506252353681) (lf 132506789224625)) (node (node (lf 46732801187861) (lf 116560447045686) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446929) (lf 53332555702301) (lf 1157563658807279808)) (node (node (lf 10478164982626875817996) (lf 126459138850916) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 104466155389082) (lf 6913024035) (lf 3522869)) (node (lf 11208532131) (lf 55530236715013) (lf 68726792478821) (lf 3408231))) (node (node (node (lf 918820095555379332) (lf 92369446043676) (lf 918820095555379332) (lf 918820095555379332)) (lf 24741897609229) (lf 121510599237781) (lf 2039991)) (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 139103322218653) (lf 3482023)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 1062977070777794724) (lf 3522881)) (node (lf 55528357404677) (lf 48933703852103) (lf 132507057873069) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3441023) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526040113556504708) (lf 14027432133) (lf 7584211047)) (node (node (lf 10805715085) (lf 125355600674856) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 136904298930389) (lf 208915598884956)) (node (node (lf 720660063086346376) (lf 1695816) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366241058964) (lf 1004422578034032798) (lf 3195163)) (node (lf 18143888220177) (lf 105015911309487) (lf 62129454227529) (lf 3244369))) (node (node (node (lf 13221798021) (lf 1695879) (lf 13221798021) (lf 13221798021)) (lf 8486322024707362447494) (lf 1958095) (lf 13577312605488510992432)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 14967070875) (lf 141304224751841)) (node (node (lf 120407060603027) (lf 125358553464916) (lf 120407060603027) (lf 120407060603027)) (lf 4362412057) (lf 123709890896033) (lf 3309867)) (node (lf 123705863938201) (lf 1153027620096835744) (lf 1117024664621465768) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 105563317338136) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 117108257235091) (lf 126456051843126) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 68725718556701) (lf 3195139)) (node (node (lf 121506572230805) (lf 131956831289446) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472891) (lf 59930162274341) (lf 3506487)) (node (lf 1351717) (lf 55531042021381) (lf 62129722662989) (lf 3391851))) (node (node (node (lf 9961593105864873607174) (lf 116558702215196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068532859376786292748) (lf 118761551593620) (lf 136354878636214)) (node (node (lf 84022336846697872777953286) (lf 126456722931776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8855301943827497320592) (lf 139103053652125) (lf 3547567)) (node (lf 6375596059) (lf 9298010295745849426076) (lf 1892455) (lf 3260743)) (node (lf 99517145063587) (lf 99135754527523827993837576) (lf 139104396091621) (lf 3506547))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (lf 99517413531813) (lf 1794253) (lf 132507057627309)) (node (node (lf 1695903) (lf 94569274638376) (lf 1695903) (lf 1695903)) (lf 130304007577765) (lf 1777753) (lf 8389615723)) (node (node (lf 118208171548823) (lf 1597512) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 9298154428528259072156) (lf 3244303)) (node (lf 14966595743) (lf 4362592287) (lf 13208364209366475784230) (lf 3457353))) (node (node (node (lf 4630585349) (lf 10201653272) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 13758931085) (lf 110620845065368920025317422)) (node (node (lf 14027071633) (lf 100067101294636) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 1117015867454554264) (lf 140754468700348)) (node (node (lf 972865490711117960) (lf 15435874376) (lf 972865490711117960) (lf 972865490711117960)) (lf 12819292327) (lf 53332689952801) (lf 3391773)) (node (lf 53328528744465) (lf 860289795624386718) (lf 136904835916005) (lf 3391829))) (node (node (node (lf 1122439) (lf 16107233392) (lf 1122439) (lf 1122439)) (lf 1044931881915957412) (lf 53331750395921) (lf 132507192107217)) (node (node (lf 46732801122323) (lf 131953475846196) (lf 46732801122323) (lf 46732801122323)) (lf 26941055115281) (lf 53332555816989) (lf 141303956250849)) (node (node (lf 981871590655615122) (lf 15034138720) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124557991190806554) (lf 9445746397716005191840) (lf 3178801)) (node (lf 123708011454617) (lf 811075) (lf 16040960235) (lf 3375461))) (node (node (node (lf 24740957888517) (lf 116558433779736) (lf 24740957888517) (lf 24740957888517)) (lf 129205167055019) (lf 46734814781461) (lf 1007667)) (node (node (lf 99516339658901) (lf 13087752250) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 139103053766869) (lf 3285391)) (node (lf 121508719763613) (lf 139100906021037) (lf 13134568224772871192612) (lf 3506491)) (node (lf 55528894275619) (lf 12027628456416746422278) (lf 68726792429645) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (lf 125906229469349) (lf 1925339) (lf 139104127393965)) (node (node (lf 2214731785) (lf 105564391079976) (lf 2214731785) (lf 2214731785)) (lf 6936768500368374268044) (lf 53332287234073) (lf 1007707)) (node (node (lf 1253401) (lf 1753283) (lf 1253401) (lf 1253401)) (lf 1387137825643986964) (lf 6510338079) (lf 3408145)) (node (lf 12819095703) (lf 4228309039) (lf 1908841) (lf 3244363))) (node (node (node (lf 11074084997) (lf 12214255623) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 663631) (lf 1080995317913796814)) (node (node (lf 5570207763) (lf 14362705964) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 6241869851) (lf 7449862207)) (node (node (lf 50031738724379) (lf 14228774996) (lf 50031738724379) (lf 50031738724379)) (lf 3691421721) (lf 12986944727638820388896) (lf 3522845)) (node (lf 87046201075363972919787536) (lf 1441187619047604256) (lf 136904835915945) (lf 3539285))) (node (node (node (lf 1122313) (lf 16912539772) (lf 1122313) (lf 1122313)) (lf 1044931881915941000) (lf 62128917192721) (lf 132507057856689)) (node (node (lf 46732801155093) (lf 105565330604086) (lf 46732801155093) (lf 46732801155093)) (lf 62125695672337) (lf 53332555767885) (lf 1157563659344281824)) (node (node (lf 51129237069845) (lf 2031830) (lf 51129237069845) (lf 51129237069845)) (lf 104466222637210) (lf 7181475939) (lf 3424565)) (node (lf 2617548835) (lf 46734412161093) (lf 62129722712165) (lf 3506533))) (node (node (node (lf 95118293082253) (lf 131951596797976) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 12544182333624451366932) (lf 1666398938913718322)) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607917) (lf 139103322218709) (lf 3416479)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 128108474179749) (lf 3408193)) (node (lf 55528894308389) (lf 44535120453701) (lf 110016382146554406048989228) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 7315529805) (lf 1957999)) (node (node (lf 5436219409) (lf 13892911144) (lf 5436219409) (lf 5436219409)) (lf 8707709974640019669132) (lf 136904298930391) (lf 2072701)) (node (node (lf 119307817394325) (lf 2031811) (lf 119307817394325) (lf 119307817394325)) (lf 12617949332) (lf 122610245099679) (lf 3227927)) (node (lf 1318945) (lf 106115691405471) (lf 62129454243913) (lf 3440973))) (node (node (node (lf 13221601413) (lf 1597575) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 1712335) (lf 62129856716849)) (node (node (lf 10403094675) (lf 100067638165556) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 104576584825608357357961242) (lf 210014103650366)) (node (node (lf 102815008792731) (lf 2031823) (lf 102815008792731) (lf 102815008792731)) (lf 4362510377) (lf 123709890961617) (lf 3457315)) (node (lf 123708011454623) (lf 1153027620231151776) (lf 136905372803241) (lf 3342687))) (node (node (node (lf 40133852209157) (lf 98966247473176) (lf 40133852209157) (lf 40133852209157)) (lf 58826892337187) (lf 1080987069898670284) (lf 9445818464107210014928)) (node (node (lf 46732801122309) (lf 14362787894) (lf 46732801122309) (lf 46732801122309)) (lf 91880723694654925561987088) (lf 68725987057693) (lf 1157561459784024256)) (node (node (lf 10478164980977407000588) (lf 131956697071716) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115557187765) (lf 1876069) (lf 3359031)) (node (lf 11476967587) (lf 55531042086981) (lf 59930565189677) (lf 3424615))) (node (node (node (lf 918828891648401540) (lf 102265050841116) (lf 918828891648401540) (lf 918828891648401540)) (lf 59926403964965) (lf 119311307415701) (lf 1892567)) (node (node (lf 117110136283269) (lf 14362869824) (lf 117110136283269) (lf 117110136283269)) (lf 132503030800529) (lf 139103053717709) (lf 3490053)) (node (lf 4228128799) (lf 139100905971885) (lf 127558718357668) (lf 3547567)) (node (lf 55528894275589) (lf 57729796874309) (lf 139104127639781) (lf 3359091)))) (node (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 14832771277) (lf 62129856897071)) (node (node (lf 10805715081) (lf 126455112319016) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 123709622493337) (lf 1711436586065690716)) (node (node (lf 7969714099905612644488) (lf 14227767368) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 1843297) (lf 3244315)) (node (lf 53328528777241) (lf 105015911309471) (lf 62129454227497) (lf 3342673))) (node (node (node (lf 73735) (lf 14228185172) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 1712209) (lf 13577312605488242360368)) (node (node (lf 15944596496403) (lf 14362771508) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622125) (lf 122060556427418) (lf 141304224751809)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 141302345474209) (lf 3326251)) (node (lf 106113677893777) (lf 1597507) (lf 1925227) (lf 3473761))) (node (node (node (lf 684626317392527492) (lf 10201096216) (lf 684626317392527492) (lf 684626317392527492)) (lf 102815948431523) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849709) (lf 68725718491165) (lf 3219847)) (node (node (lf 121506572230797) (lf 16644882534) (lf 121506572230797) (lf 121506572230797)) (lf 103916399665325) (lf 13134568226422340206660) (lf 3522871)) (node (lf 24741763391523) (lf 125908377247941) (lf 62129722662957) (lf 3539307))) (node (node (node (lf 1302673) (lf 14362574876) (lf 1302673) (lf 1302673)) (lf 11068532857727317475340) (lf 120960574849172) (lf 17249018073)) (node (node (lf 10256524826167014998022) (lf 131954281152576) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3691421747) (lf 9298167940976811344076) (lf 3383707)) (node (lf 6375858207) (lf 1564735) (lf 13208364209916567371846) (lf 3342663)) (node (lf 125905424130211) (lf 99135754527527676485877768) (lf 132507057823949) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (lf 95119098552453) (lf 1925325) (lf 139104127590605)) (node (node (lf 927837191354318982) (lf 98967321215016) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304812884133) (lf 53332287332425) (lf 8389615707)) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (lf 3959840803) (lf 9298167940976408625308) (lf 3260687)) (node (lf 10671579287) (lf 4228341815) (lf 15638257831) (lf 3490121))) (node (node (node (lf 4630618117) (lf 11274616839) (lf 4630618117) (lf 4630618117)) (lf 30239724199971) (lf 15906611405) (lf 132507192090855)) (node (node (lf 14027202705) (lf 105564659515436) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 1794139) (lf 139104060407996)) (node (node (lf 1269787) (lf 16107044936) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 12986944728738600517712) (lf 3440925)) (node (lf 53330676293657) (lf 1581121) (lf 128108608659625) (lf 3424597))) (node (node (node (lf 1237127) (lf 2031623) (lf 1237127) (lf 1237127)) (lf 8560081976655523119240) (lf 62128917192777) (lf 132507192107185)) (node (node (lf 15944596496389) (lf 16644472884) (lf 15944596496389) (lf 15944596496389)) (lf 62125695672361) (lf 68725718605909) (lf 141303956250817)) (node (node (lf 981886983952621714) (lf 15302574180) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 9445746397715736690848) (lf 3309873)) (node (lf 123708011454609) (lf 1614019) (lf 15906726059) (lf 3391845))) (node (node (node (lf 42334217805837) (lf 14362542104) (lf 42334217805837) (lf 42334217805837)) (lf 129205167022243) (lf 51132995510293) (lf 811091)) (node (node (lf 117108525703317) (lf 12482838586) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 121510733455517) (lf 3293443)) (node (lf 121506572181645) (lf 106115557138605) (lf 13134568226422339960868) (lf 3522875)) (node (lf 29140078370853) (lf 12027736546106338197510) (lf 68726792429613) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 1053962173398220994) (lf 8855504637150434525356)) (node (node (lf 3288473609) (lf 11274838056) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486564) (lf 123709622509781) (lf 1007675)) (node (node (lf 88520954929301) (lf 16107044931) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 12913153249393756454942) (lf 3440913)) (node (lf 14966579351) (lf 4228309023) (lf 62129454243941) (lf 3260747))) (node (node (node (lf 13221568645) (lf 12483354682) (lf 13221568645) (lf 13221568645)) (lf 96218610196643) (lf 647239) (lf 1080995317645164718)) (node (node (lf 1812127763) (lf 125355869110316) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 6376087635) (lf 210014909087838)) (node (node (lf 10404224882845128286226) (lf 1753167) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362526761) (lf 123710025212121) (lf 3178785)) (node (lf 106113677910173) (lf 141300197744817) (lf 136905372803301) (lf 3359067))) (node (node (node (lf 13745036271621) (lf 85772107743256) (lf 13745036271621) (lf 13745036271621)) (lf 1400875) (lf 101553901283135817486237712) (lf 132507057660081)) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (lf 62126769446953) (lf 68725987057749) (lf 1157563659344281792)) (node (node (lf 10477894764999764770828) (lf 16913186940) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 855787295844155546) (lf 6778806307) (lf 3473717)) (node (lf 2886000675) (lf 55530505183301) (lf 68727060930667) (lf 3539301))) (node (node (node (lf 95118293049477) (lf 16644243480) (lf 95118293049477) (lf 95118293049477)) (lf 26941055131685) (lf 12544200348022960848916) (lf 2040039)) (node (node (lf 99516339626117) (lf 12885491776) (lf 99516339626117) (lf 99516339626117)) (lf 132503030833297) (lf 123709890928797) (lf 3449251)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 129757943210180) (lf 3440961)) (node (lf 29140078338053) (lf 48933166964805) (lf 132507057873125) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 8412490009117514285188) (lf 5167947789) (lf 62129856929895)) (node (node (lf 82209907429036952849055752) (lf 116559507521576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707709976289488437388) (lf 123709622509721) (lf 1711436586065690716)) (node (node (lf 119307280490633) (lf 16912449603) (lf 119307280490633) (lf 119307280490633)) (lf 12148048020) (lf 1008928926708973774) (lf 3277079)) (node (lf 35736342749213) (lf 106115691372719) (lf 62129454243881) (lf 3457357))) (node (node (node (lf 11074183301) (lf 589831) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 1695943) (lf 62129722499121)) (node (node (lf 10403111059) (lf 105565196386356) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 14967087323) (lf 1720442135247568958)) (node (node (lf 120407194837147) (lf 16913129596) (lf 120407194837147) (lf 120407194837147)) (lf 4362510361) (lf 123709890961569) (lf 3178789)) (node (lf 88521223381137) (lf 9445602264933595480224) (lf 1117024664621465828) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 100065759117336) (lf 40133852274697) (lf 40133852274697)) (lf 58827831877675) (lf 1008921229322190992) (lf 9445818464107210014896)) (node (node (lf 86321931657363) (lf 123157516910646) (lf 86321931657363) (lf 86321931657363)) (lf 91882494582086001678942224) (lf 68725718556749) (lf 3162371)) (node (node (lf 10478164982626875768844) (lf 16644866148) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115557187757) (lf 57731139264581) (lf 3408183)) (node (lf 11476983971) (lf 46734412128261) (lf 68726792478765) (lf 3457383))) (node (node (node (lf 918828892453707908) (lf 105563585773596) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055082509) (lf 120960776315076) (lf 1892535)) (node (node (lf 7822122132367603810436) (lf 123158187999296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132504104607889) (lf 121510330736797) (lf 3514795)) (node (lf 6375612447) (lf 139100905971869) (lf 129757741613220) (lf 3211591)) (node (lf 88255274378863047984037892) (lf 57730333745221) (lf 130307900350637) (lf 3391859)))) (node (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (lf 30239321546787) (lf 15906513101) (lf 7584210991)) (node (node (lf 11879456905) (lf 131952670539816) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 136903762026649) (lf 208915598770268)) (node (node (lf 972865490711134356) (lf 1753160) (lf 972865490711134356) (lf 972865490711134356)) (lf 4228309031) (lf 53332690051161) (lf 3277083)) (node (lf 35736342732817) (lf 864796144299327662) (lf 57731139051561) (lf 3227987))) (node (node (node (lf 188423) (lf 1753095) (lf 188423) (lf 188423)) (lf 1384489) (lf 53331750395977) (lf 13577312604388730732592)) (node (node (lf 46730922074131) (lf 123157382692916) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688749) (lf 1810525) (lf 141304224686305)) (node (node (lf 102815008776339) (lf 131955623329876) (lf 102815008776339) (lf 102815008776339)) (lf 11585104751532957909034) (lf 123709622460577) (lf 3440941)) (node (lf 123708011454621) (lf 565315) (lf 7315742763) (lf 3490145))) (node (node (node (lf 756683911430455428) (lf 13087473688) (lf 756683911430455428) (lf 756683911430455428)) (lf 129204227498147) (lf 12470404363979179180050) (lf 9445818463007429755056)) (node (node (lf 117108525670547) (lf 16644489270) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783081) (lf 123709890978005) (lf 3227907)) (node (node (lf 121508719730843) (lf 16644964464) (lf 121508719730843) (lf 121508719730843)) (lf 103916399665309) (lf 13134568226422340206628) (lf 3359035)) (node (lf 55528088969251) (lf 125908377182341) (lf 68727060930637) (lf 3309933))) (node (node (node (lf 1433745) (lf 125354795368476) (lf 1433745) (lf 1433745)) (lf 11068532859376786243596) (lf 990910679573102740) (lf 16712016089)) (node (node (lf 87421443301523) (lf 16644571200) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 8265136760400524181660) (lf 3178765)) (node (lf 10805829787) (lf 4362592315) (lf 13208364209916567371814) (lf 3375433)) (node (lf 99517413499043) (lf 99135754527527676485861384) (lf 132507057823917) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 1794243) (lf 139104127590573)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 130303739076749) (lf 53332287332377) (lf 8389615675)) (node (node (lf 6715326495144419672198) (lf 14228676692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840787) (lf 1826911) (lf 3293455)) (node (lf 12819095707) (lf 4228341807) (lf 16040911015) (lf 3162443))) (node (node (node (lf 78582687194285503361908741) (lf 11275395112) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540137507) (lf 14832738445) (lf 132507192090799)) (node (node (lf 7674638256168252833928) (lf 11543314476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 6376104027) (lf 1153060608667254972)) (node (node (lf 32437673631771) (lf 2031688) (lf 32437673631771) (lf 32437673631771)) (lf 4362526773) (lf 12986944728738600517664) (lf 3473693)) (node (lf 53330676293649) (lf 4362592305) (lf 136905372803303) (lf 3473749))) (node (node (node (lf 1368199) (lf 2031751) (lf 1368199) (lf 1368199)) (lf 1044928033423917192) (lf 53331750363153) (lf 141303419347177)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605713) (lf 51133398294557) (lf 141303956119745)) (node (node (lf 1286173) (lf 15436791910) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 9445746396616225063072) (lf 3375413)) (node (lf 8264866511433774596240) (lf 1630403) (lf 130857723322538) (lf 3424613))) (node (node (node (lf 9887797112474236461060) (lf 123155503644696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1053937981860438178) (lf 12544200349672429731908) (lf 811059)) (node (node (lf 99516071190661) (lf 14362820666) (lf 99516071190661) (lf 99516071190661)) (lf 132503030833321) (lf 139103053766813) (lf 3326211)) (node (lf 121508719730837) (lf 106115557138589) (lf 130307766132933) (lf 3350935)) (node (lf 24741763391493) (lf 963883583311200390) (lf 59930162339885) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 3288604689) (lf 13087604776) (lf 3288604689) (lf 3288604689)) (lf 8707655931444491223180) (lf 136903762043093) (lf 8255266875)) (node (node (lf 84122774184073) (lf 16107724912) (lf 84122774184073) (lf 84122774184073)) (lf 103366241058964) (lf 123710025195735) (lf 3490065)) (node (lf 14966841503) (lf 106115691405495) (lf 57731273498697) (lf 3293515))) (node (node (node (lf 10000375941) (lf 12886007872) (lf 10000375941) (lf 10000375941)) (lf 100616656707747) (lf 778319) (lf 1076488969238724782)) (node (node (lf 5570256915) (lf 16644407340) (lf 5570256915) (lf 5570256915)) (lf 16040452267) (lf 6376087579) (lf 210014909087806)) (node (node (lf 10404368998033204142098) (lf 1753295) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362526745) (lf 123710025212113) (lf 3277089)) (node (lf 106113677910169) (lf 869299194305052832) (lf 132506789388457) (lf 3277151))) (node (node (node (lf 22541129293829) (lf 92369177608216) (lf 22541129293829) (lf 22541129293829)) (lf 32438747504683) (lf 132506252353741) (lf 141303419314353)) (node (node (lf 46731190509573) (lf 12214403126) (lf 46731190509573) (lf 46731190509573)) (lf 62125695639569) (lf 53332555767837) (lf 1157563659344150720)) (node (node (lf 10478164982626875818004) (lf 16644833376) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 103366643761306) (lf 7181492323) (lf 3506485)) (node (lf 87650737709102135901454371) (lf 55531042054213) (lf 62129722712109) (lf 3359079))) (node (node (node (lf 112711552966797) (lf 138548666662936) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416811) (lf 12544200349672429617172) (lf 2040023)) (node (node (lf 117108525670533) (lf 13893107776) (lf 117108525670533) (lf 117108525670533)) (lf 106114751733905) (lf 139103322218701) (lf 3457285)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 129757943210148) (lf 3506497)) (node (lf 55528894341157) (lf 57729259987013) (lf 139104396091627) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 8412526037914533249156) (lf 100344827939109294114897932) (lf 7584211051)) (node (node (lf 9731940489) (lf 14362673192) (lf 9731940489) (lf 9731940489)) (lf 1433647) (lf 136903762043033) (lf 208915598884972)) (node (node (lf 119307817394313) (lf 16913031292) (lf 119307817394313) (lf 119307817394313)) (lf 103366241058964) (lf 1008928926708908190) (lf 3326231)) (node (lf 53330676293663) (lf 106115691372703) (lf 57731273269289) (lf 3178833))) (node (node (node (lf 13221666949) (lf 1105992) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 1827023) (lf 13577312605488510992464)) (node (node (lf 84672462880915) (lf 12080185396) (lf 84672462880915) (lf 84672462880915)) (lf 8781505959783715651750) (lf 14832853147) (lf 141304224751857)) (node (node (lf 102814874558611) (lf 14363033684) (lf 102814874558611) (lf 102814874558611)) (lf 3557105689) (lf 141302345474257) (lf 3227943)) (node (lf 106113677893785) (lf 1153027620231053472) (lf 1080992019110461608) (lf 3408225))) (node (node (node (lf 92919001325701) (lf 102264782405656) (lf 92919001325701) (lf 92919001325701)) (lf 10994736874783114616866) (lf 1080978823360118928) (lf 8892402629997261095088)) (node (node (lf 99516071190675) (lf 125356540198966) (lf 99516071190675) (lf 99516071190675)) (lf 97318524526761) (lf 51132995575837) (lf 3187075)) (node (node (lf 86322065875085) (lf 138553766936676) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187741) (lf 59930162520101) (lf 3424567)) (node (lf 93469629776035) (lf 55530505150469) (lf 68727060930661) (lf 3359083))) (node (node (node (lf 253969) (lf 10469572636) (lf 253969) (lf 253969)) (lf 59926672416781) (lf 120960776315028) (lf 1761463)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 139103053717661) (lf 3522821)) (node (lf 2080595991) (lf 139100905906333) (lf 1062977070777794724) (lf 3227975)) (node (lf 95119098552483) (lf 99135754527527676485877828) (lf 139104127639725) (lf 3424627)))) (node (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (lf 56627600613411) (lf 14832738501) (lf 7449960551)) (node (node (lf 14026940553) (lf 16644374568) (lf 14026940553) (lf 14026940553)) (lf 7449468971) (lf 136904298930329) (lf 140754468831452)) (node (node (lf 972861642219094152) (lf 15033172040) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228309015) (lf 53332690051153) (lf 3293467)) (node (lf 53328528777233) (lf 864796144299327646) (lf 62129453998121) (lf 3277139))) (node (node (node (lf 319495) (lf 1753223) (lf 319495) (lf 319495)) (lf 128104447402121) (lf 62127843418185) (lf 132507192107241)) (node (node (lf 29139004465171) (lf 125356405981236) (lf 29139004465171) (lf 29139004465171)) (lf 62125695688745) (lf 53332555817045) (lf 141304224686273)) (node (node (lf 120409073901723) (lf 16644735060) (lf 120409073901723) (lf 120409073901723)) (lf 11585104751532957909018) (lf 9445746397716005191888) (lf 3457325)) (node (lf 106113677861009) (lf 581699) (lf 7449960491) (lf 3514795))) (node (node (node (lf 1155085) (lf 10201137176) (lf 1155085) (lf 1155085)) (lf 102816082649251) (lf 1744981) (lf 1007715)) (node (node (lf 117110136283283) (lf 138550679928886) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849705) (lf 139103322218715) (lf 3252619)) (node (node (lf 121506840682645) (lf 138554572243056) (lf 121506840682645) (lf 121506840682645)) (lf 139100906021045) (lf 107598382910851810972958756) (lf 3391803)) (node (lf 29140078338083) (lf 954875284410613892) (lf 68727060930605) (lf 3211631))) (node (node (node (lf 1302663) (lf 16644276252) (lf 1302663) (lf 1302663)) (lf 130303739125925) (lf 122609976533143) (lf 140754200363224)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 9298167940976811344028) (lf 3162383)) (node (lf 10805829783) (lf 4362592311) (lf 13208337187768711561254) (lf 3408201)) (node (lf 125905692565667) (lf 12175328519692063703106) (lf 139104396091597) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c00d8023138603dc43b8077120620dc47681d5114e27ec4eb407790ee249c0a687230dd61dac1d5831f0e49008e028804b0046051c03b87c7116d1c9633888ce846719dc4a54023800203dc0458051010e008400f8023003a012c48c8837116e21dc493877911da276c48f814d0e4a1bb43a5872b1236127411988cf02270bec185400180a2013442f8001022603dc028804b10ee270e071811f1327264c49347cf89ee03e61b786a28003044c07b8051009a012c00080f88e331ac436dc9af100901de49380f700ed12c612481d1049512ae266852a825b270c3e740f990be249c03bc8ed10ee06dc4c981208003044c07b8051009a012c42f88b710ee249c000891b093a039408f400385be0922000c113009a01dc010801f0046000c000832701f21c4436d8719025e04b425884ab05fa11b44eac9a50615274e15680848227013c08989cb80a222424cec1fd061d25b6404872282270144026811310bd259e2fc856e9247108420f869e861f0dcc188411380a20c3c08987c7924e1de63388327119d1c9e24f89d48abf1c543f187788a2b1a042f28696822702340288021004600740258113106e162c07b8903116e249c4e585b10b56259c49089230a92157c2b088a70f8e0dcc1ad86ed1252239440582f989b208be3438698822703dc0458051003e00740258837022622dc4e58203133a0c44125837305ce24a449284d90bae282c0aa41138036012c00e8023003e021c028808b01ee049418789fd074a02340108903114e22dc49389cb12ce26743938929022625b418680b68227240c4b3835f114e24641238315054a035c17c808500321adc11782310cfe248c337849f022615241ce89d30322172428a84b50d3d26764ce88b693fb0924125804703a2240c45b801901ae02da187c051009a0c3c42f49eb84fa27fc34b497d8fe22032187c05111da27f4028892700a2006c0258087028e240c41b81d5116e246407b808b0042007c011801d061e162c2d885ab1242248c2a485610f8e1bb439289db123e28344f5891b12520db435d897c93b7070c24f8120861f014441b890305c603dc025801b049607dc00c830f123612744ed430f80a2006c0258087028e240c41b81d5116e246407b808b0042007c011801d061e02140d78121093e281a187c0510036012c0438147120620dc0ea88b705c6092c10389210492008400f8023140208d415982b1119e248c17d8549061e24942c68a0f8ac225ae3e486f10e9a0c2a187c6c50caa0a141d841d585c6277c1018365141e0c3c0ea896a941f0a2c146842900e128360458021003e008c00e872a94130e4c0424a038f921fc43d349fd811a01440108023003a23b44538a090abe249a119c121035e02141198a028abf16c42d985ab124224942af892293f720dc481830913f627f44944a0980a2229c07b808d0116008400f8023003a012c4eb8927114e22dc50481210cfe27440e186c51252247c49289eb09a6177c505c69d0e521efc4074a09893a127c48d8a078e56247a4ebc30913ad281615381810109280e1ca832494030b7411982488e57133c0aa87250dda1d2c3d2830b0cd211b237cc6f90e5527fe406873f8fe21cfa4fec9cb124e1c9c2d8892093f70da44b349d7916e20dc48189cb12ce0da44948727133b24844eb899d062927e616e808493ef18f42b289f58fd61f1640487c493e7092c12481d1043127c60fc83108e4f179426c872704f927be1b4831093db180435049eb89a60552393c1550e7e1fc439349e989b21a6a4f3c71113cb200c38c49e386d20c4a4dac52b0f4726d43d149e181ae0c4a4efc2e3040609024eec6070d41276e06c811e93b31adc33f4907920e00624e5c8b71396246a4ebc8b7041624824eac6b90cfd274635d867e8abf15242ed858d04fa27442af49d384fa158c4e8c73d11c71ffc3e3482d91c620b400c49cf84160c624e6c2f10ca9272e4e5849d124d272e075811e939316c433f481390260eaa4e3c6ad0f6b26bc3da49c581d60c4a4e1c8150fd127061c286b0937f186c30a89bd80f20ffc38088030f1125f635086a30bee25f24ddc499136d26e627b86a2936f13ac23b47bd8f7e1ef2403c527100e26d640487b6936726343f549b1935e1fa24d4c0df0625204e4d488128fa71ffc3e9475b8df21d6a4d7c815102526b630c86388eaf1ffc3ab49ab844615f24d4c8150ed11d4637c87508fe719ac34c87f3134f205440249a58f521d3a4d1c0d908ed267648180eb01ce15cc4ce856e9343136434c499f83b2092a4cec42107bd266e3f9866a93330bc40d783b6862f03c418b47098ef61ba603c86e90e11265e0358084932b075411d4993892e24724c8c97310151ea637a87a884d30a5414881d304d1263e3b5898d9012201a4c5c54903d2088c2ae857d13131f0c4c3c8150f9d1d4e40a8752842b00240098214930b05540a780630252049c4c1c00700f21b6440187008dbf001c36ec6df0db926063a6897f8fe21f223b8c6f90ee125f627184f3081925ee40487a292f3001c1ff86dd0ffa1e2a4bbc3690d4125d6205850292e71bb43a549718d0e1a5a4b7c45105e6196a3a4c8090e911d0e37f88010e8525b60fc820900311026204801892d7035c00c49698452186c2be496786220c4c06b80e703f200624b2c3271189258e193832f10a5) (ReplayFast.packedGroup 6 0x4221d6c36100d60a2a11bc38f06aa0c941d782d90e86040411b432585c60eba11bc3250cea0d2412d8236868b0d541a283ad05211eb6240867307d11e7e06c8a1a8e531ca41a5439b82660e6c1a6434786aa0b6417483468dc714243c886e30dfe145c2a682ec827b03f409e80b6868f007c1a380848f3b12dc1a747358246046424881088e53050420346d5802a1dda0fac6d50dbe1cd43c585e303e9085e148828b0be217f400b800d042d013e1b0804e80ff1a1c394401d80fe007200cc84300311e56425879c8f27208c3ca478f908e1e4a3c4c82f0f1d1dde41d89068ecf20fc3c44435904e1dda206c8370ecd0eee41c840c855720c41dd4047808e0aaa1e3c435078d0fa621a83e887bf10b41ef40fb885a03ea1efc3bf07bd03ee1df80fa881b20cc2064017802e1032006c00d0819005600a840c8033243c00c479d922e00623cac85d00311e4e48980188f1f23ac00c4789921600623bbc88f00311d9e4818018880f101c00c43bb87760062200c40100310f161e280188a2f1d9c28b47178ece1c5a1ffc7b107fd01e63d88078800f1ec4003471f8f621c7a311c7e30c45115e3fe84568e6f1ff439b47138ffa1c4a3b9c7fd0eed075640181d48db3200c36c46e590021b92013c773004d1d063b987408e1b1ffc38647818ffe1e02385c8090e151c0e40487028ebf20243af46e78f7e1b9a315c7bf0c551e163df87848def1fc437b46f38fe21bca316c7f10c591e0e3f887ee8e671fc43ea47318fe21e0a2e0c8150b8112ce40a84b2839f20540e7466b8ff219aa387c7fb0cd51c363fb866a8e171fd433545c18fae1702383c7db0b811c0e3ec85c089671eb425944578f3a115a37fc79f08ad105e3c984168def1e5420b43ff8f1e0ffa0e7c731039d1bce39981ce812b1c3404a46ef8e160252373c70f012901e638380788dcb1bfc03c46e18e0601e2013c6f7004d18b637780268c571bcc01340078dca001a311c6e1000d145e37380068a1b01ec4fd408388621e2200ec083003911762c8898a845700fc115445787821172226c42b08990f96218862287c710bc28643df80820f9207dc04107c500f601e80fa80bb0f141ef40438086017202dc04300b510ce219845688ab10cc22a44538866114a084c0450211041e022810685570aac4ca4239808e08e211bc047046d08ee023823a886f10dc28b43e1878a0f8221cc4390c55146621c862c87cf10dc28c43c7878e0f9a317c4390c5d0fa61e383e88e77010c52340b382b202ca396c42f04ae1434396873a94fb18643914a7b94721a62382c70500f11b6636c800687f30f3c1fc4a7984ba0a32502c33f0ecb1dcc3b2475d902a1d72050c0a11409266e172808485db20544cd42db85da0b6c0424a7784b60d2236ec0d3073f04bc00386dd0e350e761cf808107391e261ff86230f12200c3ef4a7580b229740918427005e01d2539c425084e0a4251aca350d3129c620d84250cb129be0f589528f6717f42bb446388c6119a396c7670f6506a603c81a90dfe200439645718bfa15c2536c07d00f60e8a535c6810d311c163f1870494d312dc1a54a67828e140a532c0fd0239118e33284630ac115c6103857094c706dc0e184fe94c30e5c1ca808494bf07bc0f2889893f30bbc4fc4a5d80b2029a4bac40512e9296e2f285df12a51416222863c89ff141420184fe94b308342b74a5783ee096c1454a5584b6075a529c2fd061529464058694949f1a0435841b580d606d40b846d590021b540034a4d8d021a52525c5ff0d3d292617183b0948f026c014811100b529164c38804934b269423449d98b662762521c68709a61a623c8c79107fd290627184ba947f198c333869b147b1f242ae4a3b899a11a251cc66108d128461e78a10946f1a6c51ac25908d128ce34b8a31936618f21a3c133068d28be2d88572945b06ec00f474385d20b6404242d385a61d0c03c4a2b8f92156a514c19b0a5525f634a87c992fa1f22513c48b142528961b283109447175c34b47018e0201e2510c5490af5287e1bd83b6831306240a24a1d8ee20eaa50dc0ff016d286620e841b0d4d285e1058310942b16842b74a13888a14aa3c5c78b07fd26d64da8a00942315242ad4a0d879e16642b246f1816a1bc2505c0d11413133c5004a078ac219942354a01890a0f3c23749ff840e15ba4fec36d0d761a9a3c6c2f10cb91d2e1ed85748dc70ffc371878c8de306140a246ed8e961d3437686f110161f2434d865f0ab91c6634383850e321a5a4fdc07d05d20e8c1db49db8aba197c34b49d789c611ea4e9c38f069502ce05984b70285272e1a98310938716c41068246934f0284042491f86d21a8a48cc9a70eb90b7e16f80848f8f17b42b647a581d211e23c3c2f505c2021236bc6d70f0e0ffa3bcc5490ab91dae225863c8e571a0434b472985fa0c2c4c886968e4715242be46fb8d1a0cf237ac6630d611bae46281eb12a90e6615982a904910966405814d8ffe1e9203bc2e300ed013e027808502660e6c1a5404f84b20532000c04f0002272a18fc2b10491013630c863680030134000805110bd07563c483fe829b0e641a4408b8dea1ca2043c20b062901de0fb824080471bec3ae833e8043096c1a7401f8722282200ec17d06960d3c0c089d280370b5c0424001800203dc046808b00a2021c010801f003a)) (q (ReplayFast.packedGroup 6 0x2df64b188b287830f041de846c8c671fec31985c08a4320343c18805135e163430c804d0a421ab25bdc04302412de608e802902410e9e34086190e562b9c40283a70fed2dde5ba888b064e221a5bac3330652232a53dc74f12e61ea44058a7a96e703440638862878f01241e3499b854e266a4d3c9330be618143f8417d82fa269a5b8c9330bfe17bc3f84b6f855a0ac40eb4b6d84020c425b5ca390d290c5e1b8831696d311ac332855a96cf11142924abd8a962af251eca3d0a29130e26185090a4905fe091817f023d2d9614d852b0a4e024c0bd86e096c7078c36f4b61817e1b625afc5a10ad92d6e0dd8b5a96bb0bc412148e991ce23a207ec0fd02312d6e0d6808496b305b40b4842700e52d5e330869a96ab123c23b4b5196a2090a5a9c58d13f52d46015805a969f1b1c0de83b8969b175c3954b4b900a1caa5a4c487099a149a3dac6b10f6a149a5a3c8170f8a156a4fdc84b0c3227ea5a2c9af10952d0e36d884a94571a743328a2a968306dc072811c967f1a0434a89b300992cf636185ad0cfd2cee05c81d9062928c622284d314612ce61628a308ef3175c0f58778964f06ec0d68a61164d28c6518869c966f12f45354b3591c6202c39542ff85fe1b62341c5cd0d061a5a599c61d0c2e26f2403c8070d312cc60168039048d2cbe222859300992b4656883fc96132c243db4a338bae16645194a45948a1caa510c58d0c32288253ec58d14f92cb6075821106291b4628d86d096571f2434e4b2989a629aa387c61915cd156638782ed0ea21e84402830b08da156434d4b278e860ec2294c4450a512c4e31987fb0d121aba416c0e710590c3e101830e8dfb2c4c2b640678dca1bf40334b258242048c05881088f471e8c2334b218d122c8254dc5cb15352c8e30c884b0d661a244174b218d1626f258fc0e306252c760748479163700b408f4b198d161ab23fdc44b0ff5267e4cf8560962f19942b14b158b5a15b420c82a98cba194c154862e932b07ac4ca4b1380720172096c12d0c752c46222859f0c752c2e2228b0a961f176c31c4b0d89c61a8a585c4850a552c264bd8468825b04b42bd4b0791c61fb40264b05891611144dac0c90336133c4da4b0383762c0617783b895ff156c57eca0308cd2bee0c183e695f30da450b4af7883e15da473c66f11cd259e2d7896695eb1c34405498f8592177c1d5898f0d2d2bce3ba80fa85e70f3c2ce8a011406159216fc2f305bd2bc6101835b06212bbe10183108e1315f42bd82210e1203ea576c47508ee2bae01b83e0958b174c562487386ce21ca574c6ad136218da573c72b136618e2572c6130af52b8e3628ad895c32b5c2f28adf92fe203434b4add8d2e26cc31b4adb890a11bc54183cb13792b66175836507712b5e2f2891695ab156c3328466959311642628ac90d312b4e2ef82c51465271e4e3852481db21dc076840c95972b2c34a4ad18e621e9a0d1c4870896068c25549bf8c7a18e42258441137d2b3e0a688e30aca156c0ec8665063202e4235401986220c4c10781fd00312b364c68698954f04ac5534acb901605342374ac9901605342334ac788b611aa562c54b122d1f7e3ef83e495870c1c22d870a95830a740414abf8a96156a55ec78b0a9a1b7a54cc1d507162a644de4abb8f161dcc07d4ab9842228923eec3850d5d17ae2f583ff0fb927964f2812e9527185c357493587820ef423341dd8a9a077230ac6150af524ae1dc8a9307651e5649a8017001a00543ca46d592561b5255bc5f90d3d0e2e1c6838b0e0107760ee855c956b067c2954ab381b603b43c94ab1897e149a557c42b086218ea556c42b085e14a2253c4410996149200cc0db00310f8e25383e295570dec4254aa98c0e1a92253c459094e11a2553c459097e14242594aa582e605d43584aa3886210bc3564aa187820f0c1764a818d1a142c5404a9f8d1a0e1c54cc61d0d5d224e4498a98953b03b41078318953717643c54a99801a005c00a8434952f1a341764a9586da23ba549c3970f0d2a4633888de951f212c1bd83ae951b111449445058b3e1412545c507151318643564a87866e2312542c5cb0a961572541c459097e11a2540c3890d6129fe11988dc948f049428384ba9437186448589fb936218e24fbc5f30d491b5600686d493cf0dd435149ad82520d02477c3b907660e5c3a1481591de20521c1c38107061b824cac5490b22157236bc44d0dae1e5a4c5c7cd0ac1260e33788d2922f07a42ae491392f611ba487c9f50c71168e2d1856e92171a344254907858a176c22289f692070f3c2b048eb8f8a1fac4d6488f888e10f4417485d8ce22152425c6190d5d210e1118591107715242bf483986ce0c4a41bc187031e12ea419c36d0c021a9a3f8c00d0fe120c6198886c905f142428589bc904f09442a881ce85870b0c030827c9047116c2344815802e00540068788901312bc097480386da1a8a400c0ed01b61e3a3ffc1fd06211ff606d83128ff711044de43f98b3a0fe23fcc5bf000f001c39c8256815b02b409789e700791fde4d786ae8dab005c36a47f5895e0e7a3f8c017002a1e3a3f7c24f130511762ed845c8fc719bc4a6442d885a1c241ef47db8cda19bc4a347d98ae615bc3ebc42100b91f5612886fa8f7f1aec35147b180f60bda373c061088e1b9a0c2c4d30342053a05ac185016a) (q (ReplayFast.packedGroup 6 0xa2c10b85c903b228b4600c37b12c2301c602895d12b629e6340884b13f6205c16687c5173223da0ffc899113a2d4c44d406f83fe01bc149474b84b60d841a4834f030e013c008802105b60eb410b45f583fe18243a5428784b60d841a7406f8bea302a027c25b002200841b0806f00d6005c00f834f030e013c1d08b6f056a0a1c2e343ad84b600441b081f7075a0d3c5b7867d830e02120adc02106c213dc35281598c1617dc00b4157862e096c008802106c219c40ac8349069e126424e867d0cf60dec0c389b9132e29e46008c0d1812085c0ad815708f5085e1488603042d30263378c09112d303600584b114ae025c02d431783fa0c5a53cc1ff14f215bc605c609002d30264908c09129a25242eb89449813250c3ed894d129224743408445109626c40264c079132228444e8baf1135265e1538996980b301460389510b2a254a603c5910b362562602c899113a163444d4c0384b60d840088b6f0516265e1a383a082b3096c008802106c22ffc0ac81ff16de300c1ed80170bea0d3c1498187132d300e0ff84750aea13d42fa801682b32ffc12d800b06c22efc600847502b20d3a600c25b06c2004400583e10842107c211829101420a9c1a3816f030e19c41d04bff86c229da490cbff0b36167c4904bff92a616744924bfd8bae15925fdc6a1084a1a8a08dc043023500861b0813b004102f605e882297f30b3c15f882e920f0f3c483441d8cb6107432a4bf784ca0d3a5fac4cd08dd27ae2f281e913d52fce2f786a697e31ac415186ac84c70e441318348804704940114ad58bca0f3c56a4b6b92f626345b54bef85e20ee25f6c98311b929362f28a4c97d717b42b74b9b8d0e294c4c8869a96cb17bc3504b3386fe235a58ac0e3173529560fb8a548f2b180c2f887948d87127c3614b1380b20462371caa10dc52b6e2158b1295a317ec58a490783d2241a55dc48515a12abe1df8aba8283003c0a046e3885e1b8a54ccaa3153118ce215863287830f0456d49bf955e26fa556caad16c9241e2cf890692df0ef44b74ad18b322b42447c42f111d2cae2c78b2a964f0dac5934ac988622cca3fdc42b0ff520be217882e957710bc55d49b5891226d23bcc5950ef11b9e0cf86e680330dc400c4aa78d0a2b22348c691154d209e182882694f317d453c4a118b1e2842216c0410859007603d801c96bf19c41194a87950e227a559c5f916bd20ce0718ab28fe31afc41943e992661fc209ec0d90279012602483e894f307fc53c4615855a0ad42e3451788b2116c28b877b0f2203ec30a49a581a2133c4d2830a9387015c4e18be984960a9411d4be785da1f0a5f2c0e704120c525f1c5b30cfd2c7624e80090cde19c40748057163a05fe0bf81089077261c41d4be18bee1a825efc18701651b0e2d986c30cfd2f4603d8059021204825d0c3d103e6158231ac11d023e026c02146338c6a18ca394c4190865099e2a4858f0ab9074e1c8834f03a6099a0a0c14100260024205872917420d3a5e5cbd104662f2a5eec7650df52f6e303829497b3032c5ebc3cf08d52f565dd824303ee1e3a55dc50915752f4e1ee857497a319c45e547d38fa620644854803900622a2583c5db160e2f325e7c36f09f21a9a5e6c1ef0bb62e52524c36d14912f2e5be8bc9918a0cac46e4bc7978e22cc1988884978f0cac19b88869723226445f832911ad2df63378b868faf16c44e4820b010e2df42b9856f08e61f5a5c5c31516fb00dc2b946db8db6242a566c66d11b120ee2c7883a8b8309542e04903959a205a223c58f0a92240a0d3c447034e14aa5a8c44707f923d633788f492df0f341e889788a7b14f4338866f12dd258e5be896310b125be47a88648a7b16cc36282f10cfe19b4338853d12de195432d841d08aa01f45c5496f96a219745c8807d056625ba5c8c62f080a11545c5c09f17212d462e186430c5e2e2c03e896f96a20e6229ec2f10a7a090c124802b00b601f44b784510c5e170c32e453d85e22e2c29e8451076e0ac411d800b00b612c247ac8f3065e234a46ac8d5065e23d2568c3cf088a2b44500496b8bb607bc4b58b9495ab1a6c405814d11c62b525e2c1ef06152f0e43d836b11552cae2668b2b14212f0623c8477079212f4595855a977f11e423b841f07c12cee2c78549079e05344718a01167615825dec5d715be2e625ddc24300560922102c205049529ee53d8a349773177c39549b393661a52310c3810c421aba5dbc20d04952c260d084cf16112d4e34085d716a52ed62eb8ae697370d741894807819213645cd43a98752201a5d9c8f1059222a25d8c7a910162daa5d7c5d7166a2e6253dc66914f52eb65d686c50d76257a5d6c8fb0d6e23fa53dca7b06152eae1d782b716b52ea640b898d0d292e9e47886bb12812e961c2890a974711dc23a80df07892e861568266973f1d445294b9d871e0ec25cdc681146d2e662eb8b94972f0e2c380850b0d612e562a4858d0ab92e4e337886496132c242934b91849212c411d496392c621525c0c5d70d022e025c7c8f10d8a24f25c6c8f3059222aa5c0cb810d292dfe1b8831896fb2df45bf88ca96fb0cd45be4b8b8cba196c15985c30c5d2e2633788f2970f234c19588ba97031864402898717012e1647986c512912e0e1808385064129162eb8619148a2e062a4858d0af92dfe45a832b10b1) (ReplayFast.packedGroup 6 0x2860ab80a085b7055c16d478782ae1e1a00fc157003d02160ab8084828b05a40b884b70289265e1bd86b292b32f544574953805a0f8201bc475006e11da4a8c4e309e60fa2499c47508ee248c575492f92fe156a487c09f014a092247cc309179523ae2d58890917f167449348bd8cde252245ac59b0ab9222e4ad85b312b120e650889f50c6d204e35d87f786b21a821c1c73707051e562258ab48e9706dc19246d384120c8a21cc4450b26133459f43ad8b1a0eb2152c2c905490e6e2ee84db0d390d362ef869683a7074c1a543479026242a191c0e706310b3630c8595058a0a962ef8ae685070f3c2eb825988ce096434a423986be0c4a10bc203063107fe078883883a325f4508416f81d60c520adc5af04162d720abc9330cde24ba037c8bf064e235a027c32711bd00862ed8bcd0b1a243a00dca0d0b32238c3f684450c6d004600d866d0021006e1b087ff00221d2c462401991d62e52008c3610022096c027801902ae0e6c010801b06f629da010c2db0c060a4200dc361009e096c0ab839b00360064202815b00220084037843903a21ffc349836103fe301c0b785c905220ae410b88f711f22d4c47d421793b6175c19988be83ff0d840ec89b905160ae410b8951116905be6028693180e05bc3ca895312b228b446141d1871e07420b7c8f914f223ea0abc019080a056c1b080110042096c027806f02ae0d1c52b82910516172430181d903fa10e40e8837b02de236c5a288d682df05bc5c883291186230430c8b950d021fdc3e141d184b60d840278011068e0a2c0e88baa82df301444c889b110e227434085490c322e543e18987135e15f418e86ae82af00640ad83610022008412d804f00de055c11c8283014207fc0fb801b052604cc0b741ff84720d84027802104b601bc0ad801902ae07fc301829303fa2ddc44241ff86c20a0c15c837b03fd0a0e12d8a570522180c166423982ae00640ad869306c20044010825b009e01bc1a681330036222c443837f042e0a441458603132d085e15c82db03fd055e11e836104b6013c1d081fd0516075c152823880330d84008802104b6013c00b8a77069e04cc00c82910b8e0b6c15385190032096c1b0834f026619d4369401986c2013c12d801100420d3c099801b14ee0dec0ad806f00320a0c0ab889911160d1c10b828b1136076459a415784b6055c0fe81d706c229dc027834f02660c8c601415786c2013c12d80110042005c1a78133003617c400c8283117a01bc45a8156917b0d84010825b009e01bc602859b042e23da45ac36103b20a2c1a388f703d622d20abc283003217241b0802114ee0dec0ad825b009e01bc0ab88b50e9629e447c4157850600440108361009e096c1a78133003629dc1bd815b02ae01bc1a38217071e2e445a28329118a22e44608b4f044622f42668b80968b236459acb990d022d143e142838032004401080170be20d84027825b069e04cc00d8a7711f622741a3838f0516236c0fe83291185006601080170be20a0c1b0804f04b60d3c099801b113a056c03789530b920064461874b12b228b659a899493b70ccc00c88c28507008400b85f106c2013c12d834f0266006c53b806f02b60a0c16686750e9622140fe8c02859b1a4c166899783b2301a166c37b04b60a2c15c81fe8507056c01080170be217241b0804f04b60d3c099801b14ee0dec03782cd050630144cb83110f2a25464a8833316a622fa4a8c95103d623023cac3a50f29265e1b0804f04b6008400b834f0266006c03785f1050630140ad83a50b9229dc1bd81d903fa1e5653c833311810a0e1b0825b009e1d2c33a8283051607f433688c485070a0c196831111651d2e33a821714aa2dda366c74d12e625fc40589da842f0d8410b838f14ed085e12d8361002229541a382170e96096c027836100220d1c14581fd0d9a096c1b08011068e2d3c10b474b969e227a10bc74b0022096c1b0804f068e0a2c0fe802102b6295410b8693077219b4365474b86c200445ad839114ed1b4e12d804f06c20a44008899714ed0e865ba88b5065a22ca0adc04f04b600841b083a102b60a4c0fe874a87430d84010825b009e0e840ac89610da6295c14588a103fa231c338832911bd1b4e1b080110042096c02783a102b20d1c14186d31142006c099834e82df10940b746d391fe0d841998311118d0e861d08361009e096c14981f711420044148834711fe07f419988c687430d84352836104b600440278291068e0d24153834f030e13c435083a10ce21b4a18bc0cb10d9056e0ac879482af0c5c0ad8a5517fe28b40ab88c5066623f41c7867c94df237419688fc809f0d840278a7694ab08c452a4a2d82ae227a1d6c6191769006e0088a5705ca006a143c291051617240ec855c82b70d8453b804f02b60a1c1b0802104b601bc0ab8317075a0a4414582170b920764600838f1337227c366c8c50cfb0ca446e43ad875a004412d815b02ae0c5c1a3874b0d990a1e02783610022295c17282a70cfa0a1a1d6c04f06c200441438187075a266c52b43ad862e013c1b0802104b601bc0ab83ad0dd6227a4dcc89d14de230a1d6c317009e0d844dc83ad050e1d2c0c380110042096c0378157145a30264aa895d0bae2582516c361137230043a1836107710eb61b080110042096c027806f02ae0c5c05083ad0522)))) (q (q (ReplayFast.packedGroup 6 0x20443b888dd06fe293c35785090e2609ac39081a1075614ac14e884500f11c864b2837110fd1c4e2668a6b100a26bc340837f0d5e184c527880b029a24d440787bd10221dc4462871303420eac2958845124e22bc15c8093059210ec21e895d1826196c2d4895a8e2713345358805135e0dfc5278509101e1ef40cb86811546202c0a6875d108a249c457887f034e0d7447483010df60cfc127825507811b4e19388dc873b1b4c1ce88f28ddf19ac40546d395b61b4c310839d8cde0e721e0c3c1172e02a44f246d3873a1ade19387448cd7238c0a68b1708cd188645d89f10da627843b3439d95b62d7c47e88dd064e0d1e62888c48003311c1ce88f106fe2b6c00086211816276449e866d127619ac45c837506be0dcc43c88e7176606841a3466b864e23c2310cc47073a23c456d8151064e22e21cec39d0e2623ca1cec00115b6311c1bf839d0c42120c24289d90cda19ac0d08327116e0d7c1b988e70cde25244a38b8d068d19ae242887706ea19aa310c39d188e0dfc56d80010dde0684193862113b219b433788bb06be0dcc47388ab1292251c16483468c430dfc0d08327099e125c6088b0906be0dcc47388ab107a242448e868d06021f044a486b70fb61f5c4a28b3b0ec21ee440c86fb0a56188413b46ef873a311c37787138cde0002377c32711760dd443d466b890a110e19388b6873b000456d839d13e2278436983d58cde1d9a1cec001056f1acc045c66f1175000649f88fd0116311c56d8b5f1866211c6258c5110fe0d7c1b9839d11d222bc558868d099e06841bf87b50a0e252c6228c03056e1d4c00042b79806211448889310e421da41d582c705762f943c78315039202e44c24001899e1a341bf81a10f6a142c2848301108a2444498810b0eba26bc19f86fb0d5e04a4126824f04a2095430982b704362e0c01e87110e2a075436c870500ca0f540678001058e110c48986ee856f252c283884512220adc1d5876f0f7a14ac4478926856f0ae4164824104860adc4ae8059010a16a461b41978a16065a191c52b053a01e2123c3cf124d022e045893e82a327c44f0877718320c8a045c8fd18922b6c04588c506e63142045cc4715b62594457894b18a20d7c47483010d1a312c43f84cf03422114488837f0906042c49387c112ba31344aa83cf0f46142c0458151048e086c3b68b830cd60eac3b4876f0eba1d8a335c84512620ae416382bb04961b842d4871312b630ec2a484670f5219aa3b6c7550eb21d7c3b1c7bd0df614ac127827784aa223a123c9270482091c15c85a90756256c59d876c82a3045418a408b83b2300c18680ff016e049419f87610ec61d740a688e301161da423381510756199413b856298a327c4627ca1306251f0616487c0982f305c18c4c4d8416259a625c37501c61ff4601831898931acc47e4ac781862b1a359c327188d10be218842f0d65008630c8020988f2d7c5f64c4581fe1eb2621cc250629310648a8681154130fe2bc8048987b083c3b341438692050c1a747e78ff60f9404187e708861ba2615c4e314f1308630c8c2095b730ac56d8b889613133c0d087b50cc22c2256dcadb187330e46154b2195922c843574c3b88b600f2411c0c3104530e633788968f471ed429386610f45050e0c3814295b70cb456d4c378092040c2404adb98561d165af898287531a041d48a4f102e1c8e4c68a6a85ab088c3914079812601e456d874505a930d634688e89867259453f4b098d1a2c2447380b9047130c6248849d129530be01983e0985b225c19688d298572d7c614ca6f113d24be2cb89268ad315a4350465f8bee0054006840c886b1e9c32f892e8403084c1008434984f084c100878e984b2efc01c84789847015c075831504162efa022c0eb023e0c545f2804503f20f1423c4c21930e26bc2be865f1511307e10585af062a039c3ec42d784360b5a60ec0e90f1d2b5e2a4859115ad306e1af83109563121449342e58a122ac216bc1f704820b5c1728084983307e41048776982f07e41048766982b12446074c138d5e188430f882e8d53197c354857c95fb15241e78afd0ac1304624b88ba981f252c24e8936981b1274605c497126d05160a2818702d1287620f8a1488c70f3c3e2897b08c628020cbc1970a4d285655985f900ba00e450a402b80f6060408c802b0085284e06b80e70f1d1f065098a1d0f81301e3e48564980b12444a54c0383f208243c74c01862a08245df4bff93e20c4c5ff8310916322c41b5888093bb0db44ee47a587ba1e925ffc0350f1d2f660df81af01092f5623c802d177d180e45786030be20fa25d5c5fb0bda0fa25bacb2710fd2d6e10681fb0f1d2d4e24b867e969f0474091810300b202125a2c3630d41224e438889311052cfe06a878e814b029432a4b35926e121448e4b2789ce13e41f44aeb8be615d24c0c9810ac52ad60068015002e1d9a54ac43b0cb129e61ee83db0776005400b83c494ef12044a5460987b618242bb4a618d462fec27183e8945b28b44774a039422280c0ab489389ce17dc4494a57825626f20abc48917b100460ab801093f3055c4fc415982ae05620bec15702f928b60ab8b2693eb055c5ad48ef82ae23ba16fc15705bd24ae0ab892a93b7055c54a400d82ae003200ac15700291d0e0ab8742802f055c00b423782ae08da4dcc15714c1) (q (ReplayFast.packedGroup 6 0x19cc4a541958cda01265af8323100209d4310895b009204364b288dc80930654024845f0751020e5f48b308093249c0ca88470106117c024819d12c223744aa895d0552314436786bd06be0dcc47488af06020efc4a582c70d62141c2408c4502062f943c78c0305be0c54086810f0a8a0904228822d01090b1e1e78549103e205c3b287c50df628441398560833b211c041868111ba25543b688af04061acc43f89a1100a1d4c4d786b10a0e0efc4a58481188a03dc0818af117ca0c54474878f021e0b5c5c14195924e186411e859306b6082c4338961058e237448888451262312c62888e910fe0dcc346890b060222bc40f881b05921dc43b287830c720eac0ce86fb067e173c2f08195049e295a433c5930d020e9c42585df102e26344d0887f0d6622ba1adc59306b625844aa8c5106e622bc16485db13f60d7c61a48619182216e19388d88d6f230c19388da8c430c8c5af880104ea188435b44438886233a35bc66f0d6d013e02788c68d6f1adc45d46218c42214e337891c8c43020c33786208f37082c2d88b8b10a50d6e340835a8edb14542f283819016238c508435b9096205c4c6835b13422ee41c0462186121b0c22f86211292251c2c98be510a61e6c3f4876d135e0d7c48588e890a7082c2d887d88f37252430c89450f361db418788aa90032d7c1d2880118510e865bb83a1110920063378c2c8f830164091479b85922c3a3b6c76d12990aa64ad858b0b1e164c4aa895d0d7a17e43cd8a5900ba101422782a88f3716bc2fc856c8edf2cfc43f476d928a0d6c4a44723841e07f43c7471d879e175c56f8bfc858f0d7c60d89e1034106760ce82c68e1f176c50d46ef93c2309a367c6bd0d1a23a41af86a30d42137c5b842c7858e0eaa1dfc49512950ea660f895c86b716341ad438190fa22b410186b286fb0efc1e1857a86eb15e42a985b686b7175c1d3432386fe311a13acb9310d908062ef870e834f07a42ed8018834b300c44f41a1841608020c2c5490b22245a041c083074a000443383a511aa19c44a74083874a000419a83230106118c0c280838d9e069c0d28083074a0004437876d109e261429e884d10be21ac0d084cf090a1f041878850834f0e940008339138506960d28083034e0df447481d9183625820d3c37f06fa239c0ec831106be2a42019c03300b9020e1d2833501060dd20cbc80110fd020e0418463010606161d2891281071b3c26681a503b20e94000882110b629ac40787bd10be12140d383a90a120614473808301720c52041c4cd14d620144d7868106fa1abc2848485101e1ef40d3880b029a1d7451d846f0cd20f2c37d876f18260a7c2df8082830b1334535880f0f7a065c405814d10221be43b888611042076419d8315062202e41ad835d14762144426845b0342061409881550e3a09d43828381075506961d281a500022e4c1d281a50d9f0e944f246758e461eda208c6810cb6197430985c917521aba1bac00106472f2c42942bb8bfa19720d2c375034a0dfc53f41a58d9e0c8c4898487034a0ce44988911108a258444f8681099a1ed44c78a6b0a1625744028811101e26bc3b887bd0d5e0eac295861305720aec163843b082219d432d43239226121c0d283391262244442289610d0213343da85090a1629ac4028811101e26bc3b887bd0d5e0c8c1d546758b5e2552208c6e90f36133434082e50a5610444de844d0ba219ae1e786ef0d2910462f1841114a10abe33a8677128d09a6539842714e20abc134437586ea19ac4f2c67111e9276658288908cd70dd4231c32f14fd104e2ce846288231044209866a86eb0cd4000885310ce21b43b680b913b2213c29e837510d6213442f81a1099e121458587b712f611bc50483c910d2082c51749d980020cb442a867110d91db63b688671386213c29e8375062621ac426885f06e6068426784850f8221424e1c32d10b90dd61ba8313130b0dd44f8883292270004436433580020cd44894963854215f240ac60b1029250e3098656922723e442c476f8d5e1dbc35848b788b60bb2447c80b14d521e655b8a1d15651e8e1e9846e8eef132c220852a8edf142c564476d86fe217219ac001066a0c243b4c67112c51d8e30586a4866b000419a886c8e271a2c28486b08d67038c5bf441f81ce084c18c4183883e253a0b1c00b030500060008163083f19bc4a142b781ae0c520c1c5b11385058e000894e808b2e2447e4001800223cc33788fd0003000456d8183056e03ac022894b093a1c82022c0eb092211e423b8713083e0c4c0b18501096a011215bc2b71865060e0008adb0d66060c24e866f11760f0607587208307000456d83c11866252c075847709c61c4c0c18045801e308c022400f801e31120c1c183086d1c8618a820b18011c4e0758c2302451ade19388d2878330c4000c001073b24fc03cc66f126d000603c8b8900f20e74000874506fe1adc3378b350fc61a042668a6b107a24b448e88bb07522014405880f0a12142c3ae89af029a1ef40d383c10d0213345358805135e1abc40787bd10221dc4484883d03420eac295829d111e187c3ed43c186fe1abc43d835d11ce0c0437d833f053e16fc1e046b78d6e01e61ce800115b62d7c367807911f91b4e07b8b8280f32ac411e86d312c21334535880f0f7a065c405814d126a1a0440289af1546) (ReplayFast.packedGroup 6 0x15e446040838af2020a029c57900a521e643c889282c715e40b148eb942a224a46cc8eb1125235652a8892908f2acc44942c98af20b222d1c5a3112508d611a8892846308c444946298c52224a312c625112516de2bc85b68b0b161444946738ce6224a2d4c5a9112516962d288928b5716ac44940478af2011a11dc579047516262c488928b0f161c44945198af21462317c5790c5d16d62bc85b48b43168444945a78b4e224a2dcc5790b7119e62bc8678886b18643104283879e12142668283086a119a41fc8470cde20fa464c2f10b5e1972463c6bf13d91e26024878891870d6443083b305de007a1a6c6870699230615a862e86930e3c1a448bb86da2f8245cc4cd045d1a161b68aa88997132c3c542e987720ecc174801e87f71a141fd48b58bbe2ce2459c3590f7d00061b180010d4522b606889d5141508761ab88a9037627d400f821c91530ecc1dc82f5003d229e01a8118914b0d645ce48a380ae2eda44ec49108ed18b624e867e8ad71a344e04463807215ac5df41d380a218b2059c23918360e4c059846303a5087617083b0839f153410e8251039d226e2678a2891271f6c4ad488b87720ecc1cb89f88bd30e242f44885867e246434b40018d760002441c04b07f912e62eb85990ab5062625c818890fb0bf454b486789a61a72430c3b9076206fc00f47ef8d1a0cfc37d812702521fba3f3c7e7117a214403c485b96f22dea428c6c5093a19bc338867f0b5a0b3c075883b91a619bc45d88398652225a167cbbf08f20024167482795ae17944be480181d604723f3c3a50fce200440ac66f1709200624e866f0cfe16cc4a447e7874a2e3c49e85b316a624da390c0df0e411e8e3d188a487770eec00b800d002a0f1423a44158bce09f420a85648443186c11085808fbb1a343ee47d58d0e0bb23d1c5f7102905160c0814486bb0d7443a42cf805a047a15fc2cf057e26f23c9c01110a11ac61c4833f02f21ac2335c5e50cd51e4635c83348ee309941a44387870e0cf414f86ae80031ae400042bb8616238c33388b482ff16bc15d4083805a020a08fc17f023d1db610585af049510be21f8449085d17ee2fd865c8ed320ec3be4727840e2baa1d3ca79074d1c765b28a608e1f17940f78266899707cc5b14465899612fc23286ce82b3229c30581588dfb07bc50646f589961e8a2b6c2fb05fa232210fc9230c0a15b20edc1db043e209a197ca691569072e19781cb11b91b3e26a8560860b0c143ea46c3845a075a019c42300651ade37e856e8cdb199c2b142d18b1a0b422f4c68d024e142c37a833e8bab19dc46e42a5854a227a29dc0f30ecd118e2e2834e888703cc06f878e882317a42ea879087f7131422c8a34854b26a45ff4049854a118c02443ab83de05421d3c5fb0ad90e862c9859511210dfe020803b07f50cce16f847c865b19bc4a24327806e2e8a152c6710092072e1d288f4833b14f444b41518bca28f2086c0d9183903be03789a30f1d01be1ee806e809301240a8810d009208ca037c0e908f9013e01c83c4809305441d280ef009201bc33685b10ce20004361872710c216c4338866f11760c9c35b804f088618642c982a5074e072c451406f82a20e9403783a10cee225a037c1510666221419688b30cee22ea024c06f02a203bc02483a500020b1c338804f0d7213ac499406f82a20674338806e833b0544077808b06fe19b40ce867110b506761d280010d8608f40ce86710d6d0dfe0a883a50ce20e82024c37f009219c419388d086ff054402488b8858f127c00040ef82a20e943b440dd81ba03bc3c9415180920e9413a8151127e03ac000849b058e26dc4b042c784ea01240a8893f16be23741bf80eb058e227c04383a50002126c075889f08ee12f434089550f36048c34c81930a7614e44028811135e1dc435783ab0c260ae4367895d082219642c585a9111617242a48bc08d9f227c340898f0e3a22ba163c151074a2d7c537415184ea2d7c1d281510d9e0b1c000849d01d626ec1e088a0858f0e9400082c70e1e1f9c44e470f81d61a0424e870f0cda1db4043889b168603ac5968477110612f434ec5df0d391db61bf8087110d1c3e387876d0fcf12741e0479b80ae2efa3b6c76d0cda226a3b6c2c701d61a0424e819d1096226440b898d08ee12f434e8a5b115a1c7610183148e1f0dfc599819d15991b3e11e8800858f127407582c718850546024827516be0e94468837f00021b3c44a81510d861e6c336893d127224ec2c6819d12820d7c1b988e911522ecc38746cf865a2342359c0e704260c522bfc041007e15fa1a3c89f068e21b2013c0c5004d069e16281a68cbf163c57e4163841a058a217c42f1641009e1e88026886310c43f340198b1a0062310c593107113561e18abc8057062c015442b8b1a2c1a16ac59105a90efe212889287531b145f74383837e2c4a1adc36913e1085e1b2821686470d9c58f42df884630ba16bc66508d90b464258549168d0b0626a85e30d29072e2e489fe833b163430c85d70d021cac5d783ad15ba201416882c10856261c4d78a7d0d5e00fc0e5837f0339056645381590cbd0b262028ad0858f127c59e42a9877a0f0c2ad41a78b2a069a0cec3830455014e32d865d0bde18ba013c06303e2014c013898a809301241978a7f074a279402441958b321c72024c049032a))) (q (ReplayFast.packedGroup 6 0x2b562f28a11124d2b4e3648a91076d0cd619a871c95a325542a483cf157928763608ab3143a0eda04bc207012e2b22566cbcb10d92b261b68bda958b163c1d54abd83de283a559c1c50d820eda552c48d12951b6e36d834c94f7196c32e85c30af126ee24489ba91c31d3c3a687a912fe2da20e0c6050be600520b2c1c100b2029c09188e102ca151a53ac12b024e26f24f5c0590382048205bc0d9016d279e02488f2840b015c10249cd88a2151a4d8c68114f525ae17e896a91c329d42a348898386126c09143bb8812101c2008501077521ce364895c90af12544a5407f918a23a44b08c0900fd1e4e23e8729013e048a0d8c1c1036202122fbc0e70bed0b8617085a9046a090a06ec857109a1e4c06e482d85e20eba1aec82d06a60d72416c87311c1149e16e895a86bf306c1af888910ae23841ad85f713c220b2048c0910a4d0d7e1af836911c102460488524907f1b240e183b68d571b0441f8aa50366251c1d845a58d9227322d1c5a5038a06cc0428629046a1616442858882fb0b8c2d88207051a090c02385a281371b1c530409986aa0ba4171817d1492007c04c809b0516090412580470b0914fe3648ad8800708d4001451189d61a7a264c507087614fa20ac4e713cd03f602180fc83bb06cc2888182811313bc34f4067809a26c44854025935e1d7434085db03d20b142cd8ad315c227ac56281dd082a159457386670cca022454f80250d622b2403387ef1546132435584b2803b0ec41d9801d128d2ac64a383b6954b24f40e2883e954704a4095897895370ec41d981b3128d13f6306840b09f92a5e14a828d013229be0c08a6e8cb30cc444a42db85b61962548c1b3038a02124bec36b12f929be156808491e301244784a6186aa0ba41d881c5003d1f863f083e4938701ec4e14a5b81d6310a52cc367037a24aa05dc1290176053a3fec3670ff9025e04b82408bef0da418c425d84ba17dc14648ab8cde22aa2f5c04911f9132e2f584ca934317ac4d04a578bd62a6a15fc5eb057d1fbe2f587ee8daf17ac36b44658bd61192208c5eb082125e62f589788d9f17ac36744d58bd613520d4c5eb0351145e2f5851685a717ac169496f8bd625ba52ac5eb172d29462f58b2280cf17ac03347098bd61c221c5c5eb071526f62f589bc87ff17ac1ff41d58bd60752374c5eb0dd11c162f587048e0317ac38046e58bd61b923c5c5eb0f151b862f586e083eb17ac0fa4317862e24fa527c44f0a8d23e647c886c941b1b045064a4b8c261f7251ec1c5127928ee4368a37866223723c8c6bb0f2128b6337887a8f6302043d84a2b950e21b23fac7f51255186e30d82bd0c7528760d98084943703ac24e8c42942b113c274853e941b13bc35349ff8d4626e626f853113720f9a442c673078d1bf627586a28d971a1c44243878d1a0e1a358c68d0d61073e0f081ce874f100c1d342218b2a08822b8c5db0df9004e0df80128a8b16bc2b843358d7e0cd228dc51b0d95128e28d84a2838f146c0e345018a36140227ec51b09f913ee28d84fa8943146c25044558a361152229c51b08a510de28d843689ff146c27f41838a8a060a2a0c5410305150e2a181828a7f14fc0c145478a8e060a0e0c1c1030507160e28182836306c40c141b38366060a287c50f03051386270818289bf137c0c144dd89ba060a29ac5350305070e0e18182891b12340c14495892a060a29bc537030514e629c81828a6714cc0c1445188a2060a298c531030514be29781828a2314440c1444f889e060a274c4e9030513be277818289db13b40c141b98372060a278c4f1030514b629681828d931b240c1449b8936060a275c4eb0305127e24f81828d7b1af40c146c78d8e060a249c4930305126624c8182837b06f40c146b98d72060a360c6c1030524c62128af6866b1af419a492d86b21afc17888608bd724c4337892c8997132c2f5425f86aa097a4fdc36506251bb651f86ec93f30f3c2368665097127d61718365076127b6113839e93cb07e411885a916b91f5618087d48f8306fc3e049db86a60c4a4eac54917ce099a4e9cbaf0fb5270e080885a8ddb1bb4185459d879e16742b287cb11c61ea44058b5708d9270634085950bbe0b144fd49bb89b22b52239c4730629080616282009373063c1d947f58fea22960d7878682fb0d64452838f13a60ecc16e817c936f16a435f82f10bde189432a49a1860a1fba4c7c6bf14950d2e00f834a8feb24ac1d8839512b51b0e1ac886086870bf406980d10186001c3fa834284bf0ba443081af0e85050e12f86c280270bbc52e40118026096c0088142931725743f3886a930b256c52e801f0649222e00f8085003a0eba41fc83f1115230e41f88c285d320fc174497d907e28b210ec83f043922a641f88a8809f20fc0274861907e2182193c83f064d256e41f8bd8929f20fc5a74947907e27e20bec83f02f923be41f88ee925720fc4954941907e276a3a1c83f0e850f1641f83c4880f20fc2034409907e1022200c83f08011eb641f87ac846f20fc11b493d907e26e2050c83f01410b6e41f82da8f0f20fc3c3401f907e007a042c83f010924ee1188588926f142c552852692470d7c351491986d20ee2489c4d901a2198c185874f12e62ec2331c6630cd228da141c4cd0b320f3c2eb8a2b050523061a988e8912719fc2db87da8af3) (q (ReplayFast.packedGroup 6 0x22aa27ec9dd11550bae17588aa86ab0d544554145828a22aa102c2051155025e04b88aa84d709ac27e416584d605922bac26b0ae92b2656488aa84d309a445542db85b622aa3b1c7631155026e04d88aa94c32984455425d84ba22aa04cc099115525f64be88aa952f2a5c45547b184d61ec212fc25f115527ee4fd88aa802300444554985930a22aa4fac9f511551ffe3ff88aa91ab235445540b384d602ca45dc8bb1155000600088aa918f231c455421584d608525acc26b16b105fe0bf88aa8e4f1c9c4554aef95de22aa2a2c54511551c8e39188aa8c1318244554217842e22aa143c287115517d62fa88aa828309ac0a04a25944a22aa524ca4911550c3e18788aa91df23bc4554ad995b222aa571cae311552ae655c88aa864b0c9445547438e8622aa3f8c7f111550d161a288aa846f08dc45541b5836a22aa286c50d115527f64fe88aa80ef01dc45549df93be22aa4f9c26b13e501ae03588aa85b30b64455407584d601d2144c28911551846135861084ff09fc455460d84d61832036c06d1155096e12d88aa86ef0ddc45542e385c622aa039c26b00e50bde13582f685270a4c455428f851e22aa148c2911155182e30588aa843309ac10c428d851a22aa14ac29511550de613583788be317c445546018c0222aa303c60711550a1614288aa86c70d8c45541f783ee22aa0fec1fd1155083e10788aa85cf0b9c4554203840622aa1b5c36b11550d861b088aa86e30dc4455436586ca22aa5c5c4950a851d2e1b5874a8aaf1a1c26c846f0f5605343a8880b0aae294a36ec0c30db92bc624f81830a86106c219496395e222aa2abc9630aae27a24b1c14d10161e840f181f30d0e0bf44f482ed0ba2178c4b147d3917a2572130c7d314f908b6116826103ad2c6e04081af129d2bce4a5804911e61aec29346c3892211d44d180370789149e29386c2957b078c0f9800685170a2c45548cb96be232a549c68915252aa658d8634816304840588122953b070c29fc53f11550db64ad83b685d7182c1b686bf05d609a43f848598d7621621b9c37311551a1634288aa94e701f404081c694c724f41d849e78a1e150a461c2cb118521660248858933b16bc35b490f85fa2af2108c2111155235e4ce88aa8e5f2aa445545fd8bfa22aa384c7db161d0a7631e829d0c6d06ae382872f0355153e0ea8af28443165430c84450896110428587090a9e20bc5578220917f125452d4847908e2adc615887886bb0d7418947fd917e25521aac37b070a0ec41aa88e88f131a8c4b0459d89be13bc1f445858c4a16122b4c36916da27845098c27063113ee33789e688e324a42388329011511c635d8568880f0cc442f4207840e22aa200c65b083a0eee22a890f00fa027c174c4b104750a06141885e82bf26a43c4414586ca1ffc0a286c702be26a4188820f0802101c0ff850082bf0d943ff84ff0ffa2a7427d414586ca12f40a28281073a298c0af84ff0ce219bc0d981c515221d0c1d882ad06222ae41898a7303b2080c10780b900e20a442e48865112e0cc446f88d70b3a233a0afc3650ffe06f43fe815f0632083c27d428186ca19bc4d487ff0a7627ea0a2c36515b223bc1dc82e9076614343a1818f030e05143378281077613a424c843303050eee4d487ff077630f418c43bb81e611c41dd428181e20a0227dc401080e13ea0a2c36511de05141dc82e316ff19bc5bd88d285030c64140816896f70cc444b414586ca0ecc1dc82e9028a13fc5bd41458e860d943ff87fd10660514140831896f70d9417488290a1a0ee41718b9316ef127c42d48c5811623123b4c301070a1bea1fcc76907f11ece3d988aa92832504455417d8b92177c0be88aa96d3133434a4b6385d622aa4c7c4f3131d2d761aa88aa89931a0440587ed10321a5431b86ad097a13225abc07b035e063442d4b538b92176c5a2cb4511552d3e3fb88e8968f1dcc3704b3f8db20e2a585c681090a13340f4866a952b1a043d0814d135e202c3dc86af0d2a14ac30985c9152920a61d983b914da062c15380848c1f0da40e186c10765024e2eb8687074a08f42a4858d0126288c402880d130e26bc3c186190d5e2a7c2bf8389116d0a863638b0a812716342a485d70d0e18641d586db02a20eb45228add10520a841c2838903c2024c115c60f04552cf630c88b690ff28b443f4b3b8b92176c350851786da22aa1e9c549079e0f4c28b4b198ba6179c0ea44a9895a12a429244bf8a122c62233c4bf08cd2ce6233896388b611644bc42a38546258a599c2af11b92cc63ed8960965b1a3419f83051545131e22c84c708cd029605284548ed70b2c3b54a2b861228aa591c30916432f244364b1f891621b258bc23504812c4e1d183ae961f19cc4a54afd83de1592461c4490c79149e29388c2948f147c31b4a2986020e14346833f148e15aa39bc4d31451183e39b86e08aeb15cc2ba85a10c1d22de31c8afd0c6d0c0e18188b6961706f41dc4b098d920ecc1d881b30f0d2c1e31c863705362bf604982d295ef1b0437e4aeb891a11d2048c5090d160b945f88091126e06a24c4c2230ef2262453e456986d215a44f744fd9166204c21284fc9267138c49948af89d624ca455c8ab115d2b862fc85ad05921ada012cb4d100a2044405874111c6009256fc06300c22b6e18089a08e0f187c12a8bdd0e0d) (ReplayFast.packedGroup 6 0x7460248b890d8a19bc0e787db0a92214c2c78037091614ac44b83eb0b660bc43388ae50801032e3ed8041039e00dc3408853099a032c04580d70bca0742065c4cd019628040a6888e839f19c40248b890d8a073c33784150841073e33789dc82af11cc2b9403780922e24362815700f219bc24c867f0b5a25140248b8902ae01e4362866f093219fc2d68037097a2f8c33887db0082073c06b883a85430ca446941cf8d02209c44b403788ea00dc1f08403089e285457d854682af0104340885300922e2436283990cfe124c1d482a102ae022c33887db0b1e26ec5f68331112e073c43d41578bca0f3c06581ef083a055c334866513022f1220ec1ef0bca1eac3d3875112fe19b45e242a190a60ea41e7804917121b141cc867f0926122402080d716c60a84045809b019623a441e89090aae21ea1d4c049171210741d44421807614f45e3441d8d8a0e6433f8493061219c45c343a98752022a0e7c1bd039d0ea60248b890d8a0e6433f84930752105619687d7112d0ea633889dc873316b419685a70b66162c4298489008201245c483cf07320cdc065888d104a0ea45b182a1013621c42ab88e88753032c2a483cf03de1794507866914050e6642985b30b160104340804917121b1404580d70cde26ec44b833117da296443d42c9803e071445442a180922e245b1836b054101060248b890d8a01045f1803b04ea19c45bf40418082124c1648897007614f21b6c1d903de27bc04542c98ce20104249803b13ba09d20e7c3670751014e15883b6808301040e787e300f219bc44b804917121f6c362803b0b660bc433887cf131e0eec2108a7300a508e650884470b9207640f78a96839f01040248b890cde117c362803b09422f8c44b404180762e4c1988744807713ec01d85ad0d8a18b43ed8ae10fc600ec2d686c50fb619c433f849f0592010431686b70bda17243378ae100f21a042668695100a1d744d788d3112e2ad4194808b064613fc51488e7022f0d4c174404185e20eec210865b12b6045c1cc403b8e8a0c6c01d85b300922e243628be305e201043ed849f06da256c17882490842016422a84050af21072020c03b0d8a2f8c24f82f10b661d1418d8041076e045c00183990801010601d86c517c6127c17885b30e8a0c6c15a84010fb500ee02087450a0613ec01d81cf11d2196419687e30c6219ac045823916c60ee40db84148cd7035c337866b0fb51bfe06b808a8cb30cb401d84fb0a06196404580d70cde1f6c3f1866b8c6217943f38b2b123919660e788e9007613ec28187450c621f8c11c836b082b1f9c45c880b029a0ca44488a0b10e108e60f786310d0e1f9c19484cd11220876242866a839f00ec27d85030e8a087412f81cf00f208e4174c2e910c20bd400f423986360d4c0458a5f17220ca444888a110e212142f28912839f13ec12f803b0e8a0c6c24e862d0cde1f6c2c58a1b059e022c05c82fb14be0c2c3a6897f128a15242ae85e50fc500ee27d88510cde251427d866f0a061d1401d8839011500ee337889700f21f6c3378b350076247406b866f0fb607a422387cb0f521f343a087c30eba24241b4891f0d422fec25e85c90bde197c5008ab50cd202e420a823910f623a406781cf070a0b0c3f7450389f6127c3a2831b038619fc2d383f9107e0ee4428865908a229b40c18547043a0d6425a89750a0615e45384659893e19fc1fc883f038614243a2831b10b6194433781088ca3002402180b08a1301ec0c5885a87f3070c3c3865116ae060a174c3b3114a2182020c6c509f500ee020803b007e0fe441a424985d20922247c0d10aad02ae05586fe884329ec1db43d98a7a08ca0d1c5af17d5030622d80c108d1051655087a11269035e1ec84fb06ca1ffc0a280e701ae0f520a2cb8d07b213ec1b287ff034620cc0a2839d017210844268a2503b2217c50487a712fe111c3ed43718fba234a193cb9500321f0c15c89af15560ec2107c3311121068e0a281a3073a2e342a98421090e042c27d836507b202e43378a250942080c44988c716c62b643f183b1032613341bd8a95140224720d1c74509f6083c0d183650d8a1aec3ff87d3064e27841ea4327828a218c4378681144a2ae40ec8869032a217a107c1a307b2039c5c941a383460dc4024820f144a01120d1c145034623c451282030cb1068e0248045034628941988326834701241ec80db0842068c5d68465088a26d443a86bb1101119647686bb1251068e2a98421090e01241ec80db0172133440a86310bae0a0c5b5890111da20d443b87b7102e28940cd81a316921ddc0ec82030a161424340889115321a5449087c915090dc608583d9028a03d41b887ff07a90f664fd84fa864f0844101889883fb0f641e9415f950a159450385610bb211942a68b38828b07f40a2837311ae057c079820f063107f60a286bb117619bc0fe84e309e62ad20fec14506e61efa0a2cb7b041e07f44558365028a26a4193848f0ecd2dee0248a2517112b8e414850d16ed108627d836508420c441018b8d0cde1d142a98ae316f621925c7c67111a513262eb867f0b161f6c188861903b213244718b98971b01245c4866f15722512571c49f03862b8c44949dd8662234a455c0490089108636384fa809f07f402742f78842109423a42b7842a0ada153c3b914da0a9c17b474b8e96))))) (q (q (q (ReplayFast.packedGroup 6 0xdd43ed4007808601e4047808b0092024c47f81210d8e097c47482fd0d1a127c33f858b03862454424803716be0b8c2d588df0a1a0ee41db83551252152430c8af111620f3c283818f01a21ad40428a0f103e205c14b81f303c61d943e28ac30ed228442de80068127048424f804300f2023c04581630d8e19fc12f88e90372024c2d541b98d8e097c47482fd00f2175c4b888050eba26bc3588a9f101a1e0c40588e3029a127c33f81c3008606e443f897d06d62b8a0dcc58b0bae012406884d907d627e40f588d9104a2cf20b1c079169a202c2eb80790086238c02488ed14221f6a090c0790fc6010c0478121011505060dc887e824307bc4e9408f80922e24047849f038619bc3ed894d0c321b1c33f858b01ae13241a98bb511d20ae450f86da813f09b42858632811f023c1418852811f035c2ed8929088a10d45984079808600dc03c8497093e023c06b87d30242027c3ed412180f2125c4a28079058e023c1b489e1092e2db420f8766811f023c0458079092e0ca45c7408f811601e424b8945006e1f4c02182c7092e117c3ed8619112e2d7c2d8816311a60bec33d87d903b2081c090852711d20dc4047881f024a1d4418580b901a221fc0db836f16062d62090c49f092e027e4c9894d0bbe10e2047c2fb0d1a0dc41c28a05103d01e601b88bd0fb601e4047809f065902c602c80b117a1027e27d80430d8e2724338866f112e234c04f832909b2022c08fc32310fd027e340809d0a0e240c544409d8d8e070c3378671006e2bc40c1807b013e2c92047c7db008601e433780371292247422f8b35099a1a040248619087211142c985df0bba17344e38909107a142c33a84ab14d6201440689af0f06212c31d829b17f2023c16940798fc601e427d89d10ce219bc3ed88d3023e251435d89c90139047e01b8948813b1aec27e858b0c32225c1118471058a2c443f48987135e30843ee86a911d2212c409835911660dec30285f3065d01e60248b890fc61ae4338866f00f227244a240798fb6070c4e886b9006e16dc27e8079023e04240588651028201f404e8a6d1439047e040818b0f62287203cc1c310b6048403e809d143a0ee41ac8a6c808701240218079023e022c5c489c506d21f8a08fc11f0ce219bc150411f823e01e20dac2e302fb145c1dc411f89f6010c08f817d0fc600dc3e986bb0cde2fec35184e3112e149c47481b511762ad20bec043023e00dc3e9817d0a2e0d6433788e9112e06d624e87db0d7619bc33889c9059e02e44b5894482fb010c3f1411f893a00dc3e980490116035c5c489c501d606d40be836911d222845988b5f010e237c4ab83850bb6163454680668087303402184fa81cb05ec45b404381ca047c34080370d8e070c0e086710cde010c3ed8b1d13922efc06c8bd115e2141c5448817131a1a6425e84750e52151a0e0c22101ca05f418486c70cfe047c44a89c90b56246c49c80930a9223a456281c08443039411e807900871b1c3ed866f0ce219fc0e180370b6e1e9411080d900860484084807b16ae2bc2021c04300f6027c2a3818309ba0f9a110c1c3111211dc02184dd00f6027c1f3818282fb1b1c33f808b073a03ac18a846308f1047e0248037021605f2072c049006e042c0728079023e05f64c588fa823f1f6c08f86710cfe19bc2c586190d02234c27d891d112e11140be8ae90652177c37f411f80921f6c08f867f09da16c447b40e580f21a4c01b86d1021603944c541b586a62712072c0e509da1f6a072c66f0d2600dc368811f0d0201245c28897128a1f6c0be8a89102e206c4c687830442177c594887f178603940db812314d612f403781b500850886597891c82fb1f6c2ca8619107a2424340817d08461a54402880d130e1e0c11086368847134c250851f0a3a21fc1e4804d01ca06dc48e87ed02461e04441417d907a24242ee85cd17f205f4594887f01ca29ac25e847682fb165430c8805101a261c3c182210c75047e01b8b5f0fa61f6c30c84ed023e108c2ef8a6b100a26bc3378371128a23a45ae817c88471a0434a87db006e1f4c4068783165e214a08fcb5f097a134c25089a310fe03940db8b4116aa1f0408f8109016a015c0c5816b0e96108c03944ed8c321a042eb85490b1a13b42ad87c311c626bc40587ed0d5a291c34a44ed89da16342a485d70c321a041e483bd09421a545c08805101a203c290803f130e26bc3c187bd126e15ec356884b097e18dc4df80fb0a461dcc55644ed8a92175c3408b2f0fd61f144c684b90d2a0f24250c4bd09a611f4249c0e510fd122e1b5887e88e7137c4f3442189da21fa20ac2c50bbe1412200c44511690fae26c80d10dd906f60de887e87531b0428842c98d920b24584439981ce015c0914395849a0a321b9c5171282256c1ca82d907610706171809a810716c436387db0ce2272424c8a2f0fb2002c041414190260d640a081c0844b03a43d28479184a0b7c14a41ff8c020dcc35041d1806e1c720e7c2250de5067622785fa8197123426e8aec80830bec5f6403b870a23a201bc66f0076219401d866f006e022c19b819c806f01245c480cb00f207fc0208037039e134c51641cf8082073c06b85e500922e24362866f0fb61524429858f006e1a0434a88051016203c4c388e30f7a2b5c2ad81d10326066c1cc82f1112d0e661dc836710f5) (q (ReplayFast.packedGroup 6 0x21fa1b7c36f10fd0d9e1b3887e81ab035443f40db81b621fa071c0e310fd13d627a887e89f313e443f413b827621fa0aec15d10fd04d609a887e826704cc43f4139827221fa09bc13710fd0fe632783f88a0b1a3c38340b386b202ca281c0d10db913fe0f78abc84d3101413444fb85c6261204bc2e3012d104e242841287ff133c1ff4375806e0dd21d0c68f074113be0c0850889db00dc3c4446788b2119a273c4871135139640188f08517080c14542eb880a0baa19ac037066900761a9801c800716a400140a181422a5a0bfc2e702fd138e01b860285430c2415044c986a6285a255c0371755128606b8722893f01245d34497806e2dc20e5c1cb092d127606b833a892f23d447e44778be6171a14fc29f0ff111ce4938037124911c64228037108111b6436803710d511ae48880371219118e2798762889f1994333851706de07bc4d2887e84730c041c2880b0ec20d941b38a4d0ed221fc26d82388847256c248810d129d107e2e485e50d4225821ffc0c9033605521d3c405074d0fb6023828e811b02345a8436186c221fa0bbc41b08a502b60bb80ac860f2bd434b42d385e21b24169428b86ca0b8c14542f58dc226f436f8255060e26b207ec78705ea03f2052c0a50ca50f6626e847686770f64024833b11f90f66509804913f623f20b8c17110fd0f4e31482b10b110ea625e8a4c86eb133c266887f06ea25821d0c5d30b810dd635f837506de2d921bac6bf06de2c9c351437393960d4c37743718d9224ac51e8b0886d7276c474433b86ca1ffa193c36b06760c9a1b6c32916650dae01b892f0e110d7e49080370ff90cee11e859707422492193c3270b3e0cbe3ed8926864f1f6c4ae432381fe18d217fc4e710fd013e02784788593139443f425786a60b2206fc0df0a75001e19e833f04ae04ac00342ed806e0b1e36485ea8553143c5c540f98d7a03e426f821d123e0b1c15442dd91c21d3c3a687a912fe04842b142c7858e0b5624a82be858f1af407c821d038600dc239894a857f00dc4a5425184a209544bc40f9806e03e42f541e5910a24ea0d8c1b1092a253a07cc6bd006e03e42c58b7103ca0bc432e8927089e0fa44db83a90b1e0b1c4aa41e5806e03e444f81e50ffa03e42c586bd156e087c27588ea83cb00dc49740f9857e079407c887e84e70f3c34682730bce2cb413580cf00a218aa169c1c30771079635e84f106de2fca07cc6bd057e17bc4bb88c5075200dc49f80d101f20794119889f11ba0bc44db82fb124e122413a81c30772145c56882c78bde10144ce41e58d7a17bc4bb88c5006e252c01b86770cf903e635e82bf0bde2d3c35e82bf0bde25dc46282c705fa0ea401b893f01a21a7c45d84bd03ca03e44aa41e585fa034401b81e506161d3c3d4846f07921f1c2d78a2a83cb00dc0f242c7857e17bc1d48037127e1af446280d1058e255445d82d314a607960ec81e512ce227a169c6bd0bde1a7c25e80370e9e1ea423783c90f8e252c2d78677059f19f444f42c7857e17bc1d481c30d7a0b1c28b8b6307710b1e46282fd006e24fc06880f983de03e449342bf8d7a00dc5b883e909de28345e78ab70fe20d641b4887f12aa23a446281ef05fa0afc0e18a4f124e120c24d893f01a203e215fca0d06d20aa64628275054300dc51583d917910a6e2a585d30ab909ae19e833f049e29d211cc2551659088616e83ae843b00dc2f541c18086227a078c0f110fd06e644b866f113d058e3c3883e825b068418a41218cca155423540f9879e0c2c507874f0cca1ea45eb409d97e21f82049c92700f3133410e404d80022572021c0371179000601b87d300021f6a003c3ff0e7100060038049009a127c35c800101162e241b4866f13fe0272000c00111d2001c02686b900f2010c04984fb03860dcc28b83b90a1a20a41718b7681271ae4024896b01a221fc33784f101f223ca000c007009a1ae403c804902160cec5a9800101261f0c3e687cb130e1d443d48a210cde048445988f2824301e4090808b03de010c25e84f110fe0344185866905f611a4236867107da233a090c6b9093e01245c48369123e26e404e40938b1a15245ca81d903de245c1af808a80031ae40008b4509be097c3d1404d80f20124021845f0aa6001c047868d11d2024c04586890d161e445a9804d03d619bc5798896809b18642c68b9500361f0c47189870fda28841be804d0882153a049c03701ae2e2458a826a811f0124047808b01ae2e241b485db0d760db4193408f8c320124047881710361f143998bcd0f2219bc47983730a2e234c16a889714920b8c48e82390771023e047866f1079023e30c86af06f61ab428584bf00921e4404785cb0bb22d4c2ed88e905fa0e1454f809303d604843e188e3130e2a843f68a21057e2c4455741218a1618642c685490ac2111c1de8aaf057e1fec0964093919619bc5248896811f1864356850b0d5e024c4ca808e812716342a487c311c6261c3f68a2105462cbc02680fb08962d1a047c6190b1a15245088bcd172a0aa42ad81f303c6023c3f48b06811f16342a4898714420f4c07d82ed05fe1dd2003c07900860124047808b000e1f8c34085d716d22014405880d130e26bc47187830fb615242c68619179a1de42bf8a891096013431c850b0546112c169400780f2012401b849f012623fc363867f000e) (ReplayFast.packedGroup 6 0x299a01ac0370bd600b461f80530c96191c00482eb006a06cc29885350386041c24082be806b002c175810107720edc040823b01aa015c01a82410316229a06ac00b05d608ec2f6840b0202109407c803701a902062f6840b05d6040421280f9006e0204158803501ab2c841b3820914ce09040798aa517a900d60048057048200d40918119092a0422029c00b005a0bac080821d0d920bc432d8bbb0a72014c11d40b7839621b2016c037058e02dc2f8840b005a04042d482eb084a03e401b82850c9a14e4228853303ca17ac1dc83b7003e08d420482d5164208641bc82e101aa299404242d586ce1c845334235977608d4042818b16f22c841b3820914ce092c0798bd4850b16a401b865b05e217aa05bc101005a03e4212861105ce16a41758037016e090c11a85eb0d922984569865b074614bc299818b05d229da05bc2eb020200dc142820316420b4c2f5402d820216a421280f9006e17f42f6802d041617ac36482f10b460ee41db865b08a2007c1bc84e107d100b621281010bda17f416a82ed0b52090c1188235049603e432d821d0a7211441db80850316061c2ba802d056e1f6405b83c485d31eb41e342d582020bc410e42b78cb6092c228805a84df1b240e1893d072e11441378182820300dc2f58037113e0bb407c82e9084a070c080831b0652231424e802b05aa12d429684ab14ce200415b818d117e0422015c1c306ce2c241dc802b0f0d0b5607c803712c20bb408b88e90d0e0c6c0e1889f0b9212f434d88050ea60b540c1864d08a20edc42d865109de03dc0848b83044619ca080c1c305da00dc46e8101127a114418b885703050c5e080839704df12d40aec67707cd040617687f5038603e401b8961084a12f441f816316c61934080815d096a12ac340826f12a905760c181910936057425b8a6685d300dc174889f06622374175c677057d0ba601b886c84fb00dc543889f006e0ce419888fd11ba0d9c1b8426f904e0aba10ac15b0c22085c39d89de8057038c015831883a30d9c1dc40f58622278c10a803501e900e635f81d08007000c01c80a483a7179c2688065079a1bda052c6bf118a0da40e840398d7e029400180f9006e18c4488884512aa249c19a83590a2e0dbc47481ef05fa09bc2c5835f113e2ccc17889b712a2074c201869f0b9209f418580b913ae0f840168039049509f625283850d1a1d1c3a6875d135e1cfc3b4833f15be0c1412a824f024a04a4093827d12de290428386b5158210c426886f683a700dc4db8951066a0d64474838505e20bf4346851703de0dbc422891101f21afc24b83e906c6195420784190c2611ec05c830b0e8e1d343ae89af0ed20cfc56f83050d6a0954127812902562a8c417896f03a509be01b80030d7e02944aa892704de2cca082c0b9129612440828aa908f109be19a835911d20bf428b81ef06de00dc422891101f20c6c028830b065202e444f89b712a22c8c44e894a82fb0e14346875d135e1da418286b504aa093c0be4051870a1a343a3874f0e9a1d744bf8769067e0c1414d824f0252049c095896f0aca179c13786cf0a1e0144373421f870a1d744d783870ed20c143ee825502fb1b643ef40a581f2211c2fc85a1043e189405240a385e21012001c2e905d6113c0018403006e1afc43c80f912aa24fc44f8b3305e20bec16e83630a3e11540ff80a302f90b7617d82f101f200dc49f8485079e1afc30081ff06de0b74202831685bb18040f785c905ba044a0ffc1ef1159000e22786bf006e231444f823306d207fc48f897705e2278c48c873b0762060400180b307450d1e4628369068d113e17582e90d7e21e407c803706be113c1ce848509da144406780c9118a24444228955055e21b41b481ff079e237408b841f03d22b3c47487610e7a0e141618ada89db1afc349836f05fe13b2288c0f9073a133c07c86bf006e23144aa836903fe07a420f82f2889f00dc07c86bf0612144428f893f090a2554375833714160f3c227886c8a3f0dbc17f86a68a23144401b86bf127e0c5c068836f0fea19f2288c23d0c02297c2e480f90d7e00dc4aa893f066e0bcc4368329099e23741b787f4880b06dc1dc42e98c6211cc35f82e90bde03e42028625014a162c4bb89b7006e21e44628955127e227c19b83cf0a221214375886d0a3e2804227c7a712fe0ca42b088dd089e1fd228fc5ef0d7e03441b786a085d300dc17483e90d7e0da45fd451d866211b21b1c5a90f190bae318847285d318c423988c5006e24fc01b86bf10f2255401b83e90d7e00dc2ff82e905d60d8c5b18a190cba16a412f8a2a85d303e435f85ff0a3a282c3d5875101a207bc52986bf0c6223a41ac82e9054211b228ec36f09f21a9a288c4bd099e0dbc353450f8e0226f458c8abe8a1b1afc55b450991662e221b0c49311390d76249842108f9039630c8805101a261c4d7878312d22a24072884a869f0d8412d801102760d3a1a6c34d10ce03c41ae42f785ee2bb20e3c3850db5051e0a381c68a03051c2804379828e0de207ac14701e901d60a3807480e3051c038416982d221fa0b5c16b10fd05b60b6887e86ef0ddc43f44f189e221fa270c4e110fd06b60d6887e80d701ac43f416182c221fa036c06d10fd01a6034887e81c3038443f416782ce21fa0ddc1bb10fd06de0db887e89ef13dc43f435786ae))) (q (ReplayFast.packedGroup 6 0x2dc1048681022624fc2f281ef08e211ac59484d3100a2044405880d101e26bc3a888e30f7a2f1405c80cd017e11cc0e5809d02a20c1c2b183f307ea24dc254852b0326067c4a584570dc2124414b894e813b26bc104854b0a9a135437186df013a12fa040c09300a229fc0e0895d009201145668209118a1a0417d8113127e0bc43498081016f1b2405b82d281031a4c26980808227179406889e913222f12028c04300a1030e11982be80cb08240f7899500ca2e7c3e64065817e033417e868d041207bc4ca87c30f9a1d740ed874104f61b7c161824f13420e243704051863e012402280c300720d64474893f04662c8453f8385009201144ae88c505fa0824001854901f2024c0f7847108d611cc2c78051022602e406680650bce174c596876111c615841e48c0508f1019634682090a92141413387c311c61d7419f8b2d02960f3403240c3863e010c104895d01f223140498049008a000c0ff89268127231406180930412145419482bf1016238c56b82ae81d32c2c493403992ba00e449f40c38086030c15f8049008a0c7c1b78093047a23144ae86bf0fea28aa061c09301530ca446240938092011402187d30466024c17681bd015224fc2108b210936124c142847d12a6048a054c049008a024c0de87d305da231419c831f0d0208242f2804314fe0bec0e082f1046611c42358b2107720edc1ab837b11d202a423980e902421f0c3e688e30eba1d4440586fb060a2f14160869b04aa030c06984c512f104861048049008a06f423983cf05da0bc41dc835711d20edc1bd86810bca0bec0f7847108d6158c2a5854d0242030c06986df0e3604bc40282c10d3613143c5412f8eba05f419f8179101104860f783cf0bca158c57e85a905da2e6c20e8121097a120c4a58543023a253c23f83d281d308241e788c503de1524040858f13aa118448740a985da06f417883b91642231405c816701c22f143a6847312fe1c3c2d482311296161424a82a9149e0fa2049c8c506720c7c340804314fe0bec02480450fa607041788233041207bc28a8b21100a204440581b70eba26bc3a888e3178a024c49f84730e1e16a405488e906ae20b41c9801f00b203a44f940a9870a1da435887dd070e0cfc389825507ca02a4097871f0fc9024e340809304110ce60218049008a1f4c0e082f104661afc1b7840516410cce18c89a909410c3e18781b8865b122c171840485ff0bfc36a431f92c200dc4af4317892230943cd8b1b0246251c58b895a85eb02a425940e9801203a439a42c78d421a8c17f849683ff07bc26781ff0cd20b1a13cc79b184a092a0a4c4f70d45033e07b82d8811b0f3c267854914222bfc3e187cd0f96238c330845908b61d743a087a91412033c032825106820cf413d8149024e0a8c0f08279011a0bd2032c065087a105a13dc27b02920d02175c6310366249c518896085d3062c0c0811885c30c7c12442d984360c82070c0e10edd0a76216877314ae0a7216bc06d0f1d0b561bb86a1077e1a8a163c4850cbd0afe46e803711b50a263fb8bfb0c19071617182888163071424d80b08567032426c8489079e2b2a148c36505490a260de848b07690a162748a4e84ff1f4c135c1eb0b36175c1f5423f835a215211dc0d7093a21b211ac20906be11cc1e782d70ac108b6158808482c7270c1c78162816f126c05b41ad891606b2080c4210936124c08042198f062cba04cc517013209fc3ce421589be070c15440b3924602cc3fb41f991de28f40fc420d836e05c408c816905fe1bc2104c32d12a904ce1a58133010906b647781ad03761d0c53141f987620ecc16c8a9083cb071458041d381e20c4a05ac0b502d1074606b83690d761bf40008a9b01e900c6148828d006201c20e5c43d03a506ce4ae89550b32249a0c1c00112c1059602c801e82130ccc0b8410182020d72083c48d05ed040616f817081e7002c32a85370cad03561c28adb07ae09aa05bc83f06f2007c228816480a70e14135402d86f201d400f84510025002e0058101084a00b42e1863f0c8a03e40298243006b0acc3178586805b002c32186450b8618fc1758101084a03e401b8b21016e0b4c41f83e909c2249c016801300b20a241258611041a01d2016c8c5006e211448880f912c20ad40e186430c82007c042818f0306120c24d83790bfa23a449f8955079e123a005c02d006e0bac0058b21020203e42128035016e0bc42e4896111ba0fa449388c505f61374270893f01a21a044f4881110161d44471830b142225542d788a303b21f6205bc8dd12ca23f2005c0f9084a040401a8053001602dc10e8a9d0c2216bc0b788a30fb102de07c8425020200d4029800b05ce192c30886b30ae605bc02e405384161844101400b806a00b41758101084a03e401b80b70d920bc40058a910a72196c2d782150c220ac44fa400b85e21b2407c83b70a7e18442d7820b02b60adc158800b047500d601682eb0202109407c80370816014c59080b70d920bc40538a67006a123433c40a7837a074201ac101006e0bac02980b705e21b2459080350b8a17c421284210e4201d420481f9056e075c1168649047e2b4c54880a70306063c0424053884a040420585ed005a17c406a821d01f20b4c1b380530936299a06ac4bd01f200dc040c961124e25544628a4d0f921c3a029c36714b6) (q (ReplayFast.packedGroup 6 0x24fc00d868100aa07a40ca40558412003c493893f00361a0402a88c5050618c40d988451222012402285db113e29fc04a84d913761cac0ca80bb10da252c402880b03b2070c040875d029a238c11889f903ae02e412683190ed2230204ac01b0412003c493893f0d020154462806380920234022405583de065200dc93f12c202f400d8055118a2ccc0078209124e241c11e8049008a18c418d88310d8202dc059860e80ab006c028c2330cf9006e4b08209124e24fc1e7800f0c6206cc4228911009201142ed889f14fe006c36080bf0612018c1b4805103ca2a6c244801f06f62b3c47487610d1a0c0456f833d04aa030c02981990596015422480948187135c21f8416817f012402286c1046629fc44f893f124e003c10488c503de15c417d87c30f9a1d743a88b210386149c474868d070a0c2c19f80b901a204941b784f102d9006e49f892700920114007820900360c240318b0500a1006e49f8927090a003c22280bd04120f3c31881b31222176c46281ef0ae2006c3e588e30c3a185c3c287a90f7a1fb41fb84670ed60f7c21687750a16129c0ea40bd8412003c30c894b017a11742ea40bd809201144b08209001e176c493893f1422238c3f68b2f0d821f0c4c38a7d0f961ea43ae85490c320f3c31881b3108a244444f8a7f044e02f4184806306d201440138a9b019212241bd80b317ae11bc47486690cc2135c1d08aa3067d02f60078209127e176c4938a110f86261c53e8a7f044e08cc44f8049008a238c3f68b2f0d8226bc3ae85490c32211448888c505f62c8429388e90d1a25ac1c2887d067e0c0c06880d30d6a11640bc839e814b0824007838504c200fc05240bb8d02003c1048a23100a26bc2a48bbd075a212c18181e103e20b2c59f40b78d820da40e182a70c1d02ae4b982ba814f0da415240a58412003c2c6854906021a342ed890b04c20b4440b881b044e1c2c39981fc811b227c1b389f10119027e104800f0bb62d2a049c80d0f06202c4718805135e261c00786810412176c30c85490b1a2e6454489690c7218dc25f809e80c70d9c0dc89f112c2065c4f14051868e2582010c209118a07bc00785db085618642a48b950042112c22087c3057a261c4d78a210afe0df425f80fb0eea1dec0ea86e90d12142c544400f8fa600dc007894a8057136c1e68c070d35003e33980370056003c0dc83310185003e049820900c611cc2a4802b0b1e009c0288037014a24fc238846b043a1794007823d14fe0a9412b88e906020e1411c850511c6156c1e483cd165a252c3ae8aeb100a0ea2052c4730056018c34082090bca0acc049c051001e00ac10e827d0d920bc4053402b801e087401b805110da029400780510d92024c015803700c606e4193820903d2179426c8a4d1016238c12385648127014400780370126029649f849b14b5024e007847300a20b4c1b3803700c6070c10485e509b2293440588e3142227944a580819426125408e839900f303fc3c74063801e0c7c07c87d280c309443b4403981c603c4431400f8fa6082401c868100f2134c0308827001e0abc15f400f801e11b41988061841200e403c851510221be440289af0eba003c23684d3033600dc238846b009201140288a7f00c224fc152835311d20e1405d871315be0c140aa80c50126188c2a480ab0fa90186104803900f2145440787bd1016053440886f9100a26bc40684d3001e11b40cd86810bca11c423584870192201c15983ff09ce0b9405e89370cc61bd4332806300c2113436b87990f2e1b7c37281e104a6073a03cc03700920114028836700f2074c49f4079810201e401c409388e211ac4748301043d02060288049008a0d9c01c86810412179401b81c1054a24fc5b4880b11c602044f2808d832e0c4a040c03706ce0a9449f8ad5041101361dc83b10376007a01cc00f009201140288309063e0da405286bf058e00e411e80f480730c7c024804506d21afc1638037038208cc1788919076202cc0c083a300fa051a007c04d006e29fc0408039063e082426986810d32202c47188110e8220143ae85e5006e0124022805108e211ac00781e9064e0b0c2b28a3f053601e449f80eb06d603541044079841200dc074400f810200e418f84d30d021a6440289af006e0124022805103820bc400789e50b52284c03c893f04f20c5c6074079806e01440248045038200e418f80810412134c3408699100a26bc00789e51426202c0a685e508e211ac239848500f20f3c12c80c103b207c43348319043e2302007c2090bca00dc046893f054a03ac1a988e90ad6252c2838491001e069418a408d806e082459589268073020401b810b08e211ac024804500a20c241048369068e1afc001803903d2045c3fa85490b220dd447482bf06020e140498485088e104c3e187cb0fa21dfc3ae89ab011a1da456f861f04e5024e0858309068e088c1c283010d1a08242a480930f861d4c3ae898706060c8419f8843024e03ec2af803c812708240858309068e0da420f818481030144024811f0089019630f870280a3010c462809300a2020403282af013b0ca415f4065847a257434082090bca11c42358049008a209c03284d309b223a449f8337065221b415f81c30936058a040c2331642020410488c5012601443408a7f05f6044c49f8049008a25740e082f10d26) (ReplayFast.packedGroup 6 0x702026c83f127a09bc4e6404b801e122c025401d808600742f5404b8282040200ec7d3008600744a586c90936070c142800f05ce0edc12f8b5f0196138c1f4804b009a1eb430a810307450136007818f0a5e0e8c15a82da80970a14576401d801e010c11982911641000e0dc8003003a003c06b8bcb17250086150886c803b0124022800f003a23141b28aee803b000c47c400580060124022800f041200140e0889f1142225442786bb13b20b52002c0050fb600140218003003a003c06b8020803b0124022800f04121aec0da8193003a218c27284bd1236289c3dd878316762cba018c4f905fd00760248045001e1aec52481b503021864104801d028e01f433883a300622d4c22286208063003c35d81b500fa29240c083a31026142404c8158803b003c35d81b514920dec28b82090b1a1524171804d037623a4537890b102e1f1414381610d4500164b0800f000621b453f832b061e2312001c0010006012449f8b0f001e12744628a7f05f6133442289110d0208242a48005124e12141e78b2b14d61fcc55385d10bc6202c22d88e30996111a002c2090a921a0400785d70b1a03945b44003837200c400187db127d000e01887db041200741e780310102003c24e88c5009201144888a7f12c2000c3e981b3088a00142678a0b0f4e053439887830f720fdc3ca84c30a5614941ef81750539001602480450006003c28b82e3036e0ebc02580051295012e0db88d5003e0e44070806b09f605dc0b84005801e0b8c28b81b7075e0dec2228003036621144888209079e127446288e90126012c1fe877d0efe1d744d7897b0f8a2a042b5871315262a7c563809f000a078c0af409f958e1a34007820906861bd450381f312f1024e0db851700ee038408c820d01fe0b5a03bc23100ed00c61ce801d0412012402280310086111430c86210b921f8c00785170d761a82018c209003a0f3c2c785490092011400782e3010212744628a7f12c200c43e985b5088a024c06884cf14162aec3d3804b12fe267a049c51716be0b8c0db83af05c2012c02c83fd003e1df447489af174900c60078049008a145c171849d118a082416e87f10d7e24b4134832d149206d40df8a6f0061023e000889e803b246c197800f009201142398209124e24a400e808f04be30d2040c027090a2cd4337893e804f249c3378b34803b1194493401b86b22fdc5ef877080330cc413a400f8036003c00e82c5041207a42ed80190fb500865e5886e803b006c0248045001e082401081b9004e1a0404086c70fb615242c6809f130e26bc2bf8a7d10962a241bd82a302f600744748bbd075a071c0f082cb045502061048027001e008400d804901020d3440687830bb619bc48e8b2f0fb50206013800f04120204141839c8103006c48d87250412003c2ed80270d022da448088350036024c3ed40278092011400d80a50d8e19bc0138499115e2532013c209001e006c01081b90092011405286c70fb616342a4800104ea19bc2ed839d01560f3c50884890f861f2c4a6883d12121d743d4808106d2131c0e880c9004e1aac0598bd708de234c474845b09ae0182055c8530035029602480450042006c0dc80a50cde25341b4835b1352037c60b40a580360e7405580a50e4902ae007801b088a1f6c104800f0bb610d2052c0210372006c024804512522404232891b0fb6029447480b30039008600d8209001e23140f789d3118a006c0248045001e0824055800100421b1c13a80b70dfa02041ac80c711d225ac3ed40ab918a02ac01080b70092011400d86c7010219bc0008b730fb6006c1048049008a003c318896b11d2204c1ac82890b8a0d2446940ab8156231205bc7e3003502ae00d80a78656025600082748103006c02480450d8e0096278836f0d450086007801b118a0824010844508561f6a010c00f0036009401087da804b08242c687da8037003c1048095034e2ccc0078209010202544228911004a23a405588c5003601240228353014d02ae0078209012a069c1b64095801e020434082090036249c31881b3108a244402480450bb629fc04a82a5011a0d4c39588e9100a202c1c283010eba26bc47186cb067a0c1454986b1070e04a4095842f12de28cc1368bfc812b0254040889f14fe08cc0078209003618c40d98049008a176c4628b2103de0bec24d86cd178a02e43cd8888812b020453f800f0d020824349801b124e18c40d988451222012402285db088a025446282a5011a0d341a982eb100a203456e88e905961d740e586170602014a04ac00f088a1a0410485db03de0eac17d872b0d9a28cc332854b0a9a20144058bc5057a0b2c4d788e314aa15941e683d1105e075436c84c105e9020600d8049008a258404a86c109d602041b486a7020e252a040c049008a006c4b0809509d61b04040823d118a2a1c13a81c30936150c499832911ba270c0ae409594fe01240228961012a23141b480810036029e4e28830812b082400785db124e111431881b301020b1431e87ed047a07a400d8329015623740828a2a8103006c4b0800f00920114104889f14fe08cc05388c5010207bc59084eb0092011436082fb0c62070c24d85270a8e150c4748507012a0c2c05c8792812b1d1c4d7856a8103249c0078445041223142158b0e80ab012402283171295006e493800f0412)))) (q (q (ReplayFast.packedGroup 6 0x1f742b5833f0c3e04a427f802b0dc5013e00e88ab001e0b8c5ae88610a36252c24888ab001e2d74171886100c604340fb825b009e01fc3ce84e280c722ac00782e304f22efc323822480bf015402f80279796009a02fc055118a0ca43ed8055118a017c44f8961009a21b44a5800f1156145c171801d09220c5c086807703ee0974088810f12a20c943d68aed031e100c21b404d80aa013202fc2fb0412004400e800f0d022ca440288110ea61d744d7875106520cac01b809510da227c02f88e9070a0e1c3b487dd0ad60cfc2df894b0a0e04a404c84910f5a033407b829f039a0c8202fc00f11aa252c455810d062d0156455800f01ae08ec51b8290809f096c0fb828c802322ac002800f00222414488846b009e00be338802e809f122c27b87be80970054155402f801e035c04588cd05f608241e183bd122a31043e184b912010046025800f014a23140178011003a000c00780811795013619588c4806303c4199402f866e00465af8031005e0e94025801110de2154340820910421524007823b118a21b423689890bae1634072869512e212f406e8b5510c90046017804b092600040db800f0916001400e823b00a2009c01b88c50152227c493832d064a146c1bd801111d2013425e8c1502110136104858f05f600743408549045e1fcc402880b0ea61d744d788e3067e2a043898ba1015a02bc4f683208023124c00081b70916004400f82c900d6138c1a28168809700141ce402f855e00ba018c00f091600c4025886d10b20522025c03109ee0004022c361129500c63498005001e24fc24f84e5117600c2017c02f04ea007400180010926015444f4037908a0004410402f801e08ec4628329004f23740008854800b00bc01b87d3003a117c0258005001e00bc06b808b066e00bc338800f005e035c045804f01a2007422f804b000a08240f5804511d2294c3a787a9009a282c013404d8412007422f804b000a003c01780d7011607ac2cd804f01a201144748a530e9a25fc5428747135e2a7c2b6875d0d621d3c3de87a90d221a3426781450dea1e544de83291055011622f8049008a00bc02686bb001e035c045804f01a200742678209009600140f5825f16a60bcc42f404f803a117c0258005001e00bc06b808b066e003c0248045005e013c0d686bb009901460c1886e809f013c4c1802e809f003c01780d70116117c00e804b06520012026c02f00960004437404b801e012c01780d701160cdc104801d009a0a04236404d800200be4a58677009628ec017804b88be000c00e402f801e127402888c4803b00bc00e839c805f0124022800f005e035c025804d009e023c28b87e2809f2df413a404d8096003c01780d70116012402282090d02013402185d7009e034426c89e91016053447189f910be0cac46786771239013e36380d7091606f40d680a1178e213a026c04b001e00bc06b808b00920114363803704120ca419b827f047d012e000802f80920114007806d005e013c4b08a2b00962c8a017c06d009201140078681013629fc44f823305c62c841b2804d042e080c05c8063013a1364474869b100a20443ae86f90ed20934145828d00be10a4017815500e2064c03e807b1625018e04d806d0466018c590409b80da21b41988a7e80db0124022800f03861274462806d12c21b044a0809b059d01b6007849d118a211448882090d0201b453f82fb0162034426c8927079e252c33985490b1e1564507845908b6078c0f980b30ba207d2059c38113d102c6007849d118a01b453f82fb113e1a043498049008a070c104848b065a0c94169809f06f6302405588e90d9625c438c8805095e05e43ae89af0ed20e1c5498927032a078c39640ab8386227c245832504660d3c1c8801f01c206c403580b5070501b6007849d118a012402281c304121bac33e823711d201b40d680d109b209ac529874f0e9a1ea44bf823480db003c24e8049008a1bac3408209013e0654493401182e205b40368137027600443c740a185c60ee204ec00f113e02744b188c4813b0cac436408f8d8e07e2027c8c501ae0d944b086c111761674351404d8092011400782090b92175c04f820305c60d944fa80a10771012e28b86aa803b22ac04780010386126c00e800f009602ac04f895d16c6013400e800f011e0004025849b009e2314055809c8057178c01540ab801e013c46280010dd608245d7836c809f0d9407589e1009e0c62047c00f011e2314052c36501ae27ec3ff8442813f1b1c439408f803a08f41948a2b066e217203fc00f08ea0bdc16f8292803b007461c801d011e01fa04cca53025213fa01fc34f007d01fe00e884f001e227c5af808101160cac443404b8132258201fc17108fa05b403681370789007601f80010bd60074318803f000206cc24d800f0412070c02583c101363024488884514fe249c4b088c505f61a045a6880510161d744d788e3013e23a41c28769153e1b2c5498129025613fc03f802b0aba033426a409f801e070c04d800112c21a045af8b5d064a0dec1c8801f109602c446a842281371b040da403f8092003c01f80450126026628b8af681271f8c4b0403f803a003c10485d7008a0b8c5af8081118a2c8404d88e70ada1f6c4b8858d0c3229141d68805101a00fc14c875d135e1e0c35888b68103035c148401d803a) (q (ReplayFast.packedGroup 6 0x164c3bf87b70fd6205c01040338e12042c49384450b26186442283a5006612f4020881d10361ef43c1852b16ce18ec30d850b059606a2020c7090c6200cc27c845316ea227c0db836f1296036c474810f0a3203d413280e102660bbc52e806900f20e0a019c709113e06dc1b789271296186435285c900c62cbc3f489af01b623a409d81030976251c2838997075d00be4a5867708be18c4017867d0e1202f428b80c9113e0b8c06980b5051a109c02380970482015c038402f8e1202f40648b7509f202842dc82e301a6035401980b48007231400d823300060b3a010c7090c3212fc2228b2f06fe18ec30d85e10b9e0b2c52889bd105e05cc294401b8e12258446289270d02006c31886190b26111428d805b159a08cc46e82cf0e121a04171832d06aa2d0c594401b80222584462801b04661c242668a6b10221d44493848512ba0084405814d1046203c3de8805135e261c3ae86811222211446e8329113e0054178802f01a226c41fd8a3517ea07640f681df0cca0f2c12189790436187c2c183ef0af900be17d810b126e0e94048802311d20e14182833f0a060e7c0f6830a80471c240db8357021e0ebc0b2824880370044462894b0cee117c16787090fa6005417880d3014a005c121803307d9004e3e982f1004500461198013164223141678709000618644228911124e24fc46e8593088a010417d894b020a004447483850d1a036c033881f103617842e787650f06014c165863a8023004406c810d016e00bc00d8950805f0d6424886a5009e00bc23a82ef00b2012c258401186b2124444e8b1b0f822544131808480071c243e980150d7e004400182f10cba106c1dd40418e12032405d851708c60b8c06980b500ee0a340388047012d004e4cd8013127d008e06987d3002a0132009c7090046004c31886190a36258449388dd0d022ca42228593100a016c4d782e306aa212a009c70900462c843e9801505e2004c4b088dd165220144d7804106f223a400b80d3017e1f741dd89428083252c2488041016e04f407f879f13461eb425b843680831c243e982f1002a03bc125824300b2011c00f802f015e140425b8350805f12443618475028601fc081808480271c2459080150fa60bc40598023118a30fc4b088dd0d022ca417d88050ea61d744d7894b0922004c47483850ed215ac19f824d0a0e0494240879f01ee02dc3c782d903ad004e38487d3002a0bc403580b3005e040403a83bb0a02004c00f8a68805f1f4c17880150d860124258814300b2222a011c7091642008c318851b065a00bc1ab88e912c2071c46e402f865a06dc24984050766251c17782e9030e015c0b6816909ea01ca011c709164223143e9801500820bc44b088dd0d02008c1ab88e9008a12f427a82c9045e0eec06588050cae26bc52540238e120bc405981b7092620b41bd82e100b2007c474806b005e12f427a822f00e620140118168805f05c423d802f00e501ae384801701a60a34023824280b7177c56e402b8e120bc42458017014a034c14a802b051a01ac023805b0489044638482cd113e29fc07481c711d100f6384830104461a1c2698a6b070a201440887530eba26bc0ed86910e822e0c2f4833f070e04a401e87110e2a1c5c36c87050822079c16140db974a1c22044c0db062500de01b8088804b1b0401240c58d820312026c017009900b636482f101be0b4c41f80b30059043e1c88220821310542ef89b2820f00fc2fb4103906e06bc0818513027e0642026c04d00660a52082c4f706c102ee27b83770175005600a87d2819f1d6c06740038a1a000a080c3a7000503ee1b9800281eb11dc00140f19192000a041c083000503be0d1800281d3132400140e5825a000a06fc19d000503760ab800281ab1c9c0014087810e000a069c2070005032e25580028193181c00140c78422000a062c4fd0005030e2b48002817f182400140bd8d0a000a05dc72f000502e655c8002812f025c00140b796b6000a05acac9000502ce451800281631acc00140af9262000a056c76d000502a60bf8002814b151400140a18d6e000a04ec0ef000501be03780028137309c00140998342000a04ac7d90005023e3d2800280ff29e4001407d82b6000a03dc5f5000501de5e9800280db2db40014063934e000a02fc7d7000501564e7800280a32be4001404f93ee000a026c7b30005012e2b38002809307ec001403f8426000a01bc605000500be1ed800280570f7400140278ade000a00ec5770005005e2fe8002802b16bc00140118bf2000a007c20b000500362488322800b070c24d8493091610840b689a3007e06243c985408007003c00288ab0006241448880110d76145c01b8b0d1176005c006804a8023000c488802f08d5000e5af80050022003c49f80d70116234400e83290005004602a802700be0154462802b065222ac00780110d76145c58688bb006e005c006801507a900de455800f0c1613cc4fe40118412010c2c6801d0a920124008800f0656014401b86811652175c072402b80aa2314194805f00aa2314455800f113e0b8c0158517066a013443685b51296124413c810d01b207dc4ac825d008e254403f402b913e211402a88c505f6082402f85490022001400e89610d022ca4402880b0eba26bc471832b10da249c2c78ba1009e23a41c283870ed2) (ReplayFast.packedGroup 5 0x66c34084d3070a1ed418087550eb21d5c3af87bd10321da41c382770e6d004605c80028017000c1b3808901320c42003c7090006233c003800b093a0b34239400b919e101c003c473000e000c44880e911ca036c40b898d1485001e0018367000e217c07189e100da0c6401f840c800f083c001836700aa27c404480ec8007000c33880030116029c4c1400584322032001c233118a23741948003074a249c56681c311ba2314002800b000e00444b086c1006e18c444f852710ae004c219894b0d82149c01b81c3042a0fa40ee8ab107460ad415680f480270bbc5368ab280231c2446285930c32042c42286811772177c02d880510162b9c224843f130e26bc0a682bd10961ab41c681ab0e0a1ebc008893f01a20f8c18e802c80231c244228681177220144d7884b07160e3430c86ad10221be440582fb1222126c01584bd09d213741f485bb153212b4257870d029e15440668b60800f001446e867d018a258434082fb113e001c49f84d914d6252c4028495135e004406d88e8800f1c2444f80d305c603144b086810c32244424d801111d20e143ee881f102e1d6c3b2898d0ed21a0c3958b37073609342e4806f013a0a3c0e4807b000e01c411486d313d5004638480d305c6070c5ae832506f6007c425805913d6207c06782408017000c4628acd000a25740088021059d001638488dd0386249c01289610d02001430c859300162ee40e385df100a23a457389af06ae0ae4547400b8e1200944b080050d0223740e1848b0cfa227c17180d3064a02ac1bd88e91096207c40b8765131a1da400d872a800b1c2400281c3013e2574008867d113e005405182f1107e02cc06f82e100ba0164039800b01c2059c08a80490a86090c0c7822c80171c24178883f05c2016406f80230386004c05b801702d6002c27080f301e20fa431385330746062c08e4017830e04e404280cb056a1692009c01d0486002c06582b102d604d41d1401192ba004416740058e1200944b081c3124e126c009849308420f6403780170c62164c0158004802f070c04f895d0a86151c1f38451031e06344cc811a80231c245b180170d920054054801116be034c10280df08a2090c03883ec805b0fc42c0402b8e12186434085df00b61cac21d88050a8226bc545402181f20054016401b8b920e52009c42106c1004636480a908a2005419681c5091624f401580128007004400d88c500062b3411987091222249c242802f004225ec3af874912da111430c884511ba0bec33e803301a2133c18580c108de11a451c8a8303da077c1e58665138e018436f89790a161c6c2e78065026209c40a940218e12))) (q (ReplayFast.packedGroup 4 0x29b442b8650801b0014004800110ae000c004800502de001c000823d12ba00340738095142603ec1fc883f16de13bc1d1400d862a000a005c06d189d002600580078006001c000801302220cea003c709000e00143408003001206e400780e9010623a449388dd108a244418080db0b26207c40b881b0eca26343c1876905f20e6c49f80810bbe095446180528013001400187d30d9206e4007801501de01f417880ad006a0adc004802901c9001e0028003011a06e4363805e800b1c2400380050b2e004400d84d3002e1004002801b002211ac23882bf0002005c085823d000603ec474800d007a24fa006c94b000603ac248816f011e003404d401b8006047c008c709000e00142cb801b09a6004422288b5000a000c06b8a370475006e3848007000a08f434080030022006c2ef843917da042419884bd10da2194431803916a9006e384863100060d9c06b80c70b72009c2e4843900620e72008c005001714745f640058e12001c008800b09a6004c0028017893a000a009c0030372003c00a80b1012a03ac04340118e12001c00584d300260044002c69d0bbe0012009c00b000e010c3e9801103720afc2368709122221140cd8b1f09a61a040018c3f001e03a400a807d043623a44a583850f6a141c0098b8301ee120406e84a28027) (q (ReplayFast.packedGroup 2 0x43388233000300040028183000a000c1b480c3020e278403683d4800b2fb400c80030372014404980018e12000c00380050012000419d80fb11ba00ec4e040098e12001c00285950006002446e820101ad002600c8006800b001c11e80050006002400081c301f62574005800d007e0c3404d80fd107e) (ReplayFast.packedGroup 0 0x1156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h58 h60 h63 h64 h92 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,Z899,(R u101 Z1890 101),Z2794⟩,⟨⟨(R u71 Z330 71),Z3978,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1114,(R Z2218 u105 105),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z525,(R Z4079 u100 100),Z525,Z525⟩,(R u57 Z1248 57),Z2379,Z3384⟩,⟨(R u71 Z739 71),(R u63 Z1562 63),(R Z2619 u59 59),Z3654⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3895,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,(R u101 Z1937 101),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z368 71),Z3997,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1146 7),(R Z2271 u100 100),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z597 u92 92),(R Z4108 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1367 u59 59),Z2440,Z3451⟩,⟨Z774,(R Z1604 u127 127),Z2674,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1017 u92 92),Z2025,Z2887⟩,⟨⟨Z447,Z4029,Z447,Z447⟩,Z1191,Z2332,Z3306⟩,⟨⟨Z644,Z4138,Z644,Z644⟩,(R Z1472 u30 30),Z2483,Z3534⟩,⟨Z802,(R u37 (R u1 Z1677 1) 37),Z2722,Z3764⟩⟩,⟨⟨⟨Z261,Z3949,Z261,Z261⟩,Z1062,Z2124,(R u57 Z2924 57)⟩,⟨⟨Z477,Z4050,Z477,Z477⟩,Z1217,Z2359,Z3323⟩,⟨⟨Z693,(R Z4165 u60 60),Z693,Z693⟩,Z1534,(R Z2565 u58 58),Z3593⟩,⟨Z871,(R Z1761 u100 100),Z2769,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,(R u101 Z1899 101),Z2798⟩,⟨⟨(R u7 Z338 7),Z3983,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1122,Z2238,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z545,(R Z4087 u43 43),Z545,Z545⟩,Z1288,(R u63 Z2385 63),Z3390⟩,⟨(R u71 Z746 71),(R u63 Z1569 63),(R Z2643 u113 113),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3903,(R u65 Z63 65),(R u65 Z63 65)⟩,Z935,(R u101 Z1941 101),Z2839⟩,⟨⟨(R u1 Z392 1),Z4008,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1165 71),(R u37 Z2281 37),(R u63 Z3225 63)⟩,⟨⟨Z605,(R Z4112 u100 100),Z605,Z605⟩,(R u28 Z1396 28),(R Z2460 u64 64),Z3456⟩,⟨Z779,(R u28 Z1612 28),Z2680,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3935,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1021 u92 92),Z2030,Z2897⟩,⟨⟨Z453,Z4034,Z453,Z453⟩,Z1197,Z2339,Z3310⟩,⟨⟨Z657,(R Z4143 u43 43),Z657,Z657⟩,(R (R Z1495 u89 89) u125 125),(R u57 Z2490 57),Z3564⟩,⟨Z811,Z1712,Z2753,Z3780⟩⟩,⟨⟨⟨Z284,Z3954,Z284,Z284⟩,(R Z1075 u69 69),(R Z2140 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z481,(R Z4062 u60 60),Z481,Z481⟩,Z1222,Z2366,Z3328⟩,⟨Z699,Z1539,Z2580,Z3614⟩,⟨Z877,(R Z1814 u100 100),Z2773,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,(R u37 Z1906 37),Z2804⟩,⟨⟨(R u7 Z343 7),(R Z3987 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1126,Z2253,(R u57 Z3124 57)⟩,⟨⟨Z583,(R Z4097 u60 60),Z583,Z583⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2415,Z3424⟩,⟨Z754,Z1581,Z2651,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3913,(R u65 Z67 65),(R u65 Z67 65)⟩,Z947,(R u37 (R u7 Z1974 7) 37),Z2859⟩,⟨⟨(R u65 Z415 65),Z4015,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1172 71),(R u37 Z2294 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z625 u5 5),(R Z4126 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u28 Z1402 28),Z2465,Z3477⟩,⟨Z791,(R Z1654 u92 92),Z2688,Z3756⟩⟩,⟨⟨⟨Z154,Z3941,Z154,Z154⟩,Z1028,Z2057,Z2904⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,Z1202,Z2344,(R Z3314 u127 127)⟩,⟨⟨(R Z676 u30 30),Z4153,(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R Z1499 u89 89) u125 125),(R u57 Z2503 57),Z3570⟩,⟨(R u65 Z840 65),Z1728,Z2758,Z3786⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3960,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1082,Z2156,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z485,Z4070,Z485,Z485⟩,Z1226,Z2371,Z3335⟩,⟨Z704,Z1543,(R Z2590 u113 113),Z3619⟩,⟨Z883,Z1823,Z2783,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3883,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z915,(R u101 Z1932 101),(R u63 Z2811 63)⟩,⟨⟨(R u71 Z362 71),Z3993,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),Z2261,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z593 u92 92),(R Z4104 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1340 u92 92) u122 122),(R Z2434 u127 127),Z3443⟩,⟨Z769,Z1590,Z2659,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3920,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,(R u101 (R u71 Z2000 71) 101),(R Z2881 u64 64)⟩,⟨⟨Z440,Z4025,Z440,Z440⟩,Z1182,(R u101 Z2317 101),Z3302⟩,⟨⟨Z632,Z4134,Z632,Z632⟩,(R u28 Z1411 28),Z2476,Z3524⟩,⟨Z797,(R Z1658 u92 92),(R Z2698 u100 100),Z3760⟩⟩,⟨⟨⟨Z184,Z3945,Z184,Z184⟩,Z1051,(R u57 Z2070 57),Z2909⟩,⟨⟨Z470,Z4045,Z470,Z470⟩,Z1210,Z2348,Z3319⟩,⟨⟨Z685,Z4158,Z685,Z685⟩,Z1530,Z2560,Z3578⟩,⟨Z864,Z1732,Z2765,Z3803⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3971,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1100 u30 30),(R (R Z2167 u105 105) u122 122),(R (R u123 Z3050 123) u127 127)⟩,⟨⟨Z514,Z4074,Z514,Z514⟩,Z1232,Z2375,Z3339⟩,⟨(R u7 Z720 7),Z1551,Z2594,Z3647⟩,⟨Z892,Z1842,Z2790,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,Z901,(R u101 Z1891 101),Z2795⟩,⟨⟨(R u71 Z331 71),Z3980,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1115,Z2223,(R u57 Z3110 57)⟩,⟨⟨Z526,(R Z4080 u100 100),Z526,Z526⟩,(R u57 Z1251 57),Z2380,Z3385⟩,⟨(R u71 Z740 71),(R u63 Z1563 63),(R Z2620 u59 59),Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,(R u101 Z1938 101),Z2829⟩,⟨⟨(R u71 Z369 71),Z4000,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),(R Z2275 u100 100),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z598 u92 92),(R Z4109 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u123 Z1385 123),Z2444,Z3452⟩,⟨Z776,(R Z1605 u127 127),Z2675,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3932,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1018 u92 92),Z2026,Z2888⟩,⟨⟨Z450,Z4030,Z450,Z450⟩,Z1194,Z2333,Z3307⟩,⟨⟨(R Z647 u69 69),(R Z4140 u43 43),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1473,Z2484,Z3545⟩,⟨Z803,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),Z3775⟩⟩,⟨⟨⟨Z264,Z3951,Z264,Z264⟩,Z1064,Z2126,(R u57 Z2925 57)⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,Z1219,Z2361,Z3324⟩,⟨Z694,Z1535,(R Z2566 u58 58),Z3595⟩,⟨Z873,(R Z1787 u43 43),Z2770,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,Z905,(R u101 Z1901 101),Z2799⟩,⟨⟨(R u7 Z339 7),Z3984,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1123,Z2241,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z546,(R Z4088 u43 43),Z546,Z546⟩,(R (R Z1313 u30 30) u58 58),(R u63 Z2392 63),Z3393⟩,⟨(R u71 Z748 71),(R u63 Z1571 63),Z2647,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3905,(R u65 Z64 65),(R u65 Z64 65)⟩,Z938,(R u37 (R u7 Z1962 7) 37),(R Z2853 u127 127)⟩,⟨⟨(R u1 Z396 1),(R Z4009 u43 43),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1167 71),(R u37 Z2285 37),(R u63 Z3231 63)⟩,⟨⟨Z609,Z4115,Z609,Z609⟩,(R u28 Z1397 28),(R Z2461 u64 64),Z3458⟩,⟨Z783,(R (R Z1630 u30 30) u64 64),Z2682,Z3715⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,(R Z1022 u92 92),Z2031,Z2898⟩,⟨⟨Z456,Z4035,Z456,Z456⟩,Z1198,Z2340,(R Z3311 u127 127)⟩,⟨⟨Z659,(R (R Z4144 u43 43) u60 60),Z659,Z659⟩,(R (R Z1496 u89 89) u125 125),(R u57 Z2493 57),Z3566⟩,⟨(R u1 Z814 1),Z1723,Z2754,Z3782⟩⟩,⟨⟨⟨Z287,Z3956,Z287,Z287⟩,Z1076,(R Z2141 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z482,Z4066,Z482,Z482⟩,Z1223,Z2367,Z3331⟩,⟨Z700,Z1540,Z2583,Z3615⟩,⟨Z879,Z1819,Z2776,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,Z910,(R u37 Z1908 37),Z2806⟩,⟨⟨(R u7 Z344 7),Z3989,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1127,Z2255,Z3158⟩,⟨⟨Z585,(R Z4098 u60 60),Z585,Z585⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2421,Z3425⟩,⟨Z758,Z1582,Z2653,Z3674⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3914,(R u65 Z68 65),(R u65 Z68 65)⟩,Z948,(R u101 (R u71 Z1988 71) 101),Z2869⟩,⟨⟨(R u65 Z418 65),Z4017,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1174 71),Z2299,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z628,(R Z4127 u60 60),Z628,Z628⟩,(R u28 Z1405 28),Z2472,Z3483⟩,⟨Z794,(R Z1655 u92 92),Z2691,Z3757⟩⟩,⟨⟨⟨Z156,Z3942,Z156,Z156⟩,Z1030,(R Z2058 u100 100),Z2906⟩,⟨⟨Z460,(R Z4042 u43 43),Z460,Z460⟩,Z1203,Z2345,(R Z3315 u127 127)⟩,⟨⟨(R Z677 u30 30),Z4154,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1527,Z2541,Z3572⟩,⟨(R u65 Z843 65),Z1729,Z2760,Z3787⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3964,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1083,Z2158,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z486,(R Z4071 u43 43),Z486,Z486⟩,Z1227,Z2372,Z3336⟩,⟨(R u7 Z713 7),Z1544,(R (R Z2591 u113 113) u122 122),Z3620⟩,⟨Z884,Z1830,Z2784,Z3833⟩⟩⟩,⟨⟨⟨⟨Z35,Z3884,Z35,Z35⟩,Z917,(R u101 Z1933 101),Z2813⟩,⟨⟨(R u71 Z365 71),Z3994,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),Z2262,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z594,(R Z4105 u100 100),Z594,Z594⟩,Z1341,Z2435,Z3445⟩,⟨Z771,Z1591,Z2660,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3922,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z969,Z2011,(R Z2884 u64 64)⟩,⟨⟨Z441,(R Z4026 u43 43),Z441,Z441⟩,Z1184,(R (R Z2325 u105 105) u125 125),Z3303⟩,⟨⟨Z635,Z4135,Z635,Z635⟩,Z1447,Z2477,Z3525⟩,⟨Z798,Z1659,Z2700,Z3761⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3946,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1054,(R u57 Z2074 57),Z2910⟩,⟨⟨Z472,Z4046,Z472,Z472⟩,Z1212,Z2349,Z3320⟩,⟨⟨Z687,(R Z4159 u60 60),Z687,Z687⟩,Z1531,(R Z2562 u58 58),Z3579⟩,⟨Z865,Z1755,Z2766,Z3809⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3972 u43 43),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1101 u30 30),(R (R Z2168 u105 105) u122 122),(R u123 Z3084 123)⟩,⟨⟨(R Z515 u43 43),Z4075,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u57 Z1239 57),Z2376,Z3341⟩,⟨(R u7 Z725 7),Z1553,(R Z2615 u59 59),Z3651⟩,⟨Z894,Z1843,Z2791,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,Z902,(R u101 Z1892 101),Z2796⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3981,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1120,Z2234,(R u57 Z3111 57)⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,(R u57 Z1253 57),Z2381,Z3386⟩,⟨(R u71 Z742 71),(R u63 Z1566 63),(R u123 Z2629 123),Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3899,(R u1 Z42 1),(R u1 Z42 1)⟩,Z928,(R u101 Z1939 101),Z2833⟩,⟨⟨(R u71 Z370 71),Z4002,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),Z2276,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z599,(R Z4110 u100 100),Z599,Z599⟩,(R (R Z1388 u89 89) u92 92),(R Z2456 u64 64),Z3454⟩,⟨Z777,Z1606,Z2677,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,Z2028,Z2889⟩,⟨⟨Z451,(R Z4031 u60 60),Z451,Z451⟩,Z1195,Z2335,Z3308⟩,⟨⟨(R Z651 u69 69),(R Z4141 u43 43),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1487,Z2486,Z3550⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),Z3776⟩⟩,⟨⟨⟨Z267,(R Z3952 u43 43),Z267,Z267⟩,Z1067,Z2135,(R u57 Z2926 57)⟩,⟨⟨Z479,(R Z4053 u100 100),Z479,Z479⟩,Z1220,Z2362,Z3325⟩,⟨Z696,Z1537,(R Z2567 u58 58),Z3596⟩,⟨Z875,(R Z1791 u43 43),Z2771,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,(R u101 (R Z1904 u69 69) 101),Z2802⟩,⟨⟨(R u7 Z340 7),Z3985,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1124,Z2250,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z573,Z4095,Z573,Z573⟩,Z1331,(R Z2404 u43 43),Z3394⟩,⟨(R u71 Z749 71),(R u63 Z1572 63),Z2648,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,(R u37 (R u7 Z1971 7) 37),(R Z2857 u127 127)⟩,⟨⟨(R u1 Z398 1),Z4011,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1169 71),(R u37 Z2287 37),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z620 u5 5),(R Z4116 u43 43),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u28 Z1399 28),Z2462,Z3469⟩,⟨Z787,Z1641,Z2684,Z3733⟩⟩,⟨⟨⟨Z152,Z3939,Z152,Z152⟩,Z1023,Z2034,Z2901⟩,⟨⟨Z457,Z4036,Z457,Z457⟩,Z1200,Z2341,(R Z3312 u127 127)⟩,⟨⟨(R Z673 u30 30),(R Z4145 u43 43),(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1497 u125 125),(R u57 Z2497 57),Z3568⟩,⟨(R u1 Z823 1),Z1724,Z2755,Z3783⟩⟩,⟨⟨⟨Z290,(R Z3957 u60 60),Z290,Z290⟩,Z1077,(R Z2142 u58 58),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z483,(R Z4067 u100 100),Z483,Z483⟩,Z1224,Z2368,Z3333⟩,⟨Z701,Z1541,(R (R Z2588 u113 113) u122 122),Z3616⟩,⟨Z881,Z1820,Z2780,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,Z913,(R u37 Z1912 37),Z2807⟩,⟨⟨Z360,Z3990,Z360,Z360⟩,Z1128,Z2256,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z587,Z4099,Z587,Z587⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2429 u127 127),Z3427⟩,⟨Z761,Z1584,Z2654,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3915 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,Z950,(R u101 (R u71 Z1997 71) 101),Z2875⟩,⟨⟨(R u65 Z424 65),Z4019,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1175 71),(R u101 Z2304 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z629,Z4129,Z629,Z629⟩,(R u28 Z1406 28),Z2474,Z3488⟩,⟨Z795,Z1656,(R Z2694 u100 100),Z3758⟩⟩,⟨⟨⟨Z159,Z3943,Z159,Z159⟩,Z1032,(R Z2059 u100 100),Z2907⟩,⟨⟨Z467,Z4043,Z467,Z467⟩,Z1205,Z2346,Z3317⟩,⟨⟨(R Z678 u30 30),(R Z4155 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1528,Z2544,Z3574⟩,⟨(R u65 Z849 65),Z1730,Z2762,Z3789⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3965,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1088,(R (R Z2164 u105 105) u122 122),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z488,Z4072,Z488,Z488⟩,Z1228,Z2373,Z3337⟩,⟨(R u7 Z714 7),Z1545,(R (R Z2592 u113 113) u122 122),Z3644⟩,⟨Z887,Z1832,Z2786,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,Z919,(R u101 Z1934 101),(R u63 Z2815 63)⟩,⟨⟨(R u71 Z366 71),Z3995,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),Z2265,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z595 u92 92),(R (R Z4106 u43 43) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u28 Z1346 28),Z2436,Z3446⟩,⟨Z772,(R Z1601 u127 127),Z2663,Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3923 u43 43),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,Z2022,(R Z2885 u64 64)⟩,⟨⟨Z444,Z4027,Z444,Z444⟩,Z1186,Z2329,Z3304⟩,⟨⟨Z637,Z4136,Z637,Z637⟩,(R Z1469 u30 30),Z2479,Z3530⟩,⟨Z800,(R u37 (R u1 Z1666 1) 37),(R u37 Z2710 37),Z3762⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3947,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1056,(R Z2086 u43 43),Z2911⟩,⟨⟨Z473,(R Z4047 u60 60),Z473,Z473⟩,Z1213,Z2356,Z3321⟩,⟨⟨Z688,(R Z4162 u60 60),Z688,Z688⟩,Z1532,(R Z2563 u58 58),Z3589⟩,⟨Z868,Z1758,Z2767,Z3816⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3974,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1102 u30 30),(R Z2169 u122 122),(R u123 Z3086 123)⟩,⟨⟨Z520,(R Z4076 u60 60),Z520,Z520⟩,(R u57 Z1242 57),Z2377,Z3372⟩,⟨(R u71 Z733 71),(R u63 Z1557 63),(R Z2616 u59 59),Z3652⟩,⟨Z895,Z1844,Z2792,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,(R u101 Z1898 101),Z2797⟩,⟨⟨Z334,Z3982,Z334,Z334⟩,Z1121,Z2236,(R u57 Z3112 57)⟩,⟨⟨Z540,Z4086,Z540,Z540⟩,(R u57 Z1254 57),Z2382,Z3388⟩,⟨(R u71 Z745 71),(R u63 Z1568 63),(R u123 Z2638 123),Z3661⟩⟩,⟨⟨⟨Z61,Z3900,Z61,Z61⟩,Z932,(R u101 Z1940 101),Z2836⟩,⟨⟨Z386,(R Z4005 u100 100),Z386,Z386⟩,(R u71 Z1163 71),(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨⟨Z602,(R (R Z4111 u60 60) u100 100),Z602,Z602⟩,(R u28 Z1395 28),(R Z2458 u64 64),Z3455⟩,⟨Z778,(R u28 Z1611 28),Z2678,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1020 u92 92),Z2029,Z2896⟩,⟨⟨Z452,Z4032,Z452,Z452⟩,Z1196,Z2336,Z3309⟩,⟨⟨Z652,(R Z4142 u43 43),Z652,Z652⟩,(R Z1494 u89 89),Z2487,Z3563⟩,⟨Z806,(R u101 (R u65 Z1698 65) 101),(R (R Z2748 u113 113) u125 125),Z3778⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3953,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1072 u69 69),(R Z2138 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z480,(R Z4057 u43 43),Z480,Z480⟩,Z1221,Z2365,Z3327⟩,⟨Z697,Z1538,Z2579,Z3613⟩,⟨Z876,(R Z1813 u100 100),Z2772,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,Z907,Z1905,Z2803⟩,⟨⟨(R u7 Z342 7),Z3986,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1125,Z2252,(R u57 Z3123 57)⟩,⟨⟨Z574,Z4096,Z574,Z574⟩,(R (R Z1335 u89 89) u92 92),Z2409,Z3397⟩,⟨(R u71 Z751 71),Z1580,Z2650,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3910,(R u65 Z66 65),(R u65 Z66 65)⟩,Z945,(R u37 (R u7 Z1973 7) 37),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z405 1),(R Z4014 u60 60),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1171 71),(R u37 Z2291 37),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z621 u5 5),(R Z4117 u43 43),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1400 28),Z2463,Z3472⟩,⟨Z790,(R Z1653 u92 92),Z2686,Z3754⟩⟩,⟨⟨⟨Z153,Z3940,Z153,Z153⟩,Z1025,Z2051,Z2903⟩,⟨⟨Z458,(R Z4038 u100 100),Z458,Z458⟩,Z1201,Z2342,(R Z3313 u127 127)⟩,⟨⟨(R Z675 u30 30),(R Z4150 u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1498 u89 89) u125 125),(R u57 Z2499 57),Z3569⟩,⟨Z833,Z1726,Z2757,Z3784⟩⟩,⟨⟨⟨Z293,Z3958,Z293,Z293⟩,Z1080,(R Z2143 u58 58),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z484,Z4069,Z484,Z484⟩,Z1225,Z2369,Z3334⟩,⟨Z702,Z1542,(R (R Z2589 u113 113) u122 122),Z3618⟩,⟨Z882,Z1821,Z2781,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,Z914,Z1931,(R u63 Z2808 63)⟩,⟨⟨(R u71 Z361 71),(R Z3991 u43 43),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1129,Z2259,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z590,Z4100,Z590,Z590⟩,(R (R Z1339 u89 89) u122 122),(R Z2432 u127 127),Z3430⟩,⟨Z768,Z1585,Z2657,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3916 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,Z966,(R u101 (R u71 Z1999 71) 101),(R Z2880 u64 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4022 u100 100),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1177,(R u101 Z2311 101),Z3301⟩,⟨⟨Z631,(R Z4132 u43 43),Z631,Z631⟩,(R u28 Z1408 28),Z2475,Z3501⟩,⟨Z796,(R Z1657 u92 92),(R Z2696 u100 100),Z3759⟩⟩,⟨⟨⟨Z181,Z3944,Z181,Z181⟩,(R Z1046 u5 5),(R Z2060 u100 100),Z2908⟩,⟨⟨Z469,Z4044,Z469,Z469⟩,Z1209,Z2347,Z3318⟩,⟨⟨Z683,Z4156,Z683,Z683⟩,Z1529,Z2548,Z3575⟩,⟨(R (R Z859 u89 89) u113 113),Z1731,Z2764,Z3801⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3968 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1092,(R (R Z2166 u105 105) u122 122),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z493,Z4073,Z493,Z493⟩,Z1231,Z2374,Z3338⟩,⟨(R u7 Z716 7),Z1546,(R Z2593 u122 122),Z3645⟩,⟨Z891,Z1839,Z2788,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,Z921,(R u101 Z1936 101),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z367 71),(R Z3996 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1145 7),Z2268,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z596 u92 92),(R Z4107 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 Z1347 28),Z2437,Z3447⟩,⟨Z773,(R Z1602 u127 127),Z2666,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3924 u43 43),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1006,Z2023,Z2886⟩,⟨⟨Z446,Z4028,Z446,Z446⟩,Z1189,Z2330,Z3305⟩,⟨⟨Z641,(R Z4137 u60 60),Z641,Z641⟩,(R Z1470 u30 30),Z2482,Z3531⟩,⟨Z801,(R u37 (R u1 Z1672 1) 37),(R u37 Z2716 37),Z3763⟩⟩,⟨⟨⟨Z247,(R Z3948 u100 100),Z247,Z247⟩,Z1060,Z2117,(R u57 Z2923 57)⟩,⟨⟨Z476,Z4048,Z476,Z476⟩,Z1215,Z2358,Z3322⟩,⟨⟨Z691,Z4163,Z691,Z691⟩,Z1533,Z2564,Z3591⟩,⟨Z869,(R Z1760 u100 100),Z2768,Z3820⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3977 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1109,Z2214,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z523,Z4077,Z523,Z523⟩,(R u57 Z1245 57),Z2378,Z3382⟩,⟨(R u71 Z736 71),(R u63 Z1560 63),(R Z2618 u59 59),Z3653⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),Z2793,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
