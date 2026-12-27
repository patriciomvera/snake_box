import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2186952 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506497) (lf 155653) (lf 155653)) (lf 35736342749213) (lf 34638576148511) (lf 7315726373)) (node (node (lf 42334217674757) (lf 3539315) (lf 42334217674757) (lf 42334217674757)) (lf 99517413499013) (lf 15637995657) (lf 139104127393965)) (node (node (lf 46730922074131) (lf 98966515908636) (lf 46730922074131) (lf 46730922074131)) (lf 1417261) (lf 14698586323) (lf 16980599019)) (node (node (lf 88520954929301) (lf 13087752250) (lf 88520954929301) (lf 88520954929301)) (lf 3691421747) (lf 16846135515) (lf 3211535))) (node (node (node (lf 873787397950718084) (lf 3424597) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893785) (lf 140200551866527) (lf 1071984270166999238)) (node (node (lf 1302673) (lf 10469212167) (lf 1302673) (lf 1302673)) (lf 127004935774371) (lf 1695949) (lf 1144045712428351662)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (lf 1062944631225090188) (lf 121510330785989) (lf 208915598770268)) (node (node (lf 10404368998033204142098) (lf 17047224384) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824099) (lf 8389369933) (lf 3195163))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (lf 11476967587) (lf 141300197744801) (lf 7315742763)) (node (node (lf 3288604689) (lf 1597575) (lf 3288604689) (lf 3288604689)) (lf 10920940892388331929636) (lf 5167947789) (lf 1007715)) (node (node (lf 7822230218758660702340) (lf 11543371820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819226795) (lf 122610110881943) (lf 1153061709118554302)) (node (node (lf 121506840682651) (lf 14362992726) (lf 121506840682651) (lf 121506840682651)) (lf 65425170161687) (lf 995415378645057692) (lf 3506473))) (node (node (node (lf 22541666230281) (lf 3539303) (lf 22541666230281) (lf 22541666230281)) (lf 24741763391493) (lf 5704884293) (lf 8389501035)) (node (node (lf 1812127763) (lf 94568200896536) (lf 1812127763) (lf 1812127763)) (lf 32438613270563) (lf 778319) (lf 7986667575)) (node (node (lf 100615985488019) (lf 126455917625396) (lf 100615985488019) (lf 100615985488019)) (lf 4362477613) (lf 14564384921) (lf 3326211)) (node (node (lf 6375596059) (lf 17047715964) (lf 6375596059) (lf 6375596059)) (lf 11585104751532957909034) (lf 5973352481) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (lf 35736342732825) (lf 106115691405487) (lf 1603340847951921188)) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (lf 810742502000967812) (lf 972891882010476680) (lf 138554371571884)) (node (node (lf 29139004497941) (lf 13087506460) (lf 29139004497941) (lf 29139004497941)) (lf 11068532859376786292772) (lf 14698569875) (lf 17114816731)) (node (node (lf 7969714099905612644488) (lf 117660227125306) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 14698569883) (lf 3326223))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (lf 864779649745649816) (lf 9371810785588751483038) (lf 1071983720075411622)) (node (node (lf 1433735) (lf 11543085063) (lf 1433735) (lf 1433735)) (lf 100617059360931) (lf 1794255) (lf 7449747505)) (node (node (lf 99516339658901) (lf 13892911144) (lf 99516339658901) (lf 99516339658901)) (lf 3288719399) (lf 990910679573217476) (lf 141304224653533)) (node (node (lf 102814874558611) (lf 14228676692) (lf 102814874558611) (lf 102814874558611)) (lf 169328347856916) (lf 51132995575837) (lf 3391773))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 12013854883) (lf 140750441922720) (lf 7181459499)) (node (node (lf 10805715085) (lf 14227767303) (lf 10805715085) (lf 10805715085)) (lf 10920940892388331913224) (lf 14832771277) (lf 811059)) (node (node (lf 47830433718291) (lf 126455380754476) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 972895731106496662) (lf 17249067261)) (node (node (lf 720662262378037388) (lf 16913129596) (lf 720662262378037388) (lf 720662262378037388)) (lf 11437512780695877238806) (lf 1826911) (lf 3309867))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (lf 2751766533) (lf 14295801989) (lf 68726792478765)) (node (node (lf 10403094675) (lf 105563317338136) (lf 10403094675) (lf 10403094675)) (lf 58827831861283) (lf 1827023) (lf 2097368)) (node (node (lf 7895918115861830975622) (lf 105565330604086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362477585) (lf 14564368537) (lf 3482023)) (node (lf 10805829787) (lf 1126004372998078634) (lf 1585318751787155488) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 35736342700049) (lf 106115691372703) (lf 1892455)) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (lf 56627600613411) (lf 1044953874766004360) (lf 7449927727)) (node (node (lf 46732801155093) (lf 117658213859356) (lf 46732801155093) (lf 46732801155093)) (lf 130303739125925) (lf 46734814781461) (lf 9372081034554964132026)) (node (node (lf 972865490711117960) (lf 12885450816) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959840787) (lf 8389369947) (lf 3227927))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (lf 1335331) (lf 35738356162593) (lf 7047274537)) (node (node (lf 927837191354318982) (lf 12214255623) (lf 927837191354318982) (lf 927837191354318982)) (lf 8486285992611741450374) (lf 1925339) (lf 1657385143260479536)) (node (node (lf 117110136316053) (lf 138549740404776) (lf 117110136316053) (lf 117110136316053)) (lf 7449468971) (lf 990910679573102740) (lf 139105000063196)) (node (node (lf 981886983952629915) (lf 15436636262) (lf 981886983952629915) (lf 981886983952629915)) (lf 99517816152213) (lf 139103053766869) (lf 3391779))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (lf 1351717) (lf 581699) (lf 15906726059)) (node (node (lf 11879456905) (lf 15435874311) (lf 11879456905) (lf 11879456905)) (lf 1044931881915957412) (lf 13758931085) (lf 2056403)) (node (node (lf 47832446984211) (lf 102266661453876) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622125) (lf 5973401685) (lf 141304291885248)) (node (node (lf 990878240020267148) (lf 126458065109076) (lf 990878240020267148) (lf 990878240020267148)) (lf 104465887019174) (lf 140202699612375) (lf 3457325))) (node (node (node (lf 92919001391241) (lf 3441009) (lf 92919001391241) (lf 92919001391241)) (lf 3557072901) (lf 12027736546106338197510) (lf 8389501005)) (node (node (lf 12013723795) (lf 13892780056) (lf 12013723795) (lf 12013723795)) (lf 102816082665643) (lf 663569) (lf 2056315)) (node (node (lf 13745439023113) (lf 13893025846) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 6241869851) (lf 3178761)) (node (lf 10671579287) (lf 9224227823600260169882) (lf 876643) (lf 3211583)))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 105015911309487) (lf 108203214755541699262988326)) (node (node (lf 647199) (lf 3539325) (lf 647199) (lf 647199)) (lf 56628540203047) (lf 745551) (lf 140203773452463)) (node (node (lf 46732801122309) (lf 94569274638376) (lf 46732801122309) (lf 46732801122309)) (lf 130303739076749) (lf 12544182333624451366932) (lf 208915598884972)) (node (node (lf 50031738724379) (lf 116561118134336) (lf 50031738724379) (lf 50031738724379)) (lf 12148170899) (lf 68725718605853) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3277151) (lf 11074084997) (lf 11074084997)) (lf 2886000675) (lf 1441187619047604256) (lf 15638257833)) (node (node (lf 5435957261) (lf 12885426183) (lf 5435957261) (lf 5435957261)) (lf 26940786663461) (lf 6241787981) (lf 1007735)) (node (node (lf 117110136283269) (lf 102266124582956) (lf 117110136283269) (lf 117110136283269)) (lf 11879702695) (lf 103367511432038939215151174) (lf 141304358887615)) (node (node (lf 10478164982626875818004) (lf 2080963) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 99517749035156) (lf 121510330736797) (lf 3375401))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (lf 29140078338083) (lf 1630403) (lf 15772442795)) (node (node (lf 14027202705) (lf 2080775) (lf 14027202705) (lf 14027202705)) (lf 1044931881915941000) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 100615582834835) (lf 12080242740) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 14564384981) (lf 3227907)) (node (node (lf 2214846487) (lf 138552827412566) (lf 2214846487) (lf 2214846487)) (lf 855784546461073558) (lf 6376104017) (lf 3424565))) (node (node (node (lf 6198790635083801870468) (lf 3359091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 99517413499043) (lf 13356277897) (lf 8389500973)) (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816082649251) (lf 6107603027) (lf 8255266875)) (node (node (lf 10330573015638421454868) (lf 138550679928886) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 797232803100295312) (lf 8255135771) (lf 3195149)) (node (lf 14966579351) (lf 35738356244511) (lf 15504007331) (lf 3375425))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (lf 35736342749209) (lf 11732417495893935505438) (lf 7046996005)) (node (node (lf 9887797112474236461060) (lf 3252619) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 810742502202319010) (lf 15638143173) (lf 138554371817676)) (node (node (lf 29139004465171) (lf 100066027552796) (lf 29139004465171) (lf 29139004465171)) (lf 26941055131685) (lf 14295916691) (lf 16980599003)) (node (node (lf 84122774184073) (lf 12482895930) (lf 84122774184073) (lf 84122774184073)) (lf 3959857203) (lf 14832853147) (lf 3244303))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (lf 106113677893777) (lf 140200551833775) (lf 1071984270166999206)) (node (node (lf 1433745) (lf 10470088732) (lf 1433745) (lf 1433745)) (lf 100617059377319) (lf 1679555) (lf 7449976913)) (node (node (lf 117108525670547) (lf 11274838056) (lf 117108525670547) (lf 117108525670547)) (lf 1062946280693858444) (lf 121510330785941) (lf 141304224768237)) (node (node (lf 10404369013426501148690) (lf 1695811) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550824083) (lf 6241755165) (lf 3244315))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (lf 12013838499) (lf 141300197630113) (lf 7449960547)) (node (node (lf 5436088337) (lf 1695751) (lf 5436088337) (lf 5436088337)) (lf 89464347790445215167578120) (lf 7315628109) (lf 1007699)) (node (node (lf 7822230220957683957892) (lf 13892943916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 119311441649815) (lf 1153061709118423230)) (node (node (lf 121506572230805) (lf 15435874383) (lf 121506572230805) (lf 121506572230805)) (lf 11437260579116744491030) (lf 1135028616763703452) (lf 3522857))) (node (node (node (lf 9739988966106397196292) (lf 3359083) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3020234789) (lf 5704818693) (lf 7315742765)) (node (node (lf 5570256915) (lf 98966247473176) (lf 5570256915) (lf 5570256915)) (lf 58826892337187) (lf 909391) (lf 17248887001)) (node (node (lf 118209782145171) (lf 138550545711156) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 14564384921) (lf 3350935)) (node (lf 4228112407) (lf 11585104751532957909018) (lf 1585318752055656528) (lf 3408183)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (lf 2214830105) (lf 106115691405471) (lf 1603338648525766692)) (node (node (lf 95118293082253) (lf 3277179) (lf 95118293082253) (lf 95118293082253)) (lf 810742502202318980) (lf 1044949476048404616) (lf 1957999)) (node (node (lf 46731190542357) (lf 10469629980) (lf 46731190542357) (lf 46731190542357)) (lf 11068532859376786292748) (lf 8043744303020015894674) (lf 17114816699)) (node (node (lf 972865490711134356) (lf 126456320278586) (lf 972865490711134356) (lf 972865490711134356)) (lf 3691405347) (lf 9224371956933029675162) (lf 3490065))) (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (lf 864779649745649808) (lf 9371810785588483047582) (lf 1908841)) (node (node (lf 1433759) (lf 11543830572) (lf 1433759) (lf 1433759)) (lf 127005338427555) (lf 1925327) (lf 7315726417)) (node (node (lf 117108525703317) (lf 116559507521576) (lf 117108525703317) (lf 117108525703317)) (lf 4228259887) (lf 990910679573217428) (lf 1153060609606910172)) (node (node (lf 120409073885339) (lf 14362001475) (lf 120409073885339) (lf 120409073885339)) (lf 1387137825643986964) (lf 68725718556701) (lf 3440925))) (node (node (node (lf 73735) (lf 3539297) (lf 73735) (lf 73735)) (lf 15235080355) (lf 1153027620231053472) (lf 109412288176133265261609002)) (node (node (lf 11879456909) (lf 14228185172) (lf 11879456909) (lf 11879456909)) (lf 92919941079177) (lf 15906513101) (lf 679987)) (node (node (lf 30238650343447) (lf 138550008840236) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 141304359002305)) (node (node (lf 8117288054694580748428) (lf 2080847) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11437512784544503480342) (lf 6376087639) (lf 3375405))) (node (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (lf 29140078338053) (lf 954875284410613892) (lf 1024109)) (node (node (lf 12013707411) (lf 10201096216) (lf 12013707411) (lf 12013707411)) (lf 10994520702001000833058) (lf 1958095) (lf 1900760)) (node (node (lf 7896026205551489900678) (lf 12214362166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 97318524526761) (lf 1777817) (lf 3514795)) (node (lf 10805829783) (lf 1126004372998078618) (lf 1585317652275527712) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (lf 2214797329) (lf 140200686117047) (lf 61029808136231)) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (lf 30239724216359) (lf 647245) (lf 13503516619794991923246)) (node (node (lf 29139004465157) (lf 126454307012636) (lf 29139004465157) (lf 29139004465157)) (lf 130303739125901) (lf 51132995510293) (lf 2072701)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 12282405043) (lf 6241869853) (lf 3277079))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (lf 2617548835) (lf 1441187619047604256) (lf 860201)) (node (node (lf 1187857) (lf 12214919222) (lf 1187857) (lf 1187857)) (lf 8486322021408760414342) (lf 1053962173398220994) (lf 1657385143260282928)) (node (node (lf 99516339626117) (lf 17047027752) (lf 99516339626117) (lf 99516339626117)) (lf 4228243495) (lf 1761367) (lf 140754468831452)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 12148162724) (lf 121510733455517) (lf 3424547))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (lf 24741763391523) (lf 680003) (lf 16040943843)) (node (node (lf 14026940553) (lf 15436144742) (lf 14026940553) (lf 14026940553)) (lf 8560081976655523119240) (lf 15906611405) (lf 2056371)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 35737416622121) (lf 48934106603545) (lf 3162371)) (node (node (lf 990879889489035404) (lf 138552693194836) (lf 990879889489035404) (lf 990879889489035404)) (lf 104465887019158) (lf 140202699579551) (lf 3522861))) (node (node (node (lf 10268844169) (lf 3457393) (lf 10268844169) (lf 10268844169)) (lf 88253503491431971867082756) (lf 15503909063) (lf 8389500973)) (node (node (lf 14161207443) (lf 116558433779736) (lf 14161207443) (lf 14161207443)) (lf 102815948431523) (lf 114912791199888) (lf 8389615723)) (node (node (lf 48929945346069) (lf 116560447045686) (lf 48929945346069) (lf 48929945346069)) (lf 97318390276241) (lf 8255168603) (lf 3211529)) (node (lf 12819095707) (lf 1564735) (lf 811043) (lf 3244351)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 106113677910173) (lf 105015911309471) (lf 131407277777123)) (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (lf 88859811120685952352403462) (lf 876623) (lf 1144045712696983758)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 792728653582860428) (lf 12544200348022960848916) (lf 208915598884956)) (node (node (lf 50029859659795) (lf 117660629778496) (lf 50029859659795) (lf 50029859659795)) (lf 12550856883) (lf 6241820749) (lf 3473689))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (lf 6644129827) (lf 1441187619047604256) (lf 1908905)) (node (node (lf 2214731785) (lf 12886007872) (lf 2214731785) (lf 2214731785)) (lf 22542605918217) (lf 5436448781) (lf 974947)) (node (node (lf 6641530511650192507012) (lf 105564659515436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819243183) (lf 103367511432038939215151126) (lf 141304358756543)) (node (node (lf 10478164982626875817996) (lf 14227767375) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12148048020) (lf 139103053717661) (lf 3408169))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 3020202019) (lf 1728707) (lf 9224444023324234498218)) (node (node (lf 7674638256168252833928) (lf 2080903) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1400875) (lf 1695823) (lf 137454121795762)) (node (node (lf 118207768879251) (lf 13893009460) (lf 118207768879251) (lf 118207768879251)) (lf 26941055115281) (lf 14564384981) (lf 3252619)) (node (node (lf 4228128799) (lf 17047404630) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 6376103969) (lf 3473717))) (node (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (lf 99517413531813) (lf 15638077639) (lf 7315497005)) (node (node (lf 1220629) (lf 17046896664) (lf 1220629) (lf 1220629)) (lf 129205167055019) (lf 5704933395) (lf 8255135803)) (node (node (lf 10330573011789929414664) (lf 17047142454) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 864788446912544912) (lf 104576584825608357357961242) (lf 3244301)) (node (lf 14966841503) (lf 35738356211759) (lf 15772442787) (lf 3408193))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (lf 4362346527) (lf 11732412989545260630046) (lf 7315431461)) (node (node (lf 9887797121270329483268) (lf 3449251) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 774711505958748292) (lf 15637979273) (lf 138554371817644)) (node (node (lf 46732801122323) (lf 102265050841116) (lf 46732801122323) (lf 46732801122323)) (lf 26941055082509) (lf 14698602707) (lf 16980598971)) (node (node (lf 119307280507029) (lf 13893058618) (lf 119307280507029) (lf 119307280507029)) (lf 3557187619) (lf 14967070931) (lf 3260687))) (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (lf 106113677861009) (lf 140200551833759) (lf 1044962122311188646)) (node (node (lf 1695889) (lf 11274616839) (lf 1695889) (lf 1695889)) (lf 127005338443943) (lf 1794253) (lf 7449976881)) (node (node (lf 117110136283283) (lf 13087604776) (lf 117110136283283) (lf 117110136283283)) (lf 1433647) (lf 117112149942421) (lf 141304224768221)) (node (node (lf 102815008792731) (lf 1695939) (lf 102815008792731) (lf 102815008792731)) (lf 1482805) (lf 8389369885) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (lf 15235063971) (lf 106115624206496) (lf 8255299691)) (node (node (lf 5436219409) (lf 1105999) (lf 5436219409) (lf 5436219409)) (lf 10920940888539839889416) (lf 7315496973) (lf 1007667)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 999917878962176198) (lf 1153061708313116862)) (node (node (lf 121506840682645) (lf 15436734566) (lf 121506840682645) (lf 121506840682645)) (lf 11437512784544503578662) (lf 1135028616763637916) (lf 3162411))) (node (node (node (lf 9740061023700435124228) (lf 3539307) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 29139809902597) (lf 11953868503918561476612) (lf 8389501035)) (node (node (lf 82814444134824463330082835) (lf 100065759117336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 58827831877675) (lf 1712335) (lf 17181769944)) (node (node (lf 118209782210711) (lf 17047126068) (lf 118209782210711) (lf 118209782210711)) (lf 4362477609) (lf 1777877) (lf 3416479)) (node (lf 6375596055) (lf 11585104749883086422042) (lf 1585318752055656480) (lf 3424567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35736342732817) (lf 140200686117051) (lf 1603340847549022244)) (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (lf 1368103) (lf 1044953874094915720) (lf 7449960551)) (node (node (lf 29138736029701) (lf 13892812828) (lf 29138736029701) (lf 29138736029701)) (lf 11068532859376786243596) (lf 1744981) (lf 16846250171)) (node (node (lf 972861642219094152) (lf 138550948364346) (lf 972861642219094152) (lf 972861642219094152)) (lf 3691405331) (lf 1810525) (lf 3358995))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (lf 864779649745617040) (lf 9371806279240076607646) (lf 860263)) (node (node (lf 1695903) (lf 12080021511) (lf 1695903) (lf 1695903)) (lf 127005875298467) (lf 1794243) (lf 7315529777)) (node (node (lf 99516071190661) (lf 117659019165736) (lf 99516071190661) (lf 99516071190661)) (lf 7449485359) (lf 972894631594852500) (lf 140754468946156)) (node (node (lf 120409073868947) (lf 14362894422) (lf 120409073868947) (lf 120409073868947)) (lf 1387137825643986964) (lf 68725718491165) (lf 3490077))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (lf 15235113123) (lf 140750441808032) (lf 16040960235)) (node (node (lf 14026940557) (lf 14362001415) (lf 14026940557) (lf 14026940557)) (lf 128104447402149) (lf 14832738501) (lf 13651140118577370775602)) (node (node (lf 47830836387863) (lf 17047060524) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 999917328870719638) (lf 17249067201)) (node (node (lf 990879889489084564) (lf 2080975) (lf 990879889489084564) (lf 990879889489084564)) (lf 100617327796375) (lf 6376054815) (lf 3391789))) (node (node (node (lf 10268778629) (lf 3375473) (lf 10268778629) (lf 10268778629)) (lf 3557138469) (lf 1630279) (lf 893005)) (node (node (lf 14161191059) (lf 13087473688) (lf 14161191059) (lf 14161191059)) (lf 10994736874783114616866) (lf 1712209) (lf 17181769944)) (node (node (lf 7896026205551422750854) (lf 13087719478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751783085) (lf 1794139) (lf 3547567)) (node (lf 12819112095) (lf 1126004372998013082) (lf 1859683) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (lf 4362346521) (lf 140200686117039) (lf 108203214782563847118798918)) (node (node (lf 647185) (lf 3473789) (lf 647185) (lf 647185)) (lf 56628540153895) (lf 630851) (lf 140203773485287)) (node (node (lf 46731190509573) (lf 138548935098396) (lf 46731190509573) (lf 46731190509573)) (lf 97318390243469) (lf 12544200349672429731908) (lf 68727732019293)) (node (node (lf 32437673631771) (lf 12885549120) (lf 32437673631771) (lf 32437673631771)) (lf 12550840499) (lf 68725718605909) (lf 3375385))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (lf 2885984291) (lf 175926223028272) (lf 1908967)) (node (node (lf 1140957193) (lf 12482723847) (lf 1140957193) (lf 1140957193)) (lf 8486322024707362447494) (lf 1679437) (lf 1657385142991847472)) (node (node (lf 117108525670533) (lf 98967589650476) (lf 117108525670533) (lf 117108525670533)) (lf 7449468967) (lf 52232641470487) (lf 141304358985919)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 12148162708) (lf 139103053766813) (lf 3309861))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (lf 29139809902627) (lf 811075) (lf 16846282987)) (node (node (lf 11879587985) (lf 16912449543) (lf 11879587985) (lf 11879587985)) (lf 1044928033423917192) (lf 14832738445) (lf 1859795)) (node (node (lf 84023517438318590189256710) (lf 12080144436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3288719401) (lf 5973401625) (lf 3187075)) (node (node (lf 1302559) (lf 17047388244) (lf 1302559) (lf 1302559)) (lf 100617260679318) (lf 1004422578034032798) (lf 3375413))) (node (node (node (lf 11342585993) (lf 3482023) (lf 11342585993) (lf 11342585993)) (lf 95119098552483) (lf 8486466157489704943750) (lf 7315497005)) (node (node (lf 12013756563) (lf 117657945423896) (lf 12013756563) (lf 12013756563)) (lf 129204227498147) (lf 1728595) (lf 8389615707)) (node (node (lf 48930482233365) (lf 117659958689846) (lf 48930482233365) (lf 48930482233365)) (lf 106114751766673) (lf 6376087579) (lf 3227913)) (node (lf 14966579355) (lf 35738356244535) (lf 6913024035) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (lf 106113677910169) (lf 140200551866551) (lf 131407277777063)) (node (node (lf 9961593105864873607174) (lf 10200743943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 96218610196643) (lf 876611) (lf 1076488969238724782)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 1062946280693907620) (lf 12544200349672429617172) (lf 1711436586065690716)) (node (node (lf 50031738740763) (lf 126456722931776) (lf 50031738740763) (lf 50031738740763)) (lf 12282388643) (lf 8389369941) (lf 3490073))) (node (node (node (lf 10000375941) (lf 3342687) (lf 10000375941) (lf 10000375941)) (lf 87650737709102135901454371) (lf 175926222913568) (lf 1925227)) (node (node (lf 3288473609) (lf 1597447) (lf 3288473609) (lf 3288473609)) (lf 57727112241161) (lf 6241755205) (lf 974931)) (node (node (lf 7822122132367603810436) (lf 11543273516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 103367511405016791359471638) (lf 140204578824415)) (node (node (lf 10478164982626875768844) (lf 14228774996) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1499191) (lf 139103053652125) (lf 3424553))) (node (node (node (lf 13745036271621) (lf 3457383) (lf 13745036271621) (lf 13745036271621)) (lf 3557072931) (lf 1859779) (lf 1941613)) (node (node (lf 1543675923) (lf 85772107743256) (lf 1543675923) (lf 1543675923)) (lf 32438747504683) (lf 663631) (lf 7986798679)) (node (node (lf 100615985504407) (lf 116560312827956) (lf 100615985504407) (lf 100615985504407)) (lf 3288703017) (lf 119311441764505) (lf 3285391)) (node (node (lf 2080595991) (lf 138553901154406) (lf 2080595991) (lf 2080595991)) (lf 34638576050203) (lf 6241853521) (lf 3506485))) (node (node (node (lf 24740957921293) (lf 3424627) (lf 24740957921293) (lf 24740957921293)) (lf 95119098552453) (lf 15638143175) (lf 68726792233005)) (node (node (lf 15944596496403) (lf 92369446043676) (lf 15944596496403) (lf 15944596496403)) (lf 1053937981860438178) (lf 6107619411) (lf 13946297033705294348346)) (node (node (lf 10330573015638421454856) (lf 105565599039546) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 864788446912512144) (lf 14967087323) (lf 3326221)) (node (lf 1318945) (lf 35738356211743) (lf 1053968771877191842) (lf 3440961))))) (node (node (node (node (node (lf 286727) (lf 3178821) (lf 286727) (lf 286727)) (lf 18143888220177) (lf 106115691405495) (lf 1603340847951921220)) (node (node (lf 9887797121271134789636) (lf 3187075) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 810740302977712260) (lf 15638143185) (lf 130307833036972)) (node (node (lf 15944596496389) (lf 105563585773596) (lf 15944596496389) (lf 15944596496389)) (lf 11068262641749675245580) (lf 14430134419) (lf 17114816747)) (node (node (lf 720660063086346376) (lf 116560715481146) (lf 720660063086346376) (lf 720660063086346376)) (lf 3557187603) (lf 14967070875) (lf 3293455))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (lf 725166411895472272) (lf 7084410014100092207262) (lf 1071984270166769830)) (node (node (lf 1302663) (lf 11275395112) (lf 1302663) (lf 1302663)) (lf 127005875314855) (lf 1925325) (lf 7449944145)) (node (node (lf 86321931657349) (lf 11274936360) (lf 86321931657349) (lf 86321931657349)) (lf 3288719403) (lf 121510599237781) (lf 139105067180253)) (node (node (lf 120407194837147) (lf 14227767363) (lf 120407194837147) (lf 120407194837147)) (lf 169328347856932) (lf 68725718556749) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11476983971) (lf 140750441922736) (lf 7449960491)) (node (node (lf 82209907429036952849055752) (lf 1695879) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10920940892388331929608) (lf 14027432133) (lf 811091)) (node (node (lf 30238247673875) (lf 117659287601196) (lf 30238247673875) (lf 30238247673875)) (lf 16040452263) (lf 999917878962176150) (lf 1148555359906676926)) (node (node (lf 121506572181645) (lf 16912449615) (lf 121506572181645) (lf 121506572181645)) (lf 11437512784544503578646) (lf 1135028616360984732) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 3211631) (lf 84122371432581) (lf 84122371432581)) (lf 3557105701) (lf 14295867589) (lf 7315742765)) (node (node (lf 10134659219) (lf 102264782405656) (lf 10134659219) (lf 10134659219)) (lf 58827831894059) (lf 1695943) (lf 2097384)) (node (node (lf 6715326495144419672198) (lf 102266795671606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288670225) (lf 14564368537) (lf 3449251)) (node (lf 6375858207) (lf 855786745484361882) (lf 1585318752055590944) (lf 3473719)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (lf 4362346525) (lf 106115691372719) (lf 1603340847951675428)) (node (node (lf 95118293049477) (lf 3391869) (lf 95118293049477) (lf 95118293049477)) (lf 30239321546787) (lf 1044953874766020744) (lf 7449960495)) (node (node (lf 46730922074117) (lf 116558702215196) (lf 46730922074117) (lf 46730922074117)) (lf 97318390292645) (lf 51132995624981) (lf 16846119099)) (node (node (lf 972865490711134344) (lf 17047175226) (lf 972865490711134344) (lf 972865490711134344)) (lf 3959840803) (lf 6241869909) (lf 3211543))) (node (node (node (lf 2483134469) (lf 3473751) (lf 2483134469) (lf 2483134469)) (lf 864779649611399312) (lf 1581121) (lf 7047274537)) (node (node (lf 1695919) (lf 12080701492) (lf 1695919) (lf 1695919)) (lf 6715398561535624495238) (lf 1925315) (lf 1657385143260479568)) (node (node (lf 117108257235077) (lf 126455112319016) (lf 117108257235077) (lf 117108257235077)) (lf 4228243499) (lf 990909030104334484) (lf 140754468946140)) (node (node (lf 981871590655615122) (lf 15435874371) (lf 981871590655615122) (lf 981871590655615122)) (lf 169328347742228) (lf 105181121517887267174711324) (lf 3522845))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (lf 8338730055520019054755) (lf 565315) (lf 15906726115)) (node (node (lf 10805715081) (lf 14362402902) (lf 10805715081) (lf 10805715081)) (lf 792726454291169416) (lf 15906480325) (lf 2056419)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (lf 26941189365801) (lf 1777753) (lf 17249050817)) (node (node (lf 990879889489084556) (lf 117661971955796) (lf 990879889489084556) (lf 990879889489084556)) (lf 855784546461073558) (lf 12913148743045081579550) (lf 3440941))) (node (node (node (lf 11342520453) (lf 3408241) (lf 11342520453) (lf 11342520453)) (lf 3020201989) (lf 12027664488512300269574) (lf 892973)) (node (node (lf 10403111059) (lf 10201194520) (lf 10403111059) (lf 10403111059)) (lf 10994736881380318601250) (lf 663629) (lf 17181769944)) (node (node (lf 1253401) (lf 12214460470) (lf 1253401) (lf 1253401)) (lf 106114751783081) (lf 8255152219) (lf 3383707)) (node (lf 14966595743) (lf 1126002723126591642) (lf 843875) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (lf 4362346513) (lf 140200686117023) (lf 108203214782563847118798886)) (node (node (lf 385055) (lf 3506557) (lf 385055) (lf 385055)) (lf 30239724199971) (lf 876621) (lf 140203773485231)) (node (node (lf 46732801187861) (lf 17046929436) (lf 46732801187861) (lf 46732801187861)) (lf 130304007577765) (lf 12544200349672429731860) (lf 1711436586065690716)) (node (node (lf 32437539397651) (lf 13893107776) (lf 32437539397651) (lf 32437539397651)) (lf 12148170915) (lf 51133398294557) (lf 3408153))) (node (node (node (lf 4630814725) (lf 3244381) (lf 4630814725) (lf 4630814725)) (lf 6644080675) (lf 175926223028256) (lf 15638257833)) (node (node (lf 3288473613) (lf 12483354682) (lf 3288473613) (lf 3288473613)) (lf 1384489) (lf 5436448837) (lf 1657384043480219696)) (node (node (lf 117110136348821) (lf 100067101294636) (lf 117110136348821) (lf 117110136348821)) (lf 7449600047) (lf 65427317907479) (lf 141304358887647)) (node (node (lf 51129505521685) (lf 2080835) (lf 51129505521685) (lf 51129505521685)) (lf 99517749035156) (lf 139103053717709) (lf 3162407))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (lf 2751766563) (lf 1614019) (lf 16040943787)) (node (node (lf 14027071633) (lf 16912539772) (lf 14027071633) (lf 14027071633)) (lf 1044931881915957384) (lf 15906480269) (lf 1859763)) (node (node (lf 84023517546408279781031942) (lf 13087703092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362477615) (lf 5973385241) (lf 3195139)) (node (node (lf 2214846491) (lf 126458199326806) (lf 2214846491) (lf 2214846491)) (lf 104465886920854) (lf 1144036915530023070) (lf 3391797))) (node (node (node (lf 11342651529) (lf 3539313) (lf 11342651529) (lf 11342651529)) (lf 99517145063587) (lf 15637995717) (lf 8389501005)) (node (node (lf 14161240211) (lf 126454038577176) (lf 14161240211) (lf 14161240211)) (lf 129205167038635) (lf 5839167571) (lf 8389615675)) (node (node (lf 10330320810210796666888) (lf 126456051843126) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751733905) (lf 6107586587) (lf 3178765)) (node (lf 12819095703) (lf 35738356244527) (lf 15772475619) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (lf 88521223381137) (lf 140200551866543) (lf 131407143526599)) (node (node (lf 1187975) (lf 10201653272) (lf 1187975) (lf 1187975)) (lf 100616656707747) (lf 12175328519692063703106) (lf 1144045712696787118)) (node (node (lf 117108257235091) (lf 102265856147496) (lf 117108257235091) (lf 117108257235091)) (lf 1062946280693907596) (lf 119311307530389) (lf 1711436586065690716)) (node (node (lf 50031738707987) (lf 138551351017536) (lf 50031738707987) (lf 50031738707987)) (lf 12282388627) (lf 6241820701) (lf 3522841))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (lf 11208532131) (lf 141300197744817) (lf 7449976939)) (node (node (lf 5435957257) (lf 1105987) (lf 5435957257) (lf 5435957257)) (lf 10920688686960707141640) (lf 7315497029) (lf 974899)) (node (node (lf 7822230220957885309074) (lf 13087637548) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11745452199) (lf 103367511432038939215052822) (lf 1153061709118554334)) (node (node (lf 88521223397525) (lf 14362001487) (lf 88521223397525) (lf 88521223397525)) (lf 34638307581975) (lf 1135028616763703500) (lf 3457321))) (node (node (node (lf 22541666164741) (lf 3506535) (lf 22541666164741) (lf 22541666164741)) (lf 29140078370853) (lf 1613893) (lf 893035)) (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 58827026571307) (lf 647239) (lf 7986798647)) (node (node (lf 118209782161559) (lf 117659824472116) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605713) (lf 1777879) (lf 3293443)) (node (node (lf 4228112411) (lf 17047535718) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 6241787937) (lf 3522869))) (node (node (node (lf 24740957888517) (lf 3473779) (lf 24740957888517) (lf 24740957888517)) (lf 99517145063557) (lf 14564253833) (lf 139104127639725)) (node (node (lf 29138736029715) (lf 94568469331996) (lf 29138736029715) (lf 29138736029715)) (lf 1053944579064422562) (lf 14430150867) (lf 17114833147)) (node (node (lf 10330573015638421438472) (lf 12482797626) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1466419) (lf 14832853203) (lf 3162383)) (node (lf 18144022470681) (lf 34638576148527) (lf 7315726405) (lf 3473729))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17924f1c3610869 0x17aa4f2c5930b96 0xf1a2d1c4ef0b46 0x17341fe853b0d96) (w 0x1a4430b49e782a6 0x16f425949e98532 0x155429e49eb8b6a 0xf124f6c6e1029e)) (q (w 0x27be14a86170d92 0x82257c4af0041 0x12ca4f8c27704fe 0xeca4f9c7070e12) (w 0x22443eb49f584f6 0x27e63f083c693ef 0x1f624fdc6f70e31 0x220c40a49fd8ece))) (q (q (w 0x27fe006849f0eb2 0x280605080a3084d 0x1fec501c891103d 0x16c42db84b2940b) (w 0x200e3b68802940f 0x214a504c3810751 0x28363ed8a0b90ea 0x1d6c3ac4a0f8c12)) (q (w 0x1dec3adc00d0eb3 0x6f40dc8085032e 0x1e02509c0b31423 0x3404e87571112) (w 0x1fc0cb8195142b 0x1ff250bc1bd0372 0x9142fe4a19910a 0x4400d82849437)))) (q (q (q (w 0xac407383d4943b 0x226c3f04a1f8042 0x2162511c7f91443 0x289e4268a259136) (w 0x223a514c5690dd1 0x28b63fd8a2b9122 0x1fea517c4370e36 0x28b421b4a319122)) (q (w 0x28be10a8a2e9467 0xc8c18f824105fd 0x28de02d80da946b 0x209251cc3830751) (w 0x27f44494a3b8ed6 0xe0c38f83a9147b 0x290613383a6947f 0x145a521c0fb0769))) (q (q (w 0x9b41d34a45940a 0x292612f83a6948f 0x1e22525c5a50bc9 0x203c3b1c09d0ec6) (w 0x293604583228f13 0x1b7c30b86c90791 0x294609b83b8949f 0x1943bf88870ee1)) (q (w 0x21e43664a53813a 0x295e2d5871a94ab 0x296608f85030a55 0x145452dca3b0fb9) (w 0x1b1430085ff074e 0x14522ffc71b0e42 0x1f6441083a70c06 0x17fe2ff88930ece))))) (q (q (q (q (w 0x21e4300c89b1119 0x1e5a301c6cd0e36 0x29763eb88799122 0x13fc2a24a5f82f6) (w 0x1f7e3b687de94c3 0x140436d4a638752 0x17dc1a4869e94cb 0xa9c1e886250c4e)) (q (w 0x22143f24a678726 0x29a62dd87308fcb 0x59a535c2090879 0x1b6a536c1f101de) (w 0xe4c1e94a6f8e0a 0x167c10785e494e3 0x1fae3b687ea94e7 0x29d61cc81250769))) (q (q (w 0x152253bca2b10dd 0x22444204a7989fe 0x1794447c88f14f7 0x211e424884694fb) (w 0x28b421e4a7f9002 0x2a0e37f872c9503 0x10f2542c5bb0e5d 0x7dc0b44a879006)) (q (w 0x1712544c3d107aa 0x22244094a8b8962 0x2a3604e849f0f02 0x1e52547c6910d1a) (w 0x1f860bc87e11136 0x1ba2548c89b10d9 0x7d40d74a938ab6 0x2a5e51087b8952b)))) (q (q (q (w 0x1f860a287e10791 0x8254cc56b0ddd 0x214254dc981116e 0x140c07c4a9d910a) (w 0x232c4de80b0953f 0x2a8e3a786ee9543 0x1bba4d4c9a90041 0x28c43d446ef8c76)) (q (w 0x2a9e1ca83b2954b 0x1f1a554c63b05a9 0x47c0c647c79112 0x27dc3fd4aab8ace) (w 0x28c6518884e955b 0x2abe1cc811d0769 0x63a53dca7b103d 0x49454f4ab18ad6))) (q (q (w 0x2ad644887cc9567 0x22243d04ab78ff6 0x2ae62b586ea8f43 0x210a55dc5a50379) (w 0x131c2354abd8ece 0x14aa263c48f091a 0x18ec3754abf8a02 0xeca561c56b1583)) (q (w 0x15ac0c64ac5872e 0x2b2620683ea958f 0x213a565c2770765 0x2b3e4378acd9122) (w 0x1f42568c36f0161 0x2b4e44a87d190ea 0x2a8a3d7c76d0f5d 0x139c2474aa38ad6)))))) (q (q (q (q (q (w 0x1da43ed4ad589ca 0x2b660f680b095af 0x212444b4adb8676 0x2b7e20783d695bb) (w 0x21d44114ae18546 0x2b9628b8ae390a6 0x182a205c40b0161 0x2ba61d58ae7941a)) (q (w 0x2bae22b84590919 0x104c3a04aed8042 0x123423384f295df 0x1d3c3734af1891e) (w 0x2bd62b286ea95e7 0x21d444a4af78c76 0xc34569871895f3 0x2bc657884c695f7))) (q (q (w 0x1c6a57ec6c30e35 0x19e438c4aff8dee 0x2c0e23985489603 0x1caa582c70b07e1) (w 0x10941e9472b8dfe 0x10f455683ae960f 0x1ea644887a89613 0xee2585c2790765)) (q (w 0x1d3c3744b0d84f2 0x2c46556843c961f 0xc72589ca5b0759 0x4ac0c64b1585e6) (w 0x2c663a486e4962f 0x2c5a58dca5b0a31 0xa8c0584b178ad2 0x2c7e20383d2963b)))) (q (q (q (w 0x17aa42cca9110b1 0x105c0584a918b3a 0x1c0c2594b21882a 0xfcc21c4b238e02) (w 0xecc09089f0964b 0x19041774b27876a 0x622594c307061a 0x2a62595c5670256)) (q (w 0x10741e94b2d8c76 0x2cc61b580b0965f 0xf4a205c4090815 0x2782599c39b0836) (w 0xfba59ac7050e16 0x10840584b3785e6 0x1fec21c4b39883e 0x2cee40f83f30eca))) (q (q (w 0x1cba59ec3930769 0x1dac3d64b3f8e92 0x2d0620c83e88f5b 0x2d0e1c483f507c5) (w 0x2bca409c813093d 0x1d2c5414b458c76 0x2d061788b40968f 0x2d260d2841b07d5)) (q (w 0x1c6a5a5cb410162 0x7ac1154b4d8d8a 0x20864428820969f 0x28b421c4b519126) (w 0x2d4e37b83f50e36 0x2d561a3833d05ad 0x182c5abca0d074d 0x2d6e36086c516b3))))) (q (q (q (q (w 0x175a5aec4f70a75 0x181a5afc1f50b0e 0x8ba31fc63f0c86 0x1892114c2290142) (w 0x8be2398b030daa 0x1a7c1a4834307d1 0x28f438c4b618c9a 0x2d961c183ad16c7)) (q (w 0x1ada5b3c63908e9 0x1d5a5b4c36909e2 0x17bc3044b6b9112 0x2dbe1c183a696db) (w 0x2dc63aa8811093d 0x2dce06a833d0161 0x2dd650384670a51 0x1b6a5bbc12f0a59))) (q (q (w 0x288444646558caa 0x180630087ec96f3 0x2c25bdc5010a5d 0x2dfe0f78b7d81aa) (w 0x1fd63c288690fe9 0x6ba5c0c09d080a 0xa2a5c1c0e90b06 0xfaa141c2830026)) (q (w 0x20a2145c39b080e 0x4441d748299136 0x2dee2d88b7a970b 0x20c40888870eed) (w 0x2e1e27784f1093e 0x2e2610a8a810e31 0xf9c38781f1035d 0xa541604b8b87d2)))) (q (q (q (w 0x1b0438c4b8d8c5e 0x13c1e44b8f8c12 0x28b421a4b91809a 0x2e4e37b83f50e32) (w 0x2e5636f82950789 0xf52117c635045d 0xe0c5244b9782be 0x1c7c36086089733)) (q (w 0x1d9c3b4889310a6 0x1e625cdc7d90fb6 0x5e42198b9d9432 0x5145d0c3f3173f) (w 0x1e725d1c3d507a2 0x7c40d94ba59092 0xcfc12382fe974f 0xa4c1ff83c49753))) (q (q (w 0x127c3ae88169757 0x98613082c88ebb 0x2dd240bc29f07a1 0x273459187010da2) (w 0xf925bac6ff1372 0x744190819305b6 0x44428c4bad8126 0x1a04523894c975f)) (q (w 0x2ece0af83d29763 0x26e44e68bb11645 0x1c1437f898f0706 0x2ed63a787329763) (w 0x276a5dbc20f0879 0xd945844bb989ee 0x2ef62b186e89777 0x1cca5dfc3f307a1))))))) (q (q (q (q (q (q (w 0x2f0648b89eb93d6 0x25ea5e1c3650879 0xd8421e4bc587a2 0x2f262b586e8978f) (w 0x117c03d848709b1 0x167c105851d037a 0x1eac37486e70a9e 0x2f2447d87d90ece)) (q (w 0xea43ee8849104a 0x27ac48b81170706 0x273459189650e9e 0x1c04382898f1372) (w 0x157c37444878dfe 0x13dc5e5c9db0fb3 0x121c2c685570a2e 0x21244128bc911f6))) (q (q (w 0x245c08b83a90fba 0x25941c1874f13d6 0x1c144c789b9139a 0x24ca243c6ff0e02) (w 0x145a5e6c63b1786 0x153c2af8bb99772 0x167c1078bcd0dca 0x1d943fd84871342)) (q (w 0x1f743b588250fae 0x263c4b283830752 0x14625e7c6ff0e0a 0x18225e8c60b0d8e) (w 0x277c5e9c5ef0cde 0x2f025eac62b0c6a 0x1c044dc89cd179e 0x2f2447d4bc18dfe)))) (q (q (q (w 0x1bfc4b28bc10222 0x2f3e2f789de9783 0x2e9a5ebc5630dd5 0x2efc4bd4ba781de) (w 0xb045c68435051a 0x1f5c3b287bb0ff6 0x24cc1338365074e 0x18ac31a863b13be)) (q (w 0x8540bc4bbf8da6 0x15ac47d811117b3 0x155c5ec4bdb8a9e 0x1e5c5ed86ea97b3) (w 0xe0c24389a1177e 0x1bfc4b28705131e 0x2eb448b4bdb828a 0x9b407d8117129a))) (q (q (w 0x1fbc5b783a904a2 0x25941c186f10fae 0x263c4dc89cd1646 0x1bfc5e087250e0a) (w 0x44455c88fa8e4b 0xfd41e9897a975b 0x2f763698bc187e6 0x83c18f8093122d)) (q (w 0x2f741f0843705b6 0x1bc41a68361129a 0x2f7c5e0843497bf 0xea43ea876f0fda) (w 0x1d943fd8bdb175a 0x121c4d08bbf0e4a 0x2c8c4b283830da6 0x1c144c789b9139a))))) (q (q (q (q (w 0x2f3c30444878dfe 0x5e2392c62b0c6a 0x1c943734bad8bb6 0x1f6c136876910a6) (w 0x1c8c3408bb1129a 0x273459184870cba 0x121e37f89651372 0x1eea391c15f0a91)) (q (w 0x21e440f4bb1959a 0x10da5e0c17f177f 0x205424f4bcf8412 0x2f6e0b183d4902b) (w 0x1ef25efc6d30769 0x1dac3e04a199432 0x17aa3b5c79d058e 0x22143de4be194fe))) (q (q (w 0x2f9650c82c897c7 0x2f9e1ea80e70769 0x1b4c146829512f6 0x157c07d8bb897d3) (w 0x1ba41da858d0a9e 0x121c369874f176a 0x26e44e68b230d02 0x1eec3b2881f0dfe)) (q (w 0x1d3c5ea86e69773 0x1d944278bb9129a 0x25ea5dcc6ff0f76 0x277c5f48b8d1512) (w 0x1ba431a855f0ad6 0x236c369874f0dce 0x2ee4160828d090e 0x2bca5dcc2510dfe)))) (q (q (q (w 0x28c51a4bd58c56 0x2ed44f584d5044e 0x7b41ae894d0d02 0x1ba4223844d0ad6) (w 0x2c8c38287010e9e 0xd3437f89b9139a 0x1b4c1d98bd51772 0xd141e949eb890e)) (q (w 0x6c0738a1f07aa 0x8fc5444a1f8da6 0x27ac5a289329773 0xa9c1e849eb8dfe) (w 0x209c401843897ab 0x39c28b836117ba 0x167c10784f7129a 0xecc4ed827b13e2))) (q (q (w 0x3ec48b854f0abe 0x18ec5ef8b270dd6 0x1c144c788db0da6 0x27ac4d084871372) (w 0x291421e49f18dfe 0x24cc522c3650b3e 0x1bfc4f589a113e2 0x268410480fb09ee)) (q (w 0x47447d855313d6 0x1c92593c6ff090e 0x19bc2cf855115ca 0x9e44a6856b0dd6) (w 0x104593813d0042 0x14344dc88db01f6 0x13dc48b8251090e 0x1b4c1da86ff13b6)))))) (q (q (q (q (q (w 0x2da450b4ae5890e 0x1eac21c83f70c56 0x1d943b387fb10de 0x19bc392884f10a2) (w 0x8c413c8365129a 0x3ec020811d0042 0x272c36983b50dd6 0x236c4db88d91372)) (q (w 0x9444f88933090e 0x83c2cf8705131e 0x1c9637f89eb1342 0x25ec3b387bd1719) (w 0x277c50f87fd06ca 0x10431a8bcd027a 0x26e436983b50dd6 0x944243850d11b6))) (q (q (w 0x2b942af8725041e 0x26844f88933122e 0x1efa392c6ff13d6 0x57c0c647698ed2) (w 0x51c0cf80e490a3 0x2044006829b093e 0x1ddc3aa87530f6e 0x1b1c36485ef0106)) (q (w 0xb7417280b50062 0x182430782c90582 0x213c3de8309061a 0x1d943b3878d0f9a) (w 0x1fe43fd87fd0ede 0x2f120cfc66f0c66 0xa6e36983f307ea 0x1bfc4f584351341)))) (q (q (q (w 0x25341ac829b033e 0x23ec1188279047e 0x48409481330042 0x272c36983b501f6) (w 0x263c46d89b711b2 0x273459184b50e0a 0x24cc4f589a11372 0x6d412886ff13e2)) (q (w 0x1b920cfc4870e4a 0x1f945ca429b8c6a 0x53c4fc47258ffa 0xeca3aac76f0dc2) (w 0x67e3698487033e 0xeb2243c1370769 0x159c5ba4765941a 0x1d9e37f819f13aa))) (q (q (w 0x1b923b7c1310769 0x14a23dbc62b0aca 0x1c0450386d10aca 0x26e44e6819f13aa) (w 0x273459184670dfe 0x1bfc0cf89d51372 0x1e063c0809c8f7b 0x1e623b6c76d0f3d)) (q (w 0x19ac38c4799910a 0x1e7656e879c8f3f 0x1c5c3e6caf910a5 0xdd41b680b09023) (w 0x53c37083c6909f 0x27ae14f8a8890a7 0x1c644f8ca770d6d 0x281e14682c693f3))))) (q (q (q (q (w 0x1c7c572cb510a2d 0x1efe56b87be95f3 0x145a56bc8290f71 0x2c9e1d58b238d96) (w 0xeaa3ebc7d7103e 0x2dd6133881f8702 0x2f160a581471429 0x145a5e6c381074d)) (q (w 0x16c5034bdd8d86 0x214a503c48f0c4e 0xe242198bdf9446 0x167428b4be987ea) (w 0x2fb634689fe97d7 0x15ac31d80770919 0x2fc63e6860897df 0x2fce36286c90e3e))) (q (q (w 0x2fd61db86d90a59 0x1c6a145c70d0515 0x2b625fbcbeb16a2 0x2b661ea83d3068a) (w 0xf225fcc5bb0a55 0x19743984bfb8702 0x5fc52e83a897fb 0x2e345d8860897ff)) (q (w 0x10f2600c5ef0c5e 0x1f5a601c17d173a 0x4442ce817f10f2 0x18cc16447d78aae) (w 0x1d44374487984ce 0x301e1ca83b8980b 0x30262ab811117fd 0x302e4298a23086d)))) (q (q (q (w 0x30361d48a5d02ed 0x127a607c5650279 0x169438d481b9036 0x145a609c6f71823) (w 0x305e1d48c1594b6 0x306630c8a250f71 0x306e4ed86e112f5 0x30764ef86df12f5)) (q (w 0x15242a585050bad 0x20b655e882c983f 0x124255ec5f90db5 0x30862b5863b00ee) (w 0x17aa3bac8830ee9 0x220c4044c2383fa 0x221c3a9800c9013 0x22c10f81d28ea7))) (q (q (w 0x309e1c183ac984b 0xc6a614c2f3049d 0xbf2615c27505e6 0x17242a34c2d8cae) (w 0x26044f94c2f828a 0x22dc05849818e16 0x171c25285c293e7 0xa9434c86228b87)) (q (w 0x171e27b853c854b 0x1452618c6bd0a2d 0x1c82619c71b0d86 0x63a412c82515ba) (w 0x10940584add82be 0x1b641ea4c358846 0x2b461bb8ad0986f 0x189a61cc3811491)))))))) (q (q (q (q (q (q (q (w 0x2c261dc05700b2 0xf5a207c411081e 0x151261ec3f3028a 0x2c7261fc57f0afa) (w 0x2c761e983d102ba 0x310627584e70c4d 0xb02621c4f70a2d 0x11aa622c3ab0f7e)) (q (w 0x22c0e4446b88ae 0x16042c183ea988f 0x312e1c08b949893 0xf9e1f686d307cd) (w 0x2721f6c8690f09 0x201a3c2c4030fea 0x10343a247f596e2 0x31360d783ea90d3))) (q (q (w 0x313e386864d0e81 0xfa2628c26711bd 0xe6c629c70d05ee 0x27ce4c289f298ab) (w 0xf3e02a8057079d 0x315e4f980b10736 0x316626984d5063d 0x1d0a591cb230751)) (q (w 0x50a62dc5810afa 0x1b4c3a14c5d8026 0x5960b283d298bf 0x1e8a630c8930e35) (w 0x1d660d0800d0eb2 0xfa23d1c70d07d1 0x226c52a4c6385e6 0x31961b980b094ab)))) (q (q (q (w 0x1822633c16307a5 0x35456d4c698d92 0x1fb644d87ec95b7 0xc6a635c069059d) (w 0x1d5c0064c6d85fe 0x3a402081408eaf 0xe14132875a98df 0x1c2c3a34c71870e)) (q (w 0x31d6345874698e7 0x1e3e0068b6b0f1d 0x14ea1f6c3ed0139 0x18825b5c4f7029e) (w 0x2f7438d4c7788e6 0x31ee2f7861698f3 0x2d7a536c05514d9 0x70c5c14b5f89d2))) (q (q (w 0x30b61a18c2c9707 0x11d2159c0570565 0x13a42ea447588b2 0x17f622e85fc8bab) (w 0x1a8250dc45d1435 0x13ac34f46a189d6 0x1a6e275869a8d3f 0x175a285c45b0a15)) (q (w 0x15c15745d789d2 0x1a76275869c855f 0xad2158c0570561 0x1540b542b580ae) (w 0x59e02a816682d7 0x5a20b6c05502d9 0x1394279416980aa 0x1e6029807889e7))))) (q (q (q (q (w 0x2dfa63ec3971615 0x13ac5b94b7f89d2 0x31ce20e8c7296e7 0x55a0aac04d02a9) (w 0x1442374157809a 0x11c6028847088df 0x192031c04b00c5 0x113c23240658096)) (q (w 0x173e27085ce88cb 0x2c32349c4e30d25 0x35c5a74b0d872e 0x2d061cd8b40969f) (w 0x8ba5b3c45916cd 0x1b7c4f4422f8abe 0x31fe1cd83d293d3 0x294a5b5c55316d5))) (q (q (w 0x2bac2634a538096 0x2d862758b60898f 0x2d2a4f3c6e113cd 0x13745c34b4b8736) (w 0x2f160268bc4970f 0x2bc250fc01d143d 0x193434f4aeb95d6 0x1d840064af18e72)) (q (w 0x363af800c8ec3 0x2723afc7830139 0x1e1c04e477f8efe 0x31e3c580c6813b) (w 0x8f2072c78d01c9 0x1ecc11e47838f62 0x127e40c849e847b 0x192a2bdc8350af5)))) (q (q (q (w 0x218c325478790ca 0x1e2e43d86cc8c97 0x1b323c6c87d0d99 0x21fc36647b19102) (w 0x1bf644586fc8d9b 0x192a072c89b01c9 0x21d442e464b9136 0x206643a88728f67)) (q (w 0x31a418c8491061 0x22443f740c79092 0x1e0e44887828fdf 0x8f23c5c8910f15) (w 0x22143c6423d910a 0x1f4e40287d28f1b 0x1f123e1c8050f85 0x221c3bf47c5910e))) (q (q (w 0x1de644487788eff 0x204a3abc8890ead 0x220c40648059112 0x1e464418790901b) (w 0x272006c83b0019 0x20ec24f409d9076 0x1df63fb877c893f 0x1d823d3c7f70f4d)) (q (w 0x117401047618fee 0x115e22b802088bb 0x82251c4a30041 0x1164010445b88b6) (w 0x12b6256802088b3 0x823fbc8bd0041 0x24fc0104813934a 0x20ee4928020906b)))))) (q (q (q (q (q (w 0x82424c9b90041 0x26c4010485d9212 0x21964d6802090c7 0x82439c9570041) (w 0x25b401048759326 0x21f6476802090f7 0x12ca010c9b50041 0x54259401d803a)) (q (w 0x7e00f84b2802b 0x11ba259c8c10965 0x1144238446f88a2 0x11be26f846e88e3) (w 0x204a238c4df08e1 0x139c23a4813918e 0x21fe1a48af088eb 0x1fda22cc05908b1))) (q (q (w 0x231c25947f78092 0x22062738b668967 0x20ea41ac8ab1069 0x236c424483b914e) (w 0x2176451885c9093 0x2192431c8d310c5 0x232c4d44865919e 0x21ce45788729107)) (q (w 0x21ea43ac8bb10e9 0x227c43e487b9166 0x8646b802090fb 0x2d92442c6e116d5) (w 0x5c50f48878dee 0x222e00e88749113 0x22463ad86771029 0xbc417988130161)))) (q (q (q (w 0x14be22b852e9137 0x54451c01d1105 0x22ae4de82f305ee 0xfba0d6c1ad0959) (w 0x1c3c25681ad0746 0x22f61c083c4835b 0xfba460c381078d 0x1c3c0d688cb8742)) (q (w 0x6941f341ad8b06 0xdd4476c40b0162 0x1c2c564490986da 0x24fe03480da924b) (w 0x10744abc70b07d1 0x106c1f3496d8736 0xe1c3ad4993834a 0xc4402349a5870a))) (q (q (w 0xe8425643138626 0x107458249a98746 0x27dc3f149ad8736 0xe0446083a91363) (w 0xe8c629801c936b 0xbcc3d1801e9373 0x1c41b982ce943f 0xf440ae84190162)) (q (w 0xe6c13a829f07aa 0xdcc1b58c569593 0x1a542fb865a95e3 0xd5c3308a8c960b) (w 0x2d9e045831a96cb 0x2dae0f880ef02d9 0x314e49389231429 0x32062d2820f0371))))) (q (q (q (q (w 0xf8234ac6950c41 0xb74641c3c50d72 0xed2642c3890526 0x321e09e8883072e) (w 0x6c1cc82850765 0x1d244ea4c87990e 0x2fa42af89ce9913 0xde2645c20906b2)) (q (w 0xcec2168c8d8142 0x1cbc224844d0dfe 0x321c4ae442d8e9e 0x1e0e35d8782990f) (w 0x206a647cb9d02fd 0x1b0c37c85170b52 0xb741ef83e10af2 0x42c1c48761178a))) (q (q (w 0x113c5e243df828e 0x167c2f5851d09ba 0x1aec11e45798216 0xa3c12982e1078a) (w 0x28841c48c850af2 0x1fec50187f90fda 0x17c0bc8801108e 0x1ff43cc817f00c2)) (q (w 0x8240858359087a 0xf1435e8a44847b 0xc22522c2090216 0x205413182df0cce) (w 0x1b2c28b85a90b2e 0x2f143ad8293148a 0x25fc0a383590216 0xa3c52245979306)))) (q (q (q (w 0x288411e85970716 0x1fec5018ab50ff2 0x5fc030805f0096 0x10f43fe879902f2) (w 0x165e085820906b2 0x94c372862b0581 0x260c4c78bc50e92 0xfec1df898d12fe)) (q (w 0x17c5f1859707ea 0x1e640bc817f00c2 0x8241ac843d0ffa 0x11cc26345978216) (w 0x251c4a4805b0c6a 0x1e644298b9502fe 0x2f3c3fc87fd1442 0x165c49c838907ea))) (q (q (w 0x23ea2d4c10b0412 0x18d43728a458e92 0x1fe45108b9511ee 0x32461c483f5086a) (w 0x238447c88e706b2 0x167c0de45a98b52 0x324a64ac07d1927 0xa5c641407f80fe)) (q (w 0x1fc1ef8a5305c2 0x5e40bf814b192a 0x1fb43d48a030f32 0x1fe43fd87fd1442) (w 0xfd45e7810b0412 0x229449188df0712 0x16a448c891f124e 0xa5e3a4891680ff))))))) (q (q (q (q (q (q (w 0x2e5448986350dca 0xfd421a87f91442 0x23f448a83590712 0x1fe03f88ff120a) (w 0x155c47c8c9111cd 0x18d44a445a986b2 0x2382641cb950dca 0x237a2d4c5a90aae)) (q (w 0x1fe03f85a90aae 0x25dc648c26317a5 0x324e372862b0c6a 0x324c64ac74912f5) (w 0x82421e87fb159a 0x2474472890306b2 0x321c03f893712f2 0x15e41ff83de80ff))) (q (q (w 0x113c2f584dd009a 0xf7e085859f0a3a 0x30022bcc35d0d6d 0xa3c5e24c9384c6) (w 0x1fb41e28c85192f 0x18402f83891442 0x117c27684909933 0x207441f851d0bd6)) (q (w 0x1d3c3a489a09937 0x267c3a689e0993b 0x1ba4650cc9d193f 0xa3c03e8a169947) (w 0xf146428ca5837a 0x1e5c51087ed0f52 0x328a653c3890f2a 0xb843c1407f80fe)))) (q (q (q (w 0xf7c64c828f04a6 0x26ac4df838907ea 0x17c030814f1312 0x1e64423817f02f2) (w 0x1ff440087ed1406 0x82421e87f90ff6 0x2fa21efc3590216 0xf7c4828911042a)) (q (w 0xf7e1ac854f0abe 0x26323c1c3ff1909 0x1cba64cc97d085a 0x32941e44ca3833e) (w 0x329c51087a907fe 0x53c0bc87950f2e 0x27642cf820b0dc2 0x26cc4e3810b0abe))) (q (q (w 0xe242a7891511aa 0x32746514c999932 0x17242f24c999932 0x325e1498c96994b) (w 0x329e64383df1931 0x1d7c50b81150eb5 0xf140a8828f09e2 0x279c37085eb078e)) (q (w 0x157c47a859f041e 0x23bc44e88eb0a9e 0x211c3fd87a91052 0x28843f68c851002) (w 0xe241ac84350ff2 0x10b4474411587ea 0x23e447388dd022a 0x54603f8c87194e))))) (q (q (q (q (w 0x25d4642c59f1885 0x10f43fd8a030abe 0x42c2a783590412 0x329c2168968994f) (w 0x5444bc88e51206 0x2f620a8c07f190e 0x1ff44a38799029e 0x24e41fa8bcf0abe)) (q (w 0x24ea653c8ff0216 0x238449b8ca7085a 0x1fc64381511296 0x214c2af892c82a3) (w 0xfd45e787f91442 0x2482643c8df0712 0x23f44988c87085a 0x1fc0a8891f123a))) (q (q (w 0x54600f88a280ff 0x1ccc38087030d02 0x274c644842d8e5e 0x325c61883c49147) (w 0x17ac28e84dd089e 0x5e402f80610b3e 0x155c618c10b02fe 0x200442387fb1406)) (q (w 0x1e641c487f91442 0x8241fa8bcf0ffa 0x117c27a8518990f 0x16c0a2848d1606) (w 0x32a6239817f02f2 0x7442e4cab8aae 0x1c0c3408cad803e 0xa5c39787330e02)))) (q (q (q (w 0x2a6a14bcc87122a 0x1a04657c01f003a 0x1cbc39987010e06 0x32ce23984889963) (w 0x32c465ac749131d 0x21f214bc297131a 0x1c0c340801f003a 0x32de39787330e02)) (q (w 0x228c14b88f9148a 0x1e644238c30852f 0x1ff44008a211406 0x8245e787f90ff6) (w 0x2762451c3f50712 0x155c11e4c318abe 0x1fe1de807e847b 0x1fea65cc3590869))) (q (q (w 0xd6421a83e30fde 0x2ad403d830c9977 0x10d40c987fb039e 0x10ea65dc3591976) (w 0x152a65ec21506ca 0x3ec0e68a6d16be 0x155c23986351952 0x27544ed89df042a)) (q (w 0x280c3cc8853172a 0x1fe43fd87fd1442 0xef41c483f5197a 0x32a63748749131e) (w 0x1bc432e82631975 0xfd4522872f0e66 0x32ee47088e70712 0x32ea65fc2510765)))))) (q (q (q (q (q (w 0x7c41a4ca99952 0x1fe465e4cbb803a 0x1ef43974cc19442 0x33162af89da9987) (w 0x1fe45108cc790a6 0xe246618749197a 0x330a654cca907ea 0x330a654cca9148a)) (q (w 0x1fe03f8ca9196a 0x18d44e8823d1225 0x1fe45108b950dca 0x8f61fa83891972) (w 0x8f41ef8c8b121d 0x1fe45108c82847b 0x23fc4a28bcf194e 0x8f61fa8389047a))) (q (q (w 0x28845ca829b11ed 0x237408a8cb90ff2 0xe2411e88e111e6 0x321c4ea411587ea) (w 0x23ec11ec749122e 0x165a08ac1150e92 0x261c47383df0b52 0x45608a89051272)) (q (w 0x2d7c2398cc50a95 0x277c09981cd14da 0x330c3a4896513b6 0x1fe45108853172a) (w 0xfd41c483bd1972 0x74c01f83ba8b53 0x16a449a8c838266 0x16a464188e28b53)))) (q (q (q (w 0x16a464189508b53 0x5203fc07f022a 0x1ccc38087030d02 0x228c48641158e5e) (w 0x45414b45a9937a 0x1fc374854f0b52 0x343e482ec8b53 0x8f611e85a89147)) (q (w 0x23c414b8a450229 0x45211ec07f047a 0x8f44c28297196a 0x85421d423d80fe) (w 0x16a62778a8c852f 0x281a641c6350c45 0x1a2c27684730c6a 0x206431986b10d6e))) (q (q (w 0x19743fe87ff17c6 0x8541b287310876 0x27544ed89df033e 0xfd41c48853172a) (w 0xfd46604a078e92 0x4841da4a07940e 0xe246634c878732 0x10ec3fc8a2107ea)) (q (w 0xfd4503821506ca 0x32da503ccc30e92 0x321c43e4c8b822a 0x4cc0e94ca798fa) (w 0x238c6538ca9811e 0x1b543104a07940e 0x32c608a8cb0994f 0x8f45038985196a))))) (q (q (q (q (w 0xe5c010407f80fe 0x3d60e683b501ea 0x3d40908c7d0041 0x157c65540f59952) (w 0x2e544ec89dd0c6a 0x2884501879910a6 0x2f3c3fc87fb0ffa 0x3d448a82090216)) (q (w 0x274c1fa838911f2 0x8f62af86e481eb 0x27644ee8a078c6a 0x32ae4298b951953) (w 0x152c2a48737194d 0x5f402d84c68e6f 0x11cc4f08737028a 0x2e544ee89d90c6a))) (q (q (w 0x8542ab838910a6 0x28843fe879913a6 0x329e1fa8cb90ff2 0x16c04884f3091d) (w 0x59c0be81cb0142 0x11cc39b814514da 0x278410a85570c6a 0xa6c65380110266)) (q (w 0x1ff43cc89d3077a 0x214c5ca89dd13b2 0xe2465c87f91442 0x27642af88f907ea) (w 0x32e43fc8a2110a6 0x72e47c83f50712 0x24541ef85570b2d 0x258c07a894b0396)))) (q (q (q (w 0x1fc4e988f9131a 0x23c45228c8a80ff 0x72e1b2843481eb 0x10da1efc9f70ff6) (w 0x322e3fd8597842a 0xe0408883a913ee 0x1d244ea83f5194f 0xf7a07ac0f51986)) (q (w 0x4441d44cb787ea 0x1fec4fb8a48997b 0x2512663c8e11972 0x331c65b8cbd1492) (w 0x3d61c083f501ea 0x2c22658c9851961 0x24e41ac825f042a 0x239c0888cb51962))) (q (q (w 0x28e207ac0f5130e 0x263408883f507be 0x1fc07a89d311f2 0x45400f888a80ff) (w 0x1ccc340867f132e 0x21d207ac72f0e06 0xf7e00f801d002a 0x7c00e801510e5)) (q (w 0x32de64e8cc29117 0x32ea663c4fb0a2d 0x4542164cbb802a 0x1f41864115937a) (w 0x51c072407d86b6 0x17c16240e589f6 0x10b603f8cb686b7 0x5fc0bc80611789))))))))) (q (q (q (q (q (q (q (q (w 0x184109817e9993 0x33364d883aa9997 0x1baa657c015195d 0x33463158ccf8abe) (w 0x16241d982450db5 0x840d983970e12 0x74c0e781330242 0xdd4065894b1932)) (q (w 0x11342248b21082e 0x1ba446b89c9077a 0x32e4cf896313c2 0x2eb64428bad0a2d) (w 0x27dc64cc2670755 0x32ae65581110fc6 0xa54669c5ef0c31 0x18cc50389dd0dbe))) (q (q (w 0x332c3af880d08de 0x1f543ee8a25174a 0x4444e388d50756 0x335613385330aae) (w 0x20a45d28a3b1759 0x13dc2ab87d50fba 0x276464c8bad829e 0x32ac20083ff19aa)) (q (w 0x23e44e981110712 0xa543178cd287ff 0xffc4c64c998dbe 0x1d7c406847087ff) (w 0x327c1ff80ca9957 0x1fc21689d311f2 0x32e31a86ea80ff 0x6c5dc43ff8abe)))) (q (q (q (w 0xed41d98041050a 0x2ee65228ca2885b 0x206a64fc68b0d61 0x27fa669c58f0b36) (w 0x182a66ac1050232 0x1a7a66bc5ed08be 0x33663108625068e 0x259266dc3930765)) (q (w 0x290c5ec4cdd8e92 0xb0414683d5028a 0x10d43fe879917c6 0x337e66e839306ca) (w 0xb043b487ff0879 0xf44146821519c3 0xe4c1b28cdf07e6 0x4f266fc62b19ba))) (q (q (w 0x336a671c01b0026 0x1bac66f8ce584a2 0x2a2266fccdd0abe 0x18cc160828d17ce) (w 0x10d43fe8be311b6 0xd9466e87490726 0x8543198ce099cf 0x339c1f983d1051a)) (q (w 0xd9466f8cdd0726 0xac266eccdd19ca 0x337464a4cdf868a 0x167c28b4c959772) (w 0x21d266ec5570216 0x2b3c3584ce18242 0x1fc64a8c9c99cf 0xd1411f82b0992b))))) (q (q (q (q (w 0x20a43ca4ce987aa 0x155c5ec853b0f2b 0x280c66e4ceb89ee 0x1792677c7fb19db) (w 0x7443d4cf1908e 0x33ce4b8801f002a 0x7dc67ac0e702d1 0x182267bc3d107aa)) (q (w 0x256c4454cf984c6 0x33ee10a843c9117 0x32c42164cfd86ca 0x2412216c393116e) (w 0x2e9c0e74cff99ba 0x6c11f813d07aa 0x104343828509ae 0x336c1da87010e06))) (q (q (w 0x135e1c987330e5e 0x2e9e1318ae30c11 0x182264acc951985 0x33ea680c5ef0c5e) (w 0x340e51c89f70ff6 0x1f6a682c25f1611 0x1b141d54d078f66 0xd94681898e9a13)) (q (w 0x342e64e87490222 0x5ea686cb111471 0x32b2687c04d0096 0x13dc66e4cad802a) (w 0x344e31489c49a23 0x330a68ac6351339 0x265c1ef4d0b9a16 0x345e404877a87bf)))) (q (q (q (w 0x2f4e49b8bd312ed 0x262a688cd1113ad 0x346630486350bde 0x213a5dccd0b1771) (w 0x104622684490822 0x20c1728b710eed 0x3252685c30d0612 0x1fd42324bb99772)) (q (w 0x322408a84d68feb 0x54600a815089af 0x274264acaad074d 0x282c30485ef0c6a) (w 0x18ac33783a70fb6 0x257408a894504be 0x25741c18c890dce 0x2ee44c3897309ae))) (q (q (w 0x2841be44d780fe 0xa343114bb98156 0x322630482c10bda 0x145a51ac08d1469) (w 0x182268dc4f90b1e 0x340a68ec65f0be2 0x347e4cf8d0386ca 0x4444c689e10e9a)) (q (w 0x348647c89d312c6 0x5a2691c3831979 0x1ba43a1855f03f2 0xf5c1e880f10da6) (w 0x99c3198c45051a 0x2784209844b069a 0x347c1c188f90222 0x274c4b181111a42)))))) (q (q (q (q (q (w 0x112e4bc898d11f2 0x2e8c1468ce50581 0x2f8c2ab86330726 0xd9410a843d0ffa) (w 0x2e8e4cf83931486 0x339647c89e10e9a 0x1122161cbb10585 0x274c67289e10826)) (q (w 0x23e44e9844b1746 0x1fe03f84d712f2 0x112e65187491265 0x5400f801d1075) (w 0x112e225892a89af 0xeea5d1c66d1029 0x33960998bb18502 0x24c226bc92909ad))) (q (q (w 0x201203fc07f0896 0x112e68e860f08c2 0x1841b384f1018d 0x114c22a8a54818f) (w 0x1e3e3c781569a3f 0x79610181e502f1 0x34861b182110875 0x34961a983f70869)) (q (w 0x349e10183f9086d 0x34a6229844f0a31 0x34ae28b84bd0a31 0x34b626e84e10bd1) (w 0xcdc16086050d61 0x1b6a697c3550666 0x1472698c45b08ba 0x1ad225cc4b9096e)))) (q (q (q (w 0x1862699c4dd09c6 0xe244b54d358bea 0x1a3c40a4d379a3e 0x34e63ab875b0f02) (w 0x34ee090813310f9 0x34f61608029058d 0x5fa69fc20f086d 0x2a6a6a0c0610422)) (q (w 0x18226a1c1210266 0xd9449d4d4584ae 0xfcc3a04d4786ba 0x352e0a283d29a93) (w 0x5fa07ac0f51275 0x542103c061040e 0x740104151937a 0x35364e4801f002a))) (q (q (w 0x1d8427d81010a31 0x19b432f86051036 0x112c33688049a9f 0x10041e3444b9a3a) (w 0x354610184368803 0x1be437d8d2b1035 0x9a41644d538d86 0x11bc30c4d5580be)) (q (w 0xf1464b83c69aaf 0x94c14782c0992f 0x98602f82609ab3 0xf426adc68d0c29) (w 0x8446864d5d847e 0x22a449e8a8c9abf 0x34a45464d619282 0x17cc6a24d639a1e))))) (q (q (q (q (w 0x137427186ae9a8b 0x359e5c888b09acb 0x35a6229844f0a29 0xf8a6b5c39910f5) (w 0x104c1e941dd83ba 0x846108843c9adb 0x26dc5464d6f86c6 0xe245ca4d7191b2)) (q (w 0x1e0412a87569ae7 0x35de1cc887c9aeb 0x280c231826917a1 0xab43114bd1959a) (w 0xefc1634d798bf2 0x35f61c783e49af7 0x10061c4814b0801 0x181a5d5c3891755))) (q (q (w 0x75c1f14d7f8be2 0x360637b8a5683af 0x360e09981211105 0xc1a6c2c05f02f5) (w 0x75c21b425384a6 0xdd459041d787f2 0x33e26c3c449089a 0x5c41e44d898be2)) (q (w 0x4844314d8b851e 0x208428e4d8d9226 0xd945c44d8f9126 0x2a0438d4d918dee) (w 0x364e37b821506ca 0x2faa517c59d145d 0x18d44b04d958aae 0x18243638bea9b2f)))) (q (q (q (w 0x336c1da825101f6 0x9e46704d998726 0xe4c66d83b50082 0x208454e8d9899c3) (w 0x36662ce87171126 0x364a6cdc74d0dcd 0x13bc5474d938b3a 0x2a3e35b86b109e2)) (q (w 0x7fe0ca81ff0371 0x155c27882131521 0x367e2a98c429b3b 0xeda535c36514d5) (w 0x141c5814da18726 0x4cc43d4da382c6 0x4cc6c64da59206 0x321c41a4d8d9226))) (q (q (w 0x4444b24da791fe 0x1c5c44988210a2e 0x36a627b85530b3a 0x36ae339835d13f1) (w 0x19040d087a71035 0xf8c07083e107c6 0x36be5df817a9b5b 0x18943108347055d)) (q (w 0x36ce33c8cf89b63 0x36026daca3d15fd 0x363e08585ab1b1e 0x36841468251057d) (w 0x5fc0a280fb07aa 0x36426dbc39302fa 0x28f41d34d918cd6 0x36e633582670e32))))))) (q (q (q (q (q (q (w 0x36ee50588950e31 0x360a6decdb30cf2 0xe4c1da8cdb04f2 0xed413c8d429b7f) (w 0xed26a1c39319b6 0xdfc65e4dc18732 0x371653b86b09b87 0x1d026e3c74d131d)) (q (w 0x2a043904dc98d2e 0x1bcc37a881a9b97 0x1b542964dcd8e2e 0xe2c1c687569b9f) (w 0xd743378c009ba3 0x52450a4dd384c6 0xe7c22b4dd5829a 0xe4c1ea4dd7873a))) (q (q (w 0x36263338d889bb3 0x376e02f810702fd 0x59a6eecd9f1861 0x18ec4984ddf83d6) (w 0x5e40a78c309bc3 0x4fc1c989791863 0x82c0da80fb01d6 0x4fe413876d11f2)) (q (w 0x209c3b6820b1861 0x280c6ee4c318aae 0x8c46ea4de39082 0xd1430b82b10d22) (w 0x5141e983d5051a 0x28943b681791bb6 0x1b7440e8827027e 0x27744ec85ef1bba)))) (q (q (q (w 0x17ac27886350abe 0x18ac4e389b311aa 0x24c46f185570a1a 0x3ec105859f0c76) (w 0x279440a413f91f2 0x99c1d58d1d134a 0x33a453849e589de 0x258c1c98da119d3)) (q (w 0x5e46ed814513ca 0x208c3ef876d1416 0x157c4ec8ddd104e 0x4fc6f185eb0c6a) (w 0x26cc46a863b1262 0x42c315816f138e 0x4fe2cf820b0aae 0x167c0858c311bb9))) (q (q (w 0x11ba09fc13f12f2 0x81c0a7814b0f12 0x1db44f4861902f2 0x1b7c40e8827144a) (w 0x33c442f4207852a 0x151c23685c90c32 0xa5436f85ef0a92 0x13d436589d90fc2)) (q (w 0xa541038cdd1b3e 0x18d44ee85ef0dbe 0x271c46a863b1262 0x167c09f85570c56) (w 0x1792103c10b0416 0x2e944238179185e 0x1f8609f86e88f13 0x186430a829117d9))))) (q (q (q (q (w 0x1d5c12b844a8523 0x1184148846f1016 0x27fa148c5ef08c6 0x9a412b866d0cbe) (w 0x2154148860b0c0e 0x13dc4ec878910be 0x13d435e84f909f6 0x155c4e389b311aa)) (q (w 0x1a8c30b42918bde 0x17bc30586070576 0x151c1468c3693cb 0x122423684750c32) (w 0x16c2f789e508be 0x2cbc03f49e589da 0x1d342a382290db2 0x279436e89e113b2))) (q (q (w 0x170c0b788d70fc2 0x289415b850d036a 0x5fc4118a0b103a 0x1db40bc81450bd6) (w 0x210c2f285c9104e 0x42c1488cdd1042 0x277410585570b3e 0x4fc10389790c6a)) (q (w 0x1e0209fcde10c56 0x6f40ef80850ef2 0x2c6c1d542078372 0x1f861328d748523) (w 0xf424f2c39b163d 0x10409e4b1b8726 0x2fb613d8aa6963f 0xfaa17ec24705f9)))) (q (q (q (w 0x318a618c3a30352 0x30c40108c378742 0xa4015829098c7 0x35d613883aa8523) (w 0x280c1d58037175d 0xa440bf879713ee 0xcfc17e4291821a 0x10f40148c8e85fb)) (q (w 0x1d02647c10d1612 0x29826eec345068e 0x338449d4de18ab6 0x10dc5568d2299c3) (w 0x16ac5728d809bc7 0x20643ff4ae58216 0x302610a8c089bcb 0x50a6f3c1fd0321))) (q (q (w 0x50e0c7818d043e 0x44421b8a0517d5 0x10da6f4c2150aae 0x37b61fe8deb840a) (w 0x25e26f7c78d1125 0x32ba6f8c9670dee 0x15942964df38b6e 0x2f965f2843c9beb)) (q (w 0x1ba250cca19058d 0x32c4c54df78e92 0x9fc13b8a9a9bf3 0x37f62b286e89bf7) (w 0x1d026ffccdf14e1 0x1d243734e018e92 0x2e54511843a9c07 0x381e10581789c0b)))))) (q (q (q (q (q (w 0x37ca704c6ff0db5 0x261a6f9c9850b62 0xe5c4f54e0b95ea 0x383e4f48bc49c1b) (w 0x384629d879502f1 0x1cb439987011be5 0x32c433f8df29c27 0x37943584df39c26)) (q (w 0x385e3808cae9c2b 0x5e270cca550fa9 0x386e1048517177e 0x262a68cc62b1a31) (w 0x2b8c28a4e1d8c6a 0x387e1ac8c9295c7 0x1a72710c9f71979 0x388e3a1873f0692))) (q (q (w 0x2dd2712c5b5195d 0x20aa713c111175a 0x38ae29c8e299406 0x1f62716c4f70a2e) (w 0x2cf44a84e2f8e9e 0x1132718c0fb0222 0x385a719c22306ee 0x1ccc39685b50b7a)) (q (w 0x18ec48f4733930a 0x99c1d989509c2f 0x1a7271ac60904a2 0x15ac5874e37882a) (w 0x1ccc444813c9c73 0x282c71a865d0e5a 0x16340208d9f1046 0x10b459e8cdb0726)))) (q (q (q (w 0x239c4c4862b1c62 0x262c2f782b7130e 0x1d3c7178e390c6a 0x15f4657442d95e6) (w 0x2d1c39f867f0d02 0x2614345898f033e 0xdfc52147339962 0x1fac50183c91b3e)) (q (w 0x1ccc30b886110b6 0x374c49c8cb10b1a 0x10b44b38295029e 0x1b744c388e70c56) (w 0x18d44c585ef1312 0x2bcc3a78e2f1c72 0x1cce0cf872c885b 0x208c5058d190cba))) (q (q (w 0x328a444caf30e9e 0x4444448d9f0b1a 0x1d3c216895104ce 0x38e44738e2f1312) (w 0x10b65798e17130e 0x2c3a444c8590c29 0x10b62168d198aca 0x21da717cbc911cd)) (q (w 0x336c4a84e31950e 0x38d6304825104ce 0xfcc14b87fb159a 0x1a2c4c787bd0e82) (w 0x262c2f78e310d62 0x25f41b282150c6a 0x38be3738e2f085a 0x384c396819f130d))))) (q (q (q (q (w 0x145a709ce2f0cba 0x18ac3734e2f9406 0x32c449c4e139c26 0xb0456b89ec9c77) (w 0x11b414684f711ce 0x188431189890ad6 0x262c31a8a070dca 0x193c49c82631ba6)) (q (w 0x259c1b2864d0cfe 0x18cc216897d1c26 0x1a1c2698ca295af 0x3892651c73315ae) (w 0x328c4c28cb10d02 0x2f6256bc73315ae 0x53c0858cdd177e 0x262427b8a9911ce))) (q (q (w 0x388c4c74a99847a 0x32bc2be8a990c6a 0x32c433f86810e4e 0x1ccc56b89051946) (w 0x25f47098967130a 0x159414d442d885a 0x24e46e9898b0e4f 0x259c21689871be6)) (q (w 0xe04520442d9c26 0x2a6633786b09483 0x10f456bcaad0751 0x1b9a651c20f022e) (w 0x2eb465e4cb18c6e 0x1b9a5d6c3810222 0x10b448f8df38c76 0x384e11f8db0885b)))) (q (q (q (w 0x388e36586bd192d 0x1832680c2671a01 0x13c42d44e258d8e 0x2dde2348b768b53) (w 0x239a71ec4690a51 0x37840af89870aae 0x14aa71fc54f0a96 0xec0c64e418b62)) (q (w 0x1b6a01dc12f0a5a 0x4a41da4e438bee 0x391e40184349c8b 0x2e8a724c4ff0a51) (w 0x13dc29c4ba38cbe 0x29ee53d85149c97 0x261a726c3690879 0x32d42164e4f8aca))) (q (q (w 0x1dfc3bb8082885b 0x39462af8474996b 0x307c36c81fb02c9 0x17a260fc54b0a92) (w 0x39c0b34a7f94fe 0x394e2a4854503f2 0xeb428d86050e3d 0x29543ef881d111a)) (q (w 0x371c3744e558f62 0xf4a72cc5631caf 0x15ac72b4c5f98be 0x39763a686e89cb7) (w 0x15ac72bce5712f9 0x2a3c0f184389cbf 0x17742ef86c30a76 0x1c8438c85d90ade)))))))) (q (q (q (q (q (q (q (w 0x25fc4c187fd1126 0x20a435b86dd116a 0x17bc71a884d153a 0x117c303456f86ca) (w 0x39860988bf48bbb 0x49409c8ac51535 0x398e128845f17ea 0x1c5a732c5cd1701)) (q (w 0x224c1e48e678d8a 0x39a640e88211442 0xe5c1cc82811535 0x2fac07d83b50776) (w 0x24e471389511cd2 0x167414a8dd3029e 0x39a627b866b0dba 0x1824735c7cd0e41))) (q (q (w 0x1c6a736cda104a2 0xf42737c52b0b1a 0x260436d824b0e76 0x119c6eb8a9b1c7e) (w 0x1bac021812308ee 0x241427f852b0a52 0x155c2d28989130e 0x261445b87510aaa)) (q (w 0x16342a7842d131a 0x17bc71a44779b8e 0x18d448f898b1303 0x224c54e862b0c76) (w 0x10b44c684770e42 0x2634335854f0dd6 0x397c4734477885a 0x2a7471a4dd788ee)))) (q (q (q (w 0x19ac2f787211126 0x18ec31a891f1316 0x18ac216898d0b3a 0xe7c1ce8a9a9c7f) (w 0x151c01d873b07a6 0x1fd201dc15f09fe 0x12f401b86f30dea 0x181c30487190e42)) (q (w 0x15bc4378acd1456 0x247c4c5866b0bde 0xec4c4863b0c6a 0x1bac3158e3f130e) (w 0x153c4bf89830ea2 0x375c217847711ce 0x15ba23bc42d131a 0x247c335871914ee))) (q (q (w 0x10b44c68e5f0c76 0x14e23fac6eb0c56 0x350c482482d905a 0x99c49c85a512a2) (w 0x28ac3048db30e42 0x19ac2b7886f159a 0x1d344be863b123e 0x26343fa86c1131e)) (q (w 0x2624375862b085a 0xf4a3fac6eb1c3a 0x1c8c2a586d90e76 0xd946e5454b82be) (w 0x261c2ce891f0e77 0x18ec216898d0cd6 0x152c240818f03fa 0x57c21687510076))))) (q (q (q (q (w 0x1bac3fa8e5912fa 0x1634294403b8ad6 0x2b3433589808feb 0x247c1b2843d0ff6) (w 0x85431a898b0c76 0x263401d88e70c56 0x2b024c0cccf085a 0x38bc4204dd78abe)) (q (w 0x371e6e3897c9c5f 0x1c824c0c9891302 0x16743fd8e3f9456 0x261c21c89390ce6) (w 0xfcc1a6827b042a 0xf4416b82d50aca 0x22041538ac108fe 0x10b44c688b708ea))) (q (q (w 0xd242144e598726 0x18dc3134e5f8e72 0x182451884389ce3 0x19e41b0862d042a) (w 0x262c2f7842d131a 0x9ec49c8e5f1ce2 0x39c1f98da104a2 0x22dc54483d102c2)) (q (w 0x14cc72c8393085e 0x22de01d88e71302 0x292a72cc62d0c11 0x4d454d4e738416) (w 0x15942954e758246 0xf5273cc5031cef 0xb5a45bc393116e 0x1f7c6e14e7b80b6)))) (q (q (q (w 0x2fac1f9882707a2 0x370e27b81111bd2 0x263445b89511c9e 0xec4738477085a) (w 0x371c31d86eb1302 0x10dc61e817c916f 0x15ba61ec8030eda 0x262c1b2866b1c62)) (q (w 0x10b44c682150c6a 0x247c4c0803b11ce 0x15be6e3862b116e 0x366c4be82150e75) (w 0x247c01d88e7131e 0x2bd44c3859d116e 0x1cee216898d0ade 0x1fec6a18a0319fd))) (q (q (w 0xd946e1843d12a2 0xec4738477042a 0x261c27b88b7123e 0x24e44c0856f15ea) (w 0x10b44c6873b0ce6 0x29f438d456f9b8e 0x13dc0888bea8e77 0x8c431e89fe916f)) (q (w 0x11a42338a9b195e 0x261445a897f1306 0x29f62ce8bf68c7b 0x31c41d44cff89ee) (w 0x1a9c6a24c71875e 0x2a6a353c5e90d46 0x14c429584690a06 0x16342d289051cea)))))) (q (q (q (q (q (w 0x372c35185ea9a87 0x2fac4c385651a86 0x34e411886a70a6a 0x263445a897f1306) (w 0x1fec5668a03085a 0xd9421e8801108e 0x1a9e33586b08a6b 0x18cc69cc42d131a)) (q (w 0x17c0a681490a6a 0x20646a0817f02f2 0x10f43fe87ff0f32 0x1d344be8365042a) (w 0xec4738477131e 0xd5c73245359302 0x10dc21e85e51b87 0xef445a8983042a))) (q (q (w 0x260401d88e708ee 0x210c6ce8dc71bd3 0x2fac41388211006 0x10b44c684f70b3a) (w 0x260401d88e708ee 0x350e2b28d429c63 0x393e216898d0bca 0x370e21b8dc30879)) (q (w 0x2a34732c6f30e31 0x399273ac35716ca 0x2bdc4c34e658cc2 0x14d629a891f1c62) (w 0x2632718c74d12f9 0x38c273ec42d0e42 0x211c2f5898f042a 0x19c42778e7d112e)))) (q (q (q (w 0x11dc216898d0b42 0x37a2718c03b11ce 0x200c423843d06d2 0x239c10a8899112e) (w 0x206469c4de98076 0x1a8c3568dc30ffe 0x17ac2f284f10d56 0x11dc1de88b51306)) (q (w 0xec47382151302 0x10b44c68de90e42 0x370c0a6853a8d47 0x200c21e836916ca) (w 0x1a8c41f884b1052 0x1c8435c86c30dea 0x25fc4c18de90e36 0x260423b83bd116a))) (q (q (w 0x854216898d1c62 0x247a0a6c03b11ce 0x10f41b286a395ee 0x261c01d88e7042a) (w 0x10b44c6814d0b3a 0xa7c2e68e4e8d57 0xd941b4891f1cea 0x11dc45a897f1306)) (q (w 0x854718856f1302 0x261c2c8803b11ce 0x10b44c6814d0b3a 0x200442387fb1456) (w 0x140431e4d398d56 0x14c42958d3d01fe 0x36842b2863112a2 0xab411f891f1316))))) (q (q (q (q (w 0x11dc727801b053e 0x239c10a856f051a 0x16744c3858d0076 0x5342c8853501f6) (w 0x2f8c718842d131a 0x1aac40088470ffa 0x1a4435a463d9a72 0xab46a14dc38c62)) (q (w 0x16744c38dc31316 0x261c351842d131a 0x350e216898d0b3a 0xb44a8825f010d) (w 0x18406382bf1b6e 0x350c5468af7123e 0x34e431e85cd0bb2 0x20647328b710eee))) (q (q (w 0x2004515879917c6 0x1aac3fd87fd0ffe 0x11dc45a897f1306 0x8542b7828d1302) (w 0x14d42d2803b11ce 0x16744c38e310b22 0x371c216898d029a 0x18cc13382c08077)) (q (w 0x183c5ad8dba810f 0xec37440c784ce 0x32f43618c14829b 0x11de0888b4d0e36) (w 0x224c3ef88211645 0x11de08884771132 0x239c45b859d1049 0x19ac2af856b1312)))) (q (q (q (w 0x5342a7842d131a 0x14d63398720829b 0x317a2b7c9f10e41 0x2c1a31ec1eb03de) (w 0x37f2355c6d303f2 0x26060a689870076 0x27c6335826716d9 0x2b345b6cc69074d)) (q (w 0x99c43c87bb13ee 0x3fc1d44c158cd6 0x1e043af8757134a 0xe9c08689a498bf) (w 0x16342954d39875e 0xec6f94d4381f6 0x370e01d8bc89b6f 0x371e216866b1319))) (q (q (w 0x38d26f4c6c10c0d 0x3ec6cf88231416 0x26242ce85ef1cda 0x18d42af89871316) (w 0x370c4738dc70aca 0x10b44c68db7123e 0x2544373862b0dd2 0x2a3201dc03b1302)) (q (w 0x178a4c0c5cd0b96 0x7f40c3482d905a 0x370e3a68a289b6f 0x38c61b182170879) (w 0x37b41fd82171519 0x200c71ac435087a 0x21dc2c885a10de6 0x393e35b856f13f2))))))) (q (q (q (q (q (q (w 0xae61e282b9074d 0x1c6426185911029 0x1bd438d44c38e36 0x239a73fc5911cfb) (w 0x28ac38c4e819586 0x396e72d88e69d07 0x38d4742c5910e41 0x215c54e88031126)) (q (w 0x1c8451587ba9d0f 0x261c02d859d058e 0x181c22f8e630912 0x1864346846d1d0e) (w 0x17bc14a856b0c2e 0x254472784ef09da 0xd944738c0104ce 0x3a0448f8e5b12fa))) (q (q (w 0x10b44c6803b12ce 0x398e4c1897f116a 0x28ac21e85df0e41 0x398c430885b1006) (w 0x18ac31a898b1c9e 0x259c45a897f1306 0x3a0448f83650076 0x396c4be842d131a)) (q (w 0x398e1338c009cb7 0x2ae2740c12b0a61 0x396e6e388e71cb6 0x15ac72d86df1bf1) (w 0x37e601d896711ce 0x1f7c3f582b90869 0x37e215cc3811006 0x263433583651712)))) (q (q (q (w 0x8547024e5b885a 0x259c6fc8e5b0d8a 0x2a32743c3650076 0x1bcc37a8061096e) (w 0x396c16386070d6e 0x260c3b48a0b1032 0x18ac6fc88b512fe 0x26343358365052a)) (q (w 0xff41fd85ef085a 0x396e01d89671d0e 0x202c163846f1831 0x53c5e2875700c2) (w 0x306614a86df028e 0xf24744c6c50e31 0x396c3f388951832 0x9a412b8e8707f6))) (q (q (w 0x260c33585ef1802 0x10b44c688b512fe 0xa5436f862b1bf2 0x30661b2803b12ce) (w 0x5f272dcdd10791 0x35ee3b687c31af6 0x1d5a60ccc191c39 0x175a70ec101021e)) (q (w 0x7e42958e878afa 0x156c6f08a791ca6 0x37443c04e8b89fe 0x10ec6aa82031d1b) (w 0x21dc40187c31a42 0x19ac31983650d62 0xa4c4c586270d16 0x214c1e5828d052a))))) (q (q (q (q (w 0x263445a897f1306 0x53c3708c19085a 0x330401d89671bf2 0x16742f24cc19bf2) (w 0x30646674d218aae 0x3482660ccc11312 0x306457a4e8f842a 0x1e246cf89889d23)) (q (w 0xa5c3fd88011406 0x263410a85570b3a 0x3a444c38df9085a 0x3a4c27a8d949d27) (w 0x3a444c3842d131a 0x37e414b87fb1406 0xa5431882c69d27 0x11cc248898b00b6))) (q (q (w 0x27b428a898908be 0x13b4749810f1c46 0x2f8c4238d9d1522 0x200451088291406) (w 0xa5c3fc87fb0ffa 0x25fc4c182150b3a 0xec4b3842d131a 0x33042368c191bf2)) (q (w 0x155c1b28e91130e 0x3a4e74889871bf2 0x20a44c484f713d9 0xa5c74987f90abe) (w 0x37e401d896706ca 0x3a444c38cc108da 0x17c5e08d94852f 0x1b2c1c58dd11c3a)))) (q (q (q (w 0x19ac6e649ed8aae 0x28ac3b18bc189de 0x1fa442385eb0fc6 0x367410a85570b3a) (w 0x25fc4c187e9108e 0xfec216898d116a 0xec4b3829707fa 0x1cdc5034cc19bf2)) (q (w 0x262c4c4855f08e6 0x5f43188145029e 0x3674425876d1af6 0x10b44c6836300c2) (w 0xa5c4c78557042a 0x37e401d8c1912ce 0x3a4623987369b9b 0x17d46bd88610c31))) (q (q (w 0x3874748898b0c62 0x5f40bf8145077e 0xec4b388b512fe 0x17aa6bdc55f1bf2) (w 0x1e6451588431782 0x16742ab82150f2e 0x362e6c58e1c9783 0x3a444c586311a69)) (q (w 0x326c0a283bf144a 0x17c6c58bd91992 0x1bb45e08d7b00b6 0x155c4c4846f0abe) (w 0x1e044f68cc10b3a 0x37e460c898f042a 0x203c4bf842d131a 0xff41fd8dcd0ec6)))))) (q (q (q (q (w 0x260c01d8967052e 0x367a64dc365116a 0x11c470e85c71c52 0x53c1e48295051e) (w 0x33042ce85571936 0x37e410a878113da 0x203c4bf842d131a 0xff41fd8dcd0ec6)) (q (w 0x260c01d8967052e 0x29ec54849ed916a 0x123c24684ed08be 0x11cc5e0817d00b6) (w 0xf044c4898b0abe 0x27b435e86e10dbe 0x155c2ce8dcd0ec6 0x263445a897f1306))) (q (q (w 0x8541fe83fb085a 0xec60c8967052e 0xe6454d42979bf2 0xa5c70543c1872e) (w 0x11b42a442979832 0x28941e48619028a 0xa5c72b448f9442 0x157c734898893db)) (q (w 0x27b42a78565130e 0x263401d89671bf2 0x350c38d49ed885a 0x7e40b34a7b8752) (w 0x2f0615d817a9523 0x3066149828f1429 0xa5c4be8d9b131d 0x1adc40c879a852f)))) (q (q (w 0x1e6e109836702fa 0x326e2c885a11009 0x27b44c58635052d 0x2d92351c6a3052f) (w 0x2d961b489ed8ce2 0x385a660c76d02f9 0x1a8c4c34d43852e 0x44452f8cbc9af7)) (w 0x297e2a9814f0702 0xeec1da83991bf5 0x362e14b891f01f6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,14942159955973048942596),(10,1053962173398220933),(14,1053962173398220947),(15,1053962173398220963),(16,1134996176338190460),(29,12483747898),(49,1188963496839159812),(50,1188972292932182020),(60,756688309946753156),(62,90673421170501635002310673),(63,66498742336053757865033852),(67,1333094629981364262),(78,14942214005766452543494),(99,4612172464366312398889),(101,1892568),(114,1022564164152757960321387364371),(122,9445872497404179644460),(138,9445872497405522714708),(159,9298208420038216753177),(161,4381525415372725074774249677324420),(166,837770141709582389),(168,1053962173800874068),(170,10256777031044749778962),(171,10256777044239291965458),(178,968378385771675807),(179,819742003801809042),(180,963857191877664914),(181,963870386419859607),(182,963870386419851410),(207,16980598869),(214,8154447271713762754692),(229,175926223028265),(235,96725650673923516201844767),(238,94905178124557991190716439),(242,84628312650750550461325332),(255,85837127659277656353087508),(259,25942680003083386629978382538154258800297690316804),(264,1441187618107891729),(276,105563922071704),(279,127008022773910),(286,17181769943),(297,90671207561213339947524108),(304,89464347790447414392070149),(321,98967590600869),(325,1058452027855003802),(328,217903139613398485610763853829),(331,12482723881),(333,17181761752),(338,9408884439714182324393),(343,819750800968704162),(344,1035923583082487970),(345,1035927981128999074),(346,1035927981531660455),(348,130870573697653067947089961),(353,107900466539568310081847304),(382,128654404575399),(393,71636086715060426458071173),(429,89464347758918368374235141),(480,837769048506794042),(487,104465887019143),(495,1053962173263904832),(499,104466155389082),(502,14794640053176776130566),(511,1892567),(512,11437512782895235981337),(517,7600927858112328761478),(519,7600927858112060326022),(520,77378853383189980524052614),(534,16980066362),(549,973128469113582736099789783076),(555,887298196832829572),(556,109412279795844),(557,950348591616016516),(558,1022406185653944452),(562,1459212463857246212),(565,116561924366468),(567,21878194247),(568,21878325319),(570,126458200121478),(571,4612100397977322299417),(579,117110136520861),(583,562182363670514569638821320455558934183974),(591,14942340130748496445506),(593,923326993851793540),(598,986377388634980484),(599,1058434982672908420),(601,128657491853447),(604,12544182333624384331796),(609,119697676230361338299924546),(611,8560262144282265190532),(619,1053962173263708200),(633,14027423888),(645,981902380739747986),(663,544758000333823975430472908932),(666,208915598639149),(677,77682892722613246647263385),(695,4612172464367923232816),(700,13577290084189959725097),(701,130568489947322884614144026),(715,175926223028249),(721,1585315452513681437),(724,262470492148165804433898455046),(737,138553297895580),(739,103367511405016791560798230),(743,1576312102422495262),(746,122610177982622),(747,139652943790238),(750,1603389776487841890),(766,128658297348258),(767,309516747518707225805130735666),(768,3121467),(769,37783433399989785114329138),(798,9445881488110156783775),(799,1603342497420738628),(805,124826092376219787239112746),(810,1076489518726135986),(841,1648378493627318318),(842,9408897951063156211910),(845,139654017663206),(846,131407344877742),(847,139654017663150),(848,139654017630382),(849,14295711802),(851,1657393389731905584),(853,1148555908655538335),(870,15643388478538002350130),(887,17181638825),(894,14757953772948514619450),(913,7969961829224420925593),(914,11843273600171703156777),(915,17181761749),(917,1153061709319864540),(921,140754468831317),(923,636378257774015594384877731990),(925,4612235509265148346400),(937,14351864145614343290884),(938,15237402452140222726169),(939,14499438098204019703812),(940,1825580282690812405835944039596036),(941,14647012050793696116740),(942,14794766178158820032578),(943,14610172612439680614406),(944,15089733908562725355524),(945,15089787958356128956422),(946,1607814207385141268),(947,16980598937),(948,3481897),(949,10367538570177045381128),(950,3547417),(951,117110136520857),(954,3252489),(956,3219725),(958,3350797),(959,14351918195407746891782),(960,14462598659850004201478),(961,94912114086816707875545129),(962,193137991266184144307630505990),(963,130568490019389275818967082),(964,8701688575051048747328949752897556),(965,15385134061506068627506),(966,15532708014095745040434),(967,1744450650320982405170890815881220),(968,3252503),(970,2810137),(972,3449113),(973,2190757755321871460118447622594568),(974,3121433),(975,25502392442),(976,3219739),(977,1058450378587521194),(979,3350811),(980,3416349),(982,3514653),(983,3547421),(984,15938536383717355175986),(985,3481959),(987,17181614185),(990,2072827),(991,2531625),(993,3547433),(994,3186987),(995,3219755),(998,3121509),(1000,3481901),(1001,3547437),(1003,37782068048160265940967432),(1004,2097367),(1007,3547445),(1008,12961311729172319095035640455412973574),(1010,3449143),(1013,3547447),(1014,3383611),(1015,3416379),(1018,972894631594852445),(1019,89070240825351),(1025,3547457),(1026,14499618272979467206722),(1028,3252549),(1030,3252551),(1032,1607853794636169308),(1033,113810326306948),(1034,14610298737421724516418),(1035,855784546461098147),(1036,3481969),(1037,15053020595190753755202),(1039,1387138925356941332),(1040,3449173),(1042,187475122028636),(1044,3383639),(1046,292182262422707962825824403526),(1048,3514711),(1050,774708206148550700),(1053,756693807639068712),(1059,3514721),(1060,139648849559684),(1063,7600927850414807957638),(1064,7969961814377993765000),(1065,11437373172956055093273),(1068,3023207),(1070,729668911339962396),(1073,1035916984536039526),(1074,963859390498111574),(1076,9445881514501053358267),(1081,810737003167514676),(1082,864780198695960640),(1084,1333094629981364232),(1085,819744202422255670),(1086,729666712316706840),(1087,141303285129407),(1088,1049456374277546118),(1089,954852191243370580),(1090,12617996332616766644249),(1091,4612172439626294001684),(1092,111527760786504077349240902),(1093,1053962173263806516),(1095,3121505),(1096,20771398479256600583629474769317969924),(1101,463041867043928677747883294852),(1105,2150098839976533167854894152990724),(1109,65894279507321682803384404),(1115,102763306749626508907028505),(1118,11437512784544503603238),(1120,11437512784544503603222),(1125,1126002722589663386),(1142,510089633756239082487679156358),(1156,510089633756252594936701231238),(1170,1148524020402372762),(1183,62870636635070970534658181),(1195,1148522371134931114),(1206,140200283398314),(1216,2150170652891555898194181360844806),(1225,842273747042033821),(1234,14647012061241271173124),(1236,986391134744920196),(1238,1148520721598988442),(1240,2548021),(1242,4353710854812477866004),(1244,65894058146394448495747219),(1265,175926223028269),(1266,106115422937238),(1267,103374594954741094686318623),(1268,13208337187768711438383),(1269,529893651738192215139593371782),(1270,20771398439638892106312108963507863558),(1271,7261870196599025378302320429162537),(1272,13134644787616139354153),(1273,837765198806908986),(1274,99517749108905),(1275,3416373),(1276,4612235516962534981680),(1277,208915598770235),(1278,3449141),(1279,2150158270771006118228631549427716),(1280,864796144299327633),(1281,3416405),(1282,2793793),(1283,17181761751),(1284,169328482099220),(1285,3481957),(1286,2924853),(1287,1391671665465507876),(1288,25942680000359466078481550488527759928556655788036),(1289,25943270991886960299943602440687693649087540805636),(1290,1582191371073917402547305542893572),(1291,25942680003081725013854013281011702741382419578886),(1292,11843278096073809510408),(1293,128658297348261),(1294,94569275629715),(1295,539804124335263322077496975523),(1296,3383607),(1297,2629943),(1298,3383655),(1299,2941285),(1300,17181614233),(1301,3416445),(1302,3121473),(1303,4612235504315533869081),(1304,2924865),(1305,209461327675424),(1306,584378428267149782079415623825),(1307,7674638256168252833801),(1308,169328750534676),(1309,3514709),(1310,3121461),(1311,37783433354950488090910740),(1312,169328482099241),(1313,12148162581),(1314,141304223957016),(1315,169328347856941),(1316,1387137825644060713),(1317,12987070829527897997341),(1318,8707655931444088512657),(1319,886458763938104537794700689430),(1320,959366238378950813),(1321,23575750763100529028571140),(1322,15237560108916392214578),(1323,1711436586065502237),(1324,990910679572750483),(1325,2793781),(1326,2531609),(1327,3210116305033915211784),(1328,999917878962200774),(1329,238047824592916),(1330,1126024166355148978),(1331,628943666177834440581872787625),(1332,1139548160517644445),(1333,1441187617638162457),(1334,100065961246871),(1335,1139534964633067698),(1336,104465887043734),(1337,12986931214640713572381),(1338,14295670931),(1339,3121521),(1340,972895731307823254),(1341,7708078285741688073339318464585778),(1342,4612235505966143651860),(1343,1445707163338670112),(1344,209461327560736),(1345,140754603188460),(1346,1153060609606721693),(1347,238048629882912),(1348,64684283659445641881469062),(1349,1135036313546358940),(1350,2150158270771006118235229424582662),(1351,61146678563865985865960335282060640262),(1352,1004402782663532690),(1353,17181630677),(1354,1004422574141300882),(1355,2548009),(1356,1657385142991585325),(1357,837758600931737658),(1358,3449189),(1359,7859114700806403817619),(1360,954858789118541908),(1361,139103791751321),(1362,2629917),(1363,12550840484),(1364,92919873962120),(1365,959350843336974472),(1366,2629941),(1367,12147957907),(1368,87971199107208),(1369,7859128224799693914259),(1370,3416365),(1371,2629933),(1372,1900697),(1373,10478313601414578995212),(1374,1126026914529951907),(1375,990912329042010260),(1376,1769641),(1377,1384601),(1378,12148048035),(1379,84122707067016),(1380,510087820219931203805260226694),(1381,99517749076131),(1382,3416421),(1383,3023205),(1384,7600927850414539522182),(1385,3121453),(1386,127557846032520),(1387,176475173437460),(1388,62266432020213634618753158),(1389,927846538478362758),(1390,7969961814378463568008),(1391,869295345141858454),(1392,869295345141883030),(1393,13171389648178554486852),(1394,37782178872765186853543961),(1395,1391669466039353380),(1396,31435687178092720689545236),(1397,70125667458938719213518980),(1398,70125667260751747770007684),(1399,9445881521099196866743),(1400,510088726914313931375076687930),(1401,16980443329),(1402,1900757),(1403,1745065),(1404,309521886043754414385807376404),(1405,37783433354926297895436300),(1406,208915598639187),(1407,208915598639163),(1408,208915598884909),(1409,1040450275608510614),(1410,9408965507256858501290),(1411,1148518522240098454),(1412,2398315446753187594260),(1413,99517749108899),(1414,99517413482644),(1415,16980312257),(1416,169878908960800),(1417,1535756613347213332),(1418,8707705472689861066915),(1419,959353042561581192),(1420,140204712984792),(1421,104465887043750),(1422,510088726914318432774606946438),(1423,7822162666963474751634),(1424,9408767325230800699526),(1425,102770058275972434868215828),(1426,1441256888481480736),(1427,841892317396766186440424194068),(1428,6085460710890110692861538700902412),(1429,7859033637662579933320),(1430,17181253785),(1431,1148520721599053974),(1432,62266210636771150550663302),(1433,102816619421846),(1434,16845856892),(1435,9224214307853240131738),(1436,9408767324131020636294),(1437,1535832480656261152),(1438,12282405012),(1439,140204713132252),(1440,1126002723462176941),(1441,11585104753182225391642),(1442,16980123817),(1443,140204713017537),(1444,9224214310602354712733),(1445,619032286222306828269533659270),(1446,208915598639155),(1447,941357886042505367),(1448,3121493),(1449,37782326356633139330547744),(1450,1076487866035806344),(1451,196266382737444),(1452,3837364157482021568548),(1453,553999933335052324),(1454,103367511432038939215175702),(1455,17047478427),(1456,9372072020758840697010),(1457,169882936098924),(1458,2535571098588731946571302363709446),(1459,6494033130150792765585),(1460,1657384043480096785),(1461,117659959255191),(1462,13135468948547038519332),(1463,169328750534692),(1464,14352044320389790793794),(1465,1076457628526428294),(1466,1387138925356982292),(1467,972894631594500229),(1468,3121463),(1469,1139531116543770772),(1470,7600855791170697281670),(1471,1004400035360940166),(1472,193137688850243785514731831302),(1473,121506639339669),(1474,1387155418031357977),(1475,32039854998548796428886020),(1476,4612235516959917473817),(1477,57430876315712655801376914),(1478,10920936392637465042980),(1479,14021128846213328470052),(1480,1396180759362289671),(1481,4612172442925231693872),(1482,11437445230550093021225),(1483,968374537145335961),(1484,1387141124380270633),(1485,11400650846886532186148),(1486,2629913),(1487,217897094246408121622296969236),(1488,472919693773339706811528429588),(1489,1783485381862867010),(1490,3514649),(1491,12581165904210851897385),(1492,128655344099495),(1493,11437512782895236112425),(1494,391859900516835353),(1495,102761941677051505598177305),(1496,99517413359749),(1497,968378385771675801),(1498,139104060408001),(1499,175926222913565),(1500,105564995911839),(1501,2398315442904896897044),(1502,17181630617),(1503,2793753),(1504,693273019880653150557646798868),(1505,175926222856224),(1506,1582191373794443236556237485244420),(1507,175926222888992),(1508,2097305),(1509,17181950038),(1510,169328482099236),(1511,1441187619047448601),(1512,126034354013955922254266373),(1513,107602884267725600103776292),(1514,1040435979809603753),(1515,15571017881),(1516,10330559522981481201684),(1517,968374537145335955),(1518,12544339963460102823956),(1519,11843201542577665228825),(1520,1445706063827042336),(1521,3449129),(1522,31434469602905265302405128),(1523,824258249557852307),(1524,26296534919090384597680153),(1525,12544348968460132958228),(1526,102816485318825),(1527,108864805871769),(1528,1715930838636183588),(1529,4612172464367922995236),(1530,7969952814327443783828),(1531,37783433282890696774795284),(1532,9335025395928627650708),(1533,11437512780696078565398),(1534,139104999932013),(1535,26598323611591230288461832),(1536,3984960620922673635364),(1537,26598766324441800062976008),(1538,139654889930944),(1539,102816485245076),(1540,3136239255646816641032),(1541,26296534932601183614009369),(1542,16020111928430140967780360),(1543,8006589573104699326596),(1544,208915598884893),(1545,208915598368797),(1546,4612154421928914133000),(1547,27808540860944495759736852),(1548,12961311734122568021084135179107221508),(1549,139652339515511),(1550,139653413257335),(1551,76774759507355977991512214),(1552,114362364010649),(1553,1585355585695187024),(1554,8117346601489669456017),(1555,1387141124380196884),(1556,68311208692245968312369315),(1557,6899875012220888047756),(1558,131403183644834),(1559,972895731105652759),(1560,1126004372997906579),(1561,114860497212360430954651716),(1562,9408767324130752200838),(1563,1126004372998037667),(1564,1387138925357015081),(1565,130857454854279),(1566,1072111388502102072322439716872),(1567,995415928669397190),(1568,127558852665510),(1569,12544200349672563974164),(1570,257507548283359593711190442004),(1571,6383294111765882896529),(1572,995415926924337330),(1573,11437445230550093045801),(1574,619035913110464153746670846098),(1575,9445881513952169935035),(1576,756688303839027224),(1577,3407558715987607596069618431606788),(1578,1058450378587562157),(1579,62266690297155812051779642),(1580,995408229403304106),(1581,1153061707172241598),(1582,7822230224806444441746),(1583,419240837358325359305714266051415610802180),(1584,230905831440476),(1585,623997344674162589130818617468),(1586,62266210641276949939601542),(1587,968378385771675795),(1588,1603340847951536164),(1589,6494015113553259929733),(1590,579412159930207684309101592716),(1591,7822230225905888985237),(1592,119997251088368065889599494),(1593,1148548761762881719),(1594,1148555358832672879),(1595,1071984270166999255),(1596,114860497212360430954651668),(1597,13208400242012188368934),(1598,12148121763),(1599,104466155495574),(1600,10478313619556520902676),(1601,130857387704486),(1602,12544182334724164001812),(1603,12147990675),(1604,59156649995001022158925769904367149092),(1605,228702781161497),(1606,797232803100295327),(1607,26598766346968594762637317),(1608,1603338648861122601),(1609,3984960620922673668137),(1610,176475173437476),(1611,421969742677092898114105378711087295365124),(1612,1612345296145539113),(1613,14499703850169486917698),(1614,17249050688),(1615,1657456061760471088),(1616,17247993920),(1617,3136239255646816829469),(1618,1585389670555648032),(1619,3136239260594954739737),(1620,1153060051394281558),(1621,30830486412029406969200646),(1622,8634058124478226071580),(1623,8634058124478226317370),(1624,17181761705),(1625,8523368657784785109128),(1626,1582216129874555527191914881269764),(1627,16980344896),(1628,1441187619047579689),(1629,8634058124478226202668),(1630,1387155418031472665),(1631,12148162597),(1632,15975276702193544249352),(1633,17181941980),(1634,17047429206),(1635,12544200349672429223955),(1636,3122224120148755144278218918196238449356472324),(1637,10330573020586223763473),(1638,1400648624526098452),(1639,1900759),(1640,1761385),(1641,15053020596840490975298),(1642,17614096571487847502513096721686503430),(1643,1603406275134947364),(1644,9371999959316109738182),(1645,12282405028),(1646,1531270608053313561),(1647,1035932928931324066),(1648,7084373982552615551020),(1649,954852741670437013),(1650,99517413433477),(1651,1607845547359404080),(1652,69519986951421555606069398),(1653,292182262238226999191393189908),(1654,1878047779360841753),(1655,1445702215133274137),(1656,1932095923363184672),(1657,1053962173263822902),(1658,963857191877664917),(1659,7896030720147173081237),(1660,13134568226422138445865),(1661,175926222913561),(1662,175926222856217),(1663,4612235505966277894164),(1664,1603340847884443689),(1665,2398342471100066373652),(1666,19647000139807061178581012),(1667,2941237),(1668,1387176308752285716),(1669,27404360062709763976092039114932252269254893764612),(1670,2398342471100536193044),(1671,1261056275853246471),(1672,102767181133343787298562073),(1673,8781668106414274691174),(1674,128105990373440),(1675,2662669),(1676,16980287681),(1677,1531273906991308820),(1678,195720251244580),(1679,1860053724232704050),(1680,12987070829527696670745),(1681,1387155418434150425),(1682,1441187618846269481),(1683,1441187618846138393),(1684,1531272257522393108),(1685,12544182333624451440660),(1686,193519952715808),(1687,111232096345449818753458217),(1688,9224173766658688598148),(1689,202317119479856),(1690,108203214755541697383677987),(1691,15237830327094399754299),(1692,119997251088368065554096134),(1693,6678451024144356253720),(1694,10920940892388331929605),(1695,175926223028253),(1696,84628054292737532555853841),(1697,15637889082),(1698,1603340847951454243),(1699,105564659392553),(1700,1153061709118554175),(1701,104465887019031),(1702,1135035763589218428),(1703,3791275061817783478329950221978200104230764548),(1704,1441187619047464985),(1705,8276064954694311554513083642109972),(1706,10920940892388331823109),(1707,886463599936530901493638414374),(1708,89464347821974261319671843),(1709,108203214769053048236687430),(1710,855784546461065379),(1711,19647221523255592023654417),(1712,425883413369146834369548369936),(1713,31060032041904160473561125012703293039438213578768),(1714,202317388120143),(1715,1396215947962236935),(1716,1531274456747122755),(1717,6715430092779994251318),(1718,1148524020133937302),(1719,1441187617638129681),(1720,628905579811958223145068118032),(1721,11437445230550361497641),(1722,1387137825643855877),(1723,6678527588086800482328),(1724,1071984270166646947),(1725,12482936890),(1726,11585104749882549493786),(1727,1603340848153296964),(1728,1711436583582261277),(1729,7822234727856383107156),(1730,84628054184642345204613125),(1731,77380661222661496774066310),(1732,1603340298195673129),(1733,102266728562709),(1734,8486317514509389709340),(1735,37782178872757490272149529),(1736,562985691508973593),(1737,4612068860133802057753),(1738,12544348966810663723028),(1739,128105185067060),(1740,453140762884022259545769967701),(1741,17114661057),(1742,1585335794015608849),(1743,12544200349122673451028),(1744,100617461989524),(1745,1040450275608289427),(1746,55012803243485373355442204),(1747,6678496062888065990684),(1748,628927946231091354923011055641),(1749,4612235514761900826665),(1750,28683330126454147512456834814838538996538088325143),(1751,12581075788782494711816),(1752,70126220951332925597876386),(1753,13134644787615803744297),(1754,169882935853115),(1755,689133216292995105),(1756,563017027187785769),(1757,196271215165548),(1758,4612235514763108786217),(1759,7822243745502072119380),(1760,12147916947),(1761,140202028310681),(1762,1715931938416295984),(1763,12483141690),(1764,9445881521098995515567),(1765,4612172457769041264672),(1767,1022435876964696212),(1768,14499438109751106387972),(1769,56628540186665),(1770,14456936645532034035208933836733857796),(1771,1761449),(1772,100617462005910),(1773,84628054184646193965113349),(1774,1153061709118038183),(1775,819743653069250706),(1776,122060220833990),(1777,25692072022796068251238425),(1778,3023169),(1779,972861642084778017),(1780,1603349094557614148),(1781,175926223028255),(1782,175926222970911),(1783,14056968488198980911154),(1784,1135009372893569078),(1785,2097321),(1786,117112082825364),(1787,17114833112),(1788,12482723864),(1790,2097365),(1791,69519986951416057980797078),(1792,1148557009979556030),(1793,17114833128),(1794,255035295425001064963810598944),(1795,10330573013989154013204),(1796,1148557008368713906),(1798,529893651848872679581850681478),(1799,3991974965117418967746239495816759563348213764),(1800,2393557092557860895820887300947988),(1801,574474002033319326497803395237),(1802,1445715960774066224),(1804,11400637341584805478450),(1805,1866199586675567131520408068734996),(1806,118780098020886115820675078),(1807,3984960626420701569065),(1808,1878047777414856729),(1809,51509268469801188855854661134522122244),(1810,1603340846542389284),(1811,3210116305033915342873),(1813,103065279977135281921474630),(1814,292182262422707962826025648148),(1815,13023815695588878073876),(1816,175926222856209),(1817,1153027618821611665),(1818,53171269989667405922270528087676813318),(1819,9408915966561109942463),(1820,16980123801),(1821,9445872497403776942124),(1822,990910679573217413),(1823,229256563884124),(1824,9335038908376978964628),(1825,1126029114962755762),(1826,99517748977817),(1827,238048629997616),(1828,990910679707459780),(1829,103367511432038939215175750),(1830,175926222782481),(1831,20771378191892214460268510194447024134),(1832,126458401448070),(1833,65289927305006456155340949),(1834,20771662180294427366427770786928803860),(1836,1603340847884812324),(1837,7971754532725210308949869229817860),(1838,17114529985),(1839,9482702919763586662558),(1840,7969952814327443783833),(1841,3984960620923009237033),(1842,25502392427),(1843,1711436585126035507),(1845,196271215050844),(1846,453140763732585997735291535452),(1847,114855922816211793407352954),(1848,1071983718196125862),(1849,12987070829527897972761),(1850,517249968732870609721648218416341248507910),(1851,120960574963860),(1852,120960574455955),(1853,1044931881915957257),(1854,208915598639195),(1855,25502392411),(1856,8117540287062857719961),(1857,229256563998828),(1858,208915598770267),(1859,139652943814814),(1860,208915598770227),(1861,9371914380475614281880),(1862,1582191373794627758042918418432004),(1863,12987070829527696941081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2186952,get4 s2186952 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2186952 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37e42168d951319 0x362c6d78d8b09ee 0x53c2a98a5f12a2 0x35ec6fc803b12ce) (w 0x167457e8d9494bf 0x247a57eca2b1406 0x297c4c482971bae 0x1c1c658869c94bf)) (q (w 0x11245bf87430e8a 0xddc1b7874d1642 0x11de2ce84769b17 0x173a6a1cd431b35) (w 0x33ec6fc4d959072 0xfec1fe8a529b5f 0x5c435c83c7017e 0x1c6c5a685eb021e))) (q (q (w 0x261c2ab859d15fa 0x28ac42382150d46 0x1fe43fd88011442 0x10b44c689831b5e) (w 0xa5c6fc803b12ce 0x371c39040bf94be 0x1a8e216898d0b3a 0x1c6c39086f513d9)) (q (w 0x1bcc33487189b5f 0x16442d08e749b8f 0x39ba6d7c3fd1b5e 0x262435c84ff0ab6) (w 0x261c6d78853078e 0x22d44bf89830d46 0x263405e803b12ce 0x297c0b880fb085a)))) (q (q (q (w 0x156c29541719bf2 0xfec52946a389fe 0x22644018ded086e 0xec4b3898302e2) (w 0x85405f80bd052e 0x5c652f80271bf2 0x28ac3fc8daf086d 0x35ea6e6c7e31442)) (q (w 0x85421b87fb15fa 0x35ee216898d1bf2 0x24e413d863b05b1 0xea46fdc95106c2) (w 0x35ec6d788990fbe 0xd3402d891f02e2 0x2f46fc82151b9a 0x259c14b80bf14be))) (q (q (w 0x22d4216898d0076 0x37ea0b8c98312fe 0xec4b381710702 0x297c02d8297123e) (w 0x37ca01dc0bf069a 0x350c4be40bf8e9a 0x165a01dc98f0076 0xac52941718ff2)) (q (w 0x10b66f48718852f 0x15f462d8e370e7d 0x111c31e8b72916b 0x2c231ec4130892) (w 0x183a4bfc2230436 0x9743ad4a5f84ce 0xe9c364860a9a87 0x1d5c08183a89af7))))) (q (q (q (q (w 0x37a612e8271134a 0x37e619683290c2d 0x1d7a6fdc3fb0ebd 0x17ac2f280c503ce) (w 0x7ac0c64e0b8656 0x5740c74e178322 0x1d4c40384649c53 0x39f272bc4bf1c6f)) (q (w 0x157453c4e698b32 0x5645554e6f82be 0x39f60ae83d69557 0xddc1b7840f0162) (w 0x3a46363860686ef 0x99c1c380ff0755 0x3a565ee87169d27 0x2fd25e0cbc10791))) (q (q (w 0x16d409e4e9788d2 0x6c381872f0b62 0xd141274e998026 0x1c3c6a64e9b8682) (w 0x7a45be4e9d8e0a 0x2df631b86ea83d3 0xe9a486c90d1959 0x32b64fb8a2b1cce)) (q (w 0x2f9a733c39507d5 0x2a225f3c2a70726 0xf5402a86371572 0x299a74fc2a70726) (w 0x3a7c2a18e710e72 0xe4c1ea83d117ce 0x1bac65882a71882 0x1ce434f45438c6e)))) (q (q (q (w 0x299e36b85f707a2 0x397c13e80a106f5 0xe741cd843f08b2 0x2f6e1cf8bda97cf) (w 0x3cc53386550d3d 0xf441a4873907aa 0x19561538cb1073e 0xb5c144833b18c9)) (q (w 0x1954738847f05aa 0xe7c1ea83d103ee 0x310400880170036 0x150c31b86eb054e) (w 0x1b5c2b58a888513 0xa9c31b86231876 0x32c41538a668cab 0xb5c5f38a889877))) (q (q (w 0x16423f856b05aa 0xa9c1a48c3b0c4a 0x18dc37586551962 0x45c08488f297cf) (w 0x274c64289d89877 0x27f451d88931826 0x259461d83ad0fba 0xdec3a7874d122e)) (q (w 0x5a4128827d0142 0x2bdc16a82d716aa 0x116401d847f0ad6 0xdfc1ce839b0c4a) (w 0x2f9c1e883d70dae 0x150c1ff82890caa 0x18dc65886eb0a9e 0x6c1434289854e)))))) (q (q (q (q (q (w 0x299c31345438022 0xe7422c46278c4a 0x299e2d58d9e8cab 0x27f451d889318f1) (w 0xab41ea4b558fba 0x2de438d4be7873a 0x31961c48b9516f3 0xb9e40a82e70ebd)) (q (w 0x321609585670a61 0x11f6311847d0c51 0x2852738c1f102d1 0x10c41f08235064e) (w 0x1aa43254327842e 0x1dc16c4e9f8b52 0x6644f64ea18c76 0x1c761b481b90e3a))) (q (q (w 0x27b6479855111e9 0x27b42ab8555139d 0x3a8e2a9899a93db 0x185e2f7862d0c2d) (w 0x3a9627584e90e7d 0x926124839910e9 0x25744af866b1b51 0x3aa63a886e69d4f)) (q (w 0x1792755c0fb19fd 0x17bc72c4e2f9c5e 0x115a756c66b1cb3 0x3abe2958529024a) (w 0x3ac6222834b12fd 0xeb2759cdd712bd 0x224c74a4eb596aa 0x3ab442a8a9d1476)))) (q (q (q (w 0xd844a24eb78cd6 0x1d244a64eb99332 0x32744cf4ebb9296 0x3afe75d83611d7b) (w 0x3682760c4cf08d5 0x2372755c5511d56 0x16343974ec38b4a 0xed413b8da49d8b)) (q (w 0x3b1e4818c870766 0x399a764c27f0775 0x16ac5fb4ecb8e0a 0x209428b4ecd8216) (w 0x369a767c10b0b56 0xed41d9804104ee 0x2512768c39517da 0x12c42e04ed39b7e))) (q (q (w 0x3b5e0998ec89dab 0x2122565c3971595 0x3b3276cc27704fe 0x1bdc01d4ecd89ee) (w 0x9dc13f8d769db7 0x38ba6bbc3bb076a 0x2faa717c20f0b3e 0x132c2794b5196a2)) (q (w 0x3b7e53b87169dbb 0x3b86335859d0d62 0x122a077c0ef1ce1 0x39c622f84ed00b6) (w 0xf52771c2590eb5 0xba43254ee5854e 0x216642c86b09dcf 0xb6240bc39d102d))))) (q (q (q (q (w 0xdcc0348ee984fa 0x27ae1ce89ea9dd7 0x3bb6168803905ad 0x3bbe3358dbb1d59) (w 0xf42778c251076d 0x1c82779c2a30846 0x82c2d285eb111e 0x15402b83d4911f)) (q (w 0x163473586069deb 0x3bde296852b08be 0x30ce5018a2b1865 0x1d0439f81fb0ba9) (w 0x222644486ae9df3 0xf5a77dc26d0759 0x396277ec05500ae 0x1d96337826d0eca))) (q (q (w 0x3b5277fc50b0db5 0x19343964f01894e 0x1cfc1a4869d1e07 0x25fa782c6ff0e86) (w 0x3c1e2268447082a 0xf42513ca270c29 0x742784c3d503ee 0x58c2a64f0b8352)) (q (w 0x6c4f54f0d8a0e 0x3c3e1288eac93d7 0x111c224836f12fd 0x9b43378e5886df) (w 0xa8c20c83d09e23 0x3bd45444f138736 0x31ae13e8c6a9513 0x101c78ac39b07a1)))) (q (q (q (w 0x13640e081ae9e2f 0xc3c18883eb01b6 0x22400880450072 0x136633580c68113) (w 0x321c5658ed71091 0xd343fe843a9e33 0x8545ec82d70f32 0x5144d083f300ea)) (q (w 0xf5478b83d10162 0x3c4c46d89cd1e12 0xb6463781d29e37 0x33406c80d7039e) (w 0x33624584cb09e6 0x212405881611665 0x1cc4066806f00ea 0x117c4f08b350b1a))) (q (q (w 0x2ebc45b8517122e 0x143431d83a519ba 0x273427b85530222 0x5bc46d853313d6) (w 0xfcc2cb40759e26 0x1db40bc814507a6 0x11d403a88271006 0xa9c46d85570a66)) (q (w 0x18ec088839b1e36 0x333c4ed4075842a 0x1d631d89a100ea 0x336579847713c1) (w 0x1d62ab863b00ea 0x3362ab863b0199 0x294c1cf80231091 0xcac05e881707a6))))))) (q (q (q (q (q (q (w 0x378c6868d2707e6 0x1ff44e58111056e 0x5e40a28d2313fa 0x348c5ff87dd174a) (w 0xe0c06689a1042a 0x155c0888075029a 0x2eb46eb89da80eb 0x5e203ac07512f6)) (q (w 0x155c23b40cd8eda 0x5363568e9e81af 0x273400f801d1091 0x11de3398e3e85b3) (w 0x284038816d031d 0x22de13c884882db 0x27ae37b83f518c9 0x381a599c3f5086d))) (q (q (w 0x1cb25ffc14f0aaa 0x43472b4c658cfe 0x2dd4749860b0c12 0xf243f189f7159a) (w 0x259414383810462 0x24cc12888d9136e 0x381e17b83ee98df 0x38fe096827f076d)) (q (w 0x379e21e805b1bcd 0xb0472bc7bf074d 0x386e2d58e1a9d27 0xe040888ccd0791) (w 0x18402f8e8c999b 0x18c41b282c09d1b 0x206c2378d5a9d3f 0x91c1584d5b901e)))) (q (q (q (w 0x13ec3b08d5a9e37 0x5416c4d5b89f2 0x85c3af42d9939a 0x3c7621a843d07ee) (w 0x220223ac05908e9 0x164728488180b2 0xf061ca83c09ca3 0x32ba74ec70d1d39)) (q (w 0x250c65d4caf930a 0x17de2fb86949977 0x34ea34ac7071609 0x4dc6c14b058252) (w 0x31ae1b98c6a9a77 0x2b62072c38d01c9 0xe8450f4ad99dea 0x314e4528c52943f))) (q (q (w 0x361a6b8c9cb1ae1 0x6c7064d838e9a 0x38de2278e369c1b 0x33fa4f8c63113e1) (w 0x2b545754cff8aa2 0x2bae0268dd495ab 0x388a4f7c6df13dd 0x13c60c4dd588a6)) (q (w 0x260627089809833 0x22d22d4c4dd0b51 0x12c74648b58962 0x34be3198d2e9c47) (w 0x2a3a705cd2d1c15 0x13c43cd4a8f9a66 0x53626e814c8f37 0x1a2273ac3691ce9))))) (q (q (q (q (w 0x32ba342c685094e 0x1a2638587070e12 0x2b22072c10101c9 0x647064ac98032) (w 0x22d638488b49c1b 0x386a60ac6331829 0x1843cd4e1b8216 0x1c7637b871c8f37)) (q (w 0x45c27b8551182d 0x6ac0e84e8d8b3e 0x2dd468386189e3f 0x341e2f786df052a) (w 0x341a790c7eb10ad 0x9d46144d078c5e 0xea614c3a10bf2 0xfcc1fa87430e16))) (q (q (w 0x9e414080209e47 0x2b2c76b80209e4b 0x8fc0104f27990e 0x99412a875a9e53) (w 0x12bc256871084ab 0x168439042659a62 0xfb43c981569e57 0x194632887a282af)) (q (w 0x1c3c3c9c1ab07d5 0x3cb6178831a8f47 0x3cbe090827910f5 0x3a52465c70d1195) (w 0x5f274aca031456 0x35aa798c21300c2 0x23c1914d6b872e 0x19e41318afa9e67)))) (q (q (q (w 0xecc1cb8da495f7 0x1bec5c34f358776 0x1b3418686b70df2 0x1b7427b87d310e2) (w 0x17bc42b8a9d1416 0x157c4bb8bd312ea 0x25ac37386e90c6a 0xe544b3837f04a2)) (q (w 0xd74319866f0046 0xa0449b827f123a 0x6d46438f351ad6 0x1b343a6897a8d9b) (w 0x36f43638af88d9b 0x25e46f886f98b3a 0x19bc07d85570e9e 0x1bdc37c4af98c66))) (q (q (w 0x142a37cc6330cde 0x143474c8e090abe 0x155c37c89791cba 0x259c0da8da501f6) (w 0x25ec09488e515f2 0x4cc7978937048a 0x3694763891d1e6a 0x6d464386cd076a)) (q (w 0x2be63a7872e8df3 0x25ec4abc40d12ad 0xed46d282410df2 0x6d46438f350d9a) (w 0x35ac0228df48d9b 0x4dc79a83b50db2 0x6d4366897314ea 0x1be60808cc68d9b)))))) (q (q (q (q (q (w 0x2cda5e9c1110a2d 0x2cde0d5870f1352 0x2a2a663c1131349 0xe541da4a8b894e) (w 0x28ac5a683a89d33 0xd9469e4ec793ee 0x34f627187810eae 0x1cba797c6b90e31)) (q (w 0x1bfc79bc72d09a6 0x2ab45204f398e92 0x2c2279ec4351e77 0x23b279fc1090412) (w 0x8fc12382ab16ce 0x119c2dc85288557 0x3d0e335860e9e83 0x24242154f45959a))) (q (q (w 0xe047908b949e8f 0x25e44ee860f1e43 0x18b44974f4992c6 0xcec7a34f4b8c66) (w 0x17ec38686da9e8f 0x2cdc1d08f41003e 0x29427a6c0190026 0x2d9c0584f4f84f2)) (q (w 0x264c5448419047e 0xbcc1d080190036 0x1a0433f801e9ea3 0x1c142dd87311ea7) (w 0x3d5600c8013166e 0x3a6c1a483190cb5 0x1c340f98b4b0856 0x102c59c85fb1196)))) (q (q (q (w 0xe84049808b003e 0xbcc00c8013166e 0x3d5e1c088528633 0x3d6627f855b1e99) (w 0x28a44b684070ea1 0x25e460089dc9eb7 0xd9448d4f5d9262 0x1f7c5f983a69ebf)) (q (w 0x27c27b0c7211132 0x3d8e0e587fb159a 0x3d96292852103a5 0x2bd431a84750912) (w 0x3d9e05880d101b2 0x6418d8e9b15b6 0xc641f781f31eb2 0xe8417986d107d2))) (q (q (w 0x3da62b28f4d0daa 0x1244244863508e9 0x2b6c19d8f669ed7 0x188c23a4f678aca) (w 0x391c43b447b88f6 0x53c63748778d6e 0x277c37082950bde 0x24cc4bd89db11f6)) (q (w 0x267c1b28f5c98df 0x25a479089f09c8f 0xd9443b4f2192a6 0xd9472748779e42) (w 0x23444e189af12ee 0x21de7238877133a 0x393c10a8dcd10a5 0x248448e88df0702))))) (q (q (q (q (w 0x246c49688a51262 0x103443b89271246 0x14345b58b2b18de 0x3d4243bc25107e6) (w 0x3b7405988771eb6 0x11ec24686290c56 0x13b4265801f0c9a 0x2cdc7a78f551ed6)) (q (w 0x8fc36a8af70026 0x3d9c18f865d1ed2 0x647ac83ef03e6 0x1b441f483191eca) (w 0x15947a683a105e6 0x21de790899c88f7 0xb245f187fd0869 0xfcc4d08b2b86ca))) (q (q (w 0x1cc6374dcd9e96 0x14346e684070816 0x94423d8f4b00b6 0xbcc1f48af71ed2) (w 0x3d3c7ac8f4d0da2 0x159400c80130742 0x2132637caf71266 0x237c75683810eaa)) (q (w 0x24b4498892f123a 0x2cac43b47559236 0x107403987551c8e 0x3d2c6378b39081a) (w 0x2bdc1f98f4f1eaa 0xc7c32e8f6904a2 0x3d641f781f31ece 0x1b441f483190032)))) (q (q (q (w 0xbcc1d085651e9a 0x188a23dc47b00b6 0x2cae31a872710fe 0x2cac23d84410ea1) (w 0xfbc0f98f67063e 0xc647b4823f1eb2 0x3d3436883e90daa 0xe847aa82f30aca)) (q (w 0x3d143fd4c6f8032 0x3d247908365086a 0x25826e6cf4b0eaa 0x1d547a48dcd018e) (w 0x31bc59c841d043e 0x9441f98f550882 0x3d3c57b8f4b0cba 0x7040df853108be))) (q (q (w 0x3d9c18f8b2b08f6 0xc6400c8f5903e6 0x1b541f48f69047e 0x15947a686d107de) (w 0x159437483a105e6 0x1d563828a8488f7 0x2684595cf6312c9 0x1974128860898df)) (q (w 0x2cc26e6c31f0636 0x2cc600c8c2b06e6 0x287a150c2a11851 0x4c59b80930632) (w 0x28ac5c743198032 0x18cc0e587fb159a 0x3ec2c681d29853 0x26827a2cb750e2e)))))))) (q (q (q (q (q (q (q (w 0x13b451b4f499852 0x197412886b70592 0x312a51bc31f0636 0x32ca7a6cb8d152e) (w 0x1b6c2858cb38abe 0x1cb439c86a11ea3 0x16f4235801f0cb6 0x11ec0098b370036)) (q (w 0xdf406c80d1048a 0x9d41d083e90676 0xc7c48487050642 0x1cc417980190632) (w 0xcf434f47398e0a 0x1c34385869e9eab 0x12442b58a888d3f 0x3d1c7aa84a708d6))) (q (q (w 0x11ec00c80130036 0xbcc19e869f07d2 0x389c47c44918742 0x2dd27acc9791262) (w 0x117c2a8851914b6 0x15ac0c48f6b01f6 0x25b44bc8b6b1eb2 0x13dc34f83ef0922)) (q (w 0x28406a80d101b2 0xcf4239837d13b2 0xe8431a86230c4a 0xc7c4848245047e) (w 0x258c00c847b13a6 0x9d439c893104f2 0x124618c82f30642 0xfa44bc83f31e99)))) (q (q (q (w 0x27744f0870b12da 0x258c498849116d7 0x9e413a834d0e72 0xe84190831f04a2) (w 0x30da248c2f30632 0x25e239cc3f3166a 0x93c14682ad117a 0x18244ee85ed0d76)) (q (w 0x1eec5108acd1a02 0x2daa7a6c2670f72 0xb04146824f0bf2 0xe8413387391e9a) (w 0xf1239cc63305e6 0x14f27a6c6c90d76 0xeca7acc4f7029e 0xd3439c89630742))) (q (q (w 0x3d6e26981ce8e73 0xf9c1f78adb1d3a 0x1ce44988b31034a 0x3d4c32e83a1062e) (w 0x2cdc17983190922 0x391a39cc0130032 0x206451b4e479906 0x25e45ba87db0ed2)) (q (w 0x18cc4f0896d1672 0x24c44b1899f06ca 0x391c4984a3787d2 0x74c07d8a369ebb) (w 0x4c59b84911ea6 0xc6c13c8c2b0032 0xbcc59a83190e72 0x25b47234a378742))))) (q (q (q (q (w 0x316400f864d13c2 0x8fc128865d146e 0x30ac498831b048a 0x12447a983190e72) (w 0xbcc00c8013166e 0x389c65989d8946f 0x132c10f80cf11f2 0x19345b0801f1672)) (q (w 0x274c32e89791eba 0x30ac498847b1d82 0x258c122823f04a2 0xc6439c831b04f2) (w 0x4c59b84911ea6 0x2cd451b83e90032 0x320a51bc3a105e6 0xe8451b896d16c2))) (q (q (w 0x1ce418d8245047e 0x2cd424882f30632 0xe844cf836516d6 0x258c1288c2b1262) (w 0xc6439c831b04f2 0x2cdc2488f5305e6 0x278239cc0190026 0x12447a9873912ae)) (q (w 0x4c59b82f30742 0x3d5464144918032 0x3d1c61b870d0e73 0x242413a8bb9048a) (w 0xbcc00c8319063e 0x20462c68810946f 0x18d4311868b1dc1 0xa4c3494b6192ba)))) (q (q (q (w 0x288443883c50d62 0x20144268a9d10ce 0x1b0437a86f30c12 0x12d45b086c50d72) (w 0x1a541f4801f07e6 0x25644a78a370e16 0x91412883a112aa 0x184423d8013166e)) (q (w 0x6418c831f069a 0x1244335827905e6 0x33545ba4a378c66 0x22e44ca899112d2) (w 0x215c61487df1332 0x1bcc1f4860907e6 0x19ac37886c10dea 0x224c7a24b618c66))) (q (q (w 0x19ac42b8a9d0fbe 0x32cc2858abc96d7 0x2dac7a1845f19ab 0xdf44b480d101b2) (w 0xfcc56d833b1852 0x19ac13a801b07d2 0x242425a8b610c66 0x4c59b8319063e)) (q (w 0x11ec24882510032 0x2d8611883a105e6 0x129c5b0870b0e71 0xbcc18c831f048a) (w 0x1a547a34739946e 0x4c59b801f143e 0xbcc18c831f0032 0x24245dc87390d2b)))))) (q (q (q (q (q (w 0xbcc18c831f0032 0x18d46bc473984ea 0x31541f98f48946f 0x28da5b0c96d0cd6) (w 0x94418f8b611eaa 0x242439c82f312da 0xbcc18c8491063e 0x18d475447398032)) (q (w 0x2a746e64a379e2e 0x1c646dc88930d92 0x30a41f98c370de2 0x2af25b0c63305e6) (w 0x142c1d083490d3e 0x4c59b847b0036 0x1c2c754469f8032 0x1894239869f186e))) (q (q (w 0x91438986350c46 0x3a9c471469f8922 0x25d43cb8cc896d7 0x16746d48e95137e) (w 0x297652e81789af3 0x1f5c4d5805f1af1 0x23ec4ea81111b52 0x237c6d4892c8faf)) (q (w 0x27b45b587d71256 0x1f7c4108b268faf 0x155c38b88991126 0x1f5a5b5c1110b3a) (w 0x1bc465980ef07b2 0xc942048c3707ce 0x25fc1118edd00f2 0x124411881fd0442)))) (q (q (q (w 0x197415583a112ae 0x94423d831f1d82 0xa8418c831b04f2 0x6400982f31212) (w 0x111443f8c8280f3 0xc7c15585f9089a 0x6417983191212 0x1c4c51b407980f2)) (q (w 0xbcc156896d0922 0x28ac79783c48557 0x10d43fc87fb1442 0xc6c127834d051a) (w 0x23040ec8a8c8faf 0x3cbc1ab86f50b4e 0x10dc38c87211cca 0x28843fe8893086a))) (q (q (w 0x9441d387d513fa 0xfcc59c80b30fae 0x19ac499870b07d2 0x17e417983a10032) (w 0xa844528923124e 0x24ac490891d0702 0xaac23d83190922 0x1a7a3ebc0790542)) (q (w 0xc6c34fc23f00f2 0xc8411f873890ff 0x2e3a39cc31905e6 0x1f6c4fe8a0b1126) (w 0xebc2898972946f 0x3d840638a371482 0x1ce432e8633018f 0x11ec24882ab0fae))))) (q (q (q (q (w 0x3352289c7d704ce 0xecc4b247d78036 0x33563ba80629967 0xe8443f83171965) (w 0x21fe17983190a26 0xc6c127833906f9 0xf2c35f83c29967 0x9a42318f428797)) (q (w 0x3b043eb4d798c66 0x11ec06c80d10026 0x4c59b869f0636 0x1c2c1f48b390632) (w 0x6443f83a105e6 0xfcc1288c288d3f 0x2cdc248865d143e 0x25823ebc0190026))) (q (q (w 0x2cae595887f84ce 0xad44b68cdb1852 0x1a7c3eb824f1d36 0x287c1f985fb0742) (w 0xbcc46581a51662 0x2cdc00f865d0632 0x1f5e24880190026 0x3a6c15a896d1265)) (q (w 0x93e17983a1049e 0x1f7c77786c5074d 0x9e4756891b10ae 0x93e497824f04a2) (w 0x34406c801b1ea1 0x246c13c831b1966 0xe843eb824f0a26 0x17ec23d846b0922)))) (q (q (q (w 0x6945988a1f0e1a 0x7c18c82f31196 0x10bc00c8013166e 0x2884625897a856b) (w 0x1f5e4b2884d13be 0x101c3eb8e5913bd 0xfcc1d0895700f2 0x2cdc32e82f3143e)) (q (w 0x3c8203cc0190026 0x144c4ce8c6f12da 0x1244179807912a6 0x4c59b8a1f07e6) (w 0x254a03cc2b50032 0x94418d890904ce 0x6415a80790faf 0xe84585831905e6))) (q (q (w 0x24844ab893280f3 0x2cc41d082b500f2 0x2cdc00f88cb034a 0xc6417980190026) (w 0x93c289891a80f3 0x2cc42fd8a1f0922 0xc6403c832104f2 0x2cdc00f88cb034a)) (q (w 0xad617980190026 0x232c0d282ab0d29 0x640098b37003e 0x3002155c07905e6) (w 0x1a564b0894f0cd6 0x72c3ff88190d4d 0x36a654b8b8c8d4f 0x1a844b686a710ed))))))) (q (q (q (q (q (q (w 0x1a2c15a82ab1e96 0x9e41a689090676 0x1e4190831f0cb6 0x1c341f981a51662) (w 0x7c50f85fb1196 0x4c59b82f30632 0x31a03cc4910032 0x1a5415b8f4b0cd6)) (q (w 0x31e248847b069a 0x30dc155c70b1341 0x3a7a15ac87707e6 0xcee14a83811cae) (w 0xad41b28b610d29 0x1244063831f0cba 0x312a063c2f30632 0x1ada15ac1cb1446))) (q (q (w 0x3a54436843b0bc2 0x218442d8a251006 0x15ac244846d0c32 0x34407d81410b3a) (w 0xfcc56d8b3903a6 0x3d2c00d870b07d2 0x197415b831b06ca 0xc8426584d31d82)) (q (w 0x25742f7807904a2 0x253c36f829508f6 0xe8424887d704ce 0xbcc18c80c710fe) (w 0x99c4b280190026 0x31e1d08b0b018e 0x1c2c0d28b311265 0xbcc18c8c3707ce)))) (q (q (q (w 0x91412745fb818e 0x1a561798c2b0636 0x10d4350caad1411 0x1a9c1d9891a8d4f) (w 0xc8426981d301f6 0xbcc1d0824f048a 0x248434a834d07e6 0x31c34a8adb123a)) (q (w 0x17ec18c849100f2 0x6947ad424f8032 0x93c13a8b310642 0x31c2fd869515b6) (w 0x124400c82f30632 0x8fc75840c780f2 0xc6400c89090636 0x1cc0a0424f85e6))) (q (q (w 0x102c11180db03a6 0x132c13c869b049e 0x255c18f831b18b2 0xe8400d80c71212) (w 0x6400982f30632 0x31e03c84a708f6 0x93a06dcc6f1339 0x30a406d424f880e)) (q (w 0x2cac3eb40db9266 0x19ac06d45fb9266 0x9e466d40db8bf6 0x6434d824f01b6) (w 0x25b403c84a70922 0xbcc06389931662 0x357418d40db8632 0x31c06d83f30742))))) (q (q (q (q (w 0xf422fdc2f30632 0x1e7a0f4c1e90672 0xebc34ac9fd1126 0x640f481d301f6) (w 0x3daa0f4c96507e6 0x50463f815f030a 0x132c06880d503a6 0xc846598ec109a6)) (q (w 0x1b3c1d0801b04a2 0x93c06d83f3186e 0x17ec23d84a70d36 0x25b44c98b3100f2) (w 0xbcc0098319018e 0x134c6ae832081a3 0xf9c1d080d103d2 0x36c1f98c370de2))) (q (q (w 0x25b418c80790bf6 0x1e624882f3018e 0x1e2063c1e302f1 0x1ce203cc3a11616) (w 0x246a068c0790d3e 0xa8428980d11616 0x31da03cc3a100f2 0x16746e540d18c6a)) (q (w 0x3c443168ce681b7 0x1d246f941418cde 0x3c441368b5683d3 0x27343a4873e849f) (w 0x2e5a150c4eb09d2 0x15a40c84319851a 0x16f42da801e8a27 0x99c5ab8d008bf7)))) (q (q (q (w 0x34045068b6e8d3f 0x51c1e446a784ce 0x13ac4344739871a 0x97c18447d789d2) (w 0x8245f4486986b2 0xd441af878090ef 0x1a243a348cb900a 0x1d12344c3f307ea)) (q (w 0x31cc4e649098826 0x128427586f7195e 0x264e25484ab09d2 0xaba162c2670589) (w 0x13ac3108c410bf2 0x2422506c4e7015e 0x2cf2484c4e909d6 0x204a50fccdb163e))) (q (q (w 0x2cf2585c2790502 0xa546894b1f826e 0x1b3c27384eb051a 0x226c13a831c9657) (w 0x231c05680a51026 0x2cc613e8f3284eb 0x1d8a59bc2950795 0xd6467d4b61842e)) (q (w 0x18c3ba875e9853 0x31661ca8e449857 0xc8c486808f1135 0x10dc1a6820f063a) (w 0x29425584a1086a 0x29646384a9015a 0xeba44dc3f51a7d 0x5641ea48c784be)))))) (q (q (q (q (q (w 0x1284275868898df 0x1c2c213468989d2 0x13a427587451d4a 0x31de4e680af015a) (w 0x28364e286351419 0x95263fc6350dcd 0xaba659c4c301fe 0x4a41dd4247848e)) (q (w 0x8fc2af8a88855f 0x242648489cc99cf 0x27241e1859d16f1 0x1bc437f8b2b0712) (w 0x1f5c75283f3130a 0x27040a789cd0e8a 0x1ba42b2855f137a 0x24244b884e909d6))) (q (q (w 0x27221e1cbc911e2 0x31cc78289851b22 0x13ac4788635139a 0x1b9c1e1899709d2) (w 0x1ba41e18c770ad6 0x1f5e09683ba8787 0xf0c484c74d1399 0x2de61ca84869657)) (q (w 0x3bbc11f82451a25 0x94427384eb050a 0x3b3263bcb3d0082 0x2704478890d0aa6) (w 0x3c3408e8121137a 0x264c1da8b0b024a 0x13a4250839319b6 0x2c2e27384a90956)))) (q (q (q (w 0x167448684871379 0x1fec51587210b4a 0x12844e68689086a 0xec1ca84a90956) (w 0xd94689c66b1726 0x2cac4cb8b0b12e2 0x27243a489cc9617 0x2c2e1e18b0b1abb)) (q (w 0x1c141f78b830e61 0x90411f83d10852 0x336c1da8041050a 0x1a1c05780ad0726) (w 0x28325c1c4ab0942 0x19bc5c189711926 0x2cac4cb8365056e 0xf0c3a48b0b1286))) (q (q (w 0x336c4c98c769707 0x31dc689897098ef 0xadc5858b831392 0x2c2e595899706ca) (w 0x642595c5a50e41 0x36e25c1c12700da 0x27244c289930706 0x13ac4e6874918e6)) (q (w 0x2c2c4ad83c309d2 0x1d4434482b498ef 0x2c2c4ad83c3085e 0xad63898c7712e2) (w 0xf0c15a8909132d 0x357463b82b7141a 0x4a459e42b58786 0x242666383ae8787))))) (q (q (q (q (w 0xf22506c58d17f9 0x16b43904b0b9832 0x23c0e84bfd8ce2 0x331e338872098ef) (w 0x3caa6aec6890869 0x130c37a88150ce2 0x22f406e82330eb6 0x268c46184db1182)) (q (w 0x373634480331cca 0x3734723c66b1e5d 0x27dc5158bcd1412 0x25c43fc87fb1442) (w 0x9d413e80a49b9b 0x1a2434182b51252 0x31cc4b884a10956 0x2852052c4eb09d2))) (q (q (w 0x3740ec82758466 0x136c21b88c1117a 0x3a6e01989a31186 0x250c1a687130149) (w 0x25c46e68d5d06c2 0x29627584e918e6 0x732344c68912e1 0x16340db890d0352)) (q (w 0x7f425484ab0942 0x19ac39044a181f6 0x1f7c74d8bcc8953 0x12a444688991442) (w 0x35741ab83690942 0x37340528689086e 0x13ac2748c7312e2 0x16842c88e748943)))) (q (q (q (w 0x27f40ec88930952 0x136c2508a09136a 0x10dc6ae89a31186 0x31cc4b88dcd0d12) (w 0x23c20ecc4eb09d2 0x141c2a6821502b6 0x10dc0ec86e11382 0x25c46e680a50d12)) (q (w 0x139c27484eb18e6 0xa9c31b8c40814b 0x10da0adc2b51252 0x2944e641d99006) (w 0x139461040a592b6 0x181c22f82b51252 0x1c642f78893153a 0x2944c286f70cd6))) (q (q (w 0xd5c62f44a18c5a 0x12844788cfb0957 0x268c46184db16d2 0x3bbc12e82710c5a) (w 0x75c44a88190fbe 0x1fb41c188991006 0x1bdc3358719111a 0x12864ad80a5130a)) (q (w 0xcc12e80df1429 0x75c1f1836906ae 0xfd45c98a09179a 0xe0c4d188c309b6) (w 0x1f7c401888d0fda 0x1bdc33587191132 0x2964ad80a5130a 0x2714052815b12e1))))))))) (q (q (q (q (q (q (q (q (w 0x3bc430440a58942 0x3104314862b0bda 0x24a427384eb054e 0x36820ebc393056a) (w 0x264c0528eef04a2 0x12840eb89c48943 0x1c644498a9d014a 0x204a0ebc9930cd6)) (q (w 0x4c409281391c1a 0x24a427384e91bc2 0x3aac4e044a1856a 0x94425089bd1bae) (w 0x75c0ad89c51dde 0x264c15a8929014a 0x75e15a892882b7 0x3600687b504e5))) (q (q (w 0x295401b823501c6 0x18b475686df0c0e 0xad44d188c30bde 0x224c54e8301074a) (w 0x22343f683e107c6 0x1bdc1c4866b0e32 0x2945f6898507ea 0x38e0ad897103ae)) (q (w 0x188436787471399 0x109c07189c50c6e 0x2b427484eb17da 0x56c21784e7015e) (w 0x292056c0a503ae 0x2b44a183611a26 0x2cb2052c15b12e2 0x366c4e640ad8e9a)))) (q (q (q (w 0x75c31d80a5132e 0x2be3b0880e814b 0x317a071c2171c99 0x1bfc150415b84ba) (w 0x29605289c9139a 0x24320ebc39b07a9 0x9ce2dd85b10b6e 0x24542dc85b31a99)) (q (w 0x1c1439842a193a6 0x1ae435f8db8856b 0x128664a843c884f 0x8541b284db8d7e) (w 0x275c35189d089cb 0x139613384e489cf 0x13a61b2826709b5 0x1afc0848ad714d5))) (q (q (w 0x1afc72b82c889d7 0x27f42c68c608c43 0x19bc3198cf88d13 0x204e31986088f6b) (w 0x275a3dac6bb0f69 0x5144f248c38fb2 0x19ac50783aa91e3 0x1aec35f82670c66)) (q (w 0x24a622083d2921b 0x2ba2408c8110d45 0x1a8c29480fb08be 0x156c27f86bb0d7e) (w 0x34c06c82d69287 0x3663a789dc81a7 0xd844adcb111979 0x16742ab8bf692e3))))) (q (q (q (q (w 0x2f624c9c111130b 0x97444849978222 0x183422f85309347 0x26e400a8d30936b) (w 0x34c24dec0a518aa 0x312400e80150966 0x1b844ec49c1814a 0x19ac30449c592f2)) (q (w 0x160c0d949c984ce 0x2af24e6c1c903a6 0xb6250ac70b0742 0x1b844cd4ad78cfe) (w 0x1b7c4ce4ae992d2 0x283c1d34b1192d2 0x2c605280b0941f 0x2d2a205c0a50815))) (q (q (w 0x29456c4b4b814a 0x31060528c5695b3 0x2c8258ec0a51639 0x29459c4b21814a) (w 0x30d60528c349673 0x103a56dc0a515b5 0x29400f440f814a 0x23b605288ec803f)) (q (w 0x2bc2564c0a51591 0x2944274af1814a 0x26e605289b8909f 0x5200ec0a50039) (w 0x2942084015814a 0x315e0528d828823 0x25fa64ac0a51b0d 0x29460f497f814a)))) (q (q (q (w 0x344e0528d8a983f 0xdda1b7c0a506dd 0x29423d4377814a 0x1246052849088f7) (w 0x3d4a6aec0a51e0d 0x2945684d83814a 0x1e6052807895a3 0x3042052c0a50bf5)) (q (w 0xd944ad45fb8d72 0x32cc1d4495b93a6 0x19843fd89f71456 0x269c5c48cfb09b6) (w 0x35c1b289bb1192 0x1ae435f821512b6 0x24c406b892a92b7 0x267c4c989989823))) (q (q (w 0x30424c9c6bd0d72 0x2a442a2495b92b6 0x30462c686a29523 0x32ce13682671231) (w 0x27726c3c6dd13b1 0x1b744ba4d8b8dba 0x393601881bc9b9b 0x275a6c5cd8b13b1)) (q (w 0x373272bc9770dc2 0x29fc21b4dcd8dbe 0x1b744964a7f842a 0x3ec5314e9b925e) (w 0x19ac7978ef71132 0x3a962138e9a94c7 0x99c1d386891285 0x3042344c6b90d7e)))))) (q (q (q (q (q (w 0x1b744ce4c1181f6 0x373472b4ea79336 0x395e2db83de9b9b 0x1afc4ce866b0d3d) (w 0x3aae36f891c9d53 0x182432e872b1b15 0x3daa758c6bb04ce 0xcac5294ec188be)) (q (w 0x10dc071843d03c6 0x155c6048bd90522 0x2e9408886bd042a 0x32f44fe87fd0fba) (w 0x1b7c4bc4ecd8d7e 0x1b744e74edd93ba 0xd8467d4ee193a2 0x27543a489d29de3))) (q (q (w 0x245c2dd89429e0f 0x99c36e84eb13b6 0x24cc4f089df193a 0x267c272893089d7) (w 0x18d427587490e9a 0x13ae7838af50c56 0x27546cd895b1331 0x276a4a1c71315ea)) (q (w 0x1b744f880fb1022 0x27544ef866b121a 0x298a408c6b91266 0x1aec35f895b09fe) (w 0x2482486cea50e26 0x20443a6890d1d52 0x250c31586e30c6a 0x139464e44eb89d6)))) (q (q (q (w 0xfaa272c93313c2 0x256c4cf46e381de 0x143427287490e9a 0x4442ab8a7d09d6) (w 0x139635e86b909d6 0x1392275c6dd13b5 0xadc766481195ee 0x1d343a4899f138e)) (q (w 0x204478384e500ea 0x243606b89d480eb 0x277a4a1c0751022 0x39ec61e495b89d6) (w 0x3cbc5c48899069a 0x18dc153854f0cd6 0x298e10a86b916fa 0x35c5318dd71dc1))) (q (q (w 0x298e27280751022 0x1d345318af71325 0x1d438984e51286 0x264e6eb89ce9287) (w 0x35c40889730dc2 0x1d603a894309ca 0x13962da867f09ad 0x3312408c07518fd)) (q (w 0x1d437489df0dba 0x145c2c68eb09287 0x1f743ed8a3b1416 0x44406b82670756) (w 0x157c2b28ee11d36 0x1b9c31586bd0d7e 0x250c03a86e90a9e 0x1d4373863b1022))))) (q (q (q (q (w 0x20463de8a8480eb 0x25ca4a1c63b1265 0x2bba531c9cf0dc2 0x6c0b3463d8c7a) (w 0x2a167528d8a94fb 0x30f602a80590a91 0x1b6a662ceab125d 0x14c26c5c70b0736)) (q (w 0xab45444e7b88d2 0x3a9651b83a69d37 0x2722597c39b165d 0x5443149c98d76) (w 0x115a754c01d003e 0x12cc758c01d003e 0x7400f88649d9b 0xe7c32a4ee1802a))) (q (q (w 0x16dc2d882d88cab 0x13fc2ac8f409e1b 0x3cce2da872e9e43 0x7440f580c90459) (w 0x9cc1504f41839a 0x3bb432a42a18a1a 0x3bb636b82a70c4a 0x3d0e2da85bd19e5)) (q (w 0x18f63a586ff0c79 0x188e31488810c45 0x23ea314cd1708c9 0x3bd45a54d1780ea) (w 0x30945a54f458736 0x3d262b580ca9e8f 0x13a44994f519a2e 0x12040c781fd1342)))) (q (q (q (w 0x158c0af86eb183e 0x1d47a888fb12b6 0x3d462b58b7c89d3 0x2b027a9c95b11f6) (w 0x1d47a98d170ac6 0x2f5c60d44e989d2 0x307431a807511f6 0x109c47c44e989d2)) (q (w 0x2ae45ebc07511be 0x345e6e287189837 0x306a6e2c5d50e8d 0x64260dc4e91c06) (w 0x1cc0584f53843e 0xc9e10283269eab 0x2d627a9c0731ea5 0x306a5acc6bb0d7e))) (q (q (w 0x1b7447b4c1b8c6a 0x15ac6fb4f5b91ea 0x3d8603a8f5b1ebb 0x2a12630c59d18c1) (w 0x158c6fb4a859ec2 0x1a7c32e872c9ec3 0x1bfc7b088df11ee 0x2a1403a86bf0e92)) (q (w 0x27f463088f28d3f 0x314431783a70d12 0x1afc46f88f711f2 0x8aa344c0750d72) (w 0x49c2e98c518146 0xe7432a85470562 0xfcc1e983d70db2 0xea44fe87fd086e))))))) (q (q (q (q (q (q (w 0x6340c780fb03fa 0x1bac374854b0902 0x1a240af85630d7e 0x3bba2e9c69f150a) (w 0x26747b0899f04ce 0x2a142e988e91242 0x13a403a86b91836 0x189c23f8b7c8ba7)) (q (w 0x238416a82d106d6 0x1f7c1d38a4704a2 0xa9c35f8e471132 0x1d431b8e0311f2) (w 0x3d6a168cf511962 0xb4616880751586 0x11fe77a8c351639 0x189e0588c3502c9))) (q (q (w 0x8f2168cdd705a1 0xb442e946898c76 0x31d435942d189d2 0x1a7e3858f468ba7) (w 0x2ec0ed8d2f1855 0x1da403a84db0396 0x27f43fe87db1032 0x18845ac86bf074e)) (q (w 0x3a0226dc63306ca 0x1d6c1734a858b76 0xf840cb8199032a 0x65635c86bf07c6) (w 0x3802173cdf717ad 0x157c1734b1d8dfe 0x1d447286e111ea 0x2474370892c85cf)))) (q (q (q (w 0x318612a8dfa97af 0x18d458c84271389 0xb9c2b58bd71b9a 0xd943198e9297af) (w 0x267a63ac6bf04ce 0x34cc26d4d2f9b72 0x1884015836504ce 0x2d6463a8365009e)) (q (w 0x1f6c40c8b190c56 0x2c4413386bf074e 0x13a45eb82e70ac6 0xb9e1688c1b198a) (w 0x331417384271db9 0x2462173c2d11836 0x17ea213c8fd09ca 0x23d226dc20f1502))) (q (q (w 0x2c2272c8e50dc2 0x2ae427244e9843e 0x13961ff863700ea 0x17ee1fd83570869) (w 0x139616884e505cd 0x3732310c01d10f9 0xb4417384e51bae 0xb9e018820685a3)) (q (w 0x36ea272c56b11f5 0x24cc4e486bf8cd6 0x1ae43758b7d0c56 0x27263a6874f13c2) (w 0x221a540c15f13c9 0x2f5e6598b598cd6 0x1d3427289c905a1 0x2f5a272c07505a2))))) (q (q (q (q (w 0xcfc01e80410636 0x3ec05883d70caa 0x87422089290886 0x12040c7818d044a) (w 0x2a0401d86eb1bae 0x1d340af8c1f00b2 0x256c60e89e10ac6 0x1d343a784e511f6)) (q (w 0x3d6a168c2d100ea 0x2f2403a8c7f0fb2 0x874058407585a2 0x1c2c61842d1844a) (w 0x1c242e887468883 0x13965f887188887 0xb5e153837705ad 0x26f21bbc15d160d))) (q (q (w 0x7c310495b8966 0x45c7174621802a 0x27260d480f8937b 0x34c2540c07512c9) (w 0x3a6a5ebc1250272 0x1c047214bf18036 0x7760ee8dac9837 0x9e460ec2811091)) (q (w 0x33161ac8d0498eb 0x341608d81271105 0x36b608d812710c9 0x36ee08d81270041) (w 0x34126fdc7050e59 0x24241d34d058256 0x1442e388cc9213 0x137c65545c7809a)))) (q (q (q (w 0x380609388729957 0x310e2cf81171885 0x2cf408e812d1a61 0x390e1c98ef50e0a) (w 0x722723c3590879 0x2c2740c9cd03e6 0x311e00b81a9188e 0xfa2749c0531ea9)) (q (w 0x3a6e20c83d7067e 0x14fe02680510a7d 0x3c6a7a3c5bd05b1 0xe6c1f483d1067e) (w 0x27dc5018b229ea3 0x75c66f83d29647 0x1b1467f4f558736 0x182a7adc1171d1a))) (q (q (w 0x337c6ec4ae395c6 0x36de07d8db699bf 0x61a274c21909d1 0x14ba7b0c071043e) (w 0x864058452f88b6 0x1ac0938f61030e 0x3d9609683b69ec7 0x3d9e13b827f1105)) (q (w 0x3da613b827f10e9 0x10a27b6c2a3059d 0x2532628c1ed18a2 0x167c48b4f6f9e22) (w 0x1b6432a87229ee3 0x3dd625f8e369ee7 0x6340c580cf15b1 0x1b432a40cf82be)))))) (q (q (q (q (q (w 0x57c60f80cf031a 0x3a4c1d98142819f 0xaa411f841b0162 0x75c1e9801b0026) (w 0xe6c0af8ef51eaa 0x17bc3178db28287 0x307c5f384588cab 0x16242854be782be)) (q (w 0x2f9c7bbc6db07de 0x6c00985f90482 0xe4c72187050766 0x395e2d88e5697cf) (w 0x307a7bccef51a61 0x6c62e4c1f82be 0x3b062768ec098bb 0x3dda7bdc7511451))) (q (q (w 0x6c66d82450482 0x2f9c72187050286 0xe4c3b74be78726 0x1b143608a0e8edf) (w 0x56408d818c941f 0x3bf40eb84289c87 0x15402b80a70152 0x2fe60958bf88853)) (q (w 0x6327bbc0530319 0x63a7bec11d02b2 0x34943f04f7f8456 0x11b427684888fc3) (w 0x5140fe853d0bd6 0x3e0622f818d0322 0x2b627c1c26d075d 0x63c093821f1ee6)))) (q (q (q (w 0x16a27b9c15f019e 0x208c5058a5f0cbe 0x23642f58f810a2a 0x6440fe84f7136e) (w 0x5145ae85cb0b9a 0x184c35a465f831a 0x3dac2768365010e 0x280c40c851508be)) (q (w 0x212c42088450f86 0x276c27b853d0cbe 0x17aa309c18d028a 0x280c41f85151d82) (w 0x1baa32fc82b1052 0x197c30946b58c56 0x7f410f80b1064a 0x1ad446d81911c2e))) (q (q (w 0x184e4ed855109ee 0x263c03c88c71299 0x212441387df1472 0x184c07d81270a2e) (w 0x184e4ed855109ee 0x263c398865d0d4d 0x3c4232fc8db1696 0x197c4a68e471462)) (q (w 0x18a32fc1fd043e 0x2f4443c844b0ee6 0x20cc41587c3159a 0x2c2410b85db16ba) (w 0x6440c780fb028a 0x67c1b282670cbe 0x16342ce858f13c2 0x3dcc4ed85510c26))))) (q (q (q (q (w 0x272c4db816f1c86 0x176e49989df0d6a 0x3a3460b84f90b9d 0x1d8c5c0883d0706) (w 0x29cc1b1835303ce 0x1fec420843d086e 0x167c08b820f1646 0x263c1b28d0c8c27)) (q (w 0x184c2a889db0286 0x176c48b820f022e 0x272c46c856b077a 0x27544b289331342) (w 0x2b8a2edc3c30287 0x13dc7b5845f0bde 0x33c1288b4f13b6 0x1ad46d0818d0322))) (q (q (w 0x245c2cf856b13be 0x31445f38c04819f 0x208e0af8a71031e 0x17bc3378ba70a2d) (w 0x4b44248c7d129a 0x277c35a80cf01f6 0x245c2cf8f7d1266 0x176c41189db09ee)) (q (w 0x15444ea856b0286 0x50c2ed882313b6 0x15ac065856b13aa 0x50e3098916819f) (w 0x176e60f84810dd5 0x263c4a68b351695 0x2b345b78f1113e2 0x99c43c87bb13ee)))) (q (q (q (w 0x16c03988db06ca 0x50c49989a113be 0x25942ed89db0aa2 0x27544e588d9077a) (w 0x33c499856b1342 0x145c59d8a7080e7 0xd9459e80fb0306 0x307c4ed855109ee)) (q (w 0x245c107859f0902 0x275403986eb0786 0x33c499856b1342 0x1baa039c56b0196) (w 0x33e15b80cb9286 0x3c6a039c56b00e6 0x1d9c32f414385e2 0x25940c88c050b76))) (q (q (w 0x1cc095856b1342 0x30142428a848307 0x2ae4499856b0306 0x3dd20c1c9df00e6) (w 0xe9c72c860b070a 0x9c08189f7159a 0x10f45f28b090ff6 0x83c1b285ef04ce)) (q (w 0x23644ef8183122e 0x18ac4d089330a1a 0x18d44b280731572 0x326c3c041839572) (w 0x1cc3b781828787 0x60e4a18ab880e7 0x1ce0398485856e 0x27aa283c5071391)))))))) (q (q (q (q (q (q (q (w 0x1b4407c45db8b3a 0x182a309c1a91862 0xe54537460b88c6 0x1ad670986248cbf) (w 0x141a215c1ed0855 0x2bc23845078746 0x13402783ca815f 0x208e1028b608ecf)) (q (w 0x3a6241ec1171411 0x9e443a484581f6 0x27ae0938c769393 0x182a571c2810771) (w 0x114246460b84d2 0x1a8421b4b3b898e 0x9e458a46a1822e 0x2d8614a8c7a962b))) (q (q (w 0x725d3c4fb182d 0x2f9e1d181a91c0e 0x73404985b50039 0xbdc178842b0392) (w 0xe8c0d48c3107de 0x2ec2215c7050236 0x7cc0d74c1f825a 0x13dc27d8154835f)) (q (w 0x17940ec884a98a3 0x272609689c883b3 0x29ba60cc38d1831 0x116a537c5f90742) (w 0x2a1423d842b08d2 0x19fc259447b97f2 0x133c5fc850108f6 0x2a1438285bb0e62)))) (q (q (q (w 0xfa40d783ee88f7 0x2a160988e98835f 0x2e525fcca3d1411 0x321c79a4c77969a) (w 0x326e1b58f2c98f7 0x2abc4418f670fad 0x4646ba47d79596 0x10ec06285ea9aeb)) (q (w 0x4145d34e13842e 0x35d452d851c974f 0x27aa52dc11908c6 0x244270bc1ab0b6a) (w 0x1e44394e439bae 0x208471285149d83 0xc140424e25953a 0x6e40dd81130976))) (q (q (w 0x1dfc3d287770346 0x382c062890907da 0x37a448441bb8bd6 0x3902182c7810ebe) (w 0x4741db47778a02 0x80418249098732 0x30419482749bd3 0x30621a8437117a)) (q (w 0x3a7a13acda91729 0x1f241774329852a 0x2741fa8d8910d2 0x19bc6f685fb051e) (w 0x21c07189e30c66 0x1da41ac89cb11b2 0x1ff43ed8a0b0fa2 0x36261c08a4913fa))))) (q (q (q (q (w 0x24cc4bd89a1129a 0x1dc401180629b53 0x10ac248877f1092 0x1ff44c7887901c6) (w 0xff41fd83f50ed2 0x290479e87db13fa 0x272c46c816f06ca 0x10ae4bd89a10e26)) (q (w 0x10ac48b83651945 0x26841c089331b52 0x2f32215c9d512f6 0x33c215449195ce) (w 0x25ea067c0730ad6 0x3cf2215c9331b12 0x268423d898f07ea 0x10f223dc94d12f6))) (q (q (w 0x11ec48b820f1e76 0x25ec4d083650856 0x33c24289330ad2 0x4b442440cf80e6) (w 0x2b1a23dc11d0857 0x1fe451083c7028a 0xe44a68cb9090b 0xe5c1fa88490502)) (q (w 0x39141dd898f06fe 0x2b9e557812918b2 0x212469f80390909 0x263c1bf839707ea) (w 0x2abc1dd8e99076a 0x277a242cae7122e 0x2f8c5c68cb99e92 0x9441ac843d0ffa)))) (q (q (q (w 0xe5c63e83b3129a 0x83c242812d1092 0x60c5578ae7122e 0x25ec4d080cf12ca) (w 0xd4c6b840cf80e6 0x230406e80c08307 0x232c71a40338066 0x1c846e3867d0183)) (q (w 0xae21a9cded0b3a 0xae66f68e3118c2 0x6420c1c3630305 0x308403b84ed1846) (w 0x211c2b581831266 0x2f345ad87dd08be 0x38d407d876104ba 0x19dc60b85ff1036))) (q (q (w 0x1c6c39086c30dea 0x272c4db88d91cca 0xe042ce8a5b174e 0x382c21e43639bda) (w 0x1d6c1fd875f042e 0x2f34504825d0066 0x225c51087df108e 0x37b41b1888d1132)) (q (w 0x2e9c4e589b711b2 0xd8e1c0859d14b6 0x2f34242c6050e41 0x1fec4fb8a2b1866) (w 0x2684039897b06c6 0x33c4f089d50b3a 0x60c6eb893286c7 0x1bcc37a86771c6a)))))) (q (q (q (q (q (w 0x26dc46c871b0e42 0x26846f6859d1396 0xae4065418392f6 0x1f7c5e68a09020a) (w 0x26dc46c81831132 0x268406789e11396 0x276c2a7807312f6 0x60e4ea83630aa2)) (q (w 0x41437986f51345 0x2f3438d87210232 0x1fec4fb8a2b1d8e 0x272c4db88d90306) (w 0x27542ce807312f6 0xed20c1c0cf13c2 0xd3458a8aaf0856 0x23641a9843d129a))) (q (q (w 0x197437a89cb136e 0x1bdc4c783950e42 0x2faa15cc59d0e36 0xae43fd8a031486) (w 0x1bdc4c783950d86 0x245c107859d0e36 0x1c6c37b898f18b2 0x83c5e342b98b3a)) (q (w 0xd4e4c78c59122e 0xd8e1578aaf18e9 0xed41d9812d116d 0xfd44c78395155e) (w 0x10ae1b189171a7e 0x3843ad84631c49 0xd443af82e10606 0xf1c70983e107c6)))) (q (q (q (w 0xfd437b83891726 0xd4c33c8ded0b3a 0x26dc46c842b129a 0x22343f68a211396) (w 0x211c44988991006 0x60c4b282b9112e 0x25ec06789e113aa 0x3012039c9a100e6)) (q (w 0x1ce06780730a9e 0x1ca060cded0181 0x23aa039c0cf1ef6 0x114c22789a7175e) (w 0x3861c38ba6819f 0x1cc20c1cac111bd 0x188215cc5bd0d02 0x17aa181c5bd0b6a))) (q (q (w 0x256a1a9c59b09de 0xe6c62a83eb0356 0x10ae38282b900f2 0x3cfa2ffcd4b02f1) (w 0x17c0bf460584da 0xa3402d82d28cef 0x22de382872e85a7 0x232e2de85b507bd)) (q (w 0x1c3c0d589a907d5 0x268e2af88f492b7 0x37fc5ed4a438dd2 0x200c2cb4a5b81ce) (w 0x1154227860c95cf 0x27d61c989f4962b 0x2d6e39787051c75 0x2a9621e8aa50371))))) (q (q (q (q (w 0x2f725d3c0251969 0xe6441a4bc79406 0xeec1da827f04f6 0x2f8421d4bdb9596) (w 0x20ea5f0c36909e2 0x1e40908c238266 0x34c2630c8fd1232 0x9046984c758266)) (q (w 0x3a466d84290082 0x1c1476583e9167a 0x18dc16a44298726 0x352e099802085ab) (w 0x19da6b8c7a90f2d 0x157c6024677821e 0xf4c0b1883a9b13 0x24b448e804104f2))) (q (q (w 0xe545f683b3076a 0x5f408780649b53 0x1340ab4dff97b2 0x384e0208f2882af) (w 0x321c020827904c9 0x82132c3b3076a 0xed4643804104f2 0x10bc6c44e258766)) (q (w 0x32fe1ca8cbe9b13 0x23f26a5cd4b1229 0xbd41904e3b9c86 0x71c2da80a51b06) (w 0x42c2cf8aa4814b 0x14245f341c7842a 0x3c2c07c80930da2 0x20ea07cc1a91e82)))) (q (q (q (w 0xbd648c828104f2 0x9ec13b827f1069 0x13ec0d142f585ea 0x18bc67c45098aee) (w 0xaa47494aa58bde 0x3132720c06d10e6 0x4f2626c4b10e1a 0x1c6a74fc04101ce)) (q (w 0x46c70045958b2a 0x3c2e1b08a989c03 0x1222748ce910a35 0x28b452b4f1b88d6) (w 0x3cb62f78dbc9e53 0x308a3cec79d02f1 0xbd41d983bb072e 0x1c3400e4c23990e))) (q (q (w 0x28f41d74be797ce 0x3a743c98d4c9e6b 0x136631984d88f27 0xb1a74ec6711b95) (w 0x11543034f7380c6 0x3184603444f889e 0x19bc3458c8888ab 0x2b341b282631e16)) (q (w 0x20643fe8be30ff6 0x325a630c6330ffe 0x4846a54f7b8d92 0x1e7452b4d4b922a) (w 0xbf23cec2090216 0x3d441f3870d0286 0x301a0a1c39b07a2 0x1a046794f7d8502))))))) (q (q (q (q (w 0xda41ab8de89f03 0x200c3ef8435086e 0x3e161c08cbc9bd3 0x17f2287c50f1411) (w 0x42c5cf4f878c9e 0x42c0bc4b9f8412 0x37441e34f898412 0x3e2e32e86b09ba3)) (q (w 0x8361b4820d0879 0x4147c6c3870751 0x35ae1c98d6a9f1f 0x3d3a123c33f048d) (w 0x4a4700433f872e 0x22f603a88bc9c03 0x2dda460c0751181 0xe6c5a445678ace))) (q (q (w 0x2dde0288caa9693 0x109a655c0751999 0xe745f8442789a6 0x33361cd8e9a97e3) (w 0x2d82309c3a30c25 0x3c7b14b618c5e 0x2e9e05a8ba69d37 0x22272ac0751ca9)) (q (w 0x1af46ad40898142 0x6ee19581ba8d7b 0x2d82621c5511885 0x12c5d34b618dbe) (w 0x2f8610b8be0974f 0x1af2044c4a50111 0x19b474846bd89ee 0x1b141e3466d88c2)))) (q (q (q (w 0x3a4617a83ba9ab7 0x141a7a7c62b1571 0x7c698450782c6 0x9342fe4f63802a) (w 0x1046984f918cb2 0x2b2c77e81631f27 0x3e561e983b3076a 0x3e5e4ec815f11f1)) (q (w 0xed2796c62f1e59 0x4dc2dd852b0db2 0x16e42d98be69f33 0x1cc207cc0f91f37) (w 0x2a040394f9d9b06 0x278c5568bcc9f3f 0x3e8e02284569f43 0xeec1d983971a75))) (q (q (w 0x38f409184569f4b 0x38f47574fa78a52 0x3eae1ac8be49f53 0x74a792cf251295) (w 0x3e9c2954fad826a 0x50e07781429f4f 0x34e412a80ff18e1 0x31c61cd848684ab)) (w 0x34e630c85f50eb5 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,1338767792904755849467804898082820),(10,128657491853445),(14,128657491853459),(15,128657491853475),(16,1134996176338190460),(25,29233489522750069109102477161628479718023365828614),(29,1523770),(49,1188963496839159812),(50,1188972292932182020),(57,139650862882934),(58,974901),(60,102815948365981),(62,90673421170501635002310673),(63,66498742336053757865033852),(67,1333094629981364262),(68,340316931007193313763440874919893052563589),(78,14942214005766452543494),(82,76472712330718781350584469),(86,140200685936793),(87,30830228135087779023470596),(88,95668115996806),(95,17114341545),(96,53171269989667405922270528087676788742),(99,84628054283725385901482004),(101,17047420968),(102,15975276702193544249364),(103,12544740816812287483957),(104,130857387704535),(105,1044950023857815697),(107,68725181423641),(108,1157551561024438374),(109,4612172453920750567456),(112,414379549934395411),(113,21475368977),(114,15237393441090730926099),(119,117658147291287),(122,9445872497404179644460),(124,4320628671076741273409537705148563),(138,9445872497405522714708),(159,9298208420038216753177),(160,495452587416748077),(161,569517102613229330870981296279),(166,562166742868225056456674742646906604994566),(168,1053962173800874068),(170,10256777031044749778962),(171,212949262803023434589264822288),(173,419240837358325359305824946515857868111876),(178,968378385771675807),(179,819742003801809042),(180,963857191877664914),(181,963870386419859607),(182,534854781218009700555769921681),(184,226503757905945),(193,118757456674840),(202,3501378983537476785389349335626431174881099780),(207,16980598869),(214,8154447271713762754692),(215,75565907348601459046580370),(221,144819869563925909709742006350457067889044539610613908940599214086),(227,3136239252896628293657),(229,175926223028265),(235,102816619479190),(236,3468402265405987995680),(238,3501383072076922303766703468608220092350824471),(242,84628312650750550461325332),(244,17114833065),(255,85837127659277656353087508),(259,25942680003083386629978382538154258800297690316804),(262,175926222757905),(264,1441187618107891729),(276,105563922071704),(279,127008022773910),(286,17181769943),(291,100067035119783),(292,7084364974254520827968),(295,56628406009901),(297,90671207561213339947524108),(298,119997251088368065889640454),(304,89464347790447414392070149),(306,628949709146612946107414847622),(313,1139539363417989148),(314,31132127499067311750717476),(321,98967590600869),(324,127005875314844),(325,1058452027855003802),(328,217903139613398485610763853829),(331,23576599340355015929888777),(333,17181761752),(336,1053963823134769180),(338,9408884439714182324393),(341,138001595719744),(343,99516809453721),(344,1035923583082487970),(345,1035927981128999074),(346,139104060407995),(348,1139548158436941981),(353,107900466539568310081847304),(354,10920940895137110999048),(360,869290396399902854),(361,8560081976655387877385),(362,1040424433796546696),(363,574474000815766656490729963654),(364,139653681987788),(371,212522434585259104270048712509895716488465103276056582),(378,815242252061605928),(382,128654404575399),(385,9335106465116410019864),(386,6247175296520074595593909734342662),(393,71636086715060426458071173),(396,968374537145229351),(403,28683330084255146066559690952770964920185548488708),(404,10920936398135492943908),(413,3800322043400073584676),(415,959366238043398301),(425,1585315453050920992),(429,89464347758918368374235141),(433,1144013822765539481),(439,9445602264932320256134),(443,1148518522240098457),(480,99517815881786),(481,2535563671855190598990178214346758),(485,1396149973036613654),(487,104465887019143),(495,1053962173263904832),(499,104466155389082),(502,14794640053176776130566),(511,1892567),(512,11437512782895235981337),(517,869299743993495686),(519,869299743725060230),(520,9445602261084298018950),(531,76473302842704113206362140),(532,76776124462825844237590709),(533,9334908288042853048477),(534,14021128846213328470084),(544,1148522371134759059),(545,1148548761561784510),(549,973128469113582736099789783076),(551,195720318353475),(554,56523960545033497080037404),(555,887298196832829572),(556,109412279795844),(557,950348591616016516),(558,1022406185653944452),(562,1459212463857246212),(565,116561924366468),(567,21878194247),(568,21878325319),(570,15436792007),(571,229256563753005),(573,1144013822027309205),(574,1071983720075567270),(575,9408663734191557648528),(578,1711436584052105253),(579,117110136520861),(583,562182363670514569638821320455558934183974),(584,3837364157482155810852),(591,14942340130748496445506),(592,2398315447853504561184),(593,923326993851793540),(596,25502392412),(597,3434420939639644749683349256953638294986473476),(598,986377388634980484),(599,1058434982672908420),(601,128657491853447),(604,12544182333624384331796),(609,119697676230361338299924546),(611,8560262144282265190532),(619,1053962173263708200),(620,68724040572969),(621,563015378725634077),(626,4612235516962535129124),(627,8486493147195121516628),(628,783714856385847430),(629,139652338999399),(633,14027423888),(643,7932942225441276723347),(644,10404346509174138716187),(645,981902380739747986),(647,11363613230905243918389),(649,959354691829006472),(663,66498779121444518171295876),(666,208915598639149),(671,12618104422856315822087),(673,98967322140819),(677,77682892722613246647263385),(691,117112082473093),(695,4612172464367923232816),(700,13577290084189959725097),(701,130568489947322884614144026),(714,1711436586065551445),(715,175926223028249),(721,1585315452513681437),(724,32039854998548797636984838),(737,138553297895580),(739,12618536781614682906631),(743,1576312102422495262),(745,911200947159412255368548057136),(746,122610177982622),(747,139652943790238),(749,37782732275078052291469353),(750,1603389776487841890),(763,1148547113166889158),(765,175926222970927),(766,128658297348258),(767,693303852728554668921335259156),(768,3121467),(769,37783433399989785114329138),(770,2398315446753791549465),(773,13134550208724221632517),(777,7010605007461678219411),(779,1612353545167495206),(784,1053962173263577112),(785,8781690634858845773990),(787,77076953924640905016508550),(788,1211514484351868932),(798,1148557006153900166),(799,1603342497420738628),(805,124826092376219787239112746),(808,1067482317055287474),(810,1603350193733214249),(815,1139534964633067701),(822,107606942200097063530242068),(827,84628054382809525573066757),(834,16913375404),(836,17181630633),(841,1648378493627318318),(842,20737663098),(845,139654017663206),(846,131407344877742),(847,5172559199072495879951453772742790),(848,25692072022793869227982877),(849,120960709206164),(851,486445388564701225),(853,1148555908655538335),(858,70126220951332925597876389),(862,3991974965117418985082538829284846701643874308),(863,23958888570),(870,869294795788623926),(881,75565759788164616591442071),(887,17181638825),(892,12544200349672429264915),(894,14757953772948514619450),(910,284375701607084907073009647046406994147816392953593862),(913,7969961829224420925593),(914,11843273600171703156777),(915,17181761749),(917,1153061709319864540),(921,140754468831317),(923,636378257774015594384877731990),(924,11437512780695071825939),(925,4612235509265148346400),(937,14351864145614343290884),(938,1153060607123480733),(939,14499438098204019703812),(940,1825580282690812405835944039596036),(941,14647012050793696116740),(942,14794766178158820032578),(943,14610172612439680614406),(944,15089733908562725355524),(945,15089787958356128956422),(946,463899902033109012),(947,170428463505415),(948,3481897),(949,10367538570177045381128),(950,3547417),(951,117110270763161),(954,3252489),(955,1139531116745236628),(956,3219725),(958,3350797),(959,14351918195407746891782),(960,14462598659850004201478),(961,94912114086816707875545129),(962,193137991266184144307630505990),(963,130568490019389275818967082),(964,8701688575051048747328949752897556),(965,15385134061506068627506),(966,15532708014095745040434),(967,1744450650320982405170890815881220),(968,3252503),(969,623992509487406483174860234876),(970,2810137),(972,3449113),(973,32644834448701628178677777),(974,309521885305853113591891435542),(975,25502392442),(976,3219739),(977,986392784549593245),(979,3350811),(980,3416349),(982,3514653),(983,3547421),(984,15938536383717355175986),(985,3481959),(986,195721056067625),(987,17181614185),(990,2072827),(991,2531625),(993,3547433),(994,3186987),(995,3219755),(998,3121509),(1000,3481901),(1001,3547437),(1003,954862638147510356),(1004,2097367),(1007,3547445),(1008,3568225410830828503389053222119651370225238022),(1010,3449143),(1013,3547447),(1014,3383611),(1015,3416379),(1018,972894631594852445),(1019,89070240825351),(1025,3547457),(1026,14499618272979467206722),(1028,3252549),(1030,3252551),(1032,140754468642973),(1033,1603340847548801060),(1034,14610298737421724516418),(1035,104465886945443),(1036,3481969),(1037,15053020595190753755202),(1039,1387138925356941332),(1040,3449173),(1041,15089787968802563301382),(1042,187475122028636),(1044,3383639),(1046,292182262422707962825824403526),(1048,3514711),(1050,774708206148550700),(1053,756693807639068712),(1054,1387155418165714973),(1058,12550840341),(1059,3514721),(1060,139648849559684),(1063,869292046472691846),(1064,7969961814377993765000),(1065,11437373172956055093273),(1068,1616852746614145072),(1070,729668911339962396),(1073,1035916984536039526),(1074,963859390498111574),(1076,90673421260580225223573545),(1081,810737003167514676),(1082,864780198695960640),(1083,26296534919090384597655577),(1084,1333094629981364232),(1085,819744202422255670),(1086,729666712316706840),(1087,1035926877187153957),(1088,128107467563177),(1089,954852191243370580),(1090,12617996332616766644249),(1091,4612172439626294001684),(1092,292187098716354298092433571910),(1093,1053962173263806516),(1095,4612172455571024486425),(1096,20771398479256600583629474769317969924),(1101,1441187618846335005),(1105,2150098839976533167854894152990724),(1109,65894279507321682803384404),(1114,9445881510102939951297),(1115,140754468700347),(1118,1396149973036736550),(1120,1396149973036736534),(1121,140752924229718),(1123,1387137825308483604),(1125,9335106465118758871104),(1142,58337570662409229239976070),(1144,106115422937111),(1156,99516809420947),(1158,1144030861973692441),(1170,1148524020402372762),(1172,9482495749232052674710),(1183,62870636635070970534658181),(1185,17047560232),(1195,1148524020402372778),(1197,8080529691028858388612),(1206,140200283398314),(1208,25692071982258723265708057),(1215,869290396399935622),(1216,262472003526792244405626601478),(1218,4612235504316674416660),(1225,116559574646868),(1227,10330559522983360274454),(1233,119307212865560),(1234,14647012061241271173124),(1236,986391134744920196),(1238,1148520721598988442),(1240,2548021),(1242,881479806861222348267050516516),(1244,8043699254927503499411),(1246,28413003770751811152420893),(1248,619040749957517312626043273378),(1250,1135024766056366199),(1252,475423685362240215096080089152),(1254,56220954281838906400981132),(1265,175926223028269),(1266,106115422937238),(1267,103374594954741094686318623),(1268,13208337187768711438383),(1269,8117346601489736605829),(1270,117661972496473),(1271,886458763938104537795170590761),(1272,1603350193733279785),(1273,837765198806908986),(1274,100617462063273),(1275,3416373),(1276,4612235516962534981680),(1277,208915598770235),(1278,3449141),(1279,2150158270771006118228631549427716),(1280,864796144299327633),(1281,3416405),(1282,2793793),(1283,17181761751),(1284,169328482099220),(1285,3481957),(1286,139104999022685),(1287,554002134774226980),(1288,25942680000359466078481550488527759928556655788036),(1289,25943270991886960299943602440687693649087540805636),(1290,1148544912666878115),(1291,25942680003081725013854013281011702741382419578886),(1292,11843278096073809510408),(1293,128658297348261),(1294,94569275629715),(1295,7822243745500931227794),(1296,3383607),(1297,2629943),(1298,3383655),(1299,107900983327660189825122374),(1300,17181614233),(1301,3416445),(1302,3121473),(1303,4612235504315533869081),(1304,2924865),(1305,209461327675424),(1306,584378428267149782079415623825),(1307,1391681011582828580),(1308,169328750534676),(1309,3514709),(1310,3121461),(1311,37783433354950488090910740),(1312,169328482099241),(1313,140747689607192),(1314,141304223957016),(1315,169328347856941),(1316,1387137825644060713),(1317,12987070829527897997341),(1318,8707655931444088512657),(1319,886458763938104537794700689430),(1320,959366238378950813),(1321,23575750763100529028571140),(1322,15237560108916392214578),(1323,1711436586065502237),(1324,990910679572750483),(1325,569517404586402787651837141139),(1326,11400484171913575448596),(1327,13134568226420125245481),(1328,999917878962200774),(1329,963886880704618580),(1330,1126024166355148978),(1331,102763306745121806009704468),(1332,1139548160517644445),(1333,1441187617638162457),(1334,100065961246871),(1335,1139537713412137123),(1336,104465887043734),(1337,12986931214640713572381),(1338,14295670931),(1339,3121521),(1340,972895731307823254),(1341,7708078285741688073339318464585778),(1342,819744752983539863),(1343,3468384246609432002585),(1344,17047126135),(1345,140754603188460),(1346,117110539198617),(1347,238048629882912),(1348,7896030720147173081234),(1349,138554237493404),(1350,2150158270771006118235229424582662),(1351,7464194160628172102771762962612230),(1352,534855084482612888824553070738),(1353,17181630677),(1354,1004422574141300882),(1355,2548009),(1356,1657385142991585325),(1357,837758600931737658),(1358,3449189),(1359,7859114700806403817619),(1360,954858789118541908),(1361,139103791751321),(1362,1603340847884378153),(1363,12550840484),(1364,92919873962120),(1365,959367336212717704),(1366,2629941),(1367,12147957907),(1368,87971199107208),(1369,7859128224799693914259),(1370,3416365),(1371,2629933),(1372,1900697),(1373,10478313601414578995212),(1374,1126026914529951907),(1375,990912329042010260),(1376,1769641),(1377,1384601),(1378,12148048035),(1379,84122707067016),(1380,6899906537418279641241),(1381,12148088995),(1382,3416421),(1383,3023205),(1384,869292046204256390),(1385,3121453),(1386,8560262136582059917444),(1387,9372085530456936251565),(1388,824256599149428880),(1389,105015240040582),(1390,7969961814378463568008),(1391,869295345141858454),(1392,869295345141883030),(1393,815249400699977861),(1394,37782178872765186853543961),(1395,238048629997593),(1396,963875885588340800),(1397,1764762774112797123438590556241924),(1398,70125667260751747770007684),(1399,9445881521099196866743),(1400,57430728737258116637507642),(1401,16980443329),(1402,1900757),(1403,1745065),(1404,139104999932097),(1405,4612235483973226405900),(1406,1878069769794691092),(1407,208915598639163),(1408,208915598884909),(1409,1040450275608510614),(1410,815240603533221912),(1411,1148518522240098454),(1412,2398315446753187594260),(1413,3456776132010745004018079223040450416768843780),(1414,99517413482644),(1415,16980312257),(1416,1035933479626268736),(1417,1535756613347213332),(1418,195720318050340),(1419,959353042561581192),(1420,140204712984792),(1421,104465887043750),(1422,140204713033918),(1423,117110270763165),(1424,1148524020670529670),(1425,15384998937023700443156),(1426,1441256888481480736),(1427,841892317396766186440424194068),(1428,6085460710890110692861538700902412),(1429,208915598770205),(1430,17181253785),(1431,140200283398294),(1432,8707655931444424056965),(1433,1441187618846335008),(1434,16845856892),(1435,11437445230550092947478),(1436,1148522920890466438),(1437,8560262144282265428104),(1438,12282405012),(1439,140204713132252),(1440,1126002723462176941),(1441,11585104753182225391642),(1442,16980123817),(1443,140204713017537),(1444,1126002723462045853),(1445,75564763632451740893315206),(1446,208915598639155),(1447,941357886042505367),(1448,14056981982504316190740),(1449,37782326356633139330547744),(1450,11400650838089365364756),(1451,196266382737444),(1452,562982392571396116),(1453,1153060607592185900),(1454,103367511432038939215175702),(1455,17047478427),(1456,1612349146650828841),(1457,169882936098924),(1458,2535571098588731946571302363709446),(1459,6494033130150792765585),(1460,1657384043480096785),(1461,37783433354946639397421081),(1462,13135468948547038519332),(1463,169328750534692),(1464,14352044320389790793794),(1465,1076457628526428294),(1466,1387138925356982292),(1467,459406197741830160),(1468,117110539198621),(1469,1139531116543770772),(1470,15503917225),(1471,1004400035360940166),(1472,193137688850243785514731831302),(1473,972865490979594373),(1474,1387155418031357977),(1475,32039854998548796428886020),(1476,4612235516959917473817),(1477,57430876315712655801376914),(1478,10920936392637465042980),(1479,14021128846213328470052),(1480,1396180759362289671),(1481,4612172442925231693872),(1482,11437445230550093021225),(1483,968374537145335961),(1484,1387141124380270633),(1485,11400650846886532186148),(1486,2629913),(1487,217903138986249718401572478998),(1488,472919693773339706811528429588),(1489,1783485381862867010),(1490,3514649),(1491,23576857594766550171230217),(1492,128655344099495),(1493,11437512782895236112425),(1494,391859900516835353),(1495,102761941677051505598177305),(1496,99517413359749),(1497,968378385771675801),(1498,139104060408001),(1499,175926222913565),(1500,105564995911839),(1501,2398315442904896897044),(1502,17181630617),(1503,2793753),(1504,421996660355358394052522362193109764456468),(1505,175926222856224),(1506,1582191373794443236556237485244420),(1507,15385138550811373772820),(1508,2097305),(1509,17181950038),(1510,169328482099236),(1511,1441187619047448601),(1512,126034354013955922254266373),(1513,102762089264516544363667481),(1514,1040435979809603753),(1515,75565722854139123649912966),(1516,10330559522981481201684),(1517,99517144924204),(1518,12544339963460102823956),(1519,11843201542577665228825),(1520,414379548592291857),(1521,3449129),(1522,31434469602905265302405128),(1523,8043699253277296402579),(1524,26296534919090384597680153),(1525,12544348968460132958228),(1526,102816485318825),(1527,108864805871769),(1528,1040449173949014168),(1529,4612172464367922995236),(1530,7969952814327443783828),(1531,37783433282890696774795284),(1532,209460656513044),(1533,11437512780696078565398),(1534,208915598516253),(1535,10330568524683446263828),(1536,3984960620922673635364),(1537,26598766324441800062976008),(1538,139654889930944),(1539,102816485245076),(1540,3136239255646816641032),(1541,26296534932601183614009369),(1542,16020111928430140967780360),(1543,8006589573104699326596),(1544,118211794935829),(1545,208915598368797),(1546,562979093701009416),(1547,27808540860944495759736852),(1548,1582191373794627735529869023510532),(1549,1139539913844867250),(1550,9371761236095836373138),(1551,99517413400709),(1552,114362364010649),(1553,815243902067245096),(1554,8117346601489669456017),(1555,1387141124380196884),(1556,1441187617906696217),(1557,193132549882357630730099539972),(1558,131403183644834),(1559,972895731105652759),(1560,1126004372997906579),(1561,15385147558010628513860),(1562,1148522920622030982),(1563,1126004372998037667),(1564,1387138925357015081),(1565,954846687443263509),(1566,118761685926023),(1567,995415928669397190),(1568,7010587002409554411578),(1569,1531271707766464541),(1570,257507548283359593711190442004),(1571,463042169349179571497212215443),(1572,995415926924337330),(1573,11437445230550093045801),(1574,71031402507378471101235346),(1575,9445881513952169935035),(1576,10256772556582583205911),(1577,415961757322706005379592093700),(1578,1058450378587562157),(1579,1148524019462701190),(1580,102816485187737),(1581,1153061707172241598),(1582,954862087989067925),(1583,419240837358325359305714266051415610802180),(1584,11843854657433037545513),(1585,623997344674162589130818617468),(1586,1153060609606901933),(1587,968378385771675795),(1588,1603340847951536164),(1589,779215655408902277),(1590,579412159930207684309101592716),(1591,824256599484997779),(1592,959369537249517725),(1593,1148548761762881719),(1594,619024730103798259121615159430),(1595,940928126220059082455077281833),(1596,114860497212360430954651668),(1597,6715430084533320859676),(1598,12148121763),(1599,2097383),(1600,10478313619556520902676),(1601,130857387704486),(1602,990909029164490905),(1603,12147990675),(1604,59156649995001022158925769904367149092),(1605,228702781161497),(1606,797232803100295327),(1607,26598766346968594762637317),(1608,1603338648861122601),(1609,3984960620922673668137),(1610,9445881489758753128582),(1611,421969742677092898114105378711087295365124),(1612,1612345296145539113),(1613,6899870508621260685452),(1614,17249050688),(1615,1657456061760471088),(1616,17247993920),(1617,3136239255646816829469),(1618,1585389670555648032),(1619,3136239260594954739737),(1620,1153060051394281558),(1621,25691703047370651400871958),(1622,15385147566806989709348),(1623,1053962173263855674),(1624,17181761705),(1625,94569274712101),(1626,1582216129874555527191914881269764),(1627,16980344896),(1628,17046904934),(1629,1053962173263740972),(1630,1387155418031472665),(1631,12550840357),(1632,15975276702193544249352),(1633,17181941980),(1634,2398315445104255696916),(1635,208915598639181),(1636,3122224120148755144278218918196238449356472324),(1637,10330573020586223763473),(1638,1126002723462176918),(1639,1900759),(1640,1761385),(1641,15053020596840490975298),(1642,1787942247279435780),(1643,1603406275134947364),(1644,9371999959316109738182),(1645,12282405028),(1646,1531270608053313561),(1647,69520282108335583481053334),(1648,7084373982552615551020),(1649,954852741670437013),(1650,99517413433477),(1651,65590978024156064744931474),(1652,69519986951421555606069398),(1653,292182262238226999191393189908),(1654,1878047779360841753),(1655,1445702215133274137),(1656,1932095923363184672),(1657,1053962173263822902),(1658,963857191877664917),(1659,7896030720147173081237),(1660,13134568226422138445865),(1661,175926222913561),(1662,175926222856217),(1663,563017029469773844),(1664,1603340847884443689),(1665,2398342471100066373652),(1666,729669461565677652),(1667,3800344561398210437140),(1668,1387176308752285716),(1669,27404360062709763976092039114932252269254893764612),(1670,2398342471100536193044),(1671,1261056275853246471),(1672,102767181133343787298562073),(1673,1148524019731210374),(1674,128105990373440),(1675,4612235518062315241520),(1676,16980287681),(1677,1531273906991308820),(1678,195720251244580),(1679,1860053724232704050),(1680,12987070829527696670745),(1681,1387155418434150425),(1682,1441187618846269481),(1683,1441187618846138393),(1684,1531272257522393108),(1685,12544182333624451440660),(1686,193519952715808),(1687,76169410734920284942778409),(1688,9224173766658688598148),(1689,202317119479856),(1690,108203214755541697383677987),(1691,15237830327094399754299),(1692,540427884016843510856642487596038056099844),(1693,815240603533221972),(1694,27039018123548654524898678108195250227855455551494),(1695,175926223028253),(1696,84628054292737532555853841),(1697,119988322805680797674160132),(1698,1603340847951454243),(1699,105564659392553),(1700,1153061709118554175),(1701,9297974253752610160668),(1702,1135035763589218428),(1703,3791275061817783478329950221978200104230764548),(1704,1441187619047464985),(1705,8276064954694311554513083642109972),(1706,10920940892388331823109),(1707,886463599936530901493638414374),(1708,89464347821974261319671843),(1709,11437535333329435811862),(1710,9445881489758954430598),(1711,19647221523255592023654417),(1712,425883413369146834369548369936),(1713,31060032041904160473561125012703293039438213578768),(1714,202317388120143),(1715,1396215947962236935),(1716,1531274456747122755),(1717,99517815881782),(1718,1148524020133937302),(1719,1441187617638129681),(1720,2335001),(1721,11437445230550361497641),(1722,1387155418031472645),(1723,815244451488366616),(1724,1603350192525221893),(1725,13135468946345599344676),(1726,11585104749882549493786),(1727,1603340848153296964),(1728,1711436583582261277),(1729,1139541012483776675),(1730,84628054184642345204613125),(1731,1135024762164011111),(1732,139654889922625),(1733,1148542163887808695),(1734,8486317514509389709340),(1735,37782178872757490272149529),(1736,562985691508973593),(1737,4612068860133802057753),(1738,1801492083791020062),(1739,128105185067060),(1740,453140762884022259545769967701),(1741,17114661057),(1742,1585335794015608849),(1743,12544200349122673451028),(1744,100617461989524),(1745,1040450275608289427),(1746,55012803243485373355442204),(1747,6678496062888065990684),(1748,57430876329225099252514856),(1749,4612235514761900826665),(1750,7895936133009253769302),(1751,63140865294122556224637279633997430790),(1752,70126220951332925597876386),(1753,13134644787615803744297),(1754,169882935853115),(1755,689133215486844949),(1756,563017027187785769),(1757,9297888682611179692156),(1758,4612235514763108786217),(1759,7822243745502072119380),(1760,12147916947),(1761,140202028310681),(1762,77078245444446037107785886),(1763,208915598762029),(1764,9445881521098995515567),(1765,4612172457769041264672),(1766,126458199982199),(1767,1022435876964696212),(1768,7971754532725210340484412470247428),(1769,56628540186665),(1770,6287752498754880331020211216056324),(1771,1761449),(1772,100617462005910),(1773,84628054184646193965113349),(1774,1153061709118038183),(1775,819743653069250706),(1776,122060220833990),(1777,25692072022796068251238425),(1778,3023169),(1779,96722035251742287713402889),(1780,1072079650509884789125405712390),(1781,175926223028255),(1782,175926222970911),(1783,14056968488198980911154),(1784,1135009372893569078),(1785,2097321),(1786,117112082825364),(1787,17114833112),(1788,108203214755541699262816303),(1789,140754468831419),(1790,2097365),(1791,46528334626510558578775799597560414224),(1792,729669461565677620),(1793,17114833128),(1794,255035295425001064963810598944),(1795,9224430485583491866778),(1796,1148557008368713906),(1797,980554899980744526055151501318),(1798,7896030721796641939608),(1799,3991974965117418967746239495816759563348213764),(1800,2393557092557860895820887300947988),(1801,9297911205007094595708),(1802,1445715960774066224),(1803,76472638606797828695203973),(1804,11400637341584805478450),(1805,309511609325692414002767011862),(1806,118780098020886115820675078),(1807,3984960626420701569065),(1808,1878047777414856729),(1809,1582191373794627758048966672064521),(1810,9297974262550314066044),(1811,3210116305033915342873),(1812,7969817686545936883848),(1813,103065279977135281921474630),(1814,292182262422707962826025648148),(1815,28413003770751811152224276),(1816,175926222856209),(1817,1153027618821611665),(1818,53171269989667405922270528087676813318),(1819,25390246427773483714920452),(1820,16980123801),(1821,85767678656540),(1822,990910679573217413),(1823,815249400431583365),(1824,453140462202256012408494563380),(1825,92919202234396),(1826,99517748977817),(1827,1441187617906696224),(1828,990910679707459780),(1829,103367511432038939215175750),(1830,85837127704314202382565381),(1831,20771378191892214460268510194447024134),(1832,15436816583),(1833,65289927305006456155340949),(1834,2535603287448121600099510995271700),(1835,9335106465120168443968),(1836,195720318345252),(1837,7971754532725210308949869229817860),(1838,17114529985),(1839,9482702919763586662558),(1840,7969952814327443783833),(1841,3984960620923009237033),(1842,25502392427),(1843,1126004372998103194),(1844,208915598630941),(1845,196271215050844),(1846,453140763732585997735291535452),(1847,968391031162069145),(1848,1044943970637488137),(1849,12987070829527897972761),(1850,63140865323836744350787136037151031302),(1851,120960574963860),(1852,120960574455955),(1853,990910679572709509),(1854,855784545655709849),(1855,25502392411),(1856,57733070796056225020788876),(1857,229256563998828),(1858,208915598770267),(1859,139652943814814),(1860,208915598770227),(1861,9371914380475614281880),(1862,391859900382593053),(1863,12987070829527696941081),(1864,815232906212769832),(1865,95668116070537),(1866,126035128867282862048190484),(1867,7969952806079965593733),(1868,12550840468),(1869,6420228132309881241733),(1870,4612100391928666128416),(1871,7822162666963474768021),(1872,96768365985945),(1873,7896071203610115440665),(1874,4612172464365305741348),(1875,1035945574925262912),(1876,1053968771273293926),(1877,819747499144962088),(1878,195721459195940),(1879,544758907139085341769740632196),(1880,8634058123378244501636),(1881,98967388602420),(1882,309512818362205997277420748820),(1883,37782732306615895811457044),(1884,954868685662224433),(1885,141298787909676),(1886,141300130086976),(1887,1157530668894224433),(1888,56523923674059506352947252),(1889,702645113142878232),(1890,140754468946013),(1891,1878069770264682516),(1892,99517144924293),(1893,1139515171880214682),(1894,1053962173263945860),(1895,37782916756040584928665625),(1896,842272647462354972),(1897,7822243745500997779500),(1898,1058467422695686300),(1899,99517144998021),(1900,1144013822497169554),(1901,12483272827),(1902,1135033562149388407),(1903,1661896990164615260),(1904,1053962173935091798),(1905,982944340424173133789904551940),(1906,1040432131183288470),(1907,1022575348745992497062811754531),(1908,8560081978854747472005),(1909,1044930232648343685),(1910,8560329682332482404521),(1911,68727664861220),(1912,175926222888985),(1913,1148518522240229545),(1914,12282380423),(1915,534854480019477870189562626146),(1916,9445881521099197071574),(1917,1387137825644060692),(1918,12752183431),(1919,75566202636138020875944082),(1920,129207449059484),(1921,1153060609606934763),(1922,1153061709319815390),(1923,141301472264276),(1924,100617260679327),(1925,1657385142991724589),(1926,1144053409278304469),(1927,195724143730791),(1928,195719982391341),(1929,102816619552937),(1930,104466155495590),(1931,106115422937254),(1932,139650124816541),(1933,65289816615538114251784324),(1934,980545228057575189967366504454),(1935,8117553783565471350924),(1936,118211795853469),(1937,9445881505694423179319),(1938,9297974255401676275756),(1939,1135006623242363004),(1940,1445724208050642973),(1941,208915598770253),(1942,563017030543188009),(1943,208915598860396),(1944,10330573020586223779857),(1945,1153060609606770845),(1946,209460522156052),(1947,140754468946125),(1948,17114833101),(1949,176475307679785),(1950,2398355982999265607721),(1951,2398315446753187569689),(1952,66498004335678723170951316),(1953,9335106465118087782454),(1954,9224214310602019152016),(1955,9372085528807870251165),(1956,1892505),(1957,15436415081),(1958,1396170314471628838),(1959,1253481),(1960,9224407969235226517672),(1961,972863841443676305),(1962,8486344547653301584022),(1963,11437373172956055117849),(1964,846786653429897556466059370521),(1965,562997787881807901),(1966,17114833049),(1967,810740296265924657),(1968,6235706646178032681105),(1969,75566497784037700388667526),(1970,815249400096039045),(1971,7822234731705210650708),(1972,7084364968756828586048),(1973,972895181216448648),(1974,6752301060730723270792),(1975,1603421116864192565),(1976,139648446472277),(1977,6004246906455479508353444831428612),(1978,32946327948270095409659908),(1979,972861642219094151),(1980,9224196293453992312964),(1981,421969743103053211560917403290236396634116),(1982,842272647731642501),(1983,534848131240499553913602703496),(1984,76473302901278405414985782),(1985,169328347815956),(1986,1387155418165714969),(1987,130307564789922),(1988,84628054382822719511273494),(1989,1657454962383061040),(1990,169328347611155),(1991,169330495365139),(1992,15436898475),(1993,75564431509987572977909894),(1994,75565796681650565188829353),(1995,9297983254902872915992),(1996,1139529467276206237),(1997,8154420250116200046739),(1998,9335178522164785946787),(1999,139650863104153),(2000,2398355982999265583140),(2001,887299847174111366),(2002,99516809453652),(2003,66498890031626627358892166),(2004,66498890031626628634001542),(2005,31434469589394466420293640),(2006,8117526747124300087429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2186952 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e1cd814307a5 0x206a7d5c2631f55 0x1644334c67d0cd2 0x29461ca8a509f5f) (w 0x162e2a68a6d0b15 0x2dba302c3610c09 0x2b2c4414fb184ce 0x1e7a7d9ced7190e)) (q (w 0x3ede3fd8fb59456 0x2ac1a28cf514e1 0x3d0267ac39319ee 0x394c53681f91d0e) (w 0x15162398b030a8a 0x252403c8be710c5 0x3a1e13383ae97cf 0x38f429484671d99))) (q (q (w 0x296e00d8a5a9d9b 0x2ade67d8ab70611 0x3d061c98c871511 0x2fdc301838f1c39) (w 0x38be0858e2e871f 0x3e827dcc23f19ed 0xe4c5d94fa184da 0x5c007887c9f77)) (q (w 0x3efe08b83ae9f7b 0x1d6c4d28259074d 0x46413583ae9f83 0x218a7e2cfc11f87) (w 0x386451c4fc780f2 0x1c347034e198706 0x165637a85949c0f 0x1152663c5a7198d)))) (q (q (q (w 0x24cc220845585ea 0x9441dd4fc991fa 0x1d727e5c3bf057e 0x30cc6b486f3097e) (w 0x1654501871b0e42 0x2e746b744bf9456 0x331c6b14d419a82 0x28ac3cc85951cca)) (q (w 0x10f43fd87fd1406 0x3b447e48d4106ca 0x358e2ab884507e6 0x348657e88411a41) (w 0x34825e1c7fd1785 0x21164228d6303ce 0x1fec74c80fb15f9 0x2116422832b087a))) (q (q (w 0x1e763ce86c31c35 0x2f401284c5040d 0x1db43d7817f037a 0x295c3908bdd104e) (w 0x1e7402685ab0216 0x9426082069ac7 0x5fc0de851d017a 0x224c3b687af1042)) (q (w 0x16ac0858d631132 0x295a3cec79d009a 0x1fec5018a2b17ba 0x16ac085879d087a) (w 0x295e42285570f3b 0x10f26b1c10b15f9 0x358c3fd8a570656 0x9bc3064845908a))))) (q (q (q (q (w 0x19f633e87208c1b 0x3f2a52bc3611089 0x2f8c6a08c0301f6 0x3506030843d0ffa) (w 0x295c6b1c67301b5 0xbc0414845908a 0x1b6a185c30b0612 0xfa42858c2d049a)) (q (w 0x1c2c3d18c310e82 0x10411f8848849b 0x295e0778a708a17 0x19f2422c2151089) (w 0x2334546467d8b4e 0xf3c6984d699356 0x2b8a6b7c1331b4a 0x161c54a4ae38266))) (q (q (w 0x36962ce8534952b 0x155c69688411456 0x2b8c6984e1b842a 0x30c470d8d61186e) (w 0x26c04c8095072a 0x231424d84990926 0x34826b0c9cb0e16 0x8546b0890b0216)) (q (w 0x21161f9884509c2 0x2474481827b18f5 0xd846c989370f3a 0x1c6c44c8803087a) (w 0x25bc10a85570b3a 0x31ee1fb83f50dee 0x29c43a185410dd1 0x35bc13f8da08a83)))) (q (q (q (w 0xe4c1e788171a62 0x334435843cf836a 0x22543a388190d16 0xd84339871b0b92) (w 0x8542ab859d0e76 0x29c40b183cf1846 0x14340b78163143e 0x3346538803b0dee)) (q (w 0x18742ea84b10d39 0x1d043738ddd03f2 0xe4c1e88a710e86 0x12c43298dc48c3b) (w 0x3cc0b086db0bfa 0xe4c5ea8817079e 0x33fc43240f394e2 0x39c020823f02c3))) (q (q (w 0x334459e8cdb01f6 0xf44538803b0dee 0xfcc63d8d930726 0xf3e422803b07ea) (w 0x122a329c7131b11 0x2f5416682cb08ea 0x9944a68c291266 0x3ec48b845f1b42)) (q (w 0x13dc67f8ae50a2a 0x17ac276865313b6 0x225c4018821108e 0x167438d88991126) (w 0x1bdc38982150aae 0xe4c1e888db0076 0xec1fa83cf12f6 0x842132c84507e6)))))) (q (q (q (q (q (w 0x26fa108ca8d1cea 0xea165c4df1c96 0x2f621e7c84518f6 0x122e07d8afd0f2e) (w 0x194e10a83611ac5 0xf4c0a2848b1679 0x99436983f3079e 0x6841748d7c84cb)) (q (w 0xf3e3b5817c85d3 0x35a2245c14f14b9 0x78c708476b937e 0x1bcc108484583b6) (w 0x35c4a742118dea 0x21cc0378ee898f7 0x240431d80791862 0xd347af89350f3a))) (q (q (w 0x22644018cfb1de2 0x8542ab859d0e36 0xec38583f312b2 0x35c1328c7b07f6) (w 0x28ac663821080df 0x17ac42588411006 0x8542ab859d0b52 0x1bcc4ac88ad12aa)) (q (w 0xfec03780d70dea 0x1be1328c7b07fa 0x399473a8d5f1519 0x25bc57f85950b4e) (w 0x224c08888b112d6 0xfd44a78d2313fa 0x99403783f707f2 0x8460a28b2e80df)))) (q (q (q (w 0x2f545a08c550d39 0xe6c1b08f5f126a 0x31a2d3c26507e6 0x224c73a40c783b6) (w 0x2d0676387fa8f3b 0x343a63dc1e71089 0x154c29985c70f2a 0x114471580ce8b8f)) (q (w 0x2cc4760479580ea 0xd347af89350cba 0x33ec77887210a0e 0x42c4018a2b1202) (w 0x3484425884101f6 0x141e2ce82151d1e 0x28ac25f85951b29 0x1d1c2d3843d0ff6))) (q (q (w 0xfcc28385c903ce 0x155c10a895900de 0xec132895f0b3a 0x55c3ba8dfe8a0f) (w 0x33ec07186f91c16 0x200c3b68821108e 0x1c6c44c8893112e 0x1bdc1fb83f91b26)) (q (w 0x256403783bd0a0e 0x16742ab8215115a 0x132c49f450784ca 0x2360468af11662) (w 0xf4a265c0d70a0d 0x141e1cd816f0dc6 0x14cc03783f312a2 0xe3a2d3c2650996))))) (q (q (q (q (w 0x5f43ad85370be6 0x3674529875f0f02 0x225c3b688471b26 0x1c6c080810f1132) (w 0xfdc1fc8cff0e76 0x8542ce85a70dee 0x9944ac88ad12aa 0x35c265855309ee)) (q (w 0x43c6c98a52871f 0x3140ab817902fa 0x132e2ab8215087a 0x2b9470e87a505d1) (w 0x172c1f687811302 0x132c06284f719fe 0x211c37c85eb087a 0x1fb4401876d1042))) (q (q (w 0x223444c8893112e 0xfe425a873b0e36 0x8542ab859d07ee 0x22b44aa89511116) (w 0x1bc403783bd12b2 0xe3c38587070e12 0x2592037c0d704ca 0x1bc13282e981ae)) (q (w 0x1bfc385898c80df 0x195c00f89c084cb 0x1d0479b872f0ba2 0x6e21c7c3e90e86) (w 0x1d241c744cb8b3e 0x252c1b081c6871f 0x71e7938bed122a 0x18c414a86771a71)))) (q (q (q (w 0x2894072879908de 0x1ff44068edd13ba 0x33ec3af822f0ff2 0x91c49883651a82) (w 0xfac0c98a6d038e 0xe541f9816f07d2 0xfec4d989c711aa 0x1bc10a897907fa)) (q (w 0x5320e3c06f04ca 0xac28c86c30d8e 0x34a42e785e914a6 0xfb441c8d1b02fe) (w 0xfcc1c781c6829b 0x71e1ca806f04ca 0x1cbc32b8c491dc1 0xfa43a48b1d1e72))) (q (q (w 0x9941f981c713b2 0x820e3c39500de 0x336c0b180410482 0xe541f48a71167a) (w 0xfcc1c7806f07e6 0x8be1ca806f04ca 0x8bc4ec8a571d95 0x1bc1f9816f038e)) (q (w 0xbac0018064838f 0x1d7c3ba817f029a 0x2732117c09d0f92 0x71c01d4247845a) (w 0x1cb4627888a838f 0x1d0c2e887491e72 0xfcc03789630e92 0x9940e3895f12a2))))))) (q (q (q (q (q (q (w 0x336a0e3c55700de 0x29c40b18b3d1c26 0xfcc4bc839307a2 0x258c0e383f513b2) (w 0x170c03f42eb80de 0x1d242a0438f8452 0x1cb43268cf28a33 0x15062e88f390a6f)) (q (w 0x67c3a48b1d0e86 0x18cc13182c08b4f 0x67c28c85a68bd3 0x169e00e8f628a33) (w 0x14661f983f50a31 0x211c3d2cec50bc9 0x3d7c67d893f9002 0x172410a819f1d66))) (q (q (w 0x71c28c87490e86 0x14661f982eb033e 0x25d452bc7490c39 0xbac0cf851912be) (w 0x155c0e383f507e6 0x28840728b0a838f 0x35043fc805f1c46 0xd940c98cfb1806)) (q (w 0xfcc793893107d6 0xff41fd89b3138e 0x1bc1fa898d072a 0x168c17340e5842a) (w 0x6f428e8ef101c6 0x1ea450187fd1086 0x3e242cf87970f32 0x394175c9150216)))) (q (q (q (w 0xfec0a78265042a 0x14cc4bc89c507ea 0x1bc4e388d50aa6 0x14661f98e6681cb) (w 0x38745d382e104a5 0x211c3c08bd906a6 0x20040308ab50f32 0x3bc460187fb0ffa)) (q (w 0x3cc4a58ebf1262 0x235421781b51c4a 0x8541de89b3138e 0x26341fc83f70c3a) (w 0x5140b780ef0a32 0x1bc1f9839314e2 0x14644c683f705d6 0x5144e388d5042a))) (q (q (w 0x1bc1f98a7101de 0x172c2bd40f382de 0xf7417089ff0b1e 0x3684128830705ca) (w 0x2f6407d8101021e 0x300c55a8799174e 0xd843fd87fd1006 0x6d4712894b1de2)) (q (w 0x271c46a855309ee 0x5141c9806f1366 0xfe41fb83f314e2 0x38c1734101842a) (w 0x1ff40de851d1de2 0x1e5c3cc87a91406 0x24540858f890b3e 0xfdc25a82150202))))) (q (q (q (q (w 0x1c2438382651a9a 0x29c40a280f30de2 0x154c29983f301ca 0x258c4e388d5038e) (w 0x6c77f40e580de 0x19347a140f38496 0x14da080c72f0e5a 0x38bc481410f9e6e)) (q (w 0x2c743a185c90202 0x13dc1f9814f0e92 0x169a129c19f0aa6 0x3cdc32b82e78966) (w 0xe5476583e90b0e 0xf76676879685d7 0xfd408089031f12 0x1d0c3a082eb0076))) (q (q (w 0x67c2a984f707e6 0x35c4265410184a6 0x94e10a810b1f12 0xfcc52b87490201) (w 0x1a72080c19f0a66 0xb9a175c6570686 0x193417343438572 0x316c28ccf370e5a)) (q (w 0x10f229bc7410e5e 0x17242a98365127e 0xfcc0cf87490e86 0x4040f4891b042a) (w 0x25e2072c1c701ca 0x17f436d410187ea 0x2da450685ea838f 0x294c0bf457b89e2)))) (q (q (q (w 0x169e3a485368b47 0x2a3a116c0d50459 0x13c42f5461d8c5a 0x4441b2814c8caf) (w 0x211c51d8ba50faa 0x8ba0a6c2150fba 0x2f44b8822f86ca 0x44410a8c09087a)) (q (w 0xfd403789c711aa 0x1f541c083fd07f6 0x1f744238a3b174a 0x3947c289fd0ffa) (w 0x210e2ab80e5175a 0x25e408883f30bfd 0x6fc046493f80de 0xfa41f587930626))) (q (q (w 0x75422f80691662 0x24c46318c551696 0xd944a58b81175e 0x3bc407186cb069a) (w 0x280c3fe8cbd087a 0x24fc3cb879913ee 0x235c46a83f307b6 0x8540378979138e)) (q (w 0x1f745d285fe811b 0x6fe08883f31a46 0x32f40bc83850f1d 0x1ff44fb87991f1e) (w 0xcac647843d0ff6 0x26cc46a8111012e 0x167c591409780de 0x23449f89150f2e)))))) (q (q (q (q (q (w 0x4440df898d012e 0x210c4bc855701ca 0x3882046c06f042a 0x1fec6478097934a) (w 0x101407183690fe6 0x26cc4e388d51702 0x353c3c341d580de 0x1b14364838513fe)) (q (w 0x3e3c65e8d1b1a56 0x1fec40189f71406 0xcbc5848c8f087a 0x6fc0ea83370656) (w 0x25e44d989c711aa 0x1d427b8c7b1086 0x444046806f0aae 0x168a046c21501ca))) (q (q (w 0x271c67d80e306ca 0x2e9406389fd0ffa 0x155c1bf8cbd0fba 0x26341fb80e50222) (w 0xe7c01080230736 0x1bc4218979073a 0x6fa046c215011a 0x9941fa89790da6)) (q (w 0x155c03780e5011a 0x25c3fd408d842a 0x1014071805d0fe6 0x192452a405d9702) (w 0x1f1c00484fb05da 0x1d8c0ab814d1aa6 0x25c405e8a3b0f02 0xe0c68687d50fba)))) (q (q (q (w 0x31c03a805d1a46 0x176088817f02f2 0x1d243a185c90f49 0x211c1f9808d033e) (w 0x25e0728f850fba 0x23404b854f1bed 0x25c2a08974812f 0x1d243a18b1d042a)) (q (w 0x25e04683f3033e 0x14da0a6c211132d 0x6fe3a481578736 0xfcc046819f012e) (w 0x343c696805c83ab 0x155c06781110aae 0x25c1de850d02de 0x211c51d8ba507ee))) (q (q (w 0x75401d8d230fba 0x43a04bc21501ca 0x53c58e872f18b6 0x172403a811119d6) (w 0x2340cf87490e86 0x33e04b80e507e6 0x2ddc6a985f51dcd 0x154c3b18aeb151a)) (q (w 0xb2c395865d01c6 0x16342cd858f0a72 0xa444148a3b0ffa 0x1f543ee89fd182e) (w 0xec1fb8d230706 0x85467580cf037e 0x154c2e388450f2a 0x172404b853309ee))))) (q (q (q (q (w 0x1d2458e87430d16 0x1d4088808d033e 0xfcc286816f01ca 0x33ec071822e811b) (w 0x8544e588d91de2 0x2345e540978aae 0x3964a186e6819f 0x1e5c67d832b00b9)) (q (w 0x26dc4e588d90ff6 0x1762ab8215011a 0x43e104810b0371 0x253475f866f156d) (w 0xee416c825105ee 0x3b2c21781c30b7a 0x27841f482db1892 0x29ac14b41c3872a))) (q (q (w 0x1fec0bf851d01c6 0x1eac3d487991042 0x245c085810f821e 0xad40c9858d0386) (w 0xfec1fe803b1d96 0x272c1f9897b07ea 0x85404689e1033e 0x75603780cf0aae)) (q (w 0x58c66d850b1679 0x7541c98a7107a2 0x75604689db07e6 0x1f543ee8a3b012d) (w 0x31c1fa83fb1f0a 0x1fec3cb884100ba 0x155c398858d1646 0x44403789e1033e)))) (q (q (q (w 0x75604681d512ca 0x253475f8cbf156d 0x194416c82db0d02 0xec1ca87a307d2) (w 0xfcc217897b07ea 0x2344f0865d033e 0x35ba108c06f019e 0xf44117cc87047e)) (q (w 0xef41c98cdb167a 0x67c1f989170422 0x1bc04689e103aa 0x3b2c0c9810e8423) (w 0xfd41fd83fd0076 0x27844e583f312f6 0x155c10a806f011a 0x1fa087c59f0216))) (q (q (w 0x43c1c984291f2a 0x5bc10881b50452 0x67c1f9850d085e 0x33c0ea872913b6) (w 0x33e037808d13c2 0x25a087ced9154d 0x2e9451d88470ffa 0x3e143ea87dd13fa)) (q (w 0x4441fa83fb07fa 0x25e04680cf12ca 0x3dc4215826d1299 0x2c8c6918b85131e) (w 0x25c4bd805d13ee 0x33c4b2811107e6 0x1bc2ab808d13c2 0x10407984ae80bb)))))))) (q (q (q (q (q (q (q (w 0x336c59e8f41190e 0xb641fa897b0726 0x16f40e185b5131e 0xfcc286816f0e62) (w 0x1ccc299819f11b6 0x23403789e100ba 0x33ec1958b80812f 0x305c3fd838301c6)) (q (w 0x31ec398858d1646 0x25945408111175a 0x67c4e588d9012e 0x13dc037808d13c2) (w 0x2ada04bc05d0aa6 0x1a041b2894d04c6 0xb6c08782d91266 0xfa43288c310356))) (q (q (w 0x33e32e8ecb072a 0x336c59e822f1e81 0x263c1fa897b0726 0x245c1f9816f019e) (w 0xfa432882fc819f 0xe6c215816907b2 0x294a079cc311692 0x302414880bd06ca)) (q (w 0x263c1fb83831a1a 0x2eb463d897b01e6 0x33c4b28a810222 0xfcc0b78097042a) (w 0x1bc4f0819f1396 0x1742a984f70a66 0x94a04bc08d122e 0x10a40c9897b029e)))) (q (q (q (w 0x27841f9842f1d96 0x1742a9806f011a 0x3a7c59e406f812e 0xfd44bd8a7119b6) (w 0x14340b7806f131e 0x25c0da808d07e6 0x1ebc0dd843c80df 0x21041c185cb0fbe)) (q (w 0x26f463d88270ff6 0x2f4c0708b23182e 0x272c46c89651502 0x154c27b808d136e) (w 0x167c085820900ba 0x39d202ec09700de 0x173a037ccc70b2a 0xf1c41c8e8f0296))) (q (q (w 0x200451084bf108e 0x1ae437a87f90ff6 0x167451784370d8a 0x321c43d408d842a) (w 0x23602e808c812f 0x28bc21b86c517bd 0x1c62067c05d042a 0x11dc3fd40f39466)) (q (w 0x2f6c046891c821f 0x2bf442380fb1a5a 0x85421b87fb1002 0x6ee2ab865300ba) (w 0x25a0e1ce8910a5 0x33c48e8acb1dae 0x2bf464540978376 0x25c02e8b3d01f6))))) (q (q (q (q (w 0x240c0678e3b012f 0x10741e841bb812e 0xec20e850683ab 0x14cc51786f10dee) (w 0x25c47e81bb1c86 0x138453f409780ba 0x155c02e808d09ba 0x6ee3358dca811b)) (q (w 0x25c1b282150b3a 0x84667a82b0812f 0x336c59e824118e9 0x1c2c20e83e91862) (w 0x2cf2114c3931dea 0x3c9c498422f81f6 0x10ca129c097122a 0x18469e42659432))) (q (q (w 0xe341c5814b0d22 0x2e5459b89ef04ca 0xd9402e82950c62 0xf2c7988c188523) (w 0xa5e0a7885313ce 0x16c3128cd70919 0x300c14682bd0576 0x11cc39b81450796)) (q (w 0xa5c4ec855f047a 0x19dc14889dd0c6a 0x2894566879917c6 0x1fec3fe8a211052) (w 0x94c1b284370ff2 0x1744bc82150aae 0x25c4d989c711aa 0xaf605980648577)))) (q (q (q (w 0x2774189c6311921 0x85421987fb159a 0x31821ecc05d06b2 0x85421983d90c6a) (w 0x38944a5825306b2 0x25c48a82bb0726 0x33c046409780ba 0x1fec51584a8811b)) (q (w 0x8542ce8437019f 0x1bdc70c425380ba 0xf6602e8ca68577 0x1ff401d87990299) (w 0xf644bc84371bc6 0x25c1298963042a 0x1724678409780ba 0x1934778873f1002))) (q (q (w 0x135c21382150aae 0x32920a6c58d033e 0x1ac4345873f0aae 0x1ffc4008819108e) (w 0xd94319821519f6 0x16d432e8df3029a 0x1cbc3968f370b1a 0x33e20a6c097033e)) (q (w 0x94e31987b51ef6 0x53604b87490299 0x17042be86351e09 0x1434373872f1e6e) (w 0x5343a48097033e 0x17442c54097812e 0x378c01d414d8a0a 0xe0c4b343d980ba)))))) (q (q (q (q (q (w 0x10740df44058702 0x55e20e8156837f 0x1fea214cf29086d 0x16ac21b8429178e) (w 0x3682215c9310853 0x6c009823f027a 0x29c41ea84230562 0x42c53344778726)) (q (w 0x13ee3cb8a03097f 0x2772283cb41086d 0x383a285c977011a 0x17c364838b144a) (w 0x2e7c1328e050ff2 0xa542cf8be119f6 0x271c4d9863106ca 0x42c214842b12f2))) (q (q (w 0x762132c05d0412 0x1d2478285c90b3e 0x82402e82650a6f 0x9962ab8dd7012e) (w 0x3c140ecc5c903b1 0x155c29b45418e92 0x82402e82650a16 0x2e7421b4265812e)) (q (w 0x8244bc89d917fe 0x10a42cf85410a17 0x82408582650aae 0x165a132c05d012e) (w 0x99229bcc43140a 0xd945cf454187fe 0x1d2463f458b828a 0x82402e84290a16)))) (q (q (q (w 0x155c13280970216 0x17421b42658a82 0x13d43c4450b8412 0x1fec4008a0319ba) (w 0x155c08582090a16 0x142e04b855f0b3e 0x14740bf8e710bd5 0x20045018799108e)) (q (w 0x4fc21b87fb0ffa 0x82408585570852 0x38222a0c59f00ba 0x12c42c2801b0bfa) (w 0x109423b85d502d2 0x1d2452b81e91e0a 0x5bc23a8541033e 0x142c04b81b50a1a))) (q (q (w 0x2cba23bc2650726 0x1d241c7842b0b16 0x5bc23b828918fe 0x9940da850d085e) (w 0x82408585570852 0x258a1c7c05d012e 0x10ae02e89d90a6e 0x10ca23bc20907b1)) (q (w 0x257c7af84f719de 0x67c0f481bf08ee 0x155c214838f0856 0x82402e82650a16) (w 0x1e7a04bc0970216 0x288451583c70d8a 0x1532132c7f90ff6 0x12a21c7c5471ca2))))) (q (q (q (q (w 0x1a3c32544298b3a 0x2142f8866705be 0x294c3b98779100a 0x2f742ba802500ca) (w 0x29cc0bf81e517c2 0x42c2cf84cb037a 0x1fe404b89b71396 0x1e643fd8a030f52)) (q (w 0x200442383530ffa 0x155c10a805d086e 0x1dcc15e80b080cb 0x5143ab8b49199a) (w 0x5fc1c2802912f6 0x2e147c78f85132e 0x259408883d9197a 0x67c03289171e32))) (q (q (w 0x236415b842913c2 0x28ac4fb89b711b6 0x10dc3fe87990ff6 0x25c2ab821500ba) (w 0x2bf4117897a80cb 0x85421b87fb011a 0x1cc2046c09700ba 0x36c433f83b9014a)) (q (w 0x1b5436c8cd90d6a 0x375466e89170a8a 0x18cc630894d0af6 0x276c31a84730abe) (w 0x25ec148829713be 0x272c46c842f02de 0x28944148a21136e 0x2f8c3fd8a030ff2)))) (q (q (q (w 0x200442387ff1032 0x10dc3fe87990cee 0x24cc10a855700ba 0x2344f0819f00ca) (w 0x296c42440a5812e 0x31f41d98b3d0502 0xffc4ef8313129a 0x3e4a0bfc3931266)) (q (w 0x336c59e8f41047e 0x245a0f2c393190e 0x276c27b81e519ba 0x27840cf80a502fe) (w 0x280c46d816f011a 0x17421b87fb159a 0x23604b8065042a 0x2344b281111d0d))) (q (q (w 0x1fec4fb80651266 0x25c02e8215086e 0x1a413e804680bb 0x1a6360881280cb) (w 0x17442a3408d8e2e 0x4cc6d340978a0a 0x4cc0908848814b 0x7961388d4282ff)) (q (w 0x8be21b8a231181 0x3d9a148c48b1411 0xe546438fa5090e 0x2f341358c5e852f) (w 0xb7e7d0895e857b 0x28f45e682590579 0xff41fd835f1b5e 0x27fc2d08dca86a7))))))) (q (q (q (q (q (q (w 0x1d8426186f50cd2 0x96413580ff0eb6 0x28ac5e68a091b8e 0x85467d87fb13ee) (w 0xa5c5bc892a84d7 0x264a1ecc3f50076 0xa5c01d838910a6 0x214c49644299256)) (q (w 0x1c642c686c50d46 0x4dc14b86790e42 0x11de37b8b008857 0x28ac214842b0076) (w 0x10dc3fc87fb1442 0x10a602e83d9042a 0x10a44e98af71261 0x1bdc7da442980ba))) (q (q (w 0xa5c21b803b0ff6 0xf64214894b1232 0x9aa14bc21500ba 0x269c4ae835386a6) (w 0xf6602e89bb1192 0xd4a087c10f1de1 0x26fc4d5895f119a 0x17242ec85d286a7)) (q (w 0x206438c86c30a76 0x19cc1b088291456 0x43c3fc87fb0ffe 0xec38583f31de2) (w 0x15540a786e107ea 0x255430e435386a6 0x11cc5c88a0912c2 0x3cbc36280fb1ca6)))) (q (q (q (w 0x28ac40c8b890d46 0x16342c88a2113ee 0x1fe43fd87ff06c2 0x13fc778810f0ce6) (w 0xd4c1fe816f0ab6 0xd4415e435387b2 0x9ac0a5825906be 0x269c4ae88c1179a)) (q (w 0x1fec4fb805d1376 0x10dc3fc8a210ece 0x18343b0426b842a 0x206c0a3845f0462) (w 0x9943608e491f4e 0x1c642c685a10b22 0x255433c87211e5e 0x28843b38acd12b2))) (q (q (w 0x1fec5158dc70ff2 0x51e2ad84ff187a 0x51c132c381148d 0x70a0a3c7fb13ee) (w 0x51c132895f0cf2 0x28844fb8a2b04d6 0xd4c21b87f90ff6 0x9441694147842a)) (q (w 0x2f340be83c9069a 0x1f7c3b687eb087a 0x70e1c080751006 0x9ae4fe87fd1de1) (w 0x8ba15ec26d179a 0xaf44b142d3829e 0x36ba0a3c297028e 0x1c821a8ccfb01c6))))) (q (q (q (q (w 0x27dc5158a091822 0x2f34086815a86a7 0xd4444c87df1412 0x56e1fe83fb01c6) (w 0x97437a85a113fd 0x1c8408680ff06bf 0x28245e68e650f3e 0x56c3fd89f71456)) (q (w 0x250449e88a90cd6 0x51c4a58297126a 0x29ec38a81d887b3 0x13fc1a981730a8e) (w 0x28ac4a38a090ab6 0x1fec0a2814f13ee 0xe041ec8437045e 0x51c4a2894b126a))) (q (q (w 0x51e10a805d052e 0x1744b98af71239 0xea407f8fc082e7 0x1b1452341d9902a) (w 0xd843fd8b8913ee 0x76214bc6791de2 0x1c6439086c50b42 0x51c0b941d99b8e)) (q (w 0x16ec7d9892a828f 0xaf44ae41738e5e 0x51c37f874902e6 0xd845f443d980ba) (w 0x854344895f0853 0x1bfc3a481731236 0x10a416f442b80ba 0xfd43a48689042a)))) (q (q (q (w 0x24b45108f5685bf 0xb7c1328a930faa 0x1d5401d83f50856 0x1bfc3a4817307b2) (w 0x2dba16fc05d028e 0x1d5401d826d04d6 0x5cc16f8973129e 0x1740a386ff0e92)) (q (w 0x251c10a82d284d7 0x5c6510817085a7 0xec1fa868905a5 0x24dc48c89350eaa) (w 0x1d240b9826b128a 0x51e02e81470dfe 0x28ac1d4810d03b1 0x1fec36286f513ee))) (q (q (w 0x19cc1b08ef11712 0x205437a84c283b3 0x1bdc114803a84d7 0x3ae414b8b8912ba) (w 0x274c0a3805d085e 0xa5e3378af700ba 0xec37b83611711 0x19e402e892b18e2)) (q (w 0xb4c0ec891a85a7 0x24c44938923114a 0x3a0a14bc147052e 0x10dc01d87fb0dee) (w 0x2512169c3f3083a 0x17448c82df95ee 0x24ba14bc29707b3 0x1f6c5058f110e4e)))))) (q (q (q (q (q (w 0x246c1c18cb3074e 0xec0f4892b1232 0x1bfc3a4815702e6 0x51e02e8147052e) (w 0x28ac7978d5b0e31 0x10dc3fc87fb1442 0x17457b890e82af 0xa5e02e82de82e7)) (q (w 0x274a16fc5a5021e 0x5cc16f805d15ee 0x1cfa0b9c1e9028e 0x16c421085d50a32) (w 0x1bfc1ca872f0b4e 0x30bc73942df8e92 0x28f451c442982f2 0x1694087442b95fe))) (q (q (w 0x1746f9892a821f 0x122c0878f068917 0x51c02e8945121e 0x43c498448b9bfa) (w 0x1d240b988fd1232 0x34fa087c1470916 0xfd40a3cc13145a 0x20645b48c5e82e7)) (q (w 0x56c3fd87ff13ee 0x97413883fb07fa 0x14ea245c3811d4a 0x2f5a254c5770aea) (w 0x1c2c1ca8c07186e 0x14161f983f50076 0x37c2b8810d1121 0x2bfc38c82350c82)))) (q (q (q (w 0xf841f18a3916de 0x1fec3f689f71456 0xe0c37b84370ff2 0x16842c8879c81bf) (w 0x28e42158d0d13fa 0xf9411d82ec8a17 0x2d9427e85710576 0x27473287190f92)) (q (w 0x27f41b487ed1126 0x28e42158d0d0faa 0xfe41c186f700ea 0x2974504409d87ee) (w 0xf9427e81a08577 0x1e8411b823514aa 0xe9c1b4878118be 0x1fb440187df087a))) (q (q (w 0xe0c03a888d1132 0x16b42cc879c8343 0xfe42158d0d13fa 0x77c62f42379472) (w 0x32041c2802f016e 0x1ebc1d783a91576 0xbe19581090fbe 0x214a05bc3f5045d)) (q (w 0xe246eb89cf02e2 0x10f20b8c05d07ea 0x1ea451587fd0e3a 0x5140bc87970f32) (w 0x8241f983f914e2 0x27b42d2814709fb 0x25cc6df890f1bae 0x25745f6803b02e2))))) (q (q (q (q (w 0x269c46489bb02de 0xd4421b414780ba 0x269c46489bb042a 0x28244fe88930ffa) (w 0x174495814712e6 0x5c602e89d3021e 0xd4606f83f90a15 0x58c441863b1dd5)) (q (w 0x2cbc0b288171882 0xec1cd841d1e26 0x23244dd821506a2 0x1744958147134e) (w 0x27406f4163821e 0x10743718b2e813b 0xec0b2c70b0736 0x58c4e78215013a))) (q (q (w 0xc040b7814702e2 0x269c46489bb021e 0x51e02e89d31256 0x1945b384cf1155) (w 0x23c13e8373149a 0x1746eb892a82c7 0x1745ed895c82e3 0x133c34143518602)) (q (w 0x29345b3806505ee 0x196047827d06e6 0x399427884ef1301 0x212c44c85eb0bca) (w 0x1d1c34e86370386 0x72417b858d03de 0x2a840d283e703a2 0x9f40478c9b00ca)))) (q (q (q (w 0xfcc1fd8c311106 0x23240b7822f13da 0x273c1a8814f134e 0x1e4385805d13a6) (w 0xfd406f4065842a 0x5d425487588387 0xf8c11a81c30406 0x1fbc4188bcd07c2)) (q (w 0x3d5c3f187e913ee 0x19401d86f707ea 0x43407f8381121e 0x298c0a783511876) (w 0x5bc4b98171139e 0x269c46489bb021e 0x3ec02e89d31256 0x9ec6d04065828e))) (q (q (w 0x30c40b1888282eb 0x1e477a87a30c4e 0xe6c20e8f1302ca 0xe7c63341638e16) (w 0x6860d0879e8387 0x23244dd83f707f2 0x5c44e786f7134e 0x5c610a805d0076)) (q (w 0x26ec0b8821501bd 0x58c01d89a71192 0x43c0ba895d121e 0x3fc0b7805d1256) (w 0x5d44ae8c3b021a 0x3ec0b7810f1256 0x274c0a3806500ba 0xbc434e406580ba))))))))) (q (q (q (q (q (q (q (q (w 0x51e36d83f10c3e 0x33020b1caf700c9 0x1c84278889914a6 0x2b020b8c5a5111e) (w 0x51c22141758ab6 0x29f42fe41478e16 0x37840a384730842 0x25c2c189a914ca)) (q (w 0x133423485c50ba2 0x30f4351852d1516 0x51e38584ff0ab6 0x3e2101c5b31e3d) (w 0xd7c39040f98746 0x28ac1d38e650f3e 0x8bc0ad87fb13ee 0x56e3358381029e))) (q (q (w 0x1152117c23701bd 0xc040da813701f2 0x10840b3809681f3 0x2f5c1798c37035e) (w 0x51c1ca870b024a 0x10bc0b7855b01f2 0x41c5ff4097914e 0xff444c81710eda)) (q (w 0x19ac0ab872107f6 0x23f410485a50aaa 0x25c496814f01f2 0x194087842f02de) (w 0x58c48e8931124e 0xd4c2458c8a812f 0x249c667862b0cd6 0x3e648e88a51246)))) (q (q (q (w 0xaec08680ff02b5 0x3e4496814f0aaa 0x247404b891b042a 0x2294491892700ca) (w 0x36a204bc1631262 0x16e44e040f9877a 0xe6c03c8c551f4e 0x372c0178898828f)) (q (w 0x4242d285070e42 0x246c335814711fa 0x156c27f821501f2 0x229c032810f0a66) (w 0x24c44528923124e 0x25c20e870b02c6 0xbe0b7809702ca 0xfd43cf8ae71131))) (q (q (w 0xec37b891d012f 0x3e60b18931005e 0x1d6c78e80e30955 0xe9c08680ff04ba) (w 0x2c7c48d83831472 0x1f7c4528923124e 0x1e7c44c88031a4e 0x130404241478dee)) (q (w 0x6f40bb86070052 0x24bc07d85ef1dde 0x169417a86351b42 0x29c40e1862b028a) (w 0xc143bc891b0dd6 0x10f41fb83690f02 0x23f41048bcf05a6 0x1ebc54e8d27028e))))) (q (q (q (q (w 0x224c40187df0eda 0x3e4335879f1132 0x19408783010ab6 0x1bdc4528923124e) (w 0x58c498802f0076 0x5f40838a52828f 0x314538814509fa 0x33ec2f583f307ee)) (q (w 0x200c3b688470b2e 0x1cec44c88970b9a 0x8542aa85a51826 0x249c0328b1f11fa) (w 0xec37b88a51246 0x51c4968931005e 0x682032c0f902c6 0x1bdc4528923124e))) (q (q (w 0xfdc1fc8215036a 0x27406f810d01fe 0x249c0878301042a 0xbc01d88a51246) (w 0x19448d8147125a 0x8ba04ec1631262 0x27447e82090212 0xbc01d80651236)) (q (w 0x249c49188a51262 0x1f644e7402f82c6 0x2760f4802e80cb 0x135a062c14f016d) (w 0x1cb4397867f0b62 0x24ac3a486ff1e72 0x174087802f013a 0x37e1fe8d50813b)))) (q (q (q (w 0x1ca083c2670591 0x10744f0410d85a2 0x8fc12183d0828f 0x58e1c98f7882b7) (w 0x24820b2c3f51ae5 0x1547bb416784c6 0x5de33c8b8e82e3 0x17a20d0c125180d)) (q (w 0x54c5bb41c386ba 0x3da20a9c53b0a72 0x1c0436d422f824a 0xb741a78308846f) (w 0x1ebc3e9807d142e 0x19e437b871f1132 0xaae15581ae84f7 0x26744d085011429))) (q (q (w 0x6e43d58a9d154a 0xaac38783ef0326 0x241c10586790b4a 0xbd62d2827a8557) (w 0x26444cf834f8416 0x248447488b9132a 0x39221a9c93b06a3 0x37dc4d0435f8ab6)) (q (w 0x9e41a985650887 0x10409288750462 0x4c41178137120e 0x23a21a9c25101f6) (w 0x1a1a155c9210556 0x6bc22ac4a50962 0xaac4cf82b50e0a 0x4c407d835312fa)))))) (q (q (q (q (q (w 0xec4120893b026e 0x104092887504f2 0x1c2c60242ab845e 0x22ec0d681af0e0a) (w 0x24ec1a8897c856b 0x16c411b83de86a3 0x148c15a83510b6e 0x90412282ab0a4e)) (q (w 0x21d4483823104f2 0xec40928137045e 0x10407d82510262 0x8de37f8072845f) (w 0xeb454e86c91025 0x19ac3cf8a371126 0x1d43788237133e 0x2d644cf42ab8c66))) (q (q (w 0x148c0d78f9d12fa 0x4ec15586db14ca 0x36e2155c95301f6 0x148c7ce899f0dee) (w 0x25f41c186db14ca 0x25f41c18d2e856b 0x6cc11681ce86a3 0xf7c049831f1772)) (q (w 0x1c043818d830b76 0x1e415a86f106a2 0x91412182ab0256 0xa0c14385430482) (w 0x8bc4a9804104a2 0x3ac70341b39242 0x2bdc0d941cf81d2 0x3bbc51b8d088367)))) (q (q (q (w 0xa0e2b48df6845b 0x23ea143c1971c6d 0x2ffa155c9d500ba 0x84467b42b58216) (w 0xe0c52342118726 0x10dc1008e74863f 0x179a1a8ce69086a 0x10f473a86ad03ce)) (q (w 0x39a4420820f0b4a 0xd465fe87fb06a2 0xe9c07d86c91369 0x10747a84353875e) (w 0xbac3a043b18e16 0x1b6a245c70b07d2 0x6bc25885891436 0x2abc722870b07de))) (q (q (w 0x2ac2254c3950766 0x14c04f80a70456 0x12a41208d3100aa 0x2abc1d983b50082) (w 0x18441ca842f1c8a 0x196450d44ab8e16 0x90469880ed0db6 0xf1227ec70b072a)) (q (w 0x1fec5108a2b169a 0x31e2283c1cb0ff2 0x3512285ca031456 0x3d2c49086bd0cd6) (w 0x26441ff8dd7133a 0x266c42d88b9132a 0x12fc25c8a9d0d8e 0x21042f5889319ba))))) (q (q (q (q (w 0x1ebc0de80310a16 0x82c5ee871b1132 0x42c2ab85ab0a3a 0x433980848973) (w 0x206c3be87a70346 0x78405c84bb0de6 0x36042ca87210e36 0x1ebc44984cb037a)) (q (w 0x292c25c88271042 0x264428588410bd6 0x155c2d5810b132a 0x199438b40018416) (w 0x2abc4e440b98de6 0x68e1ca83b50766 0x16944be8c59120d 0x78638c87210dee))) (q (q (w 0x652221c56b0885 0x3eec1f98c350166 0x26544c88b111d4e 0x18620cac8bb1172) (w 0x33fc237899b0632 0x25a43b080fb101e 0xdfc1c48391076e 0x241c37b81950c06)) (q (w 0x68c15786bd12fa 0x351449d825108c2 0x36cc6bc8ead0c0e 0x224c3f68a25153a) (w 0x268433581e1111a 0x17bc221899f0b3a 0x3d24490899d0c5e 0x22e44ca89911586)))) (q (q (q (w 0xd9c1aa8a8c832b 0xc667a4899c8347 0x15a40988ef70bde 0x26643358ab90c56) (w 0xd56221899f032a 0xedc1288ead0631 0x224c54e83550db2 0x2664098866b03c2)) (q (w 0x656221899f032a 0x19520f0cd49166d 0x6cc1d943198f9a 0x11a429641b3876a) (w 0x3a41f543558272 0x12e600089068887 0x340225dc4fb0569 0x1d42f7862f144e))) (q (q (w 0x1ec43f583c889f7 0x14de2b28f008a33 0xf7627b83dd0569 0x14622a0c39319d1) (w 0xb0228cc5ef052a 0x57c597454384be 0xb1e1b382c68a8b 0x158c5cb86d90e45)) (q (w 0x283c36484e486cf 0x282c78844e59d4a 0x183a18fc31f0fb6 0x153633d830d0982) (w 0x7422b845b0a51 0x15d6259801f002a 0x3ac22bbc7071b91 0xe9a2bdc46908ce))))))) (q (q (q (q (q (q (w 0x39c6ef4585880a 0x53c06641818302 0xf140f18154819b 0x1bfc59f41558792) (w 0x111c112840a878b 0x169429a4225889a 0xa405d8a528b13 0x5e406383331782)) (q (w 0x3d5c1e483ab02f6 0x209c51087df0eda 0x4441c08075103a 0x165440a4029829e) (w 0xb5205dcdc70cfa 0x3fc7c6417b80ee 0x16e42338c8481ff 0x162e4c0853a85ab))) (q (q (w 0x14ec29c8149015d 0x2b341318176815f 0x3ebc38c41499456 0x27447b45398e36) (w 0x24bc31d8ab90a77 0x2744ef458f93be 0x168e1e280728b33 0x2b244bb45c78e9e)) (q (w 0x1c3475445cd925e 0x1d343a145cf8e1e 0x174e0478fac8ba3 0x17a61f186010e31) (w 0x31f46c68bb110c5 0x9e443145eb990e 0x17447b45f58502 0x17fe09b812913a2)))) (q (q (q (w 0x18061dd812d10c5 0x5641cf8f6108fd 0x169410781ba8c1b 0x10e41f98bb28c3b) (w 0x33fc40189d70c3f 0x83c60986f71132 0x218c56585408c4f 0xed45578041030a)) (q (w 0x218a0c2c3930766 0x277a31bce3f04ee 0x174324c8f71eba 0x1d246fe464b933a) (w 0x1b6c39a89de8ca3 0x91454484ff1526 0x4c4431815b047e 0xecc1da804114ea))) (q (q (w 0x321c67346538726 0xed41d989131b1a 0x196637481850726 0x39c1ea82cd0a81) (w 0x61432c81b5027a 0xed402086e70dd2 0x150632983930766 0x150432cc74d13bd)) (q (w 0xd64313898a8a83 0x252449783b113ba 0x6142fa86371bee 0x277c48988f7155e) (w 0x15044ce85ff00ba 0xed407d865313a2 0xf4a0c2c3930766 0xe4c00d815919be))))) (q (q (q (q (w 0x10b633c842c8763 0x218a1a7c263069d 0x1c2c4ef45418272 0x275c2e4838e8c4f) (w 0x155c2cf8cff0e76 0x1bc436880d90ca7 0x363447b89d103fa 0x3ec00d811d14ea)) (q (w 0x1b4c1da81850302 0x155c33b8cc88ccb 0xd3c489848713a2 0x25dc4e189af11a2) (w 0x167c13d4667830a 0x4a4098891313a2 0x23443c1866711ee 0x6144bb89c3135e))) (q (q (w 0x28843f6876d01f6 0x19e438c888d1132 0x9dc497874f13ba 0x17d443189490462) (w 0x94437884470cca 0x189c4c583b30082 0x9de36983b503fa 0x218c53a865313a1)) (q (w 0x10407d8acb1b1a 0x194e0c2818103fa 0xe3e25d838f13ad 0x218c4a4823104f5) (w 0xe3c4e88a750bea 0x86c0f789130b4a 0x25dc4e189af11a2 0x7be0fe8251030a)))) (q (q (q (w 0x1674333850b0f2d 0x36344e882310aae 0x3ec11381b5090e 0xc940b781fd076a) (w 0x213c4a488d30162 0x234c329892f03de 0x10407d86f10da2 0xecc1da80d50302)) (q (w 0x24ba0c0c1850da6 0x244c4a4823105ea 0x4a42fa88630c6e 0x23440c088f7155e) (w 0x3ec12889c3135e 0x1b4c1d983b50082 0x1ef44ee418183fa 0x189c4c582770302))) (q (q (w 0x7be32c84488303 0x4e41dd41818302 0x2b2c431827f04ef 0x1b646fa427b94ea) (w 0x26bc468834e84ff 0x36606c82311386 0x35411380ab06f1 0xfa44c580d9088e)) (q (w 0x31f41d989490482 0x218c48988f7072e 0x3ec09c81370262 0x24bc53a81ef0302) (w 0x3e8c6fa40d984f6 0xeec1da86d9072e 0x3664698a7501b2 0x277a113ce5d13bd)))))) (q (q (q (q (q (w 0x3541bc833d0e82 0x7bc0c08659088e 0x2efc15a41818602 0x89a0f7c9d71a22) (w 0x3644e881ef0abe 0x244a06cc18512ee 0x252406c82278bd6 0x17d430040d98302)) (q (w 0x36447b8aaf18fa 0x111a06cc1811292 0x344c4ef41818cb2 0x36646980d90302) (w 0x60632c8bc911ed 0x1bdc4c5840d13bd 0x31f42a083ba84f7 0x3aa215aca750bea))) (q (q (w 0x25da17ac7030e02 0x6043ec818503de 0x196415a89d1044e 0xd741308252844f) (w 0x94c31d892e84a7 0x224c51087c3153a 0x2cc3cf888d1132 0x277c6cd8b210c56)) (q (w 0x26bc469827b0cf2 0xfcc0c289771386 0x89c4a4818101b2 0x3c1445a85d48303) (w 0x1f644ef8417078a 0x6044ee865901b2 0x6063a687d881b3 0x396a113c5651cb9)))) (q (q (q (w 0x11c45bb880b0526 0xd3e1ca8956856b 0xde61ca840d0915 0x2aca1c7c6730af1) (w 0x36432544718732 0x150433589dc8a83 0x17ae0e5892e8af3 0x1c6444c88031586)) (q (w 0x25dc4c583f50dee 0x267402e88f7030a 0x15e64e8857901b2 0x27442bc854113b9) (w 0x15e64ef86510a83 0x15e44ee86f7012d 0x3644ce88f71316 0x17aa04bc18512ee))) (q (q (w 0x200c0c2897707ea 0x3644ce879f1132 0x262c2bc89dd0dee 0x150404b85691582) (w 0x17b42ad8ef6812f 0x13fc36d81751e96 0x25c33583950e16 0x16946e5417593be)) (q (w 0x19ac0ba85ff1226 0x23dc10a853b06ca 0x267404b89df150a 0x193c754417581b2) (w 0x1cbc79c872d0b62 0x25c4ef870b0e92 0x15040ba89dc8a83 0x1c2c1ca84ff0db6))))) (q (q (q (q (w 0xed20bac09713be 0x15061ca870b17ae 0x25222bccc07012d 0x1ff461485970a0a) (w 0x23dc29d8bff0f32 0x244c2bc80fb0262 0x234c2a0824514a2 0x5d44eb818512ee)) (q (w 0x26744ef870b0db6 0x141604b839501b2 0x2a322a0cac311ed 0xff41fd85910de6) (w 0x55c6e58b8909de 0x14f20abc2151c9e 0x288441489e7056a 0x300c3fc806100be))) (q (q (w 0x53c10a855519f6 0x6bc1798bd6856b 0x234c2fa8a51180e 0x25c4ef870b072a) (w 0xad229ec5030a02 0x275c4bb89af11a2 0x141427a81751b9a 0x26744ef818501f2)) (q (w 0x277c07c835901b2 0x25240c280d9133a 0x187207cc5050a7a 0x23dc62c891306c2) (w 0x141429e894901f2 0x3644ce809713ba 0x277c04b817505be 0x4b427e84a881f3)))) (q (q (q (w 0x234c04b83950766 0x3e44e8805d11ee 0xed406c899d13be 0x38d204bc097072a) (w 0x3667328cc70b2a 0x24c5f38b3912b5 0x2524469808f0116 0x5d671887e081f3)) (q (w 0x61627f855d0a55 0xad609a81231f8d 0x3a41d1892513bd 0x1c140e781c685bf) (w 0x29aa0e3c5030746 0x73e2cc8ec70ff6 0x26740e389dd0b4a 0x258408f88f705be))) (q (q (w 0xad448980fb012e 0x25840e7899c838f 0x23c40bc41cf812e 0x3b1c148879712ee) (w 0x15540e7809712c2 0x82c2d2835f13ae 0xb7e3a489de839f 0x23dc0e789dd16b6)) (q (w 0xf6c07d812f0086 0x73e15a89130602 0x2d6a0e3c01b038d 0xf6e18083db0b8e) (w 0xebc504887f0b99 0x19ac39088990fbe 0x218c07d809712c2 0x4ec1ed89dd0b4a)))))))) (q (q (q (q (q (w 0x258403a81cf038e 0x71e15a8913012e 0x102c1688dd702d9 0xd2a0b6c5690812) (w 0xa7417c8c4d0d36 0xe8422282d1043a 0x22643ef8efa839f 0x11243a789dd0b12)) (q (w 0x234c0e78ad1043a 0x252404b89611226 0x75478b8072839f 0xa761d08075053e) (w 0x28a43a78bb71339 0x1ff4449858913ba 0xd7412f83af13fa 0x24ba15ac09712c2))) (q (q (w 0x25c4b082b5053a 0x218c095891301f6 0x73a14ec12f023e 0x234c141807302da) (w 0x25dc1c0886300ea 0x16220b6c09712c2 0x1c1457c41cf97f2 0x26741078e46856b)) (q (w 0xebc4fe87fd056a 0x27740b6892f04be 0x244c14e8977039e 0x2584095811f025e) (w 0x71c4a480fb012e 0x8546628598825f 0x25c4b082b5133a 0x23dc0e3894901f6)))) (q (q (q (w 0x1d34245416d825e 0x218c4ef827b0742 0x224c09a81230e32 0x73c4fe899d1226) (w 0x26bc4688a0903b2 0x4bc47b80fb1386 0x25240b689dd0ce6 0x73e04b8961038e)) (q (w 0x3d440a18f210b9d 0x25c00988170276 0x50e4f280e7080e 0xd7c17e80ef0515) (w 0x218c09a80431716 0x3c5c203839b0286 0x7644ce89e501ce 0x23dc4e189af11a2))) (q (q (w 0x25240b689dd025e 0x25dc04b8961038e 0x33f42cc40ef839e 0x1bdc34a8a38825f) (w 0x25c4b08d1913ba 0x50e077898b01f6 0x258447b8d030a75 0x1694215416d812e)) (q (w 0x25840b6812b1226 0x27720b6c0fb012e 0x26744ef816d1bee 0x3bc4c585650286) (w 0x1d3c3a4807281df 0x17432c899c8287 0x5b607789d111ee 0x71e08d81271f8d))))) (q (q (w 0x167436286c3182d 0x1b2c43f8eb4839f 0x25c4b081cf17ee 0x21fc1d641cf8b3a) (w 0x26720ecc09712c2 0x277c39083510e9a 0x76476389fd1126 0x270c4d788d10702)) (w 0x9ee2ce809712c2 0x9ec4bb815f1ea9 0x1d40a189dd13ae 0x9ee497809712c2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084112720991428517913),(6,1338767792904755849467804898082820),(10,128657491853445),(14,128657491853459),(15,128657491853475),(16,1134996176338190460),(20,844301706370777187001479634969),(23,1148556447806980121),(25,29233489522750069109102477161628479718023365828614),(29,1523770),(46,5704785945),(49,1188963496839159812),(50,140751716139092),(52,1603349094557098020),(55,7707625160090007762328361745235974),(57,139650862882934),(58,974901),(60,102815948365981),(62,90673421170501635002310673),(63,66498742336053757865033852),(67,1333094629981364262),(68,340316931007193313763440874919893052563589),(70,114861087508179586021400612),(75,15436521574),(78,140192094945305),(82,54710239747192787537592348),(86,140200685936793),(87,3813588059175486950821527250347799596257820676),(88,95668115996806),(91,2398342472200383365142),(92,208915598762076),(93,119697676230340995455664173),(95,17114341545),(96,53171269989667405922270528087676788742),(98,26296534919090384933224473),(99,10330573032681254363156),(101,17047420968),(102,130869466992083987341713428),(103,21542969436),(104,130857387704535),(105,1044950023857815697),(107,68725181423641),(108,63144820480367374870467726890387243014),(109,4612172453920750567456),(111,1441187618577702937),(112,414379549934395411),(113,21475368977),(114,17181949992),(119,1035948874869678182),(121,4612235516959917588512),(122,9445872497404179644460),(124,77077507344965967725510700),(127,169328347652115),(128,9297978736455878959163),(131,10920940895137580785672),(134,9371729704300569477238),(135,1148512467341869081),(138,9445872497405522714708),(151,1441278331441389593),(159,9298208420038216753177),(160,495452587416748077),(161,141304223965302),(163,1135012122008674428),(164,1878069771069923369),(166,631424986016823653483358371992),(168,1053962173800874068),(169,56826890396706565481745112691793838096),(170,6288235307460345269194200354848786),(171,1393943594172219928342922007510461433545621510),(173,104465886912675),(176,529887303696880963540067459092),(177,9224196295103259754628),(178,11437445232199628939305),(179,864783491727204389),(180,963857191877664914),(181,963870386419859607),(182,9482662402757485568102),(184,118757524668551),(185,562985691509088285),(186,435574390970560120042609035903277755154438),(187,14021128846213059551268),(189,1040424433796546713),(191,1144013822027341973),(192,17114521793),(193,118757456674840),(194,990910129816936596),(202,105565264224320),(207,16980598869),(208,959369537115160723),(209,2150158270771006118236879430336518),(214,8154447271713762754692),(215,75565907348601459046580370),(217,959372285894344768),(221,563000535318659104),(223,1148557009979138231),(225,162730741145638),(227,69520134489333802384662630),(229,175926223028265),(231,69517846773275151141511188),(234,1148520721599053990),(235,102816619479190),(236,11364230233397827805204),(238,3501383072076922303766703468608220092350824471),(240,6288180879510377390507200767926294),(242,14647012061240331747334),(244,17114833065),(247,69521130293718620160892953),(255,85837127659277656353087508),(257,8080633273820288024716),(259,25942680003083386629978382538154258800297690316804),(262,175926222757905),(264,569517102354947883994543489173),(274,9445602263283522543750),(275,17114505409),(276,1148520721599078557),(278,37782916828108072625143828),(279,7859177766045600620608),(283,1139548707320176758),(286,17181769943),(291,3894683205354097719905648941072524),(292,7084364974254520827968),(294,5192928272640216797127354063618205),(295,56628406009901),(297,32521868449030631298516900044655205320546305908752),(298,119997251088368065889640454),(304,89464347790447414392070149),(306,169328482099245),(309,119697676230352540327837762),(313,1139539363417989148),(314,31132127499067311750717476),(315,117110136406149),(317,349848492292830149474898195436826272178196),(319,117111143162004),(321,140204712829081),(323,1703910594448858950704736826867716),(324,127005875314844),(328,26599578012717786016718868),(331,774712049002709017),(333,17181761752),(336,1053963823134769180),(338,9408884439714182324393),(341,139652205051969),(343,99516809453721),(344,1035923583082487970),(345,1035927981128999074),(346,139102986444987),(348,1139548158436941981),(349,26598397412078324008796180),(350,292764215905984537),(353,107900466539568310081847304),(354,10920940895137110999048),(355,10920940888539839733768),(357,103371053314990781107970127),(360,869290396399902854),(361,77076068480896225470062624),(362,117111746961561),(363,574474000815766656490729963654),(364,139653681987788),(367,141304224596070),(371,1126028564334477490),(372,1144013269787910169),(373,16040902827),(378,1139548709870731366),(385,9335106465116410019864),(386,6247175296520074595593909734342662),(389,6085386449600359341903236829511696),(393,195719982325801),(396,1715940184417476649),(399,56628808687661),(403,28683330084255146066559690952770964920185548488708),(404,10920936398135492943908),(413,3800322043400073584676),(415,959366238043398301),(417,76473782516624321594892445),(423,1148524020402397354),(425,881506403376841369231580110884),(426,972894631594729605),(429,89464347758918368374235141),(431,120960709206212),(433,1144013822765539481),(435,968382783818088601),(439,9445602264932320256134),(443,1148518522240098457),(444,9445881510101060640949),(455,13577366645383625023529),(472,8486326532155280400531),(480,99517815881786),(481,2535563671855190598990178214346758),(482,17114833116),(485,1396149973036613654),(487,2109588490735310590562870363340808),(492,774654872988745753),(494,391859900516638745),(495,1053962173263904832),(499,104466155389082),(502,14794640053176776130566),(511,1892567),(512,11437512782895235981337),(514,102266795630643),(517,869299743993495686),(519,869299743725060230),(520,9445602261084298018950),(531,76473302842704113206362140),(532,479164099986066680690854217722672755974164),(533,563000534916046868),(534,14021128846213059739693),(544,1148522371134759059),(545,9224227823600259997843),(549,973128469113582736099789783076),(551,195720318353475),(554,15906594988),(555,887298196832829572),(556,109412279795844),(557,950348591616016516),(558,1022406185653944452),(562,1459212463857246212),(565,116561924366468),(567,21878194247),(568,959366236768223379),(570,15436792007),(571,208915598368813),(573,1144013822027309205),(574,1071983720075567270),(575,9408663734191557648528),(578,1711436584052105253),(579,117110136520861),(581,9445881510100859314354),(583,562182363670514569638821320455558934183974),(584,3837364157482155810852),(591,14942340130748496445506),(592,2398315447853504561184),(593,923326993851793540),(597,9408681750238260420673),(598,986377388634980484),(599,1058434982672908420),(601,128657491853447),(604,7084252354571519131673),(605,4612077878327904542745),(607,12544348967910376710169),(609,119697676230361338299924546),(611,8560262144282265190532),(613,10478133457429484224532),(619,1053962173263708200),(620,68724040572969),(621,563015378725634077),(626,563009334028967972),(627,8486493147195121516628),(628,783714856385847430),(629,139652338999399),(633,14027423888),(637,4058770141605404254249),(643,309520676527517377912323252262),(644,10404346509174138716187),(645,15385147558010628513812),(647,11363613230905243918389),(649,959354691829006472),(652,302093036697710023229577699350),(663,66498779121444518171295876),(666,208915598639149),(667,129207449100444),(668,123324453689205223944896557),(671,12618104422856315822087),(672,126455179427864),(673,89464347812967062064930854),(674,1148536115030319257),(677,77682892722613246647263385),(678,107605466460562917945614372),(691,117112082473093),(695,4612172464367923232816),(698,8634067138275356352716),(699,1153061708111528111),(701,1053962173867925638),(706,1387210952025743396),(708,208915598254109),(709,3813588059839979251778971819570958318977548294),(711,126450682830888),(715,175926223028249),(716,1035883993750634521),(721,1139531664889946230),(723,1148557009979162802),(724,32039854998548797636984838),(737,138553297895580),(739,1157564207220334710),(744,1148555358832697534),(745,8117526754271327133829),(746,122610177982622),(747,139652943790238),(749,37782732275078052291469353),(750,1603389776487841890),(756,37783433354933995416469530),(763,1148547113166889158),(765,175926222970927),(766,128658297348258),(769,37783433399989785114329138),(770,292763115857354777),(773,13134550208724221632517),(774,77075773269958246540673171),(777,7010605007461678219411),(779,1612353545167495206),(783,792346611657757718081949794336),(784,1053962173263577112),(785,8781690634858845773990),(788,1211514484351868932),(798,1148557006153900166),(799,1603342497420738628),(804,139103656787992),(808,17114833109),(810,1603350193733214249),(811,1585317652275134481),(812,141302680789094),(815,1139534964633067701),(820,123315045777652445849600045),(822,107606942200097063530242068),(834,16913375404),(836,17181630633),(841,1648378493627318318),(846,131407344877742),(847,5172559199072495879951453772742790),(848,25692072022793869227982877),(849,120960709206164),(851,486445388564701225),(853,1148555908655538335),(858,70126220951332925597876389),(862,3991974965117418985082538829284846701643874308),(863,23958888570),(870,869294795788623926),(887,17181638825),(892,12544200349672429264915),(894,14757953772948514619450),(914,11843273600171703156777),(915,17181761749),(917,1153061709319864540),(924,11437512780695071825939),(937,14351864145614343290884),(939,14499438098204019703812),(941,14647012050793696116740),(942,14794766178158820032578),(943,14610172612439680614406),(945,15089787958356128956422),(946,463899902033109012),(947,170428463505415),(948,3481897),(949,529870376669163829950157144080),(950,3547417),(951,117110270763161),(954,3252489),(955,1139531116745236628),(956,3219725),(959,14351918195407746891782),(960,14462598659850004201478),(962,193137991266184144307630505990),(965,15385134061506068627506),(966,15532708014095745040434),(968,3252503),(969,623992509487406483174860234876),(972,3449113),(973,32644834448701628178677777),(975,25502392442),(976,3219739),(980,3416349),(982,3514653),(983,3547421),(985,3481959),(986,195721056067625),(987,17181614185),(990,2072827),(991,2531625),(993,3547433),(994,3186987),(995,3219755),(1000,3481901),(1001,3547437),(1003,954862638147510356),(1004,2097367),(1007,3547445),(1010,3449143),(1014,3383611),(1018,972894631594852445),(1019,89070240825351),(1025,3547457),(1026,14499618272979467206722),(1028,3252549),(1030,3252551),(1032,140754468642973),(1033,1603340847548801060),(1034,14610298737421724516418),(1035,104465886945443),(1036,3481969),(1039,1387138925356941332),(1040,3449173),(1041,15089787968802563301382),(1042,187475122028636),(1044,3383639),(1046,292182262422707962825824403526),(1048,3514711),(1050,774708206148550700),(1053,756693807639068712),(1054,1387155418165714973),(1059,3514721),(1060,139648849559684),(1063,869292046472691846),(1064,7969961814377993765000),(1068,1616852746614145072),(1070,729668911339962396),(1073,1035916984536039526),(1074,963859390498111574),(1076,90673421260580225223573545),(1081,810737003167514676),(1082,864780198695960640),(1083,26296534919090384597655577),(1084,1333094629981364232),(1085,819744202422255670),(1086,729666712316706840),(1087,1035926877187153957),(1088,128107467563177),(1089,954852191243370580),(1090,12617996332616766644249),(1091,4612172439626294001684),(1092,292187098716354298092433571910),(1093,1053962173263806516),(1101,1441187618846335005),(1105,2150098839976533167854894152990724),(1114,9445881510102939951297),(1115,140754468700347),(1118,1396149973036736550),(1120,1396149973036736534),(1121,140752924229718),(1123,1387137825308483604),(1125,9335106465118758871104),(1142,58337570662409229239976070),(1156,99516809420947),(1158,1144030861973692441),(1170,1148524020402372762),(1172,9482495749232052674710),(1185,17047560232),(1206,140200283398314),(1215,869290396399935622),(1216,262472003526792244405626601478),(1218,4612235504316674416660),(1233,119307212865560),(1234,14647012061241271173124),(1236,986391134744920196),(1238,1148520721598988442),(1240,2548021),(1244,8043699254927503499411),(1254,56220954281838906400981132),(1265,175926223028269),(1266,106115422937238),(1268,13208337187768711438383),(1269,8117346601489736605829),(1272,1603350193733279785),(1273,837765198806908986),(1274,100617462063273),(1275,3416373),(1276,4612235516962534981680),(1277,208915598770235),(1278,3449141),(1279,2150158270771006118228631549427716),(1280,864796144299327633),(1281,3416405),(1283,17181761751),(1284,169328482099220),(1285,3481957),(1287,554002134774226980),(1288,25942680000359466078481550488527759928556655788036),(1289,25943270991886960299943602440687693649087540805636),(1293,128658297348261),(1294,94569275629715),(1295,7822243745500931227794),(1296,3383607),(1298,3383655),(1300,17181614233),(1301,3416445),(1302,3121473),(1304,2924865),(1305,209461327675424),(1306,584378428267149782079415623825),(1308,169328750534676),(1309,3514709),(1311,37783433354950488090910740),(1312,169328482099241),(1313,140747689607192),(1314,141304223957016),(1315,169328347856941),(1316,1387137825644060713),(1319,886458763938104537794700689430),(1320,959369537115160733),(1321,23575750763100529028571140),(1322,15237560108916392214578),(1324,990910679572750483),(1327,13134568226420125245481),(1328,999917878962200774),(1330,1126024166355148978),(1332,1139548160517644445),(1333,1441187617638162457),(1334,100065961246871),(1335,1139537713412137123),(1336,104465887043734),(1338,14295670931),(1339,3121521),(1340,972895731307823254),(1345,140754603188460),(1347,238048629882912),(1348,7896030720147173081234),(1351,7464194160628172102771762962612230),(1352,534855084482612888824553070738),(1354,122606016749714),(1355,2548009),(1356,1657385142991585325),(1357,837758600931737658),(1358,3449189),(1359,7859114700806403817619),(1360,954858789118541908),(1361,139103791751321),(1362,1603340847884378153),(1363,12550840484),(1364,92919873962120),(1365,959367336212717704),(1366,2629941),(1367,12147957907),(1370,3416365),(1372,1900697),(1373,10478313601414578995212),(1374,1126026914529951907),(1375,990912329042010260),(1376,1769641),(1377,1384601),(1378,12148048035),(1379,84122707067016),(1381,12148088995),(1382,3416421),(1383,3023205),(1384,869292046204256390),(1385,3121453),(1386,8560262136582059917444),(1387,9372085530456936251565),(1388,824256599149428880),(1389,105015240040582),(1390,7969961814378463568008),(1391,869295345141858454),(1392,869295345141883030),(1393,815249400700051589),(1394,37782178872765186853543961),(1396,963875885588340800),(1397,1764762774112797123438590556241924),(1398,70125667260751747770007684),(1399,9445881521099196866743),(1401,16980443329),(1402,1900757),(1403,1745065),(1405,4612235483973226405900),(1407,208915598639163),(1409,1040450275608510614),(1410,815240603533221912),(1411,1148518522240098454),(1412,2398315446753187594260),(1414,99517413482644),(1415,16980312257),(1416,1035933479626268736),(1417,1535756613347213332),(1418,195720318050340),(1419,959353042561581192),(1420,140204712984792),(1421,104465887043750),(1422,140204713033918),(1423,117110270763165),(1424,1148524020670529670),(1425,15384998937023700443156),(1426,1441256888481480736),(1427,841892317396766186440424194068),(1428,6085460710890110692861538700902412),(1429,208915598770205),(1430,17181253785),(1431,140200283398294),(1433,1441187618846335008),(1434,16845856892),(1436,1148522920890466438),(1437,8560262144282265428104),(1438,12282405012),(1441,11585104753182225391642),(1442,16980123817),(1443,140204713017537),(1446,208915598639155),(1447,941357886042505367),(1448,14056981982504316190740),(1449,37782326356633139330547744),(1450,11400650838089365364756),(1451,196266382737444),(1454,103367511432038939215175702),(1455,17047478427),(1456,1612349146650828841),(1457,169882936098924),(1460,1657384043480096785),(1461,37783433354946639397421081),(1462,13135468948547038519332),(1463,169328750534692),(1464,14352044320389790793794),(1465,1076457628526428294),(1466,1387138925356982292),(1468,117110539198621),(1469,1139531116543770772),(1470,15503917225),(1471,1004400035360940166),(1472,193137688850243785514731831302),(1473,972865490979594373),(1474,1387155418031357977),(1475,32039854998548796428886020),(1476,4612235516959917473817),(1478,10920936392637465042980),(1479,14021128846213328470052),(1480,1396180759362289671),(1481,4612172442925231693872),(1483,968374537145335961),(1484,1387141124380270633),(1485,11400650846886532186148),(1488,472919693773339706811528429588),(1489,1783485381862867010),(1490,3514649),(1491,23576857594766550171230217),(1492,128655344099495),(1493,11437512782895236112425),(1496,99517413359749),(1497,968378385771675801),(1498,139104060408001),(1499,175926222913565),(1501,2398315442904896897044),(1502,17181630617),(1505,230901804245024),(1506,1582191373794443236556237485244420),(1508,2097305),(1510,169328482099236),(1512,126034354013955922254266373),(1513,102762089264516544363667481),(1514,1040435979809603753),(1515,75565722854139123649912966),(1517,99517144924204),(1518,12544339963460102823956),(1521,3449129),(1522,31434469602905265302405128),(1525,12544348968460132958228),(1526,102816485318825),(1527,108864805871769),(1528,1040449173949014168),(1529,4612172464367922995236),(1530,7969952814327443783828),(1531,37783433282890696774795284),(1533,11437512780696078565398),(1535,10330568524683446263828),(1536,3984960620922673635364),(1539,102816485245076),(1541,26296534932601183614009369),(1542,16020111928430140967780360),(1543,8006589573104699326596),(1545,208915598368797),(1546,562979093701009416),(1549,1139539913844867250),(1550,9371761236095836373138),(1551,99517413400709),(1552,114362364010649),(1553,815243902067245096),(1554,8117346601489669456017),(1555,1387141124380196884),(1556,1441187617906696217),(1557,193132549882357630730099539972),(1558,131403183644834),(1560,1126004372997906579),(1561,15385147558010628513860),(1562,1148522920622030982),(1563,1126004372998037667),(1564,1387138925357015081),(1565,954846687443263509),(1567,995415928669397190),(1569,1531271707766464541),(1570,257507548283359593711190442004),(1571,463042169349179571497212215443),(1572,995415926924337330),(1573,11437445230550093045801),(1576,10256772556582583205911),(1577,415961757322706005379592093700),(1578,1058450378587562157),(1579,1148524019462701190),(1580,102816485187737),(1581,1153061707172241598),(1582,954862087989067925),(1586,1153060609606901933),(1588,1603340847951536164),(1589,779215655408902277),(1590,579412159930207684309101592716),(1591,824256599484997779),(1593,1148548761762881719),(1595,940928126220059082455077281833),(1598,12148121763),(1600,10478313619556520902676),(1601,130857387704486),(1603,12147990675),(1604,59156649995001022158925769904367149092),(1606,797232803100295327),(1609,3984960620922673668137),(1610,9445881489758753128582),(1611,421969742677092898114105378711087295365124),(1612,1612345296145539113),(1613,6899870508621260685452),(1614,17249050688),(1615,1657456061760471088),(1616,17247993920),(1617,3136239255646816829469),(1620,1153060051394281558),(1621,25691703047370651400871958),(1622,15385147566806989709348),(1623,1053962173263855674),(1624,17181761705),(1625,94569274712101),(1626,1582216129874555527191914881269764),(1627,16980344896),(1628,17046904934),(1629,1053962173263740972),(1633,17181941980),(1637,10330573020586223763473),(1641,15053020596840490975298),(1642,1787942247279435780),(1645,12282405028),(1648,7084373982552615551020),(1649,954852741670437013),(1650,99517413433477),(1661,175926222913561),(1662,175926222856217),(1663,563017029469773844),(1664,1603340847884443689),(1666,729669461565677652),(1667,3800344561398210437140),(1669,27404360062709763976092039114932252269254893764612),(1674,128105990373440),(1675,4612235518062315241520),(1676,16980287681),(1678,195720251244580),(1679,1860053724232704050),(1681,1387155418434150425),(1682,1441187618846269481),(1686,193519952715808),(1688,9224173766658688598148),(1689,202317119479856),(1690,108203214755541697383677987),(1691,15237830327094399754299),(1693,815240603533221972),(1695,175926223028253),(1698,1603340847951454243),(1699,105564659392553),(1701,9297974253752610160668),(1706,10920940892388331823109),(1707,886463599936530901493638414374),(1708,89464347821974261319671843),(1710,9445881489758954430598),(1713,4612068860133063893024),(1714,202317388120143),(1715,1396215947962236935),(1717,99517815881782),(1718,1148524020133937302),(1722,1387155418031472645),(1723,815244451488366616),(1725,13135468946345599344676),(1727,1603340848153296964),(1728,1711436583582261277),(1729,1139541012483776675),(1730,84628054184642345204613125),(1731,1135024762164011111),(1733,1148542163887808695),(1735,37782178872757490272149529),(1736,562985691508973593),(1739,128105185067060),(1740,453140762884022259545769967701),(1741,17114661057),(1743,12544200349122673451028),(1744,100617461989524),(1745,1040450275608289427),(1746,208915598581805),(1749,4612235514761900826665),(1750,7895936133009253769302),(1752,70126220951332925597876386),(1754,169882935853115),(1755,689133215486844949),(1757,9297888682611179692156),(1758,4612235514763108786217),(1760,12147916947),(1761,140202028310681),(1762,77078245444446037107785886),(1763,208915598762029),(1765,4612172457769041264672),(1767,1022435876964696212),(1768,7971754532725210340484412470247428),(1769,56628540186665),(1771,1761449),(1772,100617462005910),(1773,84628054184646193965113349),(1774,1153061709118038183),(1778,3023169),(1779,96722035251742287713402889),(1780,1072079650509884789125405712390),(1781,175926223028255),(1782,175926222970911),(1783,14056968488198980911154),(1784,1135009372893569078),(1785,2097321),(1786,117112082825364),(1787,17114833112),(1788,108203214755541699262816303),(1789,140754468831419),(1790,2097365),(1792,729669461565677620),(1793,17114833128),(1794,255035295425001064963810598944),(1795,1058448728716058778),(1796,1148557008368713906),(1798,7896030721796641939608),(1802,1445715960774066224),(1803,76472638606797828695203973),(1806,118780098020886115820675078),(1807,3984960626420701569065),(1809,1582191373794627758048966672064521),(1811,3210116305033915342873),(1812,7969817686545936883848),(1814,292182262422707962826025648148),(1816,175926222856209),(1817,1153027618821611665),(1818,53171269989667405922270528087676813318),(1819,25390246427773483714920452),(1820,16980123801),(1822,990910679573217413),(1823,815249400431583365),(1824,453140462202256012408494563380),(1826,99517748977817),(1829,103367511432038939215175750),(1830,85837127704314202382565381),(1831,20771378191892214460268510194447024134),(1833,65289927305006456155340949),(1834,2535603287448121600099510995271700),(1835,9335106465120168443968),(1836,195720318345252),(1838,17114529985),(1839,9482702919763586662558),(1840,7969952814327443783833),(1841,3984960620923009237033),(1842,25502392427),(1844,208915598630941),(1845,196271215050844),(1846,453140763732585997735291535452),(1847,968391031162069145),(1851,120960574963860),(1852,120960574455955),(1853,990910679572709509),(1854,855784545655709849),(1855,25502392411),(1856,57733070796056225020788876),(1858,208915598770267),(1859,169328347783188),(1861,9371914380475614281880),(1862,391859900382593053),(1864,815232906212769832),(1865,95668116070537),(1866,126035128867282862048190484),(1867,7969952806079965593733),(1868,12550840468),(1869,6420228132309881241733),(1870,4612100391928666128416),(1872,96768365985945),(1873,7896071203610115440665),(1876,1053968771273293926),(1877,819747499144962088),(1878,195721459195940),(1879,544758907139085341769740632196),(1883,37782732306615895811457044),(1884,954868685662224433),(1885,141298787909676),(1886,141300130086976),(1887,1157530668894224433),(1889,702645113142878232),(1891,1878069770264682516),(1892,99517144924293),(1894,8634067138275356352722),(1895,37782916756040584928665625),(1897,7822243745500997779500),(1898,1058467422695686300),(1900,1144013822497169554),(1901,12483272827),(1903,1661896990164615260),(1904,1053962173935091798),(1905,982944340424173133789904551940),(1906,1040432131183288470),(1909,1044930232648343685),(1910,8560329682332482404521),(1911,68727664861220),(1912,175926222888985),(1913,1148518522240229545),(1915,534854480019477870189562626146),(1916,9445881521099197071574),(1918,12752183431),(1920,129207449059484),(1921,1153060609606934763),(1923,141301472264276),(1924,100617260679327),(1925,1657385142991724589),(1926,1144053409278304469),(1927,195724143730791),(1928,195719982391341),(1930,104466155495590),(1932,139650124816541),(1933,65289816615538114251784324),(1934,980545228057575189967366504454),(1937,9445881505694423179319),(1938,9297974255401676275756),(1941,208915598770253),(1942,563017030543188009),(1943,208915598860396),(1945,1153060609606770845),(1946,209460522156052),(1947,140754468946125),(1948,17114833101),(1949,176475307679785),(1950,2398355982999265607721),(1951,2398315446753187569689),(1952,7896030721796440563864),(1954,9224214310602019152016),(1955,9372085528807870251165),(1956,1892505),(1957,15436415081),(1958,1396170314471628838),(1959,1253481),(1960,9224407969235226517672),(1961,972863841443676305),(1964,846786653429897556466059370521),(1965,562997787881807901),(1966,17114833049),(1967,810740296265924657),(1970,815249400096039045),(1972,7084364968756828586048),(1973,972895181216448648),(1974,6752301060730723270792),(1975,1603421116864192565),(1977,6004246906455479508353444831428612),(1978,32946327948270095409659908),(1982,842272647731642501),(1983,534848131240499553913602703496),(1984,76473302901278405414985782),(1985,169328347815956),(1987,130307564789922),(1989,1657454962383061040),(1991,169330495365139),(1992,15436898475),(1995,9297983254902872915992),(1996,1139529467276206237),(1997,8154420250116200046739),(1998,9335178522164785946787),(1999,139650863104153),(2001,887299847174111366),(2002,99516809453652),(2004,66498890031626628634001542),(2005,3837215526049129168904),(2008,169328750534697),(2010,27985420410),(2011,21542969466),(2012,64684283659445092863901845),(2013,968378385771700377),(2014,89070643503128),(2015,1387155418031357981),(2016,983017480915911197966488092676),(2017,1387155418031431685),(2018,983017481616946023962465419270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2186952 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2e04b8f5b12c1 0x244c1458c5d04f5 0x1d40a189dd01f6 0x9ee4e8809712c2) (w 0x19cc12f8f350e41 0x3ec13d81c71292 0x50c4ee89d10b3a 0x24bc04b896100ea)) (q (w 0x22643ef81d8838f 0x71c4c5838315fe 0x27742ce80fb125e 0x25c4b080750286) (w 0x10c26341c793a2 0x1dc6eb8475091a 0x5b42b581c70c76 0x102a0b6cbc901de))) (q (q (w 0x71e226844906ea 0x23dc04b80d712c1 0x76607789d102da 0x1740ec8cb713b9) (w 0x3bc4e8816d11ee 0x5b62b08adc81df 0x1c44318c35102d 0x2eda0ecc8d300d6)) (q (w 0xf0c57f427b86ca 0x29a2145c3f907ee 0x139214ec3430cfe 0x25844978f4b10fe) (w 0x2c3c4ee42f9812e 0xbf62a78ac105f2 0x37dc4ee8ac105f1 0x258403a82fd00e6)))) (q (q (q (w 0x1ca17ec54f012e 0xd4603a8b191546 0x1ca07cc0f903a5 0x27740a18bb50e56) (w 0x1d417e865d0cd6 0x139a17ec09712c2 0xdd607785570aaa 0x632154c2a907a1)) (q (w 0xbf447b43c38902 0xe7c23f42fd86ea 0x2bfa0ecc07103b2 0x30544ee43758b3a) (w 0x24bc1b2856b1bee 0x1d4039805b03b2 0x7664ce809712c2 0x15ac0c881fd0375))) (q (q (w 0x764077836507b7 0x2cea203c99d0b3a 0xd340af8ea108ea 0x15ac31d83db031a) (w 0x3bc2ce8407125e 0x6360ec899d0a1a 0x1cc0c68f5d13b9 0x63604b896100ea)) (q (w 0x25c4b080750b45 0x45c5aa883c83b3 0x101e5aa8a0887b7 0x224c6f6806f01b1) (w 0xd942c7406f8ffa 0x3f0407c898a81b3 0x10f43af83f503fa 0x38c6f685fb0066))))) (q (q (q (q (w 0x1d44e189af11a2 0xce077809712c2 0x1fec51584851865 0x1f945e680d90066) (w 0x101c08c806f13fa 0x167407083db1226 0x6344bb81d913ba 0x26bc468899d00e6)) (q (w 0x258417e80751386 0x2c842244033812e 0x2582037c221184a 0x22643ef8097148e) (w 0x1bc4a486730e42 0x244c46989df0e9a 0xcc17e80ef07b6 0x25c4b083810b3a))) (q (q (w 0xcc05689de80df 0x2c41ce82a8815b 0x1b40ac815d10c6 0x3d4c0c8818b081e) (w 0x73a06cc8d30442 0x15ac06c8913022e 0x1bc4bb80ad125e 0x25c4b082fd01de)) (q (w 0x50c5e440338066 0x258401989dd00ea 0x13644974033812e 0x277404b89610c76) (w 0x117c51481431572 0x274407785690a62 0x25c4b080750066 0x1be3a48ef88067)))) (q (q (q (w 0xbe2056c2df1985 0x2bdc4e840d98cd6 0x23dc04b896101ae 0x36405689dd0066) (w 0x1bba019c0ad13ba 0x18ec06c40ad8aca 0x35c4e885650dda 0x230a070c09712c2)) (q (w 0xebc3ee8a3b1b3e 0x1cb433f894904da 0x274417a8ea90222 0x25842dd85b50b7a) (w 0x2774019858d012e 0x104c4bb40ef81c2 0x7bc4ef87bd0ba2 0x21042f285c90fb2))) (q (q (w 0x155c02e8b23133a 0x3844ee80330b1a 0x82c04b89610212 0x1ba207cc0ef1226) (w 0x16c475480ef0a6e 0xcc07089dd0b6e 0x2f72070c0f913a2 0x215404640ef9476)) (q (w 0x1964070408d912e 0x1c6c37a881481f3 0x1c8412a86710cc2 0x1d244fb8a2b13ba) (w 0x166409789df0ff6 0x25844e189af11a2 0x384019858d012e 0x1924019c0f9133a)))))) (q (q (q (q (q (w 0xce0198540812f 0x291c136866f18d1 0x25c06c89dc81c3 0x2b8416840338066) (w 0x25e03b815f02da 0x6c1d08a9507d5 0xf9c1d18a9481b3 0x1d0c06c8c2d07d2)) (q (w 0x26b206cc70b0e82 0x1c2c3a040f9952a 0x50e0cb88a2825f 0x15c02a81d713e5) (w 0x22cc05480a7013e 0x1542ac8a788317 0x104c46d418d80b2 0x22cc02b805507ae))) (q (q (w 0x1741b3889e839f 0x63444181cf10ea 0x15c00c800f002e 0x28e20ebc8b300b2) (w 0x200c3ef84371b6e 0x2a820ecc05300aa 0x304c1ba885d162e 0x640078055002e)) (q (w 0x2a4053809f00a6 0x7bc0ec889883df 0x376445783d707e6 0x62c459805700aa) (w 0x190426141d991ae 0x27dc51583e104aa 0x1fe43fd82d30fda 0x22bc2cb8215005e)))) (q (q (q (w 0xf5c1bf839307e6 0x231402480551512 0x1bdc4598057117e 0x3ef446b818b03ae) (w 0x3c00b884903b2 0x73c45d41d78032 0x104c77e41cf83ae 0x27dc7d841d79092)) (q (w 0x58c45781cb0ff6 0x3c00c80170dfe 0xf5c1f981cf0316 0x15e459805500ae) (w 0x21d402b863b114d 0x380c0078019002e 0x3c00b8849039e 0x16d425940578032))) (q (q (w 0x62e15c872f18ca 0x3c00b81d700ad 0x1cba02bc8b30032 0x9c3ad41cf8e96) (w 0x84c3f9817902fa 0x231402487850806 0x67c0e7417d917e 0x6400780171092)) (q (w 0x2fac45d858d11ae 0xf9a0e7c05d0a2e 0xe5449241c18382 0x4be206812e83af) (w 0x1bc454d83890a31 0xcc34e8ef906f2 0x389c45786e70c6a 0x2a400c800f002e))))) (q (q (q (q (w 0x53c370874d094a 0x15c0c088cf09ee 0x2a820c0c4a711b6 0x29c04f8181044e) (w 0x39720c0c8db0152 0x236c0c0889f0ad6 0x235c2ed8a9a8303 0x212402b82370e16)) (q (w 0x64007801710ea 0xfcc2ce850683b3 0x764037874711ae 0x29c2ea88831092) (w 0x3c43a88cf0dc2 0x15c14a8019002e 0x5c4582822a80df 0x2e843a34171831e))) (q (q (w 0x155436880fb042a 0x14c42ea869d029e 0x132431a88cf0a52 0x1594244848d14f2) (w 0x15402e8aa108ce 0x29c04f805900a6 0x129c25280570152 0x6400780171092)) (q (w 0x15416a8f7e83b3 0x15ac053809f00a6 0x18d401984a500de 0x21741a188d680df) (w 0xe047318ca30cd6 0x20d41b284a7094a 0x6400780571ba6 0x5c445741ef802e)))) (q (q (q (w 0x220c36c86d103de 0x1a740378a790a92 0x15456a86350066 0x29c04f805900a6) (w 0x227c2b584a70152 0x3c43a836503b2 0x1be0c08019002e 0x229c31d8d9b11b5)) (q (w 0x274424417180de 0x60600c800f002e 0x1542b48b171efd 0x156053809f00a6) (w 0x21d40c08ac3113d 0x5c03788a702e2 0xaca037c019001e 0x184423a41718c22))) (q (q (w 0x7be30885fc83b3 0xca109c6111435 0x1894019422b8c36 0xaa6308869c846f) (w 0xca158c6110561 0x18e401942b38c6a 0xa9e153803285a7 0xca16ac5f90065)) (q (w 0x11cc01942df8d32 0xab6156803285eb 0xca17ccb030065 0xa9401942fd957a) (w 0xd0e5038032854b 0xca1b3c5f70065 0x368c01943799912 0x101e6d8803287b7))))))) (q (q (q (q (q (q (w 0xca204ccb10065 0xffc019440b8e4e 0x119e30888b487ff 0xca144c2890065) (w 0x18447a5447388fa 0x11f65be803288eb 0xca242cc830065 0x188c01940d181a2)) (q (w 0xb5e16b8032891b 0xca254c6111621 0x2fc401944b39dda 0x131e60d80328987) (w 0x3d4226cc6b50065 0x29bc01944e78c22 0x14165ea803289fb 0x3e1a283cee50065))) (q (q (w 0xa6c01945178c22 0x5ee0bd80328537 0x842245c6110915 0x3d2401942118c22) (w 0xbae30882ea8067 0xec2295c6111f21 0x13cc24443b18c22 0x1bc04f805900a6)) (q (w 0x62c37b80208913 0xdfc36983c10a32 0x15c00c800f002e 0xe24063817c8317) (w 0xf2c4f4838b071a 0x2884512876d0792 0x3ec0e7881d104e 0x20d442e818b076a)))) (q (q (q (w 0xa542f78dd307ba 0x1742ab862b0566 0x21cc27b814f0dc2 0x3c00c80571c4e) (w 0x2a8441d86e7002e 0x5c04f80a9014e 0x1222063c019001e 0x3c037846b0abe)) (q (w 0x6400b80c710ca 0x11ac24440c7801e 0x21f4037800f0ad6 0x6400b800f018e) (w 0x15ac2798f1a818f 0x3c00b805d10fa 0x1bc02c80530032 0x27c05480a71542))) (q (q (w 0x1663a6884880a7 0x3c00b805310ea 0x152029c0c70032 0x5c42480531b86) (w 0x55a02ac019001e 0x841b2866b0f36 0x1d343a4863310ea 0x212445f88c50092)) (q (w 0x155402b814f1076 0x1540c6886510fa 0x3c00c801700a6 0xe241fa8e048093) (w 0x14c0248dfc80ab 0x2ae40c0887c8093 0x64007801710ea 0x2122029c049056e))))) (q (q (q (q (w 0x5c00780531b36 0x3e024863b0032 0x32ba00bca910a91 0x21942158e531b16) (w 0x15d407d858d0aaa 0x12bc22c854f0a5a 0x11742518457095a 0x174441816f08b6)) (q (w 0x219200cc00f1092 0x5e443d8017029e 0x3b1c65787971b16 0x3ec2c682150856) (w 0x12bc22c852d0aea 0x11742518457095a 0x174441816f08b6 0x159400780191092))) (q (q (w 0x5a00cc05d1106 0x34ec2e240498ab6 0x115c2568eaf0a5a 0x6443987130946) (w 0x3c22d805d1106 0x6602e88830aca 0x9cc432836510ed 0xf046b583c50092)) (q (w 0x5bc257845902c6 0x382437f805d1106 0x117422d80190042 0x1260078849013a) (w 0xf142dd813b1be9 0x116c22b88490092 0x220c00c802102de 0x14ba00cc00f00ba)))) (q (q (q (w 0x12bc42e82a11a0a 0x34c2024c00f0a1a 0x34d2029c00f1ad6 0x152c374405788de) (w 0x3c058406f8ac6 0x29e0078b7e813f 0x2c82054c00f16e5 0x3c59c40b1801e)) (q (w 0x4ee0078c34818f 0x103a0abc00f15b5 0x3c4764163801e 0x60600784a282fb) (w 0x116a0c5c00f0359 0x3c257418d801e 0x73e0078aec835b 0x1172139c00f0959))) (q (q (w 0x3c22b42a1801e 0x103e007884e8783 0x104222bc00f1351 0x3c6984411801e) (w 0x11760078c5688b7 0x25fa244c00f1929 0x3c1b744a3801e 0x12b60078d5c86df)) (q (w 0x2f5a257c00f15a1 0x3c16b44f3801e 0xb4600782d085af 0x18f2297c00f0d3d) (w 0x3c7d44537801e 0x89600782248a77 0x13a229ec00f1f45 0x3c2bd44e9801e)))))) (q (q (q (q (q (w 0x436007810c8a83 0x25a0e3c00f038d 0xc04342400f801e 0xbcc03c81ae812f) (w 0x87420741af8036 0x1d8a0e3c1c7044a 0x203c6fc82c500c2 0x1f6c2378a250ed2)) (q (w 0x31140a7814b0faa 0x444655881f1a0e 0xa542f7838100ea 0xcac05e8c2a843b) (w 0x312c0f18b8d058a 0xa541c080750792 0x7ac06a809e817b 0x8720f1c4490672))) (q (q (w 0x8761a181eb8c66 0x97c61c87bf0651 0xa6e2b5829a844b 0xb1674d815d013d) (w 0x12ba195c2a702f5 0x150a19cc43f1cfa 0x1de43b9443f86ba 0x2f22a1c0630106)) (q (w 0x80421b40bd88c6 0xe7436d420187f2 0x92c1e8443785aa 0x15262ac82f88497) (w 0x1d3c2a5c2b30dcd 0x15e615b809c8abb 0x15ee16a8a65035d 0x15942c7c2b30dd5)))) (q (q (q (w 0x9041878c2c8b2b 0xd3c120c4470e82 0x1bdc01d8aa7081a 0x1c2c120430f8de2) (w 0x906553840d069e 0x1b641cb853d0a59 0x4c42b483b50776 0x2e6c1d6434f955e)) (q (w 0x16660ec8bee875b 0x8da2d1c633171d 0x1dc16b45bd851a 0x288446042d785a6) (w 0x17361cf8c6e8b93 0x394a2e7c159165d 0x94475045db85ea 0xdcc1b5809e8bd7))) (q (q (w 0xeb65f983ac8beb 0xbd4203801b002d 0x18bc05e84908037 0x1f5451082670bde) (w 0x2f652087db0ed2 0x19ac319826709c9 0x124609c8f7c880f 0x2482034cacd00d1)) (q (w 0x2bdc49045f79582 0x17f620389e08bf3 0xd9479f89171022 0x1594372894304ce) (w 0x1d403982ab11f6 0x97471b45ff9342 0x181c72c84ef006e 0x180631685ef0d6e))))) (q (q (q (q (w 0x245c0848e870195 0x3fc300865d14d2 0x1ffc4fb8acd1032 0x143446c843d0ff6) (w 0x3fe2b287bd042a 0x1d4407f83650195 0xaac2b285ff11f6 0x3fe4d0807500e6)) (q (w 0x1522065c5650195 0x31405b89db028a 0x13f421b803b12f6 0x9b458440b7842a) (w 0x140414e894d1d7e 0x48c42480b70db2 0x85407d87bd026a 0x15941a940c593c2))) (q (q (w 0x27dc566826d0cde 0x29a2091cef10ff6 0x23ec0918ebb1b06 0x2afa09ac9e10b76) (w 0x16ec3de81350aca 0x39e400c413593c2 0x27842dd88fb026a 0xae456b41358556)) (q (w 0x354636429d94d2 0x69c29e82470146 0x174c10181d116f6 0x29a433f808f053a) (w 0x4400981231d76 0x16ec06287bd026a 0x1d403982ab11f6 0x3164d089e101fe)))) (q (q (q (w 0xa2449982671775 0x245c084829112f6 0x23ec10a89db0aaa 0xd3413e832281ab) (w 0x9ec67d807b1266 0x27f43d687fd037a 0x131c1bf83a90fba 0x16dc2d8872905b2)) (q (w 0x42410a8e3d0b1a 0xbd41ed8e8a80f7 0x3aec03d80190ab6 0x156c3de80b70c0a) (w 0x31448b80d509fe 0x1d403982ab11f6 0x102c4d089e101fe 0x268403a80730556))) (q (q (w 0xbd461f407b81fe 0x1c4c3a8840a816f 0x1cc15580ff00f6 0x24c2039c9a100ea) (w 0x1852062c98d1f62 0x26ea06ac4df09c6 0x1d2403940ff80ba 0x6dc1d441238e9e)) (q (w 0x34b409188111216 0x4d627084dd0bc6 0x69e4e381230f6d 0x69c0dbc5ef01a9) (w 0x69e03a87d5144a 0x4d41c188b70075 0x13742f1858d034e 0x4d64e3812309c2)))))))) (q (q (q (q (q (q (q (w 0x1594372862b036d 0x28944e3812300ea 0x222209ac135107e 0x37dc4e541a78bde) (w 0x3d7447741b78abe 0x260a0e8c05d1396 0x2f4c2c682b51a46 0x7444ca8e3911de)) (q (w 0x20cc3ef89bf09ee 0x6dc165882b1406 0xd420dbc07509c2 0x26ea0e8c63b0ad6) (w 0x4d64e38135036e 0x1f7c6fd8b6f1305 0x99c06a865d10c2 0x6de31585ef09f6))) (q (q (w 0x26fc344823d124e 0x137c03a81230aaa 0x23bc09a89c709c6 0x48c0db83508407) (w 0x1d410181d1124e 0x153c4e384e309be 0x19ac0d34123826a 0x137c26e862b026b)) (q (w 0x1d344e541a789c6 0x26fc2af86ed036f 0x155c2ce81111c5a 0x80e27084df00ea) (w 0x69c1018af71375 0x19ac27d41a780ea 0x69c49384e309be 0x34ca0d3c12311de)))) (q (q (q (w 0x18c41b28cfd1bca 0x69c4ca8073013a 0x101c091407391de 0x167427b882c8247) (w 0x15a42b189bb137e 0x138426f84dd0a9e 0x2b0c49341a78dd6 0x69a039c0730246)) (q (w 0x48e03982d300ea 0x69e02e81b71329 0x26ea0dbc2d315e9 0x23bc20481b7034e) (w 0x1ea091c0730246 0x271c03dce0315e6 0x48e03982d30246 0x48e0918407124d))) (q (q (w 0x48c4e382b300f5 0xd94699407380e6 0x2ac050817c8247 0x28e051810c82fb) (w 0x90203dc71300f5 0x1bdc2f4410d8e9a 0x236335808c836f 0x54a101c6df0a31)) (q (w 0xacc00d41538dc2 0x8f612680d88037 0x3fa120c20b0851 0x2ae458c88ef0aca) (w 0x15744ca82b31396 0xd9c2a0852c81ff 0x3fa123c2f509fe 0x1544725424d8c5a))))) (q (q (q (q (w 0x272a144c4e109be 0x34644dd42b59c06 0x35442f88310512 0x3fc36e824d0bde) (w 0x48c4ca4289937e 0x289443689270512 0x26fc36e85ef01aa 0xad206ac0ff049a)) (q (w 0x1d243ec80d50c76 0x137409a40d59396 0x3544e384e309be 0x48e11389ca81ff) (w 0x91a09ac6dd0b1d 0x25bc2d986df0566 0x242c09b8b1f0d46 0x26544e5836509b6))) (q (q (w 0x249c09a876b0246 0x26c04c80951582 0x271c24d84990926 0x1594039895901aa) (w 0x1bac31580fe80e7 0x15942c780730aca 0xacc36e80fe80e7 0x1f644df86e70c56)) (q (w 0x1ae476f8d64812b 0x18ac15980ff0cd6 0x26ec06a89c70b3a 0x69c477409980e6) (w 0x25403989bb1572 0x17449d40738132 0x31f443e409591c2 0x4a402e81330242)))) (q (q (q (w 0x21d204cc129012a 0x4a404a809918fa 0x323204cc1210266 0x8fc158409b8156) (w 0x3fe0398a5281ab 0x2f12091c0731701 0x1cc3af413580e6 0x9360398814834f)) (q (w 0x1e02144c0730efd 0x1cc1f642b580e6 0xd4603987628597 0x1d721a9c0731009) (w 0x1cc5b8436780e6 0xfb6039849e87b7 0x112a214c0731a15 0x1cc64b443780e6))) (q (q (w 0x124e0398aea8897 0x772103c073040d 0x1cc71a41dd80e6 0x126e0398cb48933) (w 0x334a24fc0731c9d 0x1cc19344db80e6 0x13760398f1c864f 0x1af226fc0731c45)) (q (w 0x1cc41144e180e6 0x13ee0398ba689c7 0xc12060c0730181 0x1cc6f4430580e6) (w 0x146603989fe89fb 0x68a2a4c0730cd1 0x1cc5d141a380e6 0x2ee03980ba8ab7)))))) (q (q (q (q (q (w 0x5d2014c0730051 0x1cc145417580e6 0x94e03982528517 0x7aa29cc0730a71) (w 0x1cc10e41eb80e6 0x2f603980bc843b 0xf62039c07304d5 0x179a135c36506c2)) (q (w 0x19fc7c043d9908e 0x1194404824c8abb 0x10a40ce83e2849b 0xb7427d80b507f2) (w 0xc3452f854d0056 0x1f4450581070612 0x1f543ed87ed0ed2 0x99c5078fb10706))) (q (q (w 0x399474285a8820f 0x274c7838dfa833b 0x174e3858f448853 0x28fa1a0c341013d) (w 0xe7415845e78dee 0x3a41da45e987ae 0x220a2ffc743152a 0xfac2ff8ae30882)) (q (w 0x220a220c70b072a 0x17fe69d81a91762 0x1cb479b867f02a1 0x28c4409460193a6) (w 0x9442f6866b0396 0x3a407b83b90db6 0xfcc4cc85ff152a 0x2fb44958441021a)))) (q (q (q (w 0x161c3008395035e 0x1c1430040e98e16 0x3a42eb40f793a6 0x2752074c58703ea) (w 0x4520ebc0e903ae 0x11064e980f70afa 0x17fe1f5870b13a9 0x17fa300caaf1105)) (q (w 0x168a2ffc39507e6 0x28ac1d982510cd6 0x24ac0e587fb159a 0x266422085ff17da) (w 0x3a61ca80e903ae 0x72c33586331c29 0xc440c541d786ca 0x274c07b8429078a))) (q (q (w 0x1cfc345828103ae 0x3a4385874307e6 0x4344cc8bed1256 0x3a64ea83950766) (w 0x18ec4798cfd1255 0x200c37386e90ad6 0x3de37b87191132 0x68a0ebc0e9130e)) (q (w 0x68e5b08a8f0d1a 0xaca188cc1f0c01 0x11066cd84299dde 0xe641d9825113aa) (w 0x266407489870dee 0x53c03245a383ae 0x3ed43cb406582f2 0x275422e81fd00ca))))) (q (q (q (q (w 0x25cc07d86e90a9e 0x220c1408cdb0776 0x31f418888f30b46 0x261c37b81d71332) (w 0x31f4188406581d2 0x10540ab8c6c83af 0xdf418d431188ba 0x266450082ff0af2)) (q (w 0x1d0c39f83110692 0x336c1dd803d13aa 0xf663e80e90502 0x1cfc70482130455) (w 0x220c1cc83b313aa 0x15fc2be8c7d007a 0x19fc0a887030e5e 0x75c37388f30d02))) (q (q (w 0xd0201ec06513a6 0xc8c18e80c903da 0x261c07b89d280cb 0x32601e8a8301d2) (w 0x55c3a2868b1a2d 0x1bdc1a6836d014e 0x194128844081ef 0x366c31580f7088e)) (q (w 0x1bdc064899908ba 0x3a44c38a8313a6 0x23ca01ec9d5007a 0x19ac4e940658ad6) (w 0x3a639281ca8193 0x32207bc38907ea 0xf432e89d51506 0x3261fc8dea807b)))) (q (q (q (w 0x48a0ebced50d0d 0x1f5c47941ed866e 0xca115c9d50af2 0x94a17fc9d50956) (w 0x1ff45108acd17c6 0x25cc05987f90ff6 0xfcc20e80c70866 0x269c0da820901b2)) (q (w 0x18cc4a283610cde 0x2d41c6844a81b3 0x356413082c91c6e 0xc342a687b50c1e) (w 0x288455a8acd17c6 0x19bc3fc87fb0ffa 0x269c0e5863304c6 0xd0a05ac3611192))) (q (q (w 0x2d41f9823d0916 0x8a44b98395128a 0x23cc01e80d9121e 0x2754115892b05fe) (w 0x1bec0cd83e2816b 0x2c741ed828907e6 0x11943458391100e 0xb8417282dd1c6e)) (q (w 0xc242a6860f1e16 0x1fb455a8acd1032 0x1fec3ff806100be 0x85467d8fab0ff2) (w 0x18cc13183610cde 0x2d44c388c9134e 0x15e4495803d128a 0x3665e488f313aa))))))) (q (q (q (q (q (q (w 0x24ac06c8d9113a5 0x261c5e488f30af2 0x24aa05ac9d5016a 0x251431d82b31e5a) (w 0x26646cd830f007a 0x275206cc9d5016a 0x112404d80a9163a 0x266406c89d3088e)) (q (w 0x2a66f9803d016a 0xd7413182750565 0x25cc373803d128a 0x37cc495837f0726) (w 0x25ca054c0a907e6 0x19bc3ec8f411926 0x8fc4a2892b06ba 0x1045e4813d050a))) (q (q (w 0x2a41d98a1d076a 0x1b9c1598df3007a 0x2a61c98376807b 0x3caa05ac03311e5) (w 0xff426f40d98a92 0x5320cdc3cb0792 0x3f120a6c709187e 0xd41d742099f1e)) (q (w 0x12ec4ed4035806e 0x375c4f0822b922e 0x1744d0874f1e32 0x3944bd8ac311f6) (w 0x9dc424423d856e 0x29d45658ed904a7 0xfd41c48c0a84c3 0x9de57b89d484eb)))) (q (q (q (w 0x12fc4ed423d847a 0x23ec57b8dd713aa 0x162444988211586 0xb744fa894c85bb) (w 0x1cc216ec917047a 0x1b6c28b82131e02 0x67c07680e70a0e 0x2b2c4ea8a1f167a)) (q (w 0xe4c561826119b6 0xb744f04213847a 0x9da109cf190426 0x16d47a3423d80ba) (w 0x1b641cc801684c3 0xb1e03082c685bb 0x1392170c07517f5 0xd8c48b42e584da))) (q (q (w 0xbfe10a820f11f6 0x2abc60f8c7d1091 0xc76134835a8623 0x1ef46328f0d0e5d) (w 0xaca1a0cc9d0647 0x1f6c50586e71cb2 0x99c5e488fb170a 0x27840cf872d0cba)) (q (w 0x1db45ff897a86b7 0x367c36d88270726 0x1f6415989db03de 0xd6c4b28af318fa) (w 0x3cdc16c857f0b1a 0x319413089170216 0x27544f087bd0e5e 0x9864f080e50646))))) (q (q (q (q (w 0x259459e8b8d12f5 0x28ec6cf8bd301f6 0xd7442b88550f86 0x276c27b8263154a) (w 0x1ba43ec82b30a9e 0x25346fe89d515e6 0x1cbc32e858d04c2 0x27843de80e50e5a)) (q (w 0x2340778b6a84c3 0x167408882670cd6 0x5142e440ef8aae 0x182c230851885b3) (w 0x351438b86c10c0e 0x203402b40b98172 0x53c0a581a7026a 0x4d633c82e480af))) (q (q (w 0x178a0a5c6cd1205 0x110a061c5e50186 0x13dc0a940eb81d6 0x2de446e40c38186) (w 0x311a0a9c8f311ce 0x31c20f8421043e 0xb96385811b1862 0x82651582090175)) (q (w 0x142a1adc5030319 0x15f42ea43638b56 0xdf63358b2a86ef 0xb3a1c6c90f13a6) (w 0x12ba19cc33900ee 0xb4403b8ea11c52 0x2cb42b583390546 0x6042e285748547)))) (q (q (q (w 0x2cea168c1ad04e6 0x18ec57b856b03b2 0xa8c16b8077001e 0x1de2ce8eb6801f) (w 0x251c08b83830ec9 0x7664af89891222 0x2ea2151cf6f12c9 0xb5e3a38c730e0e)) (q (w 0xb5a19cc39d08fd 0xdac7b642d785d6 0x1c419c886486d7 0x36b4306406b80d6) (w 0xa9c0698c208673 0x9f41bd40d38b32 0xa9c152817b0966 0x166423f86d7001e))) (q (q (w 0x11fc1cf839d10ca 0x276a069c9db01a6 0x22045f7417b8672 0x7444af40d381a6) (w 0x181a19cc9f5054b 0x17bc33586f70d7e 0xce44ec437b8c5a 0x34c22f898906f6)) (q (w 0x2a5416b4339854e 0x10741cd83e907d6 0xa9c0da83390e16 0x3baa16bc94713b6) (w 0x13a416281910906 0x10c1b582d71222 0x251c4ed806b01a6 0x17d409d8e7c858b)))))) (q (q (q (q (q (w 0xf0416282cf18d6 0x34c4ed806b0a7a 0x2aac23542c5928e 0x133c51a42cf8022) (w 0x1c41b982cf094e 0xe7c2e7847f1de6 0x34c4ed8947058a 0xb361668ab8858b)) (q (w 0x76208fc11f153d 0xb3408f89cf1212 0x1c416784a50362 0x173c0bd847f160e) (w 0x34c4ed839f02b2 0x1c615382c50602 0xdec4ec8e3f0549 0x3a64152411f88be))) (q (q (w 0x1c41e0804313b2 0x20346ab417b81a6 0x26240bd80bb1e5e 0x2a745128893023e) (w 0x18b43378607109a 0x117c4d58469139e 0xa9c2f7828d058a 0x2ee06980710782)) (q (w 0x10c05d83cd158d 0x276c038806b0782 0x14f4554404381a6 0x276c02185cd00d6) (w 0x397c596404381a6 0x205c00782d5091a 0xa7c4ed81d51e12 0x380a035c043073a)))) (q (q (q (w 0xdec4ec8df70906 0x7544c4806b08be 0x34c021839d053e 0x141a021cdd713b6) (w 0x2b3c785406b8726 0xb0a038c66f1cb2 0x2ee317831304c6 0xd9405d8c7d1299)) (q (w 0xcc0c782b100b6 0x2ee14689330ad6 0x2840ae8ad90156 0x28605483931e12) (w 0x28e05186dd0065 0x15445b484ef0b15 0x1a4441488710d6e 0x1c44268a9d0d1a))) (q (q (w 0x9e44a683130cde 0x18bc4db88d904a2 0x276c27b84eb06ca 0x2a60a2803319b6) (w 0x6447b58e45169d 0x11ec0368f65008a 0xe4c21780a91092 0x28c04f40458ad6)) (q (w 0x29c41ea83450176 0x27541c989db008a 0xec405089330ede 0x35466d40458066) (w 0x1147dd8b97068a 0x2c4a022c3930066 0x1752051cc43022e 0x104c57787450e12))))) (q (q (q (q (w 0x101c1a789348153 0x238475d8ac31232 0x238205dc8e11452 0xd1c1e840d39792) (w 0x1d1436987070552 0x24d206ac4130ba2 0x7ec1bb411f880e 0x63e58e873f02f7)) (q (w 0x1cb42da8cbb0c9a 0x23fa0d8c3c51e72 0x372c49a820f18b2 0x19ac5c9803b080e) (w 0xd9405d89450b3a 0x2b0c48c80d31d76 0x2c947dd41d591c2 0x7f444c89351006))) (q (q (w 0x24e40b683750d4e 0xacc03785450902 0x2d420ecc56b0dd6 0x1674736872101f6) (w 0x154408f829f8cd6 0x17bc0ec894709ee 0x1bac33586330566 0x251447083650ad6)) (q (w 0x1d4456189190176 0x34c75d8713085e 0x2ee47081d5126e 0x24ec08fc74d1299) (w 0x2cf205dc0d30176 0x29649a88ff014a 0x251a069cb451231 0x155414841d58fb2)))) (q (q (q (w 0x2ec084820b03b3 0x7563898ebb03aa 0x874152c8111289 0x2ec3898ebb1152) (w 0xa9210eccb31232 0x246410e89471c4e 0x23fc05d87131d76 0x2c44a6421d83aa)) (q (w 0x1c4c75d836f1c66 0x2c60ea88ff043a 0x2c449b85371299 0x25343de81b08163) (w 0x6c63898ebb0fb2 0xecc5878a1d181d 0x1cb20eac6d3076a 0x7543978f3703ae))) (q (q (w 0x2ec0b781b1056e 0x2c449a87131d76 0x7563898ebb1bfa 0x367c49b80cd104d) (w 0x251450f859f0216 0x1f644a385551bfa 0x24d43898ebb02de 0x6c447f820b0162)) (q (w 0x34c0ea80110176 0x251475d8dfc8023 0x2ec008816f012a 0x37f44a240118e26) (w 0x33605d805d0163 0x43410183891271 0x2ec0a7894d061e 0x34e27b80111296))))))))) (q (q (q (q (q (q (q (q (w 0x336c052823f1e81 0x24d447f80bb02de 0x2940698936814b 0x3bc49a86e70566) (w 0x2464066893b0176 0x251c008894b1be6 0x13dc76740a58162 0x1554008894b0cd6)) (q (w 0x251c05280b10176 0x2c608f80a58fb2 0x3a72066c1f90bad 0x95473280730b42) (w 0x33ec3fd89f71456 0x1d4410a826b013a 0x29449e88a91276 0x2c405d80111296))) (q (q (w 0x33c5354073926a 0x2464008894b0b4a 0x25343a6893b052e 0xea058c0bb014a) (w 0x2c447f8d9116f2 0x25414b89451232 0x1cc4a6874d1276 0x5bc008894b014a)) (q (w 0x33453040118176 0xc12039c2f505f2 0xd47ba409587ee 0x35ec5b68385070e) (w 0x15640394035874e 0x78c223407389fe 0x2c62b08850814b 0x181c6bf85ef0d25)))) (q (q (q (w 0x17ec1fe83048177 0x1f7c40184fd041a 0x33e10b8656819b 0x27a414c83fb1e99) (w 0x1752069ca251442 0x1ca085c58703ea 0x47e27f85db0eee 0x1cfc3a084170ba9)) (q (w 0x7562b28ecc8363 0x8da0ebc3990359 0x238a0f1c6db0492 0x85c15a415382a6) (w 0x39bc49541f5840a 0x982106c92d11be 0x138210bc7130e9e 0x259210ec5ef08c2))) (q (q (w 0x2e211bc6e90e9a 0x2b3451586f91d0a 0x78205cc59d1406 0xb1c18e868b00ae) (w 0x216c3dd8b6113d2 0x18c414a86df0fc6 0x119c44540578bde 0x7866328f390e5e)) (q (w 0x72a124c85916c1 0x372a12ac721145a 0x3804480426b841e 0xa5e0fe820f0322) (w 0x3a40e586c51f6d 0x1dd45c48f7281d3 0x22640d386f50f86 0xff40ce84f10b52))))) (q (q (q (q (w 0x300413480e9093e 0x22b431d891b052a 0x8dc4a9894f12aa 0x1a44346862d0cd6) (w 0x19ac31682490dd6 0x3a64a78ac11236 0x1fe20cec5a504d5 0x3a2069c5fb01a6)) (q (w 0x8dc4a98ac11ebe 0x3a46fb896281d3 0x57472040e992ca 0xf441e98f6b02b2) (w 0x81c480415d9766 0x2c42ce80fb024e 0xa5c7b5895d0872 0xe74439806d0ace))) (q (q (w 0x3d7c45686d9073e 0x1ba43a489631582 0x3a411b895312ca 0x7f40b68f6a8163) (w 0x108c21284391d26 0x1ebc058815d07e6 0x13b427784f11006 0x117c348889904d2)) (q (w 0x3bbc4fc8f2d11c6 0x36441bd8d170f3e 0x18c47af89510dee 0x19ac0748ac11236) (w 0x2594374874912c6 0x139a058c23712a6 0x2c420e870b1582 0x2c62c7896501d2)))) (q (q (q (w 0x1fec5108a2b18ed 0x159405840e98ff2 0x5764a9805d12ba 0x2bbc05486ab01a9) (w 0x7e42ea40a9929e 0x440f0896282db 0x80c6e986f10dee 0x5743a6814f0712)) (q (w 0x1d3409789510152 0x257c4ae84f702ba 0x17a46b640a99236 0x4be20980ab03f2) (w 0x2b7c1e880f102d1 0x175425882a91bba 0x104c06a873d025e 0x1ecc30b40d58e9a))) (q (q (w 0x3c61c483c90fce 0xf9c3a185870ba9 0xec385840d02fa 0xa541ee890101e2) (w 0xbac06a894f029e 0x5bc48d80a90d16 0x1b744ae815d0e9a 0x5743a68df312be)) (q (w 0x572054c55f0aca 0x2c40548d971b36 0x238c2b580b08153 0x42054c9650152) (w 0x31c3a340b18822 0xc540e440d58e16 0x9cc2df40f18776 0x3c4099812f8302)))))) (q (q (q (q (q (w 0x7cc63e85c3190e 0x576224844d081e 0xb42078c13701e1 0xeea0b4c1390a4e) (w 0x29d463e8169183a 0x7cc0ae80f102fb 0x12242268449081e 0x1b4c2e8817c81e3)) (q (w 0x29c10d8169076a 0x31f4207836d02ae 0x9cc2e2415794ea 0xeec140815d8302) (w 0x1ba20beca7518fa 0x30720bec17d0a4e 0x55c0be8fa5095a 0x3c463e850d14ea))) (q (q (w 0xeec140812e82af 0x170c63e8c87038a 0x4ba078c0f102ae 0x31f42e18c8719ca) (w 0xeec7d28168825f 0x29d460e8a750a1a 0x31f4078874d025e 0x21f400c887481e3)) (q (w 0x2762097c34f14ea 0x85413a891102e6 0x5a60ca88e882af 0x9e414080f1025d) (w 0x18cc3358ef6825f 0x25e20bec99f1242 0x25e20e2c91d1b22 0x7120f0c8f902ae)))) (q (q (q (w 0x5cc472415782ae 0x5f40f0815711ba 0x5ac0fb8c490076 0x11c42f681ef016e) (w 0x12c42c085830db6 0x140c29684cd0b8a 0xbd400b415782ba 0x7fc4cd81990346)) (q (w 0x3ec0928bff0372 0x12d426685651bea 0x22e448385c50416 0x223451286331322) (w 0x206444c87af0eda 0x1bdc2c68717112a 0x654474899f0cd6 0x14347d2401792d2))) (q (q (w 0x181c134828682d7 0x3ec2f78eef0372 0x5c25a8da10b2a 0x1ebc45c850d0b8a) (w 0x224c54e8d451132 0x18cc37b858d0e2e 0x267c483820b0cd6 0x284a0bec19511d2)) (q (w 0x181c09d82690982 0x17b41258eef037a 0x1b6c2ca80fb09e6 0x22643d783931b42) (w 0x1c5c4498a9d1a8a 0x4ee33586330dee 0xbf40a6846d1931 0x2ffc139899b072e))))) (q (q (q (q (w 0x25a447480fb024a 0xe6423c81ce829b 0x299415981e3072e 0x3bdc6fa85ed0bde) (w 0xd542c0813b029a 0x241c105817d0aca 0x22e4097830102d6 0x1d440ca88e91322)) (q (w 0x1db44468a250c66 0x1bdc2c687171132 0x4ee078899f0cd6 0x4ec36c8523076d) (w 0x62c0d7413b825e 0x124438584f305e6 0x17e20a6c395180e 0x1d440a6803b0276))) (q (q (w 0x6e209dc12f01e2 0x1ebc01b800d032e 0xacc44c837b1dde 0x3610786f70f3e) (w 0xf841ab80230285 0x17cc2f887ed036e 0x22341fa8b5302ba 0x24741bf83971dee)) (q (w 0xedc31585210f3e 0x398433589091b42 0x237c2b481311572 0x163447e820f005e) (w 0x1bdc45289230602 0x53401d8af71262 0x237a017c12f0276 0x308c0174143813a)))) (q (q (q (w 0x5aa017caf70602 0xcc41f0415d825e 0x1d1c43383f30176 0x15b42c0857d06a6) (w 0x18fc30385c50d92 0x113c345845f099a 0x5f673088dc82d7 0x68e1b28439041e)) (q (w 0xbb4450819907c9 0x21ac3e3835306a2 0x181c36480bb10ce 0x28420dbc44f0c7e) (w 0x3ec44e81bd0062 0x6f61078bf51cc2 0xcdc1fc81b702fa 0x3514227816b0346))) (q (q (w 0x1fb440187af153a 0x226444984ef09e2 0x1e7c2b78d17111a 0xd942c6866b0c66) (w 0x1542ca416b8dee 0x4c41078da112f2 0xec0b588f9122a 0x534180856506ca)) (q (w 0x574017812f0276 0x176c05b824682d7 0x78402a84ff0566 0x156a05bc56512f2) (w 0x65c1188a8f0eb6 0x7fc0dc82d10332 0x165407d8139024a 0x18cc6aa80b71b42))))))) (q (q (q (q (q (q (w 0x26cc46a836502de 0x1ff45f187fb0f52 0x29ac2b287ff1032 0x364410a858d122a) (w 0xec017815d02d6 0xbe09d812f029a 0x171426984d50641 0x149c16882f30316)) (q (w 0x2de60384910342 0x19cc1c78a770e41 0x4ee36f848e825f 0x5363a4818f0789) (w 0xbfc0cd8555079d 0x276c1a0814f06ca 0x53614a86df029a 0x53c1f98b1d13b5))) (q (q (w 0x53405482e1117a 0x28843de8dd30022 0xa5430c845113d2 0x1a2c31985ef0dbe) (w 0x273a0a6ca2516c2 0x150a0aec8f500ba 0xc1c1848025098a 0x2ca46e3828a82d7)) (q (w 0x1f6c4fe87d11126 0xc0138025075e 0x1262002c04b000a 0x9629c86f501b2) (w 0xad43e3800500c5 0x69c3ba825f086a 0x33ec21e82050096 0x5aa002ce3106b2)))) (q (q (q (w 0x23aa06cc25f0fa2 0x167428c89a70a26 0xe145a685910b42 0xe9c07d8027070e) (w 0x22543ed8dc7118e 0x2edc12f832f01b2 0x7f467d8e31086a 0x16c0258359087a)) (q (w 0x13c0914005800a 0x97c0028c39057e 0x10d43e187df1732 0x200c21e82051c62) (w 0x371c012400586b2 0x9e0178010804b 0xea017cdb516dd 0x156408f404b9d32))) (q (q (w 0x3663808f0280b7 0x47e35b832d0d5d 0x3a62d280e91a7d 0x200c21e83650305) (w 0x23a4107837d1132 0x5f663e801082d7 0x111a04ac2010129 0xd5c0d3416382c6)) (q (w 0x4645e8418389ba 0x63e1ae8a988317 0x23ea0cbc1e911f5 0x3ee4108419b8a6e) (w 0x68e1c983b3076a 0x239c32e86a711c6 0xaac0cf81bf0e5a 0x1594479819b11d2))))) (q (q (q (q (w 0x1ba40cb88df0abe 0x41e3378106832f 0x65e52281970a95 0x17020cdc6ff11f5) (w 0x23ea0dbc72f1e6e 0xe5c58281b708ce 0x66c39783b30776 0x1a2c23381b0837f)) (q (w 0x21345128b6111f6 0x1f640df82511cb2 0x66c396865d0e5e 0x237a0cdc19711ca) (w 0xacc0cd81bf9be6 0x14ac1f7419b8dce 0x25720e2c3950cbe 0xfd44d041cf807a))) (q (q (w 0x7a634685a883c7 0x420f7c31b0021 0x2fb400841f385e2 0x7e63818f3283ef) (w 0x1d2c3978467036d 0x80e1a482a88403 0x11bc44281e70805 0x17436483890c32)) (q (w 0x8de19b87f11016 0x8dc70e8d850ead 0xa5439c83c90716 0x91e18c82b2846f) (w 0x42124c2810021 0x9f4008424b84f2 0x9ae340801084d3 0x42049c0930021)))) (q (q (q (w 0xc0414242798642 0xa061b8801084fb 0x42142c2f30021 0xc04343408f811e) (w 0xa2e33f8010850f 0x4214bc3170021 0xc54008429985ee 0x22e0458010854b)) (q (w 0x42158cb0d0021 0x45400842bf98aa 0xb0e2078010822b 0x351a162c9b90021) (w 0x117400842c78602 0xb3e7758010859b 0x42044c0890021 0xcfc00842d1986e))) (q (q (w 0xbae6c1801085af 0x4203cc0790021 0x311c00842f18a5e 0xbde4f5801085e7) (w 0x4217cce170021 0x381c00842b98572 0x43e180810e85fb 0x42182c9f50021)) (q (w 0x326c00843159f36 0xc6e7ce8010862f 0x3ae218ecc650021 0xa7400843218602) (w 0x6be0d78010853b 0x42196c57b0021 0x307c00843318922 0x71e0e380108673)))))) (q (q (q (q (q (w 0x4204dc3010135 0xc8c008433f8ba6 0xc4618880108647 0x42172c2e50021) (w 0x157400842ff85fe 0xd061a08010868b 0x1152151c3010545 0x3c400843018602)) (q (w 0x4605b801081e3 0x3ce439683010b81 0xa1413c40b7878a 0x15d438884cf09a2) (w 0x9e636885290a76 0x14f21a3c2ab1331 0x92442443538496 0x5f41da83bb0732))) (q (q (w 0xc76380831c86d7 0xdb647c813f1a95 0x1fd21b7c24906b5 0x1bdc3c5871f09ea) (w 0x28b453543718712 0xdce47289030f3e 0x17bc33585dd06e1 0x39ea1b8ca2b159a)) (q (w 0x1b64368835b09e6 0xeda1bec5650a76 0x6443e43878262 0x6ee1b281ba8717) (w 0xdca1c7c6d51ced 0x78401d86f701ee 0x5f427941e18076 0x1b3c3a48027071e)))) (q (q (q (w 0xa2c17343739bfa 0x2a0c1e28f390b62 0x2992173c6ff0e92 0x541c5438f8e12) (w 0xdbc1dc4391803a 0x6bc1ad436f8562 0x16521cec6d10662 0x7860a182e703c2)) (q (w 0xd7c36d87070a81 0xe7e1c7835f89fe 0xebe385839d0db5 0x37f4013839f03c1) (w 0xdcc1c783af05ce 0xe7e76188f883c3 0xec62d28d9111f9 0x9c36d870703a9))) (q (q (w 0xdcc1c782e71bfa 0x924125835a83ab 0xf2610a81ba876f 0x23f449188a50019) (w 0x361d283b10792 0x332c6ed86910925 0x28943cc861702f2 0x361c67e87f90ffa)) (q (w 0x24544d9893113b2 0x2372006c00d042a 0xb9c00688f902d6 0xdcc1c783af0076) (w 0x1bac11880fb051a 0x2a2436884f30a3e 0x75428183b71b42 0x36217859503c2))))) (q (q (q (q (w 0x12dc27887af0379 0x1e7c1bd856f1132 0xe7c37b83650cd6 0x23e446e88eb11be) (w 0xec40dd416b88ea 0x8542aa89d9125a 0x1494118800d02d6 0xedc6d084f30a3e)) (q (w 0x7842ca81d50da2 0xe3c1d7803b05ce 0xdcc1c7835f06e6 0x2bdc1738dfd004e) (w 0xd4c298400d890e 0x4c42b4838714b2 0xb9c6fe8027001a 0xe5c013837c801b))) (q (q (w 0x52098cdfd001a 0xf1479c85b10516 0xe2c09887491506 0x341cb8399069e) (w 0x4e41248e96801b 0xb143fe8b248263 0x154194803b17c6 0x3c341dc84c704a2)) (q (w 0x641be83990b6e 0x1ddc158897b06b6 0xd3c52282ff167a 0x4c4109893306ca) (w 0x5ae00683230aca 0x10ec2a3814d0ff1 0x7141f98a6d16be 0xb5402a803b05a2)))) (q (q (q (w 0xd3c52282ff0db6 0x1ef4109893306ca 0x92c66d897b072e 0x4c40b581251092) (w 0x15600683230aca 0x15428085230635 0x4c40b581251092 0x15600685650f7a)) (q (w 0xec66d827512f5 0x13fc1ce83b713b6 0x23ec17f86d90a02 0x1ca098c00d069e) (w 0x165c3fc8a2102ca 0x10bc13a81e313b6 0x24cc1a788fb05fe 0x62039c00d0426))) (q (q (w 0x336c0be8a750492 0x536006834f11f6 0x14ec092831502ad 0x154217824b0032) (w 0x34109834f11f6 0x66198814d0262 0x21240d7870d04f1 0x6452881a10022)) (q (w 0x154039803b0662 0x66006814d12f6 0xe5c1cc83551091 0x373c234815680e7) (w 0x16cc2c086db09e6 0x64109842f0a76 0xd3c098814d00e6 0x3a20abc00d00aa)))))))) (q (q (q (q (q (q (w 0x1c3c19682d107e6 0x3a40b9803a81d3 0x640ab82d7122e 0x24cc02a89e100e6) (w 0x5344bd81310426 0x94a006c565001a 0x212200ccac514ea 0x64124824b14ea)) (q (w 0x1561cb837c8033 0x1542b28e5d0365 0xeea02ac019001a 0x395a039ca7506a6) (w 0x343a48a830516 0x1cc13f40e98032 0x4c41b78df48263 0x1c2402b407380e6))) (q (q (w 0x102c2548371002e 0xec37289210c56 0x9c4cf8acb12d2 0x3a443a8cdb0022) (w 0x5a44c888b9045e 0x4dc29385231cba 0x1540398139024a 0x21d2006c019001a)) (q (w 0xac41dd82491b82 0x3418882aa8023 0xce47ae8020802f 0x10ea00cc2b1155e) (w 0x83c34580279c2a 0x15f446e873f1e46 0xd9431986210606 0x3ce4396865d0516)))) (q (q (q (w 0x23e40cf8a45078a 0x6600b805d0032 0x19ac02acb930095 0x3a4200cc01906ca) (w 0x15e5ed88df155e 0x8d4039c4630439 0x19ac3c686090c0e 0x229431585ef0dbe)) (q (w 0x2b0c55c80331246 0x5cc46e40e9953a 0x17400c8056824b 0x2cf447240198022) (w 0xce443d405780ba 0x15c59e82b1155e 0x25ca00cc0110032 0x3c1c3358b3d00aa))) (q (q (w 0x156006803d06ca 0x33f45c480690ff5 0x2b0c479405786ca 0x154034c92b0af2) (w 0x44006801913aa 0x6607b89728023 0xcc4498a9d1cb1 0x1bdc2ce866b0e2e)) (q (w 0x113202ac8830042 0x6dc3968221052e 0xec00680550e9e 0x9cc36982511d32) (w 0xeec12483b50732 0xdaa02ac0110562 0x1cb414b80f7895a 0x1b4c006874f036e))))) (q (q (q (q (w 0xeec12482b104e6 0x4c600883b50732 0x74a07bc0f70021 0x3dc15282c30436) (w 0x4409880f10776 0x12ec3ec886481ef 0x3444180f710ba 0x846b5805510fa)) (q (w 0xed41cc82b10262 0xdaa02ac3bb0492 0x4600880550e9a 0x5f469d80590131) (w 0x5bc008800d027a 0x16602e8ca080ab 0x12ec4cd855f0481 0x3de2ab805d120e))) (q (q (w 0x94475b83ff0455 0x210407b874d0766 0x16743358e950f2e 0x3b41cc80fb00b2) (w 0x1662ab80110242 0x3c1c076c5a50375 0x26641a385790286 0x275207bc20b02de)) (q (w 0x3de48780f70e9a 0x44006812100b2 0x15409980f680b3 0x3de006801100b2) (w 0x3a5442d8c991285 0xdb4236859d0cd6 0x157c1ff86eb05ba 0x2612098c3bd01f6)))) (q (q (q (w 0x13dc4f081398dee 0x4c44ed413d81f6 0x1d343a783b3027a 0x154124801302de) (w 0x3dc2ab801100b2 0x4c602e84b88027 0x15409980131d7a 0x3dc02e801100b2)) (q (w 0x1541248aa70076 0x1d3447d401380b2 0x2264401889b02d2 0x23cc52288f91b02) (w 0x34099812d11ba 0x23ea02ac0130022 0x1d340be805988f6 0x8207bc0130022))) (q (q (w 0x4f6008811d02fa 0xf8451280e91125 0x1bdc1c4888d0fda 0xdd444c88030396) (w 0x1d2402a813d07ea 0x4c07b8169002e 0xcc00c892a80ab 0x341de80551586)) (q (w 0x6600980f702d2 0x23cc47c80990249 0x5a400b87490032 0x4c008800d01ee) (w 0xfcc33582548033 0x3ac47c88df073e 0x1d24385845b023a 0x9240fb8395002e)))))) (q (q (q (q (q (w 0xec0be8b05154e 0x5e00880130032 0x5c0b4874d00b1 0x4e008801302fa) (w 0x443a6817d08f5 0x66022897a802f 0x2442022c20f1421 0x10e450883f31766)) (q (w 0x4a4270829f0bc2 0x200c4468a250462 0x2da42ce88990f5e 0x33fc2b586eb0c56) (w 0x2064335801101f6 0x17bc37b879f112a 0x2a9c01d837b08c6 0x83c30f40558496))) (q (q (w 0x15bc02a88a1119a 0x113c44c88030252 0x1bac315866d0cd6 0x2a742ce8cff0ad6) (w 0x224c410801101f6 0x2a9c01d86f70f3e 0x11447e40558496 0x118c02a8365114a)) (q (w 0x19b45b4803306f6 0x15ac375862b089e 0x4409480fb0b3a 0x22643d7866b0462) (w 0x20644498a9d1042 0xec37b879f112a 0xca022c24b154e 0x15bc35883f703d2)))) (q (q (q (w 0x18cc21c81df0332 0x83c2d28c8106ca 0x23244d3890f1256 0x200c3d78819008a) (w 0x19ac3cf8899112a 0x4409480fb001a 0x92c553803b0dee 0x1bc3788160808b)) (q (w 0x114441845908b6 0x47409680fb001a 0x19ac54740458022 0x664315803300ab) (w 0x10e464086eb07f2 0x200c3d788190ac6 0x33fc44c889512ea 0x2a9c01d8df106ea))) (q (q (w 0x2474107824b06ca 0x22c44b5890310f6 0x5a400c804512e6 0x5bc07d800d002e) (w 0x4b46b5811d0252 0x336a00bc0130022 0x47400b89791e4a 0x5a200bc0130022)) (q (w 0x5c3a787490032 0x5e561816f0026 0x25a44b9805d11c9 0x267c6708130808b) (w 0x16600681691332 0x24ac76980ed121d 0x3402e821513a6 0xffc23a805480df))))) (q (q (w 0x10e464083f90332 0x23d440187af1032 0xdd467f8899112a 0xd94475889d0dee) (w 0x14a02ac20f11be 0x1c2c20e824901d6 0x237402a803b154e 0x23cc47c809919c6)) (w 0x114182805900de 0x3ec006874d0e92 0x14e00b80130022 0x2ac01711f6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7084112720991428517913),(2,130870831952065151474442281),(6,14295670828),(7,106115154387097),(8,12147916844),(9,141299391324204),(10,128657491853445),(11,141299392127020),(12,9371761233346251202614),(13,559614187684296881913526943846),(14,128657491853459),(15,128657491853475),(16,1134996176338190460),(18,67798335892999503662624575072166584326),(19,33249445004532323103146016),(20,103064173140964010541621273),(23,563000534916046884),(25,1253478),(26,107605761608471945924608006),(29,1523770),(30,140751716917332),(33,100616656592982),(34,954868686333870134),(36,64381277328689901643726876),(37,12147916858),(41,141304358412332),(42,141299391234072),(43,4612172442924023578649),(45,76776124566421279715033190),(46,5704785945),(49,1188963496839159812),(50,119311239381016),(52,1148534458849697832),(53,824258248953741414),(56,4058752127206559162404),(57,7261360160768445546276233503064070),(58,974901),(59,4612149937573223235604),(60,102815277228076),(61,16980443189),(62,90673421170501635002310673),(63,66498742336053757865033852),(67,1333094629981364262),(68,340316931007193313763440865909393920663596),(69,86321394720812),(70,1927609366165659684),(71,86321126219820),(73,112710479093804),(74,53175366976982292185437286979806035974),(75,16913375277),(76,7084364962158684577836),(77,97318054649901),(78,140192094945305),(79,11678236816),(80,6752323574879898247233),(81,3210116303934202347549),(82,1153027620230979735),(83,122607426191521),(84,1474612),(86,17181614249),(87,3813588059175486950821527250347799596257820676),(88,1153027619761160236),(90,116555078336536),(91,77380661434362017959084077),(92,69288544848915680137875855388119867398),(93,110629847076477989932269614),(94,31132976049296351187632134),(95,17114341545),(96,6490633543660498179983072534306822),(97,58492968651188928444628294641528528942),(98,11364329358777037848629),(99,140200551866512),(100,175926223003679),(101,17047396392),(102,130868655236265553728610310),(103,1585317652275404817),(104,130857052069990),(105,468430990457888815),(106,1148548761762881680),(107,68725181423641),(108,140754468856043),(109,4612172453920750567456),(111,1441187618577702937),(112,1603450799114330157),(113,21475368977),(114,17181949992),(119,562996686222598169),(120,1135028615085727788),(121,4612235516959917588512),(122,9445872497404179644460),(124,77077249090563231389548690),(127,1697280615260121800708),(128,9297978736455878959163),(131,2109534026512180917542394184146972),(133,14967029915),(134,140200686084277),(135,1148453642127605785),(138,9445872497405521985580),(143,1657384043480219695),(145,19042721724462630468452358),(151,4612154443371538391081),(152,864776898751406105),(154,68726456492077),(156,4612068869479650762772),(157,68625776815248360035100590304513114150),(159,9298208420038216753177),(160,495452587416748077),(161,1148510274157289512),(163,1135012122008674428),(164,1878069771069923369),(165,869294795787780124),(168,1053962173800874068),(169,5608188532665729908760),(170,6288235307460345269194200354848786),(173,104465886912675),(174,963886878691082305),(177,1153027619761291408),(179,864783491727204389),(180,105565263495192),(182,122610177982615),(184,819747502366670951),(186,53170458631380514644878554187924914182),(187,14021128846213059551268),(189,122610379309247),(190,12148039724),(191,1144013822027341973),(192,112710814679172),(193,119695462350821875794444294),(194,990910129816936596),(197,126034354013955923059744773),(198,116009349562500),(199,1657385142991560745),(202,105565264224320),(203,139100503080984),(205,77380587462706800236888088),(206,563009331411681309),(209,7896030721796574740583),(211,1783450743219552262),(214,129203489095812),(215,9224353924389826486316),(216,77380661420844622410334401),(219,9445872513898600104092),(221,563000535318601760),(223,140747689230360),(224,8154316667324569231517),(225,162730741145638),(227,1153027620029538348),(229,175926223028265),(231,140751716122676),(232,139099563565109),(235,1058445430248194180),(236,3209981195944173182996),(238,427414925790639929054189556803002207272983),(242,14647012061240331747334),(245,255041339795835708929887903750),(246,33550016045297714216435718),(247,792727003912568876),(249,102816082649132),(250,1765446791144415238),(252,140754468692125),(255,85837127659277656353087508),(256,77078356178950374949093479),(257,131407344558183),(259,3166831054731319257118140343387460288481640452),(260,1032535084664186336395477229574),(262,59848580335907143879557144),(264,529893651848868175432467521639),(265,17047134377),(267,139654956851225),(274,3800322043400073617449),(275,17114505409),(276,1148520721599078557),(277,76774685454622767333171225),(278,37782916828108072625143828),(283,147289833931099961059681947413956466250448253939901368188847439878),(286,139649318658073),(291,1715999559521771561),(292,99516876365868),(293,99516876611628),(294,32039855012065095621033988),(295,56628406009901),(304,1153061155536601113),(306,169328482099245),(308,92919806599212),(309,139104127393836),(313,120407396073604),(315,17047035988),(317,175926222856221),(318,756695457980252205),(320,106114751733804),(321,140204712829081),(322,102815814148140),(323,130307833036845),(324,1751925545827958790),(325,139104127639596),(328,26599578012717786016718868),(332,129205167022124),(333,17181122662),(334,76776124724050017532485676),(336,124805442584708),(337,1603421117401063469),(339,100616656707686),(340,131407344418919),(341,139652205051969),(342,100616522457190),(343,99516809453721),(345,1908838),(346,1765436344710070278),(348,1139548158436810796),(349,26598397412078324008796180),(350,292764215905984537),(351,1058450378587562028),(353,106114751643692),(354,8043699254927503286316),(355,105556404969513),(357,1805968741356404742),(358,140200685862956),(359,1044928032014377004),(360,1126004372997955628),(361,15637749862),(362,15235047526),(364,1860069663393112117),(367,140203772993638),(368,1396146124611698710),(370,9408681737044121247788),(372,1144013269787910169),(373,1139541012483694636),(376,631415917855529273424274948140),(377,463042168869555217831149330476),(378,14430036070),(379,8117274542246363963436),(380,76472638606789032333582380),(382,1058448728715903020),(384,15906594861),(386,100617462030380),(389,6085386449600359341903236829511696),(391,9445881489759289712763),(393,195719982325801),(395,6899870506421901688876),(396,1715940184417476649),(398,140754468823084),(399,56628808687661),(400,954868679756357677),(403,3501383064931814719133109222015810133651668996),(404,10920936398135492943908),(405,824251651548455014),(413,3800322043400073584676),(415,9408681751338040819756),(416,1144053407867732012),(417,17181630566),(418,9335119974267701608492),(423,14295670937),(424,1841997538375368710),(426,972894631594729605),(433,15385147555811403472916),(435,1806001730732261442),(438,623992206407275232093960896597),(442,208915598581819),(443,122610379309214),(444,59156649995001017621008712273796341796),(445,68726389506107),(453,729666712316706881),(454,1711506411094245460),(456,8634058123375895838785),(470,37782916828102025311191060),(480,108312768168068),(481,8597155625279838929044),(482,17114833116),(485,1396149973036613654),(492,1932095923363119136),(494,391859900516638745),(495,1053962173263904832),(502,1824016129241743426),(511,1761382),(512,11437512782895235981337),(514,102266795630643),(515,8389042217),(516,17181253734),(531,76473302842704113206362140),(532,128101494243364),(533,563000534916046868),(534,14021128846213059739693),(539,118790096327341642590208036),(543,10920940895137379459110),(549,51509978324425546537373823031492870148),(551,195720318353475),(555,120409074065540),(556,109412279795844),(562,1459212463857246212),(567,21878194247),(569,1071980970692100198),(570,11275149415),(571,208915598368813),(574,14496899174),(578,130857051668582),(589,188180789725234124029280960516),(592,2398315447853504561184),(593,106114550341789),(597,9408681750238260420673),(598,1153061705292841117),(607,12544348967910376710169),(609,963870936511217766),(613,10478133457429484224532),(619,1053962173263708200),(620,70126036357782601903415398),(621,1837526928325255234),(622,119695462350821877002518534),(624,487301631484059934702458344171486427791364),(625,1842007984809713670),(626,563009334028967972),(628,95668317429913),(637,2804112281281264459785),(642,855784546461098086),(644,10404346509174138716187),(647,11363613230905243918389),(666,208915598639149),(671,12618104422856315822087),(674,1148536115030319257),(677,2097254),(678,107605466460562917945614372),(685,217710617903170),(695,4612172464367923232816),(699,1153061708111528111),(700,140199074471961),(706,1387210952025743396),(708,208915598254109),(711,1769574),(714,1744998),(715,175926223028249),(723,1148557009979162802),(734,1044959371652284455),(739,1157564207220334710),(743,1148520721598849171),(746,122610177982622),(755,4612172457768638652436),(757,96768365895717),(763,118760141226024),(765,175926222970927),(766,139654888595497),(769,37783433399989785114329138),(777,7010605007461678219411),(779,1612353545167495206),(784,1053962173263577112),(788,1211514484351868932),(808,17114833109),(810,1603350193733214249),(822,107606942200097063530242068),(836,17181630633),(841,1648378493627318318),(848,25692072022793869227982877),(894,14757953772948514619450),(937,14351864145614343290884),(947,170428463505415),(948,3481897),(955,1139531116745236628),(956,3219725),(966,15532708014095745040434),(968,3252503),(969,623992509487406483174860234876),(976,3219739),(980,3416349),(982,3514653),(983,3547421),(990,2072827),(993,3547433),(994,3186987),(995,3219755),(1000,3481901),(1001,3547437),(1004,2097367),(1007,3547445),(1014,3383611),(1019,89070240825351),(1025,3547457),(1028,3252549),(1032,140754468642973),(1033,1603340847548801060),(1036,3481969),(1040,3449173),(1042,187475122028636),(1044,3383639),(1053,756693807639068712),(1054,1387155418165714973),(1070,729668911339962396),(1076,90673421260580225223573545),(1081,810737003167514676),(1082,864780198695960640),(1084,1333094629981364232),(1085,819744202422255670),(1086,729666712316706840),(1089,954852191243370580),(1091,4612172439626294001684),(1115,140754468700347),(1118,1396149973036736550),(1123,1387137825308483604),(1125,9335106465118758871104),(1158,1144030861973692441),(1172,9482495749232052674710),(1185,17047560232),(1206,140200283398314),(1216,262472003526792244405626601478),(1233,119307212865560),(1234,14647012061241271173124),(1240,2548021),(1254,56220954281838906400981132),(1265,175926223028269),(1266,106115422937238),(1272,1603350193733279785),(1275,3416373),(1277,208915598770235),(1278,3449141),(1284,169328482099220),(1285,3481957),(1287,554002134774226980),(1296,3383607),(1298,3383655),(1300,17181614233),(1301,3416445),(1304,2924865),(1305,209461327675424),(1309,3514709),(1312,169328482099241),(1313,140747689607192),(1315,169328347856941),(1316,1387137825644060713),(1319,886458763938104537794700689430),(1322,15237560108916392214578),(1327,13134568226420125245481),(1338,14295670931),(1345,140754603188460),(1347,238048629882912),(1355,2548009),(1358,3449189),(1362,1603340847884378153),(1363,12550840484),(1366,2629941),(1370,3416365),(1372,1900697),(1373,10478313601414578995212),(1375,990912329042010260),(1376,1769641),(1377,1384601),(1381,12148088995),(1382,3416421),(1385,3121453),(1394,37782178872765186853543961),(1396,963875885588340800),(1403,1745065),(1405,4612235483973226405900),(1412,2398315446753187594260),(1418,195720318050340),(1421,104465887043750),(1422,140204713033918),(1427,841892317396766186440424194068),(1428,6085460710890110692861538700902412),(1430,17181253785),(1433,1441187618846335008),(1434,16845856892),(1438,12282405012),(1441,11585104753182225391642),(1442,16980123817),(1443,140204713017537),(1451,196266382737444),(1454,103367511432038939215175702),(1457,169882936098924),(1460,1657384043480096785),(1462,13135468948547038519332),(1463,169328750534692),(1466,1387138925356982292),(1473,972865490979594373),(1475,32039854998548796428886020),(1479,14021128846213328470052),(1480,1396180759362289671),(1481,4612172442925231693872),(1490,3514649),(1493,11437512782895236112425),(1499,175926222913565),(1502,17181630617),(1505,230901804245024),(1508,2097305),(1510,169328482099236),(1518,12544339963460102823956),(1521,3449129),(1522,31434469602905265302405128),(1527,108864805871769),(1531,37783433282890696774795284),(1542,16020111928430140967780360),(1555,1387141124380196884),(1556,1441187617906696217),(1564,1387138925357015081),(1565,954846687443263509),(1569,1531271707766464541),(1570,257507548283359593711190442004),(1576,10256772556582583205911),(1577,415961757322706005379592093700),(1580,102816485187737),(1581,1153061707172241598),(1593,1148548761762881719),(1603,12147990675),(1614,17249050688),(1615,1657456061760471088),(1617,3136239255646816829469),(1620,1153060051394281558),(1622,15385147566806989709348),(1628,17046904934),(1637,10330573020586223763473),(1642,1787942247279435780),(1645,12282405028),(1661,175926222913561),(1662,175926222856217),(1663,563017029469773844),(1664,1603340847884443689),(1667,3800344561398210437140),(1674,128105990373440),(1678,195720251244580),(1679,1860053724232704050),(1682,1441187618846269481),(1691,15237830327094399754299),(1695,175926223028253),(1698,1603340847951454243),(1706,10920940892388331823109),(1713,4612068860133063893024),(1715,1396215947962236935),(1722,1387155418031472645),(1723,815244451488366616),(1735,37782178872757490272149529),(1740,453140762884022259545769967701),(1741,17114661057),(1743,12544200349122673451028),(1744,100617461989524),(1746,208915598581805),(1749,4612235514761900826665),(1757,9297888682611179692156),(1758,4612235514763108786217),(1761,140202028310681),(1762,77078245444446037107785886),(1763,208915598762029),(1765,4612172457769041264672),(1768,7971754532725210340484412470247428),(1769,56628540186665),(1771,1761449),(1779,96722035251742287713402889),(1782,175926222970911),(1783,14056968488198980911154),(1785,2097321),(1787,17114833112),(1789,140754468831419),(1790,2097365),(1798,7896030721796641939608),(1807,3984960626420701569065),(1811,3210116305033915342873),(1816,175926222856209),(1819,25390246427773483714920452),(1826,99517748977817),(1830,85837127704314202382565381),(1834,2535603287448121600099510995271700),(1841,3984960620923009237033),(1844,208915598630941),(1845,196271215050844),(1855,25502392411),(1856,57733070796056225020788876),(1862,391859900382593053),(1865,95668116070537),(1868,12550840468),(1872,96768365985945),(1873,7896071203610115440665),(1877,819747499144962088),(1878,195721459195940),(1883,37782732306615895811457044),(1886,141300130086976),(1892,99517144924293),(1901,12483272827),(1904,1053962173935091798),(1905,982944340424173133789904551940),(1911,68727664861220),(1915,534854480019477870189562626146),(1923,141301472264276),(1927,195724143730791),(1928,195719982391341),(1930,104466155495590),(1937,9445881505694423179319),(1942,563017030543188009),(1947,140754468946125),(1948,17114833101),(1949,176475307679785),(1950,2398355982999265607721),(1959,1253481),(1964,846786653429897556466059370521),(1965,562997787881807901),(1966,17114833049),(1972,7084364968756828586048),(1985,169328347815956),(1989,1657454962383061040),(1991,169330495365139),(1995,9297983254902872915992),(1996,1139529467276206237),(1999,139650863104153),(2015,1387155418031357981),(2016,983017480915911197966488092676),(2017,1387155418031431685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2186952 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x367c6cc86331259 0x1662ce855717ba 0x16451d808d1265 0x155c3358eb707fe) (w 0x16612880fb0b3a 0x39c4f2892900fd 0xc1412480590042 0x14c008839319b6)) (q (w 0x5f40788055002e 0x4c4bd874f001a 0x3402989d500a6 0x5c02982ab1342) (w 0x2f240df4013801a 0x83c2ce805d0376 0x5e0068013007a 0x13dc5538edb17ed))) (q (q (w 0x2174488854f0496 0x4b408e8bbd0dd2 0x17400880fb11ba 0x34009803d0b3a) (w 0xf40088099002e 0x9a00bc00d0026 0x102446f83650c66 0x3c8c34583490552)) (q (w 0x18842be8c5b0e7e 0xf1432e828b008a 0x83c0cb8f390dfe 0xaac46e88f91506) (w 0xf402e80110132 0x2f2400b800d0026 0xaa42a540178026 0x268462d873f0692)))) (q (q (q (w 0x17042be872d0516 0x3d400880991e6e 0x4c00b800d007a 0x26409840278f7a) (w 0x34009803d0022 0x5c013899f02d2 0x5c05f8212802f 0x5fc115897a804f)) (q (w 0x1b9c159821104c2 0x95c270405382de 0x118c23088cd10b6 0x114c27b83631dde) (w 0xf41878ae51b1e 0x1562f786e70c56 0x24b202cc7bd0401 0x4e427b891100aa))) (q (q (w 0x155c07d805906da 0x5bc02986e70566 0x86c1614055807a 0x43401d8055095a) (w 0xf40088053059a 0x4c00b817d001a 0x4c3ec4027804e 0x33fc5214027804e)) (q (w 0xec0cd88f90dee 0xf407d8249154e 0x5c013800d0026 0x1dc47c40538022) (w 0x3ec373819b0566 0xf43ec88f50aa2 0x94400680130022 0x14c43e83990766))))) (q (q (q (q (w 0x2f24013801702fa 0x7c1c8400d8026 0x22c402188a48023 0x99c0f54013913a) (w 0x5e0888d0700a2 0x167427b88250a29 0x274a00fc8f911e6 0x2dba013c8f900ba)) (q (w 0x41440187df02ea 0x16741ba842b1132 0x10c1fa891c8087 0x34dc4018d67086a) (w 0x1bdc44688991442 0x2472028c07506ea 0x2dbc02183271666 0x1f7c08c81051ace))) (q (q (w 0x28843f68d1f1006 0x167444688990856 0x1d437b805106ea 0xbdc13940438706) (w 0x1460d582e500f2 0x1d437b859d0c05 0xcbc43440538706 0x96271802480ab)) (q (w 0xd2037c26111f5 0x2b0c46e407f959a 0x26648389170af2 0x26431d8d9b122d) (w 0x3e3c0f281a68133 0x98c02b40bf979a 0x27dc03f40e98cd6 0x17467e807f8ff6)))) (q (q (q (w 0x23f2075c2670c66 0x39aa076c099080e 0x245a078c9f10b3a 0x243c02e89070e9a) (w 0x237207ac54b0b2a 0x241207ac0f50066 0x30a423b8907021a 0x215c4018bc911ba)) (q (w 0x98c7568a9d1126 0x2a400680f5122e 0x3de04c88fd01da 0x31cc2e782db01f1) (w 0x2414184890311ba 0x27ec1948cfd0d16 0x3dc3a6890700e2 0x1f4c3e18893122e))) (q (q (w 0x3ab442b8a9d1006 0xd74319826301ea 0x34339809911fa 0x241a04cc0ed0152) (w 0x2374487805d00b2 0x37dc07a856b0aca 0x16648b8099122a 0x16ba04cc2c50091)) (q (w 0x93440488371b8e 0xffa076c4bd08ca 0x24cc25f89db0caa 0xca07ac00d0426) (w 0x3410989330caa 0x342c48893153a 0x1cb418081b681ef 0x278464e834f0f7a)))))) (q (q (q (q (q (w 0x6d4006842f01ee 0x27340f8818681ef 0x9f401f80390392 0x4a41578e450486) (w 0x1646438c590442 0xe6006821301ee 0x2734740809b0889 0x13bc200849a8137)) (q (w 0x2bec35d87e309e2 0x1bdc6de81491b56 0xd7446c874f13c2 0x1bdc21440f78c66) (w 0x3dc373826104c6 0xfc04d84a3064a 0x25ec1cb827d0046 0x12c1da83bb1d32))) (q (q (w 0x1640068c87167a 0x98201fc2131266 0x1dc159409b8e26 0x3ec373809b13c2) (w 0x327c239409b8aae 0x2e403b858f10de 0x8fc04d874f13c2 0xe5c2ab83b3048a)) (q (w 0x3ec09b817f13aa 0x98c319866f007e 0xd744db88d900b2 0xfe00682131266) (w 0x3d432a859513a9 0x2344498a3b153a 0x1d3c4f085a50b12 0x84c499800d04c6)))) (q (q (q (w 0x9841238588811b 0x84c499808d0dce 0xbba01fc03f001a 0xa2407e859303fe) (w 0x201c71b824d0f8a 0x119419a82390c8e 0x70c0c7830900fa 0x19bc6aa854d0c1e)) (q (w 0x1ea402e82630c66 0x2f8c3fd8acd156a 0x2edc3ff88190ffa 0x26dc46c808d86ba) (w 0x26841098933001a 0x15947cc409b807e 0x26c02c80e913c2 0x24cc01f89a10556))) (q (q (w 0xfe0b7800d0426 0x643378e1f0065 0xfc47d8039032a 0x661098933001a) (w 0xd0401a8a3104f5 0x2594133863311b2 0x21e201ac50d0032 0x1f0c3b8807d00c6)) (q (w 0xe1442b87530fa6 0x38408181130212 0xd744638a490cde 0x18cc4db88d9006a) (w 0xd600c896504ce 0xa3434585ed0909 0x10fc151818f0c12 0x259413386330cde))))) (q (q (q (q (w 0x9ec1a040398032 0x282c40c87fd0072 0xd43ed89fd0ed2 0xe664e8a28806b) (w 0xfe3898bc900dd 0xfc4d08f9f0555 0x83c584403f8032 0x45c01f8c9d06ca)) (q (w 0x2594133803513aa 0x45c1d640358032 0xd42fe40638b56 0x259201ac01912ca) (w 0xfa037c019080e 0x278201fcc9d1022 0x16401f807d80de 0x10bc7cf4035806a))) (q (q (w 0x171a01fc0350032 0x17f403a88110b76 0x26e02c801912ca 0xfc47d88d901d5) (w 0xd600c8965006a 0x1b2c3618b630751 0x18b4335822c807f 0x640e8896481c3)) (q (w 0x268207ac0351266 0x3d447d8933047a 0x3d447d8217006a 0x259457b890c81ef) (w 0x24cc00788fb0032 0x3dc4f0803512f6 0x3dc3a880e4801f 0x69a007c035001e)))) (q (q (q (w 0x85c4f040359bda 0x3e600c82e881cb 0x39602e89a101ca 0xfec45e8a97010d) (w 0x23ea07ec3650526 0x3d64f080e501ea 0x2cb475082810ea1 0x101c272893304a2)) (q (w 0x3d4389866b026a 0x39447d801912ca 0x9ea07ac27701cb 0x278401c809b1e76) (w 0x259407a893300de 0x3944ea800f0032 0x1ba464e807c8073 0x1be07289d50196))) (q (q (w 0x1c4c3a889430dc9 0x16203ec06f085e 0x3ec0848777053a 0x26e3de801912ca) (w 0x276c27f83bf0275 0x27541c082910576 0x165c3ea821501ca 0x3c50489fd0ffa)) (q (w 0x23ec00c896500de 0xac07f40cb8072 0xefc35280bb181a 0x21ac23786190c2a) (w 0x37c1a88555101e 0x33ec07185970196 0x27f45128a0b0ffa 0x26c50487d50fb6))))))) (q (q (q (q (q (q (w 0x1d446c85ef049e 0x85400c89650702 0x1bc069807d13c2 0x3944ea803911f6) (w 0x7644ed402b801e 0x644b2809b00b6 0x278447d800f077a 0x2ee4fb826480b7)) (q (w 0xaf402d40cb8ff6 0x2594007807d0056 0x85407289d50032 0xae01c88fb00de) (w 0x89404d82671889 0x1bac3a882b3052a 0x10bc01583650dd2 0xe0401c88fb00de))) (q (q (w 0x275400c8965001e 0x3944ea856501ca 0x3c3198932801f 0x3e447d401995ee) (w 0x32e4316800e8057 0x278400c89d50056 0x4ac02c400f81ee 0xae2a88b5c8033)) (q (w 0x3e0a01cc3ed0f91 0x3d7446f405b822e 0x248402e806f801e 0x26e2ce872080fb) (w 0x9bc360824d0c0d 0x14d40bb87190b5a 0x39a46e38acd0cf2 0x89c00740df9456)))) (q (q (q (w 0x3940a1892081cb 0x3a07ac34f001e 0x94421440f78e9a 0x1f6449640f98776) (w 0x1d3407c80fb19fe 0x1bdc07a892b1b36 0x3e6007810d0076 0x135c32687d90361)) (q (w 0x2d1c79c80b703f2 0x1d3407c89310f7a 0x2de07a800d001e 0x1f207ccf5d001d) (w 0x1f607a892b016e 0x1384755837f0c05 0x9bc12d8cdb0766 0x17bc27786f704a2))) (q (q (w 0x12ac2b7803b1d5a 0x289454e80331e9e 0x1674390888d1126 0x3c46f807d1262) (w 0x2dc490805d06c2 0x3433788a51246 0x16203ec0f51256 0x1a5c00740b7826e)) (q (w 0x101c48e40f589d2 0xe6c05489791586 0x101c49540ff872a 0x24c2081cdcb0b3a) (w 0xd2c1a681031cc6 0x9a418b410382e2 0x24841a68e62820b 0x4140b881030696))))) (q (q (q (q (w 0x2a407f8097011e 0x7f41d083950736 0x1b5c32d865d0442 0x3542ea81850da6) (w 0x49c10c84b101ea 0x87c00780c70382 0x15dc3a484e905f6 0x13a410f800f018e)) (q (w 0x35406885d4812f 0x12c410f8219001e 0x25e04b86d701ea 0x1fec4fb8a470151) (w 0x2a206ac361087a 0x3ab449840f5872a 0x282c3fe843d06ca 0x9441d387db13fa))) (q (q (w 0x3fe19e82df03de 0xe9c082c9fd1785 0x40c068410d84ce 0x43448e89310cd6) (w 0x1b5c07f8dc5030a 0x3540f981c10da6 0x31c1bf839b03fa 0x87c07a83950742)) (q (w 0x5404884e90432 0x1440078097024e 0x31c06a81f30382 0x7f41ca837f001e) (w 0x2482028c21f09d2 0x254c4cf8091880e 0x1461ca822100a2 0x232c03a85c7116d)))) (q (q (q (w 0xe54110809712a6 0xae400a40c780a2 0x128206ac6d305f2 0xdfc07a826d06c2) (w 0x14406a80c703fa 0x21e2028cac3012e 0xff43b481a719aa 0x290479e88d50fb6)) (q (w 0x2e0a04bc0fd080e 0xa6a028c0510ad6 0x1fdc43d816f017a 0x84441800f0e92) (w 0x21cc1cd81b50092 0x1441d083a3072a 0x1441ca8873080e 0x20ea024c3a10746))) (q (q (w 0xf0422c804917de 0x1261d183a100a2 0x1f4c00280550869 0x1c8465688990ff6) (w 0x97c33983610b3a 0x1464fb8208800b 0xcdc18584ef0d65 0x67407181a7065e)) (q (w 0x3f0c7c78fc10ef6 0x369444c87df0fa6 0x21bc21a843d03b6 0x23ac44e80510ff6) (w 0x14647c867306c2 0xf8c17681990071 0x9c4cf403987c2 0x1562d98058804f)))))) (q (q (q (q (q (w 0x16205ec5b500b1 0xe0c3c640c7839a 0x16206ac0750dee 0x1fec21a40f583a6) (w 0x41a07ec3590292 0x1c6207fc3650c66 0xe0c68f41039bde 0x50a083c0750dee)) (q (w 0x15e400680a901d6 0x43600788c902de 0x274c2038ac31255 0x23cc07c800d0152) (w 0x10c41ec410d821a 0x44e390856f112e 0x4762b58f070dd1 0x39fc06f803701d9))) (q (q (w 0x19e42168b8f0a6a 0x2d201bca2b159a 0x434337826300ae 0x15e4032847c80af) (w 0x274c00780571256 0x23cc075810e80af 0x196086800f1192 0x1d240e78713023a)) (q (w 0x2e1a02bc00f00ae 0x38473f8589005a 0x50435b868d023a 0x224c438830d00ca) (w 0x3c4442b8a9d0fa6 0x10bc19089a704da 0x15c316810d0cde 0xec114838c805b)))) (q (q (q (w 0x2a7437b89731126 0x98c5528f2d0652 0x1d244ae80570cde 0xb40e78f07001e) (w 0xdc3dd8069021a 0x15c316810d134e 0xb40e78f07001e 0xd9c2cd80ce805b)) (q (w 0x1c2b986fd0596 0x13a417940078016 0x56430984190836 0x13c17088b0806f) (w 0x1c2c2d3404d809a 0x1c84569830a809f 0x13c4d9859d0ce6 0x7d43bc87c705de))) (q (q (w 0x17ec071843d07e6 0x127424a800b13c6 0x16402e88eb0092 0xec1c083611946) (w 0x2ec3fd89e307ea 0x27f4287400b801e 0xc2c3e587cf14aa 0x1acc32386450c86)) (q (w 0x166c26d85df0cc6 0xe9a02bc38100ea 0x1967e18f8f1dc6 0xc2418386750935) (w 0x30c345861680d3 0x295408580070e8e 0x55462885330aa2 0xb8c11d83f105c2))))) (q (q (q (q (w 0x96403482db0472 0x1d402e80030012 0x1c2c420882b10b6 0xd8465183f3001e) (w 0xff40d387910702 0x125c177400387f6 0x1f1c59480690936 0x191c3594007856a)) (q (w 0x13e406086630616 0xc428e851b0bc2 0x2ca400381190102 0xad43bc80570f8e) (w 0xd84651843d06a2 0x1f6c3e887dd1476 0xff407181a700ca 0xc136838107f6))) (q (q (w 0xec02e80510092 0xad43bc805700b2 0x1f544378ca306a2 0x224c01287db0fa2) (w 0x38c0d3806513fa 0x10f41fd838107fa 0xd8401680a90016 0x36402480108007)) (q (w 0x2c740278f3703f2 0x328c02c80030e92 0x2a41c0802d06c2 0xfcc007803b0e16) (w 0x19407181a68007 0xfec1fe800313ee 0x2c1c089e307ea 0x2a4065802d0152)))) (q (q (q (w 0x2c6c05283d28007 0x133402340078726 0x19c3c984c90112 0xcfc178896d083a) (w 0x23c024800f166a 0x1e46dd80370042 0x1d24396400980b2 0x1d24007400b801e)) (q (w 0xde328800e8063 0x3aa023c05d005a 0x126007809d11aa 0x12400784070139) (w 0x26c461c4047808e 0xfcc4f140498006 0xd62fd8034809f 0x1d41d28b910005))) (q (q (w 0x1244bc40038702 0xb41d2800511aa 0x15c433881dc800b 0xbc5a189fb078e) (w 0xe0403a83f50dee 0x224c3ea87ed1442 0x1282024cbcd13fa 0x224c1c08361004a)) (q (w 0x2f344fe87fd0bf6 0xb60168998804b 0x141202bcdc3001d 0x151400740658726) (w 0x1e6141800e80d3 0x63a040c3a1035d 0x17400040898c66 0xa62a980288003)))))))) (q (q (q (q (q (q (q (w 0x6a04ec7671ba1 0x18b4038401b8abe 0x29606484dc80e3 0x3a057c53f015d) (w 0x1d2c00740b58e16 0x30620e800e8177 0x3a061c413001d 0xb7c00740cb881a)) (q (w 0x366211800e819f 0x3a06fc415001d 0x108400740e1882e 0x3b620f800e81d7) (w 0x3a085c741001d 0x1cfc007410d8e86 0x3e3a3800e821f 0x16208cc1a900b1))) (q (q (w 0x6ac02c411d834a 0x4ae2dc8058824b 0x162049c09300b1 0x48402c41298252) (w 0x46e08d80588243 0x162096c5bb00b1 0x87c02c41318442 0x4de1118058826b)) (q (w 0x162099c13300b1 0x23c02c4127824e 0x22e0458058811f 0x16209cc21b00b1) (w 0x6d42e040598392 0x4f636f82368277 0x1da45058d1506f1 0x3d644cd41418c66)))) (q (q (q (w 0xbd4751846d05ea 0xed41cc8f688287 0x43c101810c829b 0x55e6e9896882ab) (w 0x336c07d825100ed 0x5a42ab8157167a 0x1de64e899f001a 0x2e941e5813d149d)) (q (w 0x1f045108829144a 0xb0207dc2950f72 0xa540a780fb02ce 0x1f644cd81a312d2) (w 0xadc163863100ee 0x340ca89911172 0x21d203bc1690aae 0xeea07dc1330242))) (q (q (w 0x267c00080fb029a 0x24845658df3193a 0x50a03bc16900ee 0x4f64b4886d1052) (w 0x224417868b0281 0x25a403b813d0286 0x5a400682c70cde 0xffc26c813d95d2)) (q (w 0x24841da86d70566 0x2cf403b8251029a 0xbd409e41418776 0xb542de413d80ee) (w 0x43dd80fb0386 0x264445c85570172 0x248415986330cde 0x3af403b800d02d2))))) (q (q (q (q (w 0x152a000c921027a 0x340b3800100ee 0xf744cd40018282 0x456580fb07fe) (w 0x5a44b4814100ee 0x21d4073806a8003 0x130a020c04104fa 0x466d804107fe)) (q (w 0x1dc00681950282 0x403d89528003 0x1ae06b88e88083 0x1aa020c63b0081) (w 0x254c020899f1586 0x3bc49040418002 0x1ae00089530082 0x22dc2c68557164d))) (q (q (w 0x28ec1d5838312fa 0x44442b88550fbe 0x26042ec811e80ef 0x20640578ccb1b3e) (w 0x1f6c4148ba51476 0x266c1d587d50fba 0x1b1c23184610aae 0x34746a283430d92)) (q (w 0x1dc68088130c1e 0x22e4035899f193a 0x99c31980751322 0x254c02089210222) (w 0x1ef4396406b8002 0x19ac4cf865d193a 0x49c0c8406b80d6 0x2f24474406d80da)))) (q (q (q (w 0x3c203bcc9d00d6 0x254c03b899f0cd6 0x602089210002 0x4035803311d1) (w 0x10608c82fc8003 0x4035caf70059 0x1e603c802c80ef 0x2be00085650059)) (q (w 0x3a05ccc9d0dd2 0x12a007c0b50182 0x12e23b8589016e 0x35e00085950059) (w 0x195454e88930095 0x267c000802d01ae 0x2bc2fb800d0172 0x20409283ee8003))) (q (q (w 0x2444a9404b850a 0x1dc05c899f0002 0x15602a8abe8003 0x1de1338b5714bd) (w 0xf7a040c0c30219 0x37c04f40118022 0x2a745b6409181c2 0x4b439740af93fa)) (q (w 0x35e0f983e88173 0xd5206fc0470151 0xe641c586d90aca 0x174016816f072e) (w 0x37a073c0df085e 0x4044c640df801a 0x3bc05a82d081df 0x30c08540f187e6)))))) (q (q (q (q (q (w 0x40608e83ea81f7 0x35e05a80ed01ad 0x3ae05a80eb0201 0x9f474980d902b5) (w 0xf4a06cc06d0322 0xc0409d40ed8182 0x4dc16181628203 0x1a08ec0b10272)) (q (w 0x24c07a40078186 0xa46cf40938256 0x32c08540298222 0x29e05384468223) (w 0x37ea025c3a10095 0x42c01d868b1f16 0x1ff40e583f307ea 0x1ef43ed89fd1032))) (q (q (w 0x13c085411f86ca 0xa1c510864d0ff2 0x2e43968f370006 0xb0a001c0310f7a) (w 0x4c4226844901c2 0x16fa05cc0f7009f 0xfac26a808f08ae 0x30415f405980b2)) (q (w 0x4ae07b8448811f 0x2f22096c0c11e29 0x144401f413181ee 0x1d4335837b0206) (w 0xfe37b83830bde 0x2a2081c0b50095 0x506006813d880e 0xe2a0a1c50d004e)))) (q (q (q (w 0x1f448d414d8266 0x99c7df414f808e 0x56e14584d682af 0x27e07580d7013d) (w 0x24b206bc11d12f1 0x193414340eb8686 0x42a0b0c72d1e6e 0xb4c03d40cf819e)) (q (w 0x84203883a80f7 0x25e208dc11b024e 0x49e20383651e7a 0x3c408d8059018d) (w 0x10a02cc3f301de 0x10e01d80ef07f2 0x1ff40118e31012d 0x2f3408c89fd0042))) (q (q (w 0x99c1b2897900b2 0x2fa010c04b080e 0x226440187df01c6 0x247404d83fb07fa) (w 0x248c45289310cd6 0x14651802080b3 0x101c1b289790702 0xc32010c04300b2)) (q (w 0xb243e9833309f6 0x226410284ef0386 0x6ec0ce812f0f76 0x16740a480fd0a6a) (w 0x34131866f0c66 0x2d401040bf86ca 0x1409381430086 0x1601680010152))))) (q (q (q (q (w 0x35d47c7823318a5 0x38c2fd8ded179a 0x288440187df117a 0x1c841c0888d1132) (w 0x19ac48e80590b3a 0x405480051262 0x374c0194005805a 0x3405f802712f2)) (q (w 0xfa2010c02d00fa 0x2021c0b5072a 0x156a002c0050042 0xe9c5b689a50b96) (w 0x27dc566818b16ba 0x21c3dc87bb1052 0x27640a2828d0aa2 0xe6c03480ed07a2))) (q (q (w 0x23541338075028e 0xaa043c6331366 0x10dc0a28f970b96 0xa341f982b507ae) (w 0x72c0718d250192 0x1da450587fd0582 0x1f543ed89fd1052 0xd94043803b018a)) (q (w 0x9c46a89b30c66 0xb403a8267080e 0x3682015c0050002 0x200c5db812901b2) (w 0x15ac019831310ae 0xd6405f80270142 0xb401580a9001a 0x20ea015c0050002)))) (q (q (q (w 0x5647ad806d0206 0xe6c03480ed125a 0x2862b5807d0152 0x79462983570149) (w 0x2dbc0648d7504ba 0x38c45289230706 0x1b441d40a59f1e 0x56402d8f11055a)) (q (w 0xe6c07680a107a2 0x2a74052891f0182 0x226444988030fbe 0x2a4335856b0e42) (w 0x237c498859d00fa 0x14000802d0056 0x5041ac8d62800b 0x400281fd005a))) (q (q (w 0x2a40828a408057 0x401589790042 0x27a010c00503fa 0x2fc09e402b826a) (w 0x2ab4062405b805a 0x2a41b28087087a 0xc4c543885680db 0x1b400683590066)) (q (w 0x7f4016805b004e 0x860108001000a 0x19ac02c8a330135 0x2484498802d0152) (w 0x24b202cc1fd00fa 0xe6c034802b1886 0x14c12e807280b7 0x17bc23a8ead06f6))))))) (q (q (q (q (q (q (w 0x14c02d803a80a7 0x208454e80331e22 0x26c4468893144a 0x229449180a90cd6) (w 0x237c02c807d1262 0x1601680050042 0x12010c8930b11 0x54a029c13d069e)) (q (w 0x2a9437b8a9d0042 0x3433c85951e5a 0x4f402983a50a1a 0x8c04c4021800a) (w 0x22404b804b0126 0x21ac05a81fd0d26 0x3bc21e801900aa 0x34742fd835107e6))) (q (q (w 0x18cc1b2827b0676 0x15a46f68e31024e 0x282c13388f911aa 0x27f43fe87db1032) (w 0x8e4b189791482 0x260a382bf0011 0x1da43fe8de70591 0x2406287db13fa)) (q (w 0x18cc2b482670032 0x1fc5db400986ca 0xd94319826711aa 0x22410281ec8097) (w 0x21c471881cb087a 0x19bc07f80af0ffa 0x18cc1b2804b0012 0x23e44d988d50a1a)))) (q (q (q (w 0x8c1de896304ce 0x23e40028001069e 0xb6444640098042 0x19c39083f30312) (w 0x1040d6858d07d2 0x22c26b80f50532 0x64015809f0126 0x20ea010c103016a)) (q (w 0x1b641d1852d08d2 0x19ac48d81030042 0x862b4801900aa 0x314c04e80dd1411) (w 0x8140fa8a210fbe 0x9c412e888d1132 0x27ec079835706d2 0x1bdc1fa8b930092))) (q (q (w 0x8e03a88a51246 0x24740118021123d 0x135a010c66b1236 0xe6c15f802b0126) (w 0xf0a011c0190182 0x1434496820d02be 0x3bda015c8df0ad2 0xacc2f780d509ea)) (q (w 0x8c01d89fb1126 0x40108ab90c56 0x154498866b1236 0x2446f85690032) (w 0x9448e4021800a 0x8e48d88a51246 0x1b64007816d01d9 0x3bdc34586f70076))))) (q (q (q (q (w 0x17bc0388eef0a66 0x2ae42ca862b0056 0x154010826d0046 0x15a448d80010032) (w 0x24c4335800511be 0x185c15940058012 0x44c1e886a9051a 0x48c48f81e70736)) (q (w 0x34fc1ab83f3012a 0x22345128075033a 0x33448e87df1006 0x2da445289231132) (w 0x1c8444a88190c56 0x19ac0028ab90b4a 0x246c000893111be 0x4941f540058012))) (q (q (w 0x2403e8004801f 0x407480de800b 0x344b14009800a 0x20a00cc99f008e) (w 0xc34307854d0c52 0x18402f8ab5159a 0x19bc67e8be50ff6 0xd6410a805d0c66)) (q (w 0x144cf801904c6 0x6400240218012 0x26cc010808d0012 0x14004899f11aa) (w 0x240a789208013 0x47c5204005800a 0x1cb439780bd068a 0x2a401886330f7a)))) (q (q (q (w 0x3e060800e8013 0x1400480f9032d 0x1ff413d40098002 0x2a4004815713fa) (w 0x4840a640098002 0x2600680088033 0x24010c0370059 0x2ef40bd4009800a)) (q (w 0x1ef4397810b021e 0x7ec06883768047 0x2394085810f1ba6 0xa1c3278023032e) (w 0x1cbc79b872d02c2 0x1400480310f7a 0x1cb4080872e8013 0x17401040239e6e))) (q (q (w 0x2600480050002 0x8639684270e5d 0x12012c26b02b5 0x24840a7800900de) (w 0xb3c0c040058012 0xfac04f80110232 0x304047839b001e 0x79431d803511ca)) (q (w 0x13947c78ac3113a 0x113c44c87df1006 0x20645b48893153a 0x2a4016809b112a) (w 0x40c05a866b001a 0x3240f281828013 0x134195889c801f 0x3e3c01f8251001e)))))) (q (q (q (q (q (w 0x200c4468a2109ca 0x2a7422788990fbe 0x225440c8b691126 0x2401d866b0136) (w 0x26016800d0152 0x20f47c7801303c9 0x2aec13880850ef6 0x45c0318c430cda)) (q (w 0x113c5b48009041e 0x1ebc4108a9d1032 0x226444988950fbe 0xadc016859d0136) (w 0x2bdc00680a90cd6 0xd2004c0050002 0x12009cbcd03ca 0x38c009402b9586))) (q (q (w 0x22643ef8f8f1006 0xba009c66b0136 0xa9c096803b001e 0x38c7c7801311ca) (w 0x26c44c88030fbe 0x2274475866b0b3a 0x24316802b00d6 0x4002800d0152)) (q (w 0x2456188f88013 0x2600080df000a 0x3e004807b0009 0x1cbc14580bd0021) (w 0x460188f370e5a 0x3e006800f0151 0xa2c005c7bd0015 0x7ec154810a8027)))) (q (q (q (w 0x1cbc5de83770156 0x4c3de803102aa 0x1ef400840138012 0x46004800f0026) (w 0x1e8423185090a35 0x132c33682b5040e 0x1eb451d8a0b009a 0x1f743ed83691442)) (q (w 0x328c1fa83fd0faa 0x167c08b86a1107a 0x1e41c0820f077a 0x2a4007862d01a6) (w 0x40088009001a 0x3a34344815c801f 0x3447180310702 0x3c01b802d00ba))) (q (q (w 0x40088009000a 0x340e880a8801f 0x440cb88e48023 0x3c00680a9008e) (w 0x260008009000a 0x11c0168ac300a1 0x1400480a90002 0xc2a007c00515ee)) (q (w 0x11843bc804305b6 0x7c0fa83f30076 0x10d421e854f1726 0x2b040ae85fb01c6) (w 0x22646eb88030fa6 0xac47c889d0136 0x19bc002802d00ba 0x3c000800906c2))))) (q (q (q (q (w 0x35dc07383b48023 0x1457b80108027 0x1947878da08023 0x10d470683f30032) (w 0x224c4018a9d1bae 0x114013809b1132 0x2bdc1b0866f005a 0x1400780110056)) (q (w 0x744007c0010012 0x2392008c0050152 0x11c00881970006 0x400780090152) (w 0x35dc56580188007 0xb405b8012801f 0xc561800f00ba 0x37ca001c0050002))) (q (q (w 0x9a007c0050062 0xd84035850d01b6 0x24002802b0cde 0x40078003041e) (w 0x37ca001c1310003 0x1612002c00101ee 0x58405480fb0222 0x407b826d0f7a)) (q (w 0x2a478888570fbe 0x2427289308013 0x9b4002866f0c5a 0x1a2c04440058152) (w 0xc7c01d80b50222 0x3dc7888a9d10e2 0x1600080a9000a 0x2609081330359)))) (q (q (q (w 0x241da8ec903ad 0x3cdc39682871596 0x6b42938ec88013 0x8c1438a750dd2) (w 0x1cb403e8acb0012 0x1405d8f370e5e 0x52a004c7bd0002 0x37f4011400f9ba6)) (q (w 0x1c3de8009001e 0x2600080050176 0x111c22681370121 0x3dc6f9807c8023) (w 0x4c003800e8027 0x1622003c001000a 0x159401e400f8632 0x23e437386e9027e))) (q (q (w 0x240098007001e 0x3dc0008003000a 0x3dc2a540038002 0x42001c0010006) (w 0x1ef401080058502 0x3dc0028930800f 0x407b8003000e 0xc05c8000800b)) (q (w 0x188400b8150800f 0x1cbc05e811d068a 0x1c18e872d1e6e 0x263de80030002) (w 0x634150801b1dc1 0xbac00e80151c4e 0x2f41a2862102a2 0x474135828b0e5e))))))))) (q (q (q (q (q (w 0x1ef400480070016 0xadc05480030002 0x5c7138ca8800f 0x274c06b80b911f2) (w 0x2a407b8005000e 0x552002c0030002 0x9439780078afa 0x2d143de800b0516)) (q (w 0x1c09d40098176 0x3e03d80a8800f 0x247446f802901d5 0x167c05480bb001e) (w 0x20406780a6801f 0x2ec009c0c30162 0x1ec49540158f7a 0x2a40048015001e))) (q (q (w 0xa2c003872e8013 0x2ec3de800b04d6 0xe2003c0030002 0x182450784610be2) (w 0x2eac319828f00ee 0x3e1338075117a 0x2c54007834312e9 0x1f6c51087ed1416)) (q (w 0x101461380a30faa 0x4341f980cb0076 0x9ac397813b0afa 0x1ef405d800b0cba) (w 0x1c1338c3b0006 0x2ec00380130002 0x1e00180010f7a 0x1eb403b8e4d0895)))) (q (q (q (w 0x2cc3ea87dd1442 0xfcc048838116ea 0x15f4040810d12e6 0xa2c08a81510b1a) (w 0x2c319865d04d6 0x1c47989a70416 0x2a403a8c3b0012 0x43de80bb000a)) (q (w 0x1b9a003c0f90006 0x23e4000813f01ee 0x14003813113a6 0x39400040058002) (w 0x16001800d000a 0x13c008828111bd 0x1e001800101ee 0x45c33585eb110d))) (q (q (w 0x1cc30340098502 0xcc2f7862d1caa 0x41c54e8009114a 0x2234449825d144a) (w 0xe0c335809b110e 0x169400180010dee 0x71a004c117000a 0x4004803b01ee)) (q (w 0x3d6c4d140098006 0x237c07b863b0dda 0x2600080050012 0x456180571255) (w 0x3dc056400b8012 0x2400588f311be 0x1e00380010152 0x1e003813d0009))))) (q (q (w 0x38416180f70021 0xb0c07b84468013 0x4004812b0272 0x32c1f540098006) (w 0xea401d837f016a 0x1ebc0dc81930bce 0x19ac39088990fbe 0x24084820b0b4a)) (q (w 0x2a400380050002 0x3001a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h50 h56 h58 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2186952 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R u1 Z5 1),(R u1 Z5 1)⟩,Z761,Z1565,(R u50 Z2554 50)⟩,⟨⟨Z266,Z3841,Z266,Z266⟩,Z907,(R u100 Z1854 100),Z2799⟩,⟨⟨Z444,Z3962,Z444,Z444⟩,Z1076,(R u121 Z2096 121),(R u121 Z3136 121)⟩,⟨⟨Z573,Z4052,Z573,Z573⟩,(R u57 Z1239 57),(R u101 Z2310 101),Z3384⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3710,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z796,Z1595,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z320 71),Z3897,(R u71 Z320 71),(R u71 Z320 71)⟩,Z947,(R u101 Z1889 101),(R Z2857 u120 120)⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,(R Z1127 u94 94),Z2148,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),(R Z4078 u63 63),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1279 121),(R u48 Z2343 48),Z3443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z843 65),Z1642,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z342 7),Z3914,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z992 u28 28),(R u37 Z1912 37),(R u57 Z2923 57)⟩,⟨⟨Z490,Z4006,Z490,Z490⟩,(R u71 Z1169 71),Z2203,(R Z3259 u123 123)⟩,⟨⟨Z682,Z4117,Z682,Z682⟩,Z1360,(R Z2377 u112 112),Z3514⟩⟩,⟨⟨⟨Z158,Z3792,Z158,Z158⟩,Z876,(R u50 Z1729 50),(R u56 Z2755 56)⟩,⟨⟨(R u1 Z398 1),Z3941,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1028,(R u37 (R u7 Z1973 7) 37),(R u57 Z3015 57)⟩,⟨⟨Z531,Z4029,Z531,Z531⟩,(R u56 Z1197 56),(R u100 Z2258 100),Z3327⟩,⟨⟨(R u7 Z720 7),(R Z4167 u63 63),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1469 u30 30),(R u48 Z2453 48),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,Z770,Z1581,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,(R Z915 u114 114),(R u100 Z1866 100),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z452,Z3967,Z452,Z452⟩,(R Z1098 u30 30),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨⟨Z594,Z4057,Z594,Z594⟩,(R u57 Z1248 57),(R u101 Z2320 101),Z3390⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z807 u112 112),Z1603,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z328 71),Z3901,(R u71 Z328 71),(R u71 Z328 71)⟩,Z954,(R u101 Z1895 101),(R u56 Z2869 56)⟩,⟨⟨Z478,Z3989,Z478,Z478⟩,(R u7 Z1135 7),(R Z2164 u122 122),Z3198⟩,⟨⟨Z631,Z4086,Z631,Z631⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2347,Z3452⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,(R u65 Z851 65),(R (R Z1655 u92 92) u94 94),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z362 71),Z3921,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z996 u28 28),(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨Z497,Z4012,Z497,Z497⟩,(R u71 Z1175 71),(R Z2220 u123 123),(R u124 Z3291 124)⟩,⟨⟨(R Z699 u94 94),Z4129,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1365 u28 28),Z2382,Z3524⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,(R u50 Z880 50),(R u100 Z1753 100),Z2762⟩,⟨⟨(R u65 Z418 65),Z3945,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1041,(R u101 (R u71 Z1999 71) 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z541,Z4035,Z541,Z541⟩,(R u56 Z1202 56),(R u124 Z2265 124),Z3335⟩,⟨(R u71 Z733 71),(R Z1495 u94 94),(R (R u48 Z2460 48) u64 64),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,Z775,Z1585,Z2594⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,Z921,(R u100 Z1870 100),(R u56 Z2813 56)⟩,⟨⟨Z456,Z3972,Z456,Z456⟩,Z1109,Z2126,Z3155⟩,⟨⟨(R Z598 u92 92),Z4065,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1254 57),(R u48 Z2332 48),Z3425⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,Z811,Z1614,(R u56 Z2654 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3905,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z966,(R u101 Z1901 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z482,Z3997,Z482,Z482⟩,(R u7 Z1145 7),(R Z2169 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z649 u69 69),Z4094,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1322,Z2361,Z3479⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z864,(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z366 71),Z3929,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1018 u92 92),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z509,Z4018,Z509,Z509⟩,Z1184,(R u48 Z2224 48),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R Z703 u94 94),Z4135,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1389 u92 92) u123 123),Z2420,Z3531⟩⟩,⟨⟨⟨Z184,Z3828,Z184,Z184⟩,(R u50 Z884 50),(R Z1788 u36 36),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z427 65),Z3950,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1051,(R u56 (R u48 Z2031 48) 56),Z3105⟩,⟨⟨Z548,Z4040,Z548,Z548⟩,Z1219,(R u37 Z2285 37),Z3351⟩,⟨(R u71 Z742 71),Z1499,(R u57 (R u50 Z2493 50) 57),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,Z785,Z1590,Z2618⟩,⟨⟨(R u7 Z315 7),Z3879,(R u7 Z315 7),(R u7 Z315 7)⟩,Z935,(R u37 Z1879 37),Z2850⟩,⟨⟨Z460,Z3980,Z460,Z460⟩,Z1121,(R Z2141 u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z609,Z4070,Z609,Z609⟩,(R u121 Z1271 121),Z2339,Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z823 1),(R (R Z1630 u30 30) u64 64),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z338 7),Z3909,(R u7 Z338 7),(R u7 Z338 7)⟩,Z971,(R u37 Z1907 37),(R u57 Z2919 57)⟩,⟨⟨Z486,Z4001,Z486,Z486⟩,(R u71 Z1161 71),Z2191,Z3246⟩,⟨⟨(R Z675 u30 30),(R Z4102 u63 63),(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1339 u94 94) u122 122),Z2373,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z869,(R u101 (R u65 Z1698 65) 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z370 71),(R Z3937 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1022 u92 92),Z1957,(R u121 Z2944 121)⟩,⟨⟨Z522,Z4023,Z522,Z522⟩,Z1193,(R u100 Z2251 100),Z3321⟩,⟨⟨(R u7 Z710 7),Z4145,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1393 u123 123),(R u48 Z2437 48),Z3566⟩⟩,⟨⟨⟨Z188,Z3833,Z188,Z188⟩,Z895,(R u100 Z1848 100),(R u50 Z2771 50)⟩,⟨⟨Z436,Z3958,Z436,Z436⟩,Z1060,(R u57 Z2070 57),(R u57 Z3123 57)⟩,⟨⟨(R Z569 u28 28),Z4048,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1231 u120 120),(R u37 Z2296 37),Z3373⟩,⟨(R u71 Z749 71),Z1556,(R u121 Z2529 121),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,Z764,(R Z1577 u63 63),(R u50 Z2557 50)⟩,⟨⟨(R Z269 u5 5),Z3854,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z912 u114 114),(R u100 Z1858 100),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z446,Z3963,Z446,Z446⟩,Z1077,(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨⟨Z574,Z4054,Z574,Z574⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3385⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,Z798,Z1597,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z321 71),Z3898,(R u71 Z321 71),(R u71 Z321 71)⟩,Z948,(R u101 Z1890 101),(R u56 Z2862 56)⟩,⟨⟨Z473,Z3985,Z473,Z473⟩,(R Z1128 u94 94),Z2150,Z3186⟩,⟨⟨(R Z625 u5 5),Z4082,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1280 121),(R u48 Z2344 48),Z3445⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z845 65),Z1652,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z343 7),Z3918,(R u7 Z343 7),(R u7 Z343 7)⟩,Z993,(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨⟨Z491,Z4007,Z491,Z491⟩,(R u71 Z1171 71),Z2205,(R Z3260 u123 123)⟩,⟨⟨Z685,Z4122,Z685,Z685⟩,(R Z1362 u28 28),(R Z2378 u112 112),Z3515⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3801,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u50 Z877 50),(R u50 Z1732 50),(R u56 Z2757 56)⟩,⟨⟨(R u1 Z405 1),Z3942,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1030,(R u37 (R u7 Z1974 7) 37),(R u124 Z3095 124)⟩,⟨⟨Z535,Z4032,Z535,Z535⟩,Z1199,(R u124 Z2259 124),Z3328⟩,⟨(R u7 Z722 7),(R Z1470 u30 30),(R (R u48 Z2456 48) u64 64),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u48 Z771 48),Z1582,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z287,Z3870,Z287,Z287⟩,(R Z916 u114 114),(R u100 Z1867 100),Z2806⟩,⟨⟨Z453,Z3969,Z453,Z453⟩,(R Z1100 u30 30),Z2112,(R u121 Z3144 121)⟩,⟨⟨(R Z595 u92 92),Z4060,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1250 57),Z2325,Z3397⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z808 u112 112),Z1604,Z2647⟩,⟨⟨(R u71 Z330 71),Z3902,(R u71 Z330 71),(R u71 Z330 71)⟩,Z956,(R u101 Z1896 101),(R u56 Z2871 56)⟩,⟨⟨Z479,Z3990,Z479,Z479⟩,(R u7 Z1137 7),(R Z2166 u122 122),(R Z3205 u122 122)⟩,⟨⟨Z635,Z4087,Z635,Z635⟩,(R (R Z1312 u28 28) u58 58),Z2348,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3764,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z853 65),(R Z1657 u92 92),Z2722⟩,⟨⟨(R u71 Z363 71),Z3922,(R u71 Z363 71),(R u71 Z363 71)⟩,Z999,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨Z499,Z4015,Z499,Z499⟩,Z1177,(R Z2221 u123 123),Z3294⟩,⟨⟨Z700,(R Z4130 u63 63),Z700,Z700⟩,(R Z1366 u28 28),(R u48 Z2383 48),Z3527⟩⟩,⟨⟨⟨Z181,Z3825,Z181,Z181⟩,Z881,(R Z1763 u114 114),(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R u65 Z421 65),Z3946,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1044 u5 5),(R u101 (R u71 Z2000 71) 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z544,Z4036,Z544,Z544⟩,Z1209,(R u124 (R u100 Z2269 100) 124),Z3337⟩,⟨(R u71 Z736 71),(R Z1496 u94 94),(R (R u48 Z2461 48) u64 64),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u48 Z776 48),Z1586,Z2613⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,Z922,(R u37 Z1873 37),(R Z2832 u63 63)⟩,⟨⟨Z457,Z3975,Z457,Z457⟩,Z1112,Z2135,Z3158⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,(R u121 Z1265 121),(R u48 Z2333 48),Z3427⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z814 1),(R (R Z1627 u28 28) u30 30),(R u56 (R u50 Z2660 50) 56)⟩,⟨⟨Z334,Z3906,Z334,Z334⟩,Z967,(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z483,(R Z3998 u63 63),Z483,Z483⟩,(R u7 Z1146 7),Z2170,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z651 u69 69),Z4099,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2362,Z3481⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z865,(R u37 (R u1 Z1677 1) 37),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z367 71),Z3930,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1019,(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨Z512,Z4019,Z512,Z512⟩,Z1187,Z2227,Z3317⟩,⟨⟨(R Z704 u94 94),Z4138,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1390 u92 92) u123 123),Z2427,Z3534⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3829,(R u100 Z185 100),(R u100 Z185 100)⟩,Z885,(R u100 Z1799 100),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z428 65),Z3951,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1054,(R (R Z2061 u112 112) u120 120),(R u57 Z3110 57)⟩,⟨⟨Z550,Z4041,Z550,Z550⟩,Z1220,(R u37 Z2290 37),Z3352⟩,⟨(R u71 Z745 71),Z1553,(R u57 (R u50 Z2497 50) 57),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,Z787,Z1591,Z2621⟩,⟨⟨(R u7 Z316 7),Z3881,(R u7 Z316 7),(R u7 Z316 7)⟩,Z943,(R u37 Z1880 37),(R Z2853 u120 120)⟩,⟨⟨Z467,Z3981,Z467,Z467⟩,(R Z1123 u94 94),(R Z2142 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z612,Z4071,Z612,Z612⟩,(R u121 Z1274 121),(R u48 Z2340 48),Z3436⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z830 1),(R (R Z1631 u28 28) u64 64),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u7 Z339 7),Z3910,(R u7 Z339 7),(R u7 Z339 7)⟩,Z973,(R u37 Z1909 37),(R u57 Z2920 57)⟩,⟨⟨Z487,Z4002,Z487,Z487⟩,(R u71 Z1163 71),Z2193,Z3247⟩,⟨⟨(R Z676 u30 30),Z4114,(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2374,Z3509⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,(R u50 Z871 50),(R u101 (R u65 Z1703 65) 101),Z2748⟩,⟨⟨Z386,(R Z3938 u63 63),Z386,Z386⟩,Z1023,Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z523,Z4024,Z523,Z523⟩,Z1194,(R u124 Z2252 124),Z3322⟩,⟨⟨(R u7 Z713 7),(R Z4146 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1447,(R u48 Z2439 48),Z3568⟩⟩,⟨⟨⟨Z247,Z3835,Z247,Z247⟩,Z901,(R u100 Z1850 100),(R u50 Z2772 50)⟩,⟨⟨Z440,(R Z3959 u63 63),Z440,Z440⟩,Z1064,(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨⟨(R Z570 u28 28),(R Z4049 u63 63),(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1232 u120 120),Z2299,Z3375⟩,⟨(R u71 Z751 71),Z1558,(R u121 Z2532 121),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u48 Z768 48),(R Z1579 u63 63),(R u50 Z2560 50)⟩,⟨⟨(R Z270 u5 5),Z3861,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z913 u114 114),(R u100 Z1860 100),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z450,Z3964,Z450,Z450⟩,Z1088,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨⟨Z576,Z4055,Z576,Z576⟩,(R u57 Z1244 57),(R u101 Z2313 101),Z3386⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,Z801,Z1598,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z322 71),Z3899,(R u71 Z322 71),(R u71 Z322 71)⟩,Z950,(R u101 Z1891 101),(R u56 Z2863 56)⟩,⟨⟨Z476,Z3986,Z476,Z476⟩,Z1129,Z2152,Z3187⟩,⟨⟨Z628,Z4084,Z628,Z628⟩,Z1288,(R u48 Z2345 48),Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z847 65),(R (R Z1653 u92 92) u94 94),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z344 7),Z3919,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z994 u28 28),(R u37 Z1915 37),(R u57 Z2925 57)⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,(R u71 Z1172 71),(R Z2217 u123 123),(R Z3262 u123 123)⟩,⟨⟨Z691,Z4123,Z691,Z691⟩,(R Z1363 u28 28),(R Z2379 u112 112),Z3517⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3809,(R Z164 u36 36),(R Z164 u36 36)⟩,Z878,(R Z1734 u36 36),(R u50 Z2758 50)⟩,⟨⟨Z410,Z3943,Z410,Z410⟩,Z1032,(R u101 (R u71 Z1988 71) 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z538,(R Z4033 u63 63),Z538,Z538⟩,(R u56 Z1200 56),(R u124 (R u100 Z2263 100) 124),Z3331⟩,⟨(R u7 Z723 7),(R Z1472 u30 30),(R (R u48 Z2458 48) u64 64),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z772,Z1583,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z289,Z3873,Z289,Z289⟩,Z917,(R u100 Z1868 100),(R u56 Z2807 56)⟩,⟨⟨Z454,Z3970,Z454,Z454⟩,(R Z1102 u30 30),Z2117,(R u121 Z3149 121)⟩,⟨⟨(R Z596 u92 92),Z4063,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1251 57),Z2329,Z3401⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z809 u112 112),Z1605,(R u56 (R u50 Z2648 50) 56)⟩,⟨⟨(R u71 Z331 71),Z3903,(R u71 Z331 71),(R u71 Z331 71)⟩,Z958,(R u101 Z1898 101),(R u56 Z2875 56)⟩,⟨⟨Z480,Z3991,Z480,Z480⟩,(R u7 Z1139 7),(R Z2167 u122 122),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z644,Z4088,Z644,Z644⟩,(R (R Z1313 u30 30) u58 58),Z2349,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z856 65),(R (R Z1658 u92 92) u94 94),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z364 71),Z3923,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1000,(R u101 Z1936 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z500,(R Z4016 u63 63),Z500,Z500⟩,Z1182,(R Z2222 u123 123),(R u124 Z3297 124)⟩,⟨⟨(R Z701 u94 94),(R Z4131 u63 63),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1381,(R u48 Z2389 48),Z3528⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3826,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u50 Z882 50),Z1765,(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R u65 Z422 65),Z3947,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1046 u5 5),Z2011,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z545,Z4037,Z545,Z545⟩,Z1210,Z2276,Z3339⟩,⟨(R u71 Z739 71),(R Z1497 u94 94),Z2488,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u48 Z777 48),Z1588,Z2615⟩,⟨⟨(R u7 Z306 7),Z3877,(R u7 Z306 7),(R u7 Z306 7)⟩,Z926,(R u37 Z1874 37),Z2843⟩,⟨⟨Z458,Z3978,Z458,Z458⟩,Z1114,(R Z2138 u58 58),Z3166⟩,⟨⟨Z602,Z4068,Z602,Z602⟩,(R u121 Z1268 121),Z2335,Z3432⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z817 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u7 Z335 7),Z3907,(R u7 Z335 7),(R u7 Z335 7)⟩,Z968,Z1905,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z484,Z3999,Z484,Z484⟩,(R u7 Z1148 7),Z2183,Z3241⟩,⟨⟨Z652,Z4100,Z652,Z652⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2365,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z866,(R u37 (R u1 Z1678 1) 37),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z368 71),Z3935,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1020 u92 92),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨Z515,Z4020,Z515,Z515⟩,(R u56 Z1189 56),(R u48 Z2230 48),Z3318⟩,⟨⟨Z705,(R Z4139 u63 63),Z705,Z705⟩,(R (R Z1391 u92 92) u123 123),(R Z2430 u112 112),Z3563⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3830,(R u100 Z186 100),(R u100 Z186 100)⟩,Z891,Z1817,(R u56 Z2769 56)⟩,⟨⟨(R u65 Z430 65),Z3952,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1056,Z2064,(R u57 Z3111 57)⟩,⟨⟨Z559,Z4042,Z559,Z559⟩,Z1222,(R u37 Z2291 37),Z3353⟩,⟨(R u71 Z746 71),Z1554,(R u57 Z2503 57),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,Z790,Z1592,Z2627⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3895,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z944,(R u37 Z1883 37),(R Z2855 u120 120)⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,(R Z1124 u94 94),(R Z2143 u58 58),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z615,Z4074,Z615,Z615⟩,(R u121 Z1276 121),(R u48 Z2341 48),Z3437⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R u65 Z66 65),(R u65 Z66 65)⟩,Z833,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2700⟩,⟨⟨(R u7 Z340 7),Z3912,(R u7 Z340 7),(R u7 Z340 7)⟩,Z980,(R u37 Z1910 37),(R u57 Z2921 57)⟩,⟨⟨Z488,Z4003,Z488,Z488⟩,(R u71 Z1165 71),Z2194,Z3251⟩,⟨⟨(R Z678 u30 30),Z4115,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1341,Z2375,Z3510⟩⟩,⟨⟨⟨Z152,Z3789,Z152,Z152⟩,(R u50 Z873 50),(R u101 (R u65 Z1704 65) 101),Z2753⟩,⟨⟨(R u1 Z389 1),Z3939,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1025,(R u37 (R u7 Z1962 7) 37),(R u57 Z3013 57)⟩,⟨⟨Z525,Z4025,Z525,Z525⟩,(R u56 Z1195 56),Z2253,Z3324⟩,⟨⟨(R u7 Z716 7),Z4160,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1461,(R u48 Z2446 48),Z3569⟩⟩,⟨⟨⟨Z261,Z3837,Z261,Z261⟩,Z902,(R u100 Z1852 100),Z2773⟩,⟨⟨Z441,Z3960,Z441,Z441⟩,(R Z1072 u69 69),(R u57 Z2076 57),(R Z3129 u63 63)⟩,⟨⟨(R Z571 u28 28),Z4050,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1233 u120 120),(R u101 Z2304 101),Z3380⟩,⟨Z758,Z1559,(R Z2537 u114 114),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R u1 Z10 1),(R u1 Z10 1)⟩,Z769,Z1580,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R Z272 u5 5),Z3866,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z914 u114 114),(R u100 Z1861 100),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z451,Z3965,Z451,Z451⟩,(R Z1097 u30 30),(R u121 Z2106 121),(R u121 Z3142 121)⟩,⟨⟨(R Z593 u92 92),Z4056,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3388⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z806 u112 112),Z1600,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z327 71),Z3900,(R u71 Z327 71),(R u71 Z327 71)⟩,Z952,(R u101 Z1892 101),(R u56 Z2865 56)⟩,⟨⟨Z477,Z3988,Z477,Z477⟩,(R u7 Z1132 7),Z2156,Z3192⟩,⟨⟨Z629,Z4085,Z629,Z629⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2346,Z3449⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,(R u65 Z849 65),(R (R Z1654 u92 92) u94 94),(R u37 Z2716 37)⟩,⟨⟨Z360,Z3920,Z360,Z360⟩,(R Z995 u28 28),(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨Z496,Z4009,Z496,Z496⟩,(R u71 Z1174 71),(R Z2219 u123 123),(R Z3263 u123 123)⟩,⟨⟨Z696,Z4128,Z696,Z696⟩,(R Z1364 u28 28),(R Z2381 u112 112),Z3519⟩⟩,⟨⟨⟨Z178,Z3820,Z178,Z178⟩,(R u50 Z879 50),(R u100 Z1749 100),(R u50 Z2760 50)⟩,⟨⟨(R u65 Z415 65),Z3944,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1038,(R u101 (R u71 Z1997 71) 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z540,Z4034,Z540,Z540⟩,(R u56 Z1201 56),(R u100 Z2264 100),Z3333⟩,⟨(R u7 Z725 7),(R Z1494 u94 94),(R (R u48 Z2459 48) u64 64),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u48 Z774 48),Z1584,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z290,Z3874,Z290,Z290⟩,Z919,(R u100 Z1869 100),(R u56 Z2810 56)⟩,⟨⟨Z455,Z3971,Z455,Z455⟩,Z1103,Z2124,(R u121 Z3150 121)⟩,⟨⟨(R Z597 u92 92),(R Z4064 u63 63),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1253 57),(R u48 Z2330 48),Z3424⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z810 u112 112),Z1606,(R u50 Z2651 50)⟩,⟨⟨(R u71 Z332 71),Z3904,(R u71 Z332 71),(R u71 Z332 71)⟩,Z964,(R u101 Z1899 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z481,Z3994,Z481,Z481⟩,(R u7 Z1143 7),(R Z2168 u122 122),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R Z647 u69 69),Z4093,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2354,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z859,(R u37 (R u1 Z1666 1) 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z365 71),Z3924,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1017 u92 92),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z503,Z4017,Z503,Z503⟩,Z1183,Z2223,(R u124 Z3303 124)⟩,⟨⟨(R Z702 u94 94),Z4132,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1388 u92 92),(R Z2408 u63 63),Z3530⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3827,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u50 Z883 50),(R Z1787 u36 36),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨(R u65 Z424 65),Z3949,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1049 u5 5),(R u56 (R u48 Z2025 48) 56),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z546,Z4039,Z546,Z546⟩,Z1213,(R u37 Z2284 37),Z3341⟩,⟨(R u71 Z740 71),(R Z1498 u94 94),(R u57 (R u50 Z2490 50) 57),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u48 Z778 48),Z1589,Z2616⟩,⟨⟨(R u7 Z314 7),Z3878,(R u7 Z314 7),(R u7 Z314 7)⟩,Z928,(R u37 Z1876 37),Z2847⟩,⟨⟨Z459,(R Z3979 u63 63),Z459,Z459⟩,Z1115,(R Z2140 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z605,Z4069,Z605,Z605⟩,(R u121 Z1270 121),Z2336,Z3433⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z821 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u124 Z2682 124)⟩,⟨⟨(R u7 Z337 7),Z3908,(R u7 Z337 7),(R u7 Z337 7)⟩,Z970,(R u37 Z1906 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z485,Z4000,Z485,Z485⟩,(R u7 Z1149 7),Z2189,Z3245⟩,⟨⟨Z665,(R Z4101 u63 63),Z665,Z665⟩,(R (R Z1338 u92 92) u122 122),Z2372,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u50 Z868 50),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z369 71),Z3936,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1021 u92 92),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z519,Z4021,Z519,Z519⟩,(R u56 Z1191 56),(R u48 Z2236 48),Z3319⟩,⟨⟨(R u7 Z707 7),Z4142,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1392 u92 92) u123 123),(R Z2432 u112 112),Z3564⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3832,(R u100 Z187 100),(R u100 Z187 100)⟩,Z892,(R u100 Z1847 100),(R u50 Z2770 50)⟩,⟨⟨(R u65 Z431 65),Z3955,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1058,(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨⟨(R Z567 u28 28),Z4045,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1225,(R u37 Z2294 37),Z3372⟩,⟨(R u71 Z748 71),Z1555,(R u121 Z2525 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,Z795,Z1594,Z2632⟩,⟨⟨(R u71 Z319 71),Z3896,(R u71 Z319 71),(R u71 Z319 71)⟩,Z945,(R u37 (R Z1888 u5 5) 37),(R Z2856 u120 120)⟩,⟨⟨Z470,Z3983,Z470,Z470⟩,(R Z1126 u94 94),Z2147,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z618,Z4077,Z618,Z618⟩,(R u121 Z1277 121),(R u48 Z2342 48),Z3439⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z840 65),Z1641,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z341 7),Z3913,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z991 u28 28),(R u37 Z1911 37),(R u57 Z2922 57)⟩,⟨⟨Z489,Z4004,Z489,Z489⟩,(R u71 Z1167 71),Z2195,(R Z3258 u123 123)⟩,⟨⟨Z679,Z4116,Z679,Z679⟩,Z1358,(R Z2376 u112 112),Z3512⟩⟩,⟨⟨⟨Z155,Z3791,Z155,Z155⟩,Z875,Z1712,(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨(R u1 Z392 1),Z3940,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1027,(R u37 (R u7 Z1971 7) 37),(R u57 Z3014 57)⟩,⟨⟨Z529,Z4026,Z529,Z529⟩,Z1196,(R u124 (R u100 Z2257 100) 124),Z3325⟩,⟨⟨(R u7 Z719 7),(R Z4161 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1468 u30 30),(R u48 Z2450 48),Z3570⟩⟩,⟨⟨⟨Z264,Z3839,Z264,Z264⟩,Z904,(R u100 Z1853 100),Z2788⟩,⟨⟨Z443,Z3961,Z443,Z443⟩,(R Z1075 u69 69),(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨⟨(R Z572 u28 28),Z4051,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1235,(R u101 Z2307 101),Z3382⟩,⟨Z759,Z1564,(R u50 Z2553 50),Z3617⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
