import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 1908903) (lf 117661971955796) (lf 1908903) (lf 1908903)) (lf 1925325) (lf 7449960547)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (lf 16174686383) (lf 1744981) (lf 62129856716849)) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (lf 1024059) (lf 119860996178076) (lf 1720444884832075870)) (node (node (lf 35736342749209) (lf 126456320278586) (lf 35736342749209) (lf 35736342749209)) (lf 811075) (lf 13134550210374361710628) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 139653010145376) (lf 129205167022243) (lf 129205167022243)) (lf 15906480325) (lf 62129722662957)) (node (node (lf 11879456905) (lf 3441023) (lf 11879456905) (lf 11879456905)) (lf 417811) (lf 122610110882003) (lf 1007715)) (node (node (lf 10268893333) (lf 117658213859356) (lf 10268893333) (lf 10268893333)) (lf 69823350956091) (lf 140202699612375) (lf 141304358904033)) (node (node (lf 88521223381137) (lf 136352327729216) (lf 88521223381137) (lf 88521223381137)) (lf 117111747322053) (lf 13208364209916567371846) (lf 3178801))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (lf 1062946280693907620) (lf 62128917192781) (lf 1080994218402152652)) (node (node (lf 1677893651) (lf 1597447) (lf 1677893651) (lf 1677893651)) (lf 34638307680295) (lf 136903762043081) (lf 16712130775)) (node (node (lf 88521223397517) (lf 116559775957036) (lf 88521223397517) (lf 88521223397517)) (lf 106115691405495) (lf 15101321377) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 15436636262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 98530627489893313900199942) (lf 66527500755045) (lf 3244349))) (node (node (node (lf 9887652997286160605188) (lf 3309935) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 16040452267) (lf 8265082710607389065360) (lf 110621361578709332567638062)) (node (node (lf 117108257235077) (lf 16107233392) (lf 117108257235077) (lf 117108257235077)) (lf 2039961) (lf 6376087635) (lf 17249018073)) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (lf 9371806279240076607646) (lf 15772459235) (lf 3211535)) (node (node (lf 125905692565637) (lf 14227767375) (lf 125905692565637) (lf 125905692565637)) (lf 119311039013061) (lf 136904835915977) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 1335429) (lf 1335429)) (node (lf 1908913) (lf 131955623329876) (lf 1908913) (lf 1908913)) (lf 1925315) (lf 15906726059)) (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (lf 16174686381) (lf 1531270608053633044) (lf 13577312605488510795824)) (node (node (lf 118209782210711) (lf 136349643374616) (lf 118209782210711) (lf 118209782210711)) (lf 532509) (lf 69825498701915) (lf 141304358887647)) (node (node (lf 53328528777241) (lf 139650460008506) (lf 53328528777241) (lf 53328528777241)) (lf 1859779) (lf 1062977070778040516) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3244383) (lf 10000375941) (lf 10000375941)) (node (lf 7315234859) (lf 139653278580836) (lf 7315234859) (lf 7315234859)) (lf 15906480269) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 10200743943) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959840803) (lf 8191327264458147414166) (lf 811059)) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (lf 69823350956079) (lf 9371954918371161129118) (lf 141303956250817)) (node (node (lf 123705863938193) (lf 13423370312) (lf 123705863938193) (lf 123705863938193)) (lf 117111478853765) (lf 131407143526567) (lf 3391797))) (node (node (node (lf 40133852209157) (lf 3539301) (lf 40133852209157) (lf 40133852209157)) (lf 1062946280693858444) (lf 62128917192721) (lf 1080994217999302828)) (node (node (lf 46731190542357) (lf 1695751) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973036711974) (lf 136903762026697) (lf 17114783927)) (node (node (lf 10537361549) (lf 126455380754476) (lf 10537361549) (lf 10537361549)) (lf 106115691372719) (lf 15101272225) (lf 3326211)) (node (node (lf 6778298403) (lf 16644595832) (lf 6778298403) (lf 6778298403)) (lf 7896134315035445444742) (lf 66527500755017) (lf 3244351))) (node (node (node (lf 95118293049477) (lf 3441009) (lf 95118293049477) (lf 95118293049477)) (lf 8781505959783715651750) (lf 6107603027) (lf 140203907735783)) (node (node (lf 954848892909928580) (lf 1106044) (lf 954848892909928580) (lf 954848892909928580)) (lf 105015911211163) (lf 1794203) (lf 8389615707)) (node (node (lf 10805829787) (lf 136351656640566) (lf 10805829787) (lf 10805829787)) (lf 4362477601) (lf 15772442787) (lf 3326223)) (node (node (lf 56628540203047) (lf 15034081376) (lf 56628540203047) (lf 56628540203047)) (lf 8560226109437932765320) (lf 132506789388489) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318609451) (lf 125358687682646) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5436448837) (lf 1941613)) (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (lf 12953460881) (lf 972894631594852500) (lf 132507192107185)) (node (node (lf 18143619768341) (lf 102265050841116) (lf 18143619768341) (lf 18143619768341)) (lf 8389140509) (lf 69825364451415) (lf 1153061708850118878)) (node (node (lf 53330676293649) (lf 12885549120) (lf 53330676293649) (lf 53330676293649)) (lf 55531042054213) (lf 1062975421309026468) (lf 3391779))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 7315234853) (lf 136355548954736) (lf 7315234853) (lf 7315234853)) (lf 778319) (lf 110016824881924623630434348)) (node (node (lf 5570207763) (lf 11543085063) (lf 5570207763) (lf 5570207763)) (lf 12550824099) (lf 9076798001593970114710) (lf 2023635)) (node (node (lf 102814874558611) (lf 100067101294636) (lf 102814874558611) (lf 102814874558611)) (lf 69823216705591) (lf 193520556818512) (lf 1157564758855909568)) (node (node (lf 123708011454609) (lf 14227767363) (lf 123708011454609) (lf 123708011454609)) (lf 125907840311429) (lf 9076870068535266394310) (lf 3359031))) (node (node (node (lf 9731907717) (lf 3457383) (lf 9731907717) (lf 9731907717)) (lf 7449485359) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 46731190509573) (lf 14228185172) (lf 46731190509573) (lf 46731190509573)) (lf 9076653868811560468630) (lf 123709622395033) (lf 9372063017957162926262)) (node (node (lf 720662262378037388) (lf 139649520484396) (lf 720662262378037388) (lf 720662262378037388)) (lf 140200686117023) (lf 1859683) (lf 3514795)) (node (node (lf 6778298373) (lf 13422420040) (lf 6778298373) (lf 6778298373)) (lf 44535120453701) (lf 66528037642313) (lf 3375425))) (node (node (node (lf 647185) (lf 3539313) (lf 647185) (lf 647185)) (lf 62125695672337) (lf 6107586579) (lf 131407411994799)) (node (node (lf 30238650343447) (lf 100065759117336) (lf 30238650343447) (lf 30238650343447)) (lf 104466155389082) (lf 14698586269) (lf 8523833403)) (node (node (lf 12819095707) (lf 13087752250) (lf 12819095707) (lf 12819095707)) (lf 17248559295) (lf 59930162520101) (lf 3211543)) (node (node (lf 15503515811) (lf 16107044943) (lf 15503515811) (lf 15503515811)) (lf 647245) (lf 15638241481) (lf 3490121)))) (node (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 126458870415456) (lf 102815948431523) (lf 102815948431523)) (lf 14027432133) (lf 68726792478821)) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (lf 1466419) (lf 1540282755446358086) (lf 8892402629997261095088)) (node (node (lf 1261025489527685140) (lf 109961632350236) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8388976669) (lf 140202833862875) (lf 1148553160883421374)) (node (node (lf 106113677910173) (lf 123158187999296) (lf 106113677910173) (lf 106113677910173)) (lf 55531042021381) (lf 57731273252903) (lf 3227943))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 130303739125925) (lf 139654620758136) (lf 130303739125925) (lf 130303739125925)) (lf 1827023) (lf 132507057823949)) (node (node (lf 10403111059) (lf 12482723847) (lf 10403111059) (lf 10403111059)) (lf 417813) (lf 119311441764505) (lf 1728691)) (node (node (lf 120409073868947) (lf 13087637548) (lf 120409073868947) (lf 120409073868947)) (lf 69823216672799) (lf 193520556703776) (lf 3162371)) (node (node (lf 6644097059) (lf 15033983072) (lf 6644097059) (lf 6644097059)) (lf 8412634141899923931268) (lf 9076870068535266164902) (lf 3506487))) (node (node (node (lf 10268844169) (lf 3309933) (lf 10268844169) (lf 10268844169)) (lf 7449600047) (lf 123709085524113) (lf 61030076833839)) (node (node (lf 117108257235091) (lf 15301640199) (lf 117108257235091) (lf 117108257235091)) (lf 2039991) (lf 9150562459341049888920) (lf 3080313)) (node (node (lf 6375612447) (lf 13087719478) (lf 6375612447) (lf 6375612447)) (lf 140200551866543) (lf 7181492323) (lf 3211529)) (node (node (lf 125905692565667) (lf 125357748158536) (lf 125905692565667) (lf 125905692565667)) (lf 12101532526851584983048) (lf 15638257893) (lf 3522881))) (node (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (lf 11879702701) (lf 14295916691) (lf 9372026984762365821102)) (node (node (lf 47832447049751) (lf 13087473688) (lf 47832447049751) (lf 47832447049751)) (lf 4362559533) (lf 14295867549) (lf 69827243663455)) (node (node (lf 14966841503) (lf 116560715481146) (lf 14966841503) (lf 14966841503)) (lf 1597507) (lf 57731139018789) (lf 3408153)) (node (node (lf 1368229) (lf 1015887) (lf 1368229) (lf 1368229)) (lf 12175328519692063703106) (lf 16712016073) (lf 3260747))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342673) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351817) (lf 123159530176596) (lf 1351817) (lf 1351817)) (lf 1794255) (lf 109412288176133265261609002)) (node (node (lf 1433735) (lf 3473785) (lf 1433735) (lf 1433735)) (lf 132504104607919) (lf 46734814781461) (lf 62129722499121)) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (lf 8389091373) (lf 123159531061404) (lf 1720444884832075838)) (node (node (lf 53328528793625) (lf 131953878499386) (lf 53328528793625) (lf 53328528793625)) (lf 1614019) (lf 13134568226422339960868) (lf 3195163))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981860438178) (lf 131956697071716) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13758931085) (lf 68727060930637)) (node (node (lf 14026940553) (lf 3473791) (lf 14026940553) (lf 14026940553)) (lf 3959873587) (lf 122610110881991) (lf 1007699)) (node (node (lf 14563877013) (lf 123155772080156) (lf 14563877013) (lf 14563877013)) (lf 35738356211759) (lf 140202699612319) (lf 141304358904001)) (node (node (lf 106113677893785) (lf 12885917760) (lf 106113677893785) (lf 106113677893785)) (lf 125907840344261) (lf 13208364209916567371814) (lf 3309873))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (lf 8707655931444491223180) (lf 53331750395921) (lf 1080994218402152620)) (node (node (lf 46730922074131) (lf 1105987) (lf 46730922074131) (lf 46730922074131)) (lf 34638307680279) (lf 119311441666201) (lf 16712130743)) (node (node (lf 10805813403) (lf 117659287601196) (lf 10805813403) (lf 10805813403)) (lf 106115691405487) (lf 141302345490641) (lf 3260675)) (node (node (lf 1351717) (lf 16107044931) (lf 1351717) (lf 1351717)) (lf 98531217785703672605851654) (lf 57731273498697) (lf 3309885))) (node (node (node (lf 95117487743109) (lf 3342703) (lf 95117487743109) (lf 95117487743109)) (lf 12819226791) (lf 8855446076609906966672) (lf 132507192090855)) (node (node (lf 117108525670533) (lf 16643981319) (lf 117108525670533) (lf 117108525670533)) (lf 136352328237208) (lf 12765696389844703002650) (lf 1153058410315186392)) (node (node (lf 6375596055) (lf 123157516910646) (lf 6375596055) (lf 6375596055)) (lf 1581121) (lf 15369789603) (lf 3244303)) (node (node (lf 1368103) (lf 14228774996) (lf 1368103) (lf 1368103)) (lf 114912455598217) (lf 16712016103) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 1908873) (lf 136353669906516) (lf 1908873) (lf 1908873)) (lf 1925339) (lf 16040943787)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 1531270608053633044) (lf 13577312605488242360368)) (node (node (lf 6715326495144419672198) (lf 10201563160) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1024065) (lf 69825498701911) (lf 141304358756543)) (node (node (lf 35736342700049) (lf 12885450816) (lf 35736342700049) (lf 35736342700049)) (lf 1613893) (lf 1062977070778040484) (lf 3178785))) (node (node (node (lf 11074117765) (lf 3277151) (lf 11074117765) (lf 11074117765)) (node (lf 3288703013) (lf 136354877866086) (lf 3288703013) (lf 3288703013)) (lf 1695823) (lf 68726792429613)) (node (node (lf 1204243) (lf 10201653272) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 9076798002144061571222) (lf 679987)) (node (node (lf 10404224882845128286226) (lf 136349911810076) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823350956063) (lf 9371950412022486253726) (lf 141303956119745)) (node (node (lf 123708011454621) (lf 1695811) (lf 123708011454621) (lf 123708011454621)) (lf 125907571875973) (lf 135805726941383) (lf 3424565))) (node (node (node (lf 40133852274697) (lf 3359079) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 1677893637) (lf 1105999) (lf 1677893637) (lf 1677893637)) (lf 1396149973036711958) (lf 119311307448473) (lf 16577781975)) (node (node (lf 10805813397) (lf 131952938975276) (lf 10805813397) (lf 10805813397)) (lf 106115691372703) (lf 17248821457) (lf 3350935)) (node (node (lf 3020201989) (lf 1015875) (lf 3020201989) (lf 3020201989)) (lf 8486430125394151096454) (lf 66528037642341) (lf 3277119))) (node (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 5704933395) (lf 132507192058031)) (node (node (lf 1237015) (lf 17046757502) (lf 1237015) (lf 1237015)) (lf 102816351084699) (lf 14967070875) (lf 8389615675)) (node (node (lf 12819112095) (lf 12214829110) (lf 12819112095) (lf 12819112095)) (lf 1441187619047604256) (lf 8634112179769926238370) (lf 3440913)) (node (node (lf 10846928735012479320070) (lf 15301640271) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8560262138234951729288) (lf 16175145189) (lf 3375433)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 131955757547606) (lf 96218878664867) (lf 96218878664867)) (lf 7315529805) (lf 62129722712165)) (node (node (lf 5435957257) (lf 3441021) (lf 5435957257) (lf 5435957257)) (lf 16174817457) (lf 1761367) (lf 141303419347153)) (node (node (lf 18143619768329) (lf 105563585773596) (lf 18143619768329) (lf 18143619768329)) (lf 368669) (lf 105784551419033653416149022) (lf 1153061708850118846)) (node (node (lf 87045020344130017658339344) (lf 13893107776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 46734143692805) (lf 1062977070777794724) (lf 3457315))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 16107143280) (lf 97318390292645) (lf 97318390292645)) (lf 909391) (lf 132507057873125)) (node (node (lf 5570224147) (lf 11543830572) (lf 5570224147) (lf 5570224147)) (lf 12550824083) (lf 123709622509781) (lf 2023603)) (node (node (lf 120409073885339) (lf 102266124582956) (lf 120409073885339) (lf 120409073885339)) (lf 69823216705583) (lf 1585320401457250336) (lf 1157564758855778496)) (node (node (lf 8264866511433774596240) (lf 14228676692) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125908377182341) (lf 9076870068535266394278) (lf 3408183))) (node (node (node (lf 10268778629) (lf 3506535) (lf 10268778629) (lf 10268778629)) (lf 4228243499) (lf 123709085556881) (lf 62129856897071)) (node (node (lf 5704491029) (lf 14362001415) (lf 5704491029) (lf 5704491029)) (lf 1581239) (lf 9150593986187843240136) (lf 2039929)) (node (node (lf 1302559) (lf 102266795671606) (lf 1302559) (lf 1302559)) (lf 105015911309487) (lf 6913040483) (lf 3547567)) (node (node (lf 10773348923200854310916) (lf 13893173320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 40136939708425) (lf 132506789404901) (lf 3408193))) (node (node (node (lf 647199) (lf 3359091) (lf 647199) (lf 647199)) (lf 62126769446929) (lf 102157552558725185994768402) (lf 140203773485231)) (node (node (lf 47830836387863) (lf 102264782405656) (lf 47830836387863) (lf 47830836387863)) (lf 102816283967642) (lf 15101239501) (lf 8389615725)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (lf 12953460897) (lf 55531981545509) (lf 3227927)) (node (node (lf 15503581351) (lf 16107823216) (lf 15503581351) (lf 15503581351)) (lf 745549) (lf 136905372803273) (lf 3162443)))) (node (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 131956428636256) (lf 129205167038635) (lf 129205167038635)) (lf 1712333) (lf 59930565189677)) (node (node (lf 82209907429036952849055752) (lf 3359103) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 450611) (lf 1540282755446358038) (lf 9445818464107209818288)) (node (node (lf 1261021641035644936) (lf 10469629980) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11658900736126495326236) (lf 140202833862871) (lf 141304358969585)) (node (node (lf 123705863954589) (lf 125357211287616) (lf 123705863954589) (lf 123705863954589)) (lf 97926090784102505085681668) (lf 61029808365639) (lf 3309863))) (node (node (node (lf 319495) (lf 3539297) (lf 319495) (lf 319495)) (node (lf 130303739125901) (lf 17046683772) (lf 130303739125901) (lf 130303739125901)) (lf 1958095) (lf 132507057823917)) (node (node (lf 12013723795) (lf 12483354682) (lf 12013723795) (lf 12013723795)) (lf 303125) (lf 123709622509769) (lf 135255098540210)) (node (node (lf 981871590655615122) (lf 109962706092076) (lf 981871590655615122) (lf 981871590655615122)) (lf 96111964126363120197550110) (lf 15101321433) (lf 3187075)) (node (node (lf 87650737709102135901454371) (lf 15301640259) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8412670172895966150788) (lf 9076870067985174806694) (lf 3522871))) (node (node (node (lf 13490069641) (lf 3211631) (lf 13490069641) (lf 13490069641)) (lf 12819243183) (lf 132505178546321) (lf 69826438324271)) (node (node (lf 117108525670547) (lf 15301927012) (lf 117108525670547) (lf 117108525670547)) (lf 1581209) (lf 9150593986187843141784) (lf 25233924200)) (node (node (lf 2080595991) (lf 109963377180726) (lf 2080595991) (lf 2080595991)) (lf 140200551866527) (lf 6913024035) (lf 3326217)) (node (node (lf 11611185285) (lf 131954818023496) (lf 11611185285) (lf 11611185285)) (lf 12101532530700077023240) (lf 136905372803303) (lf 3547567))) (node (node (node (lf 1302673) (lf 3375481) (lf 1302673) (lf 1302673)) (lf 106114751783085) (lf 14698602707) (lf 9372022478413690945710)) (node (node (lf 84023517438318590189256710) (lf 109961363914776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8389140539) (lf 123159933780172) (lf 69827243663423)) (node (node (lf 8191210140627843104918) (lf 117660227125306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 565315) (lf 59930162274341) (lf 3424537)) (node (node (lf 11208532105) (lf 1695868) (lf 11208532105) (lf 11208532105)) (lf 1695949) (lf 9150666052579048063176) (lf 3293515))))) (node (node (node (node (node (lf 1106053) (lf 3227987) (lf 1106053) (lf 1106053)) (node (lf 1908901) (lf 125358553464916) (lf 1908901) (lf 1908901)) (lf 1925327) (lf 16040960235)) (node (node (lf 1433759) (lf 3506553) (lf 1433759) (lf 1433759)) (lf 12953460909) (lf 186922681647172) (lf 13577312605488510992464)) (node (node (lf 118208171532435) (lf 126454038577176) (lf 118208171532435) (lf 118208171532435)) (lf 8389091357) (lf 1826911) (lf 1720444884831944766)) (node (node (lf 53330676293663) (lf 136351925076026) (lf 53330676293663) (lf 53330676293663)) (lf 1630403) (lf 130307497681093) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 1053944579064422562) (lf 136354743648356) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1941709) (lf 68727060930605)) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (lf 3691405347) (lf 135804653084887) (lf 1007667)) (node (node (lf 14563942553) (lf 125354795368476) (lf 14563942553) (lf 14563942553)) (lf 35738356211743) (lf 140202699579551) (lf 141304358772929)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 112713432342661) (lf 13208337187768711561254) (lf 3326257))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (lf 1062946280693907596) (lf 62128917192777) (lf 1080994218401956012)) (node (node (lf 5704425491) (lf 1597575) (lf 5704425491) (lf 5704425491)) (lf 30239992635415) (lf 123709622493385) (lf 17114783975)) (node (node (lf 86322065875085) (lf 123156845821996) (lf 86322065875085) (lf 86322065875085)) (lf 106115691405471) (lf 15101272273) (lf 3285391)) (node (node (lf 3020202019) (lf 16107724912) (lf 3020202019) (lf 3020202019)) (lf 98531217821735768159698950) (lf 66528037642343) (lf 3326269))) (node (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 1728595) (lf 140203907735787)) (node (node (lf 702645114753925252) (lf 16644104312) (lf 702645114753925252) (lf 702645114753925252)) (lf 1531963) (lf 1827035) (lf 8523849851)) (node (node (lf 6375858207) (lf 125356540198966) (lf 6375858207) (lf 6375858207)) (lf 4362592305) (lf 15772475619) (lf 3260687)) (node (node (lf 30239724199971) (lf 14362001487) (lf 30239724199971) (lf 30239724199971)) (lf 8560262142083443769540) (lf 15638257865) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 1044931881714614408) (lf 14228095060) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1053962173398220994) (lf 15772442795)) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (lf 132504104607917) (lf 186922681532436) (lf 13577312604388730732592)) (node (node (lf 7896026202252887867526) (lf 94568469331996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4362444829) (lf 53332690001951) (lf 140204310257855)) (node (node (lf 53328528744465) (lf 13087801408) (lf 53328528744465) (lf 53328528744465)) (lf 46734412161093) (lf 8707908163813707907236) (lf 3277089))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 7315267629) (lf 15436054630) (lf 7315267629) (lf 7315267629)) (lf 663631) (lf 59930162339885)) (node (node (lf 1543675923) (lf 10469212167) (lf 1543675923) (lf 1543675923)) (lf 12282388643) (lf 9076770979996205891734) (lf 1666398938913718322)) (node (node (lf 10404369013426501156891) (lf 10469998620) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638576148527) (lf 1843297) (lf 141303419248833)) (node (node (lf 123705863905425) (lf 1597519) (lf 123705863905425) (lf 123705863905425)) (lf 125908377247941) (lf 135805726941351) (lf 3506485))) (node (node (node (lf 9740205138888510980100) (lf 3408231) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3288719399) (lf 101553901283135817486237712) (lf 62129856929895)) (node (node (lf 46730922074117) (lf 1695879) (lf 46730922074117) (lf 46730922074117)) (lf 1396146124410372118) (lf 136903762026649) (lf 16577781943)) (node (node (lf 10805813389) (lf 136350985551916) (lf 10805813389) (lf 10805813389)) (lf 140200686117047) (lf 141302345441441) (lf 3416479)) (node (node (lf 6778363941) (lf 1597564) (lf 6778363941) (lf 6778363941)) (lf 8486466157489704943750) (lf 62129454227529) (lf 3326271))) (node (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688749) (lf 6107619411) (lf 140203907735727)) (node (node (lf 17044108140563) (lf 85772107743256) (lf 17044108140563) (lf 17044108140563)) (lf 104466155454634) (lf 15101288661) (lf 8523833451)) (node (node (lf 14966595743) (lf 105565599039546) (lf 14966595743) (lf 14966595743)) (lf 12953575601) (lf 1876069) (lf 3358995)) (node (node (lf 10847144907794593103878) (lf 15302516836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8560262142083443769480) (lf 136904835899593) (lf 3424585)))) (node (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 136353804124246) (lf 102816082665643) (lf 102816082665643)) (lf 7315497029) (lf 68727060930667)) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (lf 16174686353) (lf 47834326425623) (lf 9445818464107210014928)) (node (node (lf 18143619751945) (lf 10469531676) (lf 18143619751945) (lf 18143619751945)) (lf 1024045) (lf 105785658223678075989245982) (lf 1153061708849987774)) (node (node (lf 87046201075363972919820304) (lf 116561118134336) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55530236715013) (lf 1892455) (lf 3178789))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 139654083887216) (lf 97318390292621) (lf 97318390292621)) (lf 1712335) (lf 132507057873069)) (node (node (lf 82814444134824463330082835) (lf 12214255623) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837769598262853778) (lf 119311441764553) (lf 1859795)) (node (node (lf 102815008776339) (lf 105564659515436) (lf 102815008776339) (lf 102815008776339)) (lf 69823216705567) (lf 193520556818464) (lf 1157564758318907584)) (node (node (lf 1335331) (lf 14362001475) (lf 1335331) (lf 1335331)) (lf 8412670172896167502018) (lf 8781695141208057757862) (lf 3424567))) (node (node (node (lf 110511187370117) (lf 3359083) (lf 110511187370117) (lf 110511187370117)) (lf 4228243495) (lf 132505178579089) (lf 69826572574767)) (node (node (lf 5704425477) (lf 14362402902) (lf 5704425477) (lf 5704425477)) (lf 16711688375) (lf 8265118743802991411352) (lf 25233924200)) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (lf 105015911309471) (lf 7181475939) (lf 3383707)) (node (node (lf 11611185315) (lf 116561655005256) (lf 11611185315) (lf 11611185315)) (lf 44535120437257) (lf 136904835916005) (lf 3440961))) (node (node (node (lf 647215) (lf 3391859) (lf 647215) (lf 647215)) (lf 11215908654132681342992) (lf 14430150867) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 105563317338136) (lf 47832447000599) (lf 47832447000599)) (lf 855786745484361882) (lf 15101239453) (lf 208915598884972)) (node (node (lf 12819095703) (lf 12482895930) (lf 12819095703) (lf 12819095703)) (lf 17248559265) (lf 59930430971973) (lf 3277079)) (node (node (lf 15503646887) (lf 16643981391) (lf 15503646887) (lf 15503646887)) (lf 745551) (lf 16712081641) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649251) (lf 136354475212896) (lf 102816082649251) (lf 102816082649251)) (lf 15906513101) (lf 68727060930661)) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (lf 483379) (lf 1540278906820018198) (lf 9445818464106941382832)) (node (node (lf 1261025489527685128) (lf 13892812828) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1564735) (lf 123710025162911) (lf 141304358969569)) (node (node (lf 123705863954585) (lf 126456722931776) (lf 123705863954585) (lf 123705863954585)) (lf 97926681079912863791333380) (lf 61029808365607) (lf 3326247))) (node (node (node (lf 581639) (lf 3342691) (lf 581639) (lf 581639)) (lf 130303739076749) (lf 1712209) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 12885426183) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 169328146415636) (lf 136904298930391) (lf 17114800375)) (node (node (lf 1286173) (lf 11543371820) (lf 1286173) (lf 1286173)) (lf 96114251527134608856825886) (lf 15101321425) (lf 3195139)) (node (node (lf 11476967587) (lf 15302418532) (lf 11476967587) (lf 11476967587)) (lf 1630279) (lf 1908841) (lf 3178813))) (node (node (node (lf 13490135177) (lf 3244399) (lf 13490135177) (lf 13490135177)) (lf 11745452199) (lf 132506252353681) (lf 69826438291503)) (node (node (lf 86321931657349) (lf 15436144742) (lf 86321931657349) (lf 86321931657349)) (lf 2040001) (lf 9150593986187708924056) (lf 25233924200)) (node (node (lf 4228112411) (lf 13893025846) (lf 4228112411) (lf 4228112411)) (lf 7084410014100092207262) (lf 106993846205060452603936802) (lf 3293453)) (node (node (lf 15369347237) (lf 136352864600136) (lf 15369347237) (lf 15369347237)) (lf 12101532530700077006856) (lf 132506789404873) (lf 3178821))) (node (node (node (lf 1433745) (lf 3408249) (lf 1433745) (lf 1433745)) (lf 132503030849709) (lf 14430134419) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 10201194520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 483373) (lf 123159933780124) (lf 69827243532351)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (lf 581699) (lf 13134568226422340206660) (lf 3473689)) (node (node (lf 1450151) (lf 17046683727) (lf 1450151) (lf 1450151)) (lf 1679555) (lf 1925227) (lf 3342667))))) (node (node (node (node (node (lf 1204357) (lf 3277139) (lf 1204357) (lf 1204357)) (node (lf 1450121) (lf 126458065109076) (lf 1450121) (lf 1450121)) (lf 1794243) (lf 15906726115)) (node (node (lf 1695903) (lf 3539321) (lf 1695903) (lf 1695903)) (lf 11879686289) (lf 186922681647124) (lf 13577312605488510992432)) (node (node (lf 118209782145171) (lf 131951596797976) (lf 118209782145171) (lf 118209782145171)) (lf 532525) (lf 53332690034775) (lf 1720444884026638398)) (node (node (lf 18143888220177) (lf 12483264570) (lf 18143888220177) (lf 18143888220177)) (lf 1728707) (lf 130307766132933) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 15301836900) (lf 1417261) (lf 1417261)) (lf 1679501) (lf 62129722466349)) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (lf 3691405331) (lf 9076798002144061571270) (lf 811091)) (node (node (lf 7969714099905612644488) (lf 126454307012636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823350956087) (lf 8265145767599913156766) (lf 141303956250849)) (node (node (lf 106113677893777) (lf 13422362691) (lf 106113677893777) (lf 106113677893777)) (lf 125908377215173) (lf 131407143526599) (lf 3375413))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 1062944631225090188) (lf 53331750363153) (lf 1067481769849749676)) (node (node (lf 1946361877) (lf 13422878792) (lf 1946361877) (lf 1946361877)) (lf 34638307581975) (lf 136904298930389) (lf 17114783959)) (node (node (lf 10537361557) (lf 125355869110316) (lf 10537361557) (lf 10537361557)) (lf 140200686117051) (lf 17248821465) (lf 3293443)) (node (node (lf 55528357404707) (lf 16643981379) (lf 55528357404707) (lf 55528357404707)) (lf 127008023060679) (lf 62129454243913) (lf 3211583))) (node (node (node (lf 112711552868493) (lf 3408241) (lf 112711552868493) (lf 112711552868493)) (lf 16040583343) (lf 5839167571) (lf 132507192090799)) (node (node (lf 954846693886673028) (lf 1015815) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228341803) (lf 1794259) (lf 8389615723)) (node (node (lf 86441664369572614550798358) (lf 131953610063926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362592289) (lf 15504007331) (lf 3293455)) (node (node (lf 56628540137507) (lf 14362992726) (lf 56628540137507) (lf 56628540137507)) (lf 7969930299079227113608) (lf 136905372803301) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (lf 1679437) (lf 1071986469458690218)) (node (node (lf 2214731785) (lf 3391869) (lf 2214731785) (lf 2214731785)) (lf 132503030833297) (lf 14295916741) (lf 132507192107241)) (node (node (lf 1253401) (lf 100066027552796) (lf 1253401) (lf 1253401)) (lf 8389140525) (lf 69825498701855) (lf 140203773386943)) (node (node (lf 53330676293657) (lf 109964048269376) (lf 53330676293657) (lf 53330676293657)) (lf 55530505183301) (lf 1044961022799544484) (lf 3359011))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (node (lf 3020201997) (lf 139653412798566) (lf 3020201997) (lf 3020201997)) (lf 647239) (lf 110016382146554406048989228)) (node (node (lf 1812111379) (lf 10470088732) (lf 1812111379) (lf 1812111379)) (lf 12282388627) (lf 9076798002144061472918) (lf 2023651)) (node (node (lf 102815008792731) (lf 139648446742556) (lf 102815008792731) (lf 102815008792731)) (lf 34638576148511) (lf 53332689952801) (lf 1157564758855909600)) (node (node (lf 123708011454617) (lf 1695939) (lf 123708011454617) (lf 123708011454617)) (lf 117111747289221) (lf 131407143297191) (lf 3522869))) (node (node (node (lf 84122371432581) (lf 3424615) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 132505178579145) (lf 69826572574827)) (node (node (lf 5704458261) (lf 14227767303) (lf 5704458261) (lf 5704458261)) (lf 1396149973036613654) (lf 136904298930377) (lf 16577650871)) (node (node (lf 10537312397) (lf 11543740460) (lf 10537312397) (lf 10537312397)) (lf 140200686117039) (lf 9445746397715736690848) (lf 3449251)) (node (node (lf 55528357404677) (lf 17047249022) (lf 55528357404677) (lf 55528357404677)) (lf 1646665) (lf 66527500738633) (lf 3350935))) (node (node (node (lf 918820095555379332) (lf 3506545) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446959) (lf 5839151123) (lf 140203773485287)) (node (node (lf 30238247673875) (lf 94568200896536) (lf 30238247673875) (lf 30238247673875)) (lf 104466155454618) (lf 15101288605) (lf 8523833435)) (node (node (lf 10671579287) (lf 12482797626) (lf 10671579287) (lf 10671579287)) (lf 12953575585) (lf 59930162520133) (lf 3473683)) (node (node (lf 11745419427) (lf 15436734566) (lf 11745419427) (lf 11745419427)) (lf 8560262142083443753096) (lf 16712016101) (lf 3457353)))) (node (node (node (node (lf 873787397950718084) (lf 3359063) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361732267) (lf 14362312790) (lf 129204361732267) (lf 129204361732267)) (lf 12249124497688531337228) (lf 62129722712109)) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (lf 132504104607889) (lf 52232641372183) (lf 9445818464107210014896)) (node (node (lf 10330320810210796666888) (lf 13087506460) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1024029) (lf 123710025195735) (lf 1153061708313116862)) (node (node (lf 88521357631641) (lf 117660629778496) (lf 88521357631641) (lf 88521357631641)) (lf 55531042086981) (lf 61029942616135) (lf 3211559))) (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 16644014200) (lf 130304007577771) (lf 130304007577771)) (lf 1695943) (lf 130307900350637)) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (lf 417829) (lf 136903762043093) (lf 1859763)) (node (node (lf 120409073901723) (lf 11543273516) (lf 120409073901723) (lf 120409073901723)) (lf 69823216672815) (lf 1585320401457250336) (lf 1157561459784024256)) (node (node (lf 2617548835) (lf 14362894422) (lf 2617548835) (lf 2617548835)) (lf 7822338331541218279556) (lf 9076843046387410583718) (lf 3473719))) (node (node (node (lf 13490004101) (lf 3244397) (lf 13490004101) (lf 13490004101)) (lf 7449468967) (lf 132506252353737) (lf 69826438324327)) (node (node (lf 86321931657363) (lf 15033491552) (lf 86321931657363) (lf 86321931657363)) (lf 1499289) (lf 9150593986187843240088) (lf 25233924200)) (node (node (lf 4228128799) (lf 12214362166) (lf 4228128799) (lf 4228128799)) (lf 140200551866551) (lf 6778806307) (lf 3178761)) (node (node (lf 15369281699) (lf 117661166649416) (lf 15369281699) (lf 15369281699)) (lf 12101532530700077023300) (lf 128108608659657) (lf 3506497))) (node (node (node (lf 9961593105864873607174) (lf 3539315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11216124826914795126800) (lf 14698586323) (lf 8855513644349823500462)) (node (node (lf 47832446984211) (lf 10201096216) (lf 47832446984211) (lf 47832446984211)) (lf 532539) (lf 15101173917) (lf 2089087)) (node (node (lf 14966579351) (lf 13893058618) (lf 14966579351) (lf 14966579351)) (lf 1153027620231053472) (lf 59930430971941) (lf 3375385)) (node (node (lf 8486322024707295297670) (lf 16644694136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 876623) (lf 16175145161) (lf 3244363)))) (node (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 129205167055019) (lf 15033401440) (lf 129205167055019) (lf 129205167055019)) (lf 1679557) (lf 62129722662989)) (node (node (lf 14026940557) (lf 3408255) (lf 14026940557) (lf 14026940557)) (lf 417827) (lf 1540282755446259734) (lf 9445818463007429755056)) (node (node (lf 1261025489527668744) (lf 116558702215196) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738356244535) (lf 140202833862815) (lf 141304358969537)) (node (node (lf 123708011454623) (lf 131954281152576) (lf 123708011454623) (lf 123708011454623)) (lf 97926681115943859833552900) (lf 61029808136231) (lf 3195179))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (lf 792728653582860428) (lf 53331750395977) (lf 130307497500845)) (node (node (lf 1220629) (lf 12886007872) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 123709622509721) (lf 16712130791)) (node (node (lf 18143888236565) (lf 13892943916) (lf 18143888236565) (lf 18143888236565)) (lf 96114251522628260181950494) (lf 17248821471) (lf 3227907)) (node (node (lf 11476983971) (lf 15435874371) (lf 11476983971) (lf 11476983971)) (lf 56630687899719) (lf 62129454243941) (lf 3195197))) (node (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 8855446076609906966728) (lf 110620845065368920025317422)) (node (node (lf 117108525703317) (lf 16107044871) (lf 117108525703317) (lf 117108525703317)) (lf 16711688345) (lf 1794139) (lf 16712130777)) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (lf 9371810785588483047582) (lf 15504023779) (lf 3162383)) (node (node (lf 15369281669) (lf 13422788680) (lf 15369281669) (lf 15369281669)) (lf 110514274869385) (lf 16175145191) (lf 3195205))) (node (node (node (lf 1695889) (lf 3424633) (lf 1695889) (lf 1695889)) (lf 12953460911) (lf 14698569875) (lf 62129856946257)) (node (node (lf 87421443301523) (lf 13892780056) (lf 87421443301523) (lf 87421443301523)) (lf 483357) (lf 123159933714588) (lf 69826438225983)) (node (node (lf 18144022470681) (lf 125356808634426) (lf 18144022470681) (lf 18144022470681)) (lf 680003) (lf 13134568226422340206628) (lf 3490073)) (node (node (lf 1368201) (lf 17047347326) (lf 1368201) (lf 1368201)) (lf 1794253) (lf 7449976939) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ffe18e82c897fb09343434bfb85c223d25fcc0cf01a6064a5fbc87f110221a25fac68d088a10445bc4b99901a210444784870dea0aec5cc4add95ba121240dc5350e9f1d3c40d4bf382a2139c21384fa97e312dc2554abb957601da5f7c7fd07f12a56067811f152a1ea25f6c29b05992fae22383da97d31d344474be7979628ea5f2c4450dba2be657c887e97c7033c08f4be181ba035c00b455b80ba0faa1c9c5c70726156c2d285a103ce193452e455b8ab2156c52e4bdf878e2e142d8856508192f5e4068bd717bb1a8c2434bdb81e203bc5324bb387222eca5ecc44507b92f5e406888f091a1bd41c586110b211ea63d4880d17ab0af4355848697a714142584bd181ea0b2a5e7c3bf0b492f36145827b01112f2e18589a48f4309d43d08076908b21142be4bc9831214e2587c64b0d35211658788448ef71dec4408bc7906a2ee25e2c8810ef51d4e3a987808ec31d8403b4bc38aa616825e0c5e10dc51d563d88755177f21ec36c4bbd88ce1b6c5ddcadd090d2ee62228538976f1fdc1fc4bb5952a20325d9c5530af92ec61c885cd0b052ebe0c78118975b14142994bab87222bda5d4c39109192e9e0ee858a974b0e2c2464ba38bda1b8a5d0c0cf09111fe62e486da8e8b0fe43a287f8973f01b41244b9d8dba0464442877f90721dfa5cdc3ab0b1d2e66350857e972f11141ed4b958abe1b2c1e385d70b6d2dae35f85e116d52e4e01c803b0599205e44e881697230aac1a082ee971f1094304840c867f01dc19f8b8d8eca217c3e54b8b83c2076400b4b898abe0e9c2eb858e970f077c1d9858e970b145c23d84a685030a040444b838c6615842c44b8181c212425bfc56703e216da02ac05507520faa5bec5f70d3d2dee14b828301112de6406888f0dea1a8c37486e7090e12141fc80d50fe70e743f988890fb91cee39d87f307f12dde2a9857e96eb222c39e4b7388921a325b8c3cd0bca0f225b7c2ef09d61c625b6c6050cf2099c13082ec96d70f1c58c86b50b6d2da61c183890b212d9e048808f06d52d962ff86010af92d8e0b984eb0a512d86233849a96bf1a943824b5d8cda0a0434e4b5b9126203e440880e96b30cc41654b3989a22ce25abcb4501122d56097835505dd2d1610a8b4496a7085459e4b51860223ca5a7c3a70b112d36328868496970f1c2584b49842a02225a3c7f507f12d161a982ec85f30be44c34b4392a60bf44984b4186b20d6c0444b3f8a361b1c38a4b3d825e022259dc21905e52ce60d2812695ff0d0c57f4b378a161c12590c2ef05e605ac5904b358be61b8a599c74d10192cc61a7835101112cbe5498488965b0c2c4854b2b861624b2594c3070616253a593c31d05dd2c9615982b1002d2c8e1858a369643097c0444b1f8abe163a58ecaef10d12c6e334871296330f1c36584ac95b72b6c5824b178d7e1b041e64b158d5e162a589cb070f521d363a6887d0db12c4618b890a961f21b444a4b0d874e163a585c1d504f207bc1064b09853629c653882bc960f0a6c15e4b058aa617042c04b03802e0e0c1c283ea96030c5c5064aff868a022252aca5510812bf613f808895f722444204ae995d2123257cc5390e9f1d3c41a4ad18d6a158c568849095ef119c2444af58c760a3422b872d0d3d2b6e420874d10fa2b6a579c74f10fe1b62578c6c709552bbe3a7887f0dad2bb60ee820c95d7172c36b478391161e0a55bcab710192ba656e86da95cf2b9c1428289133d2b9e49a829312952b96540884095c70a14570c1dd0be2083256fc2db12691e7e445879e95bb297c43e4adb8b821b5a4d9c9b3002d2b6622b83ec95af0b8416d89a095ab171436b4ad391a2278c0444ad181b2005a421c88110852b3e4b888bb002d2b363a7880f09192b2e149869695930a4c34e4ac78e022ac44184ac582e604ea561c3310e092b0608c87b1113a1dda55fc6530c9a2af603b83f915771d8444587f4906f20e441b4ab9911e2ade4488832956b11d42564ab394da219a427c881109d1eee3a987ba9563227444d4aaf910221fa556c55f0bb216ca555c5a302df29a443d40b982de02e40854aa98a1614d2553c5050e012a9623a84aa954722843dac8810f692a86450888110352a7e23b86ba953b18ec1478249013e1a7a54dc4f709de103254cc7530f5d2a5e23a84a6952b22443bc4a938ea21eb2548c30b13bd2a3e43986ac951b119c2434a8b808e0472544c077009a1d7c4448756950f01941244a858fd21d2e03b874b0ed12a0e1ad806501112a063a68a7f90fa1b5a53ec30112e529ee03280a881ff03fc05e4a79837e07da53bc28d06ed29d60cf81b1011129ce43d86d694e31ebc36d8753110d204e2f3881294df0e2c24448138c76162a3a8c751102506f61248245037a0892536c891111d29ae533887a88ff11fc35d4a69913a212a533c89d0f61299600180770e7a222c3b0474180061d0439f4a6390da21123ecc7530fb1298607582ca94bf22444064a5d80060fe439f88790fed1eae3a787aa94b7117414a869c8e93000c3a5874894b30b6c47d4a578146083252ac89110f9294e44887a894a30a2434b4a4f80ee09dc3d0c75f11121e82526c2e90489292e0d4819b011129260d583768813102400b4a4781ea1272522c1e90ca6168a521c0f90a1a0c94520c49b0d560b2a51fc4410a7128f64b285cb12cd) (ReplayFast.packedGroup 6 0x1bd253dc28d0bee29ec02188b71156083406781c31625140e14681a70a0529ee18e8aff0db221ec44e87b1060223cc4a980cf05360b2458981e30386083242bcc1509fa16ac42b842509f529d64a98b9912fd215e2a48c1509fa16ac27d842702a22d4c12245ab89d2169c0a880691649169e27482ee8a930fec20184fa8a07116c53d450180ca0542086c503021a215a1b0cc2b184d08f6054842700ca1402086c4810e5a30e414684570bee1a7c34e8635047a043401f84570e5a1a741b08c2b184e13a4272854f14ea099c130831706020bc44b843618a920c5c180837715fe25c2086c4810e5a115c1468c390bee1a7c34e8af50c6a08f41b08007000a002400581db184e083427384e909ca099416d867b14ea02242d685a90a9e1aec25d82b5021a2bfc0bd436188ae17dc34f842509020d8425d83bb0b4e0fa21ddc3830775169e34e8385008a309c1e684e70b4e16ac35d8b25062e0c044b8436198560eec1f7423d884a01e403e807b0362016c33d80a900ca08f4031850106ee083420384e706c216b42d48b250d75215e281895112620a6c372893f116624e449b84570e5a19f41e786d910f621fc18b889d1102243444d889303562a6c37a85fd10ae250c25d854f0a0a14743828b7b10e70c741bb48578db221f4448880d10f62274439846717be1ab424384150ade0354317839d0fc2215a281c72d0a0630a4619c3171219140e3968c390e5a115c1468c33090214b437b85030db221fc43e88811122224c406830118761ea4243848d062e1a8c4b886f5068e15ec524892498771cb422b828d186602fc06980cf187630b44b88c3d868e0dda4b8c9711536244261dc041007e22bc59c88aa986b1774334869c9853115c49f88b3127213bc54d8665186a0a5c6144c35927e24e461a4c39851a17dc60c4c3780b602a261ac5f7184d30ce33286350d3530b62a081b114ea2cc43368716967b0d1c10d8a4905e209ec1458b3c8a070a3431d85e90d3e306457a845b09fa235c5108b310a0606641bb4a61878e129a3d7c29b117e263443d8887113a1f6c3d887af06022c1c4b680bf164a0bbc05e831d14c12f7e2338add0db10d2e4aa834b17be17c45facb9913352f7e4aa834b17be2fd458481c30dae21f4448880d173212344cd838b0b252fd64aa834b0dae2fd418b8913060225b443e8891101a21ec44e87b117be0c5449a88bf131a120405f8c2d1732266c0ee85930716107c1d5848509f62c9423284e905e60bbc10a821906be005c0ba80bc985b033c47a805d117e264c4c684f709de30b25fac6d7060225b443d889d0f622f7c18a8935117e264c4c68bf51866034c067891311ea13dc277805d185b1034616821b164a01a40ed824698670c044b688bf1326263458483170386244c27b84ef081a086c1238c3180d2052459282f2985b0a6c4c9898d017e034c48984ef16721034075821b05960c741764bf58dae0c044b6887d112220345ef8315126a2e644cd81dd0b262fd41c588f51847033c2464b998dae21f4448880d10fe2204449887b113a21cc14d8b9916121234243857b0d461bd25fac48103ba164c1c5841f090a13ec23284e909ca2fd25ccc2bb108220342418b99090a1bcc2b786ac89071a9c241858097eb22fc4c681dd0b260e2c1d58485164a119c17989970432130c3638017020212aa5efc29b062a24d44c98991131626341e786d30c2210945ef899b0be2077431d8637133e103436b84e510f621fc43e889d110222443d8889310d2203437a83170d461b9448989a509de266439b848716f21214067841117ea23d4342826b00ba192c106871717ff078c5ff4bdf8c221b5c43f887d11022244449880d10821bd435086a30afe0aec243434b92aa16f436c887f110e21f444087db1122224c3d7880d069623d40678b07090e12340e185790d460e2c4cd86f50d2718442c9434b92aa1b64180896d10fa2244406829b062a24d402e8bdf134a0d2c4ce85c50b82267c4cd863b18590d2e02e85bd062a24d445f8993131a12041a5899708ce121c24280d30716244c61886930b96266c58fc1dd163d1a4e21286c5126a22fc4c9898d133e2b9c3348635081a139438c871106b20d6c3498089034201946114c318d8a16f449a88bf132630bc4cd85cb133e2b9c334869908ae106c22d84fb09ca2d0438c4c2f83ba157c2c64bdf80ba1b6443e8891101a21fc440889310f6227443985bd126a22fc4c9898d09021b9437a8611185a0d2c4cb8467090a1ab41c585750aa2266c0ee858c86972f7c1a54c2d926a22fc4ce85c50b822b9c4cd81dd15c2090410a8a78984f1a7434f84250c0a10321a5c4c30d960f1c1a584fb09ce13942534bdf89a21b2c1e38b8506960fb45ef840d0a7a11643388c27095d0d2e20f841b07c90d261a58349011130ae1c1838507c930a65bd8b310a3e1c5a57ec29115f9309e0818088984b205c43d4c2380b202a2610c0d31779307e2f58c1d8c66306e2b0858a983310ec21a869c95031a8c242488f9502223a60bc467093930561fe840709f5304e222868c8a07022433686970d3617a420d846089fb140c1ff84fc982303ac2554c0f91760222606c0eb0a0a12aa605c55f0ac219ea604c60b0445301e0ef858a980b075410c823e980708640e04c018dca1c1239cc8890e72000a3f0c8790fc1)) (q (ReplayFast.packedGroup 6 0x176445c83cb06ee129c363872e8f171e2c03b4a4d8b9e2e6207fc059050a03fa2d5c8d50a0a12a207fc10d0db221f4448880d00b212042a486d310ae137407f8041008a020445580cf090e119423388d5095212b427286c70a5103fe24084fd0a06305407f8c29034e01942d5815109f604c46028425173e076c00b485785b6016207fc4810a92311457f4059821a0c5445f8955131e266436c887b10fe21f444e88811122212c449880d060225b402c88f5019e2ea45898487091a266c0e184650d461a9c233846907160e3437a89970c22164c07f85bd1322262c45e8ae70bb22f9430a899d030606341fc8a45157503fe24084fd0a9230545a98249048201940a48069042a086459280170112041405e405993321b6443f8881060225b4434883510f622743d8829b090213f42a48c1500b2267c2e8844517ca2e64298817d133603fc13588570d15064e03b81930f171d7c444878a90af192c45f8279050e02245f0835b063a2694164850b0ca2078c4cb899d0f5f1b2c55640ff890213f436c887f1102224c180896d117e30545a9885701fe070c0f08b8b02622fcc3d7485789fa22fc2a48c150c22109437a84fb0dca13a42d589a502a20d6454140ff89fa152460a8b9f0492090427d8065029201a410a821909ce2c9400b80ff0111016618a867d15ce01620a5c151049204c45c54059890213f436c887f1102224c180896d16a621f4448880d10f6227444d86d302960164351848507160e444cd87f38c7607742c9405989fa22fc2a486f50c2201641a5c14d0342065c5a4824480b313f445f8549182a0d2c42b85ab00b213ec20d823c869722fc18e834b06b60d6404480650a8b29340a8434b934a1ccc381864b0d2d052e2de85eb17e9043618a83cf069604340a582db0a8a24dc49e8939127e252c47780cf0db22de443f887d1536220444885fd112620343d48487091a1a8c23480230dea18743f945458a8a2de636c831710fe21f44768929110222440678893101a1ea4243848d03861a8c1c586f50c22187462389248a8b12042a28959116e25744788a9b019e1b6443f887d060222044488953112620343d4823516f115161428544846b0a2c13d81ab01122bfc09782f1043608d454d81510026002c07345458a8a231446688ab1536033c36c887f10fa0c0444088911176224c4068c2b8f522de610d8487038609043518af48a8b06ac277848116f230ac2a28c3f1882292439286d910fe21f444088911126203418088f31306262406786e50f52123437a81c30716184430e897f188f17c42c94c41863a2cc414d86d910f621f444e88910f62226c40682cb060203ac47989831312033c5e886e5090e25ec3818465163219444c04c3f853612ec2a386d906ee21ec18e889d0f620c044798bd112f530ae21a843713e623fc06786d910fe21f4440889111262034243848d0d46119c1c586f513ce187425d89ed0be20f922a2c4ef03562de42a28aff1492152c61f8383070a30ac10583e6987f2a6c10d82f105da05245928c3983b608fa5bcc45916f115160d584ef0a8a151c1bb8aff16f3016c11e451d8e4a30f2081c1030a3a12a253ac317095f0c0448844a989521ac4257414b862a0d2c08683cf187e052c49b893d1262252c47786d9019e21fc43e8b1311022244449880d090e1234351846900461bd42bd86150fe7188c3f983f882970a1424084fd14ea052c0a6817d18920f3c6258c470db221fc4408301106a21f44488481187230a42de88f31306254c4be896f12ea2e6406785390f5211040e18c4116f129d61428a74846f2034044812f05e20bbc1198237046a1adc5928151003200bc05f85910f52121c24686a306fe11a437a857b082a288c4f5839d0c2a1cec3ee4a75988e3124180848109fa140c6258c3910ae16f42f88a74989700fc02188e1116e2b8446d85cb1731312624084fd034e0a2c032805b0a06054405484e9083613ea623c6d910fa2244406887f110220d4449887b113a226c3d884810a920c7462288b915fe0d1c01a88cb1186235c47088b7115623ac14d82c90596033c62348b9863a0c0440688bb11e6260c4a9897d12de22e44ba8b31019e0a6c16482cb1312311e3d4848d0dca1c0c01181b70dea19fc32a8539031a2f6a622c48109fa01f40d3828b00ca140c0a884e909f610042128a4d03792f8609782f1043208d45f08150987f0b6c1a54b8d867a29ee5c680768ecb217c3b2450396a61b62086c10d05b629ec281803f187e016c14685f7187130fe08682db14f6140c01f80470902152418e8c3f15fe2cc436c887b110e21f444e87db11221ec444d8781101a0c044a988f312fa25bc45c897513120a6c16482cb019e2f8c3728703162612340c68257188706dc0118bda987f0b6c53d805b0a0529ee49888ef0db2033c43f887d1626220444881c311262034243848d0d460e2c37a86110af6251c2f485928a07043416d84810a9213f42818a7b187d31063088248987f120427e8503051a17dc36c8c3910fa010c4558891041a033c61dc1c30f5130e624084fd0db221fc43e88811122224c406830116a630a44798953019e2c4c243848d03861a8c1c586f50c2215ec2c9897e985313f42a4885702860664044821505e12d4e43e8891101a21fc4408893017e053c3d4848703861a8c1248af58c22) (ReplayFast.packedGroup 6 0x4344d286e5055608244cc8991131622f42a48c150db221ec43f889d1102226c44986f50c4618540a5834b0b4e13ec20f8427046e050c17742378dca1b6443f888111261bd430e899b0c2221a443e88910cfa22fc2818279050e08da281c26b0ba2111445c868b0b2619442ec899c86971b9418e835306aa300438180890a1e142432a808b1579052e10489990902016445f810d134a1b9436c887f1102224c37a861d1336184441a887b113a226c43e88910556152460a85030a8a169c27d8427173e052c0e1834a8a8b1844372831d06a60d5438180890cfe019429c817d029504361558549182a0d5c17682ef16ae169c10c8b8f0286051c0a4813109f6005c20f841b021a08cc0508032821b04341244209847a016410489a50dca1b4c399899f117e0c5436c887b10fe2274440889b11261bd4308858d131e2b9c15586e50902152460a85030a8a169c27d84010836109c613869b048a1774130867a8b1b0c545738209134a1b9436c887f1102224c37a861110f6227444d887d1122016415586d30e66267c45f84810a92140c2a285a709f6109c5cf81c311720d2e3d4834b019e23d22a2c31d06a60d5438180890c96019434d80a50a8908264cf88bf09020164104823d860225b211ac63b0b2508262a48c1505560d5c5ab82ed05de169c147806504322e3c0a1813109f6092400b841b021b009411e4059862a08d4619810d062a08d449d8931127e24e449a805903562a6c3b986d910fe220444982090e4a254437286f50c3a251c2b089470c221b6444387db0f0221ec44e889b109621f444887fd101a1ea4243848d03861a9c23584690716163416d885711dd082636c887f1102224c43d889d11361ec4180893310fa22442e885fd127e22cc49e89371162256c4a886e50dea184430e8623128e15843b483770ffa20343d4848d03860e2c104858c8ed31b94406829b063a2bfc3b482cb05921c0c04580cf04ae1ea4621848c92b70c044998347167e250c5de87fd819e0b6c477473f8c0a182439f87128ee70c5411a8773060224ca3fbc5cf0db51dce18a8235126a01644a5872d127e06ac459828312a21b9436c887b10fe2274440889b11261bd43088ae70e5a0ddc18e8aff0e0611745874283850630f239fc6b305d90e4e1a38716846b016408684810ee628f41c9895b116e257418b8301121e254c11a87fc87271dcc0868059147a25c418086d9062e21ec43f888710fa23b448c889d11021f6c44880cf0f62212c4498781101a1ea4243848d03861a8c1c583910dea24943088593072617ac4944393819e1ea40e1880d091a0e2c1c889250c22164c2de838d090e11a423586a70046246c48a88ad053618541fc87f70fea176443c888b124e1cfc3e38a450726000c1e981e717c6046c16485a302aa194419e4971945229f409e86d910fa2244406830112ee23cc4b880cf0f5212340e1839112fe15845eb4a29890228a44e988fb118e26a4067823515361b6410d887d1862224461d823e94530a6c36c887b10fe221c43e889d11021f6c44887b11096224c3c0880d172628a421c843711fe033c3d48487091a070c23286a308ce11ac234838b07221bd44f389ed0c22164c52680eb09621abc5eb4a4d872227b41c689ab0856046c1e985eb0bb227cc1c989ee94530a1436c887d1122203443f8881112628a446288ab1536033c6154a298a061b6443e8891101a21fc4408893149a28a44e288f90ba2033c5848487091a070c35183910dea26f43088b6894532a6c5418a290e4a2cf2526c1ab0e5a29345248347145128f63b98059131a264c45f88f5019e1b6418b887f10fa244c180888111222a6c4b68893101a1ea410d8487038630c43518af5048d21062e886d48ffb25744ac8a9b116e086c6188a83047e184431a86370386259c51e89650dba29545d8477385b621023b4c6e505362e4c18e8aff05961c0c600808b0caa058c03b87690ec61f3c43c87fd0ee60fe42348511090e031407d4a839536086c61882449453184437a86a30dca12144e78391153618dc5144a4d851a0ddc2a2806515fe10ec21a869a90830164086898d132622fc4c786d9062e21fc43e89131102224454d81a511262104180896d043630c445c82470c2218d431b86f5133e266c35085d1072215f245cc841101a22fc4c681c30f5202fc0a881311716266c2e7839109fb120c2424059821a0c543698481182a152402c8931128a24ec36c887f10fa29344408891128e224c41a880d09fa137447780cf1626121c24681c308ca1a8c233838b0dea250c308859311721b1c49d88b30bd617644a583cb088a129c45dc5050a6122e649886d910fa224440688ef019e12341c58b13038624ec526894710fe220444984870d461bd4308859308d211ac35388870fb61e0443d889d1136212c4a888578b7a0e3449e8937116217ac2ec894b12920e4c32885a307a61c0c163811a85070d1c141872316f604bc17882ef0d660ac4604871289fb0c5456f40ff8602254a02cc059050a03fc08686d910fe2204449830112e6254c526897f10fa2244406883510f6227444d87b1090213f402c8549182a1b4c42b88f3019e1ea424381c30d461bd43088249173e01940a684fb09ca203418088f3019e12341c587a90386121c35186f50c22164c233897b08ca120426e88bb0bd6))) (q (q (ReplayFast.packedGroup 6 0x193c3fd4c27877a0f5a60ac6510e05303e3a387e70785302e23387ad0ea2121a5d1c4c117452d5e0058b56950b002c5424c098a12143c55e4bf588d603bc3b14b8f80162e3a5f9c46b090d2fa600a8013001620f25d8c62117612f6e25484ad0e122f6a5f2c4c10dc52f8603b88610cbd1df63c7877c97b71ad42d84bd788822af25e0c505077a12a25ccc6bf17812e3e009801510112e2e1e385b116f31ad42534b77878e0f9a5abc01500262b3a5a3c01500262092448c01511212c5e2828534950b0054009885494fb1ee43f8849c94f310bc54283c494cb17542af89cf8b1e162c21083b6939b176c37149c981d6078c5b149c58d8a19bc2d849c180ca08fa4dec74b105d0de61bc87ff14c926e61d980310c8209224dbc2b30b1a004a425c2b3109526ce25484ab0d960f2a4d7c5610d7526b615982b1080d0a7e14f82a10e8126a645782ee931b0144054427b84f60a2c48b49598d660bba49cc5090a162fbc3a2876d0e92155c406491795fe022447cc12f05e1230627488c111af0ac417948d185360b2a462c29b0591230620388af05660bca2dac5b50d5e16e2457c139080d22764f182190436002c448c0131101222e10a8219100a02223cac02d00dd074e39c87410f2a2edc31481d29113264c10d800b1326086410d801310790a0e3918282802f238400b486d91ae21b2435c8e910d5217e455885e90ab239442a4851916e214241ec8bf1079220646889b29073235441c482d91ba20b2412c8af1049208e46d8822903f23ac40f480991662022403c8c7100d21e621b8b56881b233420647ff91961ffa3e7c0350f9d0e16022838486f3230c1bc4877886e2c5a43ac04314f10f3621b83cc879310dc1e443cb886e0f2a402c8cd10090f1621783c4878710bc1e143c1885e0f021e2c37d07890f0e1be83c287830df41e0440d918a103200ac0150819002e005840c8027004c2064017938a005a436c9b9002d21ae4e6801690bf23e400b48559392005a428c959002d20f64c68016907326dc00b482d9382005a412c917002d208e4de8016903f273c00b48099272005a403c9a9002d20164d780168fff26b400b47cf9182005a203c407002d0e161c2801686f30de400b4387870e005a1fec3fd002d0e0e1c1801687130e2400b47cd8f9e1f323e2c7cf0f891e963e787a48f3b1f3c3ce47878f9e1e1a3adc7cf0eb50fe641683f880ef20b403b4003905a000a3f1c82d0fc51d76416875c8e87217c3a1447390f211ca3ccc8790f311f9e43c87e68ff7222c5a3473d91161cf23efc88b0fbd1efe44587be8ebf22243af47db911220920b3c7db02cd1fb644087ec8f1322443c4476791221d9a20bc839082d1fc641c881e8fdf20e43f8476b90da1daa3c9c86d10d51e4643688508f1f21b43f74603913a180a271c89d09c506ee44e81ba8ec722743b146ad90ee1ab23c4c8750d59180e42a86028abb20f42ae44e39046138a239c80508e51dbe40484728edb201c23944178ffe105a1fcc7fb07f106ee3c781ba8ed71e4c0dd47678f2206ea0b3c78902cd02d63b780b48ec71db405a409b8ed6026a03bc76700ed1d7e3af80768e8f1d8c03b40038e8e000a3a1c74300050a0e53e828286c330641b04b7580722f6a5b8c72d18591ec621987b096db17445f24b6b88762db2568c38915a12a2601b8a8894fb0a3453e4b698bb230ba5b1c4c116d50156265805496b317045bb4b57870a2dc25a2c2ab16892d4e1518b5883d700ec0f541ed807607b2239c37f08e515761c0855c8cc310cc330444d885a11321cec37b0739197e219865e8a2b10c428a45138862144a1cfc37b073d0e6e1bd839a809b00dc02643c5807a0f121e1c03d07850f0601e83c0889710b422540fd807203f207dc03901f52d2621d8c0a94f70d5c53d4b17870a2c5a1dbc383076d017e01f805e88c310d42304463886a118a22fc43508bd042e020810a94f3097453c4677887619da0fbc04303ed14a621c8528876b0e0c1da43b987060ee233cc43b0cf115ae1c4856a8a5710e429545278872149a1e6c38507990f261c283c88cf710ec33d43cb870a0f2a59ec26118112c9621c8b628173010405c4b0f8ca22b7e2a985a295770c5c48e4a9b8d960f1c2d84a8f88ce03d424d455b878e156a3b2c76500ed1dc60018b750ee12a0e220868494fb1c8c61e4a7b8d921c6219dca7b067529363578590947b157c2c54a2983e609a239ec73d000525c604c87a092b702fc58348b982b214c244dc5050e31223e4418a630b0521fe1558b5690b71b9442bcbe90de9212e09882ee901b2274547427d851e09f404447fd84320bb23fac28701111ec61fc865f0fea222c42d47a989561ad42d94781956221ea086c1c3160d016618a8059021a0b4c49a47738a0a129a086c05905a604323b4c4e50e291d3621284270489043608683171225043602c82d30219140e4bb8c0e821b043402c898d13262a6c3a6850304b60a1c45f899300b202241aa823c8a0704344c9898d15360164281874d860225b42d3c2ab0b1b086c17645458cca1c4a281c10d00b215144cf8993131a2a6c28186110c6e266c2e58549134a0d5c11e45498dca08da2a2c993131a2a6c31a8503917e264c4c68a8304790d2e30e85cb046f223c37a410d80b20b4c0864209819e052e3a687a8821b08f42408059117e) (ReplayFast.packedGroup 6 0x25426b6cd6d134a1c6c4cf4d818e4e1cac4cf4d7f878e0faa6bec315126135ee12f82229af30d3c33687129aef18746b84d7598ce1d846b9c50f0e0935c62a985bf0afd35be418888d0a621bd421e86110d3d35b638f8729146935ae302867a9ad3154c2df85a28d032f5c34086029acf032c024811e9acb009c1dd42ad855a0e126b1c0d3018e240265fc317197d358659589129abf157c0ef81d7070a16da5a3c91d168d35763518700909f0efc285884f0d421a9c5504c938db20c9c64945b98d9617941e385b898fb1b6443e8a6d14be31f46ac426384be098c0e04c798d8e31e215ac0150569356e009800b01c90ad6009800b081a0ad462f4d5997ba1bd26abc4890d4e15f26aac57b18da11a42444d538d52351e6a386da9aa30c744684d4f862e261a6a6c5090a69352e5db876d0dda20326a4c4450a6132362aa8c8c9a8b1b146a247398e721f741cd4d4794aa15fa6a2c675069e1c4a6a1c251049a168a6a0c391091134fe44386d896371b1458d4d3d83921d0269cc1a71a7134ee33185650b652e7e1448b9e83f707ec1f44d398332022269bc61110b52e9e2af863b174d34d604880930d1934ce28d87210e2134c633486c50e2205e43894d2f8126023c29b4d2d8bee1a72695cae516b1344643d87f899c734444c34cbb897a1c7465d8d290bc6338a694c6bd0e3a1b8a693c07d00bd344616e8d109a4b0efc24f4d2381ea1d4c3dd811d02ae2f42690c1770215347e146863b0b12162c34f81e108320eda66ac0f50536341c66a82cc903b03d41df881d093a1aac35382cd195e169240ec821103a1eec3c882cd0d5216925edc3c717b53476355849c998f12dc3608cc7156a05dc68dc4e50a51346607a83bf182d345e3938ca29a2b030c066873c9a27157c2b181f69a230c2c4b64d0f8d6212424e6c6bf13992ace37286f515662d3259ac4c9166934362be86a10de9342e1d385929a1319543278abc9a0f119c64a4d05888a171c5a64d038bc616e2680c465090d2b3e567893299ff171c1df83da95731bd455c853099fb16fc3288bc2961f16fc58742378d4208da669c5f319a52b3e0ec81e1159d2b0656088d0816f12b42538177016e042a67dc7bb107533e660a86a10b4133de3408bd70dda1c0a67ac7d5106a22841b58707166e061432a864f0dde2f5c2984cd78f721ed43f888a119ad33ce1e684c1079531762228536956f0e3462e8ab7090933ae3768cea99e3119c24c4cef96be0b22627c32904de0daa309c613189d33b63288c150e0e1bb46044ceb8dde2af2674c50b181229e41c783d699cf03ac2544ce58d4e1682671c5f907953386377870099bf0ea45c04bd788922f5a66ec0f517a21aac24d4cdb94d2168266cc5f317c9335e24d86a3166d214e1de849e909f1684429884f0fe2228424c86a3194d2f963608be499ab1d443dc4cd3899e1b8a668c1890231333e2af85b6999b03ac28289b29997132c2484cc992a61bac4b54cc78d8212dc54b425d8e7a1f941e041bf84ba06fa662c1d1057932e600e801f1971330e425886b0ffb0ac43fe4cc197a2326454741bf837e088a140c2950501176e39386e30bb617cc1e54cbf8612268a65ec29b064e0b2a65dc6c1097a146c25384a908fa2cfc16c8175021532e659782bc996f03d408c4cb5878232ce3f38bb699631dfc41b8119181a14d2657c7910f6d32b6352870299570ab41578382854b0a94153873c99530e9c2c786b50921206e40d8a8e994f142c3804ca5891a31141c68abc99471b0425e86e29943122464fcbb5023532762be86a70909326e23383bf01ea29f41664c998fe21ee2563cac70a61325e23386f51126203c64ac0cf090d2b3656686f4985f11240c68538957f1a34343844908822afa551c331054630bc5518bd0865f0cbc1968746959b2b344494c938f021c12648c15502c614d2154c2a90aae1e22637c2a301e231ba647c6650e2132365db85570e81322e45689151579314e3fd8c6718a62af242cc3310e0518be31783f987f2216232dc65b0e0532263278702990f188c37a4c85812e1a32641c42d086214c2640c37f06f61212400cb931169112e400844a98ff10b4219868498fb18445d2859098f727ac4dd88d9157931e623d86ba98ef012c08f4b4b8d962d2a63ac2a3059531ce2b1838898e3158c2c84c6f865e0b2a076c0c301da2e72636c61f0c2615ec5f7874908d6030c2444c6b93f60054005801310d522464f1889098d327cc00a800b0026005a633c339066e1d82632c18302c22e72614c68d185211243b04c63885a10cc3454c618822123262fc38707121aea62ec4410a61316e622876510562a3428947978e7a1e5a62ccc450a251e2e234880c8ee30dfc1bd8488830306040b1811889c711a428484e281fb119c235877101f905660ab81590e0906563c5819498af10cc218870098ab0dfc1c0880c866b1bc4287833498531a34343844118510cce378833318a719543814c518c9616ca627c61f176d31363f483c4989719443804c49887a14da623c6130aaa15fa622c469090d310e32786130d0d0cd619a87049123002c4484be993262fa25a3c00b168d00de01c8037023531063028676987f257400a800b0026214261dc83710dd30c60648486985f1bc459b4c2d8abe17542c54c2b8b6216dc132867895431c0455084989853)) (q (ReplayFast.packedGroup 6 0xaf40e4873d15621b94464842b10b618a430c89391802245c29a853102ae025c3b04df785360b4c4ae4c1983b600a412442b9919a021c03f88051116075412040b1956229a4372855313562324215885b0c521864180858105720aec4068b05016224e460089170a6a14c40ab809707a2306463385a503ce1cf26fac39117520aec5824dd18546374224ac4950b493066464842b0675223e1c8888f0db50e4e4f984031c0e34241c989f7051217d46fb439393e6381c2018d09183218ec4f68df513de1704308840507f61b5c6fc830b13260c045ab839310b627fa60cc9f318321b646fcc87d14da18444f984031c0e37e46844e0b861e24fa60cc201183134ae2e08d2a983307f460c4e0985360c9c1644e07927e0c544fd4e05862a24fa701c7f913a50e4e21c843b0725380615380ef059937fe18582d3132537de60c87291bed37f60fa86489bf337e44ff8dfb8dca1bd26fcc7231bef0c2c4c94df58bbe1922572c5c515ca35c26f9c2dd132537c626784bd079137be22286848bc3178454d4ded82c204626f5ca5f15f6355a6f4c0591329379e06786f51132224c54c880f17a9379653380eb1979378e5348ab119fa312c1de8772981b30343824b7789822dda6f0cc81018a1cf26efc0cf1211112e39d844a98070c2c4aa48d783e2300a12dc25b0ff91fd6122823f0c22070c2bf4263944a28c430e8a3684b7003c131825b11ae05c43fa4ddd946a28cc6edc6e5166d37661858a1e8ad315a41b548d78432235a59dc6371bb1270614d8bd08ad3063c59642638432003c0048b3b0562075460289c100da00542b488d704c605c40444dd98c7e00526ebc147092137561d480e30921374e4d2871d1331374619882c8967704cc4d68b3a9b9f354c15e4d55819e33146aa82bc8187030c5f9467f8cfe195429c8531031a30226e6c6ef0a121c0433f85309b930d1c1764dc586860bc21f0c5e70b262c5434f86e308320f84230441d8d3a107434b4db58442235a6bec3911aad29de149837692c701a412449178e0a0964380414d829a25ac1b18dc512bd05360a6891712d6372445b895d06020c544a98931051a29dc31a821b1b6a2bfa48bc96b06c622dc4ae872912d201644af8dc912c60c0418a895312620a3431a821b048a019448b496392d60d8c394896900b2257c6e4866700fa22dc4ae8301062a254c4988aff043e0bb431a86b70c1d05364b58363116e257469c81a702860534394896900b2257c4b18dc8829b25ac45b895d1a72050c0d3814d12c703fc57f821f05e105364b588b712ba34e40cc8b7b0356258c0d188f1028605f41b18dc912be01640678969029a18445a188330a7210f42fa869d04ce098417880fe9687297c5368d58829b25ac1b18dc912be01644b481ab116e257469c819916f6050c0a681a71afa2d0c34d86970be611825a1c26704c209141788b429afb22dc4ae8d3903322dec4b5841b0d3609843a68d7c9b97297c5ea4dc989f213c461f4dc7840a1a5a6e2c0591b870b744b44dc1842a08fa6dfc13305dd36f630482ec9b77142c6dcc885106e14d26dbc30b12d536d603282449b6718e43198c6a9b630c7438a4c038562159c0ea8c029b5b17d46d64daf88ea2a5c05b81771b26001c0854dad8d821b8a6c7c7bb109131460f18c509a1318f431a8c6a99ef086c31a86630c1d32d635e86e29273315449c49b9885a33da1d7c3af13711df6025877c90ef0df465a40fd86fe03f22edc8770bb52fd60618bf4935300344d44cf5808601142da4649886e10ec2da46438c8610043244939886224e2652c50b19e9314e62b8c528d0310b43404c638ee2329262dc43118b52afe6318abe937300b44dc4cb9886634225ebc42d17ad1f3e06a8cb886f31f3c1bc4c098862302265ac43119692e9e2e98ba68e730dec39c4bdb8d8a2f6a07ec03901f9322e48d8c8a9abf17646af4b9f8c7a2e7a2edc0450bb52fd61538bf49767170c5d94d798be2363a699c7231af1340e3638d3299a71c9c6694cf38d7e340a271c6ef09c529e601e8a7897471b045d149c58aca27125c7c93f171d2d5e4bb8b56950b27dc5424ce3808a33ca3cac4230f2921e6022887890ef011443b43cd808a0f321e5c04507952616671898480571abc016802b0b211a0e4ff800b0d052ed65da8c308d5b2f443dd86ac8efb111c0c683db0efa04726a8c21b05e52f2e5338d508d7b1af451d82dd179536ae1d384909b07360c51d4da981ea33426d3c2890d31369622285c707ad16061ca81d10b011a0e4ff80150026207a340c6830d0108ce0318007004a08cc17780a9028604ea6bdc50b198126a609c82b30022001c20589a91af60bca6d1c5c7077e339640b8a6919ca12726a0c317146d33a60fa86cd1571333e0678d40996b142c2848cb49573176466747ed8b9a1114372861d0dea2ae44498895112e143c3f68793106e1a1429c864f0caa06346744a6f8aa21a9c537858e9aab07246aa4da180c609221e4c0450791367e35c84a69ae307343108d70909f171c328884e9b3b159c0f885b28e9f1d3c24f4bcf8b86154c5e74d9b888e0f726ccc50b166e1a8c24c4d978dca1c026cacb870ac213e4278800a9b27124420f83b89b23077449a4d8f80ae0eac1f44d8d86020bf44a74d8b862e24a26c4cb2d11e9361e0498a889b0b0c5449a4d83862a) (ReplayFast.packedGroup 6 0x221441b887b1562205c2858b371b322f7c29886ed0dde0f0c2088cb289fb0e4457d8a5f09fa2ea20c2c1850a692f1e4078bc69c6b035c06e886a9c67072439e4e31826202f2715ce2b0e29386e00580151c3538be06e804f0342049a5c0c3b3170138b622d8c349c5714940444e298a421c62713c90906c62b5a712c41f09f5388e1d981e10b2129462ef8a509c43253431e86351509387e29087109193176426183c700ba2e545ed83eb03e204044644e1d8c7e18dc5424e138c3a384a70dc01310bd38660d080889c2f002c00980151045029e05386969c2b0c7432585050e2d384e2e688449c23178c2fc83ca9c1f13b41b048798b7621e42d94b79897617941e38b790b6d383633785650b75382e5068e07860225e26f7c64b0ba237ba702ce03047b08f44d14e0386160bdc4c34dff801a001400788e9061620f26fec9951bf30c2c5064df585a626826f9c10f05c52f060758bc0855b17642af8b87055a1aea6e9c35705560b42156c1f5055a2ae26ddc0890a4a12aa6d7c50d18b90ab615782ac9b5b2dc42484da78976153a6cac2ff12593646009800b002a21b26c2c44d0a6135fe1d983ad081a356e0098015070534e60098015001620b2690c885106e14c2681c9ab146d33de1d6863f0b25335e3348d02987719a42ee86949807005440341ff83fe0fb25e6c73d104e145238fc71f1ba528860b0811c8e3f1cac38f8a20977711d46d784ac975f0ecc4124b7b8c2218946c88c2c95fb3484253407f80fe2bf259dc07f1675096e03f825a96e301fc6ad42b580fe0ad25a0c07f1b292cc603f8d38850301fc140400b80fe002a009c07f002526de03f89b6964f01fc5e6427b80fe09ea00ac07f00290d2603f8348964301fc5a04aff80fe2cc255dc07f16e10a0e03f828284fb01fc13e4a7b80fe2dea525c07f164121fe03f887e949301fc57f408980fe02224ffc07f149527ee2af863b169d264e4c98a2c93ef015c1d28d7e93e72ca46c289a293df18fc1d8c1e10762164a4f6ccbf1ac127a60678bae93cf0c2c4d049e394c615f24e9c30b142d26ae180898493270c2c4ce4977980625aa4aec30b145924fe18b8315122624d427884f908762fa248eca93057923fe0be8118919b179c68b48c987560e0a445ca37143e12f450b47278e4e36b2402c40b08711f164a7863b14651926516894f146610ee2b28cf68873283421bc92d09f213c463544358a16335a215c2ab05d910161df8da48807119c5dd43fb94be121a03fc07f13f507ee3e2831a8177111434540b1888a142c29840878e921fa203fc64906020c2c4c982db135602ec4ff843b087225dc53d895d15760c2c4c9829b187627dc05884030d8a27bc2e286b31b920d1c4258805110e1d4c43d8a67123a27a4464842b11fe2344166825500fe07ec05f811b173a31940478b8c80ff0c2c4c980b10cfa2334043807f080a0fec3208315127e0a146fa41fb919a021c03f81fb111638120fdc0bb13fe1b1c358891d03f6278c61d8437086a35e41d984db092126ae05d89ff0616264c20186c513de21f457d80b1038637e46bb89ec900b201447f8301017627fc1858993087210ec4bb840314f61b1c4f9895c92e3030406587488c9302ec4ff80b1187627dc56a86d513de172c362864913d924760fd8da713c5192621b843b0c91201618582db132502ee05d81fb13c519262af85d90b6102ee058867d18761bdc05d8da70e5d02ee05d81fb987627dc1858058817730ec4fb86e501620c2c4c989ab119210ac4f181fb13ce02ec4f682db05a623fc4ae8805096612d436c89e913a621ec4438885110611142e88a6715621d4c3f787930c9227bc3288b4d1896305434586250c4618542878509066e1e845db804b031a1f841ee8d67073d20164ae829b08ea30ec4fb80b1086e10e425484a701d602e436589ef15aa21ec5338b53059625dc18e8958817702ec6ff895c817702c461d89f70b9618740fd89e708ea1b941858993119210ac36b887b11060c541808a6714d22ac43c9897705b602ec4f786510aa630543428687148a0ce44b840bb857e10dc04384390d9612c407580b90216234405d8b2683f70c2c4c98df313de07ec43d8a67062a0c5c49f891d050a0b6c6ff88ff12ba03d4468831d06ee29240be8dbb13d119262af85d9170e37f4324895d03c607c440283170602231448e8977063a212a6fcc1dd1c0907ee0588c3b13ee10dc21a86d515d616f42e889ed0c92274c1d381fb171137ce0588c3b13ee2b5405886510dca21ec5588ca713d2369e27a8aba98770c2c6f94ab3888a171c5594b5b877e12624f9c0f513cd100e202840307f62d5c21c843b068e1c62394c3910c3a12145ad86f4872730ec62e41bb8aae06ea15cc7490c3e2fba058c9f3016210ec21a83930572264c39485f50d290ae605889f30bea27cc21d8435072627ec15c8698816327ec21d8435072627cc05886991b4e382c14989929b4f27cc0588393086a10ec6d34df782920bca058c0b113f537d61248069111502c618580b085730a2470540b18b7a27dc1c989f3086a10ec4c985eb0bbe17dc14989ed13de274c34d87230e5a27fc4f48e0313f621ec443887d110a2a6452f8afb106e154c4c98403080a0fec6fa80b1062a1604180893f16ae0c5c5a38df70572258e0ed89629bef26ac46480ab1bee)))) (q (q (q (ReplayFast.packedGroup 6 0x265c3828c1509821414530899c830b06146fe47b59a5e047213bc29f08e620320c2cdd904ee0c2c0c287ab864e290a0c2c277106232940c789f3060e0c2c51989f911ce272c06781250bea0a243d581c3056e0b644bb8cf90faa15a45b38a4f049a23143d987b90f6a297c41b88a103092d9e067818f061628cc2fa828903862d9c3eac7d10faa299c5e282c9023e361e0f18d7b808e08323d5c30b13f2239c4e58a43019e2c1c3d38ab10f5533e60788ac0996711ac4064ca5824a3622418c27710620c9c627c30b14870b644b548319bb2049413b8d89019e19f439a830b031e272c4fc830713e60b644bb829b158220c445387d915321d4c3dd8a43160d20c6185829b1af6285c067818f158203c407789f911ce272c3d58b071966289c66281c90e7a1d043f28831145a313c3e887d314ce297c4e48ba913bd313e0c78c4f16ce1d82418c5bf182a329437686ef07822edc1b48441106214e2659cba30bde277c6528a2d163e0e2c5e3cbc70919329660a86a3178e121a3d5c7ad0f561d4441b87d5030910d607a843498e7205454c8b0697c300740678487091a1a8c23487030caa32e41c68a8896ff112429c4b67831e2d9c08f8bc5106a3a0a5b2c3970919290e627836b023e0b240488a428657143c65c432994a6372a13bcdfd024a36241858a1f146e063c06786d9110e1d4c08f830b13f2082443e8a5f110a20dc13b832b06520074067848d0a720f546c3427786161b6443e8a5f110e221441b87d910f62ac44fc88e713960c1c0c2c0cf188a063c64a81850d4609da55bc73d0eb2013213bc2770e05290e00e81b716e903f60e480fc93631bbc284870491ef0dfc1bd89b1174223da2f6c5ed0b26162c1d58c728d270e2c0e18692824b04945f347b181c22b42269c5e316fd04960928dd913310da63288a69156233e20c8c1d503e20832092c2d7032225540928ad713461b9445e8991021e134c28586d9062e21ec1b4888489a7134c4cb87b1066225b44d186e50db20c5c43e891314da39c23d8c29b1346265c23a87b119be27cc4f68e731c091ec645f8e6f177d134e4d186e5117a264408784b90db20c5c4cb887b110a142c1b4cab1106e390a1afc5cf16c9065e3a4876e83230b8416b8191024a0b5c1b4897708ea1204185830913da27cc7028b2311d2037c12d835f10d6014c0ed806900660ea436c887b14ce32f40758127136620140cb4369897206464bb830b1646064450b419782da14a20c8c50b064e0a6c73086d910f62abc5338817156238e47048e7f0f62290c6cc870703220da42cf8257194a2f82092cdfd05c20b5c269812512ee065c59183270db221ec71c8ab713a5065e591897716521b6444387d910f6299c19389ed0616381465e88e91d0a03ac02980dd00d2076c71781971c49049665f812496570c5c4d14125824a134e73389a0824b25dc5958b2909a63814742805301ba04946e044d389a60f3c4e9830b196628da6e0cb2b165238146e08e859cca096c72a4dc183b638920cbc17d032e0dac044826b1b812f0e2e08bc299df06dc0f64ab78db221ec5588a67064e142c55b8cee965f03541cc8b2f1d010616287818484ef0dac29c825104ed38ee06a83991d022a4c2464ab7864e1b6443d8ab11cfe299c73188170a161ec46598a431c761c1c0c883bf04ae2adc5f04e8383220dac04c85389d0303546624cb38db221ec558881714ce0c9c2858cb31c761c1c5af859f059139fe21984310e0d39f60298e7b83b6083273cc1dd162939de13c8dc0981b299c5588c0d11a139d64d782b31079333666687049ce311d44d180df092213e427889f30dea222473986111ce139ce732825b107939c60348031048d31564e586e518a939ae1768e6b05e5324e15886ba8f63142c19386d9192621ec44286a50d461bb43778a67102e2ac441b82c914861264383853704ae167c221cbd70cbe1ec443184430e9539be5338ab10596333460042fb929e0bec49943f988260fe2736c3ab0b251ea63d9889f11a2231438180eb03c6192c3d44435886a234255bc7070e0a19543518ab719d5272665e89c91c112fce0628bf29cd705c409d447f856611fa730ce6111a539a615981311aa2004a673c3bd19cd399e02c89a2937309341288cad059109de04c807713721e8c13b4c118d660a6435c8c11059518c6049853887f30fe43184d9f8d66367a732c0d706bd398e01c803b059d0ee601683b89b1f16c42da855103c615f46c788c49cc300e421a8b9286bf0acc0808e30810f021c1e1416b82d60d7a72fc39717bd278e40886a113c5397632581e30b6932ce24986d910f6205c71c8e3b085e32ca5f0cc9316be1c1c376880108662f82712c06902a200cc2748e248df71e2437d85a29cb7167c3834e5987222c12718c47d1c61395e6c9803109211e3e3c788829cab0c2c4354e499c921b52729c05d1ca30e9c2f883ea980f301c1db858882df05bc36a4e4f8ea22292726c161093538fe0978e3e9c970e9c2f483e4815b11bc056849c9c9320dc4424e47877e0f6270cc1971c31309661286d89c8b18ec13e82489c87245c29a853102b2025c0c94e4186fa0dfc4da850b093138fe0cb81509c7b0efc48c4501801a04c428080888ec704b43b14e3b8a1633c2607c42f181d38e6558881706fa36644da4e37807200f460b88d29967) (ReplayFast.packedGroup 6 0x23a41fd863f0c6e31aa225cb5b05b209742ca83cf079607f42f782b7090236dc193844b0d8212f46518b851652077415c86b50a7e129a225c0cf0b8e274c23383bf06d2202c24343fb8b2617b41d18e688573162c4e7863f0c6e002a0fec2b703fa0b84185890b0e4e119c06782d912d60c9c14d83fa83fb07f412ec30b146507f60fe81ff8616289a0fec2b716b60c2c47389cb13f21eac12e8a2d0d7e178c16c896b0536112c35086a30dda1bbc15c89df099e2e640ff81fd19821c1c50b88a70f7627220fec2b70dee14145d18a17078e2e2c5bc85a903f207f461586050c16090459441ff8c961be46608a17078e2e2c2dc854303fd0ae614d80cf072217346678b2f101620544088a671532298c16582bd0afa03bc0e482b888970a6c2f186bf056e112c4ef84cf0916229c3dd8bd11392285a245c29b019e1c0c382864b0a0a2e2c50b846707f72f441fd87b288970a6c35f80cf13f2272c47383cf072217345b387030e0a192c282844b09161ab43d987a917a2285a356ca5314be3552245c6bf0da614b46f8888b0b62119c2a886ac88971afc6c78df1079237ac3d4425d8f56033c4fc89cb11ce1b4c15b86510b7e0b644b5829b164a112c6608707114e228c5b38a990f761e4415e8cc5059633f40e480ef04b9112e37786ed0d460a6c2a985bf0ca2165406789f913960adc29685051746222c50b8be1079e300c3d3880b107e219415e844b0af6122a225c57d0d0e1a141cb82730895300e533836919ce0b2a5f0c9df0796333c2548de510152e8e14d80cf17a21ecc52f8bdc964b0a6c2a985bf13f2272c4738c15114e227c4518b670f761e243c889df05962f442328cfd099e03ac50b83bd16492d9e1c880cf114e227c54c8a5f15f6333c6ab86ab1aa92d6e1708b2c96b320c44354b258d8212b256cc0130016300a393c6d30a5a222c3938a16954327942338aa0809f013c0544aa1885e10cc2188aa0949f0dec1c0857c949b36fc635483189de13dc73443bb883e0eea3b9cc150cff1e0456a46598c222d62311c5f715b1180e1be83810b41179e2338b5a876f116404443b194ce2ac46e88c510e050ade37b8363090202ea129c0230919074e01683b6830b078472241758c761a7a082c48d023e007c22640bb824a061447a8991131622f44cc88bf132a033c4d189ed13e6381418a810503860adc0ba831d0176267c0e983b1133607240e88ae7173e094c3088241049222240348133135a0bba129c6e5159a1bd45a18573072e2234449877910662034407844d194a11a4235818d0e7a1d243b08bef04b2094c30143b184b6179c31d858b0d6e1584177884b026620f41d88be883a7267c0e188f5132a0c5437280cf131626444d08be110ae21ec43e86111562297c6838c45090e12344cb8465071615ec20a899b0c5e164c52685ff0ba617a46cb84dd07961dca05dc185024a23d44cc8995020a05d418e89a3038638144f989ed0dca033c33e87350176074c4cd861d192e2b344cb8391131e0cae2fc8be483a7265445f899911ea17bc16c81d30c222dec2c58b150d6a1adc37182ef1096338c59280b90bda12c426a41d38bde1b9464b8acd1686265c1c5886717462c7c4c78d05133902ee0e186e5117a262c4c889a117c2215c43d887d110a220c30886150c4618745588a5f106e1e4c33f899b1b9a12346178ca5176e0e2c0118abd0fc2164c127839d0b7a02ea0bac9a3056e070c4f68e0513e6096c18a80cf117a262c4c8832b133e20c45738b9f017a266c0e481d102ea184430c82410492222403484df107a02ac0e941758dca22f44c58991192e2b3437a8b43132e15cc1cb8391111a224c3bc8833113e1b044c7880d101e1134381870509821194234846b031a060c28284a70e921cf41e38bef0ec219644ce40bd8bea096c45f863b046a162c1208249150e2d9c35a86b7042a01a4044817505d20e0c0a780bc90631b944c5899113422f8442b887b10fa2ac452f8703188a12342ff857b082a18ba195c1c30dca033c5278be10656184430e899b0bde2dec2c9899d07163054727848c86571b9437a8b43112620cc44f880f10610416092899911ea268c4f68e0513e60c5418086e5019e22f44c589910296379c19489a10c221ecc419889f0656267c5738105063a32945b3899b0c3218a454a8c6118e52a560678329106606343188a9498e72af419d8c7318892d9e2fa81dd0b162e7c35b85611b7e2fa2082c5f50c221b9445e898b0e061c1459b864b0bfe265c34c843d0a720634082899b0c52302412b8b66820b17d412d88bf03ba162c5cf824104922a1c35b856117d208540348089080e04140a78e308657049447a80cf1332268c194889f1066052c4d086e51bce22f44c589910c2a188c6178dcd06561fec16c8c6712ed200e3a58c0910063612652c50f02ae14d2631c2550b45318619b8a4297c31b644d0444d891a14e408f809318c20f54226804d0eb6200a5b3c8c5148529863e0831a949f033c43e8a5f188a221441b88870ea621ec55888bd131626442438a8d08ca1a8c4cb87050e063054282850f0caa193c4ce84430a7206346318be1131e046c0758b4a9063311445e898b1322121c54686a3132e1c1438186c10a1e1954327883117ae263c29c818d18c5290e16c895486571c0c19587049063121c54684650d46)) (q (ReplayFast.packedGroup 6 0x2c1c0e181c90a9a289c43a80510d0112260458cc3003225ac4e589f9019e046408f8b75008e122441d8a99160e070c0e4854d144e21d4340c2870bde0832244c0470da6084450b8a3313f2239c045874b105e330c14d86bd0d0212242a68515057a2a4c62246818da6084451989f90116330c00c821b042a19dc38c850518ba2a222a6c1c303922d9c51344898a6e317421e89df074a2dda119c2ef025e0bb410a80891b7e342413e845504650ede0c787ad106e1d443bf87a7019e0bec244431f863e0cfc1558e02867f0d8c6f9431f86c627b41858a37063e033c17d82bf146e27e447488e7063a0d8c1b38e0505ee27cc36c8cc30b4e21fc43d8887149a022c53487531746046419f80eb04b209545dd84bf145a076c1008b9f13de1a04519431f86c627b4185896b076e03d418f8987064a0c8c4fc88e911ce033c18e82fb06c6153450f818f0db2221c43e888513e62a643a98a5f106e0bb41778cc304360854583812f0032293404481c301161d2c5cf882f17c228ca2a6c30b12d60c7c4c388e9063a0d8c08789f305da0bbc42587fd1986086c10a812f017215340348a4d0112114e22982871319300e0648bbc9137192c44d4be1823e3114544851518b926f64de851496ab15ac35d460b8c16098433b488f881a004c447482b925a13dc50f46819ad2289a108ca17143e084451b44898eca20ac622811f0ee2145429b8c5d1512007c24486a30d4e1a02543c17309d6149a147c455051e2d52119c233150d2d662188b5897770aac1684ba382ae37b25b3c63f18590a9668a82a510621e224dac9e513692d6e70e894c96b310bc67889e4967f0a0461b4ac5984a33c241cc4eb158915364ff8005008a20e428d8b3f0a9a12a24dac9b511a62af259cc60b037d20c60dc82cc84231c7459f41bb842206ea0f7cc570dca27e20e0c1ef0381108e12b870285f7380c15b836303022ca418589ed05f613bc68442fb84b60a244b18b5885f30bec18782f886432ca42f5863b03ba0a24124823503a7108c0e941ff84b620b2092c3a316cd040e6fc81ff16b60c8459681fd024a040c184830b125a1b6443d887d14ce2bec5d1894f05122ce44ef8bbb145a177c7018e0904b6078c4188e7d10d52ce64a7892d00ba380c468825b01d638d459c4bbb9766396430881c3049201a4701825b16b12e8e1138b2896b72d6c6db4af395e62282445c3910b9e222c15d8d5696b70b5c59649c9801a001442f4321864e36dc16b8125063a0c84479832711e2242c18888ed061e13dc4e488ee824b1bdc1b18125056e24024fbccdb10f5228e16482cb03d2079c5ba41fd964607f44fb88a3098211d437b836316b6331c1858309125a13e46ea8e051652096c1c2848b1cd127de16c89f716b637646db8327061610d450b4b999292096c734882c971718241794b8585462f425b3c6390b2507f659189f716ce0c2c5ad85ef0dee0d8c5c586c103fa283425b8b849717287c50b82d912d60c9c21a4b85998e1b8c1e58735174e2ca25bcc6390b1115662ac85a0902707744094b2581ea299c40b8b2496cf27dc451830b16b6380c50f810f0dee0d8c16c896b064e0c2421a8a17096e1b0454883cb1c22165437187350cfa1204183864908712d6e18588a3061213d44964b558c7a1a7a597cab114ce1bc46668b52964b34745e84b1f88da126a548c4b70d822eea451c36303fa37f2167c0f514ce228c72e82ce8f630e9c2f88b0d0f6232a251ec031070527ee0e28a5c93ef2d6c59149c98556169c6df8e1a927f036c071885e919b13e42788e68914f17242e089d8807b00f401d85a485a31b340fa82d09147299c5588cad17a1223e005801518bd057e0aa81590d4a0b2a0adcab114ce057c0ad8b5f059508ce1ff8232817b0a2405e40d581aa3782445c5cf111d156e2f2855a9007320c401423380f608ca05ec1dd0179110e2198442900b0c2c49f43f9885a0fe23d5c38119190ab636682ac830b00140c2455b8986156a3d4c5e513ed1e4601e8c0e8df30aac5aa46ad8996337a311c5d9163d176e2e989fa89a71afc26945a98d8e38a22a1c6c71c3d12fe3648dd2892f1b14706448b890220121fdcdf10bb50ee621183b8821301040848088830307f415b852d0616239c51b8a3302061b6443d888710fa2ac43ec875314be033c245818b17ba1c140c083fa891707f451b86d9110e0bdc4c3875311d20adc18e832712d60aac184892d16520d9c2d38be3149a011c0368b4510fe27fc143845301510ede06786d9110e1d4c1b38118834b0a94165410383fa0c2c51b8a33056e0d8c485848b165227b4702825b1c6a0b5c4b58497145a040c50b883110d6014c0ed806900660e2c5ef41039c6a069425f81031cca21ec4358a6700a632f40758126820712fc47486d715d616f42e88a2713be01745ca83c707da07cc08183b6892f19442e286d710f6299c55883690e061c1c35285050596125c50b84bf1805122e485832705ae25aa1b5c5d91479062e0c5827306d50fee38187050caa316a0fec3fb03fa17bc15b8363061628b459489ed03ba2c7c61684210c6e13bc63543fb8b2a0adc0fe83fb119a0f341708b2d189e122c18589df099e188c6698b2904061abc409448b85360c9c1858a1708972f4464c8d1887f7112c0fe85ef056e0d8c548830b165227b470281dd09de) (ReplayFast.packedGroup 6 0x27b2103c71b133e204c22b883507f60fb41038e0e906b0b644cf881312aa265447a80cf08ae0fec68b83ed07ca265c023838b01ea119c65048138e36267c4098b3519b232d4361899712aa268c47a8999133e0c5c5518315122625b41bec93515ce0df2409c0bb0e36204a40dc0cf01ea327c68348138dee32d23ecc0f5102e2c946728e15093d1f5e14489f2817b267c4f980bd1c0902ee05d89a48e3735b46c0899f0e3602ec4f98e0513da096c466883d09e21f5c27c800a8faf267c4f98e0513da096c466883d0c6a0a921bec25b119a0df441e42a5844e2b9c4b140cd8dca142c233843501ea206c5478339066e063441088190ec21eec52f8487019a0a923eac8450de91f4e37386190de91f46176860b0e251eb622d869c8ef7096c47747518a16127a2acc64d0ab11c9e10d827b04891c2e38987110a860c741ab8505132e33744aa4681819236a22b4c22105d9144631f86370025021e23380870a222edc52e87e701ee0f0c24e408788ce2d8424c80f7010d13f607a8a4282eb17ac0ba44a18b9e1b6c27e887c85f30be44d18935060625b21b3c3670325114e0b188d088970efc2e485a48807055c51043e182de2f3a1dbc6390d3d0ebe1b18e0506c60ebc4f640a3851217d40ee88130c762e9c2b1869f07c2028c03e81f708050ebe1928b2904b6233472a800503b601a473b84f109f2002c10d823f050e2c8447c808886fb076c4b18b9f09e218d4005433f80d200cc1d7821b047d0cae31b8c1a864b00646fc43218c3a281218fc5f703ba0e9c11a42fb8a0a127a154cd7f16f109ce5e98c5c84df13c4634423386fa0dec4d38da5137d083e27c84f11b21006617d8019063d062e0e88d3c820b221c43e88850ea6297c41b810482f70074026401986c600644f6412985520e7200cc0191c05043636d8a6b17a1006618588e906c627cc00c86d30252043c0868a1f0db2221c3ec87530ad227a413580eb067e1b241558357168a169c1688dbf1986002c4b1823318821cdc389410d861623a41b189f3021a0aac1ab8b450b4e21fc6df8cc313fe002c0328452821b0d8c00c86d31be50066190830b146e2ca47018309125a096c0678a3311d204a40878325143e063c16c896b158203ac07a8a17003217e419584c117b604340ed806900ae39dc0fb820d04d60a1c2b4808916421f44292812f02f6299c6088a4a821b096c661886b0e1611f457840198926277c09482fb064a287c0c780cf061224b447389cb13f22ca4701810f158203c4077810d0032076c03482730ad2062c135826f047e258c107863f0942289a139c7d10fa61f5c5338a5314be20dc4628b07188a31740db8bcc84df063c0678129158203c447389cb13f20bec135826f04e608fc3a58b75041e086c41783b718d62c1c26f81b70a2a231467d8c5c821b04a417d86bd064a287c0c780cf158203ac14d84931652380c184892d04b6239c47489cb13f2043c661886b16420acc098847d0116019414382f30d76083c2258a2706ba178c25085690fa61f54529810c8943063c0678129158203bc078829b04de0edc3a38b071d0234f2225c47d03ba157c12483cb0c7e12c42908e68864b033c474810f19760b6450b896b064a119c07a89df11a21ecc3dc8a5f0efe1fc45d0811b07a6305a1aec2b306b9100e2f78aec86bb096c098847d1aa22d52190ce0316520c241858a3711d224b419082ab06ae169c661823314990c86094836312d60d7450f818f019e1c6c17d86bd061224b45948e030252120414485f5196a2b0407580f5142e0cac19084030cd210ec2a1841d18d5100e144825b11d20f2c20186b9056612c443585211a12258a201c25b09422c84147844b0816100a225c28904b63424734896318bd0d764b5829b064a0d7439389df089628b22b5c05103b600ca250c71505da128410d8b548a9b173c36d887d14be2ea2244c45b16f9100e2b58c7887270a6c14e895286cb1c8422b851b1b4d0d7638e83fb0bea19a467a8b1b19e6296c0f98b211a620d72192c4cf0bf234a217bc0cf05ed0c8e2e786db14aa35f2094c2fb02520c7e1858a3a85ef100c36c4211885e10c456241298616033c1b1812906ce3814155896b042203d408c877914be2a32108c30b063e0bec35e812906c638144f6831d13e6330c155896b142e122451986d304220c94191801906ce1ae414c89f911ce033c17b82bd0f5a1dfc3a888370232047c62280eb06ca277c54484c11a5e1414578436598ba012c4de42f786c638144f989ed06160c74661806903b639dc240831f05f61af409482ab12d6285c2448a330da60844192832300320bdc184836706ca1ae435b80cf07261ddc3bc8bc514be20d4622877b13be130402b85f916fe00644e589f911ce1d843a587470f0620bc096851517ea14dc3a0843d03920fbc1d58a268727285c35e89f911d2046408f80eb0726277c54484c1011636ea1c9ca17139627e447383cf088a012c3a58b75105e072451385ef0572162c26f85a90c22145432583930d1112261b189ed13e623a438d8db10a421494684827d12c504a618f82d9061623a41b189ed1c0a0c74177812f13e60bb410a80890116330c6df821b18d608cc0948367063e27e447382fb12d60c8c19287610a9a25ac067811901ea12222a6c01912d6272c47380cf0eee1de45fa8a530e7a))) (q (q (ReplayFast.packedGroup 6 0x230c46588dd07861b143f487e70f3a0f4433488e103da2ae40db88db0b96184c2bf42f7905a03d4285875109361aac35182cd194e167c32588dd0bca33d2074c00f01d2272436c887d14be0204022804105ee235425484870d8e346a243c045001e0014020800d156a12b4440846519290bde17b835f861623a217bc0790106020417b8ad3001e03a44e4882d01ea1b644428837110e1d4c54c887b14ce0014006886d05362704166825506be121c01281e7102623a4180876308de1f1c0b281830a691f1e46188cb006a2e3419e818d0f92046408e801b0e811d8e41680f514ce0a6c16681e71382095440b8045007e291c24d83bf0a1a141c46387631ca2236c2d5c0cb1989121e0078005001a21b407489c906be207c03c808301020bdc56980450086125c243840d11d20c5c27c8824890f003c002800d11d20c5c278882487a31b14040871909ca149a1afc82d0db221ec53389c101ea0a6c1668255110a20dc43e8afb1562205c46180350a161d4419c8aa90a62126c0c686a308da329c325859f11ba110c3c88cf50c9e0f441af88e10ba6236a17bc00f01d20bdc4e442b7938220b2093c7230e2904860788183173903a60028905001a00fc02087c7024e03a409e80bf001e220436c8885106e21f452f887b1562043c4368045119600d42d58a8d090e2f7446a84650952048428286c70a6223ac04b82b702b2245c0c947c7801e0034002890511021b64442883710da011401f804102fa16ac29a853901a6141421e88250952068c46a883d17be0e2c1f388c707222db446d88e10bd61fcc3e345ab808a010443e888514be20dc54685ab0a6924160078005001a2414493c825062e23a2482c03f0082037c09381a31bfd22de01285c511c121fe0c588da906b346c258482d916e0b4c6ff47c7860e22ca3b1c08100f2020c28180410086003c002800d103e12fc45b88c3006a0cf43e487c70e821e0c06080ef0ec5208600a822480a3014473d47dd85ba2392012c02512ba26720ffc7130e2a07fc59e82ed05e20acc41c41ff80220ac441c82ee804b07fc5038025106a2862393c75517a107fe482801903fe28ac02c8a2c83ff1b4c48282dd1041009643f890511ba28b44c9831706020c540ff8927130225240d1825b0fba054471f84e902622c9c4168025084a34e410d8c38804b237459387dd0a5a1c9c122824909f60854012841b0152022243fc99311ba28b418b8301062a249c4c089490fba2734212887f140e13c469c8b990c1209ec61c487f932628b41b1887e939b264c516830113020c544a48317124e0d8c3938a0710ff016443f8a2a88570d0421547dd84b623743ee49bf8daa21f45368afb14be18744d389bd85761c2a4d3c61d1ab126563a38995157926962658e52933b0b6c4ce49958316311a4c6cb091c66319a47cc18b176d1f3e36a887d14be31144418793110e2a643e7898d0caa23e4614498d91061e4c43e8a5f110e2a6434388f984562f523e7c6d510fa297c6228885106e221c3a98a9910f62ac40c1850f18ca28fc08f80ed0e0a2d7c35186ed057a1f3c4fd41ff86020c5418b89811292249c06b80dd03fd21fe00c82dd13391c9e12d88dd119a13e4278882d1a7201a439348598d8e2bfc715484588b601f42fb869d1ad612223eec06500d22924425882c8fb71ba437a473b804a02a232dc6f115850f5622b84c51c9505fe078817f02310d9655d8364873b032436c887b110e21f44428ab10ea6297c41b811f023212346228bdd0a6a2f241ea809301e2007c208839d0fba1f6c3af873b0a2a0cdc32d483b8d8e1c4a410c821133920d6516831709ea249a410c1fd075e28ba40dc6b718f92046319863900151f6659d8c708f7713b46d6471b8b920efc3ec470b846e15fa091c5cf0b9a028c4d041218246048425646df8be239b22fac0f5019e0a6c405881514ce205c54c875313820b3460b82bd023604645d18255003a023c5448077077e1e6c677410188fa040425640fb859a0b240b080fa87430ea41d08d5a89ab1ec42f88e53170e075c1c243fb94ea36521bec331165d081e3788858817718fc31b8be881471c6c4cf86d315ae17d416c88f5040e2554051898f07f613244cb8995019e302c4f98b070512070c40d8d8719a9028e05180bb133502f62828d24817702f44f640a38146265c3698ad7133e17d410382d912aa23d470280bb0a5a131c3dd89948177268c1e784d5017627b21aec04b031a047205dc31506fa267a051c6d315ae267c2fa8207097a0b6405d899b014627ca05dc6d315ae267c2fa8207097a12dc4ca89a311ea033c05d82d912aa1b7c2b68ba9101620544088a67102e2a645318301160e0c544b689f313da070c5738b9f0e16096c4ce835d176620f430889628f7732fc3dd4813818e36a22f9c4a307910fee4cf85f309820fea340c467176a1a021fdc2e1040f1c6c4cf88f5040e263c1fd8999139a1b8c65a899d0d821b0c4cb895501ea142c1df8751102e268c38d899f0dca1f5c6b7470b8cd210ec3858be88f770a6c1c880cf117a26442338bab01ea328440588150096299c3a989c1059a04645d1825503290fee2968207131e23d438d899f117a264468b89cd0dc6265c4ce86c312aa03d414d83fb132a033c68c8c9b104207a43a987bb023604644e08cbf0096055c0ca43fb89ea) (ReplayFast.packedGroup 6 0x1212006c3471075001600d800511d607f402088be800b006c472800f000a0034020883d075e0b84455404180361f7201ac71b1a21006e1af800f000a0034493801b00f2020c040803509ea2b4a01fc28506ed00d602c88e8803737fc16d882d0536006c46a882d001e272436c8885106e21f452f88870ea62a6443d8a6914ce03a4002800d10da1b4c01a8043110213740678be302322c1c00e817b0a6a1414067882d008a00fc46188cb008214e464a848d087a024c23286a707162d2c1f480250b7a228c37f82c70b4505ee36c80cf10fa221441b8a5f162e23540078005001a207c3638045008234042584043808600d4002800d001e21b44748317104a006c46a80e9096a231c36c8885106e020c04080791bfe0c0418a8503101213c427c8bb9081a238431a821b051a0902021c035001e272400d88d501d212d4463882d0db2221c23a8885106e2a64002800d10da020c0408079008a01040e18b07018e20946ff88e9062a0c04404850309e213e429a8bb9081a14144708635043612c414686b31bee091201ac00f139205ec0888005001a21b40c788bf030606340be801b11aa20b436c88830f26221c54c887b14ce21f407486d3008600fc46188cb006a2c1c0e182b71102137417b837907a223841ec820d06da0a1419688b311d608c43e743d9905a230c46585e50be2009446d8e8111450f46021803f0bee0a4c1064379808600fc2de83d1041a0a4c47042f7905a003c4e486d9110e2a6458380ef003623544658035000a003418e82c705ee0de43a38337103e0f44470872314ed0f4602185cb0b8a236c5ca88dc86f316f40e18043007e230c01a818b11b608345ca8293116d0bde18e882d0db2221c54c8b0700362354441879310fa297c43d8a690086230c4658035065a23ac17b833711ba1d1c5ca887e865b0cb45368a5f008600fc0078005001a1c8c47088e9134e0c5446d8ae310110cb61bb883b04d60a4c142864b11c222cc118868685ef0f3c0e1882d1186232c01a88eb066e1d2c3a387e903160f0446d85a50be229ba15bc82d001e272436c8887153205ec0888b070386044c002800d10da0624412818f117e05f400d88d5110a1fbc43d8ab114ce03a43698083010201e4022804108ea12d446382b709621b2c363802511d6172417b831d06620de428142f7831a20b446188cb118a228c01183dd07b214bc72d42b78036235407484b5118e20b400789c90db2221c54c817b02222c1c0e1811301de0014006886d031220940c788bf030606340be88830f2622143f7887b14ce010c01f84a5056e0bdc106826b05260a1447088b3088a1744118868c85ef20b446281b71186232c01a85bd05ee236c66288a30e9223743f485df078a2e5c47042f78b7a20b402280431186232c55c80251146008c1ee85eb088a238215bc0e90036235425284b5105a003c36c888715322c1c0e188bf000a00344368083010201e418e82b7049e0cdc196881f0a061484474831510120bdc6e486b707a2236c441879310fa29b40228043007e230c01a828515720ddc120820d004a1c8c30885bd11c21f6c55f43d1905a1b644438a99160e070c3698045008600fc2b6828506ee083438487230b7617ea17bc21b09f2103215bc081056e346a0bdc005001a003c43689c9031220940c788bf030606340be801b11aa20b436c8887153221ec53380e90da6020c0408079008a010416582cd063a09540bd84dd08ea0bdc08a8b0703860adc4758b530a0620d41bcc00f000a003435982ed1b7e23a418a8809050a086c1bb840d173e1cba15bc8cb006a0ada17bc00f000a003443689c9105a1b6443d8a67110e1d4c16582cd02f61b4c00d825501d2137446a8475031e060c0c68081008a232c01a80410236032c060837903ce237436584b11a360ade37b8403171905ee0078005001a21b44e4818d030609540c7801b11aa1b644438753153203a41e784b51102232c01a875f0eae1d943c6882d17f2046c0bd8b068037003c002800d105a21b44e486d910f6299c40b8ab1110e1d4c36980e90926136c17b80f50036126c1e8811d031a143441680f50db221ec53382b709521d8c16644a9853620b21e8c00f105a272436c887b14ce27040078005001a21b441689c90db221ec40b80f50da603a424984db09ae006c24d85070a0a291c5338ab105ee207c24083cf063a0f4446e83c30d8a1f943f387190fbe192c33488e1079e1b64441879310fa2bec02280431186232c2f28ab90b6e236c2a885cb0c2612a42be868508220e6a1e8c00f139220b436c887b14ce03d436980e90926136c002800d10da205c00d8a4707a2126c28683cf110a20dc465859904aa12a4544818d0c6116665f6882c87a320b42cc8bec803720b40078005001a21b436c887b14ce205c55888870ea60bdc1e780f5110a20dc3558bd1059a0f44286801b031a18c408e401b84aa1b644438753119600d43af87570ec6046408e801b00991d8e4658255006a1d943e5818f067a100e18088e887a320b436c887b14ce1aac5e880f5059a0954236846f0d4e003c002800d10da205c55888870ea60bdc40f83cf0926221441b849f07a216640f3848708060de425480cb023512a6416801b003a2c22201c8c3006a2e8c201801b156d121e0c687b487a3095418e83cf0db221f457d80450086)) (q (ReplayFast.packedGroup 6 0x132c3d8416f82de1eec4c8416f82de27f41b283d5927a0c544fc4365850a27e418b8301123614744ba416f82de1a845798c5682df0d944f585c102de23221b2c36513e217144648a6910f62b521b2c6d910f629a455888c90b9227440f786d9110a20dc43d88170bd627f447088dd11fa0f544f0801916b20d944c848e19906083a46ec7bb05b626423ddc30b13f10f5627983a707aa13145c1808108ea13d43dd48c9885e10cc2d0486d887e14e23a4c1fd17cd0ec619883b08cb32e8c6b9462f91f218ba24bc3a70996125a13dc27b047d09e614382790111122624486590e9100166998004841f083c4918317143d083e6ec899911ba25f410782dd1439083e50f88c904b6266414280591406233443681db00d208fc10d820e91bf077431d85eb0482098434b48dd8602287a46dc2ab06ae1b243e34247843618dc12348c78e4634cc46381fe91af1a846a348d58c960f2a465c5f1173523264a28315143d231e45b82828f630e9c02e87b1134a075c0ef808110f211d406c84908713158c1c448598a06159c54f801082030f1c0804835856e1c42416c4db06f11e5e25a85b689ab132c26a4751866e19545fe88c48e7f047c08d818716e919fe6e88b5303da03bc3cb464389460bba215c23104561a1a16fc6510cfe081a137c6d305ba0b844cf890703fa0ebc51a41c180962faa018c2b1043a0702013c0271306267c0188a330c8628cc16f826f002e10ac212864505e60bbc10a834506de0c5c49480db0a010046008821904b639aa321c317062a24a412d894a885722bc41a433f88ea141c35d42df946609bc5c5860908160b7c0988d8a85bf28cc1378017067e39aa137c2b10566005a018ca350c22267c39f826f081610ac3a882f305e21acc35c8345146620b442d831d12ce001c4cf8a3105be043c08588591436131c248836d076600c4016823f0c85216651a852d0a5210d45f88a128ea3267c39f826f0ea20ecc018802d0c860a1411f47518c2210ac4b38a33146a1b942fe820109ea286c37a888d1126225c40b8ab1155e20dc42c86b91bae1d4436c8a308ea328d451986e502b2237c4e184b70992133450989db120e03d46ee850b0ea2329c19b849b0a620efc236844290b328cc3038dbd063a376c50984750db228c436086ba905b038c6c542df94620b7c48344238846231239fc60904df09bc1004027933e260c37b882d0e7e35b451980271b161824137c42504dd0016002885886cb00141b243a1800a0e82461c0051c310df6002837c9183001451e44d5800a135245fc005167d1ec600287b08bdb00142f6478d800a1e3245bc005166122ce0028caa8503001414048af800a22ba455c005135921fe0028b26870700141c14389800a0e22203c005080d21e60028b02881300142044387800a0e1a43ac005118109ee002827a87fb00141fe483b800a26ca1a4c005069120160028b208fbb001457f4283800a0a0a13ec00504f91da60028a7a894700145244497800a2b42044c00501110cfe12d880484031f74494402794661c941a38dc905e21acc01387190c0a362c0998834804f00146e482b30562005c51886b9068e0bc4519861109d605cc5438839084a31a40138dd7029212d410086d913b6172443e823715f60c544a58b270c6e1fd45114027800a038c1d98031004e190c593833e8403128c24b82010bbd01fe002807e8e7f267c1a3873f0ed2372417886b310761c523b4c99f068e1da438b8715108b0dac2af4769933e0d1c3b4873f107713ac41ac42518d11da61a3873f12b21da2416c99f105a0b745184769884a1da4634482d94120164519451d83561472402c31512951f7618b8a328fab020c2b2858e8fa307c41bc4321864228220a6c955121e05344b341598a1e056429a47cf896a129a3e5c0c719a112b657e84ac8c1719b41a78716801f17341c8861d001e1a8c35387d48b2b1654422436b8b2a182a012c36b00491f1e2ca87d08467165411947af8f5e00921d8c3b100490b3e167802485a30b4401247b59b3a00923d4cce9004906460c8802489a7134c012478d919200923b1caad00491d5e5bd80248e9338b4012471b94a20092368cc3b0049125e24b8024855b0ab401246cd99ae0092311c6230049156e2ad80248d9721e401246c58f5200922f0c5e10049176e2ed80248d7f2014012443b8876009233dcb4b004919de46b80248b7316e4012467595720092338cd5f004919be6a280248cd729940124669974e0092331ca9b004918c658d80248bf734ec01245e599e600922f1cd310049177e4e280248bbb28a401245d996d200922ebcc35004917565c480248ba72d8c01245bb972a00922dbcb19004907ce0f980248b5f16bc01241f183e200921e3c3c7004916d633580248b6719d401245b18cde00922d6c6630049166633880248acf159c01241f583ea00922b2c5d50049157e36280248a0f1b2c01245038d7e009226dc5df0049135e2ec80248953178c01244a58bca0092206c6cd0049100e2eb802487b3177401243d18b2a21d21e6c5950ced07de2ca81f6879716ec01243798b6a00921afc5b300490cb62db802485ef16c401242b78cd200920bdc5ad004903a62b280248107157c01240818b2a0f3203cc5950cf501162ca85fa808716541e540418ba6009200dc5950da1003e1c8872913c6) (ReplayFast.packedGroup 6 0x2e8c3a245898352022220cc58908321a52039c4bb00e501d625182ec80e7115c28d80730c1601d41074595852a165249ec5f705260d82493c08b0f5503de07b849c86070c0c4bc492385122df248dc51b094d24161ff840b0c81211638a82ed108a1c5a47ec27d0d3523ae0cf81b1011123a66dc86dc91c317dc34b48dd88ba083a464c63d0c6a2242463c5f711d122fe363851b0e2922de02d820c914b0a0434e48a390ba197a41ac6e50ee520a62758528903306c414b83768fff157c41a47cf8a0e11d43e747fb87361fc63f0842e80930efc22287ef0fe233fc24e849f009211bc286874108591fb632582f68c5f023c0ca407180e218ba39fc0710e7d1fae038898c873b01c41ce47d780e22652066c0710199021e03880868beb01c42fa461380e2184a1b3c07106cd1ec60388a5c8f5701c445147a180e233aa3c7c0710f550cee038833a832701c40c9478d80e235523b2c0710f411d860388d4a8ebf01c43f6474b80e235d23a3c07119d91d160388b8c8e6301c4636432f80e20cba0cac07103291b460388c668bbf01c455e45d780e21d122acc0710ff5150e0388bee8a3b01c43a544c580e21d92219c0710ec101de0388076886301c43af442f80e22eda216c0710e8d0fde0388b7487eb01c454443f1819e29c21eacddf14150ed622286511a0a08b434542118d520b1422541ef8ca609b4345416f80e220a441387e70ff60f042ac4075833e0222038c16f00e101ce22c81b1041d01c646e89f500e227ac28e807113d623744fa84c513c210bc216807513a2173c1c883d70fd62ac403981ef13f901ce21688dd13ea01c44f5807513a2173c26289e1072210bc1eb87eb102e0ed428380731192114415b8210876b13145ac89e084230f5428d8543191e1ffa03ac0731192115a039c4c513c227e403a84db042227441da89fd0dca07bc55088a50f6201ca1dac3d513f2248c2eb421180e227ac46e89f5098a22fc4f040759192136c1c5807107aa13144f0841f076a359410880750d3a0fc426888fd003224121f8c4c513c210c421783ed078e27942338cf11032297c2424075898a27844fc82b70c0a01d2108c3d5098a27844fc86950da216b403ac9fd0ffe1b94550851708f6141c1e384bb094d01ce1e384bb07c901c6463840307ee0fd41f8807500e601c410889b50a0e0f1c2dd81f1119212ec3c789fd0bbe146c253847b08fa0e1c36287fe842313144f088dd042227d21eac8dd13ea23241ea871d124d0f561fb807100ea0fc41fa807311ba27d446487d713e210cc63d83d513a213144f089910e62006447e8211136a05bc3c647d791ba27d439089268a3b10cc4f844c591921312219c5cb163a10ca262c7d7098a27f439088ea886727e4219842d0c3a172c34244c58fae14744fa8725098a246a3ebc8b707aa05bc47089d113e2115c3eb85d7124f14744fe47d785261f5a491c29305122644187893c923726440fe89fc920b0a4c4c848eb93e223864fc83f707ea0fc403a807300e223741ea816f13ea274448288e10b9631ec2ea84f503ba322c18c893c91c310cc21688e111d524161ea89d102de27e41fb83f507e201d403980710c22187463d88f98806020c5a748a18e022bbc45047cf878e1f3a474c4570d3d231e1ea89d0917f10bc21688e88acf159c0f887ba916f23744fa47f38b6a1a721cec18907390d9e0ab83668eaf0d8c02c415f82ae057a154c3ff05511cde3ab80a28b870d1c46343e18b860f8239ac07b117d040626181008c171c8c30543fb85ca0fea399c5eb0fe514b629687348e5f14b4397472d8a5a1cca26ec52d09b906ce29681b289ff14b427f44fb8a5a13ea2a7c52d0e6d1186296846088c714b4231445f8a5a117a294c52d0a51149e2968526841f153c10741ad835a083a0d8c1b1041d066e0cd820e833b0674107419f833e083a28bc517041d13be277820e89db13b410741af835e083a259c4b3041d12ee25d820e89a31344107454b8a96083a22ec45d041d116622c820e88af115c10745418a82083a29ec53d041d147e28f820e8a331464107451b8a36083a29fc53f041d1146228820e89e713cc10744f789ee083a390c721041d13d627a820e835306a4107453b8a76083a395c72d041d151e2a3820e8e4b1cac107471d8e4a083a25ec4bd041d131e263820e835706ac10744c58e3a083a141c4c5041d003614181ab0e4622dc3058d330d66069c321866d001a2a1a3ffc0150026002c3ff48e197ee1a123ddc507078e0cb21eac7bb0c2223744fa890507a91eee46e89f507aa17440b788f90f7627ac366893d0c4a27e23ddc61d13f11b360ee802487ab0f5410783cf02de27c426d878f13fa0adc3908a5b0d9a0f241bc81f30bc602223c7c8dd13ea147636c887b156207ba1eac8dd13ea10bc21683d5071614744f885d111c1147646e89f502de1e3c2e789eb13f219a428e478f87aa0e2c217842d11d61e3c1eb43d582de1eec4f5862307a924162e888f9963a31fa3ddc8dd13ea173c3dd88eb91ba1b544fa48e98b9e0e44470c8e107ad232646e88c913e923863c786da899f133c10748dd85c223f436982dd11b905be0b789f505c22382472c0f5093d23860b789f505ba23f40b788dd932207f41d789fc82df05bc10788c9886210b469086d88f7722143d8c8371905147618a893c86cb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141c60642538bd62e0a06acbf30e7a03541298b068377299c14d8bed118a0584219842d0f3e1cf40c581ba90c703c40ad850f02cd20a622b820e8207006408147eb83ae25fa0c7c173105100360c78935031224340c1818d0f7a173c36a88830f2622c4499849912a200344a5861d088a304c34282510ec9126645889370f7a271449889951282279414d86d9110e2a642d58885106e21f4536887b1562299c05886e50fa61bd40ac861d0c52252c49c88530a6214d448b8c011b2e147421987eb10c61cf44f0849903ce2fb24f2c5cf05361b6443e8a6d110e1d4c43d8a670002030470080ef02420c0418588d106ba095428e80770e8a1e6c37281ed0aa6203423889e38fa61bd431485428fd70a6c3fb8887153216ac2e7804b022a1faa4f0c9c512620a6c3de87f7110e2a642d58885106e21f457d875310f62ac42e78481126e22c407789e10222278c3a0874307ee1ba44ce8951122e14243c7876093c72714498829b116207242ab857f133a18643798951127214d24f0c9c5126203bc14d85ab126e22c4583811f133a07240c5852f12a20fdc374891693b733bc4e9c79908591fb62b18c928c8b020c2c78591008219122c3c29b1019161630885870b0a1fb434249d18abe0bda0dac94f138a24c43de8317133a24340da8950933b0c5c4ce890c8c631c84318499d933a27ca374c6e70dd210ba4d2c687134a1a124cac99506c601643de49cd812a32124e4c45709a2083a153c2a71965271616989f28b2b16544a549b589b61a724d9c72b118d26b641a8651189605944d3c6870d0a093c4d2c0990ec926760068d8d126526660f18adf03e92656185893493270dac176497f83be20222b3c4a50acd25362b18966927f14243778d4d122e214c0ac81928d271e9c405888d160e12343498d58923717d4683489b913614c23dec94d05ba0b8449a88ef03fa0ebc4a84473816603d42394735896a010a22dc45b0e691e462f8828319ee0cac2768b7119511dee2f88d0a8e4f041c2598ab48d430c5451b4667964637d2300c9d3132d167e18a89de892b171432887730daa1a8455544878e5628c2236c6d514aa2ec220ac30112fd104e25984750d8e246a0d6c41508260f5a0cec1ad033a02220d0c479070d035e06b884b100a0d641ad81a10a0110c614d872687a70c0448541fb8eaa37420dac0b109e9025e058832711da03d436c887b110e299c3a98b53122232f44688bed12260c740f18097023a011c0da872b0526165c40c819f011224b418a890d042a0bc4134866703f61a3c102824083f708541068b0b03b622bc3a68b46836b0c9c47680f50db2221c3a98097023a02c443d8a67197a234419c88ad066e18bc06080cb090e2a6405f881710fa297c1e9891f17da078c18e8b531222220c3c98afb122a124c37b8929092a10c41fa842d03f60f3c3a08925079206d40f384d70cea0de43598b6b05da1b3459e44318122024c025868b1232192c37f8651094a1bea0fdc42d08621d043de81b90afe1874310831a812f02c419388ed01ea1b6443d8a67197a244c4688339115a221c3a983370c5e2a6405f881710fa297c1e9891f17da078c18e8b5311061e4c44287ef122a05f408a8195012a025c2cb8929092a1a34345864b0dfe19442ff849b0df611b425284d7123224941ee838f0c3a18840fd85428b2f1cac53b44958b9617142e8892512320e9c14185d50922343c23c8670890f0c9c47680f50db221ec53388ad11a20ce4443833701621d4c65e82bb0c5d0f4e07a84671742033c60b8b070236046401183d3011e0fd2193c2db13d90b0e37686010f1104de09b82f081f3115c34a40b1816203e419382c3087f0b6c4d142c38162043c15f829b0db221ec5338801110a20dc07c850b062e10fa058c0b1062e0b0c07c86d910f6142c15f829b14ce20044428837087f214c19b8339064e142c0c9853485871b6443d8ab10a1602c46cb8317057e0a6c5338801110a20dc443875318aa205c43e80f9087e0b0a221c8f311da1dec49f40b1857e0a6c36c887b14ce20044428837110e1d4c558881710fa03e419b83390a16242c07a8a8f1026121c5f6849b093e01dc3518861194e0b0c2cf8439016217f432f42c3902e142c07a8487093e142c40b82c314d2299c19b83390f22110c2cb859f092910fe07c833706720c9c285885b0a6a214c29885ff032610fc07a8b1f0bbd232e0ef88ca90a7264c29a46fb83c60b1c42983788b37020c2c544998bfe197a161c6ab0586126a24ac4950599110e55888170a161a9c2218498892b125437d44438d42166c65340b18ba2392405840f9977e142c2498a67102e2ac47318e4114822cdc3838b5f01f21a8c37786ed05921b6424c8257110a167c41b84430a61264e04b85308c5f0464317811a93231cac5654989811e1d1213dc301062e360c4c4827b125d263631d871a93030acc32181350111207e1458da08d07086c31b8561048e09042c8828b0f2909ee12d86830802102c10d8e69103e01a40ed827a8dc31b84248468386c61a0c16e8a3892fb033c6f386a5123a2f724bac0cf160d1a0e4be868309f225d24bec4f112eb28ec02c8a0e845b1a2c116868492cf17c458641c78c5a186c0e340d194be2bec242848d08d211ac0688483038f071c3d8495d94be2bec64e49498b921fe41df89f6928b) (ReplayFast.packedGroup 6 0x2d14006463595c20032032c0650019018e031800c842f085c006423b84760032109c2130019086e10d800c89c718dc0064453844e191a11cc239001901a6034800c843308640064285850a0032111c227044506f60de800c8487090c0064245848a0032036c06d0019019e033800c87e718fc006424184820032124c24900190f3631a800c851718f400641db83b600320eac1d5001907860f0800c850f0a1c006428985120032100c28b0019005e00b820086cb0c7449384a2854b02c4398426f84ce0f320a5c6d9110a20dc43e8a5f110e1d4c06782a50295005e12e8017141209bc518875714650a965f1801d0899009e0678bdc802f0d9412e8a3312660d8c1728027119a096c152801686cb0d944c1425d84ba267a1b2c3011465085610a800c85af095c12c88c4847f0594229413f8be20d92095c23f001901562838101078e0174252856700aa21e2094c2d712a902be23485090dde0fcc45086d50caa21ec43e88851562138c52f883702b21ca462284851a92214c29a842d0fbe1e0c010813f015e1d04094812a92ff19442e288a092a31bb4644427b84f62f9a3ecc47509661b1c28d84aa8f4b23b407a8920892f1ad4356849687771f6400643a5874a0eea0b9cb6f02e61c621b3c5530ca221ec4418a6915621e4c67e8a450b3a0f041b387e90fce1e9430986850d0e112413a48d594ce2ac46e8870303c623524a6c07d010a06ca244c5f70912070c45b446d8b9611b231cc2a31019021e14d85cb0dae221c54c8e8110fa2bec43d8817188e397c695857f0aae021a20cc0410c721062338c47508f206841e48671129918ee31d800c929f22ac35d494b953a0032128c68d04a21a120cec4570339178e2f58e78826f0d1409b4167856e178c3ff82810a0a312434e415b9562299c28783391922056c0af8166905713bc415494788ce03d453e8bd086f317ec2d6850707920de20ecc1d90019250e1b98244870b00540058013070925063a086e892771b4c36086bd03fa265a49ac31503bb07740064933862a0032498c3fd080e13ea415c82b18d524362e8884117ee304a477c50d02ae14da458c50d1c9906760ce820e901312441c58d0c8fe3221441b887d14da21ec5588dcd0fb51fae37286550e06093c345408f888a15642ef87e5078a0f6c04785388e53245c42984328dc71b0425e86e2846b08d400646a787221b9430e87290dea1a9c70947bd868e1c4a3c0c74f18b901261df87ef0382207407a81e703d201223b7c61d18250a36146800c8e970d64176428f851e00323a3c853122e200a1bec47506f91c1e17f8d4e8e0b0dec3f8839e8c4f12cc54b46178c3618b42ac44e189c214c22cec50919c1162623487b08ad3096463140d18c5a186c52f85cf07223204068437d89660df20cdc19b0b11029e053846084e309c45b9455d8b9608da24cc1d712990ec63c08ca6872b0c741a0843512d10d9e32883c10fd21f9c1b38b4d0d0e0264220851d06721d1a1b3c6170c4e21dc670842e86470b4c4af42c38ba21b5c4418793110a20dc43e8afb110e2a6443d8ab114ce11140e686211b9e311c11b857f11ae1d44346838f072a155c138874b18121cf43828c5d01820d9a129c66712d108de0e6858283731bc41d841b58f1a03c63fb887d14be033c191400d965224d43de89c5126222c44a7899505b623bc14d8d8d12661c1c36c887b10fa299c558800d0ada06d418e834709462f4446282cb12a2022c07780f10dca3004381850904ae14743b7880d058616740dc855c836b06d449d894f132a250400687bd0e0e1b644418793110a20dc43d8a691b1a24cc4f08b29126a0b6c47788b109f213c44258b8f0ad215841d98253129617445dc8183031a1fac5a0859109ae184460982371a861d92129c00d129e26544a08d8d1266278427c84f1171e15a41d98252801b253c3838b29126a06d449d82db11de251c0068499129626744a8400d836a24ec38384450f7a17444a789c512621b64441879310fa2bec44387531b1a2ca449a82db11de22c44a3861d001a304c34289bd04a2048408f804b0ec915a64f0884b101208861588568836b253c3de87070442250c4e28931016225fc4a08b29126a22c46c681b50db2252c43d888710fa0b6c533875315f623bc4e080f517da09544f2890d128e18744c4c9bd024204644c4811a921b1ef41108943138a24c438380b112a2253c18b890d1b1a24cc5948935068e212c4bf89410fd617c44a68b41101127963de8221128627144988707016225444a78317121a36344998b29126a0d1c425897f128206d44a585c50b96251c3f585d48e0f25fc4a0894f09ea30ca110c221096a1c1a398c189019e0a6c36c887b110e21f44428883073a0824533886315321d4c52f88370f2616ac0e4848d188a030c22685390e621d042bc84490ea210b2110c2210e0f25fc4a04595981a29ca110c9e11b1a24cc11087bd165224d46c68933129e0c741a384a3177e254437289c512621ef4383879f106a16524f0c90d062e253a383cb29126a253c4ca8941062e2434180893306e2088623a87071b7e375427c8b8f10960bb411088088e0f0ac41598dd510110da62e28ab114ce19443b986a506d20b2c5e0870692ff26544a7486383060ce4431493783122db2293c4eb02e705cc29348e18cfa2b9c470479f88ea)) (q (ReplayFast.packedGroup 6 0x20d2070c0771256040418a801f0db221ec5588d610e3a24bc41a8c4b063a14140598d610216247c03b892b057e025c49081dd08ea12cc16d8791008620ec31380b912b100d603b892b0202171418a801f0db2220c3c9887b156235841b188ad006a1c74070403580ee24ac08085c5062a1b64441879310f62ac46b08363115a00d4070c92f0dca26b201ac0771256040433e8315003e35841a388bf11b6248448780e1123200d405240e1921e042c48f807712561b6444387531ac20e9c14181d9092202fc070803f11da1e9447f420180ee24ac36c887b1562358418e8347180224ba080c4af062a042c48f81010d7211dc23c81d900222eba080c101125e1b9404181ff00ee24ac085891f0db221f453687ed0d760acc4128af5138904060ff801f1ac229d4048c71d020219bc0bd401f8216247c2b68d61062a08e448c893514ea1a0c100863b07e62d1c23b801f012207fc31180830766253a00fc239123201dc4958315040218ec49485d10c221b644418793088a1a14325890d126a042c6b08a750d060fcc5a3887d14da1f6c2b68885106e1fbc1b188ad068e16a449083c9003e135c04189d0803f111434282510c9a101467f801f1a6a1c143b288b910d9080618a8d6114ea0a1449a8239123215b410086cd0492090410a809f06d602441a38135104a109c27f84e500561c62048c929088a01dc49585c90db2220c3c988850fde21f453688870ea621ec5588d6102162454456892f0dca2d343f8897f0ca21fac16d8c870c2a1a2c60488ed085e063404887e11ace0e7c5ec409f850a092439985eb0f2a252c2c5809f0e4627ba100c219056201d4100824084730c540ee810b123e0c543bd807712561b6443e8a6d1ac2042c48f86110c760fcc2718b4709ca13a411c41d98216247c35a847708f2076441289c507e6138c5a3423990b61bd449786eb12220d1c4ac82f10e3208e41b585d481c3042c48f83a701c2036418088251222076410c887482731474417413585660bb41778215027204d4044873104f2019c12441ff881a052c48741bb88ea1e5a0bdc3470e3a23ac38a817b187904061a3871d03fd0176252805d0ace040443c417b8a3e1952085c10b1226006419388ec821701dc085892a82cf16d410a85dc829701dc495855f0a0e24bc04b892082171d5c49640b385a6243a052c2db11d901de36982e105ba23b448983af03fa24ba038c6f5062e1b6444288370fde21f453688870ea62a6443d8ab114d218a430c86f30c3a22b448a8301062a056402882a101820af42b885770af6203423784710166278c2ac811902361d6c3f28729031a14bc0268c8b07ae0f1432e85690e050146558815900a226c4284859d04b21ca442980770e7a0cec43081bb03ce197a028c42f053e1b64442883710f62ac40ac85590e5201c41048938800f29d418a8317079a0a2c5a387fd000e22bc45582ee800f0c5c1dd8a75062a0f341458b47000e23ac10a84e905e1001e1dd82db129a0c5418b867d0e9224ac16d88ed077605f436c8887153218ec49282d313e216ac1b1814d0c2221f457d887b14d2299c48a817b00a205b40d9808b13ca001a028ca7512b20c5c30887491256049c42d827a800f29d40bd8959062a0f3418b828b168e19f43a4892b05b623b41dd817d0296247c23b800706c60b4c0a687fd0db2221441b887b1562299c146807b014a0144085837503c607dc34e8bed02ce192c2d787a504f612c43728aa682f70c541e6831705162d1c33e874912560b6c47683bb02fa052c48f84770db2221c54c863b124a0b4c4f885ab06c6053453a87fd0c2221f457d887b14d2299c48a828d02d202e427581b3011602941ba89e50d3a01440f181f70b5e2fb40bd84b10f4927962de84db137a34ac2a987ab173a07242b483f68d5b0b4c0a643bb8e920c5c4958315051a0ddc3918d3704f50ee60708b810d5a124472b83b9049107660ec83ba932316b44c8445182c614521dbc451076d039645582f4805300a407247498cfa0b7405189e50da61d224f8c363053605324f7cb490d3127ae13d8a3a88ab115427d49e585c219f416e80a313ca2cb24f4c90b003228324f2c67d05ba0ebc05149e1842e0222005c0150015250e0c686d08bc71874686400b8026002c72a400d8bc60032322c9430019089e11386448f231e44006498d931a003247ec8fd00192326464800c81af035c00646838d060032491c92300192716711800c903f207c00645c3844e170a123c2470019216642c800c80230044006427984f2003246fc8df00191b36366800c8c47188c00645d98bb20032028c051001916362c6800c8323064400646778cee003221dc43b0019176e2ed800c8e371c6c006403f807e00320ffc22703fd02ee05d800c8a231444006417582ea003217cc22705f115ae2b5800c936f39dc00648cd919a0032195c32b00191cce399800c863f0c7c00649a99aa200324b1c963001926761138b3885730ae40064185830a0032280c50100192656734800c9307089c4f9493399ee0032334c6690019096e12d800c913b306400648899a1200323fac7f500191ff63fe800c90ff089c4d447df9a3e00320dfc227037d1e0e44e800c8e9b22240064731936e003232ac87f0019191e3a6800c8c7f3014006463d844e2cf213ec27d0019169e2d3800c8c6f) (ReplayFast.packedGroup 6 0x2961d384d501b211e4665409f84b6001202ec4c30a0e017204bc7a909ae07d4041840d055a2e1c338408f89ea001203bc0691c7e0612033c0d3188900a60d58004803f242c50b8b85130d00166b080a51ac2007c03b892b124a1b644438a99000a16ac14d80b2800b00144948d61003e0fec4888077125624942e586d910f6299c085891f122a00a418e83470682027c497890f012e0a6c1b2892103fe11d425985950dca24b2014c0670052023a04fc0771256001449480671ac2007c1fd8911124a172c36c88830f2621ec5588a67110e0d8c085891f122a22b418e83470682128c497890f0116025c431895113620a6c1b288c511a2248407580ef08ea1e5c48c8445000e187c2ef81e50f61023e00289291ac2007c1fd891100ee24ac49285cb05e2256410a808f02f624b449780918c3a1522047c0051252358400f83fb12220bc403b82d3121e086c4ac892b124a172c36c88830f26221441b887d14da2bec43d8a6706c6042c48f8915115a10dc3e9861d0fb601cc2a4870b125e0aec09089a517ae226a038c64f011d00a66b082d3021e00146b0801f07f62444085891f00e21ae415982b105d62094048892d062a0a140ed824102562414014802d027612440b4854706ed02460338d6107f6244415882b3104a0bac14281db048204ac21484e909fd01c648780051252007c1fd8911124a01dc49586d910fa2bec085891f00e2052c6b882ed042a086c048843700ee24ac0028929003e24942e586d910f629a40a58553148a0a6c0878d6107f621f457d88870ea60d8c456861d013e24bc36389210f4a2624086409f80ee24ac0028929003e24942e586d911061e4c6b08363122a22b404b8d0506cd024600289291ac2007c1fd8911050a01dc49589250b961b6443d8a690aa62914441879306c622b4475892d0202187449788350ca20ce44d24071821e02e4487807100ce0fec48880771256042c48f8091125e025c4908475096612ac275883909e61cc2048c0051ac21c743e3809080e3243c0028929003e01dc49589250b961b64441879310fa2bec43d8a6700e224bc496861d062a01cc04f89bd0241027e00289291ac2007c1fd89111b92086c10a807712562494496861d0db221f453687db0b96220c3c98afb06c6245445689a50c9605cc38c8b6f0a4a20e45a380890156103c04587d680e70b5c343824d049e2312038c10f0172243c00289291ac2007c03b892b124a172c36c88830f2622143f7887b14ce221c1b1810b123e245445686f7012e218c0c7892108ea12c425583bd096a246422282c30382001c30e892c800f1d443b2868c800b35840598007000a23b2003c2db1ac1001603b892b0db2001c4438005125e24b400f892515320a6c2d586e510fa29b46b0836300e1001e085891f00ee24ac002892f012e248423a80731ac2019c146892d04f6244400f86d9110e2a6439584b30b2e23ac0038215118e09040e1895b1cad01ce03b892b000a24bc496827b12223584085891f0682128c100890f0a0a025c49080730e5612cc0d888dc80e709ec4888d610946022c03b892b0db221ec5338341121e0014497892d040208fc45686e515620c7438182d70a3a007c492887d14da24544d889e280cf0c54496400581c2358417280b3003e249403b892b00ce0adc2e086d910f629a432580051242154c2d181e3178638f433680731ac21c8c37b887d15f6221c3a98a9914ce0d8c48a88ad053607a40f3829305b623b43d28bd10b56122404481530e8a0cf40c687c9023203043a0406780e600146b0872304f624441a387bd0e2e1acc29382ee800b027c6b082930d8e1c8c0ec8545024e14840028b4704f62444162828b051e019c1028248858b170c6b041d980ee24ac36c887b14ce358418e8347069a244463a890e824f049c6b0409f8d8e042c48f84751ac21c8c075809f03b21c5c25584b10e6a0ada0eccd610e461b1c075809f0a8a0a4c085891f0a4214945a382c503b20adc26d841c858b17dc25a83a1089e2d741f7805b0111076600f89250aa601dc49585c11ac21c8c36380eb0a4a1b644438a9910f629a4533810b123e24540218ab5097223b40ec864b0cda168c04481e3011609ec48884bf121e0b1416385ab0f5509ee180892c83b31b1c6b087bd01c1027e6b082930d8e1c8c03b892b0db221ec533810b123e0c741a387dd069a2444045890f05460b240f1809f0a421c3c11c827b00862ad425c81d911d909ee6b0829309b610742fd8b46847317dc3d641d980ee24ac36c887b14ce0b240f1801f124a21f457d810b123e245425a85f31232173c41685530b021eaa04fc6c708ea12ac25884b500861ffa039c07712561b6443d8a671ac2042c48f809f121e01cc18e834712220a8c16580eb05b61f643d240739ac201dc495809f121e1b6443d88170216247c16d80730a0a146428d89210f4a127c0ec8e3d0c610766391828308ae24f2039cd610e46007c492807712561b6443d8a690216247c305871711d6192c15b8bc300e6248471e82831051027e1698d6080e7104c0398042806b0e2c4418793110a1fbc6138584803f24b46b0801f062a00d4494872b051a18ec0ee88df013d040638e8c3c806b00d4070c3fb122100d618a8101003e358403b892b006a184437980e103ba0a14120821511d630f401f892f063a))) (q (q (ReplayFast.packedGroup 6 0x378c210c88d0de90ae635c846505de1e2418e889f182903362f78585019a32fc4c182b9065610841d1836717d110862c9836701750ae606682e10b0a10842f782d90086260c47a88bd12aa0ae435786b51236265c25e86e3094f14fc25340cd934616142f78315197e381419580cd025e04cc13c80bb17d201b412440cd85c2268c70284c1132e0c54051852d131e1114210804311ea033406785850bde15a432886e5158e0b6415c850512aa1ad435b84b10d260bbc0758bca8ad338142b482ab06ae0bba2b4ce0505c2268c2608997197e0c54210852d008623d406680cf0b0a17bc4aa869314ce0ae435a86b705e60bbc12f831d06b60224468827900ca03ac12484b109ea02ea15cc4810b1e273c15c838b03a600bc2b4452d93460b842c284210bde1d2418a8cbf1c0a13044cb8be505b214b42b585950d6e0acc15888cb1079165617982ef04be0f441ad808904f222da2b5c131026602ec2f644c191ea22f448d8a42819b262c45e86bd12761b0c066895488431614041856b1196140c2f787490b361f542108595078e13042dd85670bc207cc41e860508fa2fa42ad84f5094d16561c582e111ea033c45e899715ee17d4521456b8ad62fea2c2c98303b915ae4d189350bde12042cd87d50cd60e2c0e9802f0ad2080405d4569931e268c18b80a3019e3814099800506ce05f45e3426f8a4a09bc2914281850234b20d9c3cd11f9054626a85208203031c080413d827a06ca037c13d00dd04ee09e813a800b054400241a98352001227bc4f7000906660cc800480cb0194002414f829e0012034c0690009051e0a3800481c7038c00241a7834e001206dc0db000901b6036800489f313e40024133826600120a1c143000905160a2800482930524002412f825e00120a0c141000904c609880048abf1bdc397452d8dee14b22aec6f70e59006e37b801a8a531bdc29440798dee01e22adc6f70cf114ae37b852a8a8b1c644f545258e2227aa291c71513d5148638989ea8a3f1c5c4f5451b8a3e27aa28cc71d13d5145e2d889ea8a03148c4f544ff8ce627aa1acc35913d50d6e1ad89ea86a30d444f5434f869e27aa27ac52113d513c629289ea89df16cc4f54347868e27aa1a6c34d13d513ae38689ea89ab19b44f544d18cca27aa15bc2b713d5130e38789ea897f1c244f5435786ae27aa257c72313d5127e2af89ea892f1b1c4f5444f8d9227aa20ec4b515490e5601b862e83b30e540ec4419866e26e20d2ce630349100615888588217042c35e43fb86f61fea1aac5cd0edd0d4e0418418833b13440ce43078c42157214ac6e50e0508e614a823880230ac400842e9852626ca0bac28902e90aa6031856a84b71aa441841a38ac210720cdc7491c4104962f48124801b18ec006416b83be1b7a081c1031bf1029624b80a481bb086c17840d78336001203dc2fd130d01de28c89ea80d724243a4890680a7271c3a489c2809f0c24002830b009e014c03584370066068a035c2e1146d014e1b18e050612001402780dd06160c1c12d84010816086c4d48995025e014a027c309000a0c1c1b18e0504b60c2c4f48481009e233443580690872086c035808500f604bc37c82f102a220140b5406b860e0d8c702830b13d2120418484390436001412d88cd00a721ac034827a809f038c06d886a807710041544039807200ec5f688b480670c1c019830b1c0637e400c890b061200141b1825b009e38d4081807710d6399430083fb10960d4c1aa88c30a0100ce6fc830b06c60604183801912160c240028e0313d61b4c2a780dd04b6035c174849f1c6a21ac461806903b6014c0358e3f006604cc227842109f50ba606e825b01ae211424f8e3510d60d6c461806902a20ba413d404f84b638d406e89eb01ae127c027886a88ab01ec13c806303b6092213ec64d0ca62f5a027c8c300d238fc0a8808904fa04cc22a804e893f08543a544898e4227aa23cc4ed05060e9c22b85e91c962e0c279838488ef146c4f5444f84f2258a02ac4cb00a90e96372872b10320c74381864b10b618441d242cf8db20b3c43d40a7814e1a52224cdbf000910a625d8517041d0f8e1f18698883b138c4e244139b6628ca206ca1707f702c44b543ef834600121d8c6e507621b621f6c4f100090f5e35886b50de223521ddc21511d600fa1d7c0c7011d0eae4f489a2874b117414b869a87431d2451b839f862e0d9e27780048677280407a895e864f16f42e087f2858b0b1408180f1131d034652f8afb01a10b1e3da87d10a0e0f220e3c1cf038d0b164cd810314090b0e2aa861b0afd037615982b101ba21ac18582db10790ab66f489a2834704f441540dd81ba068c16d820083470c1c06e406b82a2139403584fa81bb01a406e81a302a20bac71f827b84f2076c09541a3918609ec0d1898284f701a4102c1db136d080618a89a283ff216c4d141d983fa26820d5c4a305e1063e23a84b51b5506161f283ed074a3592068c0d1111505ee48b88a282bf08fc0af8c5c82e715a40b4c1651349052e27a89ec824f1d2400b410b8da607f44c7884f1275037e06f8004820305fc039873f1a6a0fd200ec6d9110e2a6414d82bd0ea6062408f801d0f9603bc442883703921cf449b87590a72112402640e18b5606d43c681c900e602e41fb80d987ea046a05cc18d1a6a2f8a059c3ab0ab5) (ReplayFast.packedGroup 6 0x2bec308895d0b0607341cac39f1191095e4ef8a27141a173c1c8895d14fd07ae2338add0db5073e23b84970a4903de04784ed01ee0c5c44440f7811e03dc18c8a2681ef109422986050bfa023c18c84890336184433e88e71396277c0bc80430aa60d5450b83e10ff20efc4a48d2b036e21ec12b8661039e205c42e87990e8207ac23780f686ab11dc24b8626867b12240bc40b5889e02d20cdc749146e0e8418a819a86230c5431d42e18c0a08020bbc72b0a8205dc47542d9893e148213ac103061a18ea00ccd89003207fa136c31113d109ae1a8834f011108062fb84570e562b220bcc4db093e1494290853d02f222920a7c489029d05de26a851e82e3002c5f4414f889e149209bc44f069a148a042c40b010a088c09b414795f21b62091c1bb02ee1f3a07cc3d90f59028e23a84b3092e11dc20e883a80b71414075867a805b0f6407c400f805a016c100800f1bfa32fc7028983024612441f6840109f21ae40d0874d0145048e7028cbf001e37f407180db107a13e41f681471b6a2fa2051c2f305da01a40b8827a805b00b40078dfd083e2fa465f83ec805b016c281800f1bfa102c0168e051306053a016c99b0716016c07485031346003c6fe80a3091e1aec0a58e0513061004159821b118220f41d4802d131e04ac091826b06aa219c57d8a6d0bc5065606d80e3107903ce0f4819480b7003c6fe8cbf1c0a260c1ca89831c0a32fc02d899b0402003c6fe80a301e60fb40a7815d89f22fa20a7c1a30022068473a410b880a265a079c6b11b56042c04740b586ae1482046c357132612f2030c6090491016e05189a30c3a154c2df80611126210c2be838b001e37f418b8e0509f2016a030c26d01e617e40078201196a1c7c16c89550146268c17088f5079e18742a985bf0e92262c45e83010fb610d435186e707d6194c0a78a67102e29a4030833d0b4a079c0468d770afa07441fd408d8a8625c43c3829b1092298c54c83170b561ec407780b511a2057409640618146262c3a4800f1346080407985f905c223d416c895504da32d438f861d06021f6c21a83eb0ca625b414d85bf062a154c2078441197e016c1c5857d1092211c4218a99082e21a42d5868d011a018413a875d0f45016e13680f30bf2003c6fe8201196a1c7c4d183150e92016c040847509220e561f680db01c6129a0a7c9a3086a1b9c0078dfd014603cc2fc861d060225b41368201196a1c7c3ed82d912aa0a6c2df82e1062a23d41e785530e9220fc4328395062e35dc2be840f0882070c1c5868d04d6016c040847509220fb40a7874d02550fae373829b079e18742a985bf07d62194541839487d70f3c30e85530b7e299c40b8a69148a16841de833d081e1104342886715f615f41c5805b87d60f9402d8462867b1b9c35186e90a861f9c3e683c1138222c419e44358146268c30e86f4872b1e9c41f85ab07f615f2136c0a30b7e268c18a82d912aa18742a988bd0dca09b40b4c651111a22545348ab10f2629146258169182909b66fd89a281e7010c4c780a30b7e15b40078dfd05b2255417088f51522265c40e81e901ea0efc4d1800f1bfa028c4c588bd02960c04427877d01e601243a287b911a108060078dfd096e13344cb88f509fa10d4051800f1bfa131c264898f088a268c26688f5096e265c1e488bd04da080424d899b0c3a0b644aa831506020e543db87b90f261dfc41b868d06ba1d940c18dae872b12a42228bed1382078c2f2864b0d0a2194438886f072a1d4c41b835d11de1d1224dc00f1bfa12dc26483c9086a15942818083065a078c17b864b0402028c263898f088a126c16c868512aa2194260ca6717d908060078dfd0992263c091899b04021302136c2d912aa09b45f6825511a109b621a849b0952140c051800f1bfa131c264898f088a12dc1e487b70f260944091899b0106130417b864b04da1a22260c435001e37f425b84c90792134c2548083170e20f428189a30d9a02ec180847f12d9126e4d180a30c3a1cdc4cd40f381e6126a25ec3570a89126e0c1850d0f0110d616c800f1bfa131c25b8997014613244c7884f077e171c22289a3099a23d44c588bd12aa03d440e80490efa07a43dc88d1086a0c043a2443591a208fc3a788ee872b2ac440b80f50a160e5424d864b1ab90e5640b8a6701ea142c21a86fb17d905de0bb85288573086441e4259826226a20d4c3f711a22e8c1ca40cd86720e52007c1a9131e03344cd80a3001e268a0d4ca4305c20a6c05180cd1336268c30e81a90572262c45e88f5019e246c1808b431c76265c3d9884d0ef220cc61784bd04b20b2446881e301d6174a12cc0cf0c3a2d0c4198c2f10ce1de43d9897d03920a6c71d830117461d14127825900e6095434485791c0211044a08acc897b16fc2a987ab148a251215cc9a30352028c066899b131622f430e86e50dea0b8444688991126225444b88f515622a644078793106e033c5ea8159188a30bc5668b65130615e465c89a70e0509e602d845900ca02a20d4ce0504022cac15c812f04f204cc09884bd002220f40348205011206a422c80a8897b015c253c01110790ae616c895505c223d445e82b91236265a15cc4cf05b2255414d85f9019a266c05186c117ca1c7c4d182b90cee129c35c847d08f60e1c4d486c517d1129e1e384a68573187437285530572)) (q (ReplayFast.packedGroup 6 0x13e41a387fd07da0e1a1cac1a7033202240a1c21502860bc206ec33d13360ddc1f684f90caa385c09780dc80c701940028133026213ec3238063043224c219ec33d14090e1606d80e310450cf64cd838506790d6e027835a870f385c398821b10460bc4034812f04f50e163ab8a2686b70cf41ad808f14090d6e02c8a26867b2894027832d85ba266a192c52306ee146c32a43118c0e1814331430f878e141c252832d05ee07cc302855a861b0d1c29042f98dca142410842f58a3e0bb4291836b093d0b8628f8521092e149a167c643025e0222160c0f50db60a5e53582cc84eb0adc34e845d040109b60d3808884cf0d6c12b417186b205c212dc1330262385c411821b00d2091212bc12f05dd084643d8ab1110a20dc0ac8746841f06244744201893e09ac0e341ff8a3601fa0fdc4770a450186030812a83eb0f045e141f1856e1482031c06303d7109420d873b049107860f083f3103d071e15b84af0a4105e665f89df126e05de16d890a82e3085417640e592ce158421b405d944e0174059808313be17c43dd8a17014a242c0b88a0d0756119c169896b01ea1b6c072887b14ce205c5478c17077a0f0c19687e9093e1e7416783370dfa07b4160825b101905c604185f1074e12645c3862310d6013c4d182d301ee25ac086831d06260bf40cd898680bb277c05281e303ea25ac02e8a170166242c07a80e480bb07d44b58a270be202944e588e700ba242c0bb84b5097628341d5817102f105de0fa896b010607c40f581e30b6e03ac072c6db098221ea052c5bd0b9617142e88a270106277c05280b3121603940f181f103ea25ac0e38177142e12ec0f585b701d61d545f641eb88fa232c1c341c78166242c05280c7019e06be0478a0c82ef03d45f687b314be294c4ef8a27160e070c5868a8d141902ce16d819c80bb02cc02e40e58b8a172c51380830b7a17444ef87bb142e0294473890b009e268c169896b123628341d380e50c4502962e889df0b96289c2e280830b7a05dc3dd8a17014a242c02786d9134621ec44382d3102e1d4c4b58813016203d424f86750ec60ef428b8c17087105de2e889df0b96289c0bb80a5814a00cc21f417782ee067602789a282ef242c2e285d113be172c51385bd02ee05e648581f512d61b6443d8a6703e207cc0f1808317da231407580f5063a285c3318179119621aa0bcc96b03c611f433d81790336261c0fd84f1097e02240d3803e83370acc09882ee82f30bf44ce898702620bc20bbc5c503ea25ac2e58a271396239c0b88a0d0baa0c4c0ee41718d020e720a7c31d068210c44b5413780ca01a425187fd10d60acc098864281ef0a6c00a40d1818e221441b80d10da2023c0c684470a710346249829b10fa2bec2a9858110f6299c3d5804b075e22143f7887b156226c46cd838f0ec102b61dc8d92805b002c107869b09ca14ac26140198e9228dc2b688e7001603945068019056e16b408189a307de00b417489de805b173c0688a7e803303945068749146e15b44e588e70016006408189a30e5600b44ef82570b9e0e4436d887d14be2bec242848d08d211ac0e38482803303945068749146e002c244802d13be173c1c881eb039e285a005c67d001600640568413111203dc4d18103061a023a07bc0f7084a006405682e118d503de00c80ad0cfa104c0cd88890c22095c072c313011d02b60058d3703350066005819b0c2213b41b3827500321cac0ff40198016066c308885b0032002c276836704ea13944d180ad035e2722056c00b0336184442d801906ce13b40cd861104ae18ec186843e80330d9c276819b0016184400c885b04ae0c4c31d401989da002c0cd86110032216c5064019801613b4009819b0c2200640568059121502b6100819b0016184442d83670192115c27384e909ca02b413385b504c2039425d842902fa34fc3a982ff0232261c07582f50d6612aa072c0c90102285c5de85c1144e0bfc6bc80e5130d02b60cd800b0c22216c47383670192115c4758429142e2a342fa801585a625aa009c3251659002e24480ad0026135400584e509da0d9c0ce826d0912004c26a80ad001613940ce836709da066c22b82ad002a04dc2148b0100b2239c50b896b0143246c485400b80261a44302868f015a115c244819b084a31ac1b082831122002c02c4013802613b41b3819b01420c2415640a1840202b2009c0ad08ae122400980a10d3a03dc14b876904d6146c28f40f7879a02b422b84890502146c28f835b05f102862fb80ac802b23ac1a781768027004c0568489084a114c2fb84570d3a0a340b84013815a115c24484250c6617a44088385002a004c34e838307ca0fa429d80a10a3e09ac0b840ad815a18ec33e831108260c4c1b340ad8336109430880f704ae0c3c0568605073e385a056c30f01ee28144ec86110336095c0bc819b137623642448611039e28445de846703d61b6c010838d10f621f4533881714d229b419e85e7077e141424e80ad0a3e053c18e896504220b240f387410dd21bd20bcc4890336229c0bc430f8912066c18788a7056e05e2187c611033603dc12b839513aa0e841e6830f00b10e860cd80f7072a122421283a1039e275c4ea8ad918420d9a1d0c0f7072a18440cd8257084a18141cf8ad8872b18440cd80f704ae066c36d887d07420e4418a83948743) (ReplayFast.packedGroup 6 0x3845198239177203c211cc29b0db6221c54c85ab110a20dc3a981c90576085e08c8b7f07ed03c614d85ab1a562b6c58381cf0c3e03a6060873881c30a142e0890b0db60b4c4b5829b10f6299c4e58887153216ac17a803f034e0664044817d110a20dc40b84d50a3e08e44ef8043017a285c27a82171112371a06ac49f01d2145c1af4067893e03a428b83cb0a8a0ef417d404d816a038450682db12160b8401680b501ba00544e588e7003a005c02685c10b9e0aa2026c29b1c76246c0c480d30db62ba41f8888710fa22141c881c915321d4c52f883701aa047c0bf80670099038607b80b5005a037417088e71396283407884af1466024c48580e1002903c616d80f0837b0a7414f8a6081e3242c50689cb11ce0b4c4b580e1002e06f415483af0c2203c20dec96b0536283448580cf1396170436d83f110f6221c0e88a670ea60bd401f817d0332069c08c808901ea13540de8a1685eb0c74493826a842f2224124824100ca01b41358c6b007e085c0cc808881f30adc14680f885cf00e407042e180c202d216cca370e9228ca15ac0eb01ea06ec50b426d833209b207bc31301ed0aa615b82b513bd09d618a890a81ef024c06e81cd055209d405a802d043a01dc00b83150c422bac47389cb121621ec443887d110603dc5338a9915f61e4c1698dcf0b5615fc138896b0182155c039800307ee1e6c0f68bec843b0c5410e807a838f0adc24f81c706a21da407c859e8403069c10042b5852603e211cc293095e17dc11c869d04d610f45d6851e85470a8c19787aa84eb02d401680dd04ea0aa20d2c745034a10ca13acae504ea0bf44c383131466087614984af068e05441bb86b312b2069c17682e1059e087431e4275839a09d2154c0b505ba1a820a8c4af068e05441bb852302da09b2147c25307aa2c1a13ac62b1a55024e16d80b4809b1d64413804d0a2a024c299426783ce1daa06cc12101b102d64c180b4844704c435d82ef05e60d64306822284b31024105c2b304b1080e24f847b09ea0f1c258401d818e0072070caeb11061e4c43e8a5f110e1d4c54c887b14ce033c2e5829b1612048407041ff8732074458241cf8aa60a6c0e481e70ece0b9c164415d872e257205ac04f005a03744d183a1016a268c7028317021e064c19682ab039e05720fdc6d910fa2bec4438a99137a373a0c9c00f05c502d64d18317016a07ec6fe81579c0a2b9c00b84f907da2fa43a683cd09a2091430780650d6e05c205ac1fb1bfa268c007867d0a9e0c5c1c2861d11ea2bac43e8a6d060225b4441879315f621ec53385cb117a07fc4c7890d088a2db434280950c96055405a895482ab0a6c039819302ae055416541ff813e037c26588090d7206840b883a9055107ee4d18059070907c624f81f0839f0d5c22441bd892e14820dac4ef05b1067e28c82f503fe0f9209dc8e3142a25a448d8a0a80ef0f0406e402d84ce0b4c016896b04ce01dc0cf831304ce00b44b58077033e04ec38341b1892e07ea0cfc5190146067c03f851b05ea01ea0cfc51907c9028e14283e480ef00b4133834700f61c1c133836d06de09ac18e802d05360b6c48580dd00c21464032807704ea117408680a9142e082c0e7828f06ce31aa03bc26706da0dbc135831d005a0a6c16d890b01ba01844e588e7002e172c0868a170406116436d89df10f6221c43e8a671532297c16581b50145018616e8a36805b00b4133806100ee018418c813b8a320eec01f82ed033e1acc1dc813a80c314641f28315050900b60168267068e01da016c31504ce09ac1a8807f069e0d341a3835b0a3201940168061039e002c0de406184ce14641ad8347069a0d441358061005a125c0d8807f01ba005c2e5861d15d6220c3c98203087a1a1432585248407019405484f70406092409586090c8100b603f82db00ca06c418e86d3056a117422d802d011e136215ac0dd002e172c30e8aeb10fa29b45a886f50d4a1bac664810d12f50186133834700c201de1828d4e80c3099c1a684eb00ee09ac0d8835100fe0d1c18a80650a7a13dc054820300c20ad21adc31704ce0fec1f789ab05eb14641ad85230d660bd21fdc26707de146c03f8519062e0f9209dc51907760bb417882b302750fbe13383eb868e26aa1f4c2dd1c4d028e07580a3141909d62de85c104e90f96014837687c314641a3803e87b3192c2a242c1856e26d2133c04f058105c6133817101110f0e0e689748783172c00b42c18582268a1dcc0770a450b0618b83b8817b0a6c5e882c101ea0c740f1851f017a20b21dcc08f07410ebe15b871a874337a41c241cf89a2073a1c3cd5307e10e1600789a081bb289c18b80dc82a30d640a840f9895e03e410040dd944e0c5406e435b80520d1c2cb42758a3209d219ec34705d90cb61ab85a681bb013c06e425b800a0bbc2138069115613ea102c133025e13ec04482150c8d0376513841501ba0e1c1ad82050abe0cf44cd84f907da0a3470b821b079a0044122825b00ca06aa102c33d013e0e144cd833d09f203741f68e1704360044102873105da0bc435c812f0292195409588c10dc108164cd837101bb289c20a899b01ba069c0cc80890caa128c10a82f102620504102863f104503765138415070e0cf44cd8a2701ba128c1b683ed09f2385c19680650436289469b8244870f289c20a899b067a)))) (q (q (q (ReplayFast.packedGroup 6 0x54618a801d03fa050e0308384827b198c18887bb04ca156a097c1fd025b0b741c2411381de065a082c6f10c7103de0648189020a1b6206ac3c700b72ac453383310cb62d4c1eb805a81a3175c3d88785025a2fd200cc3130031026e0c6804b088e026a05ace0101de07b41ae89d2816718b40ae409d854e1cf43d887e50cae07d200cc315003102061f681228033005c05a808100320372040c0b50166013c040809d0d5a067204ec01d002e03740e682bf053602c40ce88e71396242c50b829309b61b6443d888710fa22144418ab110c62a6457d87ef106e0f0c17e8b070b5628344c380c1017a277c2e782c301a21844316822901aa1bbc2ce809d0c96203434c843d09c1035606e862d0536073400e8617085e1ec43c787e504ee1dac1e281e503821e82068c0dd0b9e073446b857f046e0e3c04e40bd88ea141c1e384b5024621fc25640b58166013c04080dd016a242c4d186ad0b82073414d83f1035d02d604080b3009e0674356801d01ba17042a9804f039a0afc14d80b11a562c2456d86d70c5a00841bd887b1106299c01c8229016a242c50b8a0d0182099c39c873d0e861d0406840b5853603742e081cd07e203740e6801d0b821b5443e8afb160a0dec0ff855310f629a401e8885106e2ac44418d2b0c3618b414d8b09018a08a449f82670f610276558801d01ba15542ab878f12721d040bd859c81270cdc1fa4081862a0b62033c49709ea148a016c11f0232012c07a80ef098a1db200ec01d062e00b400e80dd016a03dc033809301021b6443d8a6706c6027405e8199034e0dbc04482d301c2070c06a89b7042a03c60a082f0817b02d416980dd005a00740338093016a03dc04086d910f6299c04e80e1038619f41b1828501aa02f403282490256086c212864081c318742e581fa817b03dc06e802d016a0d8c00e80d5013e0a1436c887d0c3a2bec2e58a4f137e0c0433e8887153205c414c82b30b5607ec0e181c9017a022410a89b7048201b403484090c8102f604f8153025e02f4428895f00d203c205ec6d911061e4c442883710f6299c03980bc81ab1b6443e861d15f6172c527830111061e4c4428837110e2a6443d8a6712a60e4c03985ab03f6072405e82bb024102f65338c2f07ee0692040c6d9110a20dc4438a9910f6205c5338017095e0a3404e830101aa05f40cc81a706de022426a851f0a0a14dc21e832705a6069c0cc808909aa0a34257869b051606cc1b7851f06c605340708b5704020a0427a808112e602f44bd40d5851a12bc1bb831d068e0d34135896f12a60e4c045806511a216ac22d87ab12e60b042e7843d053a044a04ec2d30071024e07b80b5003a024c33e83eb013a261404f80d50332069c1ba8373011205c410a86b305660bc4186814109fe1914095864103b60ff2078c0e30009035607b809f016a0a1416e80d505de05c417681310266019410d885503d62a1206ac0b501ee0a1404f82b310aa01a40ed82490256241410d842515090276180801c812703dc05a801d002e0a3407089aa80cf007418b801d016a03dc03383e901ba02740498901050a1b5c43e8afb01aa0c044798347013e038400b861d01e213e409e82b30e16217c0e18069000a0bac095413d85de0bb4099821b1c3503c61a3839481c30d1c2578151007e1acc0d3817081ab0c04221409d81ee02d406e85c10b9e01dc07c8a5880cf007405a875707d202d2026cd530afe20043c7401d809a0b8406e89cb11ce03dc05a802d00ce031c07088870ea6035438381c3068e02742578a33003a005204ec0c7021e0a144e588e706ee0b4c4b5801d1b52005c50b84970a4605b427a813d1112027412440e185c2037405a86db0fee1704154807681ab2a64583801480cf024c485404d816a005406e804d05c200b4049890b01c21b6443d8a67016a12bc03b8a3301e2035447389cb088a044c36c8887110a20dc3f7875310f6205c533814317da23441ae81e304aa0c745b688e70306045421b851d07b6019c6264143888a044429c41138db2221c54c829b0b56221441b87ef0ea621ec5338b070242044c5f688d106ba09544ed4113839203d4077873d0fca14e41e2811307b503564ef84a5056a2fb40f180d5086d03c602680dd05c2024c485802d01c21b644438a99053616ac44288370ea621ec5348a67016a12bc03b8a3301ee0a1436989cb11ce12041b18553148a03c41e78049008a285c23a81430386072415d8217031a06d61fb811b1b0e2fb20a1c497079e010c22285530db221ec5348a45110e2a6414d85ab110a20dc5338b070182050c5f681e70e8206d429c414381d6044413940f18aa61b6443d8a69148a221c54c829b0b56221441b875314ce21f407881c901b203040c58143047206d60c68183054606920a1c1110471036610b818d07ee0362078c29b0b5634ac56d80f10c3e0c6c1cd87e30f85038605a80f7009a0a141708093005a037416980e1028628cc03b81bb0332069c1b781b5011106ee485896b05362bac4438a990b56220c3c9887b14ce272c01f831d068e09ac00f88d10116019407581bb13be111414e8b070386072412483f7053f1844039429d8222051a0a1c3af09162222070c2d312d60a6c48589cb11ce12042e086db10f6221c43e888514ce2a6441b85ab05ea00fc0be8199034e02241258143130e) (ReplayFast.packedGroup 6 0x28dc011c019006e37f406e80230b9e01dc07b89d4804700dc00c8023003a1524506405b80e606a469a89cd023d008e00e8037003228340118dfd00520374308832105d2165c4ea87f7060221ec4bc8ab1074a128a01bc01d006e006402d41018da60b8a076c0dd0b961b5c43e8a5f110e2a64001878d0d562e841cc81bc806f007400c810313461d5c01180290006007400c810301ba00dc00b828d0e560b6c169890b029a033c473891b0a9a285c4ef84bb08ae17dc2148360806f0b4c16d890b12d603742e586d710fa297c6408887153221ec53380ed12ba0e5c1cc8c8111ce00dc2348c9481db00e414d878c8047008c00c8b0080470c5c076800302a2008c00b80e98e56115c00589228187246c00a403781ba2bac43e8a5f0186220c3c9887b1562172c04c82088047050c48580dd15d6221c3a980c9006e21f452f877111061e4c57d8a9910f6299c2e58151079e03b4074838705a6355c01181c9020225aa0a8c1431216032406e854d13bd050e16d80ec813303740e4801d03161cf43d886130c9e2544621868501321b4208bc8bd13162fcc5468c450f62265c2fe855b0b7103b600c801d02062caa074c78d0d563252071cba301da25443d840918e4a121a00cc01905b6052a010c1fd070900660a582dd0032056451b401982a203740488018803f152400e401982a2008400c82d3003d00661698018803f007414180dd15d621ec533896b130e0cc416f86f10f3e007a00cc90b02a203742e5801d06c6008414183cf0902000c47389cb12d61b5c14d887b110e220c5338a6915321e4c2d580190aa6194467e8b0f148a0d941de81e7008a0ce44d286110c3e038c0e18adb01d22c22071c2850506090410c83bb026a21ac02b83a90a960f9a022c43106d2285a00cc151003a03742e586d7110e1d4c54c887b14ce00844e588e700060a1425282b511a20ce419b808f17da078c14d85ab018e2c1c0e181c9041a00640238187022d00860a582db009e05640a181591346242c0108045011d036e06d80e310d5011606e81510b961b5443d8a6700060b4c01c888715320a1444187930ea6031c27684f31396277c4b5804518d60a6c584821b0b56070c0e48241053e05fc39f804b003101164e5801d01ba172c36a887d15f6221c3a9887b14d21b4c33e8045161e078c2a980c713be25ac2c081e903ce2c2439f81c31af500860a8801d01ba172c36a887b05a600844b5416d81ba02462e580910039057606e801d15d6220c3c9887b156229a42e5861d0dca000c2a98651106a05cc625415182a2056618b808e82a3005c093804f13460b6c16980f702a2136c00184f309da0564444899082b313b4635415181ba28dc485896b13be1fdc4438a9910f6299c4e5808f053603742d5872b00060a340638707160e0d940e183bb0016090207bc00b05d1034614d801d0dca037436c887b0aa6203443e8a6d14d2299c42d87d30c520be4108842f10ee11cc5e186ff059502760138087003a016e0818058804f2834013801d0206021c02d89a3121603dc356405b85b604a2013c087004e037436c84a110fa297c15d8ba8804f0a6c06e801d0db2221c54c8e81057e21ec533803910fa297c05880030206054447b809d1216285c4ef80cf054a218c1e38b0716ca311402d81c90636034401387c10aaa0a9c0c5409d8536037400e86d9110e2a6474082bf10f6299c01c887d14be29a405885530b82242c06783f116ca31140e480270139054616d801d0206268a043c01d02060e1416e8086822b1b94001855301f705a437a4087803a0314372808701ba094c08a861d0dea223444b8ab1106e056450589090c3a1bd444b8837185e224c40780c3112a1e4c421888d14ce238c4e383d505362d9462280fb00e61f5a08ac0871212094c50588e3138e031406e83d502a20e4408a4151818a282c06e80871212094c14d8e3b003a238c4e383010dca0c5c1ea8acd091a1864314880b102a2a64431828f039215c43c580d0822b037414d8e3b003a1b9408a81c90af615cc37a8b43111a226444987b30ef220cc44f82a710c6203c226818b0e7a063421686d10845045600e86e501ba25f419486190ade1ecc44f8115066e108a08ac0dd053638ec00e86e5072e04540e4857b0dea223440682a70b1104563728a9506521de4419889f0cb2200a07dc0fb159a12342bb891c81f715e42ba897c818b00740818142817b0224059c21505e1021e00e804d82062b5a001c315000500864c38a6706620df400f4019886610b439e879903da3802001c0030042037400c8151039a11b418981ae8043013c01080151345008600c867d02a201dc06e81cd0c4200743fb887d15f615fc3548307071e1114441879304a209c46238a4f110a20dc3f7887b1562299c69580b116122e4c189815f181229e462e83db022a0552001c04d01660c4c0d780dd003219f40a88077039a188400e86d710fa2bec2bf855716120c1c010887b14ce220c3c98073149e0a6c5c98ae5019e031404380030e861e6c3ba81ed01f5013602680b3802a0672026c9df033a0134506801d02a202c415f801901ba18840e68d2b05fa285c4c382db0179013606e80190c42054433e8077003a1b5443e8afb149e02cc4438a9910f6299c15f81cd05362c1c01c8e81018a02bc026415384fe07cc10f859904d1)) (q (ReplayFast.packedGroup 6 0x1341e780ac809b037431486190c22007400c8003131e23843258bc310ee365a01ec02d033a006400e80dd004637f40008d89061600f445e8955133e01dc0588aeb132e0154038898e807b00b40118dfd033a0c2c35f823c800300b40ce86d910f6299c027803900022552016c02d007a271c02982d512ae0a6c06e801d13963154372861d084100f601689cb05a600b400e86e512ae0e041bf86d90b0e21ea01bc065049100b6169806b01ba00f4016803712d6007400c86d9110e2a6414d85ab10fa2bec43d80b111ce000c142804d0aa617040308987026e1fd410d843680c303742a98ab114ce008c00c801d06622d4c08281cf1362044a026c06b01ba00f4016803712d6007400c86d9110e2a6414d85ab0162285c23a88850fde21f457d887b1562299c47380230a0e01844c386f10662081c6e88b530cb603544d882d701d603bc28289df0cfe12c42e78557036e0ef42bf8277035a0132030c003050a007400c80dd0db2220c3c9887b110e218c53380b1142e239c1b18137086e038c324821b13be172c2228b6d048a06343088006809b17fc217403780d60d8c36c887b14ce00e4000816d02990006000815d0536007437280dd00321b6443d8553101a008c0688887153216ac431887d14da1d4c533885b0fa6018431480ef1c0211c41ae81e90bbd000601b800101ba007436c888715320a6c2d5885b00c215dc0608b06800300dc06e801d00321b644438a99053616ac43d88630ea6299c026800100c3037400e80190db20c04442883710fa29b443d86e50006216c3e9862900a1000600c801d000203bc05a833711a1013606e801d00321b644438a99053616ac1808885106e21f4536887b14ce1b94001885b0fa618a402882f9018203bc2ac8b9d1286234201bc0dd003a006436c888715320a6c2d5887b10c602c443e8a6d15f61d4c53386e50b9618743f88c8700e2038415d81c9012500b60118a0d119e0d8c01e806b12be01340ae8a0901ba17042a98003050a043c00c86d910fa29b457d801d10f6221c43187531532299c0588a010dca1b4c14d83010b5603444068979079e11941b2804309ba00b401b80bf016e2c1c4ac81c3028a04cc4648248805b0374011800302fa06640d380750112184412587db137a00b2026c02300d600f44af80611412000c1428a0d06c60c044bc808701da0132043c003004603744af86d9060225e433b829b110e2a642d58885106e21f4536808710f5024e00c801d01b203bc5ce88d10236063404940d9804603743c787390af9021e00e86e50046233c00c80dd0006216c3e986110c52014444e80ab110101860118a0d00321b644418793110a20dc43e8afb110e1d4c54c887b14ce007405888cf01ba172c30e829b00e201cc2d580e1137a072406c403d80c2370c001808706c603c401e8127002e26ac14680fb079a086c1228065029206aa01ec0dd0aa616fc07e8039195e00f207ec01d01ba16fc30e811481e3000c04380f1024e005c4d5843b01f713e41f68a8481e3021c16e89ab00060a1400c867d003a157c0788199034e01d41b78089120a054c27c8a8481e301ac00c801d06ee03c40ec8a1481e3238c00c801d01ba0fb43af812313b901d60cc81a70caa128c044821501e20912035c2d301fa000c1b1810305b622a448588f100d60574180890711e60314142840b079a086c0088241048a076c032885f056601d2035c01d0dca03744548553000601ac30e85bf01f5021e043801881fb0b4c07e410380460b6c48040fd81fa0b6c45440fd87d20b6c48588f1003a006405889030006008c48080dd01c623ec2e787f7060223cc038890708760312076c199034e0224251816680e3220c3c98885106e1fbc43e8a6d10f62ac4533801d0dca006406e861d088a1fc40398c8702be01c434240e38032020400e40c589f20fb470d404d800600641468063094600de001801900c6081412d4023803212040118027003200dc06e85cb0daa221c43e88850ea6297c41b804d018a0afc06780e3186212343e582090732324407e40e381ba007401b80190b961b5443e8a5f009a000c2408023021e031447b81290206033c5b288bd015e220c3c98afb110e1d4c43d8a690cfa03b405c8387058a355c09681c903a215cc4b680e30c6e32e44d289990d0e350c08b412d803a00dc06e80190b961b5443d8ab1066a0ccc05788830f26120408180030eca310c2ef40e381ba007401b80190b961b5443e8a5f16ca02bc02688870ea621ec558818301c504a616980c5818a0134087803701ba172c36a887d14be120447b40c5803200dc06e85cb009a1b5443d8a6700460b9c4b5409d82523622026c023003a12040818177134500de24080c500470074372848100320374043834b0139006601b80190046282c00e8103025900de0118037003a00640264037803a00640818023070a0b740118253006e00640018023003a040c1c281430e56098c04882bf11c6242437280dd02a204ec37a81730aa616fc0b441738976006425283c70a9606120a8c023003a00640818385028600dc04880dd0d4e27720a1c01d0032040c01183850286000c14280a302a226142518345013e01940b984f70016190410d827b041621520b9c065048a086c27b836715090546180803682870c5c01bc01d0032040c011838505ba) (ReplayFast.packedGroup 6 0x2834485896b01da069454c8793019e037c2cf80a5088a2c1c115868c804b0b6c01186d9110e2a640778315141a242c4b580cf004a2c1a077c00702ea184442d8080814f008c0c58285014e05ea016c68502aa28fc65c400785b6102c1ff802306c61b6443d888710fa22144418a670ea6297c41b8793005a184442d8039141a242c4b580cf123608240ad848d03860e2c0b38a1700462834308805301de037c05289df01721114003402d8db221ec041817501aa141c0788315027a00b44b540f182ea03541ff887f027a03c40118083020503c601181170ace24c205ec1a70332128c05e40df81060c3a06ac3150819030606a80a783a6092204bc1f30259020604c80b518d500ee28c8347064900960e180248047008c01ac2dd0161008e04b8022804f0abc45982ab00e20c0406f40238046009c51b40238046009c02789a3006a00ec17e8313003e261a01dc18b010100d6013804f1346008c24f808301e2277c01a80a7014a2104222813d018200ec05581a110d60bf41898123930e0acc111403b827a020c01d40a7893e020c51984af056e136c0b980a70a4a0bdc0d284f5079100d602789a3093e048c51980a5006a2102091c4af056e054a078c3cf035a006402789a3038e28ca028c051002d02c6027800e8103020c09e84ed010100d62228175006a05aa013c0f1062a06da011c023009e25540a58021009e268c05886d9062a180400e801702ea05ac2838027131e11142e88034822b029436b402385b6008a078c31503150206056810901e1008e08a814f12d6008c1898a371466029436b88830246023c3c98a37146602940588a170102277c222822d0c9607e409741239466048c04789df014a020c0588445142e141c09e803b804a00d40564023829e0454011831309b6020c01d896b02d206a417e898703f20304055837910d621fc635416989b6020c51b848101621b6450b887b08ea141c0dc8987067e05a415988c1028610e2011c14f022a0c4c0118436829f0c5408ac01d037628dc0c5890b032206cc17f8987010604f4060817510d60454159847f115e0cfc4ac814f142d06460918190837b18440ba4191801204f41428109032106ee0c581b7862e06ca0c8c13d058e0644693855a836705ac09e81af82120fb407841ad808205aa000cd13000106ae1c4800081cb0784000405d81ca000200cc01900b904960928000807700ec00041a3834600020d4c479000106962098000806b00d4000419f983e000204bc0970001065e1db8000831f063c000418b83ba00020c2cb5b000105ee2ec8000801b003400041758d9a00020b9c353000105b6499800082d7188c00041698fda00020b3c2270001057624c800082a72634000415192ce00020a4c247000105164658000827f04fc00041439706000209ec4d7000104be3d78000825b1d8c0004025804a0002041c083000104a633a8000824f00641ce41238baa000208fc5bb0001046e40d8000817702ec000411782d6000208ac5110001044e0ba800082130cac00041078e660002082c31f0001040e603800081fb2e0400040f19afe0002077c7c5000100ae015800081db36cc00040e3962a0002070cb0d0001037e567800081bb1f7c00040d9969e000206ac235000103464d7800081832e1c00040bf8c6a000205ac4e3000102b62c780008157075c000409d83be000204cc3f30001024e1d68000810f0ecc00040778b160002038c591000101ae2c9800080c3158c00040558ac20002029c63b000101462f58000809b0e8c0004041874e000201ec5f1000100b60dc8986804f000404188f90806176c09e40238002010460e401f868e067a00ec669000100662b6800180320074000812e8033000400f8a368003013c000898b05a6013c000801d12ae1b6443d829b18a90006000801f1345000e18b89de80030b6c0008023000637f44808d63064600640008189003a1b6444288371a9a221c3a987cb11061e4c54c887b15620c5c01188cf01ba0a6c58380ef198a00b401340038002000c1698cbe803f0c5c0004003800232fc0008b110032007406e80010006062436c8317018e21ec44388851106239c4b58ab115321d4c41b879305360af408c8d4d0b560a14077801f005b172c51f8098803f000406380190312007436c88870ea6046407780dd15320a6c2d5831711ce0af40e487430e7a008c44288371a9a204c0cb87410386047c43e8afb10f6299c519802d0aa6170440687610dda007a016c04711ce136c15a820d13be078c02586d11189007e00f857d0822051a00fc0190002062400e86d9110a20dc6a6800307f2051a000c01d005a0084000804f131500060168001003a216c0ce4001809e03740008611005a067430e825d003e17042a9800300320a243148619003a1b94369855d057e1b5c43d888710fa22141808e0514d22ac454c8afb106e01342c0809d000600b445e86110032007406e805101560a8406082bd0386092412080690571007e001802d00321b4c00e855d0e36192c2da802d0032067400e80030762265c36c887b1c0a2ac41558677052a0c741688109020e115441e40018002037401e85c1005a007c0ce4001805a067406e861d0c2200f42e0801d0da600642ae80231bfa000c00b80011b12037c36b887b14d22ac4027897715ce02c44cb84750972))) (q (q (ReplayFast.packedGroup 6 0x25ac51982df009a261a00dc00705a60c5400280e9002e2b5443d888314ce2ac43c98757000a00e401480e9002e17141b180330dca194441a870102ca006c30889a6803700b40c58285007a090403580411c0e0d9c3c1400785b60b4c00380ad000e340c003801b007a062c01687571216008c0848c6a80472ccc00284df019e261c4b589cb11ce062c142803d06c6008c017801715aa171416f887b110e220c0908a670ea61e4c01880050482038c124821306d60194044826b0a021512017cba5020d008e00284df0816033c4c3896b1396239c0c5803d0046005c56a85c505be21ec44388830242299c3a98793005e00c63088073157e02e43b2402f800a102c120806b01c608941b5838b04be151457b84f5142d008e002818b007a041c029824107a2089405f826107c5001e00386a105a6001c00d802303860c54485896b019e2c4a011c005004600f418a88e71396242c4b580cf0db2221c43e8883005e2a6452f879318d62c1c6228125045608c400b85c502422afa017c055019e21f452f80a10919008e43f8023015602742034023800a04cc43f840b007a008c042840700fe015c10681f7037e3712011c133081600f4030803105620b3c14888b7037e0bca003c01b0902008c0318341000e169c0c28a8500ea00ba031c02300bb00f4142818b005a027c0848a85026601741a180b280bb001401e81f7116e08344c0805710a9008e1698023009b04dc01dc005007a0a140c5863f136e07dc10688b700ae2604435402380360a140c5802d000a00f436c887d14be013435786b7004604cc02e401b8036282c1698e0b000a283418a803d050a062c01684fb09d200ec35b805d85e6190c025c3d1116d00ee002818b007a051403b88ab0c22216c2ca402d831600f404c802c80471adc02a888e80370b4c002815d007a008c02586af0d66036401d80db031e006c21b8609067a01ea025c02302ba00ec51b80db031e017406a809d10d6068417e812280770c54011c03d031603840b681090d5e1adc1f6888e800b001405882dd000b00140118666805f0d0415586371722095c16781310caa018c07280e6804700bc1698004801704dc124400785560d042244005800a001c51b8007062a06140ba4005800e28dc002839e800f002c0038005062e0c4c04b849f06120bfc4d1803b130d006602980c08017001c00280af12d60c4c0118a0d009e268c00589df1396239c00c80170ba2210443d888710fa220c5338ab10ea6297c3c980a70c22020403984df02ee1744069817f134a193c2468bdd071a314c025818717c5006609e802301061cac06e400b827a0f3c00c80170626002a057c317000d00ee475803a803b026405a83671121002e3958457051a014c34f4007805e0014003801f00160074056c31500f50076002801f0a32025c06b8285031600fc053826b013202d4032812b06ce2082003c0071306008c6fe801d03020ab2003c2db000e002c09e80ad121625ac4c389df015e005c17e801c815f0cc40418841086221ec50b8507037102b601187571c15001e16d8006814b08c45834007800a002c0038023062a28344e5890b12d6277c033c0cf00520d8c36c887b110e21f44418a6715622a643a98a5f0f262c1c5ee8231039607140338597002e174402d4067863a128c468870301160b5c1fb400786c6008c0538099016a0d9c00380808067146414280a304f209aa005c00b005f008c02782ac801700141e7802f0066002c1e780ae806700141e7802f05d202ba017c363004605d40298099016a005c00c8367000f01644484005800e28dc4f38007146e00cc18a8317000e0b6c24f80230106242409d8301130a0d1c0ba8677030a019c099816b08fe0bc442a823b005e0dd400240a1871602b2019c007146e0c540038a370dca008c50581750c221bd444982db101e0f54052848c800f001c01180331bfa020c4d183150db204f40c5887d14be01360568077071618445408856805b013403540078046001c4af80258eae25aa003c007004a00b436c887b102e38dc3ab8a1705b6028204bc49f09de025a052c38b02d500b601683630db221ec4418a670f2600e414d80df002e0c5400c80a5088a03bc14d807304e21a14325812f03c60b24166816105fa1d12077c0a502ee03b614d823107e1037e15b84af025e2ffc0f840af802e0c5400c402d8db221ec443888314ce1d4c3c98039005a029c00e8611002e0d8c3ab82db0032242c0528445019e02e4039868d02421d92016c3cf01f2005c3ab8018804b008c506829b000e009436c887b110e220c53388170f260c5409e849f0046020c01689d50792029c00e82f70c2237bc00b402d850a1d4c0118a01119e0d8c24f808305b603e4480801717a20cec16681e304aa02fc09486cb008e0ef41ef864b1a460474472817b031a14bc30887650d11009618a8025002e0a6c24f802302ea184404c80b5112213d401689d50ba2210422288830f260c0434289790c960d1c2a2402d823e080c36c81e301d60a5a012c49f00460adc257801d061a0c0a003c007004600cc4d186e5062a06f442b400781de0354077800706c60094308802301e2043c18a8a0d11ce272c4b580ed034a0c4c36c80df014a21ec442888313be02bc5338ab1106e1e4c222815f04e200b2078c61100461b6418a88871106) (ReplayFast.packedGroup 6 0x40118313011e00142e286510daa0c54485801b1419008e00280230002002c2e280070056358c36a888710fa1d4c52f831711ce277c4858a0d05a625ac0bf803917ba00142e286d510fa297c32888a10ee6316419b81388073061c63b402b800a0a140c580230002002c2e28651000e010c1b184b308ea0c5c47389df12161fe4063887b110e220c3a9879305fe261c169896b008a0cdc0bf831d134a1ff43088249026a21ac01584ac8047000400580050b8a19440038363011e00744ef890b141a1fe4067887d14be2f744508773188a059428982d3104e25ac3df82df0635007600283630dca01643b9831d1c0e007401b400b85b6002600183130006000404780070b3e00142e483630daa21f452f88f7062a242c50682fd130e0b4c033814c800700140058001002e000c2e486d5110a1fbc002828d00a61cac02881070226062c34b8197071610f422e83dd008e083416983d104ca07dc121800900dd000e00380028017005c000800a803318942a4400b8e56044c22e805105b6028c1a4801880030b6c0008667000228dc18b80010d420004681800500022424005800700860d1c01b803b030a04cc4ac83ed09ce096c26e80b70275000616982db0002002c003804d0046167c13a80050b8a1b6c43d8a6700720c544b582fd130e001400385c50db622143f7823311061e4c22281ef106e221c54c887b14ce0d8c1728539000a0a6c0c1818d0e8a23443d5811103962c1a011c2850316008c024890b00ae0924025806504d5015e05a8757018a2402025c3d3006e23ca024c005088a0a140c585c50db621ec533803911061e4c4428837110e1d4c33e800706c60124135808b034e0194124861101321a341288d4908be1d94054818302c62a2a024c005088a0a140c580070b8a1b6c44287ef046621ec533803911061e4c33e804b12d6012450b849700ae1844040868509ea0f6202bc005092e0924120806500da0dac2a284f509e22784635404b800a171436d887b14ce00e402580ff06c6016401b895f013202d41f68c3e8097001422282850316001c2e286db110a1fbc11988830f2620dc43d8a670cfa0c04024804b12f6125c02b86110d0a352432585050a89015e002849704920904032806d06d6151427a84f113c22d5a025c005088a17141b180370c22243403986850c963524282823f0a8a1d94359808b02e100de3fe82850316092409a806903560e0c0384023800e277c1808973068e0a14003836300b227540118099016a0fb456c40238ffa062c124813500d2201a000c2db00020c4c00b800100160872000c05b05a6001c00580231602005c257828d00a601440c5811302da1a5c03b846109aa000452b4023802e014400cc023003100963b28005049a093c24a400b800a009451b800713ba002c5598611062a19f42af831706022614016c075007e0a140c580370945002e0128a37062a002a012c2db05a60092005c05b00150096002800b000e0d8c36c887b110a220c5338ab1106e1e4c01686510b8a012c01c8057088a1a2c02e802502be10643b2405d812a14e2016c00b0db221f452f88870ea621ec5338aaf0902001c47b805b062a0c4c2cf896b121628cc4f880510526033c016405b8902006600380170526006202bc0070eae277a017c06103aa01da005c2d30016283418a8005141a282c00383170dca381c142803b003219f43b9855f10e500660c5801700a20062005c2db005e002c6a08007009b0c5c0bc400b8cfa157c0058a37062a26ac0c5828500760ddc25180fb00ca0522005c0050cfa157c0038ad511061e4c0258285031601344ef896b1a0a0b7c308800b130d0136002865115aa21ec558859d0b8a29a43018a670072220c3c98363106a365c18e850f007e05f4136824b134a18545eb81468097001456a88830f26171418a83b513bd00ee0c5826d017a05044db402f802e01440178d41000a001c189831700a6041c0c586d91396277c4b5890b00ee021c43d88870536062417f81ab14ce1d4c6b3898706ca04d2017c051002e008c350801700a2008c13a800506c6053400386d910f6299c443875313e23154557801700a2008c149831513be0bf44c3802d01960d9421c819f028608840cd88c0805b00142e48b090386072c0e2822f0456026c3d583370369008e0028293000e014c083818b0492021c120806507a2017c106401b800a220c3c985c508560822003c2dd05b6001400d8a370046001c016802f1466171436d82ff110e1d4c48580c7062600ce28c8987068e06c450b890b05a60f844b5817d196d00b600d890b146e00bc519811510f6221c4418a670ea61e4c0028007003628dc2e282ff0ca20c4c002803d130e001c06388e706c600b414282d3031600ec4b5817f0062184408b8241009601ba018c073134900be0038023062603a2011c2dd05b6008c00d8a371216285c473802f01862832017c007002a0014409877f062622140828ad5002d008e00d8a3705a6001c48589cb11ce124c4b58023024e2832011c007096a11d448580c703121b641898885031632c4357815080370c5c003c2dd05b6001c51b83150cce01744d54007800e006c485802301ee28cc0478a0d002a00142e286db11061e4c443875310f6299c06789cb06c60a6c1f881c5039603b402d4023800a00a416980e90066)) (q (ReplayFast.packedGroup 5 0xc06780010316003c4d086dd10fa29b452f89a31ab2046c702861102e201941438248800f001c0008b2a800f001c0028001001200344c78445001e26844d1867d0a9e062c2e286dd110a20dc3f780030026113c00c88bb0029006622780b5000a00040d18055004e01c4068838b08ea042a00ac005000609ba009c00103250036000818b008200f403583ed0175002600380011656000447a800f134200246fe86d910fa297c4cf81070716308a004c001133e01440c581af020d000e00483170006001e18a80088007000400183ab0002000c6fe802100260162001c00902b200046c4800704ba013c00080050042002456a88830f26221c3a986510762180423a86e50b8a22842878505117a00344aa86cf002a010c00184b1088a03ac345835d00490056000815d032a063a006c005000222f4372802115aa21f45368c870ca2171443d8a690c06220c3c98a671142143c3f88773066e00c430a8bd70bbe06340a340078002001c6fe80130012000402c8020800f002400a80070002001401081a90006172436a887b14d222143f783150002001433e80510352000c2e4804300a6041c006818b051200bc1c5808700ee0e0c2a887270c02391c6c3844a802b000401086d30017157418a80050cfa01440298113020e062c14481050126067c34b846100fa01e2004c0010339001e00081010041000e000804f131d000616e8003146e0c5c00180010016340a000c2db0006199c0018a37000e000c000831706020c544c2802d06ce0612003c005000e000c4ee80010122171c3288969053624241b18009142a0efc40e80f503d2368c3bb8317011e282c1ea80cd128d002600183170602261418a8371000a000c0008007008613dc1b3853f0a8e2a146cf858c80070b6c16980150626001400a80010006242c003800913be1fe406388870ea60bfc019401580060024005898705fa00140008009000e000c48588e71396277c4b5800b07261fe443d8a67110e1d4c4c38c6f002a14640514015800a0d8c18e826b05ea0b2404580f31acd000e1698317062a000a005c001003d000e00280010052000c2e280070012146402183e1007e1d5c1c9831d16a20c044a98979021a0d544bd4003862a000a004c2db0016002400c80050ca2242c00a800515aa21ec00380f51b46277a00cc315000a001c00580030b8a1b5443d86510032242c4ef8da301ea005200cc00300020c5c047801c80170b6c002800b0b8a008c0158019142d00ae00285c50daa220c3c9887b14ce194450b86e5106a22840b28317000a0d8c50b8835063a234c2e2865105a6258416f803112f6184401b40238016) (q (ReplayFast.packedGroup 3 0xfb427c8be900220962004c0010006001409f898e800f013c0038315000232fc0008156800f000400580168007013c0008b2b0006023c000800f055a2682001c001000a003c4d080090b8a23d44c580030dba21ec443887d110a29a43a98a5f106e001c6fe800d031203246018a3f16da311408c816f08a2083a006c001000e37f447a8009000600340008005001e26842e286dd110a20dc43e8a5f0cfa22f44c580cf188a0bf44b6801312aa113c155808d0a0a14c429a801b030609f2009c0050b8a1b7443e8a5f019e31144418793110e2a640528b09024208ac55f400d800a00040038dfd0012003c4d085c511ea) (ReplayFast.packedGroup 2 0x13c000804f0005000600083848007000c00082ac800700040a5804f000200d44d1800113ce0c54003804f0006001409f804d000a00240c58ad5110a1fbc00280011c0a002c4cb8405071613e41f680bb17d20154038400b8006000423a84b901fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h84 h92 h110 h122 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4132,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,(R u101 Z1892 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z327 71),Z3861,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1215 84),Z2117,Z2869⟩,⟨⟨Z523,Z3951,Z523,Z523⟩,(R u30 (R u26 Z1507 26) 30),(R (R u110 Z2380 110) u126 126),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z764,Z4060,Z764,Z764⟩,(R u37 (R u1 Z1678 1) 37),(R Z2565 u58 58),Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,Z4152,Z1067,Z1067⟩,(R u101 Z1937 101),Z2766⟩,⟨⟨(R u71 Z366 71),Z3883,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u26 Z1245 26) 57),Z2197,(R u57 Z2923 57)⟩,⟨⟨(R u92 Z575 92),Z3972,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1557,Z2420,Z3298⟩,⟨⟨Z795,Z4076,Z795,Z795⟩,Z1749,(R Z2615 u59 59),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1124 u94 94),Z2025,(R Z2800 u126 126)⟩,⟨⟨(R u26 Z443 26),Z3912,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1352,Z2257,(R u121 Z3028 121)⟩,⟨⟨Z680,Z4008,Z680,Z680⟩,Z1580,(R u110 Z2465 110),Z3322⟩,⟨⟨Z859,Z4094,Z859,Z859⟩,Z1787,Z2649,Z3601⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3824,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u71 Z1171 71),Z2059,Z2830⟩,⟨⟨Z481,Z3932,Z481,Z481⟩,(R u92 (R u84 Z1440 84) 92),(R u37 Z2287 37),(R u92 Z3097 92)⟩,⟨⟨(R u7 Z722 7),Z4042,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1605,(R u121 Z2519 121),Z3384⟩,⟨⟨Z909,Z4114,Z909,Z909⟩,Z1855,Z2681,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z4136,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,(R u101 Z1899 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3866,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1221 84),(R (R Z2141 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z538,Z3957,Z538,Z538⟩,(R u30 (R u26 Z1512 26) 30),Z2385,Z3245⟩,⟨⟨Z771,Z4064,Z771,Z771⟩,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1085 30),Z4157,(R u30 Z1085 30),(R u30 Z1085 30)⟩,(R u101 Z1941 101),Z2770⟩,⟨⟨Z386,Z3895,Z386,Z386⟩,(R u57 Z1253 57),Z2218,(R u57 Z2927 57)⟩,⟨⟨Z599,Z3976,Z599,Z599⟩,Z1562,Z2432,Z3308⟩,⟨⟨Z799,Z4080,Z799,Z799⟩,Z1753,Z2633,Z3564⟩⟩,⟨⟨⟨Z156,Z3783,Z156,Z156⟩,(R Z1128 u94 94),Z2031,(R Z2805 u126 126)⟩,⟨⟨Z453,Z3918,Z453,Z453⟩,(R (R Z1363 u28 28) u59 59),Z2263,(R u121 Z3038 121)⟩,⟨⟨(R u110 Z687 110),Z4012,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1584,(R u110 Z2474 110),Z3327⟩,⟨⟨(R u26 Z873 26),Z4098,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1813,Z2655,Z3609⟩⟩,⟨⟨⟨Z290,Z3828,Z290,Z290⟩,Z1177,(R u57 Z2070 57),Z2837⟩,⟨⟨(R Z491 u90 90),(R Z3936 u126 126),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1487,(R u110 (R u101 Z2311 101) 110),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z733 71),Z4047,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1620 30),(R u121 Z2532 121),Z3390⟩,⟨⟨Z935,Z4119,Z935,Z935⟩,Z1867,Z2685,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1047 u5 5),Z4141,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u37 Z1906 37),Z2753⟩,⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1225 84),(R Z2167 u122 122),Z2889⟩,⟨⟨Z547,Z3964,Z547,Z547⟩,(R u30 Z1516 30),Z2394,(R Z3258 u125 125)⟩,⟨⟨Z778,Z4068,Z778,Z778⟩,Z1726,(R Z2592 u122 122),Z3479⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1094 30),Z4162,(R u30 Z1094 30),(R u30 Z1094 30)⟩,(R u37 (R u7 Z1973 7) 37),Z2777⟩,⟨⟨(R u1 Z396 1),Z3901,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 Z1279 121),Z2222,(R u121 Z2937 121)⟩,⟨⟨Z631,Z4000,Z631,Z631⟩,Z1566,(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z3312 u126 126)⟩,⟨⟨Z804,Z4085,Z804,Z804⟩,Z1757,Z2641,Z3572⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3789,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1139 7),Z2051,Z2811⟩,⟨⟨Z458,Z3922,Z458,Z458⟩,Z1393,Z2267,Z3050⟩,⟨⟨(R Z699 u94 94),Z4016,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1589,Z2488,Z3337⟩,⟨⟨(R u26 Z884 26),Z4103,(R u26 Z884 26),(R u26 Z884 26)⟩,Z1819,Z2664,Z3614⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3832,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1198,(R u57 Z2083 57),Z2845⟩,⟨⟨Z499,Z3943,Z499,Z499⟩,(R (R Z1497 u94 94) u125 125),(R u110 Z2362 110),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z745 71),Z4052,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u92 Z1639 92),Z2548,Z3424⟩,⟨⟨(R u84 Z947 84),Z4124,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u37 Z1873 37),(R u84 Z2689 84),Z3658⟩⟩⟩,⟨⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨Z1054,Z4148,Z1054,Z1054⟩,(R u101 Z1932 101),Z2758⟩,⟨⟨(R u7 Z344 7),Z3879,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1235,(R (R Z2191 u44 44) u59 59),Z2908⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3968,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u30 Z1520 30),Z2411,(R Z3263 u125 125)⟩,⟨⟨Z787,Z4072,Z787,Z787⟩,Z1732,Z2604,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,Z4166,Z1109,Z1109⟩,(R u101 (R u71 Z1999 71) 101),Z2791⟩,⟨⟨(R u65 Z424 65),Z3907,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u30 (R u26 Z1294 26) 30),Z2253,(R u121 Z2944 121)⟩,⟨⟨Z644,Z4004,Z644,Z644⟩,Z1572,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3317⟩,⟨⟨(R u1 Z827 1),Z4090,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1761,Z2645,Z3578⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3816,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1149 7),Z2055,Z2819⟩,⟨⟨Z470,Z3927,Z470,Z470⟩,(R u92 (R u84 Z1429 84) 92),Z2273,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z714 7),Z4037,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1594,(R u57 Z2499 57),Z3352⟩,⟨⟨Z897,Z4108,Z897,Z897⟩,(R Z1842 u44 44),(R u84 Z2677 84),Z3619⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3854,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1209 84),(R u121 Z2100 121),Z2856⟩,⟨⟨Z512,Z3947,Z512,Z512⟩,(R u30 Z1502 30),(R u110 Z2373 110),Z3225⟩,⟨⟨(R u71 Z751 71),Z4056,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1659,Z2557,Z3433⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z4128 u126 126),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R u37 (R Z1888 u5 5) 37),(R u84 Z2693 84),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3696,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4133,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,(R u101 Z1895 101),Z2722⟩,⟨⟨(R u71 Z328 71),Z3862,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1217,Z2126,Z2875⟩,⟨⟨Z526,Z3952,Z526,Z526⟩,(R u30 Z1509 30),(R (R u110 Z2381 110) u126 126),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z765,Z4061,Z765,Z765⟩,(R u101 (R u65 Z1692 65) 101),(R Z2567 u58 58),Z3443⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u69 69),Z4154,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1938 101),Z2767⟩,⟨⟨(R u71 Z367 71),Z3884,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1248 57),Z2201,(R u57 Z2924 57)⟩,⟨⟨(R u92 Z588 92),Z3973,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1558,Z2424,Z3299⟩,⟨⟨Z796,(R Z4077 u126 126),Z796,Z796⟩,Z1750,(R Z2616 u59 59),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1125,Z2026,(R Z2801 u126 126)⟩,⟨⟨Z444,Z3913,Z444,Z444⟩,Z1353,Z2258,(R u121 Z3029 121)⟩,⟨⟨(R u110 Z682 110),Z4009,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1581,Z2469,Z3323⟩,⟨⟨Z864,Z4095,Z864,Z864⟩,Z1788,Z2650,Z3603⟩⟩,⟨⟨⟨Z285,Z3825,Z285,Z285⟩,(R u71 Z1172 71),Z2061,Z2833⟩,⟨⟨Z484,Z3933,Z484,Z484⟩,(R u92 (R Z1443 u90 90) 92),(R Z2299 u46 46),(R Z3099 u122 122)⟩,⟨⟨(R u7 Z723 7),Z4043,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1606,(R u121 Z2523 121),Z3385⟩,⟨⟨Z917,Z4115,Z917,Z917⟩,Z1857,(R u84 Z2682 84),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z4137,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,(R u101 Z1901 101),(R u101 Z2742 101)⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,Z1222,(R (R Z2142 u46 46) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z540,(R Z3958 u126 126),Z540,Z540⟩,(R u30 (R u26 Z1513 26) 30),Z2388,Z3247⟩,⟨⟨Z775,Z4065,Z775,Z775⟩,Z1712,(R Z2589 u122 122),Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1087 30),Z4159,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z1958,Z2771⟩,⟨⟨Z387,Z3896,Z387,Z387⟩,(R u121 Z1274 121),Z2219,(R u57 Z2928 57)⟩,⟨⟨(R Z620 u5 5),Z3977,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1563,Z2434,Z3309⟩,⟨⟨Z800,Z4082,Z800,Z800⟩,Z1754,Z2637,Z3566⟩⟩,⟨⟨⟨Z159,Z3784,Z159,Z159⟩,Z1129,Z2033,Z2806⟩,⟨⟨(R u26 Z454 26),Z3919,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R Z1364 u28 28) u59 59),Z2264,(R u121 Z3039 121)⟩,⟨⟨(R u110 Z691 110),Z4013,(R u110 Z691 110),(R u110 Z691 110)⟩,Z1585,(R u110 Z2475 110),Z3328⟩,⟨⟨(R u26 Z881 26),(R Z4099 u126 126),(R u26 Z881 26),(R u26 Z881 26)⟩,Z1814,Z2658,Z3610⟩⟩,⟨⟨⟨Z291,Z3829,Z291,Z291⟩,Z1182,(R u57 Z2074 57),Z2839⟩,⟨⟨Z493,Z3938,Z493,Z493⟩,Z1490,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z739 71),(R Z4048 u126 126),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1631 u28 28) u64 64),Z2537,Z3394⟩,⟨⟨(R Z938 u20 20),Z4120,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1868,(R u84 Z2686 84),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1050,Z4143,Z1050,Z1050⟩,(R u37 Z1908 37),Z2754⟩,⟨⟨(R u7 Z341 7),Z3876,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1226 84),Z2170,Z2899⟩,⟨⟨Z551,Z3965,Z551,Z551⟩,(R u30 (R u26 Z1517 26) 30),Z2404,(R Z3259 u125 125)⟩,⟨⟨Z779,Z4069,Z779,Z779⟩,Z1727,(R Z2593 u122 122),Z3483⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,⟨Z1103,(R Z4163 u126 126),Z1103,Z1103⟩,(R u37 (R u7 Z1974 7) 37),Z2780⟩,⟨⟨(R u1 Z402 1),Z3902,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1280 121),Z2250,(R u121 Z2938 121)⟩,⟨⟨Z635,Z4001,Z635,Z635⟩,Z1568,(R (R Z2457 u44 44) u46 46),(R Z3313 u126 126)⟩,⟨⟨Z806,Z4086,Z806,Z806⟩,Z1758,Z2642,Z3574⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3791,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u7 Z1143 7),Z2052,Z2813⟩,⟨⟨(R u26 Z459 26),Z3923,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u92 (R u84 Z1425 84) 92),Z2270,Z3052⟩,⟨⟨Z705,Z4034,Z705,Z705⟩,Z1590,(R u57 Z2490 57),Z3339⟩,⟨⟨(R Z887 u20 20),Z4104,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1822,Z2674,Z3615⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3833,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1202,Z2086,Z2847⟩,⟨⟨Z500,Z3944,Z500,Z500⟩,(R (R Z1498 u94 94) u125 125),(R u110 Z2366 110),(R u30 Z3167 30)⟩,⟨⟨(R u71 Z746 71),Z4053,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u92 Z1649 92),Z2551,Z3425⟩,⟨⟨(R u84 Z950 84),Z4125,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u37 Z1875 37),Z2690,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1058,Z4149,Z1058,Z1058⟩,(R u110 (R u101 Z1933 101) 110),Z2760⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,(R u57 (R u26 Z1239 26) 57),(R (R Z2193 u44 44) u59 59),Z2909⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3969,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u30 Z1524 30),Z2414,Z3295⟩,⟨⟨Z788,Z4073,Z788,Z788⟩,Z1734,Z2606,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,(R Z4167 u126 126),Z1112,Z1112⟩,(R u101 (R u71 Z2000 71) 101),Z2792⟩,⟨⟨(R u65 Z427 65),Z3908,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u30 (R u26 Z1305 26) 30),Z2254,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z647 u69 69),Z4005,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1574,(R u110 Z2462 110),Z3318⟩,⟨⟨Z833,Z4091,Z833,Z833⟩,Z1763,Z2646,Z3579⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3820,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1163 71),Z2056,Z2821⟩,⟨⟨Z473,Z3928,Z473,Z473⟩,(R u92 (R u84 Z1437 84) 92),Z2274,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u7 Z716 7),Z4038,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1595,(R u57 Z2503 57),Z3359⟩,⟨⟨(R u84 Z902 84),Z4110,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1843 u44 44),Z2678,Z3620⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3858,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1210,(R u121 Z2102 121),Z2858⟩,⟨⟨Z515,Z3948,Z515,Z515⟩,(R u30 Z1504 30),(R (R u110 Z2376 110) u126 126),Z3226⟩,⟨⟨Z754,Z4057,Z754,Z754⟩,(R u37 (R u1 Z1666 1) 37),Z2560,Z3434⟩,⟨⟨(R u84 Z999 84),(R Z4129 u126 126),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u101 Z1889 101),Z2694,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z4134,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,(R u101 Z1896 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z330 71),Z3863,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1219 84),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2880 u64 64)⟩,⟨⟨Z532,Z3955,Z532,Z532⟩,(R u30 Z1510 30),Z2382,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z768,Z4062,Z768,Z768⟩,(R u101 (R u65 Z1698 65) 101),Z2573,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u69 69),Z4155,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u110 (R u101 Z1939 101) 110),Z2768⟩,⟨⟨(R u71 Z369 71),Z3885,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1250 57),Z2202,(R u57 Z2925 57)⟩,⟨⟨(R u92 Z591 92),Z3974,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1559,Z2427,Z3300⟩,⟨⟨Z797,Z4078,Z797,Z797⟩,Z1751,(R Z2618 u59 59),Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1126 u94 94),Z2028,(R Z2803 u126 126)⟩,⟨⟨(R u26 Z450 26),Z3914,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1355,Z2260,(R u121 Z3036 121)⟩,⟨⟨Z683,Z4010,Z683,Z683⟩,Z1582,(R u110 Z2472 110),Z3324⟩,⟨⟨(R u26 Z869 26),Z4096,(R u26 Z869 26),(R u26 Z869 26)⟩,Z1791,Z2652,Z3604⟩⟩,⟨⟨⟨Z287,Z3826,Z287,Z287⟩,(R u71 Z1174 71),Z2064,Z2834⟩,⟨⟨(R Z487 u90 90),Z3934,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1447,(R u110 (R u101 Z2304 101) 110),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z725 7),Z4044,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1608 30),(R u121 Z2525 121),Z3386⟩,⟨⟨Z928,Z4116,Z928,Z928⟩,Z1865,(R u84 Z2683 84),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),(R Z4138 u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z337 7),Z3873,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1223,(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z2885 u64 64)⟩,⟨⟨Z543,Z3961,Z543,Z543⟩,(R u30 Z1514 30),Z2389,Z3256⟩,⟨⟨Z776,Z4066,Z776,Z776⟩,Z1723,Z2590,Z3472⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1091 30),(R Z4160 u126 126),(R u30 Z1091 30),(R u30 Z1091 30)⟩,(R u37 (R u7 Z1962 7) 37),Z2772⟩,⟨⟨(R u1 Z389 1),Z3897,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1276 121),Z2220,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z623 u5 5),(R Z3978 u126 126),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1564,Z2435,Z3310⟩,⟨⟨Z802,Z4083,Z802,Z802⟩,Z1755,Z2638,Z3569⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3786,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1135 7),Z2034,Z2807⟩,⟨⟨Z455,Z3920,Z455,Z455⟩,(R (R Z1365 u28 28) u59 59),Z2265,(R u121 Z3040 121)⟩,⟨⟨(R u110 Z693 110),Z4014,(R u110 Z693 110),(R u110 Z693 110)⟩,Z1586,Z2480,Z3331⟩,⟨⟨(R u26 Z882 26),(R Z4100 u126 126),(R u26 Z882 26),(R u26 Z882 26)⟩,Z1817,Z2659,Z3612⟩⟩,⟨⟨⟨Z293,Z3830,Z293,Z293⟩,Z1186,(R u57 Z2076 57),Z2841⟩,⟨⟨Z494,Z3939,Z494,Z494⟩,(R (R Z1495 u94 94) u125 125),(R u110 Z2356 110),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z740 71),Z4050,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u92 Z1637 92),Z2541,Z3401⟩,⟨⟨(R Z940 u20 20),Z4121,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1869,Z2687,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,Z4144,Z1051,Z1051⟩,(R u37 Z1911 37),Z2755⟩,⟨⟨(R u7 Z342 7),Z3877,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1227 84),Z2185,Z2906⟩,⟨⟨Z557,Z3966,Z557,Z557⟩,(R u30 (R u26 Z1518 26) 30),Z2408,(R Z3260 u125 125)⟩,⟨⟨Z782,Z4070,Z782,Z782⟩,Z1728,Z2594,Z3488⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z1105,Z4164,Z1105,Z1105⟩,(R u101 (R u71 Z1988 71) 101),Z2783⟩,⟨⟨Z410,Z3905,Z410,Z410⟩,(R Z1282 u90 90),Z2251,(R u121 Z2942 121)⟩,⟨⟨Z637,Z4002,Z637,Z637⟩,Z1569,(R (R (R Z2458 u44 44) u46 46) u64 64),(R Z3314 u126 126)⟩,⟨⟨Z811,Z4087,Z811,Z811⟩,Z1759,Z2643,Z3575⟩⟩,⟨⟨⟨Z182,Z3801,Z182,Z182⟩,(R u7 Z1146 7),Z2053,Z2815⟩,⟨⟨(R u26 Z460 26),Z3924,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u92 Z1427 92),Z2271,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4035,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1591,(R u57 Z2493 57),Z3341⟩,⟨⟨(R u84 Z891 84),Z4105,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1831,Z2675,Z3616⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3835,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1203 u20 20),(R u121 Z2093 121),Z2850⟩,⟨⟨Z503,Z3945,Z503,Z503⟩,(R Z1499 u125 125),(R u110 Z2368 110),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4054,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u92 Z1651 92),Z2553,Z3427⟩,⟨⟨(R u84 Z952 84),Z4126,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u37 Z1879 37),(R u84 Z2691 84),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1060,Z4150,Z1060,Z1060⟩,(R u101 Z1934 101),Z2764⟩,⟨⟨(R u71 Z362 71),Z3881,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u26 Z1242 26) 57),(R (R Z2194 u44 44) u59 59),Z2910⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3970,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1553,Z2415,Z3296⟩,⟨⟨Z791,Z4074,Z791,Z791⟩,Z1735,Z2607,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3774,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1121,Z2011,Z2795⟩,⟨⟨Z436,Z3909,Z436,Z436⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2255,(R u121 Z3026 121)⟩,⟨⟨Z652,Z4006,Z652,Z652⟩,Z1577,(R u110 Z2463 110),Z3319⟩,⟨⟨(R u65 Z843 65),Z4092,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1765,Z2647,Z3598⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3821,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1167 71),Z2057,Z2824⟩,⟨⟨Z477,Z3930,Z477,Z477⟩,(R u92 (R u84 Z1438 84) 92),Z2275,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z719 7),Z4040,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1600,Z2511,Z3378⟩,⟨⟨(R u84 Z903 84),Z4111,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1844 u44 44),Z2679,Z3632⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3859,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1212,(R u121 Z2106 121),Z2859⟩,⟨⟨Z519,Z3949,Z519,Z519⟩,(R u30 (R u26 Z1505 26) 30),(R (R u110 Z2378 110) u126 126),Z3227⟩,⟨⟨Z758,Z4058,Z758,Z758⟩,(R u37 (R u1 Z1672 1) 37),(R Z2562 u58 58),Z3436⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z4130,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R u101 Z1890 101),Z2700,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4135,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R u101 Z1898 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z331 71),Z3864,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1220 84),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z535,Z3956,Z535,Z535⟩,(R u30 (R u26 Z1511 26) 30),Z2383,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z769,(R Z4063 u126 126),Z769,Z769⟩,(R u101 (R u65 Z1703 65) 101),Z2579,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z4156 u126 126),Z1076,Z1076⟩,(R u110 (R u101 Z1940 101) 110),Z2769⟩,⟨⟨(R u71 Z370 71),Z3886,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1251 57),Z2217,(R u57 Z2926 57)⟩,⟨⟨Z594,Z3975,Z594,Z594⟩,Z1560,Z2430,Z3307⟩,⟨⟨Z798,Z4079,Z798,Z798⟩,Z1752,Z2632,Z3563⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,(R Z1127 u94 94),Z2029,(R Z2804 u126 126)⟩,⟨⟨(R u26 Z452 26),Z3916,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1358,Z2261,(R u121 Z3037 121)⟩,⟨⟨(R u110 Z685 110),Z4011,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1583,(R u110 Z2473 110),Z3325⟩,⟨⟨Z871,Z4097,Z871,Z871⟩,Z1799,Z2653,Z3608⟩⟩,⟨⟨⟨Z289,Z3827,Z289,Z289⟩,(R u71 Z1175 71),(R u57 Z2067 57),Z2836⟩,⟨⟨(R Z490 u90 90),(R Z3935 u126 126),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u30 Z1449 30),(R u110 (R u101 Z2307 101) 110),(R u57 Z3110 57)⟩,⟨⟨Z728,Z4046,Z728,Z728⟩,(R u30 Z1609 30),(R u121 Z2529 121),Z3388⟩,⟨⟨Z932,Z4117,Z932,Z932⟩,Z1866,Z2684,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z4139,Z1023,Z1023⟩,Z1905,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z339 7),Z3874,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1224,(R u110 Z2148 110),Z2886⟩,⟨⟨Z546,Z3963,Z546,Z546⟩,(R u30 Z1515 30),Z2392,Z3257⟩,⟨⟨Z777,Z4067,Z777,Z777⟩,Z1724,(R Z2591 u122 122),Z3477⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1093 30),Z4161,(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u37 (R u7 Z1971 7) 37),Z2776⟩,⟨⟨(R u1 Z392 1),Z3898,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1277 121),Z2221,(R u121 Z2936 121)⟩,⟨⟨Z628,Z3979,Z628,Z628⟩,Z1565,Z2444,(R Z3311 u126 126)⟩,⟨⟨Z803,Z4084,Z803,Z803⟩,Z1756,Z2639,Z3570⟩⟩,⟨⟨⟨Z178,Z3787,Z178,Z178⟩,(R u7 Z1137 7),Z2049,Z2808⟩,⟨⟨(R u26 Z456 26),Z3921,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R Z1366 u28 28) u59 59),Z2266,(R u121 Z3041 121)⟩,⟨⟨(R u110 Z696 110),(R Z4015 u126 126),(R u110 Z696 110),(R u110 Z696 110)⟩,Z1588,Z2486,Z3333⟩,⟨⟨Z883,Z4102,Z883,Z883⟩,Z1818,Z2661,Z3613⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3831,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1191,(R u57 Z2080 57),Z2843⟩,⟨⟨Z496,Z3941,Z496,Z496⟩,(R (R Z1496 u94 94) u125 125),(R u110 Z2359 110),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z742 71),Z4051,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u92 Z1638 92),Z2547,Z3407⟩,⟨⟨(R u84 Z944 84),Z4123,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1870,(R u84 Z2688 84),Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3716,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1053,(R Z4145 u126 126),Z1053,Z1053⟩,(R Z1931 u46 46),Z2757⟩,⟨⟨(R u7 Z343 7),Z3878,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1228,Z2188,Z2907⟩,⟨⟨(R Z567 u28 28),Z3967,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u30 (R u26 Z1519 26) 30),Z2409,(R Z3261 u125 125)⟩,⟨⟨Z785,Z4071,Z785,Z785⟩,Z1729,Z2600,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R Z4165 u126 126),Z1106,Z1106⟩,(R u101 (R u71 Z1997 71) 101),Z2786⟩,⟨⟨(R u65 Z415 65),Z3906,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u30 (R u26 Z1293 26) 30),Z2252,(R u121 Z2943 121)⟩,⟨⟨Z641,Z4003,Z641,Z641⟩,Z1571,(R (R Z2460 u44 44) u64 64),(R Z3316 u126 126)⟩,⟨⟨(R u1 Z814 1),Z4088,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1760,Z2644,Z3577⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3813,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u7 Z1148 7),Z2054,Z2817⟩,⟨⟨Z467,Z3926,Z467,Z467⟩,(R u92 (R u84 Z1428 84) 92),Z2272,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4036,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1592,(R u57 Z2497 57),Z3351⟩,⟨⟨(R u84 Z894 84),Z4106,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1839 u44 44),Z2676,Z3618⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3841,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1205 u20 20),(R u121 Z2096 121),Z2855⟩,⟨⟨Z509,Z3946,Z509,Z509⟩,(R u30 (R u26 Z1501 26) 30),(R u110 Z2370 110),Z3211⟩,⟨⟨(R u71 Z749 71),Z4055,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1656 u94 94),Z2554,Z3432⟩,⟨⟨Z969,Z4127,Z969,Z969⟩,(R u37 Z1880 37),(R u84 Z2692 84),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,(R Z4151 u126 126),Z1064,Z1064⟩,(R u110 (R u101 Z1936 101) 110),Z2765⟩,⟨⟨(R u71 Z364 71),Z3882,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 (R u26 Z1244 26) 57),(R (R Z2195 u44 44) u59 59),Z2911⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3971,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1554,Z2418,Z3297⟩,⟨⟨Z794,Z4075,Z794,Z794⟩,Z1737,Z2613,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1123 u94 94),Z2022,Z2798⟩,⟨⟨Z440,Z3910,Z440,Z440⟩,Z1341,Z2256,(R u121 Z3027 121)⟩,⟨⟨Z653,Z4007,Z653,Z653⟩,Z1579,(R u110 Z2464 110),Z3321⟩,⟨⟨(R u65 Z849 65),Z4093,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1773,Z2648,Z3599⟩⟩,⟨⟨⟨Z189,Z3823,Z189,Z189⟩,(R u71 Z1169 71),Z2058,Z2829⟩,⟨⟨Z479,Z3931,Z479,Z479⟩,(R u92 Z1439 92),Z2276,(R u92 Z3088 92)⟩,⟨⟨(R u7 Z720 7),Z4041,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1604,(R u121 Z2516 121),Z3382⟩,⟨⟨(R u84 Z906 84),(R Z4112 u126 126),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1848,(R u84 Z2680 84),Z3633⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3860,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1213 84),(R u121 Z2109 121),Z2862⟩,⟨⟨Z520,Z3950,Z520,Z520⟩,(R u30 (R u26 Z1506 26) 30),(R (R u110 Z2379 110) u126 126),Z3231⟩,⟨⟨Z759,Z4059,Z759,Z759⟩,(R u37 (R u1 Z1677 1) 37),(R Z2563 u58 58),Z3437⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z4131,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R u101 Z1891 101),(R u37 Z2703 37),Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
