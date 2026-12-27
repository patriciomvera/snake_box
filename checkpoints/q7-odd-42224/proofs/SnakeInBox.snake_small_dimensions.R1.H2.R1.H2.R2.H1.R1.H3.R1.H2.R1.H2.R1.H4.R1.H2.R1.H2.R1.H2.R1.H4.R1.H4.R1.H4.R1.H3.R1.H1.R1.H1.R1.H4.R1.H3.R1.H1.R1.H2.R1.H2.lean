import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2456476 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12282388643) (lf 925769) (lf 15301640216)) (node (lf 29139004497941) (lf 69823216705591) (lf 1153054011731607728) (lf 123158187999296)) (node (lf 53330676293663) (lf 1794243) (lf 141304358904033) (lf 53330676293663)) (node (lf 96218878664867) (lf 14698569883) (lf 3244383) (lf 96218878664867))) (node (node (lf 13221568645) (lf 1396146124410372118) (lf 68727060930637) (lf 102266124582956)) (node (lf 963870386419851398) (lf 9371810785588483047582) (lf 1126035161941164210) (lf 15436636262)) (node (lf 2617548835) (lf 909391) (lf 3547567) (lf 2617548835)) (node (lf 8707709976289488486540) (lf 140202833862815) (lf 3219847) (lf 8707709976289488486540))) (node (node (lf 95118293049477) (lf 9224227824150620029082) (lf 139104396091565) (lf 117659824472116)) (node (lf 981871590655615122) (lf 1613893) (lf 16980598971) (lf 14362992726)) (node (lf 11611185315) (lf 1794259) (lf 3326247) (lf 11611185315)) (node (lf 16040583343) (lf 15772459235) (lf 12214255623) (lf 16040583343))) (node (node (lf 10805715081) (lf 103915996946589) (lf 132507192058031) (lf 131953610063926)) (node (lf 2080595991) (lf 114912455614661) (lf 140754468831420) (lf 139652339056726)) (node (lf 8412526040113556504708) (lf 1108007568553853078) (lf 3522875) (lf 8412526040113556504708)) (node (lf 106114751766673) (lf 1062975421309026468) (lf 15436144742) (lf 106114751766673)))) (node (node (node (lf 1597573) (lf 6863008549520194945170) (lf 7449960491) (lf 17046683672)) (node (lf 12147925139) (lf 106115691405471) (lf 811059) (lf 138551351017536)) (node (lf 35736342700049) (lf 6241755205) (lf 141304224686273) (lf 35736342700049)) (node (lf 129205167038635) (lf 68725718605853) (lf 3424613) (lf 129205167038635))) (node (node (lf 13221666949) (lf 1581239) (lf 68726792233005) (lf 117659287601196)) (node (lf 2214797333) (lf 175926223028256) (lf 16577781975) (lf 16913031292)) (node (lf 11476967587) (lf 1958095) (lf 3326223) (lf 11476967587)) (node (lf 3288719399) (lf 9371950412022486253726) (lf 3441021) (lf 3288719399))) (node (node (lf 9961593105864873607174) (lf 106115557187757) (lf 130307497500845) (lf 131953475846196)) (node (lf 10477894764999764770828) (lf 15369576645) (lf 16846250171) (lf 15302516836)) (node (lf 125905692565667) (lf 14698569875) (lf 3375413) (lf 125905692565667)) (node (lf 35737416605713) (lf 15772442787) (lf 1597575) (lf 35737416605713))) (node (node (lf 7674638256168252833928) (lf 7084401006900703232156) (lf 9372026984762365821102) (lf 109963645616186)) (node (lf 10805829787) (lf 114362699792520) (lf 1720444884831944766) (lf 138553498501216)) (node (lf 12282355879) (lf 794697) (lf 3440961) (lf 12282355879)) (node (lf 16174686353) (lf 131407143297191) (lf 11543085080) (lf 16174686353)))) (node (node (node (lf 1597587) (lf 169328347856916) (lf 16846282987) (lf 13892812828)) (node (lf 810733704834072708) (lf 105015911309487) (lf 2023635) (lf 1597519)) (node (lf 106113677910173) (lf 14027432133) (lf 3195139) (lf 106113677910173)) (node (lf 1417261) (lf 12839366271999406604316) (lf 3244399) (lf 1417261))) (node (node (lf 1122439) (lf 11585104751532957909034) (lf 132507057873069) (lf 131952938975276)) (node (lf 10404369013426501148690) (lf 9445602264933595480224) (lf 8523849851) (lf 117661166649416)) (node (lf 8338730055520019054755) (lf 132505178579089) (lf 3326235) (lf 8338730055520019054755)) (node (lf 7449468971) (lf 141302345490593) (lf 3383707) (lf 7449468971))) (node (node (lf 927837191354318982) (lf 103916399665309) (lf 9298240007368015970476) (lf 12214362166)) (node (lf 103914654638229) (lf 13758931077) (lf 208915598884972) (lf 16107823216)) (node (lf 15369347237) (lf 14094467220) (lf 3522869) (lf 15369347237)) (node (lf 11879702701) (lf 6778806309) (lf 1695879) (lf 11879702701))) (node (node (lf 10403094675) (lf 35738356244511) (lf 7584194609) (lf 125356808634426)) (node (lf 10671579287) (lf 876635) (lf 9445881521099734106302) (lf 139653278580836)) (node (lf 127005875298467) (lf 6376104027) (lf 3195211) (lf 127005875298467)) (node (lf 3959857203) (lf 1108012517094375590) (lf 12885426200) (lf 3959857203)))) (node (node (node (lf 4630683653) (lf 846776247694688404) (lf 68727060930667) (lf 126454307012636)) (node (lf 84023517546408279781031942) (lf 140200551866527) (lf 2056371) (lf 15033983072)) (node (lf 123705863938193) (lf 13758931085) (lf 3326211) (lf 123705863938193)) (node (lf 130303739076749) (lf 140202833862875) (lf 3424627) (lf 130303739076749))) (node (node (lf 900799099506311300) (lf 105015911211163) (lf 139104396091621) (lf 12080144436)) (node (lf 120409073885339) (lf 1614019) (lf 8523833403) (lf 131954818023496)) (node (lf 29140078338053) (lf 132506252353681) (lf 3178789) (lf 29140078338053)) (node (lf 12819226795) (lf 1153045214564843680) (lf 196615) (lf 12819226795))) (node (node (lf 3288604689) (lf 139100906021021) (lf 132507192090855) (lf 117659958689846)) (node (lf 846764701413179532) (lf 7896134315035445444742) (lf 141304224653501) (lf 125358687682646)) (node (lf 99517413499013) (lf 1108007568553951430) (lf 3522871) (lf 99517413499013)) (node (lf 132504104607919) (lf 130307497435301) (lf 15033491552) (lf 132504104607919))) (node (node (lf 12013756563) (lf 69823350956087) (lf 1153054011731837136) (lf 13087801408)) (node (lf 14966841503) (lf 1794253) (lf 9408965512754617893054) (lf 138554572243056)) (node (lf 96768164659336) (lf 6376087579) (lf 3342667) (lf 96768164659336)) (node (lf 12550840499) (lf 925799) (lf 647192) (lf 12550840499))))) (node (node (node (node (lf 1106053) (lf 12282388627) (lf 1925227) (lf 15435874328)) (node (lf 29138736029701) (lf 69823216705583) (lf 1153054011597390000) (lf 125357211287616)) (node (lf 35736342732825) (lf 1925315) (lf 141304358904001) (lf 35736342732825)) (node (lf 102816082665643) (lf 16846119067) (lf 3293535) (lf 102816082665643))) (node (node (lf 10000375941) (lf 9076653868811560468630) (lf 68727060930605) (lf 105564659515436)) (node (lf 18143619768341) (lf 9371806279240076607646) (lf 17114783975) (lf 16107044931)) (node (lf 2885984291) (lf 1712335) (lf 3162383) (lf 2885984291)) (node (lf 8707709974640019669132) (lf 140202699612375) (lf 3375485) (lf 8707709974640019669132))) (node (node (lf 112711552966797) (lf 9224227824150619963546) (lf 132507057627309) (lf 123157382692916)) (node (lf 981886983952621714) (lf 11953832472922519257092) (lf 17114816747) (lf 15033172047)) (node (lf 12148056227) (lf 1728659) (lf 3195179) (lf 12148056227)) (node (lf 1450033) (lf 15369789603) (lf 12214919222) (lf 1450033))) (node (node (lf 11879587985) (lf 139100905971885) (lf 140203907735727) (lf 138550679928886)) (node (lf 6375596059) (lf 110514274869385) (lf 2089087) (lf 125359358771296)) (node (lf 1368103) (lf 794711) (lf 3350935) (lf 1368103)) (node (lf 132504104607917) (lf 129757741613220) (lf 16107233392) (lf 132504104607917)))) (node (node (node (lf 1204359) (lf 1482805) (lf 16040960235) (lf 100066027552796)) (node (lf 10537312389) (lf 140200686117051) (lf 1666398938913718322) (lf 139650862661696)) (node (lf 53330676293657) (lf 7315628109) (lf 141304224555201) (lf 53330676293657)) (node (lf 129205167022243) (lf 68725987057741) (lf 3457381) (lf 129205167022243))) (node (node (lf 13221798021) (lf 1581237) (lf 110016382146554406048989228) (lf 123156845821996)) (node (lf 10330320810210796666888) (lf 175926222913568) (lf 16577781943) (lf 17047249022)) (node (lf 15235063971) (lf 123709085556937) (lf 3211543) (lf 15235063971)) (node (lf 4228259887) (lf 1843297) (lf 3506557) (lf 4228259887))) (node (node (lf 1302673) (lf 106115557187741) (lf 139104127393965) (lf 138550545711156)) (node (lf 10478164982626875768844) (lf 13490495621) (lf 16846119099) (lf 15435874383)) (node (lf 125906229436579) (lf 1720516) (lf 3391797) (lf 125906229436579)) (node (lf 62126769446957) (lf 8634112179769926238370) (lf 13422362631) (lf 62126769446957))) (node (node (lf 1543675923) (lf 9298023808193998979228) (lf 9372022478413690945710) (lf 13893058618)) (node (lf 10805829783) (lf 114362699776136) (lf 1720444884026638398) (lf 126459138850916)) (node (lf 15503581351) (lf 794649) (lf 3522881) (lf 15503581351)) (node (lf 132504104607889) (lf 1108016365720846534) (lf 12080021528) (lf 132504104607889)))) (node (node (node (lf 1597603) (lf 1387137825643986964) (lf 16040943787) (lf 117658213859356)) (node (lf 1237015) (lf 105015911309471) (lf 2023603) (lf 14362001475)) (node (lf 123705863954589) (lf 15906513101) (lf 3227907) (lf 123705863954589)) (node (lf 59926672416811) (lf 1826911) (lf 3342703) (lf 59926672416811))) (node (node (lf 1237127) (lf 11585104751532957909018) (lf 139104127639781) (lf 138550008840236)) (node (lf 102815008792731) (lf 565315) (lf 8389615723) (lf 123158724870216)) (node (lf 1351717) (lf 132506252353737) (lf 3391773) (lf 1351717)) (node (lf 7449468967) (lf 140752589668560) (lf 3408255) (lf 7449468967))) (node (node (lf 1187857) (lf 139100906021045) (lf 9298226494919463764140) (lf 13087719478)) (node (lf 846764701413228692) (lf 15369543813) (lf 208915598884956) (lf 16913129596)) (node (lf 12148056197) (lf 1605780) (lf 3359031) (lf 12148056197)) (node (lf 106114751783085) (lf 7315693605) (lf 14362001415) (lf 106114751783085))) (node (node (lf 12013707411) (lf 69823350956091) (lf 141303419363565) (lf 126456320278586)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 9445881521099733975230) (lf 131956831289446)) (node (lf 127005875364007) (lf 6241869907) (lf 3244363) (lf 127005875364007)) (node (lf 3557187619) (lf 1108016365720617126) (lf 548888) (lf 3557187619)))) (node (node (node (lf 4630814725) (lf 1499191) (lf 68726792478821) (lf 131951865233436)) (node (lf 118209782145171) (lf 140200551833775) (lf 1859795) (lf 15301640259)) (node (lf 123708011454621) (lf 15906480269) (lf 3350935) (lf 123708011454621)) (node (lf 6936768500368374268044) (lf 123710025195679) (lf 3252619) (lf 6936768500368374268044))) (node (node (lf 86321394720901) (lf 138001528610971) (lf 132507057823949) (lf 13087703092)) (node (lf 120409073901723) (lf 1630403) (lf 17114833147) (lf 138551887888456)) (node (lf 55528894341157) (lf 8855378520966094717072) (lf 3211559) (lf 55528894341157)) (node (lf 16040452267) (lf 1153045214564843680) (lf 1105944) (lf 16040452267))) (node (node (lf 9731940489) (lf 106115557073053) (lf 140203907735787) (lf 123157516910646)) (node (lf 1302559) (lf 8486430125394151096454) (lf 140754468946156) (lf 126458199326806)) (node (lf 125906229502117) (lf 999917328870719638) (lf 3359035) (lf 125906229502117)) (node (lf 12953460909) (lf 129757741859012) (lf 15301640199) (lf 12953460909))) (node (node (lf 1220629) (lf 69823350956079) (lf 1153054011731837104) (lf 109964048269376)) (node (lf 1318945) (lf 1925325) (lf 141304359002353) (lf 139654083887216)) (node (lf 1400875) (lf 14967070931) (lf 3342675) (lf 1400875)) (node (lf 12148170915) (lf 843849) (lf 1695768) (lf 12148170915))))) (node (node (node (node (lf 1204357) (lf 12550824099) (lf 7449976939) (lf 16107044888)) (node (lf 29139004465157) (lf 69823216705567) (lf 1007715) (lf 126456722931776)) (node (lf 35736342732817) (lf 1925339) (lf 141304358772929) (lf 35736342732817)) (node (lf 102815948431523) (lf 1126021967331868826) (lf 3318163) (lf 102815948431523))) (node (node (lf 13221601413) (lf 12953510069) (lf 68726792429645) (lf 109962706092076)) (node (lf 1677910037) (lf 1581121) (lf 17114783959) (lf 16107724912)) (node (lf 2886000675) (lf 1695943) (lf 3211535) (lf 2886000675)) (node (lf 8707709976289488437388) (lf 140202699579551) (lf 3391869) (lf 8707709976289488437388))) (node (node (lf 918820095555379332) (lf 9224218816401005428890) (lf 139104127590605) (lf 125356405981236)) (node (lf 1286173) (lf 13758963909) (lf 17114816731) (lf 15034081376)) (node (lf 15369281699) (lf 14698602707) (lf 3440941) (lf 15369281699)) (node (lf 35737416622125) (lf 15772475619) (lf 12483354682) (lf 35737416622125))) (node (node (lf 14027071633) (lf 139100905971869) (lf 140203773485287) (lf 139650191573046)) (node (lf 6375596055) (lf 114362699792580) (lf 1720444884832075870) (lf 126458870415456)) (node (lf 10847144907794593103878) (lf 712777) (lf 3375425) (lf 10847144907794593103878)) (node (lf 132503030833297) (lf 1892455) (lf 16912539772) (lf 132503030833297)))) (node (node (node (lf 1335431) (lf 29140480991253) (lf 15906726115) (lf 13087506460)) (node (lf 12147990677) (lf 140200686117039) (lf 2056439) (lf 13422362691)) (node (lf 53330676293649) (lf 6241755149) (lf 141303419248833) (lf 53330676293649)) (node (lf 1053937981860438178) (lf 68725987057693) (lf 3309933) (lf 1053937981860438178))) (node (node (lf 188423) (lf 12886393012) (lf 132507057873125) (lf 125355869110316)) (node (lf 1269787) (lf 12953575601) (lf 16577650871) (lf 13422420040)) (node (lf 11476983971) (lf 132505178579145) (lf 3522841) (lf 11476983971)) (node (lf 7449485359) (lf 6510338141) (lf 3539325) (lf 7449485359))) (node (node (lf 1433745) (lf 139101174472891) (lf 9298240007368016167116) (lf 102266795671606)) (node (lf 103914654638235) (lf 125907571875973) (lf 9372081034554964132026) (lf 15436734566)) (node (lf 12148121765) (lf 1720468) (lf 3424565) (lf 12148121765)) (node (lf 62126769446929) (lf 1876069) (lf 13422878792) (lf 62126769446929))) (node (node (lf 1812127763) (lf 1564735) (lf 1974385) (lf 117660227125306)) (node (lf 12819112095) (lf 745549) (lf 140203773386943) (lf 131956697071716)) (node (lf 15503646887) (lf 598041) (lf 3547567) (lf 15503646887)) (node (lf 1466419) (lf 1108016365720846502) (lf 12214255640) (lf 1466419)))) (node (node (node (lf 873787397950718084) (lf 169328347742228) (lf 9224444023324234498218) (lf 123155772080156)) (node (lf 30238650343447) (lf 140200551866551) (lf 2056419) (lf 14362894422)) (node (lf 123708011454623) (lf 14027432077) (lf 3252619) (lf 123708011454623)) (node (lf 11068532859376786292748) (lf 105784551419033653416149022) (lf 3482023) (lf 11068532859376786292748))) (node (node (lf 1630343) (lf 11585104749883086422042) (lf 130307900350637) (lf 100067638165556)) (node (lf 102814874558611) (lf 680003) (lf 8389615707) (lf 125357748158536)) (node (lf 29140078338083) (lf 123709085524113) (lf 3522845) (lf 29140078338083)) (node (lf 7449600047) (lf 123709957996704) (lf 3441023) (lf 7449600047))) (node (node (lf 3288473613) (lf 103916399599773) (lf 1957999) (lf 109963377180726)) (node (lf 846764701413228684) (lf 8412634141899923931268) (lf 1711436586065690716) (lf 17047347326)) (node (lf 15369412773) (lf 1761367) (lf 3408183) (lf 15369412773)) (node (lf 132503030849709) (lf 13134568224772871192612) (lf 14362402902) (lf 132503030849709))) (node (node (lf 14161191059) (lf 35738356211759) (lf 132507192107217) (lf 131953878499386)) (node (lf 14966579355) (lf 1695949) (lf 9445881521099197104318) (lf 138553901154406)) (node (lf 1450151) (lf 6241869851) (lf 3260747) (lf 1450151)) (node (lf 3557187603) (lf 7584145509) (lf 1597464) (lf 3557187603)))) (node (node (node (lf 78582687194285503361908741) (lf 1396149973036711974) (lf 68726792478765) (lf 98967589650476)) (node (lf 118209782210711) (lf 140200551833759) (lf 1859763) (lf 15302418532)) (node (lf 123708011454609) (lf 1062963875027648652) (lf 3449251) (lf 123708011454609)) (node (lf 8707709976289488486564) (lf 140202833862871) (lf 3449251) (lf 8707709976289488486564))) (node (node (lf 95118293082253) (lf 7010609527555859234970) (lf 132507057823917) (lf 109963242962996)) (node (lf 120409073868947) (lf 1728707) (lf 16980599019) (lf 139651399532616)) (node (lf 55528894275589) (lf 12470404365078690807826) (lf 3227943) (lf 55528894275589)) (node (lf 12819226791) (lf 140752589553824) (lf 10470088732) (lf 12819226791))) (node (node (lf 10805715085) (lf 139101174472877) (lf 132507192090799) (lf 125356540198966)) (node (lf 2214846491) (lf 8486466157489704943750) (lf 140754468946108) (lf 131955757547606)) (node (lf 125905692565637) (lf 1108007568553951382) (lf 3391803) (lf 125905692565637)) (node (lf 11879686289) (lf 129757741858980) (lf 15301927012) (lf 11879686289))) (node (node (lf 29138736029715) (lf 69823350956063) (lf 1085498367919390896) (lf 13893107776)) (node (lf 35736342749213) (lf 1794255) (lf 141304359002337) (lf 35736342749213)) (node (lf 32438747504683) (lf 16846151899) (lf 3277149) (lf 32438747504683)) (node (lf 12148170899) (lf 925797) (lf 14362001432) (lf 12148170899))))) (node (node (node (node (lf 1335429) (lf 12550824083) (lf 7315742763) (lf 16912449560)) (node (lf 10537312403) (lf 106115691405487) (lf 1007667) (lf 131954281152576)) (node (lf 53330676293661) (lf 1053962173398220994) (lf 141304224686305) (lf 53330676293661)) (node (lf 129204227498147) (lf 68725987057755) (lf 3514795) (lf 129204227498147))) (node (node (lf 11074183301) (lf 1499317) (lf 68726792429613) (lf 13892943916)) (node (lf 2214797335) (lf 175926223028272) (lf 17114783927) (lf 16912449603)) (node (lf 11208532131) (lf 1827023) (lf 3244303) (lf 11208532131)) (node (lf 3288719403) (lf 9371954918371161129118) (lf 3416479) (lf 3288719403))) (node (node (lf 918828891648401540) (lf 9224227823600260169882) (lf 139104127590573) (lf 126455917625396)) (node (lf 51129505521691) (lf 125907840344261) (lf 17114816699) (lf 15301640271)) (node (lf 99517413499043) (lf 14430134419) (lf 3178801) (lf 99517413499043)) (node (lf 62126769446959) (lf 15504007331) (lf 12886007872) (lf 62126769446959))) (node (node (lf 14027202705) (lf 139100905906333) (lf 140203773452463) (lf 13087752250)) (node (lf 6375858207) (lf 110514207752328) (lf 1720444884832075838) (lf 131956428636256)) (node (lf 15503515811) (lf 712729) (lf 3408193) (lf 15503515811)) (node (lf 16174817457) (lf 7449927719) (lf 10469212184) (lf 16174817457)))) (node (node (node (lf 1335443) (lf 169328347856932) (lf 16846266603) (lf 109961632350236)) (node (lf 12147925125) (lf 140200686117023) (lf 2023651) (lf 13423370312)) (node (lf 87046200935750735069642768) (lf 7315496973) (lf 3162371) (lf 87046200935750735069642768)) (node (lf 1053944579064430763) (lf 68725718491165) (lf 3211631) (lf 1053944579064430763))) (node (node (lf 319495) (lf 1531963) (lf 139104396091627) (lf 126455380754476)) (node (lf 10404368998033204142098) (lf 12953559201) (lf 2056315) (lf 13893173320)) (node (lf 15235113123) (lf 132506252353741) (lf 3195163) (lf 15235113123)) (node (lf 3154468903) (lf 6510321697) (lf 3359103) (lf 3154468903))) (node (node (lf 1433759) (lf 103916399665325) (lf 8855504637150434525356) (lf 105565330604086)) (node (lf 86322065875085) (lf 15369609413) (lf 2072701) (lf 16107044943)) (node (lf 11611185285) (lf 14094467220) (lf 3473717) (lf 11611185285)) (node (lf 11216124826914795126800) (lf 7315693667) (lf 1105999) (lf 11216124826914795126800))) (node (node (lf 10134659219) (lf 35738356244535) (lf 7584211053) (lf 123157785346106)) (node (lf 14966595743) (lf 876621) (lf 9445881521099734106334) (lf 138553766936676)) (node (lf 127005338427555) (lf 1794139) (lf 3178821) (lf 127005338427555)) (node (lf 3691421747) (lf 1071983720075411622) (lf 12482723864) (lf 3691421747)))) (node (node (node (lf 2483200005) (lf 12685058197) (lf 1941613) (lf 125354795368476)) (node (lf 47832447000599) (lf 140200551866543) (lf 2056403) (lf 15033172035)) (node (lf 106113677893777) (lf 15906480325) (lf 3285391) (lf 106113677893777)) (node (lf 11068532859376786243596) (lf 123710025195735) (lf 3359091) (lf 11068532859376786243596))) (node (node (lf 13490069641) (lf 105015911276699) (lf 139104127639725) (lf 105565196386356)) (node (lf 120407060603027) (lf 811075) (lf 8389615675) (lf 126457259802696)) (node (lf 55528894275619) (lf 132505178546321) (lf 3178785) (lf 55528894275619)) (node (lf 12819243183) (lf 140752589668512) (lf 3539327) (lf 12819243183))) (node (node (lf 3288473609) (lf 139100906021037) (lf 110620845065368920025317422) (lf 13893025846)) (node (lf 846763051944411276) (lf 127008023060679) (lf 208915598770268) (lf 123159664394326)) (node (lf 15369281669) (lf 6376054807) (lf 3424567) (lf 15369281669)) (node (lf 16174686383) (lf 125909316706469) (lf 15033171975) (lf 16174686383))) (node (node (lf 10403111059) (lf 35738356211743) (lf 132507057660081) (lf 138550948364346)) (node (lf 14966579351) (lf 1679555) (lf 9445881518900173848766) (lf 139653412798566)) (node (lf 1368201) (lf 6376087635) (lf 3293515) (lf 1368201)) (node (lf 3959873587) (lf 843877) (lf 13422362648) (lf 3959873587)))) (node (node (node (lf 10000343173) (lf 1396149973036711958) (lf 68727060930661) (lf 100067101294636)) (node (lf 819742003734659206) (lf 7084410014100092207262) (lf 1728691) (lf 15435874371)) (node (lf 864779649745649808) (lf 778319) (lf 3490053) (lf 864779649745649808)) (node (lf 8707655931444491223180) (lf 123710025162911) (lf 3187075) (lf 8707655931444491223180))) (node (node (lf 112710479126669) (lf 9224227824150620029098) (lf 139104396091597) (lf 13893009460)) (node (lf 837756402579759250) (lf 1859779) (lf 16980599003) (lf 14362001487)) (node (lf 10773348923200854310916) (lf 1761491) (lf 3309863) (lf 10773348923200854310916)) (node (lf 16040452263) (lf 15504023779) (lf 12080701492) (lf 16040452263))) (node (node (lf 14026940557) (lf 139101174472861) (lf 140203907735783) (lf 126456051843126)) (node (lf 2214846487) (lf 1646665) (lf 139105000063164) (lf 138552827412566)) (node (lf 125906229436549) (lf 1108003719927611542) (lf 3440955) (lf 125906229436549)) (node (lf 16174686381) (lf 125909249589412) (lf 15435874311) (lf 16174686381))) (node (node (lf 29139004465171) (lf 34638576148511) (lf 9445818464107209818288) (lf 117660629778496)) (node (lf 35736342749209) (lf 1925327) (lf 141304359002305) (lf 35736342749209)) (node (lf 10994736881380318601250) (lf 14967070875) (lf 3211615) (lf 10994736881380318601250)) (node (lf 12550856883) (lf 827465) (lf 15033171992) (lf 12550856883))))))
set_option maxRecDepth 524288 in
private def p2456476 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5635280148b4f1a6400a45a18d5200522cec5f50029166e32980148b3319e400a45878c7600522c2c6950029160e35080148af71a7400a45778d1e00522b1c69100290c06180801485770aec00a42bd857a005217bc2f700290ae615c8014857f0afc00a45418ac61502298c5630a610bce2c282f28abb16142c1453d8b3614f2293c5a10f2d14462d0851089171674245451f8b4e157200ec5870039122e2cc848a867b15ec19e42f38aee0bca024c5270091007628f801c86c31fb41b0429383fe0a4a1ddc32107751fb60f187ec8f3b0d041c2461b83ee1e720b2c02f02c90cf615a833c88af0c8422b4395863e0e52161c2b30585026601680988a2b0c9c30d4039806200e219dc3230675027e019809e814300cc05043a7864e0e9a16ac2b905a911a6194846888d70afc28a43cb857e0f2a1d4c32707510b7615d82dc85b30aec16c4413865211aa16dc2bb05b506ee0dd841280ef00cc03b47ef866a01423d3c39d076d14ae25482d707d5000600087a70a551fb628187ee8b630b8c1f845118a2200022d7c5b108de16ba2b6c417033915862b685608f1315242adc5b10ab51d6e031875a83bb07743c4459f892a0fb2287c001027e143c2cf85388b2f0e742c7c333076515c62d8859683ab07940ea80508a6f061411f4523899208fa24cc1870261124e0ee805087770bcc22b85710b42163a1b0c24b0fda131c145824b03b2140c3d780b3047a09042498205082613c2151c0490a46167c29b404b809a012c151435b864e0c8c1dd424386b612441b0423d8486126411e47f1888611fa3f7c2490fdb0a2c15847eb88be12023f4c4b109a51536258854c8fcf0fe420086b68e5f115439747e58496182a27bc2290be10a6e14d829d00a113d627b848d09e91f8e194832309011e8e21384230dd915362a687a309a51f8604987df87260d722dac3930a9a16d42724413882606323eec141030a066a3edc18502611f6625884e88faf167c28780008fab128c1e384a08af315e417947d3881612023e8c1f9049e0862110c1ef04411f3e040821083c307bc1074097812e087a0e9c1e103a601423e6c41f09a115d625d85750d7b1af41b686088a5b0c5c1a545218a4214b23c2c5670551149629280488d57159415440f5892e0d32061c0f5018515ce2b982f28afb040c154457589761aac36a87cb0f09145e2be82f30a2e15d23e5c4970f611f1624a84da859b0b341ef47bd8396108c25b826f09a21eae38c82a6890b1214268461b81de018c0284611859e0d2a307c3bf0eb918360ab82d307bd16f62de860f06da179a2dec7ab0c2a184430685bd0f8a184c16b84a90f7a186c19982e50f8e0b1418387c988b20f141f547c7872e0d141ac47bd87fa1ef23e2c3670bcd1f0e13c82a68f7f1c7c3d2461786820d2a2dec6150c2218342de861907f20fdc30d861706661efc16e87c185920b923dfc3f70f7b1ee430b47bb828a0f720ebc1d700a11ee619f87048f6f10b43dac3c107b51ece22f816d07d91da625d87688f630b141a547af83d6076402847ad866e01423d5c36b0bcd1ea60f8820e8f4f168428847a5896213423d1c59d0b511e8625c82308f3f118c0eb84808f3b0a0410f4793890e134a149c79300a202cc14982408f27060c3c9479b85920f6a3ccc3c307b91e5e2b882f28f2b0b5c25483f08f270a4411f4791852e0a64028478f8d0610e4343478d873a1294279478b830a09123bdc33f06990a26143828881db090412280ed0ef51e260e880508f0f126c1a64785897a12fc183478384be13723c0c7330b451dfe146828f00a11df60c2819c8ef706e40284779828e0862299c5a70a651dde3a782148eeb105c23e477388720f723b8c1df0882120a3b7c3b3077a03bc08f476d862e136a3b5c4a30ed3117c2784767895a0d723b2c2d709520d7a3b1c4b1084e13423b0c4b709a51d7e34283f70d051d7616483de808b066c0ce831b00890a2614480508eb706dc07680508eb30c8c19282e88a6b148429a475786820d323aac50d07791d4e252835c8ea312ec26d452f85ae0fc2058c0b10a56168429745458a9a16742a2474f8a96159a2a1c5a10a851d361cd83848e970ccc17447398e7218f2333c333077916262ce85888b8b199c2e280148e93079c23d474787ce139a3a2c22b0bd51d0e0f384808b5f16bc27347418792128239fc0f501811cf614084e88e77012417985250b4215c239cc1550d691cde38c82aa8e6b0cfc1af45598a421562399c5b10b5d16d62ce85b48e630efc1f6407781e201dc04f472f87261392396c33f06b91cae2da85578b3a155a2a8c5210aa11ca619f83588e4f105c26845978b2e122a392c1f704de087a358c08d043114a62fb83670d61146e024851b0a511c8e09d820e832708c42688193054d1c8621e83dc8e3f14742d4471d83e2084238dc2a90e33159c2d2c5a70b491c5e11386548b2b15942a9c5b10aa5145609583ca8a27000428a85128b1716542c5471583de08422b5c5210ad51c4e21c84da8a3b14742a64711867207a424045198002146c28c470f896e13422a5c5a70a95151e0ef847a839f01240e785230b3e151a386c25504720682385c11902260142181c30300291c261b1836b0bf91c1e32f83f90cc11c16164834a8e071bfc375870187f21bb237fc3fd07ee1bca37ec1cb054d) (q (ReplayFast.packedGroup 6 0x14742ad85a9046602b406a803f00be0764094865c83b3076440084c509a2105c23f84ed0f390766216845b08fd04a61e684830fa6114a023c50909c2221c21f88311001008e44181290c9a195c2e1888b0efe199425c82ad04da2234440807b03e21c742a4855b046602b406a8023008e0c6c18a84828253223430f85c30cae0a2443d8663112219740948881056104a63d781d90166179406a8023008e0bec18c831b031a0f0c09483e09123195c2e183610cca01ec441888f884e04ec3dfc7bf0429223606c888d06320d4a446c0d9008e00941a9488b910222260f382b0910f10bc27041a580820692442c4e9036a1392441c22b0c692206286874c831707a411f818b0b35176626485d890ff10b41ee487d8306066a43dc4c10a121372151c6f104f21972087c2a3021d1f6e10283c702821f6a43cc33f106e0d322d0c443086216823f9c49b07b5001600580048fdf0c9419483ee839b07343f9472f89521cba1adc35b0fdd0afe24d82be85870acc16145e584961792291c2050a451f3e0f887ce8a73081c29c400589960012427c4a5109d21de1df83dc858f0efc1634015886600523ffc5090ffd0b7601a82dc85b700d416d48618312091238fc2c9069d17d60ef847c850f1c7c26b40bd850e0914094818c800b02f4103800f000a0c142fa8861048921d624783dc90e705b4255882e868f026c1a3835c8f6b0b243da42d9806a0b6215fc34b069a00a403782be90e30f1c0b383ec90df095405a80d690db04d4289486b88461e92397c2d70a561cbc1ac4869862e120a433c67f039618a2432c34d0696022415c48638b521d8a430c1b90319217e23184f090bb105c241485b8816104a42cc201057521461df8157028a0aec1f843f389520b5c1f941bd837206f40984209802608221a4c34900e20e12104c01100120c1c104880c908b12cc20d84d0908301ec16047d7894621422b7c389108901fe10a820f00fe021424381f30f26144c2688389071e2102161c7d70ade0b0a428c467051a13c22e2c85107ee0ff433986750bde17143e3c36b0cdd17162e2866b86ce19b22e2c3330cd60b5c42a84a905ca1f1c2e242c185820d4a29ec53d00911da627d84a30ed10f461e8820e8ee3141c3b84857826e144a42ac459078a14aa429c459078a0fb23d6c7eb109a1eb2428c66906da17ba427c39d0a0213ba426c45f094613bc07c84f0909712cc20e84d09093013401c45c5858a1712423c08d0699211625a84d2821b0a9c155810104ea043439d4843842a083c04186528a23149402485110ca601f41084841883615ca41fc2c90c1e0d4c099807b042920f613d827d0e75106620c883c8fe7071c3f9873b107b12cc26847818f021e9241dc21100f60d3241cc7a504f21c6a41bc35f06b203dc037809e906b0cfc1a548338ae21522418c4bf09b920be1df83f0905b024c1c982429057127c1a648298c9a12dc331448b891616a2080c27702020aa2196c32d0639084e09e82128a6f081429b41e9840e02d412041d783d2075a413c0eb013d209619982ea90470d34410c02905a91fbe1db83bd07421fba3f8c20104060ae20f2c1e506621fc240ec2c9103a0f7a40fc39d0e51207624d834e8a63134438f820e815f08c41198407015e14c42bc481b81360d1c3b2427f869207f4250427188aa139206ec27105520374119409583ee025413f458d89560f1c0b883ec88570a0427342f388560bcc2c6481982120aaa28bc6ed0dc6140437843918a2e0e4240bc109009120561e183e0902703fc154427f84fe087a2d0c6d30026002400885a090230edc1c984e88fef12fc25e85fb00121fda3fdc0150ff5203e3fc843f0d0d005621c84450da2004c004801100291fee37686c9087e004c00487fa8fef17ec25e84bf0fed041e08382a8901b0af415f84a0901703fc13882a89013111c26f43218afe0e52000c00101310c7e190831f09c9201e15a82b70ae1201613984e8858f0b1c1ed4803897a10cc26f47f98cfa1fe231fc71d04e61d3c154461584f609f40244587888a10cc31f85868217042c08186149003195c00980090022166a2e2c0090b891ffe12e87fd888213823fdc0110af5161e00980110012161a3fcc013002200242cc47f7802600442ce45c5802600442e247f584aa00f40cd47f3838e106439d4523830a148c00947ed83c6143415846c58d8a0dac2fd47978b3a0d9c2c2474d8cb61b5e1b585ec8d53169c1b5859c8bff1c2436b83670bfd1a960f785cf0422152c2aa46a189960e1234ec65506da17b2294c52906ca0db42fe46998d2a17fc1b686b28d2b0dac348c3690bed090e121835d09520b6a347c3c1094119e610382050601194e0f981f50a2518ee18b83508beb132c2df824081770d0426580bb0e9917961448051016608f22ecc2050489174624b834e8b9f07bc10f45c783de08721f7c3ef091e0fca2dfc0bd060114e624f820505720d4209fc7d70a2614e42b98425027d0d8628183608527095414940158bc600522d3c5d90b4d16862f285a08b3b16ec2ce459b8b86166a2ccc5c70b31161e2df85868b0b17542c245838bc2160a2bdc5dd0af515de2e685768b9312fc3ce43078ba20c1a2b1c5cf0ac50aee01a82ba85bb0c9416e42d9864a0b6216dc32505b50c1e2e483068027004c183400980120c1a008c011060d) (ReplayFast.packedGroup 6 0x12ac0b845a188821682012c319004920860fa8210902f041415547ab83961eac435453b88e21e920b2c5270a7605923f7c0ff0fdd204600880090a71094e260825309b91ff613187fc901f05643e8480981fe205a400c2310fff04940b247938f26132400847c58a0e10e43e283da803f007c01488248feb042c15447ef821214923ccc14b0f311dd622a877485670adc15983d50d351fb622a847c8fc7111426f41a190960682052c0a50e291c8e1e083dc850f112c26f410d8e46109c14341018202212c0d0810c82bf0b24307815f069d1d1e2138838833309e42a987330e8e06623f0c14102ce05e23edc3e50f720b720ecc1d90e451ec641188348f5f054443a41d183a221f2038c5530e6601c42e7479d905a13a20c4c03b04aa127c24b834106860af411f82d103120022122c23f0f3a09123d6c5530e66087c41687d88f53099c3fe479d81e60302395c4b900961cac2744793840e02d443080108efb051c3be4791810a0aa23c5c1b30439009601282d48eff09e4139864c8ee70cdc174417b82f604c2275c45509d51d3e3a7823882a7050c0a985a68edb0aa41538059038a043a3adc14302a6166201fc03f041d1d6644283bb09c91d3e3a787a88eab12ac0b98291044505c61e381708e4302343bd47198112023c40646d58012004c36a470d866e1faa0f4c4c703d10576169815d07c11c2e0b580508dab00442ce41c784ea071c15346d380120044009857a80cf11e4033847a82e305c41f846d18d1e17922cfc45f0b3d1b361b686b48d930db433d46c586da1aea2cfc59f109d1b061b586808caf0efc306865709411abe0b081788cfb19f437683ff0d7119f620083fd0d69195e0b68657105d14be2f283de846f08dc2974665867e1ec232bc20310b1189e0048011002616122fdc0110012004c2d345f586d61b922f2c2d3059e176618385c38022004c15c459b8022004c004858289ff13fc3c1456d878612821f1c2cf08920f8a2a6c06f012114e600985768a470b2c045835289db099c40444938d0e10bc407435f89f61c4a019c033006a0d7a1adc32306b510f61df815107bd1086136878c882b126c20b83dc819f05441df872080b7033c02d403b819e00ea104c0cf04110d8606787ac83af033c0eb4009819e0022008c0cf0021074e06781d28027033c009429b819e0a6a194c0cf0f210c9e067877e83ab033c0ea4325819e1eba076c0cf01d90a4e06782928513033c1444051819e0142191c0cf0e150b4604582d106a50b0616083d48043053c0bc8021003e0d4a18ac25900d10bfe1a5802906990bf61a5834d0eda208217ac37d09410afe2a6820e85430b241a9423d8db2111c314423984e60aa211bc3c709361d9411ac033057d07ae12b84de825b09bc15340cf825a1b241fe80ce83c710840eec38f09ad00fe01f821482bf052c0af81a586860af20bbc1550ee5033e36285fb03ba1b4c1948323019e1b4423c847d03861434280867d0daa078c3138325064605dc1b686570d5e069417280bd05921b220f1c6d1019e0c8c19485f483bb1b441948323019e077423c41bd829a1f420d2c327065209b413c86d50a0213d20c5c14f0349012e0fb804a82ef0c9419383670379033e368818b02ee033a0dec6c1095a1ca20bbc6d1031610f436483ff0d5e05dc3ac418b8da2062c0de86d303bb141c36241bd85fe0bd4267812d08a506860e4873a825b04b419283230f81062e0c586d102ea1f8a0ccc1ef04f208720c5c18b05fe0bd422987ef0d9a0c9419183fb0f821aba0c5c7ef0d9a0bf417f83f70ff504b6357836d0bf504a63e187190f49033e21e86c90fde0fdc36640bd854e1c643b140858e9e1c52038c7e109d1017e0b387da8077061400680070076095402f8523047a010c059800d03ba1f72034c4c109b9017e006806900be1d6c0db807101e6124a038c25501a9016e21a805a80d306140068007007609541028043007a004c14487910792176426480f305260a840de81c10332105202fc185001a001c01d8255040a05043ee87f50086004c1e485d9037a03cc028405b8892004a025c2810439011e2a585a50f26084201fc0850ca500ee12a80b9099619e43c5402389020c4c23d4005800a046c3a64005800a078c011803f0b86011c02180410096034c29c803a8097010404380cf0b36061411e404781b2022c04387dd0b3500fe011800503c6170c32b8289007a035438680b9088610c440040238046034c00280d9007a19343ff8663045618d441481e30b86195c01f87ed0e9900fe05681f104da03cc11980510abe156c0dc851d0b46083c26881330ad9008e32680050ffe198c115863503e220a40f185c30cae01ec38e85490e66008c01e8881056209b43bf866510221d32011c51d0b5215242ad81e301aa02b411a817b0e4e0682002c023000a036402f87550e9900ee05c88010992062a002c22b1102011c33186350252199430f802303d60ac4025800501aa01c411c823700760ce43a6403b8c6a01ec0f58069111e007c32e859b078605140bb8130800b18d4094802303d60ac40258665008e198c30f807b0b8600fc01d80cf00b6017c447865d090610b44008005099619e42cd80bd048a04b40bc42ad842a076628e88628253011c331807b004607ac2e186570a060d84158864d105209b40f8871d0a92))) (q (q (ReplayFast.packedGroup 6 0x129419f84a10066222a049c501054a0cfc1ce875300ee08b41b6833f108e024c08185bc81270cfc1ce875301261294019881f024615942b385530b4a054c392812e82a70cfc252803308461344257838510f620d40fd87d50da21c0a097c6750d7207e4247889482470aa4155826d04de072c33a84c703f213e42508247025e06ea04ac09502460dac3744123812a1d3404a85ff012a0cfc0a981c106d61a6431586430d2e1b0c2eb86e70396194c09185670e0a152c18686e283830dac34c86430382029605280a701521a920e0c33f094a00cc1368819098e13c4279845b08c60e8c1d280510bf600dc19882c505d5054e04a81c106d61a6431586e706be072c3de82a705561f1c136810b04a21ac40f4815283830cfc04a836b0d3218ac0e0835f108e1fd21afc33f0ace16941af866f096e134421387050dc50d7e19f84a50066131c0fc84a1091e1b8c1fb888b0dc9070619f84a5006609b440c84c703f213c427984a1091e117c22d846b07961ac4007812f0e7e091a04ac0950c66198c0e0864b013e0cfc1ce81350ea61be4049859504da09bc33b878c838302541528543013d028e06b80ec813f0d9c36f4095813e025404b81c1084202161af8367021203fc15285d30dba219c35f86930c82194c042812304ea028a1afc2a506ce14a436e88670c820ff41fc82ab0db21b6c2b3854b107d07060e08420832b065409c88428383070408183670baa184c1ad852883830d9c2ea86410a520ccc1ad861301021e4438a827504ee14742b485a90556212c0e181c910ba070204ac09f012a025c0c9c42103260d9c0fc86dd0f7a19b20c9c3670a521b742ea848f02fb0ff436c4095812a025e1b38628812b0d7c04a842103ee09bc0c980a7043d025621084b7054a07dc13782a9032615942b38097012a156c2d286bf0baa08c4119884b09a613440be8375085214a4447833306b6014c3b7436184ea0714153435f86c20d7a210c3670cb10d861b385290baa19b42638299052e0ca40eb836105ba1dca1afc66b098e07e41b385290baa123c36c83f70ed61b6a0e0c4d109ae12d40e083670c2507061b3838f1125027e15281350a86027c30f861d038209b4137878d098e18820e0c39d067e1d4c049835f1131027e1528543073a0cfc3a98093013e0d7c0e084b709a2108c330850f0c910d7e07d87a683830a942a1839d067e1d4c04984a50066108421184d1095e1e9c1af878d09de070419144218cc219d432484211131027e2d6856b073a0cfc3a987a701f603ac154809f04da01bc07a878c8a870cfc423835f873a0cfc3a987a7076603ac1af4135873a0cfc3a984a50066207c3d38597076603ac16d83390e16167a091c7bd038e1bf415587ef04ee04242a181350a8a048a329c5ad0ad6154415580a90e29108626384208a2310d4391450f84de22621adc33306b512ce2f2880686bf019408f41958ca60652186c13b03c1065e25d835e832b084403e881c814b0aa444c85670a9602920bfc1210a1d028e2b3854b026902162ca86fd01460212091c84b0846135c26884b3061a06540cb812302fd04d60f081350a21064e25b85550aa6147c2d28565032514460f081390a2116562ca86fc86b71e7c1ad4899855216562ca85ce90af04f442b40d781ae0174069489786f60ea242fc0510652217a26ac33709050c3e065830f09a919360f781f10c99005600a87fb085e1bb22cbc5010b2d0a4e33985e1052618ba38dc71b09a1225616b8702903319bc137865a901b0c1c008880c8cef12ec2638676896712d4259881891271afc44748198e76073440c473f86fe1cfa448c14d0431223e34985d30e751e4e43780430f25220601d85828eeb12c42d685b70f4a1dd427347ed8fda139240ec5130ca604d41074321828a0af218fc31f0a4e0c843ac471989120f52247c2c902aa0f7c40e848f092a0f0c38c40bd910202f2446c0810e29176617f834b058a1762445c49b078e21ea443c3330ee61dba442c07b0e29220e13e827b039d216624b84bd097e21623d6c1ef04f21eb420a46b183f21ac2409c7a50fd2212c185839083eb10a420e8578817b1d8c09d80bd0b5a07140fa856b1025220613d827d0ec604ec2d681f50ad61544155884310111ac612886b0900f10ec1ed45418ec207c42588565100e150243fc4cb0bc91d8608180810c7d15060f88273096215942b3855b0e66152c2d282330fb21c743d2876101c60de403e85408d5703ec3554791820602043c8487d811603620fac763039216b40248551108504fe09b813d0276152c2d282110f4a21142b781f5027d1dde08180810eee0aa23cec7330aa612e43ce861a90f70bfc4324875869a0d2c17f808705710f061e0887e833f009416a8317033d07ae26081ea90c70f4c3d24861892e132426588598bca0d2a20ac1ef0a92168c0f0883b0f4a04cc20a484f810e022c2ce47a189ba138424b852d0fed164e04780890b39150618580ae88130fec1fb86b4836707dc2a9855b0e66012c3d084e70366102440084570a82164a416c0b50b0520360048013101920060fb84b91002012a0d0c1c5034113fe25d84fe90530c4c27042538a0e094a395c2810e55195e25586568b3f12942cf482584ce0a1a411c3bf07bd1dce01b87728efb093c3be479384aa1e4a1a3c4ad068d1d560ff875482e3) (ReplayFast.packedGroup 6 0xaa410e823101ba06a402c853d0ffd0a0e020887c81cb12c40f786cb0d3e1bfc38a828308da152428e85530e6616a442287a50ade10943ac831f01ce039410f4283896207bc38a85490a3a16a442284d10fd210941e7828307210c8e1b686b686431bd42f0836706da0ab436d86b7106a1c0c183c5070b1e0e5c12884bd05c710bc26d42d586ce1b6a160c4cb0992166a02dc05b10290ab61b3836d0db61ee435b428590ae210a051c207016a028a03ec07d10410a0e1b9857081870dfc061401f803e180a0e6c4190ade078c39d81cd102d094e037882684a30b2c16285c2846f10cc22281b283db0d9c36c41e989360f242ec41b3860e004c0048011031f0ae415e834a82ef125c25f84bd06a218ec00482d482c70a043ce4161897210aa0a1c1fb0ef102ee264887e80c30cdc240403f89921282010c03b0bd1007e0bd8021028605b411385eb003e00fc030858d02ed00fe2fb803f07fe216430040618b76069430083fd0c0a141c23083230ccd007e2f3817b054a082c030860107fe0ff40b185f70c0a058419986d50ee2007c3ab4021828612ac2dd816d00421e1c1a980f507da00fc0d282c50c020ff430284590eae1b5201fc5f70a520ffc19f86570c01008601085e7028605b4255884f04020f1c438803f0bee14a420083ff067e1814300865708b211840a28861019e063c098403f82f6050c25580210bce213c438845500f6181c0d985eb096216ec0d2860107fa1814230833306460ed41c984e50b6e16cc2a885a510c60852010c14302f605b41528607036617ac25585bb0bf217cc2dc80c500c218041ff83fd02c617dc30281610daa07a41b785ad0b5215442c4803f03da04cc09d85e903be00840bc8037046e01ec048871d00de17bc3aa80bb00a108de3c385b106a507b610a820f00f61224160403f87a6106c212803f0ae507a60bd8607036617ac0a1816d00c218040b182a507fe17dc1fe860502c21b541a08333096216ec2fc85f30b721e9420b876307a617a403f81df0a92154423e80210e661dd422a84e504e60e4c2f786a100be16fa030c5bb00c206941a6833f0a5106ce113814282ef213c0a9415f89520cfc25081fb10f5050e2f681e90bd605dc303815f0c020ffc1fe85f70286164c0a9c34d06a60cfc1a182cb0f2d050e30284b104f207ec0b3814302a61f64273839308aa0fbc438849102f60ccc1da80fb0e8e0d2c2f482e303be1f820a9c3c7096209e42db85b302a616942f7876300be17a20afc6070b7606cc0af860f0296164a0d9c17b0b7617dc294840109520cfc302815510ee0f0420b843b0daa20e41cb80fb10f60edc239887082ef16ec44581b30c0205dc0d28605080217da0d9c17b04f20f941ff83fd0bee181412985070bde199c25c81b30d5507a62f6817b054a138c2dd820b03d217f4294825103da069430083fd0c0a1dcc1998507046e1dbc3d0866701a20d320d2c3bf0c1e1c143068145034909460f7860704a209e42a98733043e0d5c3ec426b8a92168c431820e84a3181c0f785490b46105410787a507a618020f6c5bb03da126c1a182370c0a0ff4300860f0c1a0c8211bc3330a0e199c1d980ef112d07b61528705069a0d2c30082e107fa181428387710f42199c068801e83d317b40bd85bb09520cfc43c82d70bee10041ff86050c021eb4303850703272164389417b89c6064c0bd85ff09520cfc39a88370e5203dc3ab83a682f71a640b6817b0bfd064e34c82d70bfd05ee255823680c30efc03d80c5041616ec03085490e6618340488073068601bc38285290952090c2508393095e218427482730bdd01861df87150e3a085410885ed0bde04cc0f684ab0c1e2184250833f05b221ca00fc333003e141c04886670ede221c007806300c21c441f486ae82c70ffc2fb83fd0c0a031410582c506a6007c04883430695058642984ab0459054e0fb85610ab20874118816302f5038e142823301c613a2095c56f054e0aa407e81cc824f109c3b185ad0b5215442c48719041d01d61b585f0804f009c0a2812b024e17c41b6867b06ce19fc3ca875e804f054c01385990be201d4037819303d20584364825106621a1a128c2c90f8a1b020f4c5f100ea01bc0f4419382a6064c04385f100ea01bc13581e982a21a0c1fb83ff04a106c614182310362139a0c9c1930d1617c41af868708421b020c9c5f107961a0c013819302821664037807507fe0d9c0f4875e832717c40a9863707961a0c1af807b02660ab40c986c0855b188c156868887970d7c0a98637004e01ec09981450b3201d42f882150a3a16a4343836b0d02064c34484210d160f2c1eb834a8843140409a812e87971e9420b836d0f3619ea1afc3a5028a009c1af43a587fa1a0a1afc59900de01d42f8833187f21004128c3670d0a07a633d87650cfd070617c8305089d06ee17c830508a5064e343850709c2137425f849282a702243ad412f86ce19fa091c0890fa1042e25387b2812b0dac3014093898a0e12042c0e50b9d00ce04a803306d6196c280869d06ce1964252881f05ae1c1a019c033012e00cc04a85ff0a02064c0424033812a00cc049836b0c55024e2528501103e18c41b6862505ae0fe43174033812a0a941168093067e0dac34c8033108e042a019c35f067e129401982a91032131c0fc848f0dc6048c1fb85f48247)) (q (ReplayFast.packedGroup 6 0xdb42fc43cb87960fdc36343cb87960fe436743cb8bf213541b686ad0fb60f2a0c4c03b031211620bdc4d50c1205ec1eb84e987ee180226ac36b01f112ae0078007012112a6047880e81db0874156883681af035c07680d28947031c3cd448f87861d721ddc4b10fb2139c42587e90f4a0dc418583ba88f7088c09384f088e7126c1f04471824e13ba235c4330f69119e28481e7085e08e423d4465845e084c10084a081f303e41fb86e307af17fc3dc869881f303e41eb86990bfe20d419b825087af1a641a085ff05fe1d5c160821d055a01bc41b81710b4d03e61eb86e701f21b8c20080030d650f5e1fc86e68653075c1eb429f87ee088c03340f987fa1b9a033c4f109de11ec03380f9065206dc14d829e88c30c9c2794245801e061401d8244808b0cfc10e84a08007000c022415f8006057a128c00304a1058e001816288bf000c42f4459800621d2209c003082510f6001887a8313000c0c4442b80062192210c0030fe1075e00181d68833000c33c41d38006074a15cc00305710c0600183008607000c18142bd80060af217bc00305ed090e00182428537000c14d432980060ca2193c003064d075600181d4864b000c192441580061452076c00301d90a26001828880a3000c02841af86d618120d2c167035d00060168000800b193c30580050cc1063e001818e808b0694022417b82f601120afc15f0089042e08580448827222c02243f38f9201121f8c87100890fbe439804487db208c02243eb8fc201121f2c73100890f5e3868044819f033c02243c78cae01121e2c43d008905c60b8804480bf017c02243bf8e5e01121d7c3f300890dce417804486bf2144022435b8fae01121a8c52b00890cde42a80448647214c022432190ee0112183c76900890b9e426804485bb206c02242c7858e011216dc58d00890b5e3f5804485ab183c02242c18eca01120b7c16f008905ce0b9804482d705ac022416782ce0112156c2d700890a4e23080448523119c022428b88ca011211cc459008908be1e3804482db05b402242238946011210ec4a90089084e2558044835f0fbc022416987da01120b2c3f1008904fe1f58044826b0f94381412788be0112072c3c50089031e1df804481470f9416e403587ca104a018c3e505b500360ed82b08017020c1094003800617341b685ba800700c4006800300161aa2018c03500620b9c164874b0bba0ff42f140958276049a022c0c7008a039411686850c8e180c04a86e50d961a7c2f085df043a1bcc05186190102040c15686eb06ce1b6c19f81350a021bdc31f80bd0ce60db40d7862f0d6e075c19983af02ca014c09f851d0aa215a43ba8883055504fe081808100fa085442b813f0c2a1e120b2c1ff095a047c02881690522060c111824701361cfc1da4135808a180c07280a306ce1b6c19f80950dca0874379822d0bc204d41b681af0d6e075c19981650edd028e145821d0de608bc31782390ce60cdc0514239845e087437980e50d0a180c04a86e50bc208e437b850106b60c8a117c21d0de6011432380e50d0a180c04a86e50d961a7c2f085df017a1bdc280835b07fe1ada051c22f012a1b9402280e5045a06440ef83210146046422182c105250a2e15686ea843b11b430187030fce0d9c16488350db5039602286470c06025437280e50de608a432f81ef060e1bd438187e706ce0b2436d833f043a0d3c03d835e81cb0254372850d05aa1bdc1b982af02361864114865f01ca1bd4270828b09b9039602286470c06020404a836706da1b6c07283510d6d0dce04a86e50a1a180c333832285ab0254372850d05aa180a0c5c08107a60852051c5e1066e00ec12a83210316160c43780a300860b02156c2ad0c050b5609a82d4847312dc022864703e2180c36585df055a150413986eb101608e415383fd04d604240e7855b0e6606c2183c60306ce1b6c19f836d0d6e025437285e1055a1c0c183834a835f180c1b386db095a0254372809d073e06ba1afc0450c8e180c108851d06ce0db42d486db06be1ada133c26709bd0c8612a8320849b093403443378116021c44043218076034c141882c851710fc1454165866e0134240885b09a9011602280c7812a0c84372404587ae180c11586850bc2031c0fc8419091e1bac08184210c5e093c11586850bc2031c0fc8419091e1bac08184210c5e053409187d1011e160c0c284150de6077c1b386db018a0254372837304da0aa43ee856b008a01740b24421899e08ac34282270cbe06443a380330ded106635b836d0c05105606381f90bc211b4381848f0fcd0f5e30c872107ad0fa627d8750818f19cc04a86e504561a14113865f018e0c86190860287af1b6c1b38602879f12e439e43cb86661f021b9c33f06e60ebe3e582c086e7178429b887a843b12bc258821d0dee14143c6435f8f9a0d463dc86ea851712fc25e859a843b12dc258867305161bda0d7c36706ba1b6a0b2c667066614043ba86f6818f1b2c34f85df096e09bc0fb83310b5a134c268830b024a15542a9851f0aca08cc11882a906ea101c1d780c70721049625b83310b5a1344269830b04de07dc10e80a70aca156c119823106ea06bc092840702c9029e13781f7043a087c25b84d109a60c2c09682a9035211c402c80a701be0ebc0e7810f0ade0682198c26f03ee15ac2ac8561025a) (ReplayFast.packedGroup 6 0xe0e009800900220aea0fac505098a0e641c1415182a2025a0eec2a70392212c2cf851b0ade07d40ee857883430aa415582770341124e1998501076511ce1d285ea85c70ccc2e682e288c320d43bd8515067e0d6439a8837072e153401485d90e821162227c835094a0e7427e8729081b0b841d94407867e0b04076807701ea20ac12043a586da18f41b386410f7219141b6863d06ce19041b583fd0bd21922124c249012d0e0e2ca846084bb097404b431b867e058a18ac38309b509d642c84ec846f044c29f40c3846e216406184da846f10cc22287f906821c141e6878f080219ea061c4d901861a0c0bb82c905421c14013847282ef0c6c33d40c382f609d2034c0690186097c33d817709b205ec34383a507f2128a0bbc51504be136c0bb868308e208da0bbc51509b6097c0bb875707fa124a0bbc25f02ee03442eb827587fa1a1a0bbc25f00e9030e03482750cf60c0c1eb811b0bf60c540bb8497097a12fc0458087018614e2181c36b0bed09d62fa82750706137213ac275080e141c34383a50a2a101c238852a84eb09d40bd84ff074a1a1a13ac5f504ea0c0c1fac77b0e110c0e27f86d706060dac3fb43038a1206bc043808b09be113c206830304020dac384860107ea011230ac145091d09d613a84ff8f721c2213ac21b0a1213fc1b186150dda1b741fb82748c2b13fc1b1817d04360fe413a461386d618022fac6650bea17fe09785f08beb1994384840680d301a412f831a8abb12b42ff41778aba13840bb878280d30da4034458f89822164338452b8fc6200c3fc406980d20c6e1b685f080d30f5c08d85fb00d2125c25e84bf0366030e27088290c760c6c1dc80870186035228fc39d0b7e16541934275867e03b43ab8274880f0f5c295434f8596023c1a74335823a0edc1de83a106690dd6284851e84eb08742fa421f8a16147a038c33f043a01c2092c3330a02163a070c3f9064102be13a878a80db09bc0fb85650aa6087c2b385a50ab612dc092823309a2134c070806d080e0dd418580ae8c1f0e642a144f9851613e2305c341072e090c03b86a08c07142c2a045f5867e17d22ffc2010ad917ee1eb84dc8217125408542d78a020b5a0dac33308f906b60da81ad054d17a61fb8336812f17a41b6836b0c4a17ec31687b9012d17ee31283fd0c620fdc1b383370c5117e6109803e88f7140423d45f5855a0b042fa8728807f039401f45f581ee0e9a17ec4bf06820bf22a6c2ff0a9a0d32078c0f107090e061c083848bcf11142198010805300a42104599867e16620dfc6050bce0d9c1b686dd0d720cfc0df45e78c0a0fdc376836d06ce1ae43dc86dc8a1f0d0c15e4269832209a219ac33500a10ba6068811e846b07240e28048837f14f4156821d05820d6407b82350a1e0d440df8051006e0ba40d783348bc7142c444447986860d7a166c33308f100862f785e70042213a0abc1570599178628587488bbf0d4c3ab82508bbb0ce408c83bc86470fdc378401b82da0c8a00cc01b003208522ebc3330779157642c84dc8a7f046402844b987320f2a1dac115073e0ee21bcc1f709720ed4119853f06f215741ca45d5853a0e84279440784de07dc25b85650ace156c2d282310ade134c1fc840706160fdc179447f83aa11fa08ec115023a01422e6c3970765170e13c80a48b7f12941ce84f2890b07842a7851d0b1616a424283d4871b0e3415f43e584260f92297c30b080a0bca06bc4cb0172035a28fc3330a3d1436285811d022a1432289c3c10a5d11c61a08704866f0cfc10e82ad066e0d621e5c22308e1067610e833f0795061e0c384370339057e209815e82e3144c02440a782e2029a198c171066104960b88124839b05c40e6412b82e204aa05ec171017907d60b881f48b7705c440945b182e220f22d3c171101106860b881a0839f05c40e7410182e204022cfc1710ed9043e0b8810e80ff05c403f40af82e202ba2cdc1710c290bce0b882f2872305c41c8452782e2149a2bcc1710af1146e0b8851a8a4b05c4292457382e215ca024c1710091128619783bc87cb05b41f24383897e12f40d9437b818a024217ac37b05e90e061c08383094116662528597873a0d622cac335023a0ee22c7c39d07650b9619982e489230b2c248834306820af4128823907e10cde1998397055a0cdc12882e48b1b05541e0458386660eca2b1c33f0f61158619783b28a8b055416a43cb855a0d62032c3b700ca0eca171c5d90a2a0b8a0b8c3cb02e1150e1d98333087211d417e849109dd150619984828a7b08bc0b3850e8a57145426e451f87660ef4077811d0a1b014419284b3852612021dac281100106c625c81b081c712e407143ab85f212ca1d3c3ab074d03e61da80f887730ee407c43b7876e03e21d9c3b301f10ef61de80f8823b047407c4113822603e208ac11501f10e5e1cb80f886730ce407c4335866a03e2199c33301f10e7e1cf80f887630ec407c43a1874203e21cdc39b01f10e661cc80f8873b0e7407c432f865e03e2195c32b01f1140628080f88233046407c450b8a1a03e2283c50701f113f627e80f88a0b141407c411b823603e21ebc50b01f105ee27d850702f50b1e22282c682e30f5c35685f906ce1afc10e82ad067e1dec39a82ff01da01bc0b885628a2b125c25e84bf0bb1143e10e82ad02c913560a8832087af)))) (q (q (ReplayFast.packedGroup 6 0xe6423884930db20ff436e41d18a520dac1b381d1092e130c2ec41d18a0a07441ad833483a30fe429483190db90696115847282bb141428f405b8e0a1ee402d849b068605742c2419386ce0db433886690f7219b20c6c1bf07fa0fe433e853d03d905f61b3817c81d70ff4068c401019b1bbc00186ba80c70e8414e84f4809b141c00884bf001217ec02682af0bad0136283801103260bf2004c00901d608b2004c0cd0a0e00440c98009093203ac03184bf060a0be406e8341062a137417e86170eae0bfc17383330bae10841d980fb01a20e4c1cd837f04d212ac08f804d031a091c136812f0552159439984eb090103a61fb84b2819b03a40088397097e0d141c28507076e033426e40e980220e5c25f8345070a141c1db80e900ca047a075c507002212fc26e82170ead018e283801100c60be418a847707720e6c0eb40638a0e004425f81d701de0ecc23b84da8023141c00882d3062a136c270832f01d6069403183b301ea03bc17441a585a6141c250831481d7141c1698315065e120a050c0eb04a61dec050401587e2069410e82d88027141c22140118a0e11b40c9801307f60fdc00a80110d69004e28381e708ce0dd40098483065e06ca009c46d087e1fec1ff88108023079c2a0400989760c5c21f81d104ee124c1cc80130012004415e85d884ef10fc0e88277073a0e643138365102109de25d85070a85074625d842f062d053e0a781d083c702342de41dd867e1c7a02dc2c908e2016a0e6c33305ad071e2aa85530b4a15941b082a90afa03f40ee419b897212620c4c50f08b104ae0e381e3039a09dc095402b807609540c484590a1e022c020828306a608dc015819a895310d40d9425b84b616f224cc4990de218240db86fb07f2000c35e43c787de05b40638213078e183427f44998c1206dc247c3fd037d11fe0f884b709790c8e08d85bc85630fdc1fe8127037d074e0e982b08633140c199879f066909be1eb84da830f07ec2b64159868205620bac18702ea09ba087c7a50962139c3ec83710a5d0126087819500910c5e27e84da811f143c1a6405f837a017c044c089011e063a0e0c33f058106e60ef85408293129c2ea405b8292016a00dc213003506de1b586bd06ce1b8419b87b90645001615281ef0c9a1f940024159892e093c22982450a1d050e0a1821902b2143a0cdc1b9036e066a06bc0d708e9068e24b834b087a06cc26683170632093c0c281a2812f1ebc04b419183220702034c19100d109d613a8096837b06f404b447988fe025a143c287012d061e0c3809682bb057404b44758f26025a229c4a9012d0916122809684cf099c04b445189aa025a1e2c3c5012d0fae1f5809680bf017c04b444b8a8e025a006c00d012d0a0e1418096837706440dd426f84de025a019c1910065048e09180968287050c04b44499122025a0e8c1d1012d111e288809688871ea404b419f833e025a0f5c1eb012d1106412809687c70f8c04b40cf819e025a01dc03b012d10ee2d08096887314dc04b41d383a6025a0eac1d5012d00f601e80968303060404b44378322114221ac437012d10c621a809687bb064422940418082025a0c2c185012d076e0ed8096831b06440c641a38346025a021c043012d0f2e22480968793112c04b43298862025a183c443012d0b9e220809685c7111c04b425784ae025a127c24f012d053e0a780968283050404b4147828e025a0acc159012d077e0ef8096829b053404b425b84b6025a12ac255012d0986130809685371df404b426f87921262131c07b0ef5060e3d187a481cf060c04b408581ce02120cdc19b012d06260c4809680b7016c04b42318dda1bbc35a86d90a0e0cfc17141f7889e1b620d3c3fd0c09026e06e809b0d21065e1318096821713dc00f86090976042c30283f908020ff40b685f70c020b5423c83c68217007c30484bb09f6065c300810b07ee17dc18382e706520a6a0cbc01f032e18220ccc01f0be1037606e860507f210041fe85f700061802096c3fd0c01037628380dd0c12007c2f88193025a0abc0cc412d8a0e138421f87f709b90376283812d087e10bc36a8399076610fc21786d5073212ec283846d067211d427784f5094e0c9c2f680dd0be104b6283875081bb007c304860509f6086c21f8439085e1b5430080dd06820fdc38482fd01da1d5a06ec42f087e1b5427d84bb0c1d029e0fb826f096e01b4154812d00b2029c11880dd034e073a053c55f0ab6155c2d180a68217129c08582df00620b7c1ee87290a51042e08583cb07bb0d941b4839d0bf907960f2809685cb14041ce83ca82b7056c04b42d3885e10fc0d9409b8f961fda00fc01f01361c241b488350bee0b24274409b81361424302801f0a0e064c2744199877a175c19785630a51028e3fe80968137181c1728601003e142430281990bda026c41a80a281370b2416982cf0bee14a40188369095a1ca439a839701361b542ce814507810666284860505ca1804258801f07ba17ac0f7819907f615242d185f70f4a20ec16484170fe50f760aa858d07ba10ec36a83fb068217dc38f848f0b250f763cc83dd0b261e1a172c3f7003d028e29480a30e120b92284c3f9003d13fe19f83430a1e0b641af848e89db022c043857a89b312c40f085b5076d0e360f7838c897b108c298407380e602420a4c149012d) (q (ReplayFast.packedGroup 6 0x6fc19983f7001616b42db806303be126425887750fd2006413e8371063d006619981cd08fa09c424c400b87ee0dac1b3836d000e000420f81bf00160f4c199841b084a109c20b856b0aa201f41428215031615cc05485bd06de0aac0e1847d047200ac0d9400b87ee0382000c36b091e0fdc1b38001095e12c425b849905ca11ec336826d052a029432c400187ee0d9c1b6800701c211b426885ad0ad6154403e82850016018c2c88499003206b422b82f10001006626885ad0aa2002c03e82850b521624290856b0b461ccc2d583f709ce139413d800106ee006400e4063899e0ac428081cd03be075c031803281c30cdc2e9400b89120f42000c56b0b4e0aa4136855100fa0fdc000820f001604dc28c833d003a126407084af07fa06fc1b5847a81c3122c268401d896215c413540018ad6169c15581c30552154403e85210b2216041fb848707fa13440df85a30b5216ac1ff87330b120dac00381cd093209f42cd839500ae0154272845705de000200cc59100fa0bb417880e109ce09ec13e859b0b4e0aac02b80550003000409e808300320072000c1ef03e60b0c00083d5041a02aa070c1ad08ad036634983fd0bd21a8a05ec39d093102ee05d846d04e602f424c40c1831a062205dc2a5018202ec32e40c188da0fe40be818d0cfa0b74291818e817b0fe41b5817d0cfa0e740ce40bb814a1a0a049c34d1056050a03fc0d90b7901ce21187be80570b14015406f85ea0d1a034c7270641012e2a880488057010c19640118502186c02580e3036205841e7835707ce0de2007c5f7000f003c35d80070a520cfc008869d00d21264258802b08e61c842b1843d0b7a01bc33d827902061c6c20b879880df0694015c00f0d7601a424c80110d3a001c294836b0b8619ec03986690c162044015840907f21ae421683c10bc2142c099845508ba047426c402b800e0dac0088529001e1aec34e80690932170c33d80730cd2182c408802b03de0cfc10e806f08b200ec10281d90d1e1ad2039c33f04c6052a037c0e500221a7403484990b8619ec294802b00e501a6008869d000e14a419f836b02ba12941ce85990ea619ec01880770126204426184f902be09b4052847280230044014c22708e5004600786bb002214a419f80290d6a0f0c2ae834b04c602ec334871d0a3a16a438784170f7500a62948007079a158a008c529095a001c19f836b0ac61dec17f834b087a1164014857708e615342de83470e6a0e741cb80310932204436885f902e619a43b0867a801f001c294833f06d6158c3bd82ff069621640078655095a10842ae86d1031e0e5c1a4400f86d614a40038563001e216419f82ff0ef600440c7843d00de11cc121839d072e12642f3826f0b8619ea008c859009a1ae41e183f900e5003e42c8529067e0dac22c872104ea11cc034855d0d3a170c052849904da13f42df40078a520cfc1b582f90c22003c008867b000e14a419f836b0c221ad434685cb00fe0b44390847307fa1ae4197856101f214040db80fb046e02f42e18043060e195418e84ad08420d1c39482bb006208bc01d816f030219a409881330e9d01fe294833f002219ec003824306d601fc1a58311011b03e411380a080ff14a4008867b067e001c2a6824280230dac294833f0c221ad41fe86b9065e142c1da83bd064a03a408e400786d614a419f861105f2001c007c6bb002219f2003c36b0a520be4003808d08e5001e1b58529073a1264258839f07260cfc30886b50d1a172c10583fd017a170c07086b903aa0c1c32a8669065e001c007847d08aa13942d985a510c5003e05e830709621fb417c85b70b6615442d2807f042a16f403d82d108ea0bda003c5cb0c221ad43468473017a0be400780070402061401d85bd0122030407a8353048e067c13681330eed0386258880503e21ccc135408d873a126419f86110d6a1dec04685bd020603843a3871681c30cfc21e839d099e184435a82fb028e068c1fb815e80571234015803110f100ae246802b023621e2015c69d02ba1264246833f06da0dac1eb86bb005616f4070883701e900ae19f80f500f6023423981ef029619a4015886103b21ad20a5c71d02c61522070c36b067e0db40ae811b07ae142c35c83fd0d6a184406286bb0932087417f88610cd205cc408839706ba1534215814b01c2168c18d82250ca90386387841701c105ce1b6836b02360f5c35d815d093207d410b411b867e046c1a582cf06220dac1de836d0d6a14341fe86b88237057424c833f06da0dac07a856300f6218442c86690d7605cc2de811b08b202341db8473072e204438e84110a920c6c16d865482e700c410e833f06da0dac1298811072e0d7403283b3076e0cec08e829304d21254050817302d109a61b58397043a0cfc1ae80c502be1532129c0c502ba126401880e503ea085c039c15f067e1dec17f80730089085e1b680310fd20e3c1c48403018a12c419f868d0992103c2b186690e1e085c239854d0f9e090c2a483930e6613942378758842f0bfc3cc842a83eb0db42d6855103ea132420785630cd20f3419087cf0e7107d61b685ad0aa2057c23980810e2a08a432a41d184c608420aec36b03a20e740ae85990062141403283b7064e047414884f482bb0dac0e8839d094a14140ae81f509860ecc19581b283a30d9c294836b03a2) (ReplayFast.packedGroup 6 0x92c2de40fb84ca16f207cc25f0b79021e04385bc8087010c2de40b9817216f2059c0b30b7902de05b85bc816b02d42de40f589c60e9a075c4e308d103a627183a881c713bc24c40e189e6126206bc4f10931032e1d084988193141424c40bb85161262058c297093102be14c849881570a3c24c40a9851a126204ec3a3093102662318498812f116c24c4091824e1262037c5030931018e27d849880b7088c24c4057898a126202ac4c30931014e2528498809f129c24c404b898e1262024c20300dd011e0a081748083097426e403f840a091201dc1e70c0500d60fc8158800f0db400340338d1201340df4013846e16f2004c38f061d000e1cc8498800300041b6836b000e002c0df83f900050006152801300020ff40df836b00120db41b380530d75004e1b580350b7a01043388013054a011c23680090dde00ec24c8517098e012c019403b8076004c01f81c903860a9402380090dde1a6c2ed80350b3612c40ca85490a3a1ccc2d485bb0f4a1fa41b8841706da139435a8455036900ee009803f038a07240e182a5008e0024377869b0bb600d402782a901fe01242a8803a809f00fc0e182a5008e0024377856b00770db401d86b509320ccc3ba403f854a011c00486ef0d36176c009803f054e159c2d2803b0932018c3d2403f854a011c00486ef008219c434d85db002600d42de8055009e06542a4851d0e6616a401f4055854a011c00486ef0d36004c01a85650ace1ccc2d2803f86da0d9c01d86b50db212641518333067e16ec3d287e9096200fc1b8841703ae1fb2027c46d0bb60aac08485a70b360d8424c85170cba131c025c1490bba129c22f404786ce004c37680410d36176c01a85bd0db2011c377867d0096015c24c404b8f5621ac035827b04fa16b4084804a808f1b6419f86710b1e096422c84df0a5a08140c8856303d204d402240418026082c1b6836b06ce1ad436c803b093209cc2e1865d095a010437681350f5603ac156846080830dac1b386d9067e00ec24c85c30cba00fc1b6846d03ae011c118403f895a02741cf835c80770d9c36c836d0d6a0dac02b401386d6004c04c8096802700d42de803b06d600fc03380130a2a19f201fc00106da0ff41b386bb00a606fa01dc36b006a16f402086ef007e1bb40ef803b008f1264139836d000e0ccc3ba80e10aa202a438e404180ce1454366403f806a16f405d803b8ce2095401d84ed01ae15ec0208283029e08da01ac055012202ac24c85c306da0dac1b380070db200d423683f9007e016c1be819c806b176c34d84990ec219c402786ef09621b6419f865d095a040c04080c504161bb4199833703be00d415585650ace1ccc2d280470f4a15bc297854d0fbe1392055c09101320dac04b40998976019a048c0550132024424c836d06d60d9c0fb8006812302642678055018a082c1b585c306da0d9c003865d04621b6441a877b07f20b2c16e80908133015434d85db02060204377836b06da0d9c00386d900ae126404c85ad0f4a212c2b787e9061615cc0ca851d0ad20aa415581c90b6102662b5855105520aac10a807d04fa04e4057406b90d6072c39b4057867e0494380806a80ab0db4003836706d6000415283fd037e0024029c5e90dbd013e2608066806b126408180e104fa1d8425880c5054a06ac0e7805300aa015c04c85ad0b6e1e942b787e9082e0c2c29782f308fa139420180350726013c08f80f8813302042a885210a6a01f405580cb019202641c480b081c30aa4060c56b0ee9016e0df805b041603041a0834d05fe0384048834907fa0e5c36c40e1831a1162060c1bf00b600fc2de8523018100fe3b083fd0db21974338833f095a07fc1fc803f0bb1016e23880e900b5025e1b6800706ce025c02d836d06ce001c07080010dbe0cfc1fb806a812f0db40038367012e03a407180010dbe10ec19f813500d5038e1b68007012e038c074c3cb086206ca071c36d000e0d9c070c6d9067e0e7403584930269025e17c830508e20e64249844c80cf038404b806701c60dac1b68367000e113c11e40e3812e0b9c247406781c2025c17381bf07fa03841b5849900ce038404b82e7037e0b8c1a080e30eae13b41fc817d0cfa119407640e385c60d0410585c306ce153432e823d072e1d9a04bc26703d6025a070c0e105c60b9c0d3860081c3007c24c83e901d1019e07080e300ce06cc1e484db02f6025c074c60507fa0fe42288600812f16f41b58317012e1262033c0e301c216f40338499003e025e3b085c50325019e21a831701d206bc22d836b02f60a9414f8067012e1802074c36906d617dc235812c81c7095c14381b3086a07aa070c267088212a206fc4fd0931035e10380d681b30cbc434402f85f60eaa016c02d005e08842e040af90da08d2052c2550b7901ae11182ad0b2d018e20e8429096215942b387330a9616943ec819509a60dc42b94059896209e400b85ad0b6e1e9426984e70fb20c2c087840506e201641d681c707210166258827909ce07bc2e380af07ce0eea00bc2790ad615442ac87c305521c540f085cf0b8e0164035801701be06a40908170805709e425887c3025216bc2b2401d86d6007a00cc5010931002e23882c906661f043db83830756126c308400186d600041b6836701b2001a000c36b06da0d9c0038001082e109c212841f0836))) (q (q (ReplayFast.packedGroup 6 0x32c1d9401383c60d32008c009002217b4009804f07fa0fdc0df83ff012205b400d80190bee05a4166849b0a5a0f72009c01307fa06fc1ff8019006e17da009c3ff07fa17dc0df80170666077c00c801301321202008c60700120174008802d08e60ff40df80190042010c29483f700b602441f8808902a500861fe81bf0032078c3bd85290666175c2ef8113012e0482008c05d0c0e16e42f9800907fa06fc05380190bde008402183f70022014a010c00900ba181c2f985b907fa06fc00c80a7004200940dc811906a500962dc85f30c0e017400483fd014e00942f7402d8436002418685490aa600b428e85a90ad2153c2c5813b084e0d8442284d709a20acc24284b506120e440d08527020a01aa029c1bf03be0b641fb805b00a602440368313027e04c424e80648023012c199805b012201b400880e3082a175a032c19b00b602441f9802310190096052802106a620ac0128065022201fa036c091090101ae07e852480cb029405780e700a101861fc81be80bb002402e8019091d01760bb85ff017a04e4206883480b306fc02ac3fd0011014e048844a808f015c02a81b2806f0ccc1d985d7066603bc062800300ba00dc04b81b304a20c1c18e4043817a04a419f8561007a06cc02b80f1076e0194062403d80aa025c0294037823e07940d9403581ba181a015c0fb09b9005e00c85d68013184c0044011809602c408d400d80de01840118160801300f401b806d0dde0024322800d0cba005c00880350c02223428e85a900ee1e9420b803a802300dc32e8017001219140f7806d0dde12c400680350c0222342a4851d06ce154c2ad87330b521b6400887a50ce2105c124803b026a01c41368406802f01b437780090c8a1a6c2ed8683002e016401585ad0a7500de03681030d0603240358043008e00ec09b8333081602641ee811d006e032c1dc406b82061a0c0648047008600ec09b8329060e0264369811d0119010e0818683008e007c35a803106ca010a023c6ed0cfa04d4300804702f90036006803d8012191411480da801b184c01e865d00121914006860100021a0c19180830a1601aa041c0090c8a01b437784b10dda01dc2d185ad0e66154438a807b02fa1c0419f800700fb1e1c1df407780da060c377403d8c020dac01e860080d7175c003404382721b6200fc1e7003d00fe07f85e2807b002432280010d060c8c064806b076d007e064801e801b184c0048645013e0034341825b0a1600fc30086ed04360fe41b386d9067e087433e82c100ee0362006c0090c8a027c341825b06460034341803d007f08a432e403d8d060c8c01e86ed0bae00d201ec0090c8a01b43778683064600fc338803d04da12dc0f8869b0bb60fe430083670db201c41db854907261c74107807d0e56020c0bf403d84da01b437780090c8a12dc0f8825b015200f4093807f015a01ec1198789042100fe341832304b6010c01f8289001900fe01e812700fe02e405a808b007e15ea021c323014a132c26486d30086035411d80b303a5040e004809f0c8901b6004864500da036e341809f80021802046c003076d01b6309804d0c02001c1b381350db21dec19f822901d901ae05e81ec808f0ab409c4035800e1802004c00904561a0a00fc0910902008c19c816080131804004800706ce0dac36c8129027202f441a82e10119002630081ed06d61dec03d800706aa007c00e8035020601ac376869b0666089c32e82790afa12c42b285670ad61ccc29985a50012212c2b785270afe1dd43ec81d701b60e5201ac60103c60d9c04f401f829a007c08b81e30432057c300401f803e19c4023869b0bb6089c32e84b7014e01b409583f9066216b200fc047029a114c01a805f0246089c0c786010cba040c1b5801f055204d4204856b03be0ccc3ba829b003204641a5401f84da09e400f40af809602bc0b740e7809602c4073404782e21bbc00e81970aea0a1c044860103f6011c369883106d6037a0b8c6ef032e18040af84488147018c051416f814a02cc120416180b60244054813102b1007e025824f003d057e24f812d03fa07ec0c7834f000d035e04880d682bb031c02d8321086e02ec02a813f00a60b620acc09100de035a073c0e7047d03461fe83f901a1053e32580010c0d007600e8473054a00040cc401d803a0a940a4c0070331041e08382a7009a072c0df409f8ef61b6200fc1490379007604f801d009a052c09a851502be1b641b3801e82970134247409383c6045c0494149887202220a3c0070c0d027e37783fd07ee0ffc04f81be828712441a9409f8d76027c0a0c36b0c0d027e19b809f0c0d04f6081836710721962029c0bd00a6038a09cc0bd00a61ca2054c0ab0152014209bc3330a161d0a07bc0190262066c02d80f68263016c24a805700aa03de1c1813e81e303dc07840f5826208a402680f50e120132098c04d06060da4026412d80020e92094c053017a1cb2093c03d01a904962a8888c81eb0cfc0e0819d01da03dc3ab80f481b30ab407683590762034a01bc33300a2075c01b80d905d504860eb8480823f0ca423c411b8132035a08cc3330bae0ecc077800303ae1f4c12840c5818a047a05fc0c5017d035606a85bc81a7034c2de411784c216f2089c1130b79044608c85bc821f04442de403d807a16f2045c08b0b79042608b85bc81ff) (ReplayFast.packedGroup 6 0x17c1a0827f00a5003600786070d8a003c16f800c800b001400fc03b0032001c06e4019812e022c03e804d0365003e01d800f00320094007803b099e007c010822c801f003c2f98651056e0ad42588009026600b431c81ef10660782012c00f005217ca007c4cf000a00ec007801980de013c022850f01060144037802f0122006401580f7007a0b62007c01d041608b4007803b000a007e064806b003e0092007c03b003a0014105822d0072032402d806f009e003c02b83410066000c20c80e1070a02ac01fc079017d00e6064806b00b601bc00b82d9009e026c01c816502ce0ae201dc7090d2a0cfc07680a2800b0074002806f033200040278009004e01140474029813e002200ac06f00ea011c205803b086d003e023806300bd00160028029000a003a009c00b000d003e0a0800b028d00260358006800b004c00e80090266001400a800f0cc217b40408072802b00542f6836b00161a7200ac46d096207bc0f0838d057e152428e800b071e0e242a987330b52212c29387590a5215fc042835507290016002800f0cc217b42118073002a01ec1b380a30cb1003e25881ef097a06fa002c4b108da001410785490a3a16a43d28417012e001c294869d001e0cfc038816306d209b42f78323007d002600e806b001201460df8401001d002603584b100de002404485ad0aa21a744428756802b1e942d685290d3a15440f781d08027004c00a802981a21be200ac09f003a004c014806f009e02740ed809b037e018c20b8015057200e43d284010b5a17dc0928654802b00541f5884901d500e6043809b00c6017c0ed806f009e096c05b80d3021e042401c805102d605e2014c0290135014e05082b88087017c0d9804300a5003600680cc801301a4004402f805e0022005c00b001102961e380088147077400440a1830e002204fc15100110276228800881370f1400440998c2a002204bc4a300110256061800881272164004408d87ca0022045c47100110226289800881071c14004407f82ae002203ec2c7001101de1f7800880eb0c84004406f818e0022036c373001101ae16a800880cf0a84004406587da0022031c4470011017e2f2800880bb1ee4004405986be002202ac5870011014e1f08008809f1834004404d88660022023c3df001101160a2800880870f2c0044041888a002201dc2cf001100de1ec8008806b0f6c004402d82aa0022014c2c90011007600e8035006e066401680218012031c306815500520f7c0fe8020805b06640164037845600d600e85ea80530024063815500520f7c16a82d9059e011c022403380ae000c1a08380804b00240638024805b00240ad805b018e18341e283e3088e06cc02b834104fe061c15c402b8012016c063802f01220fcc07b40298012016c063815506420f7c09f82cf012202ec21b402587be0b3c0ae401d80120e942a280068027033c004400d879a002600e800d005a0074006801b0052004c0048025013601040bd8058801300740068009004a17b4303836303de12c41b485fd04d6003c1fb833f0e6603b403e4029803a003400d801d06d61d12012c36b0039008e04580870b39007602a8037001a007400981bf03be06640118333005200ac09780250066017c049877f018215f2019c12d033100a6006801d033200cc0008028806706fc00e800d004600ac0978198805717a40044023801a052400ec1bf0a16003401b84b1003a00ec09b8583082e11541c9878109c900760048007009d004e02a81bf008600cc003801d001a00cc0048427004600ac0128337002604bc113813c8027009401581e30286004a019c04300a500760df8023001a0074019804d000e00d2026c0230a1601340068333026e00ec0dd840b0bae0ecc1288115106a03a201ac035004700ac115802280a706640064043845600aa01bc00d003a00cc0df803506da013435d800907ee087a016c229003500ae239802b001200343b185ad0aa204ec04a8841042900ae0df8025005600d4026800d003a1a2410f86c48057009400681bf004603d40a04023801a006e1b581988023016c07280bb02d1003600480250036004402c809100de0ffc011809100b605640558325001a0c0a011c13103ce008a012c3f7001100860fd82b88037009400d86950021006e00483fd0022002400d81bf07ee010a00dc02d002200241fe81bf003600dc0a7401b801200ac01681bf08e60004010801b00a5008609d80630aea078428e83f70ad2008413681068057004403a800900ba0194247857500c600aa032c01100120174247857500c6136c21f842f036611cc00083f700b602441b180e3013a17f202ec02d0022002402a81bf004a050402e803680870244021870880bb078c1fa404388260d4201bc04300a60fdc01b40538bda000431a4037812200dc1b5804f87fe17da021c47300020c340f785f30b72147408685690b520e2c1c38361020100b60168575004a01540df80a300ce11ca016c01106d6181c0128011001201541fb8043005a17aa021c5b90be6089c02f85ed014e17ba016c3ff0bee06fc1fb8091005a17b401bc16d075e1c22016c20b043608b2012c5f106d60042010c05b01ad006e027810a8023002400883fd037e0fdc00f4017817a04a405083b6802300240a5801100120ff40df800707ee0ccc00c80910242)) (q (ReplayFast.packedGroup 3 0x2641b587090046028a000c00300120074000800d0c0e0014001808d014a02440258605002a17bc099847e801b0014001806f02da029404f801100ae010a002c003000a002604980a4800b000c0028001803a000c0008213045205b4046800900ee029402c8411004e003401b85d0801b084c0378097006a0b64024805e800b08a40cc40038006003c00f86a68007001402d806f001a024c01d80dd01be006426e84db002e010402682d90042082c0008095049a03e41048003006603842e480f3007d008604980df09b6016c037804f004201b402a8167000600cc18080790b910086049806f009e00b403a8065009a) (ReplayFast.packedGroup 2 0x1000a000c1fc8006800b0dac1b480050bed001e0df800b000d000e00080610006066400980030035001e0008031027214a2001c0030002001c1fd85f6800708ac001808300ce126c1a1807f06f5001602e87088007000c000832300c20ccc28583bc8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456476 : (runProg 6 (evenMask 217) (s2456476,get4 s2456476 0) p2456476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h44 h52 h58 h59 h60 h64 h76 h84 h92 h106 h110 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456476 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1276 121),(R u60 (R u52 Z2664 52) 60),(R Z3954 u76 76)⟩,⟨Z452,Z1566,(R Z2910 u116 116),Z4072⟩,⟨Z768,(R u101 Z1898 101),Z3298,Z768⟩,⟨Z1050,(R u101 Z2320 101),Z3753,Z1050⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1365 u28 28) u59 59),Z2767,Z4001⟩,⟨(R Z544 u76 76),Z1604,(R (R u121 Z2945 121) u122 122),Z4094⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1974 7) 37),Z3339,(R u1 Z814 1)⟩,⟨Z1126,Z2418,Z3868,Z1126⟩⟩,⟨⟨Z290,Z1496,Z2794,Z4026⟩,⟨(R Z647 u69 69),Z1712,(R u121 Z3138 121),Z4117⟩,⟨(R u84 Z891 84),(R u121 (R u106 Z2096 106) 121),Z3506,(R u84 Z891 84)⟩,⟨(R u71 Z1175 71),(R u121 Z2519 121),Z3905,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1543,Z2839,Z4046⟩,⟨(R u7 Z716 7),Z1845,(R (R Z3210 u110 110) u122 122),Z4146⟩,⟨Z915,(R Z2221 u108 108),Z3596,Z915⟩,⟨Z1222,(R Z2592 u122 122),Z3930,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1282,(R u37 Z2716 37),(R Z3959 u76 76)⟩,⟨(R u106 Z476 106),Z1582,(R u57 Z2927 57),Z4077⟩,⟨Z775,(R u37 Z1910 37),Z3305,Z775⟩,⟨Z1058,Z2339,Z3778,Z1058⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R u84 Z1425 84) 92),Z2773,Z4009⟩,⟨(R u44 Z559 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3039 121),Z4100⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),Z3390,(R u65 Z843 65)⟩,⟨(R u7 Z1135 7),Z2434,Z3876,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1528,Z2798,Z4030⟩,⟨(R Z673 u30 30),(R u106 Z1752 106),(R u121 Z3149 121),Z4121⟩,⟨Z897,(R u121 Z2109 121),Z3563,Z897⟩,⟨Z1196,(R u121 Z2532 121),Z3914,Z1196⟩⟩,⟨⟨Z386,Z1547,Z2856,Z4053⟩,⟨(R u71 Z733 71),(R (R Z1869 u108 108) u116 116),(R (R Z3234 u59 59) u64 64),Z4151⟩,⟨(R u84 Z948 84),(R u60 (R u44 Z2240 44) 60),Z3616,(R u84 Z948 84)⟩,⟨(R u84 Z1227 84),Z2639,(R Z3941 u76 76),(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2740 101),Z3970⟩,⟨(R Z487 u76 76),Z1590,(R u121 Z2937 121),Z4083⟩,⟨Z787,(R u101 Z1932 101),Z3319,Z787⟩,⟨Z1076,(R Z2351 u42 42),Z3821,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1469 u30 30),Z2783,Z4013⟩,⟨(R Z625 u5 5),Z1656,(R u57 Z3106 57),Z4106⟩,⟨Z859,Z2053,Z3449,Z859⟩,⟨(R u7 Z1145 7),Z2471,Z3881,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1532,Z2803,Z4036⟩,⟨Z690,(R u106 Z1756 106),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4125⟩,⟨(R u84 Z903 84),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3570,(R u84 Z903 84)⟩,⟨(R u84 Z1209 84),(R u52 Z2545 52),Z3920,(R u84 Z1209 84)⟩⟩,⟨⟨(R u65 Z418 65),Z1556,(R u52 Z2872 52),Z4059⟩,⟨(R u71 Z742 71),(R u37 Z1885 37),Z3259,Z4157⟩,⟨Z958,(R u37 Z2278 37),Z3663,Z958⟩,⟨(R u57 Z1242 57),(R Z2644 u116 116),(R Z3945 u76 76),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1339 u122 122),Z2755,Z3975⟩,⟨Z519,Z1595,(R u121 Z2941 121),Z4090⟩,⟨Z799,(R u101 Z1938 101),Z3327,Z799⟩,⟨Z1121,Z2411,Z3837,Z1121⟩⟩,⟨⟨(R Z189 u76 76),Z1487,Z2790,Z4020⟩,⟨Z635,(R u101 (R u65 Z1692 65) 101),(R u57 Z3118 57),Z4110⟩,⟨Z881,Z2057,Z3488,Z881⟩,⟨(R u71 Z1169 71),(R Z2485 u110 110),(R Z3895 u76 76),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1536,Z2833,Z4042⟩,⟨(R Z704 u110 110),Z1813,Z3199,Z4141⟩,⟨Z907,(R Z2217 u108 108),Z3579,Z907⟩,⟨Z1217,Z2586,Z3926,Z1217⟩⟩,⟨⟨(R u65 Z430 65),Z1560,(R Z2906 u116 116),Z4066⟩,⟨(R u71 Z751 71),(R u101 Z1891 101),Z3263,Z4163⟩,⟨(R (R u84 Z1019 84) u116 116),(R u37 Z2291 37),Z3670,(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z1268 121),(R u60 (R u52 Z2652 52) 60),(R Z3949 u76 76),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1277 121),Z2700,(R Z3955 u76 76)⟩,⟨Z454,Z1568,(R Z2911 u116 116),Z4073⟩,⟨Z770,(R u101 Z1899 101),Z3299,Z770⟩,⟨Z1051,(R u101 Z2322 101),Z3755,Z1051⟩⟩,⟨⟨(R u65 Z66 65),Z1393,Z2768,Z4002⟩,⟨Z547,Z1605,(R u121 Z3036 121),Z4095⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1988 71) 101),Z3382,(R u1 Z817 1)⟩,⟨Z1127,Z2420,Z3873,Z1127⟩⟩,⟨⟨Z293,Z1497,Z2795,Z4027⟩,⟨(R Z651 u69 69),(R Z1734 u42 42),(R u121 Z3142 121),Z4118⟩,⟨(R u84 Z892 84),(R u121 (R u106 Z2100 106) 121),Z3519,(R u84 Z892 84)⟩,⟨Z1182,(R u121 Z2523 121),Z3906,Z1182⟩⟩,⟨⟨(R u71 Z368 71),Z1544,Z2841,Z4048⟩,⟨(R u7 Z720 7),Z1848,Z3211,Z4147⟩,⟨Z917,(R u60 (R u44 Z2229 44) 60),Z3613,Z917⟩,⟨Z1223,(R (R Z2593 u116 116) u122 122),Z3932,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1288,(R u101 Z2729 101),Z3963⟩,⟨(R u106 Z484 106),Z1583,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4078⟩,⟨Z777,(R u37 Z1913 37),Z3306,Z777⟩,⟨Z1067,Z2343,Z3780,Z1067⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u84 Z1431 84) 92),Z2776,Z4010⟩,⟨(R Z567 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3040 121),Z4102⟩,⟨(R u65 Z847 65),Z2048,Z3424,(R u65 Z847 65)⟩,⟨(R u7 Z1137 7),Z2435,Z3878,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1529,Z2799,Z4032⟩,⟨(R Z678 u30 30),(R u106 Z1753 106),(R u121 Z3150 121),Z4122⟩,⟨Z899,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3564,Z899⟩,⟨Z1197,Z2537,Z3915,Z1197⟩⟩,⟨⟨(R u1 Z389 1),Z1552,Z2858,Z4055⟩,⟨(R u71 Z736 71),(R (R Z1870 u108 108) u116 116),(R (R Z3236 u59 59) u64 64),Z4153⟩,⟨(R u84 Z950 84),(R u60 (R u44 Z2242 44) 60),Z3619,(R u84 Z950 84)⟩,⟨Z1228,(R Z2641 u116 116),(R Z3942 u76 76),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1312 u28 28) u58 58),(R u101 Z2742 101),Z3972⟩,⟨Z493,Z1591,(R u121 Z2938 121),Z4087⟩,⟨Z788,(R u101 Z1934 101),Z3321,Z788⟩,⟨Z1080,Z2382,Z3825,Z1080⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1470 u30 30),Z2784,Z4015⟩,⟨Z628,(R u37 (R u1 Z1666 1) 37),(R u57 Z3110 57),Z4107⟩,⟨Z864,Z2054,Z3452,Z864⟩,⟨(R u7 Z1148 7),(R (R Z2482 u108 108) u110 110),Z3882,(R u7 Z1148 7)⟩⟩,⟨⟨Z334,Z1533,Z2804,Z4037⟩,⟨(R Z701 u110 110),(R u106 Z1758 106),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4129⟩,⟨(R u84 Z904 84),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3572,(R u84 Z904 84)⟩,⟨Z1210,(R u52 Z2554 52),Z3923,Z1210⟩⟩,⟨⟨(R u65 Z421 65),Z1557,Z2887,Z4060⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),Z3260,Z4158⟩,⟨Z961,(R u37 Z2281 37),Z3665,Z961⟩,⟨(R u57 Z1244 57),(R Z2645 u116 116),(R Z3946 u76 76),(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1341,Z2758,Z3976⟩,⟨Z535,Z1597,(R u121 Z2942 121),Z4091⟩,⟨Z800,(R u101 Z1941 101),Z3328,Z800⟩,⟨Z1123,Z2412,Z3854,Z1123⟩⟩,⟨⟨Z284,Z1489,Z2791,Z4021⟩,⟨Z641,(R u101 (R u65 Z1698 65) 101),(R u121 Z3132 121),Z4112⟩,⟨Z882,Z2060,Z3500,Z882⟩,⟨(R u71 Z1171 71),(R Z2486 u108 108),(R Z3896 u76 76),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1540,Z2834,Z4043⟩,⟨Z705,Z1814,(R (R Z3205 u110 110) u122 122),Z4142⟩,⟨Z908,(R Z2218 u108 108),Z3589,Z908⟩,⟨(R u84 Z1219 84),(R (R Z2588 u116 116) u122 122),Z3927,(R u84 Z1219 84)⟩⟩,⟨⟨Z440,Z1562,(R Z2907 u116 116),Z4067⟩,⟨Z758,(R u101 Z1892 101),Z3292,Z4164⟩,⟨Z1023,(R u101 Z2313 101),Z3706,Z1023⟩,⟨(R u121 Z1270 121),(R u60 (R u52 Z2655 52) 60),(R Z3950 u76 76),(R u121 Z1270 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1279 121),(R u37 Z2703 37),(R Z3956 u76 76)⟩,⟨Z457,Z1569,(R u57 Z2923 57),Z4074⟩,⟨Z772,(R u101 Z1901 101),Z3300,Z772⟩,⟨Z1054,(R Z2325 u110 110),Z3756,Z1054⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1421 92),Z2770,Z4005⟩,⟨(R u44 Z550 44),Z1606,(R u121 Z3037 121),Z4096⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1997 71) 101),Z3384,(R u1 Z823 1)⟩,⟨Z1128,Z2427,Z3874,Z1128⟩⟩,⟨⟨(R Z295 u69 69),Z1498,Z2796,Z4028⟩,⟨Z652,(R u106 Z1749 106),(R u121 Z3143 121),Z4119⟩,⟨(R u84 Z894 84),(R u121 Z2102 121),Z3530,(R u84 Z894 84)⟩,⟨Z1184,(R u121 Z2525 121),Z3908,Z1184⟩⟩,⟨⟨(R u71 Z369 71),Z1545,Z2843,Z4049⟩,⟨(R u7 Z723 7),(R (R Z1865 u108 108) u116 116),(R (R Z3232 u59 59) u64 64),Z4148⟩,⟨(R Z940 u20 20),(R u60 (R u44 Z2231 44) 60),Z3614,(R Z940 u20 20)⟩,⟨Z1224,Z2594,Z3936,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1296,(R u101 Z2732 101),Z3967⟩,⟨(R u106 Z485 106),Z1588,(R u121 Z2935 121),Z4079⟩,⟨Z778,(R u37 Z1914 37),Z3310,Z778⟩,⟨(R Z1072 u69 69),Z2345,Z3816,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u92 (R Z1443 u76 76) 92) u124 124),Z2780,Z4011⟩,⟨Z599,(R u92 Z1637 92),(R u121 Z3041 121),Z4103⟩,⟨(R u65 Z849 65),Z2049,Z3439,(R u65 Z849 65)⟩,⟨(R u7 Z1139 7),(R u44 Z2436 44),Z3879,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1530,Z2800,Z4034⟩,⟨Z681,Z1754,Z3155,Z4123⟩,⟨(R u84 Z901 84),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3566,(R u84 Z901 84)⟩,⟨Z1202,Z2541,Z3916,Z1202⟩⟩,⟨⟨(R u1 Z398 1),Z1553,Z2859,Z4057⟩,⟨(R u71 Z739 71),(R u37 Z1875 37),Z3257,Z4154⟩,⟨(R u84 Z952 84),(R u60 (R u44 Z2243 44) 60),Z3620,(R u84 Z952 84)⟩,⟨Z1235,(R Z2642 u116 116),(R Z3943 u76 76),Z1235⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2748,Z3973⟩,⟨Z499,Z1592,(R u121 Z2939 121),Z4088⟩,⟨Z794,(R u101 Z1935 101),Z3322,Z794⟩,⟨(R Z1100 u30 30),Z2404,Z3830,(R Z1100 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1472 u30 30),Z2786,Z4017⟩,⟨Z631,(R u37 (R u1 Z1677 1) 37),(R u57 Z3111 57),Z4108⟩,⟨Z869,Z2055,Z3458,Z869⟩,⟨(R u7 Z1149 7),(R (R Z2483 u108 108) u110 110),Z3883,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z337 7),Z1534,Z2806,Z4038⟩,⟨(R Z702 u110 110),Z1761,(R (R Z3183 u30 30) u58 58),Z4131⟩,⟨(R u84 Z905 84),Z2170,Z3574,(R u84 Z905 84)⟩,⟨Z1212,(R Z2566 u58 58),Z3924,Z1212⟩⟩,⟨⟨(R u65 Z422 65),Z1558,Z2888,Z4061⟩,⟨(R u71 Z746 71),(R u101 Z1889 101),Z3261,Z4160⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u37 Z2285 37),Z3666,(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u57 Z1245 57),(R u52 Z2648 52),(R Z3947 u76 76),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1363 u28 28) u59 59),Z2762,Z3999⟩,⟨Z538,Z1598,(R u121 Z2943 121),Z4092⟩,⟨Z804,(R Z1957 u110 110),Z3333,Z804⟩,⟨Z1124,Z2414,Z3861,Z1124⟩⟩,⟨⟨Z287,Z1494,Z2792,Z4022⟩,⟨Z644,(R u101 (R u65 Z1703 65) 101),(R u121 Z3136 121),Z4113⟩,⟨Z884,(R Z2086 u42 42),Z3501,Z884⟩,⟨(R u71 Z1172 71),(R (R Z2487 u108 108) u110 110),Z3898,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1541,Z2836,Z4044⟩,⟨(R u7 Z707 7),Z1817,(R (R Z3207 u110 110) u122 122),Z4143⟩,⟨Z909,(R Z2219 u108 108),Z3591,Z909⟩,⟨(R u84 Z1220 84),(R (R Z2589 u116 116) u122 122),Z3928,(R u84 Z1220 84)⟩⟩,⟨⟨Z443,Z1563,(R Z2908 u116 116),Z4069⟩,⟨Z761,(R u101 Z1895 101),Z3293,Z761⟩,⟨Z1025,(R u101 Z2316 101),Z3746,Z1025⟩,⟨(R u121 Z1271 121),(R u60 (R u52 Z2658 52) 60),(R Z3952 u76 76),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1280 121),(R u37 Z2710 37),(R Z3958 u76 76)⟩,⟨(R u106 Z473 106),Z1581,(R u57 Z2925 57),Z4075⟩,⟨Z774,(R u101 (R Z1904 u69 69) 101),Z3304,Z774⟩,⟨Z1056,Z2332,Z3763,Z1056⟩⟩,⟨⟨(R u65 Z69 65),(R u92 (R u84 Z1422 84) 92),Z2771,Z4007⟩,⟨(R u44 Z553 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3038 121),Z4099⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),Z3385,(R u65 Z840 65)⟩,⟨(R u7 Z1132 7),Z2432,Z3875,(R u7 Z1132 7)⟩⟩,⟨⟨(R Z296 u69 69),Z1499,Z2797,Z4029⟩,⟨Z656,Z1750,(R u121 Z3144 121),Z4120⟩,⟨Z895,(R u121 Z2106 121),Z3545,Z895⟩,⟨Z1191,(R u121 Z2529 121),Z3910,Z1191⟩⟩,⟨⟨(R u71 Z370 71),Z1546,Z2850,Z4052⟩,⟨(R u7 Z725 7),(R (R Z1868 u108 108) u116 116),(R (R Z3233 u59 59) u64 64),Z4149⟩,⟨(R u84 Z947 84),(R u60 (R u44 Z2233 44) 60),Z3615,(R u84 Z947 84)⟩,⟨(R u84 Z1226 84),(R u52 Z2601 52),(R Z3939 u76 76),(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2734 101),Z3968⟩,⟨(R u106 Z486 106),Z1589,(R u121 Z2936 121),Z4080⟩,⟨Z780,(R u37 Z1915 37),Z3317,Z780⟩,⟨(R Z1073 u69 69),Z2349,Z3820,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1447,Z2781,Z4012⟩,⟨(R Z621 u5 5),(R u92 Z1644 92),Z3105,Z4104⟩,⟨(R u65 Z856 65),Z2051,Z3443,(R u65 Z856 65)⟩,⟨(R u7 Z1141 7),(R u44 Z2448 44),Z3880,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1531,Z2802,Z4035⟩,⟨Z683,(R u106 Z1755 106),Z3158,Z4124⟩,⟨(R u84 Z902 84),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3568,(R u84 Z902 84)⟩,⟨(R Z1205 u20 20),(R u52 Z2542 52),Z3919,(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z415 65),Z1554,(R u52 Z2860 52),Z4058⟩,⟨(R u71 Z740 71),(R u37 Z1876 37),Z3258,Z4156⟩,⟨Z956,Z2276,Z3632,Z956⟩,⟨(R u57 Z1239 57),(R Z2643 u116 116),(R Z3944 u76 76),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 Z1326 92),Z2753,Z3974⟩,⟨Z503,Z1594,(R u121 Z2940 121),Z4089⟩,⟨Z798,(R u101 Z1937 101),Z3324,Z798⟩,⟨(R Z1102 u30 30),Z2409,Z3833,(R Z1102 u30 30)⟩⟩,⟨⟨(R u84 Z186 84),Z1485,Z2788,Z4019⟩,⟨Z632,(R u37 (R u1 Z1678 1) 37),(R u57 Z3112 57),Z4109⟩,⟨Z873,Z2056,Z3469,Z873⟩,⟨(R u71 Z1163 71),(R (R Z2484 u108 108) u110 110),Z3886,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1535,Z2829,Z4040⟩,⟨(R Z703 u110 110),Z1799,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4140⟩,⟨(R u84 Z906 84),(R u44 Z2177 44),Z3575,(R u84 Z906 84)⟩,⟨(R u84 Z1215 84),Z2577,Z3925,(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z424 65),Z1559,Z2901,Z4063⟩,⟨(R u71 Z749 71),(R u101 Z1890 101),Z3262,Z4161⟩,⟨(R u92 (R u84 Z1004 84) 92),(R u37 Z2287 37),Z3668,(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u57 Z1248 57),(R u60 (R u52 Z2649 52) 60),(R Z3948 u76 76),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1364 u28 28) u59 59),Z2764,Z4000⟩,⟨(R Z540 u76 76),Z1600,(R u121 Z2944 121),Z4093⟩,⟨(R Z805 u76 76),(R u37 (R u7 Z1973 7) 37),Z3336,(R Z805 u76 76)⟩,⟨Z1125,Z2415,Z3866,Z1125⟩⟩,⟨⟨Z288,Z1495,Z2793,Z4024⟩,⟨(R Z646 u69 69),(R u101 (R u65 Z1704 65) 101),(R u121 Z3137 121),Z4116⟩,⟨(R Z887 u20 20),(R u121 (R u106 Z2093 106) 121),Z3505,(R Z887 u20 20)⟩,⟨(R u71 Z1174 71),(R u121 Z2516 121),Z3904,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1542,Z2837,Z4045⟩,⟨(R u7 Z710 7),Z1818,(R (R Z3209 u110 110) u122 122),Z4145⟩,⟨Z910,(R Z2220 u108 108),Z3593,Z910⟩,⟨(R u84 Z1221 84),(R (R Z2591 u116 116) u122 122),Z3929,(R u84 Z1221 84)⟩⟩,⟨⟨Z446,Z1565,Z2909,Z4071⟩,⟨Z764,(R u101 Z1896 101),Z3294,Z764⟩,⟨(R Z1049 u5 5),(R u101 Z2317 101),Z3752,(R Z1049 u5 5)⟩,⟨(R u121 Z1274 121),(R u60 (R u52 Z2661 52) 60),(R Z3953 u76 76),(R u121 Z1274 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456476 ok2456476)
