import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 57349) (lf 57349)) (node (lf 6778298403) (lf 15033172047) (lf 6778298403) (lf 6778298403)) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 5436088337) (lf 3506535) (lf 5436088337) (lf 5436088337)) (lf 130303739076749) (lf 1695943) (lf 15906726117)) (node (node (lf 100615985488019) (lf 16644104312) (lf 100615985488019) (lf 100615985488019)) (lf 303125) (lf 119311441764553) (lf 16577781975)) (node (node (lf 4228112407) (lf 125356540198966) (lf 4228112407) (lf 4228112407)) (lf 69823216705591) (lf 69825498701915) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3424585) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 136353669906516) (lf 12282355879) (lf 12282355879)) (lf 12101532530700077006856) (lf 9076870068535266164902)) (node (node (lf 10134659219) (lf 3359091) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 5839167571) (lf 69826438324271)) (node (node (lf 10330428900450345582600) (lf 125354526933016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 135802505322647) (lf 123709622395033) (lf 8523833435)) (node (node (lf 18144022470681) (lf 131953878499386) (lf 18144022470681) (lf 18144022470681)) (lf 140200551866543) (lf 1843297) (lf 3277079))) (node (node (node (lf 10268844169) (lf 3539285) (lf 10268844169) (lf 10268844169)) (node (lf 127555161342116) (lf 139653278580836) (lf 127555161342116) (lf 127555161342116)) (lf 12175328519692063703106) (lf 15638257893)) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446929) (lf 1531274456545771588) (lf 62129454063665)) (node (node (lf 10404368998033204142098) (lf 123155772080156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 14832853203) (lf 1148553160883421374)) (node (node (lf 106113677910173) (lf 13423370312) (lf 106113677910173) (lf 106113677910173)) (lf 35737953509409) (lf 6778806307) (lf 3162407))) (node (node (node (lf 9961593105864873607174) (lf 3408225) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 100344827939109294114897932) (lf 109412288176133265261609002)) (node (node (lf 30238247673875) (lf 13422362631) (lf 30238247673875) (lf 30238247673875)) (lf 417827) (lf 1761367) (lf 811059)) (node (node (lf 88521223397525) (lf 123156845821996) (lf 88521223397525) (lf 88521223397525)) (lf 483373) (lf 123709890977949) (lf 16175079617)) (node (node (lf 2617548835) (lf 17046683715) (lf 2617548835) (lf 2617548835)) (lf 46734412161093) (lf 59930162274341) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3408193) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 15436734566) (lf 11611185315) (lf 11611185315)) (lf 98531217821735768159698950) (lf 57731273252903)) (node (node (lf 11879456909) (lf 3391851) (lf 11879456909) (lf 11879456909)) (lf 1062946280693907596) (lf 62127843418185) (lf 16175177901)) (node (node (lf 7895918115861830975622) (lf 94568200896536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 30239992635415) (lf 136904298930391) (lf 2039929)) (node (node (lf 10805829787) (lf 139650191573046) (lf 10805829787) (lf 10805829787)) (lf 69823216672799) (lf 69825364451415) (lf 3211529))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 126458199326806) (lf 127005875298467) (lf 127005875298467)) (lf 128107668906181) (lf 66527500755045)) (node (node (lf 10403111059) (lf 3506547) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 102157552558725185994768402) (lf 140203773452463)) (node (node (lf 88520954929289) (lf 139648178307096) (lf 88520954929289) (lf 88520954929289)) (lf 1107989974220161174) (lf 9150593986187843240088) (lf 1933532)) (node (node (lf 53330676293663) (lf 13087801408) (lf 53330676293663) (lf 53330676293663)) (lf 9371810785588751483038) (lf 1585320401457348688) (lf 3424537))) (node (node (node (lf 900803498022609030) (lf 3473751) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 127555161325704) (lf 136355548954736) (lf 127555161325704) (lf 127555161325704)) (lf 1925325) (lf 15638257865)) (node (node (lf 5704491029) (lf 10469212167) (lf 5704491029) (lf 5704491029)) (lf 12953460911) (lf 1531274456545656852) (lf 13577312605488242360368)) (node (node (lf 120407194837147) (lf 136349911810076) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124557991190806554) (lf 14698569883) (lf 2089153)) (node (node (lf 88521223381137) (lf 14228676692) (lf 88521223381137) (lf 88521223381137)) (lf 12953460897) (lf 15772459235) (lf 3309863))) (node (node (node (lf 1695889) (lf 3514795) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 14832738501) (lf 16040943787)) (node (node (lf 47832447000599) (lf 14227767303) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 1540282755446259734) (lf 2023635)) (node (node (lf 88521223348365) (lf 136350985551916) (lf 88521223348365) (lf 88521223348365)) (lf 532509) (lf 15101305045) (lf 3195139)) (node (node (lf 6644097059) (lf 116561655005256) (lf 6644097059) (lf 6644097059)) (lf 55530236715013) (lf 13134568224772871192612) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 16644694136) (lf 1368103) (lf 1368103)) (lf 8486466157489704943750) (lf 13208364209916567371814)) (node (node (lf 14026940553) (lf 3285391) (lf 14026940553) (lf 14026940553)) (lf 3288719399) (lf 62127843385361) (lf 8855504637150434525356)) (node (node (lf 18143619768341) (lf 10201096216) (lf 18143619768341) (lf 18143619768341)) (lf 11437233557518980268054) (lf 136903762043033) (lf 8121024568)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (lf 106115691405487) (lf 140202833862875) (lf 3211535))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (node (lf 11208532105) (lf 125359358771296) (lf 11208532105) (lf 11208532105)) (lf 128107668906121) (lf 66527500755017)) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 14698602707) (lf 9372026984762097385646)) (node (node (lf 720660063086346376) (lf 105563585773596) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362543159) (lf 6376104027) (lf 69826438225983)) (node (node (lf 53328528777233) (lf 116561118134336) (lf 53328528777233) (lf 53328528777233)) (lf 4362592313) (lf 1585320401323032608) (lf 3195163))) (node (node (node (lf 112711552966797) (lf 3178845) (lf 112711552966797) (lf 112711552966797)) (lf 10994520702001000833058) (lf 1925315) (lf 15638241481)) (node (node (lf 117108525670547) (lf 12214255623) (lf 117108525670547) (lf 117108525670547)) (lf 16174686381) (lf 121510599237829) (lf 16175177961)) (node (node (lf 102815008776339) (lf 105564659515436) (lf 102815008776339) (lf 102815008776339)) (lf 104466155454634) (lf 53332555816989) (lf 2040049)) (node (node (lf 123705863938193) (lf 15033983072) (lf 123705863938193) (lf 123705863938193)) (lf 581699) (lf 15772442787) (lf 3522861))) (node (node (node (lf 1695903) (lf 3424613) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 14832738445) (lf 62129722712165)) (node (node (lf 84023517438318590189256710) (lf 15033171975) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824083) (lf 122609976533143) (lf 1728691)) (node (node (lf 990878240020267148) (lf 12214362166) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738356244535) (lf 15101304989) (lf 3260675)) (node (node (lf 15235063971) (lf 126457259802696) (lf 15235063971) (lf 15235063971)) (lf 117111747322053) (lf 125909316706469) (lf 3506487)))) (node (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 123159530176596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12101532530700077023300) (lf 9076870068535266394310)) (node (node (lf 7674638256168252833928) (lf 3457393) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 132505178546321) (lf 69826572574823)) (node (node (lf 10330320810210796666888) (lf 13892780056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015642841239) (lf 136903762026697) (lf 136905775456473)) (node (node (lf 14966579351) (lf 117660227125306) (lf 14966579351) (lf 14966579351)) (lf 140200686117047) (lf 140202699612319) (lf 3326223))) (node (node (node (lf 40133852209157) (lf 3391829) (lf 40133852209157) (lf 40133852209157)) (node (lf 15637733513) (lf 139653010145376) (lf 15637733513) (lf 15637733513)) (lf 8560262138234951729288) (lf 66528037642313)) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688749) (lf 1744981) (lf 62129856913489)) (node (node (lf 972865490711134344) (lf 10469629980) (lf 972865490711134344) (lf 972865490711134344)) (lf 4362543129) (lf 6107586587) (lf 1720444884026638398)) (node (node (lf 53330676293657) (lf 126456722931776) (lf 53330676293657) (lf 53330676293657)) (lf 35738356228129) (lf 8302034753247350751392) (lf 3359007))) (node (node (node (lf 253969) (lf 3244383) (lf 253969) (lf 253969)) (lf 129204227498147) (lf 6241787981) (lf 9150666052579048063176)) (node (node (lf 116558702747794) (lf 12885426183) (lf 116558702747794) (lf 116558702747794)) (lf 8855301943827497320592) (lf 990910679573217428) (lf 1007715)) (node (node (lf 981871590655615122) (lf 11543371820) (lf 981871590655615122) (lf 981871590655615122)) (lf 855786745484361882) (lf 12839366271999406604316) (lf 1974465)) (node (node (lf 8264866511433774596240) (lf 16107044931) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1630403) (lf 57731139264549) (lf 3244337))) (node (node (node (lf 2214731785) (lf 3359079) (lf 2214731785) (lf 2214731785)) (lf 130304007577771) (lf 647239) (lf 62129722466349)) (node (node (lf 118207768879251) (lf 15436144742) (lf 118207768879251) (lf 118207768879251)) (lf 417829) (lf 9076770979996205891734) (lf 16712130775)) (node (node (lf 4228128799) (lf 13893025846) (lf 4228128799) (lf 4228128799)) (lf 69823350956087) (lf 14832738461) (lf 3350935)) (node (node (lf 15235113123) (lf 14227767375) (lf 15235113123) (lf 15235113123)) (lf 954875284611965122) (lf 130307497435301) (lf 3244349))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (node (lf 6778363941) (lf 15034081376) (lf 6778363941) (lf 6778363941)) (lf 56630687899719) (lf 1062977070777794724)) (node (node (lf 5436219409) (lf 3539303) (lf 5436219409) (lf 5436219409)) (lf 792728653582860428) (lf 1827023) (lf 15906726061)) (node (node (lf 118209782145171) (lf 17046683655) (lf 118209782145171) (lf 118209782145171)) (lf 1387139474911428628) (lf 136903762043093) (lf 16577781943)) (node (node (lf 6375596055) (lf 126456051843126) (lf 6375596055) (lf 6375596055)) (lf 69823216705583) (lf 69825498701911) (lf 3547567))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 139652204838996) (lf 15503581351) (lf 15503581351)) (lf 119310502125765) (lf 9076870067985174806694)) (node (node (lf 10403094675) (lf 3391859) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 6107603027) (lf 69826438291503)) (node (node (lf 88520954929301) (lf 126454038577176) (lf 88520954929301) (lf 88520954929301)) (lf 135801968320663) (lf 136904298930329) (lf 8523833403)) (node (node (lf 53328528793629) (lf 136351925076026) (lf 53328528793629) (lf 53328528793629)) (lf 140200551866527) (lf 53332690051153) (lf 3326231))) (node (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044931881714614408) (lf 131956831289446) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1695949) (lf 16175145191)) (node (node (lf 1677893637) (lf 3539327) (lf 1677893637) (lf 1677893637)) (lf 11215908654132681342992) (lf 1531274456545771540) (lf 13577312605488510992464)) (node (node (lf 10404369013426501148690) (lf 125354795368476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341803) (lf 14832853147) (lf 2089209)) (node (node (lf 123705863954589) (lf 1695811) (lf 123705863954589) (lf 123705863954589)) (lf 11806208975238511067168) (lf 7181492323) (lf 3211559))) (node (node (node (lf 1187975) (lf 3440993) (lf 1187975) (lf 1187975)) (lf 1053937981860438178) (lf 14027432133) (lf 16040960235)) (node (node (lf 47830433718291) (lf 13422878792) (lf 47830433718291) (lf 47830433718291)) (lf 417811) (lf 1540282755446358086) (lf 679987)) (node (node (lf 88521223397517) (lf 125355869110316) (lf 88521223397517) (lf 88521223397517)) (lf 483357) (lf 14832853205) (lf 1144050660901912768)) (node (node (lf 2885984291) (lf 17047249022) (lf 2885984291) (lf 2885984291)) (lf 55530505183301) (lf 13134568226422340206660) (lf 3473717)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369281699) (lf 16107044943) (lf 15369281699) (lf 15369281699)) (lf 127008023060679) (lf 61029808365639)) (node (node (lf 14026940557) (lf 3441003) (lf 14026940557) (lf 14026940557)) (lf 1062944631225090188) (lf 62128917192781) (lf 15906676941)) (node (node (lf 7896026205551489900678) (lf 100065759117336) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638307581975) (lf 123709622509721) (lf 991336)) (node (node (lf 10805829783) (lf 105565599039546) (lf 10805829783) (lf 10805829783)) (lf 96111964126363120197550110) (lf 69825364418591) (lf 3227913))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (lf 119310502109321) (lf 57731273498697)) (node (node (lf 12013723795) (lf 3539315) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 14430150867) (lf 9372026984762366017742)) (node (node (lf 119307817394327) (lf 94568469331996) (lf 119307817394327) (lf 119307817394327)) (lf 1107986125593821334) (lf 9150593986187843141784) (lf 2089087)) (node (node (lf 18143888220177) (lf 109964048269376) (lf 18143888220177) (lf 18143888220177)) (lf 9371810785588483047582) (lf 12986944728738600452128) (lf 3473689))) (node (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 139654083887216) (lf 1400875) (lf 1400875)) (lf 1794255) (lf 16175145189)) (node (node (lf 5704425477) (lf 10470088732) (lf 5704425477) (lf 5704425477)) (lf 16174686383) (lf 121510599237843) (lf 13577312604388730732592)) (node (node (lf 102814874558611) (lf 139648446742556) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 999920078253867162) (lf 17114800369)) (node (node (lf 106113677893785) (lf 14362001475) (lf 106113677893785) (lf 106113677893785)) (lf 106115624206496) (lf 15369789603) (lf 3326247))) (node (node (node (lf 1302663) (lf 3539297) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 15906480325) (lf 15772442795)) (node (node (lf 47832446984211) (lf 14228185172) (lf 47832446984211) (lf 47832446984211)) (lf 12282388643) (lf 119311441748167) (lf 2023603)) (node (node (lf 720662262378037388) (lf 139649520484396) (lf 720662262378037388) (lf 720662262378037388)) (lf 368669) (lf 123709890928797) (lf 3219847)) (node (node (lf 11208532131) (lf 117661166649416) (lf 11208532131) (lf 11208532131)) (lf 55531042086981) (lf 13134568226422339960868) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 17046683727) (lf 56628540137507) (lf 56628540137507)) (lf 1646665) (lf 13208337187768711561254)) (node (node (lf 11879587985) (lf 3375473) (lf 11879587985) (lf 11879587985)) (lf 4228259887) (lf 62128917192721) (lf 1957999)) (node (node (lf 18143619768329) (lf 13087473688) (lf 18143619768329) (lf 18143619768329)) (lf 11437260579666835849238) (lf 123709622493385) (lf 8121024568)) (node (node (lf 12819095707) (lf 12482895930) (lf 12819095707) (lf 12819095707)) (lf 106115691405471) (lf 123710025195679) (lf 3244303))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 15637733541) (lf 126458870415456) (lf 15637733541) (lf 15637733541)) (lf 8560262142083443769540) (lf 66528037642341)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 14430134419) (lf 1974385)) (node (node (lf 7969714099905612644488) (lf 10469531676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655833) (lf 6241869907) (lf 1720444884832075870)) (node (node (lf 53330676293661) (lf 117660629778496) (lf 53330676293661) (lf 53330676293661)) (lf 4362592305) (lf 15101321433) (lf 3244315))) (node (node (node (lf 112160656195725) (lf 3244381) (lf 112160656195725) (lf 112160656195725)) (lf 10994736874783114616866) (lf 1925339) (lf 16712081641)) (node (node (lf 117108525703317) (lf 12214919222) (lf 117108525703317) (lf 117108525703317)) (lf 12953460881) (lf 121510599237781) (lf 16175177905)) (node (node (lf 120407194820755) (lf 11543273516) (lf 120407194820755) (lf 120407194820755)) (lf 104466155454618) (lf 53332555767885) (lf 2040033)) (node (node (lf 106113677861009) (lf 15301640259) (lf 106113677861009) (lf 106113677861009)) (lf 680003) (lf 8634112179769926238370) (lf 3457327))) (node (node (node (lf 1695919) (lf 3457381) (lf 1695919) (lf 1695919)) (lf 7315267629) (lf 15906480269) (lf 62129722712109)) (node (node (lf 84023517546408279781031942) (lf 15033491552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 466995) (lf 9076798002144061571270) (lf 135255098540210)) (node (node (lf 990879889489035404) (lf 13087719478) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823350956091) (lf 14832804045) (lf 3285391)) (node (node (lf 11476983971) (lf 131954818023496) (lf 11476983971) (lf 11476983971)) (lf 125907840344261) (lf 130307766132933) (lf 3522871)))) (node (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 11745419427) (lf 125358553464916) (lf 11745419427) (lf 11745419427)) (lf 12101424440460528091144) (lf 9076870068535266394278)) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 8855446076609906966728) (lf 62129856897071)) (node (node (lf 10330428900450345598996) (lf 116558433779736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 100617327796375) (lf 119311307448473) (lf 16712016089)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 9371954918371161129118) (lf 3162391))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879620745) (lf 126459138850916) (lf 11879620745) (lf 11879620745)) (lf 8560262142083443769480) (lf 13282196222757368004680)) (node (node (lf 46731190509587) (lf 3408255) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446959) (lf 51132995625029) (lf 62129856913457)) (node (node (lf 972865490711117960) (lf 13892812828) (lf 972865490711117960) (lf 972865490711117960)) (lf 8120705081) (lf 8255135771) (lf 14093884496544365527102)) (node (node (lf 53330676293649) (lf 131954281152576) (lf 53330676293649) (lf 53330676293649)) (lf 35738356162593) (lf 1859683) (lf 3522847))) (node (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (lf 129205167038635) (lf 6241755205) (lf 1925227)) (node (node (lf 116558702772373) (lf 12886007872) (lf 116558702772373) (lf 116558702772373)) (lf 1466419) (lf 972894631594852500) (lf 1007699)) (node (node (lf 981886983952621714) (lf 13892943916) (lf 981886983952621714) (lf 981886983952621714)) (lf 532539) (lf 12839352759550854397980) (lf 1843393)) (node (node (lf 8265006124671624773776) (lf 16107724912) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1728707) (lf 59930162520101) (lf 3309873))) (node (node (node (lf 3288473609) (lf 3408231) (lf 3288473609) (lf 3288473609)) (lf 130303739125925) (lf 778319) (lf 59930162339885)) (node (node (lf 100615985504407) (lf 16107044871) (lf 100615985504407) (lf 100615985504407)) (lf 466981) (lf 9076798002144061472918) (lf 16712130743)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 69823350956079) (lf 8265136760400524181660) (lf 3416479)) (node (node (lf 8338730055520019054755) (lf 14228774996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1026932878649893058) (lf 1062977070778040516) (lf 3277117))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 6778298373) (lf 15301640271) (lf 6778298373) (lf 6778298373)) (lf 98530627489893313900199942) (lf 1892455)) (node (node (lf 9731940489) (lf 3228009) (lf 9731940489) (lf 9731940489)) (lf 1062946280693907620) (lf 1958095) (lf 16175177957)) (node (node (lf 118209782210711) (lf 17046757502) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 119311441764505) (lf 16577650871)) (node (node (lf 6375858207) (lf 131953610063926) (lf 6375858207) (lf 6375858207)) (lf 69823216705567) (lf 53332690001951) (lf 3383707))) (node (node (node (lf 188423) (lf 3490121) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 123159664394326) (lf 15503646887) (lf 15503646887)) (lf 128107668906183) (lf 1908841)) (node (node (lf 12013707411) (lf 3424627) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 5704933395) (lf 140203773485287)) (node (node (lf 84122774184073) (lf 131951596797976) (lf 84122774184073) (lf 84122774184073)) (lf 855784546461073558) (lf 136903761928345) (lf 8255266875)) (node (node (lf 35736342749209) (lf 139650460008506) (lf 35736342749209) (lf 35736342749209)) (lf 140200551833775) (lf 53332690051105) (lf 3375385))) (node (node (node (lf 13490069641) (lf 3408215) (lf 13490069641) (lf 13490069641)) (node (lf 127554490237064) (lf 136354877866086) (lf 127554490237064) (lf 127554490237064)) (lf 1679555) (lf 136904835915977)) (node (node (lf 46730922074117) (lf 10200743943) (lf 46730922074117) (lf 46730922074117)) (lf 11216124826914795126800) (lf 1531270608053633044) (lf 13577312605488510992432)) (node (node (lf 87421711769747) (lf 126454307012636) (lf 87421711769747) (lf 87421711769747)) (lf 4228341787) (lf 14967070931) (lf 2089201)) (node (node (lf 106113677910169) (lf 1695939) (lf 106113677910169) (lf 106113677910169)) (lf 12953575601) (lf 6913024035) (lf 3227943))) (node (node (node (lf 1302673) (lf 3473761) (lf 1302673) (lf 1302673)) (lf 1053944579064430763) (lf 14832771277) (lf 15906726115)) (node (node (lf 30238650343447) (lf 1695751) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 1540282755446358038) (lf 1666398938913718322)) (node (node (lf 86322065875085) (lf 126455380754476) (lf 86322065875085) (lf 86322065875085)) (lf 3959791645) (lf 121510733455517) (lf 3162371)) (node (node (lf 2886000675) (lf 13422420040) (lf 2886000675) (lf 2886000675)) (lf 55531042054213) (lf 13134568226422340206628) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 16107823216) (lf 15369347237) (lf 15369347237)) (lf 7896134315035445444742) (lf 61029808136231)) (node (node (lf 10805715081) (lf 3457387) (lf 10805715081) (lf 10805715081)) (lf 1062946280693858444) (lf 62128917192777) (lf 15906676909)) (node (node (lf 7896026205551422750854) (lf 102264782405656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835947558) (lf 136903762043081) (lf 8121024568)) (node (node (lf 12819112095) (lf 12482797626) (lf 12819112095) (lf 12819112095)) (lf 96114251527134608588390430) (lf 105785658223678075989245982) (lf 3260685))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 136353804124246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128106595131529) (lf 66528037642343)) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 14698586323) (lf 8855513644349823500462)) (node (node (lf 119307280507017) (lf 100066027552796) (lf 119307280507017) (lf 119307280507017)) (lf 1107989974220062870) (lf 9150593986187708924056) (lf 69827243663455)) (node (node (lf 35736342732825) (lf 12885549120) (lf 35736342732825) (lf 35736342732825)) (lf 9371806279240076607646) (lf 1585320401457348640) (lf 3490073))) (node (node (node (lf 9887652997286160605188) (lf 3539287) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 58826892337187) (lf 139654620758136) (lf 58826892337187) (lf 58826892337187)) (lf 1925327) (lf 136904835899593)) (node (node (lf 86321931657363) (lf 11543085063) (lf 86321931657363) (lf 86321931657363)) (lf 12953460909) (lf 119311307530437) (lf 16175194349)) (node (node (lf 120407060603027) (lf 100067101294636) (lf 120407060603027) (lf 120407060603027)) (lf 102816351084699) (lf 1810525) (lf 17114800321)) (node (node (lf 123705863938201) (lf 14362894422) (lf 123705863938201) (lf 123705863938201)) (lf 1597507) (lf 15772475619) (lf 3244331))) (node (node (node (lf 1433735) (lf 3375461) (lf 1433735) (lf 1433735)) (lf 3288703019) (lf 13758931085) (lf 1071986469458690218)) (node (node (lf 47832447049751) (lf 14362001415) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 119311441649815) (lf 1859795)) (node (node (lf 990879889489084564) (lf 102266795671606) (lf 990879889489084564) (lf 990879889489084564)) (lf 1423172670513840156) (lf 15101305037) (lf 3227907)) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (lf 55531042021381) (lf 130307766132963) (lf 3424567)))) (node (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 17047347326) (lf 56628540203047) (lf 56628540203047)) (lf 40136939708425) (lf 128108608413863)) (node (node (lf 14027071633) (lf 3408241) (lf 14027071633) (lf 14027071633)) (lf 7449485359) (lf 132506252353737) (lf 62129856929895)) (node (node (lf 31338296188951) (lf 109961363914776) (lf 31338296188951) (lf 31338296188951)) (lf 11437260579116744491030) (lf 136904298930389) (lf 16712130793)) (node (node (lf 14966579355) (lf 13893058618) (lf 14966579355) (lf 14966579355)) (lf 106115691372719) (lf 140202699612375) (lf 3260687))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879637129) (lf 131956428636256) (lf 11879637129) (lf 11879637129)) (lf 7969930299079227113608) (lf 62129454227529)) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 14698569875) (lf 62129856946257)) (node (node (lf 972865490711134356) (lf 13087506460) (lf 972865490711134356) (lf 972865490711134356)) (lf 8120639543) (lf 6241869851) (lf 1720444884832075838)) (node (node (lf 35736342700049) (lf 123158187999296) (lf 35736342700049) (lf 35736342700049)) (lf 4362592289) (lf 15101305049) (lf 3277083))) (node (node (node (lf 112161729937549) (lf 3342685) (lf 112161729937549) (lf 112161729937549)) (lf 102816082665643) (lf 1053962173398220994) (lf 16175145161)) (node (node (lf 85772108734610) (lf 12482723847) (lf 85772108734610) (lf 85772108734610)) (lf 16174817457) (lf 119311307415701) (lf 16174948529)) (node (node (lf 120409073901723) (lf 13087637548) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 53332555767837) (lf 2040001)) (node (node (lf 123705863905425) (lf 15302418532) (lf 123705863905425) (lf 123705863905425)) (lf 811075) (lf 1876069) (lf 3178801))) (node (node (node (lf 927837191354318982) (lf 3506533) (lf 927837191354318982) (lf 927837191354318982)) (lf 90673421184014633310388236) (lf 1695823) (lf 62129722662989)) (node (node (lf 87421443301523) (lf 15301640199) (lf 87421443301523) (lf 87421443301523)) (lf 3825623077) (lf 8191327264458147414166) (lf 17114800375)) (node (node (lf 1302559) (lf 109963377180726) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 121510330736797) (lf 3293443)) (node (node (lf 12013854883) (lf 136352864600136) (lf 12013854883) (lf 12013854883)) (lf 125908377215173) (lf 130307766132901) (lf 3359035)))) (node (node (node (node (lf 2483101701) (lf 3375433) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 126458065109076) (lf 12282290339) (lf 12282290339)) (lf 12101532526851584983048) (lf 8781695141208057757862)) (node (node (lf 1543675923) (lf 3506545) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 8855446076609906966672) (lf 69826572574767)) (node (node (lf 10330428896601853558792) (lf 117657945423896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105015642742935) (lf 136903762026649) (lf 136905708339416)) (node (node (lf 8191210140627843104918) (lf 125356808634426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 9371954918370892693662) (lf 3211543))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 131956697071716) (lf 15637717129) (lf 15637717129)) (lf 8560262142083443753096) (lf 136904835916005)) (node (node (lf 5704425491) (lf 3441023) (lf 5704425491) (lf 5704425491)) (lf 62126769446957) (lf 51132995624981) (lf 62129856716849)) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 104576584825608357357961242) (lf 17114783967)) (node (node (lf 87045020344130017658339344) (lf 136352327729216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362543153) (lf 6913040483) (lf 3178785))) (node (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (lf 102816082649251) (lf 7315497029) (lf 7449960547)) (node (node (lf 1237015) (lf 1105987) (lf 1237015) (lf 1237015)) (lf 450611) (lf 990909030104334484) (lf 1007667)) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (lf 4362559533) (lf 123709890978005) (lf 16712081601)) (node (node (lf 8265006124671624741008) (lf 16643981379) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1859779) (lf 55531981545509) (lf 3375413))) (node (node (node (lf 5435957257) (lf 3424615) (lf 5435957257) (lf 5435957257)) (lf 130303739125901) (lf 909391) (lf 13429720636300764741676)) (node (node (lf 118208171548823) (lf 16107233392) (lf 118208171548823) (lf 118208171548823)) (lf 466965) (lf 9076798001593970114710) (lf 17114783975)) (node (node (lf 2080595991) (lf 117659958689846) (lf 2080595991) (lf 2080595991)) (lf 69823350956063) (lf 1826911) (lf 3449251)) (node (node (lf 1351717) (lf 14362001487) (lf 1351717) (lf 1351717)) (lf 1026937276696404162) (lf 1062977070778040484) (lf 3309885))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 548869) (lf 548869)) (node (lf 10773348923200854310916) (lf 15302516836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 98531217785703672605851654) (lf 57731273482311)) (node (node (lf 10805715085) (lf 3359083) (lf 10805715085) (lf 10805715085)) (lf 8707655931444491223180) (lf 1712209) (lf 16175177933)) (node (node (lf 6715326495144419672198) (lf 85772107743256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772698647) (lf 123709622509769) (lf 9372063017957162926262)) (node (node (lf 86441664369572614550798358) (lf 136351656640566) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216672815) (lf 69825498701855) (lf 3178761))) (node (node (node (lf 319495) (lf 3539273) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 125358687682646) (lf 100617059360931) (lf 100617059360931)) (lf 119310502125705) (lf 62129454243941)) (node (node (lf 14161191059) (lf 3473779) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 6107619411) (lf 131407411994799)) (node (node (lf 119307280507029) (lf 136349643374616) (lf 119307280507029) (lf 119307280507029)) (lf 1107989974220161190) (lf 9150593986187843240136) (lf 1941725)) (node (node (lf 53328528793625) (lf 12885450816) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833759) (lf 53332689952801) (lf 3408153))) (node (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 127555161342088) (lf 139653412798566) (lf 127555161342088) (lf 127555161342088)) (lf 1794253) (lf 16712016103)) (node (node (lf 5704458261) (lf 10201653272) (lf 5704458261) (lf 5704458261)) (lf 11879702701) (lf 12544200348022960848916) (lf 13577312605488510795824)) (node (node (lf 102815008792731) (lf 131951865233436) (lf 102815008792731) (lf 102815008792731)) (lf 8254906427) (lf 14967070875) (lf 2089185)) (node (node (lf 123705863954585) (lf 14227767363) (lf 123705863954585) (lf 123705863954585)) (lf 12953575585) (lf 15504023779) (lf 3260711))) (node (node (node (lf 1433745) (lf 3490145) (lf 1433745) (lf 1433745)) (lf 1053944578930204834) (lf 15906513101) (lf 15906726059)) (node (node (lf 47830836387863) (lf 1695879) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 1540278906820018198) (lf 2023651)) (node (node (lf 121506572230805) (lf 131952938975276) (lf 121506572230805) (lf 121506572230805)) (lf 532525) (lf 14832853149) (lf 3187075)) (node (node (lf 3422871587) (lf 13893173320) (lf 3422871587) (lf 3422871587)) (lf 46734143692805) (lf 13134550210374361710628) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 16643981391) (lf 125355869642914) (lf 125355869642914)) (lf 8486430125394151096454) (lf 13208364209916567371846)) (node (node (lf 11879456905) (lf 3178861) (lf 11879456905) (lf 11879456905)) (lf 1433647) (lf 53331750363153) (lf 15906480301)) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (lf 11437260579666835947542) (lf 119311441666201) (lf 991288)) (node (node (lf 14966595743) (lf 13087752250) (lf 14966595743) (lf 14966595743)) (lf 106115691405495) (lf 123710025195735) (lf 3162383))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 139652339056726) (lf 11879637157) (lf 11879637157)) (lf 128107668971721) (lf 62129454243913)) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 14295916691) (lf 9372026984762365821102)) (node (node (lf 119307817394325) (lf 102265050841116) (lf 119307817394325) (lf 119307817394325)) (lf 9076653868811560468630) (lf 1794139) (lf 69827243663423)) (node (node (lf 53328528777241) (lf 13893107776) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 1585320401457250336) (lf 3522841))) (node (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (lf 58827831894059) (lf 1794243) (lf 16712016101)) (node (node (lf 117108257235091) (lf 11543830572) (lf 117108257235091) (lf 117108257235091)) (lf 11879686289) (lf 121510330785941) (lf 16175194289)) (node (node (lf 120409073885339) (lf 102266124582956) (lf 120409073885339) (lf 120409073885339)) (lf 855786745484361882) (lf 53332555817045) (lf 17114734785)) (node (node (lf 106113677893777) (lf 15033172035) (lf 106113677893777) (lf 106113677893777)) (lf 565315) (lf 15504007331) (lf 3309867))) (node (node (node (lf 1433759) (lf 3391845) (lf 1433759) (lf 1433759)) (lf 3020251173) (lf 15906611405) (lf 1941613)) (node (node (lf 84022336846697872777953286) (lf 14362402902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550824099) (lf 118211661586583) (lf 1859763)) (node (node (lf 990879889489084556) (lf 105565330604086) (lf 990879889489084556) (lf 990879889489084556)) (lf 1564735) (lf 123709890863261) (lf 3252619)) (node (node (lf 12013838499) (lf 125357748158536) (lf 12013838499) (lf 12013838499)) (lf 97926681079912863791333380) (lf 130307497681093) (lf 3473719)))) (node (node (node (node (lf 106663500726406) (lf 3211591) (lf 106663500726406) (lf 106663500726406)) (node (lf 10846928735012479320070) (lf 117661971955796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535120437257) (lf 131407143526599)) (node (node (lf 14027202705) (lf 3441009) (lf 14027202705) (lf 14027202705)) (lf 4228243499) (lf 123709085524113) (lf 69826572574827)) (node (node (lf 31338296188937) (lf 10201194520) (lf 31338296188937) (lf 31338296188937)) (lf 105015642841255) (lf 123709622493337) (lf 16712130777)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 106115691372703) (lf 122610245099679) (lf 3293455))) (node (node (node (lf 40133315338245) (lf 3375445) (lf 40133315338245) (lf 40133315338245)) (node (lf 15637815463) (lf 136354475212896) (lf 15637815463) (lf 15637815463)) (lf 8560226109437932765320) (lf 66527500738633)) (node (node (lf 1677893651) (lf 3359103) (lf 1677893651) (lf 1677893651)) (lf 1450033) (lf 8043744303020015894674) (lf 62129856946225)) (node (node (lf 972861642219094152) (lf 109961632350236) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953558553) (lf 6376087579) (lf 1720444884831944766)) (node (node (lf 53328528744465) (lf 125357211287616) (lf 53328528744465) (lf 53328528744465)) (lf 35738356228145) (lf 15101206689) (lf 3440925))) (node (node (node (lf 112161730035853) (lf 3211615) (lf 112161730035853) (lf 112161730035853)) (lf 102815948431523) (lf 1679437) (lf 16712016073)) (node (node (lf 116558434312338) (lf 12483354682) (lf 116558434312338) (lf 116558434312338)) (lf 16174686353) (lf 990910679573217476) (lf 8892402629997261095088)) (node (node (lf 120409073868947) (lf 109962706092076) (lf 120409073868947) (lf 120409073868947)) (lf 102816283967642) (lf 53332555702301) (lf 1974497)) (node (node (lf 123708011454617) (lf 15436636262) (lf 123708011454617) (lf 123708011454617)) (lf 1614019) (lf 57731139264581) (lf 3211569))) (node (node (node (lf 1187857) (lf 3539301) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 663631) (lf 62129722662957)) (node (node (lf 100615582834835) (lf 15301927012) (lf 100615582834835) (lf 100615582834835)) (lf 3825623061) (lf 9076798002144061571222) (lf 16712130791)) (node (node (lf 2214846487) (lf 12214460470) (lf 2214846487) (lf 2214846487)) (lf 35738356211743) (lf 14832803997) (lf 3326211)) (node (node (lf 15235080355) (lf 139651399532616) (lf 15235080355) (lf 15235080355)) (lf 125908377247941) (lf 128108474179749) (lf 3522875)))) (node (node (node (node (lf 4630585349) (lf 3408201) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 131955623329876) (lf 15503515811) (lf 15503515811)) (lf 12101532530700077023240) (lf 9076843046387410583718)) (node (node (lf 1812127763) (lf 3539313) (lf 1812127763) (lf 1812127763)) (lf 91277957943850287122169894) (lf 1728595) (lf 69826438324327)) (node (node (lf 10330428900450345598984) (lf 123155503644696) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 135802505322663) (lf 136904298930377) (lf 8523833451)) (node (node (lf 1318945) (lf 126456320278586) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 9371950412022486253726) (lf 3227927))) (node (node (node (lf 9740205138888510980100) (lf 3490133) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 136354743648356) (lf 96768164659336) (lf 96768164659336)) (lf 876621) (lf 128108608659657)) (node (node (lf 1946361877) (lf 3473791) (lf 1946361877) (lf 1946361877)) (lf 62125695672337) (lf 51132995510293) (lf 62129722499121)) (node (node (lf 10404224882845128286226) (lf 117658213859356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023577) (lf 14967087323) (lf 17114718399)) (node (node (lf 88521357631641) (lf 139650862661696) (lf 88521357631641) (lf 88521357631641)) (lf 4362477601) (lf 7181475939) (lf 3178789))) (node (node (node (lf 385055) (lf 3375457) (lf 385055) (lf 385055)) (lf 129205167055019) (lf 7315628109) (lf 7181459499)) (node (node (lf 17044108140563) (lf 1597575) (lf 17044108140563) (lf 17044108140563)) (lf 483379) (lf 990910679573102740) (lf 811091)) (node (node (lf 85837127537679366701088780) (lf 117659287601196) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4362559517) (lf 15101305051) (lf 16711950529)) (node (node (lf 1335331) (lf 16644595832) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 57731139018789) (lf 3391797))) (node (node (node (lf 3288604689) (lf 3457383) (lf 3288604689) (lf 3288604689)) (lf 130304007577741) (lf 1712335) (lf 16175177963)) (node (node (lf 118209782161559) (lf 16643981319) (lf 118209782161559) (lf 118209782161559)) (lf 3825508373) (lf 123709622509781) (lf 17114783927)) (node (node (lf 6375596059) (lf 123157516910646) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 53332690034775) (lf 3482023)) (node (node (lf 3020202019) (lf 14362992726) (lf 3020202019) (lf 3020202019)) (lf 1026937276964839618) (lf 1044961022799544484) (lf 3326269))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5c1e54711866a1c421c9c2cd04d609241238209005e0e4c5818b5716b22bac0e287e912f6089450e8b5b8c521c2a3f4c2dd066a0c0c3ee87850fd20c341b783ca96b32cd41118b5096af146c5828b55802e2d4e1eb83d908712d464bd8a1d15bf0b7419a85bd0c520c0c539ca730bcd0e4e1668247005e09241068add09722b7c5a78075038a2c841b183cb0726266a5a7c443138a11fc24083ff086d2b7e1238add166a088c5908a3312fe0b7419a83030fc6226c56f85bd0c5221cc2f34b4d85060a142398052828700cc06e8add16120b3409e8077003a007c5a486250c92194432b8a3f1422240451b8a450b7a179c439877f107a050c5778b4b027208240e2823f043601d20a1c03500b2006c00f80030002155426383630a7212840a14b49859a0924123820916912d2e4ef8b0114412d2601787551422277c00b836313460bc41a982af168f0e4c03a4b2990e6226c41e4b0996122ca259cc22116720e545a2c6eb06592ca601b8b289687005c59bc21d05d60c92584cb09027a037403e807900ee006c00f803306d6254459b86250cae1c2c4b44b3795ba25844ad88cf12aa2bdc4b48335129a2cd403a8b37038a0e5c28d819d12ba15f42aa8af9158616aa5a0c2a5167f063403a4b3d87ae0f6422289c5093a10d259dc51b160a04e400b81c5043a0bac03a8b39872a0c9259bc139038a2cc403a4b3585922cce1108246966311fc240843a961300dc5848b2986d6255a584c0dd00fa01e403b801b003e00cc1b58b0912a22b744b088cf12aa2ca42ea8b211606257428d83f515ca17fa594c955119e256c4a88af712d2258c5938b1716152bde56e852515ee2ca2597c2c900e92cb644a8b2b916a21ba594c139038a01d41648b278492091c0f5820e964b21bc3bd88950d952c8e21d843908c60ffa590caf90aaa2c3a58fc25506ad2b9637685cb15ca136a58ec4a109892bde292864d0e3a1d7437b86f908220c2621d843908c6127213bc36904ed0c1e0e3813884ef00cc00f801b003a00d401b821100b2016c56b8309060e0dac13b89151212243c1668b0712420c0c3f1877f10e62bdc1234b1b962e249257bc6250c92179c2de892284ef00cc00f801b003a01dc01a803701ba04f4108805900b62b5c183830906d62bdc18187e30fca1dfc3c08873107e09dc4d58957059a091c31285e70b7a27c4323870d13e92c662de89b8962f18cc3864afd8816187a13bc2770c4a192432b85e70b7a1c345224277848a091c57e89a9135e236c4a8820904ee0b1c00b8075162e2c144d84b17962e1484264855513692c5e09c8137031a0d3e052834f06c6262a57ec2cd0592233c4ad8afd00ea25740e2851b0271050e0788143162b1e74589c8b30f612c4636f84c4961f16c4561cac310712c3603a81c502612c2e58582cd05a226ea585c95105aa259a57ec4b90baa05744a88b0b041e004406c813103ae2bf2585c2451613189432b870d12d12c1e106865104852bde1b5821101ba00dc0198af715e92bee532880895eb2bec57a8b0396060834105895d12aa233c5804b058a362bfa581c96311ee275450d82091603146c00b8aff819e04da57bc36b00b2016c01a8ad7060e0c241088037003a006c01983030fca1e0441f836915ee2bee4d589ef12ae0b34106823e95ef037403b801b003e00cc57b8afb0ca208344a888cf12b6091c1648075038a04e42908afd899215544b04afb95be2be62aa84c895ef00cc57acaf5136e258c166823e95eb19441224af38c521c32578c9c9002d125624a843a95df149428d8a2095db18b43864aeb91d627ec03a4ae98a4a146c573c70f14412b96067801695c712bc0594871915e21c24c7c98f11ae005a570c74713692b7e5188adf0a4204e256fc9b703ae28c256ec52103ae04e256dc2d5048d2b66292850f14592b5e0028003000203bc10b87a10f8f22443e3479b902a22c43cd4ad58e662b4e55d885e95a30e0439b4acf82362b363f488b90f492b2e03084410f2222cc4154ac9864e0cac0cb8108958f1bb426685fe90cf21a44334ac58a3a1c72561c8b510c12b0625584f8957f2aec449487d915e21f23f9c7830fe52af632785fc957722e445b4ab990fa22bc45e4ab78b8e190430d4ab5832202a40834ab38b0616b2558c1ef155f0bb400b4aad8aee1ca2555c8bd0fdb22bc3f64aa989ca2a9e45e8847915e211a552c4ad0de52a8e0c9854a8fcf1e0c3f34aa1895613ca54fc8b50f4d2a7654287e49537033c25784d8953307f41244a9783aa01d254ac8a10dc92a4e030803f0f1e22c43c34a91809e0a323ccc81b0ef301843bc8798951f054400b4a8d83e608b2545c18900e92a261ef84c4950f14444f54a858f0220fa541c28d051207b41344a8190da29fe45c887894fb201c53dc8b90fd129e6457880a94ef002c030876911661e4253ac00b0edb1dbc3b64a738fc629c644d887290231e0c4084a6f916a20e2536c3eb14d7002c220876d115a20b23f0c77d0fc11dde00587790eed29a60a7835694cf1fa41874a65916a1f7a531c061058a1f563c788b10fa9070e0e881c300e929863218225048d297e4c8899d132e0f942604a5d88a2005a52dc5670af2115252cc2150d36184252bc48b0aae16c252ac5510afe16b2529c3f509ad29465288a3b0c5a28f2528c6330c52290a527c70b1379) (ReplayFast.packedGroup 6 0x24ec498893d0a362c1409c8017038a1c3403a862505922eaa5dac143006a016400e801b00060004581830301de0b7c3cf813f0ede1eca5d9ca7306762ec2078c143006a016400d801f0006000458e80f10f3a1dac3d881410a7214d42634bb18e1e29ca5d7c36706b6253a539c14300fa01e401b80770036007c0198a73172e00d44878755124d2e5e06e8b9713ea25244de81cb15ba04e451b8aef15b22d9c41c877b10c21d2452685830b5d2e5e5cb8bad8eaa26aa5d5c24703d609225cbc0dd172d2ea61c78328974f0e3c59b4b978cae2e5c5cc8657172e2e2a5d2c1cb13612e5e292865716622d4c3ae88db173a24c25cac65717412bee110807494e700dc57d89f5172a29ca584c51d172d29ce01a8037122a050c49b80dd00ee007400f8033174a2c24312864f0c8e27bc4f88b150b7a29ca5d2c035006e245400d801f0a3a14444f489eb09422c545a7ca9d09892c2647189e7138204dc09c80cd037e005c03a839306ce255a57dc035169e249c5ca8657006a01ec03c801d00362c2448d85190e3a1bd437d892912160b741bc830315f60f0a584c03500ee006c00f8033162a1f943c0883f17461d445844ba38a1a1314250891c96132464489875317062d445844b4f803a007c5a786250c92194432b8a45147e16f42f388730efe1f8c5ca8b14973f146c5cbc0d3026d2c560a1803500b2007400d800300020c0c1ad82dd162a04fa5a7c14301ba01dc0198b97173e2d3a5d0c6fb0e392e7e28d8b3116a61d444a4890117392d3e5cb8143027a037403d807900ee007400d801f00662e545a74b9d826e04e406681bf002e01d410d8b818596091a5a7c75114422e045a7836712d22e6e168820d04912e5e0a180dd00ee00cc5cb8b998a362cc45a9813701a6232c5bc8948972f050c09e80dd00f601e403b801d0036007c0198b95170d2e3629081cd02712e2e5c68b8a972b050c01a80590006000419880ef0f3a1dac3d8835b027d2e4e1a98b9185e22e3e1778016971b14945c14b87970e2bbc5108b83169d2e2e2928b3116a62d445914b89855601d25c3cb8116a62cc409b8139169e2e0c4a48901019a06fc00b807504362e16105824497072cc45a9875316a22db25c0c52516ce20e441f877b0f0220243f283c306060d6c1b782db06a6268a5a7cb4f16a604dc09c8b2300622d444a480cd037e005c03a839316ff0d9c4b44b5180622d425bec5c70bf52dee34685fc96f3149409c8b51087210ec1fa85b716112dde34285fc96eb0b441244b738dfe0e9c1944b71844a09120a1c36902852dbe290850f14322c745124b15962a03ba5b6cb31087210ec1f9849c96d7102c38084f896d3272459089d096cf2c7456c4b518e3a2c6e37b86f908212c265a88b2295631c7436a86f70df210f421d83d7082109de37385fc828709dc06e8037006a007400d801f0286245448988c7121e2ac431286550c92194432b89251246248449385bd160221b443987850efe21e43f1861116061a64485892907321bfc1968329043a2aba558c0350286243c58482cd0066007c00d801d00ee04f448c88c71226091c124820d12421d544938adf00ea2c6c485839706c62434558835296370cd43ac8b1a95bf2cd4111890b15be248a5b2c49f09892d8e41e883f0efe1e0443987e516022c0c491822512152c2601a814306d62422183c77b0b0621842d7414384ee04f406e807d00f200dc03b801d0036007c0198b0902860c1c4d54b6193722c044db4b5f87ea17fa1c9c209058e086c1214307869e236c4d483070c4a19543248651137626e44db85bd160221b443987850efe21e43f186110d3226fc581896f0dfe0e4c4d88b05002e2c2e10e82eb06550e4e46d89af02ba12e459089b50a4204e409b81c701b2029403a8b5f074a0c92183c34f11b609ac18389b116ae08241228249043a087c585896f13720cd45764307869e236c4d78393041a26dc1838075058e091c5afc223044226e456f896e969b086c11f439391b626bc1228249054601d4183cb21136a1484183434f91b626bc4d489bd0a4a195c09c8137069e01d40c681c7169a091412482d1072626c45ab871d043e1be42088b51887610e41f8849c8727057425c839301b12d3646d89a90412005c1c9c0a506c60d4c4c5434f9352236c4de85250cae04dc1638249048e082415782a9069e005a0a1cb09027a037403e8079006e01dc00e801b003e00cc16681431382279c471875513ea2d344f483930c4a1c444ba8b3900ea071409880cf002e2c36104821d047d0e4e47189e713820b341248247041a08244f780170726033c5864b4d91c6279c5a686250e2225d459c8b2100ea27b40e28397027216cc0ce4b4d91c6279c1668249048e08344f7839300ea0714590813913da142c4f584a1098a20f441f877f0f0221cc3f28b0113e208944ba8b0385ba0cd41814b018b7a18a42f34393966a088c4ba8adf13e1050e584827701ba01f403c8077003a006c00f803302860e4c57ac6250e1508ce32a86490ca22c0456e82cd15ea08cc5a6821d16ba2c0c5754b4d951a2d3257acadd059a09ac57a823f04122d744e48b5115d62ac41cb832496032b740368b3916be086c5808b5d16a12c064ea8b0114352d7e59c806d15ba0b341358af5047e2d441048b5d8a362c1459e801696b301d4581c1c50fd3)) (q (ReplayFast.packedGroup 6 0x1e043fa88a110c21f942d785b1160614c42a980ef0f3a1e7c3b5876f105620042208725161a12842c186e5071a197c1a44b0d92be25f41668b0c960f2c744af82cd041208fc10e870f066a25f23f4c51b16de1fa442087e71605293e38489a91366262c00b8b1d06c220fc4a8878104121f94581896f043a09143128a4e8a73072c0df89af136226cc4c58075163a0d8441e883f12a21dfc3c082c710e61f94581896f044214e4583864916c12c7e1d083a300e929ce0668b1f08a227144ff8017163a20fc3c087e516062e9c4bc445196760f2c16682c900ea29cc0a3801508a2098c1aa4b1f935226bc4da89b3163a20e441f8a730ef61e0443087e50b5e2c0c2c1896f073e26fa57cc1cb037e26a44d789b1136601d45c88b1d069e20fc4b787810fca2c0a56ec99b132e26643a48b1d134a0c1c41c4ab181ba01dc0198add0272072c4d78ab112a20d8458f898a95bb26a456e8af8966726dc31989ba955f2bdc00c486f85d62aba29cc2c71665058e0a581630a7105960a3816510de01d2539cb9114e60d4c0a3807494b71a342fe85c914b61ca2558c139026e06fc0668ab09693082411f4b4784ae0d5a29cc539002d2d0e06985770956136259ec2e91643051c1ce8352963f2e4409c813702c21b5257ccb530caa2cf2437c2c7050508ce00c80dd00ee007400d801f00662bdc1198935119624ec4988af9125e2e444378b1f107e1e043f28b03125a0d3c1c78075166e2a3c1a94af99262006449d88cb01ba01dc00e801b003e00cc1b0892b059a2be458f883f0f021f94581892d16722d6258fc51b0a1e24f458e893e95f324c449d88cb0272071403a8b3915d324b445bc3350e1d21be5c88139026e071436a807501460e4445b8016846700cc00f801d00f601f400c8af7046600bc46d836b119e0b341238b070c4a195432488f711fa23e4580886f0e921dec48288950d321b22119c033003e006c00e8077006e01e403e80dd00322bdc1b1836b04662ba44d78add14062c7c28d8b2113f52ba657481390a42146c57c89611642257257cc1390a36148457c82cd07962cee1c88b4695f326d459089b095d32ba44aa895117222b740e2896100ea0e441a88b2104ba1d645ae895c95d32ba4290851b15f22da45c84af995f2071403a825507220d4257cc18903b52ba609b8ae900262cec4d44233932a262c4a78add133608cc03a81c50272146c59089968467262c56e899b167225b458187e50f0220fc57c899704660e4c5ab4b3b96a6036425c8232963f256c4d78b3115ba08cc5908a02962b160c39b418983121b52584c36f07852bde19d870e95d32e4409c81370daa06240518ab180ea005c163820916991b561a98357031a2e220afc2c700e9006606e807d00f200dc03b801b003e00cc00c815d172e057c4fa8b0913d2238c4f389c106b60d9c4c889570daa148c28889ed13d6128426288390ef621842d785830e8627da0afc033003e006c03b803700f201f400c815d02be2e5a539c0cd002e0bbc45bc25d06a11ede1cf832882bf006406e8033173e00cc00f801b00ee01e406e801902be2e3451b89df1202284403e8a2106b60d9c4d189690daa2b645b388390ef621842d7857d0b0629343db8075028e06fc1d1819c8f6f09541d0835506a2052c5c746d5827204dc0df8169019a01d400b825d058e14e6104828282bf195c2928137171a034c0af8b53005e00c41238b2308761b545b6415f8a4a04dc069865716622d4c5ce8b8a803300dc00c815e869f08841cd832482bf24dc4fa836917590066078807d00f200dc03b801b003e00640198539172e03740af84b90a3604e41a78a11120226f45a581c500ea0b2410d823f0efb082429ac36b12d10d3e28d81390cae0d3c01788db0792091a1a7c51b0cae2cc45a98b050a69057e06e834f1422240451089bd15ba28dc2aa815f06c60dac3db89a312d21df441d8b67027204dc0e280d900ea028c0528b1e869f03742928657026e2d4c59880d9001a028c1a78af70f630dac4a8453b8ea626d21a7c0dd16920d3a29cc0dd00f601e403b801d0036007c01983691292149429c8331172a24b229cc9490cae14e43a88b988a73252429281370cae03640518751170d14d600b8b7915622eaa099c51b01a604ca0a1c6ed09b103c60a1813d01ba00d403b80590006000453985351226231c48c890715d2243c5d8833501de242c3ce8b390ed601d43d88397028204fc59b85390a7614dc16f801705da0ca45b986e90e0a1c0c49480b3123a248c068891b01e220dc3c28843114222dc27186e50c160d1439d4ae9806a04f403d807906762c543ef877b10122726463891307860d6c1b78b93121914d65398bb30286037401b807700662ba419a85351382279c47189ab126e2cec4ba453595d20cd40a180dd00ee00cc29a85ab8b562e9428d89b113f62724475897b1677072c59c813100ea03341cb8b428b5724d4465893b126224f459d892c8a6b000c02c8143000200d4574833501de1e743b587b1027e050429a853701ba01f403c8077006603c441c877b10c20d842d587e9976a2e344da897f12c2280c47981cb16720b343f48074976b24c456e894095d3050c06e803700ee00cc5da87e50f0220fc0788ae9135624dc4f481cb01a604c2574cae9176e2e9609b813901a62e925dbc9351196) (ReplayFast.packedGroup 6 0x160c4cc4c0f809e05aa606c335067a242a1ffc3d707fd2fde5fb83ff0879302e20584f2981312842614c07890a12043104afb86520c9c07d8afa980b08841934c038c5a18e44f84c018a8214fc2794bff8c5a1c2a5fec04702752fee1cb839500e92fe601780310c412fde1eb83d908652cbe1698b2e874f0e941d3807497eb03fc09c4099808202625f9c4a109cd2fc62e3861897df235c03a4bed81ba15f427b4beb89422c0a5f4c6e305ee13125f3c20904ae0a0a5f2c25703f52f8e16b8be1808a091a5efc04f039205ca3b2c8b10eca002a5eec29106192f6e14886c497b30cd44b74bd78c661c2a5eac22517a7011c1234bd181ba139a3c5c8ad0f152f3e2928657008e10f25e6c4f909f612c42cd4bcb87ca2902418c57709ba137c255852a888320c42204bc98a9a2f1e3378728978b0b741884bc38a322e5a5e0c36712d52efe2bb84d8977b12ac28084d89777158c2a5456b8ad6144c26f4b3f86560ca41578b3e9773031c0904bb7806607f411f4b2989420f942628b290bc52ed62928657008e10e22e2c5c30b8a29aa5d9c6db09852ec607280e114ed2e9e16e8302974b08441954b6787ca2d9a5cfc3030dc6130a5cec50d09ed2e662868b978cae1c725c9c0e9061d2e462018612971f087456447d585861f540304b8d835e16c23d4c7a9115e2e2e4318b6c8f5f22bc3d447838f061eba5c4c339137d1e463c88060970f100c533c5bd0c1d1e163c280e914cd0a861508264970708941934b7986de0ca25b7c753147129e624681b908420f0c53c882096db12342d84b698802187a587c103065520b64168440953f2c3c5864839953e20e25b3c5bd0bc52d9607f84f896c7149438e4b618b4a046a5aec3e50c6a17aa5acc1b902352d2e0648b4a96af195c4fb4b119622179a5a6c3e516392d2e2aa8b0d87ca1322583c35b137d2c0e06384c4960303fc1944af9825208fa56fc36112d520be10e83268ee711043b9882e8f5b21a43d64add84b60a2a43cc5c70c8221e254bc1c7152d2b5e07f832a90031bdc3228800956319041204aaf804a009c1884a5b8ac6296a547c6990b061b242718893108722e44214a8b85d20e3c1a94a738146150c0ac48038f2a22444014a5b895a1372527c5c707ea18fc2ff458f8b1e12c427949c981f601d2450c4ad09ad21e610585fc85970b2c03a48738b9217ea414c5cf043e187a3b3c76710521102437c6990b061ce241fc8b30ed120ee160882b89261b2a3a0c4110c9210322a3c3530a8e1d02156c6630d5e0acc15683509003102c5b586ed0c3d1fa603d807907851f7e0f08216832b06542a3859a8f031284272477f84220894522877b8b7a18423b7c6dd0e6d1dae0e581cd13691c9615882a7048d197e457883a8b570b345a4453987020c3a228c307164201d2183c255060d0e3616483cb02670abc123403787ea17ea01ac6990d85000601a80010066007c00d801d00ee00dc06e813302ca249c4878919118e244c48a805b00b20e3431286550c9219444928923124216f4580886d10e61e143bf88790fc62c0c56b890b0c222ce4437869900ea2dcc494438d9226231c48c838d120e14e448683611212114448d87590cbe249449086330b5621bc388890a8a732e4429c4451871a241c1b0845112110e3648c88c712260d8c1b5890d12122e4459d835106a6095412b838c8cbf083452d45ab9232231c48982cd04922eac123820d002e248425780d115be02cc0a280748a732cec1a883530296051c00b825d00e9114646382cd04922eac123820d12422b7c5b18b1d16ca247422887050e0208b2228c919118e2eac1238adf16c601d458e81c1123a0f2c1cb819b045a0e4e20584fc871b2a3c03a41658eaa243a099c035000200dc48a807d00f601e403b801d0036007c019813302ca249a119c82b0881059648c88c712260cec1b4890706b60d9c486890904660594312870c860f0e6c1a842339226231c5c8833b12320d5c1a989c904aa202403a877b073a1f7c581890a82cb051c0a580750726005a099c919118e244c1b4890706b60d9c4868909172204cc48d85770e521a0c3478455029e0d5c36a827d02dd04ce32b84b91232244c099851f1746143448f8839123a1dec43085af0b06058e3a1892882672d445918751170503c61988ba1121501763bd88390989006637f83288003006406e803700ee00cc00089c113ce238c02e89ab01e224dc0e58131019a005c099899106c2255c1668209175608fc312821d0e2225d2099c1cb08a103c64d588e313ce27041b1899117222cec1b58957059a0d441a983cb04aa2a2a02ec369126e0d6c4c889c111c62e444f3836712ae017409880cd002e095c104816506ad01765c881bf0daa01d4163825502c500061198aaf0032037400e801b003e00cc000802f11b6072c099813911d6143c4778b1d107e1e043f28b0311a6017446b838f05d20c9202ec02f06c2233c166800395ea091a000c033003e006c00e807700f201f406e80191562143c28d852102ba000c0008af914e604c2001c8b70b550006019801f0036007400c8ab10a42146c287807700f201f406e853902620334527815d15ba0d843f48001002e273458e874910720c1c4f1400185be03c403e8079006a017402d8059003a006c00f8033000e000c0008b07106e20e441f87850ef6))) (q (q (ReplayFast.packedGroup 6 0x39c3c04c9b8e460dcc58a4c99864e0cac0cb8c978142042264ac979002a004c44d4c9390ce16b2648c8430f49323e59686c4991b0414645c59b09e531de63b86c89913219c44e4c87818215542614c858e462c52641c5c70c7a17f2640c4230bf531fe3918c7098fb2c544be42b18c32187c15886ae98f71ccc55384e298f3153c2a9844098ef227443385b098eb1a5c1194c738b8e208c44386cb0d9219bc34985fb0c320f7c200841898e31a6439a4c6f8eea204c2034b6181d212843ee87e510861eb45428b6098db16f43094b61985a2d8426147b5904222f2129c1930336152a0a0c0610f2a1f3c3da825302820d22635c5810b0e2b2a629c95b12ce1a1c6294c69894a130a633c75518cb1d0c4df4c638a1a26aa458c015116131862a985b098bf2aac39a4c5d8cee2d7262dc8230f553166070811a98af122c5654c5580161f3c1294c53802600544344c518842313e25f85b0989b19bc3654435881610d2625c0150026263a624c0150026222a46ec01511b914de29b876c988f005400988a28a771d5429d43e787ce1322622c7f11096139a621c4790f321022620c5ff0bfa11ac1fc4c3f81ba08444004c3d832202a40864c3b809e0a0a61cca31040230de4e78a0111e229da352c6a50b9a19b261ac2e904ae082410e81fb0dce0cac19380fb073601d402082cf047d30ce1c78c21859a0f2a5a8c2f11836004a578ca650fd52b8e27a84f70e02103a546c5c90de529ce17882ef089d278e17082e314e9277e0aa8a8a93b7275c610828908da13724ebc46f08d613724eac8e306a510c621884da93a31bac1a949cd85e22b8a07ac2f1095e03d40a880b2938b2cec4e0c075028e0d52477c8ef13530bbc1ab4973827604c4282810c92ab1bc426e493585ba0c3a489c2dd061923be22788e311d70bc41ab461d8c3a1b9c31048e382ae113a46fc9fb04ae096c46ec0131159232e37882ef11730f5c26e48b584aa095c4028074916726bc12b825b1163004c44c418980d60622457c48116a1005e47e8016914f23cc45348a5918e2292451c9011145226e469889a9133236c44c48ad91d62bc2448c8ef1121223647c888c9117232c445488991ee2222442c905110921a6467886890bb238c42e474189021d0222ac8e708a90f6601883d8879b23741e646cd85661b32455c481151922a60178a7288231204208440d89021032207c481081d20164738804881311e4204440788f2101a202c479080910261e88408880f0f44203440587a2101222ac8df08a9005600a84548027004c22a401793b6005a453c9d1002d229648980169147277c00b489b92e6005a44cc9a9002d22464e68016911b275c00b488b926a005a444c9d5002d22164f1801690d3255400b485d9382005a402c9c5002d113e227801687b30f6400b43cd879a005a1edc3db002d1116222801687af0f5c00b43dd87ba005a3ffc8050ffd1f2e40287ca8f4720143d1406190ba0182005c85d00151dc644887708f1b22443c64819915a22123e2c8ad0f891e7e456879e902722b440c4233916608ca3b4c8b30ed11f0645887c0830f204c0c347d190261f42419c8af1065208645788208fa722d43e94797916a1e5a425c8691095209643488248f73226c3dc44619136118214fc89b053d221e44d889890ff226c43f48239136208a3ddc8b90f7514f645c853c8f2722e43c946e5914e1b92427c8a90dc920d645586e49067229437247d391461b92330c88b0cc11eee44386608f73223433047979112198229ec84f0a7912a641a84a888c320cc230429f8fa60a7a0c3c7bb030d1e4e3dc818680c31e5c03047758f260182005c77500151dc63b8800a8d9b1cfc33186cd0d5d2ec60128bb088a30ba42284ba38a4a2e8a2e2c3d50b892d4e31c8712855b1214156418980e20622572c3dd15c92c8e5a98b229527008c5494b5187b22d425f1c65517c52eee2568bba9003143440047df80461f7a56ec68315b91d061ec8740860f0ba41834c1585d20d3a29cc2e50a712e6e3258b9a842f009c10b40ef804a03ba10cc027043112a61e984a887df0f3c1f7458d88f6163201fc023007d00f6011803c881300a420444078052101a202c029080903ce01280f2963711fc60a4a8d87b22c6a1fcc3d707f101260158048893b11fc24e449b88fe126a084c02d02110436016810c820f00b4083410b805a042a539c2a915191ab624286ac845b00bc116459b8906166a25bc3db096d0fee1eb83fa87fb0f5c1fe46ab890a1aaa357c4850d5d1ac624286b08ba70f742e9459f8906167a2cec4830b3910461ec8410881b0f64206440f87b2103a0b3c16714e506562418194956b00b455a4c318d321dea617c20d133930b625080e909c920fe3d087958f2a0182401c00b107e1e721c5c803071530ae05180d68ed31da40054b4184d20a0a3fbc8130fed1fd645c87f48127024c5a0415f859e057a614c5cb03f52a5645c8a94984f095c1a84c2584b207ea3d9c2cf00e91db60a0800b0eda1eca611c705020a0ca2610c46f08e20a2260fc0ff09e92fbe4ca8bee983b0ba460dc25b06a130660208130982f1bac1a847bd8c721c2a3c7c4a314d516262c58589159506f603081bd0f1e22c43de44fb841a180a27ac4f50dd213ea401c80300c11e564488794982b119424e4c138a860d4a608c99b134a) (ReplayFast.packedGroup 6 0x314436486990e62267c1e18a79101a0f94639899c98a3227c44b889d0f0620844338c5102410eee3a9875513161d443a186090e3a0eec6b44cd18ce2335a52fc49319a10eee3a187530eaa262c3a886090e3a35ac2098743134a1d544c58a5f06f60dbc6c7896d0ea61d44304871d0c4a26844cd899511ae23544c689930c0a1a6420783bb0afa30446ac84f509e6265c08286f1064e08443278221133a01d46cc85bd07ca01dc63586110ce221ec5958d2687771a64246837b06fa189446a898d13260eec399871f0e4233445658d991ad933460dd82c119a216ba1ddc8c1117e219c44385af07761b2252fc7430ea61d544c587510c121c7431289a51342266c46b88d5131a264c32386570c9e267c2078991133a1a642de848d1b22297c16082bb1b32366c46088bf10ce21fc44386110d8608443388d9718d60f7c1f285a9132e15346cec4ab09ad366e34c8c710e721c7c6354d99891a16f433a83e3006a2cb42f14a5f9322123434c86c91126227c44a8abb102229bc638873907861b6c2be85a51ab2297a6c9c7211595363e3a187530eaa262c3a886090e3a191c3a1875513161d4c3a886090e3a195c3a889a10e8626944cf86990eaa262c1bc87530c121c74312899b11ae26442078d911b32363c6c94d998d32220c43e87f3117a31c439c86dd0afa0c3c06e84f49b27265c4c8848d1b261a641bc862511aa26344c98a590c220844327899d07ca365c63887390dba1b6c38f857d09ea037418787eb0fde29ec5378823100e297c21085530fd231aa6cbc8bb118222fc5958825110e179c21086c903fa365601982b7047d364e2de8d6c9b23269434c899b133230444378403118222fc425887f09c61b7c3074d8f8e8626945608d5901ba15f439c88c30fe624d26c6c5cd0de5362e2b184d89b131c843994d8790fa22f43994c578926315a304c9a511ae1bec37b86f911561c5438b896d133e266460883790c112a6654c85e68c13266c4d0886f11861fcc460884b1b0a243445f888710fe1a6416e830d0c12138c36f84a10c1e265c3178627132226741fa8bb48c13084420186091322011c21d8247090e0adc3644d8581d22e4c37184e49b07139436d8b149b0310042744a7d878629f449a4d7f94de130a6bec60f110221f442588bd09c635ee36d8d38953f123406081af0aaa2a7a005c00b06d935e61888acd023935de4cb8d758a3a24326b9c5551ae3128426184e31adf29bc4224d6d8c9e26726b5c647133d35a632b89909acf1394648811a9acb1b9c0fb871d0482091428c808f0091358e0d7811a991332243654d6190462192625c9950d021a2c6254d5f8b8e187a571c0dd0afa2b8a6aec6f109b12dde3258b769ab7221c4064d598df2140c55042d785520b5a6abc0c3169e04843d38a6514de0c0c0108b029aab08141814b4f803a007c5a74c2785de309a6a9c2f102960d4a699cb931a6630b216bc1f304c50b2e16b82ca9aa3100c2c1860f0b5e219c4404d4f85ba0de41874ba985d22ea25a7cb4f06053536202881310592fb63d6886702362fb42d64d4b8f3210126a4c87f0fdd351e1fd84d69a8b02ac0864d438dba1cd24e4cbfb064e0ca411589c89a830bac17683d681c7039c0718a769a7f1ccc69ecabf0d8534ee3d788629a73160c3994ca990862aec2718ca90e6534de2648cbf07c22b2a41cc4c51072047269ac5e30dbe1302699c84b0fe134c655f86c895ab2b542d44d2f818e130a666c6f9199934b608184b316d534ae411883c95570e041728c8515562e4a694c4a5098905de0bb81830b590b9e17384a50fa5349e2df85e286ff0b94072837e9a4b20b42e08a749a471c0c2e782290c35347e1728d1e9a430e0439a4d1f87020d2268ec6970e6900661cc80189a3711dc23d85a89a3311dc23e86c2995732ac6778aca9a2f12c437943938e020e4a68ac1f90505344e34a860e86ff0dfc1874cdd9982337433a82329a2319d433885e108821ddc25280b90989343e2be873691bb27ec46e4d0d87be1802685c8b10d0e26ea684c6890d1e3412683c6850d16341650680150026005a681c389070e1e42680c1b10b6131d63658c7509261e4267fc54f0b5933f63a4875b14712b8657089be99f733ec5258757147133ee3a3874514691ff61ed83dd0de5002e00587fc99f311dc23d85ae99ef122c2a985a899eb130c22d84c499e71da43e14cf18eb61d6451a4cef87a60f3c2624ced94021d5c5054ceb99d626fc3a289ba99d71d243ac8a4a99d31a343944ce7834a060c08d4ce58b0603ca29ec4a30a9e160429e4ce38942129440180f299c305e40bd873699771c8c2c38cba98eb1b2c362848b18e9337e39183830d3a1cd266eccc10bd60fac1194cdb8d26186a66cc8331179335e33a882c99ab0dcc63f4cd38e461a6463d4c77835e15542468c7699a332243644ccf891a2a7a666c64d1997143438e4cc98d321cca663c4870b5d33162d78cc38d7a1ce2660c6710b7e179265fc4a30a9e130a65ec6970ce21b1265dc3850e6d32e61f9863f0bf532de55f86c4996b0acc3574cb380660482658c6810e5132be06e832e916326bc4584cad8dea1bec4c44cab804a008c08e4c8d991a13e2654c4010d261862653c81313c61014181860f10fe1f8a652c58701e5328e1bd837d0ee93286595881e993f20f453885e6993b)) (q (ReplayFast.packedGroup 6 0x1d444d0875513161d4c4cd83bb003602bc22e809f06fa161c0d484bd0b5e1b0466b8807078512f642f886b1576204439c86bb0785117600d83bb0e361d4c3aa898b0ea21d0c30489a51342266c245845d182214442868503121a26444cb81b90c6a18bc2a9899d133e16c42e38c4f10d619f44a78811057a0f0a22ec75313361d444d0848b07761d544c5845d19ee16bc4cb81b91ae9117600d83bb0e361d4c3aa898b0ea21d0c30489a51342235c42f8a7b157611744cb85030a32264420686350c5e26744cf85c7097a187a22ec86114de217c55d801b07761c6c3a9875513161d443a18609134a26844cd845d133212840f38cf513221494063890c88bb14344c886350c5e079c4ce899f0db6171c33e8736815f006c1dd871b0ea61d544c587510e8618244d289a1133614bc2c080af111e217c430845d14de266428685031322265c31a862f0a9e128c4ce899f0982171c62583df0bf5223e2d785a90372153c6bb445d894e160439088431576139469c8b1501ba1a641b78379133e25b465486ef065102be2c0848d19ae264442f85250a3224344cb81b919fd027e00d83bb0ea61d544c587510e8618244d289a1133602bc4c885250a1a146448689991822265c0dc84a108ba1a64313809f0e3e170c69c88c31176230440887d31096219c16d8781185a16bc06e896d0d822c24194409f8d3206e446a898d13261d9c119888f14f216bc43588651022221c69387910582027a53cc8d5131a264c66b8c57100e349a22ec9910a32265c28689990942149448681b911aa26344c9845d105a204c2038a79109a210c408885f1a4e315c2d7445d8e3e1a5c69c8c7b11862304203881110ce204c69385af09261dd2057c01b07761c6c3a9875513161d443a18609134a26844cd848d0c6a18bc4ce899f0b8e02bc38f869708ba313c4a782bd0d8e224c55d8d391332144433e890d03722c4a627c68d1ac12c4e1e18d5b0d8d11763378673190608344a740af933e26742e3899b091a104c4d288d5131a264c41687670466204c447845d1822160c2888503081224344cb81b90cfa1e2c635869d0576349c057880c8f1706e424682c100760f0c405880f0f5e20844338121189e106a33ec36f06f225b4112832d09da187a22ec99d0b8e235c46a899308ba1e440dd82c10b5e217c4358a7b1576204425e83c30c3e0dbc1bc840d12da13b4196445d86f61a7415d8739117e02be443809f8d8e0d9c33e401b87761c6c3a9875513161d443a18609134a26844cd88d5131a264c057845d035206e40d981bb121a1494288851d132226644cb848d0942079c5d287750f221e2c589801b013e08ca5d2c37b0d3a0aec698873883cf154c1f08cf7027f2b0c260409f8e42153c2d4885f108614f43c0809f027d006e250848d0e3e1a5c69c88bb118222fc5378825110e079c21084c5003600f222ec8d5131a264c22e848d0926122c4c885250a1a14644868999132e128466b880710be349c2d6854f174a1e6442388bd18a20df466183c298a3314456584070e3e1a5c63d4799932214344cc8519132e149448688d5132629e43c0840701ce1e625d2c4a111aa26344c986991ada230445f88bd109621fc616878112da03740738acb0e3e170c419861105b62e926b6c69910de34e41be871f1595335e24689910a1a266428c89970a4a2434245849311aa26344c98843157629e43c080e718a2101c34c886f1a720dec639c71f1b25314640d88130ef2328c617c69d0e7111762d7885f10c629ec4218abb104211743498699133e12f45dcc8d70c3618742e38401133a29e44c8840d0832140c1f2899694f3143428c8999132e1dee25084e2897b0844112896d06f21dbc186445d8b5e21ac4088d2710ca221c43188210f06217c55d8a7f14be1ce4364837906fa0adc15e896d129e1dec019845d1322149428c890d1772265a22ec6c311aa26344c9842107be11740f384bd132e2674281867113322b2c3908d388ef7091c1248211044a08344cf877b1339079e1ef83e5097a2672057c3bb0e361d4c3aa898b0ea21d0c304857d182214442868503121a26444cb81e707be0f944ce8a79133e171c2fd85ff18961c9c258854b0de602bc0f7898e94f30f944ce83e107be264c4c688d50ea6266c3a889a10e8626943aa898b037229e4639848d097a224c44f8c5114fe204420a8d270c1e170c63544bd8d921b0c15e866f09f6253a0f3c993131a23543a9899b0ea226843a189a50776304428689910a06265c3aa898b0a2224340dc86090e3629e4639848d0b02161c66b81e7104629c444384210d9200cc15b82bd057609244a7879103fa083466e899c83cf12340dc88d5131a264c4068865117e349c2d887750f22154c3e282331b361c7c2e1836f06f225b46b684210066079c3088a7f11261b2436182b7057a19c4617824883cf1eac1088217065a079c06e86e5097a046a6b6c5c3103a208453f88970c221b243618211056e0af43388241185f30bc4a74d6b8832183c6b4ca7f1039335e4c9898d11aa31cc24685870b06267c66b880d10ca16c42a98d27188631ac20c8821112e1b2436182bd0cde19c44a7899d1ac308346414d2786f60aec1e14cd79046221c20c86c90576310a639c48d0b0e160c34c869d0d2e310c635855307c216c46b0841894f312340dc82c10076) (q (ReplayFast.packedGroup 6 0x131a705c6571c1301141244e0798ae1af43dd4e058dfe1c1452685831459380e0c881089c03186c21286229bff034c28d84de9bfb030c01c81209bf720b412787749be70bac640c2290655185630a840e89db171c30f861b09da1b34640840c9bdf167c2dc46cf8c3e1874367873e811f09040478244980f00c419584ed18922b24122824700220b3c10747b3844a191c6f787b3180e0c9c37782eb1be5301e323871d17f2089415986170c3e00c420685251bd62b2230bc2250c8e185c39f8de90d9e091a5fcc2250c8e320c30d8bf9081a1bbc2928ac88f6737bc323871d044a301c006801105da0cac19381971bf6320c30d8c490b8e0914123820f054a1eca6fdc2250ea237e6176832705660cac056873f0de537be1128def161f0bb45874def8c8e1c746fb82251bde091c39286cf044a1cfc6f6861e8e7f1bbc2e683270e7e1aba6fbc2250c8e320c30d84ed0dde0caa6fac5c7041637ce1ec861e9be30f9431a86c9112a29bc5958b109bdf191c38e82251bd237b6276832b1bd70bac1ec4de980560894323861f0dde173c3fe4c49884e10325a2c93b189104fe09f85a88f331bdc3cc4325968a0c926f3c6db0e6535f620185831afa1b6436f8c7a9bcb2844340868b188d1a1e50886870cfe311a310c7010c92102c3104de3893e1b6c687854a9bc30aac15781fa9bbf12d4051854a9bbb131436f85e28bc3178468884a30989376e1b789349987006c4d18cc3121a0cf46dc4dd98aa216042d644a9905a12a438f8a949bab0b6c1814cc386d2262c1b5894f059a006c4d18dd51bb2011c385801b134618943148cc3048d376600d89a31322375e31b870a9bab25b400d89a3066a0da44c58759162e26826e9c48d0b5134962df8d249ba30b4c1648bfb00ea03ec1964dcf81fe1c142828ac09b9b15442c085a893931c0c4e44dcb81f604e26e4c13b031604da6e3c7c50ee9371614a82910c21370e1f284c49b83080453a4dbf8af21a1c3944dbb839e36ea6dec759134136ee0e080749b73006c38789a29b6f01ec03e86ca8e27006c38989a29b6b01f403c85ae9b6705242a54db18f0604726d7c045086d36b6281871c9b5712ac28184d89b531be41238b990091369e0cc81069b4b03a42018da509ce1b8c36f83111a92184a6d2c84d10921fcc43f83110dc2184a6d1c78311852b4e39b8ad30b59368625585030df23564560845d033213646cfc53f0b353666074840317e532de65b87349b2722ec59585e29b23047405c80c50ed1317e30f861904221a4c62f89129b1f034c26f4d838df22e62650c5e3194210626bbca6f098135d637b863d0e393586019819f0261354643f883c9a6303741954d2b8a9a130a66bc37b06fa2b2a661c225133d32d634e869715953276246862f0069320e323862098a30acc1d44c4f9a561082625c825084130c66bf886098231bec2918798979b02740774bb989ee0cac157819b0751299e313869914cd2e1e3138c3096131a645c34acf8c9e1c72561c0dd033e04e2547cd39154e13a253cc3df0bc5264e1fc868b08d21ca246bc5cb18811826567893488bb13e427981990142041a1ddcc710db2183a1dcc6bd18ae1c7c39a40af9086211c42f88bd1989017e3f887ed109622f46c1401b8eaa262c00d83bb00361d544c580af0ea61d544c587430ea2268400d805f133e1824312899313220ee446b840f0e36265452f80ff08b9297e27a84f9179a1bc40cd8c229327195c304c74300be267c00d875113421d544c587530e3a18244c8862f0672243428883b99b220ee4317899b091a269434c89991b22100c6a883b70dbe2a3a304c01b0eaa18244c5498d958616b246ac32706560dbc06e8aa90e7119f6208850d081d017e00d87551316017c4c886450c121c7202fc05f00361d0c4d2875113421d544c58753133623544c68993082612343cc871b14f219f44ce863506722434288851d133230444cb84a1174a079c584861905621a4c32d8a5f15961c842a78ad496131d544c587510e86006c3cc871b082629e437785cd066225b4112861d196a0c9a33ec5c70e361d0c3a887551316187c30c82b10cc619f464185fb0a3a07ac266890d131e1bcc19b82ed12d929e646b840d0a22117233ec5c708921a04115c3f90bf5027e1018b5c80bf006c3a189a50ea226843aa898b0ea6266c02f805906fa161c04f885f10c6210c55d88210e721a644cf86f70cfa08ac3ccc6470e3908ae24689a50b0e262c1be87390d32267c37b86930e3608ac5dc861b0c6a171c4ce422b882626942c3898b06fa1ce434c899f0dee1a4c3cc8999162a1b6c11547998a22243419b822512d908ae0ba88d713321034272861901ba03b4377896d04560ea4194467d933e1bdc4c886450f321c7204fc743134a1d544c5837d02ea006c3a889a10ea6235c04f867d14f21bec37b86f911561c544b6899f066e24346c88991176a011c21d8463093a025409c813b0142043253cc99b035226942c3871d0cae2644447c48d0b5d19f63aa898b0ea6266c0d48743134a161c00d8751134216bc24689910c13149422ec3391219027e3aa898b0ea6266c0d48743134a161c1be87511342189404f87391182212c22e871d0b5e12344c885250a1a14644868999193a265a22ec01b0eaa262c1ddc6fb015f0cc44b6409f8d7216ba00dc743134a) (ReplayFast.packedGroup 6 0x35b420886991a72235445d8221045e08d45378b0307be17fc2f7860288571bec5e18e331b06388c25085830672391432b82df085626dc33e8d6d0d32334c69c88bb117e29bc3e98887160616ec30383df0d8a19bc2fd467d844a171c66d8b6888570b7c37d8bc31c66109c6c18e230942160c19c8e4511b626b446c89a71c42195c209836112a20b1c167807516f220dc58183ed0cfa10ac1768101137208941954b79952a16ec2de8ca9137119f619c89ad11b2269c37d8bc31c66195c2098e451b061c747118583094210ac4dc822517f21a4c5b4442b8942031c34c8d39117622f453787d3160633d465f85bd1cbd109e213801b05d2195c71a8e210df60ce4722867d0482382c110821d00ea22641ce8e0e884f360c71186570df61c7471a8e2117860ce472287510cfa109c1208e0b0492088410e80750856226471382ed02022de272ec04f02dd38de1ef8487006610da712c67d1c15380e0548e029c2338d41938247199b01145fd4ba3999a1bec5d14d6d867226e2666c0f11c6e1d7c70b4ba381e22e8c19c8755136931ee174838f06520c9c1108cc705a601d40c88a8a9747195c71243b78422384a151c339136d03c632b82a3123e147c3af80f1121d0a8e3a18929054624843a88925076e1bec5e1891b17461c8c00d82e91b06247472387b312452e8e49289211746248c11286fb1786246c48c88c70cae360c38e8427123a160c2508b690d26186c5fc861d0dde301c195832702020a9403a4b6991aa31ec3778b6897471bec5e1891b0b7a1a646c1891d094234e472388bb05b61f4a3cdc1e5042d0bce1bd86a30e690a8e151875112490a8e32b8e11121635b43a1892917461bec5e1891b0546333448e84a10e3a160c3cd822512461a6469c88bb118229bc43382f29adb0bac17688a48f37231c46a832b064e1a6427689228547333437d8bc31236195c38e88c70e461c8400d87550ea20ba41518225065613b419342a3924a243c174891d0942160c48888c7118a245c49184110d32235411782350546087472e85ef0c060f7c452879b098204fc41b849309162aec6b6837b10dd17be34685ef05b2025c21b4e5d92321bcc2ff85fd07e61a0445284b500252e8e5d186fb076d2e8e3a18929199a24742c185d51222245c2098bc31236128472e883710be1d543a8890f124a0cc467b890b084e248c34c82f30e461c7c390801b0ece0ba440a88d504420874452879b0986130406583ee8f3715342aa890702961ca4658835705ef1a3413142f38cae1d44492874312521a643aa890f0662333448e85831786246c67b84a10e3a17544628917082634e445d88c110961e043cd854f05ee2e8c1ef82f30fa616ec1b385ff041a242272fc3ef102a1d9c2e1883305c60b843b242f7819602f417b85c50fa51e6e26184c102ee032c05e83ef0f3603ba72ecccd1786246c3a18929123a160c4218abb1c221e0448580dd199a24743aa8751121e24942138c9b1246006c43782e916f1384619887551c21396e233849c986306cc2aa8c309cb32cb42f24e578e46326c1728cd89cab1d4451a4e5380fa2a4a728c74314950ffe23583fe9c9f1a4c30e4e4d8ea2287a725c9b3057a257a723c4a11c8d39263a1896a9c8f160c724869904222352721c9b1057a2572714c9b9057a25925b9c9b7057a258a057ce43015e2dcc15b867d1c51331e6dd83ca8cfb0ce463383390df62f0c71e80c70d66195c71a87550e3a2e6429d8e230b06128421389b90cfa1a647238bab1132392c1b7886f11762304537884b10ce2c743c083df022a331c21b4e4b85da12842c186fb065203743c08845108e29bc45e8c871a7224c43918d530035392634c8e131af621f406e88bd06520dbc4374e478462235417582ed1131109e32b86fb0e3a089412384270c3a37e46f44e458eaa1d444dd474b9c5626fc3a589ba823334c408c4e43815e39063aa8e169c7f0ccc4c44e3d8eaa26c271dc38118fd38e615582629c6f0ccc4bf4e35805600bc1234e33867226c2057c0af12520ef43a6890e815f02bc1dbc3b71215385668187910b0e1cda1e0c5bd0c4e17921dbc7551c6102be1db80af12410ede5b9820d12121d543a8890f057a2492057c6fb1786246c5b987550ea21d4c5cc890f124a247c48e83b707820af42508583015e2424272820901ba2294176832b0422089449186991c2a21ba718c331121d30c661885ac9c5f2eac1164e2d8d1a180a5b9cb730eaa0ef44874e2b8e9a1d745254b7396e638a63aa87511c330ce44dd4b738cae38643aa82b71c1609041248b730e3a10ac5e1802f1c2e388410e8221044a01d470f810105da0ca41b7839d1b06006c7118e278e460ce416f89b1137214ec250886f1c4e22ec2ff85bb0fa5389e19c82df136226dc4dc84a10b7a33646384e258a3e1c72711c339136538761768bfb1c392dce70c8657056e09040178e0b16e628545c48333131208741108bfb110a01d41768e0e96e7195c15b82411c161d345b98e21867226ba5b9ce17044200bc5b980749c2f0ce470b4b73843a2dcc1768e1f867222625b9c21d06722dcc08088989c3b383c03a4e1b866632b270cc3bd0df61d5470bce1112dd35ee2c186991c26220443e884b117a35ec2724e159572384e2de86270c213846199890e9c1f04041944e0d808e0922263c3d3079e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba4419832501ba380c5458a791346288439182df09422de43c04a798796067c0c585ad192e153439484dd0cde29e2419c873148a1a64313810f176e21b4718896915fa28b4166885f0b7a2844480836f17f60e3c4378045134622f411f872305be07f441983c1094219bc51087290a9a15dc2d681af1291333608786990c4e2edc449885f141e23fc4ee82110efe35ec43e811501ce22f42d685af0e661ce42a6871f0e42315c1498bc70d892bf62ea8a1112021c1457e821d0efe21f445e87330e721c8c1b789a305d22a2c5d48c1d18f6308c05485d31a2e05625dbca7f15761dfc39987390e460dbc4d1832505d22a2c1938a8f8e0a380a439ca11120208943248873145a2a3c5fd804505a6091a547c703064a0c9c06e86ef05d2187c30d89a308021a4c3918a8e90e71924381822510e50bee4fa8a111202283c47f85830b0e38145168bb705f62bf44b485e1148a1924439c40b10e6187c16982c91bd1178634c86271c6239d44368871092629fc44b8a670bc2352a17dc211044a291434c8e1310f62cac17d83c0976f160c5168e050b0e16044fa8a11141e277433b86750ce225a447b8441059a21cc5228a6710fa2bf4110821d117a228c5088901141e23fc0818e1d175201dc4d18cdf0ef12bf65088901161e228c0788ccd0b552a261208209114521ce112864910e62bf247bc5830b02353246bc0f10416023c5fd48738dde1b9c11286491c211cfe192867d845e0f2a2f7c6510bf5178633b82b90d890cb61fa82a38ca221ca08cc6411abd00e639f875502320cb401385ef1c4618bc34c8a89067212342098d970b421cac087867d134e26b415189b30b7a389c4d880c707ca178415b8039006a19bc46b883d104629c42108bb70bcd235e7308b0c8073225444b8a6f1656208401c8a688bc3031c3648df1112a225c102820114de178453441198bde18bc34c8a89067212346cb86fb0c9e39cc6d68b0f0eaa26c406388d7056e1b2408c836f01e2387a46bc2410416387a08cc62f0d321bec449889f112a29fc55d878314de1cd439c8c7f0db21b6c00d860f0986131417484150b4a0462196c7551b2e1bec54485ef065a23dc7398b0f0c9e36b42098e1f0416235a47bc3391cd21a6437d802d11b623dc1928ba91c260dbc00d8e7990fa22f463f4e699cf2104c711862f0d320ce424685a10e561d5470989b310f622047138b2b104a26c401c8b66865b17bc3178699151212346cb86fb106e20f453f8abb110e384c30880350b761b64337873506de03c4193832d05da00b4444864f07ae17ea544c5ef0826365c37d8211005e089410e840f0e7e1a643178e730eaa2a2441b8a7f1576184436c87330afa382c70f4a8986721d540878ba31b2e39a439585a10bde104c0178e731c4e38f4063864f0e7e18bc112840f043a0884108848d0df62a2470f82ed0206382c25983290afa06540cd859b0b5e02cc03a83a908a614fc0cf80db06ae05bc027826295131a6442f886514fe221c30880350b761b7c3378a890bf539a619c8e691cf31d544db4e698eaa39a201cc5bd0c6a031c1f28cef1ad61084588802908f200e2734c5ef0c6a365c112802f04220ce424684130b421cac4d388d9135a35b434c8e731c26389c43d8881136229bc5958825018e0f945b38421162200e601c8df9840217826f6c6f1063613f26f4c6ef1cd51cfe7348e731b2e1bec3598647044a37dc38e8df91bda187c6f487250e7d37b637d8dec9ce717bc2098d970d66043c73c8e6f1ce539e619c85ef0eaa26cc7118d6c9cef0dac4a24e758cee38c459680349ce71bec32382250c3e18743778df91593181c5644e718b8e186415884490cc608aa737c031081939b60338049166939ae5fd8c2300e939a63aa8d6c9ccf023c02482449ccb0ba4110839b064d398e43385b11cc315343944e5f90ea219c4474e418b9e0f722f7c10f015e1d542f74e31840619dc1e04e278df636b425585030c9e191c2078d59191a111c29f8d469b2f365c712c333067a261a6cbc10f0eaa20ba1dbc5bd117e365c43f83b69c4718bc34c8d7c9c431ee445f4e178b9e087c30d4dad8df236b2636c62b18d913b600884ec9c1f12bc26e4e0b8966040c27e4df78df637dc38e448f891e06ec2d84cdb829605c25c8c62b0b7a2e42669c48f084132a61f183e914d5313e4d78919066e25e2603c583162a1b6c27148c78656065c193467d8cfa231a5fcc19b09f92e8e7108918905f385c4174b8f845a01245d54b799096213a5b4c3e5091a313c5864a698c6a0f9432f88711bba0bfc5ae482f9c62242a367c4db09b211a41fd467d801a003c70f4607805a00bc19542d98482023c16c45ef867226aa276c2eb171d03c6175882e815f03c405787550e862e22215c26314d102be078833908561bec5e18e3d015e14ea215ce4101e102be07880af0e46006c6c183390db6195c37d82e90eaa388446d871d1c8a109c1b7839d073601d4022842b012e17bc11286cf065613b460345ef9c460ce446d8d6d082221bc21b88bb07be29bc581442b86723894722442785d20ca47018352815f03c472080af01e22e8c3aa86fb178638cc2138e210cae0ce446d8e451b061c743a88e230b061284215801b05d217bc1518e47137208945b483270d260e741cd861d180e01d22f7ce230942160c19c88db0cfa) (ReplayFast.packedGroup 6 0x824181896b0fba1f8c53d8a71126a38c41b78c17134a0dc471589be999b1bd45838ccb01a22214666875f137e0d6c00d8bc10df61bd437586e704ae0d5c0fd8351028e086c1d54ccd995a1bd437c8a2f160e332c069892901d2270452082dd01a222144fb80af016a1bac3738a390eaa26fc0dc860902360dc43d287a7003629ec53283110606084410181fb04ae25aa665c6f513ee146466549c1999a343458386f50df6034c0688929110a38fc10589c09a1b2c1c37a86e714963334068888504162dda666c71719972c1c3748bbe960f1bd4583894a8613195c023813b0612025421d4c2b81d2358a5f5c48d0c5e1062583c36918cd059e0c9816694f30194020810d027127461f482050bcd2706087864f0dce1bd437c8a2f0dee291c6568b5f13ee18bc439cda50422399a370ca15002a004c44246bf93de388c513408f8d7e381a045c7550116262416e8905142a031c08780af0cae26fc0dc836906b60d9c4a5801b12d6360c51780e916c218245ac830306de1e943d381fd14f629bc1888c0904221534120808f0e520b1c13c89c08117022c00d8755160d022e3aa86fb0cae26fc0458ccb145d022e0dc8657021e02bc06382e90df621cc1128a471cca241450a841309c21284208808b108220f4408878314e2046c09080dd01ce0ca41b7839d00ea01dc37088d78ea2292a370c0330372284c1e18367056e0aec4b58249152608340fe8d57003e290437086270bcd022e732810f120a28542d084a1018e12e432b8c871606130c4a583df0a9a1ca43a8808b008a2cf403a408b886e119c24e808b012a05bc615817290e739944828a15118e0cac5db832700ea03744df836f008a06e45ac82470f5e0adc40583c2906328842558a2c8a5316f431585e4881b066c2a2859a86370e441ab81ed04c50bee2c18d3282af0de453e411782ae0bc4008845313aa38e41ab41159b2e00e419c833d137a045c4d1838f05d2045438280f105ef0ca408188a2822b365c01c833d022e268c1748339137a0e3c17d8a3f120216843598a2d081a160c4398a4508220c6c42288611176332436d84e501ba04541a88b39166e16b42a68cb105ee1ca218dc651145a0e3c0878a6f11ae29e410588a3063620c437389d10bde14a472d843293a3082c45188310dce19441c780371cb610dc11883251c06274218dc2d3008a10dc04a83ca822f00e419e8d9705f628fc19c89bd0e460c6c08b840d10e6291466488bb14de235c19e842494f30f7c1fa8beb1441235e3288a2d1202043c30a88d709da20c445148d78dce2d7c2ff8a2107be2faa418c90114222fec41882211c3920c668b8326881b28b448089f5081a388c5228821844a1c0c08c411786361c8c01c833d1b2e0bec51f8339137a1c144188a4510421a6466482110442087446088bf104a219c43f8887084a235c4fa848d0c5e223c01a8611022e19bc2dd8d0d0841235e3828a111202194430a8e1d114518561698e08863700e419e8d9705f628fc18d8425841a108e1b08968863700e46cb833d067226f417d8a3f1c0a160c5168831104208842be8a111202185473586ef0de237b418d84f7081e108c21285fe8c2b365c01c833d0afa38142c18a2d05f628fc19c89bd05a620c4410821d14f2092432889010c2a235a53cc901008a103c46bce0b114520865088901104203c41058bfb05a608fc042836112d220ce346828c9063284448082250c82235c410cb0f11450bee19e8339137a0bec209848d0c6a20842be85831c0a28b44188225176e268c1b08969059a38142c18a2d0826123431a857d106208945878a1112021acc3958a791a7a268c39182df11460bac07885cf041216ac1b78bfb072a07ec0198085011a092c12c86af0c46100420f881d0fea0d2409e8363051a2524393816e9063175448086b3148a103c32c8e751c1625a41668a89043a228a410c2fb0c6a123420985d5067a1acc41088bf10fe221c4188a450cb21a647118e750efe1b245168969056e1c145878a8890630cf431a88c1104a1234433888f022e10841f28a2107be06bc4a4841312021684087883101a2228c38182eb09da173c25586f2904320cc17d8635091a0cf45088901067226f466689691a7a268c39182df1992291411287031abe0dbc5fd83190e7232143498a2d161e228c2e782090b56188c0fd8033010a0234200824b083e207441087f510c60d242d48363027a15340b789489abf34f44d18723199235365228703044a0c9c0788d169a97031c6e14d3d871e0ba454583510152095c4514ccd85f618d4246833d067226f473a8a45044a1c0c1b089a3176f0e3c174832690670bec19e8339137a043c4194afd9a7a1ce2419c833145a1c145d489a30e4629e41088225148a1a646c38e1294f31c14587832b05d6228a419c90109c2388c52282250e0613b46a542fb867a240419c89bd021e27d417d8873148a1a643138bb710da38c44b48afd145a333441984ed14f2352e1958d1785da228a53cc10f10e6291434c8627176e21b4718896915fa380c419885f145a16f454589a30e460b7c69c88bb0fa6127c2508a21021e380c5228e3112d22a2c4d1890109da0b3431385bd0baa284453c8bfb06321bcc2e986650cd60a240278b7986c62522419c10f10e6291434c8627176e217c4368e3112d22bf451682cd0b7a)) (q (ReplayFast.packedGroup 6 0xd9c4b14e29875e2c9431386991c520af4721895716ce21c444b8961091a00d2714c6270d8a22545958c8f12ba2d9c4ab4b2592ca38a450e8a3313e2080c5ae8635091a2c92713c6bf1b0e386e34c8e1b12c2387615e8c8e9c371a6470e8c8f1c36257a70ec3af057a392c70dce2312ad1afe51d86bf146138460af82ef002a053c2b383570e5207cc12e8e0b957a1a425e0ca1502be2f0250ac7431429361e1b3896497831d0c5e04c8f8cee38c43138c8e957b082c32782d88d4f082c55e45418916366a275c6b30d4e1bdc2e7821f0c8e187c30d8c8d05de004445786f31b8613ac3a18ac9055a15024e2c8c71cca01d238ccb5d0c6a21c444b848d0d851a9e37b85cf043e191c30f82ef0e9a1c7435384eb0de51a9e2e7821f0c3e186c64682ef001e39bc38c8d8717561c940f682d3138915062e782ef0e5215042bc801504c226a433686a706a2051c1d54e098302046a6bccd790781381e1148326968f22ec39a476b8ed605ca0afc257168e0bbc0af814706ad381615386ae886b143421a4df98df62b5a6fbc7650f0d2f3606389269007200c5e64b47968e309a5f3c21f17c9057e007815f17cd37d616e8b92968f095c0078b4705de0144027801516762c7c2e889a9032611441d58de105660a043364df1936a26ec4d589bf1c4626e26f6c00f168e15dc3948de98d1e1a0c00a4c7d98fa25fa6edc3f10aea135a6e1c5110a4a39ba6d6c16d02e2021c02a4da587020c325a3c14f14e62d1a6ccc51914a5365e0638d551bf20c0a05cc0b918d11ad639085810e661ad42d44d87843e19240fd82410c360b2433486ae9af31a646474d65912e1b126afc2611351354602a814902dd34f60a7816e9a6f0b541e54d33855e08fa689c737053a1cca12fc39104be0d42686ca6f173d34260a783529a0f199c1a84cfd8f2a1e840794ce3918e0c9c0fd82ab07512f9617785cf04122f92566c11f159a0c4a666c08d048532e63f98876996b053c0b845fb829e152a23bc6ed0bf50ee623b83b8995b1bdc73848f787a223da624c3d3189130d60078c349953191c6fb4117801a045a3d9c7030f65323624084850c39023e23b808e898f131c69b4c8383e235925b4c3cf1951264e31a8b6887fb264c1fe4c6b88fa32d262bc47718ad1826199860894fb0cc453e40e3804a038a5a7c0cb169d162623d858898cf11ec63548f788f623da629c00d1c3931260128ce2988f1c146464b3f8c0e2cfa621c6411be913b600784ec9613189c58448cb85e2232a5b3c62b16cd2f2e087882e96cb1c145b24b0f8dee320a29ec7210a792b862e38cb895bf00a462149d59072314a0c4c0650311268e37d8e0491af1c1458748ab8e0a382a41cc6831a111e163408d068e9733f457047419422311a07ac0cf01e91c660188c48882300c43a0440f806222aa1a3c03108210cde018840e8613006c4d14185894612943bb881b08821014689408b8dea1c645118309018e0c2470d86f5030a26fc045871914461be45178309195a0b741818b610ebe28e20c2ccad06120cdc04586f50e32288c37c8a2f01d2128437b8a4714260b7406383030fba1f9453d88430f5a0c446168d9902360474673821500f22d3c549408b86121bd438c8a230df228bc37b8a47195a022c509874b0cae193c5e589f681170c2437a87191446031c656833305ba07f437c8a2f01d2241445586f7148e284c373874b07be00842ff8a4104060f944b589f7030a35e401984390a3e022c51c41858dea1bdc52386e70bfe29042de83090e32288c0638cad06660b7437c8a2f01d212841088215048a00cc08e87a5152a1e1418486f50e32288c06386f9145e24145098cad0dd60dbc0c28c090a9a0d1c00d83510e521a0c12b868f13aa1b820c2c0c7066603a441b884110861e0c616811b030a04723a5c0c706660b7407484a110722c0c00e8837108229ec421878317260c446168d99023608540c2c18500f22a4a184c6f512521c6448288ab0df21bec38a8adf13ee2dbc2d08bb50a4a011c21d84630612235c359849d012a29e2184c525008e10ec50a8b2306121acc5cd8bc10e950c265da8463008e149424e8309012a028409c4adf8e2a1bd438c8413199a2904633820d15bd333637a86f9145e1c6451189290dee291c38b84e707ca100c25087510ea6292c51c8beb103e29bc18084c49997354426244e7880612842de862b07ca179c43688751086209454284e7083a131406e8033016a04da633c6e71881305e54a886c960f21b42f349c185fe179a439c25b06ad1c6637489c11996104c686871903fa21cc65686f50df228bc58389c11996104c666892901d21bec05a80d11c7e221416e830303da1f7460b8a7b1bb51c6643986f5160e27046658413199a24a437b8a47148218ac37c8a2f195a1bec37586e70e32034471f88851b4a08440fd825715bf25ac1b38c6690e732b437a86f9145e2c1c4e08ccb0826333449486f7148e290431586fb134a2b7c71f8da504221c5473347198dea2c1c4e08ccb0826333449486f7148e290431586f9145e32b437d86e90d9e1c6471f887295bf1bd458389c11996104c3748adf110a0344686c7170d9d2b7e37a820915bd3336374851d01a61b3a665c6f51382290458386f9145e1bdc5238cad13ee332c05a80d301a224a4057888505ba03a466681fd03da) (q (ReplayFast.packedGroup 6 0xcc4bc80e906f2047c6d1886e876f1d544d7844b142a00e471189e7020e24640dc80af0d32160c4e188e508ea12841db848310de113446188c1117e19bc408884b10ce21fc1e18d2709ca16bc2d680830d82039c2a7877518ae1f1438f85c30f721e6c3084483889628543aa89af0072388c4f3810712320edc4bc86fb094206e4057858306de0dcc4ca82e9065203740638d66889b112c50a8755135e00e471189e7020e24640dc858310de23044338e610b590ede2c18379185a2a9c43741078cae149438a4039942a112c3aa89af0e5612040398071090627fc6ac86f913f600e459285111b060eac567871d09ea279c3a98a070c4a191c07c8a0307ca28242468699076e33544ca80690cee256c613880480d32d9c59686c28073120424189ff1ab227ec37c8755142a121401c8069195228246c189e7020e10fe3a98a02820f112c31786990cde24644d7848d0d8622545958b67140e2e8c346844c80d300e433789190902120c4ff8d5913f61be450a844b0eaa26bc4e188e508ea25e4627837900d214344f38509140606e42468acd0d3218bc3618afd1626224c44e858705820aec55d88670ef2366c2d8843f18f101a62408483141900e64ff87531406246450a844b0eaa26bc6c189e7159a181434c862f00d200e422587531406360c4f3848d123206e437c8a15089a041c15b86c91cc62272226c44b091a06e4039844d12b60af40ab836f06e603c44ca826309d70ba41a8410789061204455835b09d62652034c44b0ea6280c6c189e7091a24643aa89af03722854039806912f2313c1bc8107116a1c6c0ab82b7171e36a20abc8e70785041e3aa8c4f12f2360c48c89af0ea6280c0dc86f9142a1204039807100d2120c27e84f301ba041c38d8011009208b412382b702ad2b36225848d1232120424189ff1ab227ec3aa89af03721be450a848514121a9c5e78b0f0c8e281c4bc8c4f042218641f2863506f21bb427e80dd06262b343f787f114f600ec4118867100e10644478d270b0e2b7a680cb2b1c61333e4bc8a150bc226ba666c67518cd2f1e2bb8bc688af192422b4b018e0a0ba45804c8d89263402641c4a10192130a60fc40309c52f3e112864719190c6e18d8352951f0c9c54783249783072c1e54b318db63322592c4810906144460f4a0d916a13ca4d4c6cb14d2225a45ac48100e2120c45a48e79ab61b22353c63d0d4d22d627a84b3020d17de06e84e8889717dc506865308951b5e07b832a8bef17dc225c44b141a11fc24286d70eb20b4466689ae8e2f1c1458045f795ea2842214c4dd09b217dc21483fa89d7239c0388069100a22d4104828485cb0b946d2444b889620e4506895b0eb213aa38ac04716611bd619e870e8d4f120424286f717e1178619882dd06f20c322a0c72b075513ae1b389ae88cf0cd44bc4457844a32321ffc6c5011e1b0a0f9c4eb07fe1c5c3aa8c65001e1d544d389ad11b2057c4a889b90ea626d40f982ef0d661a6422b821d1cca27140788abd00ee0dbc4db86271c62323c73a886d0572150222bc75513721a643a989b5134e26b446c815f12a21acc4b7846709c21a9c70884570af21ca434589b70c4e38c46478e7510da0afc15c848d157617841c48d9a8d4f26e434c872b134e26b446c82ef0d66174413089a906a2051c1b78c83075619b41478de10cde1a040fe89b70782189c647886d1cea0afc2a0cabb0a81119e3aa896f0e5626e40af81f30ea60bbc3598011068e26cc6f884671c22114c2e886f3178612da233c6570d3225442bc87290d1611ac23389b708662ed421b8e31191e146448780af006621dc72180c701d236c20f9c75305de1acc37386e90df6022c37a86f90e2e057c3aa89b5137225444d981f306de21bc45d8b2b1c6226dc10586a71bc21a2c34083ab0e2a22c238bc755135d0ffe27583af17821cac22186fb07fe01c40398e0a87ff110c37d86e90dce1cac1d782ef0d6607cc1ff820b0d4e378434586810756005438ac19b081f159c2fd41f382be0bbc1a881ed03e6097438a82d887ff057c221840f0df21bec37486e70e560ebc3a982ef0d660dbc66787290cde1c5438b83ff09ae11ac34882611352051c5e743ff8cde0ebc35983ff0d7e386c59243ff87fe10cc59180911cb5333e359872b19060dbc0af84430df21bec37383af0ea60bbc2bc8567002a09844d4866d028e19bc5e7c3ab1bc207f47158d87075e1a641e0862710da21c455d88970e721b1415e8e4b0b062582221c72b075e1d4c17786b308861ca42a685770af21a9c5e78e110ba209843368c8306a12f3e39583af05de01c40398a09140627ec5038e0b043a2f3a353c5cb0d4d2f3e72389ff1bf2360c48c89e70372031c66744438ea62f3c5048753140601cc038872b075e110c705c3ab184e33361b3895a88871acc221844d199a1204039848305de087470582570d1a07ec50386ed1c4e27fc7118e4713ce2f0c4fd4e2789e637e46c1871b1ccd382e10e8e0a999b082c104869099070acc3584bcf8d660ebc5e78e110d020bbc2e886f308a619bc0af8e26979f057c17784470af21d4c394866f0d1611cc23584671c4e1bcc0fb81f103f20d441ab8147179e135c38d851d19052f3e1d78e29001e004432b8bcf01ae05cc0ee80931999389e0088e271786360c25b4e279c4e12ac714ce291c57) (ReplayFast.packedGroup 6 0x1d2770c56702d93b7e2c187809907155464140739366160c112870310862aec77086db0e461394039898a9dbb375c4db46178c2e3b7c4da89bf044a1c0c77189b31dba262c16f87231dc222ec460884b0e16189408c851b136212843bd87d3080216ec30f4edd8c2e08943848edc9dc7089407f88d71be6226208cc9ab1cde18dc08c89b697cb0894381836906ce3984495807117ca03dc4454ee18b0608943818b150e660dbc34983270dde104276fcaf70c2d3b7638182e900e2181c463812d1d121d8a76dc5c7136d1dee2c1877a98df11e46374ed98d1e1ca2603cabb10860f4460389ca9daf00940148bf311d93b5617180ee9da7158c2b984cb1b1a1bcc22a801500260f72768c7291d9f1a243b14ebf81a63afa766c59b09f937ce3818df2990b1c0c17480710c0e08a43fe41a9835216b2640c583190a2a9c3c046178c2e24044de8c810a0a146c73787631d97089438186430c3e1bbc19588c7025a3a22640c617149a28dc64089491d962b642c18ebc9d97185c11287031d96149a5c5c65f1715320630b82250e063204765c0ff1d0d320630b8a21146e24041128527008e19241238ecb1d1203ec0df8c8102613b2e30b8a2d094229342c18901044a1c0c702840109c6211c45e8c9b06120ba401c80711d86235404481270d2605cc20885cd1cad381630f861d0b9a381230bc2250e06370c32386169d9327ac65689369d8f289c4a18cad8b063aea31ec63d19593b1630384509d8704ac75b4ec1819a224275fc0cd11593af65108ebb894230c2343c57705d21d8c59087290b3a1a1c75cc4ad0bf5320638180cd1a2e32044514eb783922832455c4b3020602cc0ca88aa94070bb42598103140602ca742c5cf1d09368e0088da29d6b0d6c4cf4eb3829602ca758c3d91b9d30c60648c309d5f0d6c4cc4ead86b6243274bc0151d2d270e22a89c29d57089408c8deb06553aa61128b3e9d4f089459f82469d4b011c3674e079a2e381c4514ea3844a0c92750c1d3038a01d274fc0ff17513a7672b89489d37082c4514b7b841a2dea74cc50516853a5e00988a49d2b04d409d80fd008201d2749c1c900e91a9612d86a49d230724747c1311d1b03344514e8b816a19dc5944e8985962982743cd1706551aa6354841096930b3c5a488a29b1f15dc6c74e858452187a1d3c607074e28425c2c21d1709076e03381da8087010c0e4813a9d0703fc52f8ba11d03191c32b83369cff0d6c00d4e7d80f6319a30bc61f0c3a1bbc195832701ee0acc30b4e4f842210047274e7b920a26fc1b4836706b6252c4b589a501a615dc739cbdf08a1186e34785790e510bde68b82f68823188c208861a9ce303444514e6b8d061d02730ce61125f0da41ad892e9cd30d6c4c74e679362398e1ad89969cc3262c1b189309caf159c2bc874096772cec0178bb69c970dac4b24e438d02180271fc6ef044a37ac30f4e398692092c1414e2b8b8e382c3794e298ae63782708ce11147a18dc4f94e27873e0ba41974e118c7218cc4f74e0b844a37ac08c4df9844201d26f6c16d02e2062c04381dc9bb712ac2808dda9bd70bb46f544ff89fe37446ce4de9802600544484de1802600544534dd187ee11546ddc013002a0f5a6d8c013002a22326d4c36b1291369e2e586f29b4b1d2452647b785d21eda6d1c2291591356e67489509a2f0bac68b4d0b937619fc6854ccf86d2112c2404cc7805a00c427c4c7b805a31ea42bc76910ae163263dc02f0649314e50c8d4b1461313e108836f06492dbe3a18b6e986b15cc4584c138cb6315a5fdcda709e52f3e1fa84771b3127162bb872909ae1a3c1fd46a789561a9a01cc03913892cbe01c8b2e974700e46f4415f8072057a5c7c0391bd92d4601c8cc6967f00e46e84b3b807231ea596c03918a52c9601c8e6a94bf00e452f4b1f807236ea4e4c03913910b2e01c82ca802700e40094afb80722d42566c0391869005601c8014952f00e45fd40938072024a1d3c039074d285601c8b1e942300e457d4a0d80722cfa504c039152d1b5601c86d488a300e42284a0780722cea03ac03900e9070e01c81c29407065427b49ff8072304c00984550ff927ee1b0830893cf0d8c18449c380722d443fe49af98862ac24cac0c706722d624bcc36f0e71256e5448968916b190445a4507844a19242838d2d0816187c2e788a292771acc3b149198ac615cc3a048e786b60c22472c6711595120e1ad8482916b310c73348058ea2290a3cdc755137102460488097048d1c561b4892c8d4f14045294485896217ea241c2e9061112061b38ce912d111fe1b4893e88cf0da44a244598ea2251a22bc97b0aee24b2226c95d19d2286a225ca210aee252221fc5ad08b216ba1dbc5770ac615cc5a2410792d22924344872880e70374038c2e9065500e6225803914221c3c3858bff0c7228244f3845708cd00e621f8039142a112c3aa89af0e5612040398071090a160c1db8a090d4e2f3c58786f70c8e186450389790756087c2dd844d1232041c23a89e713f612341f284a1027e395c2aa89951276354c402444d876e28245e78979007203a422644758c8e1bdc562444d8eaa26bc50a83b714122f3c4bc83790902121458782110072333c02fc58300bd0ede01c8755135e2854225848108fe388c4f38657020e246405781b9076e27ec28c843b1742)))) (q (q (ReplayFast.packedGroup 6 0x1c1407f84ab055e2ee419441f785d21c1407f84ab00e2181c3fe81f70de52e6e38280ff026e04d40468a0c8dcb020c2d746178b0233fa157c6f11bd62d92122cab90e7106fe30b81bf147226fc52382af145e1b944df86fb06d2252c1228127019a2c2c44242458a4a27dc201851d14462e6c06e812d17e621144248b2b104621fc6658d69148216f431583e51722179c10882449ad303dc5c288849997193c3298a4114960f945f54b9b8df62c2c29289f70806147451189051dda2e6c019888505da0cac1088221046208e403a814501661bb46208a410c560f945c88d6908392e6e37d8b0b02623adc455c2ed11091b960df85c3937e2bdc5264489841208fc16382cf00e9110e10e8209159a08fc16383a8855f143c19b80ff06d2252c777870501fe2c2c45582ae837f06fc37d84430c2e28cc4da848916162e6c0df84430c2e28cc4da84890dca18a2248c4a107ca332c584405d8942193c6188a3110f60f9402e44898a22289429289ed0806147450c88f311e2273c06e80f701f604b45f98849108e21fc44388bd18623b0c15b82cb146a18bc34c860f0d921b642e1849109120bcc2c48cc89d872eac4534c318c9e194c5188b0914691b960df851d088628642888a25094214944f688f30c2e28cc37d8eed18620bb4761832b065204c41088221047208c403a839d028a266c059872305be1bb46208a310b7a1b945c84c31837e1bec5858443114d1b9643f86e4888706fc28e85250df6144430b8443024e2c2c61889b9136626ac4d885831df2100c6b98930986314742888ee9143a28a4250858318622514066888c9dd3147429287091dea3ba477cc0cd1dfd3bd628e85110e123b047744443837e149428886171dea00b407b80fb025a110c4d98df10ca60b2c5d58898888706fc30b84431df53bde3298ef91d93160c2508ec91862388c4a344439dea03dc06e81bf0a3a1bec28887090c2e3bdc50e8a290942160c2728847117a326c18487511486110c4464ef79dea04b407d80f7005a06fc28e85251dee3bf44f48e23143e194c1658bab11593bf607b85250df63bf40788eff90ba388c3a880169dfb03ec01686fb0e1203742c18781108e22f464d83091cca01d4096836f063a21bc38d824705960b3c1b389669def04b407d80f70a4a1bec288871b157a03c44484abd805a0c7412382a5059601d41678483157a224277ac1bf0a4a144430b8ef5137226cc4d58e231c8935ce0648d729deb06fc30b8ef51dee3bee28e87091dd13be64f48e23143d2e2e2aa8b8b16953ba61b48ee912793bde37d82ed06520cac110800d1dda01d41ce8e7e9deb06fc37d8b0b0a3a144477a8cad912222b4656888a83b706340ed83a89d8f3b1c50d4ef5837e1bec58582af855e39a2773cc9b08062304425877a9dcb388c00b4df98d7e28f2241ca271c3628aa157ceed05d230546fc839d0c0e01d20dfc483136a185c0df80f7136a335c4da836712c22b3445341bf855e06fc1ad899b17362b3471ac36712c106fe4798e35008e04c41ad899b182a18a477681be9c6b149c71a8628989f2aec6274e3591e638d466bc35b13350abe382850f16160cdc1578b9b8c521b4606688a6855f0d6c4cd82e9055e18a61b489408907120c30b89b90da203dc09689bd0e16189431489b7170a2262368c483137a185c4dc8cd712623b945cd86d0989f210c53f84e30db61b7c39b8c4f0c252e6e4de84b90a4e011c3858bff0c5226ec4db8b9b0f61335e24189bd0c2e26e466b86d19362146c3684cd7890626f430b89b909723b942938b81808e1c2c5ff86250c5226ec4db8b8519ae08845c04cd791b622640668cd69dcb185c4dc850f0da33bc44d541bf837e01d2241c61709062bdc5228a2115de14144fa8ee50806160c36880dd09d2211c45e8c9b06120da477389489c6b034c7768c151bf20e7403a46d194421b441b48eea8da31b444734df99dda2cf46fc46d181a63bb436848b986d224f2369c3db11711b462bb8c15167a1ca43b180750da61b4471a4eed808207240984cd7826206fc74948ab85da22aa241c6171dda120c06e802d01ee03ec57b8a4515b2160c3c08843108e217c45e8c9b06120ba466b807507360d4412e88a299af160c47f89dd141e01dc75e8a4910de332467b8cd69d7b011c32a82cb1756228a122c1fd0489335e38f872119ad120e77680470972185c2418af7148a2b644d184a11d7a252477a8131019a228c4738b37043a240460a839d00ea2f8c3b14ef59202011c0e481bf1bf201d418f8093182a091c18486510e460b7c64d8a3f117616f43e94ef38a9a3b42747c36712bd120e776804709722bdc56c85831d7a2524241832b1d8608747474df998f637e41924d0f893e1b6c68784fc9ddb185c7768ee90c2e3bb42338ef106d224da778c6310e153bb625c852701fe0cdc7768eef819a3bbc382860706520cac10e83db089e39a427e839d0b353bb625c8527066e3bb25fccaf714890abe07f87050c0e0ca41958ec311560874157813100820f6c5fc80749ddb3bb41768eef85d60ba47344eed81fe1c14303832906563b0c455821d055e04c40208e69167a01d25a3c7d3168d3bae4a4851d12793ba61b48949128a1444292893f1d92388c22c4ee78d0e149a772ca2d0a3a285a771c3b50b591a1639486850ec5303e006814b181e) (ReplayFast.packedGroup 6 0x1bec56789b713723bbc4d584e703fa080c0ed895080bb06fc08c87990df63bec56783050366273c4788a3114660abc512805d0066010402389ed013a28645628653047230c451a887d117a33544cd82e900710276201862b021e12841f284e7083a0804102881d103e210c5378bf309c613140c1809d100501760df81190f3206cc1578a250df62b3c5188a3300ba2b145e1865313da28d46188e1b10fa22f466a899b159a229c07b8afe80bb1bec50c805d172e27b202ec799055e289437d8a330e3a017405a8ac3019225020edc65316e906ce08c86fb1df606fc567834f0082011c19b8ec303662b143298239047a076c07b80fb024a01d43678e650dda1bc467183da83b72c2c19582ed0f6906ce0df8119069e011c19b8ec30082076c37d8efb159e3b1c24180dd01ee03ec656807501e239943a8836f00361c740d98ef719022872241c6fb161632b4176832b04721c721a7c1db02321bec77d81bf159e17c45628bc3069e194c6fc8aa901ba03dc07d848308ce2af47118d7b1c3621741088488957b0da44a344839452120c448821d09112aa609b8b0b019e1ed6448885d1dca22322f8c1190df606fc56782af068e17c432b8b228be3046437d81bf159e076c1578ec70ea21c742f881b3927e285c4f58a2b03662e2a2f8c5831dee287475d8944855f1bec74141db823206fc55480330082011c157804700821bec77d8acf158a034c0ed86cf047208f407b86ed0de20f6c01c8ce2855f06fc15781190df63bec5678abd01ba03ec03a8e6500360dcc3a8871d1bf218942f88a29142e27ac51583e5091a33543da8420957b1bec5858abd026a28341768ba1111a224442e86531dc92af60668ec11df22232554c1bf1d5e0abc08c86fb1df62b3c55e8ac51786034c0ed86531b9204ec06e81c9160e01d424f82211cca2ccc00d85831552326a55ec1bf02321bec5cb81bf02321bec77d82af160a03ec06e8eaf159e2d6c03a81c902762af45c0888d043a03c459883a903e6290a5c0cef9043a122459883671ad12d6e37d82211cca006c1b98b31166617c62c18c9b1902230450e884b0be12cce514848309122242598c6531d252af607d86fb14523b0410e80f109122af43298482960b3abc1a386fb026e2c2c760888d07ae2ed477c4ac391e6372409d81c906b601d4732899a94bf2cc4272434f8e0a03fc5cd8b0b019e3ac208cc119136a2bdc51b42af8e0a36fa0edc0d3026a3bb450686f11a82136a0a1cb0507b104660df8143137a236c0ed8703044a38744d985830e160464023834f12622b0c4d88b5b01ee0aba1a7c70311b6297c75782af81f61a1c7448b3283b706fc4dc81db068e26cc2c18ef11356011c1578931158626c421e834e9587155464188370cbe210c4318781158616b25adc04716162c1444c42af9de226ac02388db055e2d6c07d83230e162ffc3128e9313752d6e7788b8113550abe46d82af069d297e7578b0b1131076e4dc81bf0e0a2e6c52f8dbf066e1c140df81db069f2d6c4db414382862f941a74687844a1c0c3208c4316e1050e0df834f0e063bec70e822502ba2bdc7438a2d01ba03dc07d8e411442112c0698b070d0e050c378841118a20c9a720c583044a1c0c25084e5108e22f464d830905d223543498e4108213876112870301fe297c46b8efe9b7f2e6c0668f00977f1a6470e434f869e3bf25bbc047087b0fd43288438869f10f438286e9037e2c1c5df8dbf15ee29145168a210b7a12845bb8901008e1bac590834f06461d8c32a8e938596091a6dfc705037e2bdc52289f5145a28844d1862b08060f9427384a10bee080c41b89691de613025dfc43d0e0a0d1c0df8bbf008e3abc57b8cff920228fc3288439170a0f5a5dfc1bf087a1ba458387050dce2bdc5228a3f13ea28b47118a490d0a1c9c3258dbf04552c1e0698bbe8be31e04274840313d10d3e3758b2102720d3c749443d887a17c45fc846706762bca2f8c5f1008e10f477d81bf1d5e3c0458380d319fe010c6e480751cca2eba583c0471d5e2bdc5228a2d144216f42508b0716ef0c2439182df19b2326a583c2e91c8e2c8475e8a488be33bf421e81bf066e297c77d85f1037e363c1ef8cff15ee29144fa8a2d12d216f431584030b06080c2fb8b068be32bdc52289f5145a28847738e2309ce0ba47328a4903fa080c59082cb12d201d43448a90887b2ddc77e42af808e19445c2843b08722d546a080f70272025450641db808e03fc09c8efb055e076c21e8b0503ed0abe07f82af065110f6328804701fe04e41748b01141a024c04a8249087a03642f880a70de53bf657b8bf986d225225bbcefb037e2ddc77e8bf89e0303fc52f8eff96160f6277ec0471d5e19445c28b549df700b4017806b00da31ec03883a89d5f03dc066813696ef2ddc5fccaf7147d2dde0df8763066e297c77d8bf901a615dc26c81430de212bc5bb860704161ff25fccbf91d5e2bdc773c9f514423b9c1844d699ad2259277dc64b05d239943038b2100ea0b2c02081c9175604e407b87fc989f172433645f7908617dc6274ef5895a351a777c3371be23b0c4d94ee9928a251c71189369d9f388c50b4ec38df6297e07f8a5e9d6f0ba40af86070ff935a64af89571c46259a61ac563186933fe7678aac83030604272440d881a0d4a5cdc70501fe297c6f58b9a9773)) (q (ReplayFast.packedGroup 6 0xf601e847d00ba26c445c89b1195a39fc72681f3055e22b204ac9b300ff360c4d5403d807a025423e805d0ea21e6403f89b3068e37c40238657176a10ec2318091893a019c04b8e2f012101fe04a847d0ea226ec3cc89b90d3223644d3896d0df2360c38e8acf135618944db848d00d216f473a86710cea254403f89310aaa03245a58993106e20f432f8a7f110e218c52c86c91cfa374a03fc7510f3226e437c8acf136e16f438e86251b0626ac5f289bb05ba23644d389ad079a262c44c87230702077c63888bb16560b9c3c7403d812a11f44b682dd134e26b402e810f0a2214946e189b31356160c2508751137637c424686470dee0d3c4db83e5027e1534394866f007a0e044c5807f0aaa254449882af17ce226203fc2030e323174349872f10da18642dd8a94807b160c24684a107ca04fc2a7863503ce2bf434986970c32120c11985bb14d21e2459485e310c6225c0658875111e1b2c412807f007a1082075c9371b0624fa04ac36912da11f402e81bb08fa1d443cc896d036602540758e7e812b0d1c1988379127e25145988ec901ba011c32b8bb5027210ec04a8463093903ae23e87510f320d1c4b6805d01d6011c32b8bb50876118c618849c81d70d9c20e8e6f06621d441bc848f0fd61fc4537886708f2160c59880eb01ba057c157813510b9123e20e8e6f06620de46a785e101ba084423c80eb02be0abc42e85830ea2123c41b885f026b04d405a8b4d111104d609a819f111e005a247c58310862aec3bd873908061a4c56244798ea228ac4af81f31c8110767378b9b06ce3a0a0d9c47d1cfe11f437c871d1d02191c3128acf1b0625b4198875106f206cc4648939126624dc4a38943128a123434c83e50b7a01a433786750e52153420e80dd126a1fbc3f887ed10fe219c45e8a59091e366a20ec4f909ea127c2be813e83671be438e8e810c8e2b3c6c1833105ba1d441bc819501ba24d41e6836712ae23340d943cd8df21c74740819501fa00b45f2815f07b6113c64541b38fda22f423d87eb14de29ec0d9896712c625946408c710db63a220cac4f9032a13d20ddce7f0662370c292851106f2393c2c18b3101ba0d9c0dd8751126e3b244a38945091a191c1a787b51d8e207441b885f07ca18d45a685af084202d46b041bb86f20cc459880ed0a22160c23c84a105ba10746e1852501d6057c15787510c1a217c1fe83cd10ba005c444848d03ce2e04447854f037623921fec64f0d1a08341fe86028c1b057c1bc85831b8629ec4218abb0bc21dec39c82110d261834562cb0f111903ae1bc8331166203ac2c1847909420b7420e89571d06258c0d98e8914f62b1473d4e8992a61f7441b886d191e13042a685530a9e1ca4692866f0ea2178c31a89669d071d441a78d689cf7160c4218abb0ef61ce42018693161e2592727c511127e3a3c0af8e41855e2242714c9bd116e25b270ec5c90d0217f270dc1e1043134a61e18d290b6106a62c381a89b7f0f0c2d88295081936ae06583ed191e2a742644d298522103266ac1bb0786020c2d84c8f8196355223ec96d08fa323a640c0bd1a5111f623e8c8100ba0da44a4835b0612332e0af82af114511f6634896c88f711f423d8738995b26c464dc36712b932064b68c8106ce323e45b89bc990325b44a8896918d30cc43874c3f8d32323a618c1c90086033453c4be58df212cc07c871d1d0213e23c7c7d313a21e3a5cdcacf0c9e1a34106827692db01744b78369173624b44a6835b12da057c157889a97370d9c4b74b978416226a5c7c6f91b56136c1fa83371ab213e40cc8d9e97170bc43794b818b06374a2e8c5d116ad2b8e571873696eb24c41b58e6112a20bbc76882570ac62aa61a88aa906ad2d8e6c785770e5211ac58384ad16c61a0c22a4b63960e2e3c15783da96b7173c5abc2ef0de527fe37789fe96670dac49841198d320462598c05f12691ed653d884315761ed2582cc6b18e61cd257fc7390e6e1c846354ac584221782472cc6b0c6a2e944728afc9587353c61f85e0957b33141e14aaf817a31a2554c19302b128f63a88a3c93fb1d444b3880382be005a3efc15f11191f6e3228b628f6b244c3bd8e4f0e710abe06682f10296354c1ab825b04aa0abc0b5816d00a2159c009447988f211f44fe877b154e1ce220ec41d11d91b963a889668ca7159c31ec2f1029621cc009461185220a546a1830c881b020c03083b90fb60b120cac1950de210322f8c5631c51170e22f85311a49120e30c861d0b7608442f18cb912251076012805f155d0d3e3a8863c855f06341d5428f88be17aa11cc14f1dc1076e03f86e4837f1a4c108861c8367258c1f28956813b12cc759405d80ba39ec04e4183851e01d204ec05d037e288c0c18799148e1bec5678a4113c2240c18281b30066011c4fb8337013a3b0c51741b3837e01740c186fb03662d5c38e41b380ba288c0df81830f320abc51784a11472291c37d8acf148216f450989e112060c1404e862b0806139c1f281fd040625ac0ed871d1496332c246881d103e32846b58a7f14de19c434d8b91098231e43e587de830701742e1411994fe2aec30886d9199101760df830502321bec567879900ba26e44d388d9136e06cc4d881830066011c19b89ab1d8602744d941b38f321bec5628bc30ca63bba0c1c6fb172e1e6415789b31362) (q (ReplayFast.packedGroup 6 0x230c45f88110f0621fc1e18121159e0adc01982110492384c3278b7282eb25644668953037205d42a685530e5219bc2d1479d8c8e089416c45a38d32366c39c848f8576168c58944359a4e0f0c5828587198905d62618c090db6257c638873502ea2592206c959119a254c40488611176349c1e18617198a161c582840d18c10ef60dc80c7067229945378b7506060a0c2a988c311821e0c425886716b21e7409043b9835231242614283997e0c0c5cf86dd0ede154c39a82798b0e31aa0bac6931951058603e803d06d20d9c1ad89071212006c0af816106de05a66a988a482c301f401e8369120e0d9c484835b0036186c1de83b912421d44492827906021834394818d091e19bc341816902c23a5c297819f040a08040fe8909118a244448b88290aa610d415b82c105760a0c12588eb1176230443389a902ea161c0ee888f011a245453bc657049126a66398acb18d616fc3cb48eb85760b0415b88c51222245c6cd89230c8e2c140ba81dd011a092221ac52f033e231448889170786201c404880d10862aec53788871bc613141ef83e50bbe245441d8cbd0d961b14119848718d61a6440b81751246101c0ee877b011a10d448e48299052349c1e182c111d622ec4608a6f10ce2abc0d48a7691d714bc6f184c30cbe218c2d881a9081920a64038809157629bc6f184c2877b0da4483836712120d6c00d83b912421d4449280af077a183448a8729091a18d433789a884f300f41b4890706ce242403e835b003609e40cf860d091f057c394868f0d063a5c0a7816f04fa23ac452427984f201f21dcc15f091e33a213cc03d06ce0d6c00d8751124a2314488891704f2242c16e83b9174e1f743f287e114f62aec542886710160c3465f8d2707860b0466288290b0e1e3e2a98b0487730d9c4848369120e02d4306818d8e521a3c3418e97029e08e40b8804f04fa07740c6835484f300f41b3890906b6006c3a8892506d2241c17486fb16420ee42a68ce90e521e3c490868f0d0602d474b814f06a60d5c13d827904fa05bc0ee808d047e0924112831d1d02195c38d8923032a2454248891c877323144888b4316ea202443088bb1a4e0f0c30b81a9077216c25baca651a192d0e1b4890706ce242405a860d0f1f0c1c1748b2102be1ca43c7868f0d06077474b804f1969105e00e80c7099216c420b8e5296531c0c1128ab6957b031c65f81b9067234bc0d486db168522be3f481208f3f1c7c53d8abb061a1cd434f82188d431c7c1bc86a10e6a230c40887f317ba0f0a03ecaf700fa15340d9c367036511f63d287af1576202c4318abc81bf081406381b90672048406f88071576378c45740df83720ce4063812116b2081410083c31a4e11f44608867111e2a4c01f80df1bed11f61028de3198a22bc42f41bb8dc60b841718d4b01e71da43c4803e80fb2bdc01e8927144228dc0dc835b06120ce448088ff13ba0da41b3894912d211f451f807d03fa1e7c41b88410cbe29ec55d881110c606ec0798451130e0de441485e081e7013c56e80f28f3f0814100803d124e28dc06388ff13ba283c65f80b9099229d41f5882d0cb603ce72b8ed080fb2bdc1b4894906ce25a423e8a3f007a249c51b8a21018e06e419c88ff13ba283c59488371082197c55d88110fce1e0c43181bb174e0c0c5ac8121035216c42d686dd05c601f42c180f30f3e328c5a1cdbf0e692ca606381b90672283c6978c0909922c345cf849f0db628b41f689f50fba1f9455d87ad10ce2d6409081a90b6216b406e807d0afa0e4c52282f315252b3e0908d950785214e4a0835b1336031c47988f1139e28045d3830312fe1b74371845119ea2c0c03b83ed13c6214c65185590a621cda3cec0590f392b1664781e105222ec24b6c01d126f07845d848e585d20ca241fc8e5162a1cd40798295107d23962a9871f18e631e414a87a319ca1ce23cec6e305c20b8c581801f0ed21d943ce881507de105c20a85af0ef63292457cd4b160600fc2ee8789152a1c7c11940598dc60b841718d4b16060fb43b487890f3a00fc02c8ce51b6920a60d48d1b1a511ed62bc856711ba237c34182888f1f303c452460d82be123e2bc85670c7a2292241c7210b021cda1e9c3d3079e271c5818910851f116c147447d86b60c240af84810af2159c231c63d11450eee01288e9132a23120ddc7210b023b8c39b405d8c8e20a201ec03d137e01741b4894b137e0d9c1ad896b134a057c157888483271a6453f8abb0775025e104821f048500f602e803d136a0da41b3835b128225844cd82af02be229a048c5c91c8500f60c9803d00ba06ec4d984630a3a11d43a88097012237c223cc4ad1b15118e0c98e28837700f428281e7032600f42828b430376033c5ba8898837701740c9803d0a0a2d0c25584d90ac615cc458893106d639844a888b30d061d8c16882850512082402981bb1131115e19d8986879b3ba449f4193807a01740c9851d08ea1d4404b81e701220f3220ec6831bd10f3628e836906ce0d6c6b4801b16c63ba423f434f930626144be8e2312e9024628e80470cae2ed421d83f10121079e04b86f91b0635645608acf0332166c223856307f636720ddc06700ca0eac57d4193807a064c25c836906ce31a422581b39da225a20c9c05d007a12e41b4836708ae3b444a6413583260eaa04bce81115d) (ReplayFast.packedGroup 6 0x261e1812100660adc3d98acf04922514108864f0d32384c4a1400183721d444a389331272232419c8001101221841e18617058210d2000c1b90ea2251c49989391192031c19c8a6514de32fc004892d05ba18240708ba7004a016c16084930786201c405880f14f61ebc433830d024216c40f080010aa629d43b4882d0f861e7a012c0c70372182407280e105ba32fc19c81e3100e202c53d87af061a04840f0801d14ea1ddc5d887650d421efc4168c79053e081a004c9470372031c19c80090582124c1e1880b101e1ebc43381210b5e00ec2c180ea8013031c5378cbf128e24cc49c88c903720ce43d989450d3231c443787390db61c7c075858719ea2b2c246862f0576055a003c36700fa05840dc835b0036031c19c81750ea2001c4ec8a0b004a28f400488c31176230440887e70f061fcc43383c316b204843f48059130a0b741868ac5174d01665958025147a1d444ec88fb060a01640fe81a880b329bc0638059060500260dc80c706720b8c00488090f4e22ba004c2e300b606e41ad801b06ce05d40128a3d0ea2282c4ec88fb018e0ce45378b2b001232fc0fe82f9040208140d489850c12038453a87770ed21f0c1a588070f3e0ee21a5c05b03721fa409087a50f5e1e7c4318c7919a90b8e0dc81750ea2282c47d8367018e0ce41dd88090fd61e9c1e18b5905c6261416e80e5061a0a4453142e383720ce406387a7024200cc5ac80dd10120f0c15b886106b6006c0128a3d0ea2282c4ec88fb0df60ba417181fd035221d477d832904922a142288657157a30ec54889f30a9a0d2c41c8de31a950b8e18281b910c2185c19c80c70f4e2d6440483c30ea2282c4ec88fb077a21043f383030dba0b8c3b787350b0e20fc6df43bd83720d6c00d875105d20c1419c80c70f4e04845ac88611012009451e8a0b13b223ec55e80590a9a0c0c39487e3107229c40a781a904f60d5a1ddc1b906b6006c1b38175004a28f43a88a0b13b223ec063833914de2cac0048cbf03fa0be410082050352261430480e1176229d43bb86a1077320b463c829f87d613220d4c025147a1d4437d8efb08a2013c167828d0f1619bc41c88050ace053c5b3816f13e6023453b40258c3627f43298ce8801329945ba83030a9a1b743b78729162a15f441c84851455001e03e816103720d6c00d81750c36031c19c803d0012009400388c31176230445f88110fce1e0c3f98a6f10ce349c1e18b5902420f4c67c807b01be0be400e81a9050724dc18641a983720ce40638121003a33e465f8b59004a06a42a6855319d21ca44c0868304023254071814f082e25f206fc0c706722e9c1de400782c2031c0dc8009004a01f41ad801b02ea186c19c8709007a11ec00382c109260f0c404880b101a203c5328a6f0f5e221c43383d3197e2d6409085b1007600042a685530e5219bc58986cb0d321a5c416881913c618ec18182010bbe320453a400788f6031c0dc8025000e037a012c0250c122342003c1b9018e0ce41e88007079e25c467782dd0c12039441b8841107a29ec40887e70f06208c1868d2707862e9c090821115260adc0fe803304861234312841881bf11ec0dc83390b4611ec1b381b9018e0ce45328a6f05060be406f860901c203940f188071016203c53d87af10ce0c3409081e1003a1da43bb8bb10f121a8401f8c7916d9078e0638cbf08f606e419c8d270f1e0eea06fc0c7197e11ec0dc8339081a202c406880f0f5e219c5ac8121035215342a98ce90e5226043378683091e32542c380de8353007406383b90352078c0f082bb0d3a0a7a206c0c7197e11ec0dc83391a4e0eec2a6855319d21ca458289810d06161c2068c9481bf053c06f43bb83720ce4693847b018e2af426184c910d61b6c01087830e6a1cdc09086970b0e131c549400980fa05840dc835b003605d40af80c7067200f418286fb05d20eec20d8009118622ec46088110f0629bc4338d2707862d6409083d319f20adc06e8033077a07f400e81a90a9a33a439486830f1609242e98e810cae1c6c3798195093e1afc6a5820101c627aa20bc0df096215f42fd41a9837233e40d4841688370ba437d80771d89002623d83050372031c19c841b07a2002467788371082197c42188110f06218c3bd8d2707862d64662858719f9106e23d81b90672106c2d1c80910c2185c21ac4350aa6122c2d8441b94ca29bc2d143bb8052008c1dd87a50f56210c4118ed71b0623841fe848d08360f9447a45a3818e32fc23d81b906b6006c17486fb02ea057c19c828303fa3bec228804f059e2a4456e866f0d1a1e2c2e986f3093e34bc5818cf5091e168c2c38a3b08fa0f945ac89f101ce360c514478b8c8e0894120440d829e11f406f417586ce1b941b3895912a606e4063833902ea253416e82fb0c12257c37c840d14ca1e2c18188c310221e0c3f98d2707860484186807b12d910360dc88090f4e22bc206478b818e06e430480dd06720b7417d895f01ca2564466895314ca29bc1818cbf0f1615342a987290cde123c02d82c109260f0c58988070d321a5c53d8c79061a1f2c70d448f98d62c142478afe8f17256446684c30db6343c63887350802259434e86970816255c3c584c682eb1acc466895303720d6c00d80c706720c1437d82e916423bec732807500ee103453783bd03fa1e744b2869902ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c44c41a591b2269c3918c7f0e6e1cd404989b90b4a1a4c3108121007626aa0cac9511262269c4d683410e520db430d8ce90d061fec4db88b10ee6053c38f85bf1bc620d20bac5551262153455d89a7135a1bec07586db0e461c7c394898b18f219bc17481f31cca1ffc1b6826b02ea26dc6a583c100e726ac4dc8d8300e5060e65f88d9134e26b42618c090db626cc39b87350df2161c34e8697011a315c4d585b1036e131a0b0c03d121e26d402d80c711b623644d38303174e0b6c36e86e305be25bc4c586fb1cca03ac46188bb0f0629bc5958b75190e2c0c2a689310e522c840f9866f00ea01dc0b0826b02ea26dc1f683c1037626e408e82251a6105d6658868b085622c20b0c2df11b2269c4a8836d19d21fe44db83ed13c503ae58a873518e226cc3498ca91371024e39a82790e6d02362618c09093e1b6c4d9873718e214342be8c0b137101f64338a85098630242d6849f136615f45ce405b8e1e26f200dcdb5023d000603e80011c9a000445c800100fa016c046836f06f20dcc4bd8009003502360008e670002286401e891b1c6602344bd8093142e02de0748b30812700f403e800100b602344bd861b123638cc37c8093056e02dc4f4850d01d60584394868311ba053c258854b0afa165c0ba845d0802102c50e8699048a299a0bac14f047205c402781dc82c3057c2b3863d115903ae1358a1b089a1a34106856711be0a1205bc07d000200f448d8e3300b602344bd8a1901260b0415d84e1037227e44e388e908260ff450d80b70c1203ac1008205176103ae30480e1174e03ac3ee87e515761eb46fe8160816f18d416082bb03720c0406180b701d6058445d88c11656219c660888f16da0a3c63341618c6a12340b087370e6a38542c085870d2e1adc3b4823315be17041f18ca082c318d424686d902c21adc3968e5f0bc9058638f86d90e72333406f40eb8c6a123434c85bd01be19bc33a86710e52366c633854d1182219c6e940df9cb21b0a049c6f9143206e41e18a7d100e203440780dd14f629fc55d888710ce024c4f486571586143450e81950d32100439c8a670afa286c27b86ed16f5024e0dc8413091a2db41fe854d14361ca431a8c4c811b01f402d861b0002286437d82e900120c1c5908aeb009e0b3c3da87290d0623740a780a906ae023413d82490f1608fc74086570e36287418e89e9032a3b3a02dcc9b0003000403e8e55000201f402d836f06f20dcc4bf801b06d20d9c4a0800912c1016e01e8001123e01f41b4836706b6258400d805b10121fac43d87a71176250430d833911e6024c4bf8d4f01c203940b0819f01be159c0a780a901d61ca20b0c2dd018e0ce447889cf1402349c1e182c101be14bc2b3814f1bc62c146748cf51aae30e40abc8410fce2e9a049c9410c36031c19c88f305d211440278093033e02a406fc15f11e6378431e8a5c813b1a0c12d828480b729bc532807d00020d9c4b0836912820d6c00d861b007a247c063833911e6273c500805b12fe0b745d3809d118622fc40887830fe6221c5c98d4f061a289407080e503c2037c0cf81b5077e055c2a6872919d21a0c5188de1040a02a425885fb186e013c2cb818282af23c44e78a010986132425180210eca30dc3df869d040e34442ef86c481bf349c1e18121058200745d8409d8672031c5328ba714de250430d88f311e2273c500809d0c12353c0cf81b5034a1fc43d6811d01be153439486831bc2053c05480eb84fa23ba06fc01d018e130c26486db09461cd434e8c6b07c22a4a04ec0c714ca2e9c53789410c3623c44e780dd01d20384512809d0a9a1ca4674868314623784100852f029e378c67a8559040a1ddc42a409d94de057c26186db0e6e229c2be82f10c7a02742b38dde80b701f4000836712c20da44a0835b0036186c01e891f018e0ce447982e908a2013c02d88c3117e20443c1887f0126067c0548de10d062b7439481fd0a9a2dd2054c5671a79024e37d83c302360adc06e832b0422089451986991c2628c4106883280b70d9c4b08369128223cc1ad801b08a2013c0048a6f14ca186c063833900b615343948ce90d0628c46f08853029e07f46f1816f18a6024c0468a7713d9016e5378b75098607f424f86db15ba1cdc6f0857d081d001e02d882c800300041bc836f00fa0d6c00d836906ce001c22c8025804a01663a88984804b0024372400780020d9c1b4837906de01f40b0835b0036031c19c80070f4e2d6406e802500b224b2012c36f1aa60de4012894d00b31bec472400780020d9c1b4837906de01f4003892b125a0d6c00d82e906a61bec61383290152222a003c00106f20dbc03e835b0036001c46880091199001e03e816106b6006c000836f1aa600f453783d306f2001c249802500b1016e34b879680b329bc0638339129a1bec174835100b215343948d0705ae0c9a02cc1b9098616c424f886b0de61e0c3358b5905ae32ba003c35b00360dbc6a9837b06fa0de4003802582be226c004c61b02be1bec1748c1d06a6053c4e1400786b6006c6a98a6f018e25644a687790df60ba41a88b2103e6399419482630212196c6c18c79098e255a000c07d02c206e4063833906d20d9c00388c9127224cc3a889470002230c45d88bf10221f9c3c187f310fe349c1e18b5902420b0406f81fd05f2007400482831259) (ReplayFast.packedGroup 6 0xe742218c150375085e02380950a422914480821701fe03dc07d8157068e33fc2508271149209e439183091cca06ec10e8489177e25a213cc6270d3216f44808c71117622fc59587d310fe38c416d82df0efe25a41848b490071085e4808e87027208845044193840e0254209833703c629141a2828f052e055c2508403032609e441b886d05c60b8451f41938762085c51f84a1012a064c41b82e185fa34ac240428f840e0254285815708060c0404a82070a16055c17c8217842e20dc43682e2842f16f420184a1060a29fc55d8a95051e31b417982e10f421f1c10b4301860209e636c8a7f04f217da1a2ca450c5e0b0a180c83710da0b8c17cca3f0b6a1202171c5bd07ca27045a641938806064c161c75714910a5e480870501fe2d9458584b307b50a3e2508305108617dc54a8bf30b163b52141caf50c3d09e6396860e84e3195424a426f87a20f5430742458942307a103c1e30676249a0f1c753012906ee5048521008e04ec09c80a102c106a60518352834b0c9407b8195159a05820cac33b0611058619d88a282af0cec516414198f6284402081d5027503ae3818b828173052c6f68cdb0166014425a863c812b1cac1d784b90001024e553876e811b15e4049407d97e6324408e407b87aa0f3c2f489d280b7193c34684fa809b159c242400b8e0a280a003cacb0716055c65f40018002023402d800b007a00044da893b009a39844c5838102ea0e0c1c282df0e460dbc48789b111b2269c4d6807d136e02542a685530a9e1ca4337807b0686001a03dc54f0aa60814100896f018e23644d389ad0f4e22ec05c811b00f603746248837064a2a541128b18817306dc2d28c6b0e6501ee44a87a7040a0804063811b024231245818d4b0bbe2a4c03d8c74800f0814100872314de03ac53a8d25000d0256101820504020e141c182df0e46031c46c89a7135a069441b883d14de221c04a81b70f221f543b484a5152a17642ed83450a7a31d203ec36f02c101364da8175121e26c446c89a7135a0d0403e8931035e155402689b704020814101809514ca0be405c409590c216b42d88583091a025205cc0c714de32fc26184c90172365c36d86df07d629d43e6882d0d2e1e5c14b8250809b07f41b7836b1ab6060c327836b12a201343468b7b184e11a413b89fe80fb0dbc0a040738d1e22c202dc00100e6391402d4073800226c401e89b502ea01f449d855512621534005836f121e031c0b089b70282262c16f8381060625bc3ee87e314e21ca433783c116ba01ca03ec001001600f44da81751362243c38789bd018e2dd443087a7032a24c40d7811b0b6216b406e848d0b0626ac4d986570a1a1be45d0807d12de1f945d3419582ea243c38789bd06de031c0b089b7032a262c16f83030fca2a140d2cc09161a02520cac1750e1e05044de41618282262c1b08951041a33a40c181948283354c0f9889881271a2c394400b8002002c046ce450002016a03fc0e11269016e01e89b502ea016a005c93b000226d401e817502c226c448782f900161534046898b0e460d844a88ce9136e08041028093117629bc3918201040a024c45d8b2b0a9e154c46c89a7135a34440758d250fa6128425d89b30bc618d403f40eb85ce17746404093818e23644d389ad0e6a03ac39b869712de169463c860901c21dda046c9b500161554498854f0aa6153417c88d9134e26b41a0872903e606a44db8201040a080c1b687f90ff629d43b984a50e3e16fc34b8b4680170be44da803d02ea243c46c89a7135a002c4c5872306c20d8c04688370cbe29ec3fa8abb10c632ec66f873501d61cdc34b896f0b02315c29c830d01c216c40f081b7028102364a8872303fa031c46c89a7135a32fc26184c901723024046849f0dbe0f7c01089b31176230445f86f9110e01344db8201161a34441f585df0eee29d44d584410fb2143434b8797197a2fb412781b7058501363278e2c801700f448789b502ea031c46c89a7135a002c41b88410cbe2aec3c18863009a24c40d78dd9024216c452b801d09261234049803f0e3e1d9c3c3404d950a0d0417c89b511b2269c4d6803d121e05740f981a50e5219bc0d489b704020814101895106da186c34187f90ff61ffc4588a750f1a013429784a508821c7c2df884e809b197c431883d09160fac2d88461036e01320d4c68119d206a20d2c1fd0af2159c0ca8183136e080c4a8863d1131060e3278e1c801700f448789b502ea0be40638cbf0986132405c8c09093e1b6c36f83df004226cc37c808d118222fc4338183001624c40d785b117da1234631400b868226d446c89a702ba0654394866f034a26dc10082030015069644381fd11b2269c4d6864f0bfe33a42e38951137209c413781ff0d321b1c3dc8777091611020c1c02107be07f446c89a7135a196c04889b7040229b2046cc0913661be426186db099231c439a80eb030602344dc869312de217c4d58a7b07ca0c344db8211156d06562bc8567116105d6487833d022a38643a889bc82c300044d8805b1c8a00f448789b500b6031c0b087dd0fca1f8c3f38a7b15761eb4542886714e2060c0ba896f05ba00f4487893501ba26d4063805b0306155449885530a9a32fc17d830d136608440d2898b0e5207cc0ca866f04d606ec62e83c1135620044dc41bb936e32c40d4c68b1162)) (q (ReplayFast.packedGroup 6 0x28429f8d9d0de6172c1eb42bd8dee017415e889a858712ac2c78a8d09fd0af62578b8a837f06fc26c40238052008c20f428f81a2229a0fbcabb14f61c8c5718538837f135c06883d6831b03a453d82f9037e0c4a01cc72b075e0634493803d00720b0a0d2c38b07f611ac14340df819e228a01cc0df03fa0634493872b075e00f425d8517120206940e38a3f040600e44b488e7075e332c5fc41c787ea19445728b5e834b063425d84b9199e037c0c689270e560ebc01e84bb0a2e28fc10189690ad205045568bf882831a3c3418ef50e81037e47380df09760634493872b075e00f428b836706d225a45b1894881bf063449384bb0e560ebc01e85690a2e2a6c48080df008e228c0a081a5149200e451f86511709069632a82cb175500e60c68927008e12ec39583af007a15a428b8a9b114608740a0841b12d2240401c8bbf177229140d28c51087505060e38dca8073063449384bb0e560ebc01e85690a2e2a6c451821d1a2e24040fb8acd12d22efc522834516b639944638039095a282424b8dee81bf063425d84b9199e0634493872b075e12d45248507031a28fc49384bb0e560ebc01e8517098e39bc51689f50ad22a6c06f83090e460a3c5228345044a3a1c07d88a30876173c1d482b30c45037e0c6892709761cac1d7803d0ad2145c48082e901be05041ce839b14120bfa06fc2e9031a27d451f86350a0e249c25d872b075e00f428b84c71cde15a454d88a3043a2b344b48677057a2efc52283450b9e2d6c6428623118e12b409186930b3e32dc2dc86d9090e037a283c18d147e249c25d872b075e00f42b4851715360dbc1b9830905d21d5c0758a49148a2efc4518acd12d113ee1138324898f373c38280ff066e089474341418a2e050437484d889770634510815714921cac1d78927096b1d5c01e418d831a0ebc395875300791256291803c831b0ebc0f1891b0ea224943a9835b06ce0da44868909120e07cc306818c891f0da4483418d831a122606888a4890b2e8c3944481817215d42b2863c868b1bec1a240278052009c309437d8586055e1be815711cd06560ca8db882af0df40ab41d18e060894197415786d2055c087872b09720ebc04a81e312922dfc2b8815f03a2228c155c90105e2052c6a983570556096c0e183ab02de09c40cd80511bbe1d020e8c571120211440e8804f02de05cc0a580d686fb055c180c33f0e1d07e633581f90ba50be653d8abb1a862e4a0bfc0150ff9055e0bf82f902ae0d6c180894e82af055c0bf870d11cd0be61358bae82ff055c39581e305f20da438783af124e25246658b7e82fb2aec53d817f02fa1dbc18742f985f2055c1ad8db8869719041a54301861218943168633133e0d2c4ce42ff832601d217cc157012a078c17c836906021cac1b3870d0d6618b4319863905fe258c4ab892b12ca14840238eaf0d0d0c064a4857106fa2dfa17ccead03c6249c35980950e560da4180862d0c660be2180c1e30602249a0c2c4a1030911863818ea688b31c0c755403985d200e21d3c6ff074d103e381840e88af1c1474f444385d6338a220c6271af101a6317806883cf140c0f343d587aa349221dc7031c0d10d63818e2a8073181c01c442b8c4e39d220dc00f0911105e3818ea8881f0bac6d1440d8dd638fa0a2c2ed02890ff60148c6e87a71bac70543cf8c9a2f3a1dfc56719d10ef60e98c1880bb1bdc02e43bb8ad217c21dcc6ff1c4d0ec637f87b6871711b41fd42ff85fe15c40af8ce9071611445ef80cd11110e2e006888885ff0c1c17482ff128615b42af868d168a096c2e48357155219b405886b10e061bca1bec90102be11447468bde86f718945288bd51c210d2e2e38b7a868b1c0c52242f985d2241c17c8571055a1ca2180c1570e190bfe4a18ce912550416016810500e90be64918b29124106d60da82c107850bde63885bd1b250bd60af8d5311450bce066801684f3057c13c42e38e0a2b5a170c6650ba50a5e28f8b94851f31c455c8b0884f305b40a5801684e3052c0b682178ac215bc31e41458202051405942078e0a03c417b41578672055c0f1833108ad06ee07e813882af0cec0ab4193808204ea0abc2070762025439584b9075e064c38182251df630440ab89f50a42192402385071d0e2dc412380f701f6310c16581a50e4a1abc03a8449092e2fda0d2c2250c921c0c2088d2307b9055e1d7872b012a30443818efb044a104c10b8e8701fe03dc0ab8e6f0942208451f83e504e2292431a81bb034a1b64391830905d2399401c8a0900822d2409d8e8b12d109c638186431d0a058210bc413075e1cac04a8c110e063bec112850b02ae39bc25088211d9628fc52483e50c6a06ec42181a50e460c2417480710072037407b812d0f022d243968969057a19dc5348d648377104c7378821147e18d41f284a1141e23fc4ee82250e0620dc4368b4d0982320417f80cb16ba179c2dd85c308221a4c68b88d4834b2aec39a8693082216ec54a82f5193e2fa20c9c207076202540c98753120229144fa8521008e085c3828157068e12841388a4904f206943918309177e25a4566830703750696290804704e2292463888bb117e21fc0d24279808e148451f8cff0ca203dc21d85b7027106965958521008e09c4524869912021cac1d785bd0c4e38c43bf87d312d20b7c0d283090642) (ReplayFast.packedGroup 6 0x9e20f4c367050d06b62a9854f097e06b20f0c1e903c2179214bc171010e05b2143c83913aa19fc4b342798e860d6c184836712d20da44a480c703c61d1c30d8a37048a06e40268a2d04e2261c1cf82fe84e303a4304424582be118a11cc8071012203c53d8a6514de219c4898ba7197e223c0f08856803f06e406381e30c12038407282dd0576007c3ba8ba7191e37020edc2f102be052c259887303b5086e5788912842f0f7c3128436842b154c14f41e7873e0c9a0f1c1e301260dbc1b4836706b6252c4b589a51aa6309c44241e38e860ce4387836712d20d6c184836912920dbc17a401f83721f944338a850f5a1f7406383390126007a0edc5d30de5074630d817f88aa004c0bf404d8b2a013200fc79510b632fc0908cef0b1a16bc4478a93003e131436d86df011d070e17481d082f305e470441b5969a35bc12241b38cc619a414341ad87aa179a0c7c21b03f5060e0b8816d009e1b52049c3010011016e23683f8804b00941d7805b12360da449e81cd06ce399c4ae815f1d7e09c4456405b80b6055c012872b00b20da43ab8367075e251c4b3835b13420abc401405b804a1d5c012815700b20da44a381cd0ae20d6c1b389a112ce09e456682f280b300940ab87571249009639583af007a025448d4009804a016c25c8093001100e6186830f042a084c5d84009804a1cac1d781b3004a00e402d80090e560ebc1b4894906ce25a402c88e68073016c25c80250e560ebc1b4844b0366016c012836912920d9c4b4803911cd016e012805a820f0fd44808651020e082c7388e0f0da5041e1fa8ac716be13742e58e7080b324040af8e710ad6085c1eb403992020aac0af839b1ce2070c1a24025804a1be45cc8008804b00e400480250dee2f0a01cc0090cae0d1c01285190ea600e41fa8751087a10cc0228b1b1cb60f3a01cc75100b20de40c780090072043c05780b714560024012851908fe0d9c2bb895f0306041c0f988e6830715dc256861b083a1ca2083c1bf001a224202cc10700b2041c4c0898311a600240128519177e253438a857706b60c240f9861b037e12b40c1418f801200943a981070072043c0578a25146625fc0748379126a1fb445e80090ea625fc1bc85191caa18a463f83670aee0c244b0872903e6186c341828f08f23782012c10703c6002401c810f015e25ec50b837901d21d4c16185830049041e00486fb17860a5c083418d92ca057c31e888c830725340af863d113505062058b6b09e6117455a81991b3e37b2083c72b075e000202ec62705ed016e39583af14420df4000400980b6002439583af00ba0254049868480bb002402d87571492055c667405b8012016c395809500ba0d9c083809386d2112a02ec3af1275016e473800900b628842b4872906ce25a40a086830d1e16cc3a08bbb029e2fe202dc00906f9009602f8b9301263612004c72b083e079c20f8009007200943a988e70ea2017419c805b1cde060c2e3834b057a02dc71a418380b60be41b380b701d225840d6820d19d2060c1db405b9d1e016c1068ce907ee060c2b18de880bb193c737882117421d4402e8367092d017602d84d119d1009620f800900721d4c4738751067239bc0ed82c500ba00945158a35016e261202ec35f12e90096162805d0c8e1bdc19c8373031e06e42468583111e11f442f886b10c212f44218abb031a301c4088b2b174a11ec63e8739130206d41e186d90db637f4012418f8e560da44a083670aee0a3c4b087290c361a0c1588de10dda17ec11c818f0b390dce39582c50c8e1bdc19c89cb11da289c512897d03720da449f85770e5219bc1b98663055a1bbc1584373891a18d432386f7161e186410885bb0bc21fac3f787f114f62cac4438867100e178c361883b111e349c1f1869718cd0b1637b82e9044a1e640758ed3161e1b3439441db867237e40ed82f906be0b1451580b714690d7e4f580b713d90b1619c82c501d202dc51989351a922c22162c635144a28a424683670d320da44af893f0c3615dc394866f0d062bf46f4857d1d71076e6fc835f067227cc51589d9141628d452181b90b0618ac2018d7d0bee1a7c351880710be0f0c2d6843f06ce076c162854d12ce1f5c39488390a5e08ca1afc6fb021e13b439583af1df60ba46fc835f06d20f341b385771ad21ca430d868305c22a940098eb686bf0ba41d78a33177e25841b489410aee0a3c05c86d286bb0d744af41ad835a02fc304434f8cce0d5a17cc34f12fd0b0e0f18a18804b1adc2f284e50402038a004c039021e1cac1b7837306f20c2400480250df2107c3a984ab0586368419b85c716b61bcc17883d8804b0ebc17c80250ea625fc3a88e6f069e171c15e4025821e009217cc72b06bd0b0e25585030df20ba437985c7066e0be42b482c280131cac004841f03cf1d4c0f3400986f20dbc087800912ea009637d842680130de41b7810f083e0ecc1da836706d21d4c21d857700120094394898112fa25fc246866f0c6a160c64485ae88771d4421d44979ad2258221dc93f125a25043d98ee8883f1cac1d7835f8ea60002004c6fb00120ba42bb83530e520d447018d0705ae0cba1a2c15f04e2228a155c2ff02be15d402882aa86270d7c4a442ff85d2307468487408557228c0688cda842f085c15542f98df612ac66382e9066e2e3c5608d59188e))) (q (q (ReplayFast.packedGroup 6 0x5346d6441b808e189438488f90d02172415185fd04160f5c1f380cd03961d2409d81310a1e03dc05580ad0e0e1bca1f3c6b314a218944dc841b0b920f9a20dc9b906d225143598a511b0e0fe61df861b1b610f9e5bd8d868787290c4dc8729079e27c428d8a9b111a146c4dc83c308f22e8c6c343c3878626e21e7c33b16a50f0e0698466876b1d543a983b38e8600f21d2c70b148905e60698172828700240268a4680f315d41f88dfe80c3011c38280ff1b9e2c2c0a1401d81d2031c16e8837108229ec42187e70f0637d41888bf30606047408d81790532007403c8a9300c2100c3e48e1a87370b7c3918a9486fb190c20680ea86f312cc07c84f886ef2e44540852886eb053c539818286e70fc46dd4371838e2ddc10583d8861b0844489430183d61042157c07312a109ee22a801500260f5c1ed84d683b711e426c86e902fd044e4218abb14bd04462d0872b000214644d58e45061a26cc71189b90dee39bc48786b311b61c6c08889b70b8e0ac434081db16fa363426884d51a82232c179898a8223168439580010a320c34737871b135639144d98e2313721bdc48781130fe61e0c3f3817504f6044433787291da60abc6ea427b9c8a388c4dc872b02ea243c35988d9135a07f4100837112de0b7405b80e907120e1c188830104f50dc637b82251c0a0902088ce451c4626e42c18635091a044469f83710d26262c30e822505e5044631a86dd0db21b6c18185e510da21d4421886709ca044444743718c6a123469f86930c3a18642dd86ef0b9a179443688751576219c39b888f06de06bc1a8835312620b5c0a781d082eb05d4632435f8de2127c5e8832a806f193c01b8743174235d43a9835e806f00dc37685c9186a366201bc3f5006e2d7c34081f1186a137a1afc9ab007a26fc4da8e4513720cdc7118da1136507de1c081f6868b1c8c690430f8ea61d0c000430d8a0614240004301807606dc08f42ff817e30aa039c68300e50be606283e685eb0d844c54001800226fa179c96f17962aaa162c6f70fb50b0e0af890880b3016448d41e78dfe079a160c15f0372226215ec26106a10aee0048a23003e24a2157c0c7017e26c42bb893084f7371c10c41f184f60aec15781f112a2083c00881ed03de03542bb836113161ca41ab814f1a150aee06780d3113224c410487b0855f0834105895111320344599429f8c660a5e19e870c83e309ec4a8836106d6262c49880d301a215dc48788990e52082c0f581ed03e207bc0f989b706a226f43668633067a1c44579896f13721c0c311840f1be613bc379427b8412226405180a501a239841ab827b0e52158c2b988b2848b15dc1228930850f111c229869084e3140c6ce41c38e661ce41498c728227160c270886b109a26ac7378b811c46223c4dc81a7036e070c08984e483871bdc461887711b2269c36d86df0a661ccc3498c6b08b6117c0e185e3136e191c5f841c38c4a18d476d86188227160c43589ab111e388c4dc86f7036e069c5c0848d09c239bc461882711b2269c074811312de070c1b78aff04e2116c2e384210c6a26da0e1c6f7038509e6068889884e3230c413873915fe1a4c22d86190c4a1082122c9b50e5600f448781af10d6153455989b302ba26d408781af0df2133c269854d10d626d42d6857d09ee028406a41b981a206e211cc21d0835086e00489690eaa25420f1c2230d5107760c5810883ab0754750803c809b1d0c02641db899a11da0e1c647044a03ac377861e83730bc4240410b895a05fa049c3f302fd0136049801f075e043c4808a210e8e01340dc80b5017e25242258729020612b414f810b0dfe345c37981c3009e0b3c14b814d1146082468a41c383ba01d40b68e03050d042e00f8a211202043c08588e702be053c4e6844e83731d1c51b8093009a28b43a28a49003e288408781b9130e239c1cf86ff05d20c1c60e83531232380c39481c302061ab42a341b98372007c51089dd11fe03a4138811b06de0dd41bb83710f5e0c244318c2703b6153422589190b62295460941db92021ca408183691292342473888ca81230834048404d91ce2fe430d804d0489040e3478e6a81271d0c5bf401f875e024c13c8b89003e024c13c80b98e1e293201fc2051b81007e0498279075e0da44a5875314720d9c4b581b906b6269406381e3003e262401f884110220f0c13c8093075e0d9c4b587511496007c4c4835b134a022c1b4894b0ea628e4063803f10821e0c4ca80dd00e20894523883714fe084430d82af1482384c34a865f10c62414228807703722784509890305761af42d885af18f2339c3bc403f967a0ba430d875302be043c01f8a2f0b3a30242a687290d0622143708ddf017100fe0af803f0206221201fc08b00e2089430d82af02be076c442401f84f2024c1b4894b06ce25ac1ad89a50c360abc520875314721d4452581b9018e278448181e305ba182413880e101ca007c1e188091016203c5328a6f0f5e219c5d38c8f197e0484100823914ea1d9442c87870b1a36d401f401f84f2024c1b4894b0ea628e406381b903c61824072827105ba0d9c4b5835b134a186c1578a410ea2292c4f08a1312060b0415d801f00c21f3c128820103ca086c18142af82be0efc31e888484f30ce413c42ab9506013c03a429f8b3236ca143c6ff04420e9419742798e1e) (ReplayFast.packedGroup 6 0x105a306c00d1ce518260068ea08c0f003474a4461801a1182302c00d16a117de0068b3e8be3003459245e1801a2c7a2eec00d1a8113de00684f68597003416545db801a1ff22ecc00d11c5174e0068a728b9f003446543d7801a0f5a1eec00d07b9113e006844e8b9b00345aa45c7801a29721edc00d07b5111600684448b87003454b45bf801a28522dcc00d142116de0068a0680eb003403a45b5801a2cba2d1c9d71a09167e10f83308b33161c67085ac8b2b140427943b7817e358a182c00d0972297444583b71d7e1b4a13dc00d0b1e22941d78445089e2974395803d04f60c122c7c00d088a113c52e858f0dea1d022c7c58f0e12002402688848b1f0ebc70f427b8b42145c1dd827a8b1b1c145b280ff0a163b3224cc655093236ba0fccbfb09f1078e30281f88007078c00143018602000a162c2c500050df61be800282830504001458b9c2e000a170c60505c103ae07580028af32084001434b8696000a2bac78b0005025e04b8002879b18141e6456f8d0e000a2b6cd8d0005105e20b8002881f103c001456b956e000a1e9c3d3000515663528002881b103400145479d46000a21ac43500051186230800288b3116400144118822000a23ac475000514f64d780028a6722d400143938726000a28fcbe70005143631080028a13380400145079886000a281cc5f00050ac6158800289ff2df400144f79392000a275cd2d00051356570800289a721e400144cd949e000a263cab1000512f65b580028447088c001421f843e000a114c2290005102e205800288ff173c0014225844a000a23bc6fd0005119e380800288ab1bdc001441f8c86000a1f3c64100050f0e32380028773192400143b38e06000a1d4c64500050e9631f8002868f1814454422d8c0a08b219bc62300050cc630e80028647187c00142838c0a1aaa0b0c60514a1050e30286b081df1734001406d8b8e000a035c605068d018e30286588063181419b402b94c2000a007c6050e0d0036018802b1202003c006889900121d0c442403180561d54480401b836e006a017c0c31aa900b631283df07f6178c32485bd000500ae45b88d300da018c1a0802d0dfe01ac01583a918f500ae469802d0e06000c37d890117fe23f4469802d0df62404385802f0056189456d402d81de234c018802f005a0cac37787590eaa23f44808bff050623e2077c00f001a226403183411cd1018e469806d00d6018c017802d17de01c4469802d005e01ac031806d17de0ee438186fb02860e3c480800f001a22640018323111603bc3ab88fd02c22bb2077c905001e003444c806d00d6018c04a8aeb0aee03ba191c00f001a0da444c4305915a063600f8024828731ec46940ef9da20d9c4674003800628cc0778eb506ce119c4b28143000628cc0e6857108fe05cc0b68051031905de16b8a8e81df1d6c4dc4003883e000c4918477067a2912001c41f0006260c19889b9066a1d545224003883e0ecc522833b137223e425e89f1008e0f0c077832301f62cbc00140ef91f2107c1d98a45067626e425e89f1097e28a41e186ff148e160c0238455060a043c1d2854d16723a840988139016a134c50e83e7181235c432f840710c6206c0bb870b0f46189452880ef170a026c44643c3883e0ecc522833b13720f0c1d98a4511f2107c19d89b9097a27c425f8a29068e11545218583098e03741f38a1d09762f5c51d43e788aa290c3c0884514de320c385894507ce2942263c8f9083e0ecc522833b137212fc5148583008e115452183a50a9a2ea459c899f1d421c8c0988139016a134c50e8c09106e197c55d88630e6616a435c870a897f011c07f848116723a8225ec3b3148a11543de8a42860f30cc1838ea0883f107c49184bd076716841d9441f874a107c3aa84bd8e1e291224bc38f09d5107e4dc801f06d228742bb8944874b0e9452287550e86107a1e1c749148d0e961d2845514a21c2a1d2c3a519d225941e18945196202346d88dad029e125a095cea102562ce225dc51b16ed11f60a78dac878733a472543a588fa291422a83a5078633a452843a588fa0e921e1c47d148a0f0c38544b598d6070c36243c392ca0f0c24bc361133d0f0e23e8a4508aa290c6018a510786259465887290d1636c408b836b128a0f9c06b44818a1e2fd223ec5a1076611f223fc0cd0fbd11f61e18a1d1246007c3cd43b38eaa0eca1e1c3c3133e11f4522835b0f3511de491845508ee290a23ec3c3133e1bd449180d306c6251223dc51b038d11de08a8743148d0f0e1e181439246050c37a8a4482871c243aa814287870f0c4b280d31ced11b6177821d03ce00f41c78b3701f6048c59783ca878711b423b888d01aa11ec22a8c27076a291419a83c3071e260a23dc455148611ec5228ce9162e28ea23dc46d08ee0ed406a4143937235b40a1447788ee26e4236846688ef033c4918455148633a451d8755053e2912236c0d10fbd115622a87591371118e1c78bc088bf12ac28284d888ab16841b48367128a25943448aad143a02543a28a4688a31c8c56841a181ca068408d443d835e2b4a21dc5551719109e05a83bc883f291c00489b8883703dc1768eed074d06360a7818c87f3087454743e78c4a106c1fc83e6883b0fd42bb8dfe87f30fe402388f9039602346d88567083a22341058bab0c2a3544597441d819a)) (q (ReplayFast.packedGroup 6 0x145402b40b18a26015a000c7450eae000201ec0b10282279401e83b90222283c37a891708fa22dc4bb40738d16135201ec9ad016201cc1a5803c80e728140888a0f0e161c3c3198073141505d6233840b064505060ba89ad028206e63ad805682eb044450783cf028233b2039c11100e6283a0a0c111141e16840a0872b00021ef43ac8a0a8283284c0888a0f0f7a1d1450541358ebe015a088c753022102c60588a0f0a7602c450785a102231d543a1800080d7146c03540b181622ffc50540b18e1e01ce19d87591359017607e819c807b0d9c4ac400b85aa2f4a000c63f007a000415d8009149a0d9c1ad83691c920c244a5815f03722212000c63f137a391401e8057000226fc005836106d60c244988577022207cc0df84af1131002e02b89bf0c7e26f47228001134e236401e890f12a2002c2bb82c106121c8c058852f077e12b455689b7022219bc26b81bf138a0f7c03981350de60bac4b782f3070226cc02e8140826b1c8c2dd847f0d32189c17b85e306860e141c1886d10e2225c1ff40738df61be403940b180020abc556407385e626ca005c951000218fc4de89bf007a015c730800b0d1a1a3c0398563095a044423c84d70ba6035416783fb1bbe028c1ab835304aa066c1d5859d0df613ac17086f28017000431f89bd137e00f402b87290ae6158c61a8111116600dc005809d051207c4029806700ca02c417882ef113102c64398351155202c41d58b950d9d002e31f89bd0002015c01e89bf02221ca42b18573116630d42a6890f126206bc05f81750c820b6c3f287e710ce091455989b309561be426d85d107ae0bc457d800b10e60a9409a42db86062e9c16d896f06a20e74163464183fa2b7404480528c7f00f43878639867a0cec48742cf80220352163c2cf058e01d229bc60904422be459c402b8a6e00aa22ec46708161172314c0f70761187602083a68c33195470645d985da1b5a2acc3b3176d133e34983368327074c0c944bb877211f60238460877716f460b852887530ba40f3437987521c720e3c22517c6170c1be406b87ea011c0e384bb041601ac2e684ab019e136a0c1c06d0de5047e3d2811e812b102c1bc40618a0212f202bc53b146e025431489b50776015c2568183066a0cf44bf891f00c228c45eb8cf080c310d4030806b09763bc44f641838ac61ca451b89b512c233c43598453088e1a440c1870c86e7158c147c44708f9060e312862d0c7201b44f68b5f07ea082c1478a5a80af14ec02b8182851f0a3c2ec4057877618a404a853b146e015c2678dd106e61562267c9b512c228dc267861912fe08941d98bb70c3914f61d98225086a12bc29e4619936a1d6451a863f14621a041b58640899f28dc4da8bff19e1015e4b080570aee1762265c68106590dc637886e90996133c093813b008204be2e185b8824f1ba4378860903a60e542dc4057946e26d44b0864919e21acc30c897f00ae12bc093851b06e2191a093c7bd13d9015e26b84dd0a3604bc06780d3024e126c02b88a7166e02642e146198c3212bc38886390c6627b4518851b06e119264b0836b0e52250423980d30ed5186626e80d30bb10eee31480950a7626d430c83bb19d21d6451a8a370c8f2f5c5184645870e1a745ed89128357048408e81ab176118ee23f863a8c870b9429c821901c233ca31dc3b305d61bca30cc9b50eb20b3451a8a370c76096c04e8497041a18644bf463f8c661c4231dc683155a18ec4a0406180c200c46e74629812a18fc71a86890c51190655689408c7f025429d863f06d2250466b8e35155a15dc28f861b0d060a3c1ba8de08c532ab4314463f946e0cec5768a348c770d8c4cd46218b6e0d4a30ec361133514de1be80410b850d2616f80cb019202f462a85370691060e0c18a36812b14ec51b809503071bd448f4095812a26d467887590a7628dc5ff818286f70f142da81d181f60c920c1c9b5146e07441bd81828c330cd458b8a3086f70f4c20b837b0e1507464da8a3703a20cd44bf84f7008211841f383b90ab328c46eb89ec83a30744386447787960d4c0a385b483a326d4312863913da011c2308183916e25fa04aca190c320da41b38941012a335c4b0815f05e2229a04ac09506ce25841b48941147211dc00f891f19ae060c39385670ab207420c1c15f0da22f7c0c185bf028e0d4412a80748c3314ec51b8a19012a33ec19d8aec8a771c245b780090a7517661b589408b47340443d418f85de09740c7409985a6026223dc01104ae057c554446d8b6a0f2a183c9a11376186430e8cf10eaa16845248621066a0cf44c28925071e2a2c24b80eb08da005c778830703da11ec4f9446d8162168a183c75514920cd419e8985124a0e3c183846d01e21a4437489d68b4700442d18a8b066a26122d1c0170bb2028c2d146218c4226ea311c5830b4202dc0748387071213a4272801b07fa127c209852b09ad0cbe1d9832e8c431d543878a488c33199c30c461f8956119c379461d85de0bc400b4619892e26143aa88b71491184e5e08a8e897f182404c85b7184106262db807503120f2a006c00d097d0c1e006830682570034095447b801a11ea236c00d08d9075600681d486eb00341ba4373801a0dca0fbc00d03ed0dc60068370855700341554183801a060a0dfc00d037d071e00681c68c1f00343694417801a) (q (ReplayFast.packedGroup 6 0x2d4001838f06120b045248491084a28fa0b0c12b002e2ce4304812f0262104c28584b901be034c3be8eea825704bc09582a4825f005c11880410b860c92095cb390c1204c43ae874d0df62ea41848b0b0006104c0978363025504be2b78ec1019a3b92095c3cd1295046656c8a8713e903ae2c1811880570c741e54017802e03ac1108609025604e40208235005504ae07582210c1203ec18e846c81d70dec29b823f01270104015c5c30795005e0498047002e0dec11f40178056024c5778ad90a4a0bdc023812b002e087407580f7114503ae10e84a1000600640988a4d1d1a252464188370c160e6c1848c330a69024e01580930b860e3c1e28041061208fc124821d063a1c6c7488b78812704ac04980a781f611b2049c0170e2e06e4015812b00060ca400c86fb149a27d45168e231a6e2922015c1b90e1204ac00b80030126029c2da82d306f603ec2f8821d046a04c4015850a814f1d64001809300621c2409580170796170c1cb8399008208fc124821d063a0c7c03181310bb6029c37985ed0e52033c28583850b19024e04982d50c31024e001800d0a36011c095801701d616d4169837b078a03ec1d385b9046e04c4373809317fe28aa049c0b500060ebc385862d02c2292c50f80930bfe12844ef83df0c262c7439182df106e182c54a40eb95ea3832015c0cf1de2217200bc02b002e08fc29b83170795005e3a486eb0bee08dc10882d3059a0b5417582ed0dde000c2ee801710d204bc2ff86991112168c709402b8dd600ac11a85f6805701042e185370795000e25d8225082e000c2ba823f098e010427b82ed05d6345c4448dd710b9000e0018041047a103427b40038006019c20b802b044a0ecc15980eb05c60cac1cc80f708b211fc18086af08a6198c23083b30ada0dc43944461896e18ea22cc22505660b8c075839907660cac07b800300ce105c01583c38b8e0f7435784108567000c03286f105da0bac15980ff0a8e0e646f5844f0b190ace17582ed0dde000c0338417005608941d9841105660e642e386ae8567000c0e984170795000e20b8225076613dc2e186ef0de20bb4175854707ae03ec07f80750822000c34983cb01fe11841e18625082e00ac29e84bb03ae072c091812b09b611641598a4888b31c2c526894913ea0c245108a2d0e46160c2aa848d15a90ace4f9870b1c2218c4082c5790a7e14ac22c83d301d639bc02082b302090d7e07786630c3e1042153c6e9054e0874201835e8d0b0d9c0f440938c4a1e1434285fd0c0609dc31886ef0b92024c4f941e986b626844b38369128e057c0f48a1f003e24940128a4b0746005a0f4caad0aee07a41ba80d30dea0b0a1d1c0cd1aa616fc1d083a30392303a34fc4af07b51a6e15d82af15351a5617b8bfc8cbb2aec32e84071a72205c38f82328cbb1cbc54a860b0cb90b0e48689070586122232ec65d080e1a26409856a8d0f1c2421a41a9814a06a2040c0810b590c2e108830b1b020cc2342c06d0bf9182e55d88430b061b7c27186d90c1634e2309cdbd131515c63ac89248ab3011c28d813a810302042d4453d844a15620a8c2f10c42054403a45078ac236442b844358002126a16cc38f0c262a2a165c65116bd0a9e1d98225086a14ac1f3853d07a6231c25782a705960b1c28382d88be31c142e18c050be1120624080ff03aa2832274ca6f165634d20a2c0f7019a3bb40a28074825f13a4097456f819a2212274c2eb1155129e27184e9094e039c635453f88b203dc2b744fd872e0404192407780ee00e21c2c705070a14fc2588c0109fa03fc275467f806a2afc63f45918e8628822adc55b0b222142336c045048514ae1d9852a870712b41c18a528b27069c2c9466b996202340094669810a08fa32cc29f1301145623384ab0a2919563848e250e1d096612c8683050906ae19a852d12dd00f601e81aa803b00f400e4653807a33420e1c03d038506b601e81ac8c9f00f45354039807a00e2003c03d000d193601e8c7287ab00f41ea41bd807a06f20c2c03d0309192601e8d968c8f00f43ea4641807a37ea254c03d095118fe01e8b688ba300f463c45c5807a38522d9c03d1b35038e01e80e28b4300f4688459d807a340a2cdc03d1595165601e8cdc8b2700f46554591807a1d9a119c03d046515ee01e87788ae300f43c8456b807a20b22b4c03d0ee9159601e85c48ac300f45d8455f807a2a4a2aecbcd1441152638b83970b1914b62bc822511ae39ba295c2250ad5149e1b0890c861f1d541874273891a1a6464e82730d9109ee4588013002a09ea291c361132103560ae80d48a43152437945178d360ae4364437988aa0de228ac40b0b2905d623f821f02e912d668c84b4803b0ccc00e43738a2a0dca083c519020d14562bb8ce885ff0ccc17f4179839605e204fc677013d002e32a800a812b143c04a409983a60262289c5651d71075603381d480031d64000450b8b42149a275c5a10a5907662d081d889ab16842bd449d8b4214aa24dc5a10ec511f62d0849c87ff168424d43cf8b42166a1d5c5a10b39015e2b08056870b157c02b43838aba015a0ebc1d700ad0d0e285805685ef148402b42f38b26015a170c59100ad07360e6805685b715c402b42cf8b66015a160c76100ad0aee28b8056855f15a402b42a58a46015a122c75700ad07c63a380568283) (ReplayFast.packedGroup 6 0x3bc2fa8aac81b70c9c37483250142036c120823f085a10c206dc325014213f400885f1145a0c9c06e892701b6091c01986ff149a1d641e581b91492067c4d181150226047a06dc6e90ca2083c1e581b903b215dc30d84288167249c056832501ba01940dc80db008a2f8c11f82471492194468b8327151e1c1437f89a3145a04245268011022a044c10787a501660edc4a440db81b627d2077c6e90e0a127464b86ce81b706e40008a491a2e0c9c38286ff145a388c52640ad800201361c7830905be0e6452687230b860dbc25c8a49009a230c3fb80ad12d20d8c4a4844b039e013c0b980b31ce204f41048e38816715dc0e78e5c815b0e3c4fd404d86de0e6463f8a4c8033002c493804d003227d415b807100160b5416685b505920b4c5248969015a0874117823701de28fc68b88a3165a040437386e904ee0b2c3458de50d0201540a980b301b6395c0e0816e81df30fc6d240ad80e200644fa85b5072e0b344b482d514920b4c15b84fd064a06443a48a4d187e28fc3288d171d36231c13b8681114630a431082a0803301c405382d5059a25a42da801914920e5c6118a2d0e92293471181b8814f002c026892680e3002c4938071009b01344de4093872e170c2da8be080e3002c04980a700e225a2053c0a70b863532053c6b3059a0ecc11280671a2e0cac1938399014e235c4518b49041211fc61280850d5e0cdc27784f1051a040c39385210a95029e29e82250766345c193839906de0cac03280670d66029c1f383b90c4a0b344938a2d09da0f0c64c80ad01e208fc379830905be293439185bb01de09a407b81b905561ca42c189490a9a10f207bc1fd147e19bc2f2886d152a128451089db07f6296c3a040f180ce0b3411e808501e210440778b4081e306cc35740a7859a0ecc1128a89081a091c46b83270b860e641ca80451cde0c8c19880ef0d5d024e1d982250016249c524841f01260b4402689bd0a7a071c544840d06fa0c244fa88d70a5a0cac1b78399145a32647378a3f015a293419887230d260b042c1849d0e761b3c45d8a210aba29bc5a6409392d2002c4938093009b002419c804d1499024e4de80718a7a27ea00bc00d074e01041d4823f0dfe14fc2e58c2908060a845468667054e180442483df10462faa005c01712d2002c1b389bc80330ba44fd4017802e002c4de8009149a228c17680f70c520e9c18480411d220c4a00bc00b137a002452682eb0c3a0044175821d16920e9a006c01701261c1407f80030032262c1748b0107623994038839d044a01d402081d5090204e424a89bd001a1c2a00cc0930e0a03fc58580030682398400c889881270d6c38280ff1616024c4978019131d024e38280ff16020e74732807500820ec400181d50272125421a8342802f024c00189b306b6266400b86291121005e049800313660bac10e81e7002e0d744cc401781261bfc2ec8017118e08e44484093812624fc51780031366043c01280d306ce0d6c4af89990aee1832049c00306d226ca015c13b0056010403a402b843a0bac732825d0dce1ba40fd820b1d49005e02080171121006617682e3096608840a2401785d60e9a006c6310c5a00044f94003802e000c11d812f0252024a001c00301e216d400c82468007005c110822f0c1200ac1108609043a002c00684b90e12000c096813901f6170c1cc8317014e03341eb83d90b8e113c22283db17fe152468282c10932142a053c38f0016000c5ff8759014d03ee00b82210c1219f2006c019166a182407d800d115a03dc09680cd127a04ac091832482570e3c1b18996824719f400b400d801a03ee00b81eb06f62eaa078c39703a10036078800d00062174778800a81e3003459a86090a36372c2e685b51755029e4d08363128d0066312870b0015003607b80cf0259002e3aa801913ea04ac0e5800b01a61562005c12b002e048c74d8a3f000616f400c89f5001a28b451084a101f63a340f58209001625a45248e3110da029c1cc838f149a0e6c18440a78006005c0918e9b147e04ac51080fb1d1a08244b4801913ea07ac0058a491c6221b4421800d145a128459b80a701e203744d184e481f704ac0e58003002e048c74d8a3f003227d40068a2d008e04b434a80fb0b6a2f042e1839906320c741908be3149a391c524412b9292279c091812b114504b659c86090261029e0eb80a682570ba41c7801703da0d42091c01913ea011c07b8b390c1204c406680a312920d8c54583088033006407f870508ae2ce40978b0b0612182409c81310a223a345bc40198826005c001801901ee03ec2da8123025a1d5474d88a317561d6403141278eb22922092c3650611048e3aa81250256182459a81d30b86006409181270396075c0018a2d129204d468b85b8826b100c20986ff134629346b98e231442292432586ce824b006407b8413002e07f40018041047a04942e18ba11a2e28b445185b904161ba451f86cf09ce2882095c017003203ec2da80f70826000c09a81610eaa228c0958baa82c304ec3a7875d0006005c05a801901ee28b44518a4d0412082c2c18969147e06d451080d31b5104d600c80fb0b6a029c18e82470582005c00c80f70826000c09a812b9146082c0314019967218240978139002e2ce4304873f025628b40b082bb1442005c59c8609025e04c468b8019149a))))) (q (q (q (ReplayFast.packedGroup 6 0x379408388a0806f022400c8017004201243aa88d9134e26ac722890f016614643a18037137e26dc29d802b172a25ba015c699187e38c42de842b0c4e0afc15c826d10da21dc438848b14fe2aec080889714ce070c326808f0afe00aa044c01700920224005807a811302bc5d64049876a00640698577002e26f44fa817915de01e402180548033005c4d889e90092006451083b5015d01264d8875515cd00ae34c84051036204c01580350d8a020c245857b071216ca015c6730cf223dc6c4856a802f005c01589b11c7a0122042c0eb071e0ba423b404994421d645a98a1e805726c471e8a210033006419e891a8033000c19a897a802f012400b81b90eaa1d242bb8413004200ac03d800b0eb20cf4492892900321c1459d85268033002c209849d123a00647788489037e08941d98d5d095e2b2203dce25181a249a015c5771d3205e40e580d3000605b461e83bd00aa04a45564017809215dc03d80170056363c28e81348057243c4178639137a1d0c37d8271137e13b408a82790282137a00bc577002e034425784d90056243c31c89bd0e86050408a89be805703442bb84af09b2104c74c869b0a3a26cc4de83351dba06ac4b78e23083626fa00bc899002e243c31c89bd0e8626fc08a853a802f2f1c2098e991cde26cc06985770042021404489bd066a25bc2ee8edd07ee172c1058579002e073415d80e30056076c5568147069d005e1058e23002e26fa071c2bb03e22c1c37484428113147401b874303e611d458389b7137e262c24f82030e460b7c1dd40858422087410f896f066a26f428e8037136e080c1bb407b800226ea024c153025a01ec55684130eaa15dc09480e3196236b40c38dd10bf212b4147814d0c1e012474c817900aa019c1328085187a0ef2042c0f105d603dc18f8c28809315dc20987550252038c6d68cb1030e37440a6860f051e17e42f98759004201240b9805501120214121821f0312062e1b08306831318bc1b087128093104c3aa8129030e17e42f981cf0792012412441878aee32c452d84dd0cd600541ed41298aee11ac23989d709be05e409440e388261d6414387550aee038c26e84df095612bc24e8179039605b402a8065011202140ad846312e5038e20983fa80f7054c3aa80d101a601ec24486f5114501ee0a98749025a15dc010807b06c22ab43ac8307030e0bbc3de8a3f01c632c46f2862f029e342418d83c5043e131a0c3c7bd0611051632a890a81c715dc0008a3f149a0c24524808d1962172c55682ef091a005433784ad0bf634242be819b06de2bf41d586990c3d01ee3a4807b06c236e203dc2030baa077c06980b50682000455682ef060e19bc2468635030e1f743f287e310861eb4538888700f6051429486cb0d862c5c1f183e908fe187c15f82b911fe293449380e31459061e1018ba7162e05d6005898682c315dc09785cb022212b42bb843506c2262c2fd873d16ad054e0008111026a26ea0a2c2030bd504d63de89bc825f023465888b0825b06e412289bb0a762d4c4de412b997e193a094c4ab0939048e17782bc823f16d45e9411d84462f4a080c1a707120402056c4ab08ba11e423380ac821302c41c1410181ca05f42c38186809b1f142b440218042253445b804c81ff1b1407f86c281d7125c17483c90bc20aa416c402181d60084387804c812708941dc8092815b12ac28080ac81ff020c32340fb876608941e9832681ef0bac6d340f18aee05e45e0808900a9038e34b8589094e1054071811c81d7013457b895081cf0ee40ba40db8b960b2a040c5810e42185c68980810b3206f2010c04d067a0082056c40b097a02b455040b38a320de2056c199079d029e0688444810f158c450404d92d21d0c10d896a8043000c484401989c2388c207400b814e1d240008a4d001601c400c80a7015a008451082210422249c47f89dd1492021c0dc804d022a0f2c0cf85e1129202fc1038a2d1c46160c4fa80b3147e189c5c38d7b01d621f407387a510be224c45e81211bb210fc5598db5179212d2059c68d19d20cb448c409b8de21ba425784ab03ba0ca2043c2210042288402686051b5225a2010c001124e031c25c821d04420844524802106120e3c174860503721d241e58189092e0d4c4a48a4d033e021c2aa81150136098c0598833051a28fc0f18103170e148444089a3192502ce0fe820d16ea28fc43d8b8681370e3c174844908a6341c26a872880431d2416f8a49124e031c10e88ff149a1a6439180b306de06e408a88a3040e026c51684a11a72230c45d87e714de1f4c1818cbf19ea2c7401085648167292449384b9043a088405989f501b60e5c18f831d037200c44fa8a4d1c4613ac51684f909ea15141e740db949229340dc8e23040e28b2059c0c701b628fc32888a301662cb43738b7b084502ce06380db147e19442128614815b0064053800b00e202b4510855d1a2e02cc2e1892706de0e641c783090002036c51f842301df0834334883281b72924526872305be23fc4ee85bd0c4e06e408a8c7f118622ec45f87e714de2cac3e9887f191e0c0c10a864904022d9c0c240b3924e0c9419380dd0e0a28b425083cb033e1bfc5268705145a06e400089a3149204546b340ad814e0064038800b015a02cc68b8325064e17c41e5818b03ba01d406d8e6d009208fc0dc818b03b2) (ReplayFast.packedGroup 6 0x8e4494800d017226fc00f8a23086a022c5e14239876a262400184350171036e1b4808e801b2624121800d148227dc4c4863701b60ebc14b823881b71a1c05c400d801a262403c80db0487044400540db937e1c241b4808f06ce005a03cc079131100364c483b30af239bc270800d01b502e64c480b90486000c29d89bf06762932121c0b912520ce43a540b98a7602e200bc435002d05960b286c505220a4c489423f8c8a191c365406189560182010c1c10041023e0478931047e2bdc4a4423f8eaa1c2449880090e86252a11ec7a9024103c60788246847326fc0018928835b005411c40bb894a02ec261409b87da026a00cccc10bd62c442f38675035a170400c40c587da0314588423b835e2acc69d8c2a8473004c2c788a4846f1a7c26c414588d611bc26b4021828a0082077c0ef004100461358010846b20cc0104017802e0082118c3a3004108be76c8020845b0964010422988f60082113c2c70041087625f80208437306c0104097812e0082107c51f004108361ba802084131214010410382060082048c0910041081e4398020834b069401041fb869600820f9c61b0041027604e802083df18f401041ed96f600820afc15f004107ae6138020822f09ac08b41e784d60b5a0f1cafb0041077e610802083bb16ac01041db84d62c9a027c04f0041076613e802083af09fc01041d584b600820e8c281004107363418020838f095c01041c1859a008202ac26b00a906fe1458020836b0a24010405180a200820d9c68f004106ae1428020833f0a34010419b8d1a00820c8c209004101de1b780770b6d062e0c8892503161bd452441918316292434289bb000622dc4c2418b8eaa26ec38480091ca1062673c8b8680df01bc0e28606830f044452641798a0a05e20c0c255004105e66ce8a9b07ad042e2aa8583021505de11f8241008e018a0b4c3631985059614d829d122501ae328806a812b119c04a80470772039c2e641638e3e3472050c139014204ea042c0850811054e05888b7121503ee53d8abb05ca1cd410884ce816302c449381630162249c02c8164816303ec487857101f6054c05887bd122902c648780b10eb22ffc492415381f6243c3ac892517ae248207dc35b121a0d9c010805912520e7c613836902d2241a058c09301f5016602c808780121c2439583af0869016602c8153010e248434683670041021e1b38ead00b20ebc01081530d060abc76c827b0682021c48a80b108f20da4161408780b21754209817707f6021a0bbc2cf00b2144c247416199d200820adc6eb0dce115430f8a2c82a70abc394414d8d960a5436141458ca20834706412f894204bc3c04141894203a46228b92827f04fc26086b90916038c41b4135877e0082097cd77108904b600a801307b101f607480c700f904a623f83dc8217263464141098b7a33646644107818e160c25080b701d230b416e801d16c20e246b38849108e0c0c2628cf50c9232fc0db8887117a177c25a40f7841a0082078cbab045903ae2c2818081c7160c55d88431a7201c439c86dd0db6197427140db8a5a089429940af835e030421d8d3b023502b61d08350814f1da42ce408f811e1d544a4409b8b7a0f941f58184811f2ba400186f5120d0216409865280f300043a48a4b0eaa2ffc0054037806e16c2038c5811b1100de29885ae8057153c260401989821294251864e802f0b6c6744011805600642bb8017004200444d580371962023403881871ba20dcc291407181a61bd448a403793de00dc19e8335122a010e0018974806f1d6458b89f2802300440158019006e06e41228aad1376010c4db869100e20a7c48781cd0ab101c631980d304f21c4431c896f15e60bac1d9822906bd010e0dc8577021204ba01bc0110032008401b800100860fd40c3816104f1010e4dd802b17ae26da01bc011005600640108759006e01c403c8aad0d22062c2bb8aad0cca02143788bd713021bd45ff89210a36010c27b4089857e20aa042c4dd09b2146c04285dd0de62ffc1d940858cb2242a03cc02100e2034c0a280210eb201e40698aad0d22199c24b8085067a149a042c361162e267203cc361060e2ab2038c759155a062c2bb841d19621d643a4814517fe0ecc1d2806d056237ac08581828093082c06d4037916e00aa008c02b003201e400886f5121d00461f880791bb61c3c2248037181a1d643a484470aee2ab42398011078e0e5c0b9816f01a2056a008c4490092029c17580108093137404d817280230044207828300920fe40b740498bc20f2411382b480230a841328267079613ec00881dc806f3034545849705d20e3c0bb402b8032005c0108089006e26f44fa8049124e00ac49381b90e9229342bb8085145a01c41fa84cd011a32c40c387411ce212b40f7863b130e2aac184814f063502162bb8501177a12ac056863b1ce101c60108a3f0406249c0dc8749000229342bb8a2d00e20c240428aad08920fc404780af06a20d4c15682d701d6380c05a832f130e038c5d340eb87e2137c4eb86ed0dd21422071c7dd0fca210c3d688670c4502be1778e7112a9023e1b7838f016e261a042c749149a06e42bb8aad0d22199c24b8987010a0dbc05b4071955601c44c3408586a2048c73885ce805727ec55689f503721d240008a49149a23fc4ee8577010a261c0158a3f07ea)) (q (ReplayFast.packedGroup 6 0x23c4fd408184d2160c0f98203011a19dc05a80bd019604c406e8c3d0f0205b44228843108e1534595825d10be22f4040828681d707cc1018269011a19dc21586990b7a0f0461f8493091621b415c884314fe2aec533802704de01c42d981db080a160c69c80eb0385076e40b881b046615ec38f85871991012e04681f30c4a189c148829303e60234313862504d2104c004823100060b140e58047144205d451682dd0b06128414a804b13f60bf4047c08f0262037461e878102da21142a68d7e811f09a4004823103960e3413c81db05de0b4c0a3404b840619dc18189fb016a04c406e8c3d030e1e040b6808f04962134421854d00961f4442f85a90d8209d214ac58313ba002411881cb0fba1f9442188670ef61e0467b840101ba038c09886930b3e09e2148c40b05220a4e08889268523138456c8047164506b607c88a281f72aec53d838108a214e407d81ac84bb154c33d825c851f08cc2ce428d944228b4418850108b902660278098806f046c070856114ea02e424980370ca50a2e24f81ac85131d640c5428787aa1792062c6270b7a2e9c3f287e316c22a145388215197e33040628ca70ad50a1628286ce8507011c1dc8aef0ab237242da811c84d309ac134412b8aaa030405d812a847305d403d855d174d074e00181d304710a060698558826704cc078427f8abe141a13ec2590e1503ae36d80ea84d3005c1344279819a228a134c26919d509de24e8d4684e32b7c4098653029909a6118826797ae07ca12ec3eb09d1096e04d84c8802b23fc5168987002a288212cc25903e505160a28d4684b318cc0c54231822226f2117c1a70b0e2b4a0f9c1f3002e26da0f9c755147e1bd411781f280a306cc028422f8eaa22dc51f4229829e071c0b785b7044f07641aa41ff818e224c44a8abb14de2dd40388aaf09920be40ff825a828f18840a38074836b014c0da42259c22062c51f863513e9050625983da80fb031c25080e902822fcc03e884d169e1f9c3f983ef174e0c4440a82990f82386a08ec11d0c1108260f48728812b034c23c820880c3140404a8060802b128400e8d2e802704b400a801307ba0cda10ec741066a325210dc33b17b108662808060841b32cc21b42078972004206bc14f022e18840e780d702d907ce1348920838f013c0b741ad8afa03741c9419f81a6117a022c4390866011423e4199838e03d40a78356816f2aec42180e90b0602dc27286931bcd02de4218a7b01d2160c05b830b178905ae104869e80c312ac030851508ba066423c81ac8227044c3d2415d89f206640d640578296081a006c0570a9609742a0800c80a301440cf403d817e00f206cc15d01b1014e0ae805282b305740ac408f82d6023a0b7c16f011d05c60b8808e82db05b404741ef85b6023a02bc057011d013e027808e839f073c04741cb8396023a0f4c577011d0336066808e81a30344047405180a2023a0a7c14f011d05260a4808e828f051c047414b8296023a0e4c72b093506ee39583ac801f1cac00741ad8e560f3a0a1c72b0285061636f8184820f0ccc0834195870e18420c6c1c1043900b62ea802c81df0704077402b894600aa0bec3c51a65057e1c4817c81eb0bbc1144087810e38f2056c18d010d02a604389b080b31a046274025848a062a006c2e10019007e2b9822e802f0d9c1b4808f004a02a400680090e12007c2bb8017155a02b40f98224802f0d9c054800d001200943848369011e016400081e9075e005c1ad829f133902a60128369011e0d6c1b380a9039a06cc0d685670e86007c0ca80ad82be0834068844e803f021c00f8af7124d02a65568087003e2bdc3a18926804b0da4047835b06ce0094032804f032a02a40ea81cd044e06d2054c369011e00940e48367009e0d6c0ca80a9075e06ec1b3835b06d2023c0ca823102be1d0c57b88a2804b0d6c0ca810f06d2023c1b38259015a086c0e685bf155a009400640ad86d2023c12c8367075e03d40a7814700ea02b40ddc00d03e609ea07ac369011e09641b3815f021e0d4c1ab85bf0302003403a802501ea0c1209ac7491c76003208cc6090a0a037c30340db89c2104c02381191c1a16d40e281ba811b00040c540879cc6021c45c801102be04d404681ef115901360268218810f0d9c04340ad830202b2043c0db1236021c1ad8369132e023c0af88ac810f021c006835b06d2099c4cb426d88ca0ffa06dc087001a164450d8087001a1d1406d41f183e2003206dc18b067e2c5a043c36701b60024043826d048a062c16d8b17089909b619d8008812b146c04a426b8e920032134c0031301099e118808e82e705cc047426586b20c22131c567011d03ee37486ed0e4603ea021c335008509761798aa284b70f84327425985e20bbc12c83b51145096617782f105d222dc44d425785920f2a12ac0091379085e32f84c1042e1c2a124c6df0bae1312111c009061d01e60238bd3012e088c03c85cc848f274432742438b061a64641810b036220dc32f81a31576218c69c886f19ee0e1c32642398082028453c4187987a0d5c1aa81971a89034e069808e801b00340c34225839a06b201ec1a102ca00f46db855e817306dc6db812080230d9c008409382be023a045c50f012900461b58011011d01e630480a0801b22dc4c4800d011601e41d982250772024c20683268117) (q (ReplayFast.packedGroup 6 0x2f405a8dab0056080401b8215006a1a5c0954037835e0ccc420865f0f06218c1db8121191a0384079403584d22aec03881f304020ccc16e85551b56031c0038c87042a02ec5d985a10dbe04ac01f87350f761f341c38250805715540d780c706662e9c5ba87e50f4e218454283b70b5a0a2c643402982ea00144938a2104d202b41188759031623fc0f989dd020e28b407383b9000e00a418488a302960bc402b86211d3a073c0e3402982ea00144938a2111fe09a40f989dd020e28b4205846705ba031c199800b0e460e0407d85030f4a1f7441b88930b7608e410a8cbf0c9208040148c8f005611440b185a518b2193a015c723118622ec3f987f705ce0dfc321876d0c9e093c68f402983e60804063821504d21c8c6d5822f155e132401f85df0c9e02e434b81630c82388200cca21000a249c005817511fe277413480ad000e07cc02f818b0d3200642468a9f00d219c403d80c7005617443ff836d04d20e04014402b83e609a434c848d00d219c433a83e50c4e16f42648993106e210401d8a7f1576040452c80710b350066134805f03161a6400380ad046200144938175144223fc4ee81c103e600642aa80c1035e189c19982dd018a36ac100802a803309a434c8927000e002c0ba88ff13ba07cc03d80c705ba041c0628a2d03fa0814100805100320c2404e8e9d00671d040a784b10a961ca42cb8229039e0f1c03a818106a900ae2aa802b190e132465f85a10136220c53f87830fe6224c01e402b8c4e16f441b8841107a197c53f8783110e218c52c8036803309a434c81f30c4e16f43918345003222ec45f85530fa621fc0c2401984d21a640f986270b7a1c8c1a288bb117e29bc3e9887f04b5001603c811103e600d41f2802b082609a4056823113ba05d43ac818b044a12340028555169620f432f8823110e218c20c8c8d170237342d885a9081205ec1384005891a09a420980ad04621d64112800703e60f940e081cb07960dbc00c8309000a1c8c516850b162a025c4608033189500660e5820f0b6e0e4413c804f031a09b40b94005800e07040e583cb06de123413484130eb2089447f89dd03e60f9418480870066108440e881f0fea2aec5378b2b19761144241816319be320404c80050402006204ccc8104d21c8c00381f30692085458882050c9d021e0e5808704f206b40984097839604ec13c8087843e0772015c02b00f3021c510402b84d202b4118875500f100a60f985bd07ca18ac1348699091a35ac1e8802900d219c433a872303120d1410988bb14de2cac173802b048d01e60f9803507ca18ac2de8269015a08c400381c1082605d402f818b00c6123403c80c90aaa2d2c4c9883d006629c454c4079800607040e583cb026600cc02084210b6e20741848abb0269017e13480ad0eb208c201ac269015a03ac0038079006a09a4056823103820a24087804707720b145e98291012e04740ba8211145a228c16e858307960dbc02f80dd01da04c4066810b190635cc0d8883707fa2aec617405f80be0c5203cc3b5144100d613480ad01d609a405682310006001c0e0828903e6011c01a852515b2277447f81750942160c12182dd0212072c39183cb061204cc2db842f013100d61da8269015a08c40918555000e03240e082890d6607cc4ee88ff02ea090c516803503fa0814100817704222e1c43d888110fa29bc43388bd176602ec64680a718e100d60238269015a08c40918007051201e4013866f06c60c2401a806f032604dc03a85b701f206041aa87290a86056201ac0d903520f1c050402783e616f4134869907821104436887114fe2aec44b8a6704de009c6e28071006a1014245849303b5048e1188003000e070413481cb03be03ac023813b027204cc0cb865704f206440ee817d03ea06640dd4079800e0a240f986250c4e070403c810d822227d2075cbad13e901361728cdf0099032e133808c813f357c0b38122800f02341338111040e001a044c4b9145a20c41424007800e09a40048081837208c2003ca21000e27d4046848d04d2032c0f983e50d6608944ee8009046219dc0408203013e249c38c887510e20dac0e586930d3a1a5c4128a8510ce225c20c842100560224365840100660adc1e580eb0a1613842048adf102e161c67b823281d7002c050813b027209e40cb8129043e04342338336819702340f98269144219dc00389f516ce00241188871112e32740dc40bd881603ec05ac1af0aaa03043d2883710be04842648e370875001e1b58269001208c40dc8207000d023e516828d1779012e49381cb0501001e025800702220206510810f0aba23fc4ee808d04d204540f982030cee05d400582390fba1f943f18a7b15761eb45428a71110e32fc2f280b902ca165436c85c4800f012c08881f3011a189c3128269022a043c1018413001219dc4ee88ff144215740ba800b0472041c3ee87e50fc61f845168a7b15761eb4542886714e2221c2058215049203ec2f483df07da001c04780b50d8e121c2d3820c800f020405e86b909261ccc39c871f070e0e2400340bd997e1b1c2d7869d0d2e06dc2c940b58d261cc4186850c811f161c15c82bf0d76319c13f864d049a1982040c2bf0d821aec2d781a70385012e149841304d20024118804b01d60ee41488003058a072c02388ff144228b425085830102) (ReplayFast.packedGroup 6 0x2662588253038a03f42cb81550339025e27c80ab03f102560f4819e812707a4041407d840e021202cc0171379001e003807c800b01640024091820a0012047c0910009023607b80048113132c002402180420012043c19b000902160fd800481070584002408181de001203fce9b00090126024800480f308d4002407783060012039c53f000901ae035800480db01cc002406987ce0012033c06d0009018e27f800480c3134c002405f8456001202bcb97000901466208004809f07b4002404d9ba20012025c6a7000900fe1518004807b17bc002403996be001201bcde5000900d6658800480671a04002402f8be60012016c20b000900ae2fe80048053180c00240278b960012012c5c90009008e1f9800480270fd400240098ca20012003c5d5000b09a40658033005200140658009001500160658025000a00f4003800984d2032c3aa8032800f00e406582690066013c01280070382049c0008009124e004c4fa80631c4620c451685050d9e037c067819112b608b41a389190069004e0658009124e07cc00981690196013c577800704d200cc0008039003e008c0e985b703d6037c451847903c5008e0038269019600cc00f8413024e070400984e1004621b401389190ac61c9c0ea80f5036a019c08c40278956001c13480cb0066007c023804f15de07040f981790e52135c5d5866f0059008e0f9862704d21a6401280cb0066001c0e08a7f1576299c5c38071080a084440981770ca607f4013400983e600e413480cb0066049c313802511fe004c0d78333017e00bc5168023061200244fa802b0f4a1f7442f8893076e37f45d38dd914ae327407082010ce2193a017c269004a004c2c182ff01d2044a004c41301960ccc0128013035e07cc00382690066049c3138699038223fc00484e1005e1f743f18a7f1576221c5338071080a204c32980370b0e0e24072815f0f2500be28084ab0026032c05f8333021e07cc00382690066049c31382dd0b7a00bc5d381fd013a24643948bbd09ae19bc06a83df0352178c65c8076807300e401ec0cb0222261a01cc1f3002605a40888269019600cc0038013009e0704107801f0072249c06f8283011213841fd8a5b02061d040ea8187077a06d201cc2690196001c00f80250026043c0d78333017e00e4516858305fe03a411d87a51ace153405b849f077209da01cc013019602fc1998025035e043c1348033024e1d6447f81f309c2086403c8225091a00ac3d287dd10be224c08d8121034237f45d38a571bb2038401d820118d6193c33886c28057009413480cb0066001c093848d002602fc19981af038223fc0048a7b00562db411e886b10ca00ec3f38101110e2e9c11f81fd0cde027448c872880572aec53d8025091a004c05f8333035e09a416e81f30a9a155c2a887290cde00ac3d387ab0f5e29944438863005e2e9c361888f007a1cc403f402b94f600942468013017e0ccc0d7826905ba07cc0658009009e001c08d8121034237f4070803b07aa08fc44f87e7007e2e9a011c363002709a4009803300260094134870900020722009c013004600a63aa89dc8027004c06587550015008e3ac827c8027032c0098755130d004e02580cb00a2001c015808d00c2017c3378269004a04540118013022223fa011c26907020b7c01281f318fe19fc46184930fce1fcc01780388027001c0658051005609a41c0804b011a009408a8aab00c2017c0e681b30cde0b7c0f981e9021e0ebc027815b00d201e424680130fba207442f886d112600bc0a6802311861fcc02b402384d2009424686c30d2e1b2c0a6804f000e32ec24180230c8e156c6db845b19a5004e012848d04d20e04391800703e629ec3fa8abb06fe0b9429c8cdf08a20d142418163042203842be869300262eec09e8d1f03ca3154026863f018600a203cc3af01d501a6059808e80c309a4012811503e6189c31a810d0166261c55580611459017e065820900a100ae0f4830902221ca40498103005608a40a783c7044e05c202bc2e503c2190a011c025000e16c40a686cb036e191c01188e0807f080401f87710951012e02580030161012e025805702a607a400381cb01a605cc02f838b14b605ac26e405f81a607a428d8095046d015e3ac804b04b2013c388897a80970a4c02881e9000e072c06983b502e61ca408181d903a2075c52d804b0349014603c804f811a099c01284b9000900f60f9820104d200fc3b4864f0ca61a5c0b18cbd0d86020c2ce4037800e09a40f985bd0d32296407f4035800e135c0a2838b037d00ce0048230804b005c04081f317ae0092015c0d111450066600815d09e5001600c8004805300ec0db80368033088c134400584d202b41188007038200140f989dd11fe28840ba800b124e00643ac818b00520f9431a8a9f00f6031c16e8107145a00ac2a6854f0aa600d401e8309006607f402b836d0d2e013a019c051013a00ca02bc1f3000e1c641b68671009f1ffc2e8403d891a32ec1a2845118d6169401d80378242316c2104035818e230c45d87e714de2cac3248ddc805709a40f98107018e123431a83e5000e2c344c98837108220f432f803b14f62aec0808823110e218c11f84190d6a0212014c9f5077209a405682310eb2062c5108005124e05d447f89dd03e60ccc06382dd020e28b420580290aaa)))) (q (q (ReplayFast.packedGroup 5 0x23fc0118a2d048627ec003800d008e00240e5838d01e20b4c0a3815105de228a011c007001a011c00484e10a1e036c019807f039618240e280f9059200b409b836302660d1c05180a504c90086010800c803b001c035800d83720034135401b8016004e0038759001f2ffc0c5400d801a002c00680b10512001c31681150e190036006807b0512004c007836b000e0024043801d038202340118078801f003c00d8037005227ea00dc0090aba2884394854d1d3a009401f802b07be07f42648a9d0471004e5768006801f00240278083003a1b9c131801a801b1d64009800f040e0032007c007001e002425c80110106007c0278563003500f60088092802702240048013009614042b18573025a0112011c1ab0046014a01cce3b000d00ce0238009145a2b64050807f01b500b6004811e8053045c014802d089d00a608b844f029e114c0048027031e0bbc0a382d30cda079c1ab4023868e19b200ec08d001206cc011401b8dde00940bf400d809200240e0808d048200e430a83dd04421b9c59640078222001c0058007001a001c37a80b0801b02440238072800f003400381b900b1003600381f1000e021400d807d048a02a40c58157001a1ef44d5400d80fa0914054818b02ae0dac17a806700da01a40f780350e5209ec08b814f0ba6113c1a9802d031e1b3400686e90b15006e00381b8802b0e4412b40078052001c1358058800f00a400389fb0109001e0148007010a01f40338069002a1ca401b811700fe014200ac7270065001e042802913f6104c042802904aa1d64524898700fa2884003807b008628b42c180150216320c6b981a3036220dc1fe8abb070e30ba003c085005209540218a2d0b06001c493836b002b011c0218a2d00ce01b41dc807d1442072c1c680150a9a1c9c030803d04f20f7c09880dd025d005601a8741022e015403f8614800f00a4516858300fa288425083b90826261c16e88ff002a007405b82fb01d2154c58187a510be0e1c1c4801b07fa001a021c46701ce050402188a2806701f4033806308d2017a014c057006609aa011c023005100ce019805784361c3a021c2f100ed00ce387875900f6062c021875900fa1c3c03d833512f625c4045897d00da1c2c209818b00d2015c05580330439015e023806d12e201f44bd8069010a1d6429780a7106e320c0e58263071a0154032861505a6015c04d83ca814f011c20985830942062c421877b1dbe100405380dd19ee154c430886314de085c604842708f902ae2c184a10e52018c2a683df027d022e3ac818b0116010e3de8042814f038c20386970d11026e08b81ba80ab015403a814902dd) (ReplayFast.packedGroup 4 0x2642a585b50afa25e41e54011800612e400c80070106021c0e0808d00f206ac23880228017004c00580070012004c4fa800d0512249c25c855d022a00441b5862f0d32277447f801b0a9a3a7432d81ff04e5006e0038013130e00244fa800d0512249c25c855d022a00441b584eb1c4628b401887290cde00dc64e84b1112607dc18480d70dd6025a008c007001227d4246862f0d3223fc25c83af0106153400c81af015e10ec63b823d10be00ec53d8abb02ea039400840198106002474e81c1011a023c02d807880230654323400d803600740038009051200444fa8a211c46007c5168831012a049400c80cf01be01fc006809f123100362828729006a00346ce82d3008200bc5d54019800e1414004803108be01bc0c98919003201d4375825e8023001c00480111de227a2008c011003f001c0438093003e070404680790356008e029834701010086003869900e2123464e86c90a2e19e433982bf051e16ca00ec00700f6002400e8021124e27d45108987035e0a2471188310022001c00489f51c4628b404181c1011a153448c8b6d013a023c42f830909a207da010c07b0e1d0076144801d007a288200ec00700f62bb2006c50502f23674013818f009a026403a40098eaa06e4006800304d6001c01080130512261c00e8a2113ba)) (q (ReplayFast.packedGroup 2 0x22fc43388870b62374c36485170b0e0afc0de4005800e002435980191d3a15340e589f51c4628b431789dd11fe00e40108309113a005443381431ba600142be826104f2006c0d683bc8037072c2db814700ea0d3402e4019800e072c00489f51c4628b434c87290cde00dc64e84b111262aec01c8309029e) (q (ReplayFast.packedGroup 1 0x400182308003001c000800e80071d540dc826b001a004c144800b000600444c3836b000e043c00489f5091a18bc34c88ff075e00642a680051182) (ReplayFast.packedGroup 0 0x2e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h58 h59 h64 h66 h84 h92 h122 h125 h126 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z873 26),Z4118,(R u26 Z873 26),(R u26 Z873 26)⟩,Z1765,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z343 7),Z3791,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1121,(R u101 (R u71 Z1997 71) 101),(R u126 Z2784 126)⟩,⟨⟨Z531,Z3934,Z531,Z531⟩,(R u30 (R u26 Z1305 26) 30),Z2251,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z722 7),Z4044,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1566,Z2385,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3654,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),Z4137,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z1844 u44 44),Z2645⟩,⟨⟨(R u65 Z415 65),Z3833,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1158 71),(R u57 Z2067 57),Z2821⟩,⟨⟨(R Z572 u44 44),Z3954,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1386,Z2267,(R u57 Z3117 57)⟩,⟨⟨Z759,Z4061,Z759,Z759⟩,Z1594,Z2435,Z3427⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3715,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4157,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u37 (R Z1888 u5 5) 37),(R u84 Z2677 84)⟩,⟨⟨Z453,Z3885,Z453,Z453⟩,Z1202,(R (R Z2138 u44 44) u58 58),Z2878⟩,⟨⟨(R Z621 u5 5),Z3973,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1447,(R u101 Z2307 101),(R Z3263 u125 125)⟩,⟨⟨Z787,Z4080,Z787,Z787⟩,Z1623,(R u57 Z2497 57),Z3498⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3759,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1067,Z1931,Z2722⟩,⟨⟨Z496,Z3915,Z496,Z496⟩,(R u57 (R u26 Z1244 26) 57),Z2170,(R u57 Z2927 57)⟩,⟨⟨Z679,Z4010,Z679,Z679⟩,(R u30 (R u26 Z1505 26) 30),Z2359,(R u128 Z3310 128)⟩,⟨⟨(R u1 Z814 1),Z4101,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1723,Z2560,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),Z4123,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1791,Z2604⟩,⟨⟨(R u71 Z363 71),Z3803,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1126 u94 94),Z2023,(R u126 Z2794 126)⟩,⟨⟨Z541,Z3941,Z541,Z541⟩,Z1355,Z2255,Z3052⟩,⟨⟨(R u71 Z733 71),Z4049,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1572,Z2394,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4142,Z958,Z958⟩,Z1858,Z2649⟩,⟨⟨(R u65 Z424 65),Z3840,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),Z2086,Z2850⟩,⟨⟨Z577,Z3959,Z577,Z577⟩,(R Z1390 u92 92),Z2272,(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z768,Z4066,Z768,Z768⟩,Z1603,(R (R Z2456 u44 44) u64 64),Z3434⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3721,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4162,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u101 Z1892 101),(R u84 Z2683 84)⟩,⟨⟨(R u26 Z459 26),Z3897,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u84 Z1213 84),(R (R Z2143 u44 44) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z629,Z3977,Z629,Z629⟩,Z1473,(R u101 Z2320 101),(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨Z795,Z4086,Z795,Z795⟩,(R u128 Z1652 128),(R u121 Z2519 121),Z3505⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3763,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1075 u69 69),(R u101 Z1936 101),(R u101 Z2742 101)⟩,⟨⟨Z503,Z3921,Z503,Z503⟩,(R u121 Z1274 121),(R (R Z2195 u44 44) u59 59),(R u121 Z2937 121)⟩,⟨⟨Z689,Z4014,Z689,Z689⟩,(R u30 (R u26 Z1512 26) 30),(R u126 Z2367 126),Z3319⟩,⟨⟨(R u1 Z827 1),Z4105,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1728,(R Z2566 u58 58),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z4127,Z917,Z917⟩,Z1817,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z367 71),Z3823,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1135 7),Z2030,Z2802⟩,⟨⟨Z547,Z3946,Z547,Z547⟩,(R Z1365 u59 59),Z2259,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨(R u71 Z742 71),Z4053,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1581,Z2411,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),Z4147,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1864,Z2655⟩,⟨⟨(R u65 Z431 65),Z3866,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1174 71),(R u121 Z2102 121),Z2857⟩,⟨⟨(R Z593 u92 92),Z3965,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u26 Z1395 26),(R u37 Z2278 37),Z3231⟩,⟨⟨Z773,Z4070,Z773,Z773⟩,(R u30 Z1607 30),(R (R Z2461 u44 44) u64 64),Z3443⟩⟩,⟨⟨⟨Z293,Z3742,Z293,Z293⟩,(R Z1044 u5 5),(R u101 Z1899 101),(R u84 Z2689 84)⟩,⟨⟨Z473,Z3905,Z473,Z473⟩,(R u84 Z1221 84),Z2154,(R u128 Z2896 128)⟩,⟨⟨Z637,Z4002,Z637,Z637⟩,(R (R Z1495 u94 94) u125 125),Z2333,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z799,Z4090,Z799,Z799⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121),Z3534⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3778,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u30 Z1087 30),(R u101 Z1940 101),Z2754⟩,⟨⟨Z515,Z3925,Z515,Z515⟩,(R u121 Z1280 121),Z2214,(R u121 Z2944 121)⟩,⟨⟨(R Z703 u94 94),Z4036,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1554,(R u126 Z2371 126),Z3323⟩,⟨⟨(R u65 Z847 65),Z4109,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1749,Z2577,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4133,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z1839 u44 44),Z2641⟩,⟨⟨Z386,Z3829,Z386,Z386⟩,(R u7 Z1146 7),Z2056,Z2811⟩,⟨⟨(R Z568 u44 44),Z3950,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1379,Z2263,Z3086⟩,⟨⟨(R u71 Z749 71),Z4057,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1586,Z2424,Z3390⟩⟩,⟨⟨⟨Z156,Z3708,Z156,Z156⟩,⟨(R u84 Z1006 84),Z4152,(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z1868,Z2664⟩,⟨⟨Z444,Z3881,Z444,Z444⟩,Z1186,Z2117,Z2865⟩,⟨⟨(R Z597 u92 92),Z3969,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u26 Z1406 26),(R u37 Z2294 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z777,Z4074,Z777,Z777⟩,Z1612,Z2483,Z3460⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3753,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1056,(R u37 Z1907 37),Z2694⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z3909,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,Z1232,(R Z2166 u122 122),(R u57 Z2923 57)⟩,⟨⟨(R Z647 u69 69),Z4006,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1499 u125 125),(R Z2353 u62 62),(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z806,Z4095,Z806,Z806⟩,(R u101 (R u65 Z1698 65) 101),Z2545,Z3547⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3784,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1106,(R u37 (R u7 Z1971 7) 37),Z2769⟩,⟨⟨Z523,Z3930,Z523,Z523⟩,(R u30 (R u26 Z1293 26) 30),Z2220,(R u121 Z3028 121)⟩,⟨⟨(R u7 Z713 7),Z4040,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1560,(R u126 Z2375 126),Z3328⟩,⟨⟨(R u65 Z856 65),Z4114,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1760 u66 66),Z2586,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z882 26),Z4119,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1773,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z344 7),Z3792,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1123 u94 94),(R u101 (R u71 Z1999 71) 101),(R u126 Z2788 126)⟩,⟨⟨Z535,Z3937,Z535,Z535⟩,(R (R u26 Z1312 26) u58 58),Z2252,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z723 7),Z4045,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1568,Z2388,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),Z4139,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1846,Z2646⟩,⟨⟨(R u65 Z418 65),Z3835,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1161 71),(R u57 Z2070 57),Z2824⟩,⟨⟨Z573,Z3955,Z573,Z573⟩,Z1387,Z2268,(R u57 Z3118 57)⟩,⟨⟨Z762,Z4062,Z762,Z762⟩,Z1595,Z2437,Z3430⟩⟩,⟨⟨⟨Z185,Z3716,Z185,Z185⟩,⟨(R u84 Z1019 84),Z4158,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u101 Z1889 101),(R u84 Z2680 84)⟩,⟨⟨(R u26 Z454 26),Z3886,(R u26 Z454 26),(R u26 Z454 26)⟩,(R Z1203 u20 20),(R (R Z2140 u44 44) u58 58),(R Z2880 u64 64)⟩,⟨⟨(R Z625 u5 5),Z3974,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u30 Z1449 30),(R u101 Z2311 101),(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z788,Z4082,Z788,Z788⟩,(R Z1631 u64 64),(R u57 Z2499 57),Z3500⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3760,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1072 u69 69),(R u101 Z1932 101),(R u101 Z2729 101)⟩,⟨⟨Z497,Z3916,Z497,Z497⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2191 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z680,Z4011,Z680,Z680⟩,(R u30 (R u26 Z1506 26) 30),(R u126 Z2361 126),(R u128 Z3315 128)⟩,⟨⟨(R u1 Z817 1),Z4102,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1724,(R Z2562 u58 58),Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3616,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z894 84),Z4124,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1799,Z2606⟩,⟨⟨(R u71 Z364 71),Z3805,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1127 u94 94),Z2025,(R u126 Z2796 126)⟩,⟨⟨Z544,Z3943,Z544,Z544⟩,Z1358,Z2256,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z736 71),Z4050,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1574,Z2401,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z4143,Z961,Z961⟩,Z1859,Z2650⟩,⟨⟨(R u65 Z427 65),Z3841,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1169 71),(R u121 Z2093 121),Z2853⟩,⟨⟨Z579,Z3961,Z579,Z579⟩,(R Z1391 u92 92),Z2274,Z3211⟩,⟨⟨Z769,Z4067,Z769,Z769⟩,Z1604,(R Z2457 u44 44),Z3436⟩⟩,⟨⟨⟨Z247,Z3722,Z247,Z247⟩,⟨Z1023,Z4164,Z1023,Z1023⟩,(R u101 Z1895 101),(R u84 Z2686 84)⟩,⟨⟨(R u26 Z460 26),Z3898,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u84 Z1215 84),Z2144,(R Z2885 u64 64)⟩,⟨⟨Z631,Z3979,Z631,Z631⟩,Z1487,(R Z2325 u125 125),(R u128 Z3295 128)⟩,⟨⟨Z796,Z4087,Z796,Z796⟩,(R (R Z1653 u92 92) u94 94),(R u121 Z2523 121),Z3506⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3764,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,(R u101 Z1937 101),(R u101 Z2745 101)⟩,⟨⟨Z509,Z3922,Z509,Z509⟩,(R u121 Z1276 121),Z2198,(R u121 Z2938 121)⟩,⟨⟨(R Z699 u94 94),Z4016,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 (R u26 Z1517 26) 30),Z2368,Z3320⟩,⟨⟨(R u65 Z840 65),Z4106,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1729,(R Z2567 u58 58),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z4130,Z932,Z932⟩,Z1818,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z368 71),Z3826,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1137 7),Z2031,Z2806⟩,⟨⟨Z551,Z3947,Z551,Z551⟩,(R Z1366 u59 59),Z2260,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z745 71),Z4054,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1582,Z2412,Z3385⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨(R u84 Z1000 84),Z4148,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1865,Z2658⟩,⟨⟨Z436,Z3868,Z436,Z436⟩,(R u71 Z1175 71),(R u121 Z2106 121),Z2859⟩,⟨⟨Z594,Z3966,Z594,Z594⟩,(R u26 Z1397 26),(R u37 Z2281 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z774,Z4071,Z774,Z774⟩,(R u30 Z1608 30),(R u128 Z2467 128),Z3445⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3745,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R Z1046 u5 5),(R u101 Z1901 101),(R u84 Z2691 84)⟩,⟨⟨Z479,Z3906,Z479,Z479⟩,(R u84 Z1225 84),Z2156,(R u128 Z2900 128)⟩,⟨⟨Z638,Z4003,Z638,Z638⟩,(R (R Z1496 u94 94) u125 125),Z2340,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z801,Z4091,Z801,Z801⟩,(R u37 (R u1 Z1677 1) 37),Z2537,Z3540⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3780,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 Z1091 30),(R u101 Z1941 101),Z2757⟩,⟨⟨Z519,Z3926,Z519,Z519⟩,(R u30 (R u26 Z1289 26) 30),Z2217,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z704 u94 94),Z4037,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1557,(R u126 Z2372 126),Z3324⟩,⟨⟨(R u65 Z849 65),Z4110,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1750,Z2579,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z944 84),Z4134,(R u84 Z944 84),(R u84 Z944 84)⟩,(R Z1840 u44 44),Z2642⟩,⟨⟨Z387,Z3830,Z387,Z387⟩,(R u7 Z1148 7),Z2058,Z2813⟩,⟨⟨(R Z569 u44 44),Z3951,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1381,Z2264,(R u128 Z3095 128)⟩,⟨⟨(R u71 Z751 71),Z4058,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1590,Z2432,Z3422⟩⟩,⟨⟨⟨Z159,Z3710,Z159,Z159⟩,⟨(R u84 Z1008 84),Z4153,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1869,(R Z2671 u20 20)⟩,⟨⟨Z447,Z3882,Z447,Z447⟩,Z1191,Z2122,Z2866⟩,⟨⟨(R Z598 u92 92),Z3970,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u26 Z1407 26),(R u37 Z2296 37),(R Z3237 u59 59)⟩,⟨⟨Z778,Z4075,Z778,Z778⟩,Z1614,Z2488,Z3467⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3754,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1058,(R u37 Z1910 37),Z2700⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z3910,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,Z1235,(R Z2167 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R Z651 u69 69),Z4007,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 (R u26 Z1501 26) 30),(R Z2354 u62 62),(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z808,Z4096,Z808,Z808⟩,(R u101 (R u65 Z1703 65) 101),Z2548,Z3550⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3786,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1109,(R u37 (R u7 Z1973 7) 37),Z2772⟩,⟨⟨Z525,Z3931,Z525,Z525⟩,(R u30 (R u26 Z1299 26) 30),Z2221,(R u121 Z3029 121)⟩,⟨⟨(R u7 Z714 7),Z4041,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1562,Z2377,Z3331⟩,⟨⟨Z859,Z4115,Z859,Z859⟩,(R Z1761 u66 66),(R Z2588 u122 122),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z884 26),Z4120,(R u26 Z884 26),(R u26 Z884 26)⟩,Z1787,Z2594⟩,⟨⟨(R u71 Z361 71),Z3795,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1124 u94 94),(R u101 (R u71 Z2000 71) 101),(R u126 Z2790 126)⟩,⟨⟨Z538,Z3938,Z538,Z538⟩,Z1341,Z2253,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z725 7),Z4046,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1569,Z2389,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),Z4140,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1852,Z2647⟩,⟨⟨(R u65 Z421 65),Z3837,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1163 71),(R u57 Z2074 57),Z2843⟩,⟨⟨Z574,Z3956,Z574,Z574⟩,(R Z1388 u92 92),Z2269,(R u57 Z3123 57)⟩,⟨⟨Z764,Z4064,Z764,Z764⟩,Z1597,Z2439,Z3432⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3718,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4159,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u101 Z1890 101),Z2681⟩,⟨⟨Z455,Z3895,Z455,Z455⟩,(R Z1205 u20 20),(R (R Z2141 u44 44) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z626,Z3975,Z626,Z626⟩,(R u30 Z1450 30),(R u101 Z2313 101),(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨Z790,Z4084,Z790,Z790⟩,(R u128 Z1641 128),(R u57 Z2503 57),Z3501⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3761,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1073 u69 69),(R u101 Z1933 101),(R u101 Z2732 101)⟩,⟨⟨Z499,Z3918,Z499,Z499⟩,(R u57 Z1248 57),(R (R Z2193 u44 44) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z683,Z4012,Z683,Z683⟩,(R u30 Z1508 30),Z2362,Z3317⟩,⟨⟨(R u1 Z823 1),Z4103,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1726,(R Z2563 u58 58),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),Z4125,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1813,Z2613⟩,⟨⟨(R u71 Z365 71),Z3806,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1128 u94 94),Z2028,(R u126 Z2797 126)⟩,⟨⟨Z545,Z3944,Z545,Z545⟩,(R Z1363 u59 59),Z2257,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z739 71),Z4051,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1578,Z2408,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z4144,Z969,Z969⟩,Z1860,Z2652⟩,⟨⟨(R u65 Z428 65),Z3854,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1171 71),(R u121 Z2096 121),Z2855⟩,⟨⟨Z581,Z3963,Z581,Z581⟩,(R Z1392 u92 92),Z2275,Z3225⟩,⟨⟨Z770,Z4068,Z770,Z770⟩,Z1605,(R (R Z2458 u44 44) u64 64),Z3437⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3724,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1030,Z4166,Z1030,Z1030⟩,(R u101 Z1896 101),Z2687⟩,⟨⟨Z467,Z3901,Z467,Z467⟩,(R u84 Z1219 84),Z2145,(R u128 Z2887 128)⟩,⟨⟨Z632,Z4000,Z632,Z632⟩,Z1490,Z2329,(R u128 Z3297 128)⟩,⟨⟨Z797,Z4088,Z797,Z797⟩,Z1659,(R u121 Z2525 121),Z3521⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3775,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1078 30),(R u101 Z1938 101),(R Z2748 u125 125)⟩,⟨⟨Z512,Z3923,Z512,Z512⟩,(R u121 Z1277 121),Z2205,(R u121 Z2942 121)⟩,⟨⟨(R Z701 u94 94),Z4034,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R u30 Z1524 30) u62 62),(R u126 Z2369 126),Z3321⟩,⟨⟨(R u65 Z843 65),Z4107,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1732,Z2568,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z4131,Z935,Z935⟩,Z1822,Z2630⟩,⟨⟨(R u71 Z369 71),Z3827,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1139 7),Z2054,Z2807⟩,⟨⟨Z552,Z3948,Z552,Z552⟩,(R Z1367 u59 59),Z2261,(R u128 Z3083 128)⟩,⟨⟨(R u71 Z746 71),Z4055,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1584,Z2420,Z3386⟩⟩,⟨⟨⟨Z152,Z3703,Z152,Z152⟩,⟨(R u84 Z1002 84),Z4149,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1866,Z2659⟩,⟨⟨Z440,Z3875,Z440,Z440⟩,Z1177,(R u121 Z2109 121),Z2862⟩,⟨⟨(R Z595 u92 92),Z3967,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u26 Z1398 26),(R u37 Z2285 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z775,Z4072,Z775,Z775⟩,(R u30 Z1609 30),(R u128 Z2473 128),Z3446⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3749,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1051,(R u101 (R Z1904 u69 69) 101),(R u84 Z2692 84)⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z3907,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,(R u84 Z1226 84),Z2158,(R u128 Z2905 128)⟩,⟨⟨Z641,Z4004,Z641,Z641⟩,(R (R Z1497 u94 94) u125 125),Z2342,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨Z802,Z4092,Z802,Z802⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3545⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3782,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1099,Z1958,Z2765⟩,⟨⟨Z520,Z3927,Z520,Z520⟩,(R u26 Z1290 26),Z2218,(R u121 Z3026 121)⟩,⟨⟨Z705,Z4038,Z705,Z705⟩,Z1558,Z2373,Z3325⟩,⟨⟨(R u65 Z851 65),Z4111,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1752,Z2580,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z4135,(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z1842 u44 44),Z2643⟩,⟨⟨(R u1 Z389 1),Z3831,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1149 7),Z2061,Z2815⟩,⟨⟨(R Z570 u44 44),Z3952,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1384,Z2265,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z754,Z4059,Z754,Z754⟩,Z1591,Z2433,Z3424⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3712,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1012 84),Z4154,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z1870,Z2675⟩,⟨⟨(R u26 Z450 26),Z3883,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1197,Z2124,Z2869⟩,⟨⟨Z599,Z3971,Z599,Z599⟩,(R u26 Z1410 26),Z2299,(R u128 Z3243 128)⟩,⟨⟨Z779,Z4076,Z779,Z779⟩,(R u30 Z1617 30),(R u57 Z2490 57),Z3469⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3756,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1060,(R u37 Z1911 37),(R u37 Z2712 37)⟩,⟨⟨Z493,Z3913,Z493,Z493⟩,(R u57 (R u26 Z1239 26) 57),(R Z2168 u122 122),(R u57 Z2925 57)⟩,⟨⟨Z652,Z4008,Z652,Z652⟩,(R u30 Z1502 30),Z2356,(R u128 Z3308 128)⟩,⟨⟨Z809,Z4097,Z809,Z809⟩,(R u101 (R u65 Z1704 65) 101),Z2551,Z3563⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3787,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1112,(R u37 (R u7 Z1974 7) 37),(R Z2778 u62 62)⟩,⟨⟨Z526,Z3932,Z526,Z526⟩,(R u30 (R u26 Z1300 26) 30),Z2222,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z716 7),Z4042,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1563,Z2382,Z3333⟩,⟨⟨Z864,Z4116,Z864,Z864⟩,(R Z1762 u66 66),(R Z2589 u122 122),Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u20 20),Z4121,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1788,Z2597⟩,⟨⟨(R u71 Z362 71),Z3801,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1125,Z2011,(R u126 Z2793 126)⟩,⟨⟨Z540,Z3939,Z540,Z540⟩,Z1349,Z2254,Z3050⟩,⟨⟨Z728,Z4047,Z728,Z728⟩,Z1571,Z2392,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3660,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z4141,Z954,Z954⟩,Z1853,Z2648⟩,⟨⟨(R u65 Z422 65),Z3839,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1165 71),(R u57 Z2076 57),Z2845⟩,⟨⟨Z576,Z3957,Z576,Z576⟩,(R Z1389 u92 92),Z2270,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z765,Z4065,Z765,Z765⟩,Z1598,Z2444,Z3433⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3719,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4161,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u101 Z1891 101),(R u84 Z2682 84)⟩,⟨⟨(R u26 Z456 26),Z3896,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u84 Z1209 84),(R Z2142 u58 58),(R Z2883 u64 64)⟩,⟨⟨Z628,Z3976,Z628,Z628⟩,(R u30 Z1451 30),(R u101 Z2317 101),(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z791,Z4085,Z791,Z791⟩,(R u128 Z1642 128),(R u121 Z2516 121),Z3503⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3762,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1074 u69 69),(R u101 Z1934 101),(R u101 Z2736 101)⟩,⟨⟨Z500,Z3920,Z500,Z500⟩,(R u57 Z1254 57),(R (R Z2194 u44 44) u59 59),(R u121 Z2936 121)⟩,⟨⟨Z685,Z4013,Z685,Z685⟩,(R u30 (R u26 Z1511 26) 30),(R u126 Z2365 126),Z3318⟩,⟨⟨(R u1 Z825 1),Z4104,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1727,(R Z2565 u58 58),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z915 u66 66) u90 90),Z4126,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,Z1814,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z366 71),Z3810,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1129,Z2029,(R u126 Z2799 126)⟩,⟨⟨Z546,Z3945,Z546,Z546⟩,(R Z1364 u59 59),Z2258,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z740 71),Z4052,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1580,Z2409,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),Z4146,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1861,Z2653⟩,⟨⟨(R u65 Z430 65),Z3861,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1172 71),(R u121 Z2100 121),Z2856⟩,⟨⟨Z585,Z3964,Z585,Z585⟩,Z1393,Z2276,Z3226⟩,⟨⟨Z771,Z4069,Z771,Z771⟩,Z1606,(R (R Z2460 u44 44) u64 64),Z3439⟩⟩,⟨⟨⟨Z287,Z3733,Z287,Z287⟩,Z1038,(R u101 Z1898 101),(R u84 Z2688 84)⟩,⟨⟨Z470,Z3902,Z470,Z470⟩,(R u84 Z1220 84),Z2150,(R u128 Z2894 128)⟩,⟨⟨Z635,Z4001,Z635,Z635⟩,(R Z1494 u94 94),Z2330,(R u128 Z3299 128)⟩,⟨⟨Z798,Z4089,Z798,Z798⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2529 121),Z3524⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3776,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1081 30),(R u101 Z1939 101),Z2753⟩,⟨⟨Z514,Z3924,Z514,Z514⟩,(R u121 Z1279 121),Z2211,(R u121 Z2943 121)⟩,⟨⟨(R Z702 u94 94),Z4035,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1553,Z2370,Z3322⟩,⟨⟨(R u65 Z845 65),Z4108,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1735,Z2573,Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3644,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z938 u20 20),Z4132,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1831,Z2632⟩,⟨⟨(R u71 Z370 71),Z3828,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1143 7),Z2055,Z2808⟩,⟨⟨Z563,Z3949,Z563,Z563⟩,Z1378,Z2262,(R u128 Z3084 128)⟩,⟨⟨(R u71 Z748 71),Z4056,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1585,Z2421,Z3388⟩⟩,⟨⟨⟨Z154,Z3707,Z154,Z154⟩,⟨(R u84 Z1003 84),Z4150,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1867,Z2661⟩,⟨⟨(R u26 Z443 26),Z3880,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1182,Z2112,Z2863⟩,⟨⟨(R Z596 u92 92),Z3968,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1400,(R u37 Z2291 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z776,Z4073,Z776,Z776⟩,Z1611,(R u128 Z2481 128),Z3454⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3752,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1054,Z1905,(R u84 Z2693 84)⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z3908,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,(R u84 Z1227 84),(R Z2164 u122 122),Z2908⟩,⟨⟨Z644,Z4005,Z644,Z644⟩,(R (R Z1498 u94 94) u125 125),Z2344,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z803,Z4094,Z803,Z803⟩,(R u101 (R u65 Z1692 65) 101),Z2544,Z3546⟩⟩,⟨⟨⟨Z334,Z3783,Z334,Z334⟩,Z1103,(R u37 (R u7 Z1962 7) 37),Z2766⟩,⟨⟨Z522,Z3928,Z522,Z522⟩,(R u26 Z1291 26),Z2219,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z710 7),Z4039,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1559,(R u126 Z2374 126),Z3327⟩,⟨⟨(R u65 Z853 65),Z4113,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1755,Z2583,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3653,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z4136,(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z1843 u44 44),Z2644⟩,⟨⟨(R u1 Z398 1),Z3832,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1151,Z2064,Z2817⟩,⟨⟨(R Z571 u44 44),Z3953,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1385,Z2266,(R u57 Z3116 57)⟩,⟨⟨Z758,Z4060,Z758,Z758⟩,Z1592,Z2434,Z3425⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3713,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4155,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u37 Z1876 37),Z2676⟩,⟨⟨(R u26 Z452 26),Z3884,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1198,Z2135,Z2875⟩,⟨⟨(R Z620 u5 5),Z3972,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1413,(R u101 Z2304 101),(R u128 Z3246 128)⟩,⟨⟨Z785,Z4078,Z785,Z785⟩,(R u30 Z1620 30),(R u57 Z2493 57),Z3488⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3758,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1064,(R u37 Z1913 37),(R u37 Z2719 37)⟩,⟨⟨Z494,Z3914,Z494,Z494⟩,(R u57 (R u26 Z1242 26) 57),(R Z2169 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z674,Z4009,Z674,Z674⟩,(R u30 Z1503 30),(R u126 Z2358 126),(R u128 Z3309 128)⟩,⟨⟨Z811,Z4098,Z811,Z811⟩,Z1712,Z2557,Z3564⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3789,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1118,(R u101 (R u71 Z1988 71) 101),(R u126 Z2781 126)⟩,⟨⟨Z529,Z3933,Z529,Z529⟩,(R u26 Z1302 26),Z2250,(R u121 Z3038 121)⟩,⟨⟨(R u7 Z720 7),Z4043,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1565,Z2383,Z3335⟩,⟨⟨(R u26 Z869 26),Z4117,(R u26 Z869 26),(R u26 Z869 26)⟩,(R Z1763 u66 66),(R Z2591 u122 122),Z3604⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
