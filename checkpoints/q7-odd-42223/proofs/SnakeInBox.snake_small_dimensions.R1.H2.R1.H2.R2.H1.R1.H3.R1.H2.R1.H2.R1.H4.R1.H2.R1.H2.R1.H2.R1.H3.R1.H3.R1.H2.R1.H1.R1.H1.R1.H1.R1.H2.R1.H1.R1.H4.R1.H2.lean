import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (lf 55528088969251) (lf 14295801989) (lf 109412288176133265261609002)) (node (node (lf 647185) (lf 15435874311) (lf 647185) (lf 647185)) (lf 92919941079177) (lf 1958095) (lf 2056403)) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 4362477609) (lf 14564384921) (lf 3227907)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 12953493661) (lf 1585318751787155488) (lf 3473717))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (lf 99517145063587) (lf 14564237449) (lf 893005)) (node (node (lf 2214731789) (lf 117657945423896) (lf 2214731789) (lf 2214731789)) (lf 10994736874783114616866) (lf 14698602707) (lf 2097368)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 14832853147) (lf 3195149)) (node (lf 6375858207) (lf 69823216705583) (lf 57731139018789) (lf 3440961))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (lf 8412526040113556504708) (lf 1794253) (lf 7449927727)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 121510599237829) (lf 16846250171)) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1387137825643986964) (lf 761885) (lf 3408153)) (node (lf 2214830105) (lf 140200551833759) (lf 61029808365639) (lf 3277139))) (node (node (node (lf 10268778629) (lf 12214919222) (lf 10268778629) (lf 10268778629)) (lf 6715398561535624495238) (lf 7315628109) (lf 1657385143260479536)) (node (node (lf 46731190509587) (lf 139649252048936) (lf 46731190509587) (lf 46731190509587)) (lf 12819226791) (lf 119311441649815) (lf 141304358985967)) (node (node (lf 88520954929289) (lf 15435874371) (lf 88520954929289) (lf 88520954929289)) (lf 104465887019174) (lf 140202699612375) (lf 3309861)) (node (lf 2885984291) (lf 581699) (lf 7047258153) (lf 3342687)))) (node (node (node (node (lf 548899) (lf 3457387) (lf 548899) (lf 548899)) (lf 29140078370853) (lf 8412670172895966150788) (lf 16040943787)) (node (node (lf 1187975) (lf 85772107743256) (lf 1187975) (lf 1187975)) (lf 8560081976655523119240) (lf 14027432081) (lf 1728691)) (node (node (lf 99516339658901) (lf 13893009460) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 1777817) (lf 3293443)) (node (node (lf 121506572230805) (lf 139652339056726) (lf 121506572230805) (lf 121506572230805)) (lf 105565599924380) (lf 7181475939) (lf 3408183))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (lf 125906229436579) (lf 1044949476048404616) (lf 59930162339885)) (node (node (lf 3288473609) (lf 92369446043676) (lf 3288473609) (lf 3288473609)) (lf 129205167022243) (lf 46734814781461) (lf 2056315)) (node (node (lf 47830836387863) (lf 139650191573046) (lf 47830836387863) (lf 47830836387863)) (lf 12282405043) (lf 14698569883) (lf 3211535)) (node (lf 10671579287) (lf 96111964126363120197550110) (lf 13134550210374361710628) (lf 3547567))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (lf 56628003282983) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 972894631594852500) (lf 25502367852)) (node (node (lf 18143619768341) (lf 117660629778496) (lf 18143619768341) (lf 18143619768341)) (lf 12148056213) (lf 121510733455517) (lf 3522841)) (node (lf 35736342700049) (lf 35738356162593) (lf 108202919607636519910162470) (lf 3473749))) (node (node (node (lf 11342585993) (lf 12886007872) (lf 11342585993) (lf 11342585993)) (lf 26940786663461) (lf 15906513101) (lf 1007735)) (node (node (lf 46731190542357) (lf 105564659515436) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622125) (lf 999917878962077846) (lf 141304358756543)) (node (node (lf 972865490711134344) (lf 14227767375) (lf 972865490711134344) (lf 972865490711134344)) (lf 1531963) (lf 1144036915530023070) (lf 3424553)) (node (lf 6644129827) (lf 1630403) (lf 1908967) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 15503909063) (lf 7315742821)) (node (node (lf 1302663) (lf 100065759117336) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 6107603027) (lf 8523800631)) (node (node (lf 117110136316053) (lf 126455917625396) (lf 117110136316053) (lf 117110136316053)) (lf 106114751733905) (lf 6241869851) (lf 3482023)) (node (lf 2214846487) (lf 35738356244511) (lf 15504023779) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (lf 99517145063557) (lf 647245) (lf 130307833233580)) (node (node (lf 5436219409) (lf 102265050841116) (lf 5436219409) (lf 5436219409)) (lf 1053944579064422562) (lf 12544200348022960848916) (lf 1007675)) (node (node (lf 100615582834835) (lf 12482895930) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 761947) (lf 3326223)) (node (lf 14966841503) (lf 106115691405495) (lf 128108474179749) (lf 3211591))) (node (node (node (lf 1630343) (lf 10470088732) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 1679437) (lf 1144045712696787118)) (node (node (lf 10403111059) (lf 11274838056) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 52232641470487) (lf 25502253148)) (node (node (lf 10330320810210796666888) (lf 1695811) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 65425170161703) (lf 121510263619740) (lf 3326235)) (node (lf 88521357631641) (lf 1441187619047604256) (lf 1071984270166999206) (lf 3408215))) (node (node (node (lf 24740957921293) (lf 1105999) (lf 24740957921293) (lf 24740957921293)) (lf 26940786647049) (lf 1695823) (lf 1007715)) (node (node (lf 29139004465157) (lf 13892943916) (lf 29139004465157) (lf 29139004465157)) (lf 4362477615) (lf 48934106603545) (lf 1153061709118423230)) (node (node (lf 50031738724379) (lf 15301640271) (lf 50031738724379) (lf 50031738724379)) (lf 9224227823600260169882) (lf 6376071249) (lf 3309867)) (node (lf 15235063971) (lf 55531042086981) (lf 15638241449) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 13356277897) (lf 7315742765)) (node (node (lf 1695919) (lf 13087473688) (lf 1695919) (lf 1695919)) (lf 58826892337187) (lf 102157552558725185994768402) (lf 13798732086115580952630)) (node (node (lf 117110136283269) (lf 12214362166) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 104576584825608357357961242) (lf 3211529)) (node (lf 4228112411) (lf 69823350956087) (lf 15504007331) (lf 3309887))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 876611) (lf 7449960551)) (node (node (lf 14026940553) (lf 10469629980) (lf 14026940553) (lf 14026940553)) (lf 11068532859376786292772) (lf 119311307530389) (lf 8255135803)) (node (node (lf 118209782161559) (lf 125356808634426) (lf 118209782161559) (lf 118209782161559)) (lf 12550824083) (lf 761941) (lf 3211543)) (node (lf 35736342749209) (lf 140200686117047) (lf 1062975421309026468) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 11543830572) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 100617059360931) (lf 5436448781) (lf 7449747505)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 103367511432038939215151126) (lf 14093884496544902529086)) (node (node (lf 10330573015638421454856) (lf 14362001475) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437512784544503578646) (lf 8523604055) (lf 3522847)) (node (lf 106113677861009) (lf 141300197744817) (lf 1908841) (lf 3359067))) (node (node (node (lf 9887797121270329483268) (lf 14362001415) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 89464347790445215167578120) (lf 909391) (lf 811059)) (node (node (lf 83418980732527781374738436) (lf 126455380754476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416605713) (lf 14564384981) (lf 17249059008)) (node (node (lf 102814874558611) (lf 17046683727) (lf 102814874558611) (lf 102814874558611)) (lf 12550840493) (lf 5973352481) (lf 3178801)) (node (lf 15235113123) (lf 11953940561512599404548) (lf 7449976939) (lf 3539301))))) (node (node (node (node (node (lf 286725) (lf 3506535) (lf 286725) (lf 286725)) (lf 29140078338083) (lf 15369543813) (lf 16040960235)) (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (lf 128104447402149) (lf 1712209) (lf 2056371)) (node (node (lf 117108525670547) (lf 12080144436) (lf 117108525670547) (lf 117108525670547)) (lf 3288670225) (lf 1777877) (lf 3252619)) (node (node (lf 10478164982626875818004) (lf 139652204838996) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12953428125) (lf 1585317652275527712) (lf 3506485))) (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (lf 125905424130211) (lf 15637979273) (lf 892973)) (node (node (lf 3288473613) (lf 125354526933016) (lf 3288473613) (lf 3288473613)) (lf 10994736881380318601250) (lf 14430134419) (lf 1900760)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 14967070931) (lf 3244301)) (node (lf 86441664369572614550798358) (lf 69823216705567) (lf 59930162274341) (lf 3473729))) (node (node (node (lf 73735) (lf 3441023) (lf 73735) (lf 73735)) (lf 1368103) (lf 1925325) (lf 8523735087)) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (lf 8707655931444491223180) (lf 119311307415701) (lf 1144052309766652090)) (node (node (lf 7895918115861830975622) (lf 12885549120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387137825643986964) (lf 6241820749) (lf 3424537)) (node (lf 35736342732817) (lf 7084410014100092207262) (lf 61029808136231) (lf 3375445))) (node (node (node (lf 11342520453) (lf 12482723847) (lf 11342520453) (lf 11342520453)) (lf 8486285992611741450374) (lf 7315496973) (lf 1657385143260282928)) (node (node (lf 46732801122323) (lf 98967589650476) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 999917878962176198) (lf 141304358985919)) (node (node (lf 720660063086346376) (lf 15436636262) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465887019158) (lf 140202699612319) (lf 3227943)) (node (lf 6644080675) (lf 680003) (lf 15638257893) (lf 3375457)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 1630279) (lf 15772442795)) (node (node (lf 1302673) (lf 92369177608216) (lf 1302673) (lf 1302673)) (lf 1044928033423917192) (lf 114912791199888) (lf 137454121795762)) (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 1794139) (lf 3326211)) (node (node (lf 14832378013) (lf 126459138850916) (lf 14832378013) (lf 14832378013)) (lf 1564735) (lf 6778806307) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (lf 99517413531813) (lf 1044953874094915720) (lf 7315497005)) (node (node (lf 5435957257) (lf 94568469331996) (lf 5435957257) (lf 5435957257)) (lf 837765199746654370) (lf 12544200349672429731908) (lf 1040507)) (node (node (lf 47832447000599) (lf 105565599039546) (lf 47832447000599) (lf 47832447000599)) (lf 12550840499) (lf 9224371956933029675162) (lf 3244303)) (node (lf 14966579355) (lf 96114251527134608856825886) (lf 13134568224772871192612) (lf 3178821))) (node (node (node (lf 1122439) (lf 10200743943) (lf 1122439) (lf 1122439)) (lf 56628540153895) (lf 1925315) (lf 140203773485287)) (node (node (lf 5570256915) (lf 100066832859176) (lf 5570256915) (lf 5570256915)) (lf 7449485359) (lf 990909030104334484) (lf 25502367836)) (node (node (lf 13745439023113) (lf 125357211287616) (lf 13745439023113) (lf 13745439023113)) (lf 99517749035156) (lf 121510330736797) (lf 3195163)) (node (lf 2214797329) (lf 1441187619047604256) (lf 108203214755541699262988326) (lf 3490133))) (node (node (node (lf 11342651529) (lf 1105987) (lf 11342651529) (lf 11342651529)) (lf 57727112241189) (lf 14832738501) (lf 974947)) (node (node (lf 29138736029701) (lf 11543273516) (lf 29138736029701) (lf 29138736029701)) (lf 3288719405) (lf 999917328870719638) (lf 140204578824415)) (node (node (lf 972865490711117960) (lf 14228774996) (lf 972865490711117960) (lf 972865490711117960)) (lf 11585104751532957909034) (lf 6376104025) (lf 3457321)) (node (lf 11208532131) (lf 1728707) (lf 15638257833) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 8486466157489704943750) (lf 893035)) (node (node (lf 1433735) (lf 102264782405656) (lf 1433735) (lf 1433735)) (lf 32438747504683) (lf 5704933395) (lf 7986798679)) (node (node (lf 99516339626117) (lf 139650057355316) (lf 99516339626117) (lf 99516339626117)) (lf 864788446912544912) (lf 6376087635) (lf 3514795)) (node (lf 4228128799) (lf 69823350956091) (lf 15772459235) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 630851) (lf 130307833036972)) (node (node (lf 82209907429036952849055752) (lf 105563585773596) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417261) (lf 12544200349672429617172) (lf 8523833451)) (node (node (lf 118207768879251) (lf 13893058618) (lf 118207768879251) (lf 118207768879251)) (lf 12282388643) (lf 6241869909) (lf 3490065)) (node (lf 1318945) (lf 140200686117051) (lf 1062977070778040516) (lf 3227975))) (node (node (node (lf 1122313) (lf 11274616839) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 5436448837) (lf 7449976913)) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (lf 4228243495) (lf 65427317907479) (lf 2089087)) (node (node (lf 84628054144109948558278664) (lf 1695939) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 65425170161687) (lf 1826911) (lf 3391773)) (node (lf 106113677910169) (lf 1441187619047604256) (lf 1044962122311188646) (lf 3424599))) (node (node (node (lf 24740957888517) (lf 1695879) (lf 24740957888517) (lf 24740957888517)) (lf 57727112224777) (lf 663631) (lf 1007699)) (node (node (lf 46732801187861) (lf 116559775957036) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 5973401625) (lf 1153061708313116862)) (node (node (lf 10404368998033204142098) (lf 15302516836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953542837) (lf 6376005665) (lf 3326251)) (node (lf 11476983971) (lf 46734412128261) (lf 15638241449) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 88253503491431971867082756) (lf 14564253833) (lf 893029)) (node (node (lf 927837191354318982) (lf 10201194520) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831877675) (lf 14430150867) (lf 17248887001)) (node (node (lf 6641530511650192507012) (lf 13087719478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 14967087323) (lf 3227913)) (node (lf 6375596059) (lf 69823350956079) (lf 15772442787) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 12175328519692063703106) (lf 8523735147)) (node (node (lf 11879587985) (lf 13892812828) (lf 11879587985) (lf 11879587985)) (lf 11068532859376786292748) (lf 121510330785989) (lf 17114816747)) (node (node (lf 100615985488019) (lf 126456320278586) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 6241820701) (lf 3227927)) (node (lf 2214846489) (lf 105015911309487) (lf 1062977070777794724) (lf 3244363))) (node (node (node (lf 9740061023700435124228) (lf 12080021511) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 127005338427555) (lf 6241755205) (lf 7315726417)) (node (node (lf 29138736029715) (lf 117659019165736) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 103367511405016791359471638) (lf 14093884496544902398014)) (node (node (lf 10330573015638421438472) (lf 14362894422) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437512780695877238806) (lf 6376054815) (lf 3178789)) (node (lf 864779649745649808) (lf 17248559281) (lf 7047274597) (lf 3490139))) (node (node (node (lf 9887797121271134789636) (lf 14362402902) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940888539839889416) (lf 1712335) (lf 679987)) (node (node (lf 86321931657363) (lf 139649520484396) (lf 86321931657363) (lf 86321931657363)) (lf 4362477613) (lf 119311441764505) (lf 3162371)) (node (node (lf 981871590655615122) (lf 17047347326) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550840477) (lf 1585318752055656528) (lf 3375413)) (node (lf 8338730055520019054755) (lf 14295867589) (lf 7315742763) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3539303) (lf 548869) (lf 548869)) (lf 55528357404707) (lf 125908377247941) (lf 16040943843)) (node (node (lf 647215) (lf 17046683655) (lf 647215) (lf 647215)) (lf 792726454291169416) (lf 663629) (lf 1859795)) (node (node (lf 117110136283283) (lf 13087703092) (lf 117110136283283) (lf 117110136283283)) (lf 4362477585) (lf 14564368537) (lf 3260675)) (node (node (lf 10478164980977407000588) (lf 125358687682646) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12148121757) (lf 1859683) (lf 3522869))) (node (node (node (lf 1409359877) (lf 3228023) (lf 1409359877) (lf 1409359877)) (lf 99517413499043) (lf 1044953874766020804) (lf 7315693645)) (node (node (lf 5435957261) (lf 126454038577176) (lf 5435957261) (lf 5435957261)) (lf 96218878664867) (lf 8043744303020015894674) (lf 17181769944)) (node (node (lf 47830433718291) (lf 125356540198966) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 16846151899) (lf 3326221)) (node (lf 10805829783) (lf 69823216672815) (lf 13134568226422340206660) (lf 3506497))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 1794255) (lf 69826438324327)) (node (node (lf 3422724115) (lf 139648446742556) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 990910679573217476) (lf 8255283293)) (node (node (lf 7896026205551422750854) (lf 13893107776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 169328347742228) (lf 6241820701) (lf 3473689)) (node (lf 2214830097) (lf 9371810785588751483038) (lf 108203214782563847118798918) (lf 3391829))) (node (node (node (lf 92919001391241) (lf 12483354682) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707295297670) (lf 14027432133) (lf 1657385142991847472)) (node (node (lf 15944596496389) (lf 100067101294636) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 999917878962176150) (lf 141304358887647)) (node (node (lf 972865490711134356) (lf 17046683715) (lf 972865490711134356) (lf 972865490711134356)) (lf 100617260679318) (lf 140202699579551) (lf 3375401)) (node (lf 2886000675) (lf 811075) (lf 15638257893) (lf 3408225)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 12027664488512300269574) (lf 9224444023324234498218)) (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (lf 1044931881915957384) (lf 1728595) (lf 8523800679)) (node (node (lf 99516071190661) (lf 117659824472116) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766697) (lf 6376104027) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 139653278580836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356244535) (lf 7181492323) (lf 3473719))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (lf 95119098552453) (lf 1044953874766020744) (lf 130307900350637)) (node (node (lf 3288604689) (lf 98966515908636) (lf 3288604689) (lf 3288604689)) (lf 1053937981860438178) (lf 12544200349672429731860) (lf 1007723)) (node (node (lf 47832447049751) (lf 12482797626) (lf 47832447049751) (lf 47832447049751)) (lf 12148170915) (lf 1810525) (lf 3260687)) (node (lf 12819095703) (lf 96114251527134608588390430) (lf 13134568226422339960868) (lf 3195205))) (node (node (node (lf 1237127) (lf 10201653272) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 1925339) (lf 140203773452463)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 990910679573102740) (lf 208915397443676)) (node (node (lf 48929945346069) (lf 126456722931776) (lf 48929945346069) (lf 48929945346069)) (lf 1499191) (lf 121510666338460) (lf 3244315)) (node (lf 4362346521) (lf 175926223028272) (lf 108203214782563847118569510) (lf 3539285))) (node (node (node (lf 6198790635083801870468) (lf 1597575) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727649128487) (lf 15906480325) (lf 974931)) (node (node (lf 46730922074117) (lf 13087637548) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 1777753) (lf 1153061709118554334)) (node (node (lf 32437673631771) (lf 14362001487) (lf 32437673631771) (lf 32437673631771)) (lf 11585104751532957909018) (lf 6376104017) (lf 3522857)) (node (lf 11476967587) (lf 1859779) (lf 15638257833) (lf 3539297)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 14564253893) (lf 7315742821)) (node (node (lf 1433759) (lf 105563317338136) (lf 1433759) (lf 1433759)) (lf 58827026571307) (lf 6107619411) (lf 7986798647)) (node (node (lf 117108525670533) (lf 102266795671606) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 6376087579) (lf 3547567)) (node (lf 6375612447) (lf 35738356211759) (lf 15369789603) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 745551) (lf 130307430383788)) (node (node (lf 10805715081) (lf 10469531676) (lf 10805715081) (lf 10805715081)) (lf 26941055131685) (lf 121510599237843) (lf 8523833435)) (node (node (lf 100615985504407) (lf 116560715481146) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 6241869853) (lf 3227925)) (node (lf 18144022470681) (lf 106115691372719) (lf 1062977070778040484) (lf 3342663))) (node (node (node (lf 22541666164741) (lf 11275395112) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 6241787981) (lf 7449976881)) (node (node (lf 14161207443) (lf 11274936360) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 103367511432038939215151174) (lf 69826438225983)) (node (node (lf 10330573015638421454868) (lf 14227767363) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11437260579116744491030) (lf 6376087639) (lf 3490077)) (node (lf 88521223381137) (lf 175926222913568) (lf 1071984270166769830) (lf 3490135))) (node (node (node (lf 42334217805837) (lf 14227767303) (lf 42334217805837) (lf 42334217805837)) (lf 10920688686960707141640) (lf 647239) (lf 1007667)) (node (node (lf 46732801122309) (lf 117659287601196) (lf 46732801122309) (lf 46732801122309)) (lf 26941055115281) (lf 5973385241) (lf 1148555359906676926)) (node (node (lf 10404369013426501148690) (lf 15435874383) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953542829) (lf 6241853521) (lf 3457325)) (node (lf 12013854883) (lf 55531042021381) (lf 1908905) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (lf 88255274378863047984037892) (lf 15637995657) (lf 7315693645)) (node (node (lf 1187857) (lf 13892780056) (lf 1187857) (lf 1187857)) (lf 58827831894059) (lf 14698586323) (lf 17181769944)) (node (node (lf 7822122132367603810436) (lf 12214460470) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 14832853203) (lf 3293449)) (node (lf 4228112407) (lf 69823350956063) (lf 8634112179769926238370) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 6641602578041397330052) (lf 1695949) (lf 7449960495)) (node (node (lf 14027202705) (lf 116558702215196) (lf 14027202705) (lf 14027202705)) (lf 11068532859376786243596) (lf 121510330785941) (lf 17114816731)) (node (node (lf 118209782145171) (lf 139650460008506) (lf 118209782145171) (lf 118209782145171)) (lf 169328347856932) (lf 761933) (lf 3277079)) (node (lf 4362346527) (lf 140200551866551) (lf 1892455) (lf 3260747))) (node (node (node (lf 92918464454789) (lf 12080701492) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298467) (lf 7315497029) (lf 7315529777)) (node (node (lf 46730922074131) (lf 125355600674856) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 103367511432038939215052822) (lf 14093884496544365527102)) (node (node (lf 84122774184073) (lf 15301640259) (lf 84122774184073) (lf 84122774184073)) (lf 11437512784544503480342) (lf 8523603999) (lf 3195173)) (node (lf 1335331) (lf 17248559265) (lf 57731273498665) (lf 3277151))) (node (node (node (lf 112710479126669) (lf 15301640199) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929608) (lf 1695943) (lf 13651140118577370775602)) (node (node (lf 99516071190675) (lf 100067638165556) (lf 99516071190675) (lf 99516071190675)) (lf 3288702993) (lf 1777879) (lf 3187075)) (node (node (lf 981886983952629915) (lf 117661971955796) (lf 981886983952629915) (lf 981886983952629915)) (lf 12550774941) (lf 1585318752055656480) (lf 3391797)) (node (lf 1351717) (lf 15369609413) (lf 7449960547) (lf 3408231))))) (node (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (lf 55528894275619) (lf 125908377182341) (lf 16846282987)) (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915957412) (lf 663569) (lf 1859763)) (node (node (lf 86321931657349) (lf 12080242740) (lf 86321931657349) (lf 86321931657349)) (lf 91880723694654925561987088) (lf 14564368537) (lf 3285391)) (node (node (lf 10478164982626875768844) (lf 126458199326806) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 105565599989916) (lf 6913040483) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 972891882010476680) (lf 7315693613)) (node (node (lf 2214731785) (lf 139648178307096) (lf 2214731785) (lf 2214731785)) (lf 129204227498147) (lf 1744981) (lf 17181769944)) (node (node (lf 30238650343447) (lf 126456051843126) (lf 30238650343447) (lf 30238650343447)) (lf 3959840787) (lf 14967070875) (lf 3162383)) (node (lf 12819112095) (lf 69823216672799) (lf 13134568226422340206628) (lf 3522881))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 1925327) (lf 69826438291503)) (node (node (lf 5570207763) (lf 94569274638376) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 990910679573217428) (lf 208915397443676)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 12148170917) (lf 6241755165) (lf 3490073)) (node (lf 4362346525) (lf 1581121) (lf 108203214782563847118798886) (lf 3424597))) (node (node (node (lf 10268844169) (lf 12885426183) (lf 10268844169) (lf 10268844169)) (lf 1384489) (lf 14832771277) (lf 1657384043480219696)) (node (node (lf 29139004497941) (lf 102266124582956) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 972895731106496662) (lf 141304358887615)) (node (node (lf 972861642219094152) (lf 17047249022) (lf 972861642219094152) (lf 972861642219094152)) (lf 104465886920854) (lf 1004422578034032798) (lf 3408169)) (node (lf 6644097059) (lf 1614019) (lf 128108608659625) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 12027736546106338197510) (lf 1941613)) (node (node (lf 1695889) (lf 98966247473176) (lf 1695889) (lf 1695889)) (lf 1044931881915941000) (lf 5839167571) (lf 8523800663)) (node (node (lf 117108257235077) (lf 125356405981236) (lf 117108257235077) (lf 117108257235077)) (lf 97318390276241) (lf 8255152219) (lf 3449251)) (node (node (lf 2214846491) (lf 139653412798566) (lf 2214846491) (lf 2214846491)) (lf 35738356244527) (lf 6913024035) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (lf 125905692598437) (lf 1044953874766004360) (lf 130307497500845)) (node (node (lf 5436088337) (lf 100066027552796) (lf 5436088337) (lf 5436088337)) (lf 1053944579064430763) (lf 12544182333624451366932) (lf 1007707)) (node (node (lf 84023517546408279781031942) (lf 13087752250) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12148170899) (lf 6241869909) (lf 3293455)) (node (lf 14966579351) (lf 96114251522628260181950494) (lf 125909316706469) (lf 3227973))) (node (node (node (lf 1368199) (lf 10469212167) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 1076488969238724782)) (node (node (lf 10403094675) (lf 105564391079976) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 1761367) (lf 208915397443676)) (node (node (lf 48930482233365) (lf 139650862661696) (lf 48930482233365) (lf 48930482233365)) (lf 34638307581975) (lf 121510666272924) (lf 3277083)) (node (lf 4362346513) (lf 175926223028256) (lf 1071984270166999238) (lf 3359063))) (node (node (node (lf 1155085) (lf 1695751) (lf 1155085) (lf 1155085)) (lf 57727112241161) (lf 8707854109071898083468) (lf 974899)) (node (node (lf 46732801155093) (lf 11543371820) (lf 46732801155093) (lf 46732801155093)) (lf 3288719401) (lf 5973401685) (lf 1153061709118554302)) (node (node (lf 32437539397651) (lf 14362992726) (lf 32437539397651) (lf 32437539397651)) (lf 11585104749883086422042) (lf 6376103969) (lf 3195179)) (node (lf 12013838499) (lf 1613893) (lf 1908965) (lf 3375461)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (lf 55528357404677) (lf 15637995717) (lf 59930565189677)) (node (node (lf 1695903) (lf 10201096216) (lf 1695903) (lf 1695903)) (lf 32438613270563) (lf 5839151123) (lf 7986667575)) (node (node (lf 117110136348821) (lf 105565330604086) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 6107586587) (lf 3178761)) (node (lf 2080595991) (lf 35738356211743) (lf 15772475619) (lf 3277119))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 876623) (lf 1957999)) (node (node (lf 11879456905) (lf 13087506460) (lf 11879456905) (lf 11879456905)) (lf 11068262641749675245580) (lf 119311307530437) (lf 8523833403)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 6241820749) (lf 3277077)) (node (lf 35736342749213) (lf 106115691372703) (lf 1044961022799544484) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 11543085063) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 7315529805) (lf 7449944145)) (node (node (lf 7748434236364146507923) (lf 13892911144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 103366625961301253300994070) (lf 14093884496544902529118)) (node (node (lf 10330573011789929414664) (lf 14228676692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11437512784544503578662) (lf 8523604059) (lf 3522845)) (node (lf 106113677893785) (lf 17248559295) (lf 1071983720075411622) (lf 3539287))) (node (node (node (lf 9887797112474236461060) (lf 14228185172) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940892388331929636) (lf 778319) (lf 811091)) (node (node (lf 83417800140907063963435012) (lf 125355869110316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 14564384981) (lf 17249067201)) (node (node (lf 120407194837147) (lf 15436734566) (lf 120407194837147) (lf 120407194837147)) (lf 12953542813) (lf 6241787937) (lf 3522861)) (node (lf 15235080355) (lf 11953868503918561476612) (lf 1925227) (lf 3506533)))) (node (node (node (node (lf 873787397950718084) (lf 3391859) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 15638143173) (lf 7315693613)) (node (node (lf 1140957193) (lf 116558433779736) (lf 1140957193) (lf 1140957193)) (lf 58827831861283) (lf 14295916691) (lf 2097384)) (node (node (lf 7822230220957683957892) (lf 13893025846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959873587) (lf 16846135515) (lf 3178765)) (node (lf 6375596055) (lf 69823216705591) (lf 1876069) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 8412490009117514285188) (lf 1679555) (lf 8523735143)) (node (node (lf 1204243) (lf 117658213859356) (lf 1204243) (lf 1204243)) (lf 11879686315) (lf 117112149942421) (lf 17114816699)) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (lf 169328347856916) (lf 6241755165) (lf 3375385)) (node (lf 35736342732825) (lf 140200551833775) (lf 57731273482311) (lf 3342667))) (node (node (node (lf 92919001325701) (lf 12214255623) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 5167947789) (lf 1657385143260479568)) (node (node (lf 29139004465171) (lf 126455112319016) (lf 29139004465171) (lf 29139004465171)) (lf 16040452267) (lf 119311441748119) (lf 14093884494345342271550)) (node (node (lf 119307280507029) (lf 15302418532) (lf 119307280507029) (lf 119307280507029)) (lf 855784546461073558) (lf 105785658223678075989245982) (lf 3227941)) (node (lf 2617548835) (lf 565315) (lf 7047274537) (lf 3318163))) (node (node (node (lf 112711552868493) (lf 15301927012) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331913224) (lf 1827023) (lf 2056419)) (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 35737416572945) (lf 14564384921) (lf 3195139)) (node (node (lf 981886983952621714) (lf 125358553464916) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953493677) (lf 1585318752055590944) (lf 3424565)) (node (lf 29139809902627) (lf 15369674949) (lf 7181459499) (lf 3424615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13124c8c2fb0799 0x14fc2c1499387fe 0x19042e3453f890a 0x13cc26d424d849a) (w 0x7a4cac6970256 0x1af4227444b8896 0x20ac3bc49978d76 0x20cc3be47798e4e)) (q (w 0x266e35886c89333 0x1eea4cec70f0efd 0x2c21d8701104e 0x268641987c4933f) (w 0x1c543d349a38f3e 0x269618b833e8f4f 0x1e044d3c8190fe9 0x1c024d5c5a71353))) (q (q (w 0x1c0e00587018e06 0x1e40b789ad8e46 0x2744d7c1870306 0x1bfc41687289363) (w 0x1e824d9c00b010e 0x6411f49b59052 0x20fc3c349b7801e 0x1fea4dcc79d0f0f)) (q (w 0x26f63f789bb907e 0x20c24dfc5070d41 0x270e3cf89c19066 0x1e7a4e2c3cf0d96) (w 0x270c1e749c79066 0x27160e689c49393 0x1f2a4e5c319067d 0x267441a49cd8e26)))) (q (q (q (w 0xc64367833f139f 0x274e10a833c93a3 0x15f24eac2090679 0x1c3439849d78a82) (w 0x27663da8731810e 0x1a542e3867906b5 0x1c9c415871693b7 0x19f238bc08700b6)) (q (w 0x151436549dd903a 0x3fc24f84c693bf 0x278e4e6878293c3 0x20744f2c83f105d) (w 0x1d0240ec67d0d96 0x1df63be89e79066 0x126c27149e982ae 0x1e1638a878493d7))) (q (q (w 0x20fc3ce49ed867e 0x27c624e868a93df 0x210c4f9c8290fa5 0x19424fbc4d913eb) (w 0x174c2ea859705ca 0x27e6194825706c2 0x210c3c5c8290f15 0x27f62a986d693f7)) (q (w 0x15f24ffc1bf07a9 0x18fc3304a018ab2 0x6a406881409407 0x16442f385d0940b) (w 0x28261948362940f 0x1fbc505c83f1079 0x14ec0e3857c941b 0x28462f885b4941f))))) (q (q (q (q (w 0x1ffa3c8c7150f21 0x27bc41e47ff9052 0x282c408483d8db2 0x284e33086d713df) (w 0x139a50ac9c11025 0x20cc3f24a178936 0x15f4418c8311433 0x287628386a29437)) (q (w 0x16c634d85b10991 0x1e943f4c7eb0fd1 0x28864e183d4943f 0xf52511c5e30d3d) (w 0x6b40a14a258f4e 0x1ee2513c36106ca 0x21c21d8729105a 0x28ae32086391453))) (q (q (w 0x5ea516c83f1021 0x282c3f141ab8356 0x1a9a518c6d7145f 0x20f41e64a338be2) (w 0x28de28486a6946b 0x7a51cc5ef0d4d 0x1fca51dc92f10ca 0x127c06b47f39052)) (q (w 0x21dc4b5809a81af 0x255e4ab801e947b 0xa2a51fc5f50d4d 0x20b43b74a418bea) (w 0x141407f81668edf 0x29164cc879e9487 0x1fc2523c5ef0d45 0x28643e249c7938e)))) (q (q (q (w 0x292627686a29433 0x291a3a5c82d0e95 0x14243514a4b8a12 0x293e2a08186949b) (w 0x1022528c70f0fcd 0x1196216842b08ca 0x1a8a529c49d098d 0x295e2848a558bea)) (q (w 0x204c3f8c8330fe1 0x296e185809a94b3 0x20dc3bac8190ee9 0x1d5e38a875694bb) (w 0x297e23d847d0859 0x26a530c7110f01 0x298e16c81a7834e 0xd9a532c7eb1071))) (q (q (w 0x29a61298a67876a 0x29ae1a089a90b51 0x29b61f383e90855 0xee43774a6f803e) (w 0x10ac1fd848a94e3 0xccc1b24a73885a 0xffc2db4a7584a2 0x29e61ed869e94ef)) (q (w 0x17d453dc5030d45 0x29fe40c883694fb 0x2a0615e8a5d0d91 0x1b2a539ca7308c9) (w 0x2a162588a838ce6 0x1b22543c6b10d95 0x139a544c6ab0c4e 0x1afc1b84a8b8822)))))) (q (q (q (q (q (w 0x10b41fe848a951b 0xa2a547ca5f0856 0xf041b14a9184ae 0xf5452283449527) (w 0x1d4e4198752952b 0xf5254bc5910b65 0x278c1a14a99948a 0x2a76117828e9537)) (q (w 0x2a7e283810b02cd 0xd8a550c2530135 0x28b43fd4aa38762 0x28b629c85828ff7) (w 0x1b6c552ca0b105d 0x2aa61c583d0954f 0xa8a555c685098d 0x2ab615b82bd0bf6))) (q (q (w 0xd8a557c5f5146d 0x156436d4ab1877a 0x1c3638687be9567 0x1d5255ac2330695) (w 0xe341b647558e26 0x1ee421d4ab7863e 0x2ae631f865e8f73 0x1b2a55dc3ff0b65)) (q (w 0xe7c1ac4abd8cea 0x1f2c5424abf8d22 0x1e0c3878713106a 0x20a43e347138efe) (w 0xf42542c8350f8f 0x1ac41c686cb1386 0xb8c16d828c9583 0x2b0e4d4833c85b7)))) (q (q (q (w 0x2b1633886750b52 0x2b1e33786750db5 0x1b72564c6b706d5 0x136236ec6df0cd2) (w 0x17f42d246df891e 0x1a142e945fd8bf2 0x20d2565c4111516 0x273c3644acd9052)) (q (w 0x2b4618c8343159f 0x104a569c6ab0d91 0x121c3334ad58bda 0x20b437f4ad7860a) (w 0x2b6e2c385a695b3 0x1b7256ec3190679 0x10ea56fc63f0ab2 0x10aa37ec6fd0f6e))) (q (q (w 0x1322570c0610802 0x181c3454ae3821e 0x2b963c3882e8c0f 0xf324f2c9e50f25) (w 0x101c2db4ae78732 0x17942db4ae9846a 0xa2a575c59107fe 0x2bbe2f88aed846a)) (q (w 0x1e5e396880d0f2d 0x5ea1d7c087075e 0x1f3a067c0cf0a42 0x3bc1a2417b907e) (w 0x1edc415871e8a43 0x1214243843b00ee 0x73451086c88f6f 0x19d43378a348f9f))))) (q (q (q (q (w 0x17741258276946b 0x169c33886c895e3 0x114023835a95e7 0x2bde4e183cc95eb) (w 0x2be6358838d0d92 0xe7c3488aa70d91 0x188c57c4aa78d62 0x92c1ab4afb85f6)) (q (w 0x17a45654afd8d2a 0x10442f285d29597 0x4e41b24aff8b22 0x2c0e18c89d49603) (w 0x2c1636786710b4d 0x1c3c38888350fea 0x1d0a387c77f0f02 0x5541e589b5936a))) (q (q (w 0x100c2db4b078716 0x2c2e3f587469613 0xac20bfc1a902fd 0x1ef20d4c2dd03e6) (w 0x16e2158c43b0e0e 0x9441b04707880a 0x2c3607784ae8f7b 0xd8a587c1fd0681)) (q (w 0x71c1ea4b118272 0x2c5628086a09627 0xf5258bc5f10d3d 0x14243504b1985f6) (w 0x2c7627e86a09637 0x5fa58fc5010d45 0x7340aa40d181a2 0x15bc0aa417f89ea)))) (q (q (q (w 0x2c8609c84e68adf 0x1f12591c7f10ecd 0x279e0ad87c593ce 0x10ea592c1bf079d) (w 0x287c2c147bb8f76 0x1da64148768943f 0x1daa593c25706c1 0x4e40b347118e22)) (q (w 0x2cae2f4869c9653 0x2cb63d0878b15f9 0x1712597c9a90685 0x140c34e4b318b0e) (w 0x2cd628184c49667 0x1d22394c729010d 0x20a43a147158e2a 0x1d2630d86c88e87))) (q (q (w 0x1fd23a3ca650e8d 0x29fe36387f594fe 0x21a59bc1c10b05 0x16da183c3070ef2) (w 0x186c4c647798be2 0x4ac34b83589673 0x2cf61288a269677 0x1b2459fca150ccd)) (q (w 0x2ce62f88b389683 0x1b3c5a1ca850959 0x1dae530876a968b 0xd04530c67b0959) (w 0x2d2618b8340968f 0x48c4d94b4b841e 0xc5c19e4b4d824e 0x2d4633984ac969f))))))) (q (q (q (q (q (q (w 0xf2c5a9c9b91675 0x12b25aac38d063e 0x163c4cf4b578a72 0x1ac2154b598b1a) (w 0x169a5adc5090bea 0x19e43678b5d8fea 0x2a43334b5f8cea 0x1a242644b61890e)) (q (w 0x2a143654b638696 0xb840d34b6596ae 0xd6a0d3c36506c6 0x2c8c2d34b67862e) (w 0x2bc62c385dd15e2 0x2c8e0ac89b507a9 0x2da610785e104fd 0xf3a5b5c6f90d41))) (q (q (w 0x2dbe59d8b6d9372 0x2dc619f877d02a1 0x1b2a3dfc7bf0875 0x2dd63588b738a82) (w 0xcfc4f1c9e30959 0x172c4dd876496ef 0x262434b89288ecb 0x263c34a892896f3)) (q (w 0x4ac18b8b7096f7 0x13a4250856896e3 0x29443e94b7d89ce 0x1a2a528c57d0fa7) (w 0x1ac2174b7f8b32 0x1c6a5c0c5090bea 0x1b9c1b0471b904e 0x1eba5c1c2570ba2)))) (q (q (q (w 0x1bec00547af904e 0x1aac36d4b859056 0x2e2641a86c6970f 0xa325c5c3190685) (w 0x18241564b8d80d2 0x4842a984e4855b 0x1dfc56686ca8c13 0x1afc49789968eff)) (q (w 0x265e432809a925f 0x2bb23bfc77f067d 0x11042a64acd80c6 0x16442e7454d8aa2) (w 0x95432685d08aa3 0x193624784da84ab 0x2bb636586730955 0x1f2e3e58a650da1))) (q (q (w 0x26a532c13902d1 0x296a5c7c3bf0782 0xc5c4ea4a5b8622 0x13c02885d49723) (w 0x85410488dc9727 0x1bcc1c58afc972b 0x11fc48f88d712ee 0xfbc2124b978902)) (q (w 0xedc1da809a9733 0xe2c0908366876b 0x2e7634484e49737 0x147628e851b09c5) (w 0xd8c1b081351541 0x120423e85d49543 0x2e8624784ac973f 0x10225d1c13309c9))))) (q (q (q (q (w 0x156449b440987ce 0xc5c57e4ba5927a 0x2ea610788f6974f 0x21a396c80d0e59) (w 0xeae1d587978f2e 0x13a25d5c6fd0f55 0x20b43ae4bad8822 0x2ebe35586ca8ebb)) (q (w 0x24ea5d8c0f30efd 0x8bc2dd4bb38c7e 0x2ede121828c976b 0x228a5dcc3b30de5) (w 0x265a5ddc88b041e 0x13c1af49979266 0x26c198835f809a 0x4e42744bbd932e))) (q (q (w 0x2986530833e977f 0xd8a5e0c011023d 0x154c271413f827e 0x2f1641a86ca9787) (w 0xa8421d870d0ee5 0x2c380874c8877 0xa9c0fd470182e6 0x1c360b9836e854f)) (q (w 0x26a3a6c83f13b9 0x20ac3ad4773861e 0x1bee005821d0df6 0x169a4eec13d06c5) (w 0x16540fd4bc78cf2 0x2ee05d8a629793 0x1bd23c9c83f0f25 0x1741424a638aa6)))) (q (q (q (w 0x1bfe37f800a9797 0x2f36121812b06b5 0x68418187970751 0x198417786d70cc2) (w 0x83438143a98db2 0x1bd23cbc31d0636 0x18dc37a4bcf8d7e 0x2ec62a28bb097a3)) (q (w 0x1ce60058ad90e71 0x1362396c72d010d 0x173a56cc48f0256 0x2d443654bd38822) (w 0x2f5e2c385c697ab 0x1345024bd98c7e 0x33e0c480ce940b 0x104a0c4c2df0559))) (q (q (w 0x11fc2b342ad87d2 0x104e1f6859c85bf 0x12922b3c4810ca1 0x11fc2b444a587d6) (w 0x99602782648ad3 0x193a130c04f04c1 0x13c131459d8902 0x506026814084c7)) (q (w 0x50a0a2c04d0289 0x11ec2454143809a 0x1b6025806c8917 0x4ba327c3bd179d) (w 0x124206412f808a 0x103e024840e881b 0x16a02cc04300b1 0xf7c1fb405b8086)))))) (q (q (q (q (q (w 0x157e23b855e87ef 0xfe2324c4790c91 0xf8c24c43f987be 0x93e023824e8933) (w 0x2b52328c31f157d 0x14145704abf87d2 0x2b2e27e8aca95ab 0x2b62126c6950499)) (q (w 0x10c38b4ad989e2 0x119653684648e2f 0x1eda570c3e516b1 0x1145a647b788e6) (w 0x29b65368a72969b 0x2a385c70b0015 0x1c2400547058e0a 0x1c2639580868017))) (q (q (w 0x21a393c727010d 0x1ccc05940878e5e 0x68e3ac81a28167 0x146224cc7c10931) (w 0x1f6428c472b8fb6 0x1cbe40486008a33 0x19f2300c8070c01 0x208433e4733903e)) (q (w 0x19f6411867c8eb3 0x146234cc8250d31 0x20fc3004519907e 0x1f0640c88008c03) (w 0x1cba3ecc819102d 0x1fac3ea472f9032 0x2ce3f580b28fab 0x1e52395c7eb0e55)))) (q (q (q (w 0x20cc39947959066 0x1d6641487588e67 0x1db23bbc7a90eed 0x1ea40d1476d8f52) (w 0x1c9e41587268347 0x1eb2390c82d0e41 0x20b437f47a9905a 0x1eb641687b88dff)) (q (w 0x1cd23d9c8270f65 0x209c39d4735904e 0x1d7e413875e8e77 0x1a623b1c8270ec5) (w 0x20343824699904e 0x1c763ef871c8e0b 0x21a005c7df0015 0x1e6c39240878fbe))) (q (q (w 0x1d463cd87508e4b 0x7a385c79b0e15 0xf9c00f43ed87da 0x10fe21f801e87cf) (w 0x7a1f5c3eb003d 0x112400f43e987d2 0x1e6e4a9801e8893 0x7a3dcc8ed003d)) (q (w 0x259c00f47db91a6 0x1fae4af801e8fbf 0x7a400c8b7003d 0x256c00f480792c6) (w 0x2036482801e9013 0x7a40bc941003d 0x226400f48199236 0x6e00d844e803f))))) (q (q (q (q (w 0x113a009c013089d 0x21b4227401d803a 0x10361f0840c889f 0x1032207c3e1081d) (w 0x11d4207440d88ea 0x1e6e439879a881f 0xfa2156c47d0559 0x21cc22743e980a2)) (q (w 0x207e23e8abe889f 0x1f6a3dcc8590f71 0x221c3ef47db90aa 0x1fae43f87ea8fbf) (w 0x201a400c8511001 0x21ec40448079106 0x208643b89569013 0x205a406c85d1019))) (q (q (w 0x218440c481790d2 0x7e426801e9033 0x2b42411c69715b1 0x2a3c53648258d62) (w 0x1eec312821c904f 0x1d6e5c287030eb6 0xd62414c31706ad 0x1ab43dd482b862e)) (q (w 0x1b4436485350a8e 0x20ce30d88dc905b 0x1c2c41fc58b0e99 0x15643df82b10932) (w 0xc7438144998aae 0xef454648518636 0x164c34548598662 0xcfc4cc878890db)))) (q (q (q (w 0xa1243bc3171056 0xeec04d8065061e 0x9441b28361026a 0x183210fc331043e) (w 0x28a244cc64b0b2e 0x131a45bc2f10c26 0x23444d948d38d02 0x71c0c148ed91aa)) (q (w 0x192c2e749058a82 0x250634883569237 0x254e09082431595 0x199a4abc4fd12f9) (w 0x9145a6495b85ee 0xfbc241842e92bf 0x1f0c3f184b30b06 0xa4e14989b292c7))) (q (q (w 0x28a24afc24712bd 0x6c40049678aae 0x6c51d4a6d803a 0xbcc1e64a73803a) (w 0x73418083d2951b 0xd644a98936957f 0x1ee24a9cb3b06ae 0x2afa568c01b003a)) (q (w 0xa8255fc7870f3a 0xf4a56cc00b0ee2 0x12145144b59839a 0x2f6e2f485d0979f) (w 0x1a725eec6850b9d 0x2f725efc5e909fa 0x2f7627484e70dca 0xf3a5f0c3010799)))))))) (q (q (q (q (q (q (q (w 0x2f963cf8be3839a 0xcfa5f3c33f1332 0x4c40b4be981de 0x12b25f5c01d0036) (w 0x4c5684bed8926 0xbd403882bc95a3 0x9ee02a827a85eb 0x56c0aa80571699)) (q (w 0x15c0e5815a97df 0x155c2ae8a2897e3 0x29ce0098a7297e7 0x17645fac4fd0d45) (w 0x7c60f8868a97ef 0x12b25fcc4fd1471 0x172a2b7c8230ade 0x27342b74bfb8b0e))) (q (q (w 0x1dec3c1817b1616 0x15be095848f09ea 0x1a5412585dd17f5 0x1c243d9840e97f7) (w 0x1a3431f86d897fb 0x30062f486a297ff 0x1a3c5594c0389fa 0x1b5c4fa84d49567)) (q (w 0x301e2f7869e980b 0x98430181eb0b69 0x2bfc2e782e30ace 0x159a604c4110b22) (w 0x302e2e785d305c6 0x2ffa606c5ef17e9 0x4408e4c0f8d6e 0x1adc5594c118032)))) (q (q (q (w 0x16442f185b49827 0x305e1708262982b 0x13d4074853b0959 0x306e52c86609833) (w 0xd9417081eb04c5 0x307e0bd873e983b 0x3340a14c2189b2 0xd841b281ad1847)) (q (w 0x309e10585a6984b 0xc04614c1cd07a9 0x30b660c88b09857 0x30be2c385dd0b4d) (w 0x30c61cd839d0e11 0xd02619c2091529 0x18dc2e74c358cea 0x2a644e54c378816))) (q (q (w 0x11402181569533 0x1e0c4e68b0c9873 0x2ea61048ba89877 0x3062536c01314d9) (w 0x175c4bb4c3d891e 0x2fae4a28bea987f 0x1c7a620cc3d130d 0xae403b829b0dfa)) (q (w 0x2eac1fb4c43857a 0x3116601897c9757 0x1982623ca450679 0x90c2e849ef93de) (w 0x31262d382770b0a 0x284e2ef863f1425 0x312e1fe85e50b65 0x1982626c3a30db5))))) (q (q (q (q (w 0x12b2627c63b0c22 0x169a628c4910a5e 0x1b5a308c6110b12 0x2fa2629c63f0d1a) (w 0xf5c1b04c558632 0xe4c6074c578652 0x7400d87da98b3 0x18dc2e84c5b8026)) (q (w 0x316e46b8c5a98bb 0xe8462fc6430db1 0x15746264c618d6e 0x121c0594c4d8d6e) (w 0x1d32059c0570606 0x1b5a631c3e307ca 0x1b6a632c47908ee 0x4ba0cac193032a))) (q (q (w 0x155c28c47398e72 0xf4a633c4910a5e 0xf32634c2ff0392 0xf3a635c2ed071e) (w 0x3022636c1b90722 0xf7c2574c098bca 0x114c2c144af87c6 0x154019827e98df)) (q (w 0x11cc23b858098e3 0xc9441f83f898e7 0x1efc37e870b0f56 0xfac1f6868a907f) (w 0x115422984b298eb 0x11cc23c866498ef 0x114021815898f3 0x31f62c785ca98f7)))) (q (q (q (w 0x1eea297c52f0af9 0x1bfc38187290c7a 0x404089801e8c7b 0x9dc013827c98ff) (w 0x320e0e383ce9903 0x56a0e2c1c50b05 0x169a642c0570392 0xe943944c878402)) (q (w 0xc044744c89874e 0x84413f4c8b85ee 0x16542dc4c8d80aa 0x324620685ca991f) (w 0xd62649c59507d9 0x17124afc35712be 0x12843454c958c72 0x32660e48a98992f))) (q (q (w 0x25c44ae887d1451 0x321e2c58c869937 0x327623984790cbd 0x12aa638cc7107f1) (w 0x206264fc3e307be 0x11dc2bd4ca1865e 0x18843634ca388e6 0x65c1b64ca58a86)) (q (w 0xe041bf88aa994f 0x32ae1dc83629953 0x562656c63b0db1 0xf52657c1bb024e) (w 0x32c617f81c98392 0x2bf2659c39f0db1 0x7fc37f4cb5863e 0xf3265cc729196f)))))) (q (q (q (q (q (w 0x552176c2ed0736 0x28a265dc195024e 0x317e3d68c8918be 0x1c3265ec34f04f9) (w 0xdba386c67b0926 0x90c1b04cbf864a 0x330e2c485a49983 0x277a0c7c18f06d9)) (q (w 0x4044104cc58d62 0x64c1ac4cc78226 0xe440c783ce9993 0x6440cf857c831f) (w 0x332e2c48c26833f 0x3336122814b06b5 0x333e41a87c70955 0x334641a87c70965))) (q (q (w 0x1f3a633c17118cd 0x33563588cd38602 0x7341808a210d95 0x27ec6074cd78d62) (w 0x336618f839f15fa 0x2d5a4e2c5391389 0x17a44884cdb89ea 0x198413485c699bb)) (q (w 0x1a7a66fc63f0d1a 0x27ec59d4ce18dee 0x27ee1cf831f1826 0x2d5c26c81490af9) (w 0x14e4247868f0ab2 0x338e29c8cd69827 0x198424384851455 0x6d40c14a2b8cce)))) (q (q (q (w 0x72c51641b582da 0x2e82672c4f5090e 0xc044ff4ce789e2 0x33a6194834a93ff) (w 0x13d429c8cd10d8d 0x22bc089881899a3 0x22b41c188e299d7 0x304c077891299db)) (q (w 0x5ec3e387e9095a 0x1b1c41788351072 0x33be24784f10a72 0x1e3a518ca310af5) (w 0xbdc5a04cf18faa 0x333c3654cf38c46 0x1efa67ac4910a66 0xdb42fd81730ea2))) (q (q (w 0x3261b680c906d6 0x98267bc7c502ad 0x174c2e78cf985c6 0x33f63138c2699f7) (w 0x9d267fc9cf150d 0xd94674824303fa 0x5640ad812101b2 0x30dc36b4d018652)) (q (w 0x1a3c0bd8a0b09aa 0x335630d8cd4986f 0x340e36489cf0679 0x197a682c61b041e) (w 0x1b5a683c6c9142a 0x1b22684c68f0ab2 0x189c685c9a7106e 0xc545f44d0d99fa))))) (q (q (q (q (w 0x34461ca87289a1f 0x2b4c689ca150cc1 0x1f6466f85a69a2b 0x20dc4dd87f319bf) (w 0x161c363882f106a 0x17a449c893b0c36 0x345e35585d90bde 0x346637b893d0a72)) (q (w 0x1b4268dc3811161 0x29444114d1d9442 0x1abc3df4a5189ea 0x132268fc6c70d5a) (w 0xffc2db8d218d0a 0xc8419186fe9a47 0xbdc30f8af08647 0xcd41f34d258416))) (q (q (w 0xca41b24d278666 0x185e30b8cca9a53 0x1734665c7c10f19 0x307660e8a089a57) (w 0x15f2696c9d90819 0x2c2c3f481550c12 0x17141248d2c8c13 0x1ecc3dd4d2d8b8e)) (q (w 0x1c843944d2f881a 0x60c0c3819900f2 0x32e61068cb89a63 0x1692551c3311545) (w 0x33c44114d339836 0x8641a04cf19676 0x1bfc3d8840c9a6b 0xb8417186ee9a6f)))) (q (q (q (w 0x27ae27c89ea9a73 0x331269dc9c30d91 0x2d0e07485451686 0x2d5a69ec7d90f45) (w 0x13d407783cf1346 0x6f41e749a3839a 0x20d26a0c3971a7f 0x1ac448a4d438eb2)) (q (w 0x351e20383e69a8b 0x13226a4c689098d 0x140c2644d4b87fe 0x353e2c885d29a9b) (w 0x2d8c197832d1a8d 0x300449d4d478696 0x354e28186a09aa3 0x13326aac9ef1a11))) (q (q (w 0x17bc49c4d578a06 0x2bf44dc83d29ab3 0x2cd61ff8b349ab7 0x24d26aec1c102a9) (w 0xcb459e4d5f94f6 0xd6c66585c69ac3 0x332e2ef824b0c7e 0x358e26c8c1f02a9)) (q (w 0xc041cc8b2d15cd 0x359e3a6877a9acb 0x6fc25687c502a9 0x35a62f4893a8f8b) (w 0x1e3a43bc0ef10ed 0x15bc5a54d6b939a 0x26843e84d6d81de 0x123c25684d51adf))))))) (q (q (q (q (q (q (w 0x35ce2fa88cc9ae3 0x17126bac6731a11 0x289440d4d778ff6 0x35e62818b2a944b) (w 0xcfa6bdc61f0cc1 0x71c07983d5148a 0x35fe2f5869e9afb 0xc5c077856f17d1)) (q (w 0x36062fa869e8adf 0x257a67dc1eb19f5 0x13724afc67b0cda 0x19cc5594d838816) (w 0x83c6174d8589b2 0x361e33b85aa985f 0x13cc59d867b09b1 0x2f3a6c5c12b1b13))) (q (q (w 0x10045714bcf890e 0x363620084c495c7 0x4e449a84f51125 0x363e27684e913d6) (w 0x59a6c8c6b50dad 0x364e08784c90072 0x28a26cac5970d15 0x126c26246b58d6a)) (q (w 0x366609c89369b2f 0x13526cdca250cc9 0x24dc49a868f091e 0x24e26cec4fd0a06) (w 0x1ad26cfc8ff041e 0x4a44ec46b58d66 0x24c46ce86df081e 0x24d4284889310c6)))) (q (q (q (w 0x13f449b868f0a06 0x286650c84aa93b3 0xd8a6cec30507a9 0x140c49a4da18d0e) (w 0x369638f80769b47 0x13f415647278e4e 0x4844fb86dc9b4f 0x27de1b083650716)) (q (w 0x2df434481b1027d 0x36125bec4e909ce 0x1e3c3c587d51086 0x6bc06681409b0b) (w 0x1b3a6d4c4e709c6 0x20bc1a184b10b46 0x19f43a687850f86 0x345c2a088b08d9f))) (q (q (w 0x17d40b488cd03ae 0x1bdc5be893d083a 0x36ae28089330d42 0x337a6d6c6710d95) (w 0x210442287f10f82 0x2e9431f86ab0dae 0x161c30d86f7127a 0x142446689390d42)) (q (w 0x24dc34985f50bde 0x23fa66fc5d91b56 0x169c473820f06fe 0x1aac1d44daf99fa) (w 0x1bdc3504db18c7e 0x36c46dac93d1b67 0x1fbc3f98a0b102a 0x218c498892b1b5e))))) (q (q (q (q (w 0x17d446685090bb2 0x17bc49c861b0b0e 0xf426d8c34d0d26 0x19cc26c8a2b033a) (w 0x15b428785750aee 0x1e8441a86d10d92 0x1a4c431892d1262 0x34c41e8450f8cce)) (q (w 0x1b4441d87a70eae 0xe1445881c70a82 0x83c47f8ce901b2 0x169c47381fd0066) (w 0x218c49885a519fa 0x1fcc0bd850e8aeb 0x2b5c24285750fde 0x198432086670b0e))) (q (q (w 0x18fc68a450f8602 0x36e60888b629b6f 0x183c2d18c8f1271 0x16a647c1fd07de) (w 0x1c543b081510e3a 0xbc441d821b169a 0x34743688301060a 0xe644e4471d8066)) (q (w 0x150438e4dbb95a6 0x323c0df892d1262 0x22c40ee83890566 0x46408b88931476) (w 0x2d8c06c81050222 0x7f419d83ef078e 0x323e60a89388e3b 0x36f62ac855b075d)))) (q (q (q (w 0x126c27c8117098d 0x150449b89351162 0x36fe2968d090a72 0x22c26e0c6750d8d) (w 0x1fd43684dc3870a 0x33a40fe85a71b8b 0x36860908da09b8f 0x1a3c26c8c370716)) (q (w 0x2e9449a848f1566 0x13b427e8503126e 0x1aac505817b0bd2 0x2bac49c4dc9927a) (w 0x13646d08c369b97 0xe2c347817b0bd2 0x36863558a0b1566 0x18fc6d78a0d0dad))) (q (q (w 0x1a34506c5870c36 0x17d449d86f9119a 0x1a8c49c85d90bd2 0x13b449e86ab181a) (w 0x131c29686ca9b9b 0x7dc37483609b9f 0x28ec6c7892f0d16 0x40c20b83fb1a4e)) (q (w 0x131c26286a3007a 0x24dc49a88b10936 0x1be427984f50a82 0x14b4276893310ca) (w 0x3306660827c925f 0x13cc2b58dcd126d 0x24aa2b5c92f0dee 0x24ec2c38daf1856)))))) (q (q (q (q (q (w 0x17d42f48939119a 0x17642798937181a 0x20d43f9883b0f4e 0x13b4351856b0da2) (w 0x186c52389388ad7 0x36622b5c4ed0ad6 0x17a449d8cdf1b62 0x13b4351892f9256)) (q (w 0x24e266fc56b1126 0x19042ba4d8f8c36 0x169456b866107e2 0x20d441b87f30fb2) (w 0x186c18085870da2 0x17a449c88cd1276 0x176429c85ef0bea 0xcd41998a3a9b33))) (q (q (w 0x13946c986e906c6 0x2eaa6d8c1390936 0x116c01986ad0d5e 0x16942d386c90da2) (w 0x143c40987f11382 0x233449d861b0b0e 0x17bc2fa85e91272 0x366449a8db1126e)) (q (w 0x24c437c86a30bb2 0x15ac44984ed125a 0x2f6222dccdf078e 0x18fc598456b8bb6) (w 0x143a598c5db0d1a 0x233430d86c9142a 0x24bc2f785f51272 0x1352497c6a30bb2)))) (q (q (q (w 0x370c47f47d38fa6 0x1b4410788e70a82 0x1fc44e085a719fa 0x233430d850f1026) (w 0x24ac2f785f51272 0x19c4355893d0dee 0x24dc35185d9125e 0x1b1c418857a925f)) (q (w 0x1a8c4978d689757 0x2f6609c8daa925f 0x13a434486e906c5 0x3472274c1391642) (w 0x14e44668cdf8602 0x17d449c861b126a 0x17bc20e81690366 0x4e437c8db109d2))) (q (q (w 0x1a8c4978bd91256 0x1b4c37c492f8a12 0x14f42ba4bd9878e 0x198468e8ad70c82) (w 0x1f6449c861b0b0e 0x1e7c3d185ef0fe2 0x17d4466830107aa 0x17640e685e91276)) (q (w 0x15d65fa892f1126 0x366649b8d1917e9 0x23326d5c4fd14a9 0x13f46d586a31a32) (w 0x346649b85751256 0x1fcc50588150751 0x18fc3468daf0fde 0x233449d861b0b0e))))) (q (q (q (q (w 0x30346d585e91272 0x24ac1a688631262 0x13e435185d90d56 0x15d449586f7127a) (w 0x346449a43a9926e 0x12345ab43a98752 0x34664e086d08aeb 0x239c31185390f3e)) (q (w 0x8ac0e6893507a2 0xa2c281838b05ce 0x295420d8361051a 0x2194156881f04ae) (w 0xb941e24db18652 0x17ac2ea43c58dce 0x169c4e383d09b87 0x189c17d85db039a))) (q (q (w 0xf146e1893b0b0e 0x8ac11988e71272 0x3341c58ce903fa 0x219451383610276) (w 0x133c6d88329078e 0x219649788930752 0x239a4e3c5db0b4d 0x275a6d8c62306fe)) (q (w 0x45451d4dcd8382 0x140c2634dd18206 0x24e42f88a7a9ba7 0x17426eacad30c36) (w 0xd8449d86870bd6 0x34241c586370c7e 0x375e34786ab170e 0x2196194886506c9)))) (q (q (q (w 0x343a6ecc0530519 0xe2c3e683610f0a 0x123c07789a316ae 0x219447f8da31347) (w 0xea4497889308b6 0x368a432c5f50d46 0x26843ea87e91826 0x2e946eb8841108e)) (q (w 0x219449586f7127a 0x133c497889308b6 0x21962fa86a30752 0xee01a803b0515) (w 0x26d61e789b502b1 0x1c541e78b9b02b1 0x28942874b9b8f4e 0x17bc49c83010c36))) (q (q (w 0x224c0e685e91276 0x219446683a9125e 0x283449d4a258bb2 0x17642f785e91272) (w 0x282c5c34a0d8d56 0x2e943478a0c9a1f 0x289449586f7127a 0x219446683a9099e)) (q (w 0x1aac62b8cee944b 0x368e449893d0df2 0x338449581cd19bd 0xea449788931b46) (w 0x24d429c8865119a 0x30b266fca2514f6 0x23fc3cf83851342 0x73418089a307aa))))))))) (q (q (q (q (q (q (q (q (w 0x2334497889308b6 0x29ec49a848f10ca 0x188c47383a9144a 0x2ecc36b486599be) (w 0x2d5c3e18a0b1b42 0x2e9447f86ab01de 0x24ac37b8c57127a 0x133c449845b10ca)) (q (w 0x29ec49a848f125e 0x1b2a4d1c3a9144a 0x1bdc49e4a1b9436 0x21944d1892b0d1e) (w 0x3bc5ab48658752 0x17dc4cf49a3891e 0xfec51d8a7303ba 0x218c49689310802))) (q (q (w 0x14e45b24a259266 0xcfa616c48f1767 0x28a23cbc3450f2e 0x29ea66fc6430c76) (w 0x304c49a8a0d941a 0x211c4d087d50fd2 0x224c22d86d71082 0x156434786ab125e)) (q (w 0x1a3c5064da18752 0x2f6449583a90ab2 0x14e42078d709b47 0x1eec3d98da3126a) (w 0x24ac6d0863f0c76 0x24c4347855917b2 0x2f661d4845b125a 0x24d449d81fd1b95)))) (q (q (q (w 0x14e45158277190e 0x16042be86530cae 0x195e431892d1262 0x131c200849f1475) (w 0x15044588dd1099a 0x194c2c14a3b8a5a 0x24d42818a3b1a3a 0x77432b84d116ae)) (q (w 0x218c49689310c7a 0x1da43cf87f11342 0x1fa43d187d90f42 0x134618083d50f4a) (w 0x1a4c2ef8ae10b8d 0x186c0fe8c8e8c7b 0x195e33082770c1e 0x140c34585751269))) (q (q (w 0xca450486a30dc6 0x24e454a859111fe 0x17a432b85e104e6 0x494268863d1276) (w 0x55402a81210252 0x1da43ec8c8502b6 0x1e8c4dd89a10e86 0xf543ce879f0f42)) (q (w 0x1bdc4958301039a 0x218c4988bd9127a 0xea4497889308b6 0x36f2092c8650486) (w 0xf542be827385e2 0x218c49881cd079e 0x24bc449845b069a 0x18fc36b44d18752))))) (q (q (q (q (w 0x1bdc49e8ba50d56 0x3394268892b0aeb 0x1f1c50587a70fce 0x14e45ab87c30f9a) (w 0x24bc449845b091e 0x18f61d48693099e 0x1b5c42089c11ba9 0x24f45d286ab0c7e)) (q (w 0x24ec34984cf0dee 0x1b8e1d4886504ae 0x15f451dc5031475 0xf3c13983d4952b) (w 0x2f6635686c884e7 0x321617888b71452 0x24d25ecc61317b1 0x24ec31e8c8f94fa))) (q (q (w 0x219409288cd04ae 0x24ec6e48c00824b 0x15ec51887e30c7e 0x1a8a31ec93d08b6) (w 0x1b1c2f4882f1b92 0x24f431f86531276 0x283650688cc9b43 0x26845ab893514fa)) (q (w 0x18f46d08d091082 0x116c37b893d0d1e 0xea424a85550d5e 0x73450d463d8a62) (w 0x1abc2aa863d1256 0x24bc449845b0a62 0x1bdc495463d8752 0x15ec2c18ba5039a)))) (q (q (q (w 0x121436888390fd2 0x224c22d853d0c42 0x36861d484cf125e 0x1fa41ea830509a1) (w 0x73441d88390f4e 0x2332268c92f1126 0x171c49d82570cae 0x1e8c4dd87690fb2)) (q (w 0x1974139879d0f42 0x15f4243865b0ca6 0xd3443189310b06 0x219412183a908b6) (w 0x1b444978893039a 0x134436586710cd2 0x9cc09484d88caf 0x1e9c1ea8305116e))) (q (q (w 0x195c3f187ed02f6 0x1b4433486730d5e 0x24b449884d10d96 0xea422d834d10c6) (w 0x24bc44981cd1b42 0x134653e88cc84e7 0x224c0e683d50602 0x9cc29c8935125e)) (q (w 0x9442ad8a948caf 0xc0418288cd190a 0x116c431892d1262 0x7346d088650752) (w 0x24d4298892f1126 0x1e7c4e082730a72 0x368e32b87a50fd2 0x320406d849d1449)))))) (q (q (q (q (q (w 0x177c47f84cd098e 0x233449d8ce90a06 0x64128825d03d6 0x2194121845b152a) (w 0x14b44978893039a 0x49406c8539126a 0x1da46d082730a62 0x195c3d287e90f42)) (q (w 0x19043324a259b46 0x97451d4a958bbe 0x14e449a8a951276 0x28ee29c893509a2) (w 0xa447f820900f5 0x15c05982751a02 0x28ec5148a7d119a 0x368c512855b0ada))) (q (q (w 0x1f645ec86fd0e3e 0x1e944e087430ed2 0x195c3cf87a10f46 0x116c431892d1262) (w 0x73443282430752 0x4942a0892f1126 0x14e449a8da10a62 0x1b8c506407b84e6)) (q (w 0x1a3c2678ba50167 0x1ec49586f7127a 0x346c47f42738752 0x24d422dc0ef01d2) (w 0x24bc449812504e6 0x49603d892b1b42 0x18f422d80b31269 0x24f45d2868f024a)))) (q (q (q (w 0x224c03d892b0dee 0x1ee1d484cf125e 0x83c2d68ac51a15 0x49603d86a08167) (w 0x278a139c6150f75 0x2af43658be90ce6 0x1f1c53043a981de 0xea441d88350f0a)) (q (w 0x14e43e543a981de 0x142449b88931346 0x494276861b09fa 0x24e403d8c06824b) (w 0x188c3684125824a 0x18f659f86d088b7 0x195e34181af1525 0x49449a807b1aa5))) (q (q (w 0x186c1078ada824b 0x1c7e5e3833c8dc7 0x2da43b389990fe2 0xcfa432c61b041e) (w 0x1bfc497c85101b6 0x21424f1c7290e12 0x28361a2833d01d6 0x289606c852d098d)) (q (w 0x2c6a51dc07b1b01 0x186c6ac4a6180f6 0x24aa562c07b0d3e 0x269c3ec8daf0a1e) (w 0x371c06c8ce70f92 0x24ec49b85390b0e 0x17a427e89351272 0x224c56285030bde))))) (q (q (q (q (w 0x1a8451d88cd14c2 0x49447f869f0bb2 0x1554514407b80f6 0x1f4c2bd41258ab6) (w 0x1f260d981628a1f 0x28d23e9c6f7137d 0xe646b2863f0602 0xbfc0e783d4946b)) (q (w 0x29862f186a29477 0x35041ca81cf1451 0x12aa562c3cd07aa 0x1e9c5624adb9342) (w 0x206c298853d0d5a 0x2cfe333863d1682 0x1b2423085310f75 0x1abc3654b698d96))) (q (q (w 0x592640c531178f 0x1a8a680c1d70216 0x7f41434d598be2 0x17c46c74d658486) (w 0x368652b88929b1f 0x24da6d1ca4d1125 0x27043644daf9b56 0x161c2e387fd1b7b)) (q (w 0x24ec30d824b0c7e 0x17642f785e91272 0x245435586911b46 0x36d46d088cd00f6) (w 0x1b426d1c8930a12 0x20d45628db58a62 0x37263fc87f30f4e 0x9f436889c10ecd)))) (q (q (q (w 0x109c49a80530a72 0x37242d283ef0e3a 0x171c2e586390816 0x120c2c3824b0a12) (w 0x83c47f8b3f090a 0x24ac180889315e2 0x24546d088cd1b46 0x24c4496886300f6)) (q (w 0xf542bb86d08e3b 0x20143fe87a71382 0x24e449d8b3f0e3a 0x24c42ec85ef0bd2) (w 0x1ec48a8863125a 0x24ac6d088cd0602 0x83c578471d9b46 0x224c38e8a4c9b43))) (q (q (w 0x292c49c471d8c36 0x354238ec8930e3a 0x224c284871d0d2a 0x27ba38ec07b122a) (w 0x1c726a8cbff0c7e 0x24e430d83010f9e 0x7346ad4da38bde 0x245438e8da30cea)) (q (w 0x28a26adc30100f6 0x1ab4357805708a6 0x368c13e85a50cce 0x24c438889a70fb2) (w 0x176438e8863125a 0x161c30d83010496 0xe5c1ca85ef1272 0x368e03d89151ab6))))))) (q (q (q (q (q (q (w 0x1ec413e840d0ec9 0x4ac5a686ff00ae 0x1d9612586950246 0xd6c6e4c6750d91) (w 0x368c3c688370eca 0x8441008d5b072a 0x24e430d858715e2 0x218c49689310bde)) (q (w 0x92c34a85d90e3a 0x1d96180807b122a 0x1c543b68cbd02b1 0x1d963b28d68997b) (w 0x356e06e80ed0dfd 0x1b62699c61b1a65 0x146c2b449ef93de 0x285c6d481af098e))) (q (q (w 0x15a624d84f913d6 0x28be36d8a2f0af9 0x211c3c887d51b11 0x133c5d28ab31092) (w 0x245438e812b0d2e 0x35a635586d300f6 0x32340dc83230e51 0x1e9c3b68c6907a6)) (q (w 0x178418086611036 0x164431b89390c36 0x91c49d85d30baa 0x2cec1ae82430496) (w 0x1d94431892d1262 0x245438e812b0d2e 0x2afe38e8abf00f6 0x31a627a85390af9)))) (q (q (q (w 0x2fd26c4c5850b49 0x2afe55f89370eca 0x24ea6d1c1cd18d1 0x29ea4a9cafd12a6) (w 0x339c49b4dcb8eca 0x1e7c3d289a10c12 0x73427a853916b2 0x18266e589350e3a)) (q (w 0x24d4304848d19b5 0x2d643cf89a11b96 0x177c13e46098e3a 0x10bc49d80530496) (w 0x12ac49b83ef0822 0x1824076895f132a 0x1fa46728a2d0906 0x1e1c0bd89a10ed2))) (q (q (w 0x1e743cf87a10f4a 0x24c40e6853916b2 0x1c7403d8915125a 0x24d455f840b0eca) (w 0x2452304c3011b96 0x254e38e807b12a6 0x24d438e84f50c11 0x123c4ca46099b96)) (q (w 0x1e7427e817b126e 0x24541808b590c12 0x2afc205871d00f6 0x336a304cdcb126a) (w 0xc8c6ad805513ce 0xc8627a867b0642 0x1eb463885130955 0x347c30d86130cb6))))) (q (q (q (q (w 0x1cc43d48301090a 0x1e244e089a10e52 0x160c6d1878d0e22 0x13d429c878f0fd2) (w 0x1e3c3f48ce5039a 0xe54431892d1262 0x1ec48a8609072e 0x2f745ef495f8e3a)) (q (w 0x24ec49b84fd0822 0x5642ef81210256 0x33943f68715197a 0x13d40e682ff00ae) (w 0x24543048399127a 0xbfe38e807b0eca 0x172a4cac41117b9 0x177c2c78cbd100a))) (q (q (w 0xd3c6ad89951276 0x24b40ac815b0242 0x1c7403d891510c6 0x186c1fc458f89fa) (w 0x347c25580ed13cf 0x157c242851318a2 0x27043f38da30b06 0x7343a087431342)) (q (w 0x144e3f0853909ea 0x31f23f0cccd1ab5 0x26ec4ca893b0bbe 0x2fbc4b18121069e) (w 0x14c02a87e102fe 0x13f435285130b1e 0x14e427a8937081a 0x1ca419087a912be)))) (q (q (q (w 0x1d941cc893d039a 0x1cc43da892d0e3a 0x18241cb839505fe 0x218c498807b122a) (w 0x35bc673458f8602 0x9142078d5b0c9a 0x1f86095835b0496 0x257c29c84f50b1e)) (q (w 0x1c740e687290642 0xbfc39887b5125a 0x24543048397072a 0xc86431893100f6) (w 0x120c1f78a191459 0x564029842d0856 0x24ec27e84110a26 0x1a5c34a8353126e))) (q (q (w 0x1cc43d483210cda 0x13d429c82ff0e52 0xe54431892d1262 0x18241cc81cd072e) (w 0x1c7403d8765122a 0xeaa17fc7651abe 0x1a541ad8afd024e 0x102c27343218496)) (q (w 0x26ec1ad85cb0242 0x1a542ba43538f0e 0x17bc353807b122a 0x1fc442186e31272) (w 0x4ac1ad87890f16 0xbfc495871d126e 0x245418b824b0d2a 0x26a437143ab80f6)))))) (q (q (q (q (q (w 0x210c4fe45139696 0x171c09087ff09ca 0x1a5424686771996 0x259a2bac63f0496) (w 0x16345f88ca5074a 0x20d44a98cbb0dae 0x1e1c505874d0e2a 0x2d5c3e187cd0f8e)) (q (w 0x13d4355863f0aea 0x24c40778db3127a 0x24ac38e8863125a 0x245418b869505fe) (w 0x16da2c7c3ab00f6 0xd042c2860983fa 0x20143fe87850e66 0x18fc20585750b9a))) (q (q (w 0x1bdc49e85690d56 0x24e42f78bf907fe 0x24ac38e81470a26 0xc5c125869505fe) (w 0x24d41d5807b122a 0x1aac36345138b1e 0xbbc3c388350642 0x36843f787f30606)) (q (w 0xffc49c861b0dc6 0x36426384c90a5a 0x163c49a849b0a26 0x218c49883170756) (w 0xbfc38e807b122a 0x1ffc4218dbe8643 0x1a5431f8d170b8e 0x1aac03d89150496)))) (q (q (q (w 0x1a8c2f789390b0e 0xc8447f8db3127a 0xc862ef82ff1256 0xc5c4d18d6b06b5) (w 0x306468d43ab8256 0x123c3c489a10a27 0x13f449b83ab11fe 0xc842768503126a)) (q (w 0x245438e86950496 0x15d617f892b00f6 0x1bcc2ec863713b5 0x154c5d286f719c2) (w 0x1f0c0bd89bb09b2 0x15d41ae838b0a26 0x123c09583ab11fe 0x140c27e8935126e))) (q (q (w 0x1a54125832109da 0x24ac38e807b122a 0x17a4670432185fe 0x1f0c0bd84d9174a) (w 0x19bc190893b0a26 0x24ac18b88ff0cf6 0x245409584cf05fe 0xeae38e84f300f6)) (q (w 0x144e0ac81c11a35 0xc8449d86f71af1 0x32222bac2ff1256 0x144c02a80570646) (w 0x13646b487d70e2a 0x24d42ba893d174a 0x24b449884f30756 0x23fc33d866f10c6))))) (q (q (q (q (w 0x133c17f892b062e 0x1ec48a871d0256 0x24dc6cc8bde8757 0x24ac190893b0756) (w 0x10442b4451385fe 0x1c740a38513126a 0xeac49b8bdf0dee 0xbfc49583211276)) (q (w 0x300c49d43ab80f6 0x1b2a289c9370642 0x5022b4c33f144a 0x14f42bd4141835e) (w 0x125431d8cdf179e 0x56426c8d090396 0x2c2c3ea87e91086 0x1aac279878f0f16))) (q (q (w 0x91c12289b28aeb 0x1f5402b89d88b1f 0x24b4498878f0aea 0x13b4095869710c6) (w 0xe942678ba50d46 0x338449e8d69074e 0xbfc49583210a26 0x15d603d89150e3a)) (q (w 0x140c49a85390fc1 0x13b434b83ab125a 0x1ecc64485750d46 0xe9443189310e12) (w 0x338449e8d69074e 0x1c7417f892b0a26 0x29421d5c07b122a 0x140c0e589350a72)))) (q (q (q (w 0x1a8c6708ba50756 0x144c26782ff1256 0xbfe03d89150e3a 0x56433387d90e89) (w 0x1eb21d5c1cb0606 0xbfa289c5310a7a 0xbfe190893b0bd2 0x6ec2ad8c2102b1)) (q (w 0x134617f84d08643 0xc142bac621116d 0x1d1617f8d728d4f 0x2dc23b2c4d11269) (w 0x2af41ad47c381de 0x17d414382430a72 0x245438e812b0d2e 0x8ac17f88cd00f6))) (q (q (w 0x1e1c4e087c311fe 0xf240ac873f0e82 0x4ac17382ff119a 0x1c74278807b122a) (w 0x1f0e17d88e70eca 0xe1445881bf1369 0x239c3e1887711fe 0x2454095869705f6)) (q (w 0x1d9438e84f100f6 0x3bc4f48be88f87 0x1f86278812b062e 0x21de38e80e91a35) (w 0x21dc2478cdb0e39 0x1f8447f887719ee 0x4ac27887c31256 0x1d9438e807b122a)))))))) (q (q (q (q (q (q (q (w 0x14e45418cda8f87 0x2b4a3f0c9c11342 0x36ac46648778fea 0x1f0c49b88b785fe) (w 0x239c31389388f87 0x1c7427a8c8e92a7 0x35424afc2ff119a 0xea447f49638bb6)) (q (w 0x233429c8c8e92cf 0x36ac5d249b585fe 0x1fa417f88cd0afa 0xe944f149d99072) (w 0x3ac0a482031056 0x239c18b833f067a 0x22c41c0838311fe 0x26d44ec81cb0382))) (q (q (w 0x1c74431892d1262 0x1ec48a86910da6 0x20ec3c2882f0f0e 0x26d64af86ab0d92) (w 0x26d21d4c5390751 0x1ec48a895f195e 0x1b2441d87150e3a 0x36c44b349b58d56)) (q (w 0x257c53e89350a72 0xbfc466871d136a 0x1d163a28ce092cf 0x157a4b3c967127a) (w 0x13cc0ac49b58fba 0x1d0c45b89370256 0x24540e683d50f42 0x24ac3e1871d00f6)))) (q (q (q (w 0x30a438e47c392ce 0xe541cb8716916f 0x52c33483590156 0x1b2c55e858301da) (w 0x24d427a85390fc2 0x27043f481cd09a2 0x1e743cf87a50f0e 0x1ec48a8931116e)) (q (w 0x22de3e182ff0e3a 0x19a46c78bb706b5 0x245429c86cb0da2 0x14c17f88cd00f6) (w 0x259e38e87c30296 0x1b2c36886af0ae9 0x1ab430c86c893b3 0x14c429e8c8493d3))) (q (q (w 0x373a4ecc39713b2 0x24dc334849b09f2 0x24d44ec8b3b06b2 0x218c496893112ce) (w 0x2a4173807b122a 0x1c743e1814b01b2 0x126c27c84c692cf 0xf3c1ca871693fb)) (q (w 0x259c41d87a71a82 0xbfc03d89151262 0x1c740e688b70152 0xf3a4b3c7c3004a) (w 0x1e1c4e0879d13b2 0x1f843b24a198f12 0x1c740e683cf0f3e 0x8ac2fa828e8ecb))))) (q (q (q (q (w 0x289647f82fb11ce 0x276441d8785067e 0x14c46689670eca 0x1c740e68a1905ce) (w 0xbfc45b87c30152 0x24b4431807b122a 0xc5c51247659262 0x233403d89150eca)) (q (w 0xb9c3e1805305fe 0x1bdc6c04765916e 0x1d943a2892a90c7 0x304c6d74745927a) (w 0x1c744af84d1126a 0x20bc0bd82ff119a 0x20e43f488350f8e 0x13463a286ab0d92))) (q (q (w 0x1d96119822b12a5 0xa34121882911fe 0x14c17f88cd051e 0x24543a286910f86) (w 0x13e435148b780f6 0x19ec49b8cdb126a 0xd741ab812b0296 0x1d1434887c30e3a)) (q (w 0x23320a5c07b122a 0x23fa3b2c2ff0eca 0xa2c0fe8765169e 0x26644d0814b0486) (w 0x22dc1738ae70f3e 0x14c17f88cd0f0e 0x24541cc84d10f86 0x2f8a0a5c74500f6)))) (q (q (q (w 0xe640a587658f3a 0x1d1438e807b122a 0x24e41868a9c80f7 0x24ac311861b11ce) (w 0xbfc46684d100f6 0x23342fa87c300a6 0x1c540ab407b85fe 0x5de0bb852a8297)) (q (w 0x164457f8cf917a5 0x134610785ac85ff 0x16a238ec2070e05 0xcfa3a2c33d0cf2) (w 0x214437f87c381be 0x171a45bc2070432 0x1c2248ac2cb058e 0x684384492d872a))) (q (q (w 0xb242c1857d0162 0x5ac0d281669263 0x254e09a8168834b 0x257e5c287ab07ed) (w 0x1b2429a854704e5 0x19d418d8abd0e06 0xd1419e80df01e2 0x259e29a8bc684e7)) (q (w 0x285a50ccb5d1511 0x290a512c13909f6 0x4d41b34a438262 0xc2c1da809b1507) (w 0x19dc2d2430b8622 0x1ab430a86c88623 0x2a765a886c69513 0x1b5a55fc6bd192d)))))) (q (q (q (q (q (w 0x17ac3514b4b8ce6 0x29b645d8a6c96e3 0x26644e08dc10679 0x2ede37c8d7e974b) (w 0x8ac5db83bd0711 0x315c1b080cd19d2 0x95c19483651afe 0x17ac5268a26978f)) (q (w 0x95c1948365009a 0x370c37389f897bb 0xd845e38bdd09c2 0x95c5cf832906ca) (w 0x27e62f586a31afe 0x8d411183e90ba5 0x1a1c1b242358b22 0x17ac6e185d109c2))) (q (q (w 0x1b9c2b344e184ae 0x2f1e343859706c2 0xf14116808b0625 0xccc19883d907d2) (w 0x2f1c303856697bb 0xb94373836501aa 0x2dca303c33506c2 0x150450d4be98d56)) (q (w 0x95c3038d7e97df 0x90416c87729843 0x106c2c8828b051a 0x6b46108dc30ba2) (w 0x6419a836506c2 0x95c5cf800f002a 0x9064fc85eb0d46 0x2e4c3438509144d)))) (q (q (q (w 0xb6612b85eb0ba2 0x1dce6bf8257178d 0xa2c1468bdd144d 0x174c028841b0a12) (w 0x35fc12b82e50ee6 0xb962f586a305b2 0x1dce07980e7113d 0xd0c4ce883516e9)) (q (w 0x187c6774bdd8ee6 0x242c447890d0d6e 0x2f7448988e3121e 0x3bc29c8d7097bb) (w 0x22b4462868f0ab2 0x2f7445f8889117a 0x22c18986f715de 0xb6c0a181fd045a))) (q (q (w 0x142453e828b051a 0xfa403d840b0836 0xc5419983310ba6 0xb941b083670d0e) (w 0x27e4601824105b2 0x17ac6bf86a309da 0x2dc145424184ae 0x2f1c2ea40b7850e)) (q (w 0xccc1f442d98ba6 0x273441a8bd485b7 0x1022172c783133a 0x15c436b49f98072) (w 0x282c2ed863f1572 0x2bbe41b87d9105e 0xc7c57e8ae50d95 0x1eec14e8708978f))))) (q (q (q (q (w 0x78416289b2853b 0xb160e783c906d6 0x2f765e786590c01 0x30862fa806b051d) (w 0x60c36681710ae9 0x4ec1b14575860a 0x11f44fc84248d9b 0x22824fcc43d08f6)) (q (w 0x25f262bc89f09de 0x315e62b84f509e6 0x31c62c385db0b8d 0x1f544218d7509b1) (w 0x18fc63888030ffe 0x26ec6384c7d8ab2 0x323e31f8c89905e 0x286a64bc5390955))) (q (q (w 0x1bb265dc5410382 0x26a65ec48108fe 0xcbc40b46cd8d9a 0xed43664ccb83ea) (w 0x323e3468c8e8d9b 0x186c6774ccd8d8e 0x1b3619a86cc99f3 0x30b268bc6f90d3d)) (q (w 0x36ac4504d1f81b2 0x357e346856a9aa3 0x333630d86ab1999 0x1fa4363865d0af5) (w 0x35a642088471382 0x342432c86551755 0x195635585591ad2 0x1b6a4e3c587138d)))) (q (q (q (w 0x186c4e34bab8aba 0x1aac2ac8cba9ad3 0x131408283e69977 0x36ac4864d6b898e) (w 0x35ce17283429adf 0x210c1b1838b15bd 0x31c463e87ff0242 0x35ca63ec63f0d1e)) (q (w 0x30344be4d758cf6 0x21dc6b44d8f92fe 0xbec47b4d998c36 0x3646e34daf9296) (w 0x251c17d88f29b63 0x18fc12189f69b7f 0x27de349855918fa 0x347c6744c7d891e))) (q (q (w 0x15044444d1f89de 0x3a42a28b649b83 0x15143e584ac9b97 0xe144794dcf81d2) (w 0x375630d8d149ba3 0x123c6e54dd78bb6 0x3776358807a9bb7 0x1b1c2bd86531a11)) (q (w 0x1aac41a87e71086 0x1f9e27785390ab2 0x258a6efc23314ed 0x26b24b1c6ab0c36) (w 0x2d5a4d6c077052e 0x5e41b84de1950a 0xe6c32386d882f3 0x18fc6aa46478d1a))))))) (q (q (q (q (q (q (w 0x28543634d558bb6 0x186c29c86611bc7 0x26ec1218c709bcb 0xe2c4088de786c2) (w 0x186c2ed89630cc2 0x375a6f4c68d0c7e 0x14c2144dd78c7e 0x188c5694deb8906)) (q (w 0x37be10187029bdb 0xd926bacd7516c9 0x183c2d94df184ae 0x18c20184289be7) (w 0x2b9657286c69beb 0x132a3fdc7fb0cc1 0x37de57481150d0a 0xa3a3dec3330f79))) (q (q (w 0x176187805d045a 0xa3259ec3331679 0x35a26fcc287006e 0x136a6fdc61b1a16) (w 0xd2a6fec6c90ce6 0xefc1b04dff83fa 0x2dc1894e0184a6 0x20c436840b7850e)) (q (w 0x4041a548318b06 0x1f843f24e03865e 0xd92702c1cd145a 0x1692703c04d009e) (w 0x131c1f7852d1b8a 0x15240094e098992 0x101c6fb85930a96 0x27045764ae995d2)))) (q (q (q (w 0x71c4184aed9342 0x6c416f48318a82 0x197a376c6ef0dda 0xe0c47a4d779aee) (w 0xcd40a14df7917e 0x13402783669c17 0x85459789c69c1b 0x12943454b2f8c3e)) (q (w 0x15140748b449c1f 0x26f42e24e11891e 0x385635586d69c27 0x6b61b281ad06c1) (w 0x1a8a70bca8916d1 0xd414744e189c2 0x13aa70cc23119d2 0x2cf270dc4a3027a))) (q (q (w 0x2a946074b3d8032 0x38760fe8d68981f 0x387e10a861f138d 0x38861b0868909c5) (w 0xd82711cc0311b5 0xeee19882530776 0x353a513ce07144d 0xbac3304d4f8bce)) (q (w 0x17cc56642eb8c3e 0x15642ab8d2e959b 0x2f2e1168bca9a5f 0xec4712c33106c1) (w 0x2ce30d80b28763 0x10942e783ef1b11 0x389e27a83a89b13 0x34625eec65d17b9))))) (q (q (q (q (w 0x5140b44d198c46 0x1b42045c08b00ca 0x183c3684e29939e 0x1ac41c68bc69c57) (w 0x2db65b68828978f 0x357609584f31ab9 0xd2a0a2c1a50289 0x5a20d2c10d0462)) (q (w 0x1dac19e4e2d819a 0x15143e2476b84ee 0x177c18082768f8b 0x1efc2068c949c5f) (w 0x7cc1314c958f6a 0x124c3858c9483e7 0x73c3844c958922 0x38c61e683d5071e))) (q (q (w 0x207a156c0510559 0x1446d3481f80a2 0x29ce4998a729b4f 0x246a568c8f115a1) (w 0x1aec44c45978b2e 0x246e0848c7e9133 0x33b263fc117198d 0x16446254cc79952)) (q (w 0x33b62f98df49897 0x2f2a4fcc9f914bd 0x1ae46334bcb861e 0x319e3578cf48d73) (w 0xbfa4d1c4f51345 0xbbc54a42ff8bca 0x33d62f98dde952b 0x8d259ec0171679)))) (q (q (q (w 0x381c0d342358bce 0x23b642988ec834f 0x257a6b0c0191ac1 0x177c371495f87be) (w 0x30b62778c2c8dc7 0x34ba366c0150d99 0x297c4134d2f88ee 0x2fce23b8bf2904f)) (q (w 0x284a602c68f1809 0x1a5c6c54a138d1a 0x163e023858e9b17 0x2f3a092c4770249) (w 0x11e466f4bcf88e6 0x377e27a8e0499bf 0x304a386c6730e19 0x31cc4984c1389de))) (q (q (w 0x28ae63c8a2a9263 0x2f721d5c4870755 0x319462f4bdd88e6 0x32161828c8498bf) (w 0x126241fc3df107d 0x110c31a449988ee 0x18fc20746318c62 0x15ec05787090f66)) (q (w 0x67423c80450afa 0x1fa455982d70dbe 0x1a3c2ac84d51072 0x3424277817b091e) (w 0x1aac365882f1416 0x1af453946358a72 0x13826fac6bf0d76 0x5c10f44e18bd6)))))) (q (q (q (q (q (w 0x358600b8d60843f 0x1c32697c3e11a5d 0x1784432470d8922 0x2bbe3468aee90cb) (w 0xeaa3e2c0e90f89 0x13bc63e43ab80ae 0x317e3488c5e98fb 0x15d224ccc630931)) (q (w 0x1940b145758d62 0x348669085b29c0b 0x2dda719c6850b65 0x14ec079848f09de) (w 0x31761218c5c9c6b 0x38de10681ff0e05 0x31d422584490d85 0x18942988a289c73))) (q (q (w 0x1aac5448ad30d96 0x38f629e86d09c77 0x343e5f18d0f0f39 0x1cf6396873d025d) (w 0x2a72251c4a31745 0x56254ec9a11382 0x1b5a5d1c1cb00ae 0x328271fc6db05ae)) (q (w 0x82c5404ca1865a 0x14e42594e418c4e 0x391631f8c1a9c87 0x391e18182ef17e5) (w 0x12b2724c0dd17d9 0x3c44284e4b81de 0x270455e833e81e3 0xe7c4a04e4d9332)))) (q (q (q (w 0x393e33486c89283 0x237a728c61b0b59 0x262a729c8dd0bb6 0x394e72985e10bbe) (w 0x2cea72ac62f0039 0x18b472a4e57862e 0x39663558ab29cab 0x1c1e113862f0e0d)) (q (w 0xab272dc3011191 0x397621784270bd2 0x1bfa72fc63f1ba9 0x2f0a730cc9f01c6) (w 0x282c5988c530816 0x14b453f4bc39376 0x19e43f985a694ff 0x1a3c4864e63906a))) (q (q (w 0x1df63be81549ccb 0x20d43c287c7168d 0x14e427a86c71076 0xb2c13c4b4781de) (w 0x20f45f042cb85aa 0x20d457942d58d56 0x20f63c0899d134e 0xd761ae866f06a9)) (q (w 0x178410883f51ca1 0x262c1078910934f 0x2f844dc8ba69ccf 0x25fc07788a2974f) (w 0x391672289c69cd3 0x2f4a735c19d02a9 0x14e468e4bd38bd2 0x28461118a109cdb))))) (q (q (q (q (w 0x306e70f85db1835 0x306a737c5f11a2d 0x90c5804c1b8c3e 0x39ce283816a9ce3) (w 0x284273aca7d12d5 0x4ac0a54a118b2a 0x83c5618c2e8297 0x30bc4d48adc9587)) (q (w 0x44c3cd49a9841e 0x11fc2408bb89cef 0xbcc10482b89773 0xe346fa86f49cf3) (w 0x12042a84df58716 0x173c132455188fa 0x12043438329065a 0x1bca73dc47d0132))) (q (q (w 0x193c4bd4e7d8772 0x120435886ab14e6 0x1114223847f087a 0x16ac1f784289cff) (w 0x297c200806c9d03 0x23c23d8503084a 0x16641304e8388fa 0x26424085cf173e)) (q (w 0x137c252426188fa 0x16dc345834b0986 0x98c00c859503d6 0x1a8c1948a0906c2) (w 0x12962a884450132 0x130e23f84811cf9 0x30fa26fc31f1281 0x11f424082430496)))) (q (q (q (w 0x73c39849418cfe 0x39f61798c28987f 0xd12742c38d1905 0x4c41b24e878412) (w 0x10f42408df49d13 0xe40364df588fe 0x1afc1e14e8b884a 0x11fc24086f3197a)) (q (w 0x3a364bd8099012e 0x25dc130c5e904c1 0xd347468a351d1f 0x1a7a51ac3c704ce) (w 0x17a46244e918bd2 0x178c2a84c498fe6 0x3a4e74889768aa3 0x366a74acd3d0cc9))) (q (q (w 0x1b2a053c0a70156 0x282c4e086d70a1a 0x2ae35588111026 0x27041ea85770d95) (w 0x143642488410f4e 0x2ac332855718a6 0x21bc23880a71452 0xe741cd868d12a2)) (q (w 0x345430986210d56 0xc0428640a78c7e 0x2ac2ab86d68157 0x254443784711452) (w 0x1aac1ce839b0d1a 0x18fc68a86130c42 0x121c1808e930bbe 0x206c3b68cc08157)))))))))) (q (q (w 0xc0405380ab0cca 0xe2c749863f0bbe 0x247c1c9807b0662 0x1a3416a40a7946a) (w 0x29e74980a70c7e 0x2ae3108511133d 0x2f640f0820d0186 0x2b7419f86c90d96)) (q (w 0x26644e0836d06d6 0x2f843ce879f0f26 0xe2c49986a90632 0x25ec379864f197a) (w 0x120451a891f014e 0x2544437847108fe 0x14f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,1053962173398220933),(13,1053962173398220947),(14,1053962173398220963),(15,729666712316706840),(29,1044928033423794309),(44,1188963496839159812),(45,1188972292932182020),(46,1044930232648343685),(54,756688309946753156),(61,1523770),(67,14942214005766452543494),(69,534854781218009700555769921681),(83,1153035308422832169),(85,18112881608267889641065880966706282500),(89,468429891147571241),(91,70124781871093701105991844),(93,927846538478362758),(100,28683330126454147512456834814838538996538088325143),(103,121506639339669),(104,119859250946199),(107,7859114700806403817619),(120,119988322805688494993874950),(146,262472003526792244405626601478),(151,10256777044239291965458),(159,968378385771675807),(160,1004402782663532690),(161,963857191877664914),(162,534854781217937638013594124424),(165,130869466992083986871910408),(187,75566055071195379098968221),(188,75564874330933331311698067),(189,3383639),(191,10330559522981481201684),(196,131403183644834),(199,96725650673923516201844767),(202,14093884496544901898271),(207,1585317652275126295),(209,130869688240410236721250326),(210,815249400431583365),(211,7600882814967484694672),(212,128655344099495),(213,1004422574141300882),(214,100617260679327),(218,85837127659277656353087508),(226,12986922207441122992145),(228,1441187618107891729),(248,1126015367510270115),(249,1035923583283822759),(271,62266579616690820777009305),(282,8523427179288354660498),(288,127005875314844),(294,13208337187768711438383),(295,10846928735012546469922),(298,9408884439714182324393),(304,127007486034088),(305,1035923583082487970),(306,1035927981531652258),(313,7708078250980089489960893581336582),(317,89464347758918368374235141),(329,106179065807071620372715647736749119029252),(334,65798611401359282513404559324264660998),(339,71032730632416633300484259),(342,15436792007),(344,14794766178158820032578),(354,234973840050218156577256988285099744626166611094585348),(357,89464606297067124970258440),(362,4686004479955757940777),(364,77682044239930503562903718),(365,896316943174353028),(367,122610177982622),(370,1391662868298637332),(373,13577299091390623768621),(374,1441221704109383721),(378,90673421170501635002310673),(383,8523427204578195865762),(387,1582186420220897410657437207363590),(389,510089633608678640147733094534),(392,13134568226422340083780),(400,292180448849484047757051346952),(401,14499438109751106387972),(425,562182363670514569638821320455558934183974),(430,1396149973036613654),(431,104465887019143),(468,48384216309785),(469,32644834448701628178677777),(471,2555776747748960717202868393869318),(472,106115422937254),(474,7600927858112060326022),(477,102816619552937),(482,9482702919763586662558),(499,887298196832829572),(500,109412279795844),(501,950348591616016516),(502,1022406185653944452),(507,1459212463857246212),(508,1459221259950268420),(516,1026937276964839556),(518,21878194247),(519,21878325319),(521,1053968771944571042),(541,2150158270771006118235230364327970),(543,923326993851793540),(548,986377388634980484),(549,1058434982672908420),(551,128657491853447),(557,25502122029),(562,70126110225840184721735812),(581,14027423888),(588,37726427277001441591243410531951831103491453009924),(593,999917878961709203),(594,619040145789768921289422446760),(599,1531272257522393108),(609,1153061706232504503),(616,107598382910851808959569961),(623,1396185707433091110),(624,1071983719337091241),(628,77682892722613246647263385),(647,292182262422707962825824403526),(649,1769972933914640450),(652,124826092304153396034289690),(654,995415928669397190),(656,1387155418031357977),(663,12986931216290182504480),(671,1585315452513681437),(678,14832795804),(680,15504023759),(687,12913288357382577635358),(691,139654017663150),(692,940927525114952157389851631666),(693,13208440778806814089254),(695,391859900516835353),(698,34713830717664007994487854212870217220832712884230),(711,1582191373794258791636246970105860),(715,1148547113166889158),(718,131407344877742),(728,77682081124419699876339860),(766,13134581738870691110980),(768,124826092376219787239112746),(771,9482702941203526369427),(772,1044961022799544357),(776,1603340298196131876),(779,13134563722822712401961),(792,15906668716),(794,8523538517),(798,486445940535328816),(803,14093884496543895527471),(804,13503584176538450182190),(806,103367511405016791560798230),(807,1148548761762881719),(808,1396185707433091094),(810,572007736117223473),(811,1148555908655538335),(830,15938536383717355175986),(844,14647282313506220326966),(851,269898132273143577895952957446),(858,2576170576490284032236265043787782),(860,15237582612070249488413),(870,7600927853713409859728),(871,20273120510146707971704218003748306964),(878,1720444884026638398),(879,103367511432038939215175702),(881,1603338098971156521),(886,9445881521099197071574),(893,2028404381750012634529708617285636),(894,14352044320389790793794),(895,14499438098204019703812),(896,1825580282690812405835944039596036),(897,14647012050793696116740),(898,14794586003383372529668),(899,8449626716386507464867),(900,14610172612439680614406),(901,15089733908562725355524),(902,777511577077821967731574161436),(903,11400574283493642305572),(904,3481897),(905,1391662868097171476),(906,3547417),(907,23575750763100529028571140),(909,3252489),(910,982954919004746136508650536964),(911,107605761626497342771732516),(912,3219725),(914,3350797),(915,1582216129874555527191914881269764),(916,14462598659850004201478),(917,129661795582611912733114394),(918,14794640053176776130566),(919,128452869835063674763231274),(920,15089787958356128956422),(921,15385134061506068627506),(922,3252501),(924,1744450650320982405170890815881220),(925,3252503),(926,1744480360882367976155257424183302),(929,3449113),(930,107605761608481292780216356),(931,3121433),(932,25502367845),(933,3219739),(934,15237560108916392214578),(936,3350811),(937,3416349),(938,3514653),(939,3547421),(940,15532708014095745040434),(941,1215534907998890583072978362745919069040459780),(942,3219749),(943,3252517),(945,3252519),(946,226503757905945),(948,3449129),(949,31434026890058544154198052),(950,3547433),(951,3219755),(953,954846687443263509),(954,3481901),(955,3547437),(956,1031448572636504228),(958,11400484171913575448596),(959,549489735631257620),(962,3547445),(963,3383607),(965,3449143),(968,3547447),(969,3383611),(970,3416379),(971,119997251088368065889599494),(973,113810326306948),(979,3547457),(980,3219781),(982,14499618272979467206722),(983,3252549),(985,3252551),(987,32039854998548796428886020),(988,774708206148550700),(989,14610298737421724516418),(990,104465886945443),(991,15053020595190753755202),(992,3481959),(993,1387137825643929619),(994,26599504347345277985955862),(995,3449173),(996,689133216292995105),(997,22885007452),(999,549498532529569817),(1001,140202028310681),(1002,3514711),(1004,3481969),(1005,756693807639068712),(1007,1144003375592931454),(1008,229253878849556),(1011,230905965371477),(1012,3514721),(1013,1026909785281298532),(1016,3416421),(1017,3449189),(1018,3121509),(1021,1616852746614145072),(1023,3449191),(1024,729668911339962396),(1027,1035916984536039526),(1028,963859390498111574),(1030,810737003167514676),(1035,864780198695960640),(1036,819744202422255670),(1038,4501537032623404761138),(1039,128107467563177),(1040,954852191243370580),(1041,12617996332616766644249),(1042,486421198906097684),(1043,8560262136582059917444),(1044,11437512784544503603238),(1045,11437512784544503603222),(1046,14611532733615228600349),(1048,486437143636877341),(1049,125355600748584),(1054,1391671665465532452),(1055,37726371519691933227391263385283316031883854266372),(1064,14647012061241271173124),(1068,1148520721598988442),(1073,17114341545),(1074,454892702644117512),(1078,1126029114828538034),(1083,23958904940),(1100,1148547663124029610),(1115,8053089726611606117099180201844742),(1129,1130524467246309524),(1142,415961757322706005379592093700),(1154,1279058030247493652),(1162,108203214755541699262816303),(1165,815240603533221912),(1174,980472087565864149586362368006),(1175,983017480915911186971438923780),(1176,980554899980744526055151501318),(1184,1130517309614792743),(1193,7969817686545936883848),(1195,119311239397460),(1197,13577290084189959725097),(1199,25390246427773483714920452),(1201,572013784303386672),(1203,25502113821),(1224,175926223028269),(1225,1031445275444158674),(1226,77682892794679637986435222),(1227,837765198806908986),(1228,3416373),(1229,25502253115),(1230,3449141),(1231,2150158270771006118228631549427716),(1232,3416405),(1233,1531271707766464537),(1234,169328482099220),(1235,1603336998385688581),(1236,3984960646212179370025),(1237,11400574283493642354724),(1238,103456806871704112664787235904115217317892),(1239,25942680000359466078481550488527759928556655788036),(1240,25943270991886960299943602440687693649087540805636),(1241,1582191371073917402547305542893572),(1242,14757962764753532796958),(1243,1026915284316102803),(1244,2629943),(1245,3383655),(1246,2941285),(1247,17181614233),(1248,3416445),(1249,3121473),(1250,549485888145965081),(1251,1603340847884836900),(1252,209461327675424),(1253,169328750534676),(1254,3514709),(1255,3121461),(1256,4501491993326381342740),(1257,1387164214124494893),(1258,1387137825644060713),(1259,1585318751786762269),(1260,7707508787983437664550819758997510),(1261,886458763938104537794700689430),(1262,968378385771675795),(1263,208915397255197),(1264,990910679572750483),(1265,419240837358325359305714266051415610802180),(1266,3121467),(1267,1459226207752593412),(1268,25502244909),(1269,122060220833990),(1270,238047824592916),(1271,314473646569911892749278756912),(1272,1126024166355148978),(1273,3449175),(1274,3137879),(1275,453139856263358952626442657874),(1276,1044960472372773071),(1277,572004985391734809),(1278,120960709206164),(1279,1441187617638162457),(1280,12987079835627641561120),(1281,13577375654783514107952),(1282,100065961246871),(1283,1071983720276500646),(1284,104465887043734),(1285,3383679),(1286,119997251088368065554096134),(1287,12986931214640713572381),(1288,129757741392035),(1289,38387896264763852340985897),(1290,3121521),(1291,972895731307823254),(1292,38387379737914290720841764),(1293,549490837760442400),(1294,15571001497),(1295,1445706063827042336),(1296,209461327560736),(1297,17181761765),(1298,968391031162069145),(1299,7896030720147173081234),(1300,2150158270771006118235229424582662),(1301,7464194160628172102771762962612230),(1302,1585315453050945568),(1303,314473646569839826358074064928),(1304,314473646569911885051892269136),(1305,140752858054825),(1307,17181769881),(1308,17181745368),(1309,175926222856209),(1310,954858789118541908),(1311,17181638825),(1312,92919873962120),(1313,959367336212717704),(1314,2629941),(1315,1876184),(1316,1900633),(1317,1876121),(1318,1900697),(1319,1279039888305586188),(1320,28413151353713248679755801),(1321,990912329042010260),(1322,1769641),(1323,1384601),(1324,3023205),(1325,7600927850414539522182),(1326,3121453),(1327,127557846032520),(1328,15504023768),(1329,1148555359906414687),(1330,7969961814378463568008),(1331,869295345141858454),(1332,869295345141883030),(1333,257522057164172478927826354196),(1334,1053962173263609884),(1335,70125667260751747770007684),(1336,9445881521099196866743),(1337,1053962173263855674),(1338,100616656674966),(1339,1044961022799683748),(1340,15570837681),(1341,1900757),(1342,1745065),(1343,196277657616492),(1344,4501491969136185868300),(1345,855784545655709849),(1346,3121493),(1347,25502122043),(1348,25502244965),(1349,1040450275608510614),(1350,1441187619047579689),(1351,8560320693276444328072),(1352,8560329682331811217544),(1353,1148518522240098454),(1354,1657381293090267177),(1355,1062977070912282820),(1356,2398342471100536193044),(1357,1535756613347213332),(1358,15385070996816963215380),(1359,959353042561581192),(1360,510088726914318432774606946438),(1361,106115422937238),(1362,3137917),(1363,572016532612669495),(1364,1441256888481480736),(1365,1022438076189417620),(1366,6085460710890110692861538700902412),(1367,17181253785),(1368,1148520721599053974),(1369,1720444884831887422),(1370,1031423832416919700),(1371,11585104753182225391642),(1372,13577375654783514107984),(1373,1062977070778040533),(1374,25502122035),(1375,1148542164492017842),(1376,3394493675977620979744),(1377,3984960646211776692265),(1378,53171269989667405922270528087676813318),(1379,1720444882952634419),(1380,11585127269531094761514),(1381,127008022773910),(1382,125905424138373),(1383,20737638508),(1384,1053962173263740972),(1385,25502408812),(1386,1044952224827121797),(1387,1657384043480096785),(1388,2150098839976533167854894152990724),(1389,15384998937023700680772),(1390,169328750534692),(1391,1720444883556819006),(1392,255045572327589054522597621764),(1393,972894631594500229),(1394,170982246285404),(1395,1441221704109449264),(1396,70126147105814232777859205),(1397,127008962683044),(1398,1878051628054650948),(1399,115154870340786686197014617),(1400,32644797613767974040444964),(1401,14021128836867211173924),(1402,1396180759362289671),(1403,209461327675440),(1404,486424497843789872),(1405,35738087776301),(1406,11437445230550093021225),(1407,127008962699430),(1408,968374537145335961),(1409,1387141124380270633),(1410,114861087431616193937244196),(1411,472919693773339706811528429588),(1412,1044961022799282309),(1413,3514649),(1414,102761941677051505598177305),(1415,1387199398496583700),(1416,968378385771675801),(1417,175926222913565),(1418,17181630617),(1419,17181745321),(1420,175926222888992),(1421,2097305),(1422,2097367),(1423,15571017881),(1424,7969961829224420925593),(1425,26598766324441800062976008),(1426,1441187619047448601),(1427,1040435979809603753),(1428,7969961814377993765000),(1429,17181761752),(1430,11843273600171703156777),(1431,3800484171886946000916),(1432,1612358492500041798),(1433,17181769941),(1434,125908847075538),(1435,12986922207441122992153),(1436,1144042409799172205),(1437,11437373172956055093273),(1438,963870936913961112),(1439,2190757752903946146524877566640134),(1440,549498535147077680),(1441,3247009808025143975961),(1442,36876222409345661026320404),(1443,4501491989477687853081),(1444,1387138925356941332),(1445,14093884494345342271571),(1446,1582191373794443236556237485244420),(1447,169328482099236),(1448,12544339963460102823956),(1449,11843201542577665228825),(1450,26296534919090384597680153),(1451,1531272257522515988),(1452,1441187619047604249),(1453,108864805871769),(1454,14056905430107817787428),(1455,3984965149814021316644),(1456,1657384043479703561),(1457,7969952814327443783828),(1458,4501419933535065227284),(1459,11437512780696078565398),(1460,14611532741313689141314),(1461,17047421120),(1462,35665710034614559919357984),(1463,26296534932601183614009369),(1464,15503917225),(1465,25502367773),(1466,25501851677),(1467,27808540860944495759736852),(1468,1144031965311123575),(1469,1144040761404145783),(1470,76774759507355977991512214),(1471,1126026914529951907),(1472,114362364010649),(1473,636378257774015599880288223401),(1474,14351864145614343290884),(1475,1720444884563509310),(1476,230905629999196),(1477,1387141124380196884),(1478,1044931881915957393),(1479,9408767324130752200838),(1480,1387138925357015081),(1481,130857454854279),(1482,1026913077574344741),(1483,767600205018266526022473416754),(1484,1044953874766020677),(1485,1072111388502102072322439716872),(1486,999917878961922198),(1487,127558852665510),(1488,12544200349672563974164),(1489,10330573020586223779857),(1490,1878060424415846436),(1491,3800322047248498597929),(1492,1026915276597567525),(1493,14093884496544902135839),(1494,1040453574210543766),(1495,25502408796),(1496,549485887340560413),(1497,549487538755747860),(1498,8707908163811694452905),(1499,139653480448169),(1500,1153061706232504507),(1501,8412471985915394564120),(1502,62266690297155812051779642),(1503,8191327264457341984921),(1504,7822230224806444441746),(1505,1022603762377029074486142230629),(1506,28186722396),(1507,3800443646087973494825),(1508,8449410519962276364451),(1509,779215655408902277),(1510,93697912764126968506892313),(1511,32039854998548797636984838),(1512,1148555358832672879),(1513,130857387704535),(1514,14021056770476006350868),(1515,108203214782563847118823462),(1516,3113067),(1517,130857387704486),(1518,562166742868225056456674742646906604994566),(1519,17181761751),(1520,175926223028265),(1521,175926223028249),(1522,228702781161497),(1523,2398355981899552464916),(1524,25502408733),(1525,1053962173263904832),(1526,12544200349672429223955),(1527,549490837491548189),(1528,10330573020586223763473),(1529,314468810017930061360973086726),(1530,1900759),(1531,1761385),(1532,17181745367),(1533,13208332683067693391913),(1534,30830486412029406969200646),(1535,1720444884832018494),(1536,1892568),(1537,1892567),(1538,314473646274691918979631038534),(1539,2097381),(1540,9371986446866886082728),(1541,9371999959316109738182),(1542,1876183),(1543,1715941283929243707),(1544,954852741670437013),(1545,106398091230327482840948761),(1546,129757876101284),(1547,1035932928931324066),(1548,1531270608053313561),(1549,4058747622506614882349),(1550,69519986951421555606069398),(1551,2810137),(1552,96768365985945),(1553,963857191877664917),(1554,7896030720147173081237),(1555,107598382910851810972770345),(1556,175926222913561),(1557,175926222856217),(1558,67076048461844),(1559,13134568225872584024105),(1560,119688341966159519812812806),(1561,19647000139807061178581012),(1562,1387176308752285716),(1563,68626101373420936270873794360755544146),(1564,1261056275853246471),(1565,93392766575038129494204441),(1566,1531271707766267929),(1567,123615543040430598565117958),(1568,102767181133343787298562073),(1569,27404360062709763976092039114932252269254893764612),(1570,127007820791892),(1571,176475173437476),(1572,69956627460753156856897240431524651044),(1573,129757876101325),(1574,1720444884563222559),(1575,13577375654233758277680),(1576,1531273906991308820),(1577,1720444884832018526),(1578,1387155418434150425),(1579,117661972496473),(1580,1720444883556638779),(1581,1053962173263708200),(1582,1044962122310475815),(1583,519972560624343499848986184128841321152518),(1584,1720444884563222575),(1585,1860053724232704050),(1586,1720444884832141391),(1587,50033685340228),(1588,1585318751585435673),(1589,1441187618846269481),(1590,1441187618846138393),(1591,12986922207440921993248),(1592,13208400242012121243686),(1593,193519952715808),(1594,9224173766658688598148),(1595,12544182333624384331796),(1596,202317119479856),(1597,1261056276323049479),(1598,55314923860273309646774357),(1599,815240603533221972),(1600,3113051),(1601,175926223028253),(1602,7707538502171563814407222912598022),(1603,13134568226422339739683),(1604,14056950469402760618022),(1605,105564659392553),(1606,89464348029139843910148101),(1607,1715941283929563174),(1608,886463599936530901493638414374),(1609,1031449119036588164),(1610,267898183850559459647635643346037609508232057520701444),(1611,1531272257522516036),(1612,19647221523255592023654417),(1613,564532698138107373520033136656),(1614,202317388120143),(1615,1531274456747122755),(1616,819754649997312054),(1617,193520221225039),(1618,208915397255245),(1619,94905178124557991190716439),(1620,106115019145244),(1621,1148524020133937302),(1622,14093884496544902504510),(1623,10330573028283207852040),(1624,1441187617638129681),(1625,115457101795695841518247991),(1626,11437445230550361497641),(1627,973040820109872077192202076164),(1628,12961311729172319095035640455412973574),(1629,572005537026383897),(1630,140754603163855),(1631,11585104749882549493786),(1633,13134568228071808999492),(1634,208912914014237),(1635,106106362101788),(1636,93696104699460626004828182),(1637,7084364974254520827968),(1638,572013784303632422),(1639,14056833363716612964420),(1640,4501491989478694395924),(1641,549498532529512473),(1642,454899300452081689),(1643,414366903805747225),(1644,572013781484757033),(1645,1531270608053280788),(1646,128105185067060),(1647,314470320990737138909272211462),(1648,17114661057),(1649,382841706414153753),(1650,193519750946833),(1651,12544200349122673451028),(1652,100617461989524),(1653,55012803243485373355442204),(1654,1031438677166071941),(1655,76773430922894022038691865),(1656,28412966877252667945926681),(1657,549496334512922665),(1658,1031448573777453225),(1659,12581075788782494711816),(1660,76773430922890173747994649),(1661,574474002033319326497803395237),(1662,13134550210374361522217),(1663,20737392699),(1664,7969952812676565639318),(1665,549498531724279844),(1666,549494683433582633),(1667,549499634927337552),(1668,1720444884832075863),(1669,23958863980),(1670,4501473983878291365929),(1671,4686004471159664918553),(1672,970568567251581107387169374214),(1673,1715931938416295984),(1674,572017633064190000),(1675,17047552192),(1676,27985149997),(1677,869296994811068444),(1678,486439341653360672),(1679,6752323572678391423061),(1680,71335183677956398759051412),(1681,8560320693277451124884),(1682,463926290647719977),(1683,887309743919513732),(1684,100617462005910),(1685,93998336402091954315771942),(1686,3991994022093162792976291258330381132134219782),(1687,572015433168289863),(1688,25942680003083386629978382538154258800297690316804),(1689,4058752126109262315568),(1690,11363649242107861958661),(1691,25994524856629262324645892),(1692,1153061709118038183),(1693,21542944876),(1694,3023169),(1695,175926223028255),(1696,175926222970911),(1697,14056968488198980911154),(1698,102266796204086),(1699,69218973125743600217522310),(1700,990910679572963476),(1701,1031443076219551892),(1702,117112082825364),(1703,1040457421292904614),(1704,92918933798936),(1705,2097365),(1706,38387896264763852811067440),(1707,120960574849172),(1708,15369699497),(1709,118780098020886115820675078),(1710,10330568524683446263828),(1711,1612358492500041766),(1712,7896030721796641939608),(1713,2393557092557860895820887300947988),(1714,1044931881914916901),(1715,11400637341584805478450),(1716,195719982784548),(1717,544758907139085341769740632196),(1718,30528587061574420576673817),(1719,98967388602420),(1720,292182262422707962826025648148),(1721,27808540860928552639692820),(1722,36875632095519252395884564),(1723,292187098716354298092433571910),(1724,17181761749),(1725,13577299091390623776813),(1726,3136239255646816829469),(1727,17181761705),(1728,2097321),(1729,103370499912668569821437974),(1730,770037092184134283608329797654),(1731,13134568224771864559652),(1732,59155473600388427106209803440233447525),(1733,103374594981762692249215001),(1734,990910679573217413),(1735,116554944135252),(1736,14093884494345342271579),(1737,7969952822022146015365),(1738,1126029114962755762),(1739,990910679707459780),(1740,69825901404196),(1742,175926222782481),(1743,8412553066102185599013),(1744,32644797613767974376046633),(1745,1585318751585706009),(1746,14315015690164528848900),(1747,15436816583),(1748,65289927305006456155340949),(1749,1761449),(1750,25502179420),(1751,1026926279700283441),(1752,453140762256751892397659226133),(1753,17114529985),(1754,25502253147),(1755,572016533284118576),(1756,7969952814327443783833),(1757,572016530666479648),(1758,27985395820),(1759,954868685662224433),(1760,85772108275736),(1761,1071983718196125862),(1762,23958749276),(1763,453140763732509434342401654876),(1764,25502253107),(1765,4501401917487086542873),(1766,1585318751786737689),(1767,3984893083423219097625),(1768,954862637341638700),(1769,120960574963860),(1770,572017632795729968),(1771,69825901404208),(1772,1044931881915957257),(1773,4501401918586799497241),(1774,1523835),(1775,382849953153884180),(1776,1715919842244706324),(1777,202868083490908),(1778,4501501007125524684848),(1779,1022595903178465838542411849829),(1780,6752310041537269243952),(1781,1044943978355105801),(1782,25502408749),(1783,982944340424173133789904551940),(1784,1040432131183288470),(1785,1044961022799544429),(1786,1148531708795543607),(1787,963876428901089308),(1788,1044931881915957381),(1789,67077122334756),(1790,940937797368384098257332650006),(1791,99517748903973),(1792,1148518522240229545),(1793,99516809453715),(1794,6235720156976914792593),(1795,12282380423),(1796,534854480019477860843445330018),(1797,7896030720696392024215),(1798,12752183431),(1799,75566202636138020875944082),(1800,36876222391330712760590361),(1801,107900983327660189825122374),(1802,1720444884563640414),(1803,14611532741313353596994),(1804,8560113508450655608965),(1805,999917328065290387),(1806,195724143550565),(1807,1603338098971156525),(1808,67103352950434546010480806),(1809,127004868001832),(1810,104466155495590),(1811,5704687641),(1812,20737523804),(1813,25503309916),(1814,7969714099905545527432),(1815,10920936398134553395236),(1816,980545228057575189967366504454),(1817,1062977070777917636),(1818,391859900382593053),(1819,119988322805682997972582406),(1820,76773652536054176459833476),(1821,7707630116685868182297531404910598),(1822,25502253133),(1823,14093884496544902397999),(1824,4501460443938794315788),(1825,1531272257522401300),(1826,38387379737915390433820708),(1827,314468810017930061361174618118),(1828,12544200349672429264915),(1829,102762089264516544363667481),(1830,229254348840980),(1831,25502343276),(1832,1603338648727093284),(1833,126459139391593),(1834,8744788135113588580515),(1835,11437373172956055117849),(1836,210015244443710),(1837,810740296265924657),(1838,972895181216448648),(1839,572014334193737776),(1840,65305221540006800557070358328972984324),(1841,14056905430107817402404),(1842,963869284827586612),(1843,8486529193584326156325),(1844,8412670144302153113621),(1845,84628054283725385901482004),(1846,486435493362663456),(1847,139653346230441),(1848,968374537145229351),(1849,959354691829006472),(1850,13892919380),(1851,7637767287119287591058),(1852,90673421260580225223573545),(1853,1044948925151600807),(1854,1441187617906696217),(1855,13893034107),(1856,7221112285949671230535610447708196),(1857,1044952225431224472),(1858,1441187618846335005),(1859,1387137825308483604),(1860,824256599484997779),(1861,574469467897412977287199064201),(1862,1153035316946714750),(1863,113811668664422),(1864,2097383),(1866,1445715960505434160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc06181ff0155 0xdb436486cb17b2 0x1e544e089a5067a 0x15445cb87891332) (w 0x21bc2388d0512e6 0x1bcc1c5826712a2 0xc5c354847f0902 0x24cc65e84c3123e)) (q (w 0x29c4a2897b1772 0x35e456f89768157 0x33c43c5896b1086 0x14362ac83171676) (w 0x98a40dce5912dd 0x1b7c00c896b1af2 0xec455181210286 0x28d64b78099012e))) (q (q (w 0x2b7e5b480db1c6d 0xc644e5833d17b2 0x1f5451a89330d6e 0x210442387851382) (w 0x143448f881b1092 0x99c4a8886f08e2 0x156434780a7128a 0x25bc27981470156)) (q (w 0x2ae58d889c814f 0x29e35084fd014e 0x109452f840300d9 0x206e2f482628a1b) (w 0xd8c1b081430032 0x51c2678099012e 0x206c1b3484784ce 0x211c19983350286)))) (q (q (q (w 0x26404b84cf0d3e 0x51c053838b04ce 0x206e27e896e814f 0x25aa053c6a1014e) (w 0x13f4281896f0ade 0x15444b94847923e 0x1a840538846946b 0x2a1436340a78156)) (q (w 0x31f42f78972908f 0x17a44b7896b12ee 0x1a7c52fc4fd0a06 0x29c48486a10652) (w 0x1ea261c4c312f6 0x2e5e4fd8a8586e6 0x25cc29c861b15c9 0x25042f7831f06aa))) (q (q (w 0x33841c589330d52 0x25ec3798bb9197a 0x25ac4b7812b172e 0x1204350850309fa) (w 0x247c053890908fe 0xd5658d889d0986 0x25cc3278cd51265 0x227452f85ef12f6)) (q (w 0xd544a2847f0902 0x29c48483290d3e 0x5ec6c540a78a12 0x22745ac879d0f0e) (w 0x3a342ac83990a12 0x251418080a7123e 0x1a8458e896f06aa 0xbdc3118d14814f))))) (q (q (q (q (w 0x23c21aac63f0bbe 0x25ec1aa84c386fe 0x99c74780a70dee 0x17645014941869a) (w 0x12962a884a512ee 0x280e2c285e90b9d 0x17846f48d0d12ee 0x20dc3ec84a512e6)) (q (w 0x1b0c53685410da2 0x188c1eb83730702 0x10f424088f105ee 0x99c23e8445088e) (w 0x29c37b897b0d56 0xdfc4a0891f0652 0x12962788dda87af 0x986133834d04c1))) (q (q (w 0x247c73f8a031a19 0x178423e848104c2 0x3622130c55112e6 0x11ec24085e90a12) (w 0x22742a8897308fa 0x20d43d387f313fe 0x186c35886c91076 0xe141bc8a6d1266)) (q (w 0x25cc2f0826111e2 0x1114223843d0aa2 0x23c2130c3d7128a 0x193c1bc891f1a4a) (w 0x33a2361c47f0902 0xf44698891f01b2 0x15040e38641178e 0x1d5c3ec8a6d0cc2)))) (q (q (q (w 0x121c24283850f4e 0x7f4108883b106e 0x37ec3648b4111e2 0x1b0c49986b11a1a) (w 0x161c30d8e5f12f6 0x11c42228447087a 0xf5c4a2830110de 0x1b0e13089770bbe)) (q (w 0x3a0c44e8ce312d5 0x251413385ef149a 0x24cc361897307ae 0x280e24f83ea9283) (w 0x16c452fc2290476 0x16c62838a4d1a8e 0x2704572c5410da1 0x4442d84b978f3e))) (q (q (w 0x71c6fa83ca8b63 0x18fc4bd864f123e 0x1b4441b87d90cc2 0x22742d8896b0a8a) (w 0x23c43118b9713fe 0x25041bd837914da 0x10f424086c312e6 0x21cc222844708fe)) (q (w 0xf5c4a28301014e 0x98613089770bbe 0x20f41398e630679 0x11c42f0820f0c36) (w 0x111c536895110de 0x984484843d088a 0x18fc1c582d484e7 0x19bc327897b06c2)))))) (q (q (q (q (q (w 0x90c03d891f062a 0x38bc56e8b4f067a 0x11fc2408769133a 0x9cc4b9855112ee) (w 0x2c4a16ac2611212 0x111c53682d50f42 0xb56180843d088a 0x259c06f8e370f75)) (q (w 0x184c31089c11c9a 0x71c1ea8d1d0f3e 0x11c418082d50a82 0x111c536895110de) (w 0x984484843d088a 0x171c12183b085ab 0x272c33c891f00f6 0x25ac0798bb1134a))) (q (q (w 0x1a34684896f13d6 0x15444bb85df0c7e 0x11f423f827312e6 0x20bc50589bb0d56) (w 0x15045d7883b0f0a 0x10f4222844714da 0xb544a286f712f6 0x9ce1308909014e)) (q (w 0x11f423f8501177d 0xf2e5af834285ab 0x83c6cc85e912ed 0x242435185ef12e6) (w 0x1840b543d784c2 0x291c4b946c3820e 0x24cc73f83191a0a 0x12041eb897b0c9e)))) (q (q (q (w 0x1424130890908fe 0x251466b893287af 0x11fc24086f70c9e 0x1f1c3f34941814e) (w 0x140c4b5848f1c96 0x984484894112f6 0x2ee627683d7113a 0x14365dc85ef0a19)) (q (w 0x99c23e808f08f6 0x186c4b94bb987ae 0x1db46244bb99772 0x284c41d883512ee) (w 0x83c73f86550d8e 0x98448484810bc2 0x25ec2ac84f31772 0x25061eb889d1282))) (q (q (w 0x11ec4a0850d12e5 0xf5c133847d011e 0x143429c896a8a1b 0x99c34d8e831283) (w 0x27e25dcc3d7014e 0x3a2c54749f99d06 0x11f4047847b0bde 0x282c3398c52951f)) (q (w 0x16a469387ef13ee 0x156443983ef0802 0x45403649f78b0e 0x25dc4fb8e5d099a) (w 0x178410785e91282 0x2ee4547897313f2 0x2424133808f08f6 0x1434296827304c2))))) (q (q (q (q (w 0x25bc1eb889d09e6 0x266471b8a0c811f 0x184c3cf80db0f76 0x7343e78c291532) (w 0x39fc298853d0602 0x1bdc32789451266 0x2274286808f12f6 0x11fc240896f07ae)) (q (w 0x29c4a8886f08e2 0x2422047c2611212 0x27ac4b582611c4e 0xb5444e847d08fe) (w 0x37d45d3408f811e 0x242405383c70df2 0x986047891f04c2 0x33641ebc37700f5))) (q (q (w 0x23c48f86f712f6 0x9844a28273014e 0x23e04782671d1e 0x38dc42880e3067d) (w 0x3c60788344814f 0x1b22130c24b0ad5 0x151c36842738c46 0xa841b7450d8c42)) (q (w 0x27de31086d09283 0x38f24fccdf50799 0x1abc3dd8a8f8c42 0x3040ef870316d2) (w 0x21bc238882b1052 0x37d40178bd912a2 0x25dc30d8a34974f 0x26945d386951c9e)))) (q (q (q (w 0x1e1c4cc89c1169e 0x28d648f879d0f3e 0xf3c0e3837d14d9 0x37d421e8445088e) (w 0x120423f864f123e 0x2ee60ef89b2974f 0x27e417d8ba711e1 0x11fc327891f146a)) (q (w 0x1be40554a358902 0x2e7a055c3c7039a 0x17ac5cf4ba78bce 0x2efe04788d704ae) (w 0x2f1e4848a350155 0x2124624c7a7079d 0x90c5d3897298fb 0x1a446dd8b6d0c36))) (q (q (w 0x2ffc4bb8bbf123e 0x23c46b8bc718fa 0x242451a897b0d56 0x23c2f888d6974f) (w 0x20ba5e3c3c71a2e 0x25cc30d8ad31bce 0x25dc346863f178e 0x247c198897b177e)) (q (w 0x25ec5d3838b0732 0x31f251ac909146a 0x25ec1c98c590156 0x3562055ca351266) (w 0x11ec5c04ba78a12 0x16941f7808f11ae 0x1b242c388350fe6 0x28d449986b10c36))))))) (q (q (q (q (q (q (w 0xbc44f14bc78bb6 0x2f1c44e8c2918b3 0x2544437847115ae 0x37ec10382190bb6) (w 0x63c41b87d90f0a 0x1e4c18c883b0f4e 0x1ac430d86c9105e 0x2f1e4848a351266)) (q (w 0x23c46b85391ce9 0x32f62818d2298fb 0xb544b58e271139 0x1a4c48f896f13d6) (w 0xb5623e847f0d2a 0xe2c1e782c50799 0x19fc40e86f5018e 0x11c423f84810b0a))) (q (q (w 0x2ac16a895110de 0x1e4c35887a7031e 0xcf44e5802f105e 0x31f4543883b0f0a) (w 0x242451a89330632 0x2f7452488308157 0x20741b7851702e6 0x87400381e303c2)) (q (w 0xbc4394874b0eba 0x25444378471060a 0x1ac43d3818f05aa 0x272c017882f0f26) (w 0x16d431982b30c1e 0x1e1419e81fd0156 0xc6463e8a871076 0x17c44848a351266)))) (q (q (q (w 0x2f1c4b9808f11ae 0x2072162c447087a 0x78c0f080f90e1a 0x1ca410e874b000e) (w 0x71c0e787350ebe 0xf546148e31071e 0x21bc23882c5079a 0x1ac43d3818f05aa)) (q (w 0x272c017882f0f26 0x2ac2da86330566 0x20ec3c2833d03fa 0x24cc18c8c7d150e) (w 0x235c2f88909146a 0x10f45e38973011e 0x15444bb40ab888e 0x30c4d942c58156))) (q (q (w 0xc14178802f040e 0x26945a7818f06da 0x21bc238838d15f2 0x20bc3c9831912a2) (w 0x1b2441d87850f4e 0x1ac416289730c36 0xb164848a351266 0x25dc1628bbf123d)) (q (w 0x37fc2d340ab8156 0x2e7c2eb85d90b0a 0x235c23e848104ae 0x33a2162c329011e) (w 0x39fc0558dfb03fa 0xb54162897685ab 0x1b2441a87f30156 0x1e6a162ce7f0c36))))) (q (q (q (q (w 0x44408281191ac2 0x235c23e847f13d6 0x347c4b742d5811e 0x7f416a896b1b56) (w 0xb145df89771bf6 0x39fc04788d70156 0xafc0ae8284858b 0x9442ca81fb06ca)) (q (w 0x42407e83890f36 0x235c119834b021a 0x33d215fc329011e 0xd2c3cd811d0b2a) (w 0xca404788d70466 0x235c23e847b19da 0x2f243cd42d5811e 0xb541c28113055e))) (q (q (w 0x2642238365019a 0x23c46b82330696 0xabe1e382bf0652 0x2d9216ace031ced) (w 0x25bc2a284f1091e 0x11fc0828e1b12d6 0x36473f80ab08fa 0x1c34676879a8e1b)) (q (w 0xabc12882d514da 0x1114223847b087a 0x235c119834b08fa 0xafc44e8329011e) (w 0x2ac1b482c512e6 0x36dc4bd42af878e 0xbec240847f0c9e 0x29cc1bc88f10c46)))) (q (q (q (w 0x111c222843d055e 0x2efc4bb42bf8156 0x176468b42bf857e 0x29cc32783c7057e) (w 0x111c222843d055e 0x25ea157c48108fe 0x2b343cd42bf93f2 0xd2c196832f1cf6)) (q (w 0x23c46b82330be2 0xb5604788d6858b 0x99215fcae7057d 0x10f431980b71422) (w 0xb542f88099088e 0x1084147443d8aa2 0x7dc50885b70582 0x8cc2a8809904ca))) (q (q (w 0x99616a85f10d46 0x108437a867f0b6d 0xf0c132828b1a2e 0x8cc351843d06f2) (w 0x12042f882af0156 0xb5404c809708fe 0x1d8410d4265878e 0x784065800b8016)) (q (w 0x1a542d2874d0066 0x21bc2c385db1ad2 0xacc19d808f12a2 0xdac1b688350fe6) (w 0x186c364882f0f26 0x1ac418f826512e6 0x2ac1bc8933071a 0x25ea065c2af123e)))))) (q (q (q (q (q (w 0x173c33f86f509be 0x25dc6e185eb0486 0x1b2441787870196 0xde449983c30d62) (w 0x26404b847f0902 0x25cc30d83c708fa 0xb54157891f04ca 0x1e9c15f40978156)) (q (w 0x25cc30d86c91076 0xbec157891f04ca 0x22ea04cc09711e2 0x186c1e68b9706f6) (w 0xbec055826512e6 0x1ac4499809711e2 0x264355897b1bea 0x2aba04bc2af123e))) (q (q (w 0x386471c40998dee 0x1ef419480cd07b6 0xe2c1cf891f1412 0xdcc49986d310e6) (w 0x2ae16a8097128a 0x270436486230985 0x2c5c0558bff1082 0x25dc4bd86ab058a)) (q (w 0x25142f8855119c2 0x206a065c2d5012e 0x1ac41a580ab1566 0x25ec35183731266) (w 0x25c4a2869f19c2 0xb9c1cf89628157 0x173c143891f12ee 0x2ac3438e7b0652)))) (q (q (q (w 0x25ec569882f1416 0x186c23e848119c2 0xdcc49980cb12e6 0x17d416a8097128a) (w 0x218c4bd40ab85aa 0x25c4a28d990437 0xb540fe80cb12e6 0x20d43f98e8084cb)) (q (w 0x33842c2897b15a6 0x370c2f585cf0502 0x2ac0fe826512ee 0x251423e847b0902) (w 0x25cc30d82d5012e 0x68418340ab8196 0x2c448a8c5317fe 0x341c10a89bb1416))) (q (q (w 0x18fc6cc8e5f105e 0x11c43558ad30d1a 0x186c04b808f10de 0x242410d85db0b0e) (w 0xb5404b89450156 0xa3c2108d58811f 0x23c4117830d0b76 0x25cc2f8860f0c46)) (q (w 0xb5404b8945011e 0x27ac1d4896a8197 0x3564276855912de 0x282c629847d08fe) (w 0x24240658ad3105e 0x33844bd86ab0156 0x251404789730be2 0x356210dc2d5012e))))) (q (q (q (q (w 0x15644b782658a02 0x282c629821b113a 0x1aac0658ad3105e 0x25cc2f88ce112f6) (w 0xb5404b8945011e 0x24cc1ba88f0811f 0x1e1c3c284df13a6 0x25ec569882f1076)) (q (w 0x90c30d831719c2 0x370c2f58973123e 0x23c4bb8551177e 0x11f424080ab1212) (w 0x23e16a8097128a 0x367204bc4870389 0x81c4f140ab839e 0x7163b18c308197))) (q (q (w 0x361210dce9507a5 0x17ac50e42af8ab2 0xb061f78608857f 0x2eb2162c33106c9) (w 0x11542c042d589fa 0xffc26643a98afa 0x19a43378d048787 0x10f662383d487b7)) (q (w 0x17a453d44458cde 0x11561808444888f 0x11c64c389fd1301 0x11c223dc49b1669) (w 0x2982238c0d901de 0xfbc6f9447d89fa 0x26742968bc488ff 0x187c2f08c268903)))) (q (q (q (w 0x15462f085a68987 0x2a8a261c66b0985 0x273466d46098242 0x1c36077866d0f06) (w 0xd041078c031309 0x3bc347866f0e1a 0x186c4d583408e1b 0x19ac337820f0bc2)) (q (w 0x1e1458785b68ebb 0x336c53087cd082a 0x1644077866d0cde 0x30ec1a047618bc6) (w 0x30542d981fd07de 0x1d8460585cf0c06 0x1c342c885e309ea 0x1b4c336866f01de))) (q (q (w 0xd043478c448683 0x1c36077875c8683 0x26043868c0d1315 0x1a3c3468341130e) (w 0x1c362f18a7a8683 0x1c343b0cc0d130d 0x1c361a0868f0d1a 0x261a3cdca7f13f9)) (q (w 0x1a3c1a0868d088e 0x29fc2d343419806 0x394c3ae861b08e2 0x19a41a08e671316) (w 0x1a3c346833b0cd6 0x29aa1a0c70d04ce 0x27f426280d907de 0x13e424d866b0cde)))))))) (q (q (q (q (q (q (q (w 0x11c6292868a888f 0x149646d8b71130d 0x178e2f585e311b9 0x1a3c1a08c030a49) (w 0x2f414645258d1a 0x36ac4c340bd8172 0xd04386c8df0d1e 0x149634685251037)) (q (w 0x2eca418c84719b5 0x236c27c88d901de 0xd04347866d0cd2 0x25f21a0c52509da) (w 0xd042f5868f14f6 0x2eca1a0c52509fa 0x1494276866d0cd2 0x1a3440d834101de))) (q (q (w 0x14e427a8b648683 0x3bc0bf452581de 0x83c30d85a69037 0x245c34b8948908f) (w 0x245c34a894c90c7 0x21ce4d5833c90df 0x69a04dc08f0135 0x23c5de41a7811e)) (q (w 0x22ee0478aa0913b 0x2ea46bc08f171d 0x23c1da40bb811e 0x76047801c876b) (w 0x6a10fc08f043d 0x23c009401b811e 0x23c60478b7c8027 0x1b32484c08f15d1)))) (q (q (q (w 0x23c18546cd811e 0x24560478e548617 0x2dca047c08f14b5 0x38cc59a491f8cd2) (w 0x83c222493387fe 0x2b7c19f49458602 0x184c3cf89991382 0x25543e78c29088a)) (q (w 0x389c180896910ea 0x1116334866f039a 0x251a4a8ce2711b1 0x258e33686690a4a) (w 0x138a222c44512a1 0x14b44fe41418282 0x1a1425d85b892a3 0x2e545d488c692d7))) (q (q (w 0x25ce349892292df 0x25de4938697130d 0x262a4b9c69512e5 0x236a4bdc9850d26) (w 0x26124d5c8df0d26 0x15a24d9c9250d2e 0x19a433789991382 0x20ec06c89ec93f3)) (q (w 0x27b64198e4f1c12 0x25ee4d583db12f5 0x111a4d5c9ed11b9 0x19bc107833d0902) (w 0x3644a844478cd2 0x2524349894c8903 0x25ce4b9897692a3 0x25de4c586951249))))) (q (q (q (q (w 0x252c4a6861b1585 0x1a5446549ed8cde 0x248434a89809423 0x2604349897c943b) (w 0x296e17d8c28946b 0x260c6708445128d 0x2622535c34114f6 0x1a4c37180d90f36)) (q (w 0x26344c7861b0eba 0xd0433488e11306 0x30a418089aa8ebb 0x111424d89f90f3e) (w 0x11164bd866b0cde 0x1bdc22289ed119d 0x1a6c2f785e90eba 0x19a42928a6b0bb2))) (q (q (w 0x1a4c4c444458cda 0x1d7653e84448a4b 0x1d743cdce271305 0x14944c743418682) (w 0xccc19a88208a4b 0x95c2c88b83159a 0xb9c6ec8b9a9357 0x186c72787cf1076)) (q (w 0x95c27689ab12fe 0x7343348b710bd6 0x26ac6d58a349357 0x11141a0875d1c4e) (w 0x26ac53e89629357 0xd0622283410dee 0x248434b8dab12f9 0xd042228e270eba)))) (q (q (q (w 0x28d2222ce910683 0x1a8427e85031c4e 0x23821a0c4450682 0x1a5c49044458bea) (w 0x19a43a4475d92fa 0x13402884e692c7 0x20c629c88309357 0x340a4f6ca1111bd)) (q (w 0x2bac55d81fd0c1e 0x19a433785e50b22 0x14b406c877e93f3 0xcc4345477f8992) (w 0x10042664a358d7e 0x29b612e8a2694d7 0x2ac253fc83d0679 0x18bc2dd4aa18662))) (q (q (w 0x16543454ab1880a 0x211e33588469587 0x6c00e8013100d 0x6c00e83e695bf) (w 0x1014574c44f15cf 0xcd416d4405880e 0x2c3e129809a85b7 0xb6a5b9c6bb10d9)) (q (w 0x1a1c12b85d31bf2 0x175c40f85d096fb 0x1a3c60188a08baf 0x22925c1c341114e) (w 0x261a5c7c8a70d1a 0x1496292868d0d1e 0x14245c14b97981a 0x30025cbcb9714c2)))))) (q (q (q (q (q (w 0x2e0e5c18b9b8a12 0x237c4a68e6708a9 0x25144c644558676 0x1154346894f11c2) (w 0x23c420e81690366 0x149428081390d46 0xd045cb8b83171e 0x25162848a6088ab)) (q (w 0x2e0e453868f1141 0x2dc25cbc3db1145 0x14945c18b9f8a12 0xd045b88b8e9753) (w 0x2ece1a08ba909fa 0x2ea45d9850114a9 0x2ec0b14ba98682 0xd9c1b28b7d0076))) (q (q (w 0x115201dc05f04ae 0x1a4444840bb9752 0x1a3c4914455914e 0x122a5bccb790d22) (w 0x2c7c5bc4ba9811a 0x11562f4834108aa 0x2ece3468691124d 0x2ec22a8b7b96f6)) (q (w 0xcf416084aa8177 0x20ec41a87850f8e 0x227c62b85390d96 0x19b4334866f13f2) (w 0xb064a285910682 0x11561a08b971115 0x1b22160c2c1149a 0xb7c37a4b979a26)))) (q (q (q (w 0x2efe0ea816a977b 0x2efa5e3c0670135 0x17a4160406780ce 0xbc0718cb68583) (w 0x2efe337833f067a 0x385a23ec47d0581 0x228c5dd833d139e 0x19a4337889b112e)) (q (w 0x1a6423e8b1f0682 0x1b4c2de82c1099e 0xb062f4834d0176 0x11f645086931149) (w 0x1a662f78341149a 0x25ea58fc5391789 0xffc3bf46998d32 0x19a4337849b1326))) (q (q (w 0x25ee60686988eff 0x111c4ce8b1f113d 0x228c5dd85dd067a 0x19a4337888b114a) (w 0x2340ed44478682 0x139413181070aca 0xd9c344833305b6 0x1e841e7838b06c6)) (q (w 0x3640d9833f133a 0x13a420e816702d2 0x140433786a30d42 0x1a644bd84470272) (w 0x252c1078dfa888f 0x111c467894d181a 0x2ec33482c10d32 0x2b3430383e88583))))) (q (q (q (q (w 0x95c58b8d4f140e 0xb6420d8b70888f 0x223414582870612 0x1e1419e89d303fa) (w 0x95c33789631076 0x2cf422388a30bd6 0xa1e5cf8d7f0682 0xa1c1a08a5708f9)) (q (w 0x381c46b88ba850f 0xb046d5828685b3 0xb065e88662850f 0x1aec223c6bd0809) (w 0x5b4381829c8d33 0xdb41b5816f02e2 0x115214ec6690cde 0x229445084fd14c2))) (q (q (w 0xd0444886950d2e 0x232c34b88da88ab 0x27e41ed89b29177 0x38dc496497b92e6) (w 0x25b44ac8923037a 0x2f8427783d510f2 0xfbc25583010156 0x83c4d985910b6e)) (q (w 0xcfc19e80e303fa 0x20d43d387850f8e 0x1d7429c86cb1076 0x19a433785e912f6) (w 0x22ec4b988630cda 0x16dc1fe801c9177 0xbfc0fa81eb157e 0x17a420885970b22)))) (q (q (q (w 0x1fac2cc8bd283eb 0x10444f58ad50dca 0x14042f489950266 0x35045df8d1085ff) (w 0x1e9c3c2835d0156 0x1b2c417883b0f0e 0x48417f897f0a72 0x14042f48669132a)) (q (w 0xbfe4ae887d12e2 0x24b62f485010d49 0x24b449282ff11b9 0xc042f0876a85ff) (w 0x22a24bdc66f041e 0x1c0c06f89b386fa 0xbc4b7820700f6 0xcf41ca838d0e12))) (q (q (w 0xd740558d41067e 0x20ec3c387a70f0a 0x214c4658963105e 0x19bc4bd88d511a2) (w 0x48412182ff0486 0x17a40fa892d132a 0xa1c45d84550a02 0x1b9427140df8176)) (q (w 0x174c2ea892d0d0a 0xbfe20885e90a02 0x37c4678d051295 0x19a433782ff03ea) (w 0x2ec14384551176 0x190412485c88177 0x249c71b85df0e12 0x37e42f8919123a))))))) (q (q (q (q (q (q (w 0x22044b089751971 0x37a0fac695072a 0x7d442f89191a6e 0x6f407180f503fe) (w 0x2f841ea833f067a 0x26ec3d387850156 0x14e4365882f1076 0x19bc180877f143a)) (q (w 0x37e267866b0cd2 0x27b406f83db12ed 0x22ec28080bb10de 0x101205dc28708aa) (w 0x743f540df8a92 0x247a0fac0130036 0x228217fc1c71442 0x26a1edc8910d2e))) (q (q (w 0x29341ed445583aa 0xf6e60185eb0682 0x138e1ca82f10799 0xf6e14383db0175) (w 0x25ca2e4c01b003d 0xa1c05d83db1b56 0xa1e2848b828177 0xd0437b8c0d14c2)) (q (w 0x211c30d887687b7 0x19be4c488db130a 0x211c3bfc61b1a15 0x19bc347898d11c2) (w 0x19a43518b710bb2 0x2ec60186f707b6 0xf6c601828687b7 0xa1e1a080bb0dee)))) (q (q (q (w 0x1a8c20e83dd02d1 0x140437b813911e2 0xa1c5c7852516f6 0x2ee05d83410dee) (w 0xd047488b1d08f9 0x26a05dc0bb1636 0x1bd20e9c1d903a6 0x1b22143c6bd0ac2)) (q (w 0xc2c146434196ba 0x4d4549430b84ae 0x353c16d836487b7 0x7201dc2570076) (w 0x17221eec6bb0d7a 0x244a23ec013003a 0x31d2292c0bb1cca 0x22fa2e4c1050232))) (q (q (w 0x29b2337c8c50d1e 0x329c06448478032 0x30c42ae8b868193 0x3d437f87030e52) (w 0xcf41a280c50636 0x20ec3c2882f1416 0x31635585390d96 0x202243bc2f31865)) (q (w 0xcf245dc0fb020e 0x193443c40f181e2 0x2ff2478c0450092 0x38dc078492d88ea) (w 0x6dc0e1870892c7 0x25de083880c92e7 0x25ee29d80f31741 0x2fba4cac2f307a9))))) (q (q (q (q (w 0x12c5e349ed838e 0x25642ac84d493f3 0x7ca26ac3e107c6 0x305c1b141f385ba) (w 0x30b216ec331058a 0x281e0798e350cea 0x2fca50ecc171a51 0x191636c86470c8a)) (q (w 0x191e7068b0f06cd 0x11523e4c0d90f91 0x7540b1445583a2 0x74404d4a2180ca) (w 0x17c0838a2102c6 0x2afe086834a94db 0xa12566c0d90695 0x387c47d4ad584a6))) (q (q (w 0x125c06084da961f 0x1a2416d8b20892f 0x2cf62ab852e963f 0x69a5aec45d12bd) (w 0x2d60b38165016a 0x177467e4b7b8272 0x15047264b838b0e 0x258c18e87c2971f)) (q (w 0x6760ce84d88f87 0x23da4b1ce0718e9 0x645e04b9f8bde 0x2eee2848b6a9743) (w 0x21ce33a867110e5 0x10aa5dfc04b02cd 0x2a425e0c3ff0be6 0x8d612b85e7046a)))) (q (q (q (w 0x32e2548c1db02d1 0x8541a24bc598d6 0x2f2622286a2978f 0x1ca2501c4071405) (w 0x8a43ed45138a26 0xfd42d44bd18476 0x2fbe67d85d28b53 0x3de382873701ed)) (q (w 0x1c163558ca519bd 0xd76022804706b9 0x30fa39bc9c9175d 0x3cc4d24bfd837a) (w 0x16a610885a89803 0x305e232803f0855 0x2dda5ebc24b17ad 0xdf403d4c338926))) (q (q (w 0x30fe5e786649877 0x1e1438480a70189 0x1b2c41d87a705da 0x2442053c6ab0a72) (w 0x19c432242ed9806 0x12144dd8a0b1a5a 0xf4c10d879d090e 0x18fc18085590aba)) (q (w 0x19160718bec8437 0x2fb62be8c490fd9 0x1ad666f86b50db1 0x1cde0e385410e6d) (w 0xd2a55dc5ef1575 0x2f46344849f17a2 0x2bf2622c9cf1349 0x1fd42684afd957a)))))) (q (q (q (q (q (w 0x134630d85e10d8e 0x1b7623c84770db9 0x30ca624c0f51a69 0x36ac45f4c3381c6) (w 0x1f1c6c384aa98fb 0x22dc0784ca58fe6 0xd2a078c7290e12 0x3c245bc32f01fa)) (q (w 0x1ec42074ca7836e 0x2b41638bb8881f 0x2b61e683cf1052 0x38ba207c40f0c99) (w 0x297c26447b18496 0x263a52fc3ff15d6 0x3040564bb99736 0x324a056c02f1056))) (q (q (w 0x17bc2dd85b50806 0x100e0e38b188183 0x11443a881b1095 0x255458688969037) (w 0xcf258cc3e307be 0xc746194c9390a2 0x32de52a888a9867 0x337a65cc5930b69)) (q (w 0x12142c14cc18aba 0xcc39c45378a6e 0x2c6440d817f0aba 0x2acc36d8b0d0a42) (w 0x282c4cc89a10e86 0x19ec18b831b063a 0x1e743cf87a10cea 0x13d407783cf17ce)))) (q (q (q (w 0x124c0b94521839a 0x1ebc1fb47398922 0x86e2ef821a87ef 0x22444d280ad169d) (w 0x1574452888b09c2 0x1b6c5ff8be10c6e 0x282c3d387850db2 0x2ebc417883b0f0e)) (q (w 0x1aac31a85391142 0x148444d88971096 0x29a290cbbb09c3 0x90c66640a7841a) (w 0x300c4518361114a 0x29c062481b962e 0x1e9c40d888b0156 0xcc44508baf1076))) (q (q (w 0x212c44886350a72 0x1be45dd889b112e 0xe641ce839b1c4e 0x2b4a053c5210716) (w 0x1382062c63f1912 0x2eec053807b0726 0x90c0298288814f 0x138672687408513)) (q (w 0x186c4c08c1512fd 0x7f430786ab17fe 0x17e423087bb141a 0x270436c8ad3175e) (w 0x1e7c2ab8a0b1332 0x21d45f18d0f0f3a 0x1186355896912aa 0x26644e08a0d16d1))))) (q (q (q (q (w 0x30a43e7879f0c26 0x267441a8e3a8a43 0x30c458b8a0d12fe 0x1484180830511b2) (w 0x1aac4b4895510ea 0x38da290c39b073a 0x26644e08b69125e 0x30a43e7879f0c26)) (q (w 0x26022fcc301041a 0x35fc121861b018a 0x236458b836112fe 0x21d437c85210bf2) (w 0xe2c355896912aa 0x24841c9807b0662 0x2eec44f84610732 0x330436d40a7814e))) (q (q (w 0xb4c2e340c58db2 0x2254713894688c3 0x29e05385219776 0x22822fcc7c70959) (w 0x2e64255481b89fa 0x337433984fd0822 0x86c062890d1222 0x120c24284870ab2)) (q (w 0x1fa459e85830afa 0x1e7c3d28a0b1342 0x240c42d8b590f3a 0x396c0e684f5120e) (w 0x1e9c5f1421b84ce 0x114c22b8ca4925f 0xf7c2d5895c88af 0x8c3934b1987ca)))) (q (q (q (w 0x2d664d08b50967b 0xc142438a1f07a5 0x2564565896087a7 0x193460f8156943f) (w 0xa2e2f5828a9597 0x20e436a87e91b45 0x186c2f086c71bca 0x2e222f5c5390d56)) (q (w 0x1b1a22bc62508ae 0xf4c30d80c5154a 0x3163558a2f0aae 0x223c29c821b1191) (w 0xf4e5fc890e8437 0x27041e686a70d8d 0x216c3f687e50f4e 0x189635589071206))) (q (q (w 0x2c5c48784570189 0x1be410d86250b06 0x216c51785570aba 0x223c0e684f51206) (w 0x31629c86ab1776 0x86e72d85eb07a5 0x1aac3f289c10d95 0x86c48643d38a72)) (q (w 0x23241e98da30ab2 0x3334488421b911e 0xd84487824304ae 0xcc437c821b162e) (w 0xe641c988fd00f6 0x14e45dd80c50716 0x27043cf8a8c818b 0x22241c28baf111a))))))))) (q (q (q (q (q (q (q (q (w 0x14e405380c50e6e 0xde4446421b9776 0x71c1ea82f308af 0x20ec3d3837b1112) (w 0x86c1c9807b175e 0x3145dd888b0a72 0x27d4563421b814e 0x189635589c48bd7)) (q (w 0x86c39bc6351aa1 0x129c5dd86250437 0x30a2312c6d3078e 0x1ea4fac6cb1386) (w 0x2e661c98b8986f2 0x23d45f3c4fd16d5 0x156436983c71732 0x36ac47a4b999b46))) (q (q (w 0x564076805a983f 0x1cec097805b82fe 0x39241798c310e36 0x1c543e38c2918f6) (w 0x1b2c41d88350f4e 0xe741cc86ab1732 0x13d429c81cd18e6 0x27d2097cda30ab2)) (q (w 0xf4c2c1812f0162 0x29c06281cd09ea 0x129c31285390d56 0x2eec10d86d3078e) (w 0x31636983c7094e 0x2282097c0450e79 0x1b4c5dd863517ce 0x2c4097421b878e)))) (q (q (q (w 0x1d042498c2902fe 0x15643f08b650f3e 0x31cc6d1858301b2 0x1ec19583d30696) (w 0xe4c1cc839b073a 0x13d40e685390d56 0x3140fe821b138a 0x4bc0ac43d38d56)) (q (w 0x32c46148e4904e2 0x20d43d387150f8e 0x14e431a8baf1076 0xe6c48384f5039a) (w 0x39ba138c399073a 0x243a1cdc6d3078e 0x90c29c839b199a 0x9c446482571222))) (q (q (w 0xd840628bbb111e 0xe6447e83310716 0x29c1e9839311fe 0x31636983c7094e) (w 0x2432138c3c717cd 0x314517855917ce 0x2eec44781cd09ea 0x129c05385390d56)) (q (w 0x29e1e986d3078e 0x1b62062cc7d1151 0x1e1c50584df18ba 0x8dc11287da8737) (w 0x8c43dc439d918e 0x8861ce822b0442 0x39721cec4571125 0x309a1e9c23f007e))))) (q (q (q (q (w 0x22a222bc5870bba 0x3912312c8cd06f6 0x27e239dc20b0c3e 0x1cf6030880d04b2) (w 0x1b2a4faca47121d 0xe1447a4b998a66 0xf841f285c497cf 0x25de07d897687c3)) (q (w 0x5aa613c2fb1af5 0xc442584c3180ca 0x12c620484268623 0x277a0e2c1c5049d) (w 0x31ce4ff8c5d9386 0x343239dc5df0e75 0x270c6f64c7b8b0e 0x1ec47c8393151a))) (q (q (w 0x3226461837b070a 0x230a3a3c74702a9 0xe144634ca5870a 0x33064e783449963) (w 0x3472059c5e10165 0xdec4604cd78c42 0x16413e4cd9921e 0x23dc1c288c099db)) (q (w 0xf7c1f285a499e3 0x33d61bc88c687cb 0x6fc074874713bd 0x11e423b8c048e8f) (w 0x33ee4b6848f08ea 0x11c0ef83990389 0x26ec505856b0db2 0x20bc18282f108e6)))) (q (q (q (w 0x2b4c6cc8dd71a0e 0x176c31f861b0d56 0xc141788ca6838b 0x1e9c3c283cd079e) (w 0x15ae65288f88733 0x329617d8af71bd9 0xc140e1c1c307a9 0x38c18e833e994f)) (q (w 0x32861948ca09a17 0x20a24bbc10912ed 0x2ec41548298176 0x1c1e2ca87069057) (w 0x24ca687c1d91c09 0x141457149338bde 0x24b6024892c8a0b 0x211a130c68d04c1))) (q (q (w 0x17745eb48478666 0x29b60068a6c95c7 0x2cf201dc5e70075 0x4a419045e7813e) (w 0xc8605d8b6c8253 0x1ad2367c0bb0d9d 0x19b464a46b58dba 0x1b76277897a8cdb)) (q (w 0x179a4bdc69515c5 0x13cc09445e78086 0x1cee17b873a8253 0x19b2571c0f51cc1) (w 0x1874188466d891e 0x2b1c1ac431187e2 0x282c3c3819b032e 0x187633a8358832f)))))) (q (q (q (q (q (w 0x29320c8c191032a 0x36ac46f4b3d8bb2 0x19a46398c8896db 0x2f5e10d80a70d1a) (w 0x19a4639837b0cdd 0x86c05386d31806 0x32945f34c8997ae 0xe4c34786d30cde)) (q (w 0x32246398c0300f6 0x29c334821b17ae 0x29c346870c8437 0x2edc71143938436) (w 0x1b4c1e3821b0726 0xbb210dc0a70d1e 0x86c36985250d1a 0x31d2053c0a70176))) (q (q (w 0x104a10dc013003a 0x172a176c60b03f2 0x25fa024c049008e 0xf1c5dd43938bde) (w 0x31ea305c6d30a4b 0x140c5b5466f8bba 0x227c386c6d3078e 0x18c43064b6b814e)) (q (w 0x182e3058b6a8c1b 0x2dae08c8105003d 0x222a0e2c68d0389 0x14b422d4bb794fa) (w 0x40c08a801e97af 0x2f9e5058e3e822b 0x7960f282cd0875 0x2862166c03f07cd)))) (q (q (q (w 0x40c1f3443b8c4e 0x35aa081c4c51b1a 0x40c2634a199b1a 0x38dc06d87968207) (w 0x1a441cd4a0d941a 0x31ce10a843a8737 0x14ce299849116c9 0x1efa360c6c110d9)) (q (w 0x14c430cc62b0c32 0x13ac502852a98f7 0x2cec2f58d8a9913 0x2b1c1b642af855e) (w 0x17ae35b816d0aba 0x2b1e1bd83791155 0x2b1c456837d11c5 0x1e7c4e08748992b))) (q (q (w 0x34462968932994b 0x345e5d78d138c1e 0x2364355861b19a5 0x1d22669c0a712fe) (w 0x1c346694d1f8d56 0x7144c0470d8c16 0x99c053897f1afe 0x1b4c1e386f91666)) (q (w 0x1be4603870d0bea 0x2652053c6d3078e 0x39c66041c5948a 0x17bc53d470d97d2) (w 0xb846118a08932b 0x29161948c25012a 0x1b401b80351a45 0xffc21584250172))))) (q (q (q (q (w 0x13141fd8ae8806b 0x17bc01a406d9b1a 0x156415740b98a06 0x356a157c12b09e6) (w 0xc965b2881d064a 0x2c42500c4f31401 0x3400f4ae98652 0x80c19e4b33802a)) (q (w 0xd12428c70310a2 0x2144611c0f50426 0xc646b389ca99a7 0x31963558c649a47) (w 0x27da5ccc6af1731 0x117415849f78a86 0x1b445768c9f0d5a 0x27045cc89a10d96))) (q (q (w 0x1f843f28c688563 0x1d1c33987c498d3 0x8c2318d308e8f 0x1d5c0ad81870152) (w 0x1b445a887cd0e2a 0x1142a280e913be 0x117c69847c58e8e 0x61c25980a90046)) (q (w 0x1c543ab87c702b6 0x3a43e2883b106a 0x2a63a380450a8a 0x26844e08b5113bd) (w 0x3a405483d50f3e 0x2b1c27a80a98a8a 0x277e07487e08f8b 0x1e7c3e282c907a9)))) (q (q (q (w 0x16aa3e2cac713be 0x79c1ad45ab842e 0x18ac36841e78cd6 0x277e17d87c48c57) (w 0x277c563c6231cd9 0x188c68e47c58f8a 0xae4015807693bf 0x7343e242bb8576)) (q (w 0x18ae2a1862a8f8b 0x327e4ac88791451 0x44c675835f18e9 0x6ae29381aa99d7) (w 0xdec45c80e918d1 0x1f163e28477039a 0x23940548385115d 0x20ec3d383d505f6))) (q (q (w 0x73427a85390d96 0xe3c1c686b1123a 0x8c61188ce89a4f 0xd7c3de8c7519d6) (w 0x1982675c1810652 0x1bd43ec863717ee 0x188c3658553106e 0x13d429c8a1b05f6)) (q (w 0x4f46758cb1039a 0x1ac41e383891412 0x18145de4bf780f6 0x1a2c1198413089a) (w 0x33ac06a813b1c06 0x28241948b270f7a 0x339429b872681ab 0x7f43bb87e9057a))))))) (q (q (q (q (q (q (w 0x1b2c674883b1072 0xbec31180d901da 0x214c61681cd0a72 0x35446d88d51962) (w 0x129c0a38c570302 0x33ae616880881ab 0xf1c5fb80d50711 0x54a5fbc07b0d62)) (q (w 0x377c3a084870e2e 0x36ac46a84f50fc2 0x36408e81cd0042 0x4f41108ce9070a) (w 0x282409084a7028e 0x36461641538566 0x8ac3a38ce9117e 0x129c0a38c570d62))) (q (q (w 0x236c25288a89a6b 0x2fdc0a980d51a6a 0x2824090807b0d62 0xe3c1c58d2719c6) (w 0x1f1403d838d0722 0xa04156842881ab 0x39f44708b270506 0xfbc674838511f6)) (q (w 0x2d0c25580d9118a 0x9c44c4848f185a 0x1f1c3f485830906 0x20ec41a88390f4e) (w 0x73427a85390d96 0xd8403d86b102a7 0x35405389290652 0x1f141c5807b071a)))) (q (q (q (w 0x28a464281c881ab 0x1f14693807a8393 0x1f843a0817e84e3 0xbec56344a581b2) (w 0x2b1e1338221039a 0x5fc07684770e2d 0x286c576874102b2 0x11ac0c681b30a72)) (q (w 0x10a404e807d07de 0x4ec00d809b0912 0xa0c1408ac70712 0xab4252834b0456) (w 0x4840688dab18ae 0x2c9c700836106c6 0x129c1e3814704ce 0xe3c35d86bd0d52))) (q (q (w 0xd7c3e2807b0722 0x354341838b04e2 0x31442c38db080fb 0x237c46e8e531066) (w 0x133c6018c0d0abe 0xa7c65f40d18a72 0x49460c8d5b02e6 0x236c2478c2d0aaa)) (q (w 0x1ca43ee874f01a2 0x1fa47248ce50e5a 0x20d441c87930f8e 0x286c22886cb105e) (w 0x316c0e684f50a72 0x29c46a88d110a6 0x1aa4138807d19c6 0xe3c06a86bb0d7a))))) (q (q (q (q (w 0x1f63e2807b0722 0x29c49e815306c1 0x1f449e838d1252 0x1f1406a86830d52) (w 0x1df203ec38b014e 0x25b464f40d18256 0xc8c0f3873281ab 0x1ab40e4413b9ab6)) (q (w 0x389c47e41538d5e 0x296c0548c9482ff 0x14e4365883b0f4e 0x1ec48381cd09ea) (w 0x389c03e817f072a 0x27044fb8152831b 0x160c3f687e50f4e 0x73427a8539179e))) (q (q (w 0x1ab4483885b1206 0xe540c68e270d5e 0x54e03e817f072e 0x2f646428c991451) (w 0x24745438b990a86 0x20d4077885f1232 0xe3447e8c55133a 0x1f40a9838f0722)) (q (w 0x2a417d8c9482a7 0x1f448382c905f6 0x5fe5cc899e8153 0x32120c6c1931cd5) (w 0x39343cf41c9906a 0x3804705864683cf 0x296c64a4271811a 0x31a43f680e90f4e)))) (q (q (q (w 0x26d2140c1cd1b46 0x1e7c4e082b11732 0xa040d080a907aa 0x13d40e68907014e) (w 0x2a603d807d0a72 0x24c4097871b00b5 0x1fa461480ab1c92 0x20e43d387150f8e)) (q (w 0x338c365883b106a 0x2a4358838f0722 0x216c4838153069a 0x1f429c84f5039a) (w 0xbec4ef405b9c4e 0xd8c0908747192a 0x14e40e680a98662 0x13c40a9838b11fe))) (q (q (w 0xc92097c07d00b6 0x1c0c26983f90b16 0x1c2439481590f5e 0x114c6718ce50e2e) (w 0x1f1c3f484ab0b06 0x20ec41a88390e2a 0x286c36580dd01da 0x1ac41c78391185a)) (q (w 0x240c0e68539025e 0x123c03e890710b6 0x16e713805b09e2 0x60a03ece271225) (w 0x82c13b412f8a76 0x6c10d41538bc2 0x7dc00c8e0e8437 0x86e227821a8503)))))) (q (q (q (q (q (w 0x19942c0863714c5 0xac62ed8a2a853f 0x3212191c4450d3d 0x2d4a192c9f71732) (w 0x7344e283cf0cea 0x34643cf435f80b6 0x1ec35889c48913 0x2cea252c05b06f6)) (q (w 0x1e1c4e084d39b92 0x188c1e6879d0f3e 0x1294062454385f6 0x31625288af06be) (w 0x2a21afc3bd06c1 0x2714358807b077a 0x31f427881cd0a72 0x16c25288a9018a))) (q (q (w 0xdec03d40a98676 0x129630d8af8818b 0x32522afca4504c5 0x1ec68e85818c46) (w 0x14e44e286b10602 0xcec02d80a9039a 0x1bf43d589e68153 0x2bb436880ed08ba)) (q (w 0x1abc3cf89c10fc2 0x14e44e283cf0d5a 0x241c48181cd09ea 0x1ac4691445d80b6) (w 0x2a4713845c8c8f 0x12842b08c888153 0x1bf662e83ce88bb 0xf3c37e8b590f3d)))) (q (q (q (w 0x268461e46fd8a8a 0x79c1e7472d8e82 0x1d3e2a98bec8e8f 0x1bf23d5c61b1a39) (w 0x2a40df80e909ea 0x19d43a440a980b6 0x1e7c3c389c106b2 0x120c32f46fd8f3a)) (q (w 0x1b4459c869e8f8b 0x2a41e385390df2 0xf3c3cf89c1014e 0x16023eec1cd00b6) (w 0x1f8468e893d01d2 0xf3c3cf853919c6 0x2384180805b039a 0xcec05480a70fba))) (q (q (w 0x16e05480a700fa 0x1b1c054c6710aa1 0x1f763078a9c8b03 0x1286250856109c9) (w 0x16e2306c6e70c19 0x158c0bb45b9922a 0x158e10c871c82ef 0x1c761e789b91055)) (q (w 0x278a068c0d11349 0x80c3f0cb4f0426 0xbe44ec89cf169e 0x34723f6c397072a) (w 0x1abc30c899f0a7a 0x36c381870b16d2 0x26944f482030426 0x1e7c4cc89c1169e))))) (q (q (q (q (w 0x31248ac1cd1852 0xcb440449b5871a 0x2fd44848e030696 0x271608b85f10466) (w 0x21b4196832f07cd 0x152420384050d76 0x13e424d89fd0992 0x45c4e2885511b6)) (q (w 0x9ce3588272880b 0x2704203c37b00f6 0x26d40e683cf0f3e 0x2cec20288f6938b) (w 0x1ac43c389c10e92 0x1ec3ce879f063e 0x2714479837b079e 0x26d60e6805b136a))) (q (q (w 0x242c3f6c7ed1229 0x16c4b4887512aa 0x12262448a5a938b 0x1fb24efc47b0a5a) (w 0x25b44ac890d10f2 0x154c2b682c08fdb 0x1f64364867309b2 0x188c17d817b1382)) (q (w 0x12243ce879f0f46 0x1ec35f838b14b6 0x13cc0958697071a 0x1fb64ef82c18fda) (w 0x244448182b1121d 0x36a42088af5134a 0x27f4727867501b2 0x26644e087d90f9e)))) (q (q (q (w 0xbec29685310f0e 0x188c3ce879f0f46 0x13e424d8a5b0912 0x1fb41608397028e) (w 0xba43f042b1938a 0x2454093820305f2 0x2554485882b169e 0x1e7c4cc805b12d2)) (q (w 0xf3c3ce878706ba 0x2f5c23d4127839a 0x7341e7879f1382 0xba62a1890c8583) (w 0x25b44ac82fb1229 0x1e1c1ae82e91cae 0xb040e683cf0f3a 0x7742d5870a8583))) (q (q (w 0x40c3df812307de 0x14c437e86711b2e 0x393c364852d0a7a 0x240c48786270da2) (w 0x1e1c1ae87f1120e 0x1e7c4e089e90f3a 0x40e27c849b1356 0x13944cf85530751)) (q (w 0x5344ae89710d5e 0x48409182030426 0x2d3c4d289d30ad2 0x126c08183171056) (w 0x1e943f4899909f2 0x27a43ce878706ba 0x134a081c79f1382 0xba6487890d0c4e)))))))) (q (q (q (q (q (q (w 0xc5c72b89d31309 0x49c160810305d2 0x1e7c3c389991382 0x73415883cf0f3a) (w 0xb9c0fe82888207 0xf545a7815906b6 0x1e9c3c287150f22 0x40a093c3170176)) (q (w 0xcdc2254103936a 0x1524568886d0672 0x126c4d5847b0a96 0x2762144c6bf09f2) (w 0x1bea158cc290156 0x2d3c07580db03be 0x1e1c4cc835b134a 0x20ec158879d0f3e))) (q (q (w 0x23d409584f3024e 0x167c2f889090512 0x231c02d88f3039a 0x2ec47788eb10ae) (w 0x40c4da88e3062e 0x1b42093c38d00f6 0x26644e089a50902 0x2d3c07580ca8513)) (q (w 0xac441d8785134a 0x32e1cb83950156 0x81c357853d133d 0x1d2436880eb01b6) (w 0x27044d28b4f1512 0x186c065879f1332 0x23ac42b812711ee 0x40c4da88e311de)))) (q (q (q (w 0x15a4362874e824f 0x126c144814d09ca 0x270447a89a509f2 0x1e7c090812b1332) (w 0xc5c09383cf0e3a 0x26d408188f311c6 0x232a081c1cd00b6 0x49e02d892114fa)) (q (w 0x1eec19f80db10a1 0x266433a89d2829b 0x296c17d879f0f9e 0x14f40a642c18c4e) (w 0x27a436486d10cea 0x40e0818126829b 0x1d92093c215169d 0x3ac0a642e98f0e))) (q (q (w 0x1abc4cc89c1067e 0x296c3e7879f0cea 0x2da20a6c62305f6 0x31fa17cc7bb0d5e) (w 0x380467480b704a2 0x2de2f883290466 0xf1c05b814d1215 0x16c4aa887512d2)) (q (w 0x242c35880c4816f 0xf1c6df82c10f9e 0x40c05b805b12fe 0x132a05bc62314fa) (w 0xd2c5e8868b0b5e 0x132a160c329022e 0x45c5e882c10d32 0x1b44296814d1192))))) (q (q (q (q (w 0x235452d879f1382 0x16c46c885311a2 0xbec3e742c18c46 0x189c1bd807b0d62) (w 0x2322160c2c111ba 0x234442982c1029a 0x2de08180b711aa 0x1ec3cf86b11b79)) (q (w 0x40e1c583bd079e 0x231c160ca7d11e5 0x1b2205bc0b700b6 0x1e1c4e08e4f0c3a) (w 0xd761e7879d0f3e 0xea602d8a7d1179 0x1224160c05b0581 0xea605b83a90a82))) (q (q (w 0x272a240c5031471 0x1222269ca87139e 0x22a446385438a82 0x320a05bc0b70752) (w 0xe341d4cb751386 0x1f6456b89e28ad3 0x32c3cf87a31332 0x81c10c8395072e)) (q (w 0x1362065c31714fe 0x1d6a28bc5170a2a 0x17ec061851101d6 0x2b7454386c903c2) (w 0x27041b5836d1396 0x1e743cf87931332 0x16ae18c86b1079e 0x267429e85310391)))) (q (q (q (w 0x18764e584d31532 0x191c1b781e90541 0x1dc435384950a22 0x20d40438bd90d92) (w 0x1dec4ce83050f26 0x2ec4e584d31532 0xe3c1c883190d62 0x191e3be89a483d3)) (q (w 0x5ca34cc4f302a9 0x7843a6836f092a 0x1ca44f1874b03c6 0x1e141ea833d060a) (w 0x20bc41d87930f4e 0x7220b9c3190176 0x2a644ce85470a6a 0x7264e5839109a6))) (q (q (w 0x12561788305075d 0xac051819913c5 0xcfc52789050636 0x39c3c28757068a) (w 0xba459d40a38592 0xc7c6d5897d05d3 0xf52362c05b071a 0x186c4bf45758aea)) (q (w 0x27043d085748dfb 0x5543a087430ea6 0xe2c1c88a090242 0x15041d48575837e) (w 0xe1445e8dab18ae 0xde403d86c51242 0x21d44b481471216 0xf3a1d4c05b12aa)))))) (q (q (q (q (w 0x21d44b481cd0562 0x267441a87a112aa 0x23641d48921134a 0x1872158c0b700b6) (w 0x17230ec5ab0722 0x227409e88210bea 0xeec550813f0f7a 0x187403d8331077a)) (q (w 0x21d44b482b3039a 0x16c46c83a912aa 0x7a42d5413d816e 0x5542a084e0827f) (w 0x2a841be8121117a 0x734279813f00f6 0xea4158813d12fa 0x21d44b480b70566))) (q (q (w 0x4f602d88d912aa 0x7a602d8dab11b1 0x22f459d89b91649 0x1ec1c28315071a) (w 0x242c11583790696 0xe342d542b180b6 0x53c28b87008753 0xdb40f083a90372)) (q (w 0x1e543ea8b4f06d6 0x395c3c4878f1332 0xdf403d86b1071a 0x3ac06d8317117a) (w 0x1d7409582b10ee6 0x51c49081e912fa 0x21d44b480b70566 0x36402d88d912aa)))) (q (q (q (w 0x8ac674414f827a 0xac619a89dc8373 0x86a138c2711479 0x164c138817707fa) (w 0x27433f86850d0e 0x8bc2f885b50b76 0x14c4307897f1452 0x1b243a4852d0a7a)) (q (w 0xe440b98bd9150e 0x25a405b8147071e 0x22f446c895510ea 0x1ec0f4897d0d62) (w 0x16aa0bbc1cd00b6 0xacc0bb81e9839a 0x1ec4aa887512d2 0x6e448588bd06fa))) (q (q (w 0x5de02d88d9016e 0x21d44b482b303d1 0x22f41be807b12aa 0x3ac06d81770716) (w 0x23640dc890b0ee6 0x16c06c8147016e 0x29f409ec13d029e 0x5de3168cb8829f)) (q (w 0x37e26480df098d 0x33d20e4c1c90b55 0x7a60a780b70566 0x20cc14480cb17c9) (w 0x2fd42ec8c0d11ba 0x232c42988d111aa 0x197 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,1338767792904755849467804898082820),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,729666712316706840),(26,70126147119328881896915096),(29,69823915515782244624154758),(36,13208400238713586335751),(44,1188963496839159812),(45,5704785945),(46,1044930232648343685),(51,972863841443676305),(54,8634067138275356352722),(61,1523770),(62,1144013269855019033),(67,14942214005766452543494),(69,534854781218009700555769921681),(71,869292046204256390),(75,1585317652275109905),(76,140200685936793),(77,95668115996806),(81,589382020818824306736980214103114334281734),(83,1040449),(84,13134635782615773552676),(85,21475368977),(86,29233489522750069109102477161628479718023365828614),(89,55529901039657),(90,7969817696441138856084),(91,1148512467341869081),(92,1031441425945133208),(93,974901),(94,1044950023857815697),(96,1062975417147867270),(98,12147990586),(100,3501383072076922303766703468608220092350824471),(101,532378598907979480515536551961),(103,121506639339669),(104,26599578012717786016718868),(106,529870376669163829950157144080),(107,7859114700806403817619),(111,70730610029136197289484436),(120,51177326554227825285614408649511403526),(123,1338767789881998520019520950681604),(129,9408699765733261320224),(138,7859042644861767557144),(146,262472003526792244405626601478),(147,1387164214258737197),(148,4353823459645092732936),(151,10478133457429484224532),(157,312072347167445620126229055127102607996859571918389252),(158,1148534457574424601),(159,970188595202010907400142154050093595899363334),(160,534855084482612888824553070738),(161,963857191877664914),(162,534854781217937638013594124424),(165,130869466992083986871910408),(166,23576488745466114424905734),(167,1148510818074427417),(169,10920927381589718278182),(185,19133354012390800011697167546518954933318597382728429336576004),(187,1058473471150235812),(188,75564874330933331311698067),(189,3383639),(191,63140479945674874576195261245874552836),(196,131403183644834),(198,10330573032681254363156),(199,96725650673923516201844767),(200,945879886451055117350778183711),(202,14093884496544901898271),(203,124826276879664029095944219),(206,846786653651262990050518360095),(207,1585317652275126295),(209,130869688240410236721250326),(210,815249400431583365),(211,824256599149428880),(212,128655344099495),(213,122606016749714),(214,100617260679327),(218,85837127659277656353087508),(220,824258249222332564),(225,1441187618107924497),(226,1391648022005620768),(228,869818908088735689428248083577820427810144262),(233,869290396399902854),(242,262470492037476332792252293159),(243,176477790707732),(244,9408681750232354324505),(248,1126015367510270115),(249,126455314186407),(250,1053967671761666148),(269,1126028564334477490),(271,6899906537418279641241),(272,815242252061605928),(280,824258248953725061),(282,8523427186985137225864),(288,127005875314844),(294,13208337187768711438383),(295,10846928735012546469922),(298,9408884439714182324393),(304,13208440770560342286377),(305,1035923583082487970),(306,125908511170713),(313,25501851693),(317,89464347758918368374235141),(320,75565907470217341220216995),(323,1148548761561784510),(325,1040424433796546696),(329,106179065807071620372715647736749119029252),(334,3501378983537476785389349335626431174881099780),(335,61151627845711600451065379482077888544),(339,71032730632416633300484259),(342,15436792007),(343,4686004467311172837401),(344,118210252169363),(349,6085386449600359341903236829511696),(351,127007888580761),(352,774712049002709017),(354,102816619479190),(357,89464606297067124970258440),(358,887299847174111366),(362,127008492937366),(364,9408663734191557648528),(365,109413689352324),(366,8486344547653301584022),(367,122610177982622),(370,1391662868298637332),(372,3210026236889792921625),(373,13577299091390623768621),(374,126459139874987),(378,90673421170501635002310673),(380,14611532732515717054530),(383,65425304322077),(387,1582186420220897410657437207363590),(389,574474000815766656490729963654),(392,881516070503235680685217390612),(400,2398355982999265525792),(401,140754535039016),(402,940860122408545168604809904134),(416,4501491999926270050340),(425,562182363670514569638821320455558934183974),(426,69825900945449),(430,3984789487985593942038),(431,1148520721599053990),(457,128107332534356),(460,8782533445845597685855752194072582),(461,8377209640310172884628146577956919),(462,815235099330445336),(469,32644834448701628178677777),(471,2555776747748960717202868393869318),(472,106115422937254),(474,869299743725060230),(481,1031445275444158612),(482,9482702919763586662558),(485,762603709034301525800620687380),(489,4624924244414758110567559693877384),(491,12953296954),(493,1148518522240098457),(494,140204578537635),(496,13208400242012188368963),(498,1603340847951945795),(499,887298196832829572),(500,109412279795844),(501,950348591616016516),(502,1022406185653944452),(507,1787975236655292420),(508,1459221259950268420),(513,175926222888989),(514,77077470568584605831184424),(515,208919357268013),(516,1026937276964839556),(518,21878194247),(519,970648358311206203257147531286),(521,1053968771944571042),(541,4685941424615386882084),(542,2398315447853504561184),(543,923326993851793540),(546,139653614125096),(547,9408970009756571443397),(548,986377388634980484),(549,1058434982672908420),(551,128657491853447),(554,783714856385847430),(555,13134568225872583958569),(557,25502122029),(558,631424986016823653483358371992),(560,886400735498763035597200678959),(562,70126110225840184721735812),(568,1017936126030790834),(573,125908847091925),(574,1053962173263577112),(575,1044961022798831685),(576,17181745365),(580,50581897322521),(581,14027423888),(586,2555776748353608112469717907914758),(587,103367511405016790553763859),(588,37726427277001441591243410531951831103491453009924),(592,1148538315999994006),(593,999917878961709203),(594,454899300452196400),(599,1531272257522393108),(600,564565947730748943468252430468),(609,1603346895064113193),(616,4501460468129593729065),(617,50581494734868),(618,12618536786564498522179),(623,1396185707433091110),(625,175926222970927),(628,77682892722613246647263385),(642,117112082473093),(646,25501999133),(647,292182262422707962825824403526),(649,262471398731795996771803594758),(652,124826092304153396034289690),(654,995415928669397190),(656,1144030866470076469),(658,17046904897),(663,12986931216290182504480),(665,549489188224540692),(667,1585315453050920992),(671,1585315452513681437),(673,35737148039193),(678,14832795804),(680,13134568224772870971428),(687,4665484102491733065686049713488021),(689,119989614136321549866778630),(691,139654017663150),(692,35738087776285),(693,1035927426942992412),(695,391859900516835353),(698,16717943319651203265399319703205046610091193827334),(704,114861087431614544065404964),(711,1582191373794258791636246970105860),(715,1148547113166889158),(718,131407344877742),(724,107598235323386772274356229),(725,106179065928808172792365691005587343745030),(728,9482657895311513690246),(732,69219342083151319486726307),(740,75565722854139123649912966),(747,8781690634858845773990),(753,128108607602728),(755,23576857594766550171230217),(757,115464000900466617279045661),(764,15532572889613377093652),(766,13134581738870691110980),(768,124826092376219787239112746),(771,9482702941203526369427),(772,106115422937111),(773,8523358232),(774,5213210693125049565468581715869866),(776,1603340298196131876),(779,13134563722822712401961),(780,15053034105989635784749),(786,815243895423434780),(789,208912914161709),(792,15906668716),(794,8523538517),(798,486445940535328816),(802,12544200349672429494291),(803,26598397412078324008796180),(804,13503584176538450182190),(806,103367511405016791560798230),(807,1148548761762881719),(808,1396185707433091094),(810,572007736117223473),(811,1148555908655538335),(822,3991974965117418985082538829284846701643874308),(823,549495786166394921),(830,15938536383717355175986),(844,10330568512038794084372),(851,269898132273143577895952957446),(858,519972560543174243121513048712232929722374),(860,15237582612070249488413),(864,1058471820607840434),(865,972865490979594373),(870,869295345074593936),(871,2474704065155516602856123478196244),(878,1531271707766464541),(879,103367511432038939215175702),(881,1603338098971156521),(886,9445881521099197071574),(893,2028404381750012634529708617285636),(894,125358553538644),(895,14499438098204019703812),(896,1825580282690812405835944039596036),(897,14647012050793696116740),(898,7707630119708625538771261407232006),(899,1031441426414936227),(900,14610172612439680614406),(901,15089733908562725355524),(902,571986292150345753),(903,11400574283493642305572),(904,3481897),(905,1391662868097171476),(906,3547417),(907,23575750763100529028571140),(909,3252489),(911,107605761626497342771732516),(912,3219725),(914,3350797),(915,1582216129874555527191914881269764),(916,14462598659850004201478),(917,129661795582611912733114394),(918,1265559329751408665),(919,128452869835063674763231274),(920,15089787958356128956422),(921,15385134061506068627506),(922,3252501),(923,761191908432846872),(924,10404346509172259651611),(925,572013784303247401),(926,453140462202256012408494563380),(930,107605761608481292780216356),(931,3394493677626754072596),(932,25502367845),(933,3219739),(934,15237560108916392214578),(936,3350811),(937,3416349),(938,3514653),(939,3547421),(940,15532708014095745040434),(943,3252517),(944,126459205959766),(945,3252519),(948,3449129),(949,31434026890058544154198052),(950,3547433),(951,3219755),(953,954846687443263509),(954,3481901),(955,3547437),(956,1031448572636504228),(959,23958863973),(962,3547445),(963,3383607),(965,3449143),(968,3547447),(969,3383611),(971,119997251088368065889599494),(973,1144030862040801305),(979,3547457),(980,3219781),(981,454914144261767200),(982,14499618272979467206722),(983,3252549),(984,10920936398135492943908),(985,3252551),(987,32039854998548796428886020),(988,774708206148550700),(989,14610298737421724516418),(990,104465886945443),(991,15053020595190753755202),(992,3481959),(993,119997251088368065889673222),(994,1657439569220305000),(995,3449173),(996,689133215486844949),(997,22885007452),(999,549498532529569817),(1001,140202028310681),(1002,3514711),(1004,3481969),(1005,756693807639068712),(1006,15385651961168894009364),(1007,1144003375592931454),(1011,230905965371477),(1012,3514721),(1013,1026909785281298532),(1016,3416421),(1017,3449189),(1018,3121509),(1021,1616852746614145072),(1023,3449191),(1024,729668911339962396),(1027,1035916984536039526),(1028,963859390498111574),(1030,810737003167514676),(1035,864780198695960640),(1036,819744202422255670),(1037,119307212865560),(1038,4501537032623404761138),(1039,128107467563177),(1040,954852191243370580),(1041,12617996332616766644249),(1042,486421198906097684),(1043,8560262136582059917444),(1044,1396149973036736550),(1046,14611532733615228600349),(1048,4501491989479633920020),(1049,125355600748584),(1054,1391671665465532452),(1055,37726371519691933227391263385283316031883854266372),(1059,1040449173949014168),(1064,983017480915911197966488092676),(1068,1148520721598988442),(1073,963875885588340800),(1074,454892702644117512),(1079,1035933479626268736),(1081,4538385488073688784932),(1083,2398315445104255696916),(1100,1148547663124029610),(1115,99516809420947),(1117,7895936133009253769302),(1129,1130524467246309524),(1131,1148522920622030982),(1142,415961757322706005379592093700),(1144,12618536781614682906631),(1154,1279058030247493652),(1156,8560320691625230835845),(1165,815240603533221912),(1167,25502343197),(1174,459406197741830160),(1175,238048629997593),(1176,980554899980744526055151501318),(1177,129757741809877),(1184,52178243294709244506054344116218904602),(1186,15504023705),(1192,1035945574925262912),(1193,7969817686545936883848),(1195,119311239397460),(1197,13577290084189959725097),(1199,25390246427773483714920452),(1201,9224196293453992312964),(1203,25502113821),(1205,8707894648615906992292),(1207,1026915284315185189),(1209,119686534126683053747314694),(1211,729669461565677620),(1213,13208364209366676987945),(1224,175926223028269),(1225,1031445275444158674),(1226,1876181),(1227,837765198806908986),(1228,3416373),(1229,25502253115),(1230,3449141),(1231,2150158270771006118228631549427716),(1232,3416405),(1233,1531271707766464537),(1234,169328482099220),(1235,1603336998385688581),(1236,3984960646212179370025),(1238,103456806871704112664787235904115217317892),(1239,25942680000359466078481550488527759928556655788036),(1240,25943270991886960299943602440687693649087540805636),(1241,842268249348702236),(1243,1026915284316102803),(1244,2629943),(1245,3383655),(1246,2941285),(1247,17181614233),(1248,3416445),(1249,3121473),(1251,1603340847884836900),(1252,209461327675424),(1253,169328750534676),(1254,3514709),(1256,4501491993326381342740),(1257,1387164214124494893),(1258,1387137825644060713),(1259,1585318751786762269),(1261,886458763938104537794700689430),(1264,990910679572750483),(1266,3121467),(1268,25502244909),(1269,122060220833990),(1270,549490837491818525),(1271,314473646569911892749278756912),(1272,1126024166355148978),(1273,3449175),(1274,118759336214580),(1275,25502064717),(1276,95668116070537),(1277,572004985391734809),(1278,120960709206164),(1279,1441187617638162457),(1280,12987079835627574001689),(1281,8449568168491303059590),(1282,100065961246871),(1283,47834460495901),(1284,104465887043734),(1285,3383679),(1286,119997251088368065889640454),(1287,12986931214640713572381),(1288,819747499144962088),(1289,38387896264763852340985897),(1290,3121521),(1291,972895731307823254),(1292,66498890031626628634001542),(1293,549490837760442400),(1294,69520282108335583481053334),(1295,747680008361394243),(1296,6235706646178032681105),(1297,17181761765),(1298,968391031162069145),(1299,7896030720147173081234),(1300,2150158270771006118235229424582662),(1301,7464194160628172102771762962612230),(1302,1585315453050945568),(1303,314473646569839826358074064928),(1304,314473646569911885051892269136),(1305,140752858054825),(1306,1148542163887808695),(1307,17181769881),(1308,17181745368),(1309,175926222856209),(1310,954858789118541908),(1311,17181638825),(1312,92919873962120),(1313,959367336212717704),(1315,1876184),(1316,1900633),(1317,1876121),(1318,1900697),(1319,1279039888305586188),(1320,28413151353713248679755801),(1321,990912329042010260),(1322,1769641),(1323,1384601),(1324,3023205),(1326,3121453),(1327,69823915664425223462224006),(1328,15504023768),(1330,7969961814378463568008),(1331,869295345141858454),(1332,869295345141883030),(1333,990910679572709509),(1334,6420228132309881241733),(1335,70125667260751747770007684),(1336,9445881521099196866743),(1337,1053962173263855674),(1338,100616656674966),(1339,1044961022799683748),(1340,15570837681),(1341,1900757),(1342,1745065),(1343,3984965149811404062756),(1344,4501491969136185868300),(1345,855784545655709849),(1346,12953493562),(1347,25502122043),(1349,1040450275608510614),(1350,1441187619047579689),(1351,3113037),(1352,534848131240499553913602703496),(1353,1148518522240098454),(1354,1657381293090267177),(1355,1062977070912282820),(1356,2398342471100536193044),(1357,1535756613347213332),(1358,15385070996816963215380),(1359,959353042561581192),(1360,140200283398294),(1361,106115422937238),(1362,3137917),(1363,572016532612669495),(1364,1441256888481480736),(1365,1022438076189417620),(1366,6085460710890110692861538700902412),(1367,17181253785),(1368,8560320691627646886052),(1369,1720444884831887422),(1370,1031423832416919700),(1371,11585104753182225391642),(1372,13577375654783514107984),(1373,129757741859029),(1374,25502122035),(1375,815249400096039045),(1376,3394493675977620979744),(1377,1126025815018324131),(1378,53171269989667405922270528087676813318),(1380,11585127269531094761514),(1381,2393542236975084175330592359088136),(1382,99517749035029),(1383,20737638508),(1385,25502408812),(1386,6752301060730723270792),(1387,1657384043480096785),(1388,2150098839976533167854894152990724),(1389,15384998937023700680772),(1390,169328750534692),(1391,1053968771273293926),(1392,255045572327589054522597621764),(1393,7971828801270361396126752725704710),(1394,25502253085),(1395,8634058123378244501636),(1396,968378385771700377),(1397,127008962683044),(1398,1878051628054650948),(1399,115154870340786686197014617),(1400,32644797613767974040444964),(1401,14021128836867211173924),(1402,1396180759362289671),(1403,209461327675440),(1404,486424497843789872),(1405,35738087776301),(1406,114859390308636814834327593),(1407,127008962699430),(1408,968374537145335961),(1409,1387141124380270633),(1410,114861087431616193937244196),(1411,472919693773339706811528429588),(1412,1044961022799282309),(1413,3514649),(1414,102761941677051505598177305),(1415,107603769666379853054386229),(1416,968378385771675801),(1417,175926222913565),(1418,17181630617),(1419,17181745321),(1420,1603406818917769252),(1421,2097305),(1422,2097367),(1423,7969961814379738636420),(1424,7969961829224420925593),(1425,26598766324441800062976008),(1426,1441187619047448601),(1427,1040435979809603753),(1428,7969961814377993765000),(1429,17181761752),(1430,11843273600171703156777),(1431,3800484171886946000916),(1432,1612358492500041798),(1433,89070643503128),(1434,125908847075538),(1435,12986922207441122992153),(1438,1253481),(1439,2190757752903946146524877566640134),(1440,549498535147077680),(1442,36876222409345661026320404),(1443,4501491989477687853081),(1444,1387138925356941332),(1445,14093884494345342271571),(1446,1582191373794443236556237485244420),(1447,169328482099236),(1448,12544339963460102823956),(1450,26296534919090384597680153),(1451,1531272257522515988),(1453,108864805871769),(1454,32946327948270095409659908),(1455,3984965149814021316644),(1456,1657384043479703561),(1457,7969952814327443783828),(1458,4501419933535065227284),(1459,11437512780696078565398),(1460,14611532741313689141314),(1461,7859128216003466666008),(1462,126458266435624),(1463,26296534932601183614009369),(1464,15503917225),(1465,1148547112965390514),(1466,25501851677),(1467,27808540860944495759736852),(1468,139652339515511),(1469,7969961814379671527572),(1470,8560329682332482404521),(1471,1126026914529951907),(1472,114362364010649),(1473,1603338098971090985),(1474,14351864145614343290884),(1475,1720444884563509310),(1476,12148121658),(1477,1387141124380196884),(1478,1044931881915957393),(1479,229251731398676),(1480,1387138925357015081),(1481,130857454854279),(1482,1026913077574344741),(1483,549499634927337520),(1484,25502113877),(1485,1892505),(1486,999917878961922198),(1487,128104648179756),(1488,954862087989067925),(1489,10330573020586223779857),(1490,1878060424415846436),(1491,15369314457),(1492,14027423919),(1493,14093884496544902135839),(1494,1040453574210543766),(1495,25502408796),(1496,549485887340560413),(1497,126456052047991),(1498,8707908163811694452905),(1499,117108189233176),(1500,139648245416038),(1501,17047224473),(1502,77078245444446037107785886),(1503,972861642219094151),(1504,8449581680389763965064),(1505,1022603762377029074486142230629),(1506,3568225410830828503389053222119651370225238022),(1507,1387164214124453908),(1508,139652473274408),(1509,779215655408902277),(1510,93697912764126968506892313),(1511,32039854998548797636984838),(1513,130857387704535),(1514,14021056770476006350868),(1516,3113067),(1517,130857387704486),(1518,562166742868225056456674742646906604994566),(1519,17181761751),(1520,175926223028265),(1521,175926223028249),(1523,15237582629114894598191),(1524,25502408733),(1525,1053962173263904832),(1526,3468402265405987995680),(1527,70126220951332925597876389),(1528,10330573020586223763473),(1529,314468810017930061360973086726),(1530,1900759),(1532,17181745367),(1533,13208332683067693391913),(1534,15089787968802563301382),(1535,1720444884832018494),(1536,1387155418165714973),(1537,1892567),(1538,314473646274691918979631038534),(1539,2097381),(1540,9371986446866886082728),(1541,9371999959316109738182),(1542,1876183),(1543,1715941283929243707),(1544,954852741670437013),(1545,106398091230327482840948761),(1546,129757876101284),(1547,70126110225840184721973384),(1548,1531270608053313561),(1549,4058747622506614882349),(1550,69519986951421555606069398),(1551,94569342091308),(1552,96768365985945),(1553,1387155418031431685),(1554,7896030720147173081237),(1555,13577299091390623916077),(1556,175926222913561),(1557,175926222856217),(1558,67076048461844),(1559,13134568225872584024105),(1560,7969754636150751002769),(1561,414379549934395411),(1562,1387176308752285716),(1563,68626101373420936270873794360755544146),(1564,1261056275853246471),(1565,11611119674),(1566,1531271707766267929),(1567,61146719133637255557843554842186072070),(1568,102767181133343787298562073),(1569,27404360062709763976092039114932252269254893764612),(1570,209460656513044),(1571,176475173437476),(1572,11363649259700249575429),(1573,129757876101325),(1574,1720444884563222559),(1575,13577375654233758277680),(1576,1531273906991308820),(1577,1720444884832018526),(1578,1387155418434150425),(1580,3434420939639644749683349256953638294986473476),(1581,1053962173263708200),(1583,519972560624343499848986184128841321152518),(1584,1720444884563222575),(1585,1860053724232704050),(1586,210015244697679),(1587,50033685340228),(1589,1441187618846269481),(1590,1441187618846138393),(1591,12986922207440921993248),(1592,13208400242012121243686),(1593,4685941424615386947629),(1594,9224173766658688598148),(1595,12544182333624384331796),(1596,202317119479856),(1597,15053034107638903226413),(1598,92919202234396),(1599,815240603533221972),(1600,3113051),(1601,175926223028253),(1602,7707538502171563814407222912598022),(1603,13134568226422339739683),(1605,105564659392553),(1606,89464348029139843910148101),(1607,1715941283929563174),(1608,886463599936530901493638414374),(1609,119997251088368065553940484),(1610,102807827218460),(1611,1531272257522516036),(1613,564532698138107373520033136656),(1614,202317388120143),(1616,99517815881782),(1617,193520221225039),(1618,21542944869),(1619,175926222757905),(1620,106115019145244),(1621,1148524020133937302),(1622,14093884496544902504510),(1623,10330573028283207852040),(1624,815243902067245096),(1625,115457101795695841518247991),(1626,11437445230550361497641),(1627,118757456674840),(1629,572005537026383897),(1630,1044961021926867092),(1632,209460522156052),(1633,13134568228071808999492),(1634,208912914014237),(1635,106106362101788),(1636,93696104699460626004828182),(1637,7084364974254520827968),(1638,572013784303632422),(1639,14056833363716612964420),(1640,4501491989478694395924),(1641,983017481616946023962465419270),(1642,454899300452081689),(1643,414373501278224416),(1644,1026923526088982556),(1645,1531270608053280788),(1646,128105185067060),(1647,314470320990737138909272211462),(1648,17114661057),(1650,193519750946833),(1651,12544200349122673451028),(1652,100617461989524),(1653,64683508752060664293007380),(1654,6004246906455479508353444831428612),(1655,76773430922894022038691865),(1656,1026920227554033692),(1657,549496334512922665),(1659,12581075788782494711816),(1660,76773430922890173747994649),(1661,7895778487776479715407),(1662,13134550210374361522217),(1663,20737392699),(1664,7969952812676565639318),(1665,549498531724279844),(1666,549494683433582633),(1667,549499634927337552),(1668,1720444884832075863),(1669,169330495365139),(1670,4501473983878291365929),(1671,7121204404911619604625),(1672,129757741752413),(1673,125908376461405),(1674,572017633064190000),(1675,1711493766777397357),(1677,869296994811068444),(1678,486439341653360672),(1679,25502408805),(1680,71335183677956398759051412),(1682,463926290647719977),(1684,100617462005910),(1685,93998336402091954315771942),(1686,3991994022093162792976291258330381132134219782),(1687,572015433168289863),(1688,25942680003083386629978382538154258800297690316804),(1689,4058752126109262315568),(1692,1153061709118038183),(1693,21542944876),(1694,3023169),(1695,175926223028255),(1696,175926222970911),(1697,14056968488198980911154),(1698,102266796204086),(1700,990910679572963476),(1701,1031443076219551892),(1702,117112082825364),(1704,92918933798936),(1705,2097365),(1706,38387896264763852811067440),(1707,120960574849172),(1708,15369699497),(1709,118780098020886115820675078),(1710,10330568524683446263828),(1711,1612358492500041766),(1712,7896030721796641939608),(1713,2393557092557860895820887300947988),(1714,1044931881914916901),(1716,195719982784548),(1717,544758907139085341769740632196),(1718,30528587061574420576673817),(1719,98967388602420),(1720,292182262422707962826025648148),(1721,27808540860928552639692820),(1722,36875632095519252395884564),(1723,292187098716354298092433571910),(1724,17181761749),(1725,13577299091390623776813),(1726,3136239255646816829469),(1727,17181761705),(1728,2097321),(1729,103370499912668569821437974),(1735,116554944135252),(1736,14093884494345342271579),(1737,7969952822022146015365),(1738,1126029114962755762),(1739,990910679707459780),(1740,69825901404196),(1743,8412553066102185599013),(1744,32644797613767974376046633),(1746,14315015690164528848900),(1747,15436816583),(1748,65289927305006456155340949),(1749,1761449),(1750,25502179420),(1751,1026926279700283441),(1753,17114529985),(1754,25502253147),(1755,572016533284118576),(1756,7969952814327443783833),(1759,954868685662224433),(1760,85772108275736),(1762,23958749276),(1763,453140763732509434342401654876),(1765,4501401917487086542873),(1766,1585318751786737689),(1767,3984893083423219097625),(1768,954862637341638700),(1769,120960574963860),(1770,572017632795729968),(1771,69825901404208),(1774,1523835),(1776,1715919842244706324),(1777,202868083490908),(1781,1044943978355105801),(1782,25502408749),(1783,982944340424173133789904551940),(1784,1040432131183288470),(1787,963876428901089308),(1789,67077122334756),(1790,940937797368384098257332650006),(1795,12282380423),(1796,534854480019477860843445330018),(1800,36876222391330712760590361),(1801,107900983327660189825122374),(1802,1720444884563640414),(1806,195724143550565),(1807,1603338098971156525),(1808,67103352950434546010480806),(1810,104466155495590),(1811,5704687641),(1812,20737523804),(1813,25503309916),(1814,7969714099905545527432),(1816,980545228057575189967366504454),(1817,1062977070777917636),(1819,119988322805682997972582406),(1822,25502253133),(1823,14093884496544902397999),(1824,4501460443938794315788),(1825,1531272257522401300),(1827,314468810017930061361174618118),(1828,12544200349672429264915),(1830,229254348840980),(1831,25502343276),(1832,1603338648727093284),(1833,126459139391593),(1836,210015244443710),(1837,810740296265924657),(1838,972895181216448648),(1843,8486529193584326156325),(1844,8412670144302153113621),(1846,486435493362663456),(1848,968374537145229351),(1849,959354691829006472),(1852,90673421260580225223573545),(1854,1441187617906696217),(1858,1441187618846335005),(1859,1387137825308483604),(1860,824256599484997779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc32380e71365 0x73406588db0256 0x2dc46581e91192 0x15fa065c14f027a) (w 0x20ec0d086d10cba 0x1f9461480a3092a 0x15043a38e4d0f3e 0x23241be88a901ce)) (q (w 0x235436980b706f2 0xd341b4885311a2 0x28e0a780cb039a 0xd5c310861303c9) (w 0x5c42a0891f0da2 0x22a41b5836d0197 0x10143c387931382 0xf3c464879d0f3e))) (q (q (w 0x2dc15981cd0b56 0x1ac442988d111aa 0xe3418f813d099e 0x28c03d814f1196) (w 0x1d24497883a83cb 0x232c1c681e511ba 0x53c051807b0d62 0x38c40558c5883cb)) (q (w 0x3ac06d82070e06 0x232418c89cb067a 0x214c46888d51962 0x20ec3d38c6d0f0a) (w 0x1e20f4c6b10e92 0x5442d2802708be 0x3642c38dfb030e 0x8842f48ce911be)))) (q (q (q (w 0xac42ec81210a82 0x1c8446486a31412 0xe3c182872901e2 0x6fc592810307aa) (w 0x1fcc63681e91152 0x1e9c3c287150eae 0x20cc3a4883b106a 0x13e40f28c0d11ba)) (q (w 0x235409e80b70566 0x1ec358885311a2 0xba2013c14f0146 0x1ec465831f071a) (w 0x53c01388db0146 0x564072871682a3 0x2c450481210aea 0x30a42c1838b071e))) (q (q (w 0x1e9c38a87e917c6 0x286c41d88390ab6 0x734279854116ea 0x2dc1598cb11152) (w 0x1ac442988d111aa 0x9c46d80a300f6 0x280a072c151029e 0x267c26384cd03ba)) (q (w 0x14b4298853d11ba 0x5cc365874917b2 0x214c46888d510aa 0x140c0e681810d62) (w 0x3ac06d838f0722 0x73409f85ab01b2 0x235409e80b70566 0x28c03d885311a2))))) (q (q (q (q (w 0x394464802711b6 0x39c0e44027829e 0x232401388a9037e 0x214c051807b01ca) (w 0xacc0a788d511a2 0x6ac1b84027816e 0x2eea051c01903f2 0x7bc1b040b783a6)) (q (w 0x1af429540e583d6 0x4fe35d8d94827b 0x2bac114823b07d1 0x45c24f8d4c829f) (w 0x5661ee81f082a3 0x2dcc06fc50301bd 0x8fa0b9c329022e 0x4c00e8ce914fa))) (q (q (w 0xca470383ec837f 0x2541df8bbc8393 0x13e42838a2704c6 0xca4674803f0992) (w 0x18142cd81c90462 0x6fc35d813f0d16 0x130452a413f8652 0x641a5823f02a2)) (q (w 0x45c0b9813f001e 0xe142a585490652 0x5461948962827f 0x5ce1e98ba904c5) (w 0x5cc44c825f0555 0x8ec0b58631144e 0x8c41948ce9006e 0x8a4306415182a2)))) (q (q (q (w 0x33a435080e503da 0xe141bd811702a2 0x127c24d86850316 0x4fc340821b096a) (w 0x4fe194854b0a92 0x132c5b984470d15 0x12dc033814282a3 0xf0446b83650936)) (q (w 0x6407281eb02b2 0xca470381170696 0xe1453e823f07f6 0x45c194834b007e) (w 0xb3424f8150807f 0x4fc01f82290b5e 0xca470381170696 0xfe08b813f1aae))) (q (q (w 0x2efa09fc38d1969 0x5140b34151809a 0x5663138af2828b 0x23a449586271335) (w 0xc5c5d841739296 0x177c12589da8317 0x6fe4dd87870c7e 0x102c1c585531c41)) (q (w 0x2cc45ff8c530486 0x7264dd8a0b1abe 0x1caa0a9c2f702a5 0x13e46cb41e58aa6) (w 0x7ae3588d0483d3 0x30d20f6c5d914f5 0x2b4a0f7cdfb107a 0xb4436c41f19982)))))) (q (q (q (q (q (w 0x257a0fcc3a106d6 0x16c453421b82de 0x3572118c0a71306 0x157c612425f81d2) (w 0x17c45da42718652 0xaae1948ab48513 0xf341e781b71909 0x6842bf42b192ce)) (q (w 0x15041ea8c850cba 0xac44b387e5038e 0x1b6a174c50d0f3e 0xc161d1836d0336) (w 0x82418b824b0ed5 0xe862ac84dc86af 0xea64d089c117a9 0x233c336861b190d))) (q (q (w 0x36ac4a68e531296 0x250c49f8c03181a 0x19dc4a487fd10ce 0x306461e8c770fe6) (w 0xea43f28583106a 0x20ec3ab8187005a 0x12cc0e08b510d96 0xeee07484f50a8a)) (q (w 0x5d4000862300f1 0x1ab43df87250ea2 0x1b2c0cd80a508b2 0x61c6628b990da2) (w 0x1f1c3ab8835025e 0x160c4eb83bb0f9a 0x250c49f83a90fca 0x70427a854501d2)))) (q (q (q (w 0x1ab430a86c68003 0x5d61bd88b2825f 0x1b4435885411256 0x16c44df43bb8d92) (w 0x235c04e829c87a7 0x21bc4a88ae90716 0x21a44338943127e 0x252473885ca813b)) (q (w 0x3643da8c2d081a 0xc9c1a589170e16 0x27440e8315063e 0x19b449588b30d62) (w 0x7f41f88379070a 0x35a42d28c8711d2 0x26ec3f98cfd134e 0xeec41788350f26))) (q (q (w 0x161c29c8bbb0c36 0x2e6c467894d0bba 0x250c49f894b14ae 0x28a204eca4b10ce) (w 0x253214ec30305de 0x38242c383279736 0x29342ec85070222 0x26fc2d8894b0c36)) (q (w 0x1016434809d128e 0xd2c0fe8d69064d 0x20d43f984050d12 0x16c44a5861b0776) (w 0x251c0888869137e 0x1fd45c1409d813a 0x336c076813a864f 0x1f4439487911342))))) (q (q (q (q (w 0xe9c1d281cb0fae 0xabc0958a511046 0x1a443558559091e 0x1004264413b8a72) (w 0x445943bb8232 0x97e396825e880b 0x161c2ee8e13185d 0x1e441ad44478176)) (q (w 0xca460e44958cfa 0x12de358874c896b 0x20e407489cd0965 0x1482259c5450d8e) (w 0x7aa260c6f90902 0x92c24a41eb8632 0x82413b44958b0e 0x18bc3168bea84ef))) (q (q (w 0x137609c8aa08997 0x9f2270c6b71965 0x9242e6427d8606 0x1a2459042498c82) (w 0x2ef228bc5011602 0x149e31b864f0a4e 0x29fc43986790681 0xaf422f85ac8683)) (q (w 0xfac262452b8c52 0x74009801b07ce 0x166c0364013889e 0xfec573401b8d0a) (w 0x32140e1401d8802 0x2f644b3850d1452 0x5b40b782928387 0xa4e35b836d1592)))) (q (q (q (w 0x172a227c54108b5 0x1eea2afc24b0bbe 0x15d64f4862b1732 0x5fa145c06b0515) (w 0x2704582417f9a16 0x82c0ac45938fe2 0x1b220acc9c10fe2 0xfaa2d5c6cb18f6)) (q (w 0x16be342849f0b72 0x1aac5d78be7105d 0x16e62f78cbc8b6b 0x263a2e5c0271149) (w 0x249a2e6c0a7004e 0x1bc210fc8df043e 0x279436446058dee 0x16c452460d86da))) (q (q (w 0x185608b81091302 0x4c419a8a2105b1 0x2dd41bc893a8c3b 0x1e7c31189c111f2) (w 0x15040e383d51a3a 0xf441c58b108c53 0x30b43d389870c57 0x71c5ba86b11076)) (q (w 0x2164294868a8c5b 0xd7c0f981f70502 0x18b449d86bf09ba 0x22dc08888071302) (w 0x185446180d9157e 0x29c4c783290696 0x8a409888068503 0xc0414084b50476))))))) (q (q (q (q (q (q (w 0x14a602d88a511be 0x22dc0af8a75100d 0x69411982ab1ab2 0x16c45283290a52) (w 0x1b7c165812482bf 0x261c72e84ef00a6 0x2dec09083ef0cd6 0x12d472886110aa2)) (q (w 0x142414081fd0692 0x1db43f987d90cc2 0x120c243848502f6 0x20bc41d8835106e) (w 0x186c2f086d10c7a 0xca44b088810602 0x295c46f898b0a72 0x253402d88a502be))) (q (q (w 0x230c1808628824b 0x237c053898f007e 0x19dc0b8851882bf 0x130c6268bf31452) (w 0x1214321863b19fa 0x19844c5898f090e 0x17642f78db30cce 0x1fcc3ec8a7b0a06)) (q (w 0x20bc41a88371416 0x220417b844f0c46 0x1ac44a6897512c2 0x24ec46188f90a82) (w 0x25341b9838106fe 0x57e53e88df02be 0x142427e8c411149 0x113c41a87c7034b)))) (q (q (q (w 0x2f3c1d185ea8503 0x18ec3c98a0b0d72 0x33cc5cb8643105e 0x263c66282f70c46) (w 0xa043518db30bb2 0x1ac44b0888111be 0x1f1c0d28a548503 0x23e4140844f106a)) (q (w 0xe041bf893b1186 0x57c4c0812506e6 0x4c450e8362824b 0x16ba0afc3290032) (w 0x263a0d2c49d097e 0x33cc46f42819b66 0x2f3c6068dab1ca6 0x7e41b6829b02e2))) (q (q (w 0x1e4c50585eb1592 0x2ecc1cf844f105e 0xe0446189611102 0x1ac40928927063e) (w 0xdfc47c83731276 0x1bdc58e41f9930e 0x261c0fc898f0597 0x12d62818db283f3)) (q (w 0x230c2798e111302 0xdcc49d86b10702 0x7e41bf88f90c46 0x15640e08a2e8a53) (w 0x1ac41c088c30a82 0x24ec1cf81f90d2e 0x263c092892706e6 0x229427988a50a52))))) (q (q (q (q (w 0x2a9472c452983f2 0x494493839f089e 0xe0446183731276 0xa040fc837f11f2) (w 0x256a0fcc5290a12 0x1a9c56042818c46 0x15ac0e3817102da 0x20bc3c9836d0c46)) (q (w 0x220435885390d96 0xe3418f897512c2 0x253409289271276 0x2f8446f416d83f2) (w 0x20ec3d38a570a53 0x24ec1c686b10d92 0x16c4528125124e 0x26040b681f9129a))) (q (q (w 0x14b430a89fc82db 0x261c2a184891186 0x5b417981cd16aa 0x29c4c785cb1276) (w 0x249c0fc894d114a 0x32c4614489824a 0x27041b5836d070a 0x1e743cf87870f26)) (q (w 0xc7c4ba896117c6 0x229449d86b1071a 0x49449381f9129a 0x14a2065c48911f2) (w 0x1e9c0928927071a 0x16c44c587491076 0x5b40fc894d137e 0x24ec35880cb1106)))) (q (q (q (w 0x5b4065850714aa 0x496195834a8197 0x28a20b6ca571149 0xe5c1ca85310d5a) (w 0xd7468e87cf090a 0x32a1aec1cd167e 0xbec314448986f2 0x122447c837b1186)) (q (w 0x32e0fc894d0196 0x2f644fb8b991589 0x12261be88f883f3 0xdba294ca3b1789) (w 0x7f42dc45438632 0x16be19e856b81b2 0x172e24d84fb098d 0x1734726879f13fd))) (q (q (w 0xdd44a685410bd7 0x32c48880ff114a 0x18561be88c301b2 0x32c48885eb1299) (w 0x249c30481548bd7 0x244472680d10e82 0x261c27985eb0196 0x22940e0854103d2)) (q (w 0x230c06c810f007a 0x399c10f40d186fa 0x20ec3c28345134a 0x24442cf861b0da2) (w 0x6944c9421f8196 0x220c10f898b044e 0x1504283880701b2 0x32c06886150236)))))) (q (q (q (q (q (w 0x2eea068c37d1186 0xcdc128835f0762 0x89e41a844e843f 0x24441048345133a) (w 0x87c46f45eb8196 0x42c46180d90bd6 0x43e08780ff100e 0x249c10fcc45089d)) (q (w 0x244408588c3021e 0x34447c80d90196 0x17ae1bb88c2821f 0x22040a6821f129a) (w 0x229406c897512c2 0x244406888f9021e 0x1a644c3421f8196 0xf472681e90e82))) (q (q (w 0x230c08d81c10a82 0x2a8c09080cd06ee 0x2584440814d129a 0x43c45280d912ea) (w 0x32c48880d111f2 0x1732068c21f124e 0x24cc4c5410f9856 0x20d436487490c1e)) (q (w 0x244435889cb133a 0x34449d80d90196 0x399c5b6898681a3 0x262c30d8b4719de) (w 0x32c488898f0d56 0x1f9c3e389a2829b 0x261c606814c843f 0x253437b898f043e)))) (q (q (q (w 0x3444c088a500b6 0x14ca0a6c0cb1222 0x19cc5bb421f8d5e 0x399a299c5390cea) (w 0x19ec6b98609981a 0x14cc6168b65130e 0x14ce29c80cb1222 0x32c48886090685)) (q (w 0xba437b894c8c13 0x1aac41a898f0da2 0x18240c58e4d133a 0x25d44b08881062e) (w 0xba629c80cb1222 0xba4493813905b9 0x244216ec8df130e 0xb72174c0cb140e))) (q (q (w 0x36446182e91742 0x1b4216ec9810196 0x23e431182091982 0x14e406c82dd06fa) (w 0x237c06589111302 0x261c3c2860885bb 0x1ac45438c2d1076 0x237c16e893b0632)) (q (w 0x32c488853901b2 0x356423242dd9302 0x36ac156842b007a 0x142416e85f500d6) (w 0x53658d80d1029a 0xb760658e271221 0x3444c0814d114a 0x53627f8a6481a3))))) (q (q (q (q (w 0x201a174c5630c21 0x74c366816300be 0x4e46878a7514d2 0x21442ba41639106) (w 0x22041c18d0b11f2 0x32c488897512c2 0x201c46b87bc88cb 0x1826441805f00ca)) (q (w 0x2a1a30ac3011625 0x144e1c8838f0a26 0xba638482e91451 0x75c03584ff02d5) (w 0x394c73383408c53 0x167c065891111be 0x18be2768a550c5b 0xf0c4c084ef0ec1))) (q (q (w 0x344317898b0787 0x3441e1462f89da 0x186c4c543c389da 0xd821e1c62f0786) (w 0x10740b3425984b2 0x182419a82d88c5f 0x14e4543460980ca 0x191e523898a8c77)) (q (w 0x237c180850910ca 0x24445dd80530c12 0x191a304c94d0196 0x5ac0d98d1d0c36) (w 0x34418086478a12 0x19764a685390c12 0x4e461082ad182d 0x191c6ac816705ce)))) (q (q (q (w 0x197446f85090bea 0x253425380d10a72 0x2c5c4c541678c12 0xb94600460991be) (w 0xb944d2464781e6 0x350419281f88cbb 0x24ea0fcc7a1106a 0x1c241c688510912)) (q (w 0x2ac6a084e3015a 0x2ec4ba89611102 0x237a056c0cb1222 0x262c47c81ff0512) (w 0x168c307862302fe 0x1b445ec89f707de 0x2b43cf89c115da 0x7e44ce878b169e))) (q (q (w 0x191c461865d01ea 0x59c49385391866 0x25d44b08881129a 0x2b606589110786) (w 0x59e4cc89c108c9 0x24444e989d50c11 0x1b4441d87850196 0x1bdc1c188f90c46)) (q (w 0xddc49d417f931e 0x14040b281210ca2 0x18d44c3878903ae 0x230c07a816702fe) (w 0xf0c06886470cba 0x244418b8539015a 0x2644c741678196 0x2b40b189870c6a)))))))) (q (q (q (q (q (q (q (w 0x58e0b3892701a2 0x201c04d833304b1 0xed40308131026a 0x75c033816b02ca) (w 0x3cc29940679106 0x237c28480671186 0x3440b3892702c6 0x2b406589110786)) (q (w 0x237c059898a80cf 0x32c48885f50bde 0x141c26683ef149a 0x19e033898101a2) (w 0x262a056c61b0c59 0x2602059c0ad0172 0x32c4888e2714fa 0xab40598067114a))) (q (q (w 0x344713898113fa 0x32c4888067114a 0x2ce056898a80cf 0x2ca068c503147d) (w 0x140c35285f50bde 0x32c4888e271302 0x59e4e68b5082c7 0x5fe41c87f70b01)) (q (w 0x4840aa81c10bd5 0x1e144d289271546 0x2ebc3a0893b1076 0x1bdc4c78e4d09a6) (w 0x19c29680cb1222 0x12644c541f982c6 0x13f424d8d4b0636 0x12142ab8987133e)))) (q (q (q (w 0x22042c1857d1402 0x244405d897512c2 0x2604033852d0196 0x29f40564259931e) (w 0x140c24d8d4b1316 0xe842da892c864b 0x52419289870ab2 0x1fa412c81cb0376)) (q (w 0x2ebc417883902f6 0x17dc37b898f0d56 0x230c2a5854915be 0x36407380eb01b6) (w 0x32c48880bb03f2 0x26040b180670a5a 0x1abc3dd416385ba 0x283431086130d96))) (q (q (w 0x1e7c4cc89c10da2 0x258444085cd021e 0x14b4065891112ea 0x2ca033c94d00ce) (w 0x13cc4c38a55181a 0x19e033816309da 0x142445240b382da 0x2b44c58a4700ce)) (q (w 0x29a40e940678166 0x2b60358139029a 0x1bba059c1ab10b1 0x5bc56c40cb8d7e) (w 0x1341628996821f 0x24c0488089009e 0x3284703416390c2 0x285a0b6c861001a))))) (q (q (q (q (w 0x6ee028804d09ee 0x13ac4438553170d 0xd9c344838b0772 0x31543bd8a0b06ca) (w 0x2184028804f009a 0x58c0b6885d0176 0x5400681bb1042 0x145c42641f9802e)) (q (w 0x14402781f904b3 0x16c12c41f990c2 0x6ec41081f9102e 0x13c00b800d002a) (w 0x272a0fcc86100a2 0x1e9c3c283cf0f92 0x28f212cc04b009a 0x2dd431d8801153e))) (q (q (w 0x5c006804d002a 0x24c04880890096 0xb1412c883a858b 0x34a442e83670716) (w 0x58c430804f009a 0x28342fd8b6884b3 0x1e4c4cc89c106d6 0x9c3ce879f0206)) (q (w 0xe2c42e8be3039a 0x289c1b383150652 0x21ac4388041009a 0x7e43588861009e) (w 0x1f7c12c8b3302c6 0x5c0068015014e 0x96670388608207 0x2acc42487851395)))) (q (q (q (w 0x58c42e86b101b2 0xd9c1dc88870716 0x21a4430804d009e 0x1b2c2968dd2858b) (w 0x1ac455988411382 0xee4443838b02c6 0x2184026804f06ce 0x18d4410416390d2)) (q (w 0xee444382c502c6 0x5412c868906ce 0x13c00b800d009a 0x5b40fc887b10c2) (w 0x21fa081c10310d2 0x17b442a41638bde 0x220c4968b931746 0xd6c68485c30c6e))) (q (q (w 0xe941d3867b0ce6 0x156415783a109b2 0x2cca0b6c1030256 0x7e6410850900b6) (w 0x17642ef85d51105 0x5b212cc051009e 0x1c543c887d51086 0x2ccc40288030ffe)) (q (w 0x13f428485c710f6 0x16cc215858509da 0x1a44025801707fa 0x92c443863f04b2) (w 0x14402785d500ce 0x40c04984430ace 0x1ee41ba899682db 0x3400a815309be)))))) (q (q (q (q (q (w 0x24c0488089002e 0x357c402876d0f22 0x21fc12cc1030496 0x1754033888702da) (w 0x110c2b38051009e 0x9640b1404f8126 0x17a44414163910e 0x32a027c04f02c6)) (q (w 0xe0440040cb8766 0x58e6b6885d04be 0x21ec00b800d002a 0x5b602781030596) (w 0x2240b684b51479 0x5b602780930122 0x16742d9867f0dd9 0x312c2f783fd17f2))) (q (q (w 0x1104049816d10fe 0x5b602786f70886 0x213412cc5091b65 0x76a027c04f02da) (w 0x5460b481511236 0x3640e68b070de9 0x167409584f30d02 0x21ec26284cd05be)) (q (w 0x10ac50b84670bd2 0x28f41fd8503084e 0x144025804d00b6 0x40c04980910112) (w 0x543ef84430882 0x5b60538017001a 0x40c180861b1b41 0x76c0a8885c83b7)))) (q (q (q (w 0x17a42f7806710fe 0x144025804d104e 0x213428480910112 0x3440b830102da) (w 0x13c0a8c017002a 0x17d427e8826809f 0x224028804b001a 0x76e027885502db)) (q (w 0x2ccc670813b110d 0x209c28185091042 0x1040ed887b0bea 0x144025886b10e2) (w 0x13c42a81030112 0x76e00b800d002a 0x54413850303f1 0x1440258017001a))) (q (q (w 0x9c3ef41f98112 0x5c0068015014e 0x141c54f8a90858b 0x244044804b009a) (w 0xb1452b884c809b 0x13c42a81db102e 0x13e00b800d002a 0x1440258509084d)) (q (w 0x2134027846908da 0x5440b1887e83b7 0x17bc410887b10aa 0x10a428184fd0bea) (w 0x3400a81db084e 0x40c028804b002e 0x13e027846908da 0xab20a8ca2300cd))))) (q (q (q (q (w 0x164403341638b7a 0xab62de841283b7 0x19a165c5cf00cd 0x174403342dd8ba6) (w 0xd962ea8066864b 0x98a1d2c5bd0b39 0x179403342638b7a 0xf0e2f480668767)) (q (w 0x19a209c5ed00cd 0x1664033425784ae 0x119632580668853 0x19a208c41100cd) (w 0x96c033425d84ba 0x119e545806684b7 0x19a234caff00cd 0x2dfc033448995d6))) (q (q (w 0x95612a80668933 0x19a26fcbdf00cd 0x165c03344eb9812 0x145e60a806689ef) (w 0x19a299cc4b00cd 0x29840334567986e 0x16466bf80668b03 0x19a2cbcd7900cd)) (q (w 0x2a5c03345999806 0x168e60580668b3b 0x19a2d9c5bd1b4d 0x181c03342418482) (w 0x170e2de8e528b6b 0x19a2e3cb7100cd 0x2eb403345cd97b6 0x7ce2de81f28b9f)))) (q (q (q (w 0x19a2e8c5e300cd 0x2f4c03342bf857e 0x17562eb80668ba7 0x19a01dc03b00cd) (w 0x16f4437430b8616 0x178e4a280668baf 0x25422f2cb7d00cd 0x211c03345e98b7a)) (q (w 0x17b65f780668bd7 0x19a11ac23500cd 0x2c9c03345fb94be 0x18266f880668c0f) (w 0x19a316cb2b00cd 0x53c033439b8736 0xa2e1458066829f 0x19a138c5bd04e1))) (q (q (w 0xb5403346479736 0xb562de82ec80cf 0x109a0afc5bd02bd 0x224028804b0916) (w 0x97c66342ed809e 0x16c40b83c31a4a 0x3400b81031ada 0x1f6c3f5869f002a)) (q (w 0x2240498091147a 0x301c00b800d002a 0x102427e82ec8b7b 0x20245fc800d009e) (w 0x3400b80150b7a 0xbb42f784088b7b 0x13c0068509146e 0x5400685bd003e))))))) (q (q (q (q (q (q (w 0x17bc25842ed802e 0x14240fc848b0963 0x3400a805b003e 0x13c028804b002e) (w 0x2240498091147a 0x34258882683f3 0x22424580510096 0x4ec00f44b1809e)) (q (w 0x12c427e85091012 0x7e440b86f70fbe 0x40c43588710082 0x28f400b800d002a) (w 0xbb404480930122 0x7e43e9804c83f3 0x5c00680150fbe 0x186c1d5835c809b))) (q (q (w 0x1bdc2f088170602 0x1f7c43588710082 0x13cc081812b0fb6 0x1fac0dd8809003e) (w 0x1440fc804d0172 0x354c0068017002a 0x1f046af404d83f2 0x38542f788450fd6)) (q (w 0x12c125863f104e 0x1a5c3ed808900a2 0x20242ac85030206 0x3402681f90376) (w 0x209a026c017002a 0x7e4281804d0786 0x224028804b001a 0x2934162801e809b)))) (q (q (q (w 0x5c0068015102e 0x28f20ddc04d04ce 0x5b453e88090276 0x22443588710082) (w 0x1f7c08180930122 0x1340dd801f19c2 0x3600b8015001a 0x14402585090859)) (q (w 0x3402780890916 0x139a006c04d0bea 0x28d453940158282 0x13cc40484d31b52) (w 0x132400980d90a5a 0x112422583e909da 0xfac1f6843f07ce 0x1f7c02d8821028e))) (q (q (w 0x202200bc00d014e 0x55440c80150256 0x39345398741146a 0x36429681cd09a6) (w 0x112c1f484c90026 0xfb421f83e70892 0x16c410814707d6 0x3400b80a70fbe)) (q (w 0x5e02d88210a06 0x35ac2648c7f0a9d 0x203421f83e70892 0xfac02d8821002e) (w 0x16c4108503001a 0x10634d85a2802f 0x12e2ae81950af9 0x1360ed83b30b6d))))) (q (q (q (q (w 0x13e28084e90d41 0x235a028c00d0135 0x341da4089801a 0x24e006843e8123) (w 0x112a04dc00d07d5 0x345374103801a 0x55600684488283 0xf9a0b6c00d07d9)) (q (w 0x3463a4195801a 0x7e60068d6a8377 0x16c2047c00d011d 0x342e442c5801a) (w 0xee006803a85db 0x74a185c00d0615 0x3406041d3801a 0xd7600685fa8183))) (q (q (w 0xb321d5c00d1431 0x3422a42cd801a 0x76006801c876b 0x69205bc00d016d) (w 0x341e941a5801a 0x3600680ac87a7 0x1662056c2b30c61 0x18b21f3c4fd1786)) (q (w 0x4d402843eb8a12 0x95c14543ed94da 0xf64541808e887f 0x9de17b827687b3) (w 0x16403b87210e31 0xe440db83ce80ef 0xf3e0fb8360836f 0x1a7a224c40b0b89)))) (q (q (q (w 0x99c013444b8786 0x12c60b180b888ab 0x53e0a7810506b9 0x140c1aec3c30d45) (w 0x20b464683f689d3 0x1fc44e087690b4a 0x34743cf87a10a8e 0xfde180861b13fe)) (q (w 0x33822a3c6b11509 0x18fc4f745b18bde 0x1aac2ef862305ee 0x17266fd86468b7b) (w 0x2d6a1a1c70f0685 0x133c0b145fb82c6 0x18c6198835e8c5b 0xc2a325c2f71b6d))) (q (q (w 0x30c2185c41300d6 0xc7c25b466b83b2 0x19f619a8e88896f 0x2a820d4c1a90585) (w 0x10446d442c38262 0x1a6e0fe8c208d33 0x142353c22f1841 0xd0a35cc30f0612)) (q (w 0x3d4649434396be 0x145a362c7971c6e 0x15ac56e46cd8c1e 0x1b4e1d98a7a8ad7) (w 0x186c2f0820f0681 0x2a63f880a88db7 0x233a0c6c18d1755 0xe7c1cd46ed94aa)))))) (q (q (q (q (q (w 0x1bbe53e88ce8737 0x252a290c6db0a42 0x2632260c5210982 0x1a7451c84450db6) (w 0x2eec11880a70a06 0x2f22222c6f90982 0x104428e44c18a06 0x1a762c38d768a43)) (q (w 0x1a72378c6ab1461 0x17c44b8869d8c36 0x11e423a84730bb2 0x1bdc37889788e17) (w 0x35c44b684fd0d4a 0x2ec27a853901de 0x11dc23c847508e6 0x1bc453e89688de3))) (q (q (w 0x111a385c0bb0e16 0x11d42f789710c36 0x1bc44b4444788f2 0x1c2c46a844714f6) (w 0x34f463c44479136 0x9c2ef83011856 0x226c2238943088a 0x1b6c5258970888b)) (q (w 0x143a378c445088f 0x25a44b68539091e 0x11cc27685070a02 0x11de351847708ea) (w 0x11143788a5711a9 0x104c05d8476888b 0x282c6324477888a 0x328c37b87e312f2)))) (q (q (q (w 0x1bc602d85391286 0x250a385ca7b12d1 0x29ea387c9790dee 0x13d4378471d8826) (w 0x164438e89690de3 0x111405d84771136 0x11dc22388d488ef 0xfae37b83ea888f)) (q (w 0x11de34f84450785 0x226c23b86f10e15 0x11141e180bb088e 0x111e20882dc888b) (w 0x1382046c08d016d 0x1a3c1d040b78d22 0x9262ef82488743 0x65a23bc68d0b79))) (q (q (w 0x1a5c15741978d22 0x6460c98190855f 0x102182c6b70609 0x1ac430640418dee) (w 0x5fe30d817e89c3 0x132224ac6950929 0x104424d84f7003a 0x11d4239869c89ef)) (q (w 0x1a342cc447588f2 0xd722c8c4b512f2 0xf0c27b45bd8d26 0x27f448e85490d2a) (w 0xbfc45c8117007e 0x250c05389790602 0x23542de80d50b22 0x214041808114aa))))) (q (q (q (q (w 0x241c21b84350862 0x11d206ac503088a 0x166460689710bba 0x3542818a5511aa) (w 0x1a8c2ec84748b23 0x140c1ae80d50a06 0x160453e84b081ab 0x51c2c880d51936)) (q (w 0x10c404280830102 0x2062818437086a 0x186c23a86691a0d 0xf4c4b88a4d0bb2) (w 0x11cc040889b0c8e 0x206222890708f2 0xf0c4b8869308e9 0x25b434f85d90bde))) (q (q (w 0x378c64e4083963a 0x25c423a861b0cd2 0x14e42ec85ef0786 0x1c3a042c08112d2) (w 0x13b427e805b19f6 0x19a452686a31136 0x214041808112d2 0x1bc4526889a81ab)) (q (w 0x25a4041808501aa 0x16c47440818102 0x148c2384083911a 0x4241c28082810b) (w 0x10c62ac8c5281ab 0x8f600780190479 0xeba21ac0810e2d 0x2045a643af8102)))) (q (q (q (w 0x11160408ae0886f 0x1eea238c0810e11 0x20404344738102 0x11d60408728810f) (w 0x1efa23cc0810e61 0x2043d644b18102 0x16460408c428a47 0x34b22dec081107d)) (q (w 0x20469845dd8102 0x32604080c88c1b 0x1c9a334c0811589 0x2042c7468f8102) (w 0x1a760408b3e8b1f 0xc1a378c0811c61 0x20433643078102 0x1c2604089728cdb))) (q (q (w 0x179a385c08117f9 0x20407845e78102 0xe66040839881e3 0x1862387c081133d) (w 0x20415846198102 0x70e04081c28563 0xa72149c0810525 0x2042ba429d8102)) (q (w 0x4ee040813a8aeb 0x144a294c0810a51 0x20417445138102 0x16ae04085aa85d3) (w 0xbe21fbc08107ed 0x1c0c23840818102 0xbec01388fa85f3 0x15fa38bc0a70602))))))))) (q (q (q (q (q (q (q (q (w 0x116403c457f8fd2 0x27840a2471d8046 0x1ebc23945cb8b96 0x2f646da8bce8e4f) (w 0x1cae35889d08e53 0x98e1b3833304c5 0x17d444f8c2b11b1 0x1e9c34f86a10a12)) (q (w 0x24d435886c91076 0x18e414e436786f2 0x251a396c97b1456 0x227a1b3c36706fe) (w 0x2cb45f047318a12 0x1d1e18f838d0e87 0xd9e1b38c070df9 0x34fa3a7cb1b113d))) (q (q (w 0x8e428b47518722 0x5bc0b8870e8eb7 0x1d860ac879e8ebb 0x115446c85e113fe) (w 0x22f43a780a71306 0x1d3e1b388f306f6 0x227c22a8cd511b1 0x260c3a789351636)) (q (w 0x23623a7c97f014e 0x23cc2fa83c30cde 0x33842a3897f06ce 0x23622a3c74f128e) (w 0x1a7c2fa83c30e76 0x23cc4bf85471306 0x1b5428c436786ce 0x1a3c149875d0a6a)))) (q (q (q (w 0x3184016830519be 0x345433c8677014a 0x185c643852b0b5a 0x33cc6868e410986) (w 0x187c10582f70bc2 0x29650587930d56 0x227a149c32907b5 0xdcc49a43058c8e)) (q (w 0x146630c8e3c87b7 0x2a321b3cc0706cd 0x4fe1c6813f1372 0xee01d81310469) (w 0x484095806712f9 0x1af428e845c80cf 0x11766858cd2846b 0x147601980310689))) (q (q (w 0x53409c808d034d 0xe3418f8b6e811b 0x14d631386d0834f 0x26222a3ca7d1305) (w 0x29f46d58983187a 0x20d43e38a57114e 0xdfc47d4619889e 0xe04462894f0c32)) (q (w 0x16c2a34619929e 0x186630c8a57114e 0x9f22f9c5f314ed 0x2ec5b3405780ae) (w 0xecc0ed832484fb 0x1b5610a83408d1f 0x2d1a13dc21104f5 0x83c30d817f02ce))))) (q (q (q (q (w 0x59e27a853901de 0x2d1c33a8a9b16a1 0x1d3e27a853901de 0x16942d483f10e1d) (w 0x4bc64386c70ce2 0x16a612b83b0825f 0x20ba338c6270da9 0x2bc2bd43e787ce)) (q (w 0xd3c6c18364815f 0x2bc2be457b8486 0x1b5668d892a815f 0x5d636a837302e9) (w 0x22221edc3db128d 0x15d236ac89306f6 0x26a22ec9c108ba 0x186c572409b893e))) (q (q (w 0xa123b2c97f117a 0x23a1ecc3d900d6 0x74c0358c2112a6 0x2abc28483d904a6) (w 0x24c2a7801283a7 0x305a009c10302aa 0x29f4525850902c6 0xc2c035800d0bea)) (q (w 0xc64597400d83a6 0x74e3558d748207 0x94e45f86351189 0x261447a80f30205) (w 0x40e4868937117e 0xb62185cb0f1225 0xc2456a43d98666 0x1941ec88088613)))) (q (q (q (w 0x29c4c4405f80be 0x18721ecc00d1292 0x2f45c0461d9176 0xc4a05ec5fb04ae) (w 0x95414585e5045a 0xb64343800d04ae 0xcd419988090bf6 0x2f61ec80bd05b2)) (q (w 0x2d6a116c61d07b1 0x169205ec0bd103e 0x161c30d86b10efe 0x20d457242558bb6) (w 0xfbc30d85a50fe6 0x95c2ed8587017a 0x172145ca4b130a 0xed41f6816b083e))) (q (q (w 0xf4184828b117e 0x23d41ec805f017a 0x1ae40448a82807b 0x65401e82851796) (w 0x2f41ec805f059a 0x1fc0d4403d91ea 0x102202ec44308da 0xe1a007c00f1486)) (q (w 0xc3c007805d0456 0x19f411682d900ca 0x23d401e83350586 0x2f452583d9001a) (w 0x1761418a4c807b 0x40a03fc0ff01ad 0x17403f897d116e 0x194007844102fa)))))) (q (q (q (q (q (w 0xb0c11682d91526 0x292c1ec83350262 0x95c01e82b3017a 0xfbc12a8984801f) (w 0x393c3d98c9080bb 0x1fcc4dd88350aea 0x176c30f85a50fde 0xfbc4ac840112fa)) (q (w 0x95c2c38243007a 0x3c0ca8a4b130a 0xb34520400f817a 0xf64007867d00be) (w 0xf14557400f817a 0x1ef400684290baa 0x9441ec835f035a 0x24dc02e800f0666))) (q (q (w 0x3c199825106be 0x36ac1ec8a4b017a 0xf61948608801f 0x1c3a02ecccf0c75) (w 0x3842aa87e918de 0x30b44f688390062 0x123c0e3863b00ba 0x309a02ec53b09de)) (q (w 0x17e30f89c714b2 0x2d2032c2930a49 0x23c5c6407f8652 0x9ca047c3b70122) (w 0x13cc65d4091981e 0x2f66478d1e816b 0x29c437986bd05bd 0xe7c54240d78772)))) (q (q (q (w 0x1ddc3f980a48207 0x347c417883b106a 0xb840d889f8814b 0xb6c5888b01011a) (w 0x289424d8d9309ca 0x159a0bec13909f6 0x65624784ef0ab2 0x18520d4ca4b11ed)) (q (w 0x23d20d6c54103ce 0x23ec31f817d1a12 0x25bc30d83ca8363 0x17640d8858111ee) (w 0x1e144d288e5149a 0x2fa4417883b1416 0x1bdc47d85410d56 0x295c46381ad11d2))) (q (q (w 0x44447180d90a0e 0x17720d6c10b1156 0x375c6848c4d0606 0x26ec31f868d0b0e) (w 0x1aac3a4882f1416 0x32520f3c6470363 0x20d403d86d10a82 0x271c6fd87f30d62)) (q (w 0x3824344834b03fa 0x1b6c30d858711c6 0x6b42838a57118e 0x22345cf83c30bb2) (w 0x22344df888d149a 0x8ae58d888c835b 0xe94116c2e306c1 0x181437986830d76))))) (q (q (q (q (w 0x1b6c47142518772 0x71c1bd88aa8507 0x1ec36d8d1d11c6 0x23cc29c861b15f2) (w 0x295c4638301035a 0x292c4464285911a 0x2ba2142c28511ee 0x20ec47187a71552)) (q (w 0x53431d89a90366 0x13c26e841d11ce 0x1a8c1e18a4b11ee 0x3646f0428b8a12) (w 0x186c29c8dc70da2 0x123c27782830527 0xf0c2c3828b11ea 0x23dc351861b0bc2))) (q (q (w 0x22341808a4b0a12 0x295c46381ad11e6 0x239411583c70df2 0x1982142c88d050a) (w 0x18fc6af8d6904d2 0x26ec3f987d906ba 0x20bc41a88370a12 0x231c30d85e10d8e)) (q (w 0x6b4479853914ae 0x1bdc47d86ab111a 0x6a4115828511d2 0x18e45cb41a9911a) (w 0x354c47941ad8d5a 0xa160d4805b0457 0x9f2145c3b30b39 0x59c66342d98496)))) (q (q (q (w 0x231c14288e90352 0x373a142c22b1b02 0x6a4279861b091e 0x1aac32a8d5485b7) (w 0xa1416d822a85c3 0x23da115cb1d11ea 0x23da115c22b180e 0x303427e85990392)) (q (w 0x18d436588f5105e 0x1bdc47d86ab0a72 0x9a466642858456 0x18fc47b8dd51b32) (w 0xd742ec85ef118e 0x15042818a7b14fa 0x8ac37b88fb1156 0x23da16dc28511e6))) (q (q (w 0x29f42f788c70db6 0xb6c1c088e314f6 0x22aa142c28511e6 0xa0c68e803f0a82) (w 0x23cc0e686f90c36 0x8ac64581470106 0x23a40d482c1118e 0x26544794283850a)) (q (w 0x51c171c08305b7 0xa0c47b82850352 0x23d460688f68507 0x23940d4856f02ce) (w 0xb6e16d82858506 0x92c37189bd1abd 0xa1447988f709d2 0x239411586f711f6))))))) (q (q (q (q (q (q (w 0x238c16d88e30506 0x23cc2b78c1e850b 0xa0c47281a914fa 0xa164718285118e) (w 0x168c2f686030a2d 0x163a16dc1db0596 0x14f466b40db81b6 0x27045068bd90102)) (q (w 0x9c614879f1332 0x23a437c81cd0e2e 0x6a411588eb10ae 0x23ea142c8e3050a) (w 0x23da181c541175e 0x166460688c704c2 0x1fa450088f51b56 0x239441788391376))) (q (q (w 0x7042a088fb0506 0x1be465483030352 0x157a181c22b050a 0x2aec205814f0b0a) (w 0x186c47b80b90a06 0x26ec4e086d10c1e 0x27fc17f879d0f3e 0x1c5c14288e50a82)) (q (w 0x51c04188f30506 0x1bdc47482c1118e 0x20e0d4822b0606 0x8ac18186f705c5) (w 0x3120a7c1a9028e 0x22ac0a788f719aa 0x23a416088c70106 0x8ac14283030dee)))) (q (q (q (w 0xe3c07840838352 0xc7428e8b5c818b 0xcf43a2871f0636 0x165411185f2829f) (w 0x1f0c5ec84728353 0x2b0a111c50d12ce 0x2c4183422b8666 0x95c209808e8507)) (q (w 0xa1627f8b28811f 0xb0633082830cbd 0xb8e35686af08e5 0x169466185870c91) (w 0x165419b868a85ff 0xc1e3b184708607 0x329c271839701e1 0x3c63c287a70732))) (q (q (w 0x2cda184c3ff0515 0x15b432f430f8a82 0x1b6281806c8627 0xcde3458ccb05b9) (w 0x11821afc2d3049d 0x1b54447438785ae 0x6f40e784748733 0xed62ab8d90839f)) (q (w 0x236c4458a2511b1 0xc2e185898c876f 0xf162c383f10cd9 0x37ea1e5cc131189) (w 0xf663588913042a 0x8140588307049d 0x216c169839f0746 0x10ec6eb80bd1a0e))))) (q (q (q (q (w 0xf6431f8c730122 0x176c2c3861b0d62 0xcc1e285468163 0x169441789bb1bf6) (w 0x20d43f983e50b0e 0x221430d85db0e92 0x2ec18c82070e9a 0x161c3a4882f1226)) (q (w 0xb02127c6b11bf6 0x1b6463080490746 0x1f64127863f0d1a 0x20bc41b89bb1416) (w 0x161c2ed80b10e92 0x186c35883c704ce 0x14e46cb890a8163 0x169436383ef0a5a))) (q (q (w 0x186c0e487ef105e 0x357a0e4c6ab0b0e 0x1fc43e08d6904d2 0x35546848841108a) (w 0x1aac31f81c9121a 0x186c2ec86f71226 0x17bc464890f0d42 0x7263518cdd0bea)) (q (w 0x17bc4648261121d 0x21143e086a30bea 0xfbc0f4424f9a12 0x14e43f8890b0b4a) (w 0x98466687fd0a5a 0x243c12585870c36 0x35bc60688c90b86 0x72447e824f121a)))) (q (q (q (w 0x1bdc489863f0d56 0x4ba0e4c35d0d42 0x1fc44e08e491b6a 0x25ea097c5391342) (w 0x270c5f0424f8ff6 0x71c68e42618da2 0x5ac4bb88ac84d3 0x32921ecc1b3038e)) (q (w 0xfb63a18be10cea 0x1db438d87cf19d9 0x2f3c41d84710d5e 0x1a741cb8729090e) (w 0x92c578821107da 0x240c42d85f51192 0x186c0e4890111fa 0x1a8c32086390bb6))) (q (q (w 0x232430d85db049e 0x9a2127c8fd14aa 0x93c4fa42698a82 0x7244808a551cb6) (w 0xfb639284b0849f 0x397409881350e79 0x1006588836106c6 0x364083860d1159)) (q (w 0x242c1e882850a72 0x18428283d91cba 0x1a2419a8333101a 0x240452a8e5b10b6) (w 0x3972142c24f0392 0xf444fc81b3029a 0x10041c583bf0782 0x121c3d38757050a)))))) (q (q (q (q (q (w 0x20ec1088483090a 0x19bc44783ef0c82 0x2e5c3a48dfb1682 0x23fc3588cd504aa) (w 0x295446485df1cb6 0x29c489861b049e 0x3252142c1c91202 0x18f4409854102b2)) (q (w 0x34ca199c61b0cce 0x120c20083ef0a4e 0x7cc09a88590666 0x396c26e86311542) (w 0x161c52a88c90bbe 0xa141de86bf0662 0x24040538913049e 0x1d8473e41f38392))) (q (q (w 0xfdc456837d0106 0x7cc447805b039a 0x177c4818587050a 0x7244808a551192) (w 0x2bf20e4c35d13ea 0x1e743cf87871382 0x93e1ba808283e7 0x16c48585030391)) (q (w 0x195c12842859202 0x35e47e8a7101ae 0x11fa199c1af05bd 0x1ccc25586c70b0a) (w 0x27044d085390d62 0xdd62d88284866b 0x4ac18f86b10929 0x23fc1ba890f01ae)))) (q (q (q (w 0x123c14286f70196 0x32e464890d1216 0x2540d782631955 0x34c0a140958772) (w 0xe9469c8a6706c2 0x1bac04a82df089a 0x25637b83b904a2 0x31c448785ef0669)) (q (w 0xd6c3c4878d0f82 0x97c45683d7063e 0x25447e812b0496 0x51c46480cb0c6e) (w 0x1a4c485848f050a 0xa1437b8d81121a 0x25627e850309da 0x25466e8ce10509))) (q (q (w 0x14240e440958392 0x25604a888f0197 0x25448986ab19f1 0x140c48580cb111e) (w 0x34e0e484fd121a 0x1f8c2ce8a0b18a5 0x12ac609860f07de 0x14e43e389f319de)) (q (w 0x223c27687e70d56 0x25448985590196 0x242c27e890d091e 0x243c2f781c90a06) (w 0x14e4363409581a6 0x34e1d982da8197 0x11d206bc6030595 0x672057ce3f015e))))) (q (q (q (q (w 0x5542a741438ab6 0x15a445f40938126 0x13a20cec1cd034e 0x22520d3c68b055a) (w 0x147c0d341af813a 0x69e049849f089a 0x69c2a7846b1a99 0xd241a38093093e)) (q (w 0x8e41128237070a 0x232c66a8924834f 0x104400a41c9833a 0x6d44a481710e5a) (w 0x3640828d5d0306 0x114423585031a9a 0x219c459854f0382 0x20bc4dd85e1127e))) (q (q (w 0x1f6441d87570e2a 0x1ac429686c7106e 0x245c04e88950c36 0x1694108821a802b) (w 0x3642c38dfb0306 0x542288ce909d2 0x1d5c43384a70a9e 0x20d43f98c871076)) (q (w 0x1784358852d0d8e 0x225445981c10c36 0x117c4d84015813a 0x61c2d280890422) (w 0xbb42c283cf1bf6 0x33a434584e901b2 0x321c41d87570652 0x1ac436388350fe6)))) (q (q (q (w 0x2fea044c61b0bc2 0xcb424c82350816 0x4146ae81551292 0x6d648b889501b2) (w 0xcb419784190281 0x161c4f883c3066e 0x6d47048d4d0b0a 0x140c1dd851f0112)) (q (w 0xe1445981c1002a 0x24fc43381a70566 0x178437c809d112a 0x20ec38a882f1376) (w 0x186c358852d0d8e 0x12f41a5401586fe 0x560d380150d12 0x22624e84cb12d5))) (q (q (w 0x3062dc81050181 0x5520a0c37f0996 0x17bc0828a770b2a 0x50428183bb0b72) (w 0x69c00a894b0112 0xde403d86ef06fe 0x5bc0c1401586fe 0x37ec3ab80330016)) (q (w 0x1d241e1883b04aa 0x43a005c1c70d62 0x13841b582f10042 0x24c2c585890f26) (w 0x3824417838d1582 0x1d244658315065a 0x33a41a585d90976 0x36e446e8833116e)))))))) (q (q (q (q (q (q (w 0x141c1628111149a 0x22a40e380271116 0x214c46882b30a5a 0xde403d8a7d0d62) (w 0x222a010c1a7002a 0x32c40104033804e 0xdaa010ca7d0566 0x202c1c582ff05a2)) (q (w 0x147c28d85230dea 0x16942a786790a16 0x18dc1f7846b0bfa 0x36e4444408987ca) (w 0xc041e881c70127 0x213c0b8836e821f 0x1dbc29184790542 0x19e417f880b101e))) (q (q (w 0x5061f285fd0b4a 0x212c0c3802d135d 0x71c5b18db901b2 0xe440a0809302ab) (w 0xf94044810f05ae 0x1e9c3ab87f3190e 0x20d424284870f26 0x18f45cb882f1076)) (q (w 0x14b430d85e10e92 0x2263588301014e 0x33a4492874709d1 0x1ec04488a30222) (w 0x1b3413040898a06 0xf72049c38d0e8e 0x2dac25e822b0e0e 0xf4c049889119d2)))) (q (q (q (w 0x1ec159852d0112 0x840d3801506f2 0x15413f4089870a 0x5bc0ee870f0056) (w 0x61c0c1801302e2 0x36408c81050bb2 0x13da009cce90d46 0x126c1e186990a42)) (q (w 0x4c49281c90e8e 0x3044ae887d1182 0x183c31086130a06 0x1d4c4e087690da2) (w 0x3354615879f0f42 0xc040e681470a5a 0x145c4e08e2a8027 0xe3474281f30f3e))) (q (q (w 0xe1400980888057 0xde403d8a7d0042 0x1b42009c015034e 0x563118281142a) (w 0x20a010c61b05c1 0x104c53c4055845e 0x179404786068113 0x19aa044c4130112)) (q (w 0x122c0ec808b01fe 0x2d6c03583fb085a 0x19aa049c5030bea 0x122c0ec808b1c5a) (w 0x2d6c03583fd085a 0xd4a045c5f50a12 0x190433040c18d2a 0x186c643843705de))))) (q (q (q (q (w 0x92c2f0827b00ae 0x228402d897c80af 0x8c231807681ff 0x144a03bc2b70572) (w 0x1dd441a8aad13d2 0x8c1a28781133a 0x10c0028003004a 0x1abc28c86688007)) (q (w 0xc02c40058b56 0x8241e684750ede 0x6f402184710e36 0x28ec1798c2907aa) (w 0x8243ba80768007 0x255473988968047 0x14c429e85390e1e 0x9418e831b157a))) (q (q (w 0x27a4743833d01b2 0xb3c01188370f02 0x28ec1e68b130412 0xbcc1ea81b31852) (w 0xe00180530086 0x2e4413a8047075d 0x1e1458182090006 0x6f451d83cd0eda)) (q (w 0x8e17987a707aa 0x12012c42902d9 0x11a44c6400593d2 0x16c45140779312) (w 0x16c32388a2821f 0x92c274824b12fe 0x504670894a8283 0x4c04141418bb2)))) (q (q (q (w 0x5062f0814082db 0x4ac07784f11595 0x15f433a8cc882df 0x1e444e087e30d8e) (w 0x1f5c3e8817b0cb6 0x4b42ad864d0a1e 0x4b629c848f0d2e 0x125c018870305c5)) (q (w 0x270454e84ab0d8e 0x2044409817b1342 0x2b720d3c48f0cc6 0x38a45a741b599fe) (w 0x8e431941c98c46 0x1f420ecc04d0516 0x123c326853915b6 0xfbc1ff894709e2))) (q (q (w 0x102c0d7812b03b2 0x251c0b7889483b3 0x25435185030a12 0x766205844103b2) (w 0x14244a3856f1129 0x7ce04a86a30a06 0x69c6ad848708e9 0x251c29c812d1596)) (q (w 0x4ac35184ed0a06 0x14cc30781f3035e 0x25240ec8beb08a2 0xd3449f846910c6) (w 0x9b41228247008e 0x18dc16e840b04de 0x90c0ed832508ca 0x36a096c24b0bb2)))))) (q (q (q (q (w 0x9bc0ab8ba301d6 0x504670812c81b7 0x311c1e640eb8bb2 0x1972096c317071a) (w 0x20a0d3c53915c6 0x22f400281d986fa 0x11d423c81a712aa 0x20d451d8d411626)) (q (w 0x1e0c4ce89cd0f42 0x9141238047169e 0x292404a826d04d6 0x9b4135812d00f6) (w 0x7b42ec80eb012a 0x92c0a88140825b 0x1ec0bc8888834f 0x7c57c8269065e))) (q (q (w 0x8ec114860f0312 0x1054026828b0472 0x2c8a0bcc50900b6 0x5e444f81cd00ce) (w 0x1764276850914f6 0x5e63ad808280cf 0x1b9c37080670d45 0x9b409681a70dca)) (q (w 0x76c16e832504de 0x92c12185d90282 0x188c681406781d6 0x13c467b8ce681d7) (w 0x13bc602412d8256 0x50624786ab0ab2 0x17840c4ca4b1319 0x22820d3c067114e)))) (q (q (w 0x102c44f84eb0282 0x18dc526834d01a6 0x293445141418d1e 0x90c13385e10282) (w 0x69c12580670bb2 0x29c4a5414183da 0x8c20f6c98d034f 0x5d20f9c94f09d2)) (q (w 0x3a43eb87910ca2 0x13c4565809509b6 0x29ec4a3816f091e 0x29c23489490256) (w 0x34c20581f30d22 0xd3413385e103da 0x19c13785d90486 0x34e0a081470496)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,864737861994520601),(1,11806208970289970487305),(2,8276164049436239254131681066852358),(5,21284243906498678019183104920330353219487465111558),(6,106115154387097),(7,100616656592982),(9,9482774993302019547309),(10,468424944150487081),(11,729663412841750553),(13,8375812721243422630051),(14,128657491927237),(15,729666712316706840),(16,4685936921015357210711),(17,130870868845553298893545513),(18,124804368728166),(19,140192094945305),(21,567026107345802041677582770205),(25,1148510274157289512),(26,70126147119328881896915096),(29,8449433037409784758374),(30,824258248953741414),(31,1148535015250239645),(32,77682118004399246631510118),(36,13208400238713586335751),(37,945892580172179116144431136799),(38,125907236061286),(39,1148536115768516761),(40,11678236816),(42,125905424130092),(43,61151709076816666971585820139941208087),(44,1188963496839159812),(45,5704785945),(46,20272877086565213083433958923636547590),(47,33249297426095925209964580),(50,824258248282677313),(51,1148475633031258151),(54,1053963273715228882),(59,9371693656258674196566),(61,1523770),(62,1144013269855019033),(63,7969817698090406297748),(64,1783634366762156098),(65,1409068),(66,124259781009586),(67,1823983139865886726),(68,106115154387046),(69,69218899271219909246656665),(70,9371914363981597450376),(71,869299743725264998),(72,572013781686116397),(73,64685390554176902422405273),(74,1474612),(75,1585317652275109905),(76,140200685936793),(77,117112149655684),(78,105565264224320),(81,619038634411056911275171012764),(82,38387121312337379646054406),(83,1040449),(84,15385138559608338849828),(85,21475368977),(86,15906668589),(87,533626229108552894575460370295931468496902),(88,76773910799482253053042747),(89,77077249090563231389548690),(90,69824827072537),(91,1720444884026351671),(92,1031441425945133208),(93,974901),(94,69825901404198),(96,68625776815248360035100590304513114150),(98,419244658888842956638648887774712046944262),(100,427414925790639929054189556803002207272983),(101,208915397443669),(103,121506639339669),(104,17181614249),(105,864748856506916903),(106,7084364962158684577836),(107,8744815164409276579942),(109,381133698853911225931029649536882951004182),(111,8634107667922820505748),(114,104465886912675),(117,549468294953148452),(120,1072086601833347569394869575686),(123,1338767789881998520019520950681604),(127,963886878691082305),(129,869294242408161335),(135,1026904284635766849),(138,7859042644861767557144),(146,102816485245076),(147,1387164214258737197),(148,4353823459645092732936),(150,27808503967441503054364680),(151,69288200038047991050830895113773981702),(157,38386604889075557660303366),(158,9408839397670125191322),(159,3800322045599231090729),(160,472908200195448856),(161,103367511405016791359414303),(162,65289890285392777876488328),(165,130869466992083986871910408),(166,968374535937269896),(167,881506399096678759251625410566),(168,17181745254),(169,1333121018059104294),(170,116841671707437259142475516945313297805529678895109140003051208720),(172,1878058225996505129),(175,6752323574879495544935),(177,14362927207),(179,454910295165706265),(182,9482774993302019547180),(185,14020552422299899625536),(186,99510097756188),(187,1058473471150235812),(188,1062975418288357420),(189,3383639),(190,1144032517147779225),(191,1927596172026126372),(196,139648245416036),(197,549485887474802717),(198,7748573753404834224693391550259220),(199,96725650673923516201844767),(200,115463853326544813659791391),(202,1022608598485762101105258061909),(203,15237582596125317390363),(206,7895909060827645665305),(207,1585317652275126295),(209,130869688240410236721250326),(210,69218862436267560658968708),(211,125357211508836),(212,125908376952995),(213,122606016749714),(214,486447590608265264),(215,105565263495192),(216,38387232159458098799779846),(218,50581494734884),(219,1441187618846138397),(220,824258249222332564),(221,1125997774250328196),(223,15237582618665305841686),(225,940931146357721156253531742214),(226,1391648022005620768),(228,414361405844987940),(231,1765446791144415238),(233,38386789370037538864267284),(236,12550643756),(237,15369789542),(242,129665521951015591628914714),(243,46246098541684178702114822),(244,120960709206212),(245,55529297059881),(246,139653279121508),(247,32644834516288609817231380),(248,572016529861017620),(250,1053967671761666148),(252,66498890031626628634001540),(269,1703910594448858950704736826867716),(271,50033685340180),(272,815242252061605928),(273,114859316355005891897171974),(275,28186091549),(278,1076464776828567727),(280,139652205051969),(286,810742502202318995),(288,100616656617574),(292,13208400238161615511593),(294,13208337187768711438383),(295,12953542700),(297,1144031963565957148),(298,56631627382843),(299,100616656707686),(300,17114341529),(301,96218475946086),(302,100616522457190),(306,125908511170713),(308,59377990369309),(312,529893651848868175432467521639),(313,25501851693),(315,10920940895137379459110),(318,1396146124611698710),(320,1657381842846064681),(321,200565630985333547598788935686),(323,1148548761561784510),(324,1062975419295572137),(325,129757741613158),(329,453140762109164427359162114130),(334,262470491963644311155090112518),(335,61151627845711600451065379482077888544),(339,71032730632416633300484259),(341,1031424932129874068),(343,572004985593061401),(344,940931146726660551774858092550),(349,6085386449600359341903236829511696),(351,117109331009638),(352,61146719138589014755664309916912566278),(353,1148520721598849171),(358,108312969625746),(362,125359560679527),(364,11437445226701668032534),(365,76775349866212332359975014),(366,1044959371652808806),(367,122610177982622),(370,1391662868298637332),(372,3969674219586419081429885365080316408299126790),(373,13577299091390623768621),(374,9224331403093154742421),(378,90673421170501635002310673),(380,163421989087109479419942584324),(385,1126025815018397859),(386,116555078336536),(387,1328587180855132166),(388,129757741752422),(389,107603769918611123631800423),(391,1585315452714983449),(392,881516070503235680685217390612),(393,13577299093589848744029),(400,2398355982999265525792),(401,140754535039016),(403,1715928089655353385),(409,122610177982615),(416,486445941139087396),(417,32644834507276462760165396),(426,69825900945449),(427,31435871586986662495100969),(430,1769574),(431,10846969271807239315490),(434,1071984267951915110),(435,140751716917332),(451,108203214755541699262930991),(457,128107332534356),(460,684579032687411224),(461,1022608598485762101105257832503),(462,815235099330445336),(464,12618144951954360025110),(468,1878051628054650900),(469,8117540287063797440674),(471,311979932621640291905047756806),(472,106115422937254),(473,15638241382),(474,1720444884563640411),(475,59848580335907143879557144),(477,972894631594729605),(481,1908838),(482,487301631484067362342694024927938430943236),(485,7140255034240325505179764085981209),(487,1022421581300121763),(489,125908377051289),(491,12953296954),(493,954862632442527802),(496,13208400242012188368963),(498,1603340847951945795),(499,14057387373543807729765),(500,109412279795844),(501,140200685805670),(502,1211526579919355970),(508,1459221259950268420),(513,175926222888989),(514,864776896066879513),(515,208919357268013),(518,21878194247),(519,970648358311206203257147531286),(520,14430036070),(521,15637749862),(536,1720444884832018519),(538,1697280615260121800708),(542,2398315447853504561184),(543,824251651548455014),(546,31133492715769044853112836),(547,1044959372793659494),(548,108206203191135883687157858),(549,2097254),(551,25501736989),(554,140199074471961),(555,13134568225872583958569),(557,25502122029),(558,126041880272016752314261510),(563,972895731106103398),(564,125908511146086),(568,1783450743219552262),(569,1783483732595408962),(570,1765436344710070278),(571,572013781686001705),(573,125908847091925),(574,1053962173263577112),(576,17181745365),(580,125908376911974),(581,14027423888),(592,1148538315999994006),(593,999917878961709203),(594,454899300452196400),(599,1531272257522393108),(601,36876222391329612108111897),(602,17114505409),(603,15237542083521692524599),(608,139652271947816),(609,1603346895064113193),(616,4501460468129593729065),(617,50581494734868),(618,12618536786564498522179),(622,1148536115030319257),(623,17181630566),(624,486422848576307226),(625,175926222970927),(628,1744998),(629,9371977431968835240038),(646,25501999133),(651,129757741351014),(658,17046904897),(660,53170458631380514644878554187924914182),(661,881503981245039526144649830436),(663,12986931216290182504480),(666,208913988026413),(667,1585315453050920992),(671,1585315452513681437),(673,11585104749883287748634),(678,14832795804),(680,13134568224772870971428),(689,119989614136321549866778630),(691,68626101361011614779427016810047397970),(692,35738087776285),(693,11364225790821699854357),(695,391859900516835353),(701,465545827186529631992651023750842288627751),(703,1932095923363119136),(704,15369699430),(711,163424709428498568361369796612),(712,3345258796717459895782673628447339088464445444),(713,15385071003414905454628),(715,17181614182),(716,1761382),(724,869297544702009446),(727,11364225790821297176597),(729,14564253799),(730,9482702914814106296422),(734,4605269960899894192796785007392835296508821508),(737,125355600715879),(739,14496899174),(740,84120827633700),(741,66498890031611233592049800),(742,130857051668582),(743,999917878961684582),(744,128099950559272),(745,130857052069990),(747,864791192000061504),(750,487303957775044286251988678975066149617670),(753,15369183334),(755,2804112281281264459785),(756,963875881360351296),(757,963870936511217766),(764,15532572889613377093652),(768,124826092376219787239112746),(771,855784546461098086),(773,8523358232),(776,1603340298196131876),(778,175926222856221),(779,13134563722822712401961),(780,139650124816510),(786,815243895423434780),(788,7932969239342459592852),(789,792346611657757718081949794336),(790,13355507799),(791,8597155625279838929044),(794,8523538517),(797,25502064699),(798,486445940535328816),(802,12544200349672429494291),(803,1253478),(805,4685959440663499350057),(806,103367511405016791560798230),(807,1148548761762881719),(822,487301631484059934702458344171486427791364),(823,549495786166394921),(824,57181383073837),(839,130857252995174),(845,96768365895717),(851,1031421083302305945),(858,519972560543174243121513048712232929722374),(864,1058471820607840434),(865,972865490979594373),(866,983017481616946023962196983814),(870,125905088127078),(871,2474704065155516602856123478196244),(873,15369674854),(877,6778429481),(878,1531271707766464541),(879,103367511432038939215175702),(881,1603338098971156521),(886,118760141226024),(887,117110873784360),(888,119695462350821877002518534),(893,2028404381750012634529708617285636),(894,125358553538644),(895,14499438098204019703812),(896,1825580282690812405835944039596036),(898,7707630119708625538771261407232006),(900,14610114065644726231046),(901,1842007984809713670),(902,571986292150345753),(903,262470491963644302907209203716),(904,3481897),(905,1391662868097171476),(906,3547417),(910,9887819639268466335753),(912,3219725),(915,1463728159052103746),(917,486439341250748436),(919,128452869835063674763231274),(920,119311239381016),(922,3252501),(923,761191908432846872),(924,10404346509172259651611),(925,572013784303247401),(931,463906499706937385),(932,25502367845),(933,3219739),(934,15237560108916392214578),(935,486435492557258777),(936,175926223003679),(938,3514653),(939,3547421),(940,15532708014095745040434),(942,2150123604822501335320604474130436),(943,3252517),(946,1711493216954712148),(950,3547433),(951,3219755),(953,954846687443263509),(955,3547437),(956,1031448572636504228),(962,3547445),(963,3383607),(968,3547447),(969,3383611),(973,1144030862040801305),(979,3547457),(980,3219781),(981,454914144261767200),(984,10920936398135492943908),(985,3252551),(987,32039854998548796428886020),(992,3481959),(993,119997251088368065889673222),(994,1657439569220305000),(995,3449173),(997,22885007452),(999,549498532529569817),(1001,140202028310681),(1004,3481969),(1005,756693807639068712),(1006,15385651961168894009364),(1012,3514721),(1013,1026909785281298532),(1016,3416421),(1017,3449189),(1035,864780198695960640),(1037,119307212865560),(1038,4501537032623404761138),(1040,954852191243370580),(1042,486421198906097684),(1044,1396149973036736550),(1048,4501491989479633920020),(1049,125355600748584),(1064,983017480915911197966488092676),(1073,963875885588340800),(1083,2398315445104255696916),(1115,99516809420947),(1129,1130524467246309524),(1142,415961757322706005379592093700),(1144,12618536781614682906631),(1154,1279058030247493652),(1156,8560320691625230835845),(1167,25502343197),(1174,459406197741830160),(1176,980554899980744526055151501318),(1177,129757741809877),(1184,52178243294709244506054344116218904602),(1195,119311239397460),(1224,175926223028269),(1225,1031445275444158674),(1226,1876181),(1228,3416373),(1229,25502253115),(1230,3449141),(1232,3416405),(1234,169328482099220),(1235,1603336998385688581),(1238,103456806871704112664787235904115217317892),(1239,25942680000359466078481550488527759928556655788036),(1243,1026915284316102803),(1245,3383655),(1247,17181614233),(1248,3416445),(1249,3121473),(1251,1603340847884836900),(1252,209461327675424),(1253,169328750534676),(1254,3514709),(1258,1387137825644060713),(1264,990910679572750483),(1269,122060220833990),(1272,1126024166355148978),(1275,25502064717),(1276,95668116070537),(1277,572004985391734809),(1278,120960709206164),(1279,1441187617638162457),(1282,100065961246871),(1283,47834460495901),(1285,3383679),(1286,119997251088368065889640454),(1287,12986931214640713572381),(1288,819747499144962088),(1289,38387896264763852340985897),(1295,747680008361394243),(1299,7896030720147173081234),(1301,7464194160628172102771762962612230),(1302,1585315453050945568),(1305,140752858054825),(1308,17181745368),(1317,1876121),(1318,1900697),(1319,1279039888305586188),(1321,990912329042010260),(1322,1769641),(1323,1384601),(1326,3121453),(1333,990910679572709509),(1341,1900757),(1342,1745065),(1344,4501491969136185868300),(1346,12953493562),(1347,25502122043),(1351,3113037),(1354,1657381293090267177),(1356,2398342471100536193044),(1358,15385070996816963215380),(1362,3137917),(1363,572016532612669495),(1365,1022438076189417620),(1367,17181253785),(1368,8560320691627646886052),(1371,11585104753182225391642),(1372,13577375654783514107984),(1373,129757741859029),(1374,25502122035),(1375,815249400096039045),(1381,2393542236975084175330592359088136),(1382,99517749035029),(1383,20737638508),(1385,25502408812),(1387,1657384043480096785),(1390,169328750534692),(1399,115154870340786686197014617),(1402,1396180759362289671),(1403,209461327675440),(1404,486424497843789872),(1405,35738087776301),(1412,1044961022799282309),(1413,3514649),(1414,102761941677051505598177305),(1416,968378385771675801),(1417,175926222913565),(1418,17181630617),(1420,1603406818917769252),(1421,2097305),(1422,2097367),(1423,7969961814379738636420),(1434,125908847075538),(1438,1253481),(1440,549498535147077680),(1442,36876222409345661026320404),(1444,1387138925356941332),(1445,14093884494345342271571),(1447,169328482099236),(1451,1531272257522515988),(1456,1657384043479703561),(1458,4501419933535065227284),(1468,139652339515511),(1469,7969961814379671527572),(1473,1603338098971090985),(1474,14351864145614343290884),(1476,12148121658),(1477,1387141124380196884),(1479,229251731398676),(1480,1387138925357015081),(1482,1026913077574344741),(1483,549499634927337520),(1484,25502113877),(1486,999917878961922198),(1490,1878060424415846436),(1491,15369314457),(1495,25502408796),(1496,549485887340560413),(1499,117108189233176),(1500,139648245416038),(1504,8449581680389763965064),(1505,1022603762377029074486142230629),(1507,1387164214124453908),(1510,93697912764126968506892313),(1511,32039854998548797636984838),(1516,3113067),(1518,562166742868225056456674742646906604994566),(1520,175926223028265),(1524,25502408733),(1526,3468402265405987995680),(1528,10330573020586223763473),(1529,314468810017930061360973086726),(1530,1900759),(1535,1720444884832018494),(1536,1387155418165714973),(1539,2097381),(1542,1876183),(1544,954852741670437013),(1548,1531270608053313561),(1549,4058747622506614882349),(1552,96768365985945),(1553,1387155418031431685),(1554,7896030720147173081237),(1556,175926222913561),(1557,175926222856217),(1558,67076048461844),(1561,414379549934395411),(1564,1261056275853246471),(1565,11611119674),(1566,1531271707766267929),(1567,61146719133637255557843554842186072070),(1572,11363649259700249575429),(1575,13577375654233758277680),(1576,1531273906991308820),(1577,1720444884832018526),(1581,1053962173263708200),(1583,519972560624343499848986184128841321152518),(1585,1860053724232704050),(1587,50033685340228),(1589,1441187618846269481),(1592,13208400242012121243686),(1598,92919202234396),(1600,3113051),(1601,175926223028253),(1603,13134568226422339739683),(1605,105564659392553),(1611,1531272257522516036),(1616,99517815881782),(1622,14093884496544902504510),(1623,10330573028283207852040),(1627,118757456674840),(1634,208912914014237),(1638,572013784303632422),(1640,4501491989478694395924),(1642,454899300452081689),(1644,1026923526088982556),(1645,1531270608053280788),(1647,314470320990737138909272211462),(1648,17114661057),(1650,193519750946833),(1652,100617461989524),(1653,64683508752060664293007380),(1656,1026920227554033692),(1657,549496334512922665),(1662,13134550210374361522217),(1664,7969952812676565639318),(1667,549499634927337552),(1668,1720444884832075863),(1669,169330495365139),(1672,129757741752413),(1673,125908376461405),(1675,1711493766777397357),(1679,25502408805),(1680,71335183677956398759051412),(1685,93998336402091954315771942),(1687,572015433168289863),(1693,21542944876),(1696,175926222970911),(1697,14056968488198980911154),(1698,102266796204086),(1700,990910679572963476),(1701,1031443076219551892),(1704,92918933798936),(1705,2097365),(1706,38387896264763852811067440),(1707,120960574849172),(1708,15369699497),(1709,118780098020886115820675078),(1711,1612358492500041766),(1712,7896030721796641939608),(1713,2393557092557860895820887300947988),(1714,1044931881914916901),(1716,195719982784548),(1725,13577299091390623776813),(1726,3136239255646816829469),(1728,2097321),(1735,116554944135252),(1740,69825901404196),(1743,8412553066102185599013),(1746,14315015690164528848900),(1749,1761449),(1750,25502179420),(1751,1026926279700283441),(1753,17114529985),(1756,7969952814327443783833),(1759,954868685662224433),(1760,85772108275736),(1762,23958749276),(1765,4501401917487086542873),(1766,1585318751786737689),(1767,3984893083423219097625),(1768,954862637341638700),(1769,120960574963860),(1771,69825901404208),(1774,1523835),(1781,1044943978355105801),(1782,25502408749),(1783,982944340424173133789904551940),(1787,963876428901089308),(1789,67077122334756),(1790,940937797368384098257332650006),(1796,534854480019477860843445330018),(1806,195724143550565),(1807,1603338098971156525),(1810,104466155495590),(1811,5704687641),(1817,1062977070777917636),(1819,119988322805682997972582406),(1824,4501460443938794315788),(1825,1531272257522401300),(1827,314468810017930061361174618118),(1828,12544200349672429264915),(1830,229254348840980),(1844,8412670144302153113621),(1846,486435493362663456),(1852,90673421260580225223573545),(1854,1441187617906696217),(1859,1387137825308483604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c3eb871501b5 0x4ac27982af0742 0x5be12584e881b7 0x7ce09584f102ad) (w 0x8a60a385e11cd1 0x2ec58686730db1 0x8ac1f986b48457 0x25f2115c0bb18a2)) (q (w 0xb6c223840b01b6 0x8a44c1895503b6 0x90c1a6826701de 0x50412580670bb2) (w 0x34244be40db82de 0x1a3c22386ab0c6e 0x17644bf898303b6 0x1dc382822a845f))) (q (q (w 0x163c27a84af18a2 0x32bc5f8834f0246 0x7cc27a84af02ae 0x2c2c4e68835045e) (w 0x1dec3c1899d1416 0x11c06d8b490bc2 0x9ac12582470486 0x5bc0a0806704de)) (q (w 0x48e05b8a8481b7 0x48c14587dd1081 0x1a3c16d8637082a 0x99c2f08539130a) (w 0x13b40338243069a 0x176406986a309fa 0x55e12580db012a 0x358c56581cb1259)))) (q (q (q (w 0x4ac2ac848f0252 0x504137824702ae 0x1a8c27e8b7909da 0x19c1a6824b0bb2) (w 0x262429c812c8253 0x19c13784fd0252 0x4a62ec86a30282 0x8bc4be814b1091)) (q (w 0x90c09485e109fa 0x5bc0a0806704de 0x92c2ec86a309da 0x260c4fd83da8253) (w 0x27ec1c088c4825b 0xf1c09680e902ea 0x1de2f08076825b 0x48450f8ce50b1d))) (q (q (w 0x32bc424879106b2 0x18dc39f87e30246 0x9bc0ed868f0736 0x374076869109da) (w 0x1dc35b839f063e 0x4b407481750486 0x1764351806702de 0x2541258129078e)) (q (w 0x1de0a080d301b6 0x255a06ec4fd1309 0x4b42f080dd00ee 0x36c04a86a30252) (w 0x19c0a080d302de 0x356c20740678bb2 0xa7461f40778256 0x6440d140d38c26))))) (q (q (q (q (w 0x15741d3819f032e 0x92206dca0b0f0e 0x17742c68bf31a5e 0x121c24285590aba) (w 0xfb206ec5df0c7e 0x27c38e84590a2a 0x61c0c1857d0b06 0x2c2c3aa87e902b6)) (q (w 0x33427241238382 0x58c00980370236 0x10bc69085bb1c66 0x24cc2f784251472) (w 0x20c451830907fe 0x229c0c0844f0c36 0x120c368860f014e 0x1fa42a081c70b06))) (q (q (w 0x1e7c3d285531382 0x15040e38c8317da 0xa7c32985c4806f 0x177c2c2867f0816) (w 0xd44dd87d90fd2 0x1e9418485ef1576 0xc041ea879d0f46 0x183c05388a704ce)) (q (w 0x3346ac888a819b 0x247c0e380370716 0x1504368861b1146 0xc0465b4037912a) (w 0xdc41d87a707aa 0x25201bc895038e 0x348400980d91c9a 0x28e42f783ff1266)))) (q (q (q (w 0x1b4430780a7114e 0x270422780830a82 0x71c18083d50f3e 0x2e2404a4013912a) (w 0x150455e8d7d198a 0x1e7c4e0844f0106 0x4a066c1c707aa 0xc04066889f0a06)) (q (w 0x46e5db8013912a 0x1a1c3588acd1689 0xa243bc88930c1e 0xa3c041842106f2) (w 0x8cc06682e705f6 0x22842478a07012a 0x15046ac84ed09fa 0x222a066c5ef113e))) (q (q (w 0x46c44a80cd0026 0x8ec1d98b088027 0x46e11c8082819b 0x11c2062c1b70189) (w 0x1d44094c6f105e2 0xbdc6bd412d8156 0x52e6c0888a8283 0x242a0abc9c10445)) (q (w 0x18e45e7416f86ce 0x65e3598cac8323 0x5920cfc3790105 0x75c07d85010266) (w 0x24e0b1809281f7 0x20a092c2330249 0x166c15341339876 0x6de33786468347)))))) (q (q (q (q (q (w 0x20a0f9c37f0105 0xe0c0414223870a 0x8be11b80828457 0xe22112c2250105) (w 0xacc11f42358566 0x8e61868082846f 0x322a11dc2a50105 0xacc6d7423f8566)) (q (w 0x91e5588082848b 0x20a0bbc1770105 0xacc0b941b98372 0x68e0d1808282e7) (w 0x20a124c2b3136d 0xacc11e41a5834a 0x9461598dbe847b 0x20a12fc2b30615))) (q (q (w 0x92445b40838d4e 0x98611889468493 0x13a2131c2250599 0x43c4a5426b9bf6) (w 0x15e02b835a821f 0x24943a489c313fd 0x1292136c891115e 0x88c45788c10602)) (q (w 0x26c1768a6a84df 0x140c1d586890d02 0xa16088834a84f7 0x1eaa00bc017003d) (w 0x1a146e9401f8602 0x9c0ce826c8513 0x954451419d8d62 0x30940cf807b033a)))) (q (q (q (w 0x1ac43a3826c833b 0xfbc0ce426d80f6 0x45c3428503098a 0xbb40fb85950222) (w 0x19fc274816d0512 0x1284502813c833b 0x13e4342801b0ac2 0x1ba420b89ea8037)) (q (w 0x7a400d83cf0d46 0x444176819d09f2 0x354c33f816d0512 0x4f635e89f08037) (w 0x13e42a7846b0991 0x2e4136419d93fa 0x7de01984e902c6 0x7a434586bb0039))) (q (q (w 0x7dc09e81e98936 0x6c0cf8d5302da 0x33c466a88a883ef 0x1aec036426d8a82) (w 0x4f46a9816d0d16 0x89404d42898036 0x184c368428f845e 0x1e7c3d289c10246)) (q (w 0x7c615895d19e2 0x2c46e4123839a 0x48c45488d110a6 0x2222005c33b04da) (w 0x67c03d800b006e 0x1a8c0ee81a501b2 0x46434082ed0972 0x7dc144828f19d2))))) (q (q (q (q (w 0x1d5c0aa400b878e 0x18f441d8453090e 0xc0430d874904aa 0x228c4458dc10d62) (w 0xde2e18889112e 0x261446d826d003d 0x2c01b81cd09e6 0xbb425c84bf03ba)) (q (w 0xa3c6748119034a 0x7dc27482890d02 0x4f40f4819f00f6 0x29f46a9816d0036) (w 0x98c266400b8446 0x444283828513c2 0x2e6a9816d0016 0x2c196816d04f5))) (q (q (w 0x3354470400b9aa6 0x120200dc0a70c32 0x6c4c680378df2 0x67c03d8525114e) (w 0x2e1e380a70016 0x7b42f081b10b2d 0x1be4433894f006e 0x1ec00581f30dde)) (q (w 0x6944c9401b833e 0x169422f821a806f 0x1d5c3f981870306 0x161c41d88350422) (w 0x252c30d87491bf6 0x219c25384e9006e 0x17d446780d90d62 0x1a84351816d0bb2)))) (q (q (q (w 0x7040cf807b0036 0x88c4598541035e 0x41440b81dd0692 0x140c00581f30232) (w 0x218c5e681a2806f 0x9ec6a4801d1292 0x6bc2668a5313fa 0x1d2441787870a06)) (q (w 0xc7c35889951296 0x2c01b8ce9122e 0x760cf807b03e6 0x165c2eb824b00ad) (w 0x245c18f801d02da 0x233c49f81af19d2 0x20bc3c3850314aa 0x20d43f9883b0eda))) (q (q (w 0x252c3a488370fb2 0x1ac401b801b132a 0x2c0f9819f00f6 0x7f46b484e88037) (w 0x1d2441a87f30036 0x1ec35889951296 0x2e00581f3033e 0x251c00dc2230809)) (q (w 0xde00581af003b 0x1ec1a6856904dd 0x4162cf8057833e 0x78408cc3f50789) (w 0x20cc3ac85a70b4a 0x214c2ec85870d2a 0x295c526864711a2 0x2222091c7f30b3e))))))) (q (q (q (q (q (q (w 0xdac091813d8ad2 0x20bc41a87931376 0xc7c1c6863b0d62 0x16c082822300f6) (w 0x33a2082c19f006e 0x232c323815f0442 0x222a0aac10514ae 0x16c0aa88910372)) (q (w 0x22820aac105006e 0x1844643859900ba 0x1fcc2f0861b1ad2 0x18ec3588889106a) (w 0x33a4111839d03fa 0x16c42588971122 0x7f435885c880bb 0x5b60cf807b19d2))) (q (q (w 0x1d745e781e50de9 0x18dc320838b0722 0xf441f883c50d06 0xd2c0d68b971682) (w 0x844180861b04aa 0x17242ec81fd0402 0x26ec3d38a4d0c8e 0x71c417883b1072)) (q (w 0x1ec6a288af0c76 0x29c494819f0446 0x14e40b6891910be 0xdc082815500ba) (w 0x4160cf807a80bb 0x1bf40b6892115f2 0x55600583010b3e 0x30ac3e780a90f3d)))) (q (q (q (w 0x335408240a98602 0x5560058155113e 0x5b622a8a57113d 0x260c0aa81a391b2) (w 0xdc053800b00ba 0x11543988d5880bb 0x2c4c1897f11b2 0x55602e8037014e)) (q (w 0x6965258a5711b9 0x4c44441ad80ba 0x88c0d6810f0373 0x17401b815500b6) (w 0x22f42a0802a82ab 0xae0dc805b1242 0x55401b800b0446 0x6b60cf807b19d2))) (q (q (w 0x6b2087c10f12fd 0x174005810f0236 0x7963a38920835b 0x191a0f4ca4b0359) (w 0x8bc11287eb02be 0x99c02b892519d2 0xdc02e81e902aa 0x47202bc1f3035a)) (q (w 0x51c02b800b0446 0x16c0f9801a80bb 0x1154015803282ab 0x67c4a3826100f6) (w 0x51c005811b03e6 0xcc2a0801e8057 0x51c4a3826108aa 0x25fc0afc1f30382))))) (q (q (q (q (w 0x4040aa88bd0056 0x6b61a680570016 0x174089815f1179 0x57e0058057035a) (w 0x2c0af802b12fd 0x6b402e8113069a 0x20d2015c15500ae 0x1e4c1b589bb0246)) (q (w 0x2f84358831f105e 0xe3431d883b0f4e 0x20ec3d38be1034a 0x7cc0d7838d0c76) (w 0x79446c405d8056 0xd3402e8a570c8e 0xac0f981af0016 0x227c06a813c80bb))) (q (q (w 0x2c0f981af00ba 0xae082802b00ae 0x22fa02ec1c7135d 0xf444d7838b1622) (w 0x42433682930af2 0x1e9c41789bb03ba 0x2b5c29c883b0eae 0x30b428486a30bb2)) (q (w 0x1f6430d805701b2 0x161c3588749106e 0x67c03d825507ea 0x21e40e3862a820b) (w 0x42431e8105109e 0x186c1f2883b0f4e 0x142435185d90622 0x3643f98539185a)))) (q (q (q (w 0x1d2441a87c700ae 0x4160cf807b0d62 0xc04429805d1151 0x191c12a83f5020a) (w 0x17641f2831115ae 0x36429c85090d46 0x186c0ee80570212 0x1fcc3e3883b0eae)) (q (w 0x1d2441b87d9106a 0x1760cf807b0d62 0x19841c781910c8d 0xf440cc81710c7a) (w 0x150448283010bc2 0x255445e88d9038e 0x1d5c3ec805d10ea 0x1d2441d88370f4e))) (q (q (w 0x42406c800b0c36 0x67c03d86b100ae 0x26143d3862a80bb 0x30b418081c71076) (w 0x25fc46e88c10c76 0x67c03d86b100ba 0x2c02b810901b2 0x13c3548cea80bb)) (q (w 0x13e41083e90376 0x2c0278a4b00b9 0x15c07e810d01b2 0x17630d8a2a809f) (w 0x17645258647124a 0x2414351839102e2 0x1d5c3ec850107a2 0x20ec41b89230f4e)))))) (q (q (q (q (q (w 0x1ec6a2863b185a 0x232c0e38301033e 0x248442f8919115e 0x7cc0d78525009e) (w 0x4240a380d90016 0xac02b810d1942 0x16c448404f94ae 0x354207ec9171242)) (q (w 0x1ec44f86b1185a 0x41422a801c820b 0x15c06c800b033e 0x1b4413886cc803b) (w 0x25fc4e0811b181a 0x15044ff801f0f3e 0x23646e88c11117a 0x15c005805b039a))) (q (q (w 0x228c2e1805c820b 0xe440b88c0d0b32 0x1d5c3ec83d1120a 0x20ec41b88a10f4e) (w 0x212c358863b185a 0x71c4458301112e 0x227c06a8889073a 0x3f400e8037020a)) (q (w 0x15c06c800b0dee 0x6ba00ec04f0056 0x2c00e823103e6 0x6c130402b809e) (w 0x74118802b03e6 0x228a00ec00b009e 0x52a015c05b1636 0x14e402d801f1636)))) (q (q (q (w 0x292c0dc4037838e 0x15c06a80370056 0x2c00e836700b6 0x67c6ee8b648057) (w 0x1a8445f84ed091e 0x15c06c8889162a 0x741b3853900b6 0x15c06a802b0016)) (q (w 0xae005801d06ce 0x6bc005801b06cd 0x2e0f9801d0056 0x6e24980e10959) (w 0x212c42f800f10a5 0x1d342ff8542803b 0xae18c80bb0f26 0xde4c2856f1145))) (q (q (w 0x14e424787cb0955 0x39c5c7404f913e 0x1e142948adc80af 0x134c41d80e30f4e) (w 0x9fa02ec5390c76 0x1c443d080038006 0xbcc19e8781133a 0x1db400140d58412)) (q (w 0x35455e883b0f4e 0x2072001c2f30412 0xc6405d86b10a72 0x41631a898c81c3) (w 0x252086c2cf1cf1 0x1c2c002411b8016 0x213c45a813a800b 0x1d2c23a4123917e))))) (q (q (q (q (w 0x4f63f8814e8277 0x272c104824f1279 0x186c6aa414b868a 0x295c444414f8d56) (w 0x22cc05388c508aa 0x33846d5825282ab 0x145a0afc1550be2 0x16040a8804101ae)) (q (w 0x57c45e404183b6 0x35946af40d794fa 0x21143f887c1138e 0x53c68482e71082) (w 0x338446286ab0c7e 0x230430d85f518fa 0x48c44440d781ae 0x36ac6708a57118a))) (q (q (w 0x90427488af117a 0x35e0aa85f501ae 0x2d3c685856308e1 0x186c10580a88247) (w 0x1e7c4cc813c829f 0x83c2f0805b1856 0x55653d88bc827b 0x292c44483b31c4e)) (q (w 0x5c62d986a282bf 0xd20c8ce271111 0x22f42f7850302e2 0x292c0af80d70322) (w 0x57e60688be806b 0x22a401a86db1181 0x14e46e2403581ae 0x27341e541918dc6)))) (q (q (q (w 0x5fc3e887e50dee 0x16c29c812f1166 0x166445e84ed117e 0x22d442784e906ba) (w 0x2c10585e10c46 0x35c4548035012a 0x191c444412f8896 0x5d2097c12f0333)) (q (w 0x2c6c4448e7d04e6 0x1fcc41a87f90f4e 0x2c097820b1ad2 0x35c4548035012a) (w 0xb0c14880b2833f 0xae445788890c9e 0x1ec461586371162 0x1bdc459805f1336))) (q (q (w 0x20d439d88c5033e 0x1fcc3d387770eda 0x82c0978d690ff2 0x35c45482f70bc2) (w 0xd404a800b0c46 0x2cc52588c08167 0x284c2ac815e825f 0x35c45482f70d56)) (q (w 0xd404a800b0c46 0x22f206bc0b31182 0x1bdc459805b132a 0x4bc44480d7118a) (w 0x230206bc0b31182 0x35e06b80b3180e 0x32c417819502bd 0x231435586d3117a)))))))) (q (q (q (q (q (q (q (w 0xd404a800b0c46 0x230406b83b303b6 0x16c0cc40358166 0x54401a86f71166) (w 0x55405988c101ae 0x2cc46080d70766 0x2ce2aa852e806b 0x27dc5ec86c508e5)) (q (w 0x20a06bcd0b1732 0x1c07c40838472 0x1aac2184007843a 0x16645c1898c81f3) (w 0x238461e8989181a 0x191a097c00b0c32 0x2c30c88e11706 0x113c41a87f30312))) (q (q (w 0xe0401a41518016 0x260a0a8c15102ab 0x1fcc0978b8309d2 0x113c0bf8835139a) (w 0x2384005820b0a82 0x5fe0aa815f8c32 0x17bc0978a7b1305 0x113c41a87c70fe6)) (q (w 0x554005817f131a 0x26540a7898c825f 0x2384097894f0462 0x4be0a3800b0c32) (w 0x2720bfca4b114d 0x4bc45381510a4a 0x5464cc8156825f 0x1e1418c85af09a5)))) (q (q (q (w 0xd0a0abca871076 0x244a0ccc54501e6 0x5fa0cfc12f0db6 0x2634097891301ce) (w 0xb5c38441a5833e 0x2f841ea87c30cc2 0x93c03d41ad8602 0x253c2698e8703bb)) (q (w 0x1e143ec81a5035a 0x1b4441d88370f4e 0x4bc4898965110a 0xeb40438798835b) (w 0x61416781930142 0x1d742a1836d0306 0x1d5c5c5820d03fe 0x20ec0d287930f0a))) (q (q (w 0xc643588a87105e 0x22144a7824f00f6 0x188c097891312ca 0x5fa043c6130c42) (w 0x21c0a8879f13fe 0x244c4b28885035a 0x2860cf898d025e 0x60e0a8879f0c29)) (q (w 0x4bc4898965110a 0x262424785f8830b 0x260c41a81a509da 0x1b4c36886a30b32) (w 0x17642ef8185010e 0x15040cf898d0142 0x142412f835c810f 0x4bc41a87f31496))))) (q (q (q (q (w 0x2844cd83d68143 0x253c1158623129e 0x55c4c640a1806a 0x244c71389830db6) (w 0x93c03d8d11025e 0x1b6c4c6860f0c46 0x4bc4898e271306 0x1e142b5814a82af)) (q (w 0x260c0ab899b1076 0x244c36d898d1c4e 0x21c01a83d7025e 0x253c04380a1114e) (w 0x244c36d8188810f 0x270406b40a1825e 0x2f64547808081af 0x1e7c4cc89c1141a))) (q (q (w 0x244c040c3011852 0x52e4428965025e 0x55e18c86b101d5 0x21c050814b114d) (w 0x19cc567833e810f 0x186c0f740a18cf6 0x29f43cd414b8bb6 0x34453812f1226)) (q (w 0x616043892911c2 0x21c0c286f90645 0x6166a08470810f 0x6260e58b6102b5) (w 0x1be203ec12f00f9 0x7f45578c210472 0x19c436d834111c2 0x244c525898d0c36)))) (q (q (q (w 0x1f445381a5825e 0x72e1158034835b 0x14340e183970561 0x70e3d0883509c6) (w 0x26740bd88351bf9 0x13cc095833d0ef6 0xc244c481fd0c1e 0xd3405d84eb0912)) (q (w 0x4bc4898087062e 0x30441a8dac83cb 0x3644d2877b133a 0x126c23d8d4b0a5a) (w 0x102c0f2824b02c6 0x99c0cf898d0172 0x6944538087062e 0x4bc48981ad1306))) (q (q (w 0x140c0d689830982 0x5fa060c1ad1306 0x4bc48980870ade 0xb6c20889891306) (w 0x2634043834d0bb2 0x30447085df0bc2 0x9f4095817e833f 0x7f419e877b0f0e)) (q (w 0x10444c4819f0912 0x19c2ef898d05b6 0xc5c1a688e10bc2 0x244c06085d9010e) (w 0x21e53e8067825e 0x229a097c07d114d 0x176c4c6807d174e 0x21c4c180670182)))))) (q (q (q (q (q (w 0x21c4c1812f1772 0x1f6085803480cf 0x21e2968541099a 0x10342b987b31261) (w 0x2ffc1da865f1456 0x8402585c50dae 0x26ec50587d90fd2 0x20dc41c8aef008e)) (q (w 0x21c3638ccd105e 0x1a3435583ef07be 0x176c2c3861b0c7e 0x1b5c18986c68043) (w 0x1fcc5058835102a 0x176c01085a50fde 0x1a34355861b0b0e 0x3404940218c7e))) (q (q (w 0x1992049cdab057e 0x20dc4dd87d901ba 0x177c31f868d105e 0x3045f48df68183) (w 0x188c31086131c8e 0x21a097c87912b2 0x37432f417f87fe 0x20bc41b89bb0fb2)) (q (w 0x1aac097817f0d8e 0x18fc346887912b2 0x1b1a06ec5810bbe 0x270468b86ab02fe) (w 0x160406e8c531082 0x37635588db130a 0x13a2097c5410395 0x19c4178a0b01f2)))) (q (q (q (w 0x188c09786cb02ff 0x1b1a097c0670d56 0x5fe03386ab02fe 0x75c0b584231499) (w 0x150401a410b8216 0x5fa043c0870216 0x19c06e8087025e 0x3402043c6f90126)) (q (w 0x54416c80350242 0x37642488410f22 0x4842058d2b05b1 0x1b5c2a984e513d6) (w 0x176424d86ab01ba 0x92c31f868d17ea 0x2c081847681bb 0x257449280dd012a))) (q (q (w 0x292c0be88dd10fa 0x19c0438bf50786 0x13a2043c6f90126 0x8604380670042) (w 0x8443a85e103cd 0x292c4bf408780ce 0x21e01088d9010e 0x2c4048808312fd)) (q (w 0x19c0068921073e 0x1be4043833b0b8e 0x2a9422d40838042 0x18fc01a80b70a82) (w 0x342e383811242 0x113c01a40878016 0x160450983810182 0x236417b80a512fe))))) (q (q (q (q (w 0x2540058623010e 0x21d437c86ab0106 0x20e033802112aa 0x252043cd990c8d) (w 0x1b8c6c7409386e6 0x20d450587f301f2 0x347c4bf40b7905e 0x23641ae80b71496)) (q (w 0x84041807b0126 0xb0205bc0670df2 0x314c70f824d0aba 0x171c31f85db0b0e) (w 0x26ec50587f30fb2 0x347c4178835106e 0x21d4355897f0dfa 0x24c006892104ce))) (q (q (w 0x5c40454093814e 0x24c2f185f104ca 0x20c03d80b7001a 0x8603386f90042) (w 0x28cc2098e1f12fd 0x192c1ae408382de 0x20d43f9808311b2 0x1764127862315a6)) (q (w 0x20e05389470d4a 0x176443a81b10725 0x20c03d86a50786 0x25fa045c02100ce) (w 0x236451984130162 0x1a94041807b0116 0x19c0538367128e 0x8601089bf0042)))) (q (q (q (w 0x82041c1a10581 0x188406940218a12 0x170c224408b952a 0x19dc23384e70c7e) (w 0x1ac06c8b57091a 0xd72049c16902ca 0xb72058c6ab18a6 0xf0c208802504b6)) (q (w 0x6fc4178bae804b 0x27e446e8925004a 0x18a40908139026e 0x1b0c3f5816502d6) (w 0x4ca012c0fb03ae 0x14e40658a870c46 0xed40458ab8816f 0x15c42e7863f0b86))) (q (q (w 0x1ac0ae88dd0126 0x15742a9895d10fa 0x5344d289248117 0x1f1c3ec80b10116) (w 0x20dc4dd8a0b0f0a 0x2dc417883b106a 0x2ec0eb802501b2 0x9652585390d56)) (q (w 0x2e72045c18b1249 0x84045808d0272 0x22e01a80670d56 0x26944928b1f16f5) (w 0x128c0458061023e 0x282c3c280b10aa6 0x3cc5f4882f1076 0x4144c28025006a))))))) (q (q (q (q (q (q (w 0x84253833b1496 0x304509402580ce 0xbdc35586230196 0x21f44ae88dd0117) (w 0x292c323800b14ae 0x19c0108025012a 0x9452581ec804b 0x15745ee40258a12)) (q (w 0xe1c1da8661056a 0x314c5ff804907c2 0x161c31f89c71572 0x295c32385c30d1a) (w 0x26ec50587f30fb2 0x32c4178835106e 0x2c30f859f0d56 0x15741c38282811b))) (q (q (w 0x314c5ff8ab90cc2 0x18fc70f86e30092 0x1f6432385870bb6 0x20dc4dd8a0b0fe6) (w 0x186c065882f106a 0x23404a80bb0d56 0x940108067014e 0x23616486608043)) (q (w 0x1b42049c0f3178d 0x96401040b18a72 0x23745e1815e816f 0x13f460685991b66) (w 0x372c61e848d11b6 0x1ac405b888b09ea 0xe041b9803500f6 0x1b4441a87c7105e)))) (q (q (q (w 0x30600586230a72 0x1bc154846f18b5 0x28c0c38371010a 0x1bd406c81bb0356) (w 0x1afc1c5834b157e 0x8d42a683d10656 0x1d5c3d38181038e 0xbec31186d11076)) (q (w 0x233c05380670016 0xc543ac406f916e 0x1ac4674834b1422 0x1bc01a86250212) (w 0x85c10283ef078a 0x161c6b485a503fa 0x237405684830c6e 0x17642f786670cc2))) (q (q (w 0xbec4458a4d0c8e 0x1f6406088cf00b6 0x20d441b89bb0fe6 0x234429c86d1105e) (w 0x2c31184a710a6 0x188c2ac8aa680df 0xbf41d18306810b 0x214048835f05a6)) (q (w 0x37ec05e8dd7040a 0x133c0b180b911ba 0x21627486b110a6 0x126c22783e711b9) (w 0x19c04288db181a 0x1ec35880b7096a 0x23641c08373006a 0x1b42042c00b00de))))) (q (q (q (q (w 0x232c296838d15ee 0x8d408b803f098e 0x29c03382fb06d2 0x2c3118085119e) (w 0x1bc46c849b09f2 0xdc4067819c8123 0xa1c2b280a303f2 0x1bd460683bb05aa)) (q (w 0x19841c583c30c6e 0x20dc3d387d907a2 0x17640e3844f1076 0x2c31182fb17ea) (w 0x1a2c1bd862509f2 0x1bc46c849b0656 0x19c048807b0d7e 0x24604288cf014e))) (q (q (w 0x233c053803300cd 0x35a41e140a3810a 0x113c0fe88350fe6 0xda41958625050a) (w 0xf4c46e8a4d0016 0x2b603788d90146 0x108c6fd81fd1b71 0x1ac401f81450786)) (q (w 0x2374056807b046a 0x44428383d30492 0x236404880a3149a 0x29c033800b00de) (w 0xd201fc085119e 0x7144ea406f822e 0x8c08683cc810b 0x2e9441d879f0eee)))) (q (q (q (w 0x188c17d85390da2 0x19d469d40238412 0x1172042c08507aa 0x188c05840919332) (w 0xaec24286628147 0x2b623882cf05ae 0x214439182690156 0x1e143bb8c231a16)) (q (w 0xf540c980a31076 0x2443cf8813079a 0x188c17d88971096 0x30607f89488147) (w 0x289a067c0e50599 0x30f444840d384ae 0xd206ec9211246 0x36472140f98a92))) (q (q (w 0x3ee2db834b07de 0x1aac07fc20901d5 0x156427985668207 0x7c2082c67b105e) (w 0x1784451410b8c46 0x56c6f5830e821b 0x2a741f787410fca 0x70427a80e90966)) (q (w 0x1a5c18f87588223 0x1ac418c8758822f 0x1e7c1e6411f8176 0x3a1a097c2f302b2) (w 0x264012413381ce 0x1ac316842c804b 0x14242fa800f0482 0x300430a892511ba)))))) (q (q (q (q (q (w 0x295c08740998302 0x188c2ec8a2a826f 0x6840058a4d0c8e 0x4dc46e830107a2) (w 0x283c2418099121e 0x1e7c3f28813145a 0x25741d4821f05ca 0x43c4bf854110fa)) (q (w 0x1b2204cc94b038e 0xc6463141379a86 0xca0a2c0bb0d62 0x11540058095027a) (w 0x29c0338875028e 0x295c46c413d92fe 0x25fc00580950db6 0x15fa09ec13d113e))) (q (q (w 0x1b4431e88390792 0x82c0548304829b 0x2a609e897f0c3e 0x236422a87310b8d) (w 0x2a605380670152 0x320422780290f6d 0x306c33386390296 0x1ddc41a8815057a)) (q (w 0x85470f87f90fe6 0x187c1e3825112aa 0x25fc05485db027a 0x1ec1bd87648297) (w 0x19bc3f986b1106a 0x2a44bf861f08ae 0x68c09e814b1216 0x19a054c0a700ce)))) (q (q (q (w 0x227a09ec0a702da 0x1e7c73e814b9496 0x54609e88d90152 0x227c04084071215) (w 0x2a44aa88751496 0x113c01a813d11b2 0x2020a8c1511382 0x2c485895510ea)) (q (w 0x52c09e88d902a2 0xdec01a40a98152 0x52e0ec8034827b 0x54631c8641179d) (w 0x217a0aec5291b3d 0x116022804704fa 0x188c3688a5d0575 0x1c843b782a30a72))) (q (q (w 0x138c05583d5039e 0x35f421c84330012 0x325a004c31705f6 0x23444ae8d5909da) (w 0x26644d08b91024e 0x22093c3df07c6 0x49c3cf8991071a 0x342c6f7833c8013)) (q (w 0x20d400241279846 0x2ac2388127133a 0xf541ca8317072e 0xbec05480950012) (w 0x2404841279322 0x25409380a90f3e 0x3a40e081868013 0x15e02b814a824f))))) (q (q (q (q (w 0x21dc54c879f00f6 0xc0406c81cd1852 0x57e0538067004e 0x21dc61580570f3d) (w 0x7340538067004e 0x188c042405780f6 0x29c033802705e6 0x39c0a54165839a)) (q (w 0x15e02b816500f6 0x9c41d87a71855 0x355a0b2c0a700ce 0x15c0b28a870a5a) (w 0x15e02d80a902be 0x20643e895d0101 0x15c02d83ff0151 0x19c040802680af))) (q (q (w 0x9c02b86db014e 0x612013c0a700ce 0x266406b405789c6 0x1740ec88928103) (w 0x1e7c5f083d50326 0x225c42583010102 0x9c1e380a30372 0x28c0ec81b88103)) (q (w 0x1ce206bc027078e 0xdbc070838f0276 0x2ac0f081e306d6 0x1e4c3d386fb031e) (w 0x20bc41d80f501c6 0xc6435881b509a6 0x20406b807b0c76 0x212c2cf80a30a72)))) (q (q (q (w 0x9c1e38013112e 0x1d7c01780068027 0x4b419f833d0e6a 0xc6401387a70f0a) (w 0x12742a48b34800f 0x1540bb824708fa 0xf1c0dc888b0be2 0xbe01380130152)) (q (w 0x2a44cd8d130d95 0x15603d86b10026 0x31c1b7802b0541 0x38dc0ff876f0186) (w 0x31ac19f833d08ea 0x1e140c780ab025a 0x20bc41d87930f4e 0xc64358802f00aa))) (q (q (w 0x9c44b884b00f6 0x9c1e381b903b2 0xce436080de8057 0xf1c0dc80170136) (w 0x6a401380130152 0x2a41e381b91212 0x33ca017c0270026 0xc06a85770cea)) (q (w 0xe17d8623010a 0xcc00185df09d1 0xac00980a9005e 0xbe013860b00ce) (w 0x17642f880030065 0xac013860b00ce 0xc0c25c86a28007 0x6e435f802f022a))))))))) (q (q (q (q (q (q (q (q (w 0x9c1e3860b00ce 0xe00180130152 0xc6435880ff176d 0x2a4015800300f6) (w 0xe52580270026 0x2ec19d8af50011 0xf7c0e14009862e 0x3cc600899d0e26)) (q (w 0x188406440138a8a 0x2adc4cd83590a22 0x2ec1c686b1036a 0x1dec3c98787062e) (w 0xae5a7899d106a 0xc5c17d80050879 0x26743d084e3106a 0x2a44a34005969e))) (q (q (w 0xce3e98020805f 0x8202ac3290c0d 0xfac010408189ba 0x2160ed80cc8043) (w 0x102063c5e10281 0x13bc05940418766 0x32629d81268167 0x17a000c05b0001)) (q (w 0x1d44378405f8bb6 0x35e1a8857a819b 0x1da06dc69101b5 0x12c05740778d2e) (w 0x37e35f8066815f 0x19a071c6f700cd 0xefc03340f5877a 0x19e37a806681ff)))) (q (q (q (w 0xd208ac54b0069 0x40401a41098212 0x49e1bb80348203 0xd2096c1d50069) (w 0x41c01a41138226 0xd60e88034820f 0x252a08ec1810239 0x18e4397413b981a)) (q (w 0x5062de84450536 0x57e25b82ab122d 0x5962ef85bf119e 0x341c46785c102bd) (w 0x524326816519e6 0xfc429b84531296 0x1fa4417817b0bd2 0x13d425586b11072))) (q (q (w 0x1f1c66d80d90a72 0x123c31180b1106a 0x52436f415f9292 0x57c0a080b30aaa) (w 0x336c72484ab01da 0x5ec3e387e90d62 0x20d441b883902ea 0x14e40588001105e)) (q (w 0x13d400588670c46 0x252424785e9035e 0x1fcc22b813a8167 0x233c31180b1106a) (w 0x2c05984fd14aa 0x44c08088168167 0x166461689488277 0x4408e81750d62))))) (q (q (q (q (w 0x2cc04e84a70032 0x409d401181b2 0x6ba008c1af0022 0x162c03b40018002) (w 0x164200cc48f022e 0xa342aa82e703fa 0xd94205841b09ae 0x95c06981210b6a)) (q (w 0x245c1948ce9007a 0x12ac07683f10032 0x16644a4848f185a 0x24fc43388cf0b8e) (w 0x1ac4008861f013a 0x20ec3bb882f02f6 0x13d41e188350f8e 0x2cc0ba8ce50a72))) (q (q (w 0x5cc41c87e9035e 0x44a5800b027a 0x14ac5c28da48023 0x82c4d38c871c82) (w 0x3924008823f0bc2 0x219c27a853919ca 0x1ac430f81af127e 0x1f1c41d877702ea)) (q (w 0x20e43f488350fe6 0x252c005813d02e6 0x46059844b0002 0x2a0415c845f1359) (w 0x3b41f7804d03fa 0x25242478c2d0956 0x219c467823f0b32 0x1ac400880b3127e)))) (q (q (q (w 0x392441d877702ea 0x13d429c88350f8e 0x2c441c87e919ca 0x6bc000800b0c46) (w 0xcb404288168003 0x411980fb065e 0x188c05888350f8e 0x441d981db09ea)) (q (w 0x600581af0166 0x295c008ce271129 0x233a00cc0011202 0x4480801902ce) (w 0x184083816a807b 0x240430d819080c3 0x6600c88cf0002 0x6401e86471129))) (q (q (w 0x64525894a8033 0x600089010022 0x460008995005d 0x400cca7d005d) (w 0x4281802e807b 0xabc06b827c80ef 0x5ec3c3812b0ab2 0x136431b8b4a813b)) (q (w 0x4ac2ac84f3013a 0x276505817b0176 0x2ce06f80f500cd 0x34e139844f02e9) (w 0x600084e9005d 0x2e0c3f9883501a5 0x2c00080111296 0x233a000c0770dda)))))) (q (q (q (q (q (w 0x600089010db6 0x934629808317fd 0x20dc4dd8a0b0fb2 0x203bc63f105e) (w 0x1a42454001807a 0x252a01ec42b084a 0x294a000c0010022 0x16c054401181f2)) (q (w 0x20e013809480d3 0x5c34485030775 0xbc0a3832d065e 0x34e04183c700b6) (w 0x43a041c00b0105 0x228a037c10900de 0x191a06bc0d314ae 0x24e406b88dd027e))) (q (q (w 0xca419588a3124a 0x392069c00b01a6 0x5ac11b89f901fe 0x3fc06740d780c2) (w 0x4b40b08051084e 0x58c679848301ae 0x24940328b7b00fe 0x23743238509027e)) (q (w 0x9241a581470c16 0xf1c03786b10016 0xcec66c807b01a6 0x43a032ca57167a) (w 0x1be1e3806514fa 0xbcc03287cf1145 0x2c311806f11ba 0x4f403d40658d62)))) (q (q (q (w 0xd8a032c06500df 0x1e9c589407f81ea 0x19417d844f1076 0x36ac4c240658016) (w 0x13d46e7848f019f 0x34c05b88a281a7 0x554005862312fe 0x34e53e80651296)) (q (w 0x198431f80e30d41 0x35e28184e90bbe 0x2c742cc808b01c5 0x35c4bf8c3d130a) (w 0x1f1c3ec80b71146 0x21f42278835106e 0x188c032894b12ba 0x2c06988dd05ee))) (q (q (w 0x196032894b02aa 0x25fa045c08f00a9 0x170c2cb84df006e 0x25fa01bc065121e) (w 0x72c4a5408f94fa 0x1ac02e88dc816f 0x1e4c3d3816b031e 0x20bc41d80d90a12)) (q (w 0xc64358863b09a6 0x2a429c814b1272 0x9c451895d10fa 0x2a6032890f016e) (w 0x11d4061876f1281 0x2ac0ae8c6b03fe 0x1e4c3d38007031e 0x7d4417883b0bee))))) (q (q (q (q (w 0x45454384d3036a 0x2dc4ae887d0a5a 0x1944878319094e 0x1332003c9390d62) (w 0x29340b580070846 0x1f428380110296 0x2dc01388a30152 0x2372054c065121e)) (q (w 0xf5402e82e71842 0x7f43c987a7031e 0x18ec0da882f1076 0x228c4ae887d0a72) (w 0x2a40d980b7004e 0x1ac4032890f0632 0x7ea02ec14b1272 0x7f43f582430476))) (q (q (w 0xe3401580390642 0x27844ae89250b96 0x1f46a484cd1556 0x243c05b80271146) (w 0x8b4033402b80ca 0x27f416f802b01fe 0x4400388d31a92 0x1744bf807d0a0e)) (q (w 0xd4028814b1272 0x228c05481b3025a 0x19448780b7004e 0x722003c0b7014e) (w 0x1c29c8025172a 0x24944a58065121e 0x1e24004402b92fe 0x24944ae887d0122)))) (q (q (q (w 0xac4bf8065121e 0x295c5ca4009800e 0x1c4ae887d000a 0xcc4a58065121e) (w 0x165a004c9250012 0x237401b82f706ae 0x243c4518e2712fe 0x25fc07180d100ca)) (q (w 0x228c013894b1c4e 0x19448780070012 0x40c46e402b924a 0x342c3804035862e) (w 0x20ec28a819b0f0a 0x2a9c27082130406 0x21f4311815715a6 0x243c18b800712ba))) (q (q (w 0x2494015839f00ca 0x69c093893912fe 0xd448740378056 0x2744c2403580ca) (w 0x243c2e385d109f2 0x33a01cc26700ca 0x282c01c863f1a12 0x244518ded105e)) (q (w 0x24940038035006e 0x2004c02b0d56 0x6d449c8023024e 0x243c5ca88dd0a72) (w 0x2ca011c00700ca 0x2e5c09a863705be 0xc5433a808100fe 0x17640ab80d51272))))))) (q (q (q (q (q (q (w 0x141c52686230022 0x1c1798b950012 0x9c451807d11ba 0x8c4bf8065121e) (w 0x25fc0718d528057 0x8e015894b0046 0x308c42887230159 0x20ec0a187850eee)) (q (w 0x1b444c880ab1866 0x123c2778623048a 0x228c006800f1296 0x389c3cf87d11026) (w 0x257443e85390122 0x19448780070176 0x8a015c0230012 0x8e015897f14fa))) (q (q (w 0x27c02c402b834e 0x9dc13a84e90452 0xec437f82430e32 0xc7449c80290eda) (w 0x55c540883b0636 0x40c1aa82f70216 0x257443e86231bda 0x237401186ab0012)) (q (w 0x1c032890f172a 0x389c04740078056 0x252c01280099146 0x8c032890f014e) (w 0x3d47124007800e 0x252c43e81828047 0x194487800711ba 0x38c58d402992ba)))) (q (q (q (w 0x389c6a9897e8057 0x243c071802b1146 0x2c42015c02900ca 0xe2c4c28925062a) (w 0x2ffc31a818b1762 0xa4019802112fe 0x2fa44178a0b0d56 0x1c032890f0056)) (q (w 0x134c1278938806b 0xd445180e70266 0x1e1401488dd0a82 0x243c0158be91076) (w 0x2492014c00700ca 0x264277800f0026 0x21f453e897f01e6 0x9c4518029000e))) (q (q (w 0x1e032890f1296 0x2400380250051 0x1e032890f0052 0x95409b84a90141) (w 0xc642c380bb0c36 0x1b6c04a40098d62 0x5a009c00b001f 0xfc46440258226)) (q (w 0x186c0cc4029804e 0x222a015c20f0bc2 0x2ac09140358042 0xe5c41d87a70f0a) (w 0x20cc46580b1072a 0xde00388d110a6 0x1ddc16985e70579 0x6f4242815304fe))))) (q (q (q (q (w 0x9a400a87671076 0x5640978535003e 0x82c30f85e10a72 0x1a00ac3010016) (w 0x77c476400f801e 0x35045a78c491a16 0x1e1441480ab09c6 0x20bc41d87870f4e)) (q (w 0xdc29c86d1062e 0x1c00788331196 0x7e0178001012a 0x1c0178015007d) (w 0x1a00fc01f0002 0x5404a40398db6 0x401780070072 0x236c503814a802b))) (q (q (w 0x14601f80950102 0x158c47682f10199 0x2b743a88c49040e 0x2ac42988d10632) (w 0x1843ed40599a16 0x4c40498e1f04ba 0xcc403f805106c2 0x1fcc02c88cd01ea)) (q (w 0x20ec41a87a70f0a 0x25441985090da2 0x222c29c8007007e 0x7c000802f002a) (w 0xbcc3138e6c802b 0x6cc003802f0026 0x2c2009c001002a 0x25441980371392)))) (q (q (q (w 0x6cc01f88cf005e 0x52c36e88da803f 0x81c08c40378102 0x170c6b4825501c2) (w 0x1ea028c0070b0e 0x191c70f8051006e 0x20d44dd87c70fe6 0x25441980b1105e)) (q (w 0xfc42988d1000e 0x54009888b003e 0x9a409e4013805e 0x6da00ac2f30c4e) (w 0x2c00a807b0d62 0x560078001000e 0x1ac43f982270731 0x189c274866f08ae))) (q (q (w 0x3c00a833b0016 0x18ba007c013000e 0x129c46d83b70272 0x382200ac88b0a0e) (w 0xf0c2c3811f091a 0x52c03d899b106a 0x23240038a4d0bb2 0x222c283807d1066)) (q (w 0x232a00fc013001e 0x232442988d1000a 0x2cc199807e800b 0x18dc358807b0d12) (w 0x17c6fd84cf1c12 0x13a42ec80150b0e 0x7c10a8005149a 0x4003807d0022)))))) (q (q (q (q (q (w 0x4c44585071192 0xf0a002c00f1066 0xd8432c824318e2 0x23340d08331029a) (w 0xbc41c580c5075e 0x26ec05d82691906 0x232c3c287a7105e 0x214c468883b01e2)) (q (w 0x20dc3ec85d915ae 0x1452685410da2 0x444580071066 0x3c01f800f1192) (w 0x1c0a78082800b 0x233a007c0050002 0x16002800f0052 0x4a2007c1010049))) (q (q (w 0x212a008c7510ac6 0x7f40088045087e 0x1e1c1a08d0b0012 0x20ec3c287a7105e) (w 0x2b5c41a87f307ca 0x186c05888370fb2 0x2c04a814b00f6 0x742b14009805e)) (q (w 0x1e43918c011a16 0x1b741888a4f0432 0x240e380f30332 0x1fcc3ec83e515ae) (w 0x20dc3c287570f8e 0x14e4058883b106a 0x25430d8267005e 0x140008a7d0016)))) (q (q (q (w 0x158c02b4009800e 0x295c0024013969e 0x1e9c0558012802b 0x2c441d87851a16) (w 0x440da40138c36 0x224412b802300f6 0x1e140558d0b0026 0x14e4058883b0f4e)) (q (w 0x6442588970c36 0x25400485db002a 0x400280070016 0x28a004c0010106) (w 0x4013802f14ae 0x29f40028009012a 0x2be40374011800a 0x2417d80070c3e))) (q (q (w 0x33a2009c0110002 0xe2c00780551c3a 0x1fcc6d583cd1ac2 0x2c441d88350f4e) (w 0xbec30f802f01fa 0x44009801514fa 0x40048005000e 0xbec73680188023)) (q (w 0x2400280070c3e 0x160008011038e 0x2600280e3155d 0x85430f85db0681) (w 0xfa008c007012a 0x42009c0e31b02 0x113a00ac00502aa 0x440098015064e))))) (q (q (q (q (w 0x12009c007000a 0x38c22540158042 0x2482009c0050026 0x72a006c8d9001a) (w 0x1a7a00cc0050026 0x1a6c412401d81c6 0x7e11c80f30c36 0x176c36781190b49)) (q (w 0x7c42980150b0e 0x81c4dd81450fe6 0x2c4412882f106a 0x1435883190c36) (w 0x3cc2a080070026 0x56009800503ba 0x17d43528a071035 0x1400a888b01c6))) (q (q (w 0x2401988d8802b 0x342004c015000a 0x2444f888b01c6 0x640028095002a) (w 0x1fcc37180208013 0x150430d86d1106a 0x1c04a80050032 0x49c0f5807a802b)) (q (w 0xac6a9889e803f 0x25400a80e3003e 0x260048007000a 0x150430d872b03b9) (w 0x14003801901ce 0x2c04a80090026 0x176c01a40058026 0x55400040098bc2)))) (q (q (q (w 0x2242009c005014e 0x1ec2d4892101de 0x840ab8b4f0216 0xd200ac0a70002) (w 0x1e1400a88d91c4e 0x8543a48dfb1076 0x1c0538001012a 0x55400ac0050d56)) (q (w 0x6600280a70002 0x6401c80130129 0x6610a826a8027 0x4c00c81550129) (w 0x1aac00380a70002 0x1cbc5f94013800a 0x169417e82b508a6 0x12468383e105d6))) (q (q (w 0x1a346fd8dd718a6 0x187c31f85870bb6 0x1fcc4178a0b1376 0x1d2441b87d9106a) (w 0x6600286ab000e 0x317c21a82950c01 0x14fc0ad807319be 0x3a406486770922)) (q (w 0x1cdc6e788f10382 0x150404b8a0b0d56 0x7e0bd869109aa 0x8e44f80b512f9) (w 0x13b406e80db003e 0xfc2e3808b1b56 0x20bc30f8541002a 0x1f1c41d87570e2a)))))))) (q (q (q (q (w 0x1d2441c87e9106a 0x8435580070026 0x1405380010032 0x15045f980ae802b) (w 0x10bc15184ed0ede 0x9e40218053014a 0x190c1f785cd0486 0x16b424185850c6e)) (q (w 0x31c15c8b190a56 0x130c67e8c870c2e 0xbdc2f08cf305ea 0x641e180150416) (w 0x1db43f987d90fd2 0x20dc41c8a0b0eee 0x1d24417883b106a 0x1c30f80050d56))) (q (q (w 0x295401f40138026 0x4c27485030022 0x1439d80068023 0x542748012802b) (w 0xa6417c40118022 0x1a6c6b44013852a 0x1aac06588350fe6 0x40088239000a)) (q (w 0x2b4a00ac0070c36 0x5443a800d00ee 0x4435585870bb6 0x186c00280a70002) (w 0x29c0008021000e 0x158c498400d800a 0x35a433085730c8a 0x18fc5778bff18a6)))) (q (q (q (w 0x1fcc3ec87e91572 0x240108a0b0f8e 0x20bc41a88371072 0x236430d85390196) (w 0x1aac00688d110a6 0x1c0a3800b012a 0x1405380010022 0xba404686d88013)) (q (w 0x30e40c6818919be 0xf7c1f884910926 0x1c543f987d90b42 0x1d3c66888311416) (w 0x20bc41d8835106e 0x1cdc06584f501de 0x1c30d80050d56 0x2d40e5400d8176))) (q (q (w 0x36ac008800512fa 0x404a800d113e 0x440058009014e 0xb24627400d800a) (w 0x62438788ed032e 0xfc42488493031a 0x1f6410c82070b42 0x33444188a0b0e2a)) (q (w 0x20bc41d88370e9e 0x32c27a80ef0176 0x2364445861b012a 0x3401f88d110a6) (w 0x1400380090d56 0x13 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1572928),(1,15368462389),(2,1867902),(3,1867876),(4,15302557736),(5,1482796),(7,6678451021395375169564),(8,1867821),(9,2170381249277916431331445308440580),(11,729666712316706881),(13,12544200349672429297683),(14,15570837630),(16,12953264230),(17,7896161310240097861661),(23,14228652116),(29,8449433037409784758374),(30,8560262139884219170985),(31,12148080680),(32,1031433179272347750),(37,945892580172179116144431136799),(38,125907236061286),(39,64078676736210898069782552),(45,5704785945),(52,14227611673),(54,1053963273715228882),(55,12147179548),(61,1523770),(66,125906229174374),(67,84121163178020),(68,106115154387046),(74,1474612),(77,117112149655684),(83,1040449),(88,25502253141),(90,69824827072537),(92,1031441425945133208),(93,974901),(94,69825901404198),(96,963886881375977558),(101,208915397443669),(113,17248559230),(117,549468294953148452),(123,1338767789881998520019520950681604),(126,954868686333870134),(129,571986293090000937),(130,7728172531478509678687962001727513),(134,1026904284970950680),(136,574464024557979365025467572249),(138,121510330736668),(141,426028),(146,1031427131153129620),(157,7084364964907463475228),(158,12550840348),(168,33551491928953644879429638),(170,12953493532),(177,14362927207),(179,454910295165706265),(184,15570886759),(188,1062975418288357420),(202,1022608598485762101105258061909),(212,125908376952995),(229,12952371228),(231,1765446791144415238),(233,38386789370037538864267284),(237,15369789542),(286,810740302977589293),(299,100616656707686),(320,1657381842846064681),(325,129757741613158),(341,1031424932129874068),(352,61146719138589014755664309916912566278),(358,108312969625746),(481,1908838),(508,1459221259950268420),(513,175926222888989),(520,14430036070),(551,25501736989),(557,25502122029),(564,125908511146086),(601,36876222391329612108111897),(616,4501460468129593729065),(628,1744998),(680,13134568224772870971428),(713,15385071003414905454628),(745,130857052069990),(757,963870936511217766),(794,8523538517),(803,1253478),(881,1603338098971156521),(902,571986292150345753),(915,1463728159052103746),(923,761191908432846872),(953,954846687443263509),(955,3547437),(979,3547457),(980,3219781),(994,1657439569220305000),(995,3449173),(1004,3481969),(1012,3514721),(1017,3449189),(1226,1876181),(1283,47834460495901),(1285,3383679),(1317,1876121),(1342,1745065),(1344,4501491969136185868300),(1399,115154870340786686197014617),(1405,35738087776301),(1451,1531272257522515988),(1504,8449581680389763965064),(1520,175926223028265),(1524,25502408733),(1542,1876183),(1548,1531270608053313561),(1554,7896030720147173081237),(1576,1531273906991308820),(1587,50033685340228),(1652,100617461989524),(1668,1720444884832075863),(1740,69825901404196),(1766,1585318751786737689),(1771,69825901404208),(1811,5704687641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478316 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1b2006c0a70001 0x129c00440158136 0x83c04380048033 0x64008800b012a) (w 0x1f14212401f800e 0x13f42e984110c6e 0xf0c2c281951142 0x204c3f986e30aa2)) (q (w 0x164c1f7882f106a 0x43430d84d10196 0x14e400286ab003e 0x440058095041e) (w 0x2540b380070032 0x4400380190016 0x29c0e580008033 0x227a00fc011000a))) (q (q (w 0x12c16040258042 0x2bbc50587d90fd2 0x20dc41c8047058e 0x375c05e861b105e) (w 0x176c355854117d2 0x7c00384e90c7e 0x2c04a80bb014e 0x12013c011000a)) (q (w 0x1c107801f0e1a 0x146cc8006803f 0x2540138029841e 0x13a400380110016) (w 0x3400f8024804f 0x2c04a8009000a 0x160088019004e 0x2c04a80290011)))) (q (q (q (w 0x140038011004e 0x12003c59f000b 0xffc00240098bde 0x461198004801b) (w 0x12003c00707f1 0x2f040024019981a 0x9605c8004803f 0x12013c2ab0009)) (q (w 0x11a40024029809a 0xce0ed80048057 0x1201aca4b0009 0x5e400240378076) (w 0xee4ca80048073 0x12021c1a90009 0xa2c0024045810a 0x1260928004808f))) (q (q (w 0x12020c0410009 0x1aac07540038006 0xe0018094800b 0x136005804b8002) (w 0x4ea018c031000d 0x188c01c400f801e 0x1ac01b40398c1e 0x9c0158c24806f)) (q (w 0xae01b832904ae 0x1a8a01bc1cb0095 0xa60148041082a 0x248418b800503fa) (w 0x12c04a83c309d2 0x1cdc71380948083 0xc5c08140518082 0x14471388911116))))) (q (q (q (q (w 0x7404a80370082 0x12c010804b0786 0x3f457d806e8083 0x10400581550002) (w 0xa2020c64709d2 0x41436440298786 0x227c4be86ab000a 0x1627483c30066)) (q (w 0x1431a8e271141 0x8f416680470c1e 0x17ac01481fd006e 0x22404a80210032) (w 0x1041e1869f01c6 0xa5c07b40058096 0xaf415c8b57005a 0x7f43bb87c700f6))) (q (q (w 0x33a441d8835027a 0x225c42580b1017e 0xe4247804f001e 0x3042f5805b002e) (w 0x55400c8001005e 0x13b419d8647008a 0xfc17b83c30d46 0x2c27480410056)) (q (w 0x1c3444f4005800a 0x74a007c00509d2 0x1dcc0fe800f0a76 0x1427480210052) (w 0x13b434f80e3012a 0x8a007c3c30d46 0x1a7c071800509d2 0x5e00c86470786)))) (q (q (q (w 0x157400380130e4d 0x6c6e684b30922 0x228443c82b91832 0x1ddc3e387e912b2) (w 0x18d4038807300ea 0x2a0441d88351072 0x2c01c86ab089e 0xbdc00b853b0c8e)) (q (w 0xa40fe8011007e 0x38c00580050032 0x3c35184ed0d3e 0x100c00040078786) (w 0x13422d883b0f4e 0x1c002802f0a8a 0x45400a400589d2 0x10c03184410886))) (q (q (w 0x140c012801f007a 0x25f2003c009001a 0x3424006c8a11c4e 0x188c364882f1416) (w 0x640b180070c7e 0x140e580950d56 0xd40aa8009003a 0x3e53e8024800f)) (q (w 0x7450380b5113d 0x64006803b0012 0x2282006c0070076 0x282c684897d0222) (w 0x18fc2278623105e 0x5c400e800f0d56 0x1504006811b0032 0xd40028009000e)))))) (q (q (q (w 0xc000c001000f 0x224a004c00b0007 0x9c02480fd15f6 0x403480090006) (w 0xc46284003800e 0x73c0a887a918ce 0x12145f083d50326 0xa0433080050c82)) (q (w 0x225c001888b0bbe 0x20ec3d382fb1096 0x20dc3ec88350f8e 0xbc00486230162) (w 0x14000803b00d2 0x640604001800e 0x3645ab848f0007 0x2c441a87c70002))) (q (w 0xec01780090c46 0x13bc0014001800e 0x1c01d802f0002 0x6a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h48 h56 h58 h62 h64 h92 h94 h100 h122 h123 h124 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,Z868,(R u100 Z1753 100),Z2722⟩,⟨⟨(R u7 Z306 7),Z3929,(R u7 Z306 7),(R u7 Z306 7)⟩,Z999,(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z472,Z4019,Z472,Z472⟩,(R u56 Z1200 56),(R u124 Z2259 124),Z3321⟩,⟨⟨Z652,Z4135,Z652,Z652⟩,(R u94 Z1538 94),(R (R u48 Z2460 48) u64 64),Z3568⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,Z892,(R u100 Z1859 100),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨(R u7 Z336 7),Z3952,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1046 u5 5),(R u121 Z2102 121),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z493,Z4041,Z493,Z493⟩,(R u57 Z1250 57),(R u101 Z2311 101),Z3373⟩,⟨(R u7 Z725 7),Z1568,Z2557,Z3616⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,Z915,(R u101 Z1891 101),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z389 1),Z3974,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u94 Z1117 94),Z2154,(R u121 Z3149 121)⟩,⟨⟨Z540,Z4066,Z540,Z540⟩,(R (R Z1312 u28 28) u58 58),(R u62 (R u48 Z2345 48) 62),Z3433⟩,⟨(R u48 Z771 48),Z1598,Z2606,Z3703⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3906,(R u100 Z182 100),(R u100 Z182 100)⟩,Z964,(R u37 Z1913 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z447,Z3998,Z447,Z447⟩,(R u71 Z1172 71),Z2205,Z3239⟩,⟨⟨Z577,Z4093,Z577,Z577⟩,(R (R Z1389 u92 92) u123 123),Z2420,Z3495⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1672 1) 37),(R u56 Z2660 56),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R u1 Z17 1),(R u1 Z17 1)⟩,Z875,Z1763,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z319 71),Z3939,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1019,(R u100 Z2050 100),(R u121 Z2944 121)⟩,⟨⟨Z478,Z4024,Z478,Z478⟩,Z1209,(R u124 (R u100 Z2269 100) 124),Z3325⟩,⟨⟨Z685,Z4146,Z685,Z685⟩,(R (R u94 Z1550 94) u126 126),(R u57 Z2493 57),Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,Z899,(R u100 Z1867 100),Z2772⟩,⟨⟨(R u7 Z340 7),Z3960,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1067,Z2126,Z3105⟩,⟨⟨Z500,Z4049,Z500,Z500⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3384⟩,⟨(R u71 Z742 71),Z1574,(R Z2565 u58 58),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3886,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z924,(R u101 Z1898 101),Z2832⟩,⟨⟨(R u1 Z398 1),Z3981,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),(R Z2167 u122 122),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z547,Z4071,Z547,Z547⟩,(R u94 Z1331 94),Z2362,Z3439⟩,⟨Z775,Z1614,Z2617,Z3712⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3910,(R u100 Z186 100),(R u100 Z186 100)⟩,Z971,(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨Z453,Z4002,Z453,Z453⟩,Z1184,(R Z2221 u123 123),Z3247⟩,⟨⟨(R Z597 u92 92),Z4114,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1447,(R Z2432 u112 112),Z3510⟩,⟨(R u1 Z830 1),(R u101 (R u65 Z1698 65) 101),(R u124 (R u100 Z2681 100) 124),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,Z880,(R u100 Z1799 100),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z327 71),Z3943,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,(R u57 Z2070 57),(R u57 Z3012 57)⟩,⟨⟨Z482,Z4029,Z482,Z482⟩,Z1225,(R u37 Z2285 37),Z3335⟩,⟨(R u7 Z710 7),Z1556,(R u121 Z2516 121),Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,Z904,(R u37 Z1873 37),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R u7 Z344 7),Z3964,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1075 u69 69),(R Z2142 u58 58),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,(R u121 Z1274 121),(R u62 (R u48 Z2332 48) 62),Z3390⟩,⟨(R u71 Z751 71),Z1580,Z2583,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3898,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,Z1905,(R Z2856 u120 120)⟩,⟨⟨(R u65 Z424 65),Z3985,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1145 7),Z2183,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R Z567 u28 28),Z4082,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1359,(R (R Z2381 u112 112) u126 126),Z3449⟩,⟨Z785,(R (R Z1630 u30 30) u64 64),(R Z2642 u123 123),Z3718⟩⟩,⟨⟨⟨Z261,Z3919,Z261,Z261⟩,Z982,Z1958,(R u57 Z2923 57)⟩,⟨⟨Z457,Z4007,Z457,Z457⟩,(R u56 Z1191 56),Z2227,(R Z3260 u123 123)⟩,⟨⟨Z609,Z4120,Z609,Z609⟩,Z1499,(R u48 Z2440 48),Z3524⟩,⟨(R u65 Z847 65),Z1729,(R u124 Z2688 124),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,(R u100 Z1848 100),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z332 71),Z3947,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1030,Z2086,(R Z3024 u60 60)⟩,⟨⟨Z486,Z4036,Z486,Z486⟩,(R u57 Z1242 57),Z2299,Z3352⟩,⟨(R u7 Z719 7),Z1560,(R u121 Z2529 121),Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,(R u37 Z1883 37),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z367 71),Z3969,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1098 u30 30),Z2147,(R u57 Z3124 57)⟩,⟨⟨Z529,Z4059,Z529,Z529⟩,(R u121 Z1280 121),(R u62 (R u48 Z2341 48) 62),Z3424⟩,⟨Z764,Z1586,(R Z2592 u122 122),Z3663⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3902,(R Z163 u36 36),(R Z163 u36 36)⟩,Z954,(R u37 Z1909 37),(R u56 Z2869 56)⟩,⟨⟨Z440,Z3990,Z440,Z440⟩,(R u71 Z1163 71),Z2193,(R Z3233 u64 64)⟩,⟨⟨(R Z571 u28 28),Z4087,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1364 u28 28),(R u48 Z2388 48),Z3467⟩,⟨Z801,Z1641,Z2647,Z3733⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3923,(R Z270 u5 5),(R Z270 u5 5)⟩,Z993,(R u37 (R u7 Z1974 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z462,Z4012,Z462,Z462⟩,Z1196,(R u124 Z2252 124),(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨⟨Z631,Z4130,Z631,Z631⟩,(R u94 Z1531 94),(R u48 Z2453 48),Z3545⟩,⟨(R u65 Z856 65),(R Z1735 u36 36),(R u37 Z2703 37),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3791,(R u1 Z6 1),(R u1 Z6 1)⟩,Z869,(R u100 Z1754 100),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z315 7),Z3930,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1000,Z2011,(R u121 Z2941 121)⟩,⟨⟨Z473,Z4020,Z473,Z473⟩,(R u56 Z1201 56),(R u124 (R u100 Z2263 100) 124),Z3322⟩,⟨⟨(R Z675 u30 30),Z4139,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u94 Z1540 94),(R (R u48 Z2461 48) u64 64),Z3569⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,Z894,(R u100 Z1860 100),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨(R u7 Z337 7),Z3954,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1049 u5 5),(R u121 Z2106 121),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z496,Z4042,Z496,Z496⟩,(R u57 Z1251 57),(R u101 Z2313 101),Z3375⟩,⟨Z728,Z1569,Z2560,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,(R u101 Z1892 101),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z392 1),Z3975,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1125,Z2158,(R Z3155 u126 126)⟩,⟨⟨Z541,Z4068,Z541,Z541⟩,(R (R Z1313 u30 30) u58 58),(R u62 Z2346 62),Z3434⟩,⟨Z772,Z1600,Z2613,Z3707⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3907,(R u100 Z183 100),(R u100 Z183 100)⟩,Z966,(R u37 Z1915 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z450,Z3999,Z450,Z450⟩,(R u71 Z1174 71),(R Z2217 u123 123),Z3241⟩,⟨⟨(R Z593 u92 92),Z4094,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1390 u92 92) u123 123),Z2424,Z3501⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1677 1) 37),(R u124 Z2675 124),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z877,Z1765,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z320 71),Z3940,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1020 u92 92),(R (R Z2061 u112 112) u120 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z479,Z4025,Z479,Z479⟩,Z1213,Z2276,Z3327⟩,⟨⟨(R u94 Z694 94),Z4153,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1553,(R u57 Z2497 57),Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,Z901,(R u100 Z1868 100),(R u62 Z2773 62)⟩,⟨⟨(R u7 Z341 7),Z3961,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1070 u69 69),(R Z2138 u58 58),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z503,Z4050,Z503,Z503⟩,(R u121 Z1268 121),Z2325,Z3385⟩,⟨(R u71 Z746 71),Z1577,(R Z2566 u58 58),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3895,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z926,(R u101 Z1899 101),Z2843⟩,⟨⟨(R u1 Z405 1),Z3982,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1139 7),(R Z2168 u122 122),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z548,Z4073,Z548,Z548⟩,(R (R Z1338 u92 92) u122 122),Z2373,Z3443⟩,⟨(R u48 Z776 48),(R (R Z1627 u28 28) u30 30),Z2618,Z3713⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3913,(R u100 Z187 100),(R u100 Z187 100)⟩,Z974,(R u101 Z1936 101),(R u57 Z2920 57)⟩,⟨⟨Z454,Z4003,Z454,Z454⟩,(R u56 Z1186 56),(R Z2222 u123 123),Z3251⟩,⟨⟨(R Z598 u92 92),Z4115,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1469 u30 30),(R u48 Z2436 48),Z3512⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1703 65) 101),(R u124 Z2682 124),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,Z881,Z1817,(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨(R u71 Z328 71),Z3944,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1025,(R u57 Z2074 57),(R u57 Z3013 57)⟩,⟨⟨Z483,Z4033,Z483,Z483⟩,(R Z1232 u120 120),(R u37 Z2287 37),Z3337⟩,⟨(R u7 Z713 7),Z1557,(R u121 Z2519 121),Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,Z905,(R u37 Z1874 37),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z360,Z3965,Z360,Z360⟩,Z1076,(R Z2143 u58 58),(R u57 Z3116 57)⟩,⟨⟨Z523,Z4055,Z523,Z523⟩,(R u121 Z1276 121),(R u62 Z2335 62),Z3397⟩,⟨Z758,Z1583,(R Z2588 u122 122),Z3645⟩⟩,⟨⟨⟨Z141,Z3899,Z141,Z141⟩,Z948,(R u37 Z1906 37),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z427 65),Z3986,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1146 7),Z2189,Z3211⟩,⟨⟨Z568,Z4084,Z568,Z568⟩,Z1360,Z2382,Z3452⟩,⟨Z790,(R (R Z1631 u28 28) u64 64),(R Z2644 u123 123),Z3719⟩⟩,⟨⟨⟨Z264,Z3920,Z264,Z264⟩,Z986,(R u37 (R u7 Z1962 7) 37),(R u57 Z2924 57)⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,Z1193,(R u48 Z2230 48),(R Z3262 u123 123)⟩,⟨⟨(R Z621 u5 5),Z4121,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1527 94),(R u48 Z2444 48),Z3525⟩,⟨(R u65 Z849 65),Z1730,(R u100 Z2689 100),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,Z885,(R u100 Z1853 100),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3949,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1032,(R u121 Z2093 121),(R u124 Z3095 124)⟩,⟨⟨Z487,Z4037,Z487,Z487⟩,(R u57 Z1244 57),(R u101 Z2304 101),Z3353⟩,⟨(R u7 Z720 7),Z1562,(R u121 Z2532 121),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,Z910,(R u37 (R Z1888 u5 5) 37),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z368 71),Z3970,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1100 u30 30),Z2148,(R u121 Z3142 121)⟩,⟨⟨Z531,Z4060,Z531,Z531⟩,Z1288,(R u48 Z2342 48),Z3425⟩,⟨(R u48 Z765 48),Z1590,(R Z2593 u122 122),Z3665⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3903,(R Z164 u36 36),(R Z164 u36 36)⟩,Z956,(R u37 Z1910 37),(R u56 Z2871 56)⟩,⟨⟨Z443,Z3991,Z443,Z443⟩,(R u71 Z1165 71),Z2194,(R Z3234 u64 64)⟩,⟨⟨(R Z572 u28 28),Z4088,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1365 u28 28),(R u48 Z2389 48),Z3488⟩,⟨(R Z808 u112 112),(R u94 Z1647 94),(R u56 Z2648 56),Z3739⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3924,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z994 u28 28),(R u101 (R u71 Z1988 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z467,Z4016,Z467,Z467⟩,(R u56 Z1197 56),Z2253,Z3317⟩,⟨⟨(R Z647 u69 69),Z4131,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1532 94),(R (R u48 Z2456 48) u64 64),Z3563⟩,⟨Z859,(R u100 Z1749 100),(R u37 Z2710 37),Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,(R u1 Z7 1),(R u1 Z7 1)⟩,Z871,Z1755,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z316 7),Z3937,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1017 u92 92),(R u56 (R u48 Z2025 48) 56),(R u121 Z2942 121)⟩,⟨⟨Z476,Z4021,Z476,Z476⟩,(R u56 Z1202 56),(R u100 Z2264 100),Z3323⟩,⟨⟨(R Z677 u30 30),Z4141,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u94 Z1543 94),Z2488,Z3570⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3853,(R u1 Z37 1),(R u1 Z37 1)⟩,Z895,(R u100 Z1865 100),(R u62 Z2770 62)⟩,⟨⟨(R u7 Z338 7),Z3955,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1050,Z2112,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z497,Z4044,Z497,Z497⟩,(R u57 Z1253 57),(R u101 Z2316 101),Z3380⟩,⟨(R u71 Z736 71),Z1571,(R Z2562 u58 58),Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,(R u101 Z1895 101),Z2817⟩,⟨⟨(R u1 Z395 1),Z3979,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1132 7),(R Z2164 u122 122),(R u62 Z3166 62)⟩,⟨⟨Z545,Z4069,Z545,Z545⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u62 Z2348 62),Z3436⟩,⟨(R u48 Z773 48),Z1603,Z2615,Z3708⟩⟩,⟨⟨⟨Z184,Z3908,Z184,Z184⟩,Z969,(R u101 Z1932 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z451,Z4000,Z451,Z451⟩,(R u71 Z1175 71),(R Z2219 u123 123),Z3245⟩,⟨⟨(R Z595 u92 92),Z4101,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1391 u92 92) u123 123),Z2427,Z3508⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1678 1) 37),(R u100 Z2676 100),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,Z878,(R Z1787 u36 36),Z2748⟩,⟨⟨(R u71 Z321 71),Z3941,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1021 u92 92),Z2064,(R u57 Z3010 57)⟩,⟨⟨Z480,Z4026,Z480,Z480⟩,Z1219,(R u37 Z2278 37),Z3328⟩,⟨⟨Z700,Z4157,Z700,Z700⟩,Z1554,(R u57 Z2499 57),Z3577⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,Z902,(R u100 Z1869 100),Z2786⟩,⟨⟨(R u7 Z342 7),Z3962,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1072 u69 69),(R Z2140 u58 58),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,(R u121 Z1270 121),Z2329,Z3386⟩,⟨(R u71 Z748 71),Z1578,(R Z2567 u58 58),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,(R u101 Z1901 101),Z2850⟩,⟨⟨(R u65 Z415 65),Z3983,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1141 7),(R Z2169 u122 122),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z550,Z4074,Z550,Z550⟩,Z1341,(R (R Z2378 u112 112) u126 126),Z3445⟩,⟨(R u48 Z777 48),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2619,Z3715⟩⟩,⟨⟨⟨Z188,Z3914,Z188,Z188⟩,Z977,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z455,Z4004,Z455,Z455⟩,Z1187,Z2223,(R Z3258 u123 123)⟩,⟨⟨Z602,Z4116,Z602,Z602⟩,(R Z1470 u30 30),(R u48 Z2437 48),Z3515⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1704 65) 101),(R u100 Z2683 100),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,(R u100 Z1846 100),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z330 71),Z3945,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1027,(R u57 Z2076 57),(R u57 Z3014 57)⟩,⟨⟨Z484,Z4034,Z484,Z484⟩,Z1235,(R u37 Z2291 37),Z3339⟩,⟨(R u7 Z714 7),Z1558,(R u121 Z2523 121),Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,(R u37 Z1879 37),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u71 Z365 71),Z3966,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1077,Z2144,(R u57 Z3117 57)⟩,⟨⟨Z525,Z4056,Z525,Z525⟩,(R u121 Z1277 121),(R u62 Z2339 62),Z3415⟩,⟨Z759,Z1584,(R Z2589 u122 122),Z3651⟩⟩,⟨⟨⟨Z155,Z3900,Z155,Z155⟩,Z950,(R u37 Z1907 37),(R u56 Z2863 56)⟩,⟨⟨(R u65 Z428 65),Z3988,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1148 7),Z2191,Z3231⟩,⟨⟨(R Z569 u28 28),Z4085,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1362 u28 28),(R u48 Z2383 48),Z3456⟩,⟨Z795,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2645 u123 123),Z3722⟩⟩,⟨⟨⟨Z267,Z3921,Z267,Z267⟩,(R Z991 u28 28),(R u37 (R u7 Z1971 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z460,Z4009,Z460,Z460⟩,Z1194,(R u48 Z2236 48),(R Z3263 u123 123)⟩,⟨⟨(R Z625 u5 5),Z4122,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 Z1528 94),(R u48 Z2446 48),Z3531⟩,⟨(R u65 Z851 65),Z1732,(R u124 (R u100 Z2693 100) 124),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,Z887,(R u100 Z1854 100),(R u56 Z2765 56)⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,Z1038,(R u121 Z2096 121),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z488,Z4039,Z488,Z488⟩,(R u57 Z1245 57),(R u101 Z2307 101),Z3357⟩,⟨(R u7 Z722 7),Z1563,Z2537,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,Z911,(R u101 Z1889 101),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z370 71),Z3971,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1102 u30 30),Z2150,(R u121 Z3143 121)⟩,⟨⟨Z535,Z4064,Z535,Z535⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u62 (R u48 Z2343 48) 62),Z3427⟩,⟨(R u48 Z768 48),Z1592,Z2594,Z3666⟩⟩,⟨⟨⟨Z179,Z3904,Z179,Z179⟩,Z958,(R u37 Z1911 37),(R u56 Z2875 56)⟩,⟨⟨Z444,Z3993,Z444,Z444⟩,(R u71 Z1167 71),Z2195,(R Z3235 u64 64)⟩,⟨⟨Z574,Z4091,Z574,Z574⟩,(R Z1366 u28 28),(R u48 Z2392 48),Z3489⟩,⟨Z811,(R u94 Z1648 94),Z2651,Z3754⟩⟩,⟨⟨⟨Z288,Z3927,Z288,Z288⟩,(R Z995 u28 28),(R u101 (R u71 Z1997 71) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z469,Z4017,Z469,Z469⟩,(R u56 Z1198 56),(R u124 (R u100 Z2257 100) 124),Z3318⟩,⟨⟨(R Z649 u69 69),Z4132,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1534 94),(R (R u48 Z2458 48) u64 64),Z3564⟩,⟨Z864,(R u100 Z1750 100),(R u37 Z2712 37),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,Z873,Z1758,(R u101 Z2740 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3938,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1018 u92 92),(R u56 (R u48 Z2031 48) 56),(R u121 Z2943 121)⟩,⟨⟨Z477,Z4023,Z477,Z477⟩,Z1203,(R u124 Z2265 124),Z3324⟩,⟨⟨(R Z678 u30 30),Z4142,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R u94 Z1549 94) u126 126),(R u57 Z2490 57),Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,(R u100 Z1866 100),(R u62 Z2771 62)⟩,⟨⟨(R u7 Z339 7),Z3959,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1056,Z2117,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z499,Z4045,Z499,Z499⟩,(R u57 Z1254 57),(R u101 Z2317 101),Z3382⟩,⟨(R u71 Z739 71),Z1572,(R Z2563 u58 58),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3885,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,(R u101 Z1896 101),Z2824⟩,⟨⟨(R u1 Z396 1),Z3980,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1135 7),(R Z2166 u122 122),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z546,Z4070,Z546,Z546⟩,(R u94 Z1319 94),(R u62 Z2349 62),Z3437⟩,⟨(R u48 Z774 48),Z1606,Z2616,Z3710⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3909,(R u100 Z185 100),(R u100 Z185 100)⟩,Z970,(R u101 Z1933 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z452,Z4001,Z452,Z452⟩,Z1182,(R Z2220 u123 123),Z3246⟩,⟨⟨(R Z596 u92 92),Z4102,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1392 u92 92) u123 123),(R Z2430 u112 112),Z3509⟩,⟨(R u1 Z827 1),(R u101 (R u65 Z1692 65) 101),Z2677,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z879,(R Z1788 u36 36),Z2753⟩,⟨⟨(R u71 Z322 71),Z3942,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1022 u92 92),(R u57 Z2067 57),(R u57 Z3011 57)⟩,⟨⟨Z481,Z4028,Z481,Z481⟩,Z1220,(R u37 Z2284 37),Z3333⟩,⟨⟨(R u7 Z707 7),Z4161,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1555,(R u57 Z2503 57),Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,Z903,(R u100 Z1870 100),Z2798⟩,⟨⟨(R u7 Z343 7),Z3963,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1073 u69 69),(R Z2141 u58 58),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z519,Z4052,Z519,Z519⟩,(R u121 Z1271 121),(R u48 Z2330 48),Z3388⟩,⟨(R u71 Z749 71),Z1579,Z2577,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z938,(R u101 (R Z1904 u69 69) 101),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z418 65),Z3984,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1143 7),Z2170,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨Z559,Z4078,Z559,Z559⟩,Z1358,(R (R Z2379 u112 112) u126 126),Z3446⟩,⟨(R u48 Z778 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2641 u123 123),Z3716⟩⟩,⟨⟨⟨Z247,Z3918,Z247,Z247⟩,Z980,Z1957,(R u57 Z2922 57)⟩,⟨⟨Z456,Z4006,Z456,Z456⟩,(R u56 Z1189 56),(R u48 Z2224 48),(R Z3259 u123 123)⟩,⟨⟨Z605,Z4117,Z605,Z605⟩,(R Z1472 u30 30),(R u48 Z2439 48),Z3519⟩,⟨(R u65 Z845 65),Z1712,(R u124 (R u100 Z2687 100) 124),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,(R u100 Z1847 100),Z2760⟩,⟨⟨(R u71 Z331 71),Z3946,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1028,(R u57 Z2080 57),(R u57 Z3015 57)⟩,⟨⟨Z485,Z4035,Z485,Z485⟩,(R u57 Z1239 57),(R u37 Z2294 37),Z3351⟩,⟨(R u7 Z716 7),Z1559,(R u121 Z2525 121),Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,(R u37 Z1880 37),Z2806⟩,⟨⟨(R u71 Z366 71),Z3967,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1097 u30 30),Z2145,(R u57 Z3118 57)⟩,⟨⟨Z526,Z4057,Z526,Z526⟩,(R u121 Z1279 121),(R u48 Z2340 48),Z3417⟩,⟨Z761,Z1585,(R Z2591 u122 122),Z3661⟩⟩,⟨⟨⟨Z158,Z3901,Z158,Z158⟩,Z952,(R u37 Z1908 37),(R u56 Z2865 56)⟩,⟨⟨Z436,Z3989,Z436,Z436⟩,(R u7 Z1149 7),Z2192,(R Z3232 u64 64)⟩,⟨⟨(R Z570 u28 28),Z4086,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1363 u28 28),(R u48 Z2385 48),Z3458⟩,⟨Z796,(R u94 Z1636 94),(R Z2646 u123 123),Z3724⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3922,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z992 u28 28),(R u37 (R u7 Z1973 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z461,Z4011,Z461,Z461⟩,(R u56 Z1195 56),(R u100 Z2251 100),(R u124 Z3297 124)⟩,⟨⟨Z629,Z4123,Z629,Z629⟩,(R u94 Z1529 94),(R u48 Z2450 48),Z3534⟩,⟨(R u65 Z853 65),(R Z1734 u36 36),Z2700,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,(R u100 Z1858 100),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z335 7),Z3951,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1041,(R u121 Z2100 121),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z491,Z4040,Z491,Z491⟩,(R u57 Z1248 57),(R u101 Z2310 101),Z3372⟩,⟨(R u7 Z723 7),Z1566,Z2541,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,Z913,(R u101 Z1890 101),(R u56 Z2811 56)⟩,⟨⟨Z387,Z3972,Z387,Z387⟩,(R u94 Z1104 94),Z2152,(R u121 Z3144 121)⟩,⟨⟨Z538,Z4065,Z538,Z538⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u48 Z2344 48),Z3432⟩,⟨Z770,Z1597,Z2597,Z3670⟩⟩,⟨⟨⟨Z181,Z3905,Z181,Z181⟩,Z961,(R u37 Z1912 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z446,Z3994,Z446,Z446⟩,(R u71 Z1171 71),Z2200,(R Z3236 u64 64)⟩,⟨⟨Z576,Z4092,Z576,Z576⟩,(R Z1388 u92 92),Z2408,Z3491⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),(R u56 Z2654 56),Z3756⟩⟩,⟨⟨⟨Z289,Z3928,Z289,Z289⟩,(R Z996 u28 28),(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z470,Z4018,Z470,Z470⟩,Z1199,(R u100 Z2258 100),Z3319⟩,⟨⟨(R Z651 u69 69),Z4134,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u94 Z1537 94),(R (R u48 Z2459 48) u64 64),Z3566⟩,⟨Z866,(R u100 Z1752 100),(R u37 Z2719 37),Z3787⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
