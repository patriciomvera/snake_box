import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92369177608216) (lf 57349) (lf 57349)) (lf 30239724216359) (lf 128107132035271) (lf 1657385143260282928)) (node (node (lf 927837191354318982) (lf 16644407340) (lf 927837191354318982) (lf 927837191354318982)) (lf 11142328842871013457958) (lf 5839151127) (lf 141304224751841)) (node (node (lf 10330320810210796666888) (lf 123158724870216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015642742935) (lf 69825498701915) (lf 3195179)) (node (lf 35736342749209) (lf 9298023808194401697948) (lf 1071984270166769830) (lf 3285391))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 8486322024707295297670) (lf 128657491869900) (lf 17181909224)) (node (node (lf 7674638256168252833928) (lf 138550545711156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 6510256153) (lf 3326211)) (node (node (lf 50031738724379) (lf 2031695) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703145) (lf 9371954918371161129118) (lf 3408183)) (node (lf 123705863954585) (lf 140200551866527) (lf 1925227) (lf 3391869))) (node (node (node (lf 79791760533807327459983364) (lf 16644276252) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32438747504683) (lf 909391) (lf 1711436586065690716)) (node (node (lf 46732801187861) (lf 105565599039546) (lf 46732801187861) (lf 46732801187861)) (lf 864788446912512144) (lf 68725718605909) (lf 3293455)) (node (node (lf 86322065875085) (lf 16644751446) (lf 86322065875085) (lf 86322065875085)) (lf 1414197357163462698) (lf 1153045214564941984) (lf 3342661)) (node (lf 8265006124671490523280) (lf 141300197744801) (lf 7315497005) (lf 11274616839))) (node (node (node (lf 95118293082253) (lf 126455112319016) (lf 95118293082253) (lf 95118293082253)) (lf 11068532859376786292772) (lf 5839167571) (lf 1720444884832141422)) (node (node (lf 47832446984211) (lf 16644571200) (lf 47832446984211) (lf 47832446984211)) (lf 103916265447573) (lf 139103053766869) (lf 3391773)) (node (node (lf 6375596059) (lf 17047683198) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 130307766132901) (lf 3195229)) (node (lf 29140078338053) (lf 125907840344261) (lf 8523735087) (lf 14228185172)))) (node (node (node (node (lf 286739) (lf 102264782405656) (lf 286739) (lf 286739)) (lf 56628540137507) (lf 1044949476249747652) (lf 974931)) (node (node (lf 5435957257) (lf 102266661453876) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 14899929286) (lf 1157564759124213952)) (node (node (lf 88520954929289) (lf 138551887888456) (lf 88520954929289) (lf 88520954929289)) (lf 101167352037526) (lf 69825364418591) (lf 3375405)) (node (lf 35736342732817) (lf 106115691405487) (lf 57731273269289) (lf 3441009))) (node (node (node (lf 1237127) (lf 98966515908636) (lf 1237127) (lf 1237127)) (lf 10920940892388331929636) (lf 14027432133) (lf 140754200363192)) (node (node (lf 1812127763) (lf 12214362166) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 6376104027) (lf 3482023)) (node (node (lf 120409073885339) (lf 17046683727) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 53332690051105) (lf 3359035)) (node (lf 123705863938201) (lf 9371810785588751483038) (lf 13355992209000642732074) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 98967321215016) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 1958095) (lf 141304224653533)) (node (node (lf 117108525703317) (lf 117660227125306) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 68725987057741) (lf 3490067)) (node (node (lf 121506840682645) (lf 126458870415456) (lf 121506840682645) (lf 121506840682645)) (lf 105016045559963) (lf 1892581) (lf 3162443)) (node (lf 2886000675) (lf 7121298999747529801888) (lf 139104127639725) (lf 12080021511))) (node (node (node (lf 385041) (lf 98967589650476) (lf 385041) (lf 385041)) (lf 6936768500368374268044) (lf 102157552558725185994768402) (lf 141304358887647)) (node (node (lf 100615985504407) (lf 14227767363) (lf 100615985504407) (lf 100615985504407)) (lf 101167217803412) (lf 139103322218709) (lf 3522845)) (node (lf 12819112095) (lf 139100906021021) (lf 65428391780391) (lf 3277151)) (node (lf 125905424130211) (lf 125358554316997) (lf 140203773485287) (lf 15033491552)))) (node (node (node (node (lf 872488965) (lf 10201194520) (lf 872488965) (lf 872488965)) (lf 88859811120685952352403462) (lf 876635) (lf 679987)) (node (node (lf 11879456909) (lf 12080242740) (lf 11879456909) (lf 11879456909)) (lf 16040583343) (lf 122060220711062) (lf 3195139)) (node (node (lf 720660063086346376) (lf 14362001487) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107974297) (lf 123710025195679) (lf 3457327)) (node (lf 53328528744465) (lf 106115691372703) (lf 136904835915977) (lf 3359091))) (node (node (node (lf 13745036271621) (lf 109961632350236) (lf 13745036271621) (lf 13745036271621)) (lf 128104447402149) (lf 15906480325) (lf 8389615707)) (node (node (lf 29139004465171) (lf 116560447045686) (lf 29139004465171) (lf 29139004465171)) (lf 97318524526761) (lf 104576584825608357357961242) (lf 3326217)) (node (node (lf 1286173) (lf 15302557780) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 12986944728738600452128) (lf 3350935)) (node (lf 106113677861009) (lf 21475369008) (lf 1958123) (lf 3408255))) (node (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (lf 129204361732267) (lf 5436448785) (lf 140754468831420)) (node (node (lf 116558702772373) (lf 138550948364346) (lf 116558702772373) (lf 116558702772373)) (lf 3959840803) (lf 51132995575837) (lf 3227927)) (node (node (lf 8117414157133615939732) (lf 15436906598) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 1892515) (lf 3293515)) (node (lf 11476983971) (lf 9445602264933327044768) (lf 139104127393965) (lf 12483354682))) (node (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (lf 8707709974640019669132) (lf 12544200348022960848916) (lf 140754602934462)) (node (node (lf 819742003801809030) (lf 15435874371) (lf 819742003801809030) (lf 819742003801809030)) (lf 30239992635415) (lf 139103322218653) (lf 3211559)) (node (lf 14966579355) (lf 106115557073053) (lf 108203214782563847118569510) (lf 3514795)) (node (lf 99517413531813) (lf 127008023060679) (lf 1076488969238724782) (lf 15436144742)))) (node (node (node (node (lf 2483134469) (lf 123155503644696) (lf 2483134469) (lf 2483134469)) (lf 127005875314855) (lf 1925325) (lf 8523800631)) (node (node (lf 14026940553) (lf 123157382692916) (lf 14026940553) (lf 14026940553)) (lf 35737416622121) (lf 6510272585) (lf 3260675)) (node (node (lf 828750302635262088) (lf 1867855) (lf 828750302635262088) (lf 828750302635262088)) (lf 136902151184567) (lf 140202699612375) (lf 3473717)) (node (lf 88521357631641) (lf 105015911309487) (lf 128108474212521) (lf 3449251))) (node (node (node (lf 40134925950981) (lf 117658213859356) (lf 40134925950981) (lf 40134925950981)) (lf 8560081976655523119240) (lf 15906480269) (lf 8523833403)) (node (node (lf 29138736029701) (lf 126456051843126) (lf 29138736029701) (lf 29138736029701)) (lf 97318390276241) (lf 122060556427418) (lf 3162383)) (node (node (lf 10478164982626875817996) (lf 139652204838996) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 9150449853405433495704) (lf 141302345474209) (lf 3473729)) (node (lf 7084274890716363292816) (lf 175926222913568) (lf 8389501035) (lf 10200743943))) (node (node (node (lf 24740957888517) (lf 116559507521576) (lf 24740957888517) (lf 24740957888517)) (lf 1053937981860438178) (lf 123709085556881) (lf 1153060608667254972)) (node (node (lf 17044108140563) (lf 117660629778496) (lf 17044108140563) (lf 17044108140563)) (lf 169328347856916) (lf 105180088500219139439820828) (lf 3244315)) (node (node (lf 2214846491) (lf 16644882534) (lf 2214846491) (lf 2214846491)) (lf 106115557187757) (lf 15638241477) (lf 3424597)) (node (lf 29139809902627) (lf 680003) (lf 1957999) (lf 13422878792))) (node (node (node (lf 1433735) (lf 117659287601196) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 14295793812) (lf 141304359002337)) (node (node (lf 1677910037) (lf 13422420040) (lf 1677910037) (lf 1677910037)) (lf 1396180759362289686) (lf 139103053652125) (lf 3408169)) (node (lf 1318945) (lf 139100905971885) (lf 128108608413863) (lf 3424615)) (node (lf 1026915284316102818) (lf 1646665) (lf 7449944113) (lf 16912539772))))) (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 128106595147913) (lf 1657385142991847472)) (node (node (lf 1187857) (lf 138550008840236) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 6376054807) (lf 141304224751809)) (node (node (lf 88520954929301) (lf 15302459464) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552431766) (lf 69825498701911) (lf 3244331)) (node (lf 53330676293663) (lf 9298023808194401632412) (lf 1908841) (lf 3309935))) (node (node (node (lf 319495) (lf 139648178307096) (lf 319495) (lf 319495)) (lf 1384489) (lf 5167947789) (lf 140754200363192)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 5704851481) (lf 3350935)) (node (node (lf 10404368998033204142098) (lf 2031823) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703129) (lf 9371950412022486253726) (lf 3424567)) (node (lf 123708011454623) (lf 140200551833775) (lf 7449976939) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 32438613270563) (lf 1712335) (lf 208915598884972)) (node (node (lf 46732801122309) (lf 109963645616186) (lf 46732801122309) (lf 46732801122309)) (lf 3691421747) (lf 68725718605853) (lf 3326223)) (node (node (lf 121506572230805) (lf 138552827412566) (lf 121506572230805) (lf 121506572230805)) (lf 1414197357163462682) (lf 9445746397716005126304) (lf 3211591)) (node (lf 1335331) (lf 106115557105825) (lf 68726792233005) (lf 11275395112))) (node (node (node (lf 112711552966797) (lf 16644374568) (lf 112711552966797) (lf 112711552966797)) (lf 11068532859376786292748) (lf 6107603027) (lf 1720444884832141406)) (node (node (lf 47832447049751) (lf 138551351017536) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163456660) (lf 121510733455517) (lf 3440925)) (node (node (lf 6375596055) (lf 139654889193596) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 128108474179749) (lf 3277149)) (node (lf 10773096719422698307588) (lf 125908377215173) (lf 69826438324327) (lf 14362001415)))) (node (node (node (node (lf 9518817198302440767492) (lf 105563317338136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540203047) (lf 1044945627757707400) (lf 974899)) (node (node (lf 3288604689) (lf 105565196386356) (lf 3288604689) (lf 3288604689)) (lf 16040452267) (lf 122060220711062) (lf 1157564758855778496)) (node (node (lf 101715094462601) (lf 139651399532616) (lf 101715094462601) (lf 101715094462601)) (lf 855785096552431766) (lf 105784551419033653416149022) (lf 3391789)) (node (lf 53328528777233) (lf 106115691405471) (lf 7047028777) (lf 3457393))) (node (node (node (lf 1368199) (lf 100066027552796) (lf 1368199) (lf 1368199)) (lf 10920940892388331929608) (lf 15906513101) (lf 140754200363192)) (node (node (lf 82814444134824463330082835) (lf 109963377180726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4362477609) (lf 6241869907) (lf 3514795)) (node (node (lf 102265185861787) (lf 17047347326) (lf 102265185861787) (lf 102265185861787)) (lf 136901614280857) (lf 6510338081) (lf 3391803)) (node (lf 106113677893777) (lf 9371810785588483047582) (lf 16040960235) (lf 3539325))) (node (node (node (lf 756688309946753158) (lf 100066832859176) (lf 756688309946753158) (lf 756688309946753158)) (lf 10994736881380318601250) (lf 1712209) (lf 141304224522429)) (node (node (lf 117110136316053) (lf 123157785346106) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 53332555702301) (lf 3178773)) (node (node (lf 121506840682637) (lf 16644833376) (lf 121506840682637) (lf 121506840682637)) (lf 855787295844155546) (lf 1925349) (lf 3195211)) (node (lf 11208532131) (lf 9445602264933595545776) (lf 139104127590605) (lf 12080701492))) (node (node (node (lf 647185) (lf 100067101294636) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 1744981) (lf 141304358756543)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 103366241058964) (lf 123709890928797) (lf 3178785)) (node (lf 14966595743) (lf 106115557138605) (lf 13208400242012188368966) (lf 3318163)) (node (lf 99517413499043) (lf 1630279) (lf 140203773485231) (lf 1867783)))) (node (node (node (node (lf 1409359877) (lf 13892780056) (lf 1409359877) (lf 1409359877)) (lf 96218610196643) (lf 12175328519692063703106) (lf 1666398940255895602)) (node (node (lf 14026940557) (lf 13893009460) (lf 14026940557) (lf 14026940557)) (lf 8781505959783715651750) (lf 6510272597) (lf 3219847)) (node (node (lf 828750302635278484) (lf 14362992726) (lf 828750302635278484) (lf 828750302635278484)) (lf 136901614297269) (lf 140202833862871) (lf 3375413)) (node (lf 53330676293657) (lf 140200686117047) (lf 136904835915945) (lf 3424627))) (node (node (node (lf 22541129293829) (lf 10469629980) (lf 22541129293829) (lf 22541129293829)) (lf 97318121824393) (lf 13758931085) (lf 8389615675)) (node (node (lf 46732801122323) (lf 117659958689846) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 14967087323) (lf 3178765)) (node (node (lf 18143888236557) (lf 126458065109076) (lf 18143888236557) (lf 18143888236557)) (lf 136901614182553) (lf 141302345490653) (lf 3375425)) (node (lf 123705863905425) (lf 21475368992) (lf 16040943787) (lf 3441023))) (node (node (node (lf 15944059559941) (lf 109962437656616) (lf 15944059559941) (lf 15944059559941)) (lf 102815948431523) (lf 6510223433) (lf 140754468700348)) (node (node (lf 116560313385109) (lf 109964048269376) (lf 116560313385109) (lf 116560313385109)) (lf 1482805) (lf 68725718556701) (lf 3277079)) (node (node (lf 8117414157133615939724) (lf 2031844) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103366643761306) (lf 1925283) (lf 3342667)) (node (lf 1368227) (lf 9445602263833815416992) (lf 1135037413930598604) (lf 12886007872))) (node (node (node (lf 1433745) (lf 11543371820) (lf 1433745) (lf 1433745)) (lf 8707709976289488437388) (lf 14765695172) (lf 1153061708313116862)) (node (node (lf 963857191877664902) (lf 2031683) (lf 963857191877664902) (lf 963857191877664902)) (lf 65424633159703) (lf 139103053717709) (lf 3227943)) (node (lf 12819095703) (lf 139101174472877) (lf 16040927463) (lf 3539297)) (node (lf 125905692598437) (lf 963883583378350214) (lf 7449976937) (lf 2031623)))) (node (node (node (node (lf 2483200005) (lf 15302066200) (lf 2483200005) (lf 2483200005)) (lf 100617059360931) (lf 1794255) (lf 7986798679)) (node (node (lf 11879587985) (lf 15302295604) (lf 11879587985) (lf 11879587985)) (lf 3288719401) (lf 6510272537) (lf 3285391)) (node (node (lf 1269787) (lf 1867983) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 140202699612319) (lf 3506485)) (node (lf 106113677910173) (lf 105015911309471) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 123155772080156) (lf 22541666230281) (lf 22541666230281)) (lf 8560118005452542083208) (lf 663631) (lf 8255266875)) (node (node (lf 46732801155093) (lf 16644489270) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 1810525) (lf 3211535)) (node (node (lf 10478164982626875768844) (lf 123159664394326) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1531963) (lf 141302345375905) (lf 3506497)) (node (lf 8265006124671624773784) (lf 106115691421881) (lf 68726792478765) (lf 10201653272))) (node (node (node (lf 42334217805837) (lf 117659019165736) (lf 42334217805837) (lf 42334217805837)) (lf 1053944579064422562) (lf 123709085524113) (lf 2089087)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 1387137825643986964) (lf 123709890978005) (lf 3277083)) (node (node (lf 2214846487) (lf 138553901154406) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 15906676933) (lf 3490133)) (node (lf 29140078338083) (lf 1613893) (lf 8523735147) (lf 1105999))) (node (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 120960574849172) (lf 141304358969569)) (node (node (lf 1677910025) (lf 13893173320) (lf 1677910025) (lf 1677910025)) (lf 11437512780695877238806) (lf 9298167940976811278492) (lf 3424553)) (node (lf 18144022470681) (lf 139100905971869) (lf 16040911047) (lf 3457383)) (node (lf 1026919682631049378) (lf 5436416069) (lf 1657385143260479568) (lf 17046683655))))) (node (node (node (node (node (lf 286725) (lf 98966247473176) (lf 286725) (lf 286725)) (lf 56628540153895) (lf 128107132035269) (lf 1657384043480219696)) (node (node (lf 2214731785) (lf 139649520484396) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 52232641470487) (lf 141304224555201)) (node (node (lf 84122774184073) (lf 126457259802696) (lf 84122774184073) (lf 84122774184073)) (lf 104465954168998) (lf 69825498701855) (lf 3260715)) (node (lf 35736342732825) (lf 9298023808193998979228) (lf 7047274569) (lf 3375473))) (node (node (node (lf 581639) (lf 92369446043676) (lf 581639) (lf 581639)) (lf 26940786663461) (lf 7315628109) (lf 17181909176)) (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 6510157849) (lf 3416479)) (node (node (lf 10404369013426501148690) (lf 16912449615) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136902151184565) (lf 1843297) (lf 3473719)) (node (lf 88521223381137) (lf 140200551833759) (lf 7315742763) (lf 3441021))) (node (node (node (lf 110511187435657) (lf 139648446742556) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 1695943) (lf 208915598884956)) (node (node (lf 83418980732527781374738436) (lf 13893058618) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 68725987057749) (lf 3457297)) (node (node (lf 88521223348365) (lf 139652339056726) (lf 88521223348365) (lf 88521223348365)) (lf 11585104749883086422042) (lf 1153045214564843680) (lf 3260743)) (node (lf 2617548835) (lf 141300197695649) (lf 139104127639781) (lf 11543085063))) (node (node (node (lf 112161729937549) (lf 138549740404776) (lf 112161729937549) (lf 112161729937549)) (lf 11068532859376786243596) (lf 5704933395) (lf 1720444884832075870)) (node (node (lf 84022336846697872777953286) (lf 139650862661696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366442524836) (lf 139103053766813) (lf 3473693)) (node (lf 10805829787) (lf 103916399599773) (lf 1062977070777794724) (lf 3211615)) (node (lf 95119098552483) (lf 125908377247941) (lf 69826438291503) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 10201096216) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 1044949476249747592) (lf 1007699)) (node (node (lf 82209907429036952849055752) (lf 12080144436) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226791) (lf 14899929238) (lf 3162371)) (node (node (lf 101715631349909) (lf 14227767375) (lf 101715631349909) (lf 101715631349909)) (lf 104465886920854) (lf 123710025195735) (lf 3440941)) (node (lf 53330676293661) (lf 140200686117051) (lf 136904835916005) (lf 3482023))) (node (node (node (lf 1630343) (lf 102265050841116) (lf 1630343) (lf 1630343)) (lf 10920940892388331913224) (lf 14027432077) (lf 8523849851)) (node (node (lf 1220629) (lf 12214460470) (lf 1220629) (lf 1220629)) (lf 3288670225) (lf 6241869851) (lf 3547567)) (node (node (lf 119857371906203) (lf 117661971955796) (lf 119857371906203) (lf 119857371906203)) (lf 106115288604825) (lf 53332689952801) (lf 3440955)) (node (lf 123705863938193) (lf 1581121) (lf 1941739) (lf 3359103))) (node (node (node (lf 900803498022609030) (lf 102265856147496) (lf 900803498022609030) (lf 900803498022609030)) (lf 96218878664867) (lf 6510223437) (lf 139104127525053)) (node (node (lf 117110136348821) (lf 15302344762) (lf 117110136348821) (lf 117110136348821)) (lf 3691405347) (lf 68725987057693) (lf 3227925)) (node (node (lf 6936696433977169445004) (lf 138553498501216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 104466222637226) (lf 1876131) (lf 3244363)) (node (lf 11476967587) (lf 9445602264933595545760) (lf 139104127590573) (lf 12214255623))) (node (node (node (lf 9961593105864873607174) (lf 102266124582956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707655931444491223180) (lf 51132995624981) (lf 140754603065566)) (node (node (lf 118209782161559) (lf 15033172035) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163456660) (lf 139103322218701) (lf 3178789)) (node (lf 10671579287) (lf 106115557138589) (lf 13208400242012188368934) (lf 3342687)) (node (lf 125905692565667) (lf 56630687899719) (lf 140203773452463) (lf 1867911)))) (node (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (lf 100616656707747) (lf 1695949) (lf 8523800679)) (node (node (lf 10805715081) (lf 116560312827956) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 5839167561) (lf 3227907)) (node (node (lf 828746454143238280) (lf 15033172047) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288719529) (lf 123710025162911) (lf 3391797)) (node (lf 53330676293649) (lf 140200686117039) (lf 136904835899593) (lf 3539315))) (node (node (node (lf 40133315338245) (lf 13892812828) (lf 40133315338245) (lf 40133315338245)) (lf 6789194545579406164104) (lf 15906611405) (lf 8523833451)) (node (node (lf 29139004497941) (lf 123157516910646) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 14832853147) (lf 3244301)) (node (node (lf 10477894764999764770828) (lf 16644735060) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 7084382990303170461848) (lf 141302345490593) (lf 3408193)) (node (lf 123708011454617) (lf 175926222913568) (lf 1925291) (lf 3473791))) (node (node (node (lf 24740957921293) (lf 11274936360) (lf 24740957921293) (lf 24740957921293)) (lf 102816082649251) (lf 5436416017) (lf 1153060608667254972)) (node (node (lf 116560313417877) (lf 13893107776) (lf 116560313417877) (lf 116560313417877)) (lf 1387137825643986964) (lf 68725718491165) (lf 3424537)) (node (node (lf 8117414157133615890572) (lf 16913301628) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 104466155389082) (lf 128658297356450) (lf 3195219)) (node (lf 1400995) (lf 565315) (lf 1067481769849749676) (lf 1105987))) (node (node (node (lf 1695889) (lf 13892943916) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 120960574849172) (lf 140203706269886)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 1396146124410372118) (lf 121510330736797) (lf 3260711)) (node (lf 14966579351) (lf 139101174472861) (lf 131407277777095) (lf 3359079)) (node (lf 125906229469349) (lf 1035941177416278150) (lf 7449976881) (lf 2031751)))) (node (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 1925327) (lf 7986798647)) (node (node (lf 14027071633) (lf 126455917625396) (lf 14027071633) (lf 14027071633)) (lf 4362477615) (lf 5839069209) (lf 3293443)) (node (node (lf 32437673631771) (lf 15435874383) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297257) (lf 140202699579551) (lf 3522869)) (node (lf 123705863954589) (lf 140200551866551) (lf 1117020816129425608) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 15302098972) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123400) (lf 647239) (lf 8255135803)) (node (node (lf 29139004465157) (lf 138550679928886) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 53332555817045) (lf 3244303)) (node (node (lf 88521223397525) (lf 15302574166) (lf 88521223397525) (lf 88521223397525)) (lf 67623924883483) (lf 1153045214564942032) (lf 3522881)) (node (lf 8265006124671624773776) (lf 106115691421873) (lf 8389501005) (lf 10469212167))) (node (node (node (lf 9887797112474236461060) (lf 123156577386536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1417261) (lf 941365585509941392) (lf 69827243663455)) (node (node (lf 30238650343447) (lf 15302393920) (lf 30238650343447) (lf 30238650343447)) (lf 1387137825643986964) (lf 139103322218715) (lf 3326235)) (node (node (lf 6375612447) (lf 139653412798566) (lf 6375612447) (lf 6375612447)) (lf 139101174472891) (lf 15369543845) (lf 3359067)) (node (lf 29140078370853) (lf 11953832472922519257092) (lf 8523735143) (lf 1695879))) (node (node (node (lf 1695903) (lf 15302230060) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 120960574849172) (lf 141304358969537)) (node (node (lf 2214797333) (lf 116561655005256) (lf 2214797333) (lf 2214797333)) (lf 1396180759362191382) (lf 9298154428528259072156) (lf 3457321)) (node (lf 35736342749213) (lf 139100905906333) (lf 16040911015) (lf 3359083)) (node (lf 1368103) (lf 128106595147973) (lf 1657385143260479536) (lf 17046757502))))) (node (node (node (node (node (lf 548869) (lf 100065759117336) (lf 548869) (lf 548869)) (lf 56628003266595) (lf 128106595131529) (lf 1007735)) (node (node (lf 3288473609) (lf 100067638165556) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 52232641372183) (lf 141303956119745)) (node (node (lf 101715094462613) (lf 16644636744) (lf 101715094462613) (lf 101715094462613)) (lf 104465954168982) (lf 69825364451415) (lf 3309867)) (node (lf 53328528777241) (lf 106115691405495) (lf 7047274537) (lf 3408241))) (node (node (node (lf 1122439) (lf 94568469331996) (lf 1122439) (lf 1122439)) (lf 10920688686960707141640) (lf 7315496973) (lf 16712007864)) (node (node (lf 3422724115) (lf 105565330604086) (lf 3422724115) (lf 3422724115)) (lf 4362477613) (lf 1794139) (lf 3449251)) (node (node (lf 102815008792731) (lf 16913129596) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 6510338141) (lf 3522871)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 7449960491) (lf 3473789))) (node (node (node (lf 110512261177481) (lf 94569274638376) (lf 110512261177481) (lf 110512261177481)) (lf 10994520702001000833058) (lf 1827023) (lf 208915598770268)) (node (node (lf 99516339658901) (lf 116560715481146) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 53332555767837) (lf 3490065)) (node (node (lf 103914654638229) (lf 15302656096) (lf 103914654638229) (lf 103914654638229)) (lf 11585104749883086422042) (lf 1153045214430625952) (lf 3342663)) (node (lf 2885984291) (lf 141300197630113) (lf 130307900350637) (lf 11543830572))) (node (node (node (lf 253969) (lf 139649252048936) (lf 253969) (lf 253969)) (lf 130303739125925) (lf 6107619411) (lf 1720444884563640414)) (node (node (lf 84023517438318590189256710) (lf 13422362691) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366442524820) (lf 123709890928845) (lf 3490077)) (node (lf 10805829783) (lf 139100906021037) (lf 1892455) (lf 3244383)) (node (lf 99517145063587) (lf 125358017413317) (lf 110621361574202983892762670) (lf 15033171975)))) (node (node (node (node (lf 1327238) (lf 109961363914776) (lf 1327238) (lf 1327238)) (lf 88859811084653856798556166) (lf 1044949476249731208) (lf 1007667)) (node (node (lf 10805715085) (lf 109963242962996) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 14430027926) (lf 3187075)) (node (node (lf 101715094446217) (lf 14228774996) (lf 101715094446217) (lf 101715094446217)) (lf 101717107974313) (lf 140202833862875) (lf 3457325)) (node (lf 35736342700049) (lf 106115691372719) (lf 128108608659625) (lf 3539313))) (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (lf 92919941079177) (lf 14832738501) (lf 8389615723)) (node (node (lf 29138736029715) (lf 13893025846) (lf 29138736029715) (lf 29138736029715)) (lf 4362477585) (lf 6376087579) (lf 3383707)) (node (node (lf 119859250970779) (lf 123159530176596) (lf 119859250970779) (lf 119859250970779)) (lf 136902151184553) (lf 6510321697) (lf 3522875)) (node (lf 123708011454621) (lf 175926222913568) (lf 15906726059) (lf 3383707))) (node (node (node (lf 900812294115631238) (lf 105564391079976) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082665643) (lf 53331750395921) (lf 140754468831452)) (node (node (lf 98966516727957) (lf 16644522042) (lf 98966516727957) (lf 98966516727957)) (lf 3691405331) (lf 68725718556749) (lf 3211543)) (node (node (lf 8117288054694580748428) (lf 139653010145376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 104466222637210) (lf 1925351) (lf 3260747)) (node (lf 1351843) (lf 9445602264933595480224) (lf 130307497500845) (lf 12214919222))) (node (node (node (lf 1187975) (lf 105564659515436) (lf 1187975) (lf 1187975)) (lf 8707709976289488486540) (lf 6241820693) (lf 140754603065534)) (node (node (lf 118209782210711) (lf 1867843) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 123709890863261) (lf 3227941)) (node (lf 12819095707) (lf 139101174472885) (lf 13208400238713586106406) (lf 3490145)) (node (lf 125906229436579) (lf 98530627489893313900199942) (lf 1144045712696983758) (lf 15435874311)))) (node (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 100617059377319) (lf 1794253) (lf 8523800663)) (node (node (lf 11879456905) (lf 117659824472116) (lf 11879456905) (lf 11879456905)) (lf 35737416622125) (lf 5839167513) (lf 3252619)) (node (node (lf 828750302635278472) (lf 15034081376) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115288719513) (lf 140202833862815) (lf 3424565)) (node (lf 87046200935750735069642768) (lf 140200686117023) (lf 136904835899561) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 116558702215196) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123428) (lf 14832738445) (lf 8523833435)) (node (node (lf 46731190542357) (lf 15302311990) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 14967070875) (lf 3326221)) (node (node (lf 10478164982626875818004) (lf 138552693194836) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9150449853405433594024) (lf 141302345474257) (lf 3440961)) (node (lf 123708011454609) (lf 175926222913568) (lf 1941613) (lf 3539327))) (node (node (node (lf 42333143965709) (lf 13892911144) (lf 42333143965709) (lf 42333143965709)) (lf 129205167022243) (lf 6510223377) (lf 139104060407996)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 169328347856932) (lf 105181121531399715726983244) (lf 3195163)) (node (node (lf 1302559) (lf 17047519358) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 15906709733) (lf 3391829)) (node (lf 1351717) (lf 581699) (lf 1135037413930401964) (lf 13422362631))) (node (node (node (lf 1302663) (lf 116559775957036) (lf 1302663) (lf 1302663)) (lf 3288719403) (lf 14765695124) (lf 141304359002361)) (node (node (lf 18143619768341) (lf 17046683715) (lf 18143619768341) (lf 18143619768341)) (lf 1396180759362289702) (lf 139103053717661) (lf 3326247)) (node (lf 14966841503) (lf 103915996946589) (lf 131407277777063) (lf 3408231)) (node (lf 125906229502117) (lf 1035945575865442438) (lf 7449944145) (lf 16912449543)))) (node (node (node (node (lf 73735) (lf 16644243480) (lf 73735) (lf 73735)) (lf 8486285992611741450374) (lf 1925339) (lf 7986667575)) (node (node (lf 14027202705) (lf 16644472884) (lf 14027202705) (lf 14027202705)) (lf 35737416605737) (lf 6510256201) (lf 3318163)) (node (node (lf 32437539397651) (lf 15436734566) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297241) (lf 8265145767599913156766) (lf 3359031)) (node (lf 106113677910169) (lf 140200551866543) (lf 1049465172316979368) (lf 3375485))) (node (node (node (lf 40134926082057) (lf 126454307012636) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 778319) (lf 2072701)) (node (node (lf 46731190509573) (lf 139650191573046) (lf 46731190509573) (lf 46731190509573)) (lf 864788446912544912) (lf 68725987057755) (lf 3260687)) (node (node (lf 121506840682651) (lf 126458199326806) (lf 121506840682651) (lf 121506840682651)) (lf 1414162721943142426) (lf 1013431976714698912) (lf 3547567)) (node (lf 8265006124671624741008) (lf 141300197744817) (lf 8389500973) (lf 10470088732))) (node (node (node (lf 9887797121271134789636) (lf 15302197288) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11068262641749675245580) (lf 1008921229322190992) (lf 14093884496544902529118)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 169328347742228) (lf 123709890977949) (lf 3375389)) (node (node (lf 2080595991) (lf 16913465468) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 130307766132933) (lf 3178845)) (node (lf 29139809902597) (lf 117111747322053) (lf 7449927727) (lf 14227767303))) (node (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 1761367) (lf 141304358772929)) (node (node (lf 2214797321) (lf 117661166649416) (lf 2214797321) (lf 2214797321)) (lf 105015777091735) (lf 1826911) (lf 3522857)) (node (lf 53328528793629) (lf 7084401006900703232156) (lf 15503777959) (lf 3211631)) (node (lf 30239321546787) (lf 110514274869385) (lf 13577299093589848621104) (lf 85772107743256))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21241b5870913f50f0e52183c30ebe04ec36f86af0eea15ac2c1823b09ae14ea3afc327065a222a26bc23d09ae222c15b886889af28bc52344698b3618aa1e1c80f1462206a19ec069000a1c045138a248113035c0fe806700d200c4019820d05e20004001846901ce293c0438085006a020c0358015002600440178007000a02241d787350d4a1b8438587150276099416a84ad0b4a289420986930e921d3c378868f0d36083c3af86db024a0cec2b385b704ba0cf41e1880f102a206c400880507c616640fa85648787097409885bf0b6e12ec26b852514460f0c42c8a3910910f0e32c83c29447223c51c88fc867b16dc25d83ad08fe04c426984c7067a203c40d8801100a208440f88190b320ca4240433d867a214c432885d10be21244318a330b2a120219ec659067a28f43c8ca4b0d3f166444d465986660c9c44f433d84760cf429dc88f03ea240a19ec23d0476045c15f807900f601fc0de833d145e0dfc45083f7081a14ec32c44818d0218aa19ec971113502260338069006200cc10682f10002000c23480e705e6021c042806b002a004c0088007000a022416a8a230e261d3c3a886af0d361a7c3c886db0e0e289c092833d0902184a52cc33114a71a0c31543c3878628fe2cc8a488dcb0ccc19688e0878708f408b83c3057e01ec0de43c3856a0f1c1e1819f0dca25a4516c7e1121e0202372c65912a90bb63e9800e8113035c0fe806700d200c4019820d05e20004001846901ce293c23f8089010e021401a80150026005c008802f000a1b942568a250d261bc4107856714a60bb4132870b0d4a1e1c51f8a2d11261f2c4478849113622541fb8a5787c616642054a2d945a160c3024a538066000406b81fd00ce00c4001846901ce00bc00880170026005401a8085010e1b94521c4d3098e290a526c7d1001d290e51f8a4d0e12290c42988d31212240c1b781f505c9290e3848a53145e290c08b4a5394a6045a372c47f02761b8c37286a70d521d64387826514aa0bb62df8a3f05da224c3e5888f1092226c44a83e30b32102c2a483f685db2914384885311a623f4484890306de032c0fa82ec94ab11842384a5391ba06d44a34a4f810e02140198031002a004c008802f149d1c1636d87810e09293e52a86a50e6a0ebc52782d50e2e1a9c371870d14a52956370870b14a704ec2128264949f1704132870f0d521b9409d84bb0996134426a8a4f1042202c40c880514a31a141b78652949f29343848a37125e1d5446b4a318b3228c2526c88b109222641968755836a045a234c06700d2001400186cf0d261b5c3808755144e0494512833d010e021400a8013002211a409d86e50d521c3c2e08264949728bc524c59b12a5291e3138952948b1c245204a43909e06d442e4a2d8e1229044298a2d1205290651b8931145e2162384c323064e213a234c06700d200c4019820d05e20bcc04380150022001c001842509a2099438486af0f22184c2408468947f203c40d881f0b2a28c251ec9031477165c4834a39946628de0658114946b24bc49c867b126928ce195832710c528c6405881b100220141908a2c945f16641938a2d83ea08ea514ca29112928ae289866c945311dc23980cb07c6226a513c4110242092a512c74b0dae01ac033800700060494122841294470b5438b86a70dc61c3409d8265084a12b42d28412841b0014001800101ca08343698a218f021bd250fc9f90761276e2e289da943b16343104a1b8b2e18aa50cc1710259285e21783e6942b003c0e782e49427072c0074a1180da104c35d879d0e95283e20f84fa941b0c14184817301e5282e2758476941313dc3294a07936a0ee24d2c9a50761281639d876f8ee21dba2b1c56308f1280e1958626940326cc3c349ff8bfa197c4fec9f10f0927ee0fb82e493f3276433049f7876e27664ec87ac8ef31e643bc49f589d211da393c6ad0e4d27ce32582e69337266c17449f18f5e1eb24f7c97105c927b63bc87990f6527ae0ea800e93d31dd42b649e782da03c24f2c1290971278e0c283b893c31a9438a82d493bf13dc32b49dd8f661c8e3cc872293b7172c21049d98f5e1cca38ec6ad0e39275e3d7879e93ab134c32249d3836602024e8c7910c25273e1b082ea939b12ec323474780c209ca361c7470d4701b435186c29397077416b49c983a208824e3c7250d521dec2b649c5865618924e1c193076527064bd87a48eb71aac3ad425b858a0b620e6c27304de073412d49bf89b6139c21049bd936a0eca4ddc7a30e6926e60c983b3136f19144dac73513671e8c3d049b1863e18924d7c1eb001d26b6189862293570ca431149a98f5e1dd24d3c61d053e08141d789a585ee268e39989a18f5e1c7a4cfc9030fb226762a6800e933707bc0074999839e15524cbc7990e6d265618986249327262c3704991827604dc02c898f823e04744c6c00b00da1a443ce86ba93171a9439a83ae8d2f002c34ac6970d29262616282d6930f0b0c16c473d8d5a1cf24c2c393073a0dfa3abc7a30ead260e26e84ed084126060388073074d25fe00584130d2a1e5c3a6497d89d2193a27ec41f09f925ee353871692f318cc32146a180161a8c35049778e3e0be24bac7a30e2925ce0d6819d010125c60f3800e92df0ca4313496d839a003a4b5c2050ad925a61f1847292cf22044b2c2a70761) (ReplayFast.packedGroup 6 0x1912033c0d7006a00bc0fd806686431e441f441fb8cb200ac01687cb0fb228bc51b83e880cf1964313899d12a5000601a803100ce203c537803100ce202c536803100ce202c00082b7005e1eec11e8a13047d00060178011002a00c401a808700ce07ec000880283f7202c407880514de0c8452383210f7627bc1b783571042202431985bf04ca07ec3214a4790060adc0f8823e80cf00d403388d30dca01a44704791881a102c1ef845e80cf019c01a8791148e241a535c2c305b5291e01a8a4714bb165c4814a5b8d061892523c0350fb20adc196802f149208fa513c215001d1e4601780d7065a019c15b80830f22166c49187f5001e045c0f2819f046a084c04049bb871602023c8c32d056e08fc11e81e50056003a374c2170dd11d7e141871f82d20202387c7d313391c3610a83088dd30e3c18146e3822e067c35380808d5b1aa438c46a7888611142064693898e0cf609d86e30d4e1c5c3ac82dd0c2211c212fc6ad0dd107ee3d3806b8f1a1c3a033c035133e035c041802f00ce01ac51387c7133a1f1c43a886f065a07ea072c2b5010101ae36f888080cf00bc3af8001000f226c002c7cb133900060028087010a00c40358067002a004c00880070006000416f87130e2e1abc353871f0dc61c3409d826504be12b421285a508260cf43a786930d361b3c36d80e501ce049430f89ba83f7045c0cf8081056a08fc11e81cb03f51d7e3c8875e9477079c17249bb85960bda3c8ca2f005626723afc9530dbf0c9c034c59b0c4d0016002806889af218c519862687d31034205842907d101a6019806910bd0f0e42788630662189a106c46b01a901a60198a5c800b00140338069006200cc10682f103fa035c0438085006a020c00a8013002200bc3af83c314aa135c4dd469f8a92207229dc5130919135e0098015010a021c0338069006200cc10682f114aa07f401a802f09ae223c481853b064e28ec11d44d780260054042808700ce01a40188033041a0bc452a81fd005e1e4401781fd00260054042808700ce01a40188033041a0bc452a84d70dbd14462a4889c878700bc0088013002a020c01880350066021404380d703fa019c034820d05e200143af8a5b005e00440098015010600c401a8033010a035c0fe806700d2083404382f1000a1d7c34f82db0e2e1a9c3718a47005e020c01a80d70a220f0a532c6cf14871e7436b469f8d3e200c4058a6b10091d7e521875f075e097c39a870b8f461c2a521c2d504be290c38b475f8ebe203c405880514de0c843dd8a64948b1fd40074a438f321c323afc75f1486224c3e5888f1136222c2cc8a4494871d7c53988fb0fb2234c29d8a4294e71d7c51787ed0f222992538c4bb08ed29be2cd881e94db0cbc40f4a6b856e07c4190823494d307c41744a678f96003a532c9710475289e2cd88808d3f1d7c34f8a2694c7035408a469f8ebe298c53281f111160adc34f823c94cb08ec11a859b056e2382531c75f10de21a43e3897110ea1f1c521ca4304690016019800514c3297442f4a5f897611ca52ec7c3133929062e6865081131654313400580260054042808700ce01a40188033041a0bc40028a55011207f401a802f1482296e40788031036202c15b81f30b3208e2520c013002a0214043806700d200c4019820d05e2001452a808903fa00d4041802f14820f0a52ac3af05aa292e4ba87348787291c1e18a4b03e607a4527c7c7001d292e43e87ed1493079400743c38786166411d832d11aa235c43783e30aca103c2d685cf08be26fc2394a41800a02240338069006200cc10682f103fa021c0428035002a004c01782db0e2a1c5c35286a70e6a1b8c1d78a41148f234c4818871065a0adc0f982349483035c041802f0a231444520859903e621bc3e38875065a291611e8a43856a02040cf81169483237443e832d056e292411e4511823602140418013002200bc1e18599047208ec19688d50fa621bc15880810a2204ea518c6cf0e131e74380451191aa12ec26984c711c6236c2e685650a960f84210851109710f0e46e887d065a1c22002c089006200cc0fe80d7010e021401a8013002200bc00283c310a6216442f880110920f8c065847887870f0c514c81b14471eec4ce43c394460f0c25d8a29111e23f41938a36945328a41938a4094471d7c5118a2791a614ec384887094471d7c52284d7111621a4384c2b70469001604480310066021c042801300220014423885f100221240fb8709078612ec2698a268e13213c38486f586d60b92002c089006207f40438085006a004c008802f000a1bd44ddc80f1006206c402859903e608ec194881e8deb0f0c26986f5111e242429d8871064e1d161bc82e48deb135c37a889b0b321b7a37ac3270f2208ea1e1c99302750bce4dd86e0800b00140fe80d7010a00cc01a80310026005c008802f148629543ac86a70dc604ea002c08900ce01a40188033041a0bcc0fe80d7010e021401a806b002600440178007000a000c00080e70d9e1b4c349869b0e021bd43a28249041e0fbc2d383c3075e1ccc39a86af0d4a1dd4370856b027612ec2698a311446211c42f8849144f289c4324a319006206c4028821144f0de4512c5cd0cad288e51184d70a75288e2c186df8cb208ea26bc4d7113607cc43444d7945e07c443e43c38786213c423885f1002)) (q (ReplayFast.packedGroup 6 0x9625a1c1e504a609a25a0c62d0cc52cfe03081a502a9103e2cd8049081d1ba618a86e8967b257430e88be9677251430f88be967318cc59bc4cd0c891d4e3a98412966b2c5c599c9a307652cc61af82ea965f1a243124b2d86260c1a595c2c305f52ca64ce89568e3f0c24183828d0e3d2c9e203804c964b166c024840a96470b2c1d78b2193462c5a58fc2c305ad1bf606e80db13191ab635686fc963b1a1c3124b1b8c862c665008604941b08545064b1781be187c17c434b824e0d2a58ac2bb0566020236ac7990da91aee35d806c96270fb42b54b1186661892587c0cd05cd25de0b8812e8d5f1abc30f80df12ed2c3639b872315cd2c2e2c886209613018c13846a98d521bf24cbc99704591bee3cc86fa960f07dc1754b058d02253a581c3b7132f265c37d474d8e9a104a580c18507652bfe076848e95fb0aac1dc4afb81da0c1a57cc3310c492bde2ca862095eb02b40aa4109821208d2579c21506091d3e3b1869b88261a6c3a74af181ae27ba139c06304e52bbe10082f695db08142b74aeb82da04ba4e9c2c5139506860d089d295d303b41844ae78c3a081417b4ae5854e16fc56f4ae38c66186454b864295c3163c11b4adf8c66190c56ec9b507612b6e010802305f5287e307860b143d2b660c98a070c8511f6274847c95af02ec16f4ad5896a04b2569c1b1057a0cb41e846cb80160314346879b0d952b46286848893af275c3944acf907a1efc4ce47ad8f5a1ebc3894acd93421e7a565c551001d2b2641e8ac78a9220fa562c8310e930fc4244428581360a14040468f8d1e1d242094ac38bba140c3324ac1869e12dc33a4abf8c5a190a55ec2c505ba2aee4e0864295731e643d241c18c3217742c3896a837706ec03881c08ccf05c425b85208ccb199c3038664956f18e41a04aab8c16183c33147598f321d62546c61905f10f0e129834c810f183c322403580260204018c12707360d3a009c24f1555000601980310002200401a885310c62a340098015010a021c4c58033000200d442980311002218c52a83c2951b21245198a6f94de189a1f0c33114b50c861f083208dcf17742fd4001800200c4373803515192ad62db865695670fc4248474b8e96104a558c2cb06852abe0668a7e8dcf021c04280310002004c00a8035101e1b9c40f4aad86be0d3a555c39906992aa62db864e8dcf166c4b78aa88d571aac3734aa993162012553c6770ca52a860fa82e8953b0dec1734a9b873e0e840404a898cf228fe2898670947b1abc3948342937713c433c8652933f094c1a946e3819229fa1c4c48f0fc904d61c489ba80cf140c331401185620202000c00101ae021c04280350106004c008802f026a019c0988a9c8427031c173406781ae019c4cf83270dbe1fd44708a3f12a607d411f82b50dc5019e0338a9a826b021c0428035002a004c0178135026228f4109898b111d084e0178035026a04c41098a3c94fb13dc53cc3690ca528f606b8a88842700bc04180d7026a084c51e889e94bb0e7c1a642138b360ccc08a8a790192084c01683e107d1084e19981170332166c3538081001e084c0e7823a826b00d409a8a5c94c70ccc2344a5d920e264e52e8a36826b020c01781350dca035c08b806912461fd4470800f033e020415a8a910b32254a09ac0d7005e04d4420859b066629f4420833314c504d60008087010a004c0088067932604d2000c02f0066035c033803110022a844248001104a031c5198114954300cc0338aa110c52a962788652954300cc033803110022a841988a3d109d2a8e1f1847c954300cc01880671002000441280d7010e021400a8013005e045c0d3898b109d2a7e27887a186f6194a033c031153e019c01a880f1532207a352c6a50f4229c43224a9f805e00d406b800100ce2a761938a9b018e045254dc8310dbe210254cc59b12dd2a3e1ba865280cf000406b8035006200bc0338a8e952f198c54ac9f10f3d2a4e1ca839701012a4611e81cb047d2a3e5448a8d901e202c40f859b065e189a545c48d102d2a263728a8910822a2c4704a898dca2a2446988311517069c08b4a898dca01a2033c03500ce28f444740678062019c51e8804950f208c542c6770c41019e51f80669507094c1354a81873a0c1a53fc4f708ed29f608a80c90c4e2102033c087010a0054009806694f7154c2104a798352045a033c0671316196253bc1e90475019e313898b113d00060008033006a214c0338a6f90c629562ca885e80cf00cc01880011002019c1e14a3986e6194a3a2c54910c1019e0178011002e004c00a8033010a021c06b80010062019c40046e186f21a4e0f582ea89af07ac3a2433d8f461b82033c86300ce216451c88490c4e0c7c42582c314a9019e43180671466212419e869309a62174523886480cf218c03384d71091019e19e869309a621742408864800300d40188067101e29bc01880670002207a53ac69f103529ce0e9800e9307193c2a5898294db10c4217864e93c307c43a240018062019c000896f1009000601880670002021c04280150026189c18e83b9100e1cd416189e0948f1a043104a3d810e021400a8013131528de1998626945f173432740678026005404280670002021c4c5c2df0e2b262c38a43e18d4e102c20683e108bd27be1f8848e80cf00d40338a3f14791e4626981fb8c66) (ReplayFast.packedGroup 6 0x128c165873313422c5c57386810cee2f8c250893b12922ebc4a74be3894224025f0c3ad0c4a188419a8be112b616444844be186f2194a5efc8c7112a205449b8935106e0b2c1bc8b010e66268458b8ae7125a24cc32986810cee24bc49c875501ae2f6e4f78bbd894a23f2528c4af0d29269e4d38bbd14a22f6a5e5cbb5114d294625184a1179623844af889f14a2252a5e5cbcb17ba238c343894c97bb1a0c34088da979718945ea8bca97b72084402880b176a207a5ecc24113192f5e192862497ab189457b88dd064a226a5e9c8c111a22ed44444bd1854618125e7c605179b1bec3c44bcb91a60c944474bbd934e2ef445d88bd100e128c25088ab116a1a045e4caf7116d2ef65de8827105a21043ff882510860a7c16584a309420ec4418883b0e661a044d0862115ce2f1e2c8883e977b2ef4400886510c6128c250885310ba1a045e2caf710bd2ef65de8881110621b440182cb1602128c250873310e221ec4d0868115ce18842c8887e977b0a7c5de88211012207c16583b10e662684573881d176e206424f8493101e205c2c886210cee2ebc4114bbd894612845dc88cf11a2230c465868115ee23325dcc29f030a0ee439b86d50e6627c439489a10942125c251879517722ef44af8941129625641f88bc50a82122c33c80d70eaa25825e2c4ff0a2625845e1c6190c72198a5dec4a1092e2ef44a1894d12b616443108bc18cf62ebc4b14bbd892e2ec416584a1016e2ef417c82f50202181c0ff803700760d0c08f811d16b21a045dfc62115ee16444a84bbd81ae2eec3108681127627bc4a44bbb8b2216544a84bb9920e242448089050d0228744814bb78d02287440d49a7918e225449b8935134e22c25dac36f0d06194a5d7caf10ea9269e43b8859106e205416580d10efa2ebc46b8185134e15444994bb38c320bda5d8c2cb0402090417b860706812ebe1b7832505cd2eb642a885113192d6647689150fce2632593c29d0b7228423a3c3650e8d2af62a3866b0a7d2a3628784b89393079410a8309060a03a41cc808100860ae411a47e9870e0d6418b83c916b22c523f0c2c30f3a0b644ba87208fbb0e741aa47d9858e0b2434b47bf824e0e6c1a847bb873a0d323d7c35905660aec1a5c135069602023d1c4b506a51e7616182f88f330b0c17b47978c662af23cac2cb134d1e4e3f4800e8f1b1fe4007478b8f76003a3c0c7cf001d1df63f0800e8ef71f9400747718f7e003a3b5c7ed001d1d863fe800e8ebb1f0c00747518fb2003a3a5c7dd08411cfe3ed800e8e6300b4007443d805627221fbc44507ed0fce22283f287eb11141fa43d78fba003a012c43d07ae009237bc7310ded1b7639886dc8d6f1cc435b46b18e621ac2209c76b082501b63b5806c80171dac00546998f021a62379c7970de51bbe3cb86ee8da31e5c36846cd8f2e1b32395c79d0e951a463ce86908e231e743b046ff8e7e1bfa360c7990d811b263d1872a81571dc405546bd8ee21af2140c78d050102363c6808c8d8f1e343c546c58f1a1dea2d4c7af0b5112c63d784b08c271e5430946c18f26184a2d4c77d0b5112c63ae84b088271d4420942818e220a02055c6c901550236362808c8d7b1b1c046406d8d8201b234ec6bd00d9002e34e800a8d331a6400546fd80421bf23aac2cb1519179e19887548423008c108420f8046083a1eec3d507b9142e22085e687df10fc2854041803e0102012c02507dd039e01080e688bb009c593428588920a12027c027009d012e013804a809b009c02644438886117222fc44308bd03ce01480f281e300a407849c9850e272210fc02b043d17c622485f0844300ac1104521888e14822f7c4490bdd148e22385228a3f111c28f42598516096256ac14315a9199e223866693cf00a44f34bab8cfe2ea628985408d7f1afc0364b9189a62e425d3c2c9058e077c34b46918d22002a5d2c72b0f461ec25d1c0ad02a11e6e06b848e8e5f1cfc39747298f5e1ca23afc09b0ebd1bb628786708d1b002c0f1868d0f361bb24e8c7af13a12e86059898c973f073c00745c78b9e171c21046958246002c34a86d88e0313fc24446d78f3a1b5c3808123001209225cec0ef060d2e6e18b8306973312cc3384437886a10dc1374b5b86362d6a3bac7af0eea15aa5a6c0ed09152ae6014802b060523164628b4c9493012408c426d949209b238bcab90e2d00d61b28034972f0e341a645098a12141c5084b9587d6123a375c5d90bf51ae603686b90f361baa5c9c1f30ac92e460608b5281d703ac28a848a971f030412d4b8d840a17742b84b8b8c5a19125c4c2050a9221fa35fc7810d7d2e1e1618ae695732ae40fd49e98f5e27a25c2c2db0d5a08a21edc3db015a11c25c1c54910bd2e062a488b896ff1fc40074b7d81da044a5a4c62d16912dee2a4895696f312cc2444b778a92206a12bc25706a50e3e1c8838f01012dd60ee885e96e70b0c4e54b7191fe2dbe289848881cb0af40724b6d944e0c125b5c3a3074a02025b4c45b0a892d9e076811689fb106427e4b65874a2d625b1c029001d284e18383050052284a5b0c549116d2d7e229860496bb15244a44b5b860a085c0408b5981d20c1a5abc94916ab15244a34b5396920b625a8c0d709192d3e2a4893e969b1f440404b4b8a92237a5a4c717157219125a3c0d7168b13fc24642598b66))) (q (q (ReplayFast.packedGroup 6 0x15402c8bdd0686181c3f080db01ba2d625eec11d023e2d665ac87d18fa218825eac83b108a2eac41c4adb962e221443c84a1175621ea150c2cb0c3218e41508a3910ee077454787210f622c5c57387550cc624b449980d709fe27bc47e84a50a8224ba547c97505aa2a3c05a8836854318e430c82cb180e1c4c4f88663087e26843cc81ff0eaa037406d866115b62c5c38c806b0d521ca40bf85db156e0d0c25784a107de1d943b48a430e121afc0918249054200ec02a81dd045a17cc1324bb9844e0b4c1778bee9323089c4c88bb5112a2f545dbc4a3111d264611388d717aa18ee25188d28713128446b42278d06235c0c5c4a117b905fe30c82010bc20bdc4ee86608267202c5da88050d0628e440182cb102a272c3898729134220443dc880d15ce2ec440e8a8f0ffe0304099818b098e05fa0c5c71b0d561c4c394813702760474090805500b61a8c4c88753048618ec1a041338d0628e440181dd0596272c38989a115ce2074099817f976e2062099c71313420b2c39486831472200c5d888110f7220340c5817f0d46193c2db82a30e3201ac389872904c20994122813300b60d0c31e875282c7058c49a881f119e307c0b188cf103e24d44af889f044e22041c48bb910810e265f6873313e21ca44d0873906f6194c1c48961184b19e45f5c4a11295089e0b1895f113e0bbc1d68bea82c7058c11389371042234460fc0bb17cf305412d42278586089c463880917ce307c4368c0718470a7c610c9750e6a0ec260fc2c30ca60df4603882d12ea061460ec7350765089e16182271836305460389cb10ed306e4018c1997da300e39a89751395089e1618227180630546038837016a0b62603c0bb05b1300e113825d058604c41be86530d0219dc6018939180e186431c873313421ca44f887550f322adc1a186630cc2036c06e820103fe169c257870582461c141244c03858602ec16c871312ea268439a83b30326300c4a742278586205411387ff0182305e16c8c1592ea2fd639a8ba385560ec2113c2c306fa194c33b88230c720aac1d887330e6a1ca44ba834305b2046c5d1416382c624dc41088d1044e220c5fa8bb910852fd6098882105962fb439989a115ce256c5fa8c13943a25525fac2cb17da1ccc4d08b1713e230444a6867b12c6186431c875517ea198c06d80dd095e048c1f786dd0ed930462508936844f089c49b4be192b628c62a48954844f089c165882105de28c457384a317c128c64108a3112c612844a685410a26303e24b894294631c8c3d986190c7228c4331894d09fe15025f4c1eb05c9089e12e8821044e2fa4606c9630cf6302e250894c97d30b2c573895b162e250c3aa80d713de2f6e251890895172d14331422790422684399822712c619ec5ff894c844f1c8c3d989a10e661c9435487210d92208449287f70c3218e43308663044e28c6250882082c7058c518837d1516231c5f4880895172f6c40a837d0ca619dc41186390c322a2c39187b30cee208c33085dd14e92a2e1558677104618e430c8681103220443dc82cb04ba2b9c3aa82f7103a035c10081ff15161edc3da873d0e5e1b1c1db8195030601b435f87070da6124c06b881701ce27bc054880f068e162c22982490b4a1812545c67710461a0440c866309fe140c5454bdb86fa2f6c32944d79132135c3c94bdb8cee1a0412e8bdb0e421c944d087230d921aa439987b3180e302c5ff894e9817186431c86610cc6128422086390fce089e15585e10bb60edc0c0818f00da1afc3838769044e125c1f74227859612bc1a3824903fe071c07f8226980f2ffc4974bdb8cee1a0460382cb15ce2c5c340875501ae2f6c2508c0385961d5406b8ae7162e24ec4a489ef17f7128c4804bf38b2223fa5f8c44d14212f6e497892d17b624ca5efc5a70017002c38382489463058c1778a308fa3160c2db85470f8f112c302416382c62f7a1c4cbb105962c5c30c86390eaa2b6c330866301b603745fd416382c62fc4014802d0f8e1f4414f82cb07621ccc4d08b170711058e09888031012201414f82cb06f60ec439989a113e22b9c40e8bb71032194c33b88230c3218e43aa866317ea058c2818501015229960918a6501cd2fc65f886810cee300c5f988951813128444c4c0397ca231a5f9c37b18021ccc39c89a113e22fcc6018c0792723016250894e98070b2c5738b170c3218e43aa8adb05ee198433180d701b603741008bfb10f227bc43f4bfb888218e4098829f17ea046c25781530246014436d8a430d7e1d9401d818f011a115c1f74bf398021ce4363873313420dec5f98bfb110a253c4858657053e114c2c585b70c0930065f6887b17ff064c57e4bfb85961d5458b80d717f62ff625188fe97f7123c5fcc3f517ef15443984bf5853e0ec41a186c90e692fce5de892e97e30eb417787a117df0cd43124bed853e0ec25efc2ef134d28c61d68bdf1462257c44f8beb86722ebe26b8a44946309745d78821101220143ff82cb06f2194c34086771032208c30c863905560ec439989a10e5227c43aa82f706860d043308663040207fc08f811d0b4e09242818a3101cd2ebe5d788d111120de45f4c65317cf1a045f2c4a111952ebe5d7882910860de432986811783128441d4baf85962c0439989a1162e2b9c2518be1175e250c4ad890909422f044a64baf9602) (ReplayFast.packedGroup 6 0x24ca487c90f0841317e3ec874c98bb04c40684c5b83960c124d3c18d076500561148015045512f621d84410c0512c60c083b285330a641d841918322269a231c463097a14042584c4782ba198a5dac441087e197a5d5c3d913a1269e01d82ad08ae1af2426c6390a0a198a099c6390bc2198201bc03710b221944318133188e21343298bab05a60de41bd89a697570eb45f7485790ae1082426c84d10b204cc4258801109e2ed462d8867092e216c5d587c698b718e430c88590596200442480bb05b21f8438980d701be27c4545885a988f1a0442e84a11001102e3da86c50ad5012e20584090132012a510c6390c320b2c1d9873313421ca44f8875505ee2adc1a18c2f0cc6198406d80dd04fe07242578123041e288436d4c0d81761f42099c84d10b220046068133132a2122606c6810f8f128442e413390b2200409986eb8946214a099c0bb0266213c3e3825b0e321b1c38989f110ae1f0c31085830b222184250885d0a8e112c22d8c2f10ce2dac327866f0b6e1baa3e3c681188e2172099c683185100de09980370f8e257a5acc9d907651f1e45e88d1126e2d64189862510421f1c6064c5992aa31562a6878c8f8f1f1c15182ab1106238c1b58c5518551f1e18988210f8e238c613895b18af233c5ed4c5583d61e323e3c7c710412d66410893716b2255457b8bda98a70b146034b59904224dc45080bb11a22d645f388e296b31a1c5ac894c98a3162c5af4037806e2aa2627c4ff1893177430a865e8a5b180c296866493ff161c2ee89fe977b073c5224aa98316254a547c617128128e603d80710581231e4fe85fc9187171432b418b8a9a291201bc133006e231c40a88b10316225416288c31552235c6278895126228e443b82a303ba165447e82a1151e1be2554c8c7155220525dcca4b05ad2aa644a893105562aa443b81dd15ee23f415086a90e720ec2554c65306fa20dc517c0b5030a3122461c6830cee235c49c86fd8556309c26bc93304cb1524498418b918e20544ca83130d061a0433b88d7125e24e40c982ab076e1ccc4f88c2f126603664678bbc806f04cc01b84d681570c641e983cd07222c5201bcbb903161bf401b88dd00d730a445b4037831628bc310858d006e0a54151886f10da21ac43f82c50632301c1e88713072627c403540378c42165401b81dd094621c2035cc2f110900de310858d0b2a160c05d803711860a8437c897505bd00de05d82c5180e2e1438d87190e3a1aa403586c7054208b443888d311f2239c48280370076194c1ba88311552008c162826504c217f402d80ab0ad218f42318612815702ec1628243048209143a687530d2e1a8c232811f01b202aa627c3190c45313646a8420945f062c517865306e623723e8c7d104b5307e0ee887c8dfb313437e8c1f11991bf62ca8c1f0df931360c586209897128c24b88fe98931c5412d4c4784b631160c987d194960eca0c5c7d10315306e1be865697cb306c24747d18d0202ec15587d117c92f2e39989f10cc92f260ee898a8fa3308412d44d789ae04cc3e88bc9179630a44454bcb8fa226545e4cbcb110d1f465dc87d11791310e24b88969883172c2e28c3f9126108261ec5ab0be130ee182830902e603ca3e8c2ab132a0ec439c86c70c9e12843e888989873064c0c2883a97932f2461bc4a3115522be457842089af1a040998bb909ae2f9261ac1cb043d135e0998bb909ae062a60dc0ef0a42122226bcbb909ae306a619c28d043d300631c806689af300426b4c318942252226bc2ab0cee1a0426b8733094227c44a78949185f18e40b14c018d021524250894689af1a0460083b70326226418984d6985b0c4c3134c2b86260b9260dc6811823128445a4bb99012201c5dc8c111836202c614c3190c49306e608881b058a193c2e68c1a984f18e4609c3b113b2058a5d0c19503b2077c5d04c118d0619dc40588230c720aac1d8873313e2058c53a4bb9900e20145dc89948aaf155c3274bdd8896150a5dcc807101219dc411863917712f56249881697a70dec0684bb98d0619dc3408bb910160aac4118819062617742c381630f6a1b1c3018453101e189c2ca881a97731a0440c8313103a233c4e9c49f101d019e30b8066919f164431341638c2a1774330413382c604cc49b88e3104223444af88cf13a6258c5ac894d1756303a5d8c54912b52d66608882093a7302c31c86190596150427f86630f6e1c9c5738c1312b5233e4af88e30f8f1a1c605413382c604cc46088cf118e20243418a3917a621b416180bb03ba0b6c38c86c70d0628e443684a111962aa415186210a8e160c3e346fd8946230a099c16302661bf24c7c49712811bf6470898f1472220440f89210fe623cc151865306de0dd444f884103ba274c38989a10e522ec455486fc95b725644c8c54912a5263e40f893511c21a145f5434780da1afc38386db0492048c1a342d58a02141450842a1807e162c11642278a922562099c16302662644165822717720a84329864f06e60dd42db8adb0fbe23a44868877106e077405a8a8f05aa1c84389872917620a8c37ec2cb016a0b5438c806b0e261ca4132826100aa016412186fd0f3a181c4c7834295b7193c329837506e60b2c603871313422b6c1658c070e2626843948bb103ba2c5c38c86c700d602ec2db82a304ca098412184a117aa)) (q (ReplayFast.packedGroup 6 0x289c1844df78aea19b26fac83906e221e26f9c4ff0912205a6f2cde50c85285e50b84789be300a4015830882db05b43ee42bf846e025c15f4def842e0e8c1824ded82da0c1a6f5c67b0c511d1e15c8746944f00ac5134de98b7e2afa2f2c6150bca19826f3c42b08bd37963198a4c9bc728ec3c94cb9997221da6f0c1e7149d377e1b082e69bbb0d8c1a74ddb91b20a9c43c4dd991ae0a9c43b4dd791be0a9c43f4dd591ba0a9c43e4dd387920a4c6d14dd191ae1a0c49b4dcf8cee188a110ca91044137362df886a9b970ddc1714bd597aa37266e3892f093624b26e3c4a1092e24ea5eac81517aa20626e2c2a7100508fe2cd8049047d09de0ca8341038e09dc4c6416d82da03ca6e1cacd0c8937063ae8dbf843a0c226dec04f022d36ee2bc83f49b7313143224db78926216a6dacc93103236ce251892e812f08dc04b823a9b63107c2d9812d06a536be06080b5102936b63168b36906b20d42104dab89d233124edc92313b535c643581dd10950c2e074830a8987130c6b84da9863603a408b4da78c1634f26d2c0b105b1368e0d5819b0101368631785bb0c85367e5b78d8d0b26166c1fa4d9d8586186431680df162e1f843908723016a26cc3d98abf0c8a2d0433084a9084a168c3a74d9b968236664ec89c2964f0abc2de8b269b2f181c5ca4b1d865e2c726cac20103fe26326acc6870c412e5616c8d590c8915be275896885f726844d482fb0ade035c5ca4d9382c636463da86c50381363e25985209b1b19ec3104d8b898228426c4c67b0c4a0cd46c3c0cd141536163078642820302b408048c782c617744634d839ad21eac3224d81858633ea6b4c2c30e7a1c743938d69076135fe06484749afb27c40b14d7b952a058a6bcc5970c4d35de2c986269aeb069c06481129ae712fc6b8c6310c8935be2648d6d8b7a191a6b5c6450c86109425f874c9ad30bdc11282d68a53186431682c31ad20bdc11282d70e2625ec4f887a50a5135a631687210e4626cc3d985298c8a14a45a04d678f1e1cf41d84d65855608a26b1c58d0c4d358615481950771357e67d85dd0556287a6aec2a31631356e0568a0a9ab302b45384d5785be0b5c05c87d89aab1aec34e86910fb202bc16c4d53863a286a58ccb190c8d35462df86469a2b0c7468a4d4f8d76077c0ec82c90d2135362c385df0c0535262dc8d489a970a745938a111a9318bc3214d478c5a177432f4d458bc2176c5084c8385be2e9c16c46e788a6161437349ed957e191463885b90982320a2b8c5dd0406058c4f685709a871234184828d02ee0ea26a0c0cb03ee0ba269fc48d0cd60c1a69ec2d91a7702b423b4d398f3e1eac4f8873d0e3a31e414c8d3b03be34e416c860b0fb21a7462383b29a770b7c69cc0fd076534de18f86269a6b0ddc1734d33819a11da698c31f061134be4de8abe9a5b032c1744d2b8bba32ea694c67d0c49349e10e830c9a4b174432b4d239a1e270a690c3f11a3f123c244817501e1347627084769a370fac2b54bf188ae2fc268cc3790ca1345e19486249a2b164c31147418b3618821eec3dd0d421d02689c4530b16180a688c18d01820ee4687ca4b05b1343627086529a1710d43294d09865e189215ec1ab057a0f4a5c2c2051709341e5258c069a0b0a442f84d0381761f82680c6ad054133fe2e4842099fb1a043124cfb85562c341d84cf981ae040267bc1ef05c9271e2c382050bba271c17d4cf595ce268c1db4cf38cee19ba678c9dd02c52a861948aa099df1cdc1d74ced89d21a043294ceb8b6219ba674c31305ce192c3124ce78cee1892672c2ab0541285e50b847699c729b41f34ce1935215ba4cbc9970771337e0c183b299bb045c08a81a501a9336e0bc811899b31b1c39c4cd7993621ba668c32919a10a3e146828f0cdd335633d862499a7186406087e099a307c41af82e4999f27646174ccd92aa16545ed4c7f83be31fa665c17501e51b0e2b6856b04061b0c012416782ce03c2664c0c908ed331e2b886c50e4933161f3847299870c441844cc1859a0b3c3484cbf87c611e265eca070c8d17ae2f5866e991b0c946464cbb957e280650085fc99730ddc61581eb0ef932de30b85030cbd32d632189c105ad32ce0fb8377185532c663a887b185607ac3c94caf868602a4656c3410686169409186dd8dba1d4a655c67b175132a62df82a3163532361b58c8c994f16546164ca58d0e2bda651c3191639328658e8948993f19ec57b4c9d86260ba264dc3771935278e15589e282f704740bd8136993730ac0f582ec9933223c2c8889c937313144dc4c9785962b9c4ee8c2e992b18cc0c982ab140e1912231c12108c5324e48083f1127532462a48c8f8a9a2dfa641cc79190532361e683d305762a4a644cc890765322e2a68780991305641a14aef85962bba643c2cb01ba0be239fc54d0e7d32160c983b899070a642588a10949b23342a68a4c8deb07dc37a4c81858a1cf438e8299096231e412d82d70d7602bc05c8c7c98ff1aec63ec1d90d2131ee1658ae698e731cc4a3470f8e1e237263cc2a918ef063c1dc4c7590760ddc43d4c738a9a1e4a5cec3c9173a2c523a7c74f09b1057e0af834298e3133c2de864098df07dc636c1ef149d31ae2e6884698d30a9c4234c6783aa09a2632c18f0d39318e11681c504550846108822a924f249c2104c618a92) (ReplayFast.packedGroup 6 0x84e1bd8212912735ac05786b88b83287c60183b085271704149487586ce2902409ccd90c050bf617e891a8f7f2e9c56b444783ba0b7a222c31105cd10de1b182e6883b07dc598441b819a273a20ac20505e9103e1658bb287af26cc32143ab83a6087a1a5c2c317650bf62a683d6857f0c3c17242bd830a2c8a149c29f03ba0982069c3b1136a2afa03fc32505c901f6364872080cb0bf41b4806500fa105420e88d5065e1a0c32886531436175412982b706a604fc1e9407d801a01f41b48553086e13e432b85cb11b901f619786830525019617e855100ca0d2a03ac4e513c901961b480650cae13e42a6891b081d019632d83ad06d2034c03e807f123e019432480750756354c48d407583aa0d32032c61506d2199c48b82bf1126106c03f807d00ea107420a865b075a111445783ab05860f0c43a85d500ca0a9c15e8333102606fc57a8d22888b1114223831d0912244c24c806911f5199e3408aa481a7034c207c553086d034e32d8369057e342c27c86810cae172c21c84310856074c0e781d5069a0d4c093866708e60eb406983f509121122069c00d0b36103c0698155037e1d7c72247bb83fa1e223d7c879093221c22f7c2c31a45112670c8946886f0da4210812903aa0d4a1a5c2fd069615344ab434b86960da433b8e790ca6139453d434b8892111c49586770cd90bf62a68954857f0d8414142bd857a07f44d242bd83d2165c15f429386b60af409a8e0485070ca451d41ed8aa20042087c9590bba2582050c9310176206a008c3651d16094c08787bf00221eec756841919fe267c0f685ef0142217c17e88dc81430e1c050410f9d5a106467f8365001a267c1298e8b03da0a0c3d78b97168609a421b81d703d617bc05081350356055405688b710be226c4a882c305b63a7c38940a184a60d94745800d0f5e09a40f581cb1d5a09bc21584370286374c149834b1b4602840aa810f01a50a0e7568365001a094c7458e8314721d7c14181e5002209c40938ea685070d94745899f04a607b4141885e9d23125442d4d6587622af652589869473094c748428384463ab40a18365001a267c1298e8b03da35940f5826904e228e421a842b16620d341a9813d018e0a0c40d893109422af44a34eaf927a3aae24e89029acb0d94006899f04a63a2c0f68d651d56254444d8d81116d35961b2899f04a63a2c0f688dd113622dc4a88205058638b46b24ead933e29ea755c36503ae09a43d788dc9d3f27c44d08b871d3e22fa750c0c705c50bf6750895085eb0bf430582f493f318b44fc8ba29d53185c44b4e998632382267fc365133e094c74581ed1d3233fc4aa4ea7886a054a752c9a113e23654751cb470cc51e2618f8ae88a5b1cdc3c4852d076d3a661298e8b06ca3a62008c00d16860ae400841ed83da171c1384ea197461ccc4f889571d3f18b40b14e9d8556212274dc2ab10b93a660e782709d2f12944114e958c5a019a749c2c3162d3a460e782689d17267c7454e8f91b63a3624c88d299ff174467f4e8b80c629ea744c85d10a6126442d4143933e050c73f8a7a9d0b058c44e428385063a12743c85f0b0e2542742c7af0755050e2a6825306ca285c742847302860d4a742c25306ca0f9c21881cf16113a0e1b283c29d03162c4814e7f87be13d42394e7d9b0a0b6273dc0b5030a262a73cc6771a17342c3284e77910219ec4424e758c0e190a739c8e50cf6236a738c8bf0cf622d2737c4410d761a4415580149cdb00343a84e6b92ea26cc04382d8941f10645074e69817a1f62733c04f0221267e1b28129133d0b56156829b05a939961fa848e9cc7127c4554a3d823628f2730c6ff0459397e25288aa9cbb22cc72dc49d1155396627a84e3115d395e094834e9cab16bc1a64e539036246447787eb12aa217c69c864493d7123c24480290cce27ac1aa4e518626393e6f88aca8d73077c0ec8696832f1ae40cb4e4d9bee2dba725c943093a2422724caab15cd2c0e581822a9c8f12944a64e45812a08e26cac6190f39352e270864e89fb01cc27e49c9801a27226a2c2af1a9513f601684fc8ae318542b84bf18882351221dc43b17e127fe0118d9492d718744b549c78c32271a353c61513fd142621f850885ab10fc16a43218d4e0c82646c67d1919390e111803693930c6c4e4434b86b60d2a5d6c7c117591c7e6f8871e9a9b0c743134a0d801a283231ec29b1a99118e31e84629c830c746bb423f866608fa546c4db151938fe1988d289c7b03343be4e3b818e1e2a71cc8750841248e49184209b7700ac6dd43f7805a0fda1fac02d07e938de0ca869c9c6b074410f4d658b0e3592719cb170e4e184a718c59512ad148e25985229c5f08a4716c6ad05ad336e0178cda9c570cac1744e298b921942713c2d905ae02f463e4e2596661e62711c1eb0ec138861b186529c3f27043234e018b7e380270ec11308f2045404a83e3009d386e4478499112d38664818499127913f62f883f508b6151429e81ad09f9385e2528499103e2bfc4a04e1583d22912709c215148938462ac84729c1f17143284e0d805200b42474e0b8b7e25521f9c02d07e538261c383049c0f152444d4e0587960f3415a8da29c072a546174e019366191a6ffcdf1001d013604b804c84770ddc587404d809a08ea6fec30902e60c126fdc39d0cdd37961b08de49bf3)))) (q (q (q (ReplayFast.packedGroup 6 0x239e0f687808faf2bf43058c4505b23b346cb80ad055e0a743d58cbf0e7a129430582d9017223e43eb88e719be35540e1875095fb1f1c18e8b290cee03d445e8eb30c3a3adc690895a8f8f2ca433d867d0cee2bf43e3889381b20e2473947c78f8e182c449892f1773305460348938c0e182c0c98ea709420aac48687df11d22b646428bb90b721cd44ba89b311260b62753c93705563a9a57ecb290cfa03643058afd1ce6237476782d9015a32fc7634ecf965219f433b88e30c0e036446e8e7312f61e9432284bb12d23b1e25288d295fb2bf4763885e9d9307b43ae4ec7965219ec57e885d0cee21943058ec905b202b465f8ec69d93181c4bd87a50c8a12ec4b48ec7894a214a57ecb290cf62bf46394d978c16365a57ecb290cee3b244aa8afd0c0e182c16c82d7017202bc0ec89190fd623bc34b8ec69d932ca433b860b15fa0b6416b80ad015e32fc75b84a51d913b363058607190a1cd4765c9b317293b2630388f90fae239c35c8ec785562b6464285b90e6a26cc6b54afd832625ec39b8afc9d8b3b144ab4b378c0e2cda762caf71d593b0e252890a9653036417ec7fd165107b617e81ec80230bf400840e585fa03922e3c2fd0b8d26fe17e89be99ff0bf467f414385fa050a055c2fd0155323617e8c8c973b0bf45ce4b1585fa2c524e4c2fd1391108617e84208fd30bf43f4438f85fa0e3a3afc2fd0ebd2dae17e8b6a95370bf454d4a9385fa2a4a5adc2fd16b51c7e17e871e93070bf44c141a185fa068201ac2fd006904d617e813481030bf4040497385fa25ca760c2fd03da003a75fc2fd03da1e3275ec8a70c3a237a75dc82b0c3a20fa75cc5930c4139b62528e6c9d6f12944844eb3917a187c4a14ead8946242a06cc0d91c59338e67184729d4f1c546034e9f8946241204cc099013e08f23e3c7c710b13a2e252885c81b30364729c6190c2a36d65b088b881b3185406c8ca101b236d46e9c5930b1a217a6dac0d91a9a2e0a6d5c90519470c740344ca190c229ec4a84be58b2616444294b4993d6293206cc0d91c590b6e5a482d681b3036430a895101b2186445b80f501b20b6c46e8be51942328c6acc4a5128d328630c8ca11a4222aa650c319119e240a5f2c61701b224f25f0c681078b13a46d5847281b3185406c822687830f141e0830681b30b6c30a8b4b01b2185c30a865b17c2328c18c8549127e189c04483f509122f942598e1097c3185430c861701ea22e4459858d1ab222d468f83f11cbd036630c86151c5a2f8406c88b912660c642508ca0982f077443f40d997c238b430c8c1711620364651892e81b32f847168619182e22c418c80d8982f152430b84a1182e2d8c49e4c1797c238b430c84a31156328c4804be185b6185c30a88df11b2235c2518b6311a52f1e2518be293db128c49649eb85fa07b4522421d843a291216dc6170c2a2f1c1fc82db127e0fd42478029133a18544a842db93d6152416d80f513da25ec75984eb1b6927ae4f58b5485b72f8448c87eb11de0b6c4984be18a922f1c30a8e52978f27ac30a8bc7123a23c43f78949120a2f8416d893297c3343c4a8856f107d2f1e30b8e8b13d62d543058b6311f21f5c4738d0f10620b6c47e84eb08ee02b460b49ed8e6e2e8a16dc2db0c0e182c603897b0e6e1e944f642db8c2a0b6c5f046ad815a02ec6e942db978e27ac30a8e2d0d5a25243408e9f12a22bdc48282db1a1e077441f887f06fa173432a4e9f815a02ec75646ad93d62d5407a86811616287475389031a1e20f416d8c1f06fa199a16dc60b05b61ab46724e8b8a9224f26d5ca6d1b5538b630a8ada9a7318541134bc78c2a34e45e3895b1a1e210c27784df0a9e249a5e3c4ed09ba13a42788615178e25642a78922978f1a043108e2d1a1e2f1c4184e2d9c5a394e25189329c5b28746dacd0f107936ce3058e2d045934e64f586170c32185432d80f51292253445a8d391b66343c41d84f7127636d45f24d0f8c1602d468789e29b6713846d94d3993d6186445a8617127618544a4865b19262de45f249eb8c2a128426b8d390942129429286170c32185432d89eb1d6e394c20f84e11c89394e74f8e8b09ee250c4ad8e5312113ade30580b51a453a2e74f883f107220c4729c3f117c927ae30a86170a4a1294745819301ea27ac4828549120527ae30b86150cb625a423b80ad0fa229344a8893d13de0fc44678d1f05fe27aa69cc0f51a72394c25d8c451d653ad639b89c29d67182c75382d89ca718fc11186071ca534e625084a50c2a181c2a4891d11e21fbc49989051a723ac65c584bb12d13ab623b89329d4f02b423b80a09d3f22f445884f710552ee63058bb907713a2e4ac894116c6241a741c935108213dc4af4e698e922422722c937108613d427189269c0b13dc27084f31069374e23b893696c715445b189ee9b47164c51b481390260eda678c3670cad11161bd844499b30654601c2af07712ece0248a16974f037c6814141828209c257ac32905d1235615388d4954b12b45934a7b863a35e251cc1c513190d161248344939f18cc49549a586ee111226ac5bd09aa191a4cfc1c7001524ae2df864280a301440c8491f9cd20b7a222c0c70889246e6788b86922f1ae43a6491393ee30ba2b1c0cb0656280c2b182e88a5b1ecc29648fb8bba161c15188d58b7e32ea133c26705d5) (ReplayFast.packedGroup 6 0x13e432b40d98e8e3b9c10180d912c219fc7868f071e2d2ca62e2864e8e8f080c4a9860b04063b9c78680d912c22384790895f1dfa24d4603897b0f4a1cdc389872912b2187445d87f50fe623cc4908b290c0e2e4473a8645108216dc2df84c111023c8c0f98a4d0e8e00d2791c6070c16322473a8b2707613bf65a98efc9e43080c78689590c3a22ec77380d912c23c5c28986791e3e28fc1d1854b0be13c7e33c866c9e3b17a44914f1b99fe291278cc4e509f2248a78bc9410c36256278acc8f12a10f962a583e49e2713cc2104f11873a0c32787c3df08413c3610189909e133a0c23b4b2996523c22785ca3f12812ee61f2847296532ee47738b29040603d478589410a26123433f8a3f07260e5c0784f0b8406186c1134f098406254a780c4ed1e013c1e4ac8a3f0c3a0e4c45d4f058aa21daa1f2c3e508413c0e2798f018b96193a2e7c3e50b9e159277fc143001d051e33c81469d8f1224687c54907e9051e28984e913ea194c2a08147019d2ee6101886311c2343c3058bb89a1f080c47088631a1e3b9a6d3c3e30ade3b1a687c203126a343c42084eb182a369a77ec95907ea186c77dcb6f12813be60f68dfe9dcf3b9c1018ef79296128449a4ef58aa23bce706800e9ddf050c3c64ee79dce080c4a5895f1dde3baa778cdf113393bbe101895316a7181c30583e312d211e425d80ad16a53b9e77382031ddb252c775c4a5120d3ba627b80ce9dcf080c4a98ee592d23b8627984e10a96248a515c1570a411f1e515886089fb13f4040420384061f1c3124e738b22240a6cbc5c910ad27b66cb8e728faf27b44ab47c784061f1c770867b0fae35e44a347d784061f1c03487d70b2e3b8e2528902960b2c144ae4ee181b21f1c1018edd9af2255a6cbc6870cfa253a5facd63128d2f365e68bf4960b186c4a248f991f22c144b149ed8cf6251a47cc6770cf625323ebc6270407080c4f6831d0fae2ca476e874111f2164c1fa84a31b2e3b7e30e89049dbb1284101c9ed063a080c3eb8eb91da93b6e27284209d17252430e88b49cbf0a9c64249ed81ea0b4c4f683351d1636cc4f680f505a60cd474587d70c42080c72f4e8b875a080c3eb8af7143a3a2c2518ed49daf256c30e88bc9dab22c430e893293db0c644f68ed511b909ee13d8a109dab080c18c88d70fae2bdc50e84a31d1527b63eb820313da216442f8ed395ee1baa4f6c7d70c423b4c4f68203165203d430582ab0b3e02844988ea705b212844bd89470e6e144c51f82ff075e122c0bc84010a8927b63eb8af707ea080c5948ed713da128c2528ed5125d3b661be8a4093db18f430d89ec9daf1f5c57b83f504062ca447e86ad0942240476ac513147e0bfc2454ed38406163472fc5911206128c4984a2b8c3a212a101ca2b1cbe080c6d9c9510c3a22da101ca2b1cbe080c6d94e5f8406397c3eb8af707ea123c014899c9da313cc6264e5f9d9e0c645a5cb4b1cbd3b3e46c861b11bd3a2e4698905063218744554a2b8fae18842c8858d04062ca407a8e8b11ba240c18c8d1f0aea129451589469d5f0f144a34e8b8fae18842c6820311ba0c647664db386322372690c8390c3620fa356c9050c3623fa101c0f50fae080c18e86210b2e348445b42038d5a1f5c59482031b663a9c5e6873510be0aac687883d077232140bc894709d62ea26d9c2030fae18843568b291b662f3439a8dd30556343c41e83b9190a05e44a384eb195536ce3eb86210b22080c7574c21893a24f2101c7d70c42160c3568b2915ee28741fa82030912144c5e6873517463a2c4294bcd8c0e182c76742039d6a0aac1018ed08c7b241424e893e84073b4c7598d0f055605e40c781811daa186c47587e3122223fc41c803f09d636cc2a381df03b2112c6108d55040618f45e6822a9dab3b4c7598d0f0556182c41f8c211ab60b62768c6070c163b441dc4ed38556181c3058c851da31cd4767c9751d953b3645b861f12793b1e06784789d6b218430d885a9d67252430d893a9d4f24f430d8950969718745a54e5f9172187c49f4e058abe11ca5abce0512851ab63eb8b2901ea2d5c356831d0c42164c2cd83f51b2e348630e861f1a41365e45a88b916de2d2e30d88b28d5b2d5c3eb860b1b2e0b6416b80ad016a2d2c4a6884309d61ab2702c61b12b52d2e5a58c1f141220f25a5cb4b0c41365e3eb897b0e6e365c4aa83b3030a0ec415582a7108e28244124d9792f61cdc5ab87d71652365c432894d0556343c1dc8843143a05e4275895b1956186c4a14d9792f61cdc1d88e9b05560a9c635cc6b12f92d5e1d687d701ea0b4c5ab82ef0c3a187c19a8d218c42164c2cd83f51a3e24fa5abc7d70c162d5c69082d905ae02d46cb831d116d365e41e8c1f12aa28261be8a08983f2dd460f88469a432d5c0c987d712f61cdc1dc82ab0c42217c18e859b1cbd311625d853096af182c62282d9015a02d43eb88f90b2a3adc5a5cafd0a96381257ec4750abe193a47cc7d70c41156e327855b08f5224e2cb86208faf2ca433d87c7063a1f5c45a861d16ad1f5e07a87d7165219f444987c7063a182c25088b11d6a25ec16c80a10c3a31823ebcb290cfa1f5c46e8b290cfa1f5c3e3831d114e18745a547d7965219ec3eb89470fae2ca433d87c7063a22d430e8b5c8faf1f5c3e3831d116e187c30e84a501ea240c4a88d211279)) (q (ReplayFast.packedGroup 6 0xb7c05382c701861a4435d8505168109de05982769a73308c4c44d218c720b141a1872d0e521b244bd87330f620b5c14c83b3109a1ae471b4caf83ce29120afc15f195d31f61898b2e979b138c27a8c3e973728ec5224b699272185c4964b539216185c47f4b4b908a185c41c4b378ec2185c3bd4a8f951e258258dc0131d52228a55dce0d133928162df8abb139526de5a7893c84e7153c21040d9834a0442009c0d904e6207c00989b71e2e256430a861d12c2281445d4afd949a27964f28880946f146433a4a05872603b45cd49e593d621024dbc273132115fe076848f0afe0c2230dc1b1033e0202305c5450b1b10041fa4273802609cc57c80d90b1a30a4305458d95f216321e0c9630c3222f2139c01301b219f4139861b1e0e2c1459e80ed091e00b41fa8b9b07820e3c02281168f8f258c30a895a8c37004c30d854901b219f41398627119e3c8c3e388b70c32255a3e3c0ed091e36ec3c4461b8cfa1524792456992c6185c4a1427386620c6479b401384e6254c1398013117618741134273802609cc2b480d90c160ccc6bc8db28c17201c30e881c8ad309cc2c98549146e3c8a1f4c29d07610b061998d7884e7004c69c85690c360fa41398ebd0f8e0fd4160860b1dae26dc5e6849f1da9182e54282c107ea1f1c2cf860b136f2dbc745460b85562a1433b860b08a6305416c89cb015a26dc76a8d111d763b6443f861d10d526de3718afd09123aec25d84ff031a0ee4502853085833b7c45542739e562e0c69c801316a6186c2b486070c160aac1608a1d04e6251c45b89551746359439a80ad1366191425d8cab08ee06a44988b9110790b0669c865b0a921f5c139cd3900260fa45a9861b0a92240c74082ab01b2181c30584531d6a075c0ef81d9183e25543f588ef163616dc60a82d9058220f41398a4d17461ccc39a872913660d0c5a580a50d9509ce2a789b704e610824dbc6070a3227941d884bb136d0b060c68a07166d09ce1b28551161209cc12782c100de003a5abc3670ca12d4e33b8a1d1e0929de690887a87d334e400983e91d7a1f1c53b8db29697181c6dc4a778c0e2bdc64f86771d163b5c5a98b571da919a6334848887d31524782410b82160fa230dcb4b0a923b322b4c0d905a6201c19a861d103a358c791401381b215a440f80130636186c0768e1306111d6e18d8a7687bb13dc6bf40138ad2238406c881f1a7237dc0768eb31d4e0f744af80d9103e03b443187f311e62484303860b0eb6254c0ee8f31110219143cf87ab0e521cf438e8b69126a2e4463e88411d9e29340088f1106ca004c10f4ecf8c0e182c14c8c890d760aa41d84b6995fe2d4c1fa475b81b2207c303860b05ae25ec3d28f310c890f7606c881f01da218c3fa8f4507ba252c2898a3f09160e8c5b583f503422da21eec95301b2207c3f988f30c12182c76789351d6a07740ef81d911021734520836706fa193c52688410976063406082d90e36127c355875b027604dc2388423023e0f727a2c95310c6036440f867912963ad40ee88810556182c2e68ecf126a34444208f1986fa195c2a58f189d9f2bfc77283f49d6b182c60a82d69d6715a44c84ea78a76252a732c4e7124537de2b4861b93223c5a2b4c5690c363cd406c8d4d0b2e206a69fc49f00d2203a690c5c9084129de6f88b6b16b51ab610a8a768c37390418e8d791d4d15a669c85690c361ab46908f230cf62bdc1fa8b6e9a4319ec50e8f230a2619ec18f8aff1bee18a266dc513148e3c7c2ba8b6e8c3734e42b4867b01b2336c4d8861a99b734e42b4858d0d5b0c7c66a458d81b22dda2b4cd3901b216342b486ad19b6202a356c5690d5a336c79141bd80e606f266dc0ed063e34fc31246ad8ad21ab418f8e648d5b1ab42b480d91002206441080d90c16336c1fa880f182a0b640568d21093e2052690c48908f214641f24cdb81b2181c5a9881516af131432286ff9e1a1eaa356c0d91e8e206c7a380d91002036433b860b182a0b644e580ad10061734520837d0ffe36bc6a583e508f115a675a8ecf1e922d5c7538eb301b2186c18f86270b2a3cfc75980d90c360c7c31385950d5a160c3058d2105b202b424c8607055624fc53886450f561e9c39e86ff0d8e3ce42b483b919b608aa690ceb301b2186c303897b0f4a2cdc3228f451a413d2606c861b1e8f0c7c673461b902e186c40e4f43863e15e269bc49f11a516367a18d370b1a3c847914c7d8c160b6416b801b016631f27a2c4bb19913d0e69b858d127a16347398499128d3cfe79f8f418926127c47f4f3f925a126447e4f3b808a3cea13bc18304ed3cf602280809e77069408c4a019402190a79cc2ab1a2534de2a48d371e4534e669c8f39167b2cf430a861911713ce65bd861916c12cee59d86190c2e22ca79bc8230c32201a79ac0ed091e3534799c5930b360fd2798c4c5126a3cbe25d84cd08ee03244204f2d93662e2a773c18d0fa134e677389531a722582795c55105d93ca66b1893c9e4f358c40d4f0d8e7a2e8a773cf0d1dce254430a89569dcf3c347738f230af23c34792c93d0c2e255a791c0d9103515e607686270af2123a790caff0af315e43c44f0d9dce03642a48f07160a399607680891cc92c1658286150c2e24fa783c8230c2a207277ec0b30d713b9e06c831f104633fe30a8a748e8f33fc3c542038ba2) (ReplayFast.packedGroup 6 0xc7c3138e190b2a237270cc3f51d1e2bfc46c4a5589262362018c0d9136200c4344421f92aa24643f588ef1b4a20f2018c0d90062350c18f862714aa3a22018c0d9043e350c01880d91a860c7c6b186270b2238621eec36710d100c60188a4d1eaa3d2c49f4031863e189c1ee8595127a00c471a4ed987661ccc39a89f112ea2aac16b4e3592a20aac7a8883c806337c4064836900623cec71a839901010f7618f86270b3e3b641ee8a4d1eab30047a9cf0d0f6d0f761ee8499120a20c41558f51831a0ee439989f115850f761b483dc9df3126441843dd89ee0f742af86569db324fc47f85dd1dab3ce46dbcf0d0f1d350e18f8ed4843f036410f87ae99bb127c44747af863e2cba10fc0d9063e189c10f88590f5e127c5f247af90b236dc18f862715fe29541fa421f81b2087c18f8e4e843f337410f8933092624fa10fc31f1e9e1ebc77c821f092620dc6a187b71585087e6f88839125a24443f188eb031a03042638bc9043e3b6443c4f4f949a3d2e1558c268f5f1ebc77cc8950926225a3d7c31f0f5e02b46118ef910f2124c43b47af863e37c41b480311c6a0e6404081a50c4e160c77c8f3b02323d2c3d7802f0e6e0a7c0ee86fb0459337618f862701da337404a8aff149a02b41fa84030c72045c0bc87d11d3a27dc7424f4b97da1eba768c0ad05bd381e2708ed08aff0c442bf4da59b5a353e3d581d18e7a1c740e840d981b22b6a60dc95b1836353a444c8891802225a6a7c7ab1b59350e38e873d121a1f7c47481d098371c7439e87ef11e224740e84ba190fe2b560088b7e923f29c45c545e59c0e227206cc0d9129507460e8821b923e0b246d241d1853206241d940d991c2036410d85e5149a0744064884115aa35944a041d1949a159c0e88941180211ac6a78f4b12bd2b560768d43060d1a2e5f688788bcb086c2f280ad0196032449088f30fe6218c44f8841148a0634345895f099a36b473587ab0e6a1c741dc829919be2b522f2c0d9012a086c2358ba0843724d45a2821b1836293449a80ed0bca29140e98cc28bcb18e443187f311e62484056889f04b609dc1628d390fa21c4c3db8183032a1ca433085e500da291455b85e30e0e070c1244ed581da123c076873103a60c2210dc0d91daa24d44af8b450fea159c076848f06120c1c61983f504360e6c0408ecf022e05e40d288411e9b26f46d64ed581b2159c76a8cdd81da123c6f88c3306120c1c1fa821b03960e6c0408ecf19ba3c261b182e49dab2d1449a4c1b926a036404a8b458926250204ac0ed022a044c04a871e81b303644704a8b89ee306a06cc0d9126a2a2c52686391daa041c0648841134e1ccc4f88c010cc62d144a04ed5949a24d42b38d4f12be07444a08f4b1801353e52689351a9e269c39989f1180207444a04d4f926a18fc7844a8b81b224d4188889f10c61fcc4798921151602b40648841148a0634345895f0c5a36b43cf87ab13e21cf438e85e519be0ee456ac2df05b20aa46a7468b913e02b45e4888104a60d9c1e1835307362b543454a8b951603b476a4f4b8f6226cc7978b8a9e9318b42818c489517036449a8a8b1dab03645d0c56707ee24d470b8907197e254a0e8c0ed03a12a2e2b381d1891e0fd4246847708f212cc1ff852102d6044206cc8e101b2041c188892111e61fcc431889f03a2293431c8ba104ee25043db8a8a83a30c4444f87f510c61fcc479892101b2041c05685671daa21040c681d09dab02b452280111102308e0ee8c2305bd036647083110ace124c49088f30fe6218c3fa8941113e03b476a8a4d01b221040c680c103a3131c10f8bc9110207444af8c1d9cd6307210fc18d07360e641d980810e661cd404189f1067a25d409d82d905be00643078aab0fb21794282869c81b30c444318493128203b476a8a4d113e036410f4ed5913e124c4a087f311e624847a4421f90c61fcc47989210ace3b544af862d098a19143cf89f10bca029c440801106ca087a053c62d098a19143d5873d03ba3af40ca80a681b3124c4a080ed093e241c188889f0fea1fcc479892101b229347a4c63904ee1edc7a44277858a1cf438e872f04ee0eca7a4c63915153d1e29583b281b30e6c1cc80811d9e03625d0cc010f6e1cf438e83b30532337c5d089889e8b15343bd4f3d8a9610820e8c36703a13cc62a687309b7736ec1d947758bba1dd2795c1e5046a0ac415c8080837b05a40de83a89e4b0ecc1d8808b052e065a791c01b0d953c5e0f3877c8cbb19742b64df981da0c6c6fc4f079d36309a619c30918660c1a76fc7d114993b661b38e349b730a7c6dc4e35869a0c14143c2871c6900d60418034810b02140cb4ed78c720b141d982991912065c04583b09dab0da476a821e83a3074410f4ed586d20742767c0271e79074618681d106993b362728150843f0c341a68287043d3af614f83b89bff0c446ff4ebb81461b2a0c4c17d03121a7248fc6b9123d3ad60f687929d673bf412d4ea99d4e21da48fc91f05ad1a2e345865291a3250c60088d09d4f07b43be42779312096c1d881df04ed2e865d0825a9d1732bc174421d81da08746614e3785d2384e0f78a449bef2e8c6ddca4b131136e61d887330e6a27c44ba8aab139536ce43c8d7f83da1dea6b2c9a713b230025e4c29f179134e60ee8d38814f18b426286450f561c743cf89f105ae))) (q (q (ReplayFast.packedGroup 6 0x5be0b7812c96a3177415585030a0a0edc409873308a6115c4d486c28d33131c45487cd031a03043e882ab1a22262c1dc82c70592077c39a8699067a1b6c0928136821700c40854725917a36947ba410b8216221c1958725158b22e431385911cc51c960c68705855617745e583b6821722b445487cd03a21edc1558aab1a21029e55480a7021620dc3928704952f3dcc41447258e4a20a4195865d107e358c41e465d8cba364c3078ae68e4b13fc28188390a5a20fc24f8ac48e0b042c05388370e0a124c41c4705906e2e2441f849f16c620c2085c0a71552042c38289370e4a2d0454b8f7311292a5e49b87499ad21eac2938b8a8e4b1edc39e8bed10ee35a444a80c7065634d2382c10b014e2aa439285030e0a1d2444b80c706563b5a3a4c705152e3dcc27f889d093e1d244474a9789fe37e42628a971e5a1c8254bcb5108291c162818d831286360c282850109fe1c144ad849f1cd11c161618c1911062e1c39187b31d7e293431c87050cc11c96053810b0e4a2aa454b8df99ee62282690c639081e277433147258e060b0c60c8883124a1fdc47a8f6d1d7e2932381cd690f6e2d021ecca1d1a421892085c0a702160f6452686391e1a1edc3318c0109fe24b47b08ba287b3042c55480a70e0622541618c191d51042e55480a702160f6439285031bf22a7444b4df9949a37e47a989a10e662fb47bb8f6f11353d4e64b875501ae2a7427f889d156633726fcca4d192e13fc6fc89a10e662fb47bb8511018e0cac63782e29bf33d7c5264db381121524690c32b11391c961ec810b1552029c38187250cba1792392c7031a42179232ec7230f661c9436282050b0e19740b14d218ace2b9c0e0860f0ef211963d98e8487b3042c28185050a0210fc05380f5058636cc52686391ad21edc33087051e761d5430983d908ca299469047058c720b0c60c8721134225d4364873304b62c7c1a18341053202cc0ec85a70e0905fe31c82c318322e8c6fb817f0bb61ccc0ec81df13421ca45d58f3b0eaa0d0c1a080a9001536ce1618c190a0636cc27f8f530e920b0c60c849f1bf13dee5a88d949ea714b41618c19174114b61558b870bba161c391852c8217042c7a98a4c9ef316445014f7786f60df44344f538c723d4c3314f71913a27bc66e4d91818e0cac089410b814e2aa408587031b2138660f68a669b2317945c4c5dd1b221992381c0c71ead042e5548db90216124c6d9410b9b721c0c43e827703da042c0f6849f0ea1042e3988b7f119e164408589ee91cf07b43b547038e0607b42a48b7f04ef09dc5c347039b7215245c4887f0f3209de2ee87230f661992053caa9006222c441588e700621c0c7ba88bd098a18b445688a90f9a19143d5873d04ee0a640534703953a221c28088ad11521f343818a4d0c7209dc3db88b7185e2e02381c8ad11521f3419d8e1905270aac5f68c231832170439a80c3058e1f642f085db0e16092e381874d04960a4a473c03111ce3dc27bac8871ee70cac5974f71917a2a5e262862d152e1912053ca4d014e3862473ca9d11ce221a7b7c0c706560b9a54ec0c706562a72473c8ad11521f346dc8f6d10d6239c5264ddf818e0cac6ef4f6d8c72198c13b87b69ed71d244694f69840a103a541c1eb150500ce019808c9ecf24d444f8f6581823d8e55e83b29ec31ccc4d08f5f96a21d52718c0c71c613a8e31c8ea30ea93d6e4f889a107e22acc06b8f5a9ebb152c42b4af187e22bc47adc2f90e022aaa7acc03111753c4e2708f129eaf0cac21b4f558182261a7a8c9bd17153cee010802305e93b5e49689430c5a131417383770c8a21e4766c7ab1d931cf45f64e8d9d92211a6c1c62d098a360a724c62d18e22fc271ac1291d9915862b086509bf337e44384e319c260baa70cc8e710d5385e370877a9bf307b43a84c7f934227c4724497183de2dfa4a7c1ef0eb91b2e00d81c50d9500c6018894f12e20c7c3138df90af2164463f89449bf300c44b8831f0c4e38c4018894f12160fd457f8499128931fe24c890a97eb100c1fa497180622582356c29918fd112618d8115822a012406582e903ea285a08ac0cb022a0ba40148970806300c418d86ad1af201a46fc844894ab3ccc31346ad929600c4356831b1c9d1ab6018831b1be21ab41fa8e17120d1ab63568952919703b457f870d8e1a1cc2356c31b00921664356800e8f5f2624389897b0e521cdc76b40d989a607443d58b8a806300c43d780d8806300c406c831f0c4e2954674892f1a86232c5fa85910afe240424a893a97eb160c4a48c2f0f6a1b145fa89490bba24041fa8aff162624ea52ac03101b20c7c3138a5517eb16544a34a558062236c44c80d9063e295449d8bf51202217418f82ab0c4e25242cf85dd1e96232c24a892f1c32170443d4e1986ce28946ffc4e109e63cf252ac0d915fe3d0c1fa403181b20c7c31280310d1127de0658a1680630364018844519d2350c4fb88d71a6e386452a4ce9819633a423b49f781b200c42228c2d1a86293431c8dff0b2238644fb80670f6e1cf471a818d076a124c15588589c6b124c41b49f793ee216a70ccc2d063e03b457f8b2d080606f408b4dff806237fc2bf8f3e9bff0fd457f8f3e93ef24fc41c8c2f055606344fb4d439bfe0d8c0e78c2a806300c406c831f0c4e350c46c8e190b223a3270cc03101b2) (ReplayFast.packedGroup 6 0x2afc5c586610b461094254874d0e9e080660a821a802f274439940038006251c100800310ba00c445a801711320cac6b18949042719745c4401790ba22d400b8b5c8403000c4a541ff810e2b9a019c47708f20f8c1fa8489091e05d46c740238b22285a001c70f0066008c4328003032b14ac4124003806200cc425802310ca0cdc001846b01ea04c40ca885b1d2a1edc39e871d0e4e07fc6ef8a4d0eaa0ecc06b81791b2107fe3e0885110920b0c16b8d950696261c0e280e11e45065606488650c5a00c4425847709763dcc4248ea502471e7c322403380460cdc01981231bf214ac54b41439c021cd2091c03300460cdc0ca8df902461ccc4f88e951ee6225a091c337004600cc01880031eea06546fc862d02622fb40a18a4d05320ec466f82a90402048c195823a82470b2c44b87c91122222428186bb0f6e348452187090e4e1cbc0ff875506820d0c070812284033dcc43441439bbe050c43441958062000c19b802300663dd4064847709ea138c7b98c3f17461ccc296854f113900ce018802300660804161800308d603d410987330e6a26844ba8f3b1b2a0d2c0ff8b87043e04440ca85491835084e4d38213108508063e688a9115a22f46d2882a80db1cd44d9892a806700cc00180c90262008c235803101ea0804161806d0e661cd44d089751e7636541a581ff0222065616182d7130e077c75d411191ea18b45d5406d858604c45f682130fee24944a181110a06293446886391a420a641d983b119be1edc0ff8225032a1c74393872f05be1afc0368d9506820d0c05186db0e0e048e09184110491084e1d88529076504467778110840322f4459862d1d2a1a943d840338006032423b84bb0262008c2358031006608041098a4d0c723a943cf81fb1c8a152c4aa42139c1a3bfa100c2c302221ccc39a8ea512ea18b44e5888282232fb41d883b30a52220a019c4bb117a1bfc5c540238062008c4258003066e00cc42d8111109208045268d650dc62092088c50310961f0442888550dc620940c689a71c4a1ccc39a873b134227c44ba876f1b2a019c33280e101c618d431b827f163e261c0e2801b0d2e2eb43a684cb089e14c2019c6e30d622094088884880470ffc19b80030062008c0198a4d04261b8c13984371aca20a406586e10ee110de44b80cb1c2d09ce1398437180235943db8ec9104d10de44b893f06563ca2139c2cb040a2b9c69089a10a061ccc34542139166221c6b2832b042620aa019c201112e221c3e4888d1122140c37185f710521ccc39c873b031a26844f8876f1556019c33282f705f218d431b85e1055607fc07080e3087614c42658bf10e9a1a5c02980328403032c7ab402387fe000c011843682ff05fc33040238dc60b0c07a86d1031a269c7128d690e661cd40118201040a1dcc3db89a112ea36544c380a3015a11dc25d84e109e609cc282850301ce23ac71386ce84e7198c29886350c6e09cc071843b11e2152447746d19072140c5c48ac882df0d340b78352886f0ffc0018031116636d42818705031a10da1ffc33700060ffc358c0cb065627144f9847687ff000c371803107fe221c2fb87330a5a17922fbc9a7105114b64d08c7f168e10521ffc031000617dc29686b1022306341d987330e6a26844ba8d95130e035c056848f091a11dc23c84b30a4201c40b5811107fe013a358c6e3159117de64588b684e709cc49f4337866e218a226c1cf0eb90cde2268003066e17da34cc9a113e20be45a38b408bef257c44f852b10823cbc2fb8e3112a517de1bb8b8b1d9a2202295c18d1e99050e0a18a66889b000c19b889f12a6032c7708476886f1b8c415433780620cdc43188bb12be1d243814337866e254a1eac6e310810cde00180310dc622ec16182d3066e21040c683b30e661cd44d089751b2a0b6406b80ad1c3909de2ee89e8802f197413b40039552000c46b801711160cac24f88d30112237200bc0310006005c42788a709fe140c46c865d07aa3dac46f43d5893e235a00bc0030062229c42787d304ee2b2c46f4003955200c400b884b10b2000c0c68f6510920cac42c849f14de214a001c01710b2000c4328183898a18b4322810b8f3e1eac4f8873d1e8e2d02001c017104a00c45548003021614ac42584ff0a062ccc7bd885a80072aa400b88250006042e54e88488007005c0018b8310c1029e39983b28007005c42c803110961f0442a80f50bba19943db873d0e3a1c9c4b28d950696082c10483b30306065434e86d10dde124c07380030166078c53540179552029c0c6810b002e0f547a6893687ab06342638f651ea237e200bc01707aa10dc44a832b0cba01060208932886f269c39989a1170e135a1eac0170a0613fc0c68f650cba0f540c68f65093e0cac31384371ac639ca21bc9051b6625421eac89d112e3a741db87331eb6337200bc017134e1ccc63f84d68083358c498401797121a64263818d01ea0aac1db87330e6a1cdc39d89a113e21d5c37d876f1556199433184930a620be422085db0bee183431c8637093e115c22680d7149a1c941958363086e0b9405681d708e208b41ea80170ea61ac402047259ee2225a34cc18d0586344476c82251c49042e0538aa900621f3445488ad1162042c28085050e4a1f3c0c68699110e0cac1558a15149a0ed439989f1185e2b1250ac3631429)) (q (ReplayFast.packedGroup 6 0x20722fac80704261a7a2e0c32905cd166618982e68a5f000440f452b86c6377432886531a1612d472a8420890b37141d843898ba23132125c5cb0cad0266000809911b60e244054099849602640008815125e121449b452990b214066a98930890b270c39989f10c5a058c26b446f89a63d42211c62d0e2625ec4f887370f4a19841d9829918f22afc5c581810d7610942d184c10e5509964ba8e6b05b2130462f424b813211bc000824b0942000412580bb0d122534316826510ba108c45a89870e2625ec4f887370f4a19841d885f5157d108e6a9894684cb27e44a385dd16b9092e408880d0f722064410862d098a2e2c3cf87ab134227c439e871d0cc6058c5d18505103a20047208807130e09e458f409981320004237824b125e205441b80b50326269c39a897504ca21642808837134e1cd44ba873313e2390421182d884cb24343ef8265126612143824501930e22c2125c131013224bc0008815032611bc1258a4d07661ccc4f88c2f12661bf442c8a211c8222c2125c24b01323a9a242c58716a1092e0008099102a21dc4978dd90262064c237824b149a309c28088b1090a088c51045019266390469c88588497000404c881510ee24bc72f873512ea1ccc4d0824b11623654265c0f9130d121645882c310b2308c67a89330a920282125c33b0002026440a892f08de092c42c84a5194623f2211c60f02c624ca125c877125e397c39a89750e16376448688e90fbe07742e085db0bc230646dc8d57058e1404125440d98a609ce4bd873712c9026663984a104e6000404c837d06ce1ffc2118808813309cc000840d1012108c04c87fe884736bc77340999036173404c440d80021ee44068811081a1ffc6d7818d098e269c399873513e20cf44ba875702760b7c16c80190c1e184416382c91556198423886a10a02176c2118752881b00042068273800211bc40184cb090a202469c8801054e25946138733103a27c460082731c82201a242c00108de200c24287ff099736bc2948c23100e200418e8d3e890b0cec401863f0996077424288008997259439a89750e6627c43dc880d10220b5c58f860f1556201c0b18501103a0a4c7208800890b01943c5446f80023bdc40f440d8c7e1d1a1ffce2305c90f560638dca84f3006c3ce80a304f1000600082fc807b00f44ff427987620ecc3cc808b04f228e21a5c62d134227c41ea879d090a2d020c1c62d05862e441ea87130e662c7c4c38183003602cc34681c50c261c9c1a543d58586274213fc7130f3e261c2378b8a83070ecc792815b188e27746ca41399bfe25a2000c00118e500c631c8c2f184e1edc157829d0e7a1c7439783b305b23224018411580ca1e4a04cc65709ca13e479e405785061e4a018c0c1032d000602b8001000623843728b2e8003015c0008003006204e446c81150666368c52a80991d1d04e60008003022a0ccc033411591c2015e00080030272015a085c71d1d95015e001810b1622015c344410b80ae0004018810b113e11ac07a88bb11e61fcc4af89410a563a543db871d0e4e060c58f410b80ae045408588a0822b0004018805711760b0c4af869901cf18b416187130f3e2e5202bc001000600c402b80e70666368c52a80670132045470d42458c72269c6b287331afa24fa073c0e70002000c09cc3270229039e44f80578002000c01880570666368c52a806701321b8c07389a70e6627c409c84991586241209ccd791279039e77c86e31071026619980490b362c9420683df0131019e52a80690912123c6bc81750a42105c2708cc480af00047ac80e7124223cc3f989410a060f540c68d65134e38943998735134227c419e89751b2a019c33280e101c618d431b827f1db2261c0e280bd0d221a5c35d86d90e9a049426580570271039e7ac800101ea1b8c47987f3108206344d38e250e661cd44d089751b2a035c23f8b1f130e071405680b1017a11dc34884e10d9e123451580e683070d2c6ca898701461b2a000c18311ae000449b810b8c5a042c32285270a5e2d645a0418387fe060c1228002830700041ff849f0006060c484868914c514a60c68f6488c70a0c3c0445f94aa1222227c2830ef50ffe00088e10306257a046c6591082227c0f88ea0800302340018001054b0ccc110cd791261026622f8073013e088404c4245866601a469b408d80020234001423980d21d42112c0691061023624f833300d235e44814001926a23841128239000603d419b837b06c60de449088f30fe621045268881031a18e41658d65134e1ccc39c89a10e5227c4231875506862adc426811f0482090c12280e70d9e1b4c39586910d7e016c2278001054a023219bc327173508e644f8b45044a0ffc001847f066e08e4440433790820cdc4a942738c720b0c4d0872913e236541a1884d0cc602a42578a6484731fcc479892104721c4c399898719be02cc1394239893e254c4d0834b1b2a27c448380490fe623cc07a859915b608e41048b1f130e078405986910d9e039c28285dd0cc910ee2a58e38886f0c9c51d877c88230dec0638caf05c50ffe0c68f66866f173478c42a9888210fc33242738e261ccc4c38b1f0762030c0ed82a5052e263211cc71312f6268439b834b076207f414a8e15047108ee1b48e34844b3d640018333006222c40348e62843f1c0c6b487ab0f6e) (q (ReplayFast.packedGroup 6 0x10fc42a881105560ed42c189191ac6280c18f8891131b1c0c4564035802200d45c1492b8c5a1e7c3d589f10e7a19845a083b1076617840ae82af032d00d6008803516ed13e627c8868806b0aac31683b10e661cd44d0872913e225d44d98661168237a44ea8c71157e19146a485e1098215243f5883d11de21f43a9874d125626345268035116e26964c38efd163d00d618f8df1006926367598df6806b00d447787eb0c5a1a8c2848c47127a09940568094925724ac45b88f511de1bfa495c31f1ac6226c41e89a510f923d644d8ddf10791efe4ba89b305ae352462f47818656005e6b188b68023005c008886512b6084c45e8313063e228441085a98bba0aac1d88a1f1a0d0b1e3df8c068023005c31680110f82214442a88610bba1e0442488f50176058c3db87b10e7a1c744d98e6b07620ecc629824798e2130414e8181164e0abc35d8709054e3514395879f0f5616a438e8247058e301a47ac85510a21f04316852f0a4a200418f884b0306058c3db87b10e3a26cc4c3846d0c891e0642a88510f8218b4195880102c6108e3db87b10e7a26cc1eac62d18e20ec41f483b30c8a352415781811b1509961dc898b0e6a077c13240118c5a005c00883d5063e237c3f7891d11e2227440e80bb084627e45d18ad70bb61cd40ef89b318e209921dacbb513fa12f2008c62d06560c4c00888b9103a0834478891d055618b41d880d30e661cd42de85bf13421ca44d9887f0c8a13041da86ff8dfe29321dacad5107d004631682130b0e177440388d5041a21ac4158f4b149a00443c04017802e0ed4432895b042622f21dac0170c5a0ed442587c110a2215443081630f6e1ec439e871d0e4e26cc6f489d5104a23d44248b1f0f3a0ecc4c3827982b609e247ac84706ee1b8c17243b5802e0ed41eac62d055623d445c87ef123a23c444e82c31ad22e8c4fc80d30f561cd42ed85bd0c8a25d42608b1f05b23bf43a643b58c5a0aac1da83d5103a08344a886eb10fe1fde2df80d28dd720fc1bb8cf716fd0f56155862d0762034c4a887350b7e26cc43f89d503ee0f5441f43b58426161c2ee88d510d6272c45b4017802e0ed442f80890dd50ed600b83b512a2022474f456d9366352413241ef907e07bc1bb887f17da26d46f441ef98562dfc0f7895088df061423743b5802e23d44aa808917b508364f1802f936a275200bc52f0a4a0ed42b68017100221243e0885510ca21842ee86270b0616541fa885311aa211c0188a4d005e2094008875c805f03040174031858a00c2017c62d09a61254735885b0f62313c5a640178ada0ed400b882112b60aac3138c270b2a2934484802f012a1fda06ccec1108500be45080ad041a1e340f68c231105005e1da8df10a5e18b447a881d0fde2474478889d01b2189c41f8583035224ac089811901da00bc49f8461131a21fc7608a4d058a005c5d1498d855637a40ee8e610f5524ae0568b7f184621fc0f68be7149923d62ee89f88adb217c4aa89511d0e0ed415585dd184e293444d87eb11de246465d85bf10fa036436c43b5876a32742b68ca703ee23d4432886110a6211c49585850bba0a9c65d48f5876a32742b681ef0f1a2dfc46fc62d0e8d15b642f83b512aa3a1c2cc856d12a10ed61da88f5194e237c48488530556161c2ee8c27149a32ec37285bf10e123d642f8955109b18b44a887478556304a2c4c1cb0ed515b615585dd1e9632ec52685bf06be21f21dac3f911ea26341da88010f123a421dac3f907ea1d1c3dd8589076a1774426856c876b1eec15583b4931b0fe447a898d1002219443080c7135e20924c6c747185a160c0fe898d12b60aac1d882770e6526363dd80c7131a26bc41389cb9e961b9452649af8c5a35ec4ea498d985a160c14f872e8e8f208440e82ab0b0e3d2c2ee88090e8e32ea4a7cbd3173524ae316885f0b7e211c65986e5104a293470189d4924b0ddc2e0440b8816058a47ac59f0c4d239e7278dab12b1234646888df92b2329c482440381da0c1c661828d12b224143138ecf080614545a648d191a2233c4c848d19ca2241a465c0ed1b811eee3dd8adb1196390424a893e911333f46b1895a8f771eec297888919fa39444ad47bb8f76089c31683f91ac60fd424a893f012a2d3406384ff107e2d0454a89d48f771eec444c959092a08744a047bb87f230b4728859e811b0ddc04646c5907a21f40f883d48adb19943da86c5092a1eec2b6484d89fe2d343fbc49512850ed631681630f6a1b1c2ee8c2d0b06231c30185bf08961ec44d987b70e7a18b4297865b075a19141da84bb09a605e429f84950fee02543c480ed0a2a031c5968827051a1b941d447f79072269443c47bb8f76250a3b9c4c10c891d2667e852e8e8f1b942df88028e5f16fc695472583ea253a371c6e30e0f07c46f046e38dc6211a02bc05710b91c160c786ba8dff0b2c0af8754868f169c25783468a5f31cc32d83ad08d614ba37ec377135e0b92372c35f13f51b8e0f5875c8db720f4473887c8db3239c41e46d390fa153452744f99c3220a2125c4f904951b461878de28d9f3a3441246cb973e30aa179c3b905e604da352c30f13c114be250852e8d17152c4a9465d910e1966720889c8c23165c2e68b928beb201c1098551103914be04c852f00022064402849f101e2a6440d880101120c4c2fa45f78426) (ReplayFast.packedGroup 6 0x1449087f311e614bc292818308da1eb204bc005103e099444089210fe61fd410880110a5e149418d895303e6084c526803112b208642c78dfd15c2025c1588080857f2204109c9c91489063e0c78c028423084423782650022088c00288f30fe6248444f8881108207c41bb8213149a0afc45d82cb144206040c7834713421ca4163840f03922ada1a3c7330f3e0f52163c2cb0c5a268439489f10eaa0d0c55b8b410cc204cc06d834684270994002821108de2792108c011000a14bc29282110425099615387f684271fcc490881f125602346f48880811b2104046889e842318b400289d50f3e27c40bfc16315b5044619387bb11cd007e18d8ab916b500460888011000a218c31680050a5e14945d189f905561d1c39987350e6e1cf422085db0bc227c44ba89b30df62d0455f89d5171631c42f984c111e61fcc3a9872b0e9a05fc37b8765058e311c00f83ef04221184161861282ff0aac31683b90e6a26cc6a48b8b18e2099426080c301661d3435c87be802305fc0088005044d021618888ca803f007c042417f800a05fc4af800510c6177431680050b0e083446a8f4b15f905fe002895f002200140bf8863000a084c45d417f800a218c2ee80050b0e235444f881f11020c444e54111800a257a008c953000b00440bf85970a5e291c002817f1762120437580bb000a05fc3168a5517020b0c4c387e10e2625ec01089f102221cdc3d28bb507a91bae2408005002205fc37583290a211bae1d6854912b6227423786eb10fe375c2df8810890300440bf80050a920b0440e40058a5e05fc00281f5002109fe1998480800b09fc0bf80110b2e353400280bb115a31543d6c62d02c61eb44c348ad917a22b43e688a9048d09fe0028011149e0ccc18e8821100e18b40b189f104fd29560bf8a7b0021293e0bf8d79002107d62cb8a46800b00440bf85970c4e0ca4002404d8b2e0ca40fa804c82ff14bc0bf8011149e240c2cd8a46949f128c297817f0d020044521cb11103528ee1998cfc94730c743124a2b8b5a15524f4c33306522012382c9e9130d091e316824702c61eb4629417f82fe00442978705149a18e44aa87eb11de226c1628a2b181a314c0c0818f0e2625ec39489f10f4a0d0c3308b41095e3922515c9190fd6149440d8031066628aa382c17f00220cec4aa87eb11de246444d87050176091c4a88e41116e261c4bd87370f4a0f52123c0bb0c5a17740b187b70f621cf44d98e6b0762091c1d947058c5a24643f580110a5e149440d83331aee25440b187b70f621cf439389b307620ecc4ea82af053a065c0ad8d95116e3cd4651893d092a240a362c1810e09108e1618c0682ff1b14008817f149a25542118a319e0a2542211c91911de1fac2118c2e8d8b00440bf8a4d00220ca43628a2b9aee2542362c011065230bc3d889b312aa206c6f487910d8905fe54c8cd1065235dc4a8817f12052046069895a82ff17742c2895511aa21f2008c17f0a5e00444088a2b0d023b4a515ca2b109221543e086810a4a20044d88a1d109621840188a4d13f621d4412884701822af44b24a2b8d0228c4526854914562182518c3630ca6194468584dd0b8a215a515cc27054e211c4f9c3791481099e4fd8267135b20944238c1f054e39ea408c17f10bd099e1b38b571022172432984dd10ad05fe29780110d0205fc57b82668b5316bc52642678a5e00441338a2b0d0205fc58585a912a1260e73d883c84cf0044297817f145603d42358267149a14bc3408b0b0b5f3d2c4a842678d0227ec4c186530ca2342c26e89ad13e616bc0b780d104cd28ae008852f0d0205fc57b80110a5e1a040bf8b0b0d02206c4a889ff936227f66af88b68e933d2c3a449ad84ba16be2ea85af02dd260e1b1889a8e933264310417f82fe26b43a489830a9216a448249ad82fe14bc0088983176e15863408549094624146af82ab184e22ac52689ad062615824c1c749120522463408994902313b42e886548f730dec3334749894605fe29780110d021d244fe85490f7226c40bf480d912222aa0bfc52f0d0220341618d5f1ad230643db887f10ea293431c817e901b14bc3408525115a1f3445c8031149a27ec41580c110ea308c43547b98a5e1524407881d0b160aac408880d0f721a0429285dd006229344c185b70b9617142fe84210f1e13740e88a790ffd27f640d868113620aac45b82c307623064399873510fa26844ba8d95130e035c05680c1107a13c41be81a9167e399a3a4c0110e9227f42a489ff0bed22466af890487b31a041ec889093ff14bc448852f0d020f6610983d891231a0444845619e120d8c2b045f78bee201a4fec52f00221a0440d89c5113527ce43489f316ad27ee2788a7893e717442e4865309ba30fa3a4c52f00221a044d8880506261d224f4cea50e25263621f898c93c3223c24e8896935f125440b415d82ba065a448c9c5110d1bfe0c08c648db32e8c5258ad68423318c10840358626315a008c035146200421dacd6312a900d60088b83002200d42a48918806b00d43168011076a02ec4fc8ba30bb61cd44ba89b31cd6301c56b8c7109820b242a488ef0fd6245a1dac035002218b410682ab07621ccc39a89a10e5226cc6f48c71157e1914260854911de226c43e83b5116e1b6437f43b5907a0ddc61581eb0ed500d63168011006a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4432d80970c322cf445d8a470b2230da04bc08b000a08ea045c08b006238b2045c0eb00620aac4ac808b184e2932045c03112b214bc008801706c60444045839b12a6025c42084f10cae276c2868074812f0d8c2c385dd0fea04c404b865709da1374491812d04ae003a088c031021f263c00b40eb80622642045c03100220d8c6ee811b011600c44a9408b8022005c15589590bba161c0458841030a025c05b865709760bca04bc2ab0b6e17f43c7873d13c5022e2788e570496230c4914031802e004400283130c2a00c467e88cf01162f8a018ccfd186100460088013006218542f240359096164c4b740318062394c00840318022185456d8031006a39045c140358062004430a8ca0806300441898df10c0e005c0188035119e022c41889090dfa0994438408b8946005a01ac20d006900c600b80110c2a181c32d87c7041a07ba00bc65b0062004c30a861902ba005c44f8085910e22747a18b1a802f057401886190cb6005c59e87811175005e0ae80310c2a196c087803102ba0c4432d80170c2e1854045401782ba00c430c86150026196c00b8a8f113e256445d80ed0622330c10c88630222072200bc15d0062186430a80130c0e196c00b88a1110e227458d820f063e03b41558dbf012a0f9c4148add13a9005e0ae80310c32196c1958085002e2cf2042c15d0062185c30a865b010a057419580310c2a196c04b80ea82bb33fc018408b9a8633f41d68445011603b457d8c2d091e15fc0de815c811724fc49d849f17e6022a107c013113e221c32c8848810b083c720808510b5083e5828f3510c1072608780eb875a394407541a18b06280a075cb0515f603b43c4828d138a30b41d4868902d203ac0aecbf5022d044604b810f951e08744ac40979bbe043c04b85831859043e5a58579107d025e72883ad1be2088c30486070f8e2c1426989d515f603b43c487a5073230cc4e280950eb2072c34480ad05ca0684238835f022e21fc20183fb1951022e50189408063004404b82c702ba00c439987350e5227c44ba8005103e210443184110222227a018c15d058e025c018852f0a4a0044002808a811b1b8c171408b90822594087808b0119043e1be83b1076621cc43687c510d60abc14e82cb0c72065c149810e82bb0b1c04b80310022001429788bb103e21040d484f106d202344f5888112ca1cd44ba82c306d2084c16c40bf8c1e0be204bc15d0062001445d8a4d0fe623cc49082cb0c720b1c04b87330e6a268439489f1067a103c3aa8341068604cc6178661039202a42d38121041e1bc437987090d221cac0c4824900b2134405f813a812f0b1c002801112ce0ec41d98097113e0de404642c7800a00c411dc23b117505760ae873512ea00c400288bb1eaa001401888bb0022227c1b1808d0477357c56d415d82ba0ec41d9809782fa0a7415780c1006214bc292800511761fcc4908cd3130e1a8c389876d13e2025c2fc86650cc218dc24183ee812f27c404b8ada82bb004400283b105560a9c1a3808c812f26842ee809702c50236431881f066e227a018c2c7006208ec04687330e6a1ca44f8897502ba04461238005149a1fcc4798639058a096c4c4866306820d0c06181c70221057600880051082111444f408d811a08ec018852f0a4a0014045c3b1055e0a74045410f855221b43e2815c81170ecc52687f31242022a046c10f00620b1c00283b1054e02320aec63902b90236046888084770b1c0188011000a14bc31f8841088a06a42788369113e3c6c44082c9042702b411d82128117065c0458639058a198c149cba51911043e0878031058e14bc2928011000a293443187f311e624844208639088a227c5d187af058a1ccc39a81d903be1ca44f889750686198c123811182c22942087c031058e0044002852f067618fc43187f311e62484420844509e20da44a9889f11863c6c12588811246129c1494031858e001408787bb00621ccc39a89f112ea29346178111171e227a018c011021e0ec415387bb0a5e14940028a4d0fe6248444086a5113e00c456d47bb821e0014526886305560ec439a8975171e043c52686390e8e0b1c002889f06221eec468895282bb198c045c3b30762022c0ae47e183ee285a381c6190e051efe00989f88f3b163c6ce479980263a923bac6191eb5187e30f8e328def004c71246eb802635a2309cab9173909de30a82768be718543ba434b8c2e0d2a2b8c5870ae1104619384108bc30034795458f8c3e2e9a243c0130fc112060098d0288df0c7c6bc420386fa080a236c35f15051106009879c8867004c3cc43e7818e299a1eec6791e010afe21983e6821f0044163810f000a0afa1eac04304690d1e1b183dc857f0c6c1a38b9b113e030416482be868f0d8c1b3889f11020304164c96502ff1ccc39a89f112ea0b64307817e821f004400282c90cb6218c44082ab07621cd44ba8347113e030416c8953143e1524087434786222eba164c00505920c445de8f0885930014431889f0182308a163c005103d0ac6286853e848f02cc16482d88427254c4ed865680230014008895e842316dc2fe418387660fa436280f719820be204bc6650eea183c31b82f9090e0fba008c0050fe6248410888f30022091c56d4011800a24843f982110c5a0044111852f0a4a025c45d82c3172224ac5c58953044e) (ReplayFast.packedGroup 6 0xaac6af8587110e0c7c04483f5111e2bfc44b83ed0ae215ac2ee862d13521de43c287b30bfa180c62485b90b7a11542844097875a196c00180231136004c00080d312aa025c51d885e812f000c01181bd1136004c32d83ad0002034c4aa8681041e025c4a8420f8006008c44d80130cb60eb400080d312aa1a044ff420d815a34720f8c6811a3a11f45368d9712f900f65258b1e807300e401e409789d2025a069c0030046226c009862d01a6368c3f588ef123225440f888b70f5a058c3db873d0e3a1c9c1d98b1f04f211020f8cda312a2004c2ee862d19463cd46a68903127a160c1f6840a81a7000c01181bd1136217c0f88951123223bc3f580130cb60eb4000852508d60aac10788b70e061bac03a83b101a61efc3d5893d0e6a168c2de8b8b0a0e25d4106420f923223bc3f580130cb60eb4000852508d63d0c49e87bf1746176c399873513e225d44d98b41157e2e2c28385bd041b1d3410d874e83e3237c42f41078d0218944fa8107091d021632d86150c3202120dec3ad0cb6008c0de8013000200140f888b10412083449b8681143a24cc107859704fd083e6af8858841b004c002865b075a000410682c110b108363168013000a23a448687df0a4a087a104c01303eb001449841f18026001432d83ad00020c7c67e89370c5a24c42378d6310b21d1c49941bd800604e600888948047000c4028023100206f4410881b0d3e04e440b81f51032004c002881509322b0c40787b707c61cf4308848482bb17cc39941398026001440a815d1a3e04e468741ef948e07267998d1e82bb196c651831d19fa057440741bd804620044028013000a205440d85971a9a201c03a8817031f0d2c07340758c5a01d43cc84bb024501d6316801308ee02b43824023900a008c4108013000a205440d8dff1036063c40c869f0026001440a82ab0bba36dc6898074831f004c00288150d0213a431085571035025e5858ce28047206c2a4802280eb25a4407402391be2072001c0030046207c188823b1465010632386050976112c29e402386560ca440083130f16196c79b85f48007025c0088075012e008c32d83ad0082000c0c781bd0002186459e8da3109506f60658cfd10ca35e423b8bb3037a18920c7c65b075a18fc0c78b2e837b14e408c418f8c5a063c6b18d7910c235ec0658d4108ee211c25d8d50831f063c06584771766046429c89c4831f06f4065818f10c106f6065862d02c6217c3d889b308ee12ec32385bf14d221f2001c0970082008c32d83ad044606f40e480030d620f020e4ccfd117a357c1da895a837b025c02080cb037a07246b1897105d107260658951119e099443e87e105d106f604b8041004606f43168d5f0556161c4638d411b9906f601189fc80830044011804104422162020c04102ff357c45840978046207c04b817f1e4e20720bfc65b1e6e159c2fb40238022008c0bf81bd126a112443141bd802205fc01181bd0ac6112442f41bd90b211bc498417f8046025c40f415d9032019c24c8816812f20046bc881a804700440ae802300eb24d406582e91c26254a011c15d012e088c008865b075a05fc0118cfd000633a4499807516d1008e008809702ba05fc49b895b0196280c2b1802282ff196c1d68615000233f449b856312a905760088097102a207c4108a75112220646f882ab155e1ffc0c68913142a202204bc15d012e00440bf81bd126a032c71b41bd9ac6158c499417f82ba025c008895302fe032c4a8818f919e285a0bfce511265057604b8a74825b10946564097945200446f8812d13360044514812d012e3d3c4a9887d06be1662096c0cb021f1df42a68930812f0a7c2c3872e80eb3c84616403185962c345f64017928603b441040118022004c0028097002e29343f9892118a6303431c840d058a1c4c0c281810e5227c455b83430266198433184af0d8a176c36b40118062005c6048031113e001430a801100ea005a04bc017025a004c0188011012e043a096c0970062005c002889f108202ec4f582c91101043e44f882906d2199c6044097812e005c05b8031021e004c002817f1602005a087c89f000a185430c865c812f00c40088017021e1cd44ba8097002e00c405b889f10c60b644a9860f0a921d1c4ac411186ce014a087c01700620614087800500263a741dc410f93c6218a04bc00500261854250889900eb128c64c8a4680a706144f18c69077100d62da81d50aa900c60298031006a2642029c097006200d445d86190a5e00444ac8053108213c403a8a4d185e1edc39e89670222254a03ac84109e20dec2ee89e50cae0a9c55a80750f6e1ed439e86c7076e18040bc844b021e254a03ac5dd0cca13fc03a89db12a504461bd8a24821f0ac44ed4053806200d44ac801700a62934617808b93b22c02029c017030a04c4018803512b2022c43180f508d6014c3db873d021d014e00b81850262177404b847f006200d445d86190a5e14940458863124223cc3f980f502c6199430786350c6e044417c82f701ba036c07d820904160fbc3b387650ed21a5c39586bf00a61144157818f0d7a1cea088c46b13421ccc087c3b7054e22040f880d11661025e018810f006b022c32d80050c3200d459e4031802e00c4008808b10c60c3c07a846b129e3a2a045c08b002e025c29780eb8c32304204bc08b002e)) (q (ReplayFast.packedGroup 6 0x36ec05681f1183d025e0c78be1012d104624e883884cb216c412884b1602037c39989a10ea9025e04b865b16a6001447e4097812e0992206c4e1187d102e24e88fc88070fd468f43ef87de004c30a851087f71a042748e110c410fbe002865b075a216444a80990d0227ec43a883710ee0f9e0c283c1816a2f22033c067063a347c5fb83f4866f196c1d68139002602640028cfd063a22c2178c209027109960028336842712444f384b88203170c2dd87528047008c0c5802312a500fe4ba8346804700e401182c70046004449b803f0072392c6878ad104260f02073c8b500ea226201ec1930cb62cec3168101138622cc47587e30e661cd4161803d1a5e1bdc4f889b31a46006c0e28661015e1a5c2d18d6a8047008c01f80e70071042e09682c5002618b43998bab021507466878d1e81cf2aec0c74023807e152401f82f10046165c6a681d1007203d41fa8d1f0a4a00e407388b9123a23c43ce893e81cf18b40b189f101ce3972011c1d105e200fc01c8265149a1524011412d830a02d43e8410b858a004c31687330e6a1ca44f8897513660d0c5a0825b157e07ec0b084af015e04b2011c2c5002618b401181310216218447887ef174637dc399873503b2077c39489f112ea0d0c5a0825b02c212bc057869482170b143168c2f0f6e042c3d8426585e200fc0e8854907ea00e4132802309d60f045d0862d0e8e0f6610e885280470f64430891d11e21fbc011883e87b318b43a38163011620921e0cad10a962ee21dbc5850b0e214a1dac871093a21e20e8c03f007207442cb8d4d076a29341a588870a9218b41fa83b70e4611921dbc2cb0eaa2c5c06b848f112d0ed61a58511073318b40b187b70e7a0ec41d982a7030a13e21a5c3291af10746178803f007203d41d6834b149a0e640e88849066a358c7a5889c83a318b41da874502c61edc39e8b0103a10ed62a483f51e9622e416582ab07621ccc4d08755162e035c2478b4e87330d2c526803f073221247a58510873300fc1898ef0869700fc01c834b0a9218b432d8b3d073221842ee86610f6e1cf41d883b3054e0614367439b830a029a1ccc62d0e8e323a1a5c03f00720d2c4248e9d0a92223c3e5862d07ea22741cc88691d8220a44f1873313e2312427f849d0912225a1ccc5dd0c2a162c31685bf0d4e17f427f8785091226a4589889686970c4c6168d630dca160c1a5862d0e8e099443f434b90c2211c153872e85e7004c04c42f1807e00e41798013000a1f7c48688e905e229ec0c1c8b118c2004c31681630f5a1edc05c873d0e4e060a178c013000a2164009800505e10d1e6ab86b9015e320a179c2f30b2e00444b78894866f12744964309802222c46af8c6085e7004442c801105e318b43a38c6085c7004442c42c9912a2c6c00242c79c8e242201ec03d13850ac605a848681b31fe406c8293830a02d47b1403f92aa00e401f801305a6038407a865b075a18b414980751c1a22dc158885f063a39046a68b2f0c4a25441fa85830912177427f853311aa197c23b887d0f6e02b4067800f0e3a07b412d8a4c856300e44818d59007e0384149891911de1fac7068023107a003c50580ad184621f477a81ed0b5106f65fc8d1e8203004c0de403f807e2552077c9f113423a8a01fc0e1007203d432d83ad11361fb4149803f10be0ca459786270c4a35dc2c18f3312a2123c2448d1f01de14cc239800f05622bcc10a85e119a20ea4039845c807f038414989030072196c16388b71ab218644818039007e361c41e8e81030a278c15587330e6e265c34c86d50df6075c13282cb045621f452682f102022cc2163c903007e0eb41898c7d185a361c2c1883d030a278c1558737132e1b5437d81d7045632740fe80ad19f20c22158c3ad10fa375439742939206308401c427983da3bca12bc6890c41092e44b82498936226210ec49d10b508060c2882483a3361c412418f831e240424d88fe837b140c6cd418f894a127449d4107894a24ba071c1ed1c7903860088930812f196c0088b68810b136c73240398072000c0c540398006254a011c62d002607443d587b7157e19142618661084a168c100874c8007008c04b82c1012e06f40018023031e08743a283ad010a004c32d800104961a0411d8a1d123a23c445c83f5120a0aac1d881070b161ccc39b893f13421bec219844101c2038c01c822d03ba092443f424b810a2ec4009865b075a0004292846b04961524009898d0c5a0aac3f788f11172204438183b10b7216f437585070e6a1d3434d87ab12ea1d8c322821b09b1092e5a780751701087604280130cb60eb4000831f0c4e22246b188610fde24744788e11097613ac5c58d4f107d063e0018023037a025c04280130cb60eb40008567031e1a044d8823b07ea041c10e885310b616141f685f30e66259463542498b9a25f211dc68115ed08762ee82ab1abe161c7a58a4d10ea35c44be85b70b9617142fe88af0f1e347438e8ed0831f000c01181bd012e02140c78865043a087e6af88bc843b004c32d83ad00020c7c3138e110433136c109c4e7041f152c493418f8006008c0de8097010a237c107884b00ea063c42d420f8026196c1d68001063e189c70884db09ce3d72069c2770f3d0216288865b075a0214000884901a6228434089b107b1034e424862d0ace021444687c90bba) (ReplayFast.packedGroup 6 0x149431687df10b23c3449887ab0f6e2afc6a48b8b0b7a00fc3a784a91892318203dc07b0a923c1403dc03901ea008c06c807b020e0fdc08581638b2a0f8c025410b90be27f44a8407b98560c4c4678c3b00f630d2083c1070cb62cec00288b110b2357c499854903e9041e06c803901ea30ac1898c3b03961df432d8b37000901ee1898c3b00f60a340798b2c81b3008c01c80f5075a036408581070b362a6431080110c960edc4b48477015a251c0c9889b1dbe0da406741078046042c06c83ad020e00441db82650046042c1008107037600e40b18a4d0c72270c39989f1185e087c009866309fe12241f88950843f2d8c44e416380720d9c1b4889b02c626b20ddc0230216004406c83ef04ca24ba083c0230402042c01c80f50cb60d8c52686390376041c4e18733134227c468f83f1167a198c33084ff091a035c3aa85dd117105fe008817e820f042c1b18a4d01b200e41bd8c3906f2008c61685950b2216bc423810710c106ee1d680d9007203d4085837b03760d8c52680230c7e217410f86210c4e192c17084771c85087e2c88f071291080608580d9004600e4100821f013209141ccc9470497126c49e42458b36092a10fc0230402042c1fc836306f60ca4526821f044a35dc122421f80720364085837b18720d8c5268379043e24ec45a887b054e2c8a10fc023194608060858023043e0804132c59504971884108c64b12d1080608580d900720804132824b07de0e6410842658046087c08580d900720d8c1bc837b149a0f04228826510f222cc018893f0b222c2c313864b08c90f061f3885c8403042c1f7820110be0e6601c83c103260d9c1b4849b07310f0652684511279058e1b3836902c50e6643c83c1107108061cc820107dd117624d889687df03644a343998046042c06c803906c60de46168a4d0b220e641f784511291026632d83ad16360264164c65b0591112624d88b2888b24ec47689150f3a22d21c2c54907ed099e45886191386366c39984ff0eea14b4499421f81b2372401c42118936216a104c49b1285080644b849b007105762968732824718b442e88b5129214b409140eb81d60012088c65b126e15a4002410b8046196c06c83ad0d122bdc011810b0b36196c06c83ad04ad042e085865b01b20eb4344802300722c2c1fc8111149a05741008377073211f44a48dd7190908063a4884882bb30e423e83b2822304441b0889a8223196c1d686891872226c4ca83b30e6627c422e8865043e256a06cc02301b21a0457b802301b21a043a0815d004603643408b0b007204441048a4d08920df42d78201088908261b3836904ce058e60f82ab13050576104811081b304441698023075a0574241846f02c60eb4011815d02220b4c1088483194622f401c856f01b20e120b1c1110c5a008c0ae84831d621e7c4f887ab0e3a084465181630a9232fc45c80ad130d120e4aa802302ba084465180390222149448c823b916e01d449e88ef0f390846011823b0b2a0574088848310ca15bc155802307c600e4421854913c639ec4ad873903ae17742c386c704221592241c15d004608ec758879f0f5627c4786862d02c61d1211dc1110217255401c823b149a217c5d18919021508ee42f88ef0fd6246478687ab157e37a42de887d007e0d9441e415d8222004c00289370222004c00288e9121a1f7c01c8525004624c40ae88590307328c0c1415d8c5a23a448687df002600e478687ab0f6e2afc5c58d490b7a00fc3a784a90cc500fe6a489e309861cd401f874c8223008c088815d0476226a0aec02302221a04585823b02ba0d8c1bc8a4d089325441cccf4b18d2309a088c1110892226c450802300720eb42a4889d073211be2b783808893008c2248cbf05c20222232c2e108ed11262328449149a008c54c846e88fb1ccc4f88c2f12a111be237847190fa0ddc41e446f804600e45808733134227c4617885f12a20aac2c88c2d116e1d5415e80d713de24f2232c449075a09746c3838288930d8441e835f00720614224887c88bb18b40b1895088930a9c1dc873513660c266f489548223008c09c801101c2329c1848a9910b1008e011818b0046254a083c2a71225025e24e890680cf32bc20d4023807203d40118111020e025c0f7865b00cd0fee45a8293107507be3408625063a07ba04bc039012e063a1f7c93b127e333c4e140978222025c2cb8a4700450fb644b8337852620e20aec32919f9041e0888023075a041c19b8619000a112452385971261041e01c815d020d0f661bd82830ef90576088832919fa008a088c111157605721e2cd6307e905fe0bf8932876f2254009844882bb00e41db815c81df1864077415d9ab2240a083c15d0022041a1dbc02300721a041e289310946057600888fc8223008c01c8097022229341ec818f076e0fec32d8b1b000a15240ae43b7876e063a1f3c93b107621ec45a829f05790ede44887b90a92203420882ab030a244c31e415d9e9624ca088c3e710b63a2430b800510b2214c34089fb19da209450e886107da0edc0ae811087cf11741f7818f0d0227ec4be8875143a1194447883107ce21c2232c5b70b160aac1d887370e721bec3638ce50bfa177460b889c88bb0d8c0c7868119da15843298d0b0ca213742e2890e812f008c04b803888a3366460044498cb6026444a44458fa2))) (q (q (ReplayFast.packedGroup 6 0xecc3078b2085e31ccc3cf83b109620bc213dc0dd04f50bc604580851a890b8e1898a7318750b460c280b7026d0b2657b895684cb19dc3388ccb0cee33cc5408f11063a0992154c1dd128e354c42e428f81ea12842518ce7150a0cd42cd8f3311fe2dbc480426789422504544894a84cb15f412142638cee0962130c31d19cd090e121830c83eb08040fa85f084b319bc3298b9904af342c32885ab0841092e2d9828b0be1091668586510b56248a121c28f075508ee2c38aec843f0aac1dc898b04331cd40ef89b3011615b20c1c7a5010a1fcc4908182841319ec289862116de19cc29e85750b19080633d8d1483eb0c746f741838e6e1e940c141ef8b3637aa0e5c58b0377223c64f889a83171cdc3d2818a832b0c4c66a418b810a060e6a4808b1422351463b417f892e251209cc4b71431041e2678106824712743a841158cde0d340ea825880bb098c130801900b9042e194885c820f170c32340eb89a60cf409b811b155a2214073c87b10f239dc51f40e19102211c54c887081b319ec51f408b899e35b2042c6310ee501ee1688243156d01d62a9842080cb012c06181e105bd012e34b87d903b60b5a01fc1e70ed500f64648361107100e60678d1c80670aac15388630d4a2202008c00503160042011c54b010a25a2008c953000b008c01c80f50cb600fc01e8a99000a328c00881ef1a3e0fc402589691dd200ca025c023007200fc00280111532226c02580650bde02b405a8a7f1079019601c80f5007e00f400881ef128d012e011803f194622da008c023007a001401c801107c625a423c80ad0096019403a82190bde2532032c04b0cb6008c01f803d000a328c01c80f50022347c1f88b3d12d212ec54c88a100ca039c6cd89c309fe1ccc39a848d134226cc06b808705f1019601f803d00462a64450862d000a328c01c80f50022347c1f8856f1d0a022c414404b800a008c00883e308f202b44b484bb007e328c54c8039117a221c73587350a963964580882a8023008c01f80110cb60eb42cd82568023008c01f800519462a6401c852501d5001601f80231532166c1d680050022291c1db4005807e008c54c80390272004c002890d0fbe23a449b8183007e008c54c82f0807b01942a48023009600f406c8ced007e2a6401c80e1128e126c1f68897058613dc69d8d22807b01942a48039004600fc03d804b153200f407540e180ca01ec5b04065822a038401c845d0936041c08a803903260384085863f009600fc1f684f708ee1dec05680651dbd041e08a807b020d045607080d90096042c676807b007224ec4a488b51132037c22087230f660364676863f007e00e41fd8c2f022a2932085c07b0072042c0708123007b082432d8b3b08ba00f421f8d9a8247253422288988217008c02583f7007e166c08583e30812166c310853712d104460f68a4c8217012c01c807b0a4a0384075c91912aa08ec44d40e180462a6401f404b807203d4070804b17a9038601c80f502222f5432d807b1676001449688e9121a22c401f8023007214943ce8a99059101ee0118ca3007f042c01f8abb10bd00fe0858e0d133a00e403d8023021600fc07a8d1f07e203ac1f58e870556321439985f312a100fe070810b004600fc03d80d900722d8c091885d10c2064c0ca8abb004600e407a817f149a2d646174195889a30aa091c10b157600e403d8023007e042c07080d901ea048c4a3817f149a0aac23e8c8482ff38340bf84f71cfe195c00785ad03da17520bfc17f0aaa07540678d1d02dd05fe20f85b502dd048e06c810b1c1a1b2a085c10b0a92048a0aec64912d1048e01c824b021601ec5aa410b80f6008c070803901ea0fdc0b181ca820f112401c40eb9292357c45a40e180f60eb407580e100220eda075c07b004603ac01c82e3002205fc49788b10c320aac6428733134227c457840e180460c4c04480e081d700e46e4807b807e012e06c80230d0233b457b80e0807f00fc0258abb12a900fe011804b16c601ec025803f1576217c3168039128e270c399873513e225d44d982a90fd623bc44d8951068e004c6b585e30cc1026607a80ce80f700fc025803901ea196c1d68c7d1a3e3cc4011804b007203d41d6865b007e31f468f83f100f602640ca885c80f7196c1d68023009600fc63e803901ea01ec68f83f1019a11dc25d812303263d4204cc0391872026441581bb107d02664a38951116e05744d3407b8cb600e4011804b007e0eb463e80eb10b2099c497403f804600e407a807b0132369c04c846b00f6226c42f8013007d026601c807b0272004c002810680f7008c025803901ea01ec2c883f1185a347a03dc02300f607d404c810a83eb25a42a589be837714b405340998046329c426885e80f70044011885900f624cc2c88c2d1162152430c81f480f7357c4588ca71261012e01c80f5004601ec0dd8099009606ec0e5c399007106ee0e58023007203d40dd8955009716541f183850095072e0e585490cb601ec58d80051136217c01fc525007223bc48c87eb1e1a1eac3db8abf1a922e2c2de803f0e9e12a45a041cb8376008c01c80f507ee058c01c85250cb601ec58d800511363a1c42f893d0c5a23bc48c82ab0fd6254478685dd0f561edc65d865f1a922e2c2de8507007e1d3a0ddc65b00f62c6c09c8111000a00e4083c90d11d2) (ReplayFast.packedGroup 6 0xf4036802f016e061409889590946125c133890712820e8c1ce8b6b08b6144c52680830cda151429e85d90be216ac2d9875f011e12ec2d0865100660ebc39a8739067a25d40bd82d10276314c08f8121113e0de4440805b00b228444bf8241040e0a02019c7f5075a00cc155837f04da218a017c18512be00bc3198a4d092e0e74785406d931e00f40708a890a263c7c1488185075a01b41d381730a7501b6036824506ce0d8c4408115054e1c52070c18511762484479895f09a60ecc01787330e6a183c303862f0c6218cc4d0833d13660be4168808b01ba036c36e812480db137425c83490ca5015e5268633005f00bc1d9403d807a060c02b8bc100ae01b4070803d032a2fac5268c5312f61cdc4e180ff10f60df410186510ca6139453b40ff98a625ec39b89c30e321aa415482a7075e2f1c07f86211946160c116885c832b0da41ce825880af01b4070803d032a210412184ed09ba20d402b80e1007a2a242898cfd073a3c7c18e882d0bd2209462982f5055625ec0bc8cee84870b4c1d680f50ca6193c121883904ca0dfc2e885c9106a125428786ed10623c7c1d18b0b0be109961ce826484872dbc5448513195600b45b5809d0a79065603680e1007a26ec4fd837d149a314c4bd87370486065424b80e118a625ec39b87190d5200f41d68ddb075e128c07f8cfd1b1a23fc18e8583193e216c60f822c8487220415383af02f2263c2788ba8832b13c45b78a89195600b40ca406d81c20b4c01e83ad01ea01b441588410846163c4bd88390e6e270c41d82258416062e0168b6e80db01b46e3806d044a2faa036c2d3075a03d427889fb0c9e084c03682cd04860f740c5850f0dda3c7c4c0829108860e9c0b485428487125c49e418b87ba062a112c3ad05a611fc14742139512144c5d481691e3e0a441d341f585860b14452406d80da2502070c03d01c2060e33b8c2481c303840c18c0883971464109418381c220a401e81f5113e26ec7bb82a7076226ec7bb82a709e2193c2db87cb0e721b1c0c1884903960894620889a844b13c428786ed1e3e0e8c2ec897317ba17fa0fac0e1113e1f2c1d680f50416310a070c0e1178200f407081f506f61e843288d0b09ca16b421041f58cee2faa0efc169074d062e2e2842081c300f433c8a9f108219e454f883d193e03844188b6f082103661948ce680af125c41c403d80ae00f40c580d917d6302425080bb11da24543f381f50e6a25d44d984a315ae022c480856d03be328c42e41f589422e8c42e816d863a039e0348bc681b3062c01e80e70cf606ec0b68b0b03ea1cd44ba8c53149a0e7406c8c4a83eb039c33d8b0b0402128c1c2416d807a062c07381bb0cf603d4112873512ea314c526839d01b219bc2d881f50be2090c145816c844b00f40c580e7044a0ecc0bc82f5092e0bc21c2cba310a50bd633d86210a26182c5b742f19746216a112c67b147106ee25181ba8307354c44d40e7913e210424b87f311e6248405d85250022060c39a897513662b5c629808b149a15b41ce81e113d6039a0c1c8f307660ec44b28181053a22040c1897b18a62d220cac1ad16d5062e01e819503160894167cc110942226447689150fce120421180dd12f61cdc13d4225875a03d433d86251d720cd2105c67b0c4a367c19a418b875a03d411282cd1822128444c894911da24543f3848108460374389897b134210cc105818a859b19ec6c686250b360cd213dc3e9031508965e383f516de312a0cacbeb113e22ec03684811282035c29d4115913e108c45d406d913e163c45d403d807a015e55480571815017615582050b0e2b9c20a896b16060b3c16680dd0bbe00ec7374057981e2dbc0708954807b2aa402b803d00ba06545e0405d832a01745268633137201b4658405d862637c41ce8361069a25b4615403d892e2aa401e883917822dbc070883c807b015c554803d1b8e304400ac22309423a6c00a83b10e662684251890119262c2c2c8848f01ae0bd40fe86690b01005611188ed122a1f9c74d89490762161c10287330e6a1cdc4d089b30df62b9c6a4808b010a005416782cd12fd00f602b8aa9044a22cc15583b10e661cd44d0870b1366022c042803d05962b9c4db403d91d624446a4868f0d661f943f1867b149a00f46bf811510f22a6c2df80830c8639d402e860f05ee09ec17c42259552015c23583c1149a19ec5b780e10c6600b431085830a26004415583b10e661cd439c89a113661b1c6a4808b010a191425e84bb116e23bc655853d0596104c0bc897308962b9c3c182750a16204a070cc9f1a1d015e02b8aa9104a0ca4251822480af2aa402b80e106c2293431989b9032a31d415385bf076226d46f240e1832a12841d540579552038402b8361149a18cc4dc83ed070a0bc442543858cf618cc1948a1b116e0bc6230839880af0bc402b838508c6212a178c67b087e29341f3884b0f82214442a82cb0d5e0bc221fc67b07ce212c36783ef854e16fc1d887330e6a26844d98d85162d0f9e4d582830b36048a070caa90942128c1f3836106ee293457280e087cf0f9c02b867b0c4218945b78be506520fd464f885e87db2b9463a43e7889e216a1e0c0d90cf618842898b6f07420e7c336802d0aea13f2036c06d17d90ede4de864287571b4442e430f9be20c3c3e143998596187a1c2c1931372)) (q (ReplayFast.packedGroup 6 0x5442c8e050c41019e03380231552211c18e8cd510f6040603484a510e103ae1ce83b3149a1cd431983d680cf2aa4011806710ca217c2df801510b21f04428885501d6217472f87351366191c25d804b10920c4c06682e90aba11ea075c67b193e287442983f516de0872033caa90046019c705831d1aa6153433d80690f2616fc75b406780462aa453d831d00d2019c72f87390d8e0a9c18e86270b061814229890280cf008c5548a7b063a33544a3405b8e9a18c46b5404b8b7e0a9c72f8ad90e6a183c318897513660b6405c804a809b064c0754023802a008c026867700b60eb407a806709ee04045f7867709ee1d0467141018cee193c7028a8480cf0054011804d10b2017649885971509016e3d084f707b22162026c023110201344a58015026218fc7418953002a24d44b48eea809b005449a81310c7e3a0c45d83ad0cf229f43d08213149a227c4a08e930e4226844ba86c90e660b2c00a89350cf225f402d88f312421fcc2438b1f017202bc0ed869712a6276c28784b9054e046c1d7833f04821bfa011c023009a0172025cda10c86191c30784c90095017645b886b00ba1122025c74d05b202bc025405d917a005445887cf032603d42df82a7197a12ec033404d809a21f40268023002a21dc07a805d093621e207fc1c50d190176706806709ea138c21d404d80462aa4026805d18b103ae06f806c80bb064c1d9805d0e6a1ccc4d089751136132c220405d9576064c1d9873313423cec0758e93122223ac153805c811f050c72f406792d206f2026c015009a21dc047887c809b0134432832900d23ada026c01503260ecc3998735134226cc0268067139e2932047c0cd08ee11e427183e480cf023c42f87250835013607a8859011e0ca452682cb0b7e39d449882f700d2013202ec193190a1cd44ba89b3163e261c6d081db03c202bc34b86a11ad618c4080897f099232f2011c015075a03d403380230216017452681150cf603fc310859710f903fe33d8ae501fd017632d805d11f203fa02ec65b01ce00540478179075a03d402e887710f613ac1668cab0769017600a808f0242226402e896501ee2af2090c1790cf6048427586211956165c1f7893c824319ec00a890d0fbe23a444a8121125a2dbc79986208243037c74984870e42268405780b912ea048204bc5971d55008e4a98227002a24d44a580230ace252c04b83f51df5017602e896482431ccc02583b1052e1bfa07fc6210b2e2552033c3ad01ea019c52680ff0242049442e833519a9049608a80f50cf618842cb8f331a3e22dc16583b30e66268458b893c8243019c07f8015024221646c3885c824329341948cd5022b2534572887a809b07f402640ff802a24d445d894b00b613ac0368d33113d019e00a83ad01ea019c07f810b90b2362442e40ff8cb6005404780e101cf39c43108597116d038607080e7129a226443d85bf054e32f41dc84bb0e6a25d407dcd3b130d039e1d680f50cf6188416685971e66347c1da82a707721ccc4d080e7114203ae1f7889681cf3a4c49e40e1802a21dc49b892f07820fbc496408f86c20ca41728b0f1e2d019e00a8863126a22ec4a5805b00ce227c036c3b300bb268c220405b81ae037c29d894080af15cc2cf403399b600ca01ec51f04ae19b2017c519091900961758b0718d9005600a8011180a0054008817f0a4a00540088961004a228c0178867007a23e41648011002a3ab201ec0bb002a004447b89290ff62e8c10c86d8805f009401780150022258418e8edc805f005400888a312c20eb407a88bf0902035c017896319fa291c19a8f33091d00be211897b0e6e120406e8015002223dc49487fb04f5009600a801112c20094251890b194e255a012c47f0a4a0054008896111ee24a401788f9007a219c5d187330e6a26a44d9808b1a9202143958743094600945bd88bf12ba2cf411d403d86523b72017c011002a3b144b040158942016c02b802f007a02dc0c2801111da24543f38899002a2fec42e821f11f22bdc4a3401580ae00540b6802e80b7128401780150626015c0088bfb01121f5c312401580ae371c02b802f075a11fc00a82cf051e016a00ac4a108fe01b402b802f002222d4047805d11f2233c00a810a811f2c2c5fd406d80ae00f403684a111320a4c45a406d80ae30c402b803d030a01b425088b510ba3a6c2c38205075e2c0c39980fb13421052036c057005e0ca4073405d80ae2f1a02dcc0b00af00bc33d84a3092e363402b8b0b11fe144c7264057805e125c02e8c9f127a00bc33d8057132a125c02e8c9f1b1a00f40c2805b199a2a241ce8a4d181a226a02dc02f0cf6144c6c6849700ae01745b784010a7a12ec4ca803d016e061460e81ba80af00bc33d86251b1a125c251803d030a0eb407a806d066a016c019803d030a125c01784a31b1a01b402d846b199a0f0402b406d8b363ccc5b8405d87ea2dbc5fe405b91661f8c475893f10b60aac1d787330e6e26844d486fb00b900ce33d851316de18845448f1f07ea0a4461e84010ca215141b181de805f00bc01e8beb016e06141d98735136600cc00885250cf2257c26987910c8e39ac24b8a4d0b7e227c1ce80ea80673094070402f97d600f4036802f0fea00cc251849704ce241c4a08b6b07e2116c2898ad10a7a19b42768f1c806723cc49087f50fe6) (ReplayFast.packedGroup 6 0x51c691885c809719dc73c86510ca617242708856808f2aa4010867714722aa40108023009619dc504804701ea039c1d680d9009a0fec24d83371165013633b897d059a17345f04047809619dc0268a4d147219dc50480d9105203d40738887112e0b2c023404d8cee0d9c6688b571cf2194c2e4840c8097005402e4047962e26841cd402194c2008402380eb1551011e010804b15510086029802304ba03840238a4d03ea01b401088a90f9a22f409088b4804301343198021013206040c980b9015e03dc47689150fce24ec22081010e4226841a0897513661ccc16b8d4907d2267a026c94d009a250a036c053008e29340708aa901fa36342cb88b7013205b46ad8098804301b401080df11d6025a04cc4870042037c06e8943122223ac05f404780a603e40708aa901fa008c04c81251872011c1fd812302db02d441e4125875a0b4c07a82cd1b1a165c50b41239ec61122023c1f30b2e15241fb818f07c6295c2b28409008e379a04cc0f900a60b4c04c40f980462aa402980e103da03e40f682d3075a03d416681230ef503e675a849b0ef503860298aa901fa196c011825d01ea050c33d80e1149a07d409281931a4602b423b84bb02da22f407c806c82db26f40fd412591f222d447689150fce18cc04b8181017e02b407b8477088212ec6e140e1955203d407e81430cf6014c011827918720fec092816d01c205ec4aa40e188ee11e4507842f01c213ea0bdc0ad1386307439a84cd12ea261c415416d8b3609e40a1867b03e6173c4b484fb141e038668f802f096a03841d080f0824b2aa402980f5028619ec011827907f6074477140e182f628da029caa901ea038418e804b141a014c533404b863a18943138e0d1e66012c24440e1955203f4011816d024a0384554802301ea33440bf88970936226433d86210b2e226a0bfc3a1028619ac078848c82db22841948cd500d20b1a092caa901fa008c09280e1949a05b40bf8183065203820c1c8871132225c1658193166905fe33d862119aa166c19489e082db03d40a1867b02da05fc19481c90c4d05fe44c8033105105b60b68477124a2f342a5889a82db03d40668d1f0e62153444d4125955203f401183ad19a205b444b824901ea0b34092416d875a334407a87cb041605b423b8479085e386450784fb0a3228dc25a848902f70d542bd824f0be105b666880f51c32033a0a1c7411d72100a090c193012d03f609080ad002a24dc42c88e90fbe2aa4011825d01ea050c6d7883702da293407e809682db00547534143802a22541948a688243005449b8143024224b424d8015024224b45548859063a24bc0f7840a8243008c554801510b2048447487df04ba05b44978193012e0c74526839d15e61df20b6c31d04022dbc0f783f482872aa400a8859024222c40a1892d01be121a0a1caa9002a216409088b1130e25ec39b80f513860b4c1d68225125d048600a865b112a0ca400a806911fa18942528a348217146425c89e7005d0406162863300261cb439487330f3e0ec43218b2708ce1b0205fc2c50c66096c01e871312f61ca439b87a506860ec45528642812f0b1431983b30e661cd4394897506820d0c12d8989038e029405c868c808302d44c34033967226d44d3402380462aa402086770cf600cc412884710ca02fc42e40339552010433d8033063a01a40c78e41063a01a41fa84891c1a012e3358b6c80832aa404b80330046012c080804110ca217c09083ad02163c0c27484e110ae1714328898506fe33cc33885b30a3e05c43ee41218f8603d417140418202211c0118825030a2aa401982a70b7e0ee439a8975136626540208848822b126c42e410180962aa401980eb863a3354070c069031d014e187800e80972aa404b803301ea189418e8313009621940a380528097008c55480330c4a0c7441283131092061442387c110a2215415385bf009603ac65e885d0976082204bc015155200cc42c80970cee140204bc023002a20dc43b865b126e025c51a80bf899a023a04bc015155214a40194041816a39f201ec1fb1382096a019c023002a0eb407a809710b2218c4258825108e061402088650066216c1538115007a0cd4673403d8cee0d8c676865304c613841d0803c806719dc1d680f50c4a0cd4019805390ba12945e288528083008c04b8825108e0614431884b054e16fc02987350e7226cc3638647099a217433d86210b060104289885b01be019a04bc0bf01c2040433b8121150a166c04b8a84824b12744474121912624f208acb231499040607a80e783922a12070c0bf0046220442080e112a6005449a8ee51dd903861538015126a03844a9867909d2194c4be89db151a0d2437640e1802a24d4274867911760eb45268213057a250205fc023002a2aa405f852501c2039c49b8883054e04044508e7b12aa075c2cb84a5121225a41f18a0f0aca10d42eb4101865235e44aa40e7899a023c43584cd011e039c149886881cf1334047832902010386421882f0f7a20cc413804b0b7e0a9c72f88290e720ca436380691062114c302883d0b0a2b1a05fc0bf0cb6039c0c280e106520452070c0e1024a293208ac06919aa189c07a8f331a3e063a05fc83b0cf618842cb883c80cf0ecc3998735134226cc73a80bf0c85008e00a80231552019c130885909ee217c085c6770c9e)))) (q (q (q (ReplayFast.packedGroup 6 0xd521e0c2db076f0cf421043b585e219b21d5c2c90ca50ea667b800e830718cc0c140eb8c7203aa084c32d0211050e30c8142801b0c54006404780e6011a1d3c5250d1106fe29281be8737149427d43998a4a14821c7c5250a3d0e262a28c72870b14fc639437f8a8631ca1b4c54118e50d5629e8c728693151c63941b3836631ca0dbc1b718e506760ce8c728347068c63943418a1a31ca19fc4df18e50cf626e8c728677136c63941b5836a31ca19bc45918e50c8622d8c72861f1454639430d8a6a31ca17ac51718e50bce2878c7285e3144c63942ef89ce31ca171c4ef18e50b6e2768c7285a313ac63941a9835231ca0d6c1ad18e50b3e2788c72859313a4639427f8cf231ca108c68718e5072633f8c72835f06bc639415d8d0231ca0a3c67b18e504563428c728003373c52986230d020002067c59b04fe0722000c1150022004c000806d0592242c0a382d30d12255c108815d07c611e44ef80ce859331cc08a80130002004474b4147822a0044009800118e6208c76180110592258208ac11511c223743448af7028d0456470811500a6237208fc359023d0b3669d825a811725d44d98247163e02140458d49122d0426142821702121ba2163c32f13da1892104c20919210abe2db897881470b14319801303f600f416d879f13421ca44f880a282b318cc56f8183076e056407342a9863e0f1457f429b8652099214bc2230045073e0e7800e823b074c182407b80f60472149c18b07a1048e1518122851f0cb41df830b01c90a2e06f8754823f070408f819f04f9065612981ed02dd00360068194838300340e04047801a011a08fc00d023d0a1e0068ec084c700341314285801a186a072c00d01c902ae00680aa85030034646427d801a2c5213dc00d0fd1062e006838e826b00343af4099801a2daa040c00d153501be0068a92805b00341424029801a04d2013c00d133900760068080801f003c006c00d003a1fd4014875100de00b401383210b2a1daa015c2cb19e900a6006801d0f2600b40148499091e1dea00ec7f5001a00741118098803b00343fa8029004e00ac2f3878b03161d4400e82ef005a347c24e877a831700343b587f5194a00ae00687f505da00443b0867b0eba00ac3a88af70ed500ae00e800d05da00443b0818b0ef61fd433d802b093a18943c5832b1b02299a01ac5670069092e2b3824a84f33de478a40f98ace03e2136c5671879099e2b38a2a84cb35dc78a426395963c52130cf431e2909666d18f148493374c78a42458ace0a1a121c5671d0d09065598f148477349c78a422b919e3c52114cd631e29089e4f78f14844b287478a421f8aee3c5210ec5ed1e2908662f48f14842b154478a42138ace167a105c5751e2908262b3843c840f159c2f842018ae63c520fec567133107d62a78f1483e3159c1fb41ef8ace16720bfc56707e9026604c82ed00221d8433d8b1100461e2a04ccb1d0fe901e622a860280ef10b4221402b8fe215243f6401d82fe07bc19d87cf00f201dc0158029003a196c0f8401d803a00343b082ed0f9e1fd40fa831f0f1602643c987ed001a1e2c33b8af71cd90266037807900ee0054516800d0ec219dc4be87ed143a0f742e280990e9507d600e8ce70fe9007600e87d302ff1f3c6f883190fe900763fa800d00221d84037807900ee07d43c58015145a1fe40f786330f9e080418980210f960b1410387ab003a1cd44ba8b94803b07bc319800d0f16081c3d586430c8a10940fe8015058a004c3ea87db003a12c463c82990d3a1aec1a387110e26278c0bf84d8840f1f543ed801d190107f60f782c50c661f543ed801d13861ccc39a872912ea26cc1a0834703fa190a100c1f51c1a1f3c0158c3a83fb16946b541f58f9e00ac0148d310fe907c61d4830c83df1f3c03c807700de2314014802b1e221ff4006830d070e00441764099883e0262005c6390015077e1b98e2883a313140fd41c980262a1452c8000838f069c1968a48838b0aac05f41c187a60f3415d8134837b16fc6ae418186ce060432941bb9ac21ab20cbc5bf17a106561e983cd072203920c7c31b042a0f543ad41838686275c32141818d061a04553800082ff12ac4e841079b42041c042874c82fb12dc4bb4173899a354208fc3d3079606c409a411d8c720d0c55b811d023e2f620b3cacd03f501760b98dbc8017017400d8ab7068619842d381c7014a002a051c05d00361d542078ab70cc2028c0e28bde8207040c0b3407588e60f7c03a417b81ea008c4a2896101c2219a0b6c2ad0455014e0b6817b09d21a0432780530abe1934239417b82da16540a3416d82da291c0a3416d8a96381c4b4414791b6234c24c8abb11b1050e31c8660824b0c7c0768a808247077411441218b920e2208ac2f311c904062298ca881fb0ab414d8a1081f30d34125866e81ef077416182051c5d03ae1a181610cc5039e157829d032d026604c8d050dd9038651c814281b3130c1d883b302fa351205fc18d077102662878f1e812f165c5c9406d802224e400a882280bb0d0413e866080a7194c3288d0b09c21714626404d882e107c2ea404b93520702023c1b30c360002011c01501ea008c5548021008e2164026885b022a012c1bc86771412033c0f8404d808e008c0108aa9002a2164025837910920d9c52682c50cee282441280b501ea) (ReplayFast.packedGroup 6 0x8440040978b2a20540c68011104635341428f65100d021e01088011016021c15386d3099a004441181cb101e0f8c6518285197e025c40380ad0b6e0b0c70f82d88397202c0108801010e0a9c369859703e6152c2e7842107f2165c40580111046353424c88171a1e072a043c4cd031a0ee404387350e7620544d9876f0c8e05cc2db86d3012e32441f1817f101e114c29884991be5008640582ab010e008440a4087831a0ee439a89b302e61b4c26686470b6e021c3ab8d110f22275424f8007149a183440781f7083a16541ed85648043202c0c682ab07721cd44d981730da6133439d876f0022208c31f83bd101e0f8c4b48479004202b47358006877b0fe424c8453102e14c427f8ec684ab165c12a801100020ccc54342ed8b0e177422984570a0614141764287850e1b4a1c9c9570687004446e407d8c5a0b2c3aa807d06850e464bd87a50e261ca44d082c30c5a07ec4bc87550992057a1c2c5bf19690d2e38b8988863700843694311802a206a181c015021d0bee30e82fa84670a8c39741bd837a345c40041bd903620844038af7101e12ec229858b037a1b4c18d823314990086181831b149a00841a5831086b3269c0ff8c908697064c155834b094a24244aa8595192230b401588bc869712ec64a431186220d2c2b18a2286970d2c40d429780462002010c31106060a5c010880106970cac696429786220c0c14b83590696206a1acc3291a590c6e1af800f04a61e8c0ca430386061c3a188c1eb001d0c2e0c983f7107200cc4a1430386d60c945f4800e860305fc1e242098b6e16fc10486d2859f1314320409d8c3a338204cc2f30676027404c8670856b0d64369419f8f661e9430c8b410c8213fc25d836882eb01c40cf81751b790a4e32785b71ace2d7a0ffc7330e6a26844d981fe851f2d5c36942858b360a5c4f4862681cb0cb40728285072a0ad41e5428d86e61b4a135c6831a1103961e683d3072e03920d6c363075506760ce81ac847b2f3c15041b582e20e3a0d9c3490cd60e1204fc27f1e0501160da8045079a0f4c1c983910316027c0d985230691052626a84c3043635240a4423789e6193a11ac27f059e193a119c1b7192108c62c38b8c845f08141fd4217842218820f4c2111851079e168847280f71384239405984222be2023c0ed15fe05fc2468afb15d2011c14681771d9d015602c8055059601ea0f2c31116ca06c600882fc8213124c00fc01f15fe007c18d80ed0e19010e0a389b0803f3d1449e400d803e00344c9831b00d10036117800c803f0c6c00f80ed0085007e20581090362007a084c00d0636085c07480e507f2098c0848a4503d22a42084c233001a0c6c08c821701d2039408482311d3200340f3831b1af2003405681d713621a0c00781e50805042618d8a91021108ce18d821701d203941198301047a00341fc8263063607a40f7c2110c4907a652281e903dd08ce006828f042208be52281e912a5085e18d80438dd20a1408b800d063608bc021818b0605042624c877a801b042410b831b022e003408482350636010c1198292842f003410b8235046d003611a8109001a0c6c13580e5077a0c2a11bc0e906022b4c00e4109846e0422147c31b07a236a40724235944e0c6c14782350817010c00fc18b003d1026259838e8807226c4aa88cd10fa16fc3cb426b863608d408480430525041e1688cc880cb26cc0328106836706cc1908388846f0ad414241e783ce003a104c2b70b2e0cbc0f9826b041208da0e0c21103810ffe1ff888487f7004c595416d807605b21fbc2cb16690fd60668338808f2d9c07680470e3d0196123806487e30b2432743ef99be358414c814083972de40e541ad835a00721f6c3630ca1068e0d1830f071106de1658cfa80df068c0db827d00de0f2a1f3c2070cd90f7e20b841f0ba50f660d181b700390f5e1918cf70ef90c5e178867083830d640e083cb036e00a2022c0ed062e06d408b804503162bea1eac075001d00de05a803686730b4423b400586720014427425580a6235a02dc25500b5022e12a808a82b309540ac407b84aa01ea0ddc2550375039e12a80e6820f095408340fd84aa03f206cc25501b1062612a8188868309546a2433f84aa35520afc25502bd0c3612a8cac85db095436142dd84aa2842141c2550e55085612a875283db095435141bf84aa1aea0a4c2550e99050612a869c826b095459340bb8176340416e4037854607746808446806b0f341e9839104f900b606383d507ae0a0c063880b09420ddc17681eb005a00d401b83d903da154c21084390856054c0be8384806f0b8c2a98c4c805b031c40584a1028a213c17681ed118207ac1bb819d035a00741268269026a00b410a80370cea0c34337403791ca325c4538c9b11c100d617681eb06ee031c1ef88d9006a052409e8037068212e201bc13d028a052425c816b037e026c633403587be031c405846b09420bb40f680c7067e00dc46c8341067e107c20b82ed03d60ddc2a68215006a12e42e98140806f18fc01b43df818e125c40543dd892e23621ecc54d042a00d42a98b0908410a0e06383d707aa0ddc176828311c10f5e063801514510f56401801510dd0f16178848884ab1cfc48c4165836a044a095c33b06d2003c23b809d0972032c06682e102ca04ac0dc801d04aa2e5a04ec369013a)) (q (ReplayFast.packedGroup 6 0x72c019409d87ee1daa019c70f004a00cc4aa4025804a0cac63782e8804b01bc0468c6f004902361408930804b1c3c037806d004a072c33b8268804b3274046870f00de015c04e8317004902760108015116224dc41b84cd06b102363878057013a005404681cb062e1b8c71582810043208401087fe813b01bc498885918de2bd2046c5c110020cac046403386ae293402b803308e10246008806f00ae01b419583ff06ae072c18b8a4d12c600cc422406f881a01bc387807f853a01fa037c06f036102061fc800e80eb0ddc210406f84c60204037807508160fec1bc826680eb01bc131805700ea0c5c0488c9d18de07f420c841f073611da048c26300ae02040378075062e02740f88357138a0eb40538aa102c60a5c04880cb099a0d642248020814f29344e280f9037a11da04ec9c501c211dc23c8621085e1564109839b07fa2de203ac06f07ee003a037c081138a098c02b800f0a9a042c189832905c20a5c037811d00ea347c12181bd07d6064c45b8205013a029a08ec081001e042c17089c506520a5c18981d50aa61534066826300ae04ac0ae8353073e04e41f3406f881601bc553410b81021892065ce4b1041024641884110ffd020613180570cee0c6c23b80cb001e0204239807506260474616866b09120ff40bf40759a3e05fc08580748103098c02b8677063611dc00781d303aa15340f580cb019a0484189832905c20a5c095815d02de02041ef8285012209c2095ca4d036e22da090c05707f230ec1ab8a4d103603e618588b680df0ddc78940578826051c02b80f90c4a0b840378bbf044a285a037c413028e189419489c500de015c1ab8a4d0e1e0c4c0908207116d04860a3829715ee05fc1e281b71cba201a07cc06f0e1e104c0a389c500ae0d5c526806f028e189408780150626201c1658329052e33ec0878c910501015e0378413028e105c19580f90756015c181812081f3104c0a3841703fe043c09580f9149a0654007412b85e604aa07cc0f90826105c194832b07860a5c0a383130602089445b82cb17461ccc4d08b1710350c061e180f90826105c194832b028e0c4c1038807116e2bdc72d4207836e0a5a07cc3c3082607fc087841706520c4c13180f9149a081c180885b036e22ca103c1470c420ca41898213028e188449e83c505e210041fe8389091a040c23c40f984c6104c0a381ff021e0fd401380f907420e7c49e83b51b62081a1e1c06f0e1d07fe03781ff002a0f7420b806f07860cac14083018826051c57b8300878701bc00a8413028e2efc31d41ff882e0cac189880710420ca4400806f1016104c0a3881b044a06dc52683c3005a1ffc5d184d303fd105e2098311828e1892140c31111b901be2098147064a0a7403782808827104c20b8624883b0a74173441788260c4c1958325082e10742128225072510960088823121605fc24e8d1f12891076209832515ee0e4a20dc253001d105e192870e882b00b406844138422103e0d8870e881b07ac007425d80da235a090c1210da5013612e804c80df01bc369440b9a321b4a071c0e30da5100e69286d28383070436943fb93e61b4a08fc11f0da506560ca86d2806b00d436943f997d21b4a0efc1df0da506060c086d287ef1a4c36943db99e21b4a101c2030da50f4654586d28787107436943bd8b8e1b4a1d4c3c30da502ae05586d285030a0436943a58c261b4a13ec27d0da509ee13d86d287072d0c369437d967e1b4a1bcc6e10da5018603086d284a30944369424d849a1b4a159c2b30da50dde2e486d286e709742ea425384a61b4a1b8c37d0da50ade15b86d283f309740fc41cd839a1b4a138c2710da509be13786d280c7018c369436b8ba21b4a1b3c25d07050d962e686d286bf0d9c369435786be1b4a0f5c1eb0da50ae615c86d285770aec369434f86e21b4a191c3650da50c5e1bb86d2853b0dac36942938dea1b4a148c21113890a1623686d284db0a44103411182221b4a134ca410da5093e12786d2846b09a436941b586ae0c8c1d4412186f23464329833d024105264d9814882bb0d3c1a6824b158206d433a4087903e021c0ae8a7483ef114c2c582ab031a071439c873b0d8e1dbc79c8b5f0bb216dc336864f03e713fc62240878cee1a0c043415d9036207c0ae8af7101d057640f81f30632202c008882302ba200403d858707f205fc0fb8cf30bb23b520fbc07b103e0c6440580111046057440082ab074a0bfc1d882930e721b1c68985d90cda123c20441f38c4a207a0e5c3790da5057640f831d02ba339c411415d903e0c740088a5b1015050666c8cdf07620a740a0409f83160f2a043c8230022202a03dc81f00af206c0ae80570da61734043405782ba072c40580111046015c40a82c907e2188440d809f1652157c03d842080af057402b880f15ee206a02bc1cb1016004441183f900ae32440bf8495078a205a02bc1f307f226bc0e5880b0022057441182f10c42339c33689e900ad07ce12e81cb101600440ae882305a6125440b82f1062e1884336881b0522072c40580111046339c0ae81f3044a165c1368335046a2612043c0870c9d072e0ae81cb103607ce3298e0f0781072e52d83730da60dbc402815d1852201c19788010396089440d41cb840a161c04bc1230df225d45b94087867a0b6c79e4021810e20544e9880b012e) (ReplayFast.packedGroup 6 0x8ea066c33b08ed0316466893d051622da059c33d0c9d025e081847680cb25d403240958b7e1314766864680b30334567400586260c940028059109d02262d6837280b30a5c17e40539a520bf2023c331045501160d48ace804b3b6c567400d881e003402c4017851a077c06283b70ca5001e19882110c562eec2ca846910be160c3168291000e009445b80450466047c1a78a4d159e0b145c8400d85fa003400b8331008e001c044827900420cc436f87eb10be012c52d895480970a8c31685bf059e06bc353404785fa003400b833108d60b4c0b78a5b12aa124c49e8047159e03046d687ab0e3a03544c38095116d011e0b7833114b62554262862d0026069c3b5804b015a014c3cf87ab13521c740238b67130e22da023c105008d014e26282cf03f616fc088404b8662069c52d89550226071c076885f116e098c025879f1715011e08b8049044e123c2ee82431a35005e00b82fd0022016438740258c5a246a00bc2fd001a004469b800d002e324403640178662003400b84c505fa05fc7a086270b06127c48182c110a6123c07688ab040a034c5c54017802e0f84207401785fa00444718955066207bc17e8c9102fe242407a849912860b04247886501ae005c45e80250166001a012c2050bba161401082a31a2609dc3c2400d804a0034023833114b6003462c404f840a025a023c2fd0022238c0298392804b003417e80111ba2011a006c40f00b2003402782fd002200941128af911b9009601289b105fa0044312832b0662222c45388dd109e1884008859502fe234c24c80b30f362362012c2fd00220ccc01286290b2e2372027c00d05fa0044023caf911ad003631f83a70662011c110863f074e011c0068a4d009e050a0b7c3310111050e00381b51261003617e80470fbe18fc1d383310c5a05bc00380210b7e003442c82a3126208a41eb86a706da06bc0b98ace801b008421b800d05360db445885dd159e050c2668a951aa105be02382a5008e18fc1d3804f866224c41148089008e216417e88fd02fe1264496848f01ae03b405988b0808f18fc1d3802506620bf4027862702de2eec0448615008e217c3f588ef116e05d400388fb004105d610285dd0c2a0cc431385830c5a05d432f84ff091a122406b83eb198e08ba0bac7b70f621c9c071822f159e035c6ba416f8c7e0e9c1988627004a0bf4316816f0426098445b89f7000e1e643cf8a171b5a05720b7c02506620bf4316822902fe122427f817518920e643d88b79136633246d68ace809f18fc1d3802505fa013c19882fd0c5a063c32282fd0f3e27c47a48499192203261158902809f0cc4316885b127a08a40d88c490f621ed44d986c702de16fc6d68acf1bea03240d38119171612ec4b4837d009d05be31686410dce05bc1f188fe83630cc411485870bba18543f1862d0362149c320879f0f4e26a436382ed0bf506c63f188eb0b7a16e416a81af1b5a2b3c064891e835f161c2ee86150f3e1e9c4d486c705da180a012c33105fa18b400682590c2a17740c781af0b7e2e2c3cf89f11e92197c27f845f004a24f452682b5041106be316864104b20cc43d386c70dce0b04053418f897613340c4ccc9159d05be25d84cd08ea05760648ace829306241dc40d98e6e1e9426a80d882730d3c5674081865e0202095c339159d007e24c801e82430b44567411d858a18cc1c2405b8556321439a897513660d1c6a48d6f00b5041e0838ace82170e946f640f9854616fc62840e392ea0522070c18d179103460d78ace818b0b6c201400983c6002406240cb84fe0fc2059c2c3138d02761088bbe81030adc0e04071894a206a02ec07100b901fe161806f936222da036c49f1205015e26281d1007a1eac059873d0e3a06ec4c4403385a206740d9402d8942206a015cbbf040a0bea012ccb7028622ca010c02b17ae1c3c01589c5004201bc015810f002a20840e582691035008631f805700de00ac0878015004a00b401989c5004100ce00a89c5103500ae012806f00ae00cc195832500da19dc0158815005a008440d402b80ae01bc012803306260c9403f832910b2235c15581930656020462e883701c6293401584d680ff01bc019832b064a1054012406d80de00cc1958325004a105412e4033804a01bc019807f019601b4068809d01010346037829d07f21df406884a100ad034603f806f019601b438782931035032e03f8033004a01bc33e80810196034420a881481a30094037801519720342065c02500de027666b80d08103229c4588015100d01fe019806f00ae0204383807f0e1e004417e8069013a398c458409d8eb60ae40c7800e810302043418677081d0206019806f00ae020445e80cb12a90206019806f00ae0204387809d1162127c4558089116d02760378057001e0274065c08905523cfa04ec06f004a031c02b81eb013a2934498885f107a07441558091831a281a040c29d05260fe43b54033806629341ab8080806701bc08780330e1e024433b805718b207443d5873d1746032c3ae849f0471032e019870f012219dc62c805703a21eac39e8ba30a9a217c24f80a780d2240a019c033004a01bc02b829d0cfa1a0c1fc8e3b0efa1d843c687310ee21e44249879f0ef627c43808bc2813b0d5c172403381ea009403780d1062e0202012c025064a1072012c025013a))) (q (q (ReplayFast.packedGroup 6 0x24c4e2403192a60c4c06382a7000602fc032400581320c1a001c3ad00060234002895502f6067c0884005875a01640028a4d02fe073c1754005875a000c0468059025618cc06385bf000a217c14f800315b2206a002c223075a000c02c803f05d200144a94003875a01640018327007e0ba2001c95303420b4c47a8a4d075a016419582e702f625543198065018e0ba407a800310be04044818279006222dc0f281dd034a00740658a1283bb04640fc8ecf0196316a063c02112a5016606380590119009632886531a160ddc01241a987521daa047c08f12a9064e0c9801112a622dc04981a90f2a2efc77141a980720a9c15e407586be06a41478d0d00e9075602c82e681a70354069801c83a712341f940f382ea03cc32a41cd826a12320e5c06102a507263d5871d0081071e07684768383026409d411782ba045a0dec12706a1056e04c815a8373067c32941b7891613fc6a381348113342c0448650836b051c1368140836704d4244413182620d9a0a6c14d159d054e0a98ace829f053c567415182a22b3a0d8c371159d06be1718ace83330664567419b83362b3a030c061159d052e0a58ace827b04f45674145828a2b3a0d5c1ab159d06960d28ace834f069c567419f89ee2b3a0cec35b159d05ee1bd8ace82eb0dd4567416b86da2b3a063c0c7159d018e0318ace82d313d4567412982522b3a09fc13f159d049e0938ace82c7196c1cc415b8cea0bf20a3c66d05f9050633882fc827719bc17e412d85ea0bf2092c1c905f904560a382fc81ff086417e40e78a360bf2070c3a105f903561cb82fc81a70e5417e40cb87460bf205bc51d05f902a610e82fc81370e3417e4099873a0bf2049c67705f9021e33e82fc810b18cc0cf4017822a005a03bc4c7016d01760b4805c80e718541184039802205ea006c03900190196188800c800b0ca400240438086003202dc12500190136049807680730ccc18840338586003c00981db12ca1ccc39a89a112ea019417c8ebb130d006e161800f002618cc00d873301ce0ecc644815b0e5a1c8c17c401b8c660b0c00989a10e52006c17c80a9156100be1398b1e80472c7c4bd87a50e261ca44d082c3002618cc1a58ab112f20be425685bd02bd006e17b8ae501fd0026162800f0e7a1c740a082d905ae1b34377801b0011005666f80851ade0d041d8400f804e254c007802f00220bf400a810f019600e402680230592077401987190d5233941ea890280670eb407a82d300220bf40118223005e003c13f8015021e189419a8a85019600e402682c9088e047c0568acf08ea29b421085ab01aa05d46798405006500be0c9801105fa003c01c80231d7a1cd44ba81dd002a043c01784f700b619dc53c89891499016e4a9819300220bf4007803900463af439b86fb053e07744c580ad002a043c01784f700b619dc6728aa3120d016e007801105fa0054087802f09ee008c01c829f03ba064c4c580ad0ab500be00882fd0046003c01c8acf016a0382007c027005e003c00882fd00461fac477805a801f00bc04c801105fa008c1118015021e03d416983ad1552051c3128621010e0cd40b1812d1e1e1084109842f08520d241aa816b05e201cc007819d0746034a039c0f5002a043c00882fd005e2aa40a38621075a0b4c01182230c4a0cd40b18099010e04b47878213084210bc2148355069205ac09d817908620afc56781b9016a01cc04d8bc90702073209dc2011bf504b61d680f505a6004417e802304462aa40a38015021e189419a813b09760b4456780b5007a04b209dc01105fa2aa40a383ad01ea0b4c01182230c4a0cd406a8621013205d420283490fd623bc09d819d159d05d610981f482c70eb407a82d300220bf40118223005e2aa40a38015021e021c1f28098825b29341ce8cea813304b404c4117822e2b3a09dc01105fa008c0ba89e2825b004400a810f015a0bf4011812d03ba04ec12d8a4d050e2b3c4f1873514be39aa09dc015021e25ec39b8bff13c6079c567412d80220bf401180ad182a0b7a017c02f12a9026600a8479021d00be4af8011002a043c01783e31212129447c85590c4100be00a810f08f2026400882fd0046257c1558223002a043c07a82d3075a02b4096890902c62bdc2ca88f90c4e064c5ff83351792262c39c8c9103ae1b1c2c381f10aca16dc1de85fd005e176417f8a36825b005408784a505de0cec1074099802a11cc087407b85e60bf201cc015021e03d403d812d09c2004417e802300720f441ed8acf0362293201cc365025a138416983ad02220dc401c40878c4a026419a407b825a138403d801105fa207c553808706e2201c56789a70e6a25d41068986825b04b4210836b09e6193c00882fd0cee2aa2096c1af02762934567837700220bf4065812d103e206c33b846b075a095457b880103ee203a0d8c2ab145d06be1af81a908420ddc147801105fa19dc34541a989e6100a09dc3d1040601d205bc0b7030e04ea0b7c16f05f9063e1918ace82ff0d84567417581c61cd20b7c24f14b904d617882fc81cf18cc399879f07660ec4322897901ce12fc09a415592a6050e71f800c81cb039432d800d12a5039617e80e50cfa254a08fc0b5088d045e168847a8223254c5538392820b055456741038c5a2812079c4e5159d03b62718ace81ab0e8c2f540d381e6) (ReplayFast.packedGroup 6 0x2372016c04311ba254c0268007126200b40008955000e24c426281a70662011c4668493127a00044aa8003113623bc3f5803d014602b45be88b6808f0cc402381a702720f2413e812708360d42023c139077e00a4030804710be0e0c3b540478006226c0d3827b116e00044aa80070c5a24c448d804700d90136003893100aa2372021c8dd0086254a010c09b0041010e0038931005a021c09c81a706620f4c1e680d504f9008e15b83150791008609c81a8803704e401481cb0252013a003c953000e04541088342800f254c001889b00ca233400388dd001e206c022801b0242057408b83690692188420282bf02fa053a00dc0031136003c40d800112aa23bc3f5810f00de003c31982c500ce008c0ac801b0b7a030c12d8487007a1c4c260872902bd001e466813901a202ac45b80070286048440d836909fe00841e7827d025a0c3c5e189dd01890086466800701a204841b484ff069204e405588b700022554001889b0c6605dc13e83d3065e217c01080d3003a246c5718289013a16dc026826e8043048419b83211989001e498813901a202ac45b80031136001c01083cf06620cbc15d827d1036217c24b8423127a1c4c021830f13422efc7b48140800f24c409c80d1015622dc00089550006226c31982c511de01ac003881b0142108c240803d0e2625ec06d80dd0982133c394830d0109001e000895501ca0cc400383d300ba09f2035c13901a202ac45b80031136035413e83d306620cbc40d885f18a6125c2408713127a035c4d08135170e09040e9848a80cb254c001889b031e019400780111036041c03588b7063e070404c8629069a0c14125821e80d70194001889b001e206c000895511de1fac0878067001a217a033cba301161cd2032c8dd000225540c780d1004a18b405588b70102217c001889b123628c2021c0d1061e068c1b481af0885009604d8141079e04b413e4001800223744a980110126000c44d800f103601bc00088dd12a6009400880930006226c007881b05863064588885e804b009400088dd0022000c44d800f1036254c0498043031a26c458888b70c42217c2c181c505561ccc39c873b13421b1c3b78065119a31ec5df890308a62d7c68985b70bb2193c0f9814680cb00944a9804300ca24c400088dd0022024c03a40658002237400880930006226c007881b00ca217c067806c80cb000c44d800f10360aac03f8d108087254c00088dd0022024c01280031136003c40d800d0086217c45b82ab00ca043c7aa871312f6268439b8067119a31ec1d7817903ea0f04327836906d601ec21040678002237400889530126000c44d800f1036004c1af828f0302342c1bb83b680cb000c44d800111ba003c40d895300ca004404982c907e20ddc1b58421019a01ec0868368804b06c400088dd0022254c049802480030004341895280b3070c3b5404f832a1daa01bc0a907b10006000826b12a5005e04d813a8003254c035803710be00044a980591036018c027801702e9018e42f8243177e3a02027c85f103600b449881b9002f000c44d811f094a1c6448186a9002e2efa01bc95300d6217c00089530546016440d800311362dd403183ab02ea00dc02740638006226c161885f103624c405080bb12062efc1218b848003016440d828d0001016657c8952802f081409140018002077c1b584211a1a005c25089308003254c0a1881b12a60004328817503be0164027c903185222dc5df8003113618843a08583009e217a02cc0031136077c01b8d0910bd0006000842100b208dc49840598002108432782db12a6015657c802c800303cc0598059116e0004328828d06ba23346a589310006226c4a988ef0fd63d54389871b15f21ca4355881b00aa01da000c65101e6000c44d8d4b1262030402c88b70166254c32784b3036a05040a383bb090e000424980d70416124449e40599852254a001c00312a5012e0b48063020900d601a819b035609f404f403181de24f2010c3cb079a0acc1ec40038006237419281ef00062374192806702d6075400188dd064a24c4029803112aa016442f80210b7e000c46e83250fd618b402582cf01131e9c36380f90191019e01889550042016442f82a30b7e000c46e832502e61e9c36380f9120608ac2c385fd0bba014a02cc00311ba0c940a1881b03de00fe25280a68073114c11e403180062374341836f01120082001c0c712a60a9c0088003075a00c401f881b011a06141dc87350e7226cc363809100ce24f401c86210b0602fc4aa809700b213842798193084229342d683ec80b3031c001801112a600c401f83ad011a206c0c282a707721cd44d987390d8e0244033893d007218842c180bf12aa016423b82e10221025e0e681b3026a0b24757809708020dfa05fc5bf02e6065c0e689cd026a112c04b837e8123024c08a817312a9019e0088003018e0a9c01f881b006222dc15e8a4d08fe0eb4046806706c606b42958e211a1a03842048257028d019e06f818512aa16fc033403f818e254c00880030656019401f808f854e255404881728063254c0088003018e0eb41898031127a0164312805b15d2024c098858905c901664a9801110361894049811512aa1334047403192a60c4c00880311036126c08a86248063254c18980110006031c03280310e6a26cc0b98955007f)) (q (ReplayFast.packedGroup 6 0x226c00288b7000e050c40d804112f61e946a484c311de1354141877f042a217c3f580e30f0e1c8400989031d02085c1098009119a2bbc643850b01fa01e40f64009824a0ad400b80370049001e46e885f000a000c44d800112aa23bc3f582ab01b2038c4bd873504360fa40a44005802a00241118005001600044aa800712a60c742df801b0f4e1b1c03489030dce0924313400992a6002400a800710be00044aa800500160c6400d88fb01110056004895303d2002a004c343000b0014004895300160c54029400992a60054498800311362374007881b02ba002c0048004802b001400a800b0942042440d400592a6001446e800b010e30a2002c953003a24c4001889b001e206c0ae885f000e0a7c5ba8015001600044aa831f0c4e16fc0e38583023a3064466860f00b6001450080e90bb20e3c0ad401d800e000c44d8b7510be0054005800112aa1314250834b103623344a98099063e025438781a7033a021c1e6401592a6002c00a8019824a30a200ac00b0006226c46e800f1036254c08a89b0801700640008955001618b445b8007068600544a9832f00361e7c4f882650bba312465b84ff0041005600180151135006600588b7000e006409080031136006c3d5871d01f50066001889b0032206c003800b116e0b0c4988c0712f61e9400dc00106110066022800b116e00044aa800700320d0c19680e5033a233400d815d02420594524847501ae0afc03e811b029d006e0058343033a233449888b70016000c44d82c30002255400388ef0fd616fc08e8abf15c6060c0f081db0f5612bc0b0871d048e1a5200cc003113622dc00ac2c300022554081885e801722dc001889b000e002c40d800f11ba00644a980871a1200044aa80031136206c4a985bf10be2dd403182a30072005200cc81b000e0064001889b001e23744a981251a1100664a980031136217c5b987190d522dd400788dd024a085c15185830542005607b8bbf1205002e02188b70006226c0008955000e23bc3f5802f03c200ca004cca3142d001e005801112a6000c44d800b001e206c00c8007126205740e380090006226c005800f0312206a003c00112aa006446686330006226c162801502f2002c007881b000e23bc3f584c5093e07441a589030f3e1eac0eb87290e7a32241dc8057052a08fc42f40198006226c005800f103600540d28199003a063c0b740158006226c005800f103600540ae81c70db6233400c862702260464575800908ea053c20382be801300044aa88cd0c66000c44d82c508d6002c00388ef0fd612ec0b481fb007a0d2c210879f0f561684394873d0012322466c81bb053207640df80a50e120d1200cc00112aa18cc001889b058a002c007881b000e23bc18f8333116e217c5d182ab0dd61ccc56f87ab13421ca42de8d7302be110200ac0031136002c007881b000e00044aa88ef0fd6043c26280150db623341628633093e074401e89030f3e1eac05687290e7a0464644804900ae217a00ac0031136003c40d800112aa23bc3f5831f066622dc42f808b0e6a0fbc00a87ab0e3a2692005c02d001611dc46e80190356066c00e801b078e1b6c466813900022554001889b015a051412d876b12f609343d282af04dd00664a9800112aa000c44d86db119a0b1400c88dd0272001c00988ef0fd6050c40d8029015a096c01e87130e3625ec25d84c9097e1ca44f887a5072203ac0998d49116e0b7418c80830316008c085885f00a2054a014c02d08ee002e00089550006226c36d88cd058a006400988ef0fd612ec0fd803d06961e7c39489f10015008622f893c8037254c00d8021119a237400c802d000e00044aa8003113623bc3f58029116e028c25f8391059900a609c83190069006e01088cd11ba006c0d5819b003a09f4016813900022554001889b097603b40b4814b069610840eb82510469008646e801b0356066c00e802d027200a41278351027e04f423b401b92a6006c466800112aa000c44d82c5003200b446e8139000e23bc3f580ab116e028c25d84bf072234f200dc95311ba00841c58019000e00b400d80ed02c6010c40d81390156126c078848d1279008646e8139079e1dac13e82530379006646e8019010e254a00cc95311ba00640d5819b003a09d409c80d304fa0f2c0d3881b00022554001889b00422334003801311de1fac18c832f116e217c031803b007a096c26484bf0e261c644bd89a10d521e9464384a51a92240c16e8bbf040a05b201dc8dd027200640d580d3033609f41e58319116e00044aa80031136008446681a7000e0cbc031885f005a007413a881b11de1fac0568a71017202bc00981fb06961e7c3d587a903b21ae44d0871d0d6a321c19f8457055a064458c842700bd00664a98043103600044aa80031136008446688dd0272001c00988ef0fd602ac45b8047079e0a5415b827d10be018c0ab804b015a00f412d84c9097e1c4c38d871912f6268435487a515de352416e82150076064435b822d0032017a025c8dd02720f3c15b885f04fa0084466802d00022554001889b009604ec0a080e7016e05c4210893d02a203fc06f84bb02ce08ba023c8dd027200044aa8003113600844668633058a03540698061008e02b401e825b09761c4c51e81ca808f00b446e8139020a0534076812e8087055446e40218042) (q (ReplayFast.packedGroup 4 0xccc0348009000e240c001889b11ba003c40d8001003e22da000c0031136001c11180090002255400288ef0fd603644bd8987163e02c405e8059011e1a32003c953001a240c002800112aa000c44d8009002236b43d5825f0e3a001c42f84cd0016206c0c380b50082047c09b803d116e046c4668319070e0ad4704822b048a0d42006c00d001100464a98007010e0044614800710be00140048003113622dc16181431036018c020849b0e2600ac49e40118012240c006c0710017050c00340098012004446e895303d2254c0058013001222dc00280031136003400d81c91035004e00588b700120d0c00280031136254c04088cd001a206c02082b10e26037c018400b916e217c005895300120d0c0008955000a000c44d801311de1fac10880e302861c843bb87b110362efc117807301ae037c1f581b71279002e4a989030006002445b834300022554316889b000a050c40d80410e2612743cc893c8013254c004811500160b1c46e400b8006226c0078a428013254c0048019000d00264a980031136001c092885f000a00044aa88ef0fd6038c3c3800916ea16fc151811d119a005c2ec85fd0b06085a004c85f000a000c44d87eb11de00044aa80e30e4222dc00381250286206c0048bbf045e035c06f81cd1279002600089550006) (ReplayFast.packedGroup 1 0x1380010012001c001881b12a60cbc01f400382aa00064a9800311362374007881b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h44 h50 h56 h58 h60 h64 h66 h73 h113
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3940,(R u1 Z3 1),(R u1 Z3 1)⟩,Z922,Z1850,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4014 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1151 u31 31),(R u44 Z2174 44),Z3302⟩,⟨⟨(R Z567 u28 28),Z4107,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1384,Z2385,Z3519⟩,⟨Z764,Z1549,(R Z2645 u123 123),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z969,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z386,Z4032,Z386,Z386⟩,Z1194,(R u44 Z2236 44),Z3327⟩,⟨⟨Z609,(R Z4126 u60 60),Z609,Z609⟩,Z1431,Z2432,Z3574⟩,⟨Z791,Z1595,Z2700,Z3874⟩⟩,⟨⟨⟨Z163,(R Z3977 u60 60),Z163,Z163⟩,Z1025,(R u37 (R u7 Z1974 7) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z459,Z4050,Z459,Z459⟩,(R Z1233 u120 120),Z2335,Z3388⟩,⟨⟨Z683,(R Z4144 u60 60),Z683,Z683⟩,(R (R Z1469 u30 30) u31 31),(R Z2484 u108 108),Z3641⟩,⟨Z810,Z1642,(R u56 Z2769 56),Z3899⟩⟩,⟨⟨⟨Z287,Z3994,Z287,Z287⟩,(R Z1098 u30 30),(R u57 Z2067 57),(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z509,(R Z4076 u60 60),Z509,Z509⟩,Z1326,Z2361,Z3452⟩,⟨⟨(R u7 Z720 7),(R Z4166 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1532,Z2580,Z3743⟩,⟨Z881,Z1750,(R u56 Z2815 56),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3944,(R u1 Z15 1),(R u1 Z15 1)⟩,Z932,(R Z1865 u108 108),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z341 7),Z4018,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3314 u120 120)⟩,⟨⟨Z577,Z4112,Z577,Z577⟩,(R (R Z1391 u89 89) u123 123),Z2401,Z3527⟩,⟨Z772,Z1581,Z2657,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3962,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z992 u28 28),(R u101 Z1932 101),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u1 Z398 1),Z4036,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1199,(R u37 Z2278 37),Z3335⟩,⟨⟨Z635,Z4130,Z635,Z635⟩,Z1435,Z2439,Z3589⟩,⟨Z797,Z1603,(R Z2722 u49 49),Z3878⟩⟩,⟨⟨⟨Z187,Z3981,Z187,Z187⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),Z3198⟩,⟨⟨Z479,Z4057,Z479,Z479⟩,(R u57 Z1245 57),Z2343,Z3408⟩,⟨⟨Z691,Z4148,Z691,Z691⟩,Z1476,(R u121 (R u113 Z2516 113) 121),Z3661⟩,⟨(R u1 Z823 1),Z1653,Z2788,Z3903⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3999,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1123,Z2086,Z3245⟩,⟨⟨Z525,Z4085,Z525,Z525⟩,(R (R Z1338 u89 89) u122 122),Z2367,Z3458⟩,⟨(R u71 Z739 71),Z1536,Z2612,Z3754⟩,⟨Z894,(R (R Z1763 u66 66) u97 97),Z2843,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3949,(R u1 Z36 1),(R u1 Z36 1)⟩,Z943,(R u37 Z1885 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z363 71),Z4023,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1175 71),(R (R Z2222 u105 105) u123 123),Z3319⟩,⟨⟨(R Z594 u108 108),Z4116,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1423,Z2412,Z3540⟩,⟨Z776,Z1585,Z2681,Z3833⟩⟩,⟨⟨⟨Z152,Z3968,Z152,Z152⟩,Z1000,(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨Z446,Z4041,Z446,Z446⟩,Z1209,Z2299,Z3359⟩,⟨⟨Z652,(R Z4134 u50 50),Z652,Z652⟩,Z1439,(R Z2459 u64 64),Z3613⟩,⟨Z801,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u113 (R u101 Z2738 101) 113),Z3882⟩⟩,⟨⟨⟨Z247,Z3985,Z247,Z247⟩,Z1053,(R u56 Z2027 56),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4063,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u57 Z1253 57),Z2347,Z3425⟩,⟨⟨Z701,(R Z4153 u50 50),Z701,Z701⟩,(R Z1497 u125 125),(R u121 (R u113 Z2529 113) 121),Z3668⟩,⟨(R u65 Z849 65),Z1657,Z2799,Z3908⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4005,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1127,(R Z2142 u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z540 u73 73),Z4093,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1355,Z2371,Z3500⟩,⟨(R u71 Z746 71),Z1540,Z2619,Z3763⟩,⟨Z901,Z1799,(R Z2855 u120 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3953,(R u1 Z41 1),(R u1 Z41 1)⟩,Z952,(R u101 Z1892 101),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z367 71),Z4027,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1187,(R u44 Z2228 44),Z3323⟩,⟨⟨(R Z598 u108 108),(R Z4120 u50 50),(R Z598 u108 108),(R Z598 u108 108)⟩,Z1427,Z2420,Z3568⟩,⟨Z785,Z1590,Z2689,Z3861⟩⟩,⟨⟨⟨Z157,Z3972,Z157,Z157⟩,Z1019,(R u101 Z1941 101),(R u57 Z3118 57)⟩,⟨⟨Z454,Z4045,Z454,Z454⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨⟨(R Z676 u30 30),Z4139,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1445,Z2477,Z3617⟩,⟨Z805,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2755 56),Z3895⟩⟩,⟨⟨⟨Z264,Z3990,Z264,Z264⟩,(R Z1072 u69 69),Z2052,(R Z3210 u122 122)⟩,⟨⟨Z494,Z4071,Z494,Z494⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2351,Z3445⟩,⟨⟨(R u7 Z707 7),(R Z4159 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1528,(R u113 Z2570 113),Z3710⟩,⟨Z866,(R u37 (R u1 Z1677 1) 37),Z2806,Z3916⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4009,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1135 7),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3293⟩,⟨⟨(R u44 Z550 44),Z4103,(R u44 Z550 44),(R u44 Z550 44)⟩,(R (R Z1364 u28 28) u31 31),Z2375,Z3509⟩,⟨Z758,Z1544,Z2630,Z3787⟩,⟨(R Z913 u66 66),Z1818,(R u56 Z2866 56),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3941,(R u1 Z5 1),(R u1 Z5 1)⟩,Z924,Z1854,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z334,Z4015,Z334,Z334⟩,(R u71 Z1163 71),(R u44 Z2177 44),Z3303⟩,⟨⟨Z573,(R Z4108 u50 50),Z573,Z573⟩,(R Z1388 u89 89),Z2388,Z3521⟩,⟨Z768,Z1550,Z2647,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z970,(R u37 Z1912 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z389 1),Z4033,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u56 Z1195 56),(R u44 Z2238 44),Z3328⟩,⟨⟨(R Z621 u5 5),(R Z4127 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1432,Z2434,Z3575⟩,⟨Z794,Z1597,(R u37 Z2703 37),Z3875⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,Z1028,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z460,Z4053,Z460,Z460⟩,(R u57 Z1239 57),Z2339,Z3390⟩,⟨⟨Z685,Z4145,Z685,Z685⟩,(R (R Z1470 u30 30) u31 31),Z2485,Z3644⟩,⟨Z811,Z1646,Z2773,Z3900⟩⟩,⟨⟨⟨Z293,(R Z3996 u60 60),Z293,Z293⟩,(R Z1100 u30 30),(R u57 Z2070 57),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,(R Z1335 u89 89),Z2362,Z3454⟩,⟨⟨(R u7 Z723 7),Z4167,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1533,Z2583,Z3746⟩,⟨(R Z887 u50 50),Z1752,Z2817,Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z935,(R Z1868 u108 108),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z342 7),Z4019,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1171 71),(R (R Z2218 u105 105) u108 108),(R Z3315 u120 120)⟩,⟨⟨Z580,Z4113,Z580,Z580⟩,(R Z1392 u123 123),Z2404,Z3528⟩,⟨Z773,Z1582,(R u56 Z2666 56),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3963,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z995 u28 28),(R u101 Z1934 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z410,Z4038,Z410,Z410⟩,(R u56 Z1200 56),(R u37 Z2281 37),Z3337⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4131,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1436,(R u44 Z2442 44),Z3591⟩,⟨Z798,Z1604,(R u101 Z2729 101),Z3879⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3982,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1049 u5 5),Z2011,Z3200⟩,⟨⟨Z482,Z4058,Z482,Z482⟩,(R u57 Z1248 57),Z2344,Z3412⟩,⟨⟨Z693,(R Z4150 u60 60),Z693,Z693⟩,(R Z1494 u89 89),(R u121 (R u113 Z2519 113) 121),Z3663⟩,⟨(R u65 Z840 65),Z1654,Z2796,Z3904⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4000,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1124,Z2117,Z3247⟩,⟨⟨Z526,Z4087,Z526,Z526⟩,(R (R Z1339 u89 89) u122 122),Z2368,Z3469⟩,⟨(R u71 Z740 71),Z1537,(R Z2615 u49 49),Z3756⟩,⟨Z895,Z1765,Z2847,(R Z3927 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3950,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R u71 Z364 71),Z4024,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1177,(R u44 Z2224 44),Z3320⟩,⟨⟨(R Z595 u108 108),Z4117,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1424,Z2414,Z3563⟩,⟨Z777,Z1586,Z2682,Z3837⟩⟩,⟨⟨⟨Z153,Z3969,Z153,Z153⟩,Z1002,(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨⟨Z450,Z4042,Z450,Z450⟩,Z1210,(R u101 Z2304 101),Z3372⟩,⟨⟨Z654,Z4135,Z654,Z654⟩,Z1440,Z2464,Z3614⟩,⟨Z802,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u101 Z2742 101),Z3883⟩⟩,⟨⟨⟨Z258,Z3987,Z258,Z258⟩,Z1054,(R u56 Z2028 56),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4067,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1288,Z2348,Z3427⟩,⟨⟨Z702,(R (R Z4155 u50 50) u60 60),Z702,Z702⟩,(R (R Z1498 u89 89) u125 125),(R u121 (R u113 Z2532 113) 121),Z3670⟩,⟨(R u113 (R u65 Z853 65) 113),Z1658,(R Z2800 u120 120),Z3910⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4006,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1128,(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z3262 u123 123)⟩,⟨⟨(R Z541 u73 73),(R Z4097 u60 60),(R Z541 u73 73),(R Z541 u73 73)⟩,Z1361,Z2372,Z3501⟩,⟨(R u71 Z748 71),Z1541,(R u113 Z2621 113),Z3764⟩,⟨Z903,(R Z1813 u97 97),(R u56 Z2860 56),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3954 u50 50),(R u1 Z43 1),(R u1 Z43 1)⟩,Z954,(R u101 Z1895 101),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z368 71),(R Z4028 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1189 56),(R u44 Z2230 44),Z3324⟩,⟨⟨Z599,(R Z4121 u50 50),Z599,Z599⟩,Z1428,Z2424,Z3569⟩,⟨Z787,Z1591,Z2693,Z3866⟩⟩,⟨⟨⟨Z158,Z3973,Z158,Z158⟩,Z1020,(R u37 (R u7 Z1962 7) 37),(R u57 Z3123 57)⟩,⟨⟨Z456,(R Z4047 u60 60),Z456,Z456⟩,Z1222,Z2329,Z3384⟩,⟨⟨(R Z678 u30 30),Z4140,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1447,Z2481,Z3618⟩,⟨Z807,Z1633,Z2762,Z3896⟩⟩,⟨⟨⟨Z267,Z3991,Z267,Z267⟩,(R Z1075 u69 69),Z2055,Z3211⟩,⟨⟨Z496,Z4072,Z496,Z496⟩,(R (R Z1312 u28 28) u58 58),Z2356,Z3446⟩,⟨⟨(R u7 Z710 7),Z4160,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1529,(R u113 Z2573 113),Z3713⟩,⟨Z869,Z1712,(R u56 Z2808 56),Z3919⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4010,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1141 7),(R (R Z2168 u105 105) u122 122),Z3296⟩,⟨⟨(R u44 Z555 44),Z4104,(R u44 Z555 44),(R u44 Z555 44)⟩,(R Z1365 u28 28),Z2379,Z3510⟩,⟨Z759,Z1545,(R u113 Z2632 113),Z3789⟩,⟨(R Z915 u66 66),(R u44 Z1829 44),(R (R u56 Z2880 56) u64 64),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3942,(R u1 Z6 1),(R u1 Z6 1)⟩,Z926,Z1856,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4016,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),Z2183,Z3306⟩,⟨⟨Z574,Z4109,Z574,Z574⟩,(R (R Z1389 u89 89) u123 123),Z2392,Z3522⟩,⟨Z770,Z1552,(R u56 Z2653 56),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z971,(R u37 Z1913 37),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z392 1),Z4034,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1196,(R u44 Z2241 44),Z3331⟩,⟨⟨(R Z625 u5 5),Z4128,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1433,Z2435,Z3577⟩,⟨Z795,Z1598,(R u37 Z2710 37),Z3876⟩⟩,⟨⟨⟨Z185,Z3979,Z185,Z185⟩,Z1032,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z462,Z4055,Z462,Z462⟩,(R u57 Z1242 57),Z2341,Z3395⟩,⟨⟨Z689,Z4146,Z689,Z689⟩,(R Z1472 u30 30),(R Z2486 u108 108),Z3647⟩,⟨(R u1 Z814 1),Z1651,Z2784,Z3901⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3997,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1102 u30 30),(R u57 Z2074 57),(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z514,Z4078,Z514,Z514⟩,(R (R Z1336 u89 89) u122 122),Z2365,Z3455⟩,⟨(R u71 Z733 71),Z1534,(R Z2593 u122 122),Z3752⟩,⟨Z891,Z1755,Z2824,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3946,(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,(R Z1869 u108 108),(R u57 Z2924 57)⟩,⟨⟨Z360,Z4020,Z360,Z360⟩,(R u71 Z1172 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3317⟩,⟨⟨Z584,Z4114,Z584,Z584⟩,(R (R Z1393 u89 89) u123 123),Z2409,Z3530⟩,⟨Z774,Z1583,Z2675,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3964,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z996 u28 28),(R u101 Z1935 101),(R u57 Z3106 57)⟩,⟨⟨Z440,Z4039,Z440,Z440⟩,(R u56 Z1201 56),(R u37 Z2285 37),Z3339⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4132,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1437,Z2444,Z3593⟩,⟨Z799,Z1606,(R u113 (R u101 Z2732 101) 113),Z3880⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3983,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1050,(R u56 Z2025 56),Z3204⟩,⟨⟨Z485,(R Z4059 u50 50),Z485,Z485⟩,(R u57 Z1250 57),Z2345,Z3415⟩,⟨⟨Z699,Z4151,Z699,Z699⟩,(R (R Z1495 u89 89) u125 125),(R u121 (R u113 Z2523 113) 121),Z3665⟩,⟨(R u65 Z843 65),Z1655,Z2797,Z3905⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4001,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1125,Z2124,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z529,Z4089,Z529,Z529⟩,(R Z1340 u122 122),Z2369,Z3488⟩,⟨(R u71 Z742 71),Z1538,(R Z2616 u49 49),Z3757⟩,⟨Z897,Z1773,Z2850,(R Z3928 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3951,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R u101 Z1889 101),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z365 71),Z4025,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R u44 Z2225 44),Z3321⟩,⟨⟨(R Z596 u108 108),Z4118,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1425,Z2415,Z3564⟩,⟨Z778,Z1588,Z2687,Z3841⟩⟩,⟨⟨⟨Z154,Z3970,Z154,Z154⟩,Z1017,(R u101 Z1939 101),(R u57 Z3116 57)⟩,⟨⟨Z452,Z4043,Z452,Z452⟩,Z1213,(R u101 Z2311 101),Z3375⟩,⟨⟨(R Z673 u30 30),(R Z4137 u60 60),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1441,Z2471,Z3615⟩,⟨Z803,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u113 (R u101 Z2745 101) 113),Z3884⟩⟩,⟨⟨⟨Z261,Z3988,Z261,Z261⟩,Z1060,(R u56 Z2030 56),(R Z3208 u125 125)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4069,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R Z1309 u28 28) u30 30),Z2349,Z3434⟩,⟨⟨Z704,(R Z4156 u50 50),Z704,Z704⟩,(R (R Z1499 u89 89) u125 125),(R u113 (R Z2537 u97 97) 113),Z3699⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R u1 Z1666 1) 37),(R Z2802 u120 120),Z3913⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4007,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1129,(R (R Z2165 u105 105) u108 108),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,(R (R Z1362 u28 28) u31 31),Z2373,Z3503⟩,⟨(R u71 Z749 71),Z1542,Z2626,Z3784⟩,⟨Z905,(R Z1814 u97 97),(R u56 Z2863 56),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3955,Z88,Z88⟩,Z958,(R u101 Z1896 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z369 71),Z4029,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1191 56),(R u44 Z2232 44),Z3325⟩,⟨⟨Z602,Z4122,Z602,Z602⟩,Z1429,Z2427,Z3570⟩,⟨Z788,Z1592,(R Z2694 u120 120),Z3868⟩⟩,⟨⟨⟨Z160,(R Z3974 u50 50),Z160,Z160⟩,Z1021,(R u37 (R u7 Z1971 7) 37),(R u57 Z3124 57)⟩,⟨⟨Z457,Z4048,Z457,Z457⟩,Z1225,Z2330,Z3385⟩,⟨⟨Z679,(R Z4141 u50 50),Z679,Z679⟩,Z1467,(R Z2482 u108 108),Z3619⟩,⟨Z808,Z1634,(R u56 Z2767 56),Z3897⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3992,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1076,(R Z2060 u120 120),Z3225⟩,⟨⟨Z499,(R Z4073 u50 50),Z499,Z499⟩,(R (R Z1313 u30 30) u58 58),Z2358,Z3449⟩,⟨⟨(R u7 Z714 7),Z4161,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1530,(R u113 Z2577 113),Z3733⟩,⟨Z875,(R Z1735 u50 50),(R u56 Z2811 56),Z3920⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4011 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),(R (R Z2169 u108 108) u122 122),Z3297⟩,⟨⟨(R u44 Z559 44),Z4105,(R u44 Z559 44),(R u44 Z559 44)⟩,(R (R Z1366 u28 28) u31 31),Z2380,Z3512⟩,⟨Z761,Z1546,(R u113 Z2633 113),Z3801⟩,⟨Z917,Z1847,(R (R u56 Z2881 56) u64 64),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3943,(R u1 Z7 1),(R u1 Z7 1)⟩,Z930,Z1860,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z340 7),Z4017,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),Z2188,Z3309⟩,⟨⟨Z575,(R Z4111 u60 60),Z575,Z575⟩,(R (R Z1390 u89 89) u123 123),Z2394,Z3524⟩,⟨Z771,Z1580,(R u56 Z2654 56),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3961,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z991 u28 28),(R u37 Z1915 37),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z395 1),Z4035,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u56 Z1197 56),Z2276,Z3333⟩,⟨⟨Z628,Z4129,Z628,Z628⟩,Z1434,(R u44 Z2436 44),Z3579⟩,⟨Z796,Z1600,(R u37 Z2716 37),Z3877⟩⟩,⟨⟨⟨Z186,Z3980,Z186,Z186⟩,(R Z1044 u5 5),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,(R u57 Z1244 57),Z2342,Z3397⟩,⟨⟨Z690,(R Z4147 u50 50),Z690,Z690⟩,(R Z1473 u31 31),(R Z2487 u108 108),Z3651⟩,⟨(R u1 Z817 1),Z1652,Z2786,Z3902⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3998,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1109,(R u57 Z2076 57),(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z515,Z4079,Z515,Z515⟩,(R (R Z1337 u89 89) u122 122),Z2366,Z3456⟩,⟨(R u71 Z736 71),Z1535,Z2594,Z3753⟩,⟨Z892,(R (R Z1761 u66 66) u97 97),Z2832,Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3948,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z940,(R Z1870 u108 108),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z362 71),Z4022,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3318⟩,⟨⟨Z586,Z4115,Z586,Z586⟩,Z1422,Z2411,Z3531⟩,⟨Z775,Z1584,Z2677,Z3832⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,Z999,(R u101 Z1936 101),(R u57 Z3110 57)⟩,⟨⟨Z443,Z4040,Z443,Z443⟩,(R u56 Z1202 56),(R u37 Z2291 37),Z3341⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4133,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1438,(R u44 Z2448 44),Z3596⟩,⟨Z800,(R (R (R Z1627 u28 28) u30 30) u31 31),(R u101 Z2736 101),Z3881⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3984,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1051,Z2026,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R Z4062 u60 60),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u57 Z1251 57),Z2346,Z3424⟩,⟨⟨Z700,Z4152,Z700,Z700⟩,(R (R Z1496 u89 89) u125 125),(R u121 (R u113 Z2525 113) 121),Z3666⟩,⟨(R u113 (R u65 Z847 65) 113),Z1656,Z2798,Z3906⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4002,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1126,(R u44 Z2130 44),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z538,(R Z4091 u50 50),Z538,Z538⟩,Z1341,Z2370,Z3491⟩,⟨(R u71 Z745 71),Z1539,(R Z2618 u49 49),Z3762⟩,⟨Z899,Z1787,(R Z2853 u120 120),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3952,(R u1 Z39 1),(R u1 Z39 1)⟩,Z948,(R u101 Z1891 101),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z366 71),Z4026,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1184,(R u44 Z2227 44),Z3322⟩,⟨⟨(R Z597 u108 108),Z4119,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1426,Z2418,Z3566⟩,⟨Z780,Z1589,Z2688,Z3854⟩⟩,⟨⟨⟨Z155,Z3971,Z155,Z155⟩,Z1018,(R u101 Z1940 101),(R u57 Z3117 57)⟩,⟨⟨Z453,(R Z4044 u50 50),Z453,Z453⟩,Z1219,(R u101 Z2317 101),Z3380⟩,⟨⟨(R Z675 u30 30),Z4138,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1442,Z2475,Z3616⟩,⟨Z804,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2753,Z3886⟩⟩,⟨⟨⟨Z262,Z3989,Z262,Z262⟩,Z1067,(R u56 Z2031 56),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2350,Z3443⟩,⟨⟨Z705,(R Z4157 u50 50),Z705,Z705⟩,Z1527,(R u113 Z2568 113),Z3708⟩,⟨Z864,(R u37 (R u1 Z1672 1) 37),(R Z2803 u120 120),Z3915⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4008,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1132 7),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3291⟩,⟨⟨Z547,Z4101,Z547,Z547⟩,(R (R Z1363 u28 28) u31 31),Z2374,Z3506⟩,⟨(R u71 Z751 71),Z1543,Z2627,Z3786⟩,⟨Z908,(R Z1817 u97 97),(R u56 Z2865 56),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z966,(R u101 Z1901 101),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z370 71),(R Z4031 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1193,(R u44 Z2234 44),Z3326⟩,⟨⟨Z605,Z4123,Z605,Z605⟩,Z1430,Z2430,Z3572⟩,⟨Z790,Z1594,(R Z2696 u120 120),Z3873⟩⟩,⟨⟨⟨Z161,Z3975,Z161,Z161⟩,Z1022,(R u37 (R u7 Z1973 7) 37),Z3158⟩,⟨⟨Z458,Z4049,Z458,Z458⟩,(R Z1232 u120 120),Z2332,Z3386⟩,⟨⟨Z682,Z4142,Z682,Z682⟩,(R (R Z1468 u30 30) u31 31),(R Z2483 u108 108),Z3620⟩,⟨Z809,Z1641,(R u56 Z2768 56),Z3898⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3993 u50 50),(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1097 u30 30),(R Z2061 u120 120),(R Z3232 u64 64)⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2359,Z3451⟩,⟨⟨(R u7 Z716 7),(R Z4165 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1531,Z2579,Z3742⟩,⟨Z878,Z1749,(R u56 Z2813 56),Z3921⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4012,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1148 7),Z2170,Z3300⟩,⟨⟨(R u44 Z564 44),Z4106,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1373,Z2382,Z3515⟩,⟨Z762,Z1547,(R u113 Z2636 113),Z3820⟩,⟨Z919,Z1848,(R u56 Z2882 56),Z3939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
