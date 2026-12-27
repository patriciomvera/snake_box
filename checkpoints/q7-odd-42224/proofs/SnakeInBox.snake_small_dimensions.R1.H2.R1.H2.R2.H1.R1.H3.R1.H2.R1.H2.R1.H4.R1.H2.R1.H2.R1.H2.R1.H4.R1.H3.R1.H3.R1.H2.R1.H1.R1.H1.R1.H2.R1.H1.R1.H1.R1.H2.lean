import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (lf 286725) (lf 1499191) (lf 7181492323) (lf 3326235)) (node (lf 1237015) (lf 96114251522628260181950494) (lf 16040960235) (lf 3490135)) (node (lf 35736342732825) (lf 7315496973) (lf 1007715) (lf 1245208)) (node (lf 32438747504683) (lf 104576584825608357357961242) (lf 17114718431) (lf 125357211287616))) (node (node (lf 11342585993) (lf 106115288719513) (lf 1892455) (lf 3522861)) (node (lf 819742003801809042) (lf 175926223028272) (lf 68727060930605) (lf 3375461)) (node (lf 123705863938201) (lf 6107603027) (lf 1126034062429536434) (lf 136349911810076)) (node (lf 7449485359) (lf 53332555702301) (lf 16980582593) (lf 136353804124246))) (node (node (lf 11678236816) (lf 12953542829) (lf 66528037642343) (lf 3408193)) (node (lf 32437673631771) (lf 125358554316997) (lf 130307497500845) (lf 3408241)) (node (lf 15302230178) (lf 52232641372183) (lf 2056315) (lf 117659287601196)) (node (lf 35737416605737) (lf 1826911) (lf 3285391) (lf 35737416605737))) (node (node (lf 1812127763) (lf 35738356244527) (lf 15638257833) (lf 3244363)) (node (lf 4228112411) (lf 1044953874766020744) (lf 1974385) (lf 3219847)) (node (lf 100617059360931) (lf 16711885015) (lf 2072701) (lf 2064508)) (node (lf 132503030833297) (lf 1144036915530088606) (lf 3260687) (lf 132503030833297)))) (node (node (node (lf 1327250) (lf 1396149973036613654) (lf 15369789603) (lf 3522847)) (node (lf 47832446984211) (lf 140200686117047) (lf 9224444023324234498218) (lf 3277149)) (node (lf 53330676293661) (lf 1712209) (lf 811059) (lf 138548666662936)) (node (lf 129205167038635) (lf 14967070875) (lf 17114833145) (lf 138551351017536))) (node (node (lf 24740957888517) (lf 136901614297241) (lf 13208364209916567371814) (lf 3408183)) (node (lf 1261025489527685128) (lf 175926222913568) (lf 59930162339885) (lf 3359079)) (node (lf 8265006124671624773776) (lf 14295916691) (lf 16980549861) (lf 102265856147496)) (node (lf 7449600047) (lf 68725718491165) (lf 16712081633) (lf 126459138850916))) (node (node (lf 2214731785) (lf 16980074669) (lf 62129454227497) (lf 3522881)) (node (lf 1286173) (lf 15503909063) (lf 69826572574823) (lf 3539313)) (node (lf 56627600613411) (lf 1540282755446259734) (lf 8389615675) (lf 131952938975276)) (node (lf 62125695672337) (lf 53332690001951) (lf 3449251) (lf 62125695672337))) (node (node (lf 1466515) (lf 35738356211743) (lf 136904835899561) (lf 3178833)) (node (lf 6375858207) (lf 1925325) (lf 62129856913457) (lf 3441021)) (node (lf 819750800968704162) (lf 16711885013) (lf 208915598884956) (lf 138550679928886)) (node (lf 1466419) (lf 53332689952801) (lf 3211543) (lf 1466419)))) (node (node (node (lf 1122313) (lf 105015642742935) (lf 13134568226422340206660) (lf 3260711)) (node (lf 10256777044239291965458) (lf 140200551866543) (lf 62129722712109) (lf 3318163)) (node (lf 53330676293649) (lf 1513262256791060496) (lf 2007251) (lf 1277980)) (node (lf 11068532859376786292748) (lf 53332555816989) (lf 17114800369) (lf 126458065109076))) (node (node (lf 95118293082253) (lf 1116998273120665752) (lf 1071984270166999206) (lf 3359035)) (node (lf 153933775577096) (lf 55531042086981) (lf 132507057873069) (lf 3506535)) (node (lf 1466531) (lf 1531274456545771588) (lf 25233924200) (lf 126455112319016)) (node (lf 12819226791) (lf 139103053766869) (lf 1144052860462039232) (lf 131956831289446))) (node (node (lf 5436088337) (lf 16980123805) (lf 136904835916005) (lf 3227973)) (node (lf 1286299) (lf 15638077639) (lf 69826438324271) (lf 3375481)) (node (lf 56628540203047) (lf 972895731106496662) (lf 8255135803) (lf 1572928)) (node (lf 62126769446929) (lf 12913153249393756520478) (lf 3383707) (lf 62126769446929))) (node (node (lf 10537345171) (lf 34638576148527) (lf 16175145129) (lf 3375445)) (node (lf 14966579351) (lf 6241787981) (lf 13577312605488510992464) (lf 3359103)) (node (lf 57727649128487) (lf 15101272217) (lf 2072797) (lf 123157785346106)) (node (lf 3959840803) (lf 12986944728738600452128) (lf 3375385) (lf 3959840803)))) (node (node (node (lf 1188963496839159812) (lf 828762948696850582) (lf 1603340847951945796) (lf 3522857)) (node (lf 118208171548823) (lf 9371810785588751483038) (lf 68727060930661) (lf 3440993)) (node (lf 88521357631641) (lf 16174948497) (lf 2056371) (lf 117658213859356)) (node (lf 1941677) (lf 53332555767885) (lf 17114734785) (lf 139652204838996))) (node (node (lf 385055) (lf 11585104751532957843482) (lf 1908841) (lf 3277119)) (node (lf 14563877015) (lf 14295867589) (lf 132507057823949) (lf 3285391)) (node (lf 15369314467) (lf 14832804037) (lf 25233924200) (lf 1409068)) (node (lf 35737416622125) (lf 123709890928797) (lf 3187075) (lf 139654083887216))) (node (node (lf 14027071633) (lf 138551351525532) (lf 16175145191) (lf 3260743)) (node (lf 2214846487) (lf 1044953874766020804) (lf 132507192090855) (lf 3473785)) (node (lf 127004935774371) (lf 136903762043093) (lf 16980598971) (lf 1867876)) (node (lf 106114751783081) (lf 140202833862871) (lf 3195149) (lf 106114751783081))) (node (node (lf 10470228114) (lf 69823216705567) (lf 7315742819) (lf 3539285)) (node (lf 53328528793629) (lf 7315497029) (lf 13577312604388730732592) (lf 3473791)) (node (lf 1333122667527872520) (lf 6376104027) (lf 1720444884832075870) (lf 139650460008506)) (node (lf 12282388627) (lf 1859683) (lf 3490073) (lf 12282388627))))) (node (node (node (node (lf 286739) (lf 1396149973036711974) (lf 6913024035) (lf 3391773)) (node (lf 30238247673875) (lf 106115691405495) (lf 15906726115) (lf 3539287)) (node (lf 53328528777241) (lf 14027432133) (lf 1007699) (lf 105563317338136)) (node (lf 58827831877675) (lf 14967087323) (lf 17114718399) (lf 126456722931776))) (node (node (lf 11342651529) (lf 136902151184567) (lf 57731273252903) (lf 3178801)) (node (lf 963857191877664914) (lf 175926223028256) (lf 62129722466349) (lf 3391845)) (node (lf 106113677861009) (lf 5704933395) (lf 16980582645) (lf 138548935098396)) (node (lf 7449468971) (lf 68725987057693) (lf 16980517089) (lf 138552827412566))) (node (node (lf 1187857) (lf 12953542813) (lf 62129454243881) (lf 3440961)) (node (lf 32437539397651) (lf 1630279) (lf 1957999) (lf 3441009)) (node (lf 15302230184) (lf 1540282755446358086) (lf 8523849851) (lf 123156845821996)) (node (lf 62125695672361) (lf 53332690034775) (lf 3326211) (lf 62125695672361))) (node (node (lf 3422740499) (lf 35738356244511) (lf 16175145189) (lf 3260747)) (node (lf 6375596059) (lf 1044953874766004360) (lf 62129856946281) (lf 3375485)) (node (lf 127005338427555) (lf 14564384921) (lf 68727732019293) (lf 2080894)) (node (lf 106114751733905) (lf 1843297) (lf 3293455) (lf 106114751733905)))) (node (node (node (lf 872488965) (lf 105015777091751) (lf 15772475619) (lf 3178785)) (node (lf 47832447049751) (lf 105015911309487) (lf 1941613) (lf 3162463)) (node (lf 35736342700049) (lf 62128917192781) (lf 679987) (lf 139648178307096)) (node (lf 1417261) (lf 1810525) (lf 17114833137) (lf 139650862661696))) (node (node (lf 42334217805837) (lf 106115288604825) (lf 13208337187768711561254) (lf 3424567)) (node (lf 153933775577110) (lf 1581247) (lf 68726792233005) (lf 3408231)) (node (lf 2886000675) (lf 14698602707) (lf 16980549845) (lf 116559507521576)) (node (lf 12819243183) (lf 105180088500219139439820828) (lf 16712081601) (lf 131956697071716))) (node (node (lf 3288473609) (lf 16980074653) (lf 66527500738601) (lf 3547567)) (node (lf 51129505521691) (lf 15436792007) (lf 62129856897071) (lf 3359091)) (node (lf 30239724216359) (lf 119311441649815) (lf 8523833451) (lf 139649520484396)) (node (lf 35737416572945) (lf 69825498701855) (lf 3482023) (lf 35737416572945))) (node (node (lf 1728659) (lf 69823350956087) (lf 15638241449) (lf 3211601)) (node (lf 86441664369572614550798358) (lf 1925339) (lf 62129856716849) (lf 3473789)) (node (lf 1035923583082487970) (lf 14564368537) (lf 208915598770268) (lf 105565599039546)) (node (lf 3959873587) (lf 53332555735073) (lf 3227927) (lf 3959873587)))) (node (node (node (lf 22541129293829) (lf 7010591510958326464662) (lf 1603340847951945826) (lf 3408169)) (node (lf 100615582834835) (lf 140200551866527) (lf 68726792478821) (lf 3342687)) (node (lf 87045020344130017658339344) (lf 1513271052884082704) (lf 2007219) (lf 100066027552796)) (node (lf 1351139265060642828) (lf 68725718605909) (lf 17114800353) (lf 131955623329876))) (node (node (lf 112161730035853) (lf 1531963) (lf 1044962122311188646) (lf 3391803)) (node (lf 10805780631) (lf 55531042021381) (lf 139104127639781) (lf 3309933)) (node (lf 11476983971) (lf 186923151433810) (lf 25233924200) (lf 131952670539816)) (node (lf 16040452263) (lf 121510733455517) (lf 1144052859925168320) (lf 136354877866086))) (node (node (lf 5436219409) (lf 16979959965) (lf 15638257893) (lf 3293509)) (node (lf 1286285) (lf 14564253833) (lf 69826438291503) (lf 3408249)) (node (lf 10847144907794660253730) (lf 999917878962077846) (lf 17114833147) (lf 1736788)) (node (lf 91882494582086001678942224) (lf 12913288357932669026334) (lf 3227913) (lf 91882494582086001678942224))) (node (node (lf 14295441555) (lf 34638576148511) (lf 16712016041) (lf 3391829)) (node (lf 14966841503) (lf 7315529805) (lf 13577312605488510992432) (lf 3383707)) (node (lf 1333122667527872550) (lf 136904298930329) (lf 2089087) (lf 125356808634426)) (node (lf 3959840787) (lf 1585320401457250336) (lf 3408153) (lf 3959840787)))) (node (node (node (lf 1188972292932182020) (lf 855785096552431766) (lf 15369789637) (lf 3195179)) (node (lf 118209782161559) (lf 1581121) (lf 62129722662989) (lf 3490145)) (node (lf 106113677910169) (lf 1080987069898653840) (lf 1859795) (lf 123155772080156)) (node (lf 3288719403) (lf 68725987057749) (lf 17114603713) (lf 123159664394326))) (node (node (lf 148437157003280) (lf 11585104749883086422042) (lf 62129454243941) (lf 3326271)) (node (lf 119307817394327) (lf 15369609413) (lf 132507057823917) (lf 3309935)) (node (lf 15369347235) (lf 16443416773) (lf 16712114409) (lf 100067101294636)) (node (lf 35737416622121) (lf 139103053717709) (lf 3195139) (lf 139654620758136))) (node (node (lf 14027202705) (lf 138551351410844) (lf 132506789404841) (lf 3342663)) (node (lf 4228128799) (lf 972891882010476680) (lf 140203907735783) (lf 3506553)) (node (lf 100617059377319) (lf 119311441764505) (lf 17114816699) (lf 1884262)) (node (lf 132503030849705) (lf 123710025162911) (lf 3162383) (lf 132503030849705))) (node (node (lf 14228324498) (lf 69823216672815) (lf 7315742763) (lf 3359063)) (node (lf 35736342749209) (lf 5167947789) (lf 16175194349) (lf 3539327)) (node (lf 11342766217) (lf 8255152219) (lf 1720444884832075838) (lf 116561118134336)) (node (lf 12550824099) (lf 6913040483) (lf 3522841) (lf 12550824099))))) (node (node (node (node (lf 141839281831940) (lf 1396149973036711958) (lf 15504023779) (lf 3490077)) (node (lf 30238650343447) (lf 106115691372719) (lf 16846282987) (lf 3359067)) (node (lf 35736342732817) (lf 14832738445) (lf 1007667) (lf 116558433779736)) (node (lf 10994736874783114616866) (lf 14967070931) (lf 17114587327) (lf 131954281152576))) (node (node (lf 92369178460297) (lf 101717107875993) (lf 61029808136231) (lf 3309873)) (node (lf 1253401) (lf 1441187619047604256) (lf 68726792429645) (lf 3424613)) (node (lf 123705863905425) (lf 14430150867) (lf 16712114405) (lf 139648446742556)) (node (lf 4228243495) (lf 68725718556749) (lf 16980517057) (lf 139652339056726))) (node (node (lf 1140957193) (lf 16980123835) (lf 66527500754985) (lf 3473729)) (node (lf 50031738724379) (lf 21878194247) (lf 62129856929895) (lf 3457393)) (node (lf 1368103) (lf 1540282755446358038) (lf 8389615723) (lf 125355869110316)) (node (lf 35737416605713) (lf 69825498701915) (lf 3350935) (lf 35737416605713))) (node (node (lf 1237139) (lf 69823350956091) (lf 132506789388457) (lf 3293515)) (node (lf 4228112407) (lf 181426532859980) (lf 62129856946257) (lf 3391869)) (node (lf 127005875298467) (lf 15101272277) (lf 1711436586065690716) (lf 102266795671606)) (node (lf 132504104607913) (lf 53332690051153) (lf 3326223) (lf 132504104607913)))) (node (node (node (lf 4630585349) (lf 105015777091735) (lf 15504007331) (lf 3211553)) (node (lf 10256632915856673923090) (lf 105015911309471) (lf 62129722712165) (lf 3211615)) (node (lf 53328528744465) (lf 53331750395921) (lf 1666398938913718322) (lf 92369446043676)) (node (lf 59926672416811) (lf 53332555817045) (lf 17114833121) (lf 117661971955796))) (node (node (lf 9887797112474236461060) (lf 136901614182553) (lf 13208364209916567142438) (lf 3473719)) (node (lf 153933305790472) (lf 1581241) (lf 110016382146554406048989228) (lf 3424615)) (node (lf 1368227) (lf 14430134419) (lf 16443547861) (lf 117659019165736)) (node (lf 16040468655) (lf 105181121531399715726917660) (lf 16711950529) (lf 136354743648356))) (node (node (lf 5435957257) (lf 12953428125) (lf 66528037642281) (lf 3178821)) (node (lf 1279072873855819802) (lf 14027382981) (lf 69826572574767) (lf 3391859)) (node (lf 56628003282983) (lf 999917878962176198) (lf 8523833435) (lf 1490998)) (node (lf 62126769446953) (lf 69825364451415) (lf 3514795) (lf 62126769446953))) (node (node (lf 14161207443) (lf 69823350956079) (lf 16712081641) (lf 3244369)) (node (lf 12819112095) (lf 15705260236) (lf 62129722695729) (lf 3506557)) (node (lf 1035927981531652258) (lf 136903762026649) (lf 16980599021) (lf 116560715481146)) (node (lf 3691405347) (lf 1585320401457348688) (lf 3277079) (lf 3691405347)))) (node (node (node (lf 22541666164741) (lf 855785096552530086) (lf 1603338648727339076) (lf 3424553)) (node (lf 118207768879251) (lf 140200551833775) (lf 59930565189677) (lf 3375457)) (node (lf 87046200935750735069642768) (lf 16175079633) (lf 2056419) (lf 105563585773596)) (node (lf 1417387) (lf 51133398294557) (lf 17114800321) (lf 136353669906516))) (node (node (lf 253969) (lf 11585104751532957909034) (lf 1071984270166769830) (lf 3506491)) (node (lf 10268893321) (lf 1459212463857246212) (lf 130307900350637) (lf 3211631)) (node (lf 15235080355) (lf 186922681647172) (lf 3080313) (lf 138549740404776)) (node (lf 16040583343) (lf 123709890928845) (lf 1144050660901912768) (lf 136355548954736))) (node (node (lf 82209907429036952849055752) (lf 105565599924380) (lf 128108608659625) (lf 3211591)) (node (lf 1810589) (lf 15637995657) (lf 13503521126143666995246) (lf 3424633)) (node (lf 10847144912193109418018) (lf 999917328870719638) (lf 16980599019) (lf 1753174)) (node (lf 91882494649641645491191824) (lf 12913288357382577635358) (lf 3326217) (lf 91882494649641645491191824))) (node (node (lf 14295474323) (lf 69823216705591) (lf 1925227) (lf 3424597)) (node (lf 1318945) (lf 5436448781) (lf 13577312605488510795824) (lf 3408255)) (node (lf 1333122667058085896) (lf 16711884953) (lf 69827243663455) (lf 126456320278586)) (node (lf 12550856883) (lf 1585320401323032608) (lf 3424537) (lf 12550856883)))) (node (node (node (lf 92919001391241) (lf 855784546461073558) (lf 15906676933) (lf 3309867)) (node (lf 118209782145171) (lf 35738356162593) (lf 62129722662957) (lf 3514795)) (node (lf 123705863954585) (lf 1728595) (lf 1859763) (lf 125354795368476)) (node (lf 3288719399) (lf 53332555767837) (lf 16980582641) (lf 125358687682646))) (node (node (lf 1302673) (lf 94905178124557991190806554) (lf 66527500755045) (lf 3350935)) (node (lf 10805780617) (lf 15369674949) (lf 139104127590605) (lf 3342703)) (node (lf 15369347241) (lf 9003002018649834406084) (lf 16712114361) (lf 102266124582956)) (node (lf 62125695688745) (lf 121510330736797) (lf 3227907) (lf 62125695688745))) (node (node (lf 7674638256168252833928) (lf 1564735) (lf 16712016103) (lf 3162443)) (node (lf 6375612447) (lf 1044949476048404616) (lf 132507192058031) (lf 3539321)) (node (lf 127005338443943) (lf 15101272279) (lf 16846250171) (lf 1966192)) (node (lf 97318390276241) (lf 1008928926708973726) (lf 3211535) (lf 97318390276241))) (node (node (lf 14228357266) (lf 69823216672799) (lf 7449960547) (lf 3408215)) (node (lf 53330676293663) (lf 7315628109) (lf 16174948529) (lf 85772107743256)) (node (lf 8560118009301034123400) (lf 6241869851) (lf 1720444884831944766) (lf 117660629778496)) (node (lf 12550824083) (lf 7181475939) (lf 3195163) (lf 12550824083))))) (node (node (node (node (lf 1335443) (lf 1396146124410372118) (lf 15772459235) (lf 3522845)) (node (lf 47832447000599) (lf 106115691372703) (lf 16040943787) (lf 3178845)) (node (lf 53328528777233) (lf 8707854109071898083468) (lf 811091) (lf 117657945423896)) (node (lf 10994736881380318601250) (lf 16846151899) (lf 1148555359906676926) (lf 136352327729216))) (node (node (lf 15944059559941) (lf 136901614297257) (lf 13208364209916567371846) (lf 3359031)) (node (lf 18143619768329) (lf 1441187619047604256) (lf 68726792429613) (lf 3457381)) (node (lf 123708011454617) (lf 14698586323) (lf 16712114389) (lf 1376296)) (node (lf 7449468967) (lf 68725718556701) (lf 16980385985) (lf 126458870415456))) (node (node (lf 3288473613) (lf 12550774941) (lf 66528037642341) (lf 3506497)) (node (lf 10404368998033204142098) (lf 21878325319) (lf 69826572574827) (lf 3482023)) (node (lf 30239321546787) (lf 1540278906820018198) (lf 8389615707) (lf 126455380754476)) (node (lf 62126769446957) (lf 69825498701911) (lf 3416479) (lf 62126769446957))) (node (node (lf 1269907) (lf 35738356211759) (lf 16712016101) (lf 3342667)) (node (lf 6375596055) (lf 1794253) (lf 62129856946225) (lf 3416479)) (node (lf 127005875364007) (lf 123709622493337) (lf 208915598884972) (lf 116560447045686)) (node (lf 132503030800529) (lf 53332690051105) (lf 3457297) (lf 132503030800529)))) (node (node (node (lf 4630618117) (lf 101717107859607) (lf 1876069) (lf 3227943)) (node (lf 10256777031044749778962) (lf 140200551866551) (lf 68727060930667) (lf 3277151)) (node (lf 53330676293657) (lf 62128917192721) (lf 2007267) (lf 94568469331996)) (node (lf 1351139265060642858) (lf 68725987057755) (lf 17114833089) (lf 125358553464916))) (node (node (lf 9887797121270329483268) (lf 864792845495894168) (lf 1071984270166999238) (lf 3522871)) (node (lf 1261025489527685128) (lf 1613893) (lf 132507057873125) (lf 3457383)) (node (lf 1400995) (lf 1744981) (lf 2039929) (lf 125355600674856)) (node (lf 11745452199) (lf 123709890978005) (lf 16175079617) (lf 139653278580836))) (node (node (lf 3288604689) (lf 16980123821) (lf 132506789404901) (lf 3195205)) (node (lf 1279072873855819788) (lf 15637995717) (lf 69826438324327) (lf 3252619)) (node (lf 56628540153895) (lf 999917878962176150) (lf 8523833403) (lf 1523770)) (node (lf 62125695639569) (lf 69825364418591) (lf 3547567) (lf 62125695639569))) (node (node (lf 14161240211) (lf 69823350956063) (lf 136905372803241) (lf 3342673)) (node (lf 12819095703) (lf 5436448837) (lf 62129722499121) (lf 3539325)) (node (lf 1384489) (lf 16711950553) (lf 2072813) (lf 117660227125306)) (node (lf 3691405331) (lf 1585320401457348640) (lf 3326231) (lf 3691405331)))) (node (node (node (lf 22541666230281) (lf 855785096552530070) (lf 1603340847750594628) (lf 3457321)) (node (lf 100615985504407) (lf 140200551833759) (lf 68726792478765) (lf 3408225)) (node (lf 87046201075363972919820304) (lf 15101206673) (lf 2056403) (lf 116558702215196)) (node (lf 1417357) (lf 68725718605853) (lf 17114734817) (lf 138552693194836))) (node (node (lf 385041) (lf 11585104751532957909018) (lf 1071983720075411622) (lf 3522875)) (node (lf 12416393367) (lf 1459221259950268420) (lf 139104396091621) (lf 3244399)) (node (lf 11611218083) (lf 186923151433796) (lf 25233924200) (lf 139649252048936)) (node (lf 1450033) (lf 139103322218709) (lf 1135043461647171776) (lf 138554572243056))) (node (node (lf 14026940553) (lf 138551351525548) (lf 136905372803303) (lf 3227975)) (node (lf 2214846491) (lf 15638143185) (lf 13503584176538450182190) (lf 3449251)) (node (lf 100616656707747) (lf 14564384981) (lf 16980599003) (lf 1835104)) (node (lf 97318524526761) (lf 123710025195735) (lf 3178765) (lf 97318524526761))) (node (node (lf 14295474329) (lf 69823216705583) (lf 7449976939) (lf 3490133)) (node (lf 35736342749213) (lf 6241755205) (lf 13577312605488242360368) (lf 3441023)) (node (lf 10920940892388331929608) (lf 1794139) (lf 69826438225983) (lf 131953878499386)) (node (lf 12282388643) (lf 8302034753247350751392) (lf 3473689) (lf 12282388643)))) (node (node (node (lf 10268844169) (lf 106115288719529) (lf 9003074085041039229124) (lf 3391789)) (node (lf 118209782210711) (lf 1441187619047604256) (lf 68727060930637) (lf 3539297)) (node (lf 88521223381137) (lf 5839167571) (lf 1728691) (lf 126454307012636)) (node (lf 4228259887) (lf 68725987057741) (lf 16980582625) (lf 131955757547606))) (node (node (lf 1433745) (lf 9224227823600260169882) (lf 57731273498665) (lf 3375425)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 139104127590573) (lf 3375473)) (node (lf 11544101026) (lf 1761367) (lf 1121530463204868280) (lf 116559775957036)) (node (lf 62126769446959) (lf 139103053717661) (lf 3252619) (lf 62126769446959))) (node (node (lf 1204243) (lf 35738356244535) (lf 136904835915945) (lf 3195211)) (node (lf 2080595991) (lf 1044953874094915720) (lf 1144046262788374702) (lf 3187075)) (node (lf 127005875314855) (lf 123709622509721) (lf 16846119099) (lf 2031736)) (node (lf 132503030833321) (lf 1144037465621479582) (lf 3244303) (lf 132503030833321))) (node (node (lf 14228357272) (lf 96114251527134608856825886) (lf 7449960491) (lf 3424599)) (node (lf 18143888220177) (lf 6241755149) (lf 8892402629997261095088) (lf 92369177608216)) (node (lf 1400875) (lf 6376087579) (lf 1720444884026638398) (lf 123158187999296)) (node (lf 837769598262853778) (lf 6778806307) (lf 3277083) (lf 837769598262853778))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15aa4b9c44d0a6525c6231841e92df150c4b6c5c70ad1256e202895a92d702041e0834e89bb143c0ae84dd086125a60f38967804205f24b2c5430af91a8e36a86d30dae1b9c37486a312111946367865092c7057c4b0c02302f9257e36a86d70d85174e36785d292bb0dd4239802305c5256e26d842e9127087c449495986a20d4c19583de92af22a42d949558fde0a8a4a9c54912a30e8c2b446678cce0b924a7c31f0ff1253629f894b88da16ca483c1450439184e1fd843f120e184c209488d8432085c0d8888c9293111c24c87de928f1fd429a48d18ff223442b445c98b921b524a2c37508e6008c16f47f987360cca14fc25f03d60a7c3fc893e8b7f021404185be9287159c4a0c84709f124fe0438204911f040c1fa45f9911e17e249ec4990acd17d636b85f492771b742fdc0b10b9f173c2fd4939838e19222eec5dd007524de1fd8426914f190c315890a8c2f229c30b45cb8b96185a49ac03b0cd21b7c2ed47ff8ffe14da499c15f042924c6084864890db0c7c29b886d0665185636b8614925f027410c46618cc20b92496c1010545206640c86728c272214309492b828a05ca494c10f0155249e20a8507066924960e682a88aa7154c3b149238136085a490c25d0429247e04d8225042d24760ab82148cc71a242e0c2e50b82198a48dc145085524660a582710405245e29c80ab122b1b6c489c69d0bf12446055829f0fe31fc42fa4815823a2052487c09b0431243620282c908a610ca46ec45d11b9242e0a782029213104c2808566920f10fc0a7817290871414421465d821e213c2b3402d86160c3c172802d0cba1b7c2eb467b8de619ea2dcc03b0bb616e43348310920b00ec14089038bc21ae431c49018a2e240215fc2bf0679240619e85550aae23fe15f82ec91fb025c02048fb84d60a8247cc327067923de31386e2890b121429041db83b6010247ac4af11e7101c20f48f185920d4a477c56511db140c19948eb8b72197417248e98136228a473c4c9078e15fa472c6e10b75238e18784f891c3118416548df8a86159a46ec2c91146146c21948db84d6132422187d291b30c7c1a248d78a9e08d246ac5050af9234e0d981ad02f9234637486758dae19d2467c27504092336267857891970c741a748c98a0a15a2463c2bd083d231626484f091870b241aa46058cbe0b922e6c5cd0c092286450853491831e042238784917f091c39c48bd878e15f2378c28f042d17462e886f10af9084e0ad828b042522ee2aa855705d922e603b877a916f01dc3a948b5825a05f2459c15b008122c6218875a915f01c444048ad880a107a301c6e70c0522ae292853e9153148c29f46598d721962453c5cb0db122962ad823e91470b241a848a18fe60aa2324c6490551227e2a48568913b140c2b4489b827a1d6244cc15703ee086244bc3fb087a105244ac3fb087a10543ecc7d90a61224e0ad8285043522460ab81f70425223e34e86ec911b03b4020411b82360102445c1d902b605f2303c5cf0c0d1f663ec86a29113076402048878d82221637386a2910701cc440c139001121fe17082df06060b022e4c3f50b921a6243ec3a3019d21ee21c853290f3102442e4877863e0cd2407c7f3054d1926324880f0a6521d6223853290e70b242194871873a0cda2fec6e10bf9187e373861e824f049c3ab486f88ce14fa30dc6e10c3521b63f586d290d71d64434c13d0e71219e21e853290cb0c54170486386ea0dac3ca4861888214ca42fc52d057a107c28d833c90bb01cc00446a58dae1a9242dc75908c61d7242cc7510ec216843af46118d721842421c8430541215e41d869490ab09d42be485389961314428c03b05ca1774370865e8147085410c80ef0145213e40182a88d371a7434d484d86da14fa425c3ef0dcb1b94373869690930c941a8484790021b02422c83b0d7d210e40d857a90830a9c40dc81b0de120ae324882b0af91ab636b86ac8c5f173c317483f873a04241f7483d82120a9241dc6f30de120e635686d70ded20de36b86d4906b101422a843090671aa43684831878e0fba417c101055120b61e085789057173c37d48298262209e0fc8008904b1bdc315c6d70c55208e1a288218dee19fe36b867e903f0c9c290481d829e10a240dc6f30c7d206637385f2902f0e9c2b44815824a0102365c6cb0a19204e2148509040d179632d85c5807617142f2481187460fba018c03100b9203e2e786dc901b0abc19a480b821e0a8a33bc5cd0ced20261da82ec900f200c1514805821e0a8c2b488038c82200637386e48fff189c36847fd8d421aa637986a88ff707040a7829f04061fe631f86278de6189a3fbc5370feb0a8c3f9c6d50fe31b5c3214029819e033401480c3018216fe002803b0b761b842ee45bd800a16fc2de46a78d8e1a9a3f7c5cf0c911fb61d883bb05d91fae37386728fd30fec20947e78da614da2e3c6e50b8e1b4c29a47e58a92159a3f1c43d07f61f8629986d30b8e1a8c20947df8ace1f7629987db8dca1f6637386d28c47013c0e9c03b03a6176c36f86228faf116c0af817c8fab04bc00447d3829e10a43e8c50904051f3e04383468f9b054426584288f97022c1e482690f930d1428582048f8f0c2c1d083f48f8b0e441e183ee8f870af419e47c18f821ea422087aa8f83111c21e87b08f7f097c3dec1c70541) (ReplayFast.packedGroup 6 0x1d5c50586d3110a1fac36e85cf04a21c44081839d10da249a472c8e5012127b62a780e713d928362ed85dd0c9a16ec1918333066a0bdc15b4a0381b603742be4927815602c44f887fb002a17742f0864b124e17b450180909417153c1e589ec9413070c4df8491094618124dfc4f909e60c2c4df42778a9e09dc502c4cd0af5249e2468a05124d281e2468419140b0ac43024a0386460ccc19a8399056d08f611e872691af130c21846118a9e097c0f582a30c7e189c318883b119e080c46b8237140215f42bd8083010a069c095837f018e054c30885fe940309944e6423d847a1d824ffc36f13f527f622e83610a7d27ee22e853e93f3119c1b088aa82ab183c0aa423d847a1d7a4fbc3c113eb13242bc448d891a27ce1fe841293e30c841c6833293df131c24684f293db09e42be4971857625c24f5c2bb08a6107a4f4c41302e60fe40a2843093cf211427949e5802202c24f1c2651259240e48182b48baf23ac2eb49d193a20d424f0c2c3098610ba4efc26d04de170a4eec31311d619a24edc36f0ead276625e84b305d9275e132857c93ab20a429049d383ee0022415c54f04ca22f211ec59d0eba1d3c11e882b10b1221e44384f293a3027c1ef834c937b0e74199482b8e0207343a689bd1055273e0d8816a9393153c45e482b8b12167c3ab87630eaa153c13283c710560a824dec9bd139127362a789ba939307342c4876313861d6a4dec9bd0b12167c22e81cd06c20b243ab87630eb2043c1328449054e190432188850c2a27224dec59d0b12167c2d089bd06c22434107816511460cb400449cb885e10cc0d984de939305cc0bc8145002210cc16f83f9055e10524e3c2c9080a24344e2c42f036604b40b449c38a9e09944e0c2a1103626ea4dfc4c70c0926f61b0845d12ad26ee264857a847b08f43b049b98b86193c1634993829e0fec215423d847a1d3a14fc45d086108f614f875e830b00ec2f0861d0bfe0614063823c914b0f141e588508ff7005c08680b08d8b0fa427c429f853e1b14380477f82061dfa3bcc32306651b1636282750b4216243c546e184a21c42362c1eb0b421b842c4859d0f0a1e2c2a786c50c561bdc2be857b07820f1c26184c90efa1e0c1b082c908ba26e2362c93f1216233c101877d0d8a1e0a14fc75f053e1d8223fc35306a216043bc41a38a9e15ec11e81a308fe1f0e01d86bb09a90a7e14f82530f851de628d842e8e930c2c428474387820b0c1a9429f8e9e1c0412f81eb053e1ce445288ca853f1c042cf85890b3a1d240f5825f0e861ce43ab87630c7e07040878627053e1fec467877184061d54362875a8e931cf43b887790eee0704087826b054e18fc31386a91076236c3ba845d0e92141446a857b0782264c26182c9137310bc46ec51b06991d2649f8203040a1b143b7474391961d0c3a4810f039a0a9a465c1c105411bce13a81eb0de6233a452c63f0c4e24fc1b087548f871c043a787110202097c49686430bea07ac31f86270eff02c40558015002e1bce36782028dcf0f0446546cf82961b3a370c5a10b3e1dfa36fc6710d2a0cdc1fa82af06120b8a367c1470b7d1b3629187608d8f070c27c46c58102051446e46af87460424066469d837e123c42846918a861b4436e86d310761fbc400896505460a842b480dd06f20f4402785c50d251a2e29684070a411a160fa828f11491a060fe81fb0011199629687c28caf0ffc365463d8ad6159c1cb83a90a8a198227dc1b509f5001631e80048c7718f431d46018c7a18022f7c63d0bdd175631e85d485cb1a44172403b8d2200ea329c6910ca5183e367860e8bd71b3c2f5464f8d9e195a302c6e10c0916ee37085ba8c971b8432745d98dc217622edc6df0bb5188636f868a81d7192c07546198c961862304c64b0c411436373850c8bcf1a7434040558d8e01522f1c6c70d89177e36386ae87031bcc1c0450d8d9a14321c0c68507010b9633282e481d7182407540558bce015201dc5e30075176e2ed803a8b87177c01d40058b86001227dc583090213ec26f48b3844a22ca4b4c47112d123761b088dc936f10f43f4421383ea084a467c1eb119d222e10f888a89bb116c26e49ad851e26b24dac4c913670fec21449b1859210ba2f0c5e10075239600288e50bd126be2618586935b156c2c345bb8b760012319c6330dce1bd24d5c39b135518de32586368c631bcc31849ab8b8e15924d4c09d042d17461e085d0934f077402046cb8de61b2a11dc0c7047500c600f803093070abc19846b58736260a32fc2e509aa197c37086b4934b0dc418a83f6934720ec36849a187820d324cfc09f042d267604d83529337150c4ccc5330fb615924c0c1971301182e305803a822700ec089860b8bb61b7c3054997878223c2481c8eb0c991ae613f89030075178635c85e0932b0d0421549938ee21de41e3876e80630c6401849918a8615a24bac095069d1b5e4ba85328dab14c4339c6d50da61b5c37386e90ce623b42b448b3842e085404b88b2860b26041828032931f008c05f482d898620b24c6c31f06650a1614382850081262e15782d89113078c4444295852a0a5c0204989813602fa4c3c67b0da1261625085c70ad5260e29a87db113d260600e805c92ff1b5436986d70dce1ba4339897d8ad225ee281833092f30c7c1a34977894e12843d549758fb6)) (q (ReplayFast.packedGroup 6 0x234254cc34f043206c40798298952f10ec2648936936b10ec4da4a9588ce22aa549c50113312a4604080f5017d2a3e46f826b100d2a360fb816504392a2e37a880111bd2a261a8834d01e2028603280a0950f26ec2808426950b190c34c86c30dee0a9c2bf88bd01fa044426684c70a9a21444df874905fa0fb24acc35306a2256428f80f3133d208e10a821904ba0204411857e95070d841654a8183a20aa253bc54b14ed29fe0e6817294fb0c7c1a1408d84da06fc153406380c6023253dc111055129e6192833c94ef15344284a7581020d4a539c829043129c62a685788e930c3c3a44a6f901618fc33d883b068a140c45e4a6d893a13ca535c7eb066529a608782a694cf140c4e8481982020ccc40c80aa914f073413588a711f5299609d800894c710142194a6184d2297e07e82a294bb02fc08f807c94b7178c3224a598caa0b1240fc527103d076e0f381da94af221c20845d9819a033c070802f0bb21772490c14512412956162864f0cc1294e2148427029a1792528c9130d3602ac4b583ee8bcb17941624a4f802a02c24f9c5050af523f61108285042a085c0b388fc892b12544f94a4d838612743094a4b83da07bc2dd484f909e15aa51cc8df108f211c27949e1829e05da353c6a70dd6159a4e8c3c70af1256e33d883b068627842bc4169886610bc0d981688c031044283833088f708dc03080c7846a08dc23d80c70c02199a429c09d065a228a412c1cd105d201627c84f3061e0c2c4294693859210bc21989d103660bac26f45fd88ba1d6a2d7c39b100909c60f58275121620944e641f184e609c42e140ad8e9e02b400087530e0211343ae86b50476112c222844d08721d7435a875912b615242b08257031614d436886dd0da618c433d883b0fde20042b385690ea20bf41c98a3d0efe1fec0f884ac847716bc3ab41f18b8a177423b847b0cb61a4c2fe8a3904760b1c1e98763068607c2524c511083d256e2e38116923320dc29a47a7874e25ba3cdc9a30a6911e61cd896c849b070432e41f18b2e1e6c3d382c912b502b63a787010ea600040f8829b0a721b4c40081170e22093429c86d3100215242b483a507260e6c2b38117094e125c056424d849a1ce20f8c7530a9214e436886dd0da61fbc30c85cf1002045c2b485670ea20e4c1d28a3d0efe1fec428847908f607c211cc9a30af9039e06c80e707dd035e13180d7054502b629c86d30fd61b742e786190da218c43138239015a013c00b81788c1b069c0d08172822f152440b40ad8c0a08e4056860d066a045c28580db01af035c11b40ad8c0a183411c8919002a045c06c80ac923323ac32682b68d9f068432f43fd87fa10422ffc1eb123108e605886cf015507c631885c30bc217fc11d86cb03e207cc2de80c7002a0eb411c829d016108ee2858323047528163028a15140a2142523c1bb04da0a82522c61b0bb9290e20681650861290623b88508d671ce412687108c4b07ac48541d58c4a0752256c4ad05ca1aca51fc04f01611346268857a947b072c51dc10b055128e6132857a8cc7198c1d54a378512085a367c0150cce23ac2f7864d056e0cd443b850b06461b3c04880e5146b037c11b46cf802e0054367827304e22142519c3a51463127c2b24a2f81620cdc00a82b6945b0ffc2094a2b87262142000c0010e4d28a60a381728d9f080c3678204944f042c2e14a25858a10aa511c7f30a6900060008760940f24ac218449b891a281c24d8604920f241c0bb400180021d4a39fc24f0e7d28860e682a081ff005c07f80b0943f12f41764a1d8a521d6250dc75d096e1d6250cc9c70e71285e12f874c800300043a74a1584fa09ec2ee400180021c02083c10707e926fe27c89bf061e1772509c1090545282622681cd13db14cc36e87ef05410e0617b8380938f0994465480f871a0fba343c4030855195e17882ef066d0f464078538800b199c47580050c9a07c432b82b6875b00540bc42f786660bdc19a43818b821a241d643218b6a176c2f086870d1e0f4418f887706660bdc1d6423d864203141ca85b50701068e22989c6800308f400081a30ec616342c587570eba043c493c44d039a19223fdc0fb04c60a8a3bfc1bb04c20a822d3c5a70f16162c3c245a78b1e16943dc41a38ec6163c3a84001847a249c29a86dd0b9e000400b87fb0162042c3a881858b4e1d5a001c68d07a1000629a86d110761b742e786f30a9e1b4c3f587ef0c62189c0008265125a000c465857d0af607ac467890b040616d4041814b028e06142ee84c70bfa031c0d146f38a9e280c4f680aa800314d436e85cf0a9e1b4441d86d90bc61b4c3f586310c4e1d343a881eb04ea233c37985a70b4a15f42bd8203010600043ab875d0b6a131c0a5877f089a061450485dc924f08f429a86dd0fde249c132892d119628463888a0f84a61ce2001c5350dba1fbc1328a0f0a9e1b4441d857d0b9e28340014a0f8396042c1534a0d81f6039c05540038a6a1b4c3f5854f0da220ec132857d0b6a1b742bd85cf0fde14bc00187570b461d742268277098e17742f086050d1e0f4443682f710ed16d619083790665000e132829b0a9e20ec318857307c6043c41589290b6a02c415384e1002a06ec2f085ed0122000c0f9832300c2283436583fb0345249e100823d0ea2169c2d2875d0a6a1b4441d8277089a) (q (ReplayFast.packedGroup 6 0x2c0a443c49d160610ec4434b4581de2c3c0204b4388ba26c2594c7590e4e112c3af4abf81ca02aa546cb290fd1268655f874c933711241598b36921f059454680b704291f3e18f87ce8e6f1aa441d8a9713ea0b0c4d0473592d615f20d6c1ad09bd1cce114890e82ab05544ef47318932266a397c72f0e6a1ccc39b86ad0e6113ee22e84fb08612d0617182db08ba0b2a59fc75d167b07343934b3b8a8622f259cc75d13761d6a3d8cb390f621ea422187aa8f6310fc22487b096731cbc399843b0e612cde24c8418966b0ae41de833c96671d8c598c5930ead2cbe13a8202965b0da433244e58a9a0f142bc84e507d92cae47786d2965313244434191863a0cca016c02d032126661cd8998964f20dc2984b258afa06a42bc410d821a005c05748ef8fd620044774975865a25d2591c5e10bda0242590c4a5073e15aa58fc54315f2237c2b484a5071e214258ec46d1541182e1108216822b182c08a4b1b91aa242a46bc2470e9d12c60a288d68313062425884d90911292628d8a488697117c1a54aa78736150c2b486e31076274433d831f078e0d0c374867506621bb434d88bd0352236407283ef07da01442e1864f058e0bbc2ed866909920c4a542c3c7150915460e88aa6847b154411e41d9843e0762474c36311d10d2e113834a91e714b4479406d844e01b24f5c40513d525c625c897095bf116456f4133826605aa58cc44314fd20661d38818962f119c15e82d905be015c01242d38a92097c1694b1589422bea589c051009e13d24cfc21710e70274004479782be1e5a0f1c15700110766230815f059221cc21981e303b2267a535c137001121ce0af846114d621ca52ac3c7078a2952535c51d02be11845354b1188d6107a479c2bd08d623ca531c91d00111e5e22a8a628e7f1cfc3cb499f8a3a0a144cf8040961f07d40ad828b04292c3603280089617299439c4b09849e1ce2583c88512a12a862938aa0960b085428f834c960712743f44b018eb22bfe250886895fb10340ac843095f720042b54ad58a4e2b521a5c15f069610c4287853e955701d400440ef843203bc10a4a9f8a8615e24bec7eb100225f2353c4990d4e254248ec1f7123921ae250849910d52a76125871094df128446f4a6b842a05f4010828493cf057c2188215043203bc54e450d8992126421d89e709e6097435f82150d52051438341e983d21432416c2c9136220b41a64a6784da134c2bd4a1584961bf238cc109073a1c624f3c5430932279a4e9c39b078e150c37486990dee15941f684e513a1269e24c8a388bcf0c7c1e385e70992051441147478f06071c3a346ad89322aac4a845e789921c1c2f386ad01021bdc10b825d11cd254624c87e891ef28542ee83cb0af9212e17784168e3329ac1f7416d916a05b2385c4eb08511ac624c85430aca132437186a90e0d179e1e384c90e0e1ac435685e70dee299c1a2470787f610ec21444878a4e1d4a169c1eb121623dc2b440a383ee059410c406d80da144c22f850f02be085421881b5043203bc020852301461d3c141825b03ba259a051c23302be01b4289821508be143c218821901de0aac54e406d890e01b405140a9873a2632051c45f0a7e057c1ba89d3014501b622f853f02be001c0fc8219042a03bc0368a9f08620b4c202817d028206ac4d3406d82be07e410a825d0432024c0778081090e160c03685a90b5616740ed87d700221c643ab80a90e0e1c2c38187090f170f1c08485430746212a054c103015217cc2fa88010c86040c151878b0f121c6e2a189508e331c6437e871b0e2a1c94242c3c714dd01b60fc8215036a160c10c806d15f6121426f448782be121c497c1f9125d2bee28e840b042a160c26f434b82be117c54f84310696147410c448788be14fc0af84870696274c10c448782be117c219842f881a0022037c1f5080a11442928433139610bc0b2855d090e148411f806f001108e629a826b04712be62a284930acd0cd619a850708212bde1c883c507dd2bd611581e303b20a140208ab5812e086a1cbc39715692bce282856695e305cc29bc6170a6d2bbe24c8aed8a662bae3ed88de95d3127439e4ae7844a025c05f4ae58c1e170a571c1a1033a10a2570c529083d2b7e26c840b13612b76025804d09f1231e29688c695b711142994ad98c2e05d256bc63f10152b561ac853e95a7151424b856695a3043c1544acf8d1e0f524f3c43b13cd2b3624c88de913b20043f5839b113a1fe2565c9651593206c405469d83a2127c34e4aa58a4e2a92563c68d07a511fe164847e958b043c561c39b07dd142e285834690af15f442b83ee95830c941ac8a8887070e0c1ef4a578932295a55fc4990c252af6177885093cf26ec26489e69577149c4264ab988d222aa55bc38f156b151c2b446c989f225044a186c9071e0e7c2a287ef15670a841548a6104ce04444284ab1829e1bbc30c817294f7114445548a7839629ea421c26b114e13240e68842955f0f241e18850928325042b54aad894215aa106c20d069d2aae35286e911bd19de33b83328fd310ec3f44aa984da09bc4284aa588e62a82247c48f15492a9e0df869d10a22a962a285669547133426388509097212c2b44aa186d214fa372c6e50ad120460818810953f117c21a4a9d8b0606d414c4a6b94d61a5a54dc36108e614fa468c31f0736) (ReplayFast.packedGroup 6 0x11145e540b78ea21d7c1c1806310c602dc39387530e9e111403b854f04ca2a7c388875514260c9431f85d1069d2a7e5e6882a90c70e0c3938753016e01dc03987110012218c3b08adb0da6200438d48638212218c3fc875490c714ac2ac81f5064a148409a8409043a218c3ac48cd8ab214ac290486390ce09743fa47f982120f1c29a88a10da21b7436d883b0fde1a6c5df82a307e62e2c3e288cc899f150c1e3853512de1b4436e86db073e0e3c41d87ef0d36299c54f8bbf099e214408882a90e47014c1f946e78dba1fbc368883b12ca0a8c084872287071b9c3a840f381e60e0a373c75f016e018c29a86d10dba1b4c41d87ef0fd61b9c5e187270e9e153c13289c7105615f439c875507820d3c18e87f904a61d82373c5350db61a6c36987eb016e018c57d88630e221d541ce883f0dce0cca57dc24b146b2ecc3b049dd946a1c82431c3c7067e108429a87190db61a6c41f89dd0e19203e1e2880e80c7018c3b147b98da6126457d47178fba15a214cc7b916061d2a031c37500c504a607681290531018e031875681731a6c36d40638ea202e443185b10172018c1b1836b0f1a1e441e385350da21b7436d883b0fde1a6c415876d04961c5c0848af711420a8c1f98b8b177e2336136805314ee23344284bc984ba099448f874e8e332f243aa40b981721c625e8c8d9130f261c29a472b9052089410c815703611c66395882906c6089410c815703621d541e3831f0e321c425e7c57b14ce133c45245758a0215d42144857873a042442b85030e31275e2a789d6979b2c9c37b4bb187ce0a8a395c72b17612f265538760939f152446841af83ea2e0c4e78216826706bc099472b8e561d5a410c2a10546072c08a472b8e56018c3b1875b0e4e1d842228bc90eaa20845e5c39b10d92f263b0835b178f2ecc3a9472b8ea21cac3ab4bc582f21cb602481148e571d8c1b1872d178a0dac3954bc58e5a018c4eec9dd0a6a1b743f78249178527763ad87390e221e6e22281c112611d0636d869b0dba1fbc4ee472d86c6092c3a087298e521cb43cd882a8e8314d4368883b178a094c3a04bc58a6a1b743f789c70e9d27761538b8b07e6072c4ee4a85839a11345424bc38e222eec50941b5836a2eaa5c2c44b0a611dae0e082a88bdf1df41e3815f0cf620ec2f785030a9e0d145c2876a80c71d44031875690430dac3a940639762018c3b1836b125e1d54112815f0ea6008c23086cb02fa1b442988bc30e9e09944108081014708640518826978708940af81f5170603bc04981db11022ef65de875c925f08940af809b125e028c0044bbd888e1d62365c3c70cf620ec46c882b01022e0c3a745ef878e057c45e857904ba130c10a851d1755018e3a880630ead11f60e589de871b03dc08285c280c72ec42108201014a0d8c1b587630e4e1d543a983c7063e14d436886dd0db619ec3f7869b177a236416386550cb617bc031838d01fa044452389b8871b0fbc5c5838d0c09018e41d854b13a222f423e826f00c61b2a5e0c66f06252efe1378a5e977b0f1c53e4bbb84ca1d3a5dcc5c313be06ec15347418e8220ac39e4a1984a6092c3b185350dba1fbc3938a190e9d2ede0a28af0976b03f41f74bb38a8611e2410c3c71392208446c440b886610d420581ac97630dd43af472b8e5a1cac5b0870c964b2c9432f85789037284c40d882a946b1e5418f8718823f047c446447b946a11ea57ac3b3077a0bb2260c15f15ea05f208dc123023511fe22a8363121a11fc0ac8095001112d626084b505d929ce13381bf054116062c0834c8faf076c3eb41e1844a29ca018c1e1023e00c25d7c0770f2926be4d784f4975b0a544594129807e04a2423c01f00811cce42385668d9f0ba4160895c89bb057c22f8227171e255c28984dd01de25a4020447788ee1b3a0d8c071001105ae29f85130a221ccc10b834f036203cc0b58a5d8082001c00f8a5c933f20a44cf4bab886e23842184ba986ba118416488dd08651d0e040874283ff01a40ff4ba7880a275259ac32506ae2cd25d2c4090a411bc60fa86f09747156c0fa85209743173c4944b9f84ba0a8a5cec1c715a12e6e1fa837907a92e6615e8a4916592e5e1928848972b101425d88c68e27092c389405780ae016c0be4b9384961c325c8c22715492e3e22f8b7e870f0e1c2904189881615740c4420f9702083a349c32506b21a4a424c3570cc9083e1648849041e10ca105c449082501be1648a7b121a082c0374b8d921a083c478469397021a4a5c5c3ef05e20fca5c4c5eb01212e1e13282a2970b02045c1c1f504312e06206851b06ae2c34451484d88be08b44264b7f844e14fa5afcb5f054d2df612f82a096f7043c49c491f83ea247a5bcc04d09ed2a060888a80820f0c3c0834b7790022642577c44715dd13b627682a096eb18c43f78801046e0a8406b856906fa154251cc1c7094228e2353c5490d4d2dce24f856a96e3127c1d4856a96df12842b34b6d829e26d25b5c3c711b12da65688803113d2d9e1b9822915292d961c5899096c70ca40044b61863e0f1c38c4b5f94b613da5aec09304312d6e12f8a1296b3237421b4b5783822b425aac1110b892d4e0a7820896a30e8c4b74b2f83d62cba351c6a30a652d3e0e08b48969b07144284b4b820222825a4c8fb1006237a041c1ef0106081a5a3c4410fb2)))) (q (q (ReplayFast.packedGroup 6 0x5ae13582650ec902de36e86190da220ec3548627029e242c5a987d303de235426983cb011e17b42f081cb02e501c621284f680b301643b140638d5220ec214850113e9016603180b700e2137402c411f844a2a9202cc0b7004602dc1128071154a02dc112807100c62ae402c82cb023101661128ab9013602fc239853f0a261444446834f007a01641ef895d05ce0b0208cc47310fd01c6038875681df14c44d189f480e301c42d840ed8da214d2051c15f044a028a038c0b7044a018c077878701da24bc3be83c70bde1b44298802300e21c540da877b0252024c08c4071844a1cac0388119812e22043eb88c081db02dc11280630f060464165877d078e008c08f8715036a1dec0d78781087a14c4368867b107605ac0118225017e01cc004889104ba03b447381e30f0906d61ce80a90ce219d433d869911b22a441f7416b8102024c04b834503c6140c4fa87848253089444c885c823f0f1c386872b0f02020421e85310da219ec46c88b882331e0c1128063013605ac38a8023017e03d408c85110a5614a41a7877b0f020f041ce843d01730fbc05c85308233089404d8063004602fc38381450dce0b0c20d87190f0103be08c811f0ebe02dc4978711021220a40af8225043203bc10a8093025200740048041081a06d2094c22502be085412e8219012603bc3eb875d08c205f444081b70eb20a943f988748233018c05b811f125e057c08c81e10f4202040498baf078e057c112831f068a19fc37b882b0e9e07d441184c3085e2eaa08cc07702be08943aa87530d960f1c18f86d102521d6443a875d00461f5c08c8ae68253057c41488350986208a08fc0b700c604a4288852b023e07a439087a90f2a026c1a78bc90782215a0f4c52b0f2a14a43d687b3044a144c0b582cb0f42179c3da802308e221fa08fc1290a5214ac28980b7044a018c08f87590f52026c3738219058605143ba411f825202dc031816b0eaa14d41e382cb0a560894368867b107620ac011811f0102025c46c83450eda140c58780410f2227d416a8792823f144c08f80be82d701c40b541e38046206a0d7c2bd08d60b7a094c0b7044a018c0d7802303c604a4165875f0eb61d54388843d078e042429886d10db620ec34d838307e607d418481e905c220ce238875c85ab11c416a481b88e21fe60ed88b500111ea63aa83c713ba1d6c3fc87108f3b20cc2984129816e08940f1809b00c6008c05f81af081e22643ce8129133d1e76112809b113209240a047758eb61c661fd843d0a6620cc2154707970604a410d41e3816e06bc038816b00ee0894038875f0eb61d543a9843d0a621b440f186ca835f02dc03181af0e0e0b2c38687ad0f521c743fc879c8e1b008c112846b02720b840048829012602fc02c888c8e0f018c3ac841b844a008c04d80bf0d7e04a420d8073153d1afe112809b1052085a20dc46b044a008c04d80bf03ea1564446805905c601f420d806b0a4106be05b88af0eb105ae112809b1132002205bc7570ea202dc114816b035e2c742d9445d80ee1c420d7c0b702d6018c0d786bf016e08a422e8aba8d7f167459f86bf0e9e0e0c13286fb0fde01dc41e87108d7f08a455d859d0eb6119c3ac875d09922cfc3aa843903ea07a435f84f3093a2bea0f4c4c90d5220ec383892111cd06be1148073153e06ba0b5c75302d607a438c416b80c602dc0b582c90e1905ae03180b703d205ac38c875285ab0c64170416b8452026c4a5816a83d3018c05b822903d2148c4fd41e985aa07a43ad45d184961c7a0f4c2290a46167429f81e903ea17420f4c74f0a9e1d4c3ae875507060c7c37a84670eb20fec0f485e68ba31d4c3ae87550bce119c3ac42d58452148c2ce853f01361744386874f05aa153c13280bf01ea2cfc4208b388e1b08a4373c09b12b102de3ab80b70ea10cee0728344816f1d7c39380b70a6a0cec51a828d916e1c4205bc535016e0a34368883b070502de29a80b70dba1fbc373807700e61d6c0fa8711001204245cf890e8dcf0a3412587530eaa0f1c36d869b107e1c42146c0b700c6026c146807700e60c944148009069e0f04373870d0e22284c31f883b0afa153c3a747298dba1c443f78a128e1b0974132890f0ee91b9e46684cf881a1d6a146c5350dba1fbc1468bc30e9e11f64e38a0e851b1d4c04d80b700c6092c3ad828d0e210e0e3a7882b0ea90cee36988010e361d82146c6db0d36265c41f40b7816e1d5a09aca47071a0a8c23e82a8816f1d4405b8063070604d4146874f04ca01dc39081af10361e82146c135070602dc0318729035f026c19288291532085a09ac75f070602dc21080630e1a133c03b81f501360c945c18217035e0d3c09a816104ba0a341e083df0082211c2af80bf0a42016419d82e30dce21ea386c38300e601dc05b8a9f0eaa1c341c18077088a14e436e87ef0e220424581c76b15f7092439c4a9f83ea026c1928b83001204d44664a5d857a118c16c44cf8eaa133c3b0470d8ff21c321c1c383016e1d7c52e87298e5211143aa8a9f0e9d297604d85350dba1fbc5e18071001220a4096821887070e0c3af4863900e1c6a1c1c863016e018c52e83830ea529760fa842101362e0c10b81af02c20a3452e48638ebe1d4c21080b70ba214d436d869b0eaa0f1c41f8a9c8ba3026c0d7812d17050e0e39387550ec2) (ReplayFast.packedGroup 6 0x1845c442718eba1d3c1c1854f04ca27341b0857b167215f42fe84c3059226c41e088dc84331d5c3ae816f167e043c534863f0c82191c41d87eb0d36203c1fa83ef06120c2c18783c704e208643aa875b0bfa140c1b082c913160cc218ec3a10eae043c3af85350dba1fbc18e87110ed6283a18ec5350db61a6c36987eb0dba173c3f786d10d52043c1ce89bd01fe2d8441f80ab066e1de405b83f5063a2ee43aa83c101020bbc328864f0bd6230c51782c501221d6c22589928743004c38041a5834a10a21b6c4051052279a00dc3f50162013432b83130036175433742198af608642be434b95a62d32138c44304e10c6e32882b4860711cc5bf42d387320c2c1fa421987962a8a0f1c4c30695004e009876282db29845698b4d156502660a78b188027004c3ab4089894e2a3a02cc4c90d5220ec54340138ea2078c044801300b202641b6822d0a4e213410c82cb004611cc0b682e109fa22d442e421986362b5204cc05903c61d843a680990ebd078e0448013043201640098089060614ac3a6875f04d60b4c388810903c60a8c3aa863f0c860c94313883b106e106c3ad88670eb20af4424887916220ec44ec4303811201641ad874d0eaa0c0c08481e383c61d7a181c71105a701dc044421986da08b410c416d845a0db40118473128a0b8415c816c811302243a9409985a614d2044c75100260c0c04480590b661d841cd8aa713221b8c41d874d04d625941e08755045a0dd42398023153625d4288834f01321fe218dc46f0b650c0e04482398ec22ecc3af421988e622a2044c21906ea022210cc013011208b402c859d043208e4165802308e62514170830302db0c6c01f805b02da015a11cc01304720222186ca9b0ea908e611685231535086622f895681131d4c0448750835f10f449b40898bde09ac052875f0a6a251c36886d301fa0444084862710761fac388824b0e9e153c0f5823907ce02220a3c83b04d6141446a8bcf07821c343ad40898406022410240b787962ed2047c05307e902261998503011e15ec2f681a70bc100c626488868027004c3ab4027839a12645a440138ea2004c10c80590e9a09ac3b084570e21004e39381af016e00c402c87550e9a0f1c1358077081a1c4431f86450c8e0424313883b0d36235445e857f0eda080c102854b0a9a13340e681470112022c3a483f107422a8c33085bd004e004a0d7c031085e01dc19280590e9a09ac206863f0c4e20ec0d7875b00e60024186874f0a9e1cd4467440d94261c420d7c627035e25ac5a9430d881a0c3223ec467118d0c360fd88cc816f02dc39341e3878e09ac29a82390da21b6c28285030a961534313867b10761a6c10187cb068615fc1f981a7084a068a05bc0b70ebd068e3a484d50cbe1af418685c4816f17bc0d180a5016e09ac3aa8535078e078a22bc10910c5106e45182c90e0d068e393875f00b200c43a6826b08ba068c20d8b290a65068e3a680a5016e068a20dc1090fe9086603b8030816f09ac05b8adb04321b42195c7130ec90b4e2a1826b0dba1fbc4b78bb1047100c6018875080c7132403141ef954629dc2bd403180621c9a0b1c9550d3d023e18f8323011d00c620d842f006217bc0b1875304d604241ce867f0ec1058e16983c7078204242ce816304d61d6c3aa8b3f03de0a9a0b1c26b02c61d72169c75305a60cac3ae826b02120734153863f0c8e189c41d869b11aa01543b8820486571d043ae42d389c21db2138c4c9039a0f1c1e582a716be18fc187830b0d5220ec5298501179d058e31581630a0a242a018c71100621d4a0f7c70d0c7d00c613885ef083611f41e3875502d21d7421781ef0ec2016413583c10a860e6c3ad80310e7213742b441ef82d20f1c1e583c5078209ac05287610a860e6c3ae81ef0eb210fc38a86290c5a20042ef85651326124c2528a5483df0b4c3a780a50a4a07bc5bb862883df09ac4858b5303de0204047834f0bd2146c195897105da11d412386050e7212ac5a7416989c216ca0b1c4c9088626ec31588390fa500c622b82c9006223c41a680990a3601040b48163086511f62f7827104d61cac3b04271883617bc21786fb04961db41e387550e9e11f413888cf01020f04478875a88fb189c31f847c8347068c3ad462b8c561bdc31685df029e110c2ba89ba8df717bc135824b0e9e153c2be86fb0fde11f23b6c59d0eb91d0613584c90afe1bec37c862f0bbe236a395c39b12ca2ddc37a4729829e11142168813058629d2391c14f1365106e20d87508e4327cc101441b88361d7a02ac3c7107d004e00980548837106c2f7826b0e3304244a3441b88361c4238ac3fb087e053c19f890b16a607bc040808f06a617a41618a4b08561ff40da470d9076189c16488f10e0f020438340b7816e2b6a383c209040a051428288d50af60f042618b5883c71b4441b86270cf620ec54287cb117a23542a5854d03c6080a217c757085e1d42373c4a3154510be1ba842e8d9703f45aa467f900e2642217c42f0ebe17bc13587290a6917be02c874c885f01dc21741e38296078c0888740885f1d5c1ba842e89bb1bbc3f788ca885f1d4420dc7530ebe286451a42d5938a10ca160c051022908663548627029e11140d78b530fa226520f4c04f0e45078e11c857f0a961f0a0dac2b3082906be313883b163502de222826b016d)) (q (ReplayFast.packedGroup 6 0x7cc3b043cf883619220f9c1f30eb90cd62a186d1107615ec36988010dba1fbc00783e3066a0a840d08690866b26441c983a50a8614d436886dd10761fbc4b2857b05420a8c1e781a10696188a0f9c54303e60cd403785350da21b74369883b0fde173c3f5880112ca15ec51984c7099a119450685b510a1119608581d1054d0cd613283350e9d10c60408978866b01bc29a86d3100229bc3d3845e83e7150c02d83350ebe07cc2328567086213b2232c6e30dde20ec3f7857b09d20a8222fc8bf0e2107ce2a185330da220ec2bd85330dba1fbc0f987de866b0cd412e826504d609b4137806f08be1d3429a896f07261d3c36988010a8628cc2a881f50dba1fbc00783e30552045402188b30e01117e3d3806e80ab152c2a68054864315ec2be84cd064101562818054886318fc321883b106e15ec271853288370b0427b43358ec20cd43ae43818da21b7441d87ef083615f219ac727066a073403789730dba1b4c3f78801054209bc1368543146626442478a3d14550cd6393800f039a01bc4b9844d0dba1b4c3f7861910020a841f1826f04da150c40b815d839a2f14154406f8ebe016e00785a9001e167c037800f00b61d843ae815d0e9a04f439c81c70669057629285ae80b7003c2cf84650eba1d643b0849909ea13f402d806f0eb6175422f85430a26143c113815f042a10c412e84c30701016e3b084fd0eb60a6c1978573001e01bc380822d00b61d34135845f0932150c28785670dc620ec2bd84c30046057421844fd8d5a1d8227ac4fd0eb90dce380875b06e608b427a44fd8eb213f43b045af86de0c0a27ec4fd00de16bc11385d483c703ec0f145d58d5a12642a1800f11be1b8c377883b0fde16e42bd896505420a8c26683c103a203ec3ad867b0e9a26e41b7870d0f9e1d522dcc26b0e9916be356800f13fe1d6a27ec06f09fa1436116870089fb1d84356806f001e1d6c27a83730e0113d622f853e80df01bc2cf800e89bb099446b4429820210a440b406f88ca01ba258c0dd022911962d4800e88a303ec513406f8ec21d74037872683e7139c150412b846a01ee095815280df01ec26e84b100f609ac3a682650e9e150c0f9871100de128445f406f8ae6003c2a182650e9e0f8c21084650eb21014228826f04da07342b386e30dde1ba437587ef0cea178c51e85c506de01bc3378755063e256c2bb84f505ee0c42232c499039a150c2b386ef0fde28f437486a50cea1864137826d04d61124516894308ca05540bb44658cae1192258c72700f612c426ec1cd0a860a8431f86410c8620ec40086150af6237c261849909c61d6425bc451080a281a258c26b0e9a12c41148700896309943a781f504ba01ec10b821502ca1c04217c093001101ee3b0807b0e4d0f3618884f480f71d743ad807b085e08a40e689c3079a1d3a237c443039a2c640bc814d08cb005c2dc43cd8e02110c26483cd147222fa03dc72700f61d74217c75b10861d3220dca4705460374410433589422d2203dc00f00f6106c19a44298bf202aa19ac5730e5d01ee3ad875d00f607344e1874f066a1d8210cc44304310cd6007833508370dbc54a43cd8a8607cc38843358886132451c854303e607340fa850d0e3a091c3a241f3904a200c40b407b801e07cc03d83350dfd01ee0f9800f00f60cd4384407b8eb61d740e689c30e9e07cc2a1800f065e030c12e807b066b0dcc54a407b83ea085c032807a83e715cc39787610eb61d740e689c30e9e07d42868758818707344e040058a9e0c7c43a86d10da618c441d87eb110a15ec2be8335098e0f3415882b3000a07cc061823687430c244ae415d86e605740ac8815161a02fa1c0ca8b0af50a7e1658380835b071c536405b82be0dcc2d483a108be2e3c287851300460a7c4f3817d035a2d1402d86ce8427084c12a440d86e629ea1d0c37315710e0e4dd89a310c10e062388864863b0b0c48d42d3872615a2138c067047d08e6264843b134d086624e8a8c83df1254516818f148a061a007c00f0ead078e08585dc828f189c41d8b2f096215ea05bc63f0c4e18c423d88ce801f15cc14d800f028e02da0b1c3611299051e0a382650e9e09ac3a681f504ba1d84009870102c6089c10b891d0102078c56283c710e61d520f1cba10d3d058e3b0839b0a861b9439387610736264437786e90b9e19d43bc81630fde28f20b1cac5078e09bc13589df0bd6024449441478ec2150c00985af0e010276196809d069d02de007823880ab0e04476401b896e119427f400f87421d5c10c87270036003c12e826b04ca1d343a7822703ea09242ce82170e721d7404081c712521fc4568400f8a461c9c08780b70e22003c3ae816300a9003e1ce810f09c20a8c32086430c8e180c3f585f50d36033c0078336816f1c9c08780c90496283c3a7854f0b3a1d740e38b9d0c22270c31f874d0eb620ec2bd81e3070501561ce810f101e20fc02a80b707ea0b4c1e08755061a0c3c1b0822708e61d340a385f113ca1b7a0a3c6271076051c38681ef040605443ad401b84320e843ab810f0ebe14d436e86d30db6173c30387eb0d36251c45082650e9e092c12487110e720e7443880cf038e003e007801a84330e843ab810f02de0c742ce8b3f055218fc32086430c8e20ec30185f50d3609c41258711073a03fc02a89290432033405b826b13be) (q (ReplayFast.packedGroup 6 0x22142fa85e30d36293c3e28b8b0b3a1d74224849d13de240c20c406781861d5a012c761004a0a6c116806701122e5c06a813d04b50226061847306d2149c5bf8757004e043c3a6875904d602245658457078a117c05b874e80cf0094239822d06d2149c5bf802701860dca012c10d0186009c0528573053608b41b4802513f22e5c2d980d5045e096412d81f5097611f40ca851500f2019c04e80f3047d0096116810d02d2009c052829b057a0da423385250eba00941658395080a22b412d8971095e2bd417683271659009615e8a5d05be0c6401241998b8a0fcc5c58bc082c7011c43e410d8ec215cc061829b0b66009c116852702d202942a187590e4e1d5c12681990eaa04341178162821b030c3ab80270a8609340cc8755064a11b41b48b1d041e1d6c0da880b159618fc320864307820f2c41d88010bea0d3c5338b1f010204320dac43f07f6009c2a1824d0332043c132826f04da1d3c22f871b07461b8c37786e90dda1aa43f786a50d3628f452985c50aee19bc1f88313094a212a0ccc02709fa1d3c3c5845e82d315cc061829b02d104be14d82588187167c0da822d03de0a6c061813d02722aac12d40c3845a07bc23387610a86149c1f1829b0e4e04bc1dc80c3079e066412b412f89c22cfc39387610a86009c14d871104b6209431f883b04721d6c59c826f025d08e615e8199115904be32285e30c861854264844309e613dc24f846e8187149c1b7823907722cb41e780d100ea146c28f8009025e04b411f825d09f6030c3ad41ef836a1d843ac85430a4e009c49e86e30dde189c31887ef03de05bc2d786ad0e9a09ac2288a73053e094c3a741ef8a861d6449e86e90d4a1bbc30487ef093213840138727167e20942248a3d148e0a84388826504de13740f7873889fb099427e40d391fe034c18344fd959220aa23bc8df13220bf41bc847689730e3c25c44e391be264456982fd0cc512e625584970ccd12de2ae868a816f07ac1328543151e0a8c25280b6890b12e420f44698abe1482232c401084d11461358450881b021c206445191f60a8c0e3810108bd1036313867b081908e62ae855f101208e2206c50b127d0dce3aa874d0eae09ac043848486431294554429f89322d2454781bf08a10936253824c845b016c3a94027804e1d7a0aec1cb098d05561b882250046247c499829e80df09b40aa40278e0201bc013815d045a11a4550415d804e057438042398a2e15742af88ff0679057614d85730e4e004c0ae875b081a16a4114859f167e1d743a687610a8609ac47d863f0c8620ec30a857b09862d2427184b682bb15cc14d80130e4e06d42b9829b0026210c5b3874c804f01bc38087590ae60a6c00980270b3e1d82013c527004e16a41b986ad0eb9009e393815d0e9a009c0dac5a90eb9057611485a915762cfc3ae82390bf901be0378752818f0bf4063405595b61b4c442844507f606d436e86190fde07043b58179020a0062002c32102ba00143a7806f0a6a1b743f789e300a90c860ae8bba85ef057c10e415d85ee2a740ae40df81be018459142f7800a0cbc052807f819201fa02ac0050a6a1b743f784650da220ec36987eb0b9e003c1f1815d0ac2015419042538c1e04aa0aec4e103e500162dc84fd0baa001400783e309c205740f987110f7a094c15082a30e7a1cec0e881bf03d6153c08a82f70b6917a606c8a030a0a08122eac06f1446175427e84e102ba0a8c539874f0bd2175403784e102ba03b4313863110760e343078a01025707ac2a7812b165d17a603784e102ba28222eac0050e99174641d8627099a052c39040e39076189c07180df11aa0812195c32b0e71001600285b98c8620dc02d82488b6b16d439e432b888e226a002c4fd0b720014380800f07c613840ae805b054206dc0e3875f0ba21bdc41b853310d20caa2e8c2a1037e1d3c2dac54f0b690bde31980d6800b016c0028643106e092629a875e800b1c042dc84e10492057414d82a1036e01bc002843908820cac09e82f6800b14cc368883b09c2003c3a7854f0af615f459c84c309ce0f040af88350eb200145d487548b7313840ae806f167a288c15045b58afa12c615182a1009e12c227ec4e104910d2e0dc834a8433070c10c44558a5a2e9a02ac54300a9083e1ab820e86db11541b644c1843e1302056c16f015913d621f8722879f119c5cc4395889e2e52124c15d03e6016c124875e8657089421c89630f810bde0db822512c61d1a124c5350dba1fbc1ca82a082bb07cc132826b05ee0cac5dd815d05ee01bc12e81f303ea09242208a15044a24cc2e842498a661b642f1825d03ea09bc136800f07c6285411289330492092c387871f038e13241e7415d84ca1d3c037800f03e60bdc27a85330dba18643f7826f04da057227ac44d172505761f1815d17250bde2dc806f04ca07cc17b874f04ba07d4380822512661d6c29a86dd0fde13a429a86d90bc61104137826d001e0f8c27a829d083513d62ed8669099213b627984f705e60c4220dc5350dba1fbc1548395838e2bea17bc2650e9e01bc0f98727167e113429986dd0fde131c12e870104de09b439381f515f6113429986d90bc61b4c3f5841b063e21b417b83951546214424884f28837113429986dd0c321d5404d841a89d30744263c1050551106e495821c864315f4506832083e7) (ReplayFast.packedGroup 6 0x1d5c3a6810f0342089c3af892704b61c9c36e87ef173a0cac06f8a108343162c3ae40df821e24c429c891703a21b7406f8607034100de01b8760821700dc3b0858d0eae043c085874f044e106c3af4227806e083e2c4876083430e7406640f38b9e03ca085c75d006e03562c58760806f003c01b8762811f2c8c055403781aa00dc3ab89cf006e1d5c107825d0e9e023c0d0875d0736043c0858b3f15a207be44e8640821707d411382170102042c22f81c70942213a0d0c561053616da047c08f04a503ce08a890481ab00dc3ab839b041e08040d085910eba03542a4826104c615a437786e90fde173c33a8a810ef22c8c49440d58e9e00dc0d085910eae0e6c087800f01e603a411c82a90c82200406a806f159d03ce08780f283431d7c01b87570d6a023e01b8757041e0804047411581b62afa01bc24d006e156c3a7826104c608fa01bc24d0a5e0f8c107800f053602942cb875d006e14d436986d90fd620042f1806f091e030c302866b0d1a0454116855107a609845e8874f01021bc44c682310342158c140411581ca03a45e840378b2e1d7412683e3041e09743aa83d90b0e130c08a825b0dba1b4c3f78801055201bc24780c30c0a078c12d86d3100201bc061848f0c0a19ac36c85e3006e08cc0f787268467096c14f8441088e08cc3ad429f8db2178c43584f285032524580856684b714e4430844d088e1d6c39382338eb204d43cb41158eba0a740cf81c703a22cfc08a823304c6096622f874e84670804007829b045a241429c88610466111c3ad875906da0d745c6425780de123c061885084731d740cf81c7022a1d740e3845e841f083c12b874d04ce09a429a82390ead095e3a6820f04ce09a411fc535045a08fa107ca17049a1d3413482670ebe095c2c8875d0a8e15143ab810f07361d241fa869f0d2e1fbc40080c3041d095e12b824d0e9a099c3a78757021e0e6c2b486ef0fde2e7408a845e84af1d74129c5910ebd083e2a38545041d09362c9875e847f165c3ae408f821e08fc0cf808f01d22b0c48c8698847f043c450408f8736043c0078905050218e406a86410d2e023c5684239821e0e6c36d869b07ea1b4c40086dd0fde2b44037856912fe014c2a28abc845b1b7436987ef100201bc24780c3041f21442a88a3a83e7261c53e41ef889a13b20dac3a502d1068601b81a9079905a6255856a822b0e9c08a82a90c821fac40088ed102d04561d381150dde1ba42e786070cea02c406783370096002c17d85d8822b0e9c40b856b11da19e42e786070162033c025800b06021762085c4290a062062079c89d0d2e2b0a06ac80100de15a42b5897d0a8a0be42e040c3874a2dca037c54705a5003e01285350da21b74369883b0fde200403782a10546013c07d80c3001d01be5dd800f004a14d436e87ef00de0a8c07d82a1009e1b4441d86d31002030e2a1896f11be15ec1c983a503422902037c025001e1e9c037800f801e1d82037c26d04de009429a86d3100225bc1c983a508be2b4c037810b10a101be012896f074a0e4c29a86d310021b743f7834b0551003e06a800e800703cc00280030b461d72001c76103e61c040798003004a14d44b786d10dba0e2c41d87ef12ca0a8c1e080f51349000e01287a71776117c07983e3018609943a7826b0e0203cc037874d004a14d4369880115a6150c368883b0dba18643f7896f074a0e4c1c587a704da09bc12e81f3000a0f8c0fa8727022a07043b580030eaa1cb4222809b120d045601285350da220ec36e86190fde19ec136826f000a0f8c393871103821dac090872d134a0f0453e8579164a1094222817680df01bc3b040c38a86009429a87a70da21b7441d87ef05420a8c0e281b914060452037c0f307c6030c01285350f4e01ba061c2650e9e09ac38080f30e9a097406181f282ab009422381c713d9015602a8752826b1d6c164875480ab015407980d58b4600143ae405581aa015401280f307c614d40378760821b08944c740d5804a1e9c3b0406f8a8600940028381066901563a9826b0e9a09943a7875901e603543808a9d03ea097400280250a5e1d740aa872716522bec01285330dba1fbc09a85d302ba186402a81c1056600640bc4055804a14cc36e87ef02ba04d42e980250a661b4c44286dd0c3209ac0e08055082a05cc1ff806e81ab0354079c5730536004c007870481ab1d64380875304d61d340f980d50ec209943a7825d03ea05542a180250a5e117c59487dd102d035601281f304ca09743b0852f0a86129c3ef874f1652030e0fa8154800718140018b248133185404c409d887602da044c3a509590096012875e80cf0da458b404785720bb2013c047019d009601380a501860094291808906c2019c2398b7f00b616742b785710ea60f3c56082c305921d5c3ac874d0eb61d74135843b00b22b5a033c08906c200942918027014a0a6c02d8753013a019c1178ac115aa15c41678a7880cf009404480c300b61d4c2ce8067004e15cc06a874f04ca1d74405863f107628043ad85fd0d250356192802703ea23345c087b10eb22bec3ad875d173a296c05bc4c903590226061802706e60224012852306060da41164089804a08b4044809d8ade15c41e74089845a019c013810f065e009439387550eb213f41e3874f04962bec38881c10552190432186450c8e))))) (q (q (q (ReplayFast.packedGroup 6 0xb2404a43d1838e0f422ecc3570959132e25e84ca88ab0c941648a88866b0cd422a45d5823602fa2e8c4cf03ee14822e5c54f070511be115846e8b7308942c945b78576119c57045b5829e242c31685cb163113ee41d83610e6e17f428f850f09f516ce57585348b5f0c9429045a9858a1a1a2cfc357069910860e184f2804311c418c802083df10840f74147828e1d6a17bc2f70eb5167657e875a8b2724cc3ad440b88161d6a16ac2d50eb511fe23f875a8aef1f5c3ad4571915a1d6a22ac4550eb51306260875a8147028c3ad456f97561d6a2b1cb430eb504ce2108132872b0e543ad455188421ec20ecc1d90eb506260c4875a8a47230c3ad451f905a1d6a28bc8e90eb501b6036875a8a1726c43ad44fd93961d6a27dc9fd0eb5139e56f875a89bb29ec3ad44db92b61d6a26cc8fd0eb51346429875a899727ac3ad44c794861d6a25cc9e90eb512de486875a895b228c3ad416782ce1d6a0acc1590eb505960b2875a85930b243ad448589b21d6a0afc15f0eb5116e22d875a88c311843ad445388a61d6a22cc4590eb510de21b875a886b10d43ad443388661d6a23ec4db0eb51016202875a85971084165444f889e1d6a15cc2b915e111de2a48b6e88df008c04d843f1126046a236c4b311e5119618781cf09f1115e1cd889e8177046c05d889281f30e7407c445195460a04279443f86c6262221dc1cd15a110a60c1818e879f1b4c40086dd0fde0f3a211c463118d106e2a3838f0ac9105e25086c6882b070c1d643eb84f617421eac54f10a90df61ce85350da21b7436986db1076173c3f5869b016202ac43889f111da0fbc12d804d010a003417782b70c9a18842ed88eb07aa09ec268436f874e1cc207cc0f907dd096e1ce888e833b19d41b74171894e1f7a06bc2af0831032e12d8718818f112c10487e680f701cc53240618a92097c0f586d10dba1b4c31386310fde01ec4008205046e035c15187df0ad201841be80cb018d01ee12f81eb0fde18bc31b8b7d0546080c11a80d7033a013c0b88ae500f5000e0078002846314cc36c85e30da62004250848f0fbe15ac27c854707d608c2206c5690972159a1ffc64104132214400820887e319cc29a4095865a02541a843e587462ab21eec2410e9d0f3e5398b71079a09a417d43cd891e0e5c5b888510aa2131a1c4c1c70a72257c27c412f898626b41c4812e8727132c0a6842c8703073c0bb43738452026c378436f8d3220c21b6c1cf037a21421aec545092615921acc6510cd90d5631f86410c4e200446482028693099419bc5430da21b74369883b0fde20044b2857b0542237c2738476866b04e45b1432b878e0d22190c0db0e590c0e27984f909960b02180c4c508c90bee1cb82a1054603dc2a842f982120aa216fc71900490b4e10a896905290b3e30b817281a3034434242b9809605d214fc449164d0a4e1ac8a7881170d141a1808b13710a46354883b136a2a5c4dd89f5028a0b0c12e83c116090a062bc857f033e29da138c3a30e2d096e08783a314462b440cf85350da61b6c400869b072e15ac2b4881107ea0bcc2a280e900a62142129c44b0a661b4c40086dd0fde150c0ae839706421f7a104c4a7121107b612f8624832b152429986d10dba2dd436941538a921b4436e86d30c621fbc400823501ae0a840a98566831b152429987df0da21b7431887ef046a035c1508153833606340e94013824a046c009412f8b0e164c1ee40df966a0c9425b8b9707660bb2050c1c70eb901d613381b9054100de3af85890e4e1d7c01b8b91006e037c3b0812f00ea09743af80df0316029414882930e9a010402180a10eaa2cc4043810f122202ac2f885f30bee189c33d840d1002178c49f87c90f96082428281ed078606740e985c30d3a183c2b2815307ca108c21284f081430a4c1ac83250b0a02841a7412f806e037c0ca8075825e01d4535419581be029412380790ab606540fe8270849b07e44d4423391fe121206fc72701be1d7c5c8803684630bc433140df81be16243af40df8e9a1ce4126875f0ec2043c06f82a30c7e19043138801006e08cc12987590eaa129c118425386b219044008527110a1d64253856b0ace0e2c280825314f108ce12d85910eaa08cc3ae425b821e0a8c3208801172e0e2c2b584a10b221d7206fc037053e0ae413480a506b20c942c8825b0eba0a044bb8645038e0e3c2f18a8905921d6c06f8758853f0a7c15cc755010e097c3a7855b04ba164412d875d050218fc32086450942071c33d88010bc6159c281834507820f944d7429f8b222e5c1c5828184b61d7458a864084b72e743ae4253855e105a126cb310ebd00de3a9800f801e00dc3b1423f943a1d82113c6cd0ebd07be288834f15060d5207dc2e311c20b6a01bc0fb006e16242c6875f045a1d5a07dc0fb0ec1008601082dc81f703ec01b8757021e07bc15140fb8b2603ea044c06f0a020fec20085690112159a07dc597006e1d7c29a86dd0fde0a8c07d803705421d7c29a86d31002089c3ae4239851e0852119c1c709420a8431f86410c4e2004118caf3127d08b60878946844f030c0378550806f00dc007876283a308c410b410b861e0fd206fc43b100900de06f831f006e089c3af810b0eae14d436e86d30fde1fac4de87110b161d745ce8a0e8217163401b40df806e042c12f82610b1a) (ReplayFast.packedGroup 6 0x2a623780bb0a9a024c00480a9044a16b4444817d08e204e409b821b053e046c05d854d0126020421c832f098201f448e824304ba0a243ec85b7053214c419586d10f3e19ec5b5411b8236086c05482250b5a22240be8471027210e4260852f030a10cc3ac83fb05fa1d7208dc0bb085e153205dc0a9044a046c00480930b5a224c02080bb111205f423582d71302050208dc0a903ca04e409b80a9044a16b4444817d0872086c2608371123a097414482830b6e1f6429886d1107610d414c89c911ce1dda054c0a902ae10ba054c2ab044a046c51b80a88237055c41340a982b6046c1128157028a0a7c10d84c112461d5426a8763065e2a9c05485a98ec216943ae429f853e16a43a945ad850e2ad22d4c0731116046c112836b15ce002444488b4853f130421c846f08e211ac16585a906d601cc2d682db061216c4004821b098204dc2da825d05061f6414f85b70eba12743a5832b89920caa2dbc7af0f56172c3b9429f936e1ebc3d5829f0ee516d6112891c8a9b08942a645b1844a0a2453145ad88d610e4157821b098214c43698885112e1d622d4c47108d61e4c3c7821b098221d43698885136e254424e873e8437086c3af454d9126175210dc4c1044a008c2378473154a17bc1ba82cb10fd05ee112817b003a0a1410d44d580460dc405f40a9888214c436886d30fd613540d880a90f3113561e38062886b1e7c3d289cd0edd10961d1856a815302a439243ed90ba1e52195c5310da220ec2bd85f30a9e2ba217ec7610932104c35288850dd21b4c56685310f75056626781590455080e135833681db1b4433d832a806b03b43b0803504d61d4413a874f0347068c29a41a784861c420d1c6d31002090c38d871080a3014418f808a80a301441f740ed806a09d413580ec83072bec3a740ed8e9e09143a84035806a03b20c0c1830302214201ac3c70c4e19ec41d88bd0afe235428182030686069c212808b078e20ec45e86270cf615fc46a8203034e140c1a18425028a130c1618435087200d2028c05107d900d601a83c70a721b4436d86d90cf620ec34d85e3117a15fc0f485030a9a152c1a181a3058e0fb432a864f0c0a1adc17e84f909a907a61e381e88b3f072c4f0456d810e02142e185bf0c9e16a21c0c017070115762e387e4802710fc04d8013111915663f588850c0115560b981451161028e05185538126220228cc5330dba1fbc01782a08a2b0e7c1c7816c859f11140a782cf15b50a7e4628845139905e652681c3088e1274299829f06b21b7436986c30c32221427c84f302f2183424a84190616003426b82b50ca61aea1f5c1c3088e12741ac8533053e1b4436e86d30d861bdc1f58619110a13e40bc841308320c2c187800d0a020ad432588f6896f15243ef4359888e14cc14f86dd0da61b0c30c8885093a070c0bc841909f22b740068358895f09940aa448984c6297a242c1eb04be16d223dc9a30af1077630a81dc87b7129c3f1418d83d614cc12f86d10dba018431387ef12162df4151804f03190ebe3ee895286a7160c27f43078a860e0a0c4c405090a12bc2ae84890312001c3ea416786e2026c25b82c906a6059c1ed41278136088409380bf1052007c142892285770c9c1d78664808f0c94164859f08b2011a118c6590d1d04fe192847a805f0aa406d84a10da61b6440085e309e608c40d483cc8017002c17a802e8003155c2aa82ed000215b428a85b681a704b43a8400180021d442a980d3025b000c3a940018ebe15542ab82bb02de093c17680d30aa615642a085190a2a14a42b0874f063a25c43ae8001025a0c1c1c1412d825a04fa183c25d04ea1d34110821485770aec3934007800e04fa15dc8bb0ada145429482bb1621065e142860a81a715542ab88ff0b6217a429485550aae065c00382ed077624041b582d701a601e20cbc5570aaa23fc2d6852911760eec48082d7060e065c09f45e98aae155450f45ad88d615542ab88ff0b5916c62ab85ad8aaa145450f8ae0870f0c5c16d4385870a0e1a273c39b0da90f6e1b183db0082211c18b82e088ff0b2423f8453080a0b521ebc5fd0a7d011e18a836507ae0b24273804705b1168e2298405118d11ee164859e86fb040c1be43bd893211ea069c3bd01a504ae13a812a82e3150c0b8459b81b617a2119c2e704650e4e221839283cb11c40f2409586c60252009c03f00250f8e1f185b087bf0f8c1ef43f787ee1d5a092c1250ead047608e875687af0f5c3ab43af875e1d5a1afc35f0ead0dc61b88756862f0c5c3ab4315862a1d5a1edc3db0ead0f661ec8756876b0ed43ab45978b2e1d5a1dcc3b90ead0486090875686cf0d9c3ab43b7876e1d5a2c6c5a30ead132e2c68756897316b43ab44338b361d5a1b2c3650ead0d4625988c6863b14a4265422b859210ca0f2c1e50455087629a896f0dba1b4c1c7839f0fde20045df834a828f09d40a3406580ca01a410e831d06a1077635284b883af07740eb80408beb07e45ae435985de0ad41ac83108be714043f04437898610da23dc4470d4506d629a86d310021b4431886270a8607ac13a87a7119e237c03781b508f513062308023098117c611280230aed17be292837510dd08e60fa8238845708ac4b043ad880a148218dc1cd0932209442786410c860ea444288010c2a104431e83ad063517ae0b78036812b)) (q (ReplayFast.packedGroup 6 0x16443ae8499090e2cc41cd850f089207342b58ab1039a112424c839b0ad602cc4a0884f0dc61ba4375826704d20c3c1f4867b0d4a178c2e1899b145a13cc2de84c30646142c0458754834b042442740b38ad6200c510409f8b560ab43ae829b0a5e165442c84b90ec6150c04f85fd016613741eb87530eb2143c288839b0932159437184fb00821d5204fc5950ec60a6c29788590a8612e43ae84c9013e144429284870eb20e6c24c85650dc620ec39b89d10ea9027e3ae85950ec6132414d852f10b2150c25c809f0e9a06943ae8755061a27e439385510eb2053c1fd849916da1ac4355838b073622143a98411055e0a4a0d2c9d10df2177c29f847308ce1c9c5b68758813f1d7404f85fd08ce1d6411185a10ec210e42ca84b90a761d8c2a184c9034a1d544e88b070de906962a183fb09320a4435086e308221594157838b073629e43a9409f844616843b0875d0a7e22ac28785130a22121c2ca84b90eb21d8c1cd84990a86159437181a500821d5409a84ad069a13f404f82eb07bd06962f387370ea9066e1e28a70822303f408885dc832b06a40d2417987d605e20c6c1c911c505f63c680350ecd05ee3a68165806a1d520a3c54f028d04763548627089a13240a7811c80b3110441d862709920e0c2828059040a1d0c2bf415f8fb626420adc2bd08a615c20abc547071e25b20a8c7b910e905061e78972827b0d9415d41298d52189c3e6815104ce1f42085c1110215049615a800d0161047e2a4825f03d606343ef849f032901560078054823b018c1e0872882370e8c4b64119881207ec290410d88220ff41fd84d681f715142a3866081db1b4431381ed00c1035e1e083f6816b111440e403f800202d2010c31f06e200fc40680208047057c2308022818b07dc5d240c182ca133c22c822a817f134c0a6826d14ce15d42bf40bd88c2056205bc2650fed02d629483ac8167149c1b483d680db1514262873280bb0ec447c40578ad61ba435287e880830c7c019c3c709b500c626780088047087c14382851112259a010c041108e04941c380bf058610c200ec031014a008c02a87630eb20084598859709961d7c3ae8761088e126429886d3110a200400e8bad03ea1f943a7401d80260cfc59b801d055e0dc418b80fa804700c40108013067e089403980770012008c02b8097016604dc05a806d017a247418b8759087a0fec165873906ce00cc0f3875d093a0b6c157833908220fdc35285850d8602dc3b1403380ba0c1401983f705ce16141f040bd804a2ccc3af406d816a008c11280730012015c04b81370e72055c03b802106ce00c43ac8013067e01b42bb84cf0ade1d7c3ae84c3088e12740d686c1110a0c5c23080d705c502d611280730012015c04b813700ee01040548b0f04a9015e0118073001201dc0108367015208940a080bf023a010409b8212808718145634031806204e40048073025900c601082250ec600c40ab800903f2024c5d6812509a900c611285f51101008601080931102004c05a875f0042025c04082250eb2010c3b180310082007405e805702be15dc0be875d081621d416180ec817b004c0218763078e02d43af8021010210e429886d10cf620ec1a2882b0a061d3c4e8857d03ea097405e40318026010c3b183c70eb202d43af8021012e020401884390a621b4433d883b068a20ac281874f13a207d414580bd8b72132441940318046056c009833f044a234c0be81b703b6075c0d5875d0e7200c42b7851d0b71010e0108093044a010c0608759016a1d7c010809700ae057c2f880bd0eba1ce443a8447093a1b4c36c88850bc6104c0d683f9098622c202bc01300b60084049833f05960074112836b05c200240ab8056818302d43af805b0042024c112843908e21d7403b80090e22247409b810904ba0f4439c40bd812629aa05ac11f00b700840498009027200840498009044a02d43a9805b0ec607dc5d6801d0026247419f837508e621fc2c182cb0b3902d60108093017a084405a8008817b0084049822514c502d605280210ea6004c3af855300aa1d8c3ac8081044a07dc48e813704ba1ce405a82d30eb902d643a8447093a071c36886d907a219ec2f186c511b1010e14a8a62804300841128891104e085a014caab0e2100860f0815f02ae0974009822502de02f437882950e9e010c05d810902521d4c18f839d004214242808403080202d419886710cf219d431887ef0c0e1a640868235054a1f141fa80c103361d2401481d2816b1404468876107f61d641fc823f055e04f439c839d02120cfc16580b505de0fd44a28b110d321d7c50d883710c102d62008109016a191c31a82a5021a06e406280c110a102d61ce831f0ced008611281e102ae02f414a80bb02521d4c1ce8013021200740af833f05960514010875f06ea17bc08c402180261d4c18f8295003a0a5c19f82cb04ba046c05a86dd0da61b6c3f787eb0d360a9419883f5055e0c2401082dd0eba10e438540b58a66218421c843d0eba1d64010831903b602d208dc6ab0d521fac368833110c20abc010875c821b14242808236817b04a400140138eaa0d8c00940038ea6000c3b140138eaa0894414810d013602f408d8899001225d42c28012821b1d5404d810c8283007409280be82371afc3aa40bb83621c4205ac41d06a502a605480b502f5) (q (ReplayFast.packedGroup 6 0x14c2075c11f08820182031c44309920c3c185867b0d5220ec0cd80eb00c615fc2bc814d0a02140c2a58a77084e181404b8a5881d7110c264830f06160f1c1e58a530802229452a839281c720ec31383cb04fa039c071859b01d5037e012875080f301a403c40dd82761ce206cc0370ebd008e41480230b25035e25084f281a31d24278409987ba1ce2032c71100ca1aca04bc3c9067501d601b875f0b8e01d2048c0f501ad01d601b875f0a6a00dc3af8751013201d44c8856b0ec6128404b40758dba18243a880370ebe0264068809100ea0e941d484ab05fe138c06c81c7032503663b18751006e1d7c04c809681230e2c037837b0ea6159c24584a709421d6442d885e80eb1d4401b875f0dba1fbc368867b15a6024404c86050b821a3434480df01b20d2c47d876307a601d404b40d981ba036407b88d90755037e15182a904d20d2a03acad30c0a195436e87ef00ea1b4433d80990942071c1e7856705420aa4281826903c60d0c16082c708820e22068c37106ca015a048c7510eaa027c36e86d30fde200403a80910a2a1b743f786d3100202441c580370ebe034446f85670ec615041ec85970eba071c06f85190ea6111c5cb875881a3129c25087590eba2e5c068409180ea15844c8856b01221d8c25084ab0a8e1d740b6859681bf071c25086dd0da61b643f788010bc601d415082a915a6030c037825d04d2161c42884c3162503462cb80028167165c3b1409f806e092204cc53502ae1b7436987ef100201d40b6839f02d1025e2cb875c8127025400440918ad21d82045c6db0d361b4c40086d110760e3c272841a80ef0e7c518405b812223942f68403029219645124037806e0da43a983610eaa276c02d87630a5e00943a885ab0eba21644e98675129d016e02d870106ea00da033c71100cb090c23b874e80b716543a8800f0ea60da401b40578ea6003c380405184821ce201bc09f0ea214bc012876300ae016c01b83d700ca08bc3a685890ec22ccc2c8875d0e4e019c3a9805108fe1d541cd808b00ee1a5434f86970c4e19ec3f788010f962a0412b408b94e6099c0a5835480ef0e6c08580770d0619f43f7880114c2095a03bc39b02160c7c04583c90786177419986750dd2123c061860480a314bc04f8751004a015c01b85fd16661d8c2c4876100ce1d4c1cd80650e9a016c2c88b3f0eba1c9c3ac844909321b24059856b109e01dc18482670dc61bb41f482af05b219ec34d80510269019e04f87510a5e00943b1805700b600dc1eb8065045e16243b08b330b222cfc3ae80670eb2126405d845c80ef126422480b30ad6213c13386e90dd61b2c35285e30d7a01b608684f280cf027c3a8852f004a1d8c02b805b006e0f5c032822f0b121d845998591167e056c245806700da0694388406d806e019402b852f013e1d44012876300b60f5c03b822e80cf0e8c22e40658a5e027c3a880250ec600dc2fe85890ec2015c1eb8b3300b6164459f875d0e4e08a4380800f0ea601940ad848b00ce1d3c2a4865c80cf00dc04f875100ae0f5c1148701001e1d4c29780250ec6016c39385910eba2cfc2fe858916661d84032815b091610140fa855b103e10ec320861f100212d439c83e5031e1c440bf80d080cb1d843ac8449093210ec32186450bc613cc26181dc806f027c3a8852f004a1d8c02b805b006e01b43ac84670a7e08a4380800f0ea6019c165832500ca161410640658a5e027c3a880250ec62cc42c48761006e015c036875908ce14fc11487010b221d74007875300b6019c1658b9707161c9c59f806516d21d3a032c00f0ea60b2c192844303ea156c06f811917461c441fc88250c7e1aa4032800880db14bc04f8751004a1d8c2c487611662015c02d87270b221d7422183fb012601b4380800f021e0c6c38882470e720ffc5ab406d8a5e027c3a880250ec600dc049828f0ab607d41fd85890ec22cc402b805b0e4e16443ae8443167e08a41b982390de204cc04b868501320c2403682af025e295a04cc49909f2250436083a30412117a049c52f013e1d4401287630b121d842c8875d0d4e1d3a036c2291246085410b8093168100de297809f0ea200943b185910eba083c04f87510a5e00943b1805700b6138459f852f013e1d443a680250ec6015c02d8727090a1d3c01b875908ce14fc599822f00da128439c82470e22042415480990c8501b62218129090a01b4088412994e604a431f411181761c44123873902220e6c45b41118ad6213c37781110c12186430d8a29030e063a05dc3a30349016e29784730bd6143429f4037813e1d4402b852f004a1d8c02d853f13421c9c01b850c80b712643a684730c261c9a02bc53b013e1d44243800f0e02144c29780250ec614f402b874d00b6007c14a8215042e024e049809700120584423405b8a5e027c3a880250ec62cc4243800f0e02015c3a680bb0eaa0c7c29287590b221d74293805b0e4e112459f822709320e6c2b589410dd20c2433a898305c502ee29e85110a26145c04d89230b0a07ba02bc52f044e14943ac809f0ea200943b185910eba12642438b310736003c38085110a1e06ac393856b00ae1ba437686750d36056405d81b10eaa04d42c0856283630c7c19883f5055e0e820acc159129e1d5205dc1090175015e24c8056835714bc11385250eb2027c3a880250ec6) (ReplayFast.packedGroup 6 0x1fdc21e804d0ea9028650982a10b1a02820f8ca23004907a61ab804d08a9060617c8a1303d206e4137818083df150c38b41ed8b9214d20f5c701020624ec29a40f1807a03c409f41ab823a06ac54e8760835b111c0d641e78f0a16343c441e59416112c24e81c304ee00644df41df8782020429140f181e2077a064c4a111dd01f6064807c83c70efc38841e18ae60f8a0efc57307bd07762b984de83b710cc3b141d785121d8a0eac47d0ec507462cc8762839f162c3b141cb8b1e1d8a0e4c55b0ec507061298024819b14b406641bd889a10820d8c44d096d06ae0808938829711240a5416788a6059a093c371024d06962038350834300dc594419d8b1a1d7206ac4cb0ec501e6098832f07da01e2036c52d05d208ca001c1930ea6003c04f87010ec21b743f7819d0e9e01b4001801d0e9a2d6c50840038e4e01b40c987610006162c3ae8b3f089a24c4508406d833a1d3c3a9809f0db2178c36987eb0dba18243f7800f0e0203543df81c70e9a0074393844d00da128c18584f880db27c40e382a104c22a042448851092201b206ac003032603543ae419d813e067438881090dba1fbc0c9876115f6000c15481c7034106760c9824b0ec1066609a82dc83271d4c1cd83f0824b11140e0864881fb0704226851880db0aa407e88a70efe10a4428403b8bb600ec32686bb024a01b20c7c6dd0a65033e1f380ce82b707d40ad41698a5a04f41b282bd08c623d417682330a3605a20c5c3d90ec5060649a831282ff20a426c407982622aac03c402b8326063c015818082eb05b43a741738f4600d43b44041808219c44c6416d83ea11a2060c3b30e21024e0608092828b146c2a7814482d314b41da82be82c3012459f415b85ee074202ac0550ea5054e3a980550ea105363808753001e1d420a1c74d00ea1d8209bc0250f0d04860908710823f0ee4388411d8882071c28c406d8db2178c369888500d900be36e87ef11960704226802e807b0c942ec4021807a0082073c2cb05b20abc44a40cd819a21e420f405b81ce016a08dc19d131901ee03d8738800f062c0034113872a1ce2074c4b50e7102f60c58142816b12fc39c40a783be1ce2044c7dd022d02162a4811a810712c40748042809f0b2416a404d812a02f40044049826e1ce200cc5310da61fac4f840178992003200ac4450a661b4c4008083002e0064370801508ae1d8200ac015002e0a3200cc6d10c4e07b43a840178da2020c08f862703da02243a84015888a053c36e861902e60124222814f0dba1864368862703da17fc0f5890b04e6013400a80170dfa020c59786db0d361b4c400800d0096171438182510e12152400c840d02b500662f0868f098a13ac03b8019155e0fca024c445029e2b6200bc1130092013c0bb4015829e07ac3688627040e111435485ff0dba186404285fb002e00542b64085814e05d2026c08303d61b44313814f040e2cbc2ff81ed0dba18642e786a9088a0ebc02687030f12040c52780850b4d01362228083075e07ac3688627029e081c2ff86dd0c32173c354804d01121c240818a4f010a16643db40898b1e0132042c14f070215b2041c6d10c4e07b402684330ea101363688627029e2cbc3b1400d809a1d44041800d01120d7c222823b08661d743b1811d0a650136041800d01120d7c026808504d61d8c1ec87290b2e1aa43ae86d112e502261678089039a1d4404481c30e7202d41278760816b02240a68153010a01340a7844512e61b44354881301ca1b642f18161001a1b7430c8173037a171433781c3016a1004369880102d213c424f836d072e1aca0b4c4ef06220bc45494161839e2de20a9c445029e022456c8972829b11140a7808912e61b7430c8a7f0ea102260a9875d02c20534165800d0106111403a853306e20c5436886d314ba1aa44008753011202d20b0c00d02b308ec3ae414d8ec21d74006858c810b0134222879d0fa5013622287fe801b053c222815915b61b4436d86270d521a6c409842d0fa603940068267009a0d040b981cd03960a740cc404d95b61b4431384450d521f4c006814f1026039421686db0d360564133826b029e013414e8172809b17942cf804d003208c4162401997360fca006cadb0da21aa405a8501088a020c006847904e20a32006c76102a62b6c36886a9016a0fe431384450fa6053c21684f50db2178c36987eb02b2020c3a88245049e1d3c39c800d010a286a006c0a5029e11140b981750572070c0f8875d0c9e174c00c82c50846003443b8752810b122c25f814d09e5020e3808083029e1114043879d0ffe204a041c4450a661c040a784450da21b7431386a90106204c05a842d0fa6100c222814f0c3205cc0cf80850b9e0b1432a865b0b76171400a8a3e82b700ec0ea411d823a1b420acc4450a6d054e22285330da21aa427a8758829b070c39c41458c4e20ec597857b028a10da011c21f0045052e24e86c681df11041e3854f01dd05260e384470c910176295805c827707ac12f8a2305462df402781530a6904ce0128535025e1b4c40086dd0fde150c10e840d0d960aa2097c6d11076150c533826d066d04a61b28664819f0de433140cd89761ce2022c80107ca21a2005c1031226173434d80b1019e03341f783f5008a002c17a837f0bad047e22283af0ec1044621e87f6821b00743a6410b88f6)))) (q (q (ReplayFast.packedGroup 6 0x275a01cc751016e1d3a019c75d0016004c11d81e6805b1d840078b0880331acc007c00f0162138406c8bbd0179003e0058013001e1d440c28760801f02c40058759006608643b080390e9a003c3a98019018e1d5200cc75901b202c4005821909c22ef424e83c710ea17cc36886d30db2042c33d883b110a178c26688bd012e082a007c0b103861d6400580d909c22ef424e8019170a1b4436e86d30db61b6441d8609110a003c34d85e303ca28b424a841905ca06f40c6814b056618742668aa3114a061c07c802c80731d6405880d9007205e2019c13b021a002c39387610e9a09143a7854f0016036405885350da6221436884e1177a1d6424e87e3082611840ec83f90a0e00cc3aa4097831a141c1a18097137104ee00580d9006a080401c87530e4e1d540f480b101b22d1c3ac403981b21d64058849d09c22ef400585310da6221400c86d90bc6063400786d1107617cc246849b140a00e447b410d80160426009875081c3142c09d822b03660772063c35709a204fa05ec00b02e21d6205dc2c91076189c13a83d5119e05140ef40b1801603643ac80b10016004c2d487508163129c2d940878aba00ea007c399095202c2005c00f02d6002c06c8759017a2ef43ae83a303e9003e05d87608017003c359800a801f003c06c816b0eb202ec3b084a7074615ac37488370eb2002c43a8026807b0204043803d0ea9003e06c800f0ec21d6400580bd0eba21d4369880100cd02f60e8800a8177072c005403b834e1d3a013c1d10eb9003e370800b8ea2009c00580bd02d61d6406c803b0eba06bc0fb800e8077111c0e38930804f1d4406c816b01761d64013800b00060cbc0e7875d177a12740e38701021e027c1c486dd0db20c3c18587ef0b9e178c15381ad0352045436e85cf007502ee3a880d9029205aa013c00b017a05ac3ac80d901761d743a88027001f1d841ed800f0e0102ee3ac80d9001605ac22380270ea22dec3804027801602f40fb87508017009c0d78751004e02f40b58759018e02ec06c810d088e0424380809f0dba1b4c36d87ef110a1a6c3e38afb0c9213a4151874f037e098c2e2848d0cce0e4400540c78ea205ac01387590176042457d874f04be036422387f68177284401340b185621562013c7610ea2009c0b5810f017a1d6405d875d01b2032c04f86d10dba1b4c35487ef0b9e200400783fb087a117c3a78ad115f22adc3fd8ae31642214402580b0801f032c007875308b607542ce802881771d440b58759004e126406c80cb02c1009e3b08751017a05ac3ac80c7040a009c06c8701087a10e422e810d0eba0754053816f0176122c27f8309074604240f640bb8176109437787ef0c0e284c530819f03a604240b14027840a1c0406c816f08ba0434084818f0fde0aa4509819f0c0e0e8c530802703a5031e3a8816b0eb20364380800308ba0e8c0a840bd8e4e02f406387511422036407081af839e1d72070c759089605ac0e68930818f1c9c3b080e10ea2031c0b580cb01b1031e070875102d61d6406c844b0a721b7436988010fde031c22f874f147a2adc57c8b210ff606ba070c7270ec21d44104870102d61d6406c844b0a661b7436987ef0c0e200422e83a30212284c1cb835d0552229c59081bb10a20384357420982d61d44102c00301b107ee1de875883f315743a7416182c2027a0fbc01d028507d624c86d683c703543b041af8efe21420d0c3a9094a1b5a0c0c0b30eb905ae3ac80d50ec202cc06c83bd0eb9058636988010fca09620adc09504b1055e1638a7c82ab062c4ce414988ba000a09fc52b064a03c42ab85d1001104ee24184810a1504ae087822d0aba055c450819f04c6125c2558b4c822321a439340b9913e1d3a055c1030171027652789150a71014e0988681013e1b743f7809d125a014c413874c813b027450880aa813b1a04055809f0dba1fbc088875d0b1a043c151805301390446340874f013e1b743f787bf013903b604f86dd0fde20ba075c2c5035d02ae04f87610d021d3c04a809d90521d3204ac0d901da03ac09d405384be1d3a009c0130ec1013622e87011016099454e874e804b0094297829b04ba09ac0ad874c806300943ae85330dba1fbc368883b0c62189c3a7826504ee28044f187f705420e343808b3f039a183c00e812b0e99004e00980310b1a1d7402a875915f6009422385330db2178c36e87ef065e0d6404e81ad0e4e130c23081c702aa23ec12e874d03ea131c58682f6806316343ae80310eb212bc3a7403180aa1d64012858d0eba111c29986dd0fde1d3c13280310e02278c50840318b1a01cc00481610541004e02a802500261c0408785350eb21b743f78031170e1d3a018c0250a6a1b6c34d86dd0fde00c457d80250a6a1b6c34d86dd0b9e1fbc087852b009a0e2c1dd83b103c60fd407882ed15ee0be416f87e308ea014c2548aa8809b0d5c53c82af0156020444a803c8063043c3aa83c707e62e2c57d8a9d004a05240c0401380aa0094026845d02121d640098755006a14d43a686dd003a0252009c055004a1174084852b067e00c443381110dba004c04ac7ef16061c9a018c0f1027e025434080310709044602a80250e9a09ac22e8109022101363ac8055004a01340b581a10a6505ae02a874f04ca1b743f78a1308b9013600e874d08ba009401a816b0212) (q (ReplayFast.packedGroup 6 0x2cc3ae83cf0a69019601f81da80ab00ec029c76100261e9c3a9403b80aa014c01f87610e4e00ec0a187510e9a02cc3ae815b12e500ee39386b3004e12840d8803a80ab0154030c01301a5015605781a701621d343a78535028e1b42029c0530ea2050c3a687610a6a018412c405380a607443b081a70eba1acc25081f880a7014c0a1802480a7069c0098053004900fe06c803f00260152027c39b12f626aa01fc04f0dc2004c03e806900d600fa027c04f00261d4c3b0839b0a6a1b4c03281d101921d72033c65100cd019635980510e9e02143b0405580061d42027c17b00aa013c230807700121d3429a86d102f602c41968147007e07f43a7405d80261d4a02ac05500261d4c0018bb30f110156009805d00aa068c3b0405d82fa2ecc0b940558e9e1d3429a80bb0da1014e3a987610e9a06d43a740138026014c00e836b015e02dc060805d05d9013e05880af009d014e01b806500261c040e580d700aa01ec0294065802601e40098065019d014e1768327007e014c3a8406581e2004c05a80b101ae03ac245808b0122070c226837700ca14e43a786d10db220ec2f18277141626fa075c00101d61c9a03cc0d701220c9c03c803e81e3004c06b8091064e00fc098868103fd033e06b80cf016e01ec17640b5816a035a005c169001503ae19a800a819b033400540e988da002a073c879001502d605a800a81c304a400540c5818a002a06ec119001500fe01f800a81af168c00540018002002a067c13d0015031e0b3800a8147028c00540c1834a002a05ec423001502de18e800a81631014005400f801e0df2057c4530015006e00d800a814f2e5c005409781ba002a04aca49001502464ec800a8117003c50d407b8966002a03bc139001501b6231800a80cf003c15b4055897a002a01ec409001500d6203800a806714a4005401d857a002a00cc52d0015004e009832f01b21d8401e8751003200743938033006a015407e875c80ab002c22781d5098e217201ac00b0ea2007439380d9065e03f43ae813302d100ce009803d0ec2002c03d8019801603643a8832f013e1b4c400801900aa1d74250802f0ace1c9c2a08334803300cc3a8809f006a1d7436e87ef0e0210ec00c403d8ec2004c011872701b201543ae844d0a721b4c400803d00ce11dc3a781db07ca069a033c02301b201543ae8727089a14e4369880100a21d3c0198953008b002c06e8028807b008c06c80550eba1c9c22685390db2178c02281c301ae130c01e4045808a00ca032c00b0a5a0c9c0b6404581b2150c01180550eba1c9c22685390db2178c36988010da220ec04580770016036422684050a5a168c022848b01d21d54232832702da0f1c59d874f04f2114202ac00b089e101403680d90a5a0af42d188f509160bb42ae832702e900d6089800a80271d840098701006a050c0234035808e00d400580d9080a012c39381d10eba070c4b9844d0dba1b6430c85e308a6035c2618554806b1d342a1804b0e4e00d400580d902d2168c3ae848b089a1f7a01ac00b01b2150c20280350eaa0c941ad845d0e361b8c41d84530a3d012e441800a808f01ec0054045801610142d1845302260382009c7610026002c202852d0ea21d340a18053013e02543a78045039214841948b0a808b1d443a68203013d0096434800a802703640128012807b002c2028453176e22c2012c045004a00f43ae4025801600940e8404582de01143ae804b12e500f6005874d12e61b4433d844d02de10142d18453007a122c16a82c3026a0d1c28187de808b1d340e885350da208ec0058405089e01b429680350eaa051c3a7818905da157c34085ae80270364009804700aa076c00587270a6a0114369405580161c9c57f85b2808f011c009404b8da6200403240478a6a1b4c4008067003100ce005813d01d2168a009c0d90eba004c0e8800b0eba00965a8816880271d743a6801303a10066088800a8027002c3ae816902ca002c07880c1172d003e207800b81b2003c012800b00322d44009400f8ea2003c5848761003200941d1896f00150066005801901be003c50880190a5e002c0f08024805b048c4464025804a0362010c2210da61fac368867b024e1d54010817e804b002c01280550ea2006401680250ea500b6019802d02b21d6422380468093045c3a7402d805a00ca023c00b06de1d62019c00b02a60096005804701be012c22e8759004a012c0248091065e1c0422585330da6200436e87ef0da220ec007845f15f200cc3a74091808e1d42025c049004a011c005875908961d442998aed03421b7436984930fde2004523815d072e1d64225800b10a2070407b87f680930434023c0d902b200b401287590932002c2258aec804b002c02480df004a1d64023800b0212012606c802d03f60092023caef0015009601287268067002c3ac87e504ca275c4f1896f094a033c3fb4025801e0094024885c804b1d742388365062a002c0ac8701006e04dc0078033008e025c29a809106921d3c22f800b0a6a0d243a786dd0b9e1fbc0078101125a2d2c097802504de074c040804b015d025e0ac87508123039c3ac40478eb2011c21e833f08e20d9418a800b001e029c3a8809f0da21b4c354883b10022d94048845f00161d6421e88df072e2be40d0848b0cc213fc32784c301d502463a780390122) (ReplayFast.packedGroup 6 0x4600e800b808a005400587610e02027c36e87ef002200944128726802300040d7400b81b2011400a80cb0e0100060008701001600443ae8015038e03b2008c0010eba0034003800b0e02005408080df013e1b4436e86d310761fbc4008a01011a1d3c57d8761079a09bc183400b801a0534006800701be00043ae844100161c0419780150a721b4441d8a0103561d3a005c00d029a001c006800101be1d7422080250a661b4436c85e30046003400380df0eba13242208751167e00ac3934001801a0534380800b0ec2163400a810f013e1b743f780010e4e1dac04f86dd0fde28444f1818280031c0400587610b1a005404f86db0d361b743f786d11076043c008802500021d541e383f317160c245df82a9036e071414084c300350006380809f0dba1fbc01285cf021e000400c8201067e0c9402680c501da02840dc81c504de002402f808e8017002c003800d01be1c0400b8025002a043c0658727088a117c01c401782660052008c00d029a00443b0858d0e0200543a6826b03e2202a008c00b001a037c008817a802b00343a84011802200a40224011801a15840a1400d806e00b406c800d0396009c0088015001a001c05487270882218458486d10db2178c00b4015802200cc00681cb000e0054010802710c21b4436e86db0db21a6c2f18007099220ec0cd84410d5205ec3a9874d067e0d8c1ce8059020e038c13d85c30c9e0b1418080d10946214200bc0070992005a013c0270eb900ce008800d009609140094011802200b60c2800c8057018c27b4011801a00440e5401780c6070c27b40118022005a010cb090019005e03f80158dc20032008c00d004e005400880d900421d72008c00100660c9405383b1077600444ea4015804e00543ae80d9002e001a013c5a50019005600685a50eba00543af8021848a001c3aa80ef0e9d005607487ed014d00363b0800d0029007e0258726801b0364010801f001a001c43086d3100229bc02880490ea5005e39380170e990036003801f001a2184369880114de025c4c8838b16c6038200fc00d02b10076005875c802b076c006c0370ec2003406c400f803a00aa006c00f0042003400a8007088a139c3a9401581ce001c22283a304e21b5c2a4801501310036007800d01521c9a006c021003e001c22283af07460a6c3a68007029e003422285330da6200436e86190da2189c4c888c91216081c0d480e505721ae200fc727004200941d1801f02f62614013401f803e1d82015c06d0199007e06c800f004200ac010802d003e001c19f829b0e4e2b6c36988010e36001c56d86d310021b443548627088a0ebc1d18569119214043a68007029e242c103842b032a0394162827f0c76196a016c00700420e8c0128bc703a21d7422084a10dad00ae015801f8442007c04d8829005900ae192804b0056006442e801303920372015c00707461c9c0af8ada801f1d84007802101b214d404286d30db6200434d870110221d543a783c703a21d741f28050801f1d8419f8021001e08040158035000e0e8c06c87010ea61c9c081844515b6027448b86d10da61b6c35487eb0d361de402d40358056003c3af8753043e01dc004824d1766075a007c021067e00ac06c87010ea6003c3a6402986ae0c94014402b86ae0c9401080298746036438081030a6a294436d402181b200843b04023803200741b2811f012e2d8c19e402180421acc11d875d0942021a00fc221013610fc00f8829032d00860d3802101b21d8423c85490e9d00863a9876101b200a401e8097010e005624584a1017a1d72009c0070e9a1c9c00a874e802300d4176400781b2001c01080130ea2000c09680d4800f00ec0088021007e028c0098b09000e01f2008c01300ae1d4401081cb0076008401f8b0900261c0401180110ea6091439385350da21b7436986d91076173c30487eb0bc603fc0ce874f0386113413b823d0de6176c334802b0dce13b2008c03f015e004c38081030a6a07ac36986db00221fac34d875310e2096c1ce811b055e0c240cc403f8dc20086020803b007e008400987530ec21d440c980b30eba028c393844d0026064c0598b3f018e1d544b986d10dba1b4c33d87ef10021924150848f00de030c06d86610086193c0ab404180c2008601f803b004201043b080130ea60e9c054872703a201543ae4041804200ec01f80410152004c3a987610e4e0e9c11d804f0eb9010601d803f0152004c3a987610e4e01041cd804f889a07ba010c03f0076013c3b081d10152004c3a987270eba1134359853100420e6c3ae84a11655013e3b0803f007602a400987530e4e013c11d802112e61d72027c03f007602a439380130ea6150c020844d13321284359404180261d4c1cd8543015e02c43ae809300821d5201fc013029a1d8401f804f03b6004c3a983a70e02040c009875300760744011875d0e4e113443685390156245c3aa86d3078202043f581910a45013e01d803f00ba076c01181d10e021c9c3ae844d0a721b7436986d90c321fac40085e30d6611341cd84a1082a105c2b2830b01f6019c027403f80a6004c02b87510076008c0d38013015a1c9a01dc0d9007e00ec06a8013007e00ec2c680650ea61d74002875080cb00fc0c2803a80ab11344b980890da61d3c4008aad00a100ee02a87610e9a00ec01f80650ea2))) (q (ReplayFast.packedGroup 4 0xb0403881768017001c007800d0e4e1d8400a801b088214cc36988010dba1fbc36886a9000a050440b8b7105f613a449280f700150006003801b088214cc369880100020e2c22f80b88003003c0048001000e00540018121003600140c5835f088214cc369880108be0fdc009874f013600643f2834f05a20b342458094801b0034000801503ee009200dc009002a04b40018180803300041af8154801f1d4c004c0d9000e00040078009076e005400e801b088a11744b9801f0da21b6409286a91076178c07a80f7020a03540008007039a003c1b384c9017e13dc279830905e60fdc53b89f68013000403980090036005400e832f0032025a00fc00f0b1a2bec01880d4803b003c00e401992e600bc3b0400f81b2001c00d8445001e006400f81c31262005200fc0470001003e003801b002a003c3cd80188037007c000401988ba0002007c001001e1d7200bc0a50001004606d83028017001c2808549032a2412000c00d029a002c008800103c5002e003801501b2002c008832f023a0072008c0110ec200540058001039e1d74380809f0dba1fbc5ce40118e020034005801501b20004087822d013e01d4450812b0dba06e40e280f28017000400581e30e02005406c80450202027c45086dd0da61fbc2e78801125a067c00881150799) (q (ReplayFast.packedGroup 2 0x16002800e800300240038017002a006c22085330db2178c36e87ef000613843b0800d0e4e2cfc00580010942049400888ca8003005400d84e1167e1c9c000875508be00240078017000e005400d84410a661b642f186d310021b7430c87ef000a000c3a780c300de288424789250efe020c131832103e6) (ReplayFast.packedGroup 0 0xd900360054002800301aa0002001c0090005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h44 h58 h59 h64 h74 h82 h94 h100 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1341,(R u57 Z2499 57),Z3449⟩,⟨Z493,Z1579,(R u101 Z2729 101),Z3722⟩,⟨Z770,(R u37 Z1915 37),(R u57 Z2923 57),(R (R Z3942 u26 26) u90 90)⟩,⟨Z1025,Z2299,(R u128 Z3245 128),Z4073⟩⟩,⟨⟨(R u100 Z186 100),Z1426,Z2594,Z3534⟩,⟨(R Z540 u67 67),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2768,Z3775⟩,⟨Z797,(R u57 Z2070 57),(R (R u121 Z2945 121) u123 123),Z3977⟩,⟨(R u7 Z1139 7),Z2344,(R u128 Z3303 128),Z4144⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u94 Z1528 94),Z2652,Z3615⟩,⟨Z602,(R (R Z1763 u66 66) u97 97),Z2798,Z3827⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2188,Z3105,Z4009⟩,⟨Z1193,Z2382,Z3324,Z1193⟩⟩,⟨⟨(R u1 Z398 1),Z1555,(R u100 Z2683 100),Z3665⟩,⟨(R u7 Z719 7),(R u100 Z1869 100),Z2859,Z3868⟩,⟨Z954,(R u100 Z2257 100),Z3158,(R (R Z4032 u26 26) u90 90)⟩,⟨Z1224,(R Z2434 u103 103),Z3386,Z1224⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z1366 u28 28) u59 59),(R u121 Z2523 121),Z3467⟩,⟨Z509,Z1586,Z2748,Z3746⟩,⟨Z774,Z2011,(R u57 Z2927 57),Z3958⟩,⟨Z1058,(R u101 Z2317 101),(R u128 Z3291 128),Z4077⟩⟩,⟨⟨Z264,Z1430,(R Z2616 u59 59),Z3574⟩,⟨(R (R Z568 u10 10) u44 44),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2772,Z3784⟩,⟨Z808,(R u121 Z2100 121),(R u121 Z2977 121),Z3983⟩,⟨(R u7 Z1149 7),Z2349,(R u128 Z3307 128),Z4153⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1535 94),Z2660,Z3619⟩,⟨Z652,(R u100 Z1799 100),Z2811,Z3832⟩,⟨Z921,(R (R Z2195 u44 44) u59 59),(R u57 Z3112 57),Z4013⟩,⟨Z1198,Z2389,Z3333,Z1198⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1559,Z2688,Z3689⟩,⟨(R u7 Z725 7),(R u101 Z1892 101),Z2866,Z3876⟩,⟨(R Z964 u67 67),(R u100 Z2263 100),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4048⟩,⟨Z1235,Z2444,Z3424,Z1235⟩⟩⟩,⟨⟨⟨Z141,Z1384,(R Z2562 u58 58),Z3503⟩,⟨(R Z519 u3 3),Z1594,Z2757,Z3756⟩,⟨Z778,(R (R Z2033 u36 36) u39 39),(R u121 Z2933 121),(R (R Z3962 u26 26) u90 90)⟩,⟨(R Z1099 u18 18),Z2333,(R u128 Z3295 128),Z4135⟩⟩,⟨⟨Z287,(R Z1446 u90 90),(R Z2642 u123 123),Z3589⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1729,Z2783,Z3791⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3994⟩,⟨(R u71 Z1172 71),Z2361,(R u128 Z3313 128),Z4158⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1542 94),Z2675,Z3635⟩,⟨(R u94 (R u74 Z684 74) 94),(R u100 Z1850 100),Z2821,Z3858⟩,⟨Z935,(R Z2220 u123 123),(R u57 Z3124 57),(R (R Z4019 u26 26) u90 90)⟩,⟨Z1202,(R Z2404 u39 39),Z3341,Z1202⟩⟩,⟨⟨(R u74 Z467 74),Z1564,(R u100 Z2692 100),Z3707⟩,⟨(R u71 Z749 71),(R u37 Z1907 37),(R Z2880 u64 64),Z3880⟩,⟨Z977,(R u100 Z2267 100),(R u128 (R u94 Z3200 94) 128),Z4058⟩,⟨(R u57 Z1253 57),(R Z2459 u64 64),Z3432,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z1391 u123 123),(R (R Z2567 u18 18) u58 58),Z3515⟩,⟨Z526,Z1603,Z2764,Z3760⟩,⟨Z785,(R u100 Z2056 100),(R u121 Z2941 121),Z3972⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2340,(R u128 Z3299 128),Z4139⟩⟩,⟨⟨(R u7 Z314 7),(R Z1471 u30 30),Z2647,Z3610⟩,⟨(R u74 Z576 74),(R u100 Z1749 100),Z2791,Z3823⟩,⟨(R u82 Z894 82),(R u74 Z2161 74),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R (R Z3999 u26 26) u90 90)⟩,⟨Z1184,Z2368,Z3318,Z4164⟩⟩,⟨⟨(R u71 Z369 71),(R u94 (R Z1549 u90 90) 94),(R u100 Z2679 100),Z3647⟩,⟨(R u7 Z710 7),(R u100 Z1865 100),Z2833,Z3862⟩,⟨Z947,Z2252,(R u121 Z3138 121),(R (R Z4028 u26 26) u90 90)⟩,⟨Z1213,Z2414,Z3373,Z1213⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1569,(R u37 Z2706 37),Z3715⟩,⟨Z762,(R u37 Z1911 37),(R Z2885 u64 64),Z3884⟩,⟨(R (R Z996 u18 18) u28 28),(R u37 Z2278 37),(R (R Z3232 u59 59) u64 64),Z4064⟩,⟨(R u121 Z1277 121),Z2488,Z3437,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1363 u28 28) u59 59),(R u57 Z2503 57),Z3452⟩,⟨Z496,Z1580,(R u101 Z2732 101),Z3724⟩,⟨Z771,(R u101 Z1932 101),(R u57 Z2924 57),Z3945⟩,⟨Z1032,(R u101 Z2304 101),(R u128 Z3246 128),Z4074⟩⟩,⟨⟨(R u100 Z187 100),Z1427,Z2604,Z3545⟩,⟨(R Z541 u67 67),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2769,Z3776⟩,⟨Z801,(R u57 Z2074 57),(R u121 Z2973 121),Z3978⟩,⟨(R u7 Z1145 7),Z2345,(R u128 Z3304 128),Z4145⟩⟩,⟨⟨Z334,(R u94 Z1529 94),Z2654,Z3616⟩,⟨Z605,Z1765,Z2806,Z3828⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R Z2191 u44 44) u59 59),(R u57 Z3106 57),Z4010⟩,⟨Z1195,Z2383,Z3327,Z1195⟩⟩,⟨⟨(R u1 Z401 1),Z1556,(R u100 Z2685 100),Z3666⟩,⟨(R u7 Z720 7),(R u100 Z1870 100),Z2860,Z3873⟩,⟨Z956,(R u100 Z2258 100),Z3166,(R (R Z4033 u26 26) u90 90)⟩,⟨Z1225,Z2435,Z3388,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1372,(R u121 Z2525 121),Z3469⟩,⟨Z512,Z1590,Z2753,Z3750⟩,⟨Z775,Z2025,(R u57 Z2928 57),Z3959⟩,⟨Z1076,Z2329,(R u128 Z3292 128),Z4078⟩⟩,⟨⟨Z267,Z1437,(R Z2618 u59 59),Z3575⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u128 (R u94 Z1636 94) 128),Z2773,Z3786⟩,⟨(R u1 Z823 1),(R u121 Z2102 121),(R u121 Z2978 121),Z3990⟩,⟨(R u71 Z1163 71),Z2351,(R u128 Z3308 128),Z4154⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1536 94),Z2662,Z3620⟩,⟨Z656,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2813,Z3833⟩,⟨Z922,Z2205,(R u57 Z3116 57),Z4016⟩,⟨Z1199,Z2392,Z3335,Z1199⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1560,(R u100 Z2689 100),Z3690⟩,⟨Z728,(R u101 Z1901 101),Z2869,Z3877⟩,⟨(R Z966 u67 67),(R u100 Z2264 100),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4050⟩,⟨(R u57 Z1248 57),Z2450,Z3425,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨Z153,Z1388,(R (R Z2563 u18 18) u58 58),Z3509⟩,⟨Z522,Z1595,Z2758,Z3757⟩,⟨Z779,(R (R Z2034 u36 36) u39 39),(R u121 Z2934 121),Z3963⟩,⟨(R (R Z1102 u18 18) u30 30),Z2335,(R u128 Z3296 128),Z4136⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1447,(R Z2644 u123 123),Z3591⟩,⟨(R u74 Z573 74),Z1732,Z2784,Z3816⟩,⟨(R u65 Z849 65),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3995⟩,⟨(R u71 Z1174 71),Z2362,(R u128 Z3314 128),Z4159⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1546 94),(R u100 Z2676 100),Z3639⟩,⟨(R u94 (R u74 Z695 74) 94),(R u100 Z1853 100),Z2824,Z3859⟩,⟨(R Z940 u3 3),(R Z2221 u123 123),(R u121 Z3132 121),(R (R Z4025 u26 26) u90 90)⟩,⟨Z1205,(R Z2406 u39 39),Z3353,Z1205⟩⟩,⟨⟨(R u74 Z470 74),Z1565,(R u100 Z2693 100),Z3708⟩,⟨(R u71 Z751 71),(R u37 Z1908 37),(R Z2881 u64 64),Z3881⟩,⟨(R (R Z992 u18 18) u28 28),Z2268,Z3211,Z4059⟩,⟨(R u57 Z1254 57),(R (R Z2460 u44 44) u64 64),Z3433,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R Z1392 u123 123),(R u82 Z2577 82),Z3519⟩,⟨Z529,Z1606,Z2765,Z3762⟩,⟨Z790,(R Z2061 u103 103),(R u121 Z2942 121),Z3973⟩,⟨(R u7 Z1132 7),Z2341,(R u128 Z3300 128),Z4140⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1472 u30 30),Z2648,Z3612⟩,⟨Z579,(R u100 Z1750 100),Z2792,Z3824⟩,⟨(R u82 Z897 82),(R u74 Z2163 74),(R u128 Z3089 128),Z4000⟩,⟨Z1187,Z2372,Z3319,Z4166⟩⟩,⟨⟨(R u71 Z370 71),(R u94 (R Z1552 u90 90) 94),Z2680,Z3651⟩,⟨(R u7 Z713 7),(R u100 Z1866 100),Z2837,Z3863⟩,⟨Z948,Z2253,(R u121 Z3144 121),(R (R Z4029 u26 26) u90 90)⟩,⟨Z1215,Z2415,Z3382,Z1215⟩⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1571,(R u37 Z2710 37),Z3716⟩,⟨Z764,(R u37 Z1912 37),(R u128 Z2887 128),Z3886⟩,⟨(R u82 Z999 82),(R u37 Z2284 37),(R (R Z3233 u59 59) u64 64),Z4070⟩,⟨(R u121 Z1279 121),(R u57 Z2490 57),Z3439,(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1364 u28 28) u59 59),(R u121 Z2516 121),Z3456⟩,⟨Z499,Z1584,(R u101 Z2740 101),Z3733⟩,⟨Z772,(R u101 Z1940 101),(R u57 Z2925 57),Z3951⟩,⟨(R Z1046 u5 5),(R u101 Z2313 101),(R u128 Z3247 128),Z4075⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1428,Z2613,Z3550⟩,⟨Z546,(R (R Z1630 u30 30) u64 64),Z2770,Z3778⟩,⟨Z802,(R u121 Z2093 121),(R u121 Z2974 121),Z3979⟩,⟨(R u7 Z1146 7),Z2346,(R u128 Z3305 128),Z4146⟩⟩,⟨⟨(R u7 Z335 7),(R u94 Z1530 94),Z2656,Z3617⟩,⟨Z609,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2807,Z3829⟩,⟨Z917,(R (R Z2193 u44 44) u59 59),(R u57 Z3110 57),Z4011⟩,⟨Z1196,Z2385,Z3328,Z1196⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1557,Z2686,Z3668⟩,⟨(R u7 Z722 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2862,Z3874⟩,⟨Z958,(R u100 Z2260 100),(R (R Z3179 u58 58) u64 64),Z4034⟩,⟨Z1226,Z2437,Z3390,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1373,(R u121 Z2529 121),Z3470⟩,⟨(R Z514 u3 3),Z1591,Z2754,Z3752⟩,⟨Z776,Z2026,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3960⟩,⟨Z1080,Z2330,(R u128 Z3293 128),Z4132⟩⟩,⟨⟨(R Z269 u5 5),Z1440,(R Z2619 u59 59),Z3577⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u128 (R u94 Z1645 94) 128),Z2776,Z3787⟩,⟨(R u82 (R u65 Z840 65) 82),(R u121 Z2106 121),(R u121 Z2980 121),Z3991⟩,⟨(R u71 Z1165 71),Z2353,(R u128 Z3309 128),Z4155⟩⟩,⟨⟨(R u7 Z341 7),(R u94 Z1540 94),Z2665,Z3632⟩,⟨(R (R Z675 u10 10) u30 30),(R u100 Z1845 100),Z2815,Z3835⟩,⟨Z924,(R Z2217 u123 123),(R u57 Z3117 57),(R (R Z4017 u26 26) u90 90)⟩,⟨Z1200,Z2394,Z3337,Z1200⟩⟩,⟨⟨(R u65 Z428 65),Z1562,(R u100 Z2690 100),Z3691⟩,⟨(R u71 Z739 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2872,Z3878⟩,⟨(R Z969 u67 67),Z2265,(R u94 Z3193 94),Z4056⟩,⟨(R u57 Z1250 57),(R (R Z2456 u44 44) u64 64),Z3427,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨Z155,(R Z1389 u123 123),(R (R Z2565 u18 18) u58 58),Z3510⟩,⟨Z523,Z1597,Z2760,Z3758⟩,⟨Z780,(R u100 Z2054 100),(R u121 Z2939 121),Z3965⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2336,(R u128 Z3297 128),Z4137⟩⟩,⟨⟨(R u7 Z304 7),(R Z1469 u30 30),(R Z2645 u123 123),Z3595⟩,⟨(R u74 Z574 74),(R (R Z1734 u33 33) u36 36),Z2786,Z3820⟩,⟨(R u65 Z853 65),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3997⟩,⟨(R u71 Z1175 71),Z2366,(R u128 Z3315 128),Z4162⟩⟩,⟨⟨Z360,(R u94 (R Z1547 u90 90) 94),Z2677,Z3644⟩,⟨(R u94 (R u74 Z697 74) 94),(R u100 Z1854 100),(R Z2829 u39 39),Z3860⟩,⟨(R Z943 u3 3),(R Z2222 u123 123),(R u121 Z3136 121),(R (R Z4026 u26 26) u90 90)⟩,⟨Z1206,(R Z2408 u39 39),Z3359,Z1206⟩⟩,⟨⟨(R u74 Z473 74),Z1566,Z2700,Z3710⟩,⟨Z758,(R u37 Z1909 37),(R Z2883 u64 64),Z3882⟩,⟨(R (R Z994 u18 18) u28 28),(R u100 Z2269 100),Z3225,Z4060⟩,⟨(R u121 Z1274 121),(R (R Z2461 u44 44) u64 64),Z3434,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨Z184,(R Z1393 u123 123),(R u82 Z2586 82),Z3524⟩,⟨Z535,Z1614,Z2766,Z3763⟩,⟨Z791,Z2064,(R u121 Z2943 121),Z3974⟩,⟨(R u7 Z1135 7),Z2342,(R u128 Z3301 128),Z4141⟩⟩,⟨⟨(R u71 Z320 71),Z1473,Z2649,Z3613⟩,⟨(R u74 Z583 74),(R u100 Z1752 100),Z2796,Z3825⟩,⟨(R u82 Z903 82),Z2164,(R u128 Z3091 128),Z4001⟩,⟨Z1189,Z2373,Z3321,Z1189⟩⟩,⟨⟨Z386,Z1553,(R u100 Z2681 100),Z3661⟩,⟨(R u7 Z714 7),(R u100 Z1867 100),Z2839,Z3864⟩,⟨Z950,(R u100 Z2254 100),(R u121 Z3149 121),(R (R Z4030 u26 26) u90 90)⟩,⟨Z1220,(R Z2430 u103 103),Z3384,Z1220⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1572,(R u37 Z2712 37),Z3718⟩,⟨Z768,(R u37 Z1913 37),(R u128 Z2905 128),Z3939⟩,⟨Z1021,(R u37 Z2285 37),(R (R Z3234 u59 59) u64 64),Z4071⟩,⟨(R u121 Z1280 121),(R u57 Z2493 57),Z3443,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1365 u28 28) u59 59),(R u121 Z2519 121),Z3458⟩,⟨Z503,Z1585,(R u101 Z2742 101),Z3742⟩,⟨Z773,Z1957,(R u57 Z2926 57),Z3952⟩,⟨(R Z1049 u5 5),(R u101 Z2316 101),(R Z3263 u123 123),Z4076⟩⟩,⟨⟨Z258,Z1429,(R Z2615 u59 59),Z3572⟩,⟨Z551,(R (R Z1631 u28 28) u64 64),Z2771,Z3780⟩,⟨Z803,(R u121 Z2096 121),(R u121 Z2975 121),(R (R Z3981 u26 26) u90 90)⟩,⟨(R u7 Z1148 7),Z2348,(R u128 Z3306 128),Z4148⟩⟩,⟨⟨(R u7 Z337 7),(R u94 Z1534 94),Z2658,Z3618⟩,⟨(R Z621 u5 5),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2808,Z3830⟩,⟨Z919,(R (R Z2194 u44 44) u59 59),(R u57 Z3111 57),Z4012⟩,⟨Z1197,Z2388,Z3331,Z1197⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1558,(R u100 Z2687 100),Z3670⟩,⟨(R u7 Z723 7),(R u101 Z1891 101),Z2863,Z3875⟩,⟨Z961,Z2262,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4041⟩,⟨Z1227,Z2439,Z3395,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1375,Z2541,Z3501⟩,⟨(R Z515 u3 3),Z1592,Z2755,Z3754⟩,⟨Z777,Z2031,(R u121 Z2932 121),Z3961⟩,⟨(R (R Z1098 u18 18) u30 30),Z2332,(R u128 Z3294 128),Z4134⟩⟩,⟨⟨(R Z270 u5 5),(R Z1441 u90 90),(R Z2641 u123 123),Z3579⟩,⟨(R (R Z571 u28 28) u44 44),Z1712,Z2780,Z3789⟩,⟨(R u82 (R u65 Z843 65) 82),Z2117,Z3052,Z3993⟩,⟨(R u71 Z1167 71),Z2356,(R u128 Z3310 128),Z4157⟩⟩,⟨⟨(R u7 Z342 7),(R u94 Z1541 94),Z2674,Z3633⟩,⟨(R (R Z678 u10 10) u30 30),(R u100 Z1847 100),Z2817,Z3854⟩,⟨Z926,(R Z2219 u123 123),(R u57 Z3118 57),(R (R Z4018 u26 26) u90 90)⟩,⟨Z1201,Z2401,Z3339,Z1201⟩⟩,⟨⟨(R u65 Z431 65),Z1563,Z2691,Z3696⟩,⟨(R u71 Z748 71),(R u37 Z1906 37),Z2875,Z3879⟩,⟨Z970,(R u100 Z2266 100),(R u128 (R u94 Z3199 94) 128),Z4057⟩,⟨(R u57 Z1251 57),(R (R Z2458 u44 44) u64 64),Z3430,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨Z158,(R Z1390 u123 123),(R (R Z2566 u18 18) u58 58),Z3512⟩,⟨Z525,Z1598,Z2762,Z3759⟩,⟨Z782,(R u100 Z2055 100),(R u121 Z2940 121),Z3971⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2339,(R u128 Z3298 128),Z4138⟩⟩,⟨⟨(R u7 Z305 7),(R Z1470 u30 30),(R Z2646 u123 123),Z3596⟩,⟨(R u74 Z575 74),(R (R Z1735 u33 33) u36 36),Z2790,Z3821⟩,⟨(R u82 Z891 82),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3998⟩,⟨Z1182,Z2367,(R u128 Z3316 128),Z4163⟩⟩,⟨⟨(R u71 Z367 71),(R u94 (R Z1548 u90 90) 94),Z2678,Z3645⟩,⟨(R u7 Z707 7),(R u100 Z1861 100),(R Z2832 u39 39),Z3861⟩,⟨Z945,(R u100 Z2251 100),(R u121 Z3137 121),(R (R Z4027 u26 26) u90 90)⟩,⟨Z1209,Z2409,Z3372,Z1209⟩⟩,⟨⟨(R u74 Z479 74),Z1568,(R u37 Z2703 37),Z3713⟩,⟨Z761,(R u37 Z1910 37),(R Z2884 u64 64),Z3883⟩,⟨(R Z995 u28 28),Z2276,Z3231,Z4061⟩,⟨(R u121 Z1276 121),Z2483,Z3436,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z1425,Z2588,Z3528⟩,⟨Z538,(R (R Z1627 u28 28) u30 30),Z2767,Z3764⟩,⟨Z795,(R u57 Z2067 57),(R u121 Z2944 121),Z3975⟩,⟨(R u7 Z1137 7),Z2343,(R u128 Z3302 128),Z4143⟩⟩,⟨⟨(R u71 Z321 71),Z1499,Z2651,Z3614⟩,⟨Z597,Z1755,Z2797,Z3826⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2170,(R Z3102 u123 123),Z4008⟩,⟨Z1191,Z2374,Z3322,Z1191⟩⟩,⟨⟨Z387,Z1554,Z2682,Z3663⟩,⟨(R u7 Z716 7),(R u100 Z1868 100),(R Z2856 u103 103),Z3866⟩,⟨Z952,Z2256,(R u121 Z3150 121),(R (R Z4031 u26 26) u90 90)⟩,⟨Z1221,(R Z2432 u103 103),Z3385,Z1221⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1577,(R u37 Z2716 37),Z3719⟩,⟨Z769,(R u37 Z1914 37),Z2908,Z3940⟩,⟨Z1023,(R u37 Z2291 37),(R (R Z3236 u59 59) u64 64),Z4072⟩,⟨(R Z1282 u90 90),(R u57 Z2497 57),Z3446,(R Z1282 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
