import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1859795) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 3277175) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026781) (lf 1008925627905638600)) (node (node (lf 385041) (lf 3260675) (lf 385041) (lf 385041)) (node (lf 15369281669) (lf 117659958689846) (lf 15369281669) (lf 15369281669)) (lf 4362592289) (lf 69825498701855)) (node (node (lf 117110136283283) (lf 3162411) (lf 117110136283283) (lf 117110136283283)) (lf 103915728511141) (lf 119311039013001) (lf 130307497681061)) (node (node (lf 50031738724379) (lf 3277139) (lf 50031738724379) (lf 50031738724379)) (lf 12550824099) (lf 14430150867) (lf 139104396091627))) (node (node (node (lf 78582687194285503361908741) (lf 8523833435) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 123705863938201) (lf 3473791) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 14832853147)) (node (node (lf 11879456909) (lf 3178761) (lf 11879456909) (lf 11879456909)) (node (lf 15503646887) (lf 1572928) (lf 15503646887) (lf 15503646887)) (lf 55530236715013) (lf 140202699579551)) (node (node (lf 1237015) (lf 3473717) (lf 1237015) (lf 1237015)) (lf 91277957943850287122169894) (lf 5436448837) (lf 108203214782563847118798886)) (node (node (lf 981886983818403986) (lf 3178845) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996881045) (lf 121510330785989) (lf 8855504637150434525356))) (node (node (node (lf 1188963496839159812) (lf 2089087) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (lf 139101174472877) (lf 68725987057693)) (node (node (lf 10134659219) (lf 3522835) (lf 10134659219) (lf 10134659219)) (node (lf 32438613270563) (lf 1753174) (lf 32438613270563) (lf 32438613270563)) (lf 1026937276964864197) (lf 123710025113761)) (node (node (lf 118209782161559) (lf 3522875) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783085) (lf 15906611405) (lf 62129454227529)) (node (node (lf 103914654638229) (lf 3424613) (lf 103914654638229) (lf 103914654638229)) (lf 93696104703966975552176150) (lf 103367511432038939215052822) (lf 132507192058031))) (node (node (node (lf 24740957888517) (lf 8523620417) (lf 24740957888517) (lf 24740957888517)) (node (lf 55528894275619) (lf 138550008840236) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211743) (lf 123709890928797)) (node (node (lf 46732801122323) (lf 3440925) (lf 46732801122323) (lf 46732801122323)) (lf 1053944579064422562) (lf 48933166964745) (lf 15504023779)) (node (node (lf 84122774184073) (lf 3375433) (lf 84122774184073) (lf 84122774184073)) (lf 1466419) (lf 132505178579089) (lf 62129722712109)) (node (node (lf 86441664369572614550798358) (lf 3211631) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 67624193450027) (lf 48934106505241) (lf 132507124990160)))) (node (node (node (node (lf 1335429) (lf 8523800679) (lf 1335429) (lf 1335429)) (node (lf 35736342700049) (lf 3277179) (lf 35736342700049) (lf 35736342700049)) (lf 68723570860085) (lf 1008925627771322520)) (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 8412526040113556504708) (lf 105565599039546) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115489988768) (lf 12913153249393756520478)) (node (node (lf 99516071190661) (lf 3375405) (lf 99516071190661) (lf 99516071190661)) (lf 8707709976289488486564) (lf 972888033719779464) (lf 129757741858980)) (node (node (lf 87421711769747) (lf 3424597) (lf 87421711769747) (lf 87421711769747)) (lf 31339638579237) (lf 14430134419) (lf 139104127639725))) (node (node (node (lf 10000375941) (lf 114248139091603012690067514) (lf 10000375941) (lf 10000375941)) (node (lf 106113677861009) (lf 3211649) (lf 106113677861009) (lf 106113677861009)) (lf 106115557187741) (lf 999920078253867162)) (node (node (lf 14026940553) (lf 3195149) (lf 14026940553) (lf 14026940553)) (node (lf 11208532105) (lf 117661166649416) (lf 11208532105) (lf 11208532105)) (lf 11953868503918762827780) (lf 1843297)) (node (node (lf 47830836387863) (lf 3408183) (lf 47830836387863) (lf 47830836387863)) (lf 11745452199) (lf 7315497029) (lf 108203214782563297027211302)) (node (node (lf 51129237069845) (lf 3277151) (lf 51129237069845) (lf 51129237069845)) (lf 99517749035156) (lf 990910679573217476) (lf 1957999))) (node (node (node (lf 110510650499205) (lf 8523604031) (lf 110510650499205) (lf 110510650499205)) (node (lf 11476967587) (lf 1277980) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 68725718491165)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 10994736874783114616866) (lf 138553498501216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 819742003801809042) (lf 3408193) (lf 819742003801809042) (lf 819742003801809042)) (lf 132504104607919) (lf 53331750395977) (lf 7315742763)) (node (node (lf 121508719730829) (lf 3359079) (lf 121508719730829) (lf 121508719730829)) (lf 12282380454) (lf 119311441649815) (lf 140203773452463))) (node (node (node (lf 86321394720901) (lf 7584096321) (lf 86321394720901) (lf 86321394720901)) (node (lf 55528894275589) (lf 105565196386356) (lf 55528894275589) (lf 55528894275589)) (lf 34638576148527) (lf 139103053717709)) (node (node (lf 29138736029701) (lf 3440927) (lf 29138736029701) (lf 29138736029701)) (lf 59926672416811) (lf 99135754527527676485877828) (lf 15504007331)) (node (node (lf 119307280507017) (lf 3490121) (lf 119307280507017) (lf 119307280507017)) (lf 3557187603) (lf 132506252353681) (lf 68727060930661)) (node (node (lf 10671579287) (lf 3375473) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665754) (lf 53332287234073) (lf 132506990543024)))) (node (node (node (node (lf 872488965) (lf 7986798647) (lf 872488965) (lf 872488965)) (node (lf 88521357631641) (lf 3441021) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977645) (lf 8255152219)) (node (node (lf 3288473613) (lf 3449251) (lf 3288473613) (lf 3288473613)) (node (lf 56628540203047) (lf 1523770) (lf 56628540203047) (lf 56628540203047)) (lf 12953452704) (lf 140202833862875)) (node (node (lf 117108525670533) (lf 3506477) (lf 117108525670533) (lf 117108525670533)) (lf 8707709976289488437388) (lf 876621) (lf 129757741613220)) (node (node (lf 120407060603027) (lf 3359063) (lf 120407060603027) (lf 120407060603027)) (lf 11363464596172608782372) (lf 48933972369477) (lf 139104396091597))) (node (node (node (lf 13221666949) (lf 8389501021) (lf 13221666949) (lf 13221666949)) (node (lf 7084274890716363292816) (lf 100065759117336) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021045) (lf 68725718605909)) (node (node (lf 7674638256168252833928) (lf 3244303) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11812520100) (lf 1638472) (lf 11812520100) (lf 11812520100)) (lf 125907840344261) (lf 6510321753)) (node (node (lf 10256632915856673923090) (lf 3522871) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1450033) (lf 7315496973) (lf 130857387704518)) (node (node (lf 85835946946058649289785356) (lf 3408225) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 34638441930791) (lf 990910679573102740) (lf 69826438324327))) (node (node (node (lf 10268844169) (lf 2089182) (lf 10268844169) (lf 10268844169)) (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401697948) (lf 123709890978005)) (node (node (lf 14161240211) (lf 3490073) (lf 14161240211) (lf 14161240211)) (node (lf 129205167038635) (lf 131956831289446) (lf 129205167038635) (lf 129205167038635)) (lf 179227241136199) (lf 1013430876934635680)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 62128917192777) (lf 16040960235)) (node (node (lf 8117414155484147122316) (lf 3506535) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 100617260679318) (lf 999917878962077846) (lf 1974385))) (node (node (node (lf 112710479126669) (lf 1729451533659799616) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369281699) (lf 123157382692916) (lf 15369281699) (lf 15369281699)) (lf 69823216672799) (lf 8265136760400524181660)) (node (node (lf 46731190509573) (lf 3391779) (lf 46731190509573) (lf 46731190509573)) (lf 26941055082509) (lf 99135754527527676485861384) (lf 57731139264581)) (node (node (lf 7969714099905612644488) (lf 3244363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 1080987069898653840) (lf 62129722466349)) (node (node (lf 1318945) (lf 3506545) (lf 1318945) (lf 1318945)) (lf 103366643826858) (lf 119311441764505) (lf 974899)))) (node (node (node (node (lf 4630618117) (lf 8389615723) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954585) (lf 3359103) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 6107586587)) (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (node (lf 12282290339) (lf 116561118134336) (lf 12282290339) (lf 12282290339)) (lf 55530505183301) (lf 140202833862815)) (node (node (lf 7822122132367603810436) (lf 3178801) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3154468903) (lf 1925325) (lf 57731273252903)) (node (node (lf 120409073868947) (lf 3490135) (lf 120409073868947) (lf 120409073868947)) (lf 11363464596172608667668) (lf 12544200348022960848916) (lf 139104127590573))) (node (node (node (lf 13745036271621) (lf 16980476092) (lf 13745036271621) (lf 13745036271621)) (node (lf 8265006124671624741008) (lf 125354526933016) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557138605) (lf 68725987057749)) (node (node (lf 1812127763) (lf 3457297) (lf 1812127763) (lf 1812127763)) (node (lf 11812503688) (lf 131955623329876) (lf 11812503688) (lf 11812503688)) (lf 125907571875973) (lf 123710025212113)) (node (node (lf 100615582834835) (lf 3391803) (lf 100615582834835) (lf 100615582834835)) (lf 62126769446957) (lf 15906513101) (lf 1071983720075411622)) (node (node (lf 85837127663781805736230924) (lf 3539297) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 34638307581975) (lf 52232641470487) (lf 132507192090855))) (node (node (node (lf 900803498022609028) (lf 8523849825) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8338730055520019054755) (lf 123156845821996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244527) (lf 121510733455517)) (node (node (lf 29138736029715) (lf 3244315) (lf 29138736029715) (lf 29138736029715)) (node (lf 837765199746654370) (lf 2064508) (lf 837765199746654370) (lf 837765199746654370)) (lf 15436792007) (lf 6778806307)) (node (node (lf 84628054252196339615170568) (lf 3162439) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 16174817457) (lf 123709085556937) (lf 16040943787)) (node (node (lf 2080595991) (lf 3441003) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 48934106603593) (lf 132507192107217))) (node (node (node (lf 918820095555379332) (lf 3195139) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11611185285) (lf 138550545711156) (lf 11611185285) (lf 11611185285)) (lf 35738356260897) (lf 53332690034775)) (node (node (lf 99516071190675) (lf 3211559) (lf 99516071190675) (lf 99516071190675)) (lf 90673421238059478307651620) (lf 114912455614601) (lf 107598382910851810972958756)) (node (node (lf 972865490711117960) (lf 3440973) (lf 972865490711117960) (lf 972865490711117960)) (lf 12148170899) (lf 5704933395) (lf 68726792233005)) (node (node (lf 35736342749209) (lf 3424627) (lf 35736342749209) (lf 35736342749209)) (lf 102816283967642) (lf 123709622493385) (lf 811091))))) (node (node (node (node (node (lf 286725) (lf 1859763) (lf 286725) (lf 286725)) (node (lf 35736342732817) (lf 3449251) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311931) (lf 1008925627905638552)) (node (node (lf 148437157003280) (lf 3285391) (lf 148437157003280) (lf 148437157003280)) (node (lf 99517413499013) (lf 126456051843126) (lf 99517413499013) (lf 99517413499013)) (lf 4362575929) (lf 69825364451415)) (node (node (lf 86321931657349) (lf 3195179) (lf 86321931657349) (lf 86321931657349)) (lf 130304812916909) (lf 972891882211819716) (lf 125909316706469)) (node (node (lf 10404224882845128286226) (lf 3342675) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824083) (lf 14698586323) (lf 132507057873069))) (node (node (node (lf 10000343173) (lf 8523833403) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893777) (lf 3506559) (lf 106113677893777) (lf 106113677893777)) (lf 68723570745373) (lf 14967070931)) (node (node (lf 14026940557) (lf 3211529) (lf 14026940557) (lf 14026940557)) (node (lf 127005875298467) (lf 138551351017536) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 1008928926708973726)) (node (node (lf 30238247673875) (lf 3506485) (lf 30238247673875) (lf 30238247673875)) (lf 11879702699) (lf 6241787981) (lf 108202919607636519910162470)) (node (node (lf 981886983952621714) (lf 3277149) (lf 981886983952621714) (lf 981886983952621714)) (lf 846776247694688404) (lf 121510599237829) (lf 9298240007368015970476))) (node (node (node (lf 1188989885118226436) (lf 8523833455) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 6644097059) (lf 98966515908636) (lf 6644097059) (lf 6644097059)) (lf 139101174472861) (lf 68725718556749)) (node (node (lf 10403094675) (lf 3162391) (lf 10403094675) (lf 10403094675)) (node (lf 58826892337187) (lf 138552827412566) (lf 58826892337187) (lf 58826892337187)) (lf 954875284611965060) (lf 123709890961617)) (node (node (lf 100615985488019) (lf 3277119) (lf 100615985488019) (lf 100615985488019)) (lf 132503030849709) (lf 14832738445) (lf 1621357445551784008)) (node (node (lf 121508719763613) (lf 3457381) (lf 121508719763613) (lf 121508719763613)) (lf 93696104730988573316399126) (lf 122610110882003) (lf 140203907735727))) (node (node (node (lf 42334217805837) (lf 8389533793) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140078338053) (lf 139649520484396) (lf 29140078338053) (lf 29140078338053)) (lf 69823350956087) (lf 139103322218701)) (node (node (lf 15944596496389) (lf 3473693) (lf 15944596496389) (lf 15944596496389)) (lf 1417261) (lf 57729259986953) (lf 15772459235)) (node (node (lf 119307280507029) (lf 3408201) (lf 119307280507029) (lf 119307280507029)) (lf 3691421747) (lf 132506252353737) (lf 68726792478821)) (node (node (lf 10805829787) (lf 3285391) (lf 10805829787) (lf 10805829787)) (lf 67623924883483) (lf 53332287332425) (lf 132507124990128)))) (node (node (node (node (lf 1335443) (lf 8523800663) (lf 1335443) (lf 1335443)) (node (lf 53330676293657) (lf 3375485) (lf 53330676293657) (lf 53330676293657)) (lf 33539064438813) (lf 1794139)) (node (node (lf 11678236816) (lf 3375365) (lf 11678236816) (lf 11678236816)) (node (lf 1368103) (lf 109963645616186) (lf 1368103) (lf 1368103)) (lf 12953551024) (lf 12913288357932669026334)) (node (node (lf 117108257235077) (lf 3391789) (lf 117108257235077) (lf 117108257235077)) (lf 8707655931444491223180) (lf 972891882211819656) (lf 1062975421309026468)) (node (node (lf 102815008792731) (lf 3473749) (lf 102815008792731) (lf 102815008792731)) (lf 31339638579221) (lf 14698569875) (lf 139104396091621))) (node (node (node (lf 11074117765) (lf 2072701) (lf 11074117765) (lf 11074117765)) (node (lf 123705863905425) (lf 3244417) (lf 123705863905425) (lf 123705863905425)) (lf 139101174472891) (lf 1810525)) (node (node (lf 11879587985) (lf 3244301) (lf 11879587985) (lf 11879587985)) (node (lf 11879637129) (lf 123158724870216) (lf 11879637129) (lf 11879637129)) (lf 11953940561512800755716) (lf 6510338141)) (node (node (lf 47832447000599) (lf 3424567) (lf 47832447000599) (lf 47832447000599)) (lf 16040452267) (lf 5167947789) (lf 131407143526599)) (node (node (lf 51131384569883) (lf 3318163) (lf 51131384569883) (lf 51131384569883)) (lf 846776247694688404) (lf 990910679573217428) (lf 62129856929895))) (node (node (node (lf 10268778629) (lf 115457101795695841518534718) (lf 10268778629) (lf 10268778629)) (node (lf 12013838499) (lf 138548935098396) (lf 12013838499) (lf 12013838499)) (lf 139100905906333) (lf 105181121531399715726983244)) (node (node (lf 12013723795) (lf 3375385) (lf 12013723795) (lf 12013723795)) (node (lf 10994736881380318601250) (lf 126459138850916) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 56630687899719) (lf 1013431976714764448)) (node (node (lf 963857191877664914) (lf 3440961) (lf 963857191877664914) (lf 963857191877664914)) (lf 12953460909) (lf 62127843418185) (lf 7449960547)) (node (node (lf 8117288054694580748428) (lf 3408231) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12282380438) (lf 999917878962176198) (lf 1080995317913796782))) (node (node (node (lf 95117487743109) (lf 1729451534465237088) (lf 95117487743109) (lf 95117487743109)) (node (lf 10773348923200854310916) (lf 109963242962996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 34638576148511) (lf 121510330736797)) (node (node (lf 46730922074117) (lf 3490079) (lf 46730922074117) (lf 46730922074117)) (lf 59926403964965) (lf 99135754491495030974873608) (lf 15772442787)) (node (node (lf 88520954912905) (lf 3539273) (lf 88520954912905) (lf 88520954912905)) (lf 3959873587) (lf 1080987069898653896) (lf 62129722662989)) (node (node (lf 14966579355) (lf 3408241) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550600218) (lf 12691792317210438467608) (lf 1007735)))) (node (node (node (node (lf 1409359877) (lf 7986667575) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910173) (lf 3473789) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977629) (lf 6241869851)) (node (node (lf 2214731785) (lf 3457285) (lf 2214731785) (lf 2214731785)) (node (lf 1324087980348203042) (lf 138550948364346) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 106115489988768) (lf 123710025195679)) (node (node (lf 117110136348821) (lf 3522861) (lf 117110136348821) (lf 117110136348821)) (lf 1433647) (lf 876635) (lf 1892455)) (node (node (lf 120409073885339) (lf 3408215) (lf 120409073885339) (lf 120409073885339)) (lf 11363464596172608782356) (lf 12544200349672429731908) (lf 139104396091565))) (node (node (node (lf 13221798021) (lf 14020088513050138345532) (lf 13221798021) (lf 13221798021)) (node (lf 8264866511433774596240) (lf 102264782405656) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399599773) (lf 51133398294557)) (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (node (lf 96768164659336) (lf 138551887888456) (lf 96768164659336) (lf 96768164659336)) (lf 112713432342661) (lf 6510321697)) (node (node (lf 10256777031044749778962) (lf 3178809) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416622125) (lf 100344827939109294114897932) (lf 130857387704486)) (node (node (lf 85837127537679366701088780) (lf 3440993) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 31339772698647) (lf 1761367) (lf 13503521126143666995246))) (node (node (node (lf 110511187435657) (lf 17114710238) (lf 110511187435657) (lf 110511187435657)) (node (lf 15235080355) (lf 105564659515436) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401632412) (lf 139103322218715)) (node (node (lf 7748434236364146507923) (lf 3522841) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816082649251) (lf 1884262) (lf 102816082649251) (lf 102816082649251)) (lf 127008023060679) (lf 1859683)) (node (node (lf 48930482233353) (lf 3195205) (lf 48930482233353) (lf 48930482233353)) (lf 132504104607917) (lf 53331750363153) (lf 15906726115)) (node (node (lf 8117414157133615890572) (lf 3539303) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35737953558581) (lf 999917328870719638) (lf 7584211053))) (node (node (node (lf 112711552868493) (lf 1729450434148171840) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517413499043) (lf 125356405981236) (lf 99517413499043) (lf 99517413499043)) (lf 96114251527134608856825886) (lf 9298167940976811278492)) (node (node (lf 46732801187861) (lf 3522851) (lf 46732801187861) (lf 46732801187861)) (lf 59926672416781) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 972865490711134356) (lf 3260747) (lf 972865490711134356) (lf 972865490711134356)) (lf 12282405043) (lf 1728595) (lf 68726792429645)) (node (node (lf 18144022470681) (lf 3539313) (lf 18144022470681) (lf 18144022470681)) (lf 103366643826842) (lf 123709622509769) (lf 1007715)))) (node (node (node (node (lf 2483200005) (lf 8389615707) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454623) (lf 3383707) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311901) (lf 8255135771)) (node (node (lf 5436088337) (lf 3522821) (lf 5436088337) (lf 5436088337)) (node (lf 15503515811) (lf 123158187999296) (lf 15503515811) (lf 15503515811)) (lf 42336097181701) (lf 140202699612375)) (node (node (lf 7822230220957885309074) (lf 3375413) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4228243495) (lf 1925339) (lf 61029808365607)) (node (node (lf 837756402579759250) (lf 3539287) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996995749) (lf 12544200349672429617172) (lf 130307497500845))) (node (node (node (lf 40133315338245) (lf 16980345020) (lf 40133315338245) (lf 40133315338245)) (node (lf 8265006124671490523280) (lf 131951596797976) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557138589) (lf 53332555767837)) (node (node (lf 5570224147) (lf 3490065) (lf 5570224147) (lf 5570224147)) (node (lf 1400875) (lf 1736788) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 123710025212065)) (node (node (lf 118207768879251) (lf 3440955) (lf 118207768879251) (lf 118207768879251)) (lf 62125695672337) (lf 14832738501) (lf 62129454243941)) (node (node (lf 103914654638235) (lf 3228003) (lf 103914654638235) (lf 103914654638235)) (lf 65424633159703) (lf 103367511432038939215151174) (lf 140203907735787))) (node (node (node (lf 1155085) (lf 8523849793) (lf 1155085) (lf 1155085)) (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3277083) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053937981860438178) (lf 2080894) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 7181492323)) (node (node (lf 84628054252200188107210760) (lf 3211591) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16174686353) (lf 132505178579145) (lf 1071986469458690218)) (node (node (lf 4228112407) (lf 3539307) (lf 4228112407) (lf 4228112407)) (lf 1405154423445291032) (lf 48934106603545) (lf 132507192107185))) (node (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15369347237) (lf 139650057355316) (lf 15369347237) (lf 15369347237)) (lf 4362592317) (lf 69825498701915)) (node (node (lf 117108257235091) (lf 3227943) (lf 117108257235091) (lf 117108257235091)) (lf 90673421238057828838834188) (lf 119311039013061) (lf 13134550210374361710628)) (node (node (lf 1269787) (lf 3457357) (lf 1269787) (lf 1269787)) (lf 12550856883) (lf 6107619411) (lf 110016824881924623630630988)) (node (node (lf 53330676293663) (lf 3473779) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 123709622493337) (lf 811059))))) (node (node (node (node (node (lf 141839281831940) (lf 1728691) (lf 141839281831940) (lf 141839281831940)) (node (lf 53328528777233) (lf 3187075) (lf 53328528777233) (lf 53328528777233)) (lf 33539064504365) (lf 977398781112287384)) (node (node (lf 1302673) (lf 3318163) (lf 1302673) (lf 1302673)) (node (lf 125906229502117) (lf 131953610063926) (lf 125906229502117) (lf 125906229502117)) (lf 4362477601) (lf 52232909938719)) (node (node (lf 99516339658901) (lf 3260715) (lf 99516339658901) (lf 99516339658901)) (lf 130304812884133) (lf 7969930299079227113608) (lf 130307497435301)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6863008549520194945170) (lf 14295916691) (lf 139104127639781))) (node (node (node (lf 11074084997) (lf 8255266875) (lf 11074084997) (lf 11074084997)) (node (lf 123705863938193) (lf 3539327) (lf 123705863938193) (lf 123705863938193)) (lf 106115557187765) (lf 14967070875)) (node (node (lf 10805715081) (lf 3227913) (lf 10805715081) (lf 10805715081)) (node (lf 1035927981531652258) (lf 139650862661696) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 46734412128261) (lf 1144037465621479582)) (node (node (lf 47830433718291) (lf 3522869) (lf 47830433718291) (lf 47830433718291)) (lf 11879702695) (lf 5436448781) (lf 108203214755541699262988326)) (node (node (lf 1286173) (lf 3211615) (lf 1286173) (lf 1286173)) (lf 103366241173668) (lf 119311307415701) (lf 9298226494919463764140))) (node (node (node (lf 84122371432581) (lf 8523833439) (lf 84122371432581) (lf 84122371432581)) (node (lf 87650737709102135901454371) (lf 102265050841116) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103915996946589) (lf 51132995575837)) (node (node (lf 12013707411) (lf 3211543) (lf 12013707411) (lf 12013707411)) (node (lf 58827831877675) (lf 125359358771296) (lf 58827831877675) (lf 58827831877675)) (lf 1026932878649892996) (lf 123709890896033)) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (lf 12953460911) (lf 15906480269) (lf 1925227)) (node (node (lf 121506572181645) (lf 3506533) (lf 121506572181645) (lf 121506572181645)) (lf 100617327796375) (lf 122610110881991) (lf 140203773485287))) (node (node (node (lf 9887797112474236461060) (lf 8389533761) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 55528894341157) (lf 100067638165556) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956079) (lf 123709890863261)) (node (node (lf 29139004497941) (lf 3490077) (lf 29139004497941) (lf 29139004497941)) (lf 26941055131685) (lf 57730333745221) (lf 15369789603)) (node (node (lf 88520954929289) (lf 3424585) (lf 88520954929289) (lf 88520954929289)) (lf 3959857203) (lf 123709085524113) (lf 59930565189677)) (node (node (lf 10805829783) (lf 3309935) (lf 10805829783) (lf 10805829783)) (lf 94902964506261946789871642) (lf 53332287332377) (lf 1085498367919390896)))) (node (node (node (node (lf 10872832132) (lf 8523800631) (lf 10872832132) (lf 10872832132)) (node (lf 53330676293649) (lf 3391869) (lf 53330676293649) (lf 53330676293649)) (lf 68723570860077) (lf 6376104027)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 30239724199971) (lf 117660227125306) (lf 30239724199971) (lf 30239724199971)) (lf 12953551008) (lf 12913288357382577635358)) (node (node (lf 117110136316053) (lf 3440941) (lf 117110136316053) (lf 117110136316053)) (lf 8707709976289488486540) (lf 972891882211803272) (lf 125909249589412)) (node (node (lf 120407194837147) (lf 3490133) (lf 120407194837147) (lf 120407194837147)) (lf 31339638464533) (lf 981902380739747986) (lf 132507057823949))) (node (node (node (lf 13221601413) (lf 8389615709) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454617) (lf 94568200896536) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665325) (lf 53332555817045)) (node (node (lf 14027071633) (lf 3162383) (lf 14027071633) (lf 14027071633)) (node (lf 11879620745) (lf 125357748158536) (lf 11879620745) (lf 11879620745)) (lf 11953940565911115702276) (lf 53332690051105)) (node (node (lf 47832446984211) (lf 3473719) (lf 47832446984211) (lf 47832446984211)) (lf 16040452263) (lf 7315628109) (lf 131407143526567)) (node (node (lf 51129505521685) (lf 3342687) (lf 51129505521685) (lf 51129505521685)) (lf 103366241058964) (lf 972894631594852500) (lf 69826572574823))) (node (node (node (lf 110511187370117) (lf 17114710238) (lf 110511187370117) (lf 110511187370117)) (node (lf 15235063971) (lf 139648446742556) (lf 15235063971) (lf 15235063971)) (lf 7084401006900703232156) (lf 105180088500219139439820828)) (node (node (lf 14161207443) (lf 3408153) (lf 14161207443) (lf 14161207443)) (node (lf 102816082665643) (lf 131956697071716) (lf 102816082665643) (lf 102816082665643)) (lf 179226167279687) (lf 1013431976714698912)) (node (node (lf 963870386419859607) (lf 3522881) (lf 963870386419859607) (lf 963870386419859607)) (lf 11879686289) (lf 62128917192781) (lf 8255266859)) (node (node (lf 8117414157133615939732) (lf 3424615) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 100617260679318) (lf 999917878962176150) (lf 1144046262788374702))) (node (node (node (lf 112709673787525) (lf 1729451534465237056) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611185315) (lf 116560312827956) (lf 11611185315) (lf 11611185315)) (lf 69823216705591) (lf 139103053717661)) (node (node (lf 46732801155093) (lf 3178785) (lf 46732801155093) (lf 46732801155093)) (lf 59927477723179) (lf 99135754527523827993837576) (lf 1053968771944571042)) (node (node (lf 119307280490633) (lf 3162443) (lf 119307280490633) (lf 119307280490633)) (lf 3691405331) (lf 1008921229187940496) (lf 62129722662957)) (node (node (lf 14966579351) (lf 3457393) (lf 14966579351) (lf 14966579351)) (lf 94905178115550791936065562) (lf 123709622509781) (lf 974947)))) (node (node (node (node (lf 2483101701) (lf 13798732086115580952630) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954589) (lf 3506557) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311925) (lf 8255168603)) (node (node (lf 3288473609) (lf 3482023) (lf 3288473609) (lf 3288473609)) (node (lf 1324114368627269666) (lf 139650460008506) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1613893) (lf 140202833862871)) (node (node (lf 117110136283269) (lf 3359023) (lf 117110136283269) (lf 117110136283269)) (lf 3288719403) (lf 181426532859980) (lf 57731273482279)) (node (node (lf 120407194820755) (lf 3424599) (lf 120407194820755) (lf 120407194820755)) (lf 11363446580124630417428) (lf 12544200349672429731860) (lf 132507057627309))) (node (node (node (lf 7231862348606289805445) (lf 139104127525053) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8265006124671624773784) (lf 105563317338136) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 139100906021037) (lf 68725718605853)) (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (node (lf 11141415048) (lf 123159530176596) (lf 11141415048) (lf 11141415048)) (lf 125908377215173) (lf 106389051217826615441096736)) (node (node (lf 10256777044239291965458) (lf 3277113) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 62125695688749) (lf 14027432133) (lf 127008761233574)) (node (node (lf 85837127663781805736280084) (lf 3490145) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638307680295) (lf 52232775720983) (lf 13503584177088541573166))) (node (node (node (lf 13490069641) (lf 17114710238) (lf 13490069641) (lf 13490069641)) (node (lf 12013887651) (lf 109962706092076) (lf 12013887651) (lf 12013887651)) (lf 9298010295745849426076) (lf 123709890977949)) (node (node (lf 1220629) (lf 3162395) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 1966192) (lf 129205167055019) (lf 129205167055019)) (lf 14362935495) (lf 6913040483)) (node (node (lf 84626873552489231146975240) (lf 3227973) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132503030833297) (lf 62127843385361) (lf 15906726059)) (node (node (lf 1302559) (lf 3178857) (lf 1302559) (lf 1302559)) (lf 31339772813337) (lf 1777753) (lf 7584210993))) (node (node (node (lf 95118293049477) (lf 3162371) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229436579) (lf 131953475846196) (lf 125906229436579) (lf 125906229436579)) (lf 96114251522628260181950494) (lf 9298154428528259072156)) (node (node (lf 46732801122309) (lf 3227941) (lf 46732801122309) (lf 46732801122309)) (lf 59926403915789) (lf 119310502125765) (lf 13134568226422340206660)) (node (node (lf 972861642219094152) (lf 3293515) (lf 972861642219094152) (lf 972861642219094152)) (lf 12550840499) (lf 5839167571) (lf 68726792429613)) (node (node (lf 35736342749213) (lf 3359091) (lf 35736342749213) (lf 35736342749213)) (lf 103366643761306) (lf 123709622509721) (lf 1007699)))) (node (node (node (node (lf 4630683653) (lf 8389615675) (lf 4630683653) (lf 4630683653)) (node (lf 88521223381137) (lf 3408255) (lf 88521223381137) (lf 88521223381137)) (lf 33538661785629) (lf 14967087323)) (node (node (lf 82209907429036952849055752) (lf 3547567) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12282355879) (lf 125357211287616) (lf 12282355879) (lf 12282355879)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 7822230220957683957892) (lf 3391797) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468967) (lf 15705260236) (lf 61029808136231)) (node (node (lf 981871590655615122) (lf 3178841) (lf 981871590655615122) (lf 981871590655615122)) (lf 103915996995733) (lf 121510599237843) (lf 139104127393965))) (node (node (node (lf 40133852209157) (lf 139104060407996) (lf 40133852209157) (lf 40133852209157)) (node (lf 1335331) (lf 1245208) (lf 1335331) (lf 1335331)) (lf 139101174472885) (lf 68725987057741)) (node (node (lf 5570256915) (lf 3358995) (lf 5570256915) (lf 5570256915)) (node (lf 32438747504683) (lf 126458199326806) (lf 32438747504683) (lf 32438747504683)) (lf 117111747289221) (lf 123710025179345)) (node (node (lf 100615985504407) (lf 3473723) (lf 100615985504407) (lf 100615985504407)) (lf 11216124826914795126800) (lf 15906480325) (lf 57731273498697)) (node (node (lf 103914386186381) (lf 3375461) (lf 103914386186381) (lf 103914386186381)) (lf 93696104730989123407855654) (lf 103367511432038939215151126) (lf 132507192090799))) (node (node (node (lf 24740152582149) (lf 8523751521) (lf 24740152582149) (lf 24740152582149)) (node (lf 29140078338083) (lf 131952938975276) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956091) (lf 123709890928845)) (node (node (lf 29139004465171) (lf 3326235) (lf 29139004465171) (lf 29139004465171)) (node (lf 1053944579064430763) (lf 139654889193596) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 40136939708425) (lf 6913024035)) (node (node (lf 84628054252200188107194376) (lf 3260743) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 132504104607889) (lf 114912724066449) (lf 1941613)) (node (node (lf 6375596055) (lf 3178861) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 53332287348809) (lf 132507191877809))) (node (node (node (lf 918828892453707908) (lf 3227907) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148056197) (lf 102266795671606) (lf 12148056197) (lf 12148056197)) (lf 4362592313) (lf 69825498701911)) (node (node (lf 99516339626131) (lf 3260711) (lf 99516339626131) (lf 99516339626131)) (lf 90673421238059478307602444) (lf 114912455598217) (lf 13134568224772871192612)) (node (node (lf 32437673631771) (lf 3195219) (lf 32437673631771) (lf 32437673631771)) (lf 12282388643) (lf 5839151123) (lf 110016824881924623630434348)) (node (node (lf 18143888220177) (lf 3506547) (lf 18143888220177) (lf 18143888220177)) (lf 35738222026805) (lf 119311307448473) (lf 679987))))) (node (node (node (node (node (lf 1204357) (lf 15168323762) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 3219847) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 1008925627905540248)) (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 125906229436549) (lf 1490998) (lf 125906229436549) (lf 125906229436549)) (lf 96716463925156082222497824) (lf 69825364418591)) (node (node (lf 117108525703317) (lf 3309867) (lf 117108525703317) (lf 117108525703317)) (lf 6936768500368374268044) (lf 936859236700815496) (lf 129757741859012)) (node (node (lf 10404369013426501148690) (lf 3391829) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1482805) (lf 14698602707) (lf 130307900350637))) (node (node (node (lf 13221568645) (lf 8255135803) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454621) (lf 3178881) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187757) (lf 14698569883)) (node (node (lf 11879456905) (lf 3178765) (lf 11879456905) (lf 11879456905)) (node (lf 11879637157) (lf 116561655005256) (lf 11879637157) (lf 11879637157)) (lf 55531042021381) (lf 1144036915530088606)) (node (node (lf 30238650343447) (lf 3359031) (lf 30238650343447) (lf 30238650343447)) (lf 16040468655) (lf 6241755205) (lf 108203214782563847118569510)) (node (node (lf 18143888236557) (lf 3244383) (lf 18143888236557) (lf 18143888236557)) (lf 103366241173652) (lf 121510330671253) (lf 9298240007367613317292))) (node (node (node (lf 9731907717) (lf 8523735135) (lf 9731907717) (lf 9731907717)) (node (lf 11208532131) (lf 105563585773596) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 68725718556701)) (node (node (lf 14161191059) (lf 3227927) (lf 14161191059) (lf 14161191059)) (node (lf 10994520702001000833058) (lf 1835104) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026937276964839556) (lf 1013431976714764496)) (node (node (lf 118209782210711) (lf 3375425) (lf 118209782210711) (lf 118209782210711)) (lf 16174686383) (lf 1712209) (lf 7449976939)) (node (node (lf 121508719730837) (lf 3539301) (lf 121508719730837) (lf 121508719730837)) (lf 100617260679318) (lf 122610110881943) (lf 140203773485231))) (node (node (node (lf 9887797121270329483268) (lf 8389402689) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 55528357404677) (lf 102266661453876) (lf 55528357404677) (lf 55528357404677)) (lf 69823350956063) (lf 139103322218653)) (node (node (lf 46731190542357) (lf 3522845) (lf 46731190542357) (lf 46731190542357)) (lf 26941055131661) (lf 57729259970569) (lf 15772475619)) (node (node (lf 119307817394327) (lf 3457353) (lf 119307817394327) (lf 119307817394327)) (lf 3557187619) (lf 132505178546321) (lf 68726792478765)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665770) (lf 48933972287513) (lf 132507124760752)))) (node (node (node (node (lf 1089541) (lf 7986798679) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919820304) (lf 3416479) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860061) (lf 6241869907)) (node (node (lf 1140957193) (lf 3424517) (lf 1140957193) (lf 1140957193)) (node (lf 56628540137507) (lf 131953878499386) (lf 56628540137507) (lf 56628540137507)) (lf 106115489988768) (lf 123710025195735)) (node (node (lf 99516339626117) (lf 3457325) (lf 99516339626117) (lf 99516339626117)) (lf 8707709974640019669132) (lf 745549) (lf 1062975421309026468)) (node (node (lf 102814874558611) (lf 3539285) (lf 102814874558611) (lf 102814874558611)) (lf 93089501971846011145191444) (lf 1744981) (lf 132507057823917))) (node (node (node (lf 11074183301) (lf 68727732019293) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454609) (lf 98966247473176) (lf 123708011454609) (lf 123708011454609)) (lf 103916399665309) (lf 53332555816989)) (node (node (lf 14027202705) (lf 3211535) (lf 14027202705) (lf 14027202705)) (node (lf 96768164659336) (lf 131954818023496) (lf 96768164659336) (lf 96768164659336)) (lf 117111747322053) (lf 6510338129)) (node (node (lf 47832447049751) (lf 3506487) (lf 47832447049751) (lf 47832447049751)) (lf 1071953480082866342) (lf 6241755149) (lf 131407143297191)) (node (node (lf 51129505521677) (lf 3375457) (lf 51129505521677) (lf 51129505521677)) (lf 1499191) (lf 990909030104334484) (lf 62129856897071))) (node (node (node (lf 13490004101) (lf 2089198) (lf 13490004101) (lf 13490004101)) (node (lf 11476983971) (lf 98967589650476) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 105181121531399715726917660)) (node (node (lf 12013756563) (lf 3424537) (lf 12013756563) (lf 12013756563)) (node (lf 102815948431523) (lf 1867876) (lf 102815948431523) (lf 102815948431523)) (lf 179227241021511) (lf 1013431976446263456)) (node (node (lf 963870386419851410) (lf 3547567) (lf 963870386419851410) (lf 963870386419851410)) (lf 16174686381) (lf 53331750395921) (lf 109412288176133265261609002)) (node (node (lf 8117414157133615939724) (lf 3457383) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12282282134) (lf 972895731106496662) (lf 1144045712696983726))) (node (node (node (lf 95118293082253) (lf 1729451534465105984) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148056227) (lf 117659824472116) (lf 12148056227) (lf 12148056227)) (lf 69823216672815) (lf 139103053652125)) (node (node (lf 29139004465157) (lf 3359011) (lf 29139004465157) (lf 29139004465157)) (lf 59926403964941) (lf 99135754527527676485877768) (lf 1876069)) (node (node (lf 720660063086346376) (lf 3195211) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959840803) (lf 1080978823225868432) (lf 68727060930605)) (node (node (lf 999887088878043286) (lf 3482023) (lf 999887088878043286) (lf 999887088878043286)) (lf 846779546229620890) (lf 119311441764553) (lf 974931)))) (node (node (node (node (lf 4630585349) (lf 8523849851) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 3539325) (lf 106113677910169) (lf 106113677910169)) (lf 35738221912093) (lf 6376087579)) (node (node (lf 5435957257) (lf 3490053) (lf 5435957257) (lf 5435957257)) (node (lf 11745419427) (lf 109964048269376) (lf 11745419427) (lf 11745419427)) (lf 46734412161093) (lf 123710025162911)) (node (node (lf 6641530511650192507012) (lf 3457327) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449485359) (lf 1794253) (lf 61029942616103)) (node (node (lf 120409073901723) (lf 3473751) (lf 120409073901723) (lf 120409073901723)) (lf 11363464594523139899412) (lf 12544182333624451366932) (lf 139104127590605))) (node (node (node (lf 1122313) (lf 16980476124) (lf 1122313) (lf 1122313)) (node (lf 8265006124671624773776) (lf 116558433779736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021021) (lf 53332555767885)) (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 11812520072) (lf 125358553464916) (lf 11812520072) (lf 11812520072)) (lf 117111478853765) (lf 123710025212121)) (node (node (lf 87421443301523) (lf 3359035) (lf 87421443301523) (lf 87421443301523)) (lf 35737416605713) (lf 14832771277) (lf 130857387475110)) (node (node (lf 85837127663780156267462668) (lf 3514795) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 30239992635415) (lf 48934106488855) (lf 13503584176538450182190))) (node (node (node (lf 13490135177) (lf 8523849841) (lf 13490135177) (lf 13490135177)) (node (lf 15235113123) (lf 116559775957036) (lf 15235113123) (lf 15235113123)) (lf 35738356244535) (lf 139103053766869)) (node (node (lf 15944596496403) (lf 3195163) (lf 15944596496403) (lf 15944596496403)) (node (lf 129205167022243) (lf 138554572243056) (lf 129205167022243) (lf 129205167022243)) (lf 15436677319) (lf 7181475939)) (node (node (lf 84628054252200188107210772) (lf 3260741) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953460881) (lf 62128917192721) (lf 16040943843)) (node (node (lf 4228128799) (lf 3359083) (lf 4228128799) (lf 4228128799)) (lf 35737953558553) (lf 53332287348821) (lf 111225344864161882050265136))) (node (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148121765) (lf 1474612) (lf 12148121765) (lf 12148121765)) (lf 1581121) (lf 1826911)) (node (node (lf 86321931657363) (lf 3162407) (lf 86321931657363) (lf 86321931657363)) (lf 90671650296583557193433100) (lf 119311039013063) (lf 13134568226422340206628)) (node (node (lf 972865490711134344) (lf 3342667) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148170915) (lf 6107603027) (lf 59930162339885)) (node (node (lf 53328528793629) (lf 3391859) (lf 53328528793629) (lf 53328528793629)) (lf 846779546229620890) (lf 119311441666201) (lf 1007667)))) (node (node (node (node (lf 4630814725) (lf 8523833451) (lf 4630814725) (lf 4630814725)) (node (lf 106113677893785) (lf 3441023) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 14832853203)) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 15503581351) (lf 131954281152576) (lf 15503581351) (lf 15503581351)) (lf 46734143692805) (lf 140202699612319)) (node (node (lf 7822230220957885309060) (lf 3424565) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449600047) (lf 1679437) (lf 108203214782563847118798918)) (node (node (lf 981886983952629915) (lf 3342681) (lf 981886983952629915) (lf 981886983952629915)) (lf 99517816152213) (lf 119311307530437) (lf 9298240007368016167084))) (node (node (node (lf 40133852274697) (lf 139104060407996) (lf 40133852274697) (lf 40133852274697)) (node (lf 2617548835) (lf 138548666662936) (lf 2617548835) (lf 2617548835)) (lf 106115557073053) (lf 53332555702301)) (node (node (lf 82814444134824463330082835) (lf 3424531) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 58827026571307) (lf 131955757547606) (lf 58827026571307) (lf 58827026571307)) (lf 125908377182341) (lf 123710025179297)) (node (node (lf 118208171548823) (lf 3506491) (lf 118208171548823) (lf 118208171548823)) (lf 11879702701) (lf 13758931085) (lf 62129454243913)) (node (node (lf 121508719730843) (lf 3391845) (lf 121508719730843) (lf 121508719730843)) (lf 93696104730989123407855638) (lf 103367511405016791359471638) (lf 140203907735783))) (node (node (node (lf 24740957921293) (lf 8523751489) (lf 24740957921293) (lf 24740957921293)) (node (lf 55528357404707) (lf 1409068) (lf 55528357404707) (lf 55528357404707)) (lf 35738356211759) (lf 139103322218709)) (node (node (lf 46731190509587) (lf 3391773) (lf 46731190509587) (lf 46731190509587)) (lf 1053944578930204834) (lf 44535120453641) (lf 13060772241828668530722)) (node (node (lf 88520954929301) (lf 3342663) (lf 88520954929301) (lf 88520954929301)) (lf 8855301943827497320592) (lf 132506252353741) (lf 62129722712165)) (node (node (lf 6375858207) (lf 3309933) (lf 6375858207) (lf 6375858207)) (lf 34638576050203) (lf 53332287348761) (lf 132507057660081))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 15369412773) (lf 105565330604086) (lf 15369412773) (lf 15369412773)) (lf 4362592305) (lf 53332690001951)) (node (node (lf 117108525670547) (lf 3309863) (lf 117108525670547) (lf 117108525670547)) (lf 97318390292645) (lf 119310502109321) (lf 13134568226422339960868)) (node (node (lf 32437539397651) (lf 3227987) (lf 32437539397651) (lf 32437539397651)) (lf 12282388627) (lf 12470404365078758055954) (lf 132507057873125)) (node (node (lf 35736342732825) (lf 3252619) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026797) (lf 123709622395033) (lf 13651140118577370775602))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf41c7862b0c261d743a48b8b0a2a21ec4b6897311f221dc44182951342277446d818707ba0f8c2dc86d50eea2cac51e8ab117360ad40ba87170c9709bc57445b985c616e4418864a8ef7158c285464b8ef621a432545b98eba18ac23b81a50c8e18ec51e82b510da16e4442c5ff158d21b65b68a6a8b730ad40ba85b9171e1c5e226883f14f116e65718a728b6b0484145807f010200e45c383b9076e0ecc00087150266143c1dd8095012600ec04680150026005c0088037000628ec1c78b891236247c490892312da25bc4b98975113e224444a889910ee21ec441888513ea2864470890d138626344d089dd144e23e446d890703720bf414a85130e92061c1f185b50daa2e443ba86fb0ffe1c5c2dc884b10d916d614581210b6a28f417181a5147e1f443b7864b0d522ac45cb8b9b8bfa2aea5cbc2b702ee2e5c1af8089046d2e5e1a28ab9842e022a51fc8310ef521be2b186d08e3703ec00645b58c8e18ec2ba85970ffe16d438d884b10dd28ee090828b00fe020401c8b8707720edc1d980010e2a04cc28785b302f60254049803b002a004c00b8011006e000c51f8613171621ec47c82950e262ae45cb8b9114762a765cd8a9d152e2a9c5578359021a0abc5778379174316140694b918daa1db439d82fd17221be25cbca3d172e2e665358a7314da136425a85fd0a112ae6040800302420a2c03f8039170e0ee41db83b300021c54099850f006e004400b8013002a00ec0498095147e184c5c5887b11f20a54514862b0c8e18ec55c86d5172a1db44394b9585fa1bf45c8c90d1383280c4e04ab9947a2ae45358ac594d225f45384ab98a222a5c5558ab28a232e3c56285110bfe05da51fc5b3037223844718891112a262448782fd0eba2e7451f87750eda28ec5cd8a9d152e2be45594a9d92122a645cc8ab8947f1d745c8876f147a23f45358a7314da12d42fe87070a121b8426c48fd972a2a5c5538ab3155a10f4086827f0759144654e822d1589143e04a8093007600e4046808100fe00540098011006e003c00180010a1e144447e840b030e0b2c46d89e3120923f65d0888d1292121c47e838f123e2244470890d147d2e8646f890b147f06e429682fc91fb147c5d082fd121e225447181b90c5618fc3228649174a1bbc5d387d111fa28fc51a8a2f155710f441d48fd95562e8c47e4ba7974e28ee51a8b9914752e9e5cd8aab956a2aac55384c50bf604342d84ab592122ad454c897d8bfe25f25d2cb910fa228f447e8b95174729b45348a710bfa25f6116817691fb2a5c5558aa70ade17ec11686d08e2b01fc0408039170e0ecc1db80950126005400980110006000446188c5119221dc43d888311ae240c4b7897d11fa0a545c48513030e2e2c1f1840b00fe020401c8b8707660ee41458095012600540098011006e1c540dc88df11c6223444a8949121e121c17e8ba18eee1dc45cd8b8f159d2e7e1ac87e297232e445cb8b9a973b15d42cc4b9b94d229d45ccc359056d2e5e5ca8b8f15592e564848b8f156d242608685fd02e91c56513807f010200e45c383b3076e0eec1dc8097012a024c00a8011000214b431f86450c920bf4484890b113e22344fa8a19129227ac24387150afe16e45ca884b0f5a21ca5caca2710dd2e4e2fb8ac0972328e45178b8f84fe0ad25c6c3590fcd1c563ff871b0e2a1f5c43945138a2606041654b8b92de235c03f8001030e0b1428a4b89883a0e3c48f889111c224340dc82fd0a5a184c3a48514970f000c0008131052623245c2c9e311f92e0e401870c970307ac0ce4b7f82ae2df64938a1b11952dee0418515115e2de6503896e96ef07b4428459f9002167c3864b758cc216aa5b9c83910761e245824b718cda20ea5b7c65f0b552db613f8aac936b26dc4da4b6b8b02173a5b4c37902020e9a5b3c1010019273650189cc926322744984b6582f60fa25b1ca1b14312d861d283a702022bba5afc37307952d76370873296b70de45acc37700192d5e0f480c902912d562c085cc9257280c495499594062652492c89d12492d4e2c085ca96a305645a7c91d169b283c4664b4b964a248a5a4c0fb0b0a16aa5a3c00d0dca2d1638687090a7a130a5a1c22b01152d064fa87fe967f0d6410b8490967b020c02188ad140a228259dc113075522de03783109113020c44488b69673107c59bc26507212cd612782a496671d744194b31892a165a597c78f050a1c22596c35b00a20ada595c5750ffd2ca61b2883307262c9e57b8a10964b22644c64b2386ca0e4a590c311061a09241704a0d941e283258fc27f07512c762b486cc9637162c4034b19937a2c5e50d89c8962b251c589ca1b124d2c461ad82b901521fa2126c24d0dd92c3e0dc81b500c205fc0be8b0d800a020c43c8a07115d22ae0dc81b500ce05fc455887f800a21f643f887c96172484584c9ef13852c1e1b18392929b22744a64b058cae2c0e334851c9603283c4c34aff8ca6198c28e4afd800a145443e89ff12e12bee32f883695f310f441c4af79122247a57ac56906b61f9a443c0051112221a579c0a905652bc6507891c92330d3c3f1433d81060cf44568a0512310856112821501152bbe137827d00192bb615082b695d70e941d3827d15d303e40064ae7896a16a2572c3a5074e2b8e07c810904de0032570c3d314ed2b7e1e983d7145d) (ReplayFast.packedGroup 6 0x2b1c53b841d147e2e6c52bcab902ed28e601b8121001e004400b8013002a0234049809502f606ac51c4a55868a0a7415b45138a26061c17b8365121e0e5c44a892094732b3c4be8a77083a2b1c51c8a3f8c7628ee0dc88e11122247c4c483970ffa166251ccb9b02ee085c55d808b0e2a0d140068271057106ae0d58a5e91cf263c0dc8717913a239a0d5c1ab0e2e2b3a519c9ef121d0e3e1c789ea945f10f457249bf896a0bfc3864927868a022a486c3fb15c914b650789be87bf000c04a8093007201fc00a80130022000420e83991236247c44f8891124e238448681b905fa0bdc309852d0e921454289897310f6220c46288db026204cc0c3881307bd28b615c82b7048e0a2250cc26f07490f7e1b583df0779020621187750c8e020417e471796b61c5c50c826f15de2bac07c83fb144f05d406985d50bfe15cc288c597158e262431d851094332d6c15a82b907520e9407c83fb001a0a6c550835915aa2e4456941ab84fe2414384875d0356108c17e890f112a238c0dc86470c822ad20d5cb8f04fe0ae41928a1906be06ac56c8377087a0e9250cc3590f162a8a4eec793107126862c185aa923b142c2848535098d241640088030dca003407c80d28e37108432081b8876f0b341fb42ff90021b9438d85ac858f15d42cb40818372243c4f788e28007000c03f808100722e1c1d983b707720a2c09080950126023400a8013002200dc00782c705fe004c00a8093012a01fc0408039170e0ee41db83b30b720a2c01b890492171a542e64905856a1be452f42ff801e00dc0088013002a023401c8093012a0484145807f01022e1c1dc83b70766000c16382ff145a28d41a582b68c371084323883285ff00dc00880170026005404680390076024c090817b051601fc0408b870766003c04a83b9076e000c163861b072a247c4918891113223844c682ff1561240e26987349203158c28688fd898e0fbe29e87e885ff0ad415b888d14a609b417f833f0602003404583ef0e2a2a621f7c3ef0baa17fc2cd863b15350fbe0bb81750432031454d83ef0c762a2420381b8911b0d2c52f42cb940e235a163c2c70596105c24382f712920e3e507890a858f10741c782f7058e247a165c2cb147920be0808ba085970b2c53b450f887a0e9a165c2cb05690bb61bc80f9074d0b2e15b826f154206ae1a281ab00190b1e501890c835703e4045821702dd000e01c8a3d01020b2c176807f00722e1c1d983b70772048404a8093007600540098037001e06ac00185b9058e1d345358aa7021a09dc1f1cb5b07510b1e1638a5480070204287828b007600540098017006e003c00183e3072a248444a89c30df61bf43a482c9120621ec47c82950e760adc417834b069e2a7a417ca5306b229721f1c8fd058e0f8c1a582af04ee09b44188a6c87c729a44848a98858f293c4848a568357020416582ed0a1e01fc01c8b8707660edc14580150026005c01b8003105e0e5430d81ab0df61bf43a482c9120621ec47c8295056a1cec15b8a5f04ee0f8a0d5c2cb00fe020401c8b8707660ee404a80930026005c0018001137e270c44688951292262c243840103560b1c2cc89030aea21ec462813291fb2a5c5358a5510db0d2c13b82ae905f0204287807f00722e1c1db83bb002a004c00b80030002246c4908923113e225444c89f51386263437d86fd0e920b24480890310ee21ec4ee88c511f204cc14a857516561cec2cc882f0c8a1df2287c0030daa1b5c14a82c90a1e23e230dca5f0c361be613b8a768c370abc1a58aa08a23224447081b885db004c00a8093012a01fc0408039170e0ee41db83b305da16e4165828b006e14445168a390c3628d2288c013002a024c04a807f010200e45c383b9076e0ecc17685b905960a2c090803b006e003c28886f88b73104c2dc838f15e2252237cc6f9056a21b413d82711062295a38ac5fd0e2921b652d8ab704da20c62fe800d0e2b03ec0ba451185da0b2c03f808100722e1c1d983b707720a2c04a8093007600540098037072a2474491888d113225244c685b90a221be654b8aad14aa186e1a5827b055d16e620984868a2304840468013002e00dc2888acf04f6294c15b83450116085c0bb85d50bfe166c31d8a588a2300dc15a450f940e240a176c2cb051600dc17682b487c70d3c53a42ed85da29cc13d8a4e85db2e3c13b8a5a859701fc0408039170e0ecc1db83bb07720a2c090803b006e000c0008715026616cc28783e307f6108c20e8417081606ac176851310f623e414a87130a2216e41658a37145e28cc1ba8b6085971b54145817b012e025401d808100fe005400b80370006000454e873b0df226f44df889f111a27d44f587d70f560b2c482888311b6061c30c861b0ffd1d3653b871792122aea2dcca3d11fa2e62288c097012600ec01c808100fe00540098017006e2e744c289871316227c446889513ea26c44e185110daa1bf2288cb87076e0eec14585111479144e04080031206144c5c545118a2229ac4368a8b0b6b0dd41d24511824216d42888ac48b6b15d400180010bae1ad433c818711b6220c48282cb0db61d343ff43e382420a2c03f808100722e1c1dc83b70766000438a81330a1e0b8c1dd81a5012a024c01d80150026004401b800f000616d423b8487128e252444f888d13ea237c485891d0372)) (q (ReplayFast.packedGroup 6 0x2a845ad8079145e297c56c8647010206cc56788e104fe224415c8989068a144452b490d9562048452483870e9a2d6c48681b111c222444c4851102ee05d407c897d0432079c5638861131b214456d497d95de00340458297056914462ea85ff0b3618ec56343b780762ac40078037002e004c00a808d00760edc0d28ad10242144243dc4371075144653b81a510f62abc2fe8b9b0a22263444c892312fa120c55a497d87320e5c1e9836115650ede0018121012600ec04680150026005c0088037001e2ac45248a7712fa0fec2108413083a2b641db8a3f96e6297a4beca4903622384448891f149229dc54f817702ea25f41cb8363152d25f653b8a49157604741cb8a3f018a0d8c5638a870432022c14e83c6876f048455d8aa112fa2b1c31d8a3f03660fec203841d11c22a4452f8891131214440bb8175042e047404580c3018a0eda54bc58f152e28e45434b8b889220ea001c039000628f203fc0fd074d000e03f8003024200dc0078a4915cb04140b7821f04422a845638b5b15ca11245c4c86715b12e1e2ac86d096db19b45aac44310752ba62b185ff0da12b8e20883fd14a101fe001803b007200dc007807f147a2b460908ab114922a8410f897d02de2b1c07b800d15a22b541ac8aca95a3218c56c844309192b3642e8ada95970adc12382b8958b0a74045407f807601fc55848d79696165a03fc039147a000c090808d006e003c46b807f0bfa2abc524407f91ae000c090808d002a004c00b8037001e01fc55a4ab7859e0c2255aca4914ee2aec5578511131a2264491839506c20d8c559c3cb150d2abe0ba817701ee0844006808b052e2a9e1a382b695330d3c13d82b891af000c090803710f7292456a8869158e17fc110817683072d2c1cb407f800600e403f80150026005c0008a7715c204c4462887b11ae06140c186190c260d941fe8397124626dc55d898d0b312a2e13882b494771b8438349c98f321c224cec27307bd237e50788de800700e40018a3c921f1e4c41f49018f161c22461c62b106d227e1a787930fd108c636386d103ce08c2418c277069e0ae2289c53d0a7620da1efc4470749000e01d800315610e8e3c5883686071e6441b41ab8f7e213a001c0370022005c009801501260c0c0d58413153e003c001890f08ee0694090808d02ee20c4289823703ce0e8c51c83de874709b415a82b905360d3c1d18b5509b1144e00780370242000c4188011002e004c00a8093060606ac2098a9f02ee023410c808b15160a5c15a824b078e0f7e54383df14bd000e01b8011002e004c00a8093060606ac2098a9f024202340bb8513000609ec15a82b9064a022c10c8a991575000e2898121006e004400b8013002a024c18181ab08262a7c0ba8387001e069408e800b02ee000c01d8039011a01fc000891d09922a9c354821901160cfc15b8901053e13642d981331186231443b887b133a235c4b785eb152e024c03f80150026005c00880011476184c32281870a2a0d941cb891b1242248c44f8895113227244e1898d0b2e1fbc3fc8aaf0dfa1d7c3a3872915a12abe5668acb0f561ca2553c413153e05d41c381a5023a002c54c8a968a27004400b8013002a024c18181ab08262a7c01c807f00022a9c2898a5e954f0e1c00781a5024200dc0ba811d00162a5a54fc5ff17362a6651f8ac687bf0f4c1ef451387be0f4c2898a99026125764f1895c94d7115c2434a2789a6173a4dfcb250b2d243e2fe84b5137e09c400680fb121316142d6490596321c92325c21911c514462ea82c717250c0e0d5800302f6048401d8015002e00dc0078511060629ac5ad8277074a0ae4223834f15662194557430394ee09dc15a82b9069e2b54181864b11cf17fc471c869158d192e567890902ea247407c84c9001a0a6414d8a8715a6204436a873b0e4a2c6437d430396b624141d283030e110e8e1d1891c8a2300ec558800f006e004400b8013012604840bd81ab0a22297c20b8a770e9a2d6c57780f9144d144600780370022005c009808d0076024c090817b0356192c23b8095007201fc00a8001056a0c941af88e30dde297c53b874d082e02045ad890915b20ea41d280f908620034548829b03022b4c36a8b950eee1d9428a896f10f6231409985b30aea136448e85d50bfe1442471ca5f159e29dc3a68417120a1c243ae878b05fa2b644878647112a238c0dc464b95620ae415b824714be20c420b864b153e28b455385d50bfe2e4c56385750c76239c2cb4aad9312280c4704aa785722b8c0ba4a9f857209fc53b464b973629b43258174835700e40d58a3c953b27bc50941ab83562a8254dc4b50e192a2e136833f10db0a5c15943a38a1614242578570835700ec0d58ab080f30d2c436827708722d6c03c83a3049e2ba237ccb0b0df501e618383090a8a01e20d5c037035605ec04980150026005c008800f15161be254cca0711892a2e090834b057209b45458a9790622aea545c97d158e28fc00683fb080e2a441c183f28df300dc37c81aa94e7270c4f7898a94b3218c56c46f986961be415c41ab8356296252dc29d079d296601d8ab094730a641be83c68357297c0d58aa08a27235c20e8095012601fc00a8013002e00440008a3b0c26191428941ab806e04840078011002e004c00a808d012602540bd81ab14721bbc516834512fa) (ReplayFast.packedGroup 6 0x1d3e4ec874e91e3275c3a748ef93b61d3a36fc9bb0dbd15fe4bf857e91d7260c2bf48e9930215fa299c9790a6523064bd85328a2b25d428a4321922a0c8245fc917064109164798244917b23bc12248bb91e209120f0c8e903c122e647581e0817f230405f48b5917a02fa458c8bf017d027645c809c915b22ec04e4083916a020a44dc8ad0105225e45880828043226c010488f911e0082449c8930041222e44b80209103222c0104005910200125cbc80f172d2c3e2058b0e988b0f546224a5786f6295a663c5db198d1d361e9874c9857160c615404d8bfa0132187c789061d28be1bd8a2e94d70dac5354b8f80ae2e3a4cec37713392cd61948b3498bb0cac62e4ccb8aca022a664c4d30e61331e2ba812b0b7933162698c24916722cc041474b800a1d2c4624b798d1214545bc89a490f321e40024cc3808e0aba660c67710a925064a78940926f286c49b4013869a004a65fc6e504b132f63fd86f6968305141e549e18d2a158c2f986c686ab286c5a0434386aa0d0c04548d9859e0fc243ec185000a21f446c496f8a2a1ecc4b78a0713c132ee02581769973014463781790a8600a403e4cb7828e0f2a65ac61d10a12a7654e8392996715042a1830c995f0dec2198cae99630dec657c2d107e132b63dd884e99571ae43f24ca98a6e15043f24ca78f1e1c42652c253194709444034ca18f7e1f8a64fc083115a28144764c9d8f1e09ec3884943827e1a5c2e8447388e6250c04148b393c622ca64dc25b0565326631083f2992f109c2474c958f7e1f9a649c1f1091d19d60d28674992303cc61f4c8f80aa02c2646c7bb0f061f92645c13b0b991c2e13d86e10e15322624a80d50b31321e2ba8594990b009c3864c8387960f2409e8ac499030a741e44c7f8fce1fa42a08c7d8ea2147263dc02f023931e630f861d0b9531de29d85370a0531d602b817898e70d5c4934c71828205da637c0510161318663086fc98db1dfc635c6e30e1131a62ba85be9797013c5e54c678fe21fbc61f4c658dc23122631c3590921318624a850c98bf1b8437187ce98bb1d6416d4c5b85021c2262cc26d059e0c1a62bc2cf04b131561ad8055056d314e1b28409072d31462bd86790b75313e037821d03a521d65028875000925564ff8954989b04ac0ac4c4b80ae0ada452c9ff114931263df8730988f1e4441b4c4586c6039461d4c438696122a620c0a5004605ac02c4c3f87262d2c2ca4c3d8cda16bc2d885810c0d2a9620a8aa492ef25dc28a4c3b87262d3c0aa4c398bca03b461a4c3786ea10b41d54c3582ba30ce5a7839298630d941fe8392985f0d8c1e04c2d86ca115c4e14c2b8cae18a21e3c3c705520ea2614c3a9100a16b2613c5750bb212742cb8a730de9309602b850898471b6c36e8afc984318e42ca4b1587ae115c1b58487162a270a60fc7f50b2930761b18bce9837049c0918b0c98330d8c1ca4b2388122c8a60bc3d907312cae24e8b2a982b0e5454ec7fd0b292a5e4198a970b29270e0958813077d0d46265872486830d441a0808a91a72a744e148cf9406233a44ec89d11a522be457808298272d3c0ae4c1196160e5a607c0c303450c8e19182dc981b14e429b883e981709fc1d24c0984b60ea24b8c9710a292d363b28afc930f2d344c34b2b8daa1bd24fac6d50aea203c2cb8b2b130a286c4fa4c078282173a356c6ad02ad301624e87410dfd300e2f2820b02ad2f6e0648bda980303cc5ffc63b17e92ff63b686f697f71bec3fc859697eb178c5fa4bf98cee1ad25fbc49d058d2fd624e859a97e709ec3844bf182420f2a5f7c14507992fb6076859697d7112c41f4be984ca2abc37a4be782820f2a5f2c3590fd12f8e0b282ae97c31e7441f4bdf85320f224b9c9a311071454441897297bb0ca412782e097b707a40d148d1936e23425ecc6e3123f2bfc41b489589721c32448c91f1242224444a8a11138620cc3f986f6861f10d4168830e97531b845d44bd7977e0a0415a87090e1a14f401384c2968708645a14bd582820f325e1c65717852f4e07683989323286c4c84bd186f60fca5e7c41f07212f361148357092116d621285b488eb020c23a89439166278c4a14bcb85020ad25e4c1e7178f02ac0454bc5897616a25e1c5830b5d2f063708a9a977f0a0425f870c977b1a544264bbb8d2e04fc2e64bb98d1e1b1a5dbc7c5109d2ed63dd8bb38f021f825d8c7b90dce1cc25d7c68f0b0e172a5d6c13d01152eae2c185a8975309c43844ba7868e022a5d2c77f17471b8c3834b9d821616b2026c04d096e14221aec35d0692022a4b6c0ab064e022a43bc87712da14525ccc36507fa0e425cbc3bf077a04b4148828f16191d2e50388788477134c51388010e6908d611a808504751d1e3a3874b0de92e462ba85bc95cb13b404b84e895a303b42f383930ffa165a55ac28b05422b4c36a88090e412ace41183e6955f2c2c1c84a9f8f860d1c3f34a9794222626501898894d7203423683be94af28bc045818b07e528be16683f092fb0d6415c490d896a1c1a01cc4d30ba5000e01c800314792396372870891c325bc28a4899913223923a6c3fd14d5144634a8850876f09b415741b38cda16042d5408186f60f2a03cc1e307e5004e19f808a8007000c0908095012600ec04680150026005c0088037001e0edc5728121121a2ac452483870e9a))) (q (q (ReplayFast.packedGroup 6 0x16fc3fe87f9078235dc3924df79022266c4cb893112ea0f043fd87249beb0f046f9c7fd0b7d37c6408812b099631a26f7c0d710fd258e37a896309d137b637086e5054937ae0f6814e9bd325d44c54d598cee35626f3c3d901ca07fc6098c169bcb079c4284d5386e6354a6f1c46508ce2dea6f0c4b50e21377e011802f05693776013803305690b8613c807506220c1c3aa82e09bb718ac2d44dd98e7e132c2774dd7821a30a26eac4950de9374e6cd85c09ba31b9438687090f2e130a6e7c0d50b592dfe5bf8980914f173c2e581ed018205221efc27707bd019644d88a700c937360bc80c1029d17262e487349b9715d42dd4dc98b0216a26e3c7f90e3d371637388069b87195c2d54557896e2e722a6c5570a9937063fc86fc9b7f2c5c38f4dbd8fd21f8419387ce9867144c01984c2823f30cc0ab411b8236001c08f49279b7a12341098927091536f61118357092536ee1e08b7d02b136e631d8db78aea16542dd8db59602264a6d9c97b124536c607689ec9b5f1bd46d6ca730b2536ae13283989b5307fc2ca8987930e055a6d3c355123536962de8ce702ad368e21e8c0a9b430ddc5ef4d9f8402055a6cec78b1071366e4bd89d09ab335644264d95875230a41bc83771b29366637087349b2f17f42d64d95897e00326c9c915142130862f28c209b2310542018a6694af100c52b4c2186c603b41ea8c2116960e4a6c7c20b07b230e26c6c32d109d093e194824e9b1703a46be815d119a2bc45808395003e2fb26c4c269072935f600a80171af923661c088d89b0f0e0c0c783f29a97270c6a58944849f093c16d4ba786b62e9a6c2c03d1619360e209846313d936061b18463077d35fe13b8375085a0e92568caf116022b426bec8d7072935ee0f281489af3158c2864bbb900a2eea6bbc975125935d62d48d738b5635c601884c49adf19742af86d09adb032c0a74ccb8d961b4434c8cca9ad7194434886ca9ad30dcc1e64d678af615f457e46858b7e17042be887f0d0935960a08b6a9ac70df46b0c37f00191a164b88685112d357e4a988a29abb12d43868d5b900216b2693c7c7109d295e1fd84150832106c5338a51148a349c141827314ad35663d4871e9aaf0d4c21f848e9aab0d4c21c84929aa710ec1d34d518dea1fe42c94d4f8dca2cba3a4c3e707d21d240c288dd12ed353621c848c9a9725ec4974d4994ae29026a3c1450b12289a163c5db058d35161b983a89a87176c6434d4182fa07cc0da4d3f8bca308269ec46b08d2225a69dc58b06f2201a69cca111312166a69bca111312164a69ac6e1165d34ce2bc85969a6300bc0064317862e25ba697c6d70de9346e1b581271a3534b63fc87249a571eec4264d2992e21b6443f4d27874a0eb41bc83771a1d25ce201840914d119364b9864c9a4b0de40064d23807e0572690c9910b7d347e10488969a3b1b943874d1b88d60efa68cc3730791345e2af86cc9a2b1e5c28e4d138ac61b32688c3651999343e087800c9a1b268c3274d0b86e60e9a4ccc97710ee221c4a8836f133212aa684c5290b35268e2ca85270b2d193e44189a30c9d341e0fc81dd02ad34162bb860d0b29340e0768c308e9715d42bc874b0269327e64f820e9a030a0c1d64cf1893a33c41cb462d8aee18b42ca4cff80b602c267ec4b10e0d01ce0398b2099f7202c5604cf98cee16f267bc17f07d933d617e82f900ca0b14679c877114d303e0e98c0f039d33c64918b2517d9339667285ce92c714b44b14cef938e1bea676c12102b133ae3a887ca99d303040a54ce79322232a672c1470d4a172a671c5e501ce18ec2ca4ce1819a201a66fc3730749337624e86fa8d5b04ac2ba85e51236248c4c888d1164a1ab266dc6d50e491ab64a286ad0b293366220890e8d03278c1ca467b8cf61a045bd4cd785821b7445e48b58af2048c45a4cd594ba334e3c8851c99a30b041f34ccf821e03f40064ccd81da0e4a663c76d1809295e006807f86f201fa50dc12114d515362a68b7a941f17342c3851c94130b1457e4a078f3a1472502c67710a1280e15e8b0c940305645be8a6a93ff127c2cd49fd925e25ec2df48ad8ea21f322a9c05f0aa622b24fdc80d077927e63e2873093ef15a436849ef8ad21fa245bc433116d27b61b189810726278e578892893b71b8c40349d986f60fe24ebc383070200324e7c36706d221fa4ddc5410a7a16ba0ccc19907e526de02380b093571b5c1aa49998db20d524c1c8050b5d26061b183be92ff0d8c1de4199833200324acc43314ad25164098cc691bb251446e451593561452041c9ab010500164f1800492af278c4ab46df93fe1b7a2bfc9ff0afd23ee4ff88fa91eb27fc47a48c793fe231a470ca0711c121e6503887892a7281c4a948a9940e22a244dca05113523de50288f691ab281446a494f940a2562122c94f048902fe4a780be8043253c0104913929e244a48aca03122922c650188b0911f280c447496594062592479ca0f11e522ee50788ba9273283c49c48b9936e22e2456c9b71159222e4db888a92f726dc4cc4969936e25a2460c9ef118122fe4f788be813b27bc04e489393de224a4bcc9ef13d925d64f789ce92cf27bc4b348f1943623c2190ca1b064122f650d88bc916b286c45a4829941220a240aca0110291ffe4fd87fe922f27f43ff491593f21ffa479c9f70ffd) (ReplayFast.packedGroup 6 0xd8c1e98aaf9d6e09945574f3586c60f4c1c84f3383b6055a5a7cb4f02ad21d643a88a09e6303b451e4f2f8866236262bc29b18ad0c3618683070eba096c37b4f2d959e2b543b48ad89e570d8c4e14f299072150441d49fb88da27ea793c375074d3c9607789ce9e472d3c1cc4f2181da165278fc66710753c763f385390fc53c6e3bf87bb0fc93c660c981ce9e2f18e42cd4f1586b2123a789c781107d3c4603a83109d4f1dd47534c1596023052629c81d18a62c9c4194f0f83260fca645c58919153c3645988c902693c2e34a85f50d952df65be83be98af0e04374826d18ad36064068d808f071e543c1851c9e1318ec07985750bae30fa77ec1930c513bbe40087069b63356c3834da98cae20da6c1c0e71b51340e1ea8db096df0f4c6c1436d87b2340a06dc0db06d91e9e2c08b6e8f3f1e7c28c87a69d7b203c77e4e998bc23a625bfc3d516fd35f607a8d7c9b0720346c1468187aa1a026f8c3d31ddd371e4078dc69bcf200475e4dd180123742170c00905c12f5e2098de68aa708142a94bcb97962f5a5a8c3d516a1335e2ec8df0916b0dbc66b436d86da22d2766c34d1d992cae39e8b2a878720341e14f078dc21c2267ec6e119f93c163c68cfc99ab281c66a4f038f1628ea5ddc5f51775281e3c48a0693f31b9c4fc4f018866074c0e68075031e003277fc5ff1af11a061b180ed0d020f026d4c6471b5137a636a85750996176424e87251bd2165a77ec5d9099615d436a873d093a1bec4de89c5132225a459285bf09da165c090803701aa05d277dc2b9064a0a9277cc10904fa0ea277bc9bd0df53bd670e814e9de70b441fb4eef87fa3bba778c4b50b593bbe22b89ec9ddb1e2441c4d9f8256177c6cf4eeb8aa21cfc2744ee9810a01440a781769dcf128413486fa823f178408f4e7180fe2864738800c9dcb14d42b74ee3957616045604ee18daa1cf437b4d658baa17a42ee85e3147a2b046b28aba83330e0c005800703313b7e39f84cb1b8f264458b8dc70b7d3b761fd841f091322342444d61979635841e44edb8542366276cced71ca63b0c006880311293b5e1ab8e4c99870d5c6614ed582220032769c0ed1da312742cb4ecf86f60f22766c27919853b2e74582b104da0032481c2a11206200c70c4ec9896a2e8a763c78510713b1640283c50ba5295652a829d068a3b1401282b09d8b021c02c8a549d8732dc0454ec1814e016415a4ebf86f6320275ec5a90b5600c4060800c9d77110c337883e9d7320142e54eb784ca1db472e49278886249a621c44118853ad61ab804705713ace53b83d5150d3ac600480231bbe00c415c870d064a1b841524eaf8dd20a6c39948db8666236a66dc73d19b53ab616288f09d5716240a285d299bb1cf436a8cdc86a31cf436a83509707008c0138b83075129fe1d98724946b12642508afc946329fc5188a349d531274265873d0daa258a753c49d1aa122ee1b586d510220a3c160825f0e4a22ec4e54ea58b7e3a8e4bd89169d431eac162874e9d3f15d432380e7152d3a764bd89c49d371db41328c111cb93a6640884cb0256374c38f4e9786fe052a74ac25f15f935464198a11131227046a84e93883e09941cb4c4998921efc26a85c510993a462c28aef100a0ea2747c66b0cb2147225ec4bd00693a362d685ab0a761312604c6fb01aa3022745c2b1004a0ada744c757100d3a1e1a680471d0b09e415c4bdf86fa2f7a696cd2d0b7d3a0e26584e89d03207454b4e7f8eb20fe273ec04f0972141a73dc2a1079939e612e887e9c9303247244e7783ca124273ac04f1ce70a0415c4a1986ee2862738c10f1cd939be1ba843107e539b613e83ac9cd709fc4804e698c5620ea733cc5d13b1399629e84c696cf2d9c2d54e63935e26445c84ce38306338a730c29d0425397e3e1884e9cbb1b5439d86f695bf1d743f44a3195be28c272acb011a85394e1bf8e529ca311141d64a7f9ca2395453f4e5187b23942729ce530115396e0458de5092139663a887ce87870dac23683c29caf1b5439d87209cab29a41ea8a349ca7050c1e54e5195be2992727c0570571393602a82b891b722cc46d8b7b030a20941f44077820601dc0e54e4b886210f4548845d154139260f4814a9c8f03a401e815c96df17b45b74e458d22214265eccbd072d390e01384c69c83191c6a14e3f90ce21a456b40a78562029c15a4a3781e6039451b4bef86fe2fba71ec2811c7709c40064d758b0217b432f8d749a2b1e1468a4bc783c62f1a71cc7911c6f1e0428e4e3588160fa22c5c58b018618a2437c5f910dd38ce2228b3a9c63165c3fc86f49c5f0a2c1574d298dae34a2716c357068a022c715c13d079d38a609c87149c4f0504712c5f116d5388e43a8951095138863e4884e9c3f04f40bb4e1d82f207940ba4e1b85420adc0bc817503ca2e9a70cc2a10791385e02b850a9c2b098443f42138446084a709c7b90dce3322708c3590561383e3dc86e70e65383609b816e8427084c0454bf38dc21e3c5f94e0b8f0220e2704c84f091a122c6f2896c9c0f005c2564e05831a18a2701c0550a0d380614582b49bff177c0ad4dfd83e212425a8c5db02560d8c0768b51199937ee4d2868a829307b40a44b758cc22dd411385a90da2044429a84c49bf32c4c58b83c10e4a048426485ce9bef127c2cb4d77902204ac2f084cb1bee)) (q (ReplayFast.packedGroup 6 0x1c3a7e6cac1101e2b4a7e3c2a11edb3a2c6b149f99f8606cc7db8ac713f206ac650cad917fb218c56a49f982a21fc45b68a4901ca3db44fc8ab11f8e2b3c51f839312422c245fe8ad506b21efc650884d1f971a6c71c4bfd8fda1d0442787c51f4a110452f826517f928fe5b68a4907f6107451f4fc98f12297a7e3cbb71f5e3f1628e8fbd8d3621427b6c58105423db45db8fbd10a20f3c34d85c70a3a19a46b84fc39f6e3f060a88ac110262a1c15083c9079e0dfc5bb814a89eb16ac27a85ae9dfb2c2c37e4cff8a4e13a21e8c37b07a106ce5508ac710ce06ca61ec6a10b992fa67d8870c83672a842c78fb702a21fb43f88ad91f762b4c408880f150e2b047718efd11c62b547cb81b31562135c7e08acf0e7a33fc06a80e514923d8461e8f83106e125452f875d17d133fe5638ad91f6e3eec569880f1582163c5508ee31dfa238c56a8f9703662ac42f484d706b6082c0a887f1072630d4491803711a222644da81570242174c33b869b1c7220dc3158f610cda1ad40dc82350a8e33fa7e0cf9706b61e2c7558faf1b521f8c38387570a3906ce1ad87ed0fe23ddc2f780550ace2b3c0d987e90a1a227c1c9875d092a297c490826516121bf2755c4bf0976358c40389db0dca1474006869b1d553eee7db8fbb1f7f06ac56a4efd95b20fec209841107fa29247b08a5f152220f43ce87890a3a1a6c77e49f98b0217bc26985cb114e27e434d8b030b553ef63708bbf1ac6201a7b6c5810bde134c6a385cb13f21a6c5818f6c9f772b1c7dcc86915413ede2ac8ada9f6b197428e4b878cba17e45c34fb38a8e1f927d8c4bb0a393ebe3348797106d3eb641d8fab888629227d4c6e5100d1e6e25d879b0e213e9e3dd851c9f4b20ec79486570a392ef63df8bbc9f471a542c085ed0cbe1e9c2e68f8110761b2c06081c1022d3e865608ee30d2a17b42e54f9f8ca614727cec43715213e6e25b85b09f330dec4034f778b0217bc25a8f771f3216b4334865715a6147468a88110dc6276c543870f06fa0dfc6984f998dc2243468a85830cae2b9a7cbc851109e1a847cac7c301152b2671f8ac89f2708546654f9196962af27c7c0cf0c513e363ae88369f171efc3994abd8bce3b4a541cabd15053e2627386f6957b20447c44a839506204c55e4f89901e2a027c1c44b16e105260a485ca9ee316047bb4aa383b611d24b9ca9107fa25cc551455d8cb61e2428e4049809212cc2ae850c954b2a9456e4ecb99321472523ca47080e2a42672c85715a9300e71e82b097df216456c4b7581da0f6460145c990c22b1a2acc80d150e202456982a110162b040a887ef0fe2172456c8ce50ab22ac45f78bcb159e3dac5ba80ed0bce3b4c4c78925199a3a4c1ec8a5f15420d2c7654b75901a2a1c4048ad30542172456c815110162b04672855917de2f2c1c38abb1dc617b47b88aa110ae2dd456a83591d16045c7464f718b9230c27b5c4091d9e2a42672c5c915b221645634c3190b62b622e4c80d150e202456982a110162b040a887ef0fe217240768ce50ab22ac42f38bef17962b3c769898f124a30c45508ecf15223dac1cb826514be11047b84f6b87f61014678cf7114bd30c63f785c910122b4c4058ac1101a2a1c67285591562179c0a882a117de2f2c5678ed3131e249407687f107b233346188a9107f610442098a5f1492199c41e87890f3a14743478f728ab30a842f98d4709a62ebc39a86e70dd214742ac800c99cb1724076880d150e202456982a110162b040a887ef0fe22b1c2f28bef1f162b547c48a9110c22a841ac89031d960ac45588bcb14be096c567840519e117264068a8710122b4c150880b15822aec77185c90bda197c7c08bef1ed517264208809101a202c4158abb19ca136c5438ad3158205441c38ac71f06218455085c91f162b522e4c2a117de0d645e582b11d963a2c144837d0dd217227c5c85d158d3e264068a8710123e1e56982a11d9d3e1621b8b709f072b1c4208809101a202c4158abb19ca136c7718a8715a60a845608151070e2fbc430885d15422b541ac8bcb15da3a2c02c8e8d014a045c22184929f0316a401885aa9eff218455041b381aa03940d98a489ae316a42d585131ae13df658486f497971b8471e8bcb1d813dee05480af056d3de630e851c9edb16ac2d480311ed5339656c858f1dc62a1c5608ad3156217bc672865f1eda16a27bbc5ef15cd3dd63f88421040230d27b9c5871df917262e483cc9ee320ec33186531dda14722acc4b30ab2140a7b7c75d1e8e2a427b6c7a70062351c7b5c00d06fa1ba44034f69897200326f3c5e7156133965698ac1150e3b8c55d8ab109a6379c5a98ce50c3a201c7b3c5a90b563d960188d629ec712d42d84f61957629243368ad89bcf1ba440084d30bde289c5a98ce50c3a379a7afc3731b453d7637688069eb710ac41c4f4f88923d3a775c4cb1dd53d661bd8be69eaf17542c948bd84fa22f27aac0d901d2221a681c12b1a053d4e02c82ae9ea3132c2dd4f259e4a0e627a7c1051a153d362c2800c917b04241d646d98db222f27a5c2ad02f13d2609c83cc9e8f199c21b883e986f09dc61b4f4588620e9a788c2791e213d0e13b83ac93f70dac4fd4f418be22d4a6a9c1131aa5241636a84cb120a2caa79fc27f1c213cf60ff8b149e7724e44944f398cde196c28e4f378822) (q (ReplayFast.packedGroup 6 0x504641808b100a30f23f5c7eb02351fb612d82b88fd7012451e814100ae05dc05581750532205402b802f0571046e0248a3d1f9a046c56c8eab027a35840288e611f5d046e4df8ac7009228f47e68e9705422b043f6811b1d5604f409c8d61011a014411583b71cc2297c56a8339199617ec2ff816315762ac426a8d991eea2b3c3a0876d093a309c5ca80f300b61fac5244ccb809228f47e68eab027a35840288e6115aa0a8409c83b714be08ac0438e97070e1fc40bc80d5072e24845848ccb156213546cc8f75159e33cc6638aba9997332c6ef86670cbe0472755c5591f9926fe0248a3d1f9a3a5c4df8b889d2f0a841e7825b054204f40538d6094ab099456749bf809228f47e6811b137e295409e816910d22b54730cba715d929567e682a1079a200c39987bf0e4526fe7e682a1009228f43f687f1079e04f46b089bf00a22ac426a8d991eea2b3c7d68cf31576127437d89c7138a249459283971802035452a8a4899e72c146b88805079126fe0248a3d1f9a0a841e7813d1ac204e456087ef0fe2015c15b8f7b015614340bc849501aa33cc1cb8abb1246175c4df4cf3854233ca3f5c7eb0fe2069479c81cb03a605ec21b8a9117b6182c730839701ea038474b83e907da116422d82c116193a5e3f6893b127a270451986fd094633d2730c7ed0fd61fc448d8921126e28cc58483e905fa1bf422c845b0a5600640324d618542320c04588031a7f1f2439943b79d9a0d341db800c99e72f7c1e4800d100a377c25b85ac996302bc3f1411b882629241fd841107fa046c52f8a9119623ce208dc41107fa046c52f8a91020603dc62b800c82370fec20883fd14be046c5484ce385461cd2545c2991515330e14080690069313e4ed8fb096071ea46604045808a05e2029c05314ab08740bc494f8956133c4a78950947f28fc56d880d150d28fe0248adb147a20244058ad312bb2b044acc2a102820f3a2aec5f5158d156615083ce89a324dc5594233882610440d9c83b1e5220e4526855d14c5046e62789588093156456d84d11f9a14440d983871d66156456d83d915423b5c5ef84d11f9a205400781510fde1fac563811b159e012455d80ed0bca257456c86391a7e2a5c4c78f2d0ee61d8c3ba871706b2124452f848b03e2379421f8427149208cc548871b036a0234033818119e525760d98049157603b408d8acf158e156456d83d915423b5c3f787f11c12310c2218a5f14920994671404983660f64550838709a23acc2ac8adb1f9a2b4c563811b147e25740248ab119420d642488acf0e7a2b645ef88150fe2397c7cb8213149203943208eb504b609e41cb8a5f0eea2242024c5ef17be2054428884f0d3632847cb87bb009214724aec1b3070e3acc2ac8adb07b22a8451f811b159e13445698fcd0fe23824621844310a2213c52f8a490d360994072839712422c24581411b83662b1c1c38eb30ab22b6c1ec8aa117be13447e6881502a21fbc3f5828112ba2ac42f48cc3157603b408d8ad91cc218e454b88630eba2b541ac84911622379452a808a82372f7c40a82811c12110c428811b0d361a8468a8c73106e1244338853b046601b40238034998713440d983871d660f64550855915b63f346618ad917be20541408d6115aa3ad47cb4d6190c62b1a661cfcd1f7a3aaa51fce61147e2b624aecbdf102a0a046b0829d1db120566b18b41001913462ac8adb02a2134474b8ac689a306cc0a883871d66156456d83d915422f2c56782a1079206ac56a8d63100a0f3c38983d50fda3f0c2d98903028e20545588c7312ba17a42a8874109a221447108e5b0b8e3b346618a5f005e00cc3b685ad12c6127455d4bcb85420f241bf8bdf1ac22f2a0d9c1b30ab22b6c7e08fce9d2f14445608813150e0a8442883cf07921a6474b4fc18366156456d85111f813f4e1a78a5e9fa3391428e4fcf8a223f327e5c51115813efe4328ad89f771efc39b4fb790ca2ef456a4faf90ca2b5276ac0ff1da93eb63a087370f7e2b527bac7c50dce1ce2633c41515b125ce1c38972948f291c45bc41307fa29120d9c1b31f6e2b1c55d80ed0bca22dc5508ed718cd3b764938a48916f2b1c0d98abb0fe23edc76e8ad310222a1c43388b7199a248c4688b7502423f340a88f7509ae18242e78f77900a0f2a7bac86715b221a456a8f9706b6159c4288fcb0fd122de56c83fb082610441fe8a4914be2a441bd8cb11e5e25646c383f3069a00340c982790a3a1e7445b4edd83662aec0768ac70bca3eec76e8c6798ce18ac31c863b1f5a2b6276ecfb71f763b5e1fd8e0893f32a844348fbe8e4721a456a44df8f0a1c3a0d9c9f91f9a06cc7db8ac715a63ddc56c8edd159e3b5c558873d19420d644088a87092207c42f48e610fda1fc44278f9710a21ea41118677149203943208f750726246c4918b1711a226d40ab86b50242137c1e7828b0e453b5e2f78ca106b23e5c245884f00aa159c3f48ed70f76143418284af0f493b760d989f91f6e3f3476e83591f2e12444278851015a1fa43dd869b1ed71e3428e4edd958e3edc0d989f91eee3282730c4211dba3dac7308a489eef2b4c7e687f116da28fc621884f10a2292452f869b01ca0e4c4908b091d562b3c581ceb715aa38e43dd8b03106d3aae5698811150e3f342c08faf1eee345428e84d70dc6276c7558d630502) (ReplayFast.packedGroup 6 0xcbc3f1878105bd332e5a1817902e6014409b808a977740c42188a9120fa0c8c1d48b5b1776012c6654323a062111c21880f91fbe0e74835829b04b20ac47078322a0fb136c81884d5158213441d4880316b641f439a44d18bb23f7c37484d09c1b2bd439b829f05522d0c706808aa0ff012c5ad507d80960a7c5a1817889a30fec06a8fdf073a2fdc14d825909a2261283dc34715de0ac277dcefb1bb93bfe02b85ff0ac61dec77f84d920f609f473284c70a3236f283dc0570bfe0ad415c8325174e2d0c83cc13f02ed289624e86d5144a28744a0852d15660bae59582eb0df541062ba85d9208141de2ea85f5158215d4820507580a205e2730ce6119c6012c006507395a6136c39e873f159e2b54838c78b20de2f6462d84c30a32157c6de506f8f162f6438343898bb212741c4506d8282301c1e78a390b12003414e8b4319750e2675e838d071227d2835c6e91df20032793c27f1e4d41a632284a30b25419e4118a910862419641d88390ca638e2831c37317cd2bae223899d15d5403e1b98ab115aa17fc02b900f15de403415c501184fe0ea47ef86e52021418613b8e50a0bf15d42ec8f50a0bb1e2c5ec89009bd31cf46f440c381860fe2124cfdf04920fc26cdc5d9099631a46cd87269fff008c0188d7889a30aec26848e584ea2392687cd0f14953c9e1ba8ffe9a9300b42614ccf999e2922659ca5f1966292252bc3fb0832106c7938a57074a00bc6bf8a191a91416e3c787e899673cbc6674b219966150c654832b1641339e6348ce702b134366868c1ea0b335fc16d5057802201927a2c3731e8a030c69843df86e60f7a82ac83b1dda3ce21d5caef07553dce32d8f72a0a70a2c828c0370565413e2ea8e4695c70e8c5718f0285a31e2416883089e33196c78c504d8946166a825c66f17c130565788c14a09315d41aa4ed38ffa0d9c1b48ed310f2228c021502386d2408a823c25b120139460828e50a08b042c17f50438df23cd2820c4cb0e7a1b544798ea5139629fa81fc37901f20ea226fc6e309bd370e2c18dc291d7221c475503d9d2216aa793c3fb1e4e295a81dc28b07853f661d4827f1fb135ce6b98dc8a07305d409083c2a06f1b847354d89856e0ad45d383a11c3908fe11f829491af03d425388d71b1140d607a84a71b1240ce5a5859aa04703848114d8981ea36220b6c16d00960f8a818ca19205f3f7c7f7c3ad074e0de45774fe184fe24046e888031fdd34ce2248c9b820a01fc57783ac92df038469947b38662326a2a7c4371fc115362a687b312de279c2a788889ac335843f1502d94c2100c528502b8cae3ec2814c4b90e21409e2ba857902654096225890e9a0304246804b1b87062c6a779c383031e3bcc28e50238af230fa187c075061d2ade1398ab6a04324740198508a03f09d4143800ca03b03cc583501b805a13127a2c3751e893f860c98fe09efb262c3f98f7ca0333a3401985aca02f09e400650158bae2aea809c73d1561404613f83a902122d12807c0f9027205d2806cf77174d1c5638a9006a017015c25a85089ed32e9c15b4a8b959e14245458f68a013316c2618706a00f042c0064fe786ca3f9a802c6e30eb5374e1a885dd0996374a801c5670a154006313858c9fc710047f14fff88620e9205ac57d016a16fa7fec26d00260aba7fdc34d011536e60798db89ff310041fe8a429fef012c7f4833f04f23fd614e82ae9fe73dfc5634ff190f223e41494fef9fbe0ea27f6ce4b15b13fa602581031fd13fae028821d02dd3fa60b787ef84221fba562cac5079d36b636a849d1b5a1bea7f3cda717312a765788b0115393f9646481309fc7291c5334fe18cb607326b4c2a11ad204e41b98aef0751321e31d80f3190d3c960fa8203112d3646792839095c714ec7f04a7995c6299c1ff8a4e92e736444b98a789fc33c0c3c584c300663c1a7efc0f9021200327eecac71542218456d4fdb8e6a200c1e44fd9875209f47464fd785423462698ca19074e34c41d24ce38dd2338a7eac0250066141a7e7c101022a003267dccfb15b53f0e2768ae500813f06018870c973b01c40e9480b8a8e13a208dc4bf17390126024811b147a202c7e68ad31012204456d8a8702820f3c4288d8d0d422f340454fb78ace32527bbc13d0795388678e851c9017046c0248a3d1016388455c8f769f5b03cc5244f779eee202c54388131582046c24888510d4231ca7bbc11b009228f42488f0b8ab204f4639480b809228f44058ada9daf012c0bc495d806e03540b7480b901a2a1c405895c957308a455c4ecd8142072a51fc5ad13f3009c746411b82362a1c4098ac110222b4c5508049147a28fc4fc8ac71d9a3edc56c4ecd8d2a21343e287c916862bfc78547838f06297a755c78d0efe147274bc69b109927e651f811b150e20444fc8ad29ac302bc2b64cf39e7229224e4c27b139125660b98179027e014404547ef843a022a3f5c4351071046e51f8049147a2a8408d8141079e1fbc3f547f190ce2b1a3f7c299053a012451e811b12b205040408a910baa17c42fb85f51576135c56387ef1906022c3508ec48fdf0ff40248a3d0fde1fc40428051187a2924079863b0b2a2c94491839710d2096c56a8ccb974e0ae261ec21d02de26fe08180f7001908ae1158ac68fd7012451e811b053a26fc0a089590fd6135c7bb8c06937f))))) (q (q (q (ReplayFast.packedGroup 6 0x80c79284a504ce21fa604c6d5066e0ba44598b2b119226f48138354972b1c4c42d8ad910be2b542e488410b1e0dcc831900f07862b048398acf0bb2132c36a849d108e2c042968c091955211e4e589930e3e211c6e544a58daa2acc1f482bd05820b140bf8181034e22bc43c8b7b094a1ddc5ca4cb38ee61bd2124c46308ba2a4453b8a3d150e0924618425784ae1bb261bca5f196630da5bec3d716fa291203fc44900fe34c278cc45d15223c6473740d181a24002512c36b104628944fd4f4f81e6104c5834f45947a40c453b4ea1886e10d4520402181c600826d6c73d1b59208620c88209b7301246dc4905901e24123b0c7611d41321e2eb8c869b0311dc6c042eb8e7a0baa40fc817103d21161508844804312840104f3d80923f9a410c41b1041366e4078d9a9e3310c47a24f01811e415a6dcc5d71b71374e4078dd2920b1cf44824edf901e3b7a77bcf2f1e013a864128ea09d630a047584b7f80922dfa4f6c04913d93bce22590549987011c6614cc58bee3312681c8131a0539862008f3c9be301246f84de9901e37a2340c0490d01314e2048c5283130dfc0c44e4d8896412a70dc4371e310b4621a82d09c1b1b843864dbf901e417a2abc5fd0aad362602a900286a3203c1a84d81834a3f8a55bc42d156d35a62198ef29a670f4c6c04981809226024bfc04912fd250e2fa89429a4310f450c4d1f88723d0a687c53f2035341e37089c89a0b0144157436981c20da41c943a5828e022a124c37b1c96342c12483a4948b07fc073815692e7341c6828b7a904311dc2018973205a4184522481f903e2084686c7f51a191fae3c987ea97ef17645838b4b17ed261e2f381ff01ce261c5fb4cef8ea61bb2476c18511aa23b2665c363199932ae2ec8bf697c3198c5f04beb8cce2faa5ddc66710f52e1648d85750bb63482525c1f91a3d03f652580fd1a1d2ad63418132944b0f9c49ac24105290bd62e4816107b20f5c53b8a8706e630c417a8ab10906205670c856306e6210440a83a90792211614e82a7123d205683284490b1e0dcc0a88815108a0462499c513098d247e3f387e90f021f3a40ac0311029211606083ca902b158c0278fff0a0e17cc26c448390be2b5217ac16107b229dc1eb8a87186220ac2e4885f15aa419c1e19065159e0fec7f684490862292454881ff1fae039c24e85e707be297c420858f15a641cc36a802105ea3462010c06104ce00f40108cee85eb127414584830daa20544c2898f13162c5c38b8b09156a2cac37d87b10eee0bd40dc81b10c6605fc57e4815893a0a2c241859b0b2e191431987fd0af20bac44389cb12ee1ec455a44838daa097c45a8ef6865f008c15742df974e0a4c14e82b08313050c0c480d285272e9c726808a82d32f7c40a41618b92217c51e8ad505262a1c570903102c205a455885ff00ae0cbc6c441698526217c56a81610b92216c56c8a8715c20f0c5678a3d206210c4548836b088e419c23e848309b621140b48bbb04de0b7c5774169950e2b84818843115220dac2fa8ac109aa15d448f8aef0736383449981690e6a1b4c400891501a624ec5b2416982d204dc7b449338f822d0c154872d19c205ba48fc3a902da200c15c87310f721f6c48f4845950e2b8481883a1064505862e4885b15b2217c56a8293150e2b841e18a3d1082163c0b08eff15610f0e13f905c82c305845698293150e216c56c8ae1147a40c42188a9106d6111c52f8d330b92217c56a906708fa120c420858f09b641cc26b8fe1159e410483b8ac112862e9c175892907862114577839b0b12322c09d868f033e034a422c3a920fe0aba1e1c28b078604840ba804b05520f8a175c49d0daa24e429682eb07cd05865698293150e216c56c8ae1147a40c42188a9106d6111c52f88411a66172442f8ad520ce11f4241858f01f23f7c1d0905d159e3bfc55884d720e6410483b8a2502c22b021c5ce390a3a0686331883682c32ebc71c81a107160d1c14b82af02c2174433b884b108720dc3d48caa87172d0c1c5813f0d2e07ba1c5cb43174e022c2b48cb90da10a4e42f8ad5147a1724149838b0ffe17fc02b8e1a8fff0a841e78141027204f426a8e6087170a846ef8d6307910a4e2e4885f10b62b6456a8a3d1082163c421838915620a4c8388ace871317fc02b877b02ea050426c429395a61b542e4885f10b62b641498a770b1e28f442084db20e612741c484d7071a0e2c37d89bd161226443ff8ac10bea41b23ffc57520be21143ff48438b92217c42d8ad915aa210c837878b20ba00cc5ec82711ac600340638806908703542e4885f10b62b641498ad5147a2b3c1c48ab10bfe015c2b1874f9ffe227c6b1900d14590e2656986d50b92217c42d8ad9052629dc51e88410b1e136c83984d70e9e41b456084cb071217645fb88431b7e26123a7c6d5147a17242ea85f51582132c5fb898507b7264458b905f108e1c7a149c3af15aa28f41c3906508622a441ed893512662e1414982a3854635a2149d063158215d41b98aeb14be3d3c5248ad520ce0ebc420858f15a6403c26d90730bb2404456786d5093a0a4c1d4825b1b5a1bec3228633138221dc16287650f621d3a149c6d50bb2132c06a8fdf17ee37a411e898505262c5c18e871e85473f7c1518d18865f015c2ff829f05362d0c7ef817885bf332c14f87c1068e) (ReplayFast.packedGroup 6 0x13463288fb4894b03ec8034467896a2a6c8228d5c826728f442084771fba04cc2fd8c310cbe2d2425284d108ce015c006885f15aa21bc10c84c6894b28f4099884108ee3f742528c3089a328f4099884108ee3f7461885fb10be119456a44c7974e2b2a252c65f0bf62d2414a800d04e24174241446782163e6a14ac4bf0529119632f8d7115f60c8e2c18e38852b042c2d842498f5a1cfc38f416180660032099c84108ee3f7442f8ad5052a216c56c813304b64172099c85b15b20a5455d885f15aa04cc53b8049108211dc51e8fdd0f162f64832831d02c21aa4124891b12462d8c44c8b250646136c2ff856312021c1c3f487e1092a0c9c18087a91686297c57486cf0c56199c33b8a4901e616642cd87f50aea212c2f5848108ce11944cf81b900be2222191c85b15b20a5442f8ad5108211dc51e8fdd0f162f6482e906f18b6130c28c855f0fd21f846de82a7064636642fa84d4871300147f2429590be2b544208477147a3f7414a8ad318620e242ff856306461f843f38e39174e194c10c8ae8871304cc53b8049108211dc51e8fdd1576217c56a8c31063a0a545698acf02c22ac41c48a87094a099452f8793113e24642b4855f0f721f04045851d1686194c349883f0d96112c2fa8a49158203cc5fb44a5947a04cc53b8049108211dc7ee8abb10be2b5414a8389150e118c618831d15a60584124891b16262d8c4bf828b098e129436987f31c1e1ccc3d487c10646212c5a1855f0cee147432986ca894b131c0998a77147a012442084771fba2aec0b0885f15aa30c418e824912362c4c14a8389150e34cc090846312fe0a2c4908b0912462c945b18acf1562127456986fd0eba13445608e0f09c2129452480f311861662270c5730fea173433b868f0d2e212c28e8ba70f523c72268ca3d026629dc024884108ee3f7455d885f15aa0a541c48a87159e2ac424e8c31063a05842ba8bf7094a3eb2263c13314ee012455d8161147a210423b8fdd10be2b5414a8389150e118c618831d0492246c589897f05162b3c558849d15a617d456084d50aea2fdc0798a49094a1b4c39a44a5826629dc51e8049108211dc7ee8abb02c2217c56a8c31063a09244908b09159e1bf41438f6e87131ffc56943238f721f045a18aff0da10a8e7cf883e852b2b3c55d885f15aa04cc53b804902c2210423b8a3d1fba1c4c36a885b15b20a54543831d06460a8c02b85631af2227c24a8a5f04ca3cd448d892116262c2469986fd02421d743f08dbd0a321ef42638b431ffe05c2151c841026629dc51e80491576058442f8ad50e261b5419184771fba0c7455884d720e612741519043158209944a18a5f174e1e4c1c4891b160e03cc5f58a4887132aec42f8ad50f2604cc53b8049108211dc7ee831d08c605845898b1716c625fc69981210ba219dc252871f10961fd44118389152203cc7a38a4887132c1c1c48923164a13842cb44a5908617421c4c79300922c1c4918969164a0e2438e884b0fea208c2cc8a910c560f6e21a883e87131c7c27587a91f650c8e23b8fdd063a2aec2ff85f515622b0483982a2863b0ff420884131522297c52487931e8d0a8e24e904317ee09940798a5f14921e4c5f5429590be2b54099884108ee28f47ee885b15b22b3c38982a3052a015c2b1874f07110a561518a3d0e2604cc55d8a77108211dc7ee8ab109ae41cc24e906d15823af42ec84cb052a09a41308961130a3f0c4b78874854728f436a871302662aec53b884108ee3f742ea85ff0bea2ac45609073093a132c14a8961130a26f42768ae512de3b9c37d804104c221d214ac4cb0daa01241ed428790463cf2124cb9907322a4406a80f3149208847a3854f1c71090e68781ca808b042c02242039b8638e457d4133870e04cc4208477147a2aec0868fdd0bf6216c56c865f207907d602b804b1d1905b60848287075104ce42081331012203453b8a3d19f62b4c543814106e639ea099c24914ee1294569885b15b2172442f8ad520ca111c52f84311522112452483fb20ce28f417a82a3150e0dac0998331066e1214199816d127624ac53589fb02420a2c15882b707422bbc02881f503aa04bc0458ac10f8217d43f38c8b0d8205ca0fac8b30106232447f820282db0dac55983e905820b14173817f02fa0604041889716f623fc43f8645144a03c449488df037104ce2e4885f15aa41942188a91147a2b4c1518a8706d640dc567844714be112452483fb20ce0bd4001893b127a24dc49c892b1466251c50e8a6b13f6121c090828b03e207d412182bd051a0c744258133016604b45778ac10bea0c8c0b9413382420fec51e829504b6099c15a887900ae05b44628ab102e61344099429585ee0be403180610eca21fc43c8971118a2ad2121c1f51e4a231c47d8203a04e0a54121891480070dac55983e9057a0b04162817f02fa0604001848704063c940d38b7b11f621fc3bb8a2504ce0bf4519892c80070dac55982c1057a251c4a58b1314d6289447c88ff10f2020c078806104ce129c001888e894b1c4c42d8ad90b92217c56a9065088e297c2188a91089229241fd9067147a0bd4420858f172a2a1c1b583c31dfe2b3c55886d50e7a1274175892914d627ec148828f094a24ec4e089150df62cac2bb857904ce1ddc5a644a585d6252417a8ab307d205fc0be8c09090e)) (q (ReplayFast.packedGroup 6 0x117418e8bd288bb04cc0018c311576217c56a828708ba2a444228a770b9203b42b184e106f61e9c52481ff0ffe2b3c491892111a22c2424285db1582120c1e58ad30242051c36a8155006e2e9c28687e9092a1d7437e44859246234455d8bf114890a1e55d87ff159e217c56a8c310006136c09988410baa218456385630be62b0467d8575108e205453b84e101da0c745e9891b1246248457b8937132223445928a3312963c845f689a30c56129c1ed8a49103e409452f88f903e2121468986770b7a049449e8a9106ca0a1c1f486131a5124f67a3875d1c720bf402d8e1a91f3227c0ab8487025223e21edc57502662f4c4918b2517da129c790862b01da268c57b894b11a2217c56a8c310006136c0ff8bd7148a18cc2438125025234a41438a9111f2297c3c983da91f302541998b3c902b217c56a8003186204cc1b98814908f2aec0018861158e17cc5608575108233ec42f8ad50ac617543ff8c31026611ec2408849108a29dc27080ed17a6227c48d8923006e26445928dcb17da132424a8506908b3c6461844e194ee2b3c13284e08f4f10dc7a38f0f1c711d2e2fc88010dc61344573464f85320032259c8e5203e40a4006448389a6351c67185030a1600342598e4288cb039458343158b520bd6257851c85e32004374854e85d7158c6c482308007172461880031279090e8328ad4800717241218c310006197c42242439862000c121885f15aa17242f6846480070fec099800314ee0f645588c3108ee2aec7f9885f0bce03b456a82eb15221174411836506da246c491892115ee24dc5928b0912960fa41f382f114be112c52481ff02fa30d4243803f062a0cf2178ca910d5229dc55d80ed1562179c41582e3058a11340d282f1159e41bc82e849500662fb42cd84c30aee147c32742f181da179c132849d157a166c3fc85770dfa1ddc32742eb9862000c53b84771fe62aec42f8ad507f62ac40998435086e297c52482eb159e41bc619905c85d707fc07685e710be0f640248265093a2f5c1cc8ad1007a00fc4918921119a28745928b09157a166c7698bfb0fea1fe42bb86450e7a1bf43b28de30b720ccc18b89731095000e00185c885473c3409a82bd118a0f9c1b788788007000c49e8c30800730c442f8ad50786217c56a813318621124121815108ee000c32f85ed0f4e35d46b783a10abe3104118835b0571000e0998ab11862392c2188a91088e297c2248a4903fe2b3c151885f15aa208c1fd82431576179c24e80e700060ccc19b82f10c56166c4c2898f126e1c5c587836f19a1000e073849d0bce07fc4118487128e25244a589371602233c2cb8a4502ba1ff401e83e905d60f9c0be800305821d2a178cacf157612742188a9110461124524844714be392c1fd88370eba38e43c085870d1e18a40bd82f5150e0dac1f4893b127e26244e088990b2e06c43fc82f10df90bd61b988071a320a8414c86ec854730c412185b302660f5c54387ff15763b8c32f85ed1b42153a121cc3110c22b1c49e8c3104860a8c52f879915f6120a151c2f5054630c4121847705c61134333884590be0e8c56a448385ea29dc1518a9104862ac40998ac10bc230c455d885f0aea0db40768ad5124641bc5928b3085eb1724618824305a3217c1e18ad485471724618893d128629dc4208cfb054630c41218ab102662b042f083fb086e2924072885f15aa1e2c1d18afb0c562aec5718575153a2b4c61f84cb0ff641cc42342a3986204cc1eb83d905ea2a1c53b8abb0862267a121c5c9186224f4618813315622b04567848314ee0a8c54882d11576197c411845d10be2b54121879315f5090e5588ac1159e29dc54882d115760d941fe83d909aa11dc52f844d04ca2e6448d8b13126e270c1f383e9150e0b14160817b108a2b4c1508ce30e6e1cd476a87c1100216bc10a8242908b09945cc892116121b5439e8ee11e7a3b9c3bb8d6685a315d47c8836c85472b3c2418a77158230c41518abb0cbe20ec618813307b22ac42f083fb086a10dc52f8a4904ca07fc0728bd70732248c49088d11612055c0958a8706f6217c56a8afb0eba38e42c188070da63e2437e42a382660f645588c3110be15d456a8abd063a263c4928bd304b6099452f834f0f2610d45f082d10545120e2e48c31156204cc56085e11082250c548845d1046261c32f848320ca23e41fd844914be29240ff8845150e0f5c1b5812b162a270c1998337125624bc49d88d115660fa40ad8157058205f405b8d84908b197c1b98a251d220ea42d7827d098a157c42283c8944b04540808da10019267e1b98b60930f30c45678ab102662b042f0884119f62aec42f82f515aa41942248a4901ce261c655812102562c0454383731cf62b4c83986d50996211a4a1cc31086224f683284828f7b044c3de81cd031e2bba487c12b13d923e6223890e918f039444f48c38706003244fcc130731223e2e98b570c5121d63c687108f7b0dd43de485b8ef21d9c4bb47ff90be2b54099884107b20bd453b880919f60dcc5698e7b05421ffc0a2907a908710cc1bd8caf1e1e14723ffce7b054205141d28aef014d1ef62178b3a8e9f1e34383471d8db61c7a2f5c12b162626442f545ff81ca27b2276c4ed0b5517d668785b08bd737cc4e1454f9f022d9a276cf8101fe0032275c60d0af616ea270c89f14bd) (ReplayFast.packedGroup 6 0xdd456184311e5220e441d83f10eaa3e7a4e7c63b036925ce0f5897315ae29d4547843106ea261e1f8884f1e5220ec3ac8eca92e707ac4b98ac314de2a34218837510763ca441c8c991c6d25ce54881eb129f29dc23cc84f0f76214434d8ad90a3a10c479441eb80062b6c0f587f088eb004459e41eb88f212040f580ed07b2012442886771f9615d42ed8da5024225cc23c81eb082a3f2c1ec88510cee012407684810bb615d46d281250242076c34c800308ea20741b6836507b6246c4918c35187e362c4c88b250c62190c6948dcb0b2e308c26e894e88eb0ebc548847507a202346c6808a92e711644a2c0811521077e1bd8e7a83b7077c0ed40d18eb21d5c4ec80d11f31207e0eb8f3280e3213c3dd87c310a21a642888e450b1e054428e8a4910be08542af8071103e27da0f5c1eb14ed11e623c8457150d11e623c87f092871ca439084e3099911e6432847883b7075c0ed8da48963147428f8b7a88f32a4423c84b1128524060768ccb0bb617260958b4e8963144442787bf09b2172425885d50bce176c4a28aa88b93117c54344b18a22213c3df8a8310a219dc24081eb08ee05445188003096229942e480ed10be15d46d2808d154512c6288884f0f7e2a0c428867703d611dc0a88a3114ee24047e5447983d611dc0a88a3108f2106c20c841514ea290c532851110be08944288a6f109e391433b85750bb604ac40987bb0a3a369433284b0928b362442f494383d611dc0a88a3114ea2a1428880ed10a22afc5838677127b246c4c88944920303b42ba812b1b4923e61a187e4821f32dc28e8ad502d22bbc5d3856100da011c1d480b1021e08d243ace191f99217e428884f0d323e520f5c00315b607ac548845710ce219423e8a87158e2b541b985111c8a3f2c428884f0aea176c34c87c30f7614741e5808b02a204847248ce91b06292410a8665108f01c40e548458eae1bb2418c27d1a8916e6428884f1c8a1a642dc481f8c0a20565d38c8e8f4f0cc464745b98f861eec10a808b0a3a19940388c0e83d7000c56d848108f611f4432886706ea16e40f5842d0f4d1ffe3128b808f4f29245638ad50f4e3f2c0bd85750bb60fe46c1812102562a1c1e88cad049d07ae1ba83f307e22144427862503d60cac3ac819d001641623d3ca49158e039c3238fcb036a2ab46a145b9834a1e9c1718c3685af0dd421783f303160fc478781a5158e16e416982d70a3a0854045866517391e9e1ba842f07e2213c50c8c5c8e970f5c54345c98a222a022dcc37509c20fc429fcc5d109d13862178a48896303540768a431dee293a242cd290df5120e1b782c11565118e14b825888bb14fc6a443db86ca369c59143c381ea098c1cc42d190fe273c12e8bce850f12c443a42319d423c4c41f879319aa3c3c52041c180ae20c2001cc31050e0f0c0014133877a0efc148828f1835000e001883b1861000e1438c31078617241188a7705a22a1c6188287000604cc2fc81c1149203945b7885f025620dc56a8ac10ac61172118c287186208c41e1c65f0b9108c62e4813318621124143800302a211dc2fc885f15aa080c2b1886f02020454363823103ce0294263800c85a3000c618828705a2172425a865f0bf21d2c57385831a2a1c1a18ec7fb0df9070600182870bf230c442f8ad50406070443743018892267a168c5c902662b3c61882870006197c2fc885f15aa080c2b1906501aa2bec43786c707f61d7471c81e70b0616a47c084951ac60b4453b84e1182e248458486fd0da6201a168c00307420b7a143cc31000604cc55d885f15aa0a1c3c582d1150e0f5c23185c90ac641945ec83010fd20fec4808a490662096c0ff848712922bc45e983c314ed0b4642f8ad5050e30c41688a490b920c0633383a285a3172455d813301ce07fc0d287ff0006217c56a828718621e2c23b856320ca2f643f487e107f62404782870704b60c040198d6305a229dc2268bd312460e8c44c862b0ca606d428e817b1cfd0b4661882d1050f2aec42f8ad51862000c0998287150e0f5c23185c90ac60f6c5248667090629dc270831d1a063cd45608af70be6252c36886c703e21a3c2438e390f4d120e224906487b7217c56a8003150e20342e485631862118c09983d7034a07fc073848314ee13841b1831d1e6a16e41ed891b16260ef4145856302a211dc3d38e3918aa194c1184483826607fc42f8ad5000620342e485631862118c1eb906720ca0fec21884471522297c1b583db090a352c560845d0f4e121c4a38b6310961ea43f0445d9c7220d45dc43db8baa17cc5be812b15810a1e55d885f15aa30c400181330ffe0a1c22e881514ee01242e480ed063a1aa42b184e117a6246c4918af716c62c944a583db1492199c36886c703e219dc24383310f4e38e43f3868f0f522b0442585db103d0f6e0998abb102a29dc3ff8c310b92217c56a831d0006158c2708bd315ee252c4908b0912462344076845d050e2b3c0ff848707b62b042418ad3108a055409085630f4e38e43c887810d1e283a422c6d5006e1e9c3ae8c6087b704cc2ed83da902b172440a8aba890b0fec2b181ff0cee12143638949106a121c3d3c3310fd1121658088df0d52039c33b86c70c56198c3298d431a8206d40dc851d0302018c3a28b7888bb2aec3ff885f15aa30c40018133108a29dc2e4856309c2))) (q (q (ReplayFast.packedGroup 6 0x1a6c35086710a6e150c00841c9974e1f92008ca87102211f44158ac70c761c6407381ff03b6213c3e1808b011a0f444a3894912962c4c46f8af1119e06e4518815d002211e40e443d1811a204423e882b158e18ec23b81a502a208d438c80e703fe076c2438331016200dc0ae88cb119a2c4c46f8b01153a06e42cd894f00320726548836b0265034641b8fbd1c7102561e880d1012a3efc0e486630ca60e2a0e4c85101a21a440e4838b976e14720e4c071039202547df883b03b606940ff80d108ee0bdc52f8339090e252c467838b1489034606883d18bb61582068c511158215d47e68071039202547df80e703fe06942c7884f10a219dc6d2812107a203443a88a91106e2d7c315847b14ed0f464278e4515021f4423b87cb0a3a363417b8b5f07a211321c5c121054239ec1e883730899025656a80951c8a01c42888ac101ce07fc0ed8e390716217c41b87bb0ad218ac3f2833106df121c72a8948812b2b540d58ad5012a0bce6568fd0812b2b4c2888fcd00e207fc56c864701ce2b046a1898f0e2e06e42ed889d02ba00440ed894d090e02541f085751b0604944c2851f0a8a2a4440e8181152e308c179835506de22aa2a2c51100e22b6456085750bb6360c0908081039114c60dc85311065072603881c91f7e14441b6c0e703b62a1c4ef8ac10bb604ac4098b7d148a0dac4668a91160210c47348d4283431e440d041c98d5201c40ed8151150e2b540e4824306da277c56084310bb604ac4098a9106d62df21b6c695177a34ac1c5865313c2135c54641c995b22a1c03881c90bb63f2a0e4c511158215d40958d8280ff1d744f7407180e21d2c1ec81c915b229dc524837300fd07263f880710e960f642c7815114ee3ebc5248373190208541b681c90cca195428e885f0f762bd21b6c6950db23b0a0e4c77d0d221a640458ba70ad227dc3028af5102a1eec4f785450a3901c65248aa311c601c20dec43714e901c60ed807114de03b45518719037a18ac54e8949119a26c40e48ef315aa29941b68f9c839318ac56a8ac714ca3ce47cb820b03860724695815d090e19dc01b83310d6a151c05841bd954629bc038883b10f6112c54881bd06db0db448d871912462c9407688d115ee252c49b836503b6297c5638ac10416363c5ba862d0aea121c04a81250252268c46d41bd954629bc038887b15220db44918af71296234441b883b03b62b545638e391f2e082c5ba8e970b0e1a6c24381210f7e1f6431485d309ae06ec0de87a69547292453780ed00e23c7c5dd844b15462a441b683651236248c57b8937164a252c354882b03b6297c19c848703f208242888ac10aea176c6a189a3155a0f9c1f482c5057a184c5bd4aa380e22a8c56a4aad904a209c6864aa984ca301231bc63720992a1641b8a850f023f12551c667106e2a3e54287811fa129f61b1836514f92a362c3869b111d29be53b8a4900e2298e2248e7094ab29bc3918ac680e32b6403887f087b720741ed40719f5e29246568e4500e2199428e4a3194ee332c54349df958229dc6818a8692bf077434549438f1a1f8236cc215163a195436c477d9a26181436547559ce2292238cc5e5158d1b6642687bb0a3a199468b447f9582144423ec7f115b111ee1b28c3e88b3105c6bf8a6287c307fc07381b483670fec1ff84010365076e0ed800315b50bde331879d106d08c628987971475076e240847b03b507ae1e585db0aea03b41b08c3f0c56334c41b41db88fa0f64118890101da176c024857503b628c41c381eb08ee2a1c23f8851109e19dc6d28121024a0204548845906da0d9448d8923124230d46c58c3f13222c945198b090c56372c4d182f715aa21a45638e45107620dc3ae87511a2a2b3c1f0851d0f3a11321f0c1a508963c0452f826505f90bde1b280490fa206ac1d18ad3159e1b541aa8825104e0f8457e8b7b0a2a098404789df0db20bdc38c877d0ded08c62b08481046115862f2834394862b02118cac108f6290c518847d01da0f641c384770eaa21a45438ad5068623345788a9d17a633341b6862b0c760d845488231074629521a1cf9710a21a6c42787bb0a3a1584350851102a2055c0ae8121006e0f2c1bd8d6315022a14036844d046a0d0a3aaca4308fa03b41ec804908be11841b18ccb186a246c4918b1711a22c940ab862d077221a4428884f15aa1a6c35087a90f761efc3e1851d15a6022c28f808d16f6222436d875486870d0c058475592be250a23ec47d0ea9211602f8b3c819b290c5638851109e1a640a58ce9019a0ea4403827f108921d61fd8a49158e105c678424384862b1a3aac755146221d453b4a858f2219bc41b4a83812a2cf2311c623100d29d6427883b196a2a02538c75906561f2a43aca710b660dcc2ed857510a2213c33b8a75149207fc0738b5f024221d46d24a819e5231f441c4a7588922e2c41c87511e7129c6428884f150e115c54883751cde189421883f11e521d6428e458d8016094c40386230b1929be2248a65907620e432d8e3894871444563475595821d5453b84571485293e2bb859494871444471851108ee05445438ad51f2e2144427869b0f76043e1b983cb028a043a518c1eb15b125ce035830a8eab25cc3aa8a6f0a2221a453849878d363dca3aaca9112e60dd43aa8431130d1d563aa87d103d62b223aac1eb0a22) (ReplayFast.packedGroup 6 0x2f64598897135221fc06b857d1d4a369440d868a80cb02f40088abb14be06cc3368f8d00222aec1808a7707fa2b3c0328ac704ca19b40de8a9117322484584886915aa20dc71c8583046a07e2104c6071ae107e671c884f10a206ac3e187d90d362b4c26c808b0daa3b8437e8ab1092a380a0dec0111f0a2aea032c2650822004455d866d034a210457d81bd0eba2a445cc892312422bdc4688a33161225e44a58a8f15aa0ce472e82fd05f22b4c16282bd089e07c40fc82091112279c3db8065156217e45c38d6b071501963a086ff0fae14842508064889f004455d81a5090e116c42788511c8a2edc3e486990a3a0854045851f0a722e1c04680650da2413c55843fd80222aec33683a315aa238c1d5cafb1c8a34520d9c0bd15b20dbc567886715b206cc23b8ac707562b1c52f8ad9036629dc132877500222aec1bd8faf08fe213c42f82f30f521efc1128d6f170e2b4c2ea8ab107961cf477084cb0242371c4de436f95b2219c1b743ab889e16e47d7436f958e0dbc56c41b380222aec1b9811319020ea47488aef04fe09f40c48011157606cc33087f08367022c2d585af10ce3ebc5638ba70bf213144dd89ee817b02f441581a5002211dc0a88abb14be3d8423a847907f610441ff8a771522044c1ba83fd075601e40d9823888f311d45638a8708f229dc24084b108fa2b3a258c2651e69120653b8475158e004455d81a510563d84543891b162621a456a8f85150a2a446168ac088fb0694008882b1ec20e8c3914479802206944158f61171511d60088abb034a20ac7b08a8716e23e145c5851107f62a4453b8ac108ae3cac4948b1315e224e44a3836b08ae004455d8afb046637c479a80e901b20974132887f159e0e8c68a8ad50b061a44314833902f6121c1f282bd149502f65c480bc88b31dd40e8c2651dc102f60e881f1002211dc55d8a5f150e2b645638661083208cc2408faf08ea2a441b5881d017a29dc2278df11302035449481cd12722d9205ecad909023ebc23a8a91103a2a1c1b58011157619840f8886f156208cc20c811308b22b3c05e8ad308f224a449c83e902f6072c68785af0b622004624447993862ef456040bd8eea20741b588110e7a1b541df8929127214b450688f307ce0fa437a8833017a183c16282c1146911660088abb15b22a4440e8a8706d607c47d7886f156212041198419041207e423f85b31026270c2f084d5125224bc632893912f62b4c1f383e909960b1415e817b0b82185c22c447580222aec33081f1150e08cc56c83fd14ee0d8c4c0892915e22ce41b68ace88b309fc63684b10b061a4431443fd885e1ef20e8ca5f03a22b6456381a506de2b3c56c8775150e3ebc0088a91103a0dac22b841908fe2c544e18929127214b450683e707d220cc16282e50c26193429386fd0daa0f860d58ad286df0db47d741d180222a1c56c8a5f1576074453b8faf06c601240088ac704660db4567877504ca2ce448d892116262c241e0828b06dd0f4636a84950df90dbe427885f0f7e31545698ee115610db64278e4510be1eec1ad830f9ed627ba183cb0b1dc10b86428884f0cee1ea474c42d78b922c1a151ca9f1f2508ce55d812102562b0477185ed1215074608982d68367063c0e840cd84d23852008c003019a004423b81b314f62a941fd82328367000c066801105462a5420181b315b90a8e06680030546293422c80108547298c066800306ea004452b8adc846b1a7c70241df87be2942064c851109e1ffc3e580c903bd07ae1ef8a4080eb213c03a82e106560c1a0e8c1d1013e0732094c573100d043e5038cd50f022972066c0cd0252043a0edcf2f1b0e0fc41f9800d059a062c7fd8f10825300441fe8a910822297c2098a4901da0fec0ed8f1f1c9a2b1c38c81290416261c560813510862a1a09ac12b16fd04a6797851d1ad2003413c830e821f033400883fb021e292443a841714be2774391410f94ee033400883fb1e3e2952066cad9019a043a023c04704f200d2087c011082a29da066c01115b2106c20c8403186e2a42008c00300222b6a05ccac102a204847248ce91b4a07c40ff88471491019e72f808a8033039c720401180221d2c1ec8a7706e638640088019158e1d2c1ec8a7708ee019c391837301721e2c71c8bdf10a233bc31140b982a201c441b40958ace1fa2038c7d106e6320465a83cb10a2213c0f687bb0116043c351406788fa0066008874b07b229dc1b98e1900221aa43a583d902a229dc1b98bdf019a0f2a008c095158e21a456a81ab00e20254563863b01ce07fc0ed801915820dbc56a8ad300322b04033801100e2025423e81a510a22b0456a858f0c3a1a8c33881ed0a322d7c0f58a7680cf01c404a847d158e18ec38c80e703fe20dc1d1875d0f262b3c52f8d4306660cdc4c7898b113a1c5c5848a4502ba06e4595812908e9006656a8011075e01c404a847d158e18ec38c80e703fe076c2d98f97011a08d424389471292252c49b88df16022a7446789cf0372307c2cd8a77148a05ec0ec80b90a56006409a88c51152019c1518e6f152108d604a847d15aa0344428833100e2025456a80111f2e2b1c31d8477034a054411a871901ce07fc2c7869b0ce2146429b8543016200dc0ae88cd153a043c53b4011812a2b1c39181ab15a6214403881a5012a11f41b680d10b1e)) (q (ReplayFast.packedGroup 6 0x201c37588310019082e335865906e6276c28e42038226342a0ffc1e5029506ee0898d5306e6342c64083a903761fbc10a8e9104fa09bc0068ba10312051411c80ab014a0adc0fcc2a110a2076e351851b1eb906ce1b981cb17b60f2a0d5c27f05710686123824b0791034601e849b09e1032629f89d881871e343f440bd85423f6a05cc78718d501fe1c180c280e70dfc5a04071969e2c1a032c06500e201fc56a8011157601cc471407584f225ca039c2f715f61e247e8407195b23ebc008806500e22b6405e8a77019207fc07281b3034a219c5638e45069e2b6405e8477109e217c03a87bb0f86114428e879500e501d61bd884f0f7e136442886770f762b0405e8a77082a01240088abb08ee054403a84d110be1a641798ab10bc20f2c09080b90ffa047a064c06500e2004455d8151149203443f880c910a2068434c8ed519d228e20d0c84f0f86214442f8661042a391434c806f03962f6c0d180cf0795034600881b281930dec21988430f2a076a05ec01115760dcc13b8a25075101c60088abb00ca2a1c0388f83149201fc56a8b7307f6111c21a8a771522039422b890f1582004455d8b73088e0544191407f80222aec3c982ad106d01c656c8faf150e08cc56c807100fe29da03ac0bd00e901fe1b1841500ca0d3c560812b102601fc064825b1e6a246c58983c10516315442f87f081930d8c095881300222aec15882b9051600dc1e08929125e2bc44688b0701ca292405e8ac7041637fa05ec5630bf21984151407f9582004455d8151156202f403f8ace817b09ec3c78a9916221c4425f805880eb0d3c2b185f905d63234268407195b2019403a8acf04661fc4032801115760d3c03881a508ee054405e85630bf2323464a84d109b20baa05ec06500222aec1a7807103fe09dc5608a8715620f842f0812b1026132c39e81f91aee232c145905102b501fe0d58ad30daa1cf4170407580222aec1b6834f04ee34d43c787110fc61e6c47287e9096a1f0c1528af30ad901c613b82e3149230dc2228e3300ea2d6a032c0bd00ca034403f8a4900222aec23b807114ee03940648ac70e460c042268851109e06ac3dd8b05106e0e8c71c85830c4a3e6412b89d8819329dc5248a5f082e11dc32f8afb10761d742268e45109e38e468a875115aa2b3c19c8265073224845198b0905f23adc15d8ad313b21f24064407180222aec23b815106e636847e78e91075209fc13e807115aa238c32f8afb0a9e16bc4dd824280e30dcc6d08fcf075209f413f8e91100e0684101860700e220dc27a836f19dd080e1b98da11f9e3a441d4827f04fa068403885aa8343197c0d082030b5e090e2fc84c480ff2b64068806514be004455d80bd08ee05441218a7710ce2b1c7d78a4901ca07fc20b801115760c3c2fc8ab109aa0dbc03f8ad2860f3ec43a7407f90be0d6c03f836d159e0994183839886df0a847dd430f94920394560836f0ae6160c42f835b0ad201fc1c586c70cee0c3c5678265076a0eac55843b587322484584891b132201242f0889f0b76137427186fe861f15a41ad8f1b061d0eae6c48fb709b10dbe42f835b0ad20e2c36385a906de1a442578fa715e90e2e65684d086df217c2b486c70b523e043488d63189e131429e89ee8487267c6d084530102213c7248e6681a308cc0088abb02a2034456a824306473e8c4714243817a004455d823301a22b54471837319021a5457d8fd719d62132119cad910ca2b640088ad5036706cc3f841bd8a6e31fa0d9c5b3157606cc0de8bbd09ad07e60958991140a1702071c12b023d02f605e806514be292407188e3067207fc20b801115762a1c0a8823315f6197c3ae883b048610c453b8fa306c6039456083ab159e12c41328923124230ec4f688d11466117c23081f902ad0b9e13882b084872a1c54885111cc22b02071ca4903fe105c543801115762b5412180e314ee0d8c07280d1158204ac6cf88cd15e212c41cc811f159e096c558878b1bc108261dc8cda81c7004455d8ad50602292412186a9150e054421880d105ce2a44560820909b6038a180ce0b1f49038e2ef812b102607fc730845706d60ccc1df892f11a2367c0ad80e3150619fc0be88b8841308243348657160a38e45da87bb1ac1082641b832304110b9e13f83a318da2c12068c0d1055b32b4582424395aa07fc20b801115762a1c4158841158e090c1198afb0cbe144471c8ac10b061a44314817b055a2a442188a7710a60d8c07287d9023e1b1c2fc8ab0855b204c0ff84171cc2115c1b583bf1252237c49c83e505820b9c43581b11456038c6f742358a821e8a05ec0650022297c5438a4915b207fc20b836f159e1dd443280bd14ee0124072836309620994433891b124624845638b1311a228cc119898102aa055c1e0845f08c200dc14582b706623f2c0fcc2fd0bc2018442240bd95b20dbc5678a5f00ca219c56a8a8707c229245638ad500222aec23b81510e2602f455885630bf206f426c82eb0ef6140c32885a718fe013c15683e2837b1a544f08d2b09a102f636a871300222b1c1198775082e07fc26d873d09ae00840d980bd0e7a35dc14584cb0bc220442f588cb128e26f40ad84871dc200dc3d941b39f422aea05ec81100222b1c119884103fe117c2308fcb0bc2132c6bb83b5051e02f401f815b119626446e38b030b81) (q (ReplayFast.packedGroup 6 0x8bc563421984322b1a10dc21b158d1a3e3478ac68cab195456346538ca62b1a328c651158d08b61168ac68d7f1afc56345ed8bda2b1a2f9c5f3158d1af635e8ac68d8b1b1456346c38d862b1a2b4c569158d1b063608ac68acb159456345638ac62b1a35dc6bb158d1ae635c8ac68d2f1a5c56346998d322b1a349c693158d1a463488ac68d2b1a54563455f8abe2b1a32ec65d158d19963328ac68cc7198c56346618cc22b1a110c221158d08961128ac68ccf199c56346b78d6e2b1a2fdc5fb158d197e32f8ac6844f089c56345f98bf22b1a3d9c7970f652ad62158a54955b134c38e4aa58bbe04ac2e044678bfa119a551c41d166d2a7e1ac8c4a952b000c03244f389ee13cc2d642ff896a17f417f4a8f86a6122a546cab9053a2f8c52d4a85869610e42454463884e118a541c4d3114d2a0609c808094f70cb41524a7586fe3d22539c05b036129c65068b010846191c4814a6f84de0a6c70848e38dd20a6c4714a6586ee09bc1d442f786d60bda531c22920e929760258e2e94af02a40bc4a5586b2122a1e3c37314b62ae41e3816e8f6b16cc26a88aa8a870d64219431f863e1ed216ac2d50115119e25a84670a8609c414084d9001a160407d85ac94a303cc3238c3e949f1b94006459f896a35742cf85ae949b1b8440345a58b4a0ea2525c21706b92916269842e94831e2c3dc416d86e605b251dc71510991e1e2f78786946310ac27f8bd1091a0d145e34315960a0c52513c3590f021ce43f143fd89060ff2512cc730921211e0288c828dd720141148c8286df17f41b7444f889e135c71343cd8542211c37583cd006e33b2503c41d1b55280e150845093ff2eb47f449f7880e0e5a4f7c3b30e4d279e017811693c3043425749df8996203c6348e9d165527664c88b171a59118e246848b042e0d02169c38105a6118a4cac35718dd261e2c0880687fb102c1fe497985361cc24b9c5ef0b95055601b8154929f159c701494d81ca108458341498292173a48fc43d0925243e33b884a9217191c07984210e260e5c4918af7164a2844481cc1f10651c4e3fb87fd152d1486389852091ff1c4c5384145828a2b4a219c43315a5238e7c58ad283671c4c0d948df8e2633aa05ec0bd15a508c61188ad285e30bc456948db97622b4a467c713123d231e7578ad2918b41ac56948b99c322b4a455cedb15a522a66838ad291273834569487595c62b4a437cf0b15a521ae3898fcc90bf2d74569485597962b4a423cfc715a521165db8ad290873dd4569482f998a2b4a2acc55915a51fc64818ad2807300e456947cf98ae2b4a3e5cd9915a51f265f98ad28f8b332456947c194762b4a3dfce1315a51ef67078ad28f733c1c56947b79e062b4a3d9ccfd15a51c2e3858ad28f4f2ea4569478997822b4a11dc23b15a51e1e5138ad2853f0a7c569472f8e5e2b4a14dc29b15a5134e2698ad28efb1f04569477b8f922b4a3a7c7c515a51ce63dc8ad28e571cac56946e98dd22b4a150c2a115a51cde3898b348e6b1c4c3e542a58e260a92399c73915a51cc639b8ad28e5b1ccc569471d8e6a2b4a38cc73115a51c563df8ad28e071cb4569424d8e260932376c7130dd91b9e3738ad28dc31b8456944d98e26136237cc7130f9d135e38984d68dd72bb456946d99efa164a33fc41d155d19ae3c088368c470d8c2098c908c2f1dfc3f045ff8c62293a2f5c407203917260d6815a8b7309940ed45a388561232295c057028214ac52d8ab88ac3168c2d381788a8b110477641679572059c52d45438bfa402a29fc0cd12e114ae2fb8c708a4f10ac41d44798852123423c82128a43159c04387e71cb20252288c3590922397c55c44ff8856122a278c21f092113460258e7285cf0a6417344af8b0217c42d5448186f220ba06dc17f01b511fe09381f302ad11f601d889283b7076c66344798692122a23ac1150759117e1be82991a0a320a22dc201118d114602b82b4889f015c2f8814114721c540ba43958b0e172c5d7869b1fb9020e09580ed06c601244c2898f16262644492889d1e560f04634839502b2055c40f831b002a024c59e8083099623fc11f444580920d94411835488673f1c70c442f8b1204ec2e743fd90460fa4559817d02fe280a12bce8d0b5a001c12b43e38afa15ec6b38a3519650ed61a88b191dc10eae744884e874f057c0608d7a871729f41c8436f88ce2efc71d436d9d6604ac2ff43239d6e2c2c10a430f90021bac18a406580ca2b6a17bc81d06a90bce0728d9e83c319fc0be85c1132a0782175c5c509a90b8607589fe857736cc66b42ad8df20e5a151c6771b9509d66c9883284af009c0d042438ace1f9a11cc2dd04b108ce3d5871c842b0d9413284050721082e0328a3c8407145c28d87a083f3145c28d87a4826f001c0058137051203e40b741db94e632aa0dfc2991ff906ee1b98b408367009c77d41a19dea05d20a2c29f1a7d044e089814503423a442d741a186e6044c1d481a104ea1c0c0b08585100d06860898373075205140d981a102c232040dd8e91031216ac04585ef0bfa13fc2fc81f9079a0adc7248ecc83430dcc08981a1075106ce0898373075200cc1d3842f028a343c2628517037606ca0a2c14502263a420a2c203037e19ac32c866106e6044c10582150016062428e8ba11b8a051440381db0eae215210ac3730a3a) (ReplayFast.packedGroup 6 0x3f47a141df828214ac33e808103be1aa4549467d828228e47ac8a6714f222dc0c4c1891fee0032295c14105c6418c0408a788a231c143f4418986fe2f542c4829d031113c60848830867f0cfc7fa402b86b608ac2b4802a8867012c74242e785320b9c7158ba6805700ac4db43c786ca31ba136c22d185d091e65c86d082bf12643bb896281ef03dc0af8bdf137d057e07b815f1562015c63a813d18e613c207bca8d01ee2bbc53b815f156214ac560805704b629241e38a91048e2aec079816712462c946438944848f2a3407b8aef14ee0d9471e8acf02be2ac4219858f0a220354638824704da2a7c52f8c6f15a914460af8ab10bfa303c53186eb0aae358c64043c781ee057c5588a8d078e0034288802f0bfa3afc5314511951a03dc1e3800d04f2297c5248e3d159e2bbc53b815f156214ac560805708662aec63d8c7513ee19f46438adb131614445848eb715a931d652d8ab902dd19f60af8ab10a562b0455d8575151a03dc5778a77086621ac09089f7202a19f46438db50b7927de02b8945845a221463a43c786f62a3412383c881ef057c558852b1582015c546825b078e38a409c8a771576296c55c8c7f02de035407b8a49190e263c492894502cf0d944fb415f951a057c0a08a5b19222ae40b7802f02d1057e0af8c9502ce326264fc4cb18d23a7466e415f995e31d41148c9502be1bac09c8a8d04b610cc5608c8317be358c0b082810b5a327c5674caf951a00940288d631905327e75e8aba993304f45124c95951a296c55c83cf054e1242648ca8d05520f3a647cb93156132366f48ab098ff015c442817698fb318c56a4c7598ea1242546ca8d179a320a63ace1f18e5298e55c8a63175a05ca635c61d0d452a366358a8c98e3129455d4c6b98d60dec1b98361100610cc6398217027a05bc7b2870d01aa29dc1a5835915aa2b3c52f8a9118df101474d4c6b951a0aac71641db959e29dc5588ac11576297c52480f303b5319642b8ad890df17ec55d443390de10ca566cacd15a92a36546849094af16c452b8ee498c308ac10c808a98bf0b8c2264c5b8456159436743378aca1b42199c3370666225a62bc5f91893158c3684c3781262cf2619cac90d9930c62fd865f169130be4428c74985b065c1fa4c178afa04b42de4c13868a2ae24bcc6e1177e25e40064029839a00a40e748958502225253dcacb14f52f6600d8bd8981f015c2fe8178981308b42484b5f82ae2d7c0ac447387720c6c0728b071246234423f815900e2024c2394c058abe130a42fc22f0436022c3be829f10bd2fce4eb83f297e301246174beb800e002c080854f0b5e17e42624be9887a2ec25f1cc811d85286621e847596d22864577847500192f8619282a497b7158c2864aa7853e2a9a5ecc7770eca3a525ebc6f501e2037c694495d86ee0ea20b6c27f0012012c268816d056a0d1c15243c781f204e41e34189827203dc7f5818901150e662658a0b142226444b2898918d237642ca812112b9007e00f801d073105c60f6817097a7197c41b4bd18a1614d4284423b8516048411d414382860f3a5e7c7090fc60cb462f4a3b8d2228ea5e5c6530cc614725e3c21b0d2e1b3a5e0c3731eed2ef64428563045a1b44367861d17770d6463f4bb98d9614dc3674bb78cc620da03cc3750916123403c8c72976b05fc0c08afc9763122c246821b18e52ebe34c8850975307b43654b9d84360d042454b99844e1a543664b958be61b1a5c5c21b045e022a5c3c68f0d8d2e062b1850a921f04841dc890f0b992c2e585845896532074594405580aa0aca5bfcba70fcd2df621082d696eb109c24549f9821a40640bc89f918512c762b185f309a62b2458e86d10a1631dc7214ac9845e086c5644b7398da2fa257fc5830ca22b9a4b9c58109a62bfc4b94b7182fe035c0da46178e72185a574c58115d12dbe2548b6592aa25c25b0c4af169206821c9c04906ca0e4c48d8b131a361ab44e1890116a211a45afc093193d16562ba85d90b292d767988aba969f157c3684b4d90ba2b525a1c00315410e2621e8cde83b307641c44117834a045a5a0c5650a09189e31388068b971a542ae85ca967710f457c848b091a0d641a28bc91673237c4294b358436022a598c565045e1b3a58ec4d30be6140a58cc5630a052c5613f903e96230bd42864b038cba1b4257fc5630bf21a3c26987bf05ea140a57dc27f18d92bd62c08d7295e709fc3c44aed8dc22432574c4d312e519ae34a8d2a862b19ac18a4ae58cc620fa571c5630fd12b76374829b15592b5e28585090a6a1472569c65f10752b4636386d103ce08bc564c08b06ba1df43f3436d910a08b43684133902204ca041c3d5010507de1c3836c83c307dc0f042d787aa0b5a038c3d500e129462108a508c470f4c31143078a2e0c1a1edc04907b50c562fc8314958f0f4c7a74ac3901e3d42179c3d505e52aa63b68aa892030f544804815810a2052124c809049129162fb8a44932b08a44ca4abf87aa3caa4a1c55b128512c620884b090430f5466546a990562082300c6a90c01182635486088c071aa430142378d5208da339c6a90ce519c635486708c0f1aa4303456d8d5215b22b8c6a90ae115ae354856a8d4b1aa435246a38d521a8a367c6cf158d1b263648ac68d9b1b3456346cb8d962b1a363c6c7158d1b463688ac6845f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26f436a808d06ca0f1c1aa80d501ea03cc4138cf51492128c2978f5700a501b66b18c8300a201b415a4131878e29da055c6e9108608e2036cabb01ee2a846b18c8300a20a640068c71027204c40ba4045800203dc550800315b600240258045190601b463880ab0313012c15a406d81ee2a840018adb009601b415a8c8301570a741e2808b1bca05ba03bcab1159e1db4700890480db03dc550800315b6320c1b980fd03b22ac42ec837b008e132c2d9886b001203544df8a49089a0c0c5028db6808b03f42d9800103b21354558804b14be01b415088ab055e2b3c05580a100ee145c022858f098213c401a8a7701aa16e2022c0f715422aec022813190d217ea03bc04b00da0a8415780a101ee2a840018adb01fa16cc00081d909aa210c004851d00ee2aec63884bc80ef001c04280f71542000c56d806d05423b3c0d180fd0b6600040ec84d51086147452f88ab159e012c15780ab0b1e07742788a7704ca076c332807680db0774115806d157617ec022406d81ee2a84098837314ee08ac043800103b22ac4025800914be000c56d80fd067e01b40bc80d5137e0624524433f86e603f40ec8ab10bb20dec54880f7154229dc40184cb0b6621ac02587d114be000c56d8fe902de292422680d51eca0c0c1e38db7159e19dc59c870e80db1764115873f099616cc435804b02a204840b18c691326265c4bd8b010a5a259c4ba823300d904c6115800103b22ac439f80fd099616cc435804b14be03dc550800315b6054419f817902de17542fd8121157631a44c9899712f62c04296896712ea08cc77c8a7700db15d439f84cb0b6621ac0078eb7159e01b45248cc3092a164c4b784e91f86152c45188e110f218441b386dd122d01b62ba80f30b2a165c323849515b200d426f80a300da04c428e433f81fa002407b8aa100062b6c06a89bf18e229240c4816307950c0e315864710762b620c4c5d90aea08ac26585b310d606240908c6913262c047688595159e18ac3238ad90d9620dc3488d1483b3012c52f80fd0b66280c26c81dd110a06fc641822b168200c40bc41bf800e03f42d984d900962214545880506e60dec2ab8a7715222aec1e380d501e630bc0a2c221149100060a281bf03b200340258279067e000463081ef03ba2b520f7c34f1c9d077607b8fb88003012c07b8aa103ba2b3c2788a990e4600020eecab104f2012c0ee81ee84d728146e941ef837e0cfc3f78a4901fa2aec2ba85d9093a07bc157828b05420d446f489cb01e62c0453b859307be191c56c41ef837e03dc550834f0026192c56a41dd8096051407b8aa1094a20c40008433069e1c8a0ecc37f02720f2a0dfc14501ee2a8407e81bf06fe04e45408c83152201441a68c3d02de292406a80f918e229dc0008c87131e24943f68166828b0df44238144837f00340258279067e07640df8a491d0e27fa0ecc00d01ee2a84743804b04f20cfc07e85b31906022c1b9813d1c3e00040b7810b0c0106fe0258279067e003c07b8aa101fa16cc0a883af140621ac7438c830116200c1b9837b027a387c44a8a7700022a446c085d517362b3c64380f3040e15d44c2898f1322249438b8167139e09840bd817f03b233e40f7414580160df414c83b7190504c634886530d990006000822b0432022c19f8279053a06fc53a800c80030004001813115b62ebc5624131827204f404581bf202e0cfa023c2a11906200c1e781451759000653b852b00020a8453a83b68003221455885fb157602140df80fd00023a1c567800d027229d40b7828b01aa37a2000c885156203f426585fb1576175404281bf069a0234171804902a20ebc3778a9904f62b54157873f0516011c090816f010230f406a8a9114920c0c6db859503ba26144c78b17124a1c9439381670dba1ebc4598897119223d4098800104d50c0e315864706062b62023c34d04f60abc1458a9915aa1cfc07e84cb0aea175404281bf18d2366c4ec899b132e1eac4b0898512ea1c943fd86dd008e05bc0408c3d01aa2a4452485970b2a268c24f863318462ed405f40478baa02140df834d0272058c006806b008e02c424a880a8a57062409c8085037e3a1c00642479d7a37a412d8e2e838b08ac02880b102f2091c0e286d08a4b201464145118bf6042c0ba444f91c237ea201c057110a2e02053c37d04e2029c64143eb929e00cc14943e5830205f45bd41eb929e0a4c2b38ba70a21077e1f287f707d50626028822b02ed03f6560814117ce201407e855d1ac6173465d869704562b1207ecac11eb22a4483181410ab2113c0c481df079e0a745f3880500e603f451c8a77001a2aec007804b1fd2292410381eb0b9a32ec0ba8bc918f60ae20f5c63b01e6012436a828b06c217542fb8c8f09ae127439e8c011d8a0ab44c2898f1316262433b8261162e1c5c58489b30e42273c0dc86b50e8e14945da4189958205042ac83cf053a2f9c401807303be28e400181890bee00345678adb09ae012c1408ec50d3607ac0b78f650e1e3aac200c8df109d07ae140804b17920ae20c4cbe71006358c0c48895159d077e07b8aa0831305045f38559100a135c60340fd87f640c407e80f714d206247ac8a88831303f40a08a3901ee0f742028a470312294a07ec3fb028228e40ef83dd0802100c1ff80fd1ff2062453c40fd81fa326c0f540fd94c2) (ReplayFast.packedGroup 6 0x260c5248ac110c63b945cc40b195aa136c26b8a3d017a2b6c0588ac10ba6217434b40bd95aa249c4278a4911be039438483c7159d02c626585b300922b5439f84db10ba1eb45d8821b0e4e272c2968eb7159e1c243868bbf106a3b9430286d08103012456a873f09b632dc56084cb0162020456d885d0f5a086c39389cb0a5a3adc56780bd1dca15bc3cb8710817b32dc56080bd0795044e34986cc817b04840f68d9b0d9a197c55d40b195aa2b6442b8adb01032ddc1e540778062029c1ac8ad518e60d2c52f84db000228f41b98cb71582178468c829905560a9c040838915762b6403b876f181616d46a283fb1522333c40e8e9e814f000451e80539542004400d8abb14ee014c040c299054e3f3c6a240539542000451e801b1a3229da018c001147a00c4550801b010100c600787d10002014c0588ab110aa00c456780a7017a044a09cce0915b5044e15081130ea21d4c39641138f3e2c143d0853d0792358c4c1802f065d02f61508c73068a0f241e7880303da1cb442888ac8163014c52f8f8715220a843f88ac11a3222e41e780bd14ee0d84402837f1ac604840a5804f1bbe37740f680b110aa2b3a058c4050092132451e826501622d7455d8b85072d02c63e884f30a1a17e44288acc806300040078855159e029c018805314be21545678f8715220a8451e8a7706ca099445c8bdf100a358c0588ad9016a319456d8ddd0b5e3b5422a8e08816320dc05880f5960a03864228ada816b18ac20287410eda224474980e51492218c33040b198ca21043e88acd0cbd02be53b840506ca0e5c42e80e501573eac5d840a78002003c0298a5f1f0e2a440328081806229da034c92312422c945848e3080cb2aec1b28265080a2d746088aa880a722e41a582a1079e0dfc6218ad910c612440ff8a4310ae2b6a023c6270c51003e1508d19001d00c61b988b8801f2b540008a3d14ee003c00dc00307b20192007c543154100060078ad500020a8402940018002297c07b8aa1001e011c54883ff15aa03f42d984d900622b3c00d80691562015c029829d010229dc1328365008a021464185251ac627fc524808d0aae2aea046cc8701e6060a022cba70526022c0228a2c8103003c56a80691562014c14c829d0002011c07e85b309b200c45e082df011a2e9c045827d0ace23f44a740698002003c00d8ad5008e03f42d984d900622b3c4358a5f01ee2a8454883ff09b63594265806905160a7414c835113962744296897b18a2020453b8bc1174e022c046805115761804123890519ba02d45ec408d86e603dc550800315b62f04252811310623a446a2800d02722e840cf88070a360932040c35113a225ec4e5852d13a6249439e84cb0daa09941b281d11dce0e5c3bb8765016a25dc44382c1048901a6000800f00362b5407e85b309b200c45678a5f01ee2a840018adb14ea0f241b9837d1ac629dc0258265056a058401783cf0b6613646b2886b024204f464f8abb130631ac428402b978607e200dcad501fa16cc26c803108062ac400d83c901ee2a840018adb1ac6012c15a802b079e213c09e8f9480a72cb46418d63079e3a2c09e8ba680370a2c56780fd0b6621ac52f84cb06a2272c4e88b010a5a25ec0298c8306b615a40e285d50bf62aec2ba8905093a32ac66e8dbf0eee1d942c980b50036097c3068afc80a70a2c07e8351139614b41b98d63078a29dc025851104ca337455d403180d20a74040803118c2014c401837f1ac60f1471e804b1f8205ba040c069053a01b4641808503d501b640188951ac501a61738a751c7a0624006403180a603f42d9880306fe358c1e28bbf1c7a012c300870d006205d2029cc83079601441ad81391c7a0ae2023cad501ee2a8400180fd0b660dec0408ebf15020f240468c83024204f414582990542012c1ad84d907d62ac4029804709a22b3a029cadb15aa15a41158851019202c403487fe808f000c1358ada808b159c7ea400f8002297c07b8aa101fa16cc022825b001e0dec54083c9011a38f414582a1055200cc56784d90eda0ed455888e70a11003e022825b0002297c07b8aa10672000c56d80fd075e2a441ff806d100a0dcc1bf837d1ac629dc71e800f00922b3c3b68053008e3adc1e389bd138e264448982f9057a0b0443481bf15620ed42658ff101ba038405a8a491576175433084ec80a707741bf8e3d159e358c017804b01ee2a841b98a7701fa16cc1158c2f02de05e426a812100a602f2036c00101ee2a8402287d119060144053800b027230f40368acf04fe02ba036c00b0272001c37782891fbe01b40b740a781ee2a8464180510002297c548804501fa2bbc71e8a77159e2f7c006802f014e05bc0bc812100a622e2053c0f71542320c036c8690455014e02483ff067201b45588b9b0aea014a036c5d50eda277c434886e808b000407b8aa100062b6c07e85b3008a358c640808d00da0a842288a7509aa02ac006406d81ee2a840468d63190601443e8806d159e029c00680f5027230f4057c44d1f5e2b64434883b1072194c68a40a780da2b3c14c80a680db03f42d984d910d6297c07b8aa1011a2a441ff806d0aea163c6b18c8300a20ce4377807700a629dc07a8a3908be02bc1d481630a0a21944998ad881eb40fc006408d9ac62a0432783c880a71db41328eb7138e244c17e89c5164a)) (q (ReplayFast.packedGroup 6 0xd9e4c8857b06aa185456143618bda2d4a106c7650eee23820fdc1fb041a22ba1a7c5790aee2bf2007c00f150d0d3620588231c6a120c5da434b8aee18cc2c9433f98c21b42197c56318090c0e658856c85df24942968cbc828f09c40a342a185422aea173c38705bf3acc51e42a78bd228f2149c5af052616c2150cb6d15410a660188a86852716043034289967a11bc09942758dce20e479487a084d7304c2d14079884a01e2124c4b7022a16b2123c7f907c509162fc8b18847316042f685aa845717e457f421388c20efa00ec4a9003a005c0ae41ff821a303a0eec8fb112d076e3728381100d07665ab85cc8377206440d89708363190c6844189891a062424541a3845a12320c4c21b06b905a62f68dc8828f1b9454d41439026264458b89d918a21c940968c228193195c2c18d70817b195c5d540bb8cbe35c2052c0bb025615fa040c06100be01d61b583fc80cb01941f486130c3209d2032c93b126e2454505860f1065014e3d882c511de2504559403180ca050c14e803100a6058a018c07315b601140a180650062000403a8bef09b22b041458f5f071210f456782a904fa267c6858abb0c06035448e8c8c80eb01cc022837302860a74032805300622f8c03a8ad9159a06c448f4075810201ce022806500ea01cc0dd816915de3ad2039c07510a219dc0428065008a0dcc1e5812100a6050c14e816300622cec1458001158233a43518d1f00e62b5424880a503562b3c0fc8dd3012a2ac203ac065008a014c0a1829d06e60f2c73b808a80e70194022803116762b640298143053a0762022c143053a01940298031000228f40d18abb017a0114039807502c62144042829d0d46146c39a884e80eb050c14e808b00a6019403a81e7092101d642880bc80e70a742c0807301160e9435085d30b9a17bc26b407389162b54039844115b22144431869480e7021414c829d14be01cc0b48ad514ee2144248869b0426067452480c901ca2a4422a83c7159e213c14084bf1a2a1cd43ab870e808b068c55d8299053a124452a821303b6379404580ad014a051c03a809505be0c141448033008a214428685c509b101d653b81a31576295414e84910426076c6f2808b015a02940a38acf0daa28f452480e502c6012414c828b15621cf40c4816900e6214434d87ff109e1ea43dd87210a3a274c492807514be032413281bf82ce2a4203ac42717ba1e5403a41899562181c4288ac10cee31ac6e981211ece0f2a0a3d05b0fd20ae43c587011f32115205ec0010062014c032814303462aec14e8a3d15b6062405e814702c606fc5f783a3119e19a42b641bf82c62b6c5f78491036302b44674147853239d400681a3157612d414e816909b2253c72940bd95b62aec53b829d05162b3c0ee83fb037e2b6422184410856292452f8a9101ca099441181671236248c45a8899017a2ac429088cf02c61244045855b0402079c0f18c2b1c72147441b87450c5606e40da8061028d02f6072826502ce248458489231132246c49b83650daa1cf40e88021017a1d942948bb507da0bbc6fe81b0837f06fc56d41dd95760c040ee8ad883d7159c40a41dd95b621645d8418980a601940c4814283b720142c2858103fe0f2a0e2c5ed16d5068e0e281a315b20a7456a81d98922218c5c541c583462b6451e8a77053a07142488de504262e2c0458a490bca02b405282b904b62b7c48541c595b6068c56c81bf853a21640b1413d827a297a0d1ca77053a28f40d1816314622a444938a49080e0d9414e81bf0922214472d80ad014a1fa415c8e3904b61a6c0468ac0837f03b45188a911886297c4938a49053a2b6c4678491015a022c0f281e7037e2b3c3c58bcf1c7a0dfc1e541bf8c76101c1b286d504ca059c046891b12462b042228b250ae62fd42e985cd09ee2ac20d1c58f053a06244278163124e237c39a85190a3619c441b4189853a2b340b1c0b1166a12420a1c1430791051e0318bb48287014c7b6413d887e292205ec405016b099415640b1845e1242053c4cb0f5a212c5118a2112f625d42dd87f90491020642c8ada80ef176c3ba8e9e80db2fa456c4065800228f4550801b14ee0dcc1e48001147a2a8400d8a7706e6004455d82991f9e0ea40008a3d1542004455d801b14ee000c56d803104fe2bbc2c28373100e0eac1264053800228f40298065156200c40008a3d06b20d2c639834506ae2b5452f8077014e0a2c14c82ab054e0e2453b8081159e01b4729800c810301240408eb715b626f458b884f0f52395a036ced900da12e4814889509b2141c3cb8d15100215c434983cb0ca602be0f48628814f00040188065156201dc639834b14be0d6456a8a3d02860f3c0f6885115b6029c53b8081159e01b41e440a795de0e22040c3871d6e09944e38a31124a02bc548407780ee2b6c6398ad906b22b5404088630d3101de56c835919c901960188001014e0d641a58c7306ae297c03b8a7700ca050c1e78121028e07b40f283c9147a2b042f08ad509b6200c040885115b61eb442e8edf137a3adc5678e3d01623b942b787970e1d02c636686cf0cbe1812040cad515b2215c4c6406586b22b541a58a5f06ae0d14639828b054e0204401880506f6358c1e28a9101622b6442b8adb00ca2b3c200870880cb2b543b7836109b628f41e3826500ca035407283b5016a) (ReplayFast.packedGroup 6 0x11633183a3159e2b9421e8a7708562a441b2878f04ca3aec52483fb0a3e072456d8a3d01ca0e5c48d8923124224dc5928b090dae2f4c55d853f01d601141a6453f8cc61e3c1d18acf04ca0d941cb892116121b5c48d851f03922b6c2ea85e70a7e2d3c55884450daa14ba4a7c0311d6501162368045150d1b5e36b87650ded0f961f38e35057a0f924a0c2c5069923f61fd844311fa2c1a43dc35d15c52146329851c839321445db81c90a3a2144329883690a338e4426c69110a107263dd81c910991fbe0088aa083931e043dd88370f021a6435c81c886f703b42ed85750e2630fa081c3830702003408187ef154210a424641038206000c4c641038fde040c1c1837b009621860bc816f0b8e37aa012c803004a32123f7c7ef043a0884108821f10c22a823f7c7ef1e7221ea430c8611c7e019e0338ada8fdf1fbc4a089459a4e2b6a4a0c221043e3dfa49ec6cd0a721bca493c5810bde3bc2454c81d127628441f383e910660af40c0817d11510e664078398923f03540828bff1491247651d8ada8de31fe4378859690ab099442a47bf893a0e5c15689230ff22c9476843958bee015c3df84d3072a2b5a48cc0f3140d241e28a8906922f01440608ee892172234484c3890925041e0838a4889db29247a684ec90db194c2ac482f8822242225cc4b9105d0dbe25a836f01f616146cb42e584e221b20efc33506760b9469e88af02fa077a484c41d05430a8452446618cc2292247ec0e5149123ee2ee8eea91f317e42978c4891eb089c524464d86ee3ea2220c4b50bfa043448484408a4710f456944eb89d619342918cfe8f0f16043c348ef95ba291400648e782123b5a46cc8251355233e446880a836700240d948c988422922462c67d088e20e245cc93d10410f361ac83cc8187157c06148b78bda194457a48ad81da191c210859b16962082455c46d152122a6444885a85770aec41045a58b4a1c32448c775093a03b4132831d157a1ff43fc8efd1d250c761328775131e262c4928b09063a3a4a1c9c0ed07aa0e4a03bc42300ed221e10a8a9090df109452a4213825e084a422c49d0bc6211242ac7751215211e43f8d3c87ff0ffc15b484581e6035a421c5df106303945be43eb810a02544a783eb1cc903ae25380eb17f51da6506852d0daa1da46ea836b103a103c47988330ae6376a3c9c8310f25148629e85410b510d4e1a98a5e884f148452f42e3884e297a16cc2e305b100ae171802a84070b8c101427585c609d20f7c1ef14bd20c65ce8a5e902b23e452f480b96ea297a3f5c7eb14bd20166808a5e8fff353c52f40138026297a3fdca8f14bd1fde5428a5e8e171c2c52f47cf8f9e297a2a2c54514bd1fc648c8a5e846b0b8c11a413785c604da0fcc2e303f11fb682d8a5e817302e452f47c9993a297a0e0c1c114bd1ec64548a5e8f57394452f47a595d6297a3d1c9dd14bd1e6e3cd8a5e8f43272452f479f8f92297a186c30d14bd1e7646c8a5e8f33310c52f424f85c6093a3cacd5714bd1e4e6a68a5e86830d0452f478f99b2297a3b0cc5914bd1d5e5178a5e8e8f0b8c516406f80de297a035c06b14bd01f6171807c8e1f0b8c3d1470185c61e92379c2e30f410b3e1678a5e8897112c52f407b85c601ea1afc2e306bd0b6e17182da85bb0b8c16e430b8616297a375c79d14bd0c261848a5e86230c4452f445385c6114a22ac2e308a91aa63ca8a5e8cfb1e4c52f464f8f32297a182c30514bd10d621a8a5e885b10b452f427984f2297a139c27314bd0a0e1418a5e84ef09dc52f443f887e297a21cc43914bd192e55b8a5e8c4f3a444fc461984fe365230ac55d0d95184e69c88328c2315d4073836b075e101c16b81f716a207f40f984691afa2cf2130c8031189035e40e86470b36263c4c48925142209840b340bf86e205fc06b857d017e266c2df460d81ca0f544f6434f8d9e1b2c29b856e84c30984379861a84c32624508898504c209a4024881d06ca186c1aa87630ee60d3a27fc089042e2562166c2cd14bd09ae13584fe8c0b29142698add009a0032231c46314bd03060bb80c102f1171611685b99aaa297a17fc8010aae0bfa2d1cc61169d164650f884a8883043480f8c28862b197c2c0831486a71e742208353164233620afc54902bd15fe75185ba888f111c52f457186760bf22b3c36b06a9156634786ca8a7f1fe42c885790aee14fc156452f8ac62b2205ac6d5093a02d2295c69510a50a161428a5e8a5317e45734525933a297a277c78f14bd0a36234828d12fd0fb62b183ec89d313bc70384e88a430d4c64b451186da187436744f78f6e0e8c815887489e711b442544f18aea04ac4e185db13f913062ea859a86db158c1b644bd902e0dac236840d14d63cec1f444b7902e1dd44194427884e089c32a819300522fca256c41d1e1112a609580ed0bb6339a230cb2f14bd117e17980e51e4511464088df8889b0994046443386ca101c784427b84f6297a200c7e71e3a02a62b68f7b010e02a41ffcacb05490ff636d876087db318436743e386d611b455943158ac62e1c18a43df88562b4a1eccca714bd0f3e40784cb13222c5c6ac8dbe8797151c36643c586a6297a1dbc669188d0ed62f085bc8757109c52f43298bae164a16ccc5d05b20ca439643898882297a1bec0e5140d0dce5b284ac813700fc277809b02b5))) (q (q (ReplayFast.packedGroup 6 0x250220dc265083e307459384b6877b039c10081b8873f22142b1822d0a21092e125858f18e20e7a183c519060d0dc62d984db00ae323c7278c73042e41e213cc3c306d239e41c8406b88ae0ef2009c085002601ac13c831086171cdc185434383da05da113c22b0bf212d45d2851d060e200411343038d2a2b6a167c3590cc50a8607280ed05410a1653b8a871d662c1a141c7f50ffa102c0dc83e700be0b0415e8c1a84e7225c5bd887f058a0dc467b41c186061f820dbc5830bf619442d5405b800206dc56c8ad51f5e016c55041b7888e1e944028b5a80b710e443187928003000455084390ff50006141852515b209cc3d58a4908c2043455d864701aa0a145678001150e000c20d8adb03823f4c4718ab100b62a441b5881d10ce0d0c24e85d913e9016e1bb842d059e192c3b083f70eba016c0bd8b2b036e1c5c4e34461850609cc4ae428385063f7c13b83a885072d6c1418fd300960ae2142c2850ffe3f7c1d4880308c1074e0e98a4888c718ac25b44438eca3ab220acb5b203e105221fc9fb13c617aa176c5b5084a0bb480f4415997e00321f0c5f30d1e1b3a1e7ce8f14910e9e32b83a2873f092c76a80c5073e279a18ec40d15210b8e08685fb1b290b3632d8a48859319645244189884a0622151cd1517a5076634781d90c51089e32e8bc484171ce43f841c9859a2e2c2444103884a1232039caa100e63eba05ac3e707d20b240c0890680e70e1c5508ae116862b6c0e4810300e619ac2ae86950a3a157c3678c610f8614aa039cb4315b602d40398a86816b040c11384d9016a100c55840b5844e0724105851d0abe2b040818b4315b62a84024802915b2132c39e82c70d520a8c4e98925016a02243e1881485471cf426586d50e3e1ea47e987e4816b318435486d50abe01247e987e50f521c7c4e8897b05c602d45a786cd1576175415142e38cba199455d8ac714910b1e1328b0b1839089e5a1822187c22b6a105cb4303a332b456d41c9968605064268ada82072d0c56d820b1541035e32889a0808b2ac424e858f008a246c4b080d701aa2d740798a49044219540898ac10bb20504366854702062d0c56d8a3b0e7a3a0a081c1c91522040c0c9842907e5072610a843f078a198a0a0c6550d22189456d81cd168610fc214888682271a3c30a40d7930a246c558849d00522b645918cab15222b0406b8a3d112200442f38aa10b360b8c3238a4881af161c347802915b22c8c548855d0b9a05045438363160e3a4c20a88c905c62a82022cab1093a00a456c8b13008a28f4089862b0caa187c30e8a4901e607440e48adb1686118c54880d70baa176456085cd024205045358a8683932ac40898045147a187c51d84d70e7a1b542e581c883a303cc3ba826512320c74490859916123702089c045147a26440898a9103a208b411384791491089e0148ad90fa2108407982270cee1a3c5608dbf17ee003a113c6cb0baa215421341d196862b6c51d8a430e7a1b540e4c3cf1581044e024802915b220741b2811316862b6c51d8a430daa41245604113808a28f405ec3591811011624e802915b2224400885e7154200c454388ad1492089c3ca40298fa220ac022860b0ca60e8c1d384770f1e2b3c0148113041a28a4439402983922b6c0148a3d017a2aec0228653074e2aac53b894f0f1e074454884051a22248c592891b10462d741d18acf0c16158c163852f0daa11142ba83cd15810b1e26d899106ca012436886cd0baa17cc33b8ac10aea0b1c5c881251346235c46c89988227011432983a7155600a451e8a77129e02f45ae878f07462b3c1328abb02262ac4524849d0bce281c034c069124624845928b090de21bf21e8c77d0fc50f363478b94862b039c0728a6c822701143298b55074d00a61d3822d0052110c08941bf959e2b047548ab0805300a42ae80450ca60e9c1b68aab017a1e3c1d18a49159e29dc5608ab1157609940798cab131e074449281be82270e9c0228653107e124c1ae87df022507461d3842b031100a6022865307460e9c3c78aab017a08b41b6886d0d961a4c1ae85170da215a4312802914922b3c53b8ac115622aec13280f31956263c2498925085606fa014c443039e00a403d40bd874e011432983a3017a0db42fd80c8817b0c541d3804515a610ac1fd8b6d14922f4c3ae865315561e3c1d181c915b628f45678a7715222b0413280e502ce2484584894f03a22ac42fc8c57017a0f4429741d181ca09940b389211612248c46885e103a203943e883cd001e11b40fb4315808a194c1d185170bda0c5457a43a783922d0c56d41e585822822022c1c915b601145a140eb83ca0e9c11c814c816b17ec2d14045808a38e41ac853f0fd22ac42af851d144e2f4c39e8545159d011602280eb016a2922331c22d092503ae33384431e2502d6022878115f229dc5e98abb01e603ac0188a8706b2289c29f83631562179c51e822d156a2a4424984070712151405a8ace8a8b1e0428c86e3201103ae02280eb15221e047ad453f86b22b8a075c0450f022be453b840706ca2f4c55d80f3106e151431580eb159e09943df8ab10ac62eea075c40706ca03cc3719047072e248c592859b092a2e92022ce390a3a198c5728ebb07461e3c1fd842b087a29245678a9114ee09941b28045045a0db45a78ab10baa17ec55d80f30f7d) (ReplayFast.packedGroup 6 0x2e7a019c317006602bc1ae82430fce022c14f873109f22a9a057c41302fe07b40f480af18560d4a0bfc17f0b060d4e2c3835282ff00cc1ad8353167e05fa1adc69d00710d4e52a843d1f5610ac0148543167e0b7c03440af83da02ba18bc413062e1f6441b4317862e29545f28791082610f47d5842b00660d4c0bf85fd1c2d05fe0198543005205fc2f786a482ff104c1d18a551f560e241fd802902fe1f445678ac1001e28f4132812486a7150c39c851d0e5e1cac2c18a9f09ea201c062811700120e1218bca55087a3eac21580330052150c18b84d30e5e01a454f82de862f00cc5f287db14aa1e443be873908260e8c21e838900520d4c1ad83171c9e015c7ea8746862f147404586030b0e1a7418b888e86930d241e844138826195c3348a270a39104e014803314aa0fec2158fab087a104c3d986711482096c3db84950c562aec5488a7706ca03cc0b3808d12462b0459284d3098231e2209ca55087a18ac7d5838908560fec0198029089a134c23e85f70baa28f45678abb152229dc10083150cb234441b2826508f630d460a89230ae600dc46689b1164a055c2cd8121092a00e42838677082511f663c8c770ce111365608a55087a3eac1c4842b07f600a45678abb152229dc1b2844c8867146c04482db18590e963be872f18aa022a1a9c5031c86142a18bc3a500710ba63748ca280d32aec5608a91086629da019c069006605fa106c7770c7e018c24c88c082ff29dc21e8300806702b403480290fa201245678ab106020fec21583891f562a441328365001e0d645138b05041a0ba41a98517106e1d740bf839701aa2f0c262802700660ae20bfc60b08da208c48d8921126e2d8c51983e31c6a020424182c5057a05ec0bf817d05fa28d4615867710960c5c2a6863f11810d4e5138b05060210ac548846d06b20d94411838904ca3eac1fd8049005238e428e8be50fc6147c29a87a90b5e03541cb891b124224dc5b183e31c6a0204241884b058a0af40bf8181176a19ec51a847c841b289c58280ad01920832174c5830b3a083671c8836807711b4411891b1246248449b8b0907c638d424186d7057a05fc0be8181146a1bfc3bb82e9090a083401d8552815b00a427b878b04621ce40e0406986a62ac4426851710ea00a43e88acf1576003c1ac836300d22f9441f856d030602b4484406986c60d640148abb0bc6127433e81831f5601a44128b5c80d319f4132875d00d220561b18397080a20520c1c26501e62ffc20e8182909b19bc53b484194ee10f47a2483f9f560b3441f4825843e124a337c359087a122a1a9ca2706a6147421e8791181a2f921a9cab114ee2aec43a8acf0a3a1e443378353086a0f1460687e88cdf00a43c8866f1802263c49280f304ca059c40acab5152119be7d5866f107d08364578b7b041a34ba407c7150e6120162c085ed060617323ffc5f709b11fee2fd81070cc216aa257c107095d1fb616489a08fcb178462647e1962626446fa46a58b021e1c5748a8303da370c35247cd8f521eaa194c57506511b9e373874f0f561ccc18184d48f8f11bc5af47c38d32022a112c2250caa1b323dfc7950f6906960d28c5e88a706942294237834a08da338c1a50ce119ce0d2867288ab069422a4119834a046208ec1a5023901f60d2807c833b06940ce419f834a067a0cdc1a50335073e0e78a488397072c52441cd839a2922225c44b149108961128a488ccf199c52446558caa2922108c211149101be0378a488387070c5244111822229220e3c1c71491088e1118a48843b0874524421f843e2922336c66d149110de21b8a48885310a452444498892292221dc43b149103fe07f8a48820b0414524466f8cde29220c9c193149106360c68a488317062c5244191832229220c7c18f14911a9642086a48df3210437c47bb90821f32353c8410d4d1ed64278ada8f57214c56d46998d322b6a3a7c74f15b51a7e34f8ada8f4b1f1c56d469b8d362b6a350c6a115b51dee3bd8ada8f2b1f0c56d47698f762b6a38ac71515b50f9620583e48c231034454445f8e761da21f5c5db0c21077e20581de80eb102c03a43bb8776243a1adc35b07d5019640d80648103102c0404053904a014a1c9c01107250d9e4078366814f202405341f7875e07da092c3d508bd02fe09280be89e3204c27844a9809212a23c9c409165116362ed8e9e8107176c041425184a216323c7ce911fb11e061ea894c877b18ec1de406b86d601aa3b0c9731639110e41284428427204c10943ed910a0fb2306c4210c190dbe407836e8e9716145f546f18bb2277a1a9c51906a51aa613f8e4e8d2b204c60b4691910a316a170c5e705c119ae7e987ec812b0d6c04a466588223cd2331cf4d16cd196e3298aaa8cb30e1c4a7464b863224d2312c74b1541187e7e789ba8c2b1e14802414f829e35b467045eb80522b522e5c83b10723ca47e4885086df176464f42ff85fe0dba07ec7b501f914c632485308b6b330456d45a38d222b6a297c6510a3914ae00d8a3c8827151c35a441198ce10441fd8413149220e47e486eb0a3a196c41d45259576004451e451188122aec5ae86391651122607780dd15f911e60da81b900c22ed21f7c55f07dd118615c83a9004e2d6a122c6d51dc21bf45588495048910b61b5846d142224ec1fd8439087612dc1f18a490c92)) (q (ReplayFast.packedGroup 6 0x15d46d781ad184d0efe2ec849d102615d44a3894916262c0429683bf19560d2c83486f5025a03c469443a5959e004451e8f3709620aa64908b09155206fc558429d831e2a8455d8acf09a2004451e8031053a016c53b8a87158e246c57080f3082200a456a882b158215d45fb8ab1037e0aa425184a7074a172c54843a580920d8c36a8355162637c446c806b104e04b419bc28f15f90aa6563891b00920d8c2ba86d506aa1cec4908b0912462c9458b80f30b2e1bd42cc875f0ed61f4c319871f110616dc6f88828837f22140df87ab066e1d3c10c8bcb0d9506fe34c83370f69063e550852515761cac268803115b22a84567841909c22b54543807314ee063c32381bf074a2ac20dfcac109b61b3c35e84d50e7a1a642d1871511b62e9c710418f958215d45678775028a04146178ab109aa1764154818f0d7a18ac3668547037e13d235ec6cf0e7a13d20c7c8130cee1a6435e86b7174e063c548836b103a1cbc36a84cb0afd1cbe38a87e68de334dc41942a991ce05e40b981210de21c544638731001a0aa481f44e190ca2a821d6c057110a373463f418f89c20eb40e6818f15dd1cae567872b154119ee2b1867b15c51cae292803100b629dc039cad900e62a1a389c6bb0f4a1eaa177c99b05de264a381c93d106d0e962b1840309b20fb41d28b7e8dd31bc41d989048c4b197c2fd8c310c491b6638a87f0888f2b642238ad28daf10d4569452f8cba14ba19bc8850ef61d3c630808b17960cda367c5750bb21b3a2e5c4350b951b3e3ba849d0db23a9a352c7690089141626c850487db02241f646a388962b4a34ec74f0eb50f2653b8ad90cce0dfe224883a853b199c225883a829703dc10d8b8b053a296c1e4837f131a0c0c0a5467b80021b1a331c77b18c10fb634c83ec8c4f23d4214848c868326342478699068118963658219033518863a987510f89180e14788b48bef191403184971346152c4c485328b8b03b42e245f58d462632089c653045a044a2e2c0831a85155e2ab80570e8d16e653d87e28b4302041de445986b2116212bce9104ad167621d821f0919062e1f9818b0115162633b87cc8447088c0454203840619c22a6c8070f6a1da43764543845a1b3a2a0c22d0a2f124463984f98d32263227bc5a1097e358c627430f8b0217bc124830f0cc513d638a87aa841b152410644f195fa2ed44138e3489a30c0c4c644c195aa2b3c3a08ab089731a6c30344a98e32011426a44858012377c5f084d0889b0ddc15244138b122254006431b897223ba11fc0ed0aea04ac2788c690952266c6be8925126212ac60c83c112a20c6c47b823e83a719842f688f50bea074a1f0c1210f0d0d862fc810d00ae30c40d0411980021f8a022c3030f55003e18183608003003c00085410a3a1d443da400f80522b640008eab159e1e0c08c862b0fa22d0c032802714ee107c20d844d001d000608c839f168601940008027159e011453b439f8c3a26321a9c12f089d0006032802915b204643ae862b09de3aac30e86510caa2aec1a98a770002009c3d54353884603cc1958af7142220cc40b898c86572c1c14c42e3957603cc51e82770e2633345288af70fea284430d406580522b6408c875d0c56158c0808a7700ca13bc7558227083e18841cf8abb16ba28f43c9837b15222b042f983e1178e2e2c1ae87e706560fe4401889513ad01960148ad9020229dc08c875d0c56019432881f9073e2d741e2879310162a42032c5410a3a1d4420240458ca2011455d4027804e17142a0802906b21164032867508261dfc29740658052146c26081f8804f009c40481190a821d7431582e3157619443308353102e3aac51e8acf15621474018878308ea1b5439e8745150e108c21288331522282c508846d06d62c4c49b89c1077e120c03286f5024628d21a9c02915b10b8e00082e306b209fc0d58b8304850b8e01382e320262b3a171c277004e1d74315802915b228f45678ab1102e2cac24e89c51aa22c942cd80e70caa1e0c03c817e84ef379c51e410180021012013c101000215040148359080a11643f386750d8a146c2dc82770e020b8c15c8893004e090a080c00106a60de40808359080a1e3c36187e686a70d4c3a9877f00021214396840509aa17b42c082e9001a045451f901912f9121646d83538a8214ba000c7510052150400087010a3a194455d8353090a1f6c3a8802909810d4e2a08352898309dc17143538fb613043ca816280031f6c3a88541005200041a9832d09ea14743288abb090b1fbc51e435384ee0ac2171c2b91c9e40fc02582e3168d04661a987db005215043a8848504ee0ac419680310a3a194432a84c10e2a0a94005800906ee094c27b8701163e2d14354811889ef016c1e884f5971616e2260c7510a3a1f6c014827705620cb415c87d90df22d0c5648a6f0e0616e438088931a76009c006448586a61f6c01882df18122a1c5708aa088fb3de43d5427784fe1c0413b445991ea10ec249441380520b3c116843b082617ec33a444d95b22ac45678a77096e234c22c4413887619d40868626880b158c5c643d18c4a28f21adc2190d8a2dfa1a9c7b506b61f7c1a9435b8fce0d645a1435396861b142484317923a1472121c7e7057215a402c41e995b22b0451e88170b1905fe18e8ad8815f2a442028a768067088418b80331c72) (q (ReplayFast.packedGroup 6 0x99455081310022080c14c83d30962246c4908b1316120a5c4bf828b03f6163c3368107106e12bc3ae8e390056268424a8b9b0dfa135436a880e83f72a8414c83d30962246c5898297130204844bf89211612099455d821109b60884148828f03f62b0464787b50f2a1da467982a9188e283a154c69b0d4238e404a808a83f70f4c258891b1626260457b894b06c6104480a8575042604b446b887f10f20ccc0fd8486852f115c54884370f6a1da410eccf3107508465588cdd0441080e5508723002101de00881311542080c03b8ad50cfa1b64462829914ee2b841088435152201ac55d8091906e0744582406b88222044103863b158e03cc48d892315ee2c4c44c894b00d6273c0dc874d052205f4048833c84231e8c56a4203954221a400840398b0e1a6c01c414b843a0844045413195b22a844338010821f178c6d641099e5220e4101883a819b11241bf8839059a38e456a4077889620e441d82cd021d0046567801100ee00a456a810907f610f47d58297071210ac54882a91716052c10a81311d660332098cacf062a04c2154c51700210a5e0088077159e28f413581091f562a44116890b10820a5c55d85fb0cbe1b2c14ec69914490a5e132802915aa03cc0b383c7055108563bd87b4821312340d387ab0d7620ea066c4d1158229dc54380d301ca085419189ed1236248c490810913222344584898d156219dc066426995222b0453b8a87157602bc1c94267958229dc54385c51575096641c8f290ea21bca117cf290a3901de03b8ad8834722340d141dd845e17ec48b40d78ca2160c06b858b033618a20dfc0e70c8e179c24e8612834f1234245821b12d901de03b898c833b0f9c1f482bd0c9605f40ee41538eea0dac40e80e70c8e184441989891416285c50a893701b61c5c1f383e91a820b0416282bd161e0f9445781a7094621e42cd826702a6222a03bc0110d3231cc03b814b092101de0df815100221a6463985a306062b3c0a68077091612441fd88f517161aec35f8ac11d661fdc21287751522067c40e858d1576120457782b1052e3f3c748854e80ef06fc0a88699060605340088c730b4619dc5678299158204ac409819d0eea09a41ee881d06d6103414e8077033e2aec19c85f904b212042488aef17161aec13082f115aa117c49483c105160ac212cc5f907ba1a6463985a314ee11541328215091e24840f88b8b0d822c246228261006e2b5472e825886732b3c00881bf0cee0c0c34c8c73033a09a440e8ac1053a01dc55d85a307ba067c14c836b102605440a68ab10bc20ce4240849115de2e2c35d86bf05e21b5439e8d7709960a2c2bf82af0ae6310451f42f185e21dec14f872c867329dc22a82dd992620c214ecacf002219dc181869918e606fc134840d05321dd456088f5091e10ec53b839304ca085455d891b124219844c88b09053a315c56a8e5d02110a7656782650eea0a64409812b1562178416385bd04421fe426086f684d31dd45608299102604ac23b8a9100f229dc20f88b906c6099455d8b37123624845898b0913860f0412b84730bc22ac408484d91d6e091456a425791ea10a4247419d86062b3c00881bf15820a64409812b0d3231cc2d186770fee068c53b842101ca22e40fb83630f022aec48d892312422bdc589899111a22c2450883c1033a2a4440e80cd156217e412b808b02121b5414782f70afa098456a8f2d0e7639743c986f504d2192471142618f2a101212cc0e11621095e11785650da218ac5dd8f2d10650336409812b0bc21f9434a85bd0b8200fc27184dd0ff234f406686fa833b0eac0e483f107ea0e0c0ce4251887211d20dfc699002228941168a3c835b206c40c8b6e834723d409e848e834310e40d1418f8cba2d3a084c5f90f6a26343bd874f0d32168c5c5808b0a3a159458140d3824204ac4028ac0808b17b4069865d0ca214743a7804481f304ac3f285e10b91034e181880501d61b2a05dc6990d95004614c8aa1002228f4028c3d7152900461d7801100a2197c2fd80bb021a27841b08256817701440088aa100522b540698acf14ee09942588f3712422c240df801100a2197c2fd84d11542034c5e9875d00522b3c26a84c101761bfc40084950b62129414d86e70e661bcc3bd8539067d034e5e9882b0d46111c36b8fc90dd629dc295851d0b46189461540518532014455083af147a0f4454a40738a562a82028c011159e17ec018807314ee043474885ab0b5a07d429785610e263182008c4d1031e2a8455d8011147a00c4543829d00522b541d28a7700a2221402b80071266263402b888500621a641d686c10a0a06fa003c00702120682028c18f15422aec0088a3d00622a1c0148ad5053a2b041d28f4514ee10c4548845706d620ac1e4841706722b3c3b68ab1098217640d682510dd209644c989eb00a21eac3d4877b0e9e1f5c6308bcb079501460188a871582204c55d86770d32168c5c8819f0242014413080f901a5014602886630f69034e400880301a6098212cc5d9093a15d4580852d19560d2c8348bd684a30efc24341ad831e00a45508abb002228f42608ab115aa0a740188a8715820e947a28a77086220ac1e48acf0eda07c40d686d30daa01443d5874f17961c0a028c0310d321ed43bd874f029e0b74045805102de3f7c1d0839d04a209620d6c5d9093a) (ReplayFast.packedGroup 6 0x20744198a170e2e2dc450a89b51422262450585e501ce17fc78b83bd0c6e3504253805f044607940a987a911e211a45bd4157803a2b3c0088067147a042456c829900360d640fd86d51022108c3208775103a20cc50582f71626346c0ab8abb0ae608440e8815a84470d643f3854717f21eaa0adc01d159e00440338a3d02122b6414c801b06b207ec36a8811084619043ba881d1066282c17b8b131a36055c55d8201142e1c5c5b885731422270444e8a130062088c558873d00423b8410686f504be1254002823702b61ea4654847c847b0dac69e813282b71cf458b893706d6204436a84430e421c7c27884dd0772056a11bc5730b5216bc30380d50b6606d40c088e884470074008801b06b207ec1008109159e1b5411187010a3e3c7430f89bb0f5208f406a844308f1088e3f187e90f2a0ffc01b850109fa373c0ae421180360d640fd80110baa17a42ef8ab1158209245ad88070412146428d8673061d082612686ed04a638420abc4230c821dd440e88331422262450b8717113a282c49b82010bca039c0df8f17077a05740ab84a700be0a0c2348b3c83f710ec24541098036007421e801103f6082423a81088413006c337801c83f710f46908ccf0a1e39b4692410f86b207ea00ecacf00ce006c008810f003a06b653b841d04ca1b5414c8ad900620b7c51e81ff0eea0b1c320820101ca248c4908af711322c945848a11037206cc37e883300c2018c2c781ac803b0074101ca7705322ac456c803105be0b1a00eca7704ca136c00e8ad51d6e271c49281ff94ee0a6456c803105be307200eca7704ca1b541ac8a3d05322b6401882df0eea107c60e891b1246248457b88d1164a2c2450886fd0366163c00e80d901d2080c40e88330c7a180c711401d83fe0074101c1fb1521007602482f718a6183c31e86b300e20b5c00e812312ae23a20ffc1fb15222074358883283f710a43df848f131a079c11141b396ba2aec2f286391205043e033801b08ee0044567810f027229dc20e826500921b545588a3d053200c416f82a70e7a0084150820106c62a8c22d82ad00e2246c01f84dd16262c5c1048132827304e400d415f84b21ed2087ca77021e2b5414c8363027200c416f867e82733eac09c413194ee0a6416f8b5d1831043e53b8265147a0a6401882df021e163c180882f1f560494098410f947a09945ae8abb102a1ab40984095907220ec1668e3880cf2b3c008801b012a019c0878ca10daa16744378ab115b2108c3208a910e7a0d643ba881d1066282c5088b1713823b8459586f504b62aec24a8dd7021a17c481f8a651582003452e8350821f019c00d843d0192057c04440c98916292c246407784ca18ec0c187fd021d019e008806710c62b6400d8a7700ce06cc20e8acf1d6e27044e28969138e24944de8265009203dc1358a9114fa0e2c1e383fd01aa03cc06e8299159e1cec3b680950036004455880c9013e2b042ee807681932aec04a8ab1159e1cec36a801103fe03242f88ac1099623ec1b388bb1469032600d80110192124410b81fb0b0217d20ffcabb156217542ee8ee303f707d480c82b88367004452c81758112006a033c01b15aa2cfc5e6806682e301dc474415f8036004421e8d21117a04245b4800c826f03dc1148916813f04dc6394095959e027c56a80110036054404a884114b1025607b8a87012a015c132841d1d6e0d8c4e38925072e218c06a80f315b22aec5cd8c0f16c22ae44a28b04813f006c02b809781ee0d643df83fe812b0224048c21f18c63282044c21f1f56123200dc01b154101de58b8351132224dc36a84cb02be0dac1b383b3076216fc2e087f50afa1abc1f3896309420792028c0630a9214ca01ac8a3134a010c34680970d69006e0088b89003600ae51e80510531006e0088869003602240158091157500ae0448ab10022006c56a8031206210c41108a91005601dc20b8207159e18ec04a809f207e0ea45ad87b5131a012c3ca8861179200d204fc011159e096c0878573036500d62c78011206208840158acf02e205d430087b5131a1e543b4869b0b86171c045851d02de027c28981b3207e0ea401a8b58836709bc1cd854c82eb00c40bc8175046e021c0d983a9089a0aba0d9c12104b62bbc1b7813b158105c670e8601026f1a844c640958c7603547ef891f047a263c4c5871716120834595876508f1022656a801b0056004402b808915762e6c08681ff1b86387471c8095046d022656a80570022006c0189031044200ac103858f01120d1c5d38137054a002449981710ab61f743ef87ab106e1a7c33841718a1a1ffc28340898c76015c14c88110062393c1ff83a115de021c0448795046e2dfc3d580c102de151c33b85d51726048473186b48123043456a8031044202443c88e391786131413e81b2826f01dc02b82b7056a2e9c577813703ce263200dca77003628f403b8acf002200ac5c4886914ee07ec55d8ad504422b5413282990cca2484584817115623b843ae809082e31b5402b85fd019a13642848bd1092a1bf43ae8da9106e14742d387690fc61eac1a38ba7179205c20fdca7703f60a641e98363030612b45588ac1072a1c8a0fdc29914ee0f4c79b836315aa060c2568ab102632b04066c7bf05522632015c13100222a840158869019900ae5508a77003628f4567807714ee))))) (q (q (q (ReplayFast.packedGroup 6 0x11b421680531382245477086f504be125424c8247069a2b0449b81691416118a09bc0c9156202940028095102e2b3c3ba8125084606fa064c101026e032455d415591ea198462b41378076158c08080a502a2001404a8817159e1dd4415801b024a108c32381e910661d842f98bc7141620241ae8b63053219ec202867703121ea42798a90824b00ec0808459003502960808a3d003600ec1168125014a2aea092c03b177a2ac400d82cf08760254415886f02fe08b40028817159e1dd424e8647096e28444e08b2b14de04dc56085d9024904de7ef855d02e6239c09d800c824b15d4378410196860012064c03b0052006c0028563080a14fc08085f903f21d4462b86c705ea086c0b486a6814b17ec0868179021a3a440fa4095807601de2f58ad8809b208c2b34043881607941f1403b95aa001442c800500362b64001866f1541006e56a80050076205c56787751056006c53b826500062a8414c803106c6013455d8077008628f40ff82df1236248c4908859083626444688a33161218ac31a864911f22ac405287f9012a1bda052c41d009200140648ad1014a157c5c5829f06921ef438040c9809217542f68ac103ee04ac42485bc814b23e40c786cb0cee2bd4560812b076902560728363083a099402483550dfa139c272847f113e05640fe81af014a225c17d82bf12e1010e01d800500062a840218ad480ef2b3c53b801b0076001440b829906c6013455d803115aa1dd441582650092000c55086d5008606b451e81ff04060b7c072891b124624842fc84050a7e2c5c5b1835511a22c243d48751000207e42b9824505ea315c26484d917b607c439483bb02a9010e1ac8043181101363ba80f30c362c9c749403b94ee2b640028003154201dc04a842b15220d944118acf15aa00cc36a8abb0052006c20e8299006211b401d8a3d05be039447e820113da246c4918937088a22641f1808107d20b140dc81810c7e02944b8403b800a0a64236800315422b541ac8a7706ca208c56780330daa00a400d841d04ca01240268ab10e7a00ec40a80d501de03243bb8765069a24ec4e089150df615cc24a85ad0be22b0426588bb1acd03260028823159e1b540298ee1137a270449b83e9069a06a424c8050809b155c02b85810e8e1364026407795b22b3c56a802914ee006c0028003154200cc03b8ab10c7603cc20e8265053200c41b18815011a246c4918ac11626234444c80c9147a3acc2f2847f077a40d422d805f051103261ac800504d6323c02b8a9f06e22a443a3828b005e40e204acad506022aea00dc00500062a8400d88f518f9006e00d8ad900872164002401b800a000c550801395aa3eac04a40118d362632002c01b000a1fdc53b80c9026e001400d8011159e049443180310cb2039421082010c822b5454382851236248c57b88d11132284417981b5158205ec0218a9107561e7421387bf07e626340f383830d36022c00687830025010e07282010e36108432081b506c6012440e8b710f260604298875d0ec61b6447088830daa228c17b88e9108a179461c9035011e010a088c1110019032651e801b000a0044064801110c604da064cad5078a03240ab822915721e543f187e71e3a0c140f7856c82af0f1424841538f2a1f8a09cd05317e104de56c800500360e2441c8fc910760e7c117412580360014033c13d111a122a002c12500ce001400d843d0066057a07ac82b01e9019e033812595b20014008810990c6088456a406794ee0a641b18139083a2b3c1328067147a03941cb89211612248c4da801100620b7c0848abb024a3b8c5608201000a006c0198ad50eda03844c68b050cee1a6c41b851d0a3e14842ea85ef08b601c455884c1007a048c2a886f70d6a18bc694410986fa248c4da8b251132234448d8b13083a0994092836301ca080431d85e503060ef44e78c39204640d423f862d00be00d459e82cb10f20a340c340f59ec220ea033c01b00ce09ac5484067803605d4002803315aa29dc1b2810901ee2a1c53b8365083a2b3c3b68005003600cc132801100ce2aec0a98ab10982154407a85f1158208545e6898d0f6a2ae404586770f5212440ea83310fae27a44f98991124a244c34a839705f20bf407782c1057a017c58640f580362aec0a980f5026e135410a80e1131a2ae40458b05092207b46b8817710020aac38e40f5957616cc07a41539736054a033c41d159e0994002801b0022163c0c1808d15622b04647805700cd042600d8175000a00442ea81091576054c55885dd01eb3b8c07a8d7082a7015c3028137042a263455c83430115042656780050022060c55880570baa006c008858f0bae2b04033c4d320420dc2002c10900220014650401d87fa273411940058036007400280791521001600e8acf0022006c36a8067147a042456c829906b207ec0a98abb02ae108c32082010eea20744198a170e2e2dc44088a0b05ee15cc50a89b514222704509821102b62ac439e80211dc2083437a825f092a001411b81d10f5232a40b8851b0ce505c65678ad9084619043ba881d1066282c1008a170e2e2dc439e86d5004228444e08ee104be001440882f70a3a182c0b841d1962e24dc1b588110daa110c39083b109e1056e008801b06b207ec100803104461e543b483ff0412013c5ad880682a7108c32082010eea) (ReplayFast.packedGroup 6 0x12172c2e500090c1630c800484f709ec00243019d56001217cc64f00090bde3d8800485eb006c27442f38e160012178c79b00090bbe2948004859f38f400241db83b600120a3c14700090b2e3548004858f293400242c395da0012160c01b06e50afe763800482db05b400242b990be0012115c22b00090ade54d8004855b25e400242ab96e60012154c61700090a7e57d8004852f167c0024295962a0012146c89500090a26233800485072e9400242818f66001213fc6e1000909f63e0800484eb1e9c002423184620012138c7cb000909be3c4800484db3d8c00242659126001212fc7b9000906ae0d5800484b319ac00242539ebe0012128c9430009093668e8004817302e400242498f920012123d00900090916259800484830a54002423b9e4e001211bc8e5000908ce5a28004845f137c002411b82360012114c7a10009088e7d88004843f3dc4002421b9e7e0012108cec9000908366d8800484173bbc002420997460012101cd15000907fe73e800483f73ac400241f99cd600120facdd1000907be486800483d3367400241e79b4600120f2c3a30009075600d86de83a70f6400241d193b600120e6cbbf000907265c78004837f1e1400241ad8e1a00120d4c2710009069e1408004831f006c25541898f1a00120c1c797000905e625d800482ef1c140024175897e00120b9c707000905c6384800482c31c44002415f80361d0a0adc6e500090566371800482af13bc00241558f16001209dc27f000904de25a8004822329dc0888005021a1b845df8b15026329940064111800a2bcc00286e1177e09fc760829b1f9e00341bc83a88203001417f86e1177e1fec0808f4d09aa0a6c3e54101800a17c4083821f09fe05cc4ac8c7302760a7c60140478b4619442c18046816b0014370830711b60c5a01bc79f0009006e37780058202001401b8aba800b001405a803102620b7a002c01b000a000c550822d111a124205ac01b000a000c55081a3016a00140018aa10036233a05aca91159e0444323813114ee03cc591879312361d8c3b98937016a0a62098c00500062a8400d87f6816b0d9420380051046006c236843f07c60c6405a411195b200140018aa100360e245d840b5848202d201bc0050006006c01b8aa101932b641c48ad2806f032401b407781fe044201bc0051686006c56a8fd318122b5400d8fd300ee0a640188a3d04a229dc75983630262158c0aa85f90a7e19ec21080e500021e0c47c8c570d1e07c456084d90256142c01b8c3a826329dc51e8eb300363f4c5588131026e055c56085e105ba23d42494157803617b40ab88b70f06082c28e4137803600141d5813702b22a4448d8ac108da2c4c2f6897f02ae0a2c45b87bd0a3904c653b8363147a3acc002880d00363f4c40b8acf0b1e1b5439e84d702b62b040b081310f021084072891b12462484589893706aa22645848ee702be2a4478a81c903e20fd4186817b14e5057e2368a6b13f6057c1f44161959e1cf436a8363000a205c00d83fb027a0eac09b80e51522246c49083db08da2c4c49b8b090c1a25fc1f48ee702bf048c147818111d5056e00d85e102b20b740d14159803600141fd813d075622ac0fb41318b0217b409841578cba157c568413787f6119409e4131914e074a080c00510b20402092c0331699040600280031542006c42e8ad515b20f141c4848a804f10f4690902e80430afc1618b0c8037006c002885702022b642c780271562006c3e884c1000a000c5508acf0eda0a64018880d143229dc0108265105e0d8c32f80f5024a28f416f80e507220bbc491892111a22c2437f86f7092a1fe40b48ac10bc204ac3f284dd0b7d049632f800315420d8c2c7882f0fa208b42fd826b0da21b2c5488677024a0e5c06a8a56824b11b4411880d1236248449b8b631466020442587d505f903d62c78fab01e9040600d80c915b200140018aa100422fa40028003154200c414c8abb004e2ac400d8acf14ee09945548363137a271c49b8925026208b41358a91015e208c236839707d20354079817b1f56199c0e64095976a0fa2013c09515b200140018aa102022864080803105322b64013800500062a8400d8acf14ee10741b1802107be197c548846d024a04dc07283d503ee27b41f08ac0826f17e451e822d0c0a31fc5d483ac824b2abc1e382df01aa09b2080c00515b2000c5508101087a00845d84101957600c414c8ad9004e00140018aa100362b3c53b8265083a0d8c0798397123624845898b091d6e008408082df045a221402b826b185e31fc0608a91023a048481d8dde820300140018aa1004e107414c84db00361f4409b8a3d02022b042f98125152210ac13a81a70f8904de0018aa1045a09ac63f8a1b1521049621f823b14d504061b18005159e15d445c8d0316a224042ed88d70d0e11bc61b40c990ae0012052c43b0ea9025600288570035009e00d800510ae00140018aa115b200847d588f5004d014e40f87c680771f143108aad065a1eea013c48d1541008600d885d0009006e56a80c9003600ec080813715760084002835914de3f3c0298095004e1b0c5f240959f9e3a442d783ef08c21d2c0b040539d2216b480c846080430494567809501922ac436a80a50e7a008400288090846006c09b8abb0202205c3ba803b053211d40c48a9106d6)) (q (ReplayFast.packedGroup 6 0x249480e8ac705be09ac5504045812600e40568ad51dba3ee201cca77008a2a44029840700062aec079863b150e0d8c05a809300e6031c101803900d20b7c1e9807a807309fc1468039018a2b74065800c80e7000c55d85d70bca2b0411f8a3c80a729dc05a8093150e09fc76e8aa100e608fc56080530cca0cfc391405380062aec2eb891b13220284391404580062aec022863b14ee02d40498a8700a62b0413385750bae28f4311807b80f62a82022c093086e0a040018a77016a2a1c55d827f05ee085414680531dba2b0455080730296035c10182cd010a011206bc27f04be05cc41e825b092a18ac3328b4b0651031e12f827d04b61254819839680670f8c24182c5006503162c382c6816b03e4049405384fe0a3456e831b00a60032050c04904fe1c5438c84c90b6a372a049cad917de0422042c27f1636064c00681cf03520a6c05082b080f73b7410a8ab9000609fc146823f00ae01d40b7811d018a031c1634075829e07b44c6405387060b1a023c43d03ce34847f7837903f60032022c07b011606340e740378276097a019c1d512e100be0e9845d062100862e780cb0291000e010800304fe00bc2fd807500060084017865f0bf6090402380ad18622d0c151811309aa00da017c08500660084101802f04fe03d412f827d058e0b3c111838300a500ce04280210006011c13f8045015a2b540198fb8810b011c01080ad169901d615180fd0b46021410c80d70289014e3a7875b04fe09d416c40458b0217c432b869b010a12bc5a48045185500de28d800d055a0a6c0d48036808b173409f819a80670084019802f000609fc17f81cd01121354118871d00fa1c642b5832d132a1d3c045851d0d3e263201bc7bb064e0ac2017c2f7004301d456c802100a6011456a84e100a600dc0888387005e000c116810108aa1232029c02f00422b640888387006e2ff40298002806f00bc010803680a70bfc001827f0e2a0c1c38c872d09aa17c42c0898705d20b641c280fb191616b434d82ab0a3a05dc3ad4037812609fc0e6803700a606a47a688c3100d024e38a803784fe1c6400182ff039a231c05a84d4805f00840178ad9006e2ff2042c5831636076c08d800c805f000c2fd827f05fe09ec01b810705e200bc04985830b46194406b8629010a078c2b786c8820f09fc0e6827b0f9e00bc58d800c81fb168c32886ca81730eac1a040b59186261a03ac07500050086001802100eb03f4023c2ff000700c40014045844e02d2001c04500062b6403a8073008e02e4067c141040502e6001804515b202e403a8073070e09fc0e680f5058e011c10189d7019e0e1414d82cf1d81033e32b80cf018a30ac25c89a0808f08c43cc827f04ea3d6c16c804681eb09fc0e685831e9a080c13a40b9826e0b0c13782030b062f0c12582c680eb011456c8a7704fe073409d825f04ca06fc11185831a760d9a023c27f1b521a7428e400380420bdc5438003168628f4083865f01722f4c56980f50a462ac4101842b05be29dc150804715222b04236812b0bc22afc09a8a01125207f401e893900e9041e01080f9824a2d0a05cc2c304560a04059c1bf0a39011e2c185ed03b101164158047016602e4088802104b601241738a87147a30741b180d31236011458983c10516038413f81a9034e08841388f4d09aa07bc11a82ee816b09fc18380b5062e1a9426a40b984f6011e0598021008e09bc13f81cd1d820a6c7a6800d0172135440280cb100d02e613f80b500a61c62023c0b3004209bc13f81cd1d8200bc14d8583008e19442d18f8f001902ce010810881473d3416487ed001a181c0c8869b0c51024e13f8107036e00ba010cb4315b20084672405384fe097c0d6875102f21c3a017c1ad0172088a010c02110b202f2010cad906de04441738387102e107c051825b150e28f460e892312422bdc4688a331422215c56a813900a62ac442c81950eba05dc1808001106605a430585830c922b042d781f70bc203e4418802f022e11bc2388093007a06bc0598b7b00420bea0cac34904fe05cc0ba8275173e2f941678f4d0e7215a4111808b0ca21a4c0ca862880a7096c5438c1d1246234448d8b1306c611dc09c8ab110b219840e58177060205a42c18ac10b5e04ac2f089c301aa014a0e5c27f02e605d447a8661060e09d45cf8be5059e01dc39c8569044601ec0c881ca8273216411340a386de044440b82e7150e28f4051885919ca1e0457b8a111246234448d8b13083e097c3ae883304be000413f82ab04de2ac41ac82b902722b042f68558827304ac09c80f8814704441b78ce505ce2a1c13f82ab0592097c51e826f06b2028c463829b0fb221645688c3305d609c2051c27f035a05d415582c9060e0d8c40b8049001a01dc0c88199152211b442c88f50472072c560807b0146270c11287e7125619dc3d48590833310a40cc436f95b200dc6724367861a0032002c48500090d866f6800486a313dc00240ad815a00121a5ca4f00090c6e2098004847f0c6c002401b803608fa1a3c54500090a1e1438004860f0c1c00242a3854600121a1c3a70009089e1138004867f411c0024025804a0012176c2ed00090cf630a80048673105400240fd81fa0012199cc6d00090cc658f800485ff0bfc00240c381860012191c5a500090c664938004861f1104002430d8c9a) (ReplayFast.packedGroup 6 0x168201cc13700322d3401bc155076e05cc6d4804c80332b640018039006e00641168073061e013c0d0810300ca108c55d84d90c8e014c56a876f15222b0440e8575106628444c48885185e3224612404f803201cc42b8003061e013a039c01900e6000c144801880e703dc0018039045a2214002803680cb00e41168885006e0c0c3658bb9028219d2002c057185e0014039404f809e136456a80538072221401b836d0ac631dc2a1861d0ce9013e01c888515aa0db42b1807c803300dc0278019157628f4073805300ca2b042ed85750c8e01e43fb8a9108461dbc740406580ea00e42684053800600e403a8ad500ca136401c853f0002014a03ac857003200e403a8ad480cb158c2f98bc706ba1fa403283cd060101f65e3800110f501d6001829f04361014034c32d0df100660278039006e01d451e8a7715760c54210864700322b54034803105bd01a655d8a7709a22b0413385db0aea0dec23d876f152201a41d58756803300dc53b8421009e28f418a8abb007201d42b186590656248c5928019158217cc1818bc716621b1c000803a80a700e42b18053006e098429f81ff1716062403e86cd03d61f0a03ac857102e013c01c8037147a2b5453b8abb062a158c21086590656248c57b8b251422006430d8ac10eba17cc5e3887a809f013c001808509b200e401b808b00ea00e432e85f9045604dc28186b90f5614743a88210811700e41138ce480eb17e4177826d1002161403a40858072089c67284d0810728f4018828480eb0a3408b403995b200e402b885910c62b5404b800280732b640018075007221ac01b813b00f2013c51e8abb15820a6454880190aea0dac207881d130a0d542c686d30eba05c2027c13b028e013c4018fcf075101d656c8037007228f453b829915820804421403980722b6201ac577077a166c0308063006a254c0c74039807204ec431885915aa004414f82870a39013e09d82b6807300c400180370c82136c16f803914ee108451b8a3d150e2aec1008c21050a0d8c2f288ad153a30e43fa85790aee248c57b80711252005c44c8a11024e0ef429881b5031e023c4a8895511aa08f40c3403997fa087c01b835910b200440de8672806f00dc01c88f515b2013c24684d1110a23d40188c2f075a071c05d404f977a339201cc0a5006e2b6451e81a30062013c56a803910ae189c02ac4d104d100e63308039028e01da027c03111ea089c2b1853f00ca0c04366868f009e09a2029c1570a7d00de04880a5006d00ee1ae8153011500de018800300a600ec2c784db05be00dc56c8a3d14ee2a440bf8a870c7203b42f2804914fa20742888d11072621646108a9d2046218c3b3877912361fe42bb8929139621dc28a88e1126e346c4ea89e512b61d24266831f02be1c7a01bc2df00a600ec56c8a3d14ee2a4407685e51646218c4918ad5164a00dc124405395b22164431810f15a9013e0cc82cf0326066428d842900a610cc0068c73009e0acc12783f480a7064c28d842902b60b4c1c0818b06ae015412783f6807700ec55d404d82b2147201dcad9026e00ec431828315a900ee0a38077079e00e609b82970b5e16141674037892a3c5a001c031000500ce41c80a110750086476820e8037257c63440038072000c0108084800700e40018aa100422b640298fae800700e4010803715b2000c01c8021003608b414e401b8042263200ac5a30caa1b2a001ca8714ee0d8c0018abb007200840298ad5147a0b7c00a8ab10bce006c32384210f0222b45288af7092a1fd450888330eba1dbc179401b94ee28f4001803915762a1c3138a9108120e4c56080210072134200ac0210072134426d8a7700062d7416f8a3d150e0d8c0248abb04fe2b0413385750bb604ac041864317da006c26484cf0e3a256c14589530d0236ec00a818e804300e4001827f015a024c01d80210406091a010c03b156200e45a180ad0f3202ac5f48a77083a000c55d80f3150e0d8c010802915aa182c32981130a4e20dc5608a910eba15d42ec85f70066246c4c283970b2e096c24a8264806711b4406893700660132021c46d0bb215d420e80f3203a27b448d8923025a24dc5928df7008500ee01c8b43015a2fa401080ab045a01d2010ca3d007202b45a1809300522b540558799150e000c55d827f14ee0b7c1b1841d1042246c490893700422ac412382030ca6149c548846d104610fc040819d03fa00fc2aa833b0139008653b8a3d0072000c13f803b0c56099c56e84d30be60c6c0108806807700e45a180ad0f3202ac20e8029150e000c55d827f0a4e20dc548803b08da340c56040ad95b2215c5a1803915aa0d6415c84908143194c101409383062eda042c231131a03842d1851c80f706a40fa4075800609fc146888500ae30bc039c0c1023900de01b827f027606b429e80530fee038438740538e2a014c2b1825105520c5a017c157005d01a65c580b880a709fc38a84a8807300e4049827f03f2011c7dc8ad4808b10dc15f821c8073024c01c80ad15aa3ee40298039012629dc0018abb150e0d8c022863b1562178c17b841d01e6031c10180b5042a09fc03482df15720044560860100ea023465d825b046501a6001801100d1014e0498003157629dc5438363008a18ec01c8ab10bc60bdc20e80f3018e080c13f8b1b059e099424a859b131e))) (q (q (ReplayFast.packedGroup 6 0x19847c086cb09da1a3c0ad81a90555002e0018019006a3b7453b800b006e2a441b28799015e013c024800515620a6400885dd0996005c2568c871b72261433b8b170f9a022200bc003006e2a443cc800515621cfc02484cb003a177414c8edd0aa2007c03b8041040a005c35a8075135d005e001833b0e7e0124265801d06ca154433b86790f561ea400b89d1127e27c4491871f0e4e1f5c3f986dd07621dc40098094802f000c102805f0676154439f889912d2154c0dc88fb002e0e34160877105fa0e3c3eb40418006012439f85510996007403b85dd00ca054403e808113a227c448880630ee20214028849b00810146001877111f62594028401f80062aec01b8a910f320014558873f0092132c00e85dd05323b741b281510aa2014c03989af137226cc4c889250e2e244c4b28c511bb223ec24a801f00de0b0419d805f040a147c3b882fd0372096c06a822f17861472032c46b00c9010600180491136225c45080411bb225844c880890f521f543d582fd0cee097434a887e8113000c265873f13de3b7a042c003066a1ebc3eb40818006012403e89230e7e132c00e80130006132c2ee85510e7e02044b08dd905ea357c0204081800626440a18291051e0ecc342401381de004a03ec0030e7e132c00e85dd0aa225a44bd8dd911f6314400b80410582228445287711a7a019444d8335057a1ebc148832113d21f5a03bc00309961774317863f0d5625c44aa82f512c201d64c88b170b7617043fc8a7e80e7000c01b8a910f320014558873f0092132c00e85dd05323b741b2855100a601cc497893f13e2248c0018049003a0d94195839101de037412e887f10f2077c03a82050d6a19dc33c87ab09121ea43b887d680eb000c69e8065172d01ce001803715221e640028ab10996177414c8edd02a215444b48dd911f6005c03782050d6a19dc4c6406f800601044528d3d00ca225c5cb8335057a1ebc14888bf1259014e00184cb0bba18bc31f897112aa0bd44b589251b220cac12e84888023013c00c80351dba1e640058037015e2a440028ab10aa229dc5608053013e163c31d80f30bc60044248806f040607c455c89af137226c441b8313126e249438b8b010ce2059c0dc89cf183e18b428f826304ba017c0be827280df12444c681f117f1019609781e080a72aec001800509ae2b04771809f0be238947a0811b085e1a6c167800d0696080c6528807106e09341578255160a169c0b2833d0f4a2562027c005156229dc01a8477147a0a9c00c87991dba0a8420e8201006e2a4401fc00314ee0a641b1803105be28f40418071186a246c091803f007a2c4c11e813310fe0ee412e88b4809b0d8c071403788563d6c41d802f873e080a00cca590015004e13181668017002c01a8ad503ca00644c6861d03ca0554009803717ca14dc3384019805e002e01a8ad5001603dc00c400b8062000c56a8a77147a001455882a7006a2b6426b8a870016108432080e504021e0416b807112462b0409089b506b2004418087e317ca1da42a3851d0d6a14d433b820b0ba5002e0018ad914ee00d456a800b083e2a1c1b18a3d0cb2001455882a7021e2a4440e804d1236248c57b899111a22c945088053009e2aec3048b5d04d206cc03286392046308417085ff03621d9c2b987f9066e1142029ca3d000a2ac4024805280cb000c53b841f150e2ac41538a3d09ae2aec3048b5d04d2308478b857309ce33b42e7405380061d74180883300221aac56084cb1549013e1ac80050fc62f943b4804f059e06a40d380ff0146147411185370525013e0b08171008e05d40ad80770145013656c8a77006a2b54005841f150e28f432c8005104230741428abb04b6035419980470fda004430340478602088c0b04019800600141ac8c6308021e5455c400b827a002c00c4039848e14ec0b94019800a2b541ac8018806f2b540f2834306a200da01ac03117de2174017c003000a2b540aa81e506b21fa429b80a8803309ec0178ad48017000c1ac8005027a055c124827b062205d4184806f0e6e3d4a002c019006a009c01a80f7000600d4005822d110a00e400c80050155002e01a8019004e00d407b800314ee013c026804715761f4400c8799150e0d8c01a8057011210740298ac1011a096c72782b518e60d141528361042e002c0048171023a237c43087aa80a7000c02b809f18960ffc19687b4809f2174026c03515aa000c00c815500ae0d642dc8a9e808f000c1448035803200d40498047087a196c15f851c808f00c40018a77003200d4019842b15220d940558799083a012401c8abb00522b5451e831509b60b7c543828507d6246c4908af715822c4c49b8b6301b628cc1fe84d113f6346c3d6882308da0a44147884b01020fa40c08689134e26944d4887f11c222cc13187710ae100e600c8093045602cc5e94035806a00641298047003100d600c8edd009e28f455d863b009a006401c8edd009e1e6426d85b300622aec31d8a3d0bca29dc20e8201062a0b7c5438285153a0d8c0388923136230fc61c812711322c9401a404f80323b743cc8a3d14ee013c56082990bbe039420e820105ad013e09b8581043e0c64582822f04960742026c03104cd00e6018885d15aa0b7c01c801902aa07a43cc8f5b07f63eac51e8a77150e2aec54888fd08da246c49189371132) (ReplayFast.packedGroup 6 0xa540b681308023219c005400f819e2f4a006c02b0017001455040099686001601880030016001426b800d0026016c004822d004e16745588a8705da05fc00d881115220dac40e801f15aa1cfc3b7800f1582132c00e80191576191c2ec8575106600443788a0b073203c406f8497126e0d542aa83e50dba211a00cc0090016004c08685fb0609003e0078018803f004c00480bc8037004c005802715b1004e00f801b15aa28f40098009001601e43fb8a91063a1dbc40e80211582163455d80090006002c03c800d131a1ed42d1869911fe31cc0a6819f092212045c586bf065a0c1408a833880430034268401b80360026004801f801a002c56c8af9005e2aaa004c003001a002c002813b10c62b5410d835908021e541528361003e0024119401f8006002c10d800d000a0d642008795054a04ec19980470b060c3200dc00b000a04ec1ac81ab02c612440438c4100b200941d4400d801a002c01a806c801b006c42b800c8037215c42c800b000a2b5409d833304360d640d5801b0486008c0128330803701a40014013814a002a006c00300160a5409d800515aa05b41a58233001a043418283770645004600185d90aea132c3b7864714e217dc54b8db71326206440d835318d1002e009800b0022150200cc3030aba1b2c5dc8c790ce9005e00d8dca802700c40018a3d001600440028ab114ee2a1c00b80131576007c56c8799083a006200fca3d00262aec00b800b0022191c26882668027000c53b8a3d002e0394543836305be001455880130e7e0044024800b09ae11dc00780d31582132c2f08d7705220a3c00f841d023e07cc0fe8889115e26b40108ad9006e2f4c5488203017e0074305887912ee1a2c131803d00c2126c2e0899111010086001841d01ca01243c0860d0ede246c57b84730f2626441fe86350c92113c2e0401f8006001455884d7001e2b042f084cb01a6012406487811236264476f85890b81005e0018a77150e28f40058011000a2ac4055804115b22a4420480171576006615d84d11581005e001800b01562b6453b801100822a442048a8706c60b7c0028ab100261cfc51e804909ae11dc2c7800f01a62b0426585e11aee0a44033876f003a005c04189ed023e248c0eb801e802f000c6bb828f0bc2132c40e8409009203a406c801710fe232c4b08a0b106613ac4cd8931013608f2009c03114ee002c56a802915b228f432c8011000a2ac423b8a870026107c00c80e50f02248c5928021157609dc45686470bfe21c424b82e314521d9c4704021800629dc005802915b21e0448d8b130022001455884d7001e2b042f08359007500660058013147a00440208055000600440208a9114ee002c56a802915b2004c20f8a87147a19640028ab109ae11dc00780d31582132c2f08019010627b4491846b08d2007e4688b5e803328f40698ad500522b6453b865901d2036400b891b05a228ac43840178006012458989910fc2346c2df85c1051e15ec3458f551359004e0058ad5003e00460188003001600145588011045a2a1c53b8017004200fc42b8ad901261eb43e8804904d62a44411846d00322aec0798013008615bc1a786771096287402686d116022b043158594809b08b45e38a2480870d5c0584013800603cc23688230e7e1eb41b180490baa157456084cb0aea029c00e86830086013448d89850026059c4d1825d069a2bf45da893b025a22c2026cb170111010e2ba80f3083a0d8c61f864500850066049822d000a17ec00c865f03ba15bc368403f8f323192010c00b009e004200bc0ab15b2215c02740118062000c51e8a77000a2ac400584d708ee2a1c16f801115b200a43cc80ab054200cc56a842b1522000c23688230e7e1eb420e836300920cac0fb89ed1236248c57b8ac10242049c091893716c625a41fe8e350906212c0c086770d122de42e889a70a961754068887e8023000c53b8a8706c60b7c51e8049000a2ac400584d7002207c447a878101ca108442b891b1246013456a8b13162e23445608021007e014455d8277115a29440ae8e4700e2005c3fc84e709ba04cc1dc872480a317b407585d0807f1a3c360830117c9008600086c517c9004642b8003102e29dc543836305be28f40028ab115aa00443c080e50842246c4918af7162623445928a11007e2b040108abb04ee22b430d85ff08fe005c24a849f092e0924099876708de2dea010c00315aa002c16f8a87000a135c0108a9114d604840e2403f800626440728049099604ac2f081f70fca1f842df847f002e11bc01e828f0afa2c32010c003001617b41ac80c3000a135c01080010ca204645f2851d0d721d6475c85d116ae0fe2010c5810bda08e436886cb1f02045c2b481d90d2e01fc16a851c80232b541ac881714ee2a1c1b182df147a01240028ab1001611dc0d1841f00222aec5ae82771042246c4918921162624dc5928a330bfe095c548846d14d600fc68d83e90906048c0c2802110fa237402e809904c6216c17e401180062b540d1841f0092001455880111582132c09585e100a22a4423684bd14d627b405b8929125e03a449c897b090616fc2e0857b0d0e21f2028c35904ad013e1168c7c8083002c313403b883e20ac23b812b05ba07dc5f8845507ba11ca00fc15704b215a427c803a8033044c151401783fa348a008c5ed0b02)) (q (ReplayFast.packedGroup 5 0x2b54006806102760194025834b046e013418080430056131c02c819707f10046000800b00a211245c4400f800201dc006c0130001000e02d80018062002400080030fa200340198093001e004403980750cce20dc10181bf0b460054366805d0ade021c02b87aa8023002c53b8a8700020034022805f12462c9400f8033002218ac5e5883502b208240b88495059e00941c18128802300240678836801f000400682f9106e2f2c0ac8228801b002c43480038012002c001800115aa055441c81e5005229dc543836315c21044008801f00be01bc103807312462b0444c80cd00aa1efc03c800d001e05ec16d880307f100460048ad502aa20e40f28cf3038601e43b48333041200ac5d982cf09f601b2001c00b00022b540aa883900522a1c5708a7708961fac0018a908003002c56c886515aa004456c8a870036002456a8001156200745608037005a005c0108993009e19dc01c4021801629dc1b18ae108222bc45808a0d0cca01c4011825b092a01040b081bb1665005e0058009004200b401b8a7706c62b842088049007a00ec41680471252264c109804f002e113c4d3803f1b4e01c2023c00b14ee0d8c570841100922bc4479805300ce011a01cc0091319007600484d0803700740ab82491fa6006a00cc06100ca0d2c0fc4017802e0062007c00f00710036007807a800700640358002800f001c0064079801e0d1a002c00508a501de082800c80eb05140064073800a0692038c2790031016e02d800c80df12b400c406d81820032034c2cb0019019e1e1801880cb00340b6800280c71a440064061852a003202fcac700310176442800c80b31cdc00140578e6a000a02ac9cf0031014e1b4801880a340c4006404f800636fc00c404d801e08ca025cfdf0019011e6118002808707240064041892e006201fc6db000500f63218018807718c400c40378aea006201ac04b001900be00784c2805b176400c402b80ae0032013c00506bd00962cc80188047164c00c40218996000a00fc0f300310076007801d0491000600683ed003e2e9c0008ae2803f00340018563110a100c363830309b10076197825880370034001827b009600b418582b280332aec007c01b000a2d0c00c800e803700145508ad910ca006c002800d15aa00645a1810b01f60d2c25285fb059e0aac0b886510b4603f43638c6102d61f7c172401b800a2a8456c8865000a003400c81b715aa0c045a185fb00360834167822316921da408c835b1e95006e0068019036e17ec19982ab0446356a008c01115b100660028fb9000a004456c8b4315aa07940aa8b050cd205643b481ef0381004e001800d15aa) (q (ReplayFast.packedGroup 2 0x4ec41b8bcb045e00bc01a80070d6e263200ac0110039004e000800300120044030804300d2091419280270406168c031400b8002002c006823b1f7d003e000800b001a01442248fbe801b00440008003001e2b54014800d002500460058869006200040018ad50022003400c8013800a0142006c00106ea) (ReplayFast.packedGroup 1 0x18800100060024008800f00a2002c00280cf000600040088009002a00343e88051001e002c00280130126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h95 h116 h122 h123 h124 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2942 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,Z3855,Z771,Z771⟩,Z1503,(R Z2270 u124 124)⟩,⟨⟨(R u7 Z305 7),Z3323,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z906 84),Z4042,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u64 Z1616 64),Z2392⟩,⟨⟨Z476,Z3517,Z476,Z476⟩,Z1113,Z1862,Z2574⟩,⟨⟨Z609,Z3703,Z609,Z609⟩,(R u121 Z1279 121),(R u121 Z2093 121),Z2781⟩⟩,⟨⟨⟨Z61,(R u57 Z3117 57),Z61,Z61⟩,⟨Z797,Z3884,Z797,Z797⟩,Z1519,(R u101 Z2311 101)⟩,⟨⟨(R u71 Z363 71),Z3351,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z952 84),(R (R Z4076 u60 60) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,Z1728,Z2427⟩,⟨⟨Z493,Z3568,Z493,Z493⟩,Z1151,(R u37 Z1906 37),Z2616⟩,⟨⟨(R Z650 u69 69),Z3742,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1331,Z2148,Z2802⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3211,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u1 Z823 1),Z3961,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1541,Z2345⟩,⟨⟨(R u65 Z415 65),Z3410,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1028,(R (R Z4144 u60 60) u124 124),Z1028,Z1028⟩,(R Z1759 u97 97),Z2470⟩,⟨⟨Z529,Z3596,Z529,Z529⟩,Z1210,(R u101 Z1939 101),Z2659⟩,⟨⟨Z690,Z3778,Z690,Z690⟩,Z1365,Z2195,Z2839⟩⟩,⟨⟨⟨Z264,(R u64 Z3274 64),Z264,Z264⟩,⟨Z873,Z4015,Z873,Z873⟩,Z1559,Z2368⟩,⟨⟨Z450,Z3454,Z450,Z450⟩,(R Z1075 u69 69),Z1827,(R u121 Z2516 121)⟩,⟨⟨Z574,Z3652,Z574,Z574⟩,Z1235,Z2053,Z2757⟩,⟨⟨Z728,Z3820,Z728,Z728⟩,Z1462,Z2232,(R (R Z2906 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3010 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z775,Z3870,Z775,Z775⟩,Z1507,(R Z2275 u124 124)⟩,⟨⟨(R u71 Z330 71),Z3328,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z915,Z4050,Z915,Z915⟩,(R (R Z1653 u92 92) u95 95),(R Z2404 u39 39)⟩,⟨⟨Z480,Z3527,Z480,Z480⟩,Z1124,(R Z1868 u116 116),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z626,Z3710,Z626,Z626⟩,Z1290,(R u121 Z2106 121),Z2788⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3129,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z801,Z3888,Z801,Z801⟩,Z1529,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z367 71),Z3373,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z999 84),Z4106,(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1734 u33 33),Z2435⟩,⟨⟨Z500,Z3574,Z500,Z500⟩,(R u71 Z1167 71),(R u37 Z1911 37),Z2620⟩,⟨⟨Z659,Z3754,Z659,Z659⟩,(R (R Z1338 u92 92) u122 122),(R Z2164 u122 122),Z2806⟩⟩,⟨⟨⟨Z180,(R u64 Z3221 64),Z180,Z180⟩,⟨(R u65 Z843 65),(R (R Z3977 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1545,Z2349⟩,⟨⟨(R u65 Z424 65),Z3427,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1046 u5 5),Z4151,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1765,Z2483⟩,⟨⟨(R Z540 u67 67),Z3615,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1217,Z2022,(R u37 Z2710 37)⟩,⟨⟨Z698,Z3784,Z698,Z698⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2205,Z2850⟩⟩,⟨⟨⟨Z284,(R u64 Z3284 64),Z284,Z284⟩,⟨Z884,Z4019,Z884,Z884⟩,Z1564,Z2372⟩,⟨⟨Z454,Z3463,Z454,Z454⟩,Z1080,Z1839,(R u121 Z2529 121)⟩,⟨⟨Z581,Z3658,Z581,Z581⟩,(R u57 Z1245 57),Z2057,Z2764⟩,⟨⟨(R u71 Z742 71),Z3826,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1470,Z2241,(R (R Z2911 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u57 Z3014 57),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z785,Z3876,Z785,Z785⟩,Z1511,(R u37 Z2284 37)⟩,⟨⟨(R u7 Z337 7),Z3333,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z935,(R (R Z4062 u60 60) u124 124),Z935,Z935⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2411⟩,⟨⟨Z484,Z3533,Z484,Z484⟩,Z1128,(R u37 Z1876 37),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z632,Z3716,Z632,Z632⟩,(R Z1310 u58 58),Z2119,Z2793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3172 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z805,Z3943,Z805,Z805⟩,Z1533,Z2335⟩,⟨⟨Z386,Z3385,Z386,Z386⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z4111 u60 60) u124 124),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,Z1750,(R u64 Z2447 64)⟩,⟨⟨(R Z514 u3 3),Z3579,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1182,(R u37 Z1915 37),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z673,Z3759,Z673,Z673⟩,Z1346,(R Z2169 u122 122),Z2817⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z851 65),Z4001,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1549,Z2356⟩,⟨⟨(R u65 Z431 65),Z3437,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1058,Z4158,Z1058,Z1058⟩,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2487 u128 128)⟩,⟨⟨Z546,Z3632,Z546,Z546⟩,Z1222,Z2028,(R u101 Z2729 101)⟩,⟨⟨Z703,Z3791,Z703,Z703⟩,(R (R Z1393 u95 95) u123 123),(R Z2221 u123 123),Z2859⟩⟩,⟨⟨⟨Z288,(R u64 (R Z3289 u60 60) 64),Z288,Z288⟩,⟨(R u84 Z894 84),Z4027,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1572,Z2377⟩,⟨⟨Z458,Z3479,Z458,Z458⟩,Z1088,Z1844,Z2544⟩,⟨⟨Z594,Z3665,Z594,Z594⟩,(R u57 Z1254 57),(R Z2061 u103 103),Z2769⟩,⟨⟨Z758,Z3831,Z758,Z758⟩,(R (R Z1495 u95 95) u125 125),Z2253,(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u57 Z3110 57),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z791,Z3880,Z791,Z791⟩,Z1515,(R u37 Z2294 37)⟩,⟨⟨(R u7 Z342 7),Z3337,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z945 84),Z4070,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1724,Z2418⟩,⟨⟨Z488,Z3545,Z488,Z488⟩,(R u7 Z1141 7),(R u101 Z1892 101),Z2604⟩,⟨⟨Z644,Z3722,Z644,Z644⟩,(R Z1314 u58 58),(R Z2142 u58 58),Z2797⟩⟩,⟨⟨⟨Z152,(R (R (R Z3206 u122 122) u125 125) u128 128),Z152,Z152⟩,⟨Z809,Z3954,Z809,Z809⟩,Z1537,Z2341⟩,⟨⟨(R u1 Z398 1),Z3395,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4136,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,Z1754,Z2463⟩,⟨⟨Z522,Z3591,Z522,Z522⟩,Z1197,(R u101 Z1934 101),(R Z2646 u123 123)⟩,⟨⟨Z678,Z3764,Z678,Z678⟩,Z1358,Z2183,Z2833⟩⟩,⟨⟨⟨(R Z189 u67 67),(R u64 Z3267 64),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z859,Z4010,Z859,Z859⟩,Z1555,Z2362⟩,⟨⟨Z443,Z3445,Z443,Z443⟩,⟨(R Z1070 u69 69),(R (R Z4165 u60 60) u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2497 57)⟩,⟨⟨Z570,Z3642,Z570,Z570⟩,(R u84 Z1226 84),Z2048,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z716 7),Z3805,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1406,Z2225,Z2888⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3319,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z902 84),Z4032,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1609,Z2383⟩,⟨⟨Z469,Z3500,Z469,Z469⟩,Z1098,Z1851,Z2564⟩,⟨⟨(R Z598 u92 92),Z3674,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u121 Z1271 121),(R u57 Z2074 57),Z2773⟩,⟨⟨Z764,Z3837,Z764,Z764⟩,(R (R Z1499 u95 95) u125 125),Z2260,(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2943 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z772,Z3861,Z772,Z772⟩,Z1504,(R Z2272 u124 124)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3324,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z907,Z4045,Z907,Z907⟩,(R u64 Z1619 64),Z2394⟩,⟨⟨Z477,Z3519,Z477,Z477⟩,Z1117,(R Z1865 u116 116),Z2577⟩,⟨⟨(R Z620 u5 5),Z3706,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u121 Z1280 121),(R u121 Z2096 121),Z2783⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z3118 57),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z798,Z3885,Z798,Z798⟩,Z1520,(R u101 Z2313 101)⟩,⟨⟨(R u71 Z364 71),Z3352,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z958,Z4077,Z958,Z958⟩,Z1729,(R Z2430 u103 103)⟩,⟨⟨Z496,Z3569,Z496,Z496⟩,(R u71 Z1158 71),(R u37 Z1907 37),Z2617⟩,⟨⟨(R Z651 u69 69),Z3746,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1335 u92 92),Z2154,Z2803⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R u64 Z3213 64),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u1 Z827 1),Z3962,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1542,Z2346⟩,⟨⟨(R u65 Z418 65),Z3422,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1030,Z4145,Z1030,Z1030⟩,(R Z1760 u97 97),Z2472⟩,⟨⟨Z531,Z3610,Z531,Z531⟩,Z1212,(R u101 Z1940 101),(R (R Z2673 u20 20) u60 60)⟩,⟨⟨Z694,Z3780,Z694,Z694⟩,Z1367,Z2197,Z2841⟩⟩,⟨⟨⟨Z267,(R u64 Z3278 64),Z267,Z267⟩,⟨Z881,Z4016,Z881,Z881⟩,Z1560,Z2369⟩,⟨⟨Z451,Z3455,Z451,Z451⟩,Z1076,Z1828,(R u121 Z2519 121)⟩,⟨⟨Z576,Z3653,Z576,Z576⟩,(R u57 Z1239 57),Z2054,Z2758⟩,⟨⟨(R u71 Z733 71),Z3823,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1467,Z2234,(R (R Z2907 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3011 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z777,Z3873,Z777,Z777⟩,Z1508,Z2276⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3329,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z917,Z4053,Z917,Z917⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2406 u39 39)⟩,⟨⟨Z481,Z3528,Z481,Z481⟩,Z1125,(R Z1869 u116 116),(R Z2590 u116 116)⟩,⟨⟨Z628,Z3712,Z628,Z628⟩,Z1291,(R u121 Z2109 121),Z2790⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3158,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z802,Z3889,Z802,Z802⟩,Z1530,Z2329⟩,⟨⟨(R u71 Z368 71),Z3375,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1002 84),Z4107,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z1735 u33 33),(R u64 Z2438 64)⟩,⟨⟨Z503,Z3575,Z503,Z503⟩,(R u71 Z1171 71),(R u37 Z1912 37),Z2632⟩,⟨⟨Z662,Z3756,Z662,Z662⟩,(R Z1339 u122 122),(R Z2166 u122 122),Z2807⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3237,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z845 65),Z3978,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1546,Z2350⟩,⟨⟨(R u65 Z427 65),Z3432,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1049 u5 5),Z4153,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1773,(R Z2484 u128 128)⟩,⟨⟨(R Z541 u67 67),Z3616,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u84 Z1219 84),Z2023,(R u37 Z2712 37)⟩,⟨⟨Z700,Z3786,Z700,Z700⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2217 u123 123),(R Z2855 u103 103)⟩⟩,⟨⟨⟨Z285,(R u64 (R Z3285 u60 60) 64),Z285,Z285⟩,⟨(R Z887 u20 20),Z4022,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1565,Z2373⟩,⟨⟨Z455,Z3465,Z455,Z455⟩,Z1083,Z1841,(R u121 Z2532 121)⟩,⟨⟨Z583,Z3660,Z583,Z583⟩,(R u57 Z1248 57),(R Z2058 u103 103),Z2765⟩,⟨⟨(R u71 Z746 71),Z3827,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1471,(R Z2248 u60 60),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u57 Z3015 57),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z787,Z3877,Z787,Z787⟩,Z1512,(R u37 Z2285 37)⟩,⟨⟨(R u7 Z339 7),Z3334,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z938 u3 3) u20 20),Z4063,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R (R Z1658 u92 92) u128 128),Z2412⟩,⟨⟨Z485,Z3534,Z485,Z485⟩,Z1129,(R u37 Z1885 37),Z2594⟩,⟨⟨Z635,Z3718,Z635,Z635⟩,(R Z1311 u58 58),(R Z2138 u58 58),Z2794⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3183 u58 58),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z806,Z3944,Z806,Z806⟩,Z1534,Z2336⟩,⟨⟨Z387,Z3386,Z387,Z387⟩,⟨(R (R u84 Z1019 84) u116 116),Z4112,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z1751,(R u64 Z2451 64)⟩,⟨⟨(R Z515 u3 3),Z3581,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1184,Z1931,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z674,Z3760,Z674,Z674⟩,Z1349,Z2170,(R Z2829 u39 39)⟩⟩,⟨⟨⟨Z185,(R (R (R Z3262 u95 95) u123 123) u128 128),Z185,Z185⟩,⟨(R u65 Z853 65),Z4002,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1550,Z2358⟩,⟨⟨Z436,Z3439,Z436,Z436⟩,⟨Z1060,(R (R Z4159 u60 60) u124 124),Z1060,Z1060⟩,Z1799,Z2488⟩,⟨⟨Z564,Z3633,Z564,Z564⟩,Z1223,Z2029,(R u101 Z2732 101)⟩,⟨⟨Z704,Z3792,Z704,Z704⟩,Z1395,(R Z2222 u123 123),(R u64 Z2861 64)⟩⟩,⟨⟨⟨Z289,(R u64 (R Z3290 u60 60) 64),Z289,Z289⟩,⟨Z895,Z4028,Z895,Z895⟩,Z1577,Z2379⟩,⟨⟨Z459,Z3486,Z459,Z459⟩,Z1092,Z1845,Z2548⟩,⟨⟨(R Z595 u92 92),Z3666,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1265 121),Z2064,Z2770⟩,⟨⟨Z759,Z3832,Z759,Z759⟩,(R (R Z1496 u95 95) u125 125),Z2254,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u57 Z3111 57),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z794,Z3881,Z794,Z794⟩,Z1516,(R u37 Z2296 37)⟩,⟨⟨(R u7 Z343 7),Z3338,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z947 84),Z4072,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1725,Z2420⟩,⟨⟨Z489,Z3563,Z489,Z489⟩,(R u7 Z1146 7),(R u101 Z1901 101),Z2607⟩,⟨⟨(R Z646 u69 69),Z3724,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1319,(R Z2143 u58 58),Z2798⟩⟩,⟨⟨⟨Z154,(R (R (R Z3207 u122 122) u125 125) u128 128),Z154,Z154⟩,⟨Z810,Z3956,Z810,Z810⟩,Z1538,Z2342⟩,⟨⟨(R u1 Z402 1),Z3397,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1023,(R (R Z4137 u60 60) u124 124),Z1023,Z1023⟩,Z1755,Z2465⟩,⟨⟨Z523,Z3593,Z523,Z523⟩,Z1198,(R u101 Z1936 101),Z2648⟩,⟨⟨Z681,Z3769,Z681,Z681⟩,Z1361,Z2191,Z2834⟩⟩,⟨⟨⟨Z247,(R u64 Z3268 64),Z247,Z247⟩,⟨Z864,Z4011,Z864,Z864⟩,Z1556,Z2365⟩,⟨⟨Z444,Z3446,Z444,Z444⟩,⟨(R Z1072 u69 69),(R (R Z4166 u60 60) u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1818,(R u57 Z2499 57)⟩,⟨⟨Z571,Z3644,Z571,Z571⟩,(R u84 Z1227 84),Z2049,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z722 7),Z3809,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1418 u20 20) u60 60),Z2227,Z2889⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3320,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z903 84),Z4033,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u64 Z1610 64),Z2385⟩,⟨⟨Z470,Z3501,Z470,Z470⟩,Z1101,Z1855,(R Z2565 u58 58)⟩,⟨⟨Z599,Z3675,Z599,Z599⟩,(R u121 Z1274 121),(R u57 Z2076 57),Z2774⟩,⟨⟨Z768,Z3839,Z768,Z768⟩,Z1500,Z2262,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z2944 121),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z773,Z3866,Z773,Z773⟩,Z1505,(R Z2273 u124 124)⟩,⟨⟨(R u71 Z320 71),Z3326,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z908,Z4046,Z908,Z908⟩,(R u64 Z1626 64),Z2395⟩,⟨⟨Z478,Z3522,Z478,Z478⟩,Z1120,Z1866,Z2586⟩,⟨⟨(R Z621 u5 5),Z3707,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1282,(R u121 Z2100 121),Z2784⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z3123 57),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z799,Z3886,Z799,Z799⟩,Z1527,(R u101 Z2317 101)⟩,⟨⟨(R u71 Z365 71),Z3353,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z969 u67 67),Z4078,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1730,(R Z2432 u103 103)⟩,⟨⟨Z497,Z3570,Z497,Z497⟩,(R u71 Z1161 71),(R u37 Z1909 37),Z2618⟩,⟨⟨Z652,Z3752,Z652,Z652⟩,(R (R Z1336 u92 92) u122 122),Z2158,Z2804⟩⟩,⟨⟨⟨Z178,(R u64 Z3214 64),Z178,Z178⟩,⟨Z833,Z3964,Z833,Z833⟩,Z1543,Z2347⟩,⟨⟨(R u65 Z421 65),Z3424,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1032,Z4147,Z1032,Z1032⟩,(R Z1761 u97 97),Z2476⟩,⟨⟨Z535,Z3613,Z535,Z535⟩,(R u84 Z1213 84),(R u101 Z1941 101),Z2700⟩,⟨⟨Z696,Z3782,Z696,Z696⟩,Z1381,Z2201,Z2843⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u64 Z3279 64),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z882,Z4017,Z882,Z882⟩,Z1562,Z2370⟩,⟨⟨Z452,Z3456,Z452,Z452⟩,Z1077,Z1832,(R u121 Z2523 121)⟩,⟨⟨Z577,Z3654,Z577,Z577⟩,(R u57 Z1242 57),Z2055,Z2760⟩,⟨⟨(R u71 Z736 71),Z3824,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1468,Z2236,(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z3012 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z778,Z3874,Z778,Z778⟩,Z1509,(R u37 Z2278 37)⟩,⟨⟨Z334,Z3331,Z334,Z334⟩,⟨Z928,Z4057,Z928,Z928⟩,(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2408 u39 39)⟩,⟨⟨Z482,Z3530,Z482,Z482⟩,Z1126,(R Z1870 u116 116),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z629,Z3713,Z629,Z629⟩,Z1302,(R Z2112 u97 97),Z2791⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3161 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z803,Z3941,Z803,Z803⟩,Z1531,Z2330⟩,⟨⟨(R u71 Z369 71),Z3382,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1008 84),Z4108,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z1737 u33 33),Z2439⟩,⟨⟨Z509,Z3577,Z509,Z509⟩,(R u71 Z1174 71),(R u37 Z1913 37),Z2633⟩,⟨⟨Z665,Z3757,Z665,Z665⟩,(R (R Z1340 u92 92) u122 122),(R Z2167 u122 122),Z2811⟩⟩,⟨⟨⟨Z182,(R (R (R Z3258 u123 123) u125 125) u128 128),Z182,Z182⟩,⟨(R u65 Z847 65),Z3979,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1547,Z2351⟩,⟨⟨(R u65 Z428 65),Z3433,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1051,Z4154,Z1051,Z1051⟩,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2485 u128 128)⟩,⟨⟨(R Z544 u67 67),Z3619,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u84 Z1220 84),Z2025,(R u37 Z2720 37)⟩,⟨⟨Z701,Z3787,Z701,Z701⟩,(R (R Z1391 u92 92) u123 123),(R Z2219 u123 123),(R Z2856 u103 103)⟩⟩,⟨⟨⟨Z286,(R u64 (R Z3286 u60 60) 64),Z286,Z286⟩,⟨(R u84 Z891 84),Z4025,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1566,Z2374⟩,⟨⟨Z456,Z3469,Z456,Z456⟩,Z1085,Z1842,(R Z2537 u97 97)⟩,⟨⟨Z587,Z3661,Z587,Z587⟩,(R u57 Z1251 57),(R Z2059 u103 103),Z2766⟩,⟨⟨(R u71 Z749 71),Z3829,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1472,Z2250,(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3024 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z788,Z3878,Z788,Z788⟩,Z1513,(R u37 Z2290 37)⟩,⟨⟨(R u7 Z340 7),Z3335,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z4064,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z1712,Z2414⟩,⟨⟨Z486,Z3536,Z486,Z486⟩,(R u7 Z1132 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2598⟩,⟨⟨Z638,Z3719,Z638,Z638⟩,(R Z1312 u58 58),(R Z2140 u58 58),Z2795⟩⟩,⟨⟨⟨Z87,Z3204,Z87,Z87⟩,⟨Z807,Z3945,Z807,Z807⟩,Z1535,Z2339⟩,⟨⟨(R u1 Z389 1),Z3388,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4133,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,Z1752,Z2457⟩,⟨⟨(R Z519 u3 3),Z3585,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1186,(R u101 Z1932 101),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z675,Z3762,Z675,Z675⟩,Z1352,Z2177,(R Z2830 u39 39)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z854 65),Z4005,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1551,Z2359⟩,⟨⟨Z440,Z3441,Z440,Z440⟩,⟨Z1064,(R (R Z4162 u60 60) u124 124),Z1064,Z1064⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2490 57)⟩,⟨⟨Z567,Z3635,Z567,Z567⟩,Z1224,Z2030,(R u101 Z2736 101)⟩,⟨⟨Z705,Z3793,Z705,Z705⟩,Z1397,Z2223,(R u64 Z2868 64)⟩⟩,⟨⟨⟨Z290,Z3317,Z290,Z290⟩,⟨Z899,Z4030,Z899,Z899⟩,Z1579,Z2380⟩,⟨⟨Z460,Z3491,Z460,Z460⟩,Z1095,Z1846,(R Z2562 u58 58)⟩,⟨⟨(R Z596 u92 92),Z3668,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1268 121),(R u57 Z2067 57),Z2771⟩,⟨⟨Z761,Z3833,Z761,Z761⟩,(R (R Z1497 u95 95) u125 125),Z2256,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u57 Z3112 57),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z795,Z3882,Z795,Z795⟩,Z1517,(R u101 Z2304 101)⟩,⟨⟨Z360,Z3339,Z360,Z360⟩,⟨(R u84 Z948 84),Z4073,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1726,Z2421⟩,⟨⟨Z491,Z3564,Z491,Z491⟩,(R u7 Z1148 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2613⟩,⟨⟨(R Z647 u69 69),Z3725,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1320,Z2144,Z2799⟩⟩,⟨⟨⟨Z156,(R (R Z3209 u122 122) u125 125),Z156,Z156⟩,⟨Z811,(R (R Z3957 u60 60) u124 124),Z811,Z811⟩,Z1539,Z2343⟩,⟨⟨(R u1 Z405 1),Z3401,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1025,Z4142,Z1025,Z1025⟩,Z1756,Z2466⟩,⟨⟨Z525,Z3594,Z525,Z525⟩,(R Z1205 u20 20),(R u101 Z1937 101),Z2650⟩,⟨⟨Z686,Z3775,Z686,Z686⟩,Z1363,Z2193,Z2836⟩⟩,⟨⟨⟨Z259,(R u64 Z3272 64),Z259,Z259⟩,⟨Z869,Z4013,Z869,Z869⟩,Z1557,Z2366⟩,⟨⟨Z446,Z3449,Z446,Z446⟩,⟨(R Z1073 u69 69),Z4167,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1822,(R u57 Z2503 57)⟩,⟨⟨Z572,Z3647,Z572,Z572⟩,Z1228,Z2050,Z2753⟩,⟨⟨(R u7 Z723 7),Z3810,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1447,Z2228,Z2895⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3321,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z904 84),Z4034,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u64 Z1613 64),Z2388⟩,⟨⟨Z472,Z3503,Z472,Z472⟩,Z1102,Z1857,(R Z2566 u58 58)⟩,⟨⟨Z602,Z3699,Z602,Z602⟩,(R u121 Z1276 121),(R u57 Z2080 57),Z2777⟩,⟨⟨Z769,Z3840,Z769,Z769⟩,Z1501,Z2264,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z774,Z3868,Z774,Z774⟩,Z1506,(R Z2274 u124 124)⟩,⟨⟨(R u71 Z321 71),Z3327,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z910,(R (R Z4047 u60 60) u124 124),Z910,Z910⟩,Z1627,Z2401⟩,⟨⟨Z479,Z3524,Z479,Z479⟩,Z1123,(R Z1867 u116 116),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R Z625 u5 5),Z3708,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1288,(R u121 Z2102 121),Z2786⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z3124 57),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z800,Z3887,Z800,Z800⟩,Z1528,(R u101 Z2320 101)⟩,⟨⟨(R u71 Z366 71),Z3372,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z997 84),Z4105,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1732,(R Z2434 u103 103)⟩,⟨⟨Z499,Z3572,Z499,Z499⟩,(R u71 Z1165 71),(R u37 Z1910 37),Z2619⟩,⟨⟨Z654,Z3753,Z654,Z654⟩,(R (R Z1337 u92 92) u122 122),Z2161,Z2805⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u64 Z3219 64),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u65 Z840 65),Z3965,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1544,Z2348⟩,⟨⟨(R u65 Z422 65),Z3425,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1044 u5 5),(R (R Z4150 u60 60) u124 124),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R Z1763 u97 97),(R Z2482 u128 128)⟩,⟨⟨Z538,Z3614,Z538,Z538⟩,(R u84 Z1215 84),Z2011,(R u37 Z2703 37)⟩,⟨⟨Z697,Z3783,Z697,Z697⟩,(R (R Z1388 u92 92) u95 95),Z2203,Z2847⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u64 Z3280 64),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z883,Z4018,Z883,Z883⟩,Z1563,Z2371⟩,⟨⟨Z453,Z3458,Z453,Z453⟩,Z1079,Z1834,(R u121 Z2525 121)⟩,⟨⟨Z579,Z3656,Z579,Z579⟩,(R u57 Z1244 57),Z2056,Z2762⟩,⟨⟨(R u71 Z740 71),Z3825,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1469,Z2238,(R (R Z2910 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3013 57),Z35,Z35⟩,⟨Z782,Z3875,Z782,Z782⟩,Z1510,(R u37 Z2281 37)⟩,⟨⟨(R u7 Z335 7),Z3332,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z932,Z4061,Z932,Z932⟩,(R (R Z1656 u95 95) u128 128),Z2409⟩,⟨⟨Z483,Z3531,Z483,Z483⟩,Z1127,(R u37 Z1875 37),(R Z2592 u122 122)⟩,⟨⟨Z631,Z3715,Z631,Z631⟩,Z1309,Z2117,Z2792⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3166,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z804,Z3942,Z804,Z804⟩,Z1532,Z2333⟩,⟨⟨(R u71 Z370 71),Z3384,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4110,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z1749,(R u64 Z2443 64)⟩,⟨⟨Z512,Z3578,Z512,Z512⟩,(R Z1177 u95 95),(R u37 Z1914 37),Z2639⟩,⟨⟨Z667,Z3758,Z667,Z667⟩,Z1341,(R Z2168 u122 122),Z2813⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u65 Z849 65),Z3999,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1548,Z2353⟩,⟨⟨(R u65 Z430 65),Z3434,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1054,(R (R Z4155 u60 60) u124 124),Z1054,Z1054⟩,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2486 u128 128)⟩,⟨⟨(R Z545 u67 67),Z3620,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u84 Z1221 84),Z2026,Z2722⟩,⟨⟨Z702,Z3789,Z702,Z702⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2220 u123 123),(R Z2858 u103 103)⟩⟩,⟨⟨⟨Z287,(R u64 (R Z3287 u60 60) 64),Z287,Z287⟩,⟨(R u84 Z892 84),Z4026,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1571,Z2375⟩,⟨⟨Z457,Z3477,Z457,Z457⟩,Z1086,Z1843,Z2541⟩,⟨⟨(R Z593 u92 92),Z3663,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1253 57),(R Z2060 u103 103),Z2768⟩,⟨⟨(R Z754 u95 95),Z3830,(R Z754 u95 95),(R Z754 u95 95)⟩,(R Z1494 u95 95),Z2251,(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u57 Z3106 57),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z790,Z3879,Z790,Z790⟩,Z1514,(R u37 Z2291 37)⟩,⟨⟨(R u7 Z341 7),Z3336,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z944 84),Z4067,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1723,Z2415⟩,⟨⟨Z487,Z3540,Z487,Z487⟩,(R u7 Z1139 7),(R u101 Z1891 101),Z2601⟩,⟨⟨Z641,Z3721,Z641,Z641⟩,(R Z1313 u58 58),(R Z2141 u58 58),Z2796⟩⟩,⟨⟨⟨Z141,(R (R (R Z3205 u122 122) u125 125) u128 128),Z141,Z141⟩,⟨Z808,Z3951,Z808,Z808⟩,Z1536,Z2340⟩,⟨⟨(R u1 Z392 1),Z3390,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4134,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,Z1753,Z2462⟩,⟨⟨Z520,Z3589,Z520,Z520⟩,Z1196,(R u101 Z1933 101),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z677,Z3763,Z677,Z677⟩,Z1355,Z2179,(R Z2832 u39 39)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u64 Z3266 64),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z856 65),Z4008,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1554,Z2361⟩,⟨⟨Z441,Z3443,Z441,Z441⟩,⟨Z1067,Z4163,Z1067,Z1067⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2493 57)⟩,⟨⟨Z569,Z3637,Z569,Z569⟩,(R u84 Z1225 84),Z2031,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z713 7),Z3801,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1400,Z2224,Z2882⟩⟩,⟨⟨⟨Z291,Z3318,Z291,Z291⟩,⟨(R u84 Z901 84),(R (R Z4031 u60 60) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1606,Z2382⟩,⟨⟨Z467,Z3498,Z467,Z467⟩,Z1097,Z1849,(R Z2563 u58 58)⟩,⟨⟨(R Z597 u92 92),Z3670,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u121 Z1270 121),(R u57 Z2070 57),Z2772⟩,⟨⟨Z762,Z3835,Z762,Z762⟩,(R Z1498 u125 125),Z2258,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u57 Z3116 57),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z796,Z3883,Z796,Z796⟩,Z1518,(R u101 Z2307 101)⟩,⟨⟨(R u71 Z362 71),Z3341,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z950 84),Z4075,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1727,Z2424⟩,⟨⟨Z492,Z3566,Z492,Z492⟩,(R u7 Z1149 7),Z1905,Z2615⟩,⟨⟨(R Z649 u69 69),Z3732,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1322,Z2145,Z2801⟩⟩,⟨⟨⟨Z159,(R (R Z3210 u122 122) u128 128),Z159,Z159⟩,⟨(R u1 Z814 1),Z3958,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1540,Z2344⟩,⟨⟨Z410,Z3405,Z410,Z410⟩,⟨Z1027,Z4143,Z1027,Z1027⟩,Z1758,Z2468⟩,⟨⟨Z526,Z3595,Z526,Z526⟩,(R u84 Z1209 84),(R u101 Z1938 101),Z2653⟩,⟨⟨Z688,Z3776,Z688,Z688⟩,Z1364,Z2194,Z2837⟩⟩,⟨⟨⟨Z261,(R u64 Z3273 64),Z261,Z261⟩,⟨Z871,(R (R Z4014 u60 60) u124 124),Z871,Z871⟩,Z1558,Z2367⟩,⟨⟨Z447,Z3452,Z447,Z447⟩,(R Z1074 u69 69),Z1825,(R Z2511 u33 33)⟩,⟨⟨Z573,Z3651,Z573,Z573⟩,Z1232,Z2051,Z2754⟩,⟨⟨(R u7 Z725 7),Z3816,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1461,Z2230,Z2901⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3322,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z905 84),Z4035,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u64 Z1615 64),Z2389⟩,⟨⟨Z473,Z3505,Z473,Z473⟩,Z1103,Z1859,(R Z2567 u58 58)⟩,⟨⟨Z605,Z3701,Z605,Z605⟩,(R u121 Z1277 121),(R Z2086 u33 33),Z2780⟩,⟨⟨Z770,Z3854,Z770,Z770⟩,Z1502,Z2267,(R (R u57 Z2929 57) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
