import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2295883 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109961363914776) (lf 155653) (lf 155653)) (lf 58827831894059) (lf 118761551593620) (lf 8255135803)) (node (node (lf 11879456905) (lf 1695926) (lf 11879456905) (lf 11879456905)) (lf 132503030833297) (lf 105180088500219139439820828) (lf 3522845)) (node (node (lf 119859250970779) (lf 16643981391) (lf 119859250970779) (lf 119859250970779)) (lf 140200551866551) (lf 1925283) (lf 3178833)) (node (lf 123708011454621) (lf 1925325) (lf 69826438324327) (lf 3252619))) (node (node (node (lf 1122439) (lf 10469531676) (lf 1122439) (lf 1122439)) (lf 130304007577741) (lf 122060220711062) (lf 14093884496544902398014)) (node (node (lf 15944596496389) (lf 123157785346106) (lf 15944596496389) (lf 15944596496389)) (lf 169328146415636) (lf 121510330736797) (lf 3522857)) (node (node (lf 990879889489084556) (lf 136353804124246) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115624206496) (lf 128108608413863) (lf 3539287)) (node (lf 1400995) (lf 15906480325) (lf 62129856716849) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 11274838056) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 136903762026649) (lf 3350935)) (node (node (lf 47830836371475) (lf 138551351017536) (lf 47830836371475) (lf 47830836371475)) (lf 12550750362) (lf 105784551419033653416149022) (lf 3277117)) (node (node (lf 14966579355) (lf 139654620758136) (lf 14966579355) (lf 14966579355)) (lf 14228750533) (lf 7449976939) (lf 3514795)) (node (lf 10846892702916925472774) (lf 53331750395921) (lf 974931) (lf 1490951))) (node (node (node (lf 1695903) (lf 13423181896) (lf 1695903) (lf 1695903)) (lf 62125695639569) (lf 122060556427418) (lf 3293455)) (node (node (lf 119307817394327) (lf 123158724870216) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956063) (lf 1585320401457348688) (lf 3227973)) (node (lf 53330676293657) (lf 1477224663142154248) (lf 8389501005) (lf 3309933)) (node (lf 26940786663433) (lf 5704933395) (lf 25233924214) (lf 15436144742)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 65427317907479) (lf 16980476124)) (node (node (lf 14027202705) (lf 15436529766) (lf 14027202705) (lf 14027202705)) (lf 132504104607889) (lf 139103322218715) (lf 3326241)) (node (node (lf 6241394717) (lf 17046683727) (lf 6241394717) (lf 6241394717)) (lf 140200551833759) (lf 23891640356) (lf 3342673)) (node (lf 123708011454609) (lf 128657491869900) (lf 140203907735783) (lf 3449251))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (lf 1062944631225090188) (lf 119311441764505) (lf 17114710206)) (node (node (lf 46730922074117) (lf 138550948364346) (lf 46730922074117) (lf 46730922074117)) (lf 12752183446) (lf 8265136760400524181660) (lf 3178801)) (node (node (lf 4228128799) (lf 131956428636256) (lf 4228128799) (lf 4228128799)) (lf 581699) (lf 132506789404841) (lf 3195229)) (node (lf 303139) (lf 1695823) (lf 13577312605488510795824) (lf 3441023))) (node (node (node (lf 1207006482650996740) (lf 116559507521576) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12819226795) (lf 136903761928345) (lf 3514795)) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (lf 8389140539) (lf 123710025195679) (lf 3244351)) (node (lf 1318945) (lf 98531217785703672605851654) (lf 16040960235) (lf 3424613)) (node (lf 100617059377319) (lf 101553310987325458780586000) (lf 679987) (lf 12885426183))) (node (node (node (lf 1140957193) (lf 14362706006) (lf 1140957193) (lf 1140957193)) (lf 11216124835161333678096) (lf 53332555816989) (lf 3227927)) (node (node (lf 972865490711134356) (lf 138551887888456) (lf 972865490711134356) (lf 972865490711134356)) (lf 11732696719070832476190) (lf 123710025212121) (lf 3375433)) (node (lf 87046201075363972919820304) (lf 7969930299079227113608) (lf 139104127639725) (lf 3285391)) (node (lf 1333091880732508168) (lf 51132995625029) (lf 2040024) (lf 16644104312)))) (node (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (lf 129205167055019) (lf 12618104422856248573974) (lf 16980476124)) (node (node (lf 3422740499) (lf 17047142526) (lf 3422740499) (lf 3422740499)) (lf 417827) (lf 139103053766813) (lf 3211559)) (node (node (lf 121506840682651) (lf 126458065109076) (lf 121506840682651) (lf 121506840682651)) (lf 1581121) (lf 1892455) (lf 3473749)) (node (lf 2885984291) (lf 7315529805) (lf 140203773452463) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 131951865233436) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 136903762043081) (lf 3162371)) (node (node (lf 117108525703317) (lf 12885549120) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 1826911) (lf 3375413)) (node (node (lf 6375596055) (lf 131956831289446) (lf 6375596055) (lf 6375596055)) (lf 5167980613) (lf 136905372803273) (lf 3244383)) (node (lf 303109) (lf 909391) (lf 132507192107185) (lf 10200743943))) (node (node (node (lf 253969) (lf 131952670539816) (lf 253969) (lf 253969)) (lf 16040583343) (lf 1794139) (lf 3227913)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 532509) (lf 140202699612375) (lf 3408193)) (node (lf 53330676293663) (lf 1035941177416278150) (lf 1925291) (lf 3359079)) (node (lf 127005875298467) (lf 132505178579089) (lf 8121147479) (lf 1695751))) (node (node (node (lf 5435957257) (lf 16644407416) (lf 5435957257) (lf 5435957257)) (lf 106114751783081) (lf 68725987057749) (lf 3408153)) (node (node (lf 1269787) (lf 14362001487) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 1013431976714764496) (lf 3490121)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 139104127393965) (lf 3441009)) (node (lf 128104984289445) (lf 1531274456545771540) (lf 8523849851) (lf 17046757502)))) (node (node (node (node (lf 73735) (lf 11544002588) (lf 73735) (lf 73735)) (lf 97318390292621) (lf 999917878962077846) (lf 69827243532351)) (node (node (lf 1677893651) (lf 12482895930) (lf 1677893651) (lf 1677893651)) (lf 417829) (lf 139103322218701) (lf 3408169)) (node (node (lf 121506840682637) (lf 139652204838996) (lf 121506840682637) (lf 121506840682637)) (lf 1441187619047604256) (lf 1612353544697462822) (lf 3408215)) (node (lf 11476967587) (lf 7315628109) (lf 9372022478413690945710) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 11544100904) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 136904298930389) (lf 3252619)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 104466155389082) (lf 53332690001951) (lf 3506485)) (node (node (lf 12819112095) (lf 136355548954736) (lf 12819112095) (lf 12819112095)) (lf 5704818693) (lf 1117024664621465800) (lf 3408225)) (node (lf 1368103) (lf 1958095) (lf 1085498367919390896) (lf 11274616839))) (node (node (node (lf 9961593105864873607174) (lf 1491116) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688745) (lf 104576584825608357357961242) (lf 3162383)) (node (node (lf 1261025489527668744) (lf 13422420040) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1423205656265441308) (lf 1843297) (lf 3522881)) (node (lf 53328528777233) (lf 44535120437257) (lf 8389501035) (lf 3506535)) (node (lf 8486322024707295297670) (lf 132506252353681) (lf 2039929) (lf 14362001415))) (node (node (node (lf 9731940489) (lf 12886392896) (lf 9731940489) (lf 9731940489)) (lf 97318390276241) (lf 68725987057693) (lf 3522841)) (node (node (lf 102815008792731) (lf 15435874383) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117039) (lf 1013431976446263456) (lf 3244363)) (node (lf 106113677893785) (lf 876635) (lf 69826572574827) (lf 3539313)) (node (lf 1044928033423917192) (lf 121510599237781) (lf 8523833451) (lf 12215058456))))) (node (node (node (node (node (lf 286725) (lf 10201194520) (lf 286725) (lf 286725)) (lf 1342104577880973346) (lf 120960574849172) (lf 2072701)) (node (node (lf 14026940553) (lf 14228570196) (lf 14026940553) (lf 14026940553)) (lf 106114751733905) (lf 105181121531399715726917660) (lf 3178785)) (node (node (lf 1286173) (lf 16644694136) (lf 1286173) (lf 1286173)) (lf 140200551866543) (lf 15705358498) (lf 3211601)) (node (lf 106113677861009) (lf 1794255) (lf 69826438291503) (lf 3375481))) (node (node (node (lf 1237127) (lf 109961632350236) (lf 1237127) (lf 1237127)) (lf 792728653582860428) (lf 123709622509781) (lf 14093884496544365527102)) (node (node (lf 1946361877) (lf 126456320278586) (lf 1946361877) (lf 1946361877)) (lf 105015642742935) (lf 139103053717661) (lf 3195179)) (node (node (lf 990879889489035404) (lf 138552827412566) (lf 990879889489035404) (lf 990879889489035404)) (lf 106115624206496) (lf 1071984270166769830) (lf 3359067)) (node (lf 1351717) (lf 13758931085) (lf 62129722499121) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 109962437656616) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 136904298930377) (lf 3416479)) (node (node (lf 10256524826167014998022) (lf 139650862661696) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 104466155389082) (lf 105785658223678075989245982) (lf 3309885)) (node (node (lf 12819095703) (lf 139654889193596) (lf 12819095703) (lf 12819095703)) (lf 1630279) (lf 8255299691) (lf 3539297)) (node (lf 10847144907794593103878) (lf 62128917192777) (lf 974899) (lf 1491079))) (node (node (node (lf 1695919) (lf 1409103) (lf 1695919) (lf 1695919)) (lf 62126769446929) (lf 1810525) (lf 3326223)) (node (node (lf 119307280507017) (lf 126457259802696) (lf 119307280507017) (lf 119307280507017)) (lf 69823216705583) (lf 1585320401457348640) (lf 3211591)) (node (lf 53330676293649) (lf 1477224663142137864) (lf 13429788193594314408012) (lf 3162479)) (node (lf 26940786647049) (lf 6107619411) (lf 3080313) (lf 16107044871)))) (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 12618104422856248672326) (lf 2072812)) (node (node (lf 7674638256168252833928) (lf 16107618416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855234388183685070992) (lf 123709890977949) (lf 3359011)) (node (node (lf 6241361941) (lf 17047347326) (lf 6241361941) (lf 6241361941)) (lf 9371810785588751483038) (lf 23891312676) (lf 3375445)) (node (lf 8264866511433774596240) (lf 1679437) (lf 132507192058031) (lf 3473785))) (node (node (node (lf 22541129293829) (lf 117658213859356) (lf 22541129293829) (lf 22541129293829)) (lf 1062946280693858444) (lf 123709622509769) (lf 17114579134)) (node (node (lf 5704458261) (lf 139650460008506) (lf 5704458261) (lf 5704458261)) (lf 12282282134) (lf 9298167940976811344028) (lf 3244337)) (node (node (lf 6375612447) (lf 136354475212896) (lf 6375612447) (lf 6375612447)) (lf 680003) (lf 136904835915977) (lf 3244381)) (node (lf 2751766533) (lf 663631) (lf 1657386792661942320) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 16040452267) (lf 9150593986187843240136) (lf 3547567)) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (lf 483357) (lf 140202833862871) (lf 3277119)) (node (lf 53328528793629) (lf 98531217821735768159698950) (lf 1941739) (lf 3457381)) (node (lf 127005338443943) (lf 101553901283135817486237712) (lf 1666398940255895602) (lf 12886007872))) (node (node (node (lf 5435957261) (lf 15033794656) (lf 5435957261) (lf 5435957261)) (lf 97318524526761) (lf 68725718605909) (lf 3277079)) (node (node (lf 972861642219094152) (lf 139651399532616) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115691405495) (lf 123710025212113) (lf 3408201)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 139104396091597) (lf 3342703)) (node (lf 1333091880732491784) (lf 46734814781461) (lf 16712007896) (lf 16912449543)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 129205167022243) (lf 122610110881943) (lf 2089087)) (node (node (lf 82814444134824463330082835) (lf 105565599039546) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 417811) (lf 123709890928845) (lf 3227943)) (node (node (lf 121506572230805) (lf 131955623329876) (lf 121506572230805) (lf 121506572230805)) (lf 4362592305) (lf 65428391780391) (lf 3490133)) (node (lf 2886000675) (lf 5436448781) (lf 9372026984762366017742) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 136349911810076) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 119311441666201) (lf 3187075)) (node (node (lf 10470228117) (lf 13893107776) (lf 10470228117) (lf 10470228117)) (lf 8254873627) (lf 53332690034775) (lf 3391797)) (node (node (lf 6375858207) (lf 136354877866086) (lf 6375858207) (lf 6375858207)) (lf 5704851525) (lf 136905372803241) (lf 3277151)) (node (lf 95119098552483) (lf 1712335) (lf 132507192074417) (lf 10201653272))) (node (node (node (lf 385041) (lf 136350717116456) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 6376104027) (lf 3260681)) (node (node (lf 1261025489527685140) (lf 16643981379) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1024065) (lf 140202699579551) (lf 3440961)) (node (lf 18143888220177) (lf 1035945575865442438) (lf 1941613) (lf 3408231)) (node (lf 127005875364007) (lf 132506252353737) (lf 8523800679) (lf 1695879))) (node (node (node (lf 3288604689) (lf 16912842876) (lf 3288604689) (lf 3288604689)) (lf 132503030849705) (lf 53332555767837) (lf 3424537)) (node (node (lf 10404224882845128286226) (lf 14362992726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691372719) (lf 8302034753247350751392) (lf 3539273)) (node (lf 123705863954585) (lf 647245) (lf 1080994218401956012) (lf 3457393)) (node (lf 792726454291169416) (lf 1531270608053633044) (lf 8389615723) (lf 85772107743256)))) (node (node (node (node (lf 188423) (lf 12215091228) (lf 188423) (lf 188423)) (lf 95119232770189) (lf 122060287959190) (lf 69826975096895)) (node (node (lf 46730922074131) (lf 13893058618) (lf 46730922074131) (lf 46730922074131)) (lf 417813) (lf 123709890863261) (lf 3424553)) (node (node (lf 121506572181645) (lf 123159664394326) (lf 121506572181645) (lf 121506572181645)) (lf 106115624206496) (lf 16040927463) (lf 3424599)) (node (lf 1351843) (lf 14027432133) (lf 1974385) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 12215189544) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 123709622493337) (lf 3285391)) (node (node (lf 17044108140563) (lf 126456722931776) (lf 17044108140563) (lf 17044108140563)) (lf 12752216234) (lf 69825498701855) (lf 3522869)) (node (node (lf 14966595743) (lf 138554572243056) (lf 14966595743) (lf 14966595743)) (lf 97926090784102505085681668) (lf 1080992019110232232) (lf 3440993)) (node (lf 25841275035683) (lf 1712209) (lf 1085498367650955440) (lf 11275395112))) (node (node (node (lf 1433745) (lf 12483657786) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 14967087323) (lf 3211535)) (node (node (lf 84122774184073) (lf 13893173320) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 53332690051153) (lf 3547567)) (node (lf 53330676293661) (lf 1477224663142154308) (lf 8389533805) (lf 3359083)) (node (lf 1384489) (lf 8265082710607389065360) (lf 25233924214) (lf 14362402902))) (node (node (node (lf 10805715085) (lf 1491011) (lf 10805715085) (lf 10805715085)) (lf 132503030833321) (lf 68725718556749) (lf 3195163)) (node (node (lf 120409073885339) (lf 15436734566) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117023) (lf 1013430876934635680) (lf 3260747)) (node (lf 123705863938201) (lf 12175328519692063703106) (lf 62129856929839) (lf 3359091)) (node (lf 1044931881915957384) (lf 120960776315076) (lf 8523833435) (lf 102264782405656))))) (node (node (node (node (node (lf 286739) (lf 13892780056) (lf 286739) (lf 286739)) (lf 1342130966160039970) (lf 1761367) (lf 8389501021)) (node (node (lf 11879587985) (lf 14362787926) (lf 11879587985) (lf 11879587985)) (lf 132504104607913) (lf 105181121517887267174711324) (lf 3211553)) (node (node (lf 18143888236565) (lf 16912449615) (lf 18143888236565) (lf 18143888236565)) (lf 140200551866527) (lf 7315431461) (lf 3244369)) (node (lf 123705863905425) (lf 1925327) (lf 110620845065368920025317422) (lf 3408249))) (node (node (node (lf 1368199) (lf 10469629980) (lf 1368199) (lf 1368199)) (lf 1062946280693907620) (lf 119311441764553) (lf 14093884494345342271550)) (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (lf 104465886920854) (lf 139103053652125) (lf 3309867)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 12953452704) (lf 136905372803303) (lf 3391835)) (node (lf 2751766563) (lf 15906611405) (lf 1657386792662171728) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 11274936360) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 123709622395033) (lf 3449251)) (node (node (lf 10256777031044682629126) (lf 13422362691) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 532539) (lf 123710025195735) (lf 3326269)) (node (lf 14966579351) (lf 56630687899719) (lf 7449960491) (lf 3375461)) (node (lf 100616656707747) (lf 53331750363153) (lf 1007699) (lf 12482723847))) (node (node (node (lf 927837191354318982) (lf 1695916) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215908654132681310224) (lf 53332555817045) (lf 3358995)) (node (node (lf 720660063086346376) (lf 131954818023496) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823216705567) (lf 1585320401457250336) (lf 3227975)) (node (lf 87045020344130017658339344) (lf 110514274869385) (lf 139104396091627) (lf 3211631)) (node (lf 1333091880732508196) (lf 5839151123) (lf 16712007896) (lf 16107233392)))) (node (node (node (node (lf 1327238) (lf 126454038577176) (lf 1327238) (lf 1327238)) (lf 129205167038635) (lf 12618104422856248672278) (lf 2072796)) (node (node (lf 1543675923) (lf 16644489336) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320592) (lf 139103053766869) (lf 3457315)) (node (node (lf 85837127537679366701088780) (lf 117661971955796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9371810785588483047582) (lf 195720318058532) (lf 3391829)) (node (lf 1335331) (lf 5436448837) (lf 140203907735727) (lf 3506553))) (node (node (node (lf 22541666164741) (lf 123155772080156) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 136904298930391) (lf 140203706269886)) (node (node (lf 5704491029) (lf 12885450816) (lf 5704491029) (lf 5704491029)) (lf 104465886920854) (lf 9298154428528259072156) (lf 3309873)) (node (node (lf 2080595991) (lf 138553498501216) (lf 2080595991) (lf 2080595991)) (lf 1613893) (lf 136904835915945) (lf 3277149)) (node (lf 335909) (lf 647239) (lf 1657386792527724592) (lf 3506559))) (node (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 8265118743802991411352) (lf 3178761)) (node (node (lf 819742003801809030) (lf 15033172035) (lf 819742003801809030) (lf 819742003801809030)) (lf 1024059) (lf 123710025162911) (lf 3350935)) (node (lf 35736342749209) (lf 127008023060679) (lf 15906726059) (lf 3506533)) (node (lf 127005875314855) (lf 123709085556937) (lf 8523817079) (lf 13422362631))) (node (node (node (lf 2214731785) (lf 15436447846) (lf 2214731785) (lf 2214731785)) (lf 106114751783085) (lf 51133398294557) (lf 3326231)) (node (node (lf 972865490711134344) (lf 14227767375) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115691405487) (lf 123710025179297) (lf 3424585)) (node (lf 106113677910173) (lf 8560262138234951729288) (lf 139104396091565) (lf 3375473)) (node (lf 92919941079177) (lf 51132995510293) (lf 16712007896) (lf 16912539772)))) (node (node (node (node (lf 4630683653) (lf 139648178307096) (lf 4630683653) (lf 4630683653)) (lf 1053937981860438178) (lf 119311441649815) (lf 69827243663455)) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 139103322218709) (lf 3326247)) (node (node (lf 121506572230797) (lf 136353669906516) (lf 121506572230797) (lf 121506572230797)) (lf 4362592289) (lf 1612353545167495238) (lf 3539285)) (node (lf 10699336765825203077155) (lf 6241755205) (lf 8855513644349823500462) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 138548935098396) (lf 40134926016521) (lf 40134926016521)) (lf 4228243499) (lf 136903762043033) (lf 3195139)) (node (node (lf 14228324501) (lf 116561118134336) (lf 14228324501) (lf 14228324501)) (lf 94905178124557991190806554) (lf 69825498701915) (lf 3424565)) (node (node (lf 10805829787) (lf 138553901154406) (lf 10805829787) (lf 10805829787)) (lf 4899512325) (lf 132506789159081) (lf 3318163)) (node (lf 11275640994) (lf 1695943) (lf 1085498367919587504) (lf 10469212167))) (node (node (node (lf 253959) (lf 138549740404776) (lf 253959) (lf 253959)) (lf 1450033) (lf 8255168603) (lf 3326217)) (node (node (lf 1261021641035644936) (lf 16912449603) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8389140509) (lf 8265145767599913156766) (lf 3473729)) (node (lf 35736342732825) (lf 1646665) (lf 7584194667) (lf 3424615)) (node (lf 6715398561535624495238) (lf 123709085524113) (lf 8523800663) (lf 14227767303))) (node (node (node (lf 5436088337) (lf 17047060606) (lf 5436088337) (lf 5436088337)) (lf 132504104607919) (lf 68725987057741) (lf 3473689)) (node (node (lf 10404368998033204142098) (lf 15033172047) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691372703) (lf 1013431976714764448) (lf 3162443)) (node (lf 123708011454623) (lf 630851) (lf 1957999) (lf 3482023)) (node (lf 1044931881915957412) (lf 12544200348022960848916) (lf 8389615707) (lf 92369177608216)))) (node (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (lf 130303739125925) (lf 118761685827734) (lf 14093884496544902529118)) (node (node (lf 46731190509587) (lf 116560715481146) (lf 46731190509587) (lf 46731190509587)) (lf 3422855189) (lf 139103322218653) (lf 3457321)) (node (node (lf 720662262378037388) (lf 126458199326806) (lf 720662262378037388) (lf 720662262378037388)) (lf 12953567408) (lf 15638257831) (lf 3473751)) (node (lf 11476983971) (lf 14832771277) (lf 62129856946257) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 102265856147496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91277957943850287122169894) (lf 136903762026697) (lf 3293443)) (node (node (lf 47830433718291) (lf 131954281152576) (lf 47830433718291) (lf 47830433718291)) (lf 12752216218) (lf 69825364451415) (lf 3359035)) (node (node (lf 10671579287) (lf 139654083887216) (lf 10671579287) (lf 10671579287)) (lf 117111747322053) (lf 1117024664621220008) (lf 3473761)) (node (lf 56627600613411) (lf 53331750395977) (lf 1085497268139327664) (lf 1409031))) (node (node (node (lf 1695889) (lf 12886310976) (lf 1695889) (lf 1695889)) (lf 35737416572945) (lf 14832853147) (lf 3244303)) (node (node (lf 119307280507029) (lf 116561655005256) (lf 119307280507029) (lf 119307280507029)) (lf 69823350956091) (lf 53332690051105) (lf 3178821)) (node (lf 35736342700049) (lf 12101424440460528091144) (lf 7584194637) (lf 3391851)) (node (lf 26940786663461) (lf 5839167571) (lf 25233924214) (lf 15033171975))) (node (node (node (lf 11879456909) (lf 13423263816) (lf 11879456909) (lf 11879456909)) (lf 106114751766673) (lf 51132995575837) (lf 3244315)) (node (node (lf 120409073901723) (lf 16107044943) (lf 120409073901723) (lf 120409073901723)) (lf 105015911309487) (lf 1925351) (lf 3293515)) (node (lf 106113677893777) (lf 1695949) (lf 69826572574823) (lf 3391859)) (node (lf 1044931881915941000) (lf 990910679573102740) (lf 8523833403) (lf 105563317338136))))) (node (node (node (node (node (lf 548883) (lf 116558433779736) (lf 548883) (lf 548883)) (lf 1342130966965370923) (lf 65427317907527) (lf 1711436586065690716)) (node (node (lf 14027071633) (lf 15033876576) (lf 14027071633) (lf 14027071633)) (lf 132503030800529) (lf 123709890978005) (lf 3244321)) (node (node (lf 2214830101) (lf 16913129596) (lf 2214830101) (lf 2214830101)) (lf 140200551833775) (lf 23891640388) (lf 3260753)) (node (lf 123708011454617) (lf 1925339) (lf 140203907735787) (lf 3424633))) (node (node (node (lf 1630343) (lf 13892812828) (lf 1630343) (lf 1630343)) (lf 1062946280693907596) (lf 136903762043093) (lf 17114710238)) (node (node (lf 1677893637) (lf 136351925076026) (lf 1677893637) (lf 1677893637)) (lf 12752183462) (lf 9298167940976811344076) (lf 3457327)) (node (node (lf 2214846487) (lf 126458870415456) (lf 2214846487) (lf 2214846487)) (lf 565315) (lf 132506789404873) (lf 3178845)) (node (lf 2751766563) (lf 14832738445) (lf 1657386792662171696) (lf 3408255))) (node (node (node (lf 900812294115631238) (lf 13892911144) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745452199) (lf 136904298930329) (lf 3482023)) (node (node (lf 100615985504407) (lf 1695811) (lf 100615985504407) (lf 100615985504407)) (lf 4362559517) (lf 140202833862875) (lf 3211583)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 13355992209000642732074) (lf 3391845)) (node (lf 127004935774371) (lf 62128917192721) (lf 1007667) (lf 12483354682))) (node (node (node (lf 1187857) (lf 14228488276) (lf 1187857) (lf 1187857)) (lf 11216124826914795094032) (lf 68725987057755) (lf 3211543)) (node (node (lf 7969714099905612644488) (lf 136352864600136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11732417495893935505438) (lf 1585320401323032608) (lf 3342663)) (node (lf 87046200935750735069642768) (lf 8560262142083443769540) (lf 132507057873069) (lf 3244399)) (node (lf 1333088032240467976) (lf 1744981) (lf 2040040) (lf 16643981319)))) (node (node (node (node (lf 872488965) (lf 131951596797976) (lf 872488965) (lf 872488965)) (lf 102816082649251) (lf 12618104419007622332438) (lf 16980476124)) (node (node (lf 1812111379) (lf 16912924796) (lf 1812111379) (lf 1812111379)) (lf 483379) (lf 121510733455517) (lf 3522851)) (node (node (lf 88521223397517) (lf 123159530176596) (lf 88521223397517) (lf 88521223397517)) (lf 9371806279240076607646) (lf 195720318058532) (lf 3424597)) (node (lf 2617548835) (lf 6241787981) (lf 140203773485287) (lf 3539321))) (node (node (node (lf 40133852209157) (lf 126454307012636) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 123709622509721) (lf 140203706269886)) (node (node (lf 5704425477) (lf 109964048269376) (lf 5704425477) (lf 5704425477)) (lf 104465886920854) (lf 9298167940976408625308) (lf 3326257)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (lf 46734412161093) (lf 128108608430249) (lf 3211615)) (node (lf 2751766533) (lf 778319) (lf 132507192107241) (lf 3539327))) (node (node (node (lf 112160656195725) (lf 126455112319016) (lf 112160656195725) (lf 112160656195725)) (lf 16040452263) (lf 9150593986187708924056) (lf 3211529)) (node (node (lf 963857191877664902) (lf 15435874371) (lf 963857191877664902) (lf 963857191877664902)) (lf 8389091357) (lf 140202833862815) (lf 3375425)) (node (lf 53328528793625) (lf 963883583378350214) (lf 16040943787) (lf 3539301)) (node (lf 100617059360931) (lf 132506252353741) (lf 8121147495) (lf 13422878792))) (node (node (node (lf 3288473609) (lf 16107536496) (lf 3288473609) (lf 3288473609)) (lf 132503030849709) (lf 53332555767885) (lf 3375385)) (node (node (lf 972865490711117960) (lf 14228774996) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115691405471) (lf 123710025113761) (lf 3457353)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 132507057627309) (lf 3408241)) (node (lf 128104447402121) (lf 1531274456545771588) (lf 16712007896) (lf 17046683655)))) (node (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 1053944579064422562) (lf 122060287959238) (lf 69827243663423)) (node (node (lf 15944596496403) (lf 109963645616186) (lf 15944596496403) (lf 15944596496403)) (lf 3959840787) (lf 123709890928797) (lf 3375401)) (node (node (lf 121506840682645) (lf 138552693194836) (lf 121506840682645) (lf 121506840682645)) (lf 4362477601) (lf 1612353545167495206) (lf 3359063)) (node (lf 11208532131) (lf 7315497029) (lf 9372026984762365821102) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 139648446742556) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 123709622493385) (lf 3227907)) (node (node (lf 14228357269) (lf 117660629778496) (lf 14228357269) (lf 14228357269)) (lf 105015911211163) (lf 69825498701911) (lf 3473717)) (node (node (lf 10805829783) (lf 139653412798566) (lf 10805829783) (lf 10805829783)) (lf 5704884293) (lf 136904835670185) (lf 3375457)) (node (lf 11544076450) (lf 1827023) (lf 8892402629997261095088) (lf 10470088732))) (node (node (node (lf 385055) (lf 139649252048936) (lf 385055) (lf 385055)) (lf 35737416622121) (lf 6376087579) (lf 3178765)) (node (node (lf 1261025489527685128) (lf 17046683715) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1024029) (lf 9371954918371161129118) (lf 3506497)) (node (lf 53328528777241) (lf 44535120453641) (lf 68727060930667) (lf 3457383)) (node (lf 8486285992611741450374) (lf 132505178546321) (lf 7986798679) (lf 14228185172))) (node (node (node (lf 5436219409) (lf 12483739706) (lf 5436219409) (lf 5436219409)) (lf 106114751766697) (lf 53332555702301) (lf 3490073)) (node (node (lf 10404369013426501148690) (lf 15034081376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117047) (lf 1013431976714698912) (lf 3195211)) (node (lf 88521223381137) (lf 876621) (lf 62129856929895) (lf 3506545)) (node (lf 8560081976655523119240) (lf 1531274456545656852) (lf 8389615675) (lf 11543969816)))) (node (node (node (node (lf 581639) (lf 105563585773596) (lf 581639) (lf 581639)) (lf 130303739125901) (lf 999917878962077846) (lf 14093884496544902529086)) (node (node (lf 5704425491) (lf 117660227125306) (lf 5704425491) (lf 5704425491)) (lf 303125) (lf 139103053717709) (lf 3506473)) (node (node (lf 990879889489084564) (lf 131955757547606) (lf 990879889489084564) (lf 990879889489084564)) (lf 12953567392) (lf 131407277777063) (lf 3490135)) (node (lf 1368227) (lf 14832738501) (lf 62129856946225) (lf 3506557))) (node (node (node (lf 92919001391241) (lf 105564391079976) (lf 92919001391241) (lf 92919001391241)) (lf 11879702699) (lf 119311307448473) (lf 3326211)) (node (node (lf 47830836387863) (lf 136352327729216) (lf 47830836387863) (lf 47830836387863)) (lf 104466155389082) (lf 69825364418591) (lf 3244349)) (node (node (lf 12819095707) (lf 138555109113976) (lf 12819095707) (lf 12819095707)) (lf 13691846853) (lf 1925227) (lf 3490145)) (node (lf 56628003282983) (lf 62128917192781) (lf 1007735) (lf 1409159))) (node (node (node (lf 1433735) (lf 1409091) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 14967070875) (lf 3260687)) (node (node (lf 88520954929289) (lf 117661166649416) (lf 88520954929289) (lf 88520954929289)) (lf 69823350956079) (lf 53332689952801) (lf 3195205)) (node (lf 53328528744465) (lf 1477220814650114056) (lf 68727060930637) (lf 3457387)) (node (lf 22542605918217) (lf 6107603027) (lf 25233924214) (lf 15033491552))) (node (node (node (lf 10805715081) (lf 1491023) (lf 10805715081) (lf 10805715081)) (lf 132504104607917) (lf 68725718556701) (lf 3277083)) (node (node (lf 119857371906203) (lf 16107823216) (lf 119857371906203) (lf 119857371906203)) (lf 105015911309471) (lf 1892515) (lf 3342667)) (node (lf 123705863938193) (lf 1794253) (lf 69826572574767) (lf 3424627)) (node (lf 1400875) (lf 120960776315028) (lf 8255266875) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p2295883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c025a3c5db168b25642844a058ba20f742f08a0507e11a6e3c4869a96870294590497583d60c644ba869a96830f0c2734ab99572190c3c285e10b82142c52183f28df31be41bd4b3f942e2c9a59ec69d0eea19d24d6c9ad0e192cee514869896730f741f74b378192107259ac3330a1d2cce01481ea966305840694b2f886a17aa596c0ad165711cc5934b298666287a593c33307ed2c9616d82a6964710d42f44b2182ae2c7e01b80d8963b111c2f44b1b8b9e24da58cc0c905512c5e05583f2962b173c2f040df81be07ca589c5350b792c460e282a68df71cb431dc37b0c761bea587c1b90a312c36026822a961300dc2f18b0901a92c2e2f180d316131e3433bc7410ced2c1e1068228934f05cc4d34b0587860d82581c0c905552c063a385088e2f1e9438b4aff85d60af257ec45d01fd2bee02c82e90d97197c3b486ca95f304ec57bc08500c92bd6262841695e7031c032427384e60192578c7b715df13fc0064aed85ee296a575c28904ea0192574c2f90c512b9e2b28ae58ad60e22571c34d082d2b862e685dc8deb021412280648c6718cc37a837a95bf0fa42834add8afa12dc3114adb8f2618d256cc263078e16b256bc06f00da0c6256ac14108be135a569c3dd081918962e985168c4718942df862295a3170c2e38620959f1e6c387c7890e1d2b3613b8aa89597061c1924aa1888a2a82564c20b05752b1e55a8065158b03e417f82bc956b082455a4aab84122aaa561c24d03f52b062be85a4957f0d342104abd857205b410480649577190c55cc7470a152ade37b837a956b0bf415d4ab38aa61822558c4cf0c552abe321870d07e52ab6265862a955703e40324aa9836607ca553c0f905812a9610582c0954702c45384aa182f6039a54fc41d0fb52a7617f82a88c83190437f42ef85da0bba54dc4b70c412a6642c8a7910b92a5e4cd82ba952b09ac0324a93841e0aea548c9a100c90c0e18182ba951f0724546c2fd05492a2e29885e4951312743064a8785b60aa21e6c3cd09f52a1624e817b15070f4c22284fa93b720d44ed881895030b1442d4a7f863e29f617c82fb00c929ee0fd819703f927964f2875094f30bac1544a7785a6204a53ac301055129ce169887294e3128c1ff4a6f8a020e22536c2db057929ae169893e94d3173c2e8884f069a212a533c19f001929962a98a6388c61822530c27b0ada16f252fc5d10bbd297613d81fc873f0e841cf860894b716243144a598ada182252bc6470f15295610582c294a70d3420e4a0d941a1e2a528c47309cd293e17b82a893cf07ec4f381fc949b1dd43ce4a4b887a17aa524c6bb0541262e4c582a0948f0bdc3144a45838a0032177c2ef00c9290e3a587750e212906012800c946b072451a4a3f838a0a9251ec243147704e40324a39801a28de0e282aa946b0bcc1524a33816e0392518c3b3076a0dba340c64b0d0128be2e7899492b325643a34a2d84e20192515c76f14531e643a34a15942a281a0dbc1fd03f6065c0db4a2785e20af2512c449144714dc2f5434186de0db41cd83409443139c322c6450e75287e1ee83f2943b15b4305497792ee0c6250dc6450f0e17724c4c3190db3262436c4a098f96282442e467b8f2619ea3f2c7e5001928663f4800c942f139c4e7c9cf0e19285650285e0942728141fb4a0f941e0a82508ca1104ee09ec45e4a1190ba0a144374a0f8d6e2836323874b0a15265628589950e8d282e3df800c941306cc0064a0788e60fda351c7930d4528164b287849407191c3a5850c940311242f749ff8fae23bc03249fd87a613ea4fdc7cb00191d263c4874893f31f1c00649f7888a061c07649f58c8a1c3c1fb49f3889210cc49049f1850a16ea4f7c9cb0e6d27b60a080fe93d70e7c19f49e9884e17a24f3c197001927963d2876c93c701641bd865b13c31e4c37b49df854e0aac0a180ce93bb125c1ff49db8c1618342b4896693b3128c30649d7896218aa4eac49507fd274e36b873f8e821cfa4e8c4410bd5273e3cc8738939b272c3b647558f121d524e5c7a50f4527263c48786938f1d4428b49c58a2e270e4bd8782938303ec23049bf8afa169a4dec4b709c526ee2518610937310344dbc7a9136b1e2438d49b38aa6182a4d8c49b09160e2235dc64b0d7526be35989ad8f3219c24d5c2f70c5526a632486b8934f061403249a58ef6172a4d1c059007a19643c8864c934303e415e499f8372145a4cec2231337082c0064999809608aa4cbc6e70cc701643208662932b190c3c285dc9327012c0454991833a07624c7c27f064126360ba818900c9262e35d89898bc2192c3c74987865a0fca389c3dd0b9519263248712833308ac1138199042d261624384930711260e3cc8796930311042f4497f87b213da4bec74512f71e943a849798a66179a4bbc78712eb1e2436949738012016431a87930cb518e600486378c7218da4b8c50912df1adc4b6c7750e9525ae162889692d3192c36c4967891a127c1c449658f321c324b1c00906f618dc3c086f892c31254304495f870e12b235ac6450d6918fe00486410c7d25762ee895b8f2e25663cc878492af1e144aac7990d651aa632c87910d51254e15b822692a305fc0b78064929f1634314494d8a5207340fd494b912e22744a4c33307dd251e24884a5071111de1df847709cd251623484b309c5) (ReplayFast.packedGroup 6 0x1dec2ef87850f321c3443c83e70bb230442278c150046009c3ef87b301562db41ee8a9e982b180c1f384ab02362af46188aaa982321e43e1860307ce12ac5ef8abd182a303402584a7074a301e006820b044d2af630183e7181630a41774aa180b20594341c6590f221a0a4cdc99b04492a464a9811c8ef7118c43c877b15222a8455e8c0710de30443fb4abd957a0b5c0c0881a980f118c61285df05ae1e1c3c287f310621e243cc80ab180d309623187c311021fe44d880ab0bbe1e1c3c282cd0f121e6443b879b0e1a1acc612827d04da019417780f9057e08344d84c25841a0fc40d182250b8a309260bc57d1145304605585df0f0e1e143c48799180f1e6c38683f10b8a305a550caa110b12ef62ee87870f12301a550c60307ce2f7c5508abd981230743e1888117792a865fe860307ce2f7c2228c35181e2af4136827d18220344615810315413046222860307ce2f7c6178c11186b0edc1d984f8985f008c01089f6957b2af460d4c218f8e2ef444f4c1f85ae0b3440e4c1385ae20da603c79b182d2a8655089b10226083415f4bb78afa145a55ec77b1579107e1a6841e957b180c1f38abd059a0b5c5db8bdd180d2ede16b80d1176e046c5504bdd86fa0e0c2564bb788c6177c3c387890f360b3430183e7157a220453e82ef114a307c4554abd888a2f7c1ea80410116012c5ee4a9190f2304c42c8463152217043fc80ab07e22edc3864a91984230bc166860307ce12ac6058abd04da1f0c5488876986718cc36e4abd984230bc3e18abc985f180c1f384ab04fa30c2610c60307ce302c6108c298c060f9c255805b02fa09f4025811b023a11742538381074a254c0cc4c139826216260fc5f1182f156c3034c1390f2304c60f8c1704da30a2615ca5500c930a63e182cd0c060f9c60584ab00ca21dc52ac0f914a9305e3e18c168d971b2c02c465f8ed2197a60bc60307ce21e46098c1f17be305a609cc1f0f86304a60fc60307ce12ac5ef827d0082012c045839d094e117422d811d183e173c604888908662b8a60fc60307ce12ac08dc11b0bbd1dee1f386030ef612ac42c827f183e00846178c31185230aa618c17d063530be3bd8859183e008430183e7181630443bd88590c060f9c255827f185b05f41924c1f8ef6180c1f38c0b095609fc60f8c21063930ae13f8abc985317342e7889114b6222255ec60307ce12ac2ef82cd023621dc555c4ab18162aac0888abc82371e143cc870d0f0e1e243cd8463012a046c35983f103461714613c22b184b154c3034c238aea148a610c7c31821307e13f817d132530762e688909837180c1f38bdf0635306625b8b92982f303c60ac4ab1556044c52aca5500192aae6068aab074a129a609c60307ce302c608c2ef181f0b3443b4aab981612ac60684a7074e04745558226981b117415e4c0b86fa0e0c2534c098ba222125fcc8a1115612dc44f499387ae264a3bdc3e70c0621645fc827f0ef630140c082d7059a0c74603c7b705de2072602c27f0649300e2b785b88ef7062419247138bbe1e0c3d2877b0e25300616b88189543008c01087b715421eca5ffc5270b1216ea5fec2d710352fee3c281ad0c85271e3d289c697f30df41c18bf9020612b25fcc27f104e2fde0c0832497eb161c2b385b8977b10ac5de4bf394fa0194136832097e3224c5f7c20d05752fb64b882a097d70b5c40f4115822a0b021f5c3eb0a152fa61ee83f097cf0ee41da852297cb1f840064be380862f5c1534be18b7616f41d2854907112f7e0bc818709552f7605b80ee9637173458d4bdb817210325ecc0b905592f5e17a82f300c92f56175883c977b132c5de84f897a70094013852297a30bc415e832101f22baa5e7c4cb082d2f364d88816979702b45024bc9850628b25e3c2a303e52f1652282a697870c1c1848064978303240764bbd87aa2ef25dfc7170f052ef653e862a92bf0e044af4bbb87720ecc2dd4bb98b8a0fba3cbc797176f1e643c285e2976b0f742074bb385522ec6011800c895f0f0c2d644ab895e0dfc2554baf854e07245d6c0651757031c1544ba9839a0ab25d3c0c9174b07341554ba38f8e01925d0c0b9173f12c420d4b9d86662ae25cdc1b30416088a5ccc287172f010c0fd4b9587c612cc2054b938be218825c8c04b02ee048a318c7910c620022370c7810dc12e3e05c840e8ca31e04328471b868a0d6c20587170dd11916322871a8ad715ac3044b8d84ee0c725c5c97b0d2d2e264d483f08bdf14cc2f74b878946100a5c2c2d311851bfe37f837a970706b40f54b8183720aba5bfc2c511552df61e2836094770aac154824d14752dee1e185e3144328843c34b79815603625bbca3516eb02e4585474b8e9614225b9c3dd06660fcc521850696e301141b64b6f8aee258a5b6c47107e12dae22185ec96d317141f84b678666141a5b2c3c306c51ace359870d16c70a842e483f096c312c42104b5f885a17a25aec1b903d1277e0e289de96b703e415c4b59868a14625abc27d04da0192354c2650d5201625aac74b0a0d2d4e0ab84e6949b181c3a5ca4d0e95255e39d8b408ce71e2433946798542255c2f1464b8c9619e232dc65b00b12d461a28514828305040804b4f8a56179252bc04d04511a7652b869c969b110c2f44b4b889217a2323c6470d392d263c185e09603073415346438c86)) (q (ReplayFast.packedGroup 6 0x1612261c3af098513061d784c086770c9c19d403d803200f201dc019007500e600c80388697007c1a54349803e0d221a3c01f068d0f261d583c8818b006c06249a5860218ba37ac3b90de926761db8af8808f008402343db87660f6a067c023019d033601180cc9323091c4c841d7804a075a2cac3b90b29075601281d483b300940ec44d7876e135a2c9c3b90b25165e1dc859689ab0edc26a4599877216624cdc11315f925761db8ad492a30bdc19147a3869a2dc23c3c66b0cbf197c02c477b80122b6c333472f8c3e169c12c861d0b4e04cc13086cb8d960b9a0e5c1cb04a51c36260837b13c21cba31ac63500111af6199835e80fb0c9403e42b988e21efa10dc7a50d79046e23886b280fb01f45f54089810a28f203ec11b00fa021443c87cb11660b34563889280fb2a7c3e58a9717d62a7c08d824305b621e43e588b3022a0c0417f88c300ca173403e8089024602542ee87830f0e1e143d287890f321e8c3cd8b93096213dc45c847114661c3208dca9f05ae207c10d88790f9622cc08d8471117205fc563411b82361ff415c87cb14aa068c4cd877b13391efe4ae860685732a7c10d813902361ff416b881f10f21f2c459830105fa230c03289510be2173403d88b90bbe11c43c38a550f12068c3cd8c268437046c3e588b3022a0f9c16b881f0f7e2a7c5f78a99134a013410d838901f60ae254cc99b0ef626923dfc11b10f21f2c459811507ce2a7c17e82ff00ca012c4d24643898e18aa08dca9f023621e45f587cb116605dc563411b97d61f2c54b88790f9622cc08a830105fa0bfc46180650b9a012c3df85df0236154c3c281a30c8528ce0d186b28e1b1c3445987cb04de22f445888ad0f9211c45b685c50c0e154c2ab855f04523094104883f04f201924d2c0b5024509be140826f00c9264e358895f8f4a26923dfc04b180d1dee10f82ba8c6f01044c940f581ea002431b867c8def0f5427944ab86f6161437b87930ec9084e4e587828237048415b8222822b045408d821310b90e2e0648a988427300443287bf07160b3442d8213071612ac1f38603059a216c60682a70576129c120819d07020852255c38b10ca1efc3bd87f70156257c2558838936312c420b495f863605240be816d16ee01923bdc38b1835084e4d882bb04260032255c463182a1fda1c5c2eb0ef5046e08a811b178a307c5f8860307ce12ac136827d17122f741c58175174512b606582a88717180c1f384ab17ba2fc4136827d146609fc13b8b89181a12b41c5895f161a2ac4609495f85ae180c1f38bdd12be12ac23187b5104220942f18831179a1fcc3c280ab0f3230dc4ac4a3387ce180c5f8826d17be09f45c48bdd14662eb261ec45b0c5530a61d283a7044d2fc660f8c2917e2180c1f38463181a12b41d283a70456068c52a82d70fe530a630183e717be0c6c5f8c2eb183d28ce011802114652f1608d8bea8f2f1f2c5e247518f4a1d4428a411b822a046c5f887969823032420c4c0b812a0a7c59980ee97e306045fb826d04fa2e2418f4ba3961a01925c4c2eb05ea0b344adc89b17451e5e08d88b31362256c3cb8243022a118c5c48281117a2a7c180874711852e263e588b3022a019417f8a9e8f2f046c45989b10f2e256e1668bf08f2f046c08a84630f2e154c4ac88c306022a7a4acc5f115c2256c30347979166304454f411b822a046c4ac8b89185209f413682770c060f9c605846300ca2f5c61e8bab0f2d30f613e860307ce302c5634c3b835a1fd25c4c11b022a2e24614cc31185130e617b82ac9863009401182eb055d1e5e3cb82cd11411e5e61880ab059a22543e28899107a178c3cb87850f321c345b685c50c0e157c61bc557184930c616687fa92b3046c08a895918522e2413f8bbc98530b343e34b89822a046c4ac8b890639305605581ad0d652ff61ce83a50b712ef616688a49713180c1f38c0b05ee2f5c61485cd059a22aa4acc2eb12b22c360118aab804a0a92548c1a314ab02ac35949598c060f9c605895904fa2b1a4acc60307ce0bac555831a8d671acc3cc87850bbe170c2e08b890541046e54f81150f962564461811b08c61d1e2f885cd1779046e54f811517fa230c2e685f10c0622f43e583e71816118c2ef87830f0e1e943c487a30f36181c2a98747115e29542e685f10c060f9c605811b152230342538381073a0e9c5f085b9044e149c12585988e8f045445e87cb0c060f9c605874714ab0a04137806505fe29523a3c46317fa230c2f885cd0bbe1e1c3c4879b0c0e154c3c187a50f461e143cc81150c0622f43e583e71816046c5488c0d094e1d1c5864a9185b60bf417f861f00ca15d402585b9010e2a425fec7cb022a256454fc2cd112525661808a96822b045442c477b859a216a08aca9f0ef621e443e8c0f17fa22043e18c15110226c410681151822088c2a981a30bc6256459a4c2f8446154c0d1850898570bc415d4c258e1a1acc1f881ab034a0f841ef896297e712fc25e89e295630bc45588bf2982b09f4136806505de2952608c9b1041a045411347478e8e1c340d186b306662af61f583ee953f2a7c42c4689896215d4317464186f619043444aab82fa045c5554a9f953e1dec43e85c108c6178c3c287990e1a252254fca9f181d1a0e3418058953f21e454f87c30c060f9c13e826d0956302c55e8c2a953f) (ReplayFast.packedGroup 6 0x1be437289e3097e0d1a6a1ca291a830ce40d7850a9a7f196c02c86350d5a09a46924d3d87be0fba69dc50113f534e62bc861e8df70c6c2568b5689031bec2404d3788f6157e2af86069a6b0eac1d784e09a670cac19383ee9a630eac1d885a49a5f320c66c89e2930f02544c34d2d85ee2ab2695c1a1044515de2bb8514995b0c94656831e9a53057431e4d27805a06bc0f54d2583d6063c0f44d23847207a2690c09b01762c2a68fc2f7054d34762ae85550a0a1bfc31f83e101360fca68dc9070711346625886209a2f17743c28d159452341a689c8ef0711054e018815301b134462b685711a1f23fc1c44d0d8ba22b4a685c0b9055134263088d078aa634160d685089a07069c2844d019562311a67fc2db170133f6018815d01b133ee0ac84e698af16b462b83c70cb50a5e14b83e10d1d33e666983f119ef337c66e457b8c6a18e432d857b0df133d60c689fa99e700dc0f34cf188ca138a677c01b0032035a676c3cb09cd33ae1d583b10b5533a61c7838d07ed339e55985ac92ef097c4bb85e28d87096411b823b03ca14142d3400980121b0a672c6ff0c7e0a544af4ce387560ebc2724ce1877e11bc2704cdf87e20e541f94cdd8c761cb4241472799a6196432f87270e6613041ee8a1f07e20e542414cdb82120fc266cc32b064e0fca66bc5fd1992325c0694cd5829a04c40694cd387be114c1f84cd1896e031222cc3df08ca12d422c4ccf851e311a666c3dd07c2332e3bd80c4992f17f40988c96999304a4095862082d31a0c0b44cc787620ebc30e4cc58656257a660c2951981330e2fe84bb192d33060d383eb12bd315e2d685a7077e315a65fc5fd05c615fc30f4cbd993a142c19b87249977211c1c44cb98b961ea265bc55d0df132d6559850699670b743104cb185ba317a657c1b10a1532963068ca4995b0bd45754cab85ee0c7a654c3c3167d329644788a9194a328a653c1b9054d32963f68907190e21ca651c2c5118132862be85d30c39327e27285a10c4532762aa850899370f7c23283f0993315e42aa85a6992f0b943104c95939a169a649c4ff1431324635b896d18b5323e162889c986730cc19d4c8d8a161d3c3a686bb0c920a842e48b169917079c06a81b9191302e41554c87864a0c7c17a8b56882b10541554c8591660e22641c01b00320352640c037170531a6634841c98ff06e45ec4ba19742034a63ec2df05c218f263cc3cb0c661c0255dcabb0d312d0e052847318f22d0a63dca290dd531e63388965164d31de2fe82dd153531d62a4859498e706e4638c2a70556050c0674c6f82c205544164c6d91020e22635ca2b0b4d31a606584d7082d1dde39f877698cf029423983f098cb2aec3754c63849a075a630c5fd1535317e2fe8c5298bb0cb42854c5b9566142262cc46508de1bfa62bc5790e493156196834306b52a6e2ea8a9a98a7174c2be861e98a314c460a4c4f8372079a626c1ad18970ccc2854c498d76311e0d682a0988b1bb43d44c438dfa16b2620c4b50976278a61fc03102be036261bc03703d52b964328ae510dd309e1f083f0984b10c44574c2188de139a60dc2c5115130662958c1588621792603c4ff0ef92fc65cf862097d71a9c33a4be1901a2f7e27f877497bb0efc4f1420580121a941024bcd8a4a179a5e2c923086223a25d0cba109c5115e01b8b0481eb115c07a4bbb875a265c1a54bad8a5620ba5d5c819058e216a5ccc5250bc92e26422884112e52dde025822296e309e41358ba296b706cc0e282ab054e031c17e8065007e09e40f94b0785d60c6c5d58b5695f309dc18d4adb86020b0a56ac04107ae022a55bc0fb15fd2ac614882930c7103f607e8afe95330e941d0840293b703e417f82be93230c0415d47d784da09f43eb47db8ab621423ebc2ef16b601923dbc45d05811ece0d688168f4b082c3b4479985b60bc460c890a8f27082410586cd00c91e46113856707111e2644d8c208f03209c4ed477f8fbe00323bec7ed00191dd63d9800c8ee71f0c00647698fae00323b1c7db00191d7e3db800c8ebb1fc4006475b8f7600323abc7cf00191d063e983888e6b009c0064729804a26421a9c3b506a50d3e1da834e86a30ed41a846cd8fa600321a5c3ad06950d261d68348868f0eb41a3434b86520d2a1a4c32906910d1e19483468d8b1b3436246af8d9a1aba34ac6cd0d2919b6366866c8cab1b3432a437b8e6a0dea02cc73500b1002639a80088e0f1da438346538ed2194a349c7810d2519a63c086688dcb1e0437247258f262ada31ac7930c691c8e3c987288dbf1e4c36f46598f22196236dc7910ec5065636d81948d431b6c35045cb8f12172a376c7890dd91a3e3cc868e8d171e6434546658f32199238fc7410e3d1bc63a086f08d1b1dd4346423d8eea08f232ec7750cb91bf63ba87728ddf1dd43ab46a78eea1bba2a3c7a50a8d11663d284588cc31e9433040938f4a024a2e5c77f0b951a3e3be85ca8a8f1d6c2a3468d8ebe151a345c75d0a8d116639184588ccb1c9422c437b8dfa0dea11ec6a70479065634781948cc31a2c0ca465d8d1a0652049c6650125016633080588cb3196402c463d8cba0162004c63d001128f65dd8be08e37175c38d44ab876212aa4d1c019134528ce29a8b9893c315a458341c3803a070a0e0c01d0381030e00d80c287970eac1e545858762))) (q (q (ReplayFast.packedGroup 6 0x39264b283ee9c8f0b6c0a4831a9c1b28a47064e4582920392322c64509c112ce25c84b313c5359e2588d669c870bdc523851f054d390621e8a8a9c7f156c6824e3d8b66291a71dc0cf055138e609b82a88e371c6c454889b0f8e0b4c60f889310b6321c703c17d02da2f5c7034e379562257a71ac62b08260aa2719c97b161e0aaa718c25f1c5f06b40f24e2d852618d2715c2df05c2278a714c43d07fd389e1a285d70a31389629b8a4a9c4715fc2bc89e29c4314fc4b14e1f87862b0210bc2230a9a085a6fbcdf70555387629685229c370ef44f14dc19b821ce270cc4311445385e04680c28c8b19142054e158ba637fa709c5d516a315f45a84e1186fe116c6b84e0f835a25c22a1c54312bd383619685069c1707441574e0999560bdc0b68e0796ae0c72702c3c309c9033620e80cd082d380e2b886109c0337e439d40cd828a03326ffc57d0a2937f62d08bdd0bf2187a6fdc4a315650e66369873b0ee21ea418c8623153605440b1857f0af217ec4f18c5717ba0e642704df98d3619cc06c829f03d537de0e289f8939f273c27149b9854e0aac16d80b91372188a2d4c3191b0a16a24e6c2df0afe096c4e686229beb273c1f74de98bf237a26f9c3dd081518960fd81b9039a18944514df186b614544bd86e89bdf0b7c12d8318996f155465b4ded94ca16b2048c091018537ae2be8c530c4617e46204de98bf6278a6f3c6f3012a29226f2c33106b5378e55882a09bc31e9c3d687ab14521bc437e850b06c616ac0d18ddf805209540f94ddd891a0ffa6edc5fb0c39329e4bd8ca697bb0f1c5ee4ca7994e145a6ecc7510e89375e0518b209bab10342e28a9a9ba726cc5b34dc98a5a179a38dc71b11260b44540881d0c1615a46e449d38c4e18a425882db09ca274c18c4dd18a6e179a6e7c3c30b553736246860c9b9710f45a74dc9913618342b88da69b8f0e943064dc58ede370e5148b669b8325941f84dbf853e364a6ddc16106311c6e38d8db992ce216a6d2c43d0bd128b64f285148e3728b46d2871b0bce36e441e85371b7536f66d98be89b7328b438d889d0ff6227c055860d08c636e45f44dbb889a17a24a5c2f90b291c6e38d883d129636e6388896d1b6f06b46dac9b30a11252e2f48441113a1124516889f129636ce231860c9b1b1c6438e8a290d4e1bbc285835f03be146238dca2d113e17a4220889d07ba112444b85e71b4a2284299852d114a228c19983c30bae0d141ad871b0dd212c46c68bf89b5f14543ac87550e3e1ea42058a7f8b8a3592516ca2d16461fea516c5e71b4a228444d87c71b5e20f429985370a5a229444b88a313d20f0c44e8333167e20746d8860b0aa6141c3a48771158222ac53f8a7d14592cfe1e180a502ae11cc59f4d5f9b62357c5eb8a2d82da28b418e4db182fa0a0c1924daf8bd210c421388971b4622726d6c42714e136ae0d6850a8013002416c4da987ba0fc420589650e31369e24883889b4b216c44d860d093212246ce860a9b470ccc4cb4da18a0e367e52183ee9b3b15a41c449978156265a4a5c3dd07ce252a6cdc4390bd1259e305860d0ad2226c4b34d9982ae034a6cbc71f0eb136562a4860a8eef1ddc2d64d9384be30da4f5c9eb07fd36461cf833e9b1f0dfc19f4d8d92f6359e6b386269b1725ec28c4d89892a18326c3c0ed01d605dc05b4d858dfa1b526c1c427082d3606126824f0c5135fe2e083dd07c2146431a8d7d8dc60d1a5b7c24716dd35ee0d882a09af32b243be4b6f833a0852139c28704e506be05281af16de24ec6bc88550a6e14b447489351af62dce19985d7068a2dcc50f870b0e2225ec35385150b3a0d6a6bcc0a51af224d429588e90666265a6bdcb5f124535e60ed8b6f035e14445a6853a9aef0b444604d75868e323637286f896df14cc298885511d20ccc0528997835a32324a2c5170a2a06fc4cb41af925a11cc0ab80a5035e35d442a41af925a25145a188e90a6224ec295893502ae11cc05281af18ce1c3c39d84e309621c5432580d30172139c06c871112da1c2c4bd87ed16de175c20d892296df0eec0148b6f065a0da420d835296df142c28381df0b3a145a0d7c90511aa1fac2e083df07c20f744918a170eb21d345b7850b0a0e06bc0d38bc58aba15544b14b6f86720cdc5b783470dc618d40d38cbc96df146428a81bd16dd2e8615086b9142f19dc39f8ba0932f265c1a34945925a35e449d847302ae029448288d50fd6285c42a8d7709ce0f0c474843112462f1438a87110d76192c4b680a1077e06b41508c9d1562251437c4a17927614dc47483c3142e2f126bcc9790a6221545a188e89aef1ce44b28bc49aeb14cc29b893b195223a25e2cbe9164e2f126b9c0b107fd35c619f83fa9adf124c1e784fa9ad703246b589f6814300b405080d895e72f5c15382a903a62bca6b6c3e307ca258a4b9c0bf017a25ca6b5c18700822f5c1914c0386761b7c32743d185020f446014d6985b6329a6b3c5750a2935962ea84b70c39358e1fb8c9b065e278a4e6c9cd0b5535864348b5f10d527d623889f50c0d07762e985a703ba145a6afcbd7063d27d64fa879a9abb23841a6891a9ab709f44cc4d5987c20fca6abc55b0571355610986209aa7049c09884e29aa308e411981e49a9f0a543474d4d846612aa6a5c5870c4d35263da882113c5351e13f807c9a8b) (ReplayFast.packedGroup 6 0x277c3ae4ef78ad2183a77ac3450ea13bce64989329de30ccc1f94eef8576082c50c4be397c60a0c13884ac9ddb071450c4eeb896e12d46ba4be3839a14bc5f14d8f8aa6169262ac355084e363c62a83fa9b1f109c6348d8f07f53ba62318b269dcf008c013841c8c4b06a43124a2b94562b0275ac2eb1d690d3e013834e895b2f5c25680649dcb0bac1534ee383920bf41534ee1894a183a6b4c97b1396145c6b48adc9c233994213852d06a2360c7088c689bc3317c3d58de10dde267a76fc31d063e09c47404edd8afa36ba76dcadb0019105620a85ea9db30f140b184e69daf0f142724ed585b62c443ba4ed386620cd44b14ed1896e2a6c2e2840a82870aac0a182a69d9f0c043144ecd864a0c7417c8e80948b29141554ecb8e3e1d32764c0a516e528b651685a49d8f18a4313814709a9365e6cb851493d727ac2004adb80460094155428d9d322b6a040c1f501020a32762c1c9060e0a9a761c5d70b8a14646cb840e9d830af475fce9905512c3e4bd8b0e9d7b0b344394ebb854e29160128a449d6b0aa474c8afe9d5b04dc0674be39d5a2f8a09ec2eb05520a9c0e48eb50506019409e8afe937317544dc41938326070275cc5d305be3ade2c1861e9b83056c2398dc0992b17c464a4b6b8a6e2daa751cea3054d3ac61ee85d7096e3ac42be81b913713ad6740831a9d6729ec4fd4eb18afa175428b87590eaa02e43d482a905b62b725f1cbe303f51abe35786fe9d5f0c6c1298e809d5b008401281fa9d570bac18e494f85f2253a754c55b0a113a9e25d86209b8337042714ea58ba62eda751c1c50ec529fe2a485988eb312dc2be85170eb21d5438f87a914fe1032750c5371d3f01140fe43f586560c9c1fa4e9d97ba16842a34e9b82c22c7a74cc13d019d00be053802f01b1275621189d49d2f1d242844d5d9aba202c4878da3109902060fa808103f13a5605680a3100d35de16b8d76882b073420a8e1c9ce7209c1c44df59bea13826d7c3450baa12dc6d74af7884612546b84135826a2bda573c90315cd36e6297834d0a4534662e28d1908c134563a0800c98730ee41db862693fb10dc4fe4c1796d2181a4b3c2f706391f1e0d6829301320a82312c5051a3a0f7c1f944c98b862d1a1e6c3cd10ed11a623484b509c50f3638d88a712ce1fec26488a102ae028c2f1878f0c960364014878d0e7e1e0c4bd8b0b01720f34168889310b609dc16b88a91ce622ac2e68625112e2e9445187c7034607cc0fe81b90a7214641ab8a5908c6139a3e3c71b114e259c3fd84c91142178c16b8d151151189638d88a705a2224c16b885b1ce622ac2e683cd12ce1fec26488a102ae028c2f1878f0c960364014878d0e7e1e1451489650d761e0c4bd82771152226c3e387c5112a0d5474b88a508ee189429788a3182e15f40d18517037207ca60bc0a30a160a8400985c905220a4c63386dc92cf0f34168889310b609dc16b88a90e36229c44d87c710ee259c6dc80450bb61e0c4bd8e951d2e2294312852f1872228a312c1fb0c4a073460b4e9784ee15b429a85bd07ae2f5c18e4c3992ce30e274ace73115536e61688893079a1324450887712ce0b5c454871b114e225c2ed878512ca36e4596889c9c430f0c2704d6b850609c45eb8065055b031c1564c398afa145c0dc8acd13f12b2e06484290839259e38d88a70b9e17442e688a3113e22ac0e680c91871132673684c91596259c3fd4acb85a2224c1e6885b04ee2b2a4b3c78512ca028c6b581a90362216c4b3889d0c1a226c3e288951132118c24c848907e20fdc1c483e107be0cdc7104d6b8f0a28a44b2878f0d760a846dc85c9113a142453283f09a2b028c3c787850d7625941508db90b92319c44e43cd879a1fec41e81ad05ae22a438d88a71b72227452a85e312b7118c3c4c7851a2a183a1e6c83d09921c6c45383cd112e1e244ad4a83896a13823c4c1ad015a2e721e6c3cd114206b473687850f1228a42318473113a10fc4fbcc5d07f51e260d682d711521e244adcdb911391e263c289650f1e1aec0568b628dbb18c436e833a89930b5c45443cd85a2224c0c381ad0e36229c44d87c7079a118c16b88a9092a22740568a05113e1e2443b8d6b019222ac12a89f70b9a00a42ee869d03d50f3622282d11126061c0d684fb15060f341ea88a5099222a42ad8b451cd913261688893030e13d444d87c70c1e216c2b4838909922d5c4ad832105e621da574c59115d13a4e1a68433166d2f3e1a68bce9d23031c0764e8f81de04dc0754e8d8a1614241cb833a9d1708c427384e300ee04cc31e4e898d2618f2743c233045e145a742c1a90c71143e0d6850e8ad712942b54e6b8b1239aa740c17d1d013a0e44d89469d0305b40324e7f884a105a73ec71b0bbe229a73dc5650c1539e607b810c9cef01bc03885ac9ceb05e41924e738f8e39c65238e6f85ee0c7c18e8e390de9397672e87849297116c61e894b0c4d39b638d85e3114d39ae26586269cd301c403684e49ccf1d443c14e65884e17aa731c42707fd3986141827114fa0c7c4ce862a9cbf0d142084e5d945238fa72dc16108e2138a4f7c62113de138a72cc4270199395e2ac81a712c539562ad85a69ca71e9c728ca290a0d393e04d80a90c691c6e38d8876992b314c2be855b192931ee2838c7b06b5290e5218b669c9b14b42f54e4b8ea6)) (q (ReplayFast.packedGroup 6 0x30ae1698c2a832f0bac0cb4c2b91763d3445e4a9594de0e044df800b04163cd454a87d71856089c111856f0346164c0cb82db1e66222a0cbc20b1e6a002c3eb8223032e3aba089c25504de044a54aca95137d29be7968a6e9e672224799889089d313a43134b3d806e07a459e80d49eb3045445a4f3f993a18ea79ec33310f930be05584710c0e1e843cd86bb0e1e2d8a553c463149926fe79a820b1e5a26fc6178f3c937f082c79a89bf1e7d2a964a98d04937f3cb41058f35154e36742a98aa504aa26fc49d4f5588620d342958340937f082c0d685090e921dc427f89351eaa26fc4a14f5785b62b224d8c97b13963854650834313613d564c8888e9e97368c4754f499a66027c31a4f3b8c62193279bc0ab102130be6ce8e9c954f082c79a8f3c8ef71dec70b4aa590aa2a9c3c8408989fe022254ac2d310f102260448ac88f23002c5cd8279152908a6617822681133cd41058f3f154a002c1058f351e6e02243eb8791033608a42a98f491e952a9679a800b173609e41218f3b15493d260d68f489ea706b44284f4b85b63d2c1808f519e8a21e27a5cf4b16362d1a7a7c2d311753d367998b849e9725044998939127e3cce2f88c530f4e32565148ea88113022421e8f328227214442b8c95109d0226044843902250226044844102253d16169888e8f23082c15d82c1027e3cd40058f2d04de1e42044c08915913d06426825f1251022679a820b01123cf60cd8228953324f43bc893a81133d040058aa5027e09bc121806504f2082c3eb825505b63cf479b8f2d0112264427f8a571e723d14280809515320e227a2c4af1e861b4c33982d310aa23a474d88128ef317c454d44af85a624b2044c00b0aa63d04552813f04de090c032827904161f5c12a82db1e6e022404a8779095e3d123bcc77911713cf62138f32895f3d0c36986d50ce61bf47a584af1e793d2e428880f1d3623923bcc88b1e7a0f0c2d6877912d221e47a1cf4306313d2642a8f4785a620fa044c00b1e82022479a8f2d024612845374f45925a0b4c45c4f3d9e7a23a27a1c16114ed3d0679a820b1e7f066c1114f3d85a622ba79acf2d1e693cee09f806494af295c4914f39917222f445788c31dba22ea79bcf2d094618446cec5711b393cd60268a6e8f23089c2b787909e673cb40898f3114dd295e16988b68227082c4f58a5707f6044c1604a5784160cfc1d0819b14ad3cc619e84a107f52df66e3860a806b00d45be4d8b8bc6362c3c14f2f891a127c6364f2d81f62a92795c4c9054118960558d7b0c4a0a82794c0ab07e1026e04d8c269e3f098412c8c4098d717ec25a861d0b3a13821edc5e307b61e1234ec5e30d3a30da5a2cb450bc52a4e17682be92a715f463541178f8622044a9817d022e0bbc794411790b22a4c43b81171e3d2a4e3e1888112a62a4c740495390b209fc18d8f2910b209fc08b87c311020bbc025812112a603ec2b7856718d93ca643b811710b23c7e52c82cd111d2926524878e9e3718344474a9395261dca60bc45b0c4d3016310823b0c390e760af803101ad0846192831f051229f208bc39d1e3e084408b8c050642216460787c311020bbc025811d12a611741d28c6c980b09fc42c439d84223c7c3e18881059a21dc42c827f131e159c1068f1b05dd084678f87c311023a04088817d073a303c1778211057d0e7678f87c311023a040b68aeb0302221c0bc87f9022205242318311180a220c08a80ab111a0e742a983db0ce21ce427383bb182e16ec128824b057e303a60bc0ab0a6214cc43e8b1f10750f6e4b28983182d0e7678f8311180a220c08a888d03021f0c4408e8102da2bac08c817d073a3ca42dc85b50a620f6a794c24b044e21621cec7c311023a040b68aeb073a16e41258c2910b13c9e4b28b62822f045c42c4f1f9e3e223a602c4a1091e31b208bc11718093c9607d82bc9e47153415d4f218c1a3c7e305856b092215946364f1d8cbe19ac0624f1b8096089a78ccadb15dd3c5e0d581a50c71075629184ff148e2ba40ea4f158f1a1cfc3c18717096e102c73483490076195437346838d06059a789c497086e13ea775c61f0af233e26c0cd81055d3a762b785671a3537f61d58dfc99f3336467c4d7f865635fa6a2c3291a8933961948eea999b0cac6664b5b80162d6a20ac52d08290e6625b8398998f0c9c672472f998e1cba6b1c3ab1d390fd61fa8d628e4f0ebc3934cf9875e33e26a2c3af1a8915ee1d8857a8eb3175c3ac4e8b99c63a2a207c5d7081d3b4e1938ed29a33170468c4ed18baa3b424a5c3871295388e1d88e2297bb0eac5ee44b3875e12ca4b9c01b12e52fce1d78bf298830ebc6204eeb875e3baa36ec3270db935b61958d6c999b006c6664d49904a35225c4c7b9171128ee56d8a3a93bf002c4ef4e39861238e2788c2d3153d11662fd84589777007c5dd4ae595ca34462b48d109e1f21941c44f0d91360e22785c90307110d4e013835286a3009c1a848a78e36229a2bbc3df07c218fc2bb4f09833a075a2bbc6e70dfe0d1c2bb4f0784be0792782c46307dd103e1a283dd0666142c3a2874d0e2e1bc4324840f06be0fcc05c8029012a03aa724ce490dd53c0e1b08beb01ad3c0610682c09dff15a43054efd87860d6a19ac335195d3bee48583889d3b168c74e4ef9912214dc77c8c1512493be606887f1080a) (q (ReplayFast.packedGroup 6 0x1c4e59e89030b9a1c4a023c05d019230440728433008d32a603182cb11350c3661c890b0c5a2cf44818063113617342f18783139632fc3c289650f1e192c0aa88b3120e231c3e883a907060e141d983b706fa0b2c7398a2b11ee330c654846309460c3447783e114aa02ac78b8c3f0c7932a659e8903035a3dec5a2406382aa22cc031838505d60aec65481551166393e1758f6c9a4b12dc5694c57835a3caa0aac155070a0e0c1be82db1ef2242c16e8f731e191c3608180fe82ab241c4408c5709b22cf4481862d04be231c1d48383070a0ecc1db837d07723ccc4d2890b0b9a3dfc40285e312ee1e0c3c7878b029205340ae815513961a8437e8e73093a13cc7c188ef1c9e23cc21588db006e07a46928e890c3e169c2d586230bf217ec1c8870c9d1318b43e883a91d113e0e59e89030c5a178c3c586fd0f1e1a843e883a9086e184446d8553006e169c0f48d251d1315f42bf8e890385393e59e8903120e220462b837d07060e147998f7f100a18b44bb81551ce612740ae814d07720edc4d2890b15662cf448188810c5a178c3c28d430f161bf451489650f061c5c2e6890718ae136412f88c70fa20ea42d38d030afe25cc32d8ad31c9e1c9a7bfcb3d1206315c31685e312ee1e145148f7f087610bc22288ef11e6236c7c183331ef6141a66dc10719b53e0e59e890307060e141be8463093a28140838e729eff052459e890307060e141d983b706fa304427988f308c6127424a8e731efe23ba608c3b5076e3042799c89b120e220462b8b3d120618b41c1838506fa25dc0a482c71ce612746524c5798ae0b1444d4c57967a240c316825f0bc6315c7c189c911ee231c3e883b507520edc1dc89a512160e647994c57870a0e0c1be82db1ef2242c16e8f0d057a03c417082df167a18b448185e30f161bf43c188f704be231c3e883a905a239cc4ec88ef08b226cc62b4f83967a240c316825f11ee20140b085e30f1e25a46dd82db07060e141be82d11ce60aa44ec80b911de3e060558b0a9eff041c5024f7d8b8a3282700c16104be00dc7008e048e971d2c3034f7b8c5a154c2ad8611120d3de61db83b90c5d3dd668181c29d2f07443664c358666156c1f78acf959e181a59ecc2b1d2e22cc3168383070a0df47ba82db167a201461a8b2311ee23cc25b8981169623bc46d83dd07860ccc6fa84731ce605e418f4b3d910217a47ba82db1d2e22cc1da83b71ef223cc6c1843111de236c05582a9054e02e40dc8b3d04aa0c727bccf7505b6034420280611c753dd61da83b71eea105c1da83b71eea360c4778b23100a10c46d188da9eeb30ac31688f31eea23dc25b8f79100a260447783dd1696236c1e183331bea118c238860d120d3de64408c2b0c5a23cc7ba88f71ef6236c01b80d1096e3a5c45985d91ef21ebc3d686a10e7e2e0c702825502920c927bdcf7511ee03446158e97116617644408f790f5e1e9c35d896514523dec44d828f0c5a231c3e883a90bd210f447786251a093dee03080cf14f13de64798c611eef3ad44534f7591023a5c4598c3507060e141d983b706fa3ad444d82cd120e28ac1658e729d2f30ac3168e970afa097c16989071eea26cc2d34f7585a6241c3b78db7945236da6c2cd850b553a5e1698e969ee71f4c030805d0f270aec3c988649d2f241c47d8383070a0df474b88f705a22a247394e97920e182c2a981ad1d2e18b412f87710b5a0f0c46d8f718a56179a61ac44718693dbe05c84109ec31274307462d8c5a3d827b6cac90d993d867b089069ed712dc7b4cad11ecf0a847b2c3ed0a1518b6169862c9ec7182c4834f5f94c62952316c62d116523fe11781e68c5b18b447f83b307723d7c2dc4f339e6623ca723c4b71536391c2714f618c1618b6432862d116623fc1c18d1105a63a727abcb6711dd1e662e68c2a8c5b1e644818f570aa622047b083b7077218b27b0c90b0b9a06b45a34f5f84fe21927aec5cf168d3d6e24a84f0986b061c61a47998f3221925fbc19f03ad1e667ab88ff0706344474e8f4d0aa61e62526c471149a2d9a3cccc2b0ba617c42ec83b507060e141db837d1a0a1d143a489cb0f360b4c459827f059a0b5c4538e7317ee23dc303847111de360c479879906393d5e47f88650706344474e884704f62a54440462d85ee18b254ac383070a0df41668a951e193d3647d84ff0d9928c60228a309e6b07344404f3381921082796c2db0ef13abe4d288809953068410a4a9585a63aac4594a6f84161b32515c181093a13da186c46309463ca447741118b3629bc1868a2b06fa0e14459860b0c1a15cc1058277058204441924a2b8016276c3c8885c861b29bc27f8a95151228ac30884630946129475786130622018403188fb11ee23bc18681c51d6223cc5818e19100a236c0b080ab195128ae54485531e5a23ec47b860d094623bc2f3853711b62d9c1e18a2a861b0c3456488649e5b2df4757c5011d5d3b7e43588691dba2182757c38901f636c60d082c0952b30ac3c88a9498570ee41db862712152a56537859b16fa182c280857294df241c3c8887293b736c41778ede92a7050c77180648f2313fc0894593825e034a0cbc9530a11044e005820b1e6a29bc54a89db032e3d5c089419784de15bc11341139e6a082c54a89db0f2226445378381137e002c2c981971856068c11181ad0225) (ReplayFast.packedGroup 6 0x38ba103c5c3005a029c06c89af054104b612e825f04ae058409682d305a20b1418983770976081c1c8838d06e602ac04c850d0e9e1d3439f83748773245441984a3127d0dce2e182a114061ada103c16104ae097c12e812d05a60b14189837709760dcc2e085c3040e0a8435c86b70cee19244b68cef1d36337c31e86e11d19081e2e683730baa02540558099070a118c27387430c9633bc31e80590cb619a435280c5040e078406b437786ee17542e985c3032a1cdc3a187390e76272c35d864b14521bb431182a119de161405580990ece1d9437086e50d460d2c10381e11d1a0ef41b0419589c60e3c272412d84ba097c12b81610baa174c2e685c10b860b4c16882c5062604b415086b10d721adc4e586770c921cfc4b68cef1d36034c05c819506f20ee479484630cca12c428485530c2224fc491893511d210c420f46658c4618b62a0850887730ee425d8d5309ca12141e587070e590ee6671865f0cb21cb4380848519d9065667181950976310431e80070cd203120cac4e50c460f2c2c286db0e0104b62e685d50ba6170c04a80ab01320e1423183b30a7e0edc1dc84e30e6e1d0c4e5864b0c4633bc096858503c21d9c3b286390d4606521dcc4b5097631046a487eb09461f52096c5d30b8216fc67780d71882138c39b87391396188c6a685850cca1d94096867b01e50ede46988cb104223246d688d487670ecc1dac917106a12842478d1a87670ea44338a1d12250ea6251848d093e39ca1c2c3a90c1a0e121d4c93f10e2296449c43859246398c48b437599c6192c67785d50c7a197c32c80590cb619a439687010d4a031406b803703c2081c1e584e709ca12d424242078b860dd41bb8635032b081c0ca436b871e0b840b08cef1452175463e86e10cd2031406b80370676142a186c4ff084a2ec4529419385a60b4449f89d910650556499891d0a6e27a4471891100c30ccc58b405d926614cc4984047808e01744818c2b0ba6055202ec799008f01746088865120e0ecc1db804711ee018447784391eb501864238dc911f60dac02388f70bce01844028865120e211c316853711b63b24544882680c321944838c2b108e18b41d983b7088e0e146e484f111b623ec2318495068a23bc70a833307ba392a023c847076a0ee40238b3d11f5011e1b58c2b108e18b476e88db0a6e011c52588ee808f0c34459862d18560dac76e88db070a20140b0857d096e011c46387d107520f740308add0e261ebc3d687ab0aa625a438f873f0dde0c646f7840d09ca138c03b80bf08ca18f45ee86930bf21a340c9851680c318b4615836b1dba236c1c28881080a018416d8e3a8e2718b4615830d11660dac76e88db070a20140b084b710ca241c56e87ad0e7e1b3653184e2870b211c29b844914610dae1da83b711e6360c4778c2b108e0ee41b58881082a23ec70c88db070a2d7c47b43858c5a15f42a983c3070737142d2437d9b0a0c62186c30d06d721947b1430d908e18b42cd838506fa0c345c68572861b154c4238dc911f630ac31682db0bce14dc46d830d11e63b7470988f70ea6366c5148f56861b0c3444d862d1856211c6e488fb0afa0ed41db8d8316be23bc47b833307863782186c6cd10ca211c316838300c2044407f8db0820f2994273405d90ca241c08388b300ba0b444ec882680bb1f4c030805d199e226c18682db0f250c3618688ef0f0a28a44b2878f0d7618b446387d107520dac38983f30b920f7c1f082a11af6141c0d48bc48e2723bc186836b0c5a23cc667889b0f0625ec46383a9076e0ee419983370672236c3898299035238744af8a0d11f622044d2890b0bf217ec6ba8e14941b211c1dc8a0c9c3b236c479897b108e18b446387d107520ee42bb88fb141b3cd46dc471391de0ce419b862d0f0a28a44b2878f0d761e0c4e588c70fa20ea41db83b90542327444085c71562269437c890b19a618821b5c8f3108e0ed41d980ab053e2014506832d0666236c219804506d10c36477878514521c4c186836b19f70a7c285436b861a0cb40558805199e226c3c189cb108e18b41da83b3076e0ee444089a512160ccc46d804506d60da4297844511f62b7447b430d87ba333c44d810711661e144b283b707720fcc1688333061a1e144b283dd19be0fc431687831396219467d862115363baa67dc9cb0e2e219431688c7075217e42fd87250c761b8c396848315ba0d24768471385b61c4a667c107058a22ca083c107185532a61e38cfa820f1c4c16d8783139618b4083889b18be3d32083c1070e25329e36282d8987318fc3734713910218b47bc890b0e2623ec2be8ca70f0530462ee8902952b09dc03e486585a622cc4238881152a09dc4324be7962a3bd43c14a4d8ab629320aac8fb02aa220259ecf351c39211e023884694df0d142054155808e211c0e6852d17cd011e4408155008e0e0c1c2837d167a22cc1648f0d14de219259ec155008e2bfc166889a94df29bc1604a2b866e141a389ce97054d0c36757890a82ab0e0c0308101008e219416988b31c9e2202083c2eb1101011e023888080c7042c08384e2808f018c44d81551166241c59e890303b60e0c1c283b3076e0df461c890b0b9a17f41868805195239cc515817911ee0a3c2ed87830f1e272c35d8ccf012a219402388f318c20b6c18d871311de128c30882210245))))) (q (q (q (ReplayFast.packedGroup 6 0x2df43058a89091239cc2b48818941b17644618b7d0c1a182c5068c850ad22172506cc3d09220c04402881e9407176416288a7161a2a5a4d7c4a30752083440c48f9865a0ff247bc0ab1661233e45382d110e220cc24e86110ad215c478584c513811a7e1968b86800b001434f47d1891a127c78541559b220fea002c1550ba622240028dc91075055600285d311ee213c3e8815512691f4602385d30b9a0b4c16b82cd117620bc4538adb027905562e988f70bd2175448e843111c610b449384271222233c47c8005109e17342e085e700ba05541e187110e1e0ccc353896d0e760d6c283834b0aa615742aa86e30fa2183a47bcdc911ed242e27f8768920f0b4c49148f7808e23dc00285d51096215416982d7059a20fc40b883d10723b941758adb03a63a0437d48f79b9223da481c2c5114d23ee2138c7091ef00142f485d5109610c442184271092170403088f386661c444b689b30a0d23be5678b6c8fb71704424884310aa1f6c46dca4300c1231e41f88b3858a20f244dc8430b820184199871112da32d2440c4ff0ee521961688816908f0b4c42a48278a5a14ac42147d3873a035c0a78d3e8ccb0b5c1668833094304b445340058b9a00142e98ef286d7170c1fd866507fd00161b585d50ba600144f4836d86da2472247c2d7103e123c25086f389fa3212332c095065a283a002c00506d619942df86f28e030b3445340058baa00141b586650e02174c2e6891d110a1d9c01b8dcb11bd1c062df88b70de706b43c9855b012a14245538e628ccb0dac2ea85d30cca1bcc2f3852513d2247a379c5d506d61bcc4f48d9b1235115e5f584568de70dac2ea85d30cca1c0401b87d307861bcc4f4836b0baa173406888851246128c75a882b100b0b2c45346f38b8620142138e6307f60254196836318921bca402c5d50c1a248a3e9c6130baa00141b585d30cca1c041e184d90b8621e445b88c1084e06b43e984630946207c051815717411f4e2e18c551bce398a380cdcb13d2237a332c9e912390dae2ea85d306d61c0433247658c1a24d2396c4310bd11c061b585d50eca24343808b5f121d1c06396836b0eca220c46488ed0baa243438085d30b9a306446e8037078606b43b389170f321bcc3a1874f160a0d8c64e834b06621b8c30687d18e4a118c5414799835a170c35d86a105422e0c051825510520c9418e817d02da0bcc4ff4767835a156c28482cd0e9e229c3508c4f1dc91d961b587651ee21d9a3c9c5c3035a156c5f6476786d6175435a8da316be23823b2c0ab0b86311c26c836b0b821ae435b864912da3ca42318f711a121bb2396c36b000a17542e988bb116e22d46d18c19115d1c4e6d188ae8e030dac2ea85d30cca17541b58701123e244c6d18c1911c91c1e05c8a788e032f341b546478b860a8435c86b70cee191c64546ed835a17042e180ab1b460a8447488e10d7219245b646db93520a82332c91d122217a42188da311c50ece1d988e486db2f3448f436b835a173448a85c10b8602ac15086b90c923ca423186b712da0dac62d893e86d7173416682d7114e20cc43885cd025b011c3c88a18800b0b4c00285d50b9a04b449f83750bd104b61b5869f0ba617541b6812d0b8606b41cfcc91054104b604a80ab02590db600281db0baa03442e1839f0cca2e641fd86db121e3d040558d5d035a368c15088e10d6e14ac1b6864716651b6e1cf85d5000a199436d83fb1832170c0d686ed11ba02ac16882a110461adc4b685090aa63d82376cda305a22a2441446db8baa1794168852b1056237c6d189d91219199633286da873f00141cf86ed0ccb10b433246ed8baa1b6e48d843908861ad64868da311bd0e7e19685d517320e7c48f85e50a5606b428588df1676364a1cfc32d0b860e7c05581ad141d0e7e5cc832d000a1a8c60c839f1226237412f8037035a2aec5c1439f873e2bda351c4ff0efd1a7e2e985cd1de5126e29383d306cd0dae00285d50b9a0dac1ba849b12561274346c2d11065126e00285d50936246c332c4270862186e4878da311c1126e216849d076f0b444154375927e24b4216892286d7174c1b58375126a0b4441a849b091613f468d43758932122424a849d0ba617341ba893309fa3c2a1bac5e506ea0b445d6882286eb00dc1c28b9906ea097c1d9cda312250e16168882e86eb0dd40f5869906ef28a46da437583b60b443d9436b800a076c2ea85d30c260344493892d110e0dac168882d0946246c6ae8c6886d71244103c2d1105904b648e8e63122100160d685d50ba6173400280950156028c169812d070a0ee41d98387040e0dac251882b105e20c42138b9886d7219c688860a840f13f449a41c3911e220c251881a825b0584103812d000a02ac04a81c306d6118c6c980050132028c055809502c2081c09685d50b9a2e0c717801900620b4c1db83751b761b4436b8a290e7e142c64e84e709c60e3436e81bb18810dd630d84e30e721cf451486fd1d1a33ac3708c7c86d7364c2ea85d30b9a2e0c014836b06e7064c48a436b86d6243471488de86d7398c4888f5511b9070e002809901560584103812d0d321a7c34d86770e7e1b4c67183190c36138c27283c706d500160b08207025a17542e985c305421ae435b86b50cee1cfc32386d319de034c61f8ce306320b7c1708c7d0cd21a4c06280050386) (ReplayFast.packedGroup 6 0x223c16688a705e218a418e85b3020e001444d8ba30bb2223c16688a705e20c7c18e80850c52091457b828a95570bdc523862b1cde104c5554ba390f22aec1808991054e18a41258f089487364469f82cd05ae229c6c28d5f05e218ac314831d063e091413f816d0b2a0e1c26a489b8fe2230c4a1887505ae20dc448879999163122376c4d90dda1f3c20481070bd2179c44d8a43086236b469f84710a6e1e62521c5d9115e23a416682d710fa229c4118a4310c1226e20485e90bce00144758943123214dc21884710f311f3e002810708122ec45d1860b0aa618345be84d90b821f3c44d897918d2252c2548d7511b6220a6baca47192215243a04c6991b6246244dc3550bce14ec60b889a9763283443c4ba3820e17a42ec80d1084e27646c88d850596229c75a8d5c8f9f00143068b7d0812136408385e70dda2e8c4bc8537115e23ac4a584a910fa1f3c6484ba38c1a118c30581070bd2179c44d8799086222bc43e853b0b5e291a3ccc5c10b8636b46ba80ab07e206b436d46ed8bd210f402f44579a361422204c5e70a56149429684d9020e102422b8ba30fb6136401b83b30dda245c2ad87989747115c26c84090bce182c2a98ba30a5a170446d88489747182c2a984d90812115c08380371b461e6645a81ad0a121d3c3cc888293a7378442b44578bb2179c083852d09b2102441389d314060b3445384571ea221641788af688af179c22b8a83948e2b6c7374a4394f2008c6344a038fda2304738888e93a7179c292852d020e176400288c31286215c49e8a830ecf00dc3b34827800a182c5be860d13b2154c246882712ce25be65d85691071259e2e18037035a14243a786bb0d420a840f580a304aa207c4b3881a904f3bec2b488748813179c29585250b86209c47281ad00be2374055879312de0a8202fc00511d6041c45785d901a221f417b8cab063a38e4042818b13b223a416688a71746218402f8ac686eb24bc49b842d0811041e08383110bd2179c2ec800505a6274c4a18375080a34fc70e8f5093a7041c16982d113a61704305860d0aa6118c5018a43121e12744144a038c1a0b4408385e7140614dc470849d1045280e2f38005020e0b443068a03182e17a45d88da70a752ec62ec85e70a56387443e4a03925e127441b49d39b361e044ec892c880f18342b484911a25041e2f484d90bce101c29b80d11b3a113408385d905a60b1445389d3111e0c0471a49d393a6041c6ce85c10c1618342a984631406290e5218f289407176416288a7110623ec43349d38bb20b144538311020e0b4c2f384070a6e23a44308ba111f70c0450141078bce101c29b897909b2001406885c1127a23ac1e1889111f624645d881071285101e20384d90bce226c4e9853b1b3a0b4c60b89170dda215260bc59b0c1618342d78565182e2b926cec4070bd2109c1688d8506220b4c4ec89230bae30424e9c4070bd217042e18431087a36b46ba80ab05a606b415086b90d6e19244b683f108c6367244dc5e9000a215c49b85d7124a27a42188f4b1231101e2f3852d0a4a14ac7278e291c9e38ec2f485e70a5a1494295840705a60b4443e89d310aa212441c881711362df43058df9892215a465d49d38786058412f803713a637e42ba87711b9d393e71d83111ea227645c24e3b8bd2179c29685250a56101c2ec8e1c9c530ecc4284e1d858a229c180851f854e147c314440782c2001442b88eb127a38046d184071232109c4924bb1800a17042df89191df22ec44754e11825e035a704cc2b10b923ee3f88e2511f5381e20489369bcf0c046bc410782c20184388870f12da1cec0838b6691f7384449285d7126e39340e688fa9bc3368c48c44578c060b4c55d885d0602264455a82a70a3a3c22204c5d71249101e01b8409080e115c06b4dc586023b026dac4fd1a2536c624883889b5b24442eb890c9b4f10c42218d6a9b3b06b428485530c1234fa6c9c49f190935766ae88889b2322dc2eb88ba92df25bc6da88e89b0b20ac2eb882e9aeb213c2eb884a9ad7249c2eb891a82ab12540aa4d3f9a7e248a6afc8690bae21b26aec5d71109352621c88869a7f175c49a4d1b835a20e2684c7910ee533b63c8875a928f1e443ae4047808e251a4edc04713b5254e02389528f23011c3c84113808e044a5f1c04717c52f260238bc8999f011c6ce4cad808e3b32108c047042126160238984937f011c4df4089808e022209ac0470269328e0238d6a827b011c09e44ad808e12b2648c0471abd322e0238e06990f011c7304c69808e382262ac0471d012bce0238af284e7011c13946fb808e1bea627c047195931260238c8696af011c5ab4b71808e2dc25adc04716b51f5e02387d68713011c1c44b07808e2c1a5ebc04717ad2f0e0238bc294fb011c53e4bd1808e2f425d7c047175d2e8e0238ba284df011c1374a3b808e28ea575c04715d5269e02389a6931b011c4c64ac7808e2b1a177c04705dd01960238064986b011c3c8800c9857011c3c889fa98233d3c49a4bc58b8216fc5d8c47118692eb602387910ef92e860238b7d0c1a182c2b48da7170b206c1688878967b12442b48efa967713fc3ae4b339076222c4418b0581561e4a57bcac90ee52b3e539885c957717644538f1119452a9e6bb883505a6207a54bcb8512852a0e00288909463303468a4a0f8c1a)) (q (ReplayFast.packedGroup 6 0x14242892f183a242446b87ef024a0c4434f89430de61c4c47580370bc61e3c3c286bb0c961a8451481ad066a1f1c0f581e7059a06e411788ab0fa60bac5ec4713800a12142e88925061a2c6a379c005090a1a7c4a186ed9cba178a34fc005035a134c051869f106d121602f892b090a02ac02f85c10b8606b415086b90c922db47948db3127d121602f8915090a017c204c60b081215a4438469d869a162429381d4890b24fc16b82cd1066229c242887088131f4430641258ece1a7420481250ba2212c41d883f0dda2ab234ec7670812049434e87db116a1c4c2e888b70996173c37988ba8fb7174445b84cb0b9e22ec211841708360d0c1a680b9115e00dc58485e3012a028c3c6881f0de2125c47c835e8de710ac571469d8ece13a434e46b5923a13fc3b1469d85a61a743b385d10b9e102409287db0d6a24d44918e6b12751ad62e786f30ba2362435a47db8ba2173c3ed8917126a248c21b8bce8fb7173c37985d10b9e2434604891d123e10dc24a852714b60f4c2c489fd060e2ffc2788bd313391bce26586271b1224442c489128d3b0b4c3b385e30f0a28a43c786a104be174420481250de625843ed8aad0cf206b434e4961990223a2379c7670bc61e2c37e878514520b4412f85d10b9e102409286f30fb6132c556862705b615d44bb89610b560524488882f07763c4a4b0c42b179d1f6e4868d0712c11bce37989168ecf017c45f876714d507460e88c708ecf017c42988bf035a170c0c9891501560a8435b896d0b821ae43248766881310243ed8967121e13a442649678fb610244b388b509d220fa4b3c7db081204940b08967109220ec05588b316ea29d24b3c7db0812259c2e784e91221259e16281250fb610242748883113a178c180878f14b60a9c3508913037238c2477c88310ce22743d2899091371e4476d4827894a12446da47db8812017c2e085c310a622fc48a80ab05a624fc0d687cf85421ae435b864912da1d9e794874188c6316a204c05f0812186e42985cf091f213c27f875a88131024092861b0b9e17443a088c1117622dc43c81ad09a6178c04a87851452142c28482cd065a156c44988bd0602123c2c482a90c5e104c1fe474188121bca391c0b901ad1bce55382d3058a29cc45480890ef9186e204805f14d622fa242c08914311026092805f0812121441f8853109a210c2e7884f1076186c4288a5b0ddb0c04459461b82c2017c42985e30f1a1cfc5bd8e0508c612c41688817058a184441c883d0ae215a44e08cba890b049430d84850b9e22ec323c2d113b220ba30dc61b11720b444ec882c8c370494204861b0c8e06b426980a3103e1a7e6fd8b448c8f058432385890c4e12c42f1878d0e7e36cc271467990fa0c044b546478bc61e3c3c2864b1452191c74d8095014619e47a988310d3e142a33cc5e30f1e1a846df46478bc61e1451482d1035a134c2858823012a1a7a30dc05f032622fa204c05f081220fc429884d0ba229a40b0884b084a107405c86468813049430d84250812173c33c81ad06d6134c25180a3105d19e620481250c3610941a68a53082e02e426886ed0cf206b41b584a3040d1bb60d6836b093e1bca33cc1610c8f2c2c2f1809501461e14538840114521ecc62e4409824a186c02f88bf084a102230dc4850ba206b426985e301461e144158a2909db128c62d448587ce017c45f888d0c06017c168883307720b143088871114e15c42b483011e4a3c2a204c1ad0c060f9c02f82d107720daa092c00510ae04942428918824b0014092840911d600dc54b800500be25042e88925183a275404a81ad0c8d1026002805f128210242764485800a017c27489408813001402f894108122a5a226c42b069a13f424d833d1df510262e88925085612542264125800a017c4a085d1124a173c46180d1125e0584204861b11d6113c2f180370f1e1e3432586f10e7e3a6c06b80950146026441b8a9701720f9c3018b87065a0d8c1af83bd06860d2c21086e30dce12c4391866d09c612140628451024a135a30dc00500be25042e88925084a13b648c84e98156134e2e181ad0cf1102600288c3125e058402f8941081223ac2f180370f1e192c74d8b79012a028c48c883714e22a5a204c00500be25042e8892516360d34204841c889b06b41b5440981720014461892f02c2017c4a085d1124a2c6c1868f8112310ece23888ee86eb2f0c315862909a60a2e2c68064848b250c48c893d125e2f14475410793a623aa02fc0050bd2041c122805f06ea0a2c5af88b91556221a145c5e9000a091402f83751ad6041c6c884ed1ab9017e12285e70a5a14ac02f8b5f13d2186c426405f800a09142f3852d0a560a2c29281070bd2034402f8409089a1f6c1d984e909da2ccc44744ed85ee32ac276862a89d3230458288b4881309142f3852d0a56149408385e90bb235246cd88b9109a24a447087671259017e06885e7020e0014122852d0a560a2c2f4860b16fa18342a9805f089a2a2424484e912de163c4b38741190a39bc43e405f8bce14ac29681071b36209c02f428b925e23ac6cd89d2848b102426c81070bb200143e786ed1136290c12285d909b2290c4f485e90b7e25e41458aab111e0b3416b88a710360bc44ed831d001609dc505428b917a230452688b4848b0014083889b0bd2179c2ec8ba31556) (ReplayFast.packedGroup 6 0x1ff2506cc1b141a2cf4581cc1d16060d4260ec435166d2c0e4c080c9086a2b6c1548b03178528365068c1b9b22306c1698d3e9837001460985e90bce112460b853a982720242eb880c98172c8c3fe4a0d96462d122dfc193000a16fc2f385250a56302c3fe883f117222f44578a0d11822f1471f855b116a1d24220879b0c0e2a9c2318d72941b184c5064c0b8bce38740c94ba79226312c4724b45800a2d124a4c04100c9148612f8dce8327064c29048cf8b822522290c8811122174c4444193800a064c29089411022174c2ea8933174e2482290c521119e2ffe21a8bd3819210745e7c5eb176314b429b8350919f00146e48a688a43372455c41938a4222fc0c98a6b1282175449082c5119d064e29088bf14d6148445f81b5128224ac2ea89210ba624cc4298005102224e412f81ad032627cc21488e70a7a24541e183330a161d3c3a687490d421bc43b88e2f06b6373c0dc8a4d8686308a0c9c939035a24ac00288111282175449080c90ba624cc0c98915083a0d0c1a688e7078629320dac6030fd20b44162883310e2229c4df856d158e0a040da8998974722ec5c3c4ff13f52dd61a88b3696db0b4c5d645c3902a175440445218b86148459e4a5796462ae2290ca970ba61754608852114ad2cf60028a768b87179c2f48b6d086a2ae429289810b86175446182d10c1a2df43058837167a21d25b6c0050ffa2d1616882c50fe61fdc3fd87910c1a2df430584910ad23452581c0411b0d29de53b87fc8a4310d406485eb0a4210722e1c5c10b86243442588b705a20b140d6882b10d21c6c56d8ac702ee2c0c22488df0666142c3a7874d0d76192415083ef012a118c5c84b03923e06b445b825f0b8617ac29588df0666142c3a786bb0d42302c15045218a422c0a599cb91158d2c162518af597222bb656d8ac69573381c2e985d5123929a640a85d3101929361998c6506b5290e16882d3058a1fcc3fb87fb13fb26fc3ba498d8ae23b824b0c5691e1524267888c1b11811f6e56788c1058a263202fc8bf05a6017a3b3c7db020f0b44162881c80bf242445f4005820e001402f85cf12c21d9c44482f716222f923b3c76712c1275649182cd113d274e48b82cd1139258602f85cf12c2267645d82d305a20b14417886d114626fc5f2498d9af222a24c2c8b505a6245a4b0c88112c200141808aef001627ec4bfc2c513f125ae64788b492c325844404967892212946364961961a2bba3edc8930596207a02fc00500be22344b087db117d258602f82d312130b44162883310e223e645388d7937e28623edc7e91ce11f4e24884a51e151f4616688a2827b30c409e47cf8f9e173c2e8891c8f9f24842eb89328ecf00143b388808f27183430588590ad23cba3b3c107039a347a379c49f07111a7607d83888ccb2704688436b911e21dc40d81c310b218442b8856906d631b230dc39506b5126e18082ae867b0cf41c44485839201921b5c4d113810016002805f12822cec58d4125884a3cc2083c10700be186a083c125062212141b581070cca126c2e781150d3a0bdc60488891106132c4c2858f0c4d1a7634e849a8ccb0494242810706d6199417b82f90de630243e184cb131a29f427a897f08462cca379c05f111919960928485020e0dac332869d955a17442e7891d035a1a7c3ed466586d6126e02f844d8cca21c2083c36b090a04940028107089a125c6094107800a017c4a085d1124a06b458d836b090a246408380ab08560d343c98ab9127a0cb424d444d800a017c4a085d1124a2c6c211869d089a131457a841b06860d3405c88eb006e13d4278814907763c0a226c00500be25042e8892508463bec226809501460ff441b839b030213ea226c00500be25042e88925084606b458d85c30f260a8449e86b91ade113433b8149163e23aa34fc55b16891a76002805f128213f458d436b890a04941b587670ba21a7434f84cb1b122ab417b82fb05f2220c3e18da3131a019443e83d5085613e234fc6f30d3d1d9e02f893f0ece248455682f711191d9e02f85d71266223417b8a470c86163c78586f3893218321b5c48500be00142e085c31282250c2e881ad124a0dac48c80ab0f9d0dae24a842306d51b7e16588348d3f17442e78c09123a0bdc52386430b1e0e2234ec88f1a5a248a274cb7d0711121624284e90d3e121434e86df0de620a236fc1250b9e24444418aed1226178c3c28a29035a38fc28489170aa6183c7708a470922163c689469d890a173c3b387d10d3a0b5c417469d890a1d9c3e886ed0d3e049434e888715da24a234ec1250fb60b5c34e86df10351f463b3869f090a173c09287d1124e221c57686ed12511f463b3869f090a173c09287d111120bdc2f1886d0f0a28a471f8931129e263c5868c548fa312143b3869f024a1f443ed869d0dbe1c0e08b888a8dbf049418882f715da3d4c3f188fd11a223942f184d3006e1e3c05380990c961a840f581e7037208bc5ec87d28d3b04941aa8425069a1a7452984171ea602e425885e309a61e3c3c2878d014e192c514873f073a3a3428486df0ac2181438187ef879613823edc5d118122bb448f47d18ece1bb42424767890a1d9c3e884d3014620d23e8c103035a173c49a85e309a61e1404a8a290a160cb427e83b508051d9e24287138bc636dc3c246f38146134a34fc0051232))) (q (q (ReplayFast.packedGroup 6 0x18f463e825706310d5e16888291046205c41087b5104a10a44158db3096e1e3439f878f0d421e0c4e587171db2138427183bd062e054418a8a9b1da2188c6f483571a4523be539831511de0226058808917222b1c01180250fda1d8c79682ae978b1e443b44ba796da29ca5ccc86918ee216a5c3c9d910912e160588768904f27fc433882717212cce45982c50a7a225a55ec3331452259455e8b26963705442714ae985a61df2565c333078637d24dbc4b718c226dc5694aab85b637524abc70f12ad2a36168883691f70b4441448c791be144c411488185a220623e7c84b1092205c289c4b70489134e2bc8c5889372eb4439436b8f221d8a122c3dd1499074e45385fd051e32e463b419383a62a32002c1930bb209143e785cf1112001440680c91636293c0c985cf048a17643e78005101a22241b580c9146e2f921b5c1930b9e091445d82450326173c2ec87cf1112001440680c916360b4441782c511460c0424d8b0d10da044c563805b03ad091644088fb06d6064c2e8851309a60bdc5748b0d06da0c8c1228b191095134e28984d301922e944634a5b8e6a2b2a463c8fb14b60c041b588c694b7144c26980c906d62ea4705875a949b02b46e044d391f6064c2e888b709a60c04290c2c5113d134e0c985d106d62c04425436b910223ec1b582f70a262c3426981930ba22c6449189d505ae20ac4348179160d134e47d836b03262a0c0d6879309a6220a1b5c8fb000a0dac5268521085e1ff43fc8aad060219e616287fa8a431484526836b000a1ff421988af085222d40c985e30f0a14f65148c4c8a4329341b58aab0866064c21485e30f0a28a42908883189a21f2290c1ad032629341b58aab0866178c3c28a29085223ec2908ba714b60c0433c8c4b12d514865558a4d0192064c1b584330bc61e3c3508429058a076c47d85d90b36097c29e81e50372126c450896b0a42225a555c2c511f600143fc8a578fee1fec1808ac90ee929360c985d1116e241c30181930ba222dc16882c5155620aa1b5cb8706d63d441b588fb05a629321b5c36b14ae144c0c98b33035a134e2f184d30f0a02b4514881b0a12154c27e89670c212cce0c982c5019223ec74985e30f1e1e143508a29035a312c44b86790936296c0dc8f0711c90dae28988fb06d60b4c16889851ea22a9c4848acf0fda02c41808bef076a2cca58ec3ff11df118c271436b8c06295c47d82d1058a0dac28982d111f60b1458e88ef020e20c459dc30114b52c760c988fb0a260b142f1878f0d42032412f88ef020e38bc0dc849a91df2a8c4774a578a26064c2e88a57121a134c056882b058a0b4c555c89f14d321a44df876294af064c2e889070326302447d85d105a20b144158869113e02c42518301161a2cca526c9091bce2b3a501c17701cd23ee0c985cd16751f4e53d8a18848b07346514193800a091440881930fa61f3c49985d3128223ec44648cf919e21c247dc2f71631233e09688328fa7091464945d5963224821b6c18302e20192122c1930baa2c740c985e9048a175421a800506da35742f382f715b60aa452382a70c560324063824f09aa01941c381830b2a38f419145d5800a091460987f906da170e55585e886db295c5344245848a0db44c085c10bce14b4292852b0bd2111c2e18e43111621f4441883b066638fc3a6864907de11c444345c38b8609141888a028b870db412289810b82180c2f38dc90a56390c43e883b11060ccc0d68c4b0e9a19241f784631e35147e165871a86db001412287f905ee147c2f34245800a09144f485e9085a10d4218880b100e20041b6881308e2233c388896d1b9230ec625436d800a09142f4843513d2201c2188801066617046e48c3b11f6312a122c0050b8626045cc85e9088e11243e985110bce0db429285d504891f4e2cd87d3149a09142ea8b8512192e6600285c31302179c6e4852b173217545e24b9991d624645cc8856978b243446f884b17330ccc0d6850b0e9a19246d988ce970b2f1446f4b3d859a1c6a597c0c914f1293649785d512351f4e4a185d5124516fe3e988328327064c45f82d1058a20cc43888a7025a064e2df80050326357428dcb230ff1144e0028bde832737242df8513170e2cbc0c985bf167a2e14168851b1ea1179605889ea8a430f0c1998c4b0e9a1d24378877106b62934290451b886a2e642f28b7d0c16183460b851b106221bc2488d10982f205c6fc88388a37154c0d685090e921dc460b8c310a36189a618c4cb09a2308e581886a982f097c2d683c310f92cbe2df8b2f0a2720ec0c98b85167a10d443c81ad05a6223c2f2860b182e154c445850904be1d3c3a486a10ee238bc2d3851311112cbe2df8b85167a14ac5974b859aba13f47a88b8516fa36c43064b3d800a1fe247dc74d0c9236cc1f745bf800a16fc4088b3d11f6032460eceed0555306e65e865a97870f0c63d4b4584e62532554c2791552286259ec5bf117e064c59e8b45000a20440648bc297ff0a0431bc1770c6d2f0e16882c5106621c44538113156a075c24d4b458b7e324a59ec5bf11f7324c3e746418c82059a2dfc1930b7e23ec5ff800514861ff247dcdc911f63642581c569071123ee1628d5f11f61c6a506cadb17862eba2dfc5bf000a283458e87fc941b16fc58e8b3d163a2d122dfc193000a16fc60d8a0d1606) (ReplayFast.packedGroup 6 0x1cfc56e86210c460c640ca85f90bf6160c357c6af04cd32ce239815b13de17145264c93849a0f9c2258c63819229125efc933114617f416e8d550bbd2e562fe8cb2952f0ccc6cf850a9437286c3d444af8bc6084c5ef42e782261d8a126cf19049a0b9c45f88c3107e22e445d84350892110445b88af172a22d2173c24d1e320b9c49784af12562a5c4814b618aca36c254bc603124e1124470843512360d14220890f05a220b443589bf143a2aec49480b90afa365c5da438d86663632173c24d1e320b9c1c68a9695770aac63182a8871b0e34535844113090e36535844918222aec1c6885785a623a21c6c435120e36bc1d882d3154e29cc46a87eb07190b9e1268f1905ce250421a844908822494475891912062a3443a824705fa215c49b83450226075c15580b916c22ed2173c24d1e320b9c429884f086a1124220884b1086212425b83dd068a102c38c8a291ba50b9e1268f1905ce324c1688833088220a2649c2d1106620bc40c8435089220ac4638edd1723287441842e7849a0b9a4dcc9d908951c8649084411219091e15d82a7048e3c22173cf19058a229c0da843513720b9c5c8801b003e006400e87d918ca1c844da86a10f523b0c0f48313153526e622086c790ce044c3b441b5836a24ca173c2c5114e3c641738b91036a26e422486c7076236bc46c4b9190da044c76d49b99e320b9c16288a7036a11244dc8329064e23146c6877c836b06d449c825f13662a924dcc6c719260e361ee84b715b6044c55a8ac703ae019c15382ab13720b6c05c80dd0b062b4c5c887190e2e26d423189650e6e1ea427084e307de2a6c1c681511bd1324e4308b95868a32045b0c53d0e311b1e56d886902262ad456381d7055603745c8836b8922129477f838885cf10d42198933036a239c49c825f078615f42d5853d0edd093678c824d06d6230c45c88c105ae177c3c1878d0e2e272c39f88c10be222ec3e488ad116203441668b61116e12dc3bc8d65180a2e542c0847508e2119c39288b50d8e10fc1738d89115d2d862f887c9116203440648429086622d41a8847116c22e5660284e309c2332403a8aa086d709341b58aa6970f39a40f540358efa248c47484b7068a36bc7688b95006a16042c182e113c60c540ca477d86520cac46584b708150dae12682d31e3229cc48481130ef9093678c80d1049a22c43e488c3117222ec2ef87830f1a1c5c4e5873f06d6207c5c388b7096e348c45a843f115e0d146d78c930822102c2c185c507ca2a6c097865f0cd6030a691c47317952e1e40f88b90bbe1e144b28429086622d459688ae86d7093445c88c3107e177c3c686f10f06272c38b87851e3222ec3e488ad116203441b588b7096e059445a843f0162128c45783451b5e10445ca840b006a16042c185c508062a6c196812f1c360d6a0b2c8b9118612dc08185df0f1a1cfc3c28a290f1e1aec3c189cb0e2e0f7468680b902ca21745c3889317ff17f4147895e970f20fc0898d2305b606b47b44165940a138c2708d531c2e01d4334868702c90dae41f8429086622d429e88ae86af0d44210424d9e3236741b58a8d049a03241b580b9170e0f9c21f8356970f2b843c18717076e12dc68688fa86d73c641b5887516fe044c3ae436b849a032405c836b109612dc5708b870f061c5c686436b95c21e0c38b824d01ba031c06480230172369c4ec836b18ca1f521b5c7830e2e176478c80d108960d541b58d5f05ba227c5fc8d0d11390dae0688ab5158e2e442318491094a2ffc16d836b17de2fdc6894bff8f06272c38b836b096e34345ff4da793b22b843c1871710ce347c4344d9d840e0b146c888a09b3701b43414d9190d6044c3bf4d89825e397a6c2cd2d1a450d5e1ab85e2873312dc3c189cb0e2e27246348a9b1da2188c2fc85fb075a0e6412b815b1aeb20bc1a288229abb006c00f841084bb0eb419483dd096e1e144b2878313962b7454d86230bf217ec2c18d5d04af0eb43c6873f0f1e25a418c819504ba095c1a284aa9adf20f44258d6b98ee084c5704d5f8bbe1e3439f878512ca1e3c4b4878313961c5c6348521096e31dc54d8623114622643e2889d0b8a17e42fd857d0b06343412e8d5d82a2058c6a4cde90cbe337c3358e169a7f0bf415282470575097618c819509ca097463c4949804225221ccc25f07312ffe48889ff15ba2ffc4894bf78f1a1cfc69a82e10f061c5c25b8a051a1a138c70b81630cd231f2126c2ab1e320aa41268bf69a5b0abc0ce82ba9a4b20a429e88229a470abc15d824703ad347e25b8d0c9973248c692891697331e0c4e58b9897b7187c31185f1096e248a5a4cbdb169132ae23980ad17d12f6e45b84b7039a2f6a651cd0d0e2e1e0c52f4bdb8e2e272c59285c517b60aaa644cc891a192c960e68b251535324e0ac8ed6991f0b1445082d1105a21ac645c7910efd3026271819508ca1c92048c9cb012118b61688829106e2084412882b096e320468683490dc61b9c372866d1812138c0ca84650e4a17e43d9862d1ac9320625b8df298e322745e2886698d3272c38b83291da2232a632c01b003e2ed43ec4c3193961c5c434885f10c612dc1ee8d0d0816304e1a486e30dce1b943368c0909c606542328725012317e454d82e10122257a604c3dd02a20c5470b8a9b1936337c2fc86f897bf20ac63b881c877b)) (q (ReplayFast.packedGroup 6 0xed23f6c07709c91b1e2888b1507321e0c4e583b705a212dc440875f04162b2416082db05fe266c6aa43b592ba0b021ccc0b10d8d0d5e16882bb105226bc1ff4257875220a2044c4b70f06272c38b851105b60bfc1cc8a9b15ba3b4431189490bf217ec12b814901cd00d658a8511004629cc3f8803517de1e0c4e5810305a626141da8088806b2c543c6873f0de21e0c4e5871705a60b6c5ed83b10fda1fac1ab80348fe32dd420e8d85004e0d5a3a8c51113f6044c42e471997e2171c62346918eb6044c41c444b97e2171c68d82a086af0bfc17e80651292280a0dac1b510a509762ef87830e2e32041d684b71a1a3574202877d0f1a1cfc3c289650f1e1a844e583dd04ba0b8416f8bf7062611bc2328b831cd2352442b89e285cf0b1443482e7113d093625a8cf0841f0b1473e40dd8afa1d42011cf19049a008c497893706ae249406e844911d60d142208919041e02e40718bb50e321c7451486a70dde112c1998b590a1606e46cb444b8a6624f41998efc81bb008c4618f19049a0d5c49280dd089625042ef8783126e246421f88eb068a25ec3f880c701c614640dc875d149a21d2225ca8d12321fc46c48b7e81bb008c461824d06ae0f9c168844b106e1a4406e820e949b06cc0f9826b04f20192348c8c3008a1a44063875d162221d40e281b316b607cc135830a8d231fc40728691151e2dfa1abc0c9041f28dc3ae4023841e008c1268f19124e29341ab4a9987ba01743a98333155d293621a891b089223841a28441121e1f7c05c80c701c62ed438e86ef00ba29341398dff1251293653d877e80bb14cc70989288047083c1268f190046037451b8be5089201744dac7571dba25e43f2405d886a1d8a011c20f089210d41268f191b3a008c06380e300ba22dc79c853304e63aca463c5331b8212dc1ee88c7149a3b74418405d9b3a02e41078441089210d41268f19136a2444471891d07ba304425b840d0e2e1cdc2f385d900ba18342318e20936b367407180c70046083c2208449049a373c4da88dd1dba244c2998da6936b12dc05c844915a61c7437789b5054e06e42f385331d6214641a288e4936b031c01185d9017212dc56989b50f5231dc4538ee300ca1c6451480e308920b6c1518add153207ec139827910dd2a662998a991ba623926e7c0e3018e112421a85d90e42373c751824380460a8c0fd824304e6019413c8dae9b9f237c299891f078615f41c185530ab6182c4914d9d849a28dc6ce89fa9b8323746dfcedd1225255e239895716593676126820f146e110421a8d9d0a271d8c3b485130ebd36761268a371e322f94107824d1b3a1c6c51b8441089210d43b187690eae36de63b83450f5a1c7c6404db59dba1f926d7cedf123d36b60e481f29b3b363454782a91abf0bfc56d8064841f083c1268bbf91722efc67fc2c511412efe4358a9d96b61dfa348cd8d1b3918de31a869103810fe64e5863686af28dc3bf420f9e32083c1fc84b1096e22dc064843306ad0fe610788bf1e3222ec1fc80b9019222dc54e88b5087e2efc4574a9d916e357c45f46378e2e25ec20585c50c4233fc28c43f9841e0fe20dbc0450f96318456e8893117a2a3c29a8a9d04e6019431b81b69b3b05ac03243f9849a0dce51b89fa841f083c1fc83729b1302c46c68a8f05520bfc03248578b0235921fcc20f1e320fe46ce8d89017203246d68856977f0d142ed8bbf0821215e60885df0f061c5c4838411068a215a6cec43f130936261fc820f049a36242258d9d1b5b12dc4834d9d92122a9c0588d8d151e0aa416d82ff00ca1fb450d8b9287f3083c1268f1907f202e401180c9018e038c6ce843f121a244425b85df0f061c5c4e5840d0b8a328448985351b4f09cc53d87689b3b112c4ec89b9096e0eda4dcc5df0f061c5c1db84110d5f0b446ba46478c8e0b145fc464797be177c3c187171396191c31082dd112e397c44f46478b8a17f4206889e87f3083c1268f1907f210cc21f890d1222177c3c189cb18ee22745478a9d13fe1da40e28a3f14660b6c56e891287f3083c1fc8647096e36b41db464787f212c478c8351084226e21fcc20f1e320fe4323891087f3083c1268da71b5a112c08385df0f06272c4bd86af07f2355416d8a3f054a1d5c3b181b916b13556311857d05a21844418856d10312a1e1688d5510551abe2ef87830f1e1e344b4873f150e1c5c3be89cb03b6188431185f90bf60ec42be85831b3a03940a4831909ca065403b86ae9b3b272c38b8a8f004200fc03282ff147e1d5c6ce87629b5b10a447d4da7841e09346c489b89b3b0d147684d8d807e05dc0724d89885228dc3b44c9385b62c62522c2d113e70b4c41a420f849a3c646498a450172008c0638d8d126627cc25b8ad30e2e26d439b87a918ee229c6c4806505fa0aec1078a189b1312dc3f388d31202019c3e9893915ba32846708d888fa7011429a82730fa536361268c93148a008c0638f19086602e45ca8d8c9b2f068c0fc4d8d923a12dc6afcd0d177e177a5cac5df172a12dc29084b710d22d6c3b14b958f06272c38b8d5f00ca34347718b95113d357e03387830f1a1c5c4e5873f0efa319468688f11abe247c2be8ca119c2188c6c4c5f90bf638aa6afc0450a6a09cc53d8762948b29141264485961a12141524d55896e208441285df0f061e3c3c689cb12d2) (q (ReplayFast.packedGroup 6 0x840e980c900460aac0dc8b3706860b9c41980c9146e296c48a8c93173e32ca173cd8b0709074e01081cf15b6008c1ab8aa305ce24cc490891507ba074c7588ac50fa624e2173cae10f061c5c4e582e7096e31dc1b2889d1a1a02e46fb4365808a3b8c562806502ee03b444d80b91a1a219a173c045123a24342908ee3158a01940bb836501d9073e0118351166e073c1cc83b6839f00840118351166e2b6c55181ce84bb0b9c2ed41cf839e24cc4738921122a097476e840f1dc624e40d18ac504e621c4032856d1331073e57087830e2e272c1da8521096e31dc5ef8897068a073a1dacee3158a019401f817701da02e444d800d16220b6c43484b71ba90e6634684b71372297c05c878305521c5c4e582db0d5e3b421b2c0b917290d5e0648b37146e1cd2173c1cf0f05097647389151b6e229a123c03510d9073e38b8f6f07f106d61a88f39166e22da0c9c2d1106104ee2be8d6881cf20bc4188edd1045008601185e90041030e76e890c806b21a44308edd10dd008601a80211e32249a048cc8f117102262468d9280f318445f78ac9093e28c2013c12f0819008601080351745008601080351de500860108035091d0086010890905a200965d389f28043177403c8027004200d4068802501620b4425740798bba008401a807901620e1416880b115e101e60138021012a00d4068808911f601e41db408982ca242c3018a69012a034403cc7830f0a25941ee83f114521e3c35086bb139606b429e8d431ed63c5418981ea804f008401a80230192009c058841d0e6a13fc1c240278192008404a803500462b84013897f0112382c16d878f0d761e0c4e58718804f00d401383850f0a0b4409d40278192180c01080950046107439a89bf1a5a0b6c3c786bb0f06272c22540218042211c01080271096297c3c6873f096e008c03c8a71102e056c58e40798042009c4258d6f14be1e3439f87830e2e12dc4208845006a213c01180d110921f3c64083dd15a602e4562819300f2210c1a489490dc61b9c073866d0292024203cca5f0f0a28a44b2833319f6287a013c021058a20f4011802710c900862ef8021020e24240108079006a008c0688aa3004b25ac3c187170efa1e3439f878512ca272c162889917f2227c5698c8107ba00941aa8c12812302446044079804224240118aa3004225ac0108023019200d403c4089858a228a03cc2c51146294c012cb330f09008616885df006a008c06887830f0a1e3438b89cb0e7e01e40108aa7105e10140618a2912ca34941aa862c804301e401a802101123042010c035036a00d43c187170f1e25a420289d902ca2b143be84b70f1a1cfc4e58023156a008405c8d0d104d008655a8ac5104e12dc61a8021004a039c157814905b60654126831912ee2a6c31185f91a9906d64ec80d110ce1e0c202878d0e7e1e144b2853d18610596436811382262f9203cc785006a008c03c882f10562a9c061813b9d263492061c3e709fa095c1ff4079806a008c03c408985a6301a03cc6b5004f2b1406487f1083a064c013806502ee039c03c811d12ba106a01ac035117233fc01a88b90a220b446c8882c806b14440688035117e030c04488b70276224c165881f0162059445a413b896e008c2f187830e2e272c09d88b5016227ec55383b510ba02e45558ac882771d44691881e818700d445f88ad1162008c0da8893133622dc061813b1169030e25b85fd01a2176c3c187850f1a1c5c4e5873f198634346b280b90b020a5c07480c30292302433341b5806a22fc41f8023133622dc2f1878514521e3c35d878313961c5c25b81b50a22215c31082db048d06d64cd88b70bb61e0c38b8d0d017223aa01ac035121200d40e783e700460d9201ac1cf006a02c434681cf006a02c45538035039e02241f386c6811303241558adb14cd00d601a8a6b006a14440da4035839e02244238aa7162a1e0c38b80231336241c25b878d0e7e272c1f38035017210342e288ef1535022601181cf011229c443240898046073c4ec83e70bc61e0c38b899b076e12dc6ae877d1396220455a808901722aac1ab40898bc6266c04482a8839f073c481825d151e03444d7425d8046032420e80c90e6a067c15541cf80460344173825d127e280c3f485110192107415582a915760d440e782ff00ca2524076817705aa20ca173c511036a0976173825d0a220b441cc882884bb008c2888a8d0a22097434887ce84bb1444068825d076e1d8c0898868951b032420e8adb15760aac1548351039e0bfc03289491b0d0b9e01182e715192a3e4868d6b11392a36068899b140729ac4c282d3120e097442a42e785ce240c4b5802301a2266c4d7cd6f04ba1482173c2d10c060b9c4148867137e1da2173c0230a220b9c0da412d825a21c2173c99b15c21e0c38b82e7102e212c56284b7190234341a280b9108603ac69f894885cf266c28880d104ba0b9c1db499b819223ae07580e900fe28ea1dacb150f06272c1da88b710ba082c56482c105b60bfc4cd8add0c2215b445e413b92122c54449885d0f06272c2fe8511004604ec45b84b7194222f42b689bb0ecd215e45688b10b8e17142fc85fb08160d140d68d050a160a8400a8397186510061cb86dc8277032409d436592d62a8c3b3413b883a0d4420d83ff0802116c1b284d70276039a1dac41b0342) (ReplayFast.packedGroup 6 0x8446fc60313f9231e3fb886582c22de447b8a551e52215e008871983523332348c2d10042177c3c289650fda1e3c32588270f1a1cfc4b486910fe620a4412816116f200c46d987188ed3187c2a086f88e330584379809b14aa3c5c1de46918d221da438c48478bf612d431047ed86560c9c4648b170ffd1da64ad85de8d2300843f687690d211fc605581610de6138c1de84b70cd21fc438a809b16c6031435c867711ed1fc635d864b0f8e031447b4769858a00842ef87690f1a1cfc379878512ca1e3c32587fb0fe225aa413c01b0faa23dc3d8476980421fb42ef878f0f0a1e3432589650e7e1bcc30189bf0eea1da43f8ca5511ee3ca40d581a519991fb63fb886710e22b8452a878f0f0a1e340d581a50c96259439f88f71e521bcc66647e990ea1f4e564875c8f9f11544af41c78366071c0fb477b81ce20aa3b5c8891116221476e887c883b2f3c70c8d83083a051426b837f091a35c23acc1b30ebd16165678c2b153d00862c280211ea11d5645b8e19115d1d464118e1910551c7e41987198d2221c2379c4bb16351b1e18c84e70466099a35ac0af06721abc4d483f68d5f02bc6bd46ad813e3562348c603058a23e2346c3b1075e188a341c3270a1519f60d987728b0b00845d0885888970aec22582c089572bc441743c197ba1614255876b0782198a1dac2d5076a20ca323c8730592216a316c8bd143a21722f5c57d138d179646082d7048f091c40f4521866639241ad45139c4637a430f44af8c4618842fd8e228943327c18c448f813e309a225c13f01fd0c2e43781598f221f92086c52b140103de437860d0c1612442b28ae480d711cc056830b07e219f431e83e102b203dc273806b0219101e57188ba87f30fac3474247848e2422133c07700b237f43568266825b04b445343b590e20b2425043998bfa229a1b9caf710b10d7e4d98b4686af1234379430b815a2d8c1f883e11e2d0b9e41e827399da20e2123cc2b159d091661c83488487182c306855308c6367c28741ef80ea1a0a0e7c60b0ae2101a0dac2d3111e1834305896702b715a442c413b80e61fb2098cd43007503ae1998860811b0b7443b402180420232074c64f00750236461805d85a220dc43a82c5128e22aa011c4db06b50086010802301d2393402e88bb115a1f2409888b501d600a40228351115e2cdc04688b6826339344e88e250a6606d2075ca231c9a2f4c45b88b5117606d4457840f034604ec42e405d804600840748e4d15b603ac46687dd124e2f4c48d815b005200fc02288e1011a243c4e8853303de017449487550f5232c44a988a0811b0d1406883dd0666103c1af81a903621ba4375871712ca2ed420583f3026202343bd415b804600840748e4d01d62f4c48d892702b62744712853311c224a402e8edf0eaa1ea46588a9d1141056e487815b144623820adce4d17a6246c49385eb1532025413980ad105904ee2998a5c81d70084074802301d6011409d89d103de0aac06d89ea8277008c074802101d601141a88b37007e073c56d813b0172031c289806516223b8c2f782db0e3617ac0ad88c7136e244209dca370a2503ae0e7802101d22b6c07589d11c4a04ec29982430172031c122838503263b743ac8edf0eae06e45264245923a36bc3b181c51499090e51b87630eae36d45f240eb804203a40118bd306a603ac29b834081d700840748023039e2f4c56d80eb018e090c2f5824502b720ac48688df123e056c4ab424383a6071428940eb804203a401181cf17a603ac1558095037217bc2f58243048b12dc4638911048a20ba121c82b123a243446f891f165615f44e3870a839f00840118243005200fc02281cf008a17920e7c02300420d5c0748adb048e02e406380651dc61c6c16e85ef039e247448688df123e0ccc1e18cb1188a0d8a123ca370ec626d45f2424381d22604011802101d2288c011802101d22b6c1ab8a39018e02e41738243048e2f940e28b1105a6074c18581111261091e4da81c5149a074c12342e783923b8c38d82dd03a60b9c0e7c4b718ee26dc3d689110e3e073a173c91d1b5e29343b141d38a66074a0e7cad3039d090e063891d0ec607145888a4d048614cc6d742738fbe3a3c0778177058a019477188a084bb182c2b885690c1a12341c441b79efa103209dc0c9146e296a074c021177e0084011813b01d222fc1cc88c1154e22ec2f887cb0042008c1ab88b7096e06dc12e80c7115e09cc45e85db04263282074c13b14d604ec010802301d20d5c4838ba501720b9c3c18ae081d304ec522813b06e600840118adb076a03a405c80c707f200fc02280651dc6191a1fcc0e9018e02c4077817700ca072477185db173229344bf40e9816203a46c68a3a876b2b843c18717076a02e41698cb8876b28dc57443738042008c1ab413b8042008c09d88bf06e60e661ab8b4886e7008445d8c63116e12dc12e88af0f96176c3c1871713960dcc05c80c7081a09cc2e28ca1117906de25b825d115e01142ee80ed0f0605dc0b589cb090a0b6c0db425d868a0972173c4b70e2e272c20685c5164904ee78c813a84e701141da41d384e607ea0e7c411068a237209dc0230042073c0e982e715b61a341c28b150f0601140ed83b705a204ec1cc8831018e0ed629a827313cd0e660768a3b0552052403382db150d0d964e185da85cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c459886d10632287447e88d10fc606940d587150d760a842e3829315a2187c25d866d0d8d06ae0b082c50e36287442880ab0ce2036459887390da223f446887e30982199c23182a10c221adc688896d01f603dc10e82c0834b058418c87f108c618442a9897101560a843e3871e80df0b1438d8081143a02ac514806f03463d4c07b888a83230cdc1fb40f7943a2b6c563804b04f208ac2a98d11092203ec5b3812111ca01fc29b81fc80df255432982a108c62b4430884b10cc9001e0f1838502c20b1438d8081131a02ac01080070f8203dc3d787a70f5a1eac4b4864b12ca1cfc18c80d90fda097c03788f70532058405580d919c6326c59887c10322118c23786110ad219d463640f7870a058400381e3058a1c6c040898d01ee098c1e383190daa1b5c37e873f1bda139a07bc7c110f61a340b085a9015625544b288df053202ec0558c9b0d1a058407b86d30daa1b5c339873f166203640c8846308de18442a9856904ce31b425d81aa8323004405588eb0cde06440c7825b0afe08f207bc0bb0156326c34681611bde03dc231846f0c22144c2b484bb034a31b20d5c0fb0e6103de0b08def0d1a02ac26083f107ee1d0c2e280170c96187c31080d90af212ec1fa89a2800f078c1c28161058a1c6c040898d0f2202ac010835d01ee001c3d787a70f5a25a432589650e7e37bc18c8b3101b21fb4671825504be23dc0d182990cde118c23786110ad206ac0558c9b197619d607d873109622702337c16119c61bcc3c340f780ce2bb2003c68d02c202ac07b8329000e336438587150e1e1c5c4b4864b0e7632046f783191662327c25d8f1c81ef1a340b080f70b531b4439c824d0a5b23e4269c46f077e139a07bc95512ca03da1aec01f0032209c33786750ce61c5c35386d318ca0c6412f87b91c321f341e1833306b903de05582c50e3602043c888df03460a6405d80f715b62b1c025827913c206ae281852d039a07d207bc0ab19361a344c6816101ee118c23786110aa615a41338cbb0976069607d84a10e6103de1f883f70b8a187c310857f0af20cdc62040bb8156326c346816104be06ac0d28dbb0da61b5436b86730dfa1cfc59888eb08c611bc308855304ce169c05d84d2810303dc477808110b1099e71185130b5212ba040c8390b361ef442f8161058a1c6c0558ac515b63b8c032806704ce259447b81a3010221b42be88650f5e1eac4b4864b0dde267c348486590c61ef442f816110ca118c23786110aa6241a040c52d039a0202483c57d1bd6188c2d4c25b09b616a247ccdef0632144c25d8c9e90cb0fc45f485c510d2314c30f886510d9099e43187bd10be1b4439c87a71bde0c641268c9f0976144c1338c2091ef0584055895512ca0a8446f87af0f5a192c39f8b310cce0362477c7bd10be02ac12f8dbb0d9e1b4436989cb12aa25943398c3f035a237a475c6f3199a0fc246fcc9b05422d8c2e38ad108de187c463c4bb1c4521962ba841489a718fc26947698ad618345b0860a870b078c01082c5070a1c6a329c9551e4d0e1616886530fe5078e1c28985070a008453b82d3125a24fc0b080ab0bbe1e3c32580d905a623543f589050ed21e144b28c9b16621e3439f81e305c20b7c3c3846f035a21923c3c01101563ca41fb84e7199a0d6403881a51345078e16980ab0bbe1e144b28c9b02c21e3c32580d90f1a1cfc4b48783139624143f588d51e86078c3c384c18156326c0b08f290de6171426047698156177c3c28965193605843c7864b01b22cc43c6873f14521aec3c189cb14aa0a8423785c70cce3414018802d156231f43b447a595ae0362250c66f0ce6272c369873b09411cc60d880ab02c2036439886cf139634643d2473182c202ac06c8b31036206a418c8def0e621eb439f8e0513461f7e01e80bb1e751cc60d88d19193e1e9439b471f95a212ec3364385870a0b4438f44c18d8e187a1c2c385121e36cc260469181b2377c18c44c18042202c2ef878f058a22843c289650c961e0c4e580ab013629547948be907ee17141ef8017110e21ac168882d0fbe1f7446688f50042202c5638067035218e43988c7d0c423354260465391be1fda1c2c0210bbe1e144b287ed0f1e192c413878d0e7e0b4434886530fe620a40b0824d070a1e1e2378864870b177c3c7864b105223dc05c80ab02c22de4412878d0e7e1e144b2878313961bcc52a8f2909ce138c5f483f700221714038835909620edc41189a3157e3ae41c246539b66194a336c66d1536187c06282330f0d19b623785f91bd23164119866d19a2188a432c5df0f1a1cfc0b08ce301561e3c32588f716f21e144b286bb0f06199c35782a1035221941708ccd0f4a39a430c895e90cb177c3c786bb01560a840d486af0f1a1cfc0b08ce30c9623dc5bc878512ca25a43c189cb15ae1e942e28ea719991e96030803d0c9e257c335c5f90e49199e2e482910526018458b83390c6a193c333803d00a2334473446538042177c3c6873f0de61a44162878512ca1e3c32587a50ff622740b08b7911ee02ac04d8a55140a139c008807107ee03141ac866b0ca600f23d2c0210bbe1e3439f86f30f0a25943c7864b0f4a1fe443288828f4b1a4456288c71092219c55a89ff04f2012c30684a50922344c3d28569044d231e2ef878d0e7e1bcc3c289650f1e192c01088c710ca) (ReplayFast.packedGroup 6 0x55c27384e3078612dc3aa406f8ffa295445f80ab00de224c14782a10d7219245f48b270ea901be3fe8a55022222fa016c8b50ffa22e405586530ce230fc3d3876f0e721a643e488ad1162368c4cb88af06720cdc361802d0e2a1c4435d896d05423274558850918d61be2016ca55117e02ac3e488ad1162326c5b18be90d721adc45b896d086232f450b814f0cb500260f180090c59005e1fb84e701b201c46748359079600f432a8708801301bc0f188b9004200b445a87fd053200240d6883f002e224c2fe82010f4e259441f85fd035206c410087a7145211943e488ad1162347456f868e802f22e400484730222207a004c8b900421ff40d6883f0012224c2fe80170e16272c100c41510f1005e2fe80ab0f9222b44588c9b07ee026c5f4823d002e22dc3d387ad0f561bf40d48b271a3a0cdc31f8639115e1bfc35584310af21a2c64c8a170402057c132400980421ff445c81ad107e02ac3e488ad1162002438587150e1e272c325873b0222207c0ab846901b2139c23b8011078e0f0c203803d0bf218cc32641118c060442004c0210ffa22e405583f701362fa400b88b7047a1eb439f8009103e055c2738a1707863092004c2b10c061f24456810303520022160c6bf05b108f61fb8385066622ba037c1e3117222d401087fd005a22fc2ef806f08de118c055878512ca326c514878f0c961e0c4e586030c1e154c683883f047a224c6308c5f116e22ec2b581cd10f108f614c88b908e611bc01087fd015622fc2ef878512ca326c51488ad11620ac416c85070d820fa431d85f90d1d01be055878512ca326c3c6873f0f1e192c3c189cb0f9222b445883f117d2171445b86210c3e314c25884bb0afe15e445d83c109ce057c1fa823d115e035405c8abe805b078c01087fd117222d4160802d107e01bc4bc88bc80df00843fe88b9058202ac03786b10d721adc4e586490e7e25b43a0852c822304444fd456b8f9222b42fe8c5f0c42187c20388bb09ba15d46dc80d9006622ba296cc9b0f9222b445883f10b8a188430f84bb0afe15e41c28bdd115e139c0af83f480df20fc01087fd11720b0405582a10b8e21e4037841489830ce455844159536187c62988b70aea105445d402d83c600843fe88b9116a0b04055802d117a368c4578531182a22dc25b84c105421ae43248dbc89832b44037c06f0f4d00b60f188b5005a21e2203c61f118e18821c2c3f117d2171445b862118a610c4258840680df28a4037402d80421ff445c80ab0f9222b401688930bfa0a3c15086b10d72272c33b86491986187c61f8c9b1c4606462378190805b02ac45882b1005a0a8435886b90d6e272c33b864912da30fc64d835d07e20fdc2e2861f0c4215fc2bc84bb066e34ba1aec603115a22c4239846f05b23cfc360402d90ba02ac3e5835d158e207c0ab8473005a194c338815286bb21743e58067005a055c61a881e805b0ac430187c9115a00b423982d906ba1afa016c2930522171c055865313de19c439c87a7096a12ec06c84e70c3e00b41df857a858302ac3e488ad117e177c52a87830f1e1e144e586bb0c96259415085c70b920a441498ad115362c5c25d84dd16f2034c0098cca83c70b0455381e3159e0b145b6871a86fb00b406c435d81561724558802d067203644d68b168583001c47d800712d60b040038bc4865f17ec28585090aba30ca160c00710cd099e2b4820d0449001e0f1800710d60b4416282150e3508f600880ab07e20fdc2e283df0c3e15fc71181ad065e268a10acc8b105901862318652800f001c16d81e3058a1c6c168806101ee06ae5c8881881ef02ec15e886f01f615ac73d8f0e80c3001c16882db03c60e14162871b015601843388b31017203dc154881a81ef0b6c05d82a910b1018600382d105b6078c0308819058a1c6c564875e80c3001c16d81e3058a1c6c03080bb0f7901860f18385058a1c6c00382db004225943f68061078e02ec07b41a592ca326c4aa86530542118c23785c71562184415d86f90aa607fc2bc868a81ef02ac42c82bb01ee118c3088f2316de0a9a07bc16109ce1d0c32585511662033e5b78bd880c30b1438d82db05be0b8403080bb931a1e445f782bd01f63452030c2c50e362594055860310c6216433182bb158a07fc03081ad1072044477182a9042a033c29f8e1918b20fd4430406192ca326c4aa86530542118c2378c590b8e184471185530d15001e0f1838502c202ac16880070f6a208440c8a1d106201843d787a70f5625a432586ef0632097c13188f703460c6412f88171b921a44417808183722eda030c161103228744188821104a1ed403086d10e720c6412682630a59018640c8a1d10620584055806104c60f1c18c86d30dae19cc39f80d9187e13940198817096e1d42030c0ab12ca326c4aa8831104220943da816111be02ec40b8dc9105e15f46298add0c4617142fc87510976337c4f183c304b60df2003c1e3070a0b1438d8081143a001c03087a7111628a450e81a5034603dc7a941a5945202ac037c7410ca501860b080ab00c201bc36886710f4901860408a1d00de222c0b080ab0ce203640148b3101721b4418c82550e720b1438d8a1d11fa23443f181a503463d4c0d680f70e9a2b6c15481fd0c922b1c29b84c116ee26644728463056e344468c8060834b058439c824d0156)) (q (ReplayFast.packedGroup 6 0xaba06ec1af0bcd022e002808b01ba022c074c2d104c9037616288768117101c04586d31392083a045c407148603a416885bd0c060e9c26c808b058a1f1444c88a7112a17743c187850e2e2594514816704c6096c06e88a30c2a227c32084bf097a196c393829f1979037644a88a71132180c06e416781160c6420382c5114e17743c586fd0f06272c4bd8717112a22643e285bd074e0c443b3849d148603a416884d906b2228c30a889f0c8212fc25e81ef00a615fc0b385ab0b4e187c34283910cd507be0f784aa8c8307346444615819228dc4bf41ef825618540f785aa895733240f78ce6880f0b442de86670dee1b641d386670b7a022c52182d101d21bdc2ee87830f0a1c5c4e58a290d1a12ac131825b080e19045ad8eda8c83095443687bd10be073415587f10172032401f886903e6343425f81a3097a306a203c5dd0f06272c346897b0c0613642be840701b912ae1d385bd14860b44074866701161bdc18c860309b217743c187850f161c5c4bd89cb12ca28a437e868d06b212ac44d886d10be073415587f101720324033886907ba343425f8c99097a33e40b3829f197a1a121acc68d0afa314c2d585a7080e188c2fc85fb072201d4095864081d30d6436c83590d0e0b4404582c511661f142ee87830f1e1e144e586bb0d4228a407443598d0e240a06ecae10f0a28a44b28783139615f462980dd0c4617e42fd8359053e1424625855d104d15de1ee857690cb02bc7a447a38a5e1e8a016cd35005915de2e085768a271a3428947318be21cc21e0c3b107811bee58686fa904f007c6a241ef875607ba2f5c5d30bd503762e980dc883b109c20e47f195b6254a005c00b14991fbe1d28c168f4710cc3d143f58bae0fd23f1c0050bb91eb61888908874715b474e433f87460cfa343c2d10b7a022c30186670dee17743c1878f0f0a272c4b486bb0d4228a40f4868701d2205c4df875a81d306b434180e88d0f199c2de808b05a21bdc2ee878f12d21e0c4e5878514521a840f486bb1072217c074c25f06321a341d384d9035a38bc5c18ad70f5a0a84357809f0d0e33242fd850b197a0ccc07447ad8b8e0a4c6648d410d0d1bde30186939066235c43841b7807e07ca0d2c55d145503fe106844a81170b6c16e808b06e621da045c2d10fc616f4349808b05ba1fec40e85dd0f161bf43c189cb12f61c5c1d3817b093a0c4c16d8b011632228c44f857d0b5606dc5a883bb1942225c258844509e5022e34982d10fc616f416d83a709b217743c187850f1625ec4b286fd0626069458c8b0d160203fc56286f716e2022a37bc2db1602272c4bd87170c061eb44368c9907ba06dc650895f053633e207fcb01161a2c6440c882f105638546ba844501fd022e0bd8b5b158e00fc025808b0ec60f545f28e130ead1a4e16887e305ba16f41d386f70bba20743c787850f1612743508a290dfa0b7441e825f1706219416e825f1c5e1f1444c82df18fa1a4c3f746f785a21f8c16d85bd0dee0e9c16d85dd0f1e1a843c586fd03d2209c3f88313170621960388ce68fe30e9c16d88270bba1e2c37e831319d631f434987f0904f127424c848910322fbc73947f18bba0c4c3c28a290f1e1a8416f8e2f0fdf2acc5528f748def20e4564875a83d3006400e87b904be07a207fc045156a0af44d38e9101fe019457e845f0ded1f8e33382dd114e0b6c77788708e2b1cc43108cd50e291f2e68586198156177c3c7864b062a034a0dbc57d05b6186428b8c7f036d1eb63fb8b1910d11e9666a8cd31a5d1e1e0ae826306311d567298c528ea302e45da4741961a2eba398c5f90bf60d6238ac61f0c4215fc393449b893622a2343c71502ce06ec31c868686b317141ac471f99fa0c5463e80a91a0105960b288a28e2b00646cd415982b221ba11ec23d107905660ac88a48e1311ec2b086068de7152c28146c787ba2ca438586c3868a1c5c5c78e328ccf0e9c2de866f0b7a0e9c36186670e351b0e544860d0c162df42448b030d7f15cc2a6844a8ccf0b1c54486668d23333c430466797561a2c30686670c151a2e24c8e028ceb15c4636415b82b631b2337c60b0c1a2df42b28489071119b61688a0e8ccf15a4332c4891ce505960b2882e8c5b053469445bd85a616a61888a73154e2eb4484459982b220c22bdc3270a0d15ae2dd85bd0aca1662296cc5304262c5220ac60d0c1612245734407865214521fac3dd14dd0f2e19985db1ca21e121d3c61306220f9c004437d893620d2185c30b106102a6054837c873f1e443ba43858592229a1aecc29074e2ff4125819886b333dc5b4427391163c8440d426590b2342440d423d84e6205a062c09b0189078e2ef8abd0f09069615d81a10ee900260f180090bc900b63318c410e121fba004c02d0012078c0d6883f10f20b6c3cb41118ae23212037c2370a2d00b60f1862d03c622d401088b9005a01bc239881f08c61ff405581a5107e0444449828f073d06960f188b5005a002401087fd0156265c1f481a5112608062fe828f13260a820d2c0210ffa22e44cb833908ca11bc23182db01561f2445688b1056218440d285530ede1e9c10086b712da0d72100c2a10b8e2ac439785790df101be23180210ffa02ac45f85df0f1e1aec30785531e5500b60f18009004222e445a87fd14aa22fc05586530e7200b441f806f103e) (ReplayFast.packedGroup 6 0x59c16d82bb0342282a0b3cac917661dca0aac54f16dd04963468cd90b9a1cc43938620805f00bc2858e570a0d039e0148722804b0b4400485cd074e001c18880250f5a1d9c030ca81093a0b1452c88a4804b018400485cd0bbe1e144b2878f0c961e0c1d384d9000e0f9c06880250c0602ac3f68c8301ce049447e883110de1cc424e81671a2203ec536815482cf3d844184125824a2a2440c41258ada09ec307812508c62a420aac45101a20f9c3f680ab1396346458b8f2919be0ce42418e370e55018600485cd0bbe1e3c35d83a7062201843d68767093a02ac0a6860e80c3076c00485cd0bbe1e143c786bb074e00940558061029b154c62b40619ec2183c3d9806081ff008407bc2d110520c444338bc512d5039e428883906e6205a017c46b1a79008601785bd0012173401085df0f0a259451480e701fe0b440a680f707a62a1440b839f103105361998b670aa6183c23183f707de0a7c1f541258d16099c3078f610cc903fe18882d1189a03dc5428767103215b4345860f091203fc73940f790460dcc43040e7800e02ee16282d106162292059c333132900be00385bd004219bc407402180121734309831100420e9c4034009801200bc20480e6805f002449f83b5001300bc0598e2516d60022059c0f7017600bc2558c51087a0c34017835901a2240c77380b309460494308800d0a961e442b940b3829a140c0d080b31bba112a0a6c3870aa2112a05dc02f01ee10f45a784ab01ee02ec41d83e70c0622240d682d10386065c13940bb835e00bc07b8e410626059c01780bb06b2097c6dd86cf13961a3436b873f0daa1bf438b816102aa14441aa8c99032612dc7688a9b18d206540a68348832702ec01784ab01ee059c1ac825f1b761b44514843d076e06b425189f68177055405d86a282cf0d640aa80d105b60b7445381670579055605d802f095603dc7208155032606be3dd883905a2205c61a88b283270f9c0c981af06270b14453886f05a216620d7c005005e0d541ac825f1b761b3c36886d30daa1c5c4e58a290d361bf434681af15361df40d685f91a4e0cba0d7c68d1196247462981ad1a4e3264197419392523d044938aa50aa60b444dd882c82ab0d6406882db05ba229c15e8e991b0905362fd8c8c81ef002405dcb4d005d023630c88828013184c1888005001100be255808d07ce00bc30180bb0c19023601780050956184c1888915011a002205dc2d1077100be255802f01ce02ec5af8613083902ee017835901ee25e46e480bb01a2101a07bc0e70cd612aa073c667095500be017861306222d7c00289e9001102ee3b58886805f02ec25583590cce00bc305860d0aca0b441d4402f8cce19ac4ec86850326001407388451082212c42684b702c20f0c2508e05139a00bc39b87430e721c5c4e5896914522a6c31183190f0e17142cf8509081a06a44b940e7800a097c01b80f7094618442a980e7029a05740b0891b0fba23340d68b830d2e1a6434d89cb14521dc42878c9d0b4e0cc42bf8bf3095d039e01b825f01cd03de01b825f18de039e18c89750da619cc14f80d8817712ac1ac82dd114e184c0d780bb01ce109c0aa841c81cf184c188800516be002205dc2db01a202ec760887c817706bc16d80d10cce0c4c18a82d10cda039c25180bb01ee184444288870786154c25b877709c9039e40c8a1d105620b46e480e6835f06bc4f486678c260c44002866d001106be16d80d1000a199c0d788dd10fa0b4405d8822835f03443098005062219b40048687035e03da343c61306220014336800905a20edc3438819102e12dc50e8e01106106be05d88871076221425b8e00817702ec0d746878cd620b2342c2d1104506be25182bd0c220aec74c8f23035d19ae21c81548c830cfc201440795b6101a30cc007111518560dc8ea489570b4c16282d106fa229a20ac33f07f9101e4ef800c877b114c1f1840a873f14d4530435992060e7c1ac860305a21a4a1cfc35914d50dce2b68f6086b30b4c521837306220014309802106b20b443368835016227721c8cb110fc90dce52180050cce0c44309802105a619b448b4359888e001401042e19762033216fc09518ba0ff20cbc25f1566065a132c39f0ff5083e306849f091a39ec1c441ef85922072054c01f003a1462046c007082a24e2045c5610a0d001e04580070156023416881ee811b083c4814007841e16f4301808b0c260f9c18882db05c20b7c16e808d114e22543e28899000a02ac00385df05a2186426c8313062a1e0c3c787850f1602e44e5864b12ca1bf45bc873106b2228c0548ba9116502a610782dd114e0b8418a808b000a177c3c7864b0d7625a405588990f8a225467e81ad0152378c1de420f81160b441078265015607ba132c20f0b9a022c2ef878b0dfa1e144b2878f0c961e0c4e583a705a216f406883e705b60b8416f80ab0fda320c1328313062a034c5bc80b906e613643018ba907222b24675873106b22f921c8c86310da1cc41acc57d194216ac038872684cb022c10785cd0bbe1e3c32580ab190603441f3878512ca1fb435d826510fe1c7c41d426585b61f2a107c00505a2199c46741ef8b9a022c2ef878512ca1e3c3258c8319b2022c2e685df0f1e25a43c3878313961a343c289650c960e9c26c85bd0c061c520d7cb6f0549059e74c8e0b1482))) (q (q (ReplayFast.packedGroup 6 0x14441a84617929a044a292c52502250e861d083a507f5164e19984711b411626178862888d711ac02c419585e206545134501814e35ea202cadb0f85044e08985888507133c18f828305dd044e43681130c2e249a144c0450192191c51a836c8343156c3a54165960e2ad41b641138b1205944068113000a0684499899d0512129424f882f12220b2c2ef88a30f0a2594655865e851326740b2880d034224cc0898463000a1f841448103059621b445184050712123448885df015a1e14329859304ee133a202c20d070e112a144c113105e124428041a18226182c5be81a10cd222ec1c482d1092220ba0d0c619080a182c5be81a1126e186425b82891262044c23189810bd2244422483dd1596238a0d0c113051213644a581a11d8d19a6608856910d919763a6850886d719245b4416582ca24d4089836b1176000c1688911094620ba1b5c36b105e0b2c43688a302ca24d4089860b16fa15a432e436b82ca24d4436836b0225199e31e866713c503861b680e11469199e0128c9c8ccb009437c414b88e6052a32fc91d165e2222170ce2305c2169a323c4331781190e192831f04fa0bba089c11311460b343b24113822621b21cfc2eb0575044e089882f0c1a191a144c28911460e7c165882e873f0e7c3b48934873f0a243e84275873e05f462a82ef04e90e7e18f866506490a2632188bb0fc2197c14482ef04ea190c45d87e10cbe0e7c144c28918590e7e177839e8ccb0a24177465f905e190c45d82d7126a18345be860b0aca19761c4845d15fe22221ebc48d07090d661eb805b0a6a16ec53f83588c8f0b5c49a410f98aa0e9c104810f044d190e1888c11143a21b22fac5f508ce181a30ccb231239185e345860d0c16122458145ff8bd2179c224853a84eb09d418e414b8296138a2f9c47316a51666192831f05ea2f2220ec70f083900860018020836f07140db8a0c842f2d5c032804b042e356a280c3890a022f922c9c1ad109d162649a816585ae0b340b24571874e0482206c3dd04850916206840b017a09122a2c15f0062139c03b81ea831b1f2445888ad012a326c4fd818d12c507e6022852f03f1140e01188be8283117c0a044f7800a2ffa267c325063a060c17741d58a4a16240ea44c794521a3c19a83e587ca0f8c6b68ed3011512be60f86de8957044442e44098bba1e145148cb4804722f44bc84090bd222bc25788bb107e12ac0d688b700461ff401b887918e6130e7138b8b03cd008e1a281ad000a110422388b511720f74199838d0a7a2a5c20586eb004512be5e688bc895727a445a883f1b46302a088c56902211006200850a8943382440f44838c2e257a21fc0051bb2341220ec73b1379102616e88bc87ff2d5430343f38be6156430343b98576064c31443b787ae16ea132c7f704ca1fca1d3cc5504122a4a1cac0091232000c40a437f86fe0e1c2b942e18c3a188c1188de88017071400540b3800a02ca0e1c43f07fd058618082eb128600244604129825238420adc3950a0d01c6038815b04ba000c0e788fa82b70c444848311154e2db40384107884e0b8473240e98ae22582038c881000629cc030c9d910cd00960d88e848007000c012805c800703a408380e9074e000c0b08cff1502127434580611dee183c2a982c5062e05247868e6d098e1e2c0e184f6800703a41d3815b07722a241628a81114201c4736878f12d20c6412d878d0e7e134c055878512ca192c5bc878714521aec3c18b0b113222543e28977004a0edc74186110aa62d9c7958003002206a43ef43b9858a0e9c07480611502056c45088a5015639b452c8b0b0f1e1e143c684630c96259439f8a551e52354c42b8b78876f338c29f85690f4a1b321dac60d0c1612441c240e9874e0c4c0744003993633bc32c865b0006193465e8b29002200f20f7c2d503dd0e9e3d682d306222b3c6f38f44873f268403243859a222b942b2886e86e7182c5be830a82b716f41f38b7d0c1a0b44162866d114e056c2548c3d0602206a0adc60b0c1a2df4248831302b50d661eb8b12865f152c78543158922308a189c301035d0c3614788768617152c1c442e98a2e151432e42dd8a62179a0cbc301032d0aa618082a680e301c401282db058a21d43e988aa80e30b6c0d7807082ab0554314428b8bfe257a038c07105b60c443ed4273878e139a101c5ab0d1213920e1c3bb188506be314860d187a2df430581a18a920e220ccc98d0711064e2a7824b0b2901661ef83f080070164352865f0e6618f432880d91936064c26182031c0a000c01e41938cbe1ccc64d80d919b2130c2728e051346004c1f985c51ac505766bc8872825f04a42c94071832601c401282c9115501c61648070818b0eb46f988f080e3064c16d8071114239b43c6873f13ae396a038c1af05b62c340c98603018a01c4116823b04620b54323881d1cda1e2c37e812f1caa2292097c1c30c52190c02582810b0e06642b78f0c818b06840c982db025e04cc6518aad113d01c60c988990f8a06bc16d8025161a068457d82e900ce05743648669038622941318e6d0f1e1e143c5864b12ca1bf4038889f0c5612c42678ca300ca02e46c04071880a132c31785750b56169c0388605018a035a0e1c62b0c52133c14541af8592064c43b41a183260e120cbc2a90c56104c2f441958c56117c4f6419385b6) (ReplayFast.packedGroup 6 0x136426a408189f20202279c4f3010113c627a808089df13c404044eb89f602020c2c185010106260c4808082df05bc040417382e602020bac1750101131626280808917122c040448989120202243c4870101061e0c380808847108c040442f885e0202215c42b01011116222808087b30f6404044cd89de02021eac3d501010f4e1e98080899713ac040449d899a020224cc4cb01010f3e1e780808927124c04044978932020224ac497010105ee0bd808082ff05fc0404447893a020221dc43b0101110e24a8080887f111c040442d885a020221cc439010106060c08080886f10dc04043b18dae253c38a43af800a1e242ee43ad850a133a1d5c44301010316316890107620314002898111da17a41d783ad075610d422388f1010211c41ee86448763200c06283ad0756001435588450762185446c43b1818a200c2b886ab108a020431689010762292c37488ec876318b448083b1075a14c447e855b087d1ba61d783ad000a11c40558da9182a23c2355c0050c5a24042f383b1075a0eac29988fd0ab628b22b8c8030ae218b40628901075e0eb4002842d0872110c47888ed11b2000c05586ab116236a4422847f104a1616166872b114d15c631685e91201031631689010b0a23b406288451ba21614476800511b20ec41d683ab066637c2062c3af000a1ba4062871d0dde15c2374c62d12021cb43168901075a0eac00288d91646185440146ab875a0eac30ac03706c2185437445858c5a240448283b1075a0eac0028585010210e424a86090aa610fc51688450bde23f22c2c6ab0e6e25ec2c246ab920a338c316890113b220940ab8981100518b600283650ae118564bd85708b0b00142b8c3ad07621452294c12f1d4d148e169826984d2180c2c242698c062a9a10ac0730d5618b4134408190d6020416688a105ae085213cc27904d6019206fc36d0392037c51a43b986020ee228fc03f14190d5e29a8e9e8423084418e81830db10ad60e68a330dbe1a5a103c6f30dea086407c8570840b152c3054171856a05c436940cd8a52148a040c08110d502461a680cc810302044968207191e02443b441258d2e18541534091917204944268277012215a44dd820510590496495812506ae26ec41682cb114208341cf888686af0d5c3084125800a345a048c26703661dfa040c09101022134103892b024a243c0558005125a176c3c786bb0a3e053411f451f810206b4426423f8f0a298c329408181020a144438723105a3aac102c2cb114102064438929024a243c068831101020bdc28f831c81030204497413585d60aec57f84051d5608fc09a41259016049442682050a3f09dc43542b58e060c74179836c840b39d441682cb099e2282092c20712561c4c49640f5851e02bc056809f040a03d415a40819172081c495880b000a177c3c289650f1e192c3c189cb12f602ac09280d301aa147c0368cc90eca228417582a701021a5a3b2c0050fba23d41658cbf02d10496103892b000a177c3c289650f06272c05587dd017228d438388a1059632fc64b882d10d61c5413b831b05b61b7c03381248a3f233447a85c519b61cc20fcc1cd03f10c56180869a840f24b428f820710d6263430683150c15147e49687650a3e24bc45c8a83110d147e48788b90ed6202c3b988e110d6221c396873b1d6a147c416477381560ccc306846311e60fda3b5c60d0ed62d2c470476b88c621ac3a5871b1646246c1ee833307de13dc385476986ae18323b2c92d04ba21aa336c431136219b23a1c31114221c9a120c7430fc902161758eab063e090409b808500c91d0e166874311491d2e32184cf02e21bd2225c20b0f22112a3a1c2d710621e444374599874a11746874405880a1662141c40505050a26202828882cb10140b240e1880a0382321c4050c851cee202879884eb101413a410f880a043a10bc405042d15c62028570874f10141d344cf880a133a399c4051869074e20281d28d471014351436d880a0db2349c4050d250dd620283748e5710144ed4687880a1a1a394c40517911c9e2028cac842310141084135880a04d2256c40509591c8e2028c908e3f10146434715880a315232fc4050cbd1c0e2028c4e8def101462446f5880a2d5a379c4050fad1bae2028b068dbf10145eb46d9880a29f236bc40517a109be202826e8dab101437a46d3880a2baa177c40505dd019620280648da3006c66546cf90f21c0c40d459389763324271451181463662006c40500190ffe23883330ab6164c2e283fe86b314441ac45ff8a2217fa0c9c5110325044e59d8112821b043408943b98a220ee20fcc1f9022507560ea81128d9b144463a456b8a2215aa364c5110de5071e0e381128d4b14443bd46a395de044a34dc5111b0907460e881128d2f2c040894693968a044a346c51115711a2e5e681128d131e8c089441f883e044a343cbe302251a1655f81128ce736e4089466f8a22252a336cc19022519ae6e581128cd33724089465f95e6044a0e5c1cb0225191e5298112869b0d34089458b8b16044a2c8c5910225163e2c7811289ff13fc08941cd839a044a29dc5110a7514a629481128a5f14bc089452b8a56044a293c52702251866288872883af14440eb45958a2216520ecc51103b1148e29181128a3b147408944fd89fa044a1a9c51106a514e6288853886a3)) (q (ReplayFast.packedGroup 6 0x3aa220c0eb0a4a20e443888590bd2179c1b780d110321104437853110c22d0c43382cb084e3dda220c8190b3621643058b7d0ae615341cf84408a4b2164391813508822062030cda300c11106165885a8873368c430436f86de21cc305855310e210e4220436f88820dbc2ad8871087310b4434843910ce0f741d5886111b603aa1b7c36f1ac221c21b7c86f10e20dbc075868b0a4214c443088590bd219d421c881910ce029430a45218bce21c228fc951086b38f42f3436f81d621c406886f30dd2219a1a0c60d0c160e9441240eb86de219c3fb8871068217a422480eb164621a41ee843507de1c444b68d1b0a1510d66d98434871b0e341fa84b10c4e15d46f8851509b6392a21ac8710fee1aac43887f7086a21cc1b7886707fe21842248440886b0dbc43388730fee0d0441c887110de110421f8435089211c4434886107ba03ac1f7870b0e2225ec35385e70a4a0d147138a9703be1af2220c5e910e10f5624683fa86df1fdc4c0887086830d0443842cf90b60b3c40c43418cd22894430898110ce03ac4bc8b230bd221bc434843f07fe0d141ee83c310e61484156ca6518f50a361468a74830b214c7768853030a0a9c17588a70e460b2c41942a5859a24fa0c2c8bf030a01c440842a3839a14bc34b82f50dbe1ca45cb41ed8a6a07b20c2c87110a6286401f88bf0012250428f81c515522832076c065129206141ea80ed06861d42060c4b901823432144cb85105107c634a86fe83db0114222836e81c7318c07141d39c8a138a071c763038a21a40e9851f0286038a0e9c1d31056249406f88b701a203fc05882d3058a21a44918b05113d074e06f82d1116d066e51f800c81c7002c3b140e184d636b206fc00d0336037a05bc2f5055900fe15280b7007e037c3ab81b310c102de3518045051214dc712844906a60d0201fc0b7019228d401f8a3706da222407640b781be07c40f680c7016e038407181d30d461ca44a8868d087e110405c80df034617bc44d8345176a3b2c62541d38e52074c15183228bdf02dc21f80df03461c84199850b0e9a19245968723105502de43f80b703061d0205bc1ed018e1ca41aa86a30bde02dc50c853914f502de0778723130202da2f7c5ef054b037c0f8ca19036621c20f6ca3506da00fc0768c1d03e210fa01fc0df03da00fc36f82a483e305c406f8a3506da07c43ae489b9b7e24620f8c95103e2179a3aeca370d461d746da876291331a9441b4889886a2862443c9c50bb5037e202827101bd21fe01f87418dbe1d02436c45b09a921ae0128e8a90c710ec24a8d7282e706140b9806490af0c04792484f80060f9c07f484d888e1832275c43707a613aa422c2cd102520be65386fe904f20c4437820711491b6e03a87a509c5120e4e584830692359437185f90e4909c6138836c8d270fcc4ac80750ab61584016452d943a346a03ac07509c504ee25b813b170d01d603a84e0827712dc09d43318aea019c3da8821080a021c03f85b913e21a4c2a985350b0616044118507066231021e0c5fd0b9a176c3c189cb153620ac31084b50c3e15d4661878d0de21ed4410852d039a32fc2bc851317760f043398de51045190e202882702ea1ca418e4619850a209c18e406d81a601b406a457187ba0d14290451d839a3b92111c3370f7507f63218277026a2e34177807b00fe088c0f981fd0c321472277c471015630bc2e386db16d10dae23880ab035a156c2b8836b185d0dc629a83d306e100ae130802b03d50d6625883bb09dd05fe0bf8064850f0a1c1ac482d8dbe0c722f6c537075617b2413c6df03121012412c573070e12a2406c27b1625202e115822500f6092609c8248900710ac277426f84de16e23f8c175031201923f0c2130c390dbe1e9836e8fbf060419047dd85ae245a3e9c31111061f4c44e87dd059620a23eec8830e76219a124c24900c91f6e45a898505a2073e43381cf10511f5e321831d03120bba3e9c8b5010b3b940428a788dc317c450d8c528ceb0604381433b86761b8437c4393980600f2024c5690ce9003e0078393009101b603681688ccb0b2c3f940c5818a199210ac0c50429199e062866687cb03141f247d1818a32da263c0c5098d1f2e0628c788f87031466e402f818a00ba3ddc0c512c51cc606287308f6703146f446cb818a1b2a3d2c0c5154101ae062806a8aef03142bb4625818a1892354c0c50d511e8e0628ed28f33031462c4789818a37aa3c3c0c512e51dfe06289448efb031468e4169818a05a23bdc0c513c51dde0628cc6890303142404773818a32f23b5c0c51a5d0dee062837a8c670314319463b818a18ea392c0c50e491bfe06286fe8cc70314331465b818a196a32cc0c50cb11be606286f88c7b031431e4769818a268a3b2c0ab13151cde14782a08e3b3cdc48a43cf879e13aa389c1890dbd05c60b8870287ab0f541b440738d42192c01880d501b202e40398b5d05551bce3fb800310b91ba621c85e88daf121c1c446cd8d9a182a363c42d0bd11b0e24b860e8cbb39ec32e40c5818a1a8a355c43f0bd11976306864596fa12241c4463788861832170cd3105c118b62eb86c28c2b175c36345718ab6197227dc3111a8d13e61888a9489eb007431b44d98bae29ba257c2b1095d113e26c844e831713640c544a989b212a2253c4d9094d135e26c84d689ab) (q (ReplayFast.packedGroup 6 0xb3441a866907160e4441b85e90752042c4f4860b0c1a2df41a085690cde39ca085c8330cd217a41d483c30b3620ac15688290c161834043837f04ae152408542ad868a0ccc156857087531ba421f842d10521fcc41580ab16e50e461668835071619a414785fd07220ea4363882a8753001470987530d1e0f7401a808710510e46334857d0c260d54002859b11320f0c59189e90fe620a401a80ab070609dc5c68553064a0b6c307880b0c3e118c0d186530f4d0e2e6e8882286630ccc19b8576808712bc021881a810f183477f83a88087178c3c1897b006a09dc5418643106e0cc434b8043010d0cc616d86df00ce0f02043cea503721d640fa40438bb2021c29c8355051e190c1538ae10f06174c2fe8cc50f161bf44e5897b0622076c01a833107220bd436f804300161f92198c5d30152330c2fe857d197e38541418d65014e0d1c37287d0810f0a9c2e981350c862a0c0ed8285080a1c8c18e82db05e60bd436f80870ad614cc0c285db0f061e144e58a29069a20742fe86210662187a1a6c2cb07990a9e54182a70e4620da153ca83026a0b2c45540bf868a136420883e3017e1dea141c4b51bb509ce76c83c508a613920e0c46507dd01be11d806e82ff08dc0e0408b8b0e022c6a5416f82de05fa138ce770071084e2be85fd0bc6084c6b240c39646030a107c185111906be774860e82ab18941e5414799361eea085c6270c520bec26a4109899e09c414140ef9c460b8426d85a481db166c50885350b6903ae0b1827281af0cb44ca40cf87e6181c2b086fe818b042c0848b0a811718a40a384d4806b00d442c402f87c2022c01740a78b4e0d342d2409987a611140404061800a177c3c289650c0a295404d8f16806b055406782eb10b600d41f380c50c1a3af2020c3dd088a016c02080ed130e03ba01ac867006a0554175885b1d7a0b2c220403582aa0c44107803514220c7201ac83910ce083c0308873006a03ac1d740619d760e2c0d788750be2083c4378155000a219c42f87bd10720a9c3c1878f0f1a272c350873f1a3615842ac82d7059a206442d8ab70132029c43080d70c0a01844348d65027635442c9802c80c3109403040a790b615642b085f102aa0014188885f0f7a029c30283b110d2164c59787f7006e30dc2a281e7045e31043658b92876317c46b28779027635442c986ca814f05543ef817104aa30dc3fb4099800a06bc10782a70f1e21d41c58d1b059a216c3de883905ae20642ac878d0e7e1e144c18a290d42192c3c189cb12f61c5c2f8850b014e218404c833510d2389c0de84c707ca0a4c53784bd0f45029e0aa82cd10b615642b0886710de06bc43a85f1006a001442f87bd06aa181406b80a710d22cbc3fb85450b2600b42c1877e81af060424a84ea814f17c46b284b70b26160c349409982aa00d442f87bd165e1fdc01b8c3703ce06e40de81bf055e02e458480d7014e026431c821487170e2c3018ebd10b60b5c40c8155006a3d7409e8d1a871700d40d7887502aa2b843c286031d7a216c51483b0841f06bc43a8155000a0a9c3c187850f16272c51486fd041e21cc2ad82cd10b60e2c1d8c51d08ad0e2e2f8803502aa0c443de86e10afa3284099872f06df169c2d28231069b01dc35442cf8be20014166872e854f177401a420f90ce06bc43a803515c21e14514820f1a3613b401a8ae10f0a28a440c82cb10b6316c15d849f091a1544787420f806a2b843c1897b024906be153815505ee06bc439820f10de00d43f187851a363252153c155049b0bdc75d420f90ce0554107887318020ec429042018372145c0e64155849a21cc0aa86f310ce080442e424d85a621720cfc5150a3208e40e04155833e09344c8830102aa0aa2126c85d11022b3c068887513b203fa0cfca8110b903ae1eb860a819f0a9c0cf8a0a818b219c1888035022a21cc231800510be1ef40678819092212942238f0f0bbe14fc3c187850f1a272c4b28a290e7e03143fb80df150621d407581451a360fac1f783370dfe1b1427b82d8828b12d42fd824d180a01d42c987a4818b00d4247853f10be1ef40558a551936064406240cf90ce0c4401a8463000a040c05681450bbe1e3c3c282cb0c96259442d8be905d60e7c4348c0d071612a43fb8381019e14420a2c03508c602b400285df0f0a190c075cd1b0ca501861a68647082e051426b403581d6034416786f3006a20e40308873059a0b5c453872b103100d607582cf006a21bc43885e70a6210e2167c86706de20e41678871006a3904437436f90e200d44bc886e859f0b3c430886910e200d4437868b035a03ac01b8061098621640dc836f1dca148675e885a86df018456742cf93d221c201ac03510c221c41678da510cd0b3e0308873059e20e41b7836b01d50b3e01a886110e214dc29040358a4a21742cd806110e60dbc43883550a9a20e41ff886713d219a401a88750e3e0c7439382f1059d1536292885d01d600dc0ed836f00c221cc3de8d1b059a229c2a6869903ce06e477288588a9b156c4aa8a2913061f1c681850f193a17d43d1452580c229ca220c9d910310186030885d01d603443798867040327643068b7d0c16123478785650d7e2eaa030c87101d6034400288590bd2149468d8a8310ea0184430872d087a21a475a886710b602ac1ee820080c31104292883900c2) (ReplayFast.packedGroup 6 0x9b401a426b84d600d2106c20d00690ad62b48034843b087401a420b841600d213bc2770069089e1138034809b013401a4225844a00d2115c22b00690aa62b3803484fb15bc01a427b8ada00d20d9c1b30069046e13d803481af09f401a40bb81ae02ec08d88bc842f10bc27841d986721eea0acc2510b2903c6306866f01e1035e06b88a4805300a45bc40d781ae0b2c41840d784ba035c452811b826a222a06bc88b051e0aa440781d91272046c49e8ae10f1e1aec15a893b0b9a056415080950156244c25180d70805056618882a9101e076449c811b127a2b843c78a11006a0ac432581a3053e056418d86df05ea0bcc0258d2b042d05660a4871501a602e451a411b8552203c08d891300061d0c45e411b82b22764166893a802300142ef878d0e7e1e144b2878f0c9602ac08d847116f2004400b42b584ea2ef2154c0bb117a037c445428589f200d212ec0bb1179076612e88bd05a6097445e85d903b201c4407893b130219a45128b231226239448f83dd08ea0ccc2a9838b0c121c2c782425d8bb20c44154825d101e0a14104883084bb0aa415a825d0bb207d215ac831056a0ed449d42b58bb21612154c7d313d2222c06f8406850b203c1888a111ce9082645e820907ce040c16588a70e960d0412ec2d712750826355893883eb000c45e82cb0c1a00d4453860b1dfe166457f888a83e7082401a413d88e612dc09e410583e607d4022853881e7038c4258b2f1079023e43c80e3107d00561ef84b50bf6173422085db0afe1e0c3c2878d139611644b2873f0b260ec464d81c100ea138c31e867b002a041404786391a9e03ca127c5f91a710446305860d091204420ebc7a509a506761b6832281e318345be84a880f3014c40880f1033a1a2c40785e70a56200403c8c3b1366075c403824d84ba00d20ebc48d07862cd43a680350e7e1cec37b87f3029229420cec19d0ff903fe07f87fc81e3119c078419d8cf203fc189881482970aa4767828d049e06740eb40f180a620442f485e7101e01e429d8431087a201c07887fd072a371433c40f1901212345418eb1102901e6029881112f201e440a866901e20c1c0a586cd0c4d052e03c881501e20c242468053102219a40a589df10da1b24304414b902a13441b940f180a620444bc8079102a19a43148ec50d9901e6029881112f2203c24685e90bce19a429b857d10020f0c76e8809084e201c035c9b30705014e24687b10ffe0b1c25787fd00f2201c142880f00a604d43fd806b01e2176c3c18785139628a40a58815197e330c34b82db0dbe211c03387730cb5052e25787fd049a014a078c4af0ffa014c1538285101e2c543c189cb095e1ff4029813501e21fea035c4af0ffa014c09a87fb050a203c03c880700d62c543c189cb054e03c676a8c5e80d712340e681a3058e176c3c686f1006a09dc0fa81f30a5e00a4400833316c9014e61d84af0ffa0ad457f8053102a291c4d58d9508be13a2029c035056a12bc03c8285101e0b1c40385db0f0a1fd46a182c7091a176c3c287f50ffe1ec429e8a290f061ff457f80f108b21dcc1588c9d0f1a1cfc4b2878f0d421a0435d860302960d7c029806700d62bb43f9435f8c9e00ec32d88ff1705052e25d8ce1029620ba15ac7fb00f2201c142880f058e12342ed8785145232743c6873f12ca1e3c35d84af0ffa180c3d8828f05960a8435787f3013e0fac7b283ef066e0ad440a89ab0962138c52381490c1615240238ca4856b1e144b283ef0f1a1cfc3c189cb0bfa05143bb4285850a30ec163835e850f0ddc3c24285895e1ff403c8807091a0b1c2ec8135050a1c8c3fd87f308e61014541831d0292205416d86df0bfa0a1c03f89ef1002113c30b84b1096e078c1a8880903462f1c20c4079806a12bc3fe82b50aa6130c3fd82eb00f1130e16589bb0fe50ad616384c30bba1e145148c3b0a110a1e14382b4898712bc3fe81350ff61c8c33244af858a03fc52b8814893f0c040b3c1670069123630682050c89120e26284f088eb2d9c1c5874487a30f4401a42c78b9e2f82132c98312ca0cdc5dc870881ff099440980ff08ea1fec16389d90fe511d601a8265102603fc3ba8dcd0895119e50e80348593296401a426585920b5413242338b5a08cc2d244578b9e1452205c3d3081511063f085da887315f41e183c7077e1c5c4bd89cb050610942f586230c3a06fc2e285f90f66145439280271af910962be83c3078e12dc25d877e840f045415c82070aa6043c03e4091884a024213ac7330069076649e8009004504f64e78caa821729ec0ec410786220f9c16b87f3100e1ff43018107027a211438d4107821620542f8847104ea203c2ad86070f2a1e7c4e5873f006a09dc7238107101109d613a8b3c820f25e470c880f10020ffc08388068823173c44340278972009a205c17301010f9625b89cb0e2e359414186230b8e1714241840a87c71e3439f878513061e0c4e5846718d617d21ebc4750abd0f1621189b0878315f473343b1980a01d432d43af837a2eda1d4c6f700690e4639d8034805f11c4017438d88e2181a017c33312ca28a46a1802f07dd0e2e2eb83450e2e25ec6b383f484ff09fc01a437f87ba0ccc1a285d707190d662f8879b0ee21ea430385a50c3a118c1ac402d80ea301401642578dca18f2085c71f0e4d010e02188330b36))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee0bd8006851b36c4003427d91d23b74491427584ee0c92139c9231c3223a2111c06f0266029a108c90904ea2a9a058c0b1000d07be73b876883c3057c73b8b7883ab057c73b80d882c710bc0034039800a17743c586fd0f1a1cfc378878512ca0ccc0598b650d5a06a401286350c9e00e40b182730fa22b62020c445008a3a4402041bd892a001a02ec05d0379072e4318006837f0e5475f41bd837a001c4488391118506f644882d10596230c45582eb0fd106ae0568c9a83030604003407184ea001e0038071105106763f883b4832b0ef4240838f0c350046008814900f9059e0f981ca80c3061c191403f83aa2a9a018c6010446142a003c6a3007e20d4233881b0062207c3b38831000e0ee441b40418f0a25943c187170082019201fc031103e07bc1f38021106e127c40d403180c2076c01f88330bc61e3439f8031106a173c1428149033a1fcc0ca85f102ce1fc4238801109c62d0415c84d30782155c6724167806220d40d5881d05da059a0cec06104ee06ac267881c80c306ac40e803f1066178c3c6873f006220d40ca881b00c21fcc5978323030e20ac0a48471137901860188835032a17c401f8833102e178c3c586fd0f0a260c4b2878313960c4441087b5015611ac0ce88310afa0b3c2ab8d3700c21be20cec0ab007e20cc40d8031106a06ac40e819d0bc61e3c325845f0292034c05c869a832b06ac0ca881c835700c41668834833b0bac40d4031806206aa094c78514521e0c4bd878b1a9e340c14a81bd034e0f7c285839705d2010e2b1837b0ec100c601888170086205c40e8135103500c640d8031104604946d187f280630d5401887f3024b0ea41b682f304da0c72018c03f1066173c41087b50bc21e0c3c787850f1625ec4e586a10dfa2a0c41b8ea51c2a0ebc0df8031010a2072018c57d1a8625942fe8c5f0c3a0a5c172863f0c721b9c31e834704c200c425e85a70efa07aa078c9cb12f6173c2be8ea508720a0c0df85ab158209840f085550aba1e24094877a807f044c418803f024a03c441b819d00e220a42f3853b0e5a20ac758881a833b049401f81130bce06742f440f1824a00fc08985e70bd203c40cec3ab0a7503c60ce88350bd2049408982111046112421e87f31052000c078881e8423044c2f3803f024a0d5429d4125833a20d42f3852b104601c44148333007e205c6d187f3164610344154071833a1e0201fc669007e207c092807113021fca092c03f103e049403887f31052084451288228423044c41883c307fe20d459182ad1055049601f881f00e21aac3f9403f822620c4021881d007e042613b84b4807f044c4188043103a374401f8835021204d433489b3024a06560ca8836824b0d44089883110460f0c352857d1cb20e0c414403f9ba2208c0898831008620742ec855b07fe20a440d803f0cd20bac1088837024a279470f4211822627a42c481930519059e0b38c1e83ab0b5c188859b183e075419186ce83ab307c1b682ed02cd043e13f82cd025a117c0bc810f0ff60aa413e869d074d04b6089812c821f05e408787fa833b180c3af881b059a207455382eb084d065e13e8388812f02f404b80d2829707cc112411785ae223a089c1170b36044c011814b04fe0b5c40d8eab183d05a609381688297166c089802304fe045c0a582cb063a1c6c1758467111d045e2cd811300460e4408b414b88ce20d2089c2d30226176400484671285044e23381130b360674011814b05a6065a0a5c97905ba1a2c0a581d50b36067401182d311d20dfc42a41979646248a0a5c14b1302044a0a5c19d0fb5044e089819d0b36008c23387ac822708444bc8113032e052a108c59b033a008c2338f448417204c001891683ab082c2f4859b033a008c038868b0dd2067421f842d1002202440381d512f21fd20eac3dd035a312c263862d0e8906761db821105ba07541fa887d05ee067427443f583aa170c43e43b783aa291c31482fb0db21b4c43e8531076d08462d985e683ab0d54276834f086a076c0d681d509e226043e983f5042222121facc4b0e9a1bc43a2871706660d1420783dd07ea10fc1ad84db152d13c627884ed09d21fe2278c4ed086a03446d187d309d20c442cd879309b2223a276c9e90fa625e42e1883b1b46146a085c10b03f510d64bc883b09d220ec108c435042106764a7819c81170e1c04544e9949e3ab428f44d985ae1b3a26bc7b10f821f2406f87b889ab02ec428409d87c202741f8441d883a2fa2263c8791106000c3fc44c386720cc2044c60b056a0222105c3ab15150446105800c806b044401a4207840e00d2070c0e10069021e043803486bb0d7401a4049809200d2137c26f006912d63eb8034895f203401a41fd83fa00d223ac74b0069112e225803484f309e401a41c7838e00d20b2c1650069043e087803488bf13ec01a400b801600d21d3c3a7006903a607480348333066401a44599e0200d2227c67d0069099e133803488632bd401a442f8f2200d21d1c3a3006908a61148034884f2b2401a4419971a00d21dac98f00690e5637d803487172be401a43778dea00d21b9cb5b00690d06614803486471bac01a407d80fa00d2189cb9b00690c265fa8034860f2fbc01a42f5956a00d2163cacd0069012e0258034843f087c01a4221844200d210cc21900690a06140803484db) (ReplayFast.packedGroup 6 0x8c43c82630ffa023c16788c10d5619a41e182ac859f0ffc35542639ba222bc01180ab04c622dc5b9866884c73744457802304c61e5c16d82cf0cd217a42be842d00d70f0c03542cf866623042ad85f10eaa2e8a131cdd1115e008c36383ff1182044c2f385e90cd22ec4182842104c60b3a182c4131a760562181c0fb089627ea115c04d0455056602e815905a10c061d78c8483170aa413741038206062a08ec1030951013e081804e800f047400341218242001a08fc11f000d0bee223800685f3122c003416b82d6001a0b6c16d000d012e025800682330464003417d82fa001a0bbc177000d05e60bc800685ef128c003404d809a001a178c4a5000d03ee07d800681f303e400342e78c260c3a169c6130b2d0176313805c85a318ac02e42c58c52017214dc58f00b90a06182805c84f30bec02e426585f20172131c4d100b9097e2c8805c84b70bc402e424585ee017211dc58d00b9080e180805c817f357405f4155800a05520f5c593076107a66ae824480db320c03641e58ba610e20e9c5d3084907062e6844083770e041ae41b5822617fa0d9c47b04c906661d6852c8327175c5f3416f864e0cea0a8c4450815050e1ef81c08027004c1c940f784fe209a034c5f10c3d003e034800e81d702ec7a940cb8fa61f6a010c02101ed03062e683651c25022e63680490d8501d6473811311c9015e0b7800680a3032c24e841a808f2044089880e8077234c08988d0807316f41688007058a00ec45380391d06183201cc2b5137600e4223860e80770b440384039836a03dc2de8303007200142ef878d0e7e1e144b282d1000e000c188807900a2015c16283bd0182118c252849100ea13842478653077602bc0a181930076097404580468077177c3c786a10f061c5c00180eb0786097c0f281eb0076193c3268635037619620a1c0e30286328c05c8150832720f40d98cba82a329d44fc40c181ee0b4400380050bbe1e144b28303000601e43c786bb058a0ef4028878d0e7e28a435087830e2e0c44164825d19c203ac64e80b301820b9c0718ca3017229d444b8045026202547b281d28263326c150850b09821be2060ca29193a2594001825f03ca2e0c7348d4300760d7c32686550ee619643cc8c9b0376219202bc5bd05a2001c01c8057058a04c2045c30901160a041ba405781ee000c03c80e3194602e416280f70606000c03c8a7504c5014607b800300f200142ef878d0e7e1e144b2878312f61c5c16880070622015402b815109c6139423182c904ba381402882c5077a04c40d481ad0362038c1ee8df30182009c31a84f513121b8c2d08517069104c60d682e680a3054407b80050bbe1e3439f831105a2001c271846305920974702846500a2000c03c878514521e3c35082c50d061dcc327819301c60b9c12f81311705064e0a885df0f1a1cfc272878514521e0c38b83dd004e26242d1850880730b4400382d3058a126c16284b101ee0b440038311060606d401c825d1a9618ac1808e83059100e607b8003036a01e400285df0f1e1a843c18717007203ae00d801f04f207a201cc2c5036a064c07b80050bbe1e144b280390b920a6c1f8403981ee0b1418181b5000601e4168800703260c5c1df84df000a177c3c28965091e1e3439f80eb077a12c43c586fd14521e3c35d89690f0625ec35780390406096c18c82db047608dc31785a70a2e154c2c781991d0618420ccc0f70606215c0cc40398b3603dc00185d9060606d403c84b1097204cc07189770072212c45980c908660c5420f4203800a199c1bc8202862f00142ef878512ca1e3439f80eb05a2001c1de84b10f161bf43c786a10f06139c0a883170b5616b42ba85410aba26941e0877b07be326c22a829b12bd0f0611c8e2f1166098e0a189f884071dec1ef87ce832703dc1688007000a177c3c289650606000c03c83bd09621e2c37e878d0e7e28a43c789690f06119423784dd09b6064c1e0883d01c60f7425c820304b6098c25986670aaa0a4c2a185a48407080c18c43c184be25dc101c2db0405064e2cd8991085e0c044d282030326097c34b875a877b33646998895012a118c2184303909e01720dac2d1036a001a13ccbb501c506de02e81f3060506ce1808306828706cc0e281b7028609e21dccc71000d079e00285f7051e331200cc019003a079a1dbc49900b9081e00283110be20b5c103401588ca0052103c207000d048e23f88ce821f048c003408188561314040403f81a2180c087803e876b144440843af8922001a1d5c65d11d104b616b82cd025a001a10bc4c5042d0e9e2628802872f13243b243958b9a00841e588ae87232f2c442438f866e0ce43bb437f859620f21bdcf59118100e642087b909aa210c424803910a50dbe169850307fe22ba198c4d510aa21241ff8842811b023443c42f3801222fa176c85305d3044c26a42e58d122212167c4ab0c150a76426800684af174c2ec800904ae1e9c3d4896514520b3c1ee85cb0c1a26cc2318509053a0fc2167cb23116e049444242578afa359412b8b230fb1095e2ec8009136615f42e9861d0976187c6b282571a0a0b3a12bc5d30e8a1d244bd87711c2a01bc70f8ac1068e0f1c12b42cf8afa2d9c284857b0a0e06c40d482cf0eda0dba16ec2310b4d0b3e2e9897b1c2a0cc41a3895f1c5a1b8a14ac1c70019)) (q (ReplayFast.packedGroup 6 0xa3c55882c081b709dc06d4173801609440b942098226082406541f9863a0c940be8264828f11cc052809d028d071e08981c683d3083c43e888f13020ffc44141c78a76179a0d9cb4b10a5067e561810a82ef3d742a98f5e801700e4005401383aa004c28340bb838e2862005c1b30422002c23380ba8017084400580890fb5024e7068784801705d410881b30126002a0a1c3330786050c5b2835b00660d2c5dd86e50fa208ca049c00d115a1f8c055878f0f0a1e3432589650e7e024c072c473195614445038a550136354c19c81a90da1024e0ed87c9115a003405587e30f0a25940c88c9b14521e3c35d878312f60014072803100e2224c147876502aa06a42bb8f2905161a3c3cc87250f760acc34a86e30126067c05e834681cb1f24456800d10f202ac3f1878512ca064464d878b0dfa1e3c32586bb0f061c5c002807111260a3c3b285010c4a05540d481e1115e039445b83dd17d207a414584db097208cc3b540e5839a19cc14d80730c19002e0ba800d115a1f240d981db0ffa0be42ed87850f1a1e2c4b286f10dfa21e404783dd195602bc45780450942002c4494031867232ba005c00b001a076c17c85db0f0a1e0c3c786bb051e1abc0ed82f90d1e0a2c5148965115a1f2415980e519ea00c2072c09f01260a8405c81a301ca03840b5c17702d60192018c601006102ce50481f8815f2ca405780b280631eec018829f032102ce19980b30d5a050c5b281a9004a18c43e8864d04e10b3e0d181db041e3a8443e41b383660b3a18acdc712dd0c3e30587ef0c190bc6055814c836700e40d942c58c1618341d78384849702b423986b2836708444d9800d17f61f8a0c4c47902ae178c3c6873f09ce1e144c183f312ca1e3c32580a516860bc40d9846b02a61f2a0bac24b02ea09940c480d7064905d60ba82c4816b02d4087430b84ee0c220a0c141041905d618f831d02ea1b520cbc18b032d0bc623f82f086130604190430589260f3a180c475100905ce140888e808305cc02080e285f300342e8808e85e3029417841b7831606da178c55b07b505360d687e30f1e08fc35d814c859f00e441f42c38c6e23a215fc48d1025092e2918035807200d4460400d801a22fa0dbc3d1071105ee0db824b00c902060bd808080bf017c01c800c85770bac1c58ee30fe104460be816d036e0192003c04b021e001c07d84a702220d02155c179064a0c7c13c8376840703e41014081837a10ec058808083af0c4416d86df00ce075c289422b9b8e08aa10fc0fb041a0484177821f057d087612d82c483fb07f410e87b685530ddc19242178912061c10b428d85f6183a131c3a90e26098a036c06d19922c2a140c3a902da05f41bb882c84db05f40324263863a0c7c13687f084970a0412542518c1618345be82b50519092e07c82bc844f044c2ee82f2809f013c113415b812e1eea067c4bf097a2fcc331856102b6033a016c78313961e3439f85930059090e01c88b684770914162420b81be204c16585110e0e22a20efc04b05de05720a8c1bd0846060420a810e825705442d44081810204aa011c423004505461268020822b15f435140998806020619f810e8007098c08a83090aa6118c4ac8003022a121c010845b0cba230404081870131020608a83090aa6118c4ac84870612154c231865d0615000e2438309022a154c231865d000625641854003890e0454184855308c619740018959122d000e08a83090aa6118c32e800301022564409408187a60be408a83090aa6118c05281510576020413f85ba8103256432e88550fd60f4c1aa85cd0a4e178412187830f1e1e147ae808112f6192c4b28d43034e052406c83f103be35fa0a8c309022a154c231895905f2117432e815104a2092c16582c31151054618481150aa6118c32e82f9014a0f4c3f880810485045632e82a9059e08ec178845b090e0be40a8820b05e2116c17c8487061219741bd82ab0fba045444742f1859e16c42d782a907a628f2167c2cf04c50aa615483a506020bc432e84630aa60c2418583a50a920c141c4430b91d2245c1998e510f0a17842e08da086130e94089832f0cba044c49f830585ae0be2180c2cf07110bc62a58300800703fc00182f086030e9436b420b85aa082a178c95911810b3e22d805c84cb09e41328064857714d41e989f0855b17c43df42ab848a0b42131c3a50615090e4ac8219940a248a0e2ca210bbd036e0bc8324801727ec0e2800b0555031e45e865d1181002e06380db0015083602581208407048410c82be83a308341c38459057604fc386412b816206f41fe4023874235c2006c0230fb6044c09588791302080c2f389e90a7607440064203804636943ed412b80461f6c4c089e9080e21e2044c0890c1901ce17883008047008c3fe8b4b00e6008c3fe8263107e1764457836f0666230412183dd164622da039c0350bc9008e03980230ab626cc460407384c620fc0d6807311821424055874f0e9a1aec324860d08c62d8a039c263107e368c45780ab035a008c1b58073116e2fb4131883f035a008c2e3828f0a12224c43c87450cda080a039c263107e008c1b58da3015606b400288ad0f92265c19c83371c1e0a8443c82911562142438287450e9e1d2438b864b00e61dc41e482330f0e18f4069812b15a5080e1db820305a1098e6e888af03b6) (q (ReplayFast.packedGroup 6 0x22bc0f182b905ae24240d18553029605aa035c14908e2002c2e68959038a154c1dd84ae802f135400b8467122d013e13f827b009d005e0058007004201ac42a807500161fd400b830e80eb030c41f406b800e135400585cd004201ac2f0878512ca2cb403a81030016230407f827b015606ba03ac00b0b9a17843c28965165a0ccc6e1855300ea037c36740759182023c5318b3880d7002c0108a11000e135407a806b00ea005c081c2810d9d03b600585f90bfa20ba035ca1109aa002c46088af01fe09ec0558ae1002e03b4035823e81eb03d406f817710f903d646088af10f209ec022853501da185c0fd85750372104203ac467102501ae30780730346153c11240078016001c02d85f100d60bb442087b910921fd42ad838d015600143ca87a10f3a13bc4fa83b31396192c37e81b103520cdc1ef83e10a5207543dd8b89049e08c464c406b80b6001c0058021001a083c174806b110601d407a851d0e0103d6002855b0016180c2be8e1f0eda274c4bd82011dc901d603588dd054601ac46e8005001617c4301857d1c3224346b287ab0dde080477289d280d700142ad800b0be2041c1c680ab0f2a1e843cd879d13ea0ecc4e5864b0e921bf4193833707be0f84641852903aa388c33382dd0c3d016e003800b00b60bb4429885510921fd41878157027a2cfc425872d1085016e1078669041e002c1748021000e016c48b881300d6055c09e8b3f04e501ae40980ab001623543f5857d001a01ac1aa833307860e0c13e855d0aaa223c0818075114e0584771838b02fa12b203ac00500160a3c07a8cc3197e01d2081c03302be0432035c88f00d6229c0b0807f9dc629e41c5813704d901ae47480ab001623543f5857d000a17f4147806b0f4e1eac07a868f0dde0cdc1f486b50ca606a42bb406b801617f46b28e191245016e0058021001a09d40a4805b0c1a118c0358b410e7a1bf44d98e1e80d7374446e405b80160084006841904ea04e42be8111020601fc035805a80ff04d4402405b84ea01fc02d8419027209dc005810b05ce14dc305860d03fa1a42088c27508320b6c0058277022205f4453824918be1e9c514822902321832086c0d917d60d8a07ac7af0f4e1aec4b28a290c4a141a03ac2830ef5001e00580750c0617c400382ed10a621043dc88490b36156c238838d06621e543cd879d0f3e04344e5870f0e921bf439f8ac10afa314c6508ea90b4e137c247886a800f01d410782e90016008400682770c0603d416b817913a60e2c177804b000e0c4c14440f58ab6003406f8277001617c41ff838d0f361d241678ea880eb002c010800d00ea030e092883a80eb01d435140bb8d5a002c2fe80f50322142c0d887ba80eb01d400580bb122a030c17440bb80ea0d540058021001a037c10782e9078615f41c185530c1607a2027c2c9075a06ec06d841904ea060c124804e80eb002c010800d00ea02ec42988551092210c0cc810c8177067c0bd80bb0cd2239a05dc19f02f6002c010800d04ee0114297810d0175067e48a8a2511b905ee0058021001a01d40bd88e711d2066612b8475073105ee512820e80eb0ba426a82ed00ea061413f81778a6a1a8c022819f063905d643c899b116d05ce1fd839b1ae1059e172883a823b06040de84ea802f02942e685db0f1e1e143c6864b12ca1cfc5038339002d0446192831d02fa0bba00bc15708e6029400b40e7837202da02ec17700f1002e02e82d702e60174005811d01ce06b4166869f02ce22940ba811081cf059c06884d5033209140738aff02f605f40df40e7859a00142ef878f0c9620f41c5869f029205b40be81a300ca121407380e08333303c0888277107505d606b827f02f6229208ec05d00160b3408e88a682e7017400582d7059a0aac3fd811d823a04420b3c27f03f105764c08208825b04b449c411184b6044418d411d81ae05ea02ec00b00ba09340b9834d04b6057206ec52f1d3d0176005817502e6017448b811d01ba05640ba80050016215444781670f1e17820b3c64b0415037648b881301ba24fa08ec301023a05660d6824a823b0c0442a8277023a0d3412d838b06da097c0b3411d90aa11cc056800511aa1fac2f08a150f061e14199897b12ca194c47483f1034606a4261835709a901760b9817500ba04740cc8159100e1f5474a87e3035a055c3c787850d76192c51481b38f8e315c15080a11bae0a442004159823a05cc02e81588333002c0ac8849054e220a0acc17500161a8c23980050bc21e144b2809d1a661e0c4bd80a914523a546918653165a00c40d48635069a1b8c1a384570aea087208ec05d001605cc0ac811d0c16371c15a860d1a26116c0d982d0823b1a8c0ba8473035a3a54002800b023a20444468157048a08ec32985750ea619c428b8c7f01a5056635181b5054e066208ec1130c16371c15a860d02b204720ccc1990b36182c102860d02b201220dac8530226182c15a83150c1a056622d81588367096c402419985d2223202ec17300ba0664005812502ea06b412588828333002c132812502ea21243518473015a00142f08a150f061e14193897b12ca194c3e083f103520d34261819909a90176351805d03b6002c09281b511190176005826510a606cc30581c7062a183422d805d05a2097c13c836d0551099613a841903060992138c3390467) (ReplayFast.packedGroup 6 0x2b8416587830f1e1e1444986bb0c962594514802b107e00c41ca8f2b0a0e06c40d4833710f20bd401481cd00ee11b41f480710532336c215895f116e17e40ad40778f9222b42478be900b21eec45b853f05a619ca038c00b003a00843ed88ad0f9203fc16b80c715c21e143c786bb0f06259401880a51e5606c40d48029072a28a428383370b9a11b41f48299018a257c05c85f90f76191c05e88b6805300743ed800b004222b43e480ff05ae031c57087850f1e1aec3c1878b0dfa259401880a51e5606c40d48a290a0e0e544bd857d1d4a00a426185a50b4e10ac7948077045e22dc3c380c4806315742aa86250b920a441498f29162e11b40ec402980162b843c2878f0d7600ac3c586fd145225943258783139625ec2e6857d1d4a3854018834300c21d9431281a90a0e1694261832d0776336c014836880c3171c148829318a608dc27a402b92ca02946a18c57035a1f1c2ae85550c4a2954148846d0f75008e0978d21049e1eea00ec00b003a002401c801d04d20074005812b1182110c063802313f62b843c1878b12f61bf430884ff0aa600aa00ec06103960072030c2d70c6e00741a68061111d007600e807b059a229c03882d700f7007437480c0806f183c6e680488057002c2be81dd1eb90076015807b05ae007408e8240803b002c0158ae105ae06f4166807b01ee020c00e80930ff500760de80f70302008c0498897003a025401b409385d60c22041c02b00f60c4426c407b8dda008a015c02b00f618dc49d811d005618dc49d8083069a020617582f5033901ee01582bf004606b43f1878f0d42020c0348c3704aa007404a80a3037a060401bc10f00961b7c184401d835a1e3c3508cf3003a1aec01b82a080d30eac47240378f0a28a40d6850b064e1e3c350864b186e33cc58f8335045e2ac410a402b857e008c0d6800b15c21e3c3c286bb145200dc21b802b0c6e06f406688a9051e0b7c150402b86aa008c0058ae10f1e1aec3e3878514521a843c189cb035a173418883e701460b2c31b82a10fd6171c14885090a16157436e802b1a4e09642cf861f0c3a04cc3654037804606b40058ae10f0a28a4341878f0d42192c35d82bf0622020c03481bd030200dc03d8095021e047c0a8809900963a6447486df170233ca03dcc83054208cc1478335112d00de0c081bd0622183447487eb018630dc01b809504b2098406c816901a901a601181ad00162b843c28a290d061e3c35d87c70d42192c05182a102a60a4416181ad186e2c2458f833504b21e1c09386d08047008c034885505ae0b3411e407583fe15e42a340698886373418a860e80a30dcc4fd4023801601a4011800980120032011c02300a201d4005855b0b9a10dc57089c9022a0d6203ac00b00d2008c21b812b1182110c308855309562b8404983d480d3008c2f6806901820b5c035c0710e0101a605f807b00d201442ad8311004610dc00582cd12b20b5c3e2846300ea01aa03dc2bb00d3014405f831100f5008e01c80690046020404140c18c6e24fa011c069017e008c460409988860262011c443115e002c0288611004622dc06086a2819b06f4306837c8187077c08740bf8c86020e31b888e80d301a400682cd0212229a040c6e9030901a602880690f9201d45d1406980a201a415d807b8f821a8c03ac00b0b9a17743c586fd0f06272c4bd855b0be215f43708223194101a6028800b0b9a17743c182cd112e01a4351406b83020e2c0e686df028213cc04182c713f101a600585f10c0603041e289d480a301440358f4700a220ec26a827f00d6014416b82cd17aa0c22028c4d505d2002c08d807505e61734028843b00d214d402281ed06e20d0c1968295145e17740d18783161e07da034c05100d601a416a808080d301d426a865d0bc9014603a80bf00721354035807505d2002c179805100f614d421b83d3023622b445b8ba3001617342f883530bb60d9c3c18785065a25ec4e58a290a16141c2a985590ac216dc2ba80690a2e18740c784bd03e205fa03dc0390a6a10dc1e9800b0b9a046c16b8227037a1e0c16689cb112601ec16d83070186058c39a407b801617342f880690c4215d425884f300ae072403d40c3886e39fc1b384c50679014603a8051017f00e443c4051801601d417482f300d6173426a805109fa073405f80c3069e177c06687830aea272c03482db055e3a6415e8f108187108c1828389090e120a05fc4d500d601d4174800b05e601440e6811b1e220b5c02b858b00f70bf40834051801603fc2e6811b0be20f9c1a885db0f061e143c6871712f628a44c186f1015201ec0288243007222b445782d7068a389c0c982390aea16040ca89590aa615842dc83bb06c200cc06780be80a3002c211830500a2105c25884c503820e242ba818b099605ca03dc00b0b9a176c3c28a290f06272c1a8811b0be2030c78880f505b60bfc17e80690c4201942ba84b107b201ec13781b70006118415b8228820f07cc12940f59d5a066a061c00b0846014420b84b1099a13140e08575032e16e203ac06b09aa0c4430c84d880d7135432e800b0256031c01fc8550cba1864447401180d6005c003800b004200fc26a827f0022002c16682070ff500fe0358017007e1352035c017000e002c26a8021107e2844035801101fd01ae238800b0be2180c2e6807d00d6)))) (q (q (ReplayFast.packedGroup 6 0x5940b888a712720a3c008846508de00744aa8a291ecd0076002800300161a643d38cbf1986007418d82db0dbe019c289401d84aa0ddc0738e2e8023000c1f3800700b620440058021001a22340b288a7051e17f400281ad0022255451480308023204400583e7004200340b288a7000a000c3d38cc302e224e465f87390fce234c0a286db03ae12dc2ea40078022001c0d68113000611c402b82408023001c301800b07ce00840018011003a017c12388ad031203fa008c007000611c400585f10c060f9c010801d048e22b43e4800d0b9a355c2ee82ad0f0a15642b089651a8600bc016809d115e12dc0c688b7086605d2003c00b0be20f9c0018007002217346ab401d803a0b5c1408003001617342f88d5707ce0084367401d85ae0a044464003803a032c01286ab0006002c00e8021001a00940c380350052012449f812d000600d4012800b003a008400681870052012449f8123008a06b402b404985f60a3410f80e8808b000c012800b003a0084006818704ea214a01ac003114e0a941a6829c804b002c00e8021000600340228181004a0a0413a8049006a118c41d81ad00ae1b3a01ac181009a00d4177404d830201341844057801617c40d0404d84060dda024c0030e020092022c2d7004900a6001834d111a002c00e8021000602140064025801600740108003001a098c447860d040a122404540038006007401283b9003a009401482cd122d00d602580b48053000c14e4025800600a40058025003a00842504029804a002c00e8021153e00d4012c01d00060094005802102050096014800b004a2b842ad89590f0a28a43c786bb0a1e0fb462b4029808a012401480708093009415f82f1008b0074005802900060604010893b0e061b3a014c00303020094005801d00422b843c787850c9628a40d6868300560afc0228323005101160058003004a2b843c2878f145206b43418c9d0d76060402282fb0c1e0a042a987c1061a340c28786af05420cdc04a809f0f76043c08f84510442040409f8308808b002c0128ae10f0a1e3c51481ad0d76173445485fd051e00c61fc82a0805706b400585cd1a8602ac3b28c8304650096005801d004200941348003004a002c00e8021107e2b843c1887900560afc07184a107ba13dc449402b804a002c00e802110f2000c46082fb018e00ac018889305ea0c0c1068d5f057900fe0058ae10f0a25943c786bb0c4a17241388b168063002c00e8021004a02ac570878512ca000c45687310f1e192c35d8783139617341478cbf19ae1abc3b2806d035233344af402b801600740108025015621e40638ae10f161bf43c289650f1e192c35d87831396000c3e488ad0b9a052402b8b79045a0bd4449828f19ae1abc312815503dd00960128003030200ac22f84d4805700ac00580250006060400e80210ab62564231803100fa0b3406b8377107a1b7c07c80fd060e04840268cba806300940018181050900ae012800303020a1441d402580060604005801d0042009426a865d10aa10143674025800600941878854804b190c0228003057e0094014c88f05f60604447860f043e0122012c00b15c21e1451489650f1e192c3c189cb0006173400e802110f600942fe8cbf111e0a34185855305b6093c31080291ca20ce405583971e52335c38c806c8053000c2298a2b0f85009600580030b9a007401088a9051a0c2c2a98dc7056a0b6416d85071e1a1b04127833708a218ea001c00b003a000c01282d7035a245c1438ae0804b00a400e80031092190c441400385ae018400585cd057e029400185db0f0a00940d68652804b018415f800b0b9a000c2ed878f0d7602940148463004a315c1a685530c1e24ec040888e804b018415f80a50016173400185db0f0a259466c878f0c96320c35d802a8007018415f80a5007e01ec01284d50cba0f4c42a84af00060e8c1d38218804b01ec0148061057e02940058ae100d21e0c3c787850d76192c4b28a291906026c66c8b6900b20694041864306fe29540128031073e01d437c40838052183441d8489092e29541a6827718da068c133407b9b6601a60148855069a0aec447403f80c20afc052800b0b9a00fc03d80690666284c2f0407b807e018415f80a50052002c570807b0f0a25941fb8333108623a4329834d04ee122424b81a30576099c636403f8052118c03d84d50cba00fa03dc061057e02940058ae10f1e1e1435d864b12ca336403d8ef10b92320c0aa407b8c1a23a2030c2d700c101c632e812511150186030800b0b9a17743c28a2900e200a40c381ad069a0c8c1c8888f0a12154c10b86c303a231b2038c06108fa11b400585cd0bba1e14514878f0d7600a40c380ad035a0d3415083230f820a44149888f10f6350428487bb0cba15544454061805201140c383a8808b061c13a883a808309dc06e40298052002c00e80210fb601c405682d7018e002c570878512ca1e3c35d8783139625ec00e8021107e22b43ed85cd10f2023c5948a1f115e0ce4022804104d6072407081fb034614bc15080611d4901c6014800b003a00843e488ad0fb602b416b81ad173a031c4578ae1088a1e0c3c7878510f225ec35d8a2905420a441498d410a1218e431f87d10dce11b45e588b7068e032470a86468053002c00e80210f9222b43ed85cd01fe029416b80c70b36) (ReplayFast.packedGroup 6 0xf9c010801517450046003800b07ce008400a88c1000a003412e827b0f9222b42e68003002e17743c6873f0f0a28a44b2878f0d761e0c4e581ad1a8600440a6860f1eca0fac039814507de14fc27e83370f761bfc0768129194d005600580050b9a001c00685dd0f0a259400a88d511a234cc23182c8802b000c1f38007001a005c00e800b000a17342ee878312f6005405486a2802b005400580050b9a000c1f38007001a005c2ee878f0c961e1401080190056007c011817100f1008e00585fd000a173400183e7001a17743c6873f0f0a28a44b2878f0d761e0c4e5802101d60a3c00882a11eca0fac0a283ef05160e3a00fc00500060f9c003800d002e06b4351801f02e2017200fc80f02ca229200cc00b000a173400183e7000e003400b85dd0f0a1e3c3258021003200ac409401b8b021e6200cc00d000e24ec13f8015001600142e6800307ce005c2ee878502f20c6c36f804b15aa14f4474401580060f9c003800d002e0074014400d8006001400585cd0bb61e3c3c2878d0c96259439f8019015600342398c67140e144452a83391aa61c62006c00b000a173400185db0f0a259400c83e7000e034400680250fda006c010883f015606443e480150f161bf43c7864b0f06272c4bd859b007e07841cb8395005e06a40d8889300460bd471182e10b4a029c10085a709b63a1c03b401b804a003400c800b000a173400185db0f161bf43c686f10f0a25943c1897b0e2e00b400d801f00aa1ee46328d1f1c2a1a1c0a187cc805b006400580050b9a000c2ed878b0dfa1e3439f878512ca1e0c4e583e700420054016847302ae02946338a0719522da423b85c90672164c0178e230c3e1b2c11b8231046a32642d381470a0a1982017c00b000a173400185db0f06272c6618cbf002a00343c586fd07ce00843548c990ef5008e00580050b9a000c2ed878512ca064400a80190f1e192c3c189cb029e008a016c281004b002c2cd83e7011a21ec3e08019001600142e680030bb61e3439f878512ca1e3c32580ab01ca003400c8003000a20ec13b800b0b9a176c3c289650156064401280150f161bf4514878f0c961e0c4e5800707ce008401f81e1072e068c01688770bfa32fc66182970ccd00b6115826718da0ebc306400d803a003200cc00b000a173400185db0f1a1cfc00c847319521e144b28d33013a28a43c189cb12f60f9c01081ab015a32ac0c88b690b26007401684d71c46199c30f8cbf00de0f34017808f01fd00be079851d0fe900b60028019003a000c00585cd0bb61e0c4e584730f1a1cfc3c28965015a2da42c983f7065a06446558b2d035632a4699809d145225ec3e08e230cce187c03787f902ce21f200ec00502b2000a00cc01d001600142e680030bb61e2c37e878d0de21e144b283e70042003426b8019115a20fc07f808f015e22bc0288893042602ca00cc01d000a001c00c80531025006600e800b07ce008400684d7000a173400185db0f1a1cfc3c189cb12f605e406f8323108220f400a8cbf1986075c18d80d706ee02dc0dc8ea50cbd003600580050b9a176c3c28a290f1e1a8435d81ad0d060064006802f0e6d0076005859b07ce023400580050b9a000c2ed8783003a1f043c28a2912ca272c10d802d0bfa32fc661887b002a00c40d181a90ff220ec0bc838b05b6317c127862100823cf405d4031801600142e685db0f8200b443d802f051e2922017c003000a002c00a85fd0b9a176c3c28a290f06027c14f8c9d07d60e3c285402d803a0094016802f034621dc41d827704ce08ac63683af01f61fe40bc838b041a0bba017c003000a002c2e685db0f0a259464d819119b228a400383e700423274417402d8f820a7c006401d801600142e680030bb61e1451489650f1e1aec3c181ad1a861f043418c9d002a0044285800d066e17f40988cc10f750046149809f054100360018005001617342ed878514521a0c00a8c9d000e0f9c010850b066e20ba002c00700160f9c01080110226001449d82c502ba07d4023400580060f9c003805b035a002c010800d005a11cc056801d0ca619c428880b90596229c0028a790049001600583e70042000c00e800700b6265c19b802d02ae06b423980ad0ca61ce423483270ce230fc64185111aa6388c2f987a70ede00144d985a704b21b2c6fe401d80160f9c010800d005e00740928078803b00bc01683e7000e002c010800d003a204a017c02d100a002c1f38021001a11d43fc402d87ce002c010800d050200a61288025800e223a008c007127e00a40018011004a2cfc47383e7000e016c0ab80a508e6002c20e892101a21f9c0d686530ea619c439c83b50be6138c05c84b103a61a12014c46712710096001801101a20f9c003893f11a6016c0d6871d119e229c14782a10d721adc324896d004a064464d8939059216fc682853f00850096008800307ce001c02d800b00420034068871d035a233c453828f05421ae433b8c3f000a1ac44e58cd70c92265c012833707d2118c2328ca502da05f4032822d05161daa012c00307ce001c02d801101a2002c00281ad0e3a265c32983370ce21e9c61f88cf114e0a3c66b8cbf05421ae435b864912da326c64e876a802300441f3881100160084006888d003b059440240119022002c1f38021001a05e4001800700b606b43f388d3111a)) (q (ReplayFast.packedGroup 5 0x934108400380060494000400d82ca0d32001c00300220b5c00340038002000c00585cd000e004c0d685dd0f061e143c6878b14521cfc37e87c105ae223c233888b193a00544428429001a27dc2be8f5d03ca118c2d5855d1e3e138200ac00b0b9a000c2ee878d0e7e1e3c35086bb0f06272c38b8007069a0ac40d684b70276018c15085c70b922b4460280270d9500360d68429001a27da009c001001617342ec80151076177c13b804f0f0613544bd86a31d4a06e42278104801b13f47974001800e0014001800b00021f6c3ea88071d2a055c570878f0f0a0b2c35d864b145222744418135001a2122000c0070002003c1268d76801f001c042834c801b06b40d940018ff20054003800300162b8405187830f1e1e2c32586fd0f82119c0008b21111603c40064001800e002c0018ae10f1e119c0ab80a30c96036406982cb0f821e2c37e878d0e7e1e145148681000a135423b800f0002004a007c003000e055c005847708d20f0c7028b7b006612ec2318e231b1e1842000c0030016001c23b84690b9a154c2aa87d10c2218ec319865108c619fc32b8ca9038a354c01e800f000239e200ac117000d004604488c0801b000c00585cd0bba1e3439f800702ae11a43c7864b19de02843c28a290f060014445887d08ee024444284b707ca025c27285790f7616740b781a70a19001e00280070fb6021c01c8247000f001400580070652232400688d30076021c46a855b002238544be857a8023001446483270652000c3358bc311890036002800711920c9c00585cd001a0bdc204400d800e0c9c46a8015001a21040d68a2e801b001c008800b001a225457081e70f0500560038011064e0cac0058ae10f061e1427b8a29112a14746d58840802321ec003c281000e005c17b8036800f0a04003400d85d601fa003c00d111e002c2f88007000617341888ae10f061e3c3c2878b1396192c4c186fd0f821b3c2ad801107c60f5c34f829f0a520754077400d80d6223a003c2810ff2001c00280191105001e3fc8015000e223c3518311035a3d742ad86ce800f006c002800d000d006e002888280330bdc0bc80b1021e190405882f70385005e00281ce802b036c41d40118e8e002a006c9810899001e48b8813130224fa002c00307ce001c0068017003a00141f3800d002a001c00580210f9222b42e68003002e17743c7864b0f06272c3c280111a86128444985fd1986006409482970c6a006c368839d0cb60b8c75b401b80160f9c0108015115a00142e68003000e003400b85dd0f0a128444985fd0f9200640948d43052e18d431f878d0e7e1e0c4e584b71aca006c0f540198016) (q (ReplayFast.packedGroup 1 0x1e4c08b40018072000445680030656002c57087830f0a13dc5148895026a21040d68682800700e443d8001800e001400080030fb6003444140038006) (ReplayFast.packedGroup 0 0x6002c000800f0011000e0028883000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295883 : (runProg 6 (evenMask 217) (s2295883,get4 s2295883 0) p2295883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h26 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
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
  have good : Claims4 f s2295883 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3948,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R (R Z2167 u105 105) u122 122),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z366 71),(R Z4040 u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1224,Z2351,Z3458⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4126,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1592,(R u121 (R u113 Z2532 113) 121),Z3689⟩,⟨Z800,(R u101 Z1892 101),Z2817,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1118,(R (R Z2222 u105 105) u123 123),(R Z3234 u64 64)⟩,⟨⟨Z451,Z4058,Z451,Z451⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2373,Z3515⟩,⟨⟨(R Z702 u94 94),Z4144,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1656 u94 94) u128 128),Z2630,Z3724⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1937 101),Z2869,Z3879⟩⟩,⟨⟨⟨Z185,Z3985,Z185,Z185⟩,(R u71 Z1161 71),Z2265,Z3328⟩,⟨⟨Z506,Z4077,Z506,Z506⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2404,Z3602⟩,⟨⟨(R u71 Z746 71),Z4166,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u37 Z2703 37),Z3763⟩,⟨(R Z938 u27 27),Z2026,(R u57 Z2921 57),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4005 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1201,(R (R Z2325 u105 105) u125 125),Z3388⟩,⟨⟨Z579,Z4107,Z579,Z579⟩,Z1563,(R (R Z2456 u44 44) u64 64),Z3635⟩,⟨Z777,(R (R Z1843 u44 44) u52 52),(R u50 Z2770 50),Z3816⟩,⟨Z976,(R u57 Z2074 57),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,Z2189,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z370 71),(R Z4045 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1228,Z2358,Z3475⟩,⟨⟨(R u30 Z668 30),Z4130,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1598,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3696⟩,⟨Z804,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2837,Z3861⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,(R Z1127 u94 94),Z2253,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z455,Z4063,Z455,Z455⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2377,Z3545⟩,⟨⟨(R u7 Z713 7),Z4149,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2680,Z3743⟩,⟨(R u50 (R u26 Z873 26) 50),Z1958,(R Z2883 u64 64),Z3883⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3990,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u71 Z1169 71),Z2269,Z3337⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,(R u30 Z1504 30),Z2412,Z3609⟩,⟨Z758,Z1788,(R u101 Z2729 101),Z3778⟩,⟨Z948,Z2033,(R u57 Z2928 57),Z3909⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4009 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1206 u22 22),Z2333,Z3425⟩,⟨⟨(R Z595 u92 92),Z4112,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1579 u27 27),Z2462,Z3652⟩,⟨Z782,Z1866,Z2788,Z3823⟩,⟨(R (R Z995 u28 28) u52 52),Z2122,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3957,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1064,(R Z2195 u44 44),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z401 1),(R Z4049 u27 27),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 (R u26 Z1244 26) 57),Z2365,Z3500⟩,⟨⟨Z682,Z4135,Z682,Z682⟩,Z1606,Z2594,Z3712⟩,⟨(R u1 Z817 1),(R u37 Z1908 37),Z2850,Z3866⟩⟩,⟨⟨⟨Z158,Z3976,Z158,Z158⟩,(R u7 Z1137 7),Z2257,Z3317⟩,⟨⟨Z479,Z4068,Z479,Z479⟩,Z1447,Z2382,Z3563⟩,⟨⟨(R u7 Z723 7),Z4158,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u50 Z1724 50),Z2690,Z3753⟩,⟨(R u50 (R u26 Z884 26) 50),(R u37 (R u7 Z1974 7) 37),Z2889,Z3895⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3995,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1175 71),Z2276,Z3353⟩,⟨⟨Z546,Z4095,Z546,Z546⟩,(R u30 (R u26 Z1512 26) 30),Z2420,Z3615⟩,⟨Z768,(R Z1814 u97 97),(R u113 (R u101 Z2745 101) 113),Z3784⟩,⟨Z958,Z2053,(R u57 Z3002 57),Z3918⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4014 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1213,Z2341,Z3433⟩,⟨⟨Z599,Z4116,Z599,Z599⟩,Z1583,(R Z2482 u128 128),Z3658⟩,⟨Z790,Z1870,Z2799,Z3828⟩,⟨Z1009,(R (R Z2140 u44 44) u58 58),(R u57 Z3106 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3961 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,(R Z2218 u105 105),Z3227⟩,⟨⟨(R u26 Z443 26),Z4054,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u30 (R u26 Z1293 26) 30),Z2369,Z3509⟩,⟨⟨Z693,Z4139,Z693,Z693⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2618 u49 49) u52 52),Z3718⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),Z2858,Z3875⟩⟩,⟨⟨⟨Z162,(R Z3980 u22 22),Z162,Z162⟩,(R u7 Z1148 7),Z2261,Z3322⟩,⟨⟨Z493,Z4072,Z493,Z493⟩,(R (R Z1494 u89 89) u94 94),Z2389,Z3569⟩,⟨⟨(R u71 Z739 71),Z4162,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u50 Z1732 50),(R Z2694 u114 114),Z3759⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),(R Z2909 u128 128),Z3899⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4000 u22 22) u27 27),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1189,Z2299,Z3382⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4103,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u30 (R Z1524 u22 22) 30),Z2435,Z3619⟩,⟨Z773,Z1831,(R u50 Z2758 50),Z3791⟩,⟨Z969,Z2057,Z3052,Z3923⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4035 u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1220,Z2345,Z3439⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,Z1588,(R Z2486 u128 128),Z3665⟩,⟨Z796,(R u37 Z1885 37),Z2808,Z3832⟩,⟨(R Z1020 u92 92),Z2156,(R u57 Z3116 57),(R Z3943 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3949,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1044 u5 5) u22 22),(R (R Z2168 u105 105) u122 122),Z3158⟩,⟨⟨(R u71 Z367 71),(R Z4041 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1225,Z2353,Z3469⟩,⟨⟨Z652,Z4127,Z652,Z652⟩,Z1594,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3690⟩,⟨Z801,(R u101 Z1895 101),Z2824,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3968,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1123 u94 94),Z2250,(R Z3235 u64 64)⟩,⟨⟨(R u26 Z452 26),Z4060,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1384,Z2374,Z3519⟩,⟨⟨(R Z704 u94 94),Z4145,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1657 u92 92) u128 128),(R Z2645 u123 123),Z3733⟩,⟨Z864,(R u101 Z1938 101),Z2875,Z3880⟩⟩,⟨⟨⟨Z186,Z3987,Z186,Z186⟩,(R u71 Z1163 71),Z2266,Z3331⟩,⟨⟨(R Z514 u27 27),Z4078,(R Z514 u27 27),(R Z514 u27 27)⟩,(R (R Z1499 u89 89) u125 125),Z2408,Z3603⟩,⟨⟨(R u71 Z748 71),Z4167,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1765,(R u37 Z2714 37),Z3764⟩,⟨(R Z943 u27 27),Z2028,(R u57 Z2922 57),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4006 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1202,Z2329,Z3390⟩,⟨⟨Z581,Z4109,Z581,Z581⟩,Z1568,(R (R Z2458 u44 44) u64 64),Z3644⟩,⟨Z778,(R (R Z1844 u44 44) u52 52),(R Z2777 u22 22),Z3818⟩,⟨Z982,(R u57 Z2076 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,(R Z2191 u44 44),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z386,(R Z4046 u27 27),Z386,Z386⟩,Z1231,Z2359,Z3477⟩,⟨⟨(R u30 Z671 30),Z4131,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1603,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3707⟩,⟨Z806,Z1905,Z2839,Z3862⟩⟩,⟨⟨⟨Z153,Z3972,Z153,Z153⟩,(R Z1128 u94 94),Z2254,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u26 Z456 26),Z4064,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2378,Z3547⟩,⟨⟨(R u7 Z714 7),Z4150,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2681,Z3745⟩,⟨(R u26 Z878 26),(R u37 (R u7 Z1962 7) 37),(R (R Z2884 u52 52) u64 64),Z3884⟩⟩,⟨⟨⟨Z287,Z3991,Z287,Z287⟩,(R u71 Z1171 71),Z2270,Z3339⟩,⟨⟨Z538,Z4087,Z538,Z538⟩,(R u30 (R u26 Z1506 26) 30),Z2414,Z3610⟩,⟨Z762,Z1791,(R u113 (R u101 Z2732 101) 113),Z3780⟩,⟨Z950,Z2034,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3910⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4010 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1209,Z2335,Z3427⟩,⟨⟨(R Z596 u92 92),Z4113,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1580,Z2463,Z3653⟩,⟨Z785,Z1867,Z2793,Z3825⟩,⟨(R (R Z996 u28 28) u52 52),Z2126,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1067,Z2203,Z3211⟩,⟨⟨Z410,Z4050,Z410,Z410⟩,(R u57 (R u26 Z1245 26) 57),Z2366,Z3501⟩,⟨⟨Z685,Z4136,Z685,Z685⟩,(R u30 Z1608 30),Z2612,Z3713⟩,⟨(R u1 Z823 1),(R u37 Z1909 37),Z2853,Z3868⟩⟩,⟨⟨⟨Z159,Z3977,Z159,Z159⟩,(R u7 Z1139 7),Z2258,Z3318⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z4069,(R (R (R Z487 u66 66) u73 73) u90 90),(R (R (R Z487 u66 66) u73 73) u90 90)⟩,(R u30 Z1457 30),Z2383,Z3564⟩,⟨⟨(R u7 Z725 7),Z4159,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u50 Z1726 50),Z2691,Z3754⟩,⟨Z891,(R u101 (R u71 Z1988 71) 101),Z2892,Z3896⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3996,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1177,(R u37 Z2278 37),Z3355⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4097,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u30 (R u26 Z1513 26) 30),Z2427,Z3616⟩,⟨Z769,(R Z1817 u97 97),Z2753,Z3786⟩,⟨Z961,Z2054,(R u57 Z3010 57),Z3920⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4015 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1215,Z2342,Z3434⟩,⟨⟨(R Z620 u5 5),Z4117,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1584,Z2483,Z3660⟩,⟨Z791,(R u37 Z1873 37),(R Z2802 u114 114),Z3829⟩,⟨(R Z1017 u92 92),(R (R Z2141 u44 44) u58 58),(R u57 Z3110 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3963 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1108,(R (R Z2219 u105 105) u123 123),Z3230⟩,⟨⟨Z444,Z4055,Z444,Z444⟩,(R u30 (R u26 Z1294 26) 30),Z2370,Z3510⟩,⟨⟨Z696,Z4140,Z696,Z696⟩,(R (R Z1653 u92 92) u94 94),(R u113 Z2621 113),Z3719⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1932 101),Z2859,Z3876⟩⟩,⟨⟨⟨Z163,(R Z3982 u27 27),Z163,Z163⟩,(R u7 Z1149 7),Z2262,Z3324⟩,⟨⟨Z494,Z4074,Z494,Z494⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2392,Z3570⟩,⟨⟨(R u71 Z740 71),Z4163,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1734,(R Z2696 u114 114),Z3760⟩,⟨Z918,Z2011,(R Z2910 u128 128),Z3900⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4001 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,(R u101 Z2304 101),Z3384⟩,⟨⟨Z574,Z4104,Z574,Z574⟩,Z1553,Z2437,Z3620⟩,⟨Z774,(R (R Z1839 u44 44) u52 52),(R u50 Z2764 50),Z3801⟩,⟨Z970,Z2059,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3924⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4036 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1221,Z2346,Z3443⟩,⟨⟨Z635,Z4123,Z635,Z635⟩,Z1589,(R Z2487 u128 128),Z3666⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),Z2810,Z3833⟩,⟨(R Z1021 u92 92),(R (R Z2164 u105 105) u122 122),(R u57 Z3117 57),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3950,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1046 u5 5) u22 22),Z2170,(R u30 Z3178 30)⟩,⟨⟨(R u71 Z368 71),(R Z4042 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1226,Z2354,Z3470⟩,⟨⟨Z653,Z4128,Z653,Z653⟩,Z1595,(R u50 Z2560 50),Z3691⟩,⟨Z802,(R u101 Z1896 101),Z2829,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1124 u94 94),Z2251,(R Z3236 u64 64)⟩,⟨⟨Z453,Z4061,Z453,Z453⟩,(R (R Z1388 u89 89) u92 92),Z2375,Z3524⟩,⟨⟨Z705,Z4146,Z705,Z705⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2678,Z3735⟩,⟨(R u26 Z866 26),(R u101 Z1939 101),(R (R Z2880 u52 52) u64 64),Z3881⟩⟩,⟨⟨⟨Z187,Z3988,Z187,Z187⟩,(R u71 Z1165 71),Z2267,Z3333⟩,⟨⟨(R Z519 u27 27),Z4079,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u30 (R u26 Z1501 26) 30),Z2409,Z3604⟩,⟨(R u71 Z749 71),Z1773,(R u37 Z2716 37),Z3775⟩,⟨Z945,Z2029,(R u57 Z2924 57),Z3907⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4007 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1203 u22 22),Z2330,Z3401⟩,⟨⟨(R Z593 u92 92),Z4110,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1569,(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨Z779,Z1848,Z2781,Z3820⟩,⟨(R (R Z992 u28 28) u52 52),(R u57 Z2080 57),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3955,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1058,(R Z2193 u44 44),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4047 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1232,Z2361,Z3483⟩,⟨⟨Z674,Z4132,Z674,Z674⟩,Z1604,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3708⟩,⟨Z811,(R u37 Z1906 37),Z2841,Z3863⟩⟩,⟨⟨⟨Z155,Z3973,Z155,Z155⟩,Z1129,Z2255,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u26 Z459 26),Z4065,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1392 u92 92) u123 123),Z2380,Z3550⟩,⟨⟨(R u7 Z716 7),Z4151,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1712,Z2682,Z3746⟩,⟨(R u50 (R u26 Z879 26) 50),(R u37 (R u7 Z1971 7) 37),(R (R Z2885 u52 52) u64 64),Z3885⟩⟩,⟨⟨⟨Z293,Z3992,Z293,Z293⟩,(R u71 Z1172 71),Z2271,Z3351⟩,⟨⟨(R Z540 u73 73),Z4089,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u30 (R u26 Z1507 26) 30),Z2415,Z3613⟩,⟨Z764,Z1799,(R u101 Z2736 101),Z3782⟩,⟨Z952,Z2048,(R u57 Z3000 57),Z3915⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4012 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1210,Z2336,Z3430⟩,⟨⟨(R Z597 u92 92),Z4114,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1581,Z2468,Z3654⟩,⟨Z787,Z1868,Z2794,Z3826⟩,⟨Z999,Z2135,(R (R (R Z3103 u92 92) u123 123) u128 128),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1072 u69 69),Z2205,Z3225⟩,⟨⟨Z440,Z4051,Z440,Z440⟩,(R u57 Z1253 57),Z2367,Z3506⟩,⟨⟨Z687,Z4137,Z687,Z687⟩,(R u30 Z1609 30),(R (R Z2615 u49 49) u52 52),Z3715⟩,⟨(R Z833 u49 49),(R u37 Z1910 37),Z2855,Z3873⟩⟩,⟨⟨⟨Z160,Z3978,Z160,Z160⟩,(R u7 Z1143 7),Z2259,Z3319⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z4070,(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z490 u66 66) u73 73) u90 90)⟩,Z1473,Z2385,Z3566⟩,⟨⟨(R u71 Z733 71),Z4160,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u50 Z1728 50),Z2692,Z3756⟩,⟨(R (R (R Z914 u66 66) u90 90) u114 114),(R u101 (R u71 Z1997 71) 101),(R Z2907 u128 128),Z3897⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3997,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1182,(R u37 Z2290 37),Z3359⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4099,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u30 Z1516 30),Z2430,Z3617⟩,⟨Z770,Z1818,(R u50 Z2754 50),Z3787⟩,⟨Z964,Z2055,(R u57 Z3011 57),Z3921⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4016 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1217,Z2343,Z3436⟩,⟨⟨(R Z621 u5 5),Z4118,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1585,(R Z2484 u128 128),Z3661⟩,⟨Z794,(R u37 Z1874 37),Z2806,Z3830⟩,⟨(R Z1018 u92 92),(R Z2142 u58 58),(R u57 Z3111 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1109,(R (R Z2220 u105 105) u123 123),(R Z3232 u64 64)⟩,⟨⟨Z447,Z4056,Z447,Z447⟩,(R u26 Z1296 26),Z2371,Z3512⟩,⟨⟨(R Z699 u94 94),Z4142,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u113 Z2624 113),Z3721⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z2862,Z3877⟩⟩,⟨⟨⟨Z164,Z3983,Z164,Z164⟩,Z1151,Z2263,Z3325⟩,⟨⟨Z497,Z4075,Z497,Z497⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2394,Z3589⟩,⟨⟨(R u71 Z742 71),Z4164,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1749,(R Z2699 u114 114),Z3761⟩,⟨Z921,Z2022,(R Z2911 u128 128),(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4002 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1199,(R u101 Z2311 101),Z3385⟩,⟨⟨Z576,Z4105,Z576,Z576⟩,Z1557,Z2439,Z3632⟩,⟨Z775,(R Z1840 u44 44),(R u50 Z2765 50),Z3803⟩,⟨Z971,(R u57 Z2067 57),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3925⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4038 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1222,Z2347,Z3445⟩,⟨⟨Z641,Z4124,Z641,Z641⟩,Z1590,(R u121 (R u113 Z2525 113) 121),Z3668⟩,⟨Z798,(R u101 Z1889 101),Z2811,Z3835⟩,⟨(R Z1022 u92 92),(R Z2165 u105 105),(R u57 Z3118 57),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3951,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1047 u5 5) u22 22),Z2187,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4043 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1227,Z2356,Z3471⟩,⟨⟨(R u30 Z664 30),Z4129,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1597,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3692⟩,⟨Z803,(R u101 Z1901 101),Z2834,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1126 u94 94),Z2252,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u26 Z454 26),Z4062,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2376,Z3540⟩,⟨⟨(R u7 Z710 7),Z4148,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2679,Z3742⟩,⟨(R u50 Z868 50),(R u101 Z1940 101),(R (R Z2881 u52 52) u64 64),Z3882⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3989,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u71 Z1167 71),Z2268,Z3335⟩,⟨⟨Z525,Z4082,Z525,Z525⟩,(R u30 Z1503 30),Z2411,Z3608⟩,⟨(R u71 Z751 71),Z1787,(R Z2722 u49 49),Z3776⟩,⟨Z947,Z2031,(R u57 Z2925 57),Z3908⟩⟩,⟨⟨⟨Z334,(R Z4008 u22 22),Z334,Z334⟩,(R Z1205 u22 22),Z2332,Z3424⟩,⟨⟨Z594,Z4111,Z594,Z594⟩,(R Z1574 u27 27),(R (R Z2461 u44 44) u64 64),Z3651⟩,⟨Z780,Z1865,Z2783,Z3821⟩,⟨(R (R Z994 u28 28) u52 52),Z2117,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3956,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1060,(R Z2194 u44 44),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4048 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 (R u26 Z1242 26) 57),Z2362,Z3486⟩,⟨⟨Z680,Z4133,Z680,Z680⟩,Z1605,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3710⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),Z2843,Z3864⟩⟩,⟨⟨⟨Z156,Z3975,Z156,Z156⟩,(R u7 Z1135 7),Z2256,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u26 Z460 26),Z4067,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1393 u89 89) u123 123),Z2381,Z3551⟩,⟨⟨(R u7 Z722 7),Z4152,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1723,Z2683,Z3752⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1973 7) 37),Z2886,Z3886⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3994,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1174 71),Z2275,Z3352⟩,⟨⟨(R Z541 u73 73),Z4093,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u30 Z1510 30),Z2418,Z3614⟩,⟨Z765,(R Z1813 u97 97),(R u101 Z2742 101),Z3783⟩,⟨Z954,Z2051,(R u57 Z3001 57),Z3916⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4013 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1212,Z2340,Z3432⟩,⟨⟨(R Z598 u92 92),Z4115,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1582,Z2470,Z3656⟩,⟨Z788,Z1869,Z2795,Z3827⟩,⟨Z1006,(R (R Z2138 u44 44) u58 58),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1075 u69 69),(R (R Z2217 u105 105) u123 123),Z3226⟩,⟨⟨Z441,Z4053,Z441,Z441⟩,(R u57 Z1254 57),Z2368,Z3508⟩,⟨⟨Z691,Z4138,Z691,Z691⟩,(R u30 Z1620 30),(R (R Z2616 u49 49) u52 52),Z3716⟩,⟨(R u65 Z840 65),(R u37 Z1911 37),Z2856,Z3874⟩⟩,⟨⟨⟨Z161,Z3979,Z161,Z161⟩,(R u7 Z1146 7),Z2260,Z3321⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z4071,(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,Z1487,Z2388,Z3568⟩,⟨⟨(R u71 Z736 71),Z4161,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u50 Z1729 50),Z2693,Z3758⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R u101 (R u71 Z1999 71) 101),Z2908,Z3898⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3998,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1187,(R u37 Z2291 37),Z3372⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4101,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u30 (R u26 Z1519 26) 30),Z2432,Z3618⟩,⟨Z771,Z1825,Z2755,Z3789⟩,⟨Z966,Z2056,(R u57 Z3013 57),Z3922⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4034 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1219,Z2344,Z3437⟩,⟨⟨(R Z625 u5 5),Z4119,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1586,(R Z2485 u128 128),Z3663⟩,⟨Z795,(R u37 Z1876 37),Z2807,Z3831⟩,⟨Z1019,(R (R Z2143 u44 44) u58 58),(R u57 Z3112 57),(R Z3941 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3965,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1112,(R Z2221 u123 123),(R Z3233 u64 64)⟩,⟨⟨(R u26 Z450 26),Z4057,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u30 (R u26 Z1305 26) 30),Z2372,Z3514⟩,⟨⟨(R Z701 u94 94),Z4143,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2627,Z3722⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1936 101),Z2863,Z3878⟩⟩,⟨⟨⟨Z184,Z3984,Z184,Z184⟩,(R u71 Z1158 71),Z2264,Z3327⟩,⟨⟨Z500,Z4076,Z500,Z500⟩,(R (R Z1497 u94 94) u125 125),Z2401,Z3601⟩,⟨⟨(R u71 Z745 71),Z4165,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2700,Z3762⟩,⟨Z924,Z2025,(R u57 Z2919 57),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4003 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1200,(R u101 Z2317 101),Z3386⟩,⟨⟨Z577,Z4106,Z577,Z577⟩,Z1562,Z2444,Z3633⟩,⟨Z776,(R (R Z1842 u44 44) u52 52),Z2767,Z3806⟩,⟨Z973,(R u57 Z2070 57),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3926⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4039 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1223,Z2348,Z3446⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4125,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1591,(R u121 (R u113 Z2529 113) 121),Z3670⟩,⟨Z799,(R u101 Z1891 101),Z2815,Z3837⟩,⟨Z1023,(R (R Z2166 u105 105) u122 122),(R u57 Z3123 57),Z3946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295883 ok2295883)
