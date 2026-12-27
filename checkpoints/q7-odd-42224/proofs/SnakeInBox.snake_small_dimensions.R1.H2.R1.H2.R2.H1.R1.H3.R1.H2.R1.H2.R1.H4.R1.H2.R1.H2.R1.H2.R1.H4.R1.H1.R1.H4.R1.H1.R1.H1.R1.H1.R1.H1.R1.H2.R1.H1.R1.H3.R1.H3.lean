import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2478454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123156845821996) (lf 155653) (lf 155653)) (lf 95119098552453) (lf 11953940561512800755716) (lf 7047258153)) (node (node (lf 5435957261) (lf 1753174) (lf 5435957261) (lf 5435957261)) (lf 129205167038635) (lf 14832738501) (lf 974903)) (node (lf 17593863929864) (lf 1499299) (lf 1794139) (lf 3293455)) (node (lf 53330676293663) (lf 11658900732827557789724) (lf 53332690051105) (lf 3211615))) (node (node (node (lf 9463472261) (lf 139650057355316) (lf 9463472261) (lf 9463472261)) (lf 56628540153895) (lf 179226167279687) (lf 7181459499)) (node (lf 1812127763) (lf 130304007577765) (lf 6107603027) (lf 8389615725)) (node (lf 10404369013426501148690) (lf 105015642742935) (lf 53332555702301) (lf 3244321)) (node (lf 106113677910169) (lf 69823216705567) (lf 9445746397716005126304) (lf 3219847))) (node (node (node (lf 9740205143287027277828) (lf 123157785346106) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 26940786663461) (lf 468418346611146760) (lf 139104127590605)) (node (lf 46731190509573) (lf 11879702695) (lf 14765719765) (lf 572024230268092478)) (node (lf 121506840682651) (lf 1531963) (lf 123709890863261) (lf 3244349)) (node (lf 2886000675) (lf 140200551866527) (lf 486444291670442020) (lf 100066027552796))) (node (node (node (lf 95117487743109) (lf 117661166649416) (lf 95117487743109) (lf 95117487743109)) (lf 101716705222821) (lf 181426532859980) (lf 140203773485231)) (node (lf 87421443301523) (lf 35737416572945) (lf 118761685827734) (lf 3195139)) (node (lf 3468267126628559306774) (lf 8389091373) (lf 69825498701855) (lf 3195211)) (node (lf 55528357437477) (lf 869299194036617376) (lf 4353900032388126785574) (lf 105564391079976)))) (node (node (node (node (lf 1204357) (lf 138550008840236) (lf 1204357) (lf 1204357)) (lf 125905424130181) (lf 125908377215173) (lf 128108608659625)) (node (node (lf 3288604689) (lf 1835104) (lf 3288604689) (lf 3288604689)) (lf 1053944579064422562) (lf 14832738445) (lf 7986798679)) (node (lf 119309428007063) (lf 1482805) (lf 14832853147) (lf 3227925)) (node (lf 35736342732817) (lf 35738356244527) (lf 53332622934048) (lf 3318163))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (lf 10847144907794660253730) (lf 14362935495) (lf 130857723322538)) (node (lf 29138736029715) (lf 1062946280693907620) (lf 12470404365078758055954) (lf 140754468831452)) (node (lf 102814874558611) (lf 101717107974297) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 106113677893785) (lf 96114251527134608856825886) (lf 7181475939) (lf 100065759117336))) (node (node (node (lf 92919001325701) (lf 138550948364346) (lf 92919001325701) (lf 92919001325701)) (lf 57727112241161) (lf 128107668906183) (lf 1135037413930598604)) (node (lf 83418980732527781374738436) (lf 16040452267) (lf 1761367) (lf 140754602934462)) (node (lf 990879889489084556) (lf 12819325083) (lf 139103053717661) (lf 3211583)) (node (lf 11476967587) (lf 4362592289) (lf 129757943210180) (lf 116558702215196))) (node (node (node (lf 112711552966797) (lf 1638472) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123428) (lf 15705260236) (lf 139654017663150)) (node (lf 118208171548823) (lf 106114751783085) (lf 119311441764553) (lf 3285391)) (node (lf 10671579287) (lf 8389140533) (lf 12913288357382577635358) (lf 3342667)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 130857454854310) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 109963242962996) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 117111747289221) (lf 128108541542568)) (node (node (lf 9731940489) (lf 1867876) (lf 9731940489) (lf 9731940489)) (lf 3288702989) (lf 53331750395921) (lf 8389615723)) (node (lf 972865490711134344) (lf 12349513892) (lf 53332555817045) (lf 3277079)) (node (lf 53328528744465) (lf 35738356211743) (lf 123710025212065) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 126456051843126) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 44535120453701) (lf 68726792429645)) (node (lf 46732801122323) (lf 3288719399) (lf 46734814781461) (lf 140754468831452)) (node (lf 981871590655615122) (lf 106115288703145) (lf 123709890977949) (lf 3195179)) (node (lf 123708011454621) (lf 140200686117051) (lf 7181459491) (lf 116558433779736))) (node (node (node (lf 110511187435657) (lf 117660629778496) (lf 110511187435657) (lf 110511187435657)) (lf 468400752277372964) (lf 128107132035209) (lf 1135037413527748780)) (node (lf 30238650343447) (lf 8781505959783715651750) (lf 531476438915366934) (lf 141304359002305)) (node (lf 2214846491) (lf 4362559541) (lf 9298154428528259072156) (lf 3178821)) (node (lf 1351717) (lf 106115691389105) (lf 1062977070777794724) (lf 126454307012636))) (node (node (node (lf 385041) (lf 123159530176596) (lf 385041) (lf 385041)) (lf 1400875) (lf 7315529805) (lf 974931)) (node (lf 963870386419851410) (lf 106114751766673) (lf 119311441666201) (lf 3178761)) (node (lf 14966579351) (lf 3557138461) (lf 140202833862815) (lf 3342673)) (node (lf 88255274414894044026257412) (lf 55530505183301) (lf 1908841) (lf 138549740404776)))) (node (node (node (node (lf 2483200005) (lf 125356405981236) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 1026932878649892996) (lf 7449976939)) (node (node (lf 14027071633) (lf 138553901154406) (lf 14027071633) (lf 14027071633)) (lf 97318390292645) (lf 123709085524113) (lf 8523833435)) (node (lf 972878685320454280) (lf 64875347238950) (lf 53332555767885) (lf 3244315)) (node (lf 87046200935750735069642768) (lf 34638576148527) (lf 141302345441441) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 105565599039546) (lf 40133852274697) (lf 40133852274697)) (lf 819750800968704162) (lf 468418346611163204) (lf 13429788191944845393964)) (node (lf 29138736029701) (lf 7449468971) (lf 46734747664404) (lf 69826438225983)) (node (lf 6241394717) (lf 864792845495992488) (lf 123709890928845) (lf 3309873)) (node (lf 123708011454609) (lf 140200686117039) (lf 59930162274341) (lf 139648178307096))) (node (node (node (lf 900812294115631236) (lf 1572928) (lf 900812294115631236) (lf 900812294115631236)) (lf 97318121824421) (lf 8560262138234951729288) (lf 69826438291503)) (node (lf 47832447049751) (lf 35737416622121) (lf 122610110881943) (lf 141304291655872)) (node (lf 2080595991) (lf 3959857197) (lf 69825498701915) (lf 3227975)) (node (lf 55528357404707) (lf 106115288670369) (lf 61029808365607) (lf 94569274638376))) (node (node (node (lf 1433745) (lf 138552693194836) (lf 1433745) (lf 1433745)) (lf 10994736881380318609451) (lf 7315628109) (lf 67078128943186)) (node (lf 18143619768329) (lf 1532085) (lf 123709622395033) (lf 3162383)) (node (lf 18144022470681) (lf 11658630516849915559964) (lf 1008928926708973726) (lf 3195229)) (node (lf 99517413499043) (lf 55531042086981) (lf 7047274569) (lf 105564659515436))))) (node (node (node (node (node (lf 286725) (lf 125355869110316) (lf 286725) (lf 286725)) (lf 125905692598437) (lf 11953940565911115702276) (lf 57731139051561)) (node (node (lf 2214731785) (lf 138552827412566) (lf 2214731785) (lf 2214731785)) (lf 129205167055019) (lf 15906480325) (lf 8523800679)) (node (lf 88520954929289) (lf 1499283) (lf 6376104027) (lf 3326223)) (node (lf 18143888220177) (lf 11658900736126092673052) (lf 53332689952801) (lf 3244383))) (node (node (node (lf 11074084997) (lf 102266795671606) (lf 11074084997) (lf 11074084997)) (lf 30239724199971) (lf 179227241021511) (lf 16040960235)) (node (lf 369309464572100627) (lf 130304007577741) (lf 5704933395) (lf 8389501021)) (node (lf 87421711769747) (lf 855785096552431766) (lf 68725987057693) (lf 3277089)) (node (lf 123705863954585) (lf 69823216672815) (lf 9445746397715736690848) (lf 85772107743256))) (node (node (node (lf 9740205152083120300036) (lf 125356808634426) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 22542605918217) (lf 128106595147973) (lf 139104127590573)) (node (lf 46732801187861) (lf 12819243183) (lf 14497259716) (lf 572022031244836926)) (node (lf 121506572230797) (lf 8254906427) (lf 139103322218653) (lf 3277117)) (node (lf 6644097059) (lf 9371806279240076607646) (lf 486445941139210276) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 123158724870216) (lf 95118293082253) (lf 95118293082253)) (lf 97318121808009) (lf 1794253) (lf 140203773452463)) (node (lf 100615582834835) (lf 11215841098488869093392) (lf 999917878962077846) (lf 3227907)) (node (lf 10805829787) (lf 8389091357) (lf 69825364451415) (lf 3244363)) (node (lf 29139809902597) (lf 1153027620231119024) (lf 4353927054535982366758) (lf 109962437656616)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 99517413499013) (lf 117111478853765) (lf 128108608430249)) (node (node (lf 5436088337) (lf 138553498501216) (lf 5436088337) (lf 5436088337)) (lf 1417261) (lf 15906480269) (lf 7986798647)) (node (lf 119309428072601) (lf 3557072917) (lf 14967070875) (lf 3277077)) (node (lf 53328528777233) (lf 35738356244511) (lf 53332622835744) (lf 3195235))) (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 10847144912193109418018) (lf 15436677319) (lf 1941613)) (node (lf 46730922074131) (lf 1062946280693907596) (lf 1744981) (lf 17181941996)) (node (lf 120407060603027) (lf 106115288719529) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 123705863938201) (lf 106115691405495) (lf 6778806307) (lf 102264782405656))) (node (node (node (lf 110511187370117) (lf 139650460008506) (lf 110511187370117) (lf 110511187370117)) (lf 26940786647049) (lf 128106595147913) (lf 1135037413930598572)) (node (lf 1237015) (lf 12819226791) (lf 47834326425623) (lf 1153061708313116862)) (node (lf 120956816408716) (lf 105015911211163) (lf 139103053652125) (lf 3277119)) (node (lf 1351843) (lf 35738356162593) (lf 129757943210148) (lf 117658213859356))) (node (node (node (lf 918828891648401540) (lf 138551887888456) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118005452542083208) (lf 1679437) (lf 139654017630382)) (node (lf 118209782161559) (lf 106114751783081) (lf 119311441764505) (lf 3293443)) (node (lf 12819095707) (lf 4362444829) (lf 123710025195735) (lf 3178833)) (node (lf 55528357404677) (lf 1153027619828400288) (lf 1071984270166769830) (lf 125355600674856)))) (node (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855906) (lf 125908377182341) (lf 128108541313192)) (node (node (lf 10805715085) (lf 138553766936676) (lf 10805715085) (lf 10805715085)) (lf 7315267629) (lf 53331750363153) (lf 8389615707)) (node (lf 972878685320454294) (lf 1499191) (lf 68725987057755) (lf 3326231)) (node (lf 53330676293657) (lf 69823350956087) (lf 123710025179297) (lf 3211631))) (node (node (node (lf 40133852209157) (lf 1490998) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 40136939708425) (lf 68726792429613)) (node (lf 15944596496389) (lf 4228259887) (lf 51132995510293) (lf 2089087)) (node (lf 981886983952621714) (lf 106115288703129) (lf 139103053766869) (lf 3244331)) (node (lf 106113677861009) (lf 106115691372719) (lf 13060772241828668530722) (lf 125354526933016))) (node (node (node (lf 110512261177481) (lf 123158187999296) (lf 110512261177481) (lf 110512261177481)) (lf 468396903785332744) (lf 8560262142083443769540) (lf 1957999)) (node (lf 47832447000599) (lf 1450033) (lf 531472590289027094) (lf 141304358772929)) (node (lf 2214846487) (lf 4362559533) (lf 9298167940976408625308) (lf 3227973)) (node (lf 24741763391523) (lf 141300197744825) (lf 1892455) (lf 1277980))) (node (node (node (lf 385055) (lf 125358553464916) (lf 385055) (lf 385055)) (lf 32438613270563) (lf 6241755205) (lf 1007715)) (node (lf 1253401) (lf 106114751733905) (lf 123709622493385) (lf 3227913)) (node (lf 14966841503) (lf 8389042221) (lf 140202699612375) (lf 3227987)) (node (lf 95119098552483) (lf 55531042054213) (lf 7047274597) (lf 98967589650476)))) (node (node (node (node (lf 4630683653) (lf 126455917625396) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 1026937276964839556) (lf 7449960547)) (node (node (lf 7674638256168252833928) (lf 2064508) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292621) (lf 123159329734856) (lf 8523833403)) (node (lf 1269787) (lf 64875347238934) (lf 68725987057749) (lf 3277083)) (node (lf 88521357631641) (lf 34638576148511) (lf 9445746397716005191888) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 109963645616186) (lf 40134926016521) (lf 40134926016521)) (lf 1035923583082487970) (lf 360328107062231048) (lf 139104127639781)) (node (lf 46730922074117) (lf 4228243495) (lf 50583239688212) (lf 572024230805094494)) (node (lf 6241361941) (lf 864792845495992472) (lf 139103322218709) (lf 3326257)) (node (lf 8265006124671624741008) (lf 140200686117023) (lf 486445941139456068) (lf 92369446043676))) (node (node (node (lf 24740957888517) (lf 138551351017536) (lf 24740957888517) (lf 24740957888517)) (lf 92919941079177) (lf 8560262142083443753096) (lf 1648378493627318318)) (node (lf 10256632915856673923090) (lf 35737416605737) (lf 122060287959238) (lf 141304157438144)) (node (lf 4228112407) (lf 3959857181) (lf 53332690034719) (lf 3260743)) (node (lf 55528894275619) (lf 141300197695665) (lf 61029808136231) (lf 98967321215016))) (node (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 3984911095072614285324) (lf 1040503)) (node (lf 17593863946260) (lf 1482915) (lf 1008925627905638600) (lf 3211535)) (node (lf 53328528793629) (lf 11658900736126495391788) (lf 1144037465621479582) (lf 3277149)) (node (lf 125905692565667) (lf 46734412128261) (lf 7047274537) (lf 109962706092076))))) (node (node (node (node (node (lf 286739) (lf 126455380754476) (lf 286739) (lf 286739)) (lf 99517145063557) (lf 125907840344261) (lf 7047028777)) (node (node (lf 3288473609) (lf 125359358771296) (lf 3288473609) (lf 3288473609)) (lf 1053937981860438178) (lf 13758931085) (lf 8523800663)) (node (lf 119307817394327) (lf 1532067) (lf 6376087579) (lf 3178773)) (node (lf 35736342732825) (lf 1564735) (lf 53332555735073) (lf 3277151))) (node (node (node (lf 13221568645) (lf 105565330604086) (lf 13221568645) (lf 13221568645)) (lf 56628540137507) (lf 179227241136199) (lf 15906726059)) (node (lf 10403111059) (lf 130303739076749) (lf 6107619411) (lf 68727664902236)) (node (lf 102815008792731) (lf 106115288719541) (lf 68725718556749) (lf 3293473)) (node (lf 123708011454623) (lf 69823216672799) (lf 9445746396616225063072) (lf 94568200896536))) (node (node (node (lf 84122371432581) (lf 126456320278586) (lf 84122371432581) (lf 84122371432581)) (lf 26940786663433) (lf 110514274869385) (lf 130307497500845)) (node (lf 46732801122309) (lf 16040468655) (lf 14765695172) (lf 140754603065566)) (node (lf 87971467575436) (lf 8254873627) (lf 139103053717709) (lf 3309885)) (node (lf 441375855776923683) (lf 1581121) (lf 130307766132933) (lf 105563585773596))) (node (node (node (lf 95118293049477) (lf 125357748158536) (lf 95118293049477) (lf 95118293049477)) (lf 101716705222793) (lf 1925325) (lf 139654017663206)) (node (lf 118207768879251) (lf 11215908654132681342992) (lf 122060220711062) (lf 3252619)) (node (lf 12819112095) (lf 4362510381) (lf 69825364418591) (lf 3260747)) (node (lf 55528894308389) (lf 1153027620231119008) (lf 131407277777095) (lf 116559507521576)))) (node (node (node (node (lf 1335443) (lf 102266661453876) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 125907571875973) (lf 128108474212521)) (node (node (lf 5436219409) (lf 139653010145376) (lf 5436219409) (lf 5436219409)) (lf 3288703019) (lf 1712209) (lf 7986667575)) (node (lf 119309428007049) (lf 3557064724) (lf 122060556427418) (lf 3211543)) (node (lf 53330676293661) (lf 69823350956091) (lf 53332488618016) (lf 3342691))) (node (node (node (lf 882795696314450053) (lf 123157516910646) (lf 882795696314450053) (lf 882795696314450053)) (lf 100616656707747) (lf 15436792007) (lf 68726792478821)) (node (lf 29139004465171) (lf 1062944631225090188) (lf 51132995625029) (lf 17181941980)) (node (lf 120409073885339) (lf 106115288719513) (lf 123709890978005) (lf 3227943)) (node (lf 106113677893777) (lf 106115691405487) (lf 7181492323) (lf 105563317338136))) (node (node (node (lf 110512261111941) (lf 109964048269376) (lf 110512261111941) (lf 110512261111941)) (lf 57727649128457) (lf 128107668906181) (lf 1067481769849749676)) (node (lf 17044108140563) (lf 16040452263) (lf 52232641372183) (lf 140203706269886)) (node (lf 120957017759884) (lf 12550758555) (lf 9298167940976811344076) (lf 3309887)) (node (lf 11476983971) (lf 4362477601) (lf 127558718357668) (lf 123155772080156))) (node (node (node (lf 918828892453732493) (lf 139651399532616) (lf 918828892453732493) (lf 918828892453732493)) (lf 8560118009301034123400) (lf 5436448837) (lf 1007735)) (node (lf 118209782210711) (lf 106114751766697) (lf 123709622509769) (lf 3326211)) (node (lf 14966579355) (lf 8389140525) (lf 140202833862875) (lf 3211601)) (node (lf 55528894275589) (lf 1613893) (lf 127558852591782) (lf 126455112319016)))) (node (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 1026937276964864197) (lf 128108407095464)) (node (node (lf 11879456905) (lf 139653278580836) (lf 11879456905) (lf 11879456905)) (lf 7315234853) (lf 1513254010118275088) (lf 8389615675)) (node (lf 972878684850667656) (lf 34638307581975) (lf 53332555816989) (lf 3162395)) (node (lf 53330676293649) (lf 69823350956079) (lf 141302345474265) (lf 3244399))) (node (node (node (lf 40134925950981) (lf 138550679928886) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 44535120453641) (lf 59930162339885)) (node (lf 29139004497941) (lf 7449485359) (lf 50583239802948) (lf 69827243663455)) (node (lf 1286173) (lf 101716973658265) (lf 121510733455517) (lf 3309867)) (node (lf 123705863905425) (lf 106115691372703) (lf 1876069) (lf 1245208))) (node (node (node (lf 110512261243017) (lf 125357211287616) (lf 110512261243017) (lf 110512261243017)) (lf 468400752277372936) (lf 7969930299079227113608) (lf 69826438324327)) (node (lf 30238650327059) (lf 26941189365801) (lf 531476438915268630) (lf 141304224555201)) (node (lf 4228128799) (lf 4362559517) (lf 1826911) (lf 3342661)) (node (lf 29139809902627) (lf 141300197744817) (lf 61029942616135) (lf 138548935098396))) (node (node (node (lf 148437157003280) (lf 126458065109076) (lf 148437157003280) (lf 148437157003280)) (lf 58827831861283) (lf 7315497029) (lf 1007699)) (node (lf 18143619768341) (lf 797232803100295312) (lf 123709622493337) (lf 3326217)) (node (lf 8191210140627843104918) (lf 8389042205) (lf 122610245099679) (lf 3277139)) (node (lf 99517145063587) (lf 46734143692805) (lf 57731273498697) (lf 100067101294636)))) (node (node (node (node (lf 4630814725) (lf 1474612) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 1630279) (lf 8255299691)) (node (node (lf 1204243) (lf 2080894) (lf 1204243) (lf 1204243)) (lf 130304007577771) (lf 123159329734800) (lf 8255266875)) (node (lf 10404368998033204142098) (lf 64874877337622) (lf 53332555767837) (lf 3326235)) (node (lf 106113677910173) (lf 69823216705591) (lf 8302034753247350751392) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 116560715481146) (lf 40134926082057) (lf 40134926082057)) (lf 1035927981128999074) (lf 468414498119122952) (lf 130307900350637)) (node (lf 46732801155093) (lf 7449468967) (lf 121510599237829) (lf 572024230805094462)) (node (lf 3394345040695296950284) (lf 833265998702641304) (lf 123709890928797) (lf 3178813)) (node (lf 2617548835) (lf 140200551866551) (lf 486445941139456036) (lf 94568469331996))) (node (node (node (lf 9887797121270329483268) (lf 139650862661696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121824393) (lf 876621) (lf 140203773485287)) (node (lf 10256777031044749778962) (lf 26941055115281) (lf 999917878962077846) (lf 3162371)) (node (lf 6375596055) (lf 8389091381) (lf 69825498701911) (lf 3342663)) (node (lf 29140078370853) (lf 141300197695649) (lf 4353927054535982596166) (lf 100066832859176))) (node (node (node (lf 11678236816) (lf 125358687682646) (lf 11678236816) (lf 11678236816)) (lf 129204361732267) (lf 14832771277) (lf 974951)) (node (lf 13745371906056) (lf 1482899) (lf 1008925627905540248) (lf 3244303)) (node (lf 35736342749209) (lf 11658900736126495391772) (lf 1843297) (lf 3342685)) (node (lf 125906229436579) (lf 55531042021381) (lf 57731273269289) (lf 116559775957036))))) (node (node (node (node (node (lf 141839281831940) (lf 1409068) (lf 141839281831940) (lf 141839281831940)) (lf 125906229469349) (lf 112713432342661) (lf 128108608659657)) (node (node (lf 5435957257) (lf 126458870415456) (lf 5435957257) (lf 5435957257)) (lf 1053944578930204834) (lf 15906611405) (lf 8523800631)) (node (lf 119307280507017) (lf 1532051) (lf 14967087323) (lf 3195157)) (node (lf 53328528777241) (lf 35738356244535) (lf 53332622934096) (lf 3293535))) (node (node (node (lf 11074117765) (lf 109963377180726) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 127008023060679) (lf 16040943787)) (node (lf 15944596496403) (lf 792728653582860428) (lf 5839151123) (lf 141304224653533)) (node (lf 120407194837147) (lf 101717107974313) (lf 68725718556701) (lf 3178789)) (node (lf 88521223381137) (lf 96111964126363120197550110) (lf 6913040483) (lf 98966247473176))) (node (node (node (lf 92918464454789) (lf 1523770) (lf 92918464454789) (lf 92918464454789)) (lf 57727649128487) (lf 114912455614601) (lf 139104127393965)) (node (lf 83417800140907063963435012) (lf 11745452199) (lf 120960776315076) (lf 140754603065534)) (node (lf 120957017759898) (lf 549473243359428634) (lf 121510330736797) (lf 3326269)) (node (lf 11208532131) (lf 4362592305) (lf 130307497435301) (lf 109961632350236))) (node (node (node (lf 112710479093893) (lf 126457259802696) (lf 112710479093893) (lf 112710479093893)) (lf 6789194545579406164104) (lf 1925339) (lf 131407344877742)) (node (lf 100615985504407) (lf 97318524526761) (lf 123709622509781) (lf 3260675)) (node (lf 14966595743) (lf 4362510365) (lf 12913153249393756520478) (lf 3293515)) (node (lf 55528088969221) (lf 1153027620231053472) (lf 130857454854342) (lf 117659019165736)))) (node (node (node (node (lf 10872832132) (lf 105565196386356) (lf 10872832132) (lf 10872832132)) (lf 125905692565637) (lf 125908377247941) (lf 128108541542600)) (node (node (lf 2951695242168969035784) (lf 126459138850916) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288703013) (lf 53331750395977) (lf 8523849851)) (node (lf 828750302635278472) (lf 12416622757) (lf 1810525) (lf 3227927)) (node (lf 35736342700049) (lf 35738356211759) (lf 141302345490653) (lf 3178861))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 1646665) (lf 59930565189677)) (node (lf 46731190509587) (lf 1062946280693858444) (lf 51132995624981) (lf 16980476124)) (node (lf 120409073901723) (lf 101717107875993) (lf 139103322218715) (lf 3309863)) (node (lf 123705863938193) (lf 106115691405471) (lf 6913024035) (lf 109961363914776))) (node (node (node (lf 92919001391241) (lf 116561118134336) (lf 92919001391241) (lf 92919001391241)) (lf 216195324652584968) (lf 128107668971721) (lf 1135037413930401964)) (node (lf 30238247673875) (lf 16040583343) (lf 531476438915366982) (lf 141304359002337)) (node (lf 1302559) (lf 104466155389082) (lf 9298167940976811344028) (lf 3350935)) (node (lf 1368227) (lf 35738289045536) (lf 129757741613220) (lf 125354795368476))) (node (node (node (lf 253969) (lf 117661971955796) (lf 253969) (lf 253969)) (lf 8560118009301034107016) (lf 6241787981) (lf 974947)) (node (lf 819742003801809042) (lf 97318390276241) (lf 123709622509721) (lf 3350935)) (node (lf 12819095703) (lf 8389140509) (lf 140202833862871) (lf 3244369)) (node (lf 88255274378863047984037892) (lf 46734412161093) (lf 130857387475110) (lf 1376296)))) (node (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 8412526040113757855876) (lf 954875284611965060) (lf 1925227)) (node (node (lf 11879587985) (lf 1884262) (lf 11879587985) (lf 11879587985)) (lf 3984712917445207425036) (lf 123709085556937) (lf 8523833451)) (node (lf 7969822190145161576584) (lf 34088551759894) (lf 68725718605909) (lf 3195163)) (node (lf 87045020344130017658339344) (lf 69823350956063) (lf 141302345474257) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 139650191573046) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 44535120437257) (lf 13429720636300764741676)) (node (lf 46731190542357) (lf 4228243499) (lf 50583239802900) (lf 69827243663423)) (node (lf 2214830101) (lf 106115288604825) (lf 139103053766813) (lf 3178801)) (node (lf 123708011454617) (lf 140200686117047) (lf 59930162520133) (lf 138548666662936))) (node (node (node (lf 900803498022609028) (lf 126456722931776) (lf 900803498022609028) (lf 900803498022609028)) (lf 468400752277356552) (lf 8560226109437932765320) (lf 69826438324271)) (node (lf 47832446984211) (lf 35737416622125) (lf 122610110881991) (lf 141304291885280)) (node (lf 6375612447) (lf 8389140539) (lf 53332690034775) (lf 3211591)) (node (lf 55528088969251) (lf 141300197744801) (lf 61029808365639) (lf 139648446742556))) (node (node (node (lf 1302673) (lf 1736788) (lf 1302673) (lf 1302673)) (lf 10994736874783114616866) (lf 5167947789) (lf 811091)) (node (lf 13745439023113) (lf 1499317) (lf 119311307448473) (lf 3195149)) (node (lf 1318945) (lf 8388976669) (lf 1144037465621479638) (lf 3178845)) (node (lf 125905424130211) (lf 55530236715013) (lf 57731273498665) (lf 102266124582956)))) (node (node (node (node (lf 2508919334607006007301) (lf 138550545711156) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 30239724216359) (lf 56630687899719) (lf 7449960491)) (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (lf 130303739125901) (lf 5839167571) (lf 2072701)) (node (lf 10404369013426501156891) (lf 12282290327) (lf 68725987057741) (lf 3178785)) (node (lf 123705863954589) (lf 69823216705583) (lf 9445746397716005191840) (lf 3187075))) (node (node (node (lf 9740061028098951421956) (lf 117660227125306) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1384489) (lf 468418346611163144) (lf 139104127639725)) (node (lf 29139004465157) (lf 7449600047) (lf 120960776315076) (lf 572024230804963390)) (node (lf 88521223397517) (lf 864792845495894168) (lf 139103322218701) (lf 3195197)) (node (lf 6644080675) (lf 140200551866543) (lf 468429893160960036) (lf 98966515908636))) (node (node (node (lf 86321394720901) (lf 116561655005256) (lf 86321394720901) (lf 86321394720901)) (lf 128105521160359) (lf 876635) (lf 131407411994799)) (node (lf 10256777044239291965458) (lf 35737416605713) (lf 122060287959190) (lf 3187075)) (node (lf 6375858207) (lf 3959791645) (lf 53332690001951) (lf 3162443)) (node (lf 24741763391493) (lf 141300197630113) (lf 4353927054535982596134) (lf 102265856147496))) (node (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 15906513101) (lf 974935)) (node (lf 17593863946248) (lf 1532087) (lf 1008925627771322520) (lf 3260687)) (node (lf 53328528793625) (lf 11658900736126495326236) (lf 53332690051153) (lf 3162463)) (node (lf 99517413531813) (lf 11953868503918762827780) (lf 7047258185) (lf 117659287601196))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ac2a78079035a0bc403181450a1215342328487035e072251ac373146a201a51ec0cb005e044251dc8051302200a51ac69f095621640db8a3b146a28f41748a44948f290403e4a4586ba1a7c255854f148701f44238a41824a0d3c14d8144947f0ea43a5c74b00e91bfe3cb86fe947b1a7c2558859146a06dc4a88a36947728d451cc909146f0d744234a358d3e12ac2a781b705e201440318a33813611f42a68509028928c60d68053067a0f82517c1d1061928b634f84ab0a1e0d7451587ab017a0c3425b84bb03a219d41f686a50c5616e42e888429457153c4a88141033a01f413d834e945318ac35248378cf620da513c1e5100525462a78a2312a2121c2a64a2586ba208c3ef897f108916de42088230b6e210a4a8c54f14461534244814512a20aaa511c5090d420512510c67f0d0220aa50fc8411096157441f4551813612240318550943b0ec41f34a0b89da282a50dc33707d524de1d8828111520d3c17482f1126d286634a8846930f127c25a46a180ca24722dbc6810b6e0c3425d84b70b7219d435245b78616285c4c384b50d4216dc33c4a178cee12c42df4a1581ca137a509c0eb09bd06de0d481b70a9d28460b7807c941f141c26d48fd87ca0fac0b788fc941b0ed41d9807c94171b4c2b785a30932280a3f5c1e903ba1faa504ca090c0a17e43f64a098fc617ec4334a0785e623f2502c0eb022d280e49286c89403013c04d49ff8d0220ca4fec675096927ee0f4889093f3127c26949f78c6622422a9c04f00f9153e2a984630a9d25ce026897293eb032c26f49f38196155426f49f18c4e0a124f7c2090b9527b60f9827f054d27ae09481468aaf12942ab84ce93d31a3c35f49e78f3e1b7400347538f3a1d4a4f2c0d301f9278e06780fc8de71e7437949878a36272c352830b130d241e195890693c30bb41f149df8a9213124eec3310621276e05a81008ed31da423049d989d224c24ebc4e909812756299850c93a7124c21f49d1817a04024e7c05508b127362d685af1155272e28d84b6937f00bc4df49c39386272633a84b6938f034406788b2938b079418649ab87e626aa4e1c4bb0d4a0fb431585ce938308742f049bf843209524dec0d313771a3418d49b985e226de174807c936b061c2c646fb8df601d24d9c4c507da10f24d8c647132126be24f84b6935b12142e748378d0220da3b1c76308c126ae2d385ba935303ac27049a7832603ea4c6c0a51319269606189a38a3a267a4d0c5bf0cee12e24cfc3f3097526760c3899893370fb425d4999807a04024cbc1a90299265630485ca9327040c133476583be095a374c4610dd21d924c8c069055d263e10f8399063126360b48132931700f407e4989881a17324c3c6730b79261614082ac92db18244b6498392de082413585cb0b9a120c01284169303109c30385ec92ff1a2c110831892fb1824134497b8bee08841284979844217f412942178a661312109c2130016085a4bbc509026125d60d982f3066e0fa23a5c6ff0f2e1d2a4b9c20904d51c1604b807c8193001c06486dd0f3e1c124b8c20f03f6003a207c40f08d125be10484130b9925b60fb85ca92d7012c205845892d3025c162807c8dbf1b7c3af846092cf03ac48849658b4e16f24b1c31b0632035c1138225116525863d086e092bf10b4305842892bb021404183ce92b7186430d85ba92b305b4285857a92af127c26846c3887a021c21c46c1833601f2336c6c30cda1b0249ac2ed12692556343839d0635254e1738266925f13e4497495184f624da4a7c4090b91253636886aa9297109c27249498c8e11a24a3c76108c12516305885692870d4c42446218c420d1a4a0c3bf078201f249fc6cf127b15bc364493b873a217249cc301119524de092807c926b07cc13349338db21ab2498c549098124be0d5811092130eb4484492d8aba1afa495c2e700f924a6183800e924f0d941a887f6924b0ee41dd807c924709b40e3826e92430da43db491f86ca0da4404491d860e0c14007491b83ee09aa48cc20d122f190c2e54915846a09aa3adc7970eb5244e363889c9223109c270490f88121732486c3b70d8d242e340831891eb23d406e4909875e01f2483c231120b0ecc19149038586059403e490189ee21da47fc2eb046209b247ec2eb00f923ee27c888891f30ec436448f7893e12e247ac70d0e2f1e8438b48f3900e0bb442c48f18c861aaa477c51d09751cc63d0873091db0cd419b880e91d7169c2f985be91d306dc44448e78d9e214a472c4f9036e045a471c4f70229238631d88c691bf05b409848dd873a1afa46dc07508c21bec3d0876091b31aac356863f1161235e2a486ac91ab15f41e286b30db1234e28e818d0b11234617e88cf85f6003a466c55d0b1107f60fe8211001d232e181800e9193152435748c78c8211a2462c2210bbd230e2a0853108d1230603a80430df21e7c37848bf8d160c7245ec063055d1c0e3ae86ef80ea1bbc38148bb834206cc03e48b98a4616220e4c2af0556072414448b78b4e22d60f085bc801b002400682149167001c03a86e10f421bea372c0070dc71b9437148b18a6622be2a28468915b0fe4455c00708c21b8c3ce8762835f0d2c155419f835e067c03e48a983620f9a453c1f5040a003a452c5370a9611a2451c0d907220c6a25fc409097d228644885f3112d) (q (ReplayFast.packedGroup 6 0x2ab2559c69b0ac20e82558c1d70b56285c33c4aaf89720ff43704aad91222aae3578aa98c86201a553c6530bd12a961c686be954709042df4aa1870a0f8254fc4a10a2212da1d0c3a10d7d2a7631d86ae87ff28b41ff4a9b87d60f941da89b8944f07745134a998c861aba54bc395072e1baa54ac4950dbe1daa549c69b071a24b2548c0b70a3a12da547c69b12592a361f685be9517109c4c085e7059a19a411c8623038e172a544c0b1018a22aa543c3f30b7d2a1628885190ed12a0e249848f14f124b6342892c95031bac3ac842294ff1a2c11085f70b4e178253ec60307e6268253dc581097529e62ac856111b529de01b8a7583220402539c03104a5028e25180cf014529c625184b694df191c536c63f08d129ae34d86bd068e0ae430f8a6980ea1e6432d4a6785fa003a532c0070e6a09da47ac0a111ea0472531c39d0d0e2554530c31914bb087c52e4a5f937a1d3c1c285550d91297610d89c694b70fd425d4a598436074c12947038e06109252bca570f7a0d4c3e14a5786aa0dac3fb4a5580ee0bd2529c6870631294632e85e6949f221430087e8949b05a405280f09497018c1534a438cba18a2495c2ef125527c6176833707c1251e209802b0c920aba3d0c34b07aa0aaa3cfc4870f3b120c2624047808e026a3cbc2e905e21e1a3c5c5a90cf11bf62ac855d0ed21ba437e86ed0f1316ac33c4787921201f4092834e8eff046408784eb01e11de63dd81e50f9d1d3e3468a428ddb1d3c37647478e9e1d1a39dc74f0e751c763a7871c8e271d3c38946f58e9e1bd2230c78908c101d63c48074800f1e2400347258f121c923bac7890f0d1b9e3cb86e689531e74254472d8f3a1cb2387c79d0e1d1c263ce87088eb31e743ac45b38f4216ca3b9c7a1128d1b863d086e08ecf1e843bc473f8f421cfa383c7a10e0d1bde3d086f68df31e7c37c47158f3e1c52380c79f0efd16ce3c585b289531dcc25446fd8eea12a2230c76708c101d638080748df31be403a46eb8dfa01d2003c6eb000d1b9e37380068ddb1bb400349638d12258a451c68d114522de2fb88b692d713dc4b549858c7e26124b2c5f312c923fe19588fe85930b244f84a498b4e177a523c8450bf220ea517c375145e1f4a522c4270bcd290e24f80d309a1273e21389ce94831c4437fc6ff00e928e606e8961800e25843864a358da622223a5c67b11390e9e3a583a68ebf1d7c50646e18dc2001a519c04704cd28be0d7878f146d28ae1108252944b1fbc511c6011121287604382569207146c35246d78afa1b5a04bc0971205282e34786a48f1f1a840a6475f80c6053236ec00703de1b743cf87268c6f11843af879f0f1e18da4f6c5550d7d1e3600385b30dda1d3c3c649c38c8a18f423446e3823a001c37187188ec3118432d87610f421e4a4c8c2f305d60f940ce807c92a3141c3644937890e122415548e580fa039c08948c385fe211a44ac1d1055106be0d787af85fe28da38fc0bd061914c60f288908393188c36341af86e606bc40341b7876222720d7c1af0a6207240db88a90e3e1ebc3dcc35d10751ebe287835d0f5602f418684bb03a20fcc4e188428e3f1c7c3d780bd0f72230c14086a1145e0a9a38fc7b91186225438f86d3126d06de0d781c90a1e1eb405e83750f8a0d744618839061a0a0425b81d10d4219d451482ac835f14c4434885903920d7442383750fa606bc17882e90d3e12ac0db807d121229020d7c69f095606dc41b869f095606dc38f81af1465225646182810d420aaa0d7c1af12111c7e287862b0d4a19d434784b507e6230c31e88948b6f285c25a41c986e60724403454f8b6e01d213fc5870862133a0e4c35d108e216434f84ab0a9e072451c82f105d201f40ce8a468393216413f869f0956153c18481c9145606b403183e11446051419e854d025227b424389910aa30804007427f90b21a7c255854f036e254451180630a9a051423e81290aa20114243800f04fe0aaa0e4c1c91211184603a81970b6f1be43cf871e835f018c0d781448a630dcc42c85b70c22201c4548531146e1ee617882e900fa2424092834f0502230a298c1b1061214c419e83eb07c21b4c3dc8a36878701e403b83c28f7306c448480630a1e05141a581af054e18ac0e886a5061a1a3c05e87b88a6312ac34f8a370a6206c4472890911860a041a78143123a080415348e58932014c2a846118c22201a41bc6d31439184634f84ab036e18445108a0b106d18464548a370c220bb417482f111ca1a7c25581b7148d239627c869f095606dc1c283d507a2242403e8925106605cc0b785a311ca111c228835d144a212c18c868f0d7a08644dbc6530bd5184630888a986ea1f4a308ca370d3e12ac0db89b71152165c1f0833709f2230c140834f02860494094891d054e008c4b8802b125e115422d80f1084e1842519c50f113a230c34782810d4a0d3c31581430555138e21384e2936f0d7434f84ab136e28c64848846936f13e40db849900a2154428385a307a604622dbc37310b228d4403869f0956153c51c8a310b6e06744db8a39146228e41ae869f095628ac42345b7947228c41ae869f0956153c2db82e9148528b636f87508b6f28e4518850f06ba1a7c255830907c20cf451689510be218342db4a318d3e12ac2a78309035a0bc40318a31146528e651c81c98d3e) (ReplayFast.packedGroup 6 0x2d7c2e44b6f8d2e2dba5b9c49f099d2dc612a802f022d2dbe34c88da89bb032c26e4b6d805e0b4c1334b6b8a6613025b4c6990d752d9e20584c296cb02d44ce4b63883a13525b0c67115c92a26288851915112d7e015841696bb1bb43aa4b5b8a661ab25acc55d0b0d2d5e0c983ce96ab06b417983ea96a711a4209821696a314cc2344b4f863a0c64373815b0e2203725a6c36906ae2032598c35716612d2e338849f094617845a4c6e10eae10825a2c2c716892d1e0f6830c968b07341424b438d3621225a0c39306352cfe2108b3d8eb21d8a59dc0fb13e6162259cc03101660402590c62f16412cde25284a711552cd633086c69667088412a4b3186d20db440687f7165f0c4410581f914cd2cb6342855d0d7522d631988b496570b3411c4b2987e6180c593c5bb0cee12d2592c61b0cf10e661cd83990dd522f617888bc9647128c25c4b218b5222d258fc3e507d60bc44924b1d82a605742c44b1b8e621e4c32d4b1985622bea58bc4a30cf12c5615e82b504a12c4e10685ce96230ad43b04b0f8b5216ea586c8691102260444b4ad381a22b4a585c6770bc12c263b185ab0dc92c1e20e84e4960b0c5412a4ae995d2211a57cc3fd03ce2682574cae915f22c0e1ae881c95bb1bec03a86e10e720b9456e4b0186ae0d744074af995f22ba257fc39d0d792bf61ce834695f701d439c82e48f2311843c84af986c60d843e9880715ef053403288d095eb02240804af3894212d232bc6570d792bc60bf80d101fd2bbe01e843c95db03dc1294a618b562982575c6070b952ba600287ee831f25740c7476595ce1b94018876495cf074c10d825095cb0c6452e831a95c7087c18c4325876e0c941f24ae18062079c12b4adf80ca00b256ec257037a0952002c00511352b6e0c380fa95b30af412a4ad780ca003a569c39b0635001643b80050d59231e463889095870b7412b4183806e060c0804abd86be201a558c67f12ad2ab6340880a800b00144234a6b874a0e8c37d4a6183ae16f20c7c18f0201001600287b48c432af425b83fb8e2a0fea19fc251002a0952002caad000a02dc19f8297019a18841a988588c431f4c403814d054a1aba19fc0bb015602dc19f867b14c201c401b819101fe188453586010c0a17ec17b88691122225c419839d0632034c10c898111011886038869b011a162c2c68559095e146417b87d31066051c1ce897f02361af4310876094d71a6c12b8255037a0bdc41987d30dc20e7411081470f261af408d865b0c3e0d1a530c0bb15ad28ee15a86bc91ef00f4129455b8a2216221c5c5af0bc10cfe19f8acc8687156c2c4433f816e0f1419f8601068600dc170825707130744066433f878a0d4c19f80cc868702dc05580bb03260f141a182db0d5e033431581d1071219bc339833f1562170c37284b307f20fcc3b784950b190cfe19f86ae87131abc066862b0b7a0cfa1a1c3c5017602ac05b83cf06a60e241a1838b0d5e033437d81d104a2095c10c803d11ee1b84558833f867e201a47bc1d10c5619bc33f867d0b7a0cfc3fd8a3b0ffd0cfe10682a5029a1f3a066c31105ee0cfa002caad000a033453b88d4819b033446a488d8da21b5444648e791ce217246ac89d04eb1b3c444424d88de11b425d40cd819a19bc33884b90e2a09d4566817f0e5609323c4c8070eef190c448424d871605fc1e78999020205f4125824d0b161abc24a862b0ede16f43a9840084eb033433887150cfe2a7c13a8acc8e5700c40804275832626643bb86f90dfe1dac3c284950ad2162a066ca9f0e5605fc4cc80fb0202056c0ae80cd02b200c42c585890a3212543b7876d0dca1dcc34e8275068d188631086788ef71da436f86ed0ea21e24200472b959a064c395877785b20e241e7472b832604040188999134e2a7c37c86fb0dfe1d4438887770e2a1cac34e87728eef127c25180df070e2982395ca9f09721c543b9878b080114a620088f688eb11d425d40058cf61a6c5618005071a1afc35e8ac106aa2af446a82b90cb2195c29485670f021c5c3b9871509462b1238ac4b708e612e2294c49f11ee12dc23983fb8dd21dec29442b9957a1be437f87770f0a159c24f88f7096e11cc2944005800a29dc15c43838dc21caa002c0050573216414bc6d51111001633d8ac30d360a5c4cc80fb020200c45318005073e1af454782b90cae0d1c54f80a101be1c3438b8773023a1464477846d0b19001634d86eb0eb21bfc3888a9f000a037c24f855d099e19e435d85d70845001637d800509462adc25c867907f216a43b942978cf62a7c561869b0612061c569839f0d7e1af42c086590572195c15a84bb096e128c535811d0e321c6c38a86e90e7a0fec23b847507061b940e9829695a719ec561869b0dfe1c4437d8717030e2a7c569849f0946047456c80df01fa00c456b4ad9873a25fc5354ad794c62b5617b883295a72a7c25b86790a3216043b9861b0d752b4609c84b69517181c5454acf85a60942566c85915971b4444e4ac990421b444074ac78f02159a562c11d14d52b0e34d8ab5074203ea560c2e1031e0f3a0bec17d02ba03ea55fc35110392af62508503096d2aee3598ab98afa1b62556caad1039258624f84a312c2037a1d0c69b02ba0e8255bc6f90df61d4437084a3096e12e42398400956b05540ab86be955b02f418681e506b2))) (q (q (ReplayFast.packedGroup 6 0xedc48686c90cba15cc2344cb990d22d943e94cb78a8a19043544cb58cba243225fc67f0cfa225c303894f1102238429984be9967226c654c6d111ad061642c8369030a1d2c33f888119521a04419893d077b0ef4658c351108d32b629d86ac99531b3c44d418590b21fbc64c8185195232b2657c67d10ea31bc4474cad86a21a040c28877017a27144178cab85fe210a654c6810ce20d941a88aab0a1e30c44148ca785fe20f20c2c859030a1a041b4835118822f8617f884893b7102c2634185830a1fba337c3510fbd0c7e33e8896830b222418f818510b20c243378a2310d22f8405a88910a621f4c4ed85be830b1a04653885310c620b401e83010606003c209818513be1f32653c8590d0221a44198be106020c0c05a800f0fa6104c4ef4ca58c0a21a218fc7ef194613a433e831f0ef2223c26089c50a9202d43e8477989d22e8a18fc6810e96328c27484271222136c0658573194a288c18f8779110a079426085490f9a2a3605a830c863f2094260854508d2197418f85ee8ef3064c33780fb016a24c426187cf0ef22a32652c427097e181c2a28a5108d1328e33f888097132e244864ca182b603fa64fc219070a0c8a64ec50f098d289e3f58a270fb12e965d284da99371634281856899330c2464bcc551135325644c836910ad3106620883494db14dc5364133828a05342848132926f01a449b4c93923e216c1b987f897bb2f743ea83690f89324605e89a693b70fb44ef40ed940e0f540768322897f13a425f448b8052122c20b4185830a276a647c41d08793236233853317f5322e3c4889a99131b643584c87906a20a42a487c0990b1624237858a97f721e45fd87d499071bb43ae4c81835227c263fc0a901721bb263ec41f099d31ee032814a98f300a42624c7791660c7263ac13b026e16225dec1a907c108ae5de822a95a304dc5684c738b5607120e6c1cd047131c606584d498df079438f4c6d80821bcc3754c6b832a1bba634c221062d319e0ff89dc96c31b845358b6098cb132c2f04c6387e6170a630c1e504a5317e04f831c98bb033c18e4c5b8a6e11a262cc2cf0cd52d565aa89091321315e43980bd0f6531561b4881c98a706bc4274937926e0532628c71f0f69313e24f80d309a531363378318989727cc35f4c4981621b82623c4730ec1311604f88b29887151c0a64c4186d2209261fc2ab054e18ac0e885bc8a631fbc298881c987b1a3c4964c3b879e064c49087a698731fbc4488c378bee225a61ac8910c0621a2619c6ab090e1ab2049c03b13a501ae0a3814b012601aa529c39d14a530c605e84b6985f02ec57c4c2d815629c2615c3ad069d2cfe2a186ac8bbb2cfc2ee4c298826131250ec08d14392f3e1f98bce984f146c25d4c2580ca0aba611c6bf057e1aea610c191006e03fa60fc27b054d30760d6805f029928461f583e5058602545084c1b813e037a60cc1e303aa1b922a7c54f0331305e069842496eb07e45ba4c158d16088418e4c138d0e2d02553c219154d300e096814a97af04b428649478822251a328c03913a5028e05580a28c97192c2328650969719dc5a549478052251a5d9c67117ad2e063428c02809b0824026498380162e02002c23f000925ce4b9898292cf13c44b34a338c0e2eca4d5c2ef146517d62fa89aa91cf29bc403488d911a239a608c0cb02ee044a5d1c40909852b6e0698ada8ba308845d1447f81e2045a026c60d081a013423f85d097c70bcc5f14c0f8c860aba519c20114652cfe2ae8559167d25ce3068972981b18342e44c0b8c761aaa4c8c99107c5302624981950b19301e249858a980b124c22043f187e20fdc4554c038aba24b433a84ce98031a3c35d4bff87d60f8c1dc8bb497fb017c0a24bfb8a8e2fe629a846897ef130c260848108312c2e58584d2809b0134206845697eb2fd440f835910112fd61ae83610fe52fce34183950cb21af223fc47f09392fc617e88a697df0e745474bed8a1e1ab25f5c76b09292fa65da83e097cf141409042858c4a0a125f2c68714d61bec2b086be97c7014c1374be183262662224c5e9089217ba5efc4f7098d2f761ba836710b52f6e20f86850aba177433986ba97b319ec1c986be8e0b058c3824bd78cea27b428649ad8c862532245c48b13592f5606189ae974f2e9c18e4bd393921a925e8c1e501520c325e7c4b90cee16ea28ac5150ab21622584c5a916112f3619b8bcb85e60bac506807d1793039c19148e381c6238a5e3c0eb09d613825e2c137027616325e1c5150ab2161a48ac32f12292f0619780e7022d2efe159858d0b1202340af86ea977b1cb43754bbb8092003a5dcc1db0dc92ede0f285c2976b06740d6807c8913051c0a2848900d52ece4c08b2b1489286e0d48a1a97130edc1f283e3171225a25d8c17701f52ebe04380830b152eb658584ce9757107c26a48b3843e086c4594ba98a1e2e0a5d3c24301f92e960b880ee97471a2c5d0c0d306392e7e31681d711552e7607e8b9b815602ec3704b05960a03fa5ccc0a70dc92e5e1c98a52972b06a40894b938a261d8a5c8c5030ec12e3e0b880f0971b05dc0874b8b8a1e13025c4c1670d912e1e5bb85ba970b0e5c46d4b8387da13125c0c20100ca0abc5bfc2a70c4a0a225bec18711712dee24788da96f325c43fb40db813e036a5bbc6730d492dd6105800e96bf) (ReplayFast.packedGroup 6 0x22042ae8ab110ed05ce0b988888a9f020c2a74173913a05cc17f8d309a7b1f4420f87c69a5f127c2ae892d0cda1a5c34c86591a5e34ca69dc8131a730d9c3e44d37902a34d61b387ca9a670f3c6428ced05b2107c3b04d319a5a2a4c4234d2f830206546944d2d902a34ae1a8883e9a532dbc37f87150e22036a676c3cf190a162c1708a94952f2a5c40a4ad786ca1ff254bc3650ffd19be1cb855d135e2ac42c480db032a1c3c54b423b86ca201a0b9c09709d613c42158ad706020bfc27289271a4e05cc191823b00f615ec29b893282e715541c281730d7e15ec34d8537101a20f454c866e95af025c278842b02160c0c18082ff09ca249c693895915ae0512452cced1149349e6918d2586aa24344064d2390961efa690c4810d5d347e3df87c90f8e29f43e74d1b9a3634763f9836b0f7d346e1b283670f79346629b8146812f0bdc04b4d138fce2a4c3ef4d0184161ffa67fcd0106da33fa66dca931085331635e866d0d1e15744414bd58a3a2f5204bc8591112025c40e8bbb85fe243204bc0971039257e549891585fe2032338c55d046a1aec329895e830b05dc5dd810e812f0d440c28cc5012e24543388cf9193124562e9831301e612ac27d842f00aa182c6898915040224e204bc32f046a03ac1818cdb05fe0c04493800f0402012404b82669a23062c6034d0399de215222fc77d0f3614ac22f865a998b2164662888894d31a5c5344cc58ba60c4c0798cc5085e13c427b8d031042205468888129a2f15745b94d03998a227427b887706a213c421785d3062603cc17f883f143e340a68ac55d125a2e044c385870d2e1a64211846d1679344e1b287ff1a231574681c49f1562133c21187570eba1d643898d031a1f162464285110ee61a5c5928b2c9a07127c0c083c901b624b454f87150d2e1d8a662ccc51a0634365ee881f06de1efa685c3751135340e6628d031039342628e89a319e202bc06081d70dc9341e3758a9705b20f3a681c89d1a062b661b387c90f8e1eec27586050f962b64682c50f12652b662ae8c090b0e162424783cd03020f244968b810cda2dbc21a8ad89a070d9c3e387bb0c0a29f43e78cef06ca1ef2662ccc519d134064418a93109133fe3ff8a930fed33f6549881499f71b6446c4cc5998a21dc67cc6d911ad19be3378351186a20ec4218a7d87e6079453e4cf7923e207c1b687f299eb1f6c1b487f0924f249c40683530fe533ce008800e9513152c033814c94fb16fc6788a7d0b5216ac5444cf187e616dc4cf4cef8db223c2676c63b0db21aaa675c1810b1133166628ce985fe339e5a68b89103d331617f866f196b32d44088351107519be33787da996b1b6435686ab0a1e14dc3158b2919472384448416580ee05940878967804601623a5cc230ec21aea1dec14d005a152c20a423783b61b82076c67d112e1a044198ca30e9603b411b8235077a0edc195832301d61ed21dec96710b20ef43a54973846a25cc49c4237846e1fba4b3ccc5194603ac11b8cdb0fdd08de3408833198a32d43a583b7065a328c0758323046e08644b38ca5021e00bc12a82d307c133964dc880699c70bfc4204ce186ce1f4a66fcca71065337617f8b88920b01140d38110846f0cb445d82371209336e19782350645336620984c299af1c0c21f4bcd846a2f3266ac4810a99334e2098cd1841e173a667c02517ed29b60248ade922f080c48b455382260464074855294870a04521491b8f9e29b4401422d845a246a666c20900be00b2665c5550d9533260228118998f014403e4cc581da1ed204bc097021d25ce3048972997b012408a49b7843210744db492192421eb24afc5ef12be17a25d8c65d0bdd2e261848b8916020da441c4b899986216a59fc2ff10711b3e3678b3e921b32f4425c36706a21f0a0c2c2ff109503b60c2874b0cfa1a0465a80ed10620cac4ff889906ba24324ffc6d117110c7e28d889a81db0c7c0c2874b0cfe32d44ff8235076e0cac17f832301962e243688cbb017a32e40768bb107c132e665c888299870d444244cc1909e0da443c4cbf909e0d4441e4cb58d0232d44194cbd90720d6c3e24cb590b2329e1a888c28ce3213c1a88ca6863f19c418f4a8d8c76173a457c67d0cfe21fa338c681151a1a0441981850e9619c4651889b065608d41db83230da232d4364857309b222bc260467190b20da43388858995f15243e94c87912217fc4344949825a11a2486c2ff108919c63a58ca30d020d9c1b28351118612ac41a88230f82321c3fa86af0c8e18fc3388468910f0d4417f883e8ce315cc5eb44bf8a6e1ab20c2c7ef030a1d2c25f83b713fd12fe0c284bf0e961b4c49e8ca2897f2524454874b0d0219fc33e8185097e221c43d882d11160edc368890d0d9219742b98c3308d112fe4a484bf0ce2289e54887d29293222425f8949017a19c44e54949897e32f44a484ab195d252644d8cbd0e96061436884bf017a1a0433f8671138a21f441783b7121a1b2432e8573061a30c4513850f12921ac265ec74b030a226c368894d0d5a30cc31d8c5a997721e41ae883c99730d7441f44bf897e21da65bc4950b0d12fe25f8681151b1ebc41944bf8e9612fc546889a996702d44ce8868951b061465483090a622a343e944bf8e960614659889b0d0219fc33e8185196e12fc65c4cb78da232dc443887b105a)) (q (ReplayFast.packedGroup 6 0xb8437d4109809a0424264855d09f610bc2a887ed10ae21d4418839317b234544f6c6970d32146433683190cdf087c3b04551809a0ce433785508d6f19e435b85de8cdf01340848a1f009a03cc4f68393105219bc5bd8a479a0a20d250fc55d0fba1f941c989a893db03cc22549a98632345c2ed866c889715744968b810cea25fc2688d2f1051042602683390212112c42b887f106213c421582f909ca21142aa869b17b1112e026844b12be2134278885092bf257c278882b121a1f9a4afc8270fc624361c9897e8897013419c8109085e112c27d467187260e34411444b809a112c2a8c8250fc20884529845985f220e2225c42f08560134222844b05f213944f687de889725fc17c84e513da208a222c393071a08b617c882283e72fdc01584c2834f112c215404d809a227204bc40d041e2b7a026c2f7111221640268445012e069c22c8d47045a032c33841a7809a3434026890d088a025c11680cb034e015417f8a1e834f08b407380e3065e04640d3807d04620bfc67f81f305ce1544133422d865e08b2486c90d0889013602688588ce3157426886750ce1013604b8445009a116419788810aba19c433a84d1019608b222cc32f01d608b61818301197a003a026c81d19c211140268097045a33e422c488787da170a22cc45912be205222cc32f00aa221c2ae8a9305fe20f455880cb02290136222804d012e10ac4d4832f08b2206c40888150be6107c2ae8b8488b30cbc17f8d2b0aba2a4c552883b148e34c2026c445012e01345d5890d085a1164638c81906ce1f3a22cc0550c1a11642068938921b0cbc04b890c9757025c21589a91a6e0bfc66d8cfd1a6e1f445d5836718e1013622280971a7a013440c8351195508b6197890c809b0cbc02a8d450c1a08b4007890d085a01326a2c0e3022934f6222832f012e10ac4d48d2d10fa223c432855d1a6b17e4698c41f170934b636c8d298d5a1aac29b88e098e31f2469e8d16970b31c45c249ed8d3627b2222c889088a2162693cbaf04a9349640d83651009111617b84449a47341468fc49f04fe261a222c4450fb60d44689c2ff0fbd33f666c8938888b0bdc17f8445196b04d4692444585fe348c17f8d3105fe339c04b893105fe1114493ccbf1025111617f8d27012e03ac2228927135233342138cb4999b0d444224ca786ce207264acc951035212e3e3860519de347a294c125167d1116444885905fe111417b8ce6888b0bfc29484ab0ba6025c22282f7109633f264fc5a70bee22d2294c529193e0bfc17b85d3012e2034549890d1029327e29482ff197e0c242e98097062603cc4868d1301b634b2486c0eb193e333408a444581d61112425ccbf19f22432222c4e10856137c26084c30a0e11142bd816702211d4e046858a8a53329c42c40db9a2e1574558849f1a5e0e5c1ca866f078e146428880db175e34a442588da81b7144428c85fb083e157412b825503ca078c2ed86bb0d2e2a143b187130ea6036c2944ce98b1602341e74ca7994e0ca440e492785fe137c4068555124d156e2ac855a99bb0d444214ccd809624e264fc42b1351025e04b889c83e707cc4958266975720544088cdd1025025e04b8888809b1034666804c8d833514360409785ee025a5c2c4cf0cea19dc35f8c9f0bc1025e04b8858920301246a286c1021d212e32a8b2c82e70da4435409799d205cc04b884b019603ac48084fb19f22e142ae8d36970b1f445c28d3509aa0d9c69e4a1f9756287c2ae835110292eae5528d490d7e0e3441d8bab107d352633a869b09a220fa425c173120205cc4258d491a99353e27588149a9b15746a78d369a93212c2aa8097085613946a6484b812e225c0b98d491a9e2e1417f884a970b20443df8815083e17e40c68bdb0caa19645c085571a2232145c24d4f89d634ea6a4c1731a92353667c84fa9a97107c21e4d45809e35126a4c4eb05fe249c41e4d47902a0da4441418586ce06126a0c7bf06d21f520c2c36f103d05ce674818502e613c40658d43156222025c6cce1103905ce0b9818500aa13c41978d41071a0bfc50f89330a1e2e342c44d45834e043a67eccfd101935060c284f105fe35046a1c55d1101350635f87d78d36211a0c2c09702e61f5c25584fb01d610ac197830306020bfc2728555030a14746914d3f8d7a2fcc32a8a788fa3206c1b387d08faf12ac27d842b0fad2a9642289278d362a920c2c1850b111f5e075832f06060c0417f84e5001e249c4ac804900ca043c0a5819b0fad337620f8d168e431954541417385ee05cc3908cdd101d34e62c38ab51777022c3084b7b8a3619ba56cc3c90b1121765d782568e4333a40b9c173101e2eec0b9885310ba1f8404b88570bf603cc56c88510aba1c8442784f70a92213420f8bdb09aa155c26780930caa196433a84c5125a0fb40ad8b7b08711c86429885d0aba04d41898ab11a0a1c82671cb2d0bae19e2390c9af0b12161c58e80db01161c3c390819695b3214c3f0880f09d613c4427884d14fa215456c87f9114b229454c4b3f8336051256cc80f06b22cfa3ebc5370af505ce0b9881706a2338a0b9cd3f02e620841b387d682e705cc07580cb012e35040b980eb1a7e032c69c84ab09ee2b6269ccd370aba2ac469c4d3f9a7e22726a0c81b102a157426a8ab1083e204c27b88109a7f05cc07580cb19f2) (ReplayFast.packedGroup 6 0x36c275804d04821064433c7dd0fce1fc4281c55d10cd106620c85030e5a1fa2431c8a3125a2e04416c66d0d2e1a642db83188fd313ac440450389d620ac549822c88331064281872d872615745ec86750d2e1a644bf8b971146133c33685b7843e29a40ca8d328a0713ac6a344199882202a120ccf901b50426014841881b7036c42981090482222c1b6880106d22cbc40b424181b6214c026882d0fd221c41c981090a06205c18d824109e221ec06c8d2d149e22140f289c5018a3384170895d04ad140e18882fd05f20bec420800f06a6082c400424190a60134416887110c618141a88365108220041828307001e0044677888503ca0fcc63189c50b7e02c43398bd90b6e11e42818b0882e723ac39640db8fde013406d882502e60e7441c824110eb0be44074241809a20941ce883907460e94427813501e6090427888510aba1fb6382850f0a3624cc42d47058b122eec2c34241909e21343028a7d10aa090442d868f035e240c649862b060a0c1c007820f00ca0ab4157814d029609ec3824241909e21343028a7d1a5a21520b9c0db109e0134412810902e6090442684f110a22a3c22c42418c0a0c4417e82fb12fe003c108820b10aa33fc3fc40db809a09041c9867101b60be440540db809a0e4c4148395072e03cc3f6842f09e220ac2ae849f01b633f23f6c39310520da441a88270c0a29f4696882e84830424026817304821fb2433c68f17b1090612084f1085e03cc64a82fd06220be417d883f001e0d4c680424184821fb617e831105f20bec41e800f06a6082c3fe424190ce0c4417c897f11a2084410587ed0481219e18882f911a2208c108820b06a609020b9c04d01e605cc412880f109e25fc433842f09e2214468b84230eb21e5468748678632087c10c897f10ae0c6c427813509f62134264860510ce216c347851b120627a435e8b1d0c32194c54185ef0b1a1074049861090cf213c426860514fa215418c821b0636219c67787f890cf077418680b1018a1b84499870d10e905ce02688670ba605cc21784f1197e20a4437855d17b21a5c34c8319114633b410f8d25832a29a265fc4f1152d320e6418422952f10bc2e9804d01e632f440a882b1a8e0c6454b821f04362294692887c82e704d402680f302e620a44098cbf060a0c6c18c8cc1043634b443989c5013e032400889288b07302458e8703087a10e4122848f079e2dbc2c186be90eb143c58e80dc82e721d461a8605102234b40b94d2583ca271437980b1018a0b841e686e11166156c5f285610d2e33b2594c519133f14445844875992e013443a80f3133e204418d83191a5a21940f289c512661bcc05880c50a1e0b8458e88b2933f04d40798d2d1237246c40c895f9a0a1c2e1f98cf1133e12d40eb81e709461b9c38580c6923704d41b286d90d5630cc356862b1236143c59448759016209c1b483650c0a29f441a87f519de20ba433c04d01e6219c21784f112be325422588749a3311b425a4c95889632f24afc95f10fd219e026883310ce25fc43a48679412013441984fb0992219c68c897f1929219e4bf881b10ce29f44474d1981e625fc4338d2506360c6454c821f0436143c000cc09163a1bec3758b850e1e000406e41098212222268ac393063134361fc898716f711e42e14b2b825a34622f3c5ed0bce071c5954109809a0ce408485d316f620943f0884f1a1a13ec428842f1a2e108c3ac87951a1e0e7422c475381121d4a687c55d125a19b434b8319043e196a686c84f009a2094278884d0c0a0be417e82fb1072003c34d839d14a6263c55980110d7a086410d86530bde107404986ef11662f9458b8b850c362a1267fc3f303c22c8467885bf0a3214443398c4d0cde1af25bdcb7b0fdd336e54184388e5b0fcc2e18cf10b7e11e428886730b5216ac62687630d7a0af4396822896f704242e9804d16f613242ae84fb085e336c1c98397072a20a424f8cfd9a2e108c5408757032a343a66dcb7b099213ec66d810899c30c6418d80d711652a9655284b699b7174c2178877197b345c49684230d2e1a6468a87570a321dca5bdc04d06721114084804d06720c3c17d82fd05f20434085804d197a336c437883d001e13c41a98b7b0ff9336e17c85d319b620ac27d883f06321a6c10c86bd0ca6112266dc30f05f2043408584f10fda09044688b7b97560ef603283bc8fdb0d4c16d83cf032a060461a88231076210c18c81e10aa2087c5344241986a2b7c3fd87f50fee0c645bd869b048609045ec87ed088132f618782fb05fa0434085804d197a181c4c4800e997b0bec17e82f9197a20f400783530ffa33bc5d54cbd85f60bf417c8cbd19de2eac4684cbd997a335641d83530ff532f63028cd505b60d4c1b683cf1046003c4248181032a0c6457380111266087c2878cbc99ab1fd400787f7063200441ab898f1566086c40489330a1e302465ecb850df529a65ec8a690cd932ae1fe85be8de718041e7825104ae06040ca821f0dd61bcc020801315f131161f98439087a160c2bf83cf049633c25d5c065029a0514016850919a92e1637084a30636027c25b4b7b986a200c3fd8adf0aa216fc3398bd895bf200c1f987fa954b162418c831b03020654622483191360d5c1b687f68fdb160c1e745518ac215641f985bf19e219cc2d485190b021af43b983cf162a)))) (q (q (ReplayFast.packedGroup 6 0x1cb44ac8b3f0af5212e1b68942908b20241ab87f68f830e4c40f87c113d120b648e8b4c900320d43f3c80b06ae08b23eec097019202bc3ee83550fc720742dbc2f9108d160e468881c830b336446840c9809a03243f1886718820e4c4868369110615745ec831b0cea1a5c34c80d9172e133c2db8cc4819301341848097015e1f8c67a84c9061231042c18369030a0c2425580f3112607941868ce7060e0c146098b97001e027c10d80110191160e48684c10986143c1f6840906d20e4c435860518262e5c10f85828fc70d9c04b80af0fbb24c43e94791893e128c06e470b816229c2113c679172e089c5b744dd8632345c4db866c83172a6429b854b00ca083c4c28468824308842fd85e3117e107426e40818a3a030c43d84b70e321bac251818b02421634040813c812f025c42c46f38442292235ac4b3161216fa122c22114a5025e0268097031a09143ee87e5072614741e788d30b1a0dac2bfc561088615461588318888702341e6c0750e720b8a122c097048221dc057809701b60e4c0c680f30a3a06241e788d30b1a0b642aa85610aba1bbc48687710e06110c1e6888f048a138c43e42458a3a06340c488d30b1a0f3c16c86ef0ee21c0c1e68865186a09121e6c601188a0f32221c09711a615741b5844319de1ffa221c0af012e036c1c987c111a50f3624a83f908e22c9a04bc7d301b60e4c0268097079a1f943f3855d143e219c6918cbc879b025c06d8393009a03cc1e6844310de30f443c44439a860e4c4f4897f11062b8c38543cd812e0f34221886f15260be441e4443812e0f3406d804d072603cc35a87910aba243443e887f0c02154417c82fd05f60c6441f857f001e086434d835310c2012c35e87ff0ca601942f785e9088600b22a8c6010aba15841c981d10aa21bcc17082d905b60c6c37f87ff0e220bec10580dd0faf0274007479187261afc4bf866d0ce619d434b86990632087c385887d0c02112c3c88aa48e1719b435f86990d2e32543c88d1e8d6b03cc3e1855d121a21fc17c883f0e160d4c43088410ffd025e04b87ee8bbb1a5c35a85dc8f870e4c35f866d0cea1a5c34c831912660af428785870b1212d4236884b0ed1112e0f38caa812f21dc1e680db072602bc04b82f908961f062aa872d93ea0c6a020c255067e0102385c561121a0e4c30282448cdf22641ab884488970e4c4f48b4317b1025e06d890d079a0e4c057809708960be438585550e5a138e33784e28e5b243442289f512a91c2e1c98bd90d360c6c3e188448cdf032c18d444b8cde0be441d844b13e62552337cc3501e6132448682f9089615fe2b08393048b091418c444b8fae2f6204bc04d121a112c54582f9108a0d4c402809711a1112e26480f319de0be466a890d0726181422585611a2a091610f821b000216042bf83cf05c2091466b400180020c6a225c3931a0a19ba1e6c0db0726013439683cd0fca1f9c2ae8a1f197a2f6434b86990632347c33682bd0f210f3639680db009a0ce405780f308960f346a3855d156230443e0444b872621bc2ae88a3170224b4225882c879b036c1c9872d009a03cc3f18d2d186a0f34400881510321c2c2ae892d089627b240bc2bd063120061c9897f063229f410f887d0aba228c69287c08fc70e4c02680f3085e2a5c64a890d10fd1e4628c87608e5b325c3f780db009a0ce41c980af121a1cb43c887cd86361f0e06589108f23206c6668c13060e0c14065800f00960452396c0db1a5a1cb41c980f31026249c4398c1306320c1c4e2821b013e03241828cf28e5b036c69680f30e5a0f361c9881110ca0c640f289c50de602c406282e1079a22cc2b087c28e5b30d4079891a812f012c04b46398f2218e206dc04d106502be06d80af0e5a214c3e687e306de222a3f1c85306d633ec40047e1857a29a2396c0af09d613dc06d804d0e5a20943f087c510a221343f1839d107221d42ae837510b60dc463a87f9138a340a3f1c55d1a2226ec496866d0cde036418c82bd0f7714845b7472d815e13dc27580db009a1cb43dd87dd0fce1f8c2ae8393031a2f6418c88a3079e344464282b116dd1eee02680af09d6036c39687bb031a22043e0c55d07262f6433a86970d32133c699866c8f770634415855d0b1222e4523472d8f821eec39687ca815f02bc06d88170f9906261708189079d21063038918902f214c1b3881705f20d5442040af815e216243dc0c3061a12dc2518c188cdf1afc4bf866d0b0e1a5c34c8319091e19ba057c0db015e1eec1b387db06aa21c617c87de9097060463540af81b602bc3e7c7d304830dbc44d40af81b609041c9804d01e602bc264855d09f610bc64a87c9031a1f0e1c98bd90d2e1a6467640af81b602bc440441993fa1af2057c4f104820e4c3e1818d079e0b8416c841910be1474469858d0ac21bbc3b88495049a030405788b30631106612083930f8606341e782db100e18141208393083233bc0c683cf05c20d5417c883d1086234c68485611a0d1f0e278841901e61f0c3de87c70c0a1f241848cef12be1f3a3e1c35305f21f0a20cc241072601340798419099213ec2178c951a75106669b84f1103a346c1b3884a8483013441487c1031a147446985610aba20ac27888270c0a30246838d09105e0dac0268cef0fe9036e06d88530482222c1b4881705f20d5c42040db90b2) (q (ReplayFast.packedGroup 6 0x43427d842f05ce200428142e785ce220c1b687fe821b13c426e810d08871f740c6c23f01e6207c28d818c821b0cd4085810d103e1efc221882c89bb33dc259831119ee08140fa820703a208fc1c984dd06da24a442244dd90d6219c44944b3866a33da222c3091a82247c226891d0092019410084450612350448f844d08862472226c3691985110e1008baa877b209441a868f05c60da4405831103fe081c3fa882f0c66240a171c33506d2202a000c00110ed0b7e096853718f5065618d866f01b206545cb8b810cda176c3f0419b82ee066c1e7807d05a6307a000c00110b1089e2ff8cf08003000420c8096831b0e4c135822303de089c1b5818c8003000440e418d872607bc1118319044e0634039c3cf00e61632135c39305be0c62113c31904d60c6a111c56119d505ce1e7858d056a110a039c2b1088501be03780dd04462902000c0db0726000404b80f318262e5c065807306ca0b7c69587ff1a6e0c1418385c102e6003c1138049040201942878111130a052c0bb812d079e11a416989b085bf0e4c2ae866f05ce228c68b866d032a107c3f040738992036c04b80f300e617040b98d05044f0e4c5cb8c130e162c7406e806f0e22088c37f81ef832a0f3c046858c82e70314394830c80e7132406d8c1301960e4c5cb83670002025c11f80f300e610bc0b983651006244440285f30b4e08940c0806f0162128c06a8715044e19e40ca85dd19d106060628b4682e713245cb8219182626041b287bd100a34a411289330d4e143c385806f181a03144cd407387262e5c60981ef06ca200c56f87fb0bfe01cc0b981ed030107be1b288528003025c0f780010832204a000c85905be036c0f78097000213ec21782e710022052000c2df012e200406d839305be0a2c0f78097047e00043df818d0a3a234c1e7857f0b19000627881ef1022132406d839305be025c11f80f319de20641f9817303a20004406891d00920ef408282e2800317fc1f983930d36294c5598bd90d7a06f415e895b00022a0c542844112ba1bba16fc0db03de025c16f84fb085e0b9c20c881485cf0e4c2ae89a919790b7e06d81ef09e2025c16f84c9072608fc0798b4105ce106619a840797e20c42173c7f3102220641f9817303b207ac03784a3013e12e216fc09705be3474103833506210b7e26480f3026a2d046828393163a0b7c135831885bf065460483cf05be1fea135c26b096e19d43c886bd0e220af437f426b813e037438687110e0e1bfc06382bd003610620f7c0db012e12cc0f7884f06a220f46098b9706ce032c10c87c9060a0c1c0078049040201940c5802d130a0b8c278826b080e19bc234817716550b8e100804900ca00b417183bc83df12cc06d809701e607bc17384fb10a201542ae8bd51a2e255c3e284dd01b20e741d187051072143c1828307001e08040328c7b005a2614096840708d10b9e1458097047e03cc26484f1109a0b9c0e88cef10aa0fcc4d281db03da1f14039800700de1cbc18d8955063a0e8c41c8229060a0c1c2fa800f0c56019420ac8f3055d01ce0588b2280df1bb437386e10e220374039806f163a2f9434b8a8485cf0c3406280b119de21542ff83f319e22ca42df41ef812e07bc27d842f01b60e4c25980f3172e0864173844d061a1ca420a444d972e08641c9842f018a1056135866f197a228c0ca896284d701541848d371a560c14183800f040201940168985089a101c135846902162caa173c5c10aba1f0a171c10b0d82105417389b083df13c426480db0966025c079836718262e5c06582190b820b8c39481ef06a218ba0f7c1d1172e304c1458309047e03cc0f7809d0162128c25c83ed07e631c466e830514da003a394c01103da247466e41ef837a060400385ff0e5207ba171cb970432304c065836709e213241a8830d018a02c4171862f8f8e20ec1828307001e012410083bd0216254c36042e3851608fc0798c8703030e4c317807300de15840c08b1d17b20f3c34b82e30e762a12317c0dd0e1a1c4438786e10eb6088c11284250dd625744e945c1972e304c1c9828b0c8617040de830b1912143c3858b1d0976037400e8b850e1917065cb8c13072608fc18680c5016232242878b1d01ba1c343888c4904461bfc0ca83cf08861632259c4b315ae213a259c0db012e03cc403836510ca13ec428842f0aba2f5468b895701b2035c3f6885503d20c3406284dd07461c1428c851109662c2447585c1084618bc59e44dd8aba0c6433684dd0bb625123f6c55d12ae03645ea8d170c1a13741d187ec89bb157418c866d09ba176c42b486589e22134432885503d217fc1f9830d18c616fc67880c5016218d44cf486787e605ca432c3711a5a1f12431c609112d214e3fc83671a5a1ef20b9c5ff02e5200619a87dd83fe0c42222c10502161b041738c1e812f025c44441858bfa107c5d640c998960c6a04bc859009a032404b87dd10ce1114281890d10020e4c0c2480191060d5c3e6c2f9107d140e40f85031029111641a882b1016111461e472d831a19be2ae839317b219d434b86990632228c267866d0b160af42ed82418cb61d843cd84910ddd06162ae8862815f00ac007409781921f7404b87f10fb60d5c43840978fba025c06480af009a200412087c10fa60614486839305f2212c33787cd17ee2114260853500ca) (ReplayFast.packedGroup 6 0xf3c2ad828f0afe02dc05580bb062209340ca8519095e17d435e82b5051a0e0452986790bb2186c3b04195832a16c42c6457f83260f3c080895d0afe147428c85f50d7e1584317457f939206521c4c6b3078a037c000823f071101ce1e286b300e511c600e84ba849b20d419387f083ff07fc62a42238052105a0ffc51b0d1e07fc0c9822306da065428d868f03261afc50586bd16ae07bc2c6861905b211c453c4223878a1acc00080df03a201341c6822305f21f7c193867084470f1411f80cc83ff1acc1e280010445037e35983c50956037a0e1c0bb0e5505ce126849481bf000403780df103a15fc0b986c105f219c41938b3082e705cc1b6889a82e708fc3da81930bbe064c11f880902e607fc28e85190a22170435e86bf079e15843178085020202ec05584af06220a341938381106a294c33c81c3139a186c584878c8aff01bc40e843b0afd1b061c982f7106919be01e860504ad191e31686a48bbb18c4352457f800201bc06f881d0afe17741b687f105b62d5a2eec1930c8e177428e836f02e5191e3f885df8d1e146c0ca45dd96ae0b8416c85df0bba18e61ab88468bbb170435f85610dfe1d0c0b983810a3217722efc34116ae0b6417085c10d7e158437f87430702146c35f86bd16ae0b6417081931206186453c84710b19170634781730a3217d22bfc7b704470d5c17c87aa832b088c0ca444d8a9611321fdc3fb1391037e06f888889bb0ac41e640df81be137421dc38d0b6d0b5e21d84410bf2109206fc0df00e61a7c03782d702e60dac3e942d78a3a1f4a0b9c1930ab605cc111858d03de02dc477824d020210dc2ef40df80e601bc36c8bed03260f3c09a869f0b1216342aa817305b60d4c16b80df108e2a0c11385030c2e231c3554173832616242ae858d044607bc2ad83cf0b621af40b982b51a0e1d6438785c1007a1814541861b0afd170637d85df08ba11b412084210b8116c633a8d190be90a363a087430dca1ba42d8867881bf07bc0c983cf0b1215742c682230ab630b42ef845d08da093425a80bb0cea19dc35e82b502e61bac12088c1051a1c3c37280ff038a089406f462f8bea28ec1e645f58d361a5c34c83810e8e1da22efc4950eda1dac3b986f90d2e195a2eec6bd0326158437f871b0ab629e469f861b162e2b122e0c5fb097612d45cd8677138115fe58b810101fe094c06f80bb14b9140e29b8bd689bb01bc40e44b38dde29e43b88cb685770aec2ef444d8c821aba037c06f10b1010e25d858d0202021c1268437092a010c37a8770888b2ebc07f44438c7e0a04154441587f212ea135c54b0337191c357418b860a062c494406f80de33040378309000224841b48b89017a222c0c989a702021c7c00a826b07260c6461d895d03350ef600a80bd03ca00dc01e81d5156d09ae1b482ff106906560b986bc80df01bc444418d82022db41e7406f80020d9c0c6806f0f4634140ca419b837a0ac44e3419586121f2464880cb017a064c4e882230e3e30c42c68589135e12ec00a8675010e10dc2aa8d370f8e23044a58bf30fa101be682806e80e700043da406f831a0d940008223032a0e4c5cb8c1303de01cc0c987b10e1609ac696806e80e7088c039406f8f660604037419586a2211c000822305fe1ea4414819313a2324438f8c311a5a00544b081db105d06361b38001031a1e8c3e4819313a200dc6828193044630b40ca418d8002066c682818c832b1c7c60c8d06831b088c1b2818d07262e5c60981ef043e1bac0ca88a5077a271404f88b3017203143d843bd8f66315c4398c2d18320c320cac7a50ffa30b460c871e831b0d940c688a5032a1ea4637882883370c4c682819a85c71a642ac86be83eb11cc5bd419b83361a642ac8ad90d7d066e0008365031a088c452819503ca18040cd82e30b7e170c33b8471096a07d2171c3f908da07d63d881930b19066e00083650d3e066c499854b0a6e18e430b8468833718040f2830d0b8616f400d8b0917a202c43d841958f6621cc38f8c911862078c0ea8960831b1e943fe871f03c607546488c31044625820b3c00f04220c4206dc03b1165000644e80011111025e2ff895a8003216404b84190001013617c8b308003036c0268001031a066a000c04d0002036c0ca81670f82202a0b3c001009a036c0ca8097106612ac1b4836717ba324c5c48305060e003c02480651826032c08884df12b2059c646814a832b13ac0ca819b8a06202a0cac4eb031b31041b4818d1105036e0008097032a036c0cd416782ce15ea0cdc19b066a0c440ff82f91262295a0cdccf90f7e0dac67d87f2832b065400084eb009a20cc3968880832b1f4c67c8000821b1e7c23440db81b600041b38365126233ec3de40db81b600042758309021a06362ae83930329043667c8d368003025c000810d109e21e41b4836d102620043fe410d8002025c0268859021a0b8c0c6826b1a8e220c19a831106da07fc3ff418d85c607d40cd818d066a110a0cdc39317ba1134609891d019601240328201120a066c5d541f589ba33dc2598055062204540fa820501ca003a171c825106a0da440582e3062207fc1b687f4821b043442c83bd06ce0dbc400881e877b0dbc1b58808821b04341de88ed080e203a1dec85b0d1e1f145c4890319260dcc3158305060e003c173c06504021052086c3bd088a))) (q (q (ReplayFast.packedGroup 6 0x636361884680df01bc55f819f108d01be17b818d0d9e15940c686cf026a067c1c6883311121a041e7884706a62b4c4de831b0632033c158806f079a070c52e434b908e08ee1a98806833f0bfc0cf82f91719067e0cf819311121b3c0c6419f85f20e341e7823b051620cc40e85d913a2242c0cf80d112ba137211dc2f9047620720c6c18d0f9d0cee28c85110d6901be0c9838d079e01bc0f7895d0ea6146428881010ad202ec3c187810dca1c5c3b981c1023a1a741a3418d831a18e444d418d85fe0354184818d19ea0f14620819f817a03b40cf81e30619067e1c68ac115c9063606a8369033e222c0c982ff017a0c241c683c501e6310419d890b061a08640e8818c833f0bfc06a83c5192602f41a583c1077e0c340e8819e869703541e28c4119260da41c6891d00ca17644de80cb0e76220a0cfc07d033e0bbc1a5466396ee16f22bfc57309bd159e5cd8aae877b198c44b43918bfe2f3a1c6c45107920e3405e839106a203ec06983bc872315fc1c28391127e22021c8c3910acb064c444439191020e341a88391077b11bc42343918ace0e341a8836506ce15fc05e838f07220c344e883bd002a1f4c4238565100e010c537850f0d5d159e1c285670afd1cee49e856f09be16542cc814c871b207417b82f907191c8e36788888d870d543e9467191660942310c0b70fa5167613584688943128425b4567927e22222b2c5730a05105628c84148a9f05b42858578895f0da425744f9948a225a1c6c38d108d1146037889c871b0e1c41942238cfe2dca0c7c50b11bd05f613c8c7280df01bc2288355108d01be3e98451044619ec037857f0a86211c1c683530d361af4403817d015602ec0c7811b05ee20cc18c8347057a187c0e08a64831f0bec63d8a6682fb19ec037822308a215fc423869b071a1afc35e869f0afa05f417b883314a60af40c7445185f2088a223c2bd0d790ae6360886a831f063c15c42438e462c242df8b9f0b75088e6538447048619ec037857d0afe1a7c40e80bd06ca22443e9880707f6150c1118a6f025a11441c9846f85fe20ca111c2230fa5114605e86bf17661e2c310444799622072121c2430afd0e8635e86bf057a0ae2121c5b50cf601bc121881d031219ec03785b5048620743e9854315560e061a985b684870d9c1b287d30f12088e2a186ae83130d542db418589be220206fc4850445001e5af85ca800321dc44887470e7600043da80070afe06140c487ef0fa6201c0d5854301be20741a8878f108d06261b283530fc5061639d8747000e0d9c33880d585f22072038c81b084e2052003c67b000215f4300857f0d3e03544198189000e1af433686730d2e1a6434d831b0632112c10d8071070207944e285bf016222b2038c15d0e821cf4372870101ae159a003c67b000218042bf80d50afa20cc0c4890d0d3e001c33986970d321a6c18c821f0ec2196c1fc87930b7e1cfc0f28380800f19ec3008833121a01c40f28b97138a060458a821b0162285c003824280e319ec35f85550ca600042be80d50f6a15fc419890d0d3e01c444b8869030a1f4c27c84c90356150c2ce8d15028e0864526892f088e11442f540718cf618040c48ae3121a0fcc038895b0cb61e543c9879b0eb21cfc21283810d8625541d086ee8313180433d81e105b609441e78257043e054c2a740d580021ed433d86010afa0624419890d01aa1af433686730d320c6c18c844b02ba087c37f878509c6159a06ac46f0cf618040c486730d2e0c6c18c844b043e086c32d879b0f321bbc06a800688df19ec3b886bf0aaa11bc0c2c89710d2220427c818488df19ec35f8189093e159456883cf05b201d4121c7990f16196a038c67b0c020fcc35e895b0d7e243403889871a1a11e423785bb0882090c62647238a2e2bca038c5630aca1ba458887610e4601c41e747718cf618040c483f30ee20b643c6867315460c623c6c67b0c021af435f895b0cb61e6c377815d06351dc61e78137027212ea3a3c0010afe1ed417b881d194e1f4c0d5854306a20d94423878f100d1cee1c98833071a230a000c67b0d660f14000806f0f611cb63b98ac70e951cae0e8844283f307e44034729990a2fac2c5471b8152028407d434b80c60d2c525470d82121312039c68700e51c1e34d8c4b12a91bd608484c6887b129426843f787ee10f206dc03501b51bce01281188dcf18c42dd40df866a0bf406f831082a7054c18d467186aa0dac33887ab0fbe20043fb468b82b20c6a304c609122d048634581208db3031462446c18bfe318a2fbc68b0bed17d630585f48ce30f1465a40c981da0322271c68d19c10fee34783fa830b1a1c271416f8d1206120b2c16f02c918be11f8ae88bef17dc379461b8d0a345a2fac4f1139d177e076831c83ff1a240ff45dd89ee2d9a2ecc0ed063517062da8c8a858f0ccc1884109890a04220e6c2c7039916c606589f88aff15fc44d43fb8d2e1a6433a83fa8aff0da444d84af903a10ee1ab85b6871314942ee434b8696051215ac03d04a90a360258118849b2dd44034199809e0462038c071033107fe24f8c7c832b0c0400740df914e2dd43ec406f80de2222039ca53154e1af2037c3c50d6612ac037881d0d660f14255806f01be07fc21d8073071209340c982b5016e0a346828194856b15fc146c193051e0f3a126c19303a2) (ReplayFast.packedGroup 6 0x4bc209802b0052192c1538797115104be315889b113a1a3c262850f0d49017e1198859113a04bc02f834f059213143cf850908d1017e17c881d1212342c3e9805f183a0d4c2438468825f002445886ad05fe20cc097838507a624241d783d7183a0be43e9881d046e1ed4022877e846f01fc33d801106e2242c5728807043226ac3f7412f869e22c4262879f082600ac01484690c9a04bc4dc82a68467227442c823305fe1894458879d0c4a22c423482370fa631e41a942378c4a22c441986ad0daa0a5c008862b0f9e1314448864d07da00a4205827b053a0be44348c87093620745db85bb0fde19cc2d584470f6a02d411b44479176280448489f0846f1a1c0c380fb0202033c01c8237138e111c48542338c4a08cc241848717f1120e31282c909890bbe1b9881c8593104c241864884671f4c68580d4821b216442382ff0ae60b24368889b021a0be440e88a90c4a1e7c234864f053e0d4a0c7c37510390436368889b0da60ec417c834f103a063c3668623115204b4086418f860e0c1400782f9103a0ec41a7889b0c56142c0b6854f031e1e7c234825f098a130c287814309d208cc43485f916ee0dcc40389b90c7a30fc448425f882600ac012864b13720bba119c307031e05b418283b109d213ac26b88a5110a20dc42a825f04662fa242ac33d0c2a0f842098141098920de50382c104710b262b9885907620724164834f0d92142c08642c990b20d341d881c905f21b1c41b8305103a1ab4164889b053e1f444544837890e2544234457381aa21dc42c862b0ae61f4c1838855113606bc48b8305001e01943e88125137220dc444851b120628bc33a81a918621ed241bc1b1106d245e44d890586e6201a42ac3b10da207243568831890e316a2b9c859076204d4061837506e2226c40387890da215cc44089c50fde27845f689048ae71b441d88855106215cc537491186e6226a482c3370f6a02dc4d748f983c21b02476c0eb065a044a46fcad510390e2e210838a8adb15b444448dd824a05044dc834d126d235e2b08ab50b11234e27484da8cd72e9427045d38ba619aa44bc995112d01ce03988968c13182444b41a78ba6069a2f3c5e7112d21064208896918f2f3444b48af8ba622ba460c973112d22f65218896914b2ec444b45f58bea225a450c5d3186d22662e98c389127252c44b44498892225a447ca33112d222e5758896910b294444b487f9516225a43ec5d3141121ee4b6889690eb25f444b48739222225a119c233112d08be1178896884f109c44b465d8cba225a32fc65f112d08d611a88968bcb179444b460b8c16225a303c607112d199e2e986668bdf17bc44b45eb8bd6225a2f4c5e9112d17b62f688968ccb174c332486f8ba62282216c5d3085908f62e9823c8c1f174c307442b8ba610aa309c5d30c25219e1f383e505da0cf2432c51709410b5e1f782d690af0944042825290ab1b4447c4853807a28aa32bc03d0cde25e432b8252888b0644222484d81722d1a422c1910b1920e636886ac8f7f0cdc3df83e505e62422418c6c70d920c14164834f060e063a404c05501d6202448388ba905b0cb41f082d31372039c08789bf064519ae3148c590cd60d3c03d8976887f020c21f482583520cdc02a881b89e20462082c8bb020a241a0b4c169140d09be02a833704dd08de186823714d520660cf876282f714740bd480989e22812402c3eb07ca0bc44844803866e1efa3ffc53311cd1fe65da877104f604fc155479b89d613023a8c3ed15191a4e34985130d491c0634d88dc8dbf196c3cd85590ac209043b0851f0b1a0644377417981a205e407d465785621c0a23fc077012a11fa00bc51d0d0202dc08080fb11de2a7c4e485890fea10dc04380d1002e11b420087510e021be436f85690746195a3fbcc2f04ae094401b821b16c109ce2d5821b04e607120bdc17b0b111fd628e89b48fe70fac1f283b5140d1fb6065898a8fc326e403e806316fe22f23ecc39d0d0e1a3c529821b068e1af430f87d88fbb086c3eccb1b04ed1f463b881488f9f2a745a947c1842e11a233fc4930b0d0a5614982950cdd02360c880370b1a023412b45118b862ea4505416f8c0a19fc110841f02de14442ab85e30abe16bc2d68c4d063a0afc06b87c0890b2e243c78c92822b0154275832f01d6045220dc029090a106a3e3c0ed0d3619e23e1c0e509c11f0604988db0df6123c3708035087d1efe1f583e3036624221f8c4a7094a2cdc1f886e68d4304b4350814a81bb0c7418c815b01b91ef634d8afe8f6702d456d44d381a6127c269874f063a26f410d8221043e057c5408423006e2e743ab47a595a631da348c0bb14b50ad62fe82b485cf0a2c17346478d22191a3c6c55d09a91e06140879705551dc65da827b18551d1e56688d68e7b118c233864c81c303840874563893e1cec2b1876311561d6406b842309a51cee24f8ab1099e035c64146cf89a2133c06c8a808d871aec33682b316dd1ad61f985ff134202c4062833b19e118e61c3897e85b70b6c3f745659062216c3fc83611071146627584c282bb05742ec45118cfe107c2fc85e089bb079412b445182aa32821e6c3ed161d0f061b68806877f0e1c4de438d81a6220a1a9c53518050bbe032802d128e0a0415341ed8c7a172a0e1c07905de260a0cfc1ed177101be228819f00de)) (q (ReplayFast.packedGroup 6 0x29ac37c80750ece1dac3cc801f063a094c12880d7006a2a042fe81c596e6155c33a8b2d0cb611742e984950d6d00d62ae80750f3200d43708257099e19d433b8b2d038a187c32d42578aba132c21a85870b1618445e1852116de1dcc59286c2803f000c1d183a50aba1a0402d80750f3202cc06c869f062a2ac426884d50cea129c2528b2d1502196c22e801e80b71574498885c803f000c1d183a50726157406d8257126229ac37c88b30ece1cdc17285d300b631d400f84310d6f161c09c858a8ba7184429585888167036434f800307460e941ce83930aba1a0406984d109aa111418e84a714d62a0439f85d31166262c45680b306f9174e2ae80d30d02135420e8003063a086406c84d10cea2cb432985eb07460e9422280750f321cbc33b8229845206f42f8865b0c3216f444888630fdd03662ae868101b2034c26884d5063a19d42ed8b2c81b3000c34080d9044217ec120847388e60c72120c55d0cee0904267447398ca1ada06cc0d900060e741c9855d156207fc06587e317aa21643f787b510d21f4c19b80550352043a120c6730bae2cb206cc003073a0e4c01f8847060e1acc43b80090d5e232445887d30ba60a041b88806807f000c1ce87e2800726f42ae8681137624b433680d901ae19d434c86970ca60c642678219057a10742ed85eb048217c42c387950df201d42fe8b6f0de21cbc239844101b600fc00182288f2b1574340892d0d3219b434b89bb01b20c6415e8675099e176c12085870432194c20e85eb0be21e545d7893e9287022c2c347958aba24b433686750d2e133c21187590f2924fe6238440927b095402f82e49267157469389318aba1d4a497c2e1166522b60f180b906190e2e06980d10dd6271c3ac838a856f0c6c18c80cf04361b8213cc647089618c4230876311561cd4456821b04f20adc18c48ad8dca2c240eb821b0389112e3238a610d4a19cc2dd844b1159249e45d811880c30bc403082ae924305043b8491f83ce29ca335c2fd0cd51e766308a3d06391c6619884068a0b1e74331411d8d3629943728afd0e3214141ad811c92370ccc0b3c2fb05fa059a48cc68f0cf60c6435e89e9043e2e42354c53f0d511b3e2ae86ce8917222c24585ce922f109c30a48d3884e283a0dcc67b13d106960d281b900f92296240854c9143088401e8273056a29640ef82d505ba271a444c1b107cd22162b786c88f2b1e5432d48738a5e14fc2344855881214f45ef48538666044a41bc3330232333c26148198a1615ea3adc75b0f090246048826690130fb410b47f394a625545f7821b14711f461ac88068f8701ec52a47bd81d2043a3cfc49908a91e760e883108f2f12640dc85a288a7109c27684528f1b23a4089478789e62e8a3b2c607129d166e21388d28133167c04c859a8e7715bc36247078a761ab22d2c8fb11d2169200bc187002d1c06346873a8db71a1c38346cf8d0634d22fec68d0d9d05561e28a2e82a705540a942738bfa214a0ecc1d904e51a2e343868a875f0cdc1d746898d1231f236ac54915311a16342878c83330cdc0cc42c989e20b22369c6870f79193e34387008c970cb4404464986561fca2bec4f713b513ee2be84fa89ff15f427f41bb8afa06ea2a6c57d0a9913f62be84fc8c6f15f436d449d8afa127224dc57d093515ee2be857a8af315f42bc45778afa15da2d1c5a31111167e2cf88888b37166c44445a58b4a22220dac1b5111106e60dc88888347068c44441a5834a22222b5c56b111114be29788888a5b14b444445938b262222273c4e7111116662cc888889df13bc44444ed89da22222cbc5971111126624c88888b23164444445718ae222222b7c56f1111163e2c788888a7314e444445418a82222229fc53f1111125e24b88888a7b14f444441ab835622222a1c543111116562ca888889eb13d4444453b8a7622220d8c1b1111113ce27988888b5701ec03b87868b43109c2f6454f977e147c5c944838c7e22f2039c39d00e5111e61183a68817206431b43d791d625e42198a7e87ab104c26285cf0a1e28a21e9c797054d0a6614c8796875f22ec1188993120d0eb6140863d055906ce3b28255006e1baa0ccc1b303310e0e27b8ba286a71e5c4dc829b024a1f42164c4270f850a76274887284c322ec08b425f94a6255411480cf0705045608a842b178d08de19b83d51792281a119c3c511e62ffa098c35d060a211a097c3090b6a14c438f83090b6a14c418687ef11420c242da8531025e169c543412f818a1fbc45083090b6a14c4042c22101da0c744bf815b12f63184159808518d901b620e8427189e220202fc253051e0952005c5a111110026423810d123a22743158859046601b41a782f9075e2074004889b06ea1f4c505825f0a1e1312004c05f046601b417c881d10b20d3c1d78909075a0e1417f846704ca15f42bd84671946239c0f4863b0c46002c004862b12ca04bc3da88bb008a17743bf8337047218542f4412f8c5620cc2338ca311ce07a44b2800901e626f40778881112608dc1f6837113be1f4a036c8590466017c2338465001204bc31f829d13be04c403d807702c601b40b5826084cb222414b8cac84c3131416486a707ce0bd4130826500590b261a484c50d4e0f9214ec467025e239c651862b07da102c17c881d03d208de43485ff0b8504be44d82f9103a) (ReplayFast.packedGroup 6 0xc340de811d0caa097a131c8e70d61006633b84a30dce090a009c0130032094a070ca0704c60382136c2d304a9098634085fb118909765358ae484b7149423a42598c0a23da11bc8fb00a2046211ac6d1186508be23c85ba841314ec27984c083ef239c35741cb8c1608ba0e3c5590d32156c6118d38836b13d43c641a5946a06941f4419589ce1382048c2030122303a08bc4e70981040e03e8cc7036a1e7c08b841d0b61039e0e8888681c717e44344047865e011c12d823704c6040c25f4047808e03ac19140478396011c13080e3046e10f40238199065e04640d48177094a08dc13080e3039602bc07381c7046a10b40ca84d5140e09b43078455091a12742318465001e08040fb84cf0da2163428e851b0fa907de1d9866505a20bfc14341cb839608da0e3c047065e04164748118808f04142418046820b08dc0fb8105032a0cbc26a8a0704da08d430788fb07c20e141db83ab110211cc44e4047820a065419784d5140e09b411a8237001e129c1048047089e183a0cac32f046e09641918321046222ec1f04047804e011a08ac3b71139039e0ca8877038e23fc45d8237046a0cbc08a83af08fa081401382010646132c06580e7140e01f4136804704320c844ba825d0936118c23285790cce1b3212ec88104ba20443fd886d06e612120e3c237065e071c5e5892289ab0ed45e4447d8906003a1d7c235022a10b424188ff11760cbc27b896b1782003c5038922832b08d411b832f075e192c23e8877065e238c0ca4261865e098223ec42d005621dc27b857d0996066422a847d0939133e1db832f0d920fa42bc88e8875f133c24183af001d133e11a82370412183a265c8e909ea04621d7c23703ee0eba241c0e306450ebe307823484c3241c1304323865e241c45d810e84b708dc197825b009e28341914237846e19240e283ae84bb107c2fc867d161508de11b823104ba0cbc0738a0711760c841f0425d846e08c445d832f0906045c12e84bf809e129e50683e0894b22ec197819911c908de197823704ce013c50683af07c11216434889b0d9e0a5a241c105065e120c503823701ce09740874483820a0cbc1f08a0d009e099c190810e88e72a3c423445f8a0e15e222ec9a310d108d617f8847118e08d419782f706060c0440e800f0092099c10087d0888b14ec35741a3836a068c03e443d8412003a172c36505ca337a1b3c4bf11ce1aaa172ccb106ce1f4c172880703163262172cc9906a2211c448880706ce1f4c18282e510ee01bc000889d060e003c16f8065087a1672172c8c90a921a84172443d89062614100812e8863032c2ec44238cba2272117c22f0b410dee1c1886e85cb0d94473424f8d2e2c92001c03f01fa0dec1ba824f000609fe0d487d28007000c1c98858849f157401f80b301fa03cc1bd837500060e4c1d283a30e0a143c12784850f89093e2ae800307260e941d1803f01fa03cc1bd83750e0a02cc1b9850f073a0e1435986d707ce08a63e9880706a6211a06cc0b3113608a406c8876845300fc1ba86810aba300407e8003073a0e4c127850f0a36213c3e4883d03521e3c1b987fc81fb00fc340800307460e942ae843118020dd4329843d04fe1ec406984450846177c26884d500ea03f410c8677083a176c3978799047e08a42f5427f886202cc2ae827f05ca036221ec7b50d0200fc2ae843118020dd400184c9084610bc12784fd171510c601f86810166000c1d183a50aba13243db80d30e9e1ecc22285df09a2135443c80750cea1e6459684230bb610bc27e84c117f6185c32d44238aba034c22284d507460e9454082410baa176c239437b8166226a172c223130e10c42c3427f8e9e146c3db40fd8d02157400180b3074a21e43f287b1049e181401e80d301fa03fc22284d1063a16142538441003622ca12bc3331779093e00183a3074a0e4c2ae8681141616240df85870c32184424780d3087a236a0e2c2eb11750366347800307460e942ae8681093e146c30d8ce3044606fc54040b3803e1fbc001839310b2000c1c28393073a036405986810f6a0e8c1d288470aba07142c381bf00ea1e64127887700121abc45886170cb62cb433a8b6f091e17f2127c1bf093e12d413f85fc838b143c0e287d30a3a21dc125c0090d5d071619b81a907c2281c0928146837f250c2c4404198ea0c3200fc0b301b21a7c00183a3074a0e4c2ae8681003e18140208a6b0df201d454085fd0ece1dac3cc81c48083007c3408003073a15744988baf037e2cb433a84d1062a010412741bf803e15745d789310d02000c06c85f10ca606fc127839d008106fe10c831516c617aa020c1d1008207743f140418c0217c43c485cb1445007e020801e80b7186432d40418aba1a0405980d90d3e000c1d1839d072601044998baf062a086c55884d109aa19d42538b2d00b61d5c3c984230cb6344433f8c0508ba117c00e86ec80b71cfc37081df03c60dea020c55d07460e941ce839314d61be439b804100b6134426780d7062a00d419f82550dc210d40df85870b1619e43dd861080b71be439b873f0dd6129c60c803500b6095445981df06f5016e2538c190e7e00543708ae706f501061d283a30df21cdc3788a6b0726157454085fd0d0a129c18a8041006b092c17281df14b21b8200fc6810aba000c05980d90d3e0e8c1d2839300b6))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec110808710d2207447d8333063a032c089416f81ae05bc440405999a601620b7c03b01ea0da442c88e902de21dc1b98291945e201a147c35d045105be2fd80f50d02088404385f7112200ec43488551151035e44d80d7103a10b442c86390b6d035e01d823f05ca216414b826510ee04bc26a8890810f107c2f1408583ca004c042405f99461aba01dc2210bf61a0445f82610bc625fc0ad85af00be0e3c01d816f01ae133404382e107961be43944087867e09543728baf0dd500ee2fd897f00be088445f86810bc60e3c1c9815b044217ec1e4803b0dfe1bbc3c2875d013e108421a83c704a900ee49780870076027c3ad8420813f326c2c5405f84c216b433985fb12fe088445f815b0d02178c07a80f30896017c248825110ae0acc14982910dfe1bbc38887430eba11dc0018467048a1aec06e84210ed2027c5418433051e11ec290851f06f911de2fd897f0442124412882b310ae112c45f815b147e0d6423b4491889607740e880f5092210b4407449186220ccc42c444b8bf625fc11088bf02b6112c0e884968897112c130867712fe088445f815b01ea201c1c282210bf608fc24b8859095e211c122889d09220d8c1ae87d303e22072257c34105f2207418584af11360c144e58877060e0024669800e895f190c54c85cb0b9e143c30984b7081221da24bc25110ae0acc57d4491913626b442c447790b210b622580f5123620720f8c2c704ae074456740f78da20ccc1f283e3117606844b4842c81eb08842fd88bf0f6a1a042e885e318ba09842d7897f089616d42fd822101ee0acc06880f508421d5c3ae86e10dde00c40098af481eb0acc06882210bf609cc45081f101ea2bec1e5899883e302244cc801313ce1c9c18581f088d7045c440444b8bee224207bc2b5067e2d2207ac0f701ea004c58282b3138d101615d83a68783031457c435384361c02127ca0d07c509261068806842308443038988848f0fe44fe8388818f031c18d4235929a0ec4368823503922d4435642038c1a080c1374223860a24845da877104f604a409f83d3015e13120d1c1af12060d4c31587f9145d058627788e9106d054e2b083a5163a1a2c0a9816082eb188c2f789170bd1023e5118497095e101410c82210be2125c65283c110ee127c30086050d020924123821b043e216412785ed0bd2107432e83bd0346146c11189870aaa157c03689f913961ed406580d7003622ec37688b30eaa01fc200892500fa11ac23b849102ea11a4047812715a21f4a0d1c3bd0cba216451a806d0f6a068c47d844b08d1093e24f86810432227412789f9083a17b21e0c90f078212fc44e80030f0d132e1ae8008897f243c4a7810d06c2201c1068b0287830b9440e820d0781093e3478681062a1af433c824f0cb616cc3c94497994a088420285f1113612fc43b84970f6a132c00184cf103a0b9442c845b09ab1aac31d88730d59133e420891b10b20d2e17c834a899717c4265881d05fa07f42e6840d119d132e44e82e510b22b344d686ab100e0d6408644bf929e102410b88e0892f01bc42c845b0d5a143c24b89af113a02dc3e98c0b1062253224bc0030a1e150c31089ae88b72b2c0018296880b288c10c82210c0a2c320d1c8fb0346101424b84bf08b507ee0fd8806897f168c2b88cc6889728d42b6844a887f080c40343e991d228d41f4408b811610fa253c9410d9905ce0b98586894b308c0df86fa89433344403449d9536201a242c687074a31da00cc60307e630bc00c84b480171234005444b8f2e280a167c51b185a1a4c22542cb859e0b2c2f4447d866e11f445d83b905d60f8a241c33311d20a5c1f2447d87ca0fac1dd8a0688f30dc440e44759162092a201ca2d0805119e2ac8b6885770afc15d43918a862a62035c06b10d221dc1c8846710ee201c464800908e30d6440e446790ee15244eb8ad50e8e025e001888080d701ac43b403f901600fc40a406b90b2119c04b806b085e15243868996812f21642338391100e025c035c81d0a922a7422687cf08e201ac207812b119d025e2a48747103a11d404b84c488eb152440e88910f6a28943f782f7007a0784419801f068619bc139825905620b7438189b288cf119c464447386b2211a238c549153a1f02233c80706b20022147c28f0619118e00488c8882b1a6c039439184ca21621a2c2971111054605e839081530c2c05486630b7a147c584411f830e147405e8017138a213402140a391561da4051871d068a1c6c0a8811e8303060405e871f03b612846168415115507160e287be88ab1ab43ff86aa889f13b42b788850f2e24921a1c17f074a0d0a082c8fb020900e61f68038887b148c4da44398c021a0411085f714fe31742108757056e1b8415f81d7063a215c1c5443186660144493442d87721b1a1f8c67707e10ede23388e684bb1b8412e43af84322d144858385069d0eae30e8b2486a30e3c40b419f8e161b8436c8471061905f62ef890b02b61bec37587310dc2067c0be434381a21a2c2b0816083df150c35640c780de07bc58e86eb0e121c3c3c884b5096e006c04f8351018d0cbe037800086470a5c35843218862043a0b6c16d10310a1e0bf834284bf191c35286310ed1025e17d89dd05fa02ba01cc2bd0bfe025c5418441087200e42ed8702823b294c15e8955019e21343408ad3138a) (q (ReplayFast.packedGroup 6 0x19d44e540a382aa226c09981b5014504ce0aa8331103a013c3da812710ee02f418681d1078a0c1c0cc850f0d4e152c29b84bb026611a41f68807151a27ea0ccc15507ba0cc440e804f0f6a049c43b80bd061a1e3c40381e911222a7422681988147226c0aa8331103a013c3da812710ee02f41958833061a08fc051834507ce05dc4e8801517da010a051c89b017a0c340768135070a0ec448485d90632227403f80d1037a070454f80a30d7a070c15e86b117ca143c0cf40a3817a19d434b84b90e2a007405141c3837a1afc35e8555057a140c4e388e703d6328a0e0c3fb074106d61768a0705d616ac18282850d55049e0938155066220741e283410012232444d81b5123906ee1c289bd08d506d61e282e7120906664a4814682d7019c6214133860a0b9c007412789560554198881d01da0cac41983c5108e05ac035874705161a6c1ce836708b60f7444086bf1192155414585490d3e170453789d5024e04ac09989d70e1905ae0aa833102c720740ff884682ab2164172881d064e20cc07081078876226a070c85905ca207417c804f0f6a216403788770a920384423823b10b20b9440e804f11a22bdc63d81c302c606ea070c2e5103a013c3da806f10ee14f408b8881077e16da027c04f066a0cdc18f40a585ca2162027c27b10b206a4070889b009e0a5c2a18a1b07ca051c0b58a06809f038444d827b10b2057444e80471066088c0d480b311020294145804f07c2281c17982eb01d22404244812508e5013e0238833070a0c841ac804f1461029613d8859008e20cc34080a501c2088c44d815d113a02cc440882510d213ac43b81a901e604d44038c81070a0c842ec890b05c600bc0278909108e1a6c3698ab30c9e0af447a83470382187c54182770e661cd43ac82d708c1038613d8859008e20cc0d480a50d3e038440e8199100e23cc6408a1b070a0c840aa8107009e21dc49286d70369066617780e184f621640d480a510020b1c40388a701c2095c50d81990b2a27ac0b441998d3e1b5c1d8816986c2211a052c0a5112205a440e8207062105a6172885903520664089816902310a0e1b981ab82aa201a0b4c04905ca21640238833019606a42ec838519020f840b48488814b0a0c0d581130232032c02780a505ca2164023883311fa0a5c44d8373100e17641c28c80814b0a0c0d58119009e0124089881d10020c4424480a5114d0a0e111828306fa20cc1728859172a032c2ec83851902201c035891086fb011c17b831f90b20a9e172881c85070a0c08981190196012402a8869054e20cc023885905ca160a153c58305ca216435a81e911e62a842ec42838352216413dc2e50447101c40e41f1878a201c479822307c106862a485330a8a14ec2758199034224240f841a1866e01ec0d0855283e313ac2bd807d00f6137c0728977069e0a0c23441c584f6201a0afc1c510050576368847c82430af415f890a81ef057c0ae4085844202144e240d7854e201a044c2210bf61a0431c898f12fe0e141cd80d7006a0484044838f01ee1f4c0f8881d03ff0d7444d40f781e6021c32986d10d9615545f68704811318e442c8681131e0884529831d12fe0e6c06b803501e607fc28e808906b60d8c09083850c72021c32980f7103e2b24365855518e903de4bf803506c604841c280f7113507fe090803512fe0e141ad81ff157a0e3c07b86d111b2204a0ffc3630c72207c42d8abd01f30ccc5974089935e2a7c25b87910e221c3c37f87830ad206fa01ac22114a6227401a87b481071844041808904a900d634085fb0442035c4bf839b070a0c744c78639010e194c62e80f90d96155401a82210736162c642837d00ea1be439c876b092a00f449e40f992fe0e14043865301f2155436640f981ae1a041108c5d12fe0e6c18e8a53131e18e456680f90b120c7c2fd897f01ae0df464285890d02088418e80d318ba263c043889b0a2607fa1bec0370ea62c120ffc39b0732236c25483aa81f308842fd8035832203e403a86fb04aa094c39c803481eb143c41c40d792fe0e6c1c2868104420c745298639010e194c2fd837d01ae03d444e8681063a294c1e586cb0ade07fc2b68681131e1ed462e894d0d5a30cc2c8846907ce18fc16981b3100d03d61c287ad01ea034c1e5888510a107fe1c687b681af0884529889d010e194c31c822114a625fc1be80d707d223a41c283cb03fe1b2c1ac857104c3098440343e981ea1f1442d83cb03dd035e1ad837d12fe0e141108a5301ae03d444f84831041035e1be822114a618e41e581ff10b6035c55e41ff92fe0e1404386530c720884529837d07961b2c2b78681063a032c21685550bf623a42198883103e07fc199886b07d223ec1698b70886725fc1c28483103910b643b84f510b223a4429881c8797223451a885a86fb1a044bf8221063a294c31c808706fa0d8c1c28361100e22743298859146a1b2c2b78571137222243d180d30f950df61b1897f070a021c32982210bf604841be838f03e21f4a1c7c63910b10df658088e9146a1b2c2b8826108e2201a130c9b907cd04861108a53113903d61c3893a810f03d401d808709de1a0413081210ce615542b786bb1139069603d83bb0f8606920b7c333163d035e35586ad0a5e29ba043c08702de035c40e829388762162043c88102de03d401d88e90d02) (ReplayFast.packedGroup 6 0x1acc0238869194a00f402b800b1102034c3a789e501fe02ec0ab8053184222cc3d28255062e0acc51f405380de216451a8a5e801721dc00a87ef003a1f4c0238869007a015c652806f10b2014c0d88a350ade01541fa86910882143c00540578156278a02ac06f10b228d400a87ef007a1a0402a807f124a221202acae5070a11441f388b304d9014e00a87ef10ee011c434803d194a01bc34080f30a3613fc5788c2d0d22014c20e86511166096412a8ae5063a0acc4e381d315f5014e18980f30cd5011e03788590d020c4c00a87ef085e134c4408039008e034402782fb111d013e28d8c2d0d0200543f7806f1122288c6178247059e090c4fb85b9011a22cc24b8ae4808f146c61680150fde0c7410c808f04362c344488c2f1842091c32388ab050e22ca01cca35089d007643b8527016e2f4c4328c2d09760d8c1bb862b07da201c5898681002a1fbc4488a2307fa09e200ac01501c2226a00ac0150fa604cc40e803901de0bfc02387b51066007405a8371100e23cc18681d108862b6c1a0811f08ea21da00ec03905f2005401c80ef10b20a5c0298881008e1ed400e826510ee1f4c05b881d009e0c3407d837103a2032c40388f30c12110c44888730d6218ac47381510ad6224c434404f82ee011c3da8039003a03bc42c82ff1066099443b80150fa602dc14b881d02720dc425d880711e618244338891070a24241f9804f10d1014e02387b501de21641328877002a1f4c05b829717da26ba027c0470f6a007430580530932026c20d84530121011e02b8047024e226a023c2e510b2011c419801d007200543e9804f02be21dc14b845b018622041b888ef100e0fb430485f508ba224200ec03901aa038444d80a30f6a00543e982e5009e21dc1b8801c809f216401c82ff1066057c22d888102ba0d0400481a10d5d007617280e11136028c3da803910b2057c0278297002a1f4c061851d061a23bc25b81d107da007402a8869134a22443c485ce80ab074417288f3100e028c3da8859066e10bc02a820304ce224410c81db1695013e172885901461ed400a87d30be217e4027886910ee030c186837103a223cc13740e1826603820aaca35113904ce17c8038824f005445440a3802a1f4c051889b031e028c44d80150fa61c6408ec36f10b1038600a818f0fa5028e05180e101df02cc01c40e1913a00e442c823501c1028e01c80a301670b9406a40a3814600e41a080150fa6216417f83311066207405a80ef016621dc1b88009100e23cc357830d0e5622c2077c01501de1f4a051c03901aa028c43b803904f6216417f8833002a1f4c070889d016603be14b86ab0d5a14bc1b888e681c321642b9894c8167000c08f40a3807209ec1a080150fa6002420386af103a22c405a8371100e23cc18682811129013e1bd80e2807300e4027881c812326f444040398072211c00a87d306be017e633880680af106440e404f802a1f4c026c35b108d010e17b881c807321640c68015809a005438c881c802b0f140518043113600540d8829716aa0fac423835911e50056021889b009e1ed41e2803908c621dc05e830d03a2010c44d8015113a00e442382ff106602cc440804f078a028c02b880700d607a42558891089a038402f80910a0615d450340e18a1e14dc25d875108d1024654e805f060e04b428183af0aea099c134887501de18340d384ff09c1015e0e888470086226c17689b1088611a409685370ee21e3a01cc04f0f6a005444e804311360f1433d80a3156603844198a530da6193c10c803903a20d64185880711e60474133826911221ddc306809105ce015a01cc0b31102294c1868359017a201c43b86d50a92276444884c5007221a2070c04f0f6a010c44d83c501460d6440388f3024e0c3405e88770a9203840bb8bb5120e08c406584c501fe00bc1338935060602ba093c3c5009e1ed41ac88f3100e0d0405181d10616049c1f083b507660c043f0412782ee2ed407d80cb120d010e051804316aa28da021c04310ee005434f804f0f6a028c36b853d03620d7442382ff028e20cc0928a0703760f82070c3c5100e23cc3af83e08087005434f80a306ba211c5aa86d703620a0a00ac0a3009e1ed400a804310ee01bc42c80e1103a049c5aa84730465049e3598acb0506226a070c04f0f6a010c43b806f0265010e021804d90b20b94093881c8087028c654889b0086211c17c83b1103a0dcc0f840439952226c0938b02802b013c3da823f02ee038444d804d103a0b9442c8bb503620ee400a887706e6055200ac0bd061a146c4e88015008505561728859014607c451b404d81c2226c02681338e322162093c0a3080d0136051804c81c3049c1e282e501c2237a093c6b3014621645668bb507722642051c04f0f6a0554198881d024e21dc099889b01460f740c086ac814704cc44d80a3108e0554198881d009e1ed40938877017a0cac419823f06b2201c1868199113a255452986d30c9e033c0de811d0dba224400a801d072229ec08041998146211c0aa8331103a013c1ac88070266226c19586d110ce0554099889b0146211c198881d009e1ed40938877124a06040a680630fa1060628785430a9614dc23486171816060444841338146211c0aa83311605028e0aa8331103a013c3da812710ee02f41e280a306e60a0c40381b10346))) (q (q (ReplayFast.packedGroup 6 0x6664028806831b20b4403418b91ba201a0c0c781100d0036145800c82e70a2c2b2416f83da201a0b3c609100d057e135880682bb0b7c4034157926e201a0a8c9c3100d04e64b8880682671e844034127930a201a031c063100d047e13e8806820f0a7c40341038546201a07ec29b100d03e6174880681eb0a0440340ef854a201a070c2a1100d031e31e880681830a2c326406580ca201a05dc2ed100d02ae14582f481470ab4403408b8556201a034c069100d01ce322880680db0a2c10940578552201a02ac2af100d014e10088068073082c4034019841e201a005c2f1100d001643b80050016226c149805311362b543da8057007222743478891071200543f78a23003227dc027c02d0f69006600a87ef0d1e19ec5308a0b0a2e0b1c0e885c312ca16f436083fd0b5224642b18018807300543f78a23112223a41998a3500aa05bc0d28833100e1a0402789f703c2327c4348a610b8600e447d83ed07fa220411b81030e0224941de8cca80af246c3da405591d20c92029c89b0f6a041c42c891b11221ed419980150fde288c28d850513ee00b607c8806803f0fb41f9802d009621a2005c877006a002c00287b5002a1fbc029805510b2246c4a6889d05ee20cc00f888105f2211c34d864f12aa01cc2aa80cb1126185202ac34b0d5e143c597832910661a0407c8859002a1fbc17c884706aa0e1c4c780c680a721dc00287b5002a1fbc029864314de03e442c832f113a2cbc19488330d020bf4467801105f2211c0c683870a6e019418d814d019605dc085857f079e220417088a309c5014e00287b5002a201c1a5885912360ccc39e82f9108e014c0d482c705f608540138023028a2634087405386be1f4a01ac00b000a1ed443b803510b2014c44e832f00aa190c1a540558d5e21cc2a187d306aa0dac4238807041a122c1d6405384ea00543f7803510b21aac35687230c56143c439852f0fa618ec3118ca311ce288c39d86c505b607844408555135e0bdc360825101820d4c4194035802a1fbc48d8333052e120c474889105fa1aac1f5862b006a27fc41c892502de21cc40388f90c4621a439d88fb08fd00d62418333052e23a41f582c30d56005435688730c7e0be417a82f7078500760238832802f21dc14b88d5065e2162005c2f700aa20ca002c8770016226c002805315aa224400a87ef00de2164079801d100e23c414b845b006a005c423818b0fa5014e00a87ef0cfa17ec03788590b4e30bc17b8833044200740708c5d03ae1b94029889d159a25340868367131e2b4c3e986eb016e060a029c0150fde09142db4005802a1fbc43b800b11360bdc41980571446224461780a300de216405d80050d560a5c1ed805301162a440f087d3100e30944684053802a1fbc43b800b11360bdc419806f10b2001435582970d02015c511894d113a224461783430d5e143c61680530196116c44080f30cea19dc07081d70dc212942aa889309fe137a002c0150fde21dc17b88330d02015c5118891185e18ac53080050cee127c25185bd0b76220437283f3096212b43b78869174e01b406584e109ca13b42aa8a7702e5001600a87ef10ee002c44d80571122028c05581e1100e239c00286ad06ce289c2974005913621dc037885901e600543f7829707ba1a9c0028a910f1e1f4a055c0150fde21dc005889b00ae288c44880a300de216407980ab07ba1a9c17c800481570bdc4198681002a1fbc31585c307f203845308c2f00de2164356850f185a12dc5848567016e14043e988e705f202ac0478847050e263c37d40e1802a1fbc617806f10b216fc2de83f307f218ac4a686ab0d5e022c44e82970a1e128c1a1808d0fee2b941598afb164212ca05dc30f0145022e0378859002a1fbc4a686ab0d5e227414b850f068630b425b808d11662bb4029405790ee002c44d82f710661a0403780150fde234417c80110422211c4348ca5007a263c5698057043629645298807159a23c202bc0150fde0bdc419803d00ae01bc42c86e50dda1bac3ae808b016e1f4c0558c21182e1942055c29703dd022e01e89e51332109404540a382ce21dc005889b05ee20cc340806f10b200543f78891144630bc17c8311108e074417e82fb131e003c105880703b2023c4e38a630f4a227407a8c2c811f00dc561400b95aa002c02ac0150fde011e17c8089108d007634082210bf63174043801d008e00c61298857162a00c41c5831c808f088462e81df03a61b843ab8047189a0c5c2f080d30841011e0e9822118ba077c15f831d01a2271c16e81b2803b088401e827311420ad452c81df18d20b7416a86e508a21baa005c87700de216400a87ef01e600743e980470362002c28782f90c5d013e00a87ef112227dc47c4019874a1cb2005c047002a1fbc43b8681062603cc005886909a601b444084ed0cd5002e00a87ef0016227443b8a0b0c5601bc42c801d0fa6011c0d8868f00320a544488807041a122c156814504e20be408d8afd108d011e00a87ef00162274347887700de216400e87d30a36240c315804f10d2006414a80471122201c5da820d05d2122c157404f913a03cc07e88810d02146c00a868f11ae0c4c43f804e80a730844598485062d011e31580150fde21dc28d869f00320a544488807041a173c2458145029a1424452400b90ee01bc34080150fde) (ReplayFast.packedGroup 6 0x8ce270822782e20812112c129001d088e0968146843302cc2344145828a1f4a0a4c1490fa5052e0a587d2828f051c3e942158a861f4a0cec19d0fa5018e03187d280cb01943e941ad835a1f4a034c0690fa5084e2a387d28423152c3e9412d825a1f4a0a0c1410fa5049609287d28247048c3e9413f827e1f4a095c12b0fa504a609487d2840b1acc2bd41ef8d6619a20e6c6c511390726364889c83531b2c44e41a78ae222720d2c3bb1139068e1dc889c8343235c25241538d0e054a0cfc6050cad066e3468ba083170e8c2a841758c7605d20c0c683048105b634786bc82d70cac460415f8a5e019a0aec0151449056600a853082af01e4427414d806a20720a1c6ad0d560edc43941358a8a066a000cb4d06de00043e9407180e2115a097c15911e903d607a8628822f15bc44e40e1878a1a3c1ba80e0821b328c35540ed840a2772070c1a30fa5036e0a687d281b3031c0d940d5839a18a205bc883000620d2059c5370fa502ae0e184c280f30f14036c005063d01ae3478b2c80a314d43e94045873a1b6a014c40d0941008e1038116804302dc05a8812803f0fcc1fc83fd0ef5005e002881d05ca00a2000c307060a003c17c82ff0352000401080b301562cac544806b08d2084c00b812f008a007c06a81db0046012e419845b1101008e2648023009613c408884db0196109c60a88328047077418680b1113a00440798ca5106601444348ca30d5e143c0a9802310ae094406e82d51481008e06d8ac31165007e05581a916562a24234812f00460004059806b05f21ab43558c0b0f7e1894036834f0286207431587eb1122289400f85c2802f000405980ab00d612ac0d48b2b1512005c234403b82a600ec03c86b912fd02ae000889b06e6035203dc37310d5012630081da80430be4153800105f22164010804900a6019e14b86ac80a7244440e404985f2008405585430053207444d81af10ed008e0118908804306a442c834100a612ac06a802100520494096834d02da012460e814d00fa019c2348661021a18a2024c1af113500a60a381450a0e019c2a6402181aa03b417f8307035221640248555060a04d40798b2b151211a4022889d02da15ec2bb8147028a01ec0a785ab02e2143c0108027005208e43138111151a135c2f7889900f31c1461186590ce60aec3364045808a1b4403c405385f22074000806b1221012619b804900a502ae29e809b89ea130203cc1c90d55014e08c810f09b22e3a00bc5430d5a2a7400b40459282008e1a48bfc80030be40328529035205141a6805305fe026c000815d076e060435586290ca605342a1807900fa0114011801903a2143c55c8339033e33240878a4d09e2076c043882f1052089c413409b80ca14a403c807d008a008c0d4814d028a0d3417c8053060e0bfc29e85dd02d61dfc24d83390342026a000c0650a5206a40a2834d05fe01e403e8045004600640a682f9069200040118065015603644078c5310b503660d082610b2e026a055c5090a9a062c42c400180fa01940a2805301e60f14000889d067233240878a4d09b213bc31b86c880f3011400c8065035205340a28509069a0d2403c815d08d215040b5815703160b1410c80f301b101e60d48065028a0d3405583b700f102ae10a862880f30bfc17c80650a5206a40a68145060a0c1c02280af00f22274232802300320744284834d00a60d24287862b01c2188c168823d015614f40d282610b1e16540888a4d09b6109c4488a0b057221e2055c54d03de0ce43bf407988ca01e41a685090cc202ac108815f0c52117c35385190a99011603281a9029a0514284834d0a52014c17f80a301ae069c2438469024e031c311804500f20b0406a81a5044618dc10842238a9a177444e8859106618541b483930bd225fc3f841a581e614f40af80d981b222720afc0790156163c108404580ca06a40a681450a120d34051848708d2049c0d3852900a60c1c17c82ff00fa011419c810f0efe0464526854d09dd014e0d2805301ad05760ae815f08d1086631b86c6842b0b14045421381da2ab2108c941166906a60d4812f85f20c7a06cc00110b1025e04b88328157198425340518b6a2274255832f10b20dc43e981a906e21f4c0f485b5113a12ac197885906e6226c14b86b510d20d64423801500a20cb44198003025e220421384f109c22cac074857b09b501460f485b509560cbc42c837311360a5c35a886906b2211c055805101b2206c44040d98956036423740ab802a24241f0830701560b04162830505fe003c419828d025e1122089ca110225083e0ea821b061a2bb42ef420b86ca082a106c40d0be9082e1b8806b0fa5081e29e87d28407030c54f41b183621f4a100c0790861072e0e582c9001d07fe45a863316ed07e634e878a83e31acc36b41ef8dae0f9a0f6c49304b22c64337417d81da235c0f682e30ab2119c15f84a5037e01d437083a70f3205f4112865a83db03b446b8773094a102c38f86fc83d70b8c2ac8446806317ec11086810061077e30084390442247a0edc0150fdd0766016845883a70bf401c800e838707e405741c1895600120dec8f1100d016602c88068347068c403406b851601aa0ddcc0f100d06d61458bf48337066c40341b399a6201a030c061100d069e1e98806834b24ac40341a18532201a0cfc8bd100d)) (q (ReplayFast.packedGroup 6 0x3420aac155103a22440ed81e501a221da0aac89b00022b2c00b807482872c242de411384321ab200bc113002e043e17c8168802f076c11f8113021e0004006889b000a2b2c35586ad16b6005c45882f7122607340d281a30af205d40e78238828306741294113903a24440008acb06b2211c00b8112822f28fc18d410f800222440ed81e1021e327c44d410f95961aac3158964821711a40968283029502a6054830c8003005400040ef8c0220245db4001863e00041c08858819b1c3406d400190b200040a08157063e062409a8caf0066131435780cd076e03bc0e1820d08d1041621180f481a3030c18640018002030603788588133180401e80d101fd0246349858d0c8e09e45c3400191360a4c000403385f6130426284f70212036c0e9810a8003216400082e50f4d005e3558c330181003600b800d050e055401989130d5a14fc06086aa8067005c143800d02aa06dc356821506be211a00bc287001a05540a1400d802a226c0ed800d002e00cc1b9804280670a1c0aa8033039222442aa811714421804419888101a6134433b88b4806705541c28115023202444198373137a2074440800509ce00cc04c4091822a045c1c280911065005e0ed800d050e0554082826b001a041417b881d050e00340828155022a069c6728016820b0a1c0aa8105039205540d38ce507ce164c2c88017103a1304002401786ea005a082c891050e20cc08c807f036e0e1430083c50d02211c569898f15f62b8457240f1800a2072006c7b5050e00340828832802f06c41f3400d9136076c087800d002e1ed404a837109ea0a1c474831302aa20740b082fd10a6069c08b80f0812b00141774017821e1ed4448828702320dcc1898017103a0bf404a4017823218cc0aa887711f221a424c80170b49003608787b5050e0c4c0aa800d05dd043e087889a82cb108c489410f850e043c3da815511d20ccc14241618352167c32985390a5a021c2118468821f063c14a8005050e0a540d88155021e0f9c40e8017051d043e0d88119002e091a082c15511d20cb408a83e4812b23a427a885300ee08040b080f0801b06c4199831104da04141f2800d02ca02540874295850e08ee0d8823a849f0cb41274287850e0a54143806d0e0e226a14ac8d511350a1e42c836f050d0a360a6881e850f0a1c42c828b80de1ed2015c02b00f90a1e0a0824102ad0506255806c81af0a0c0a2402b860a07141a78307028204fc00784c50056035a07ec27f07c23394092834f01fa0512142c3eb07ca0694672424381760cac1f04225824a090a0bdc147044a036a086cb5b0219052631184f8820f04b413381491212041c1a74113836e244a07bc08101ee05ea04ac09512cd041647488fb02260412100c4f7040109de45982550317062c57d427391b622ac0678c20847708ec10384c509e609ca034c21300d2036a138c21b1155093e24e819d035a33941274253835a01f2106c12b029501d635586ad18660edc10c40138bf6088462f801300ea10842f085af169d01d63ae871301b9016e46b84e109be155435d8c23037e01d42598799085e10ac02d41ff830e23320b9c7f10d0207fc06881e502e6234440f40d1807a033c06880d304a6067c1fb88b283ff034c44180cb10d6077c14e4173802207940eb881f05f2271c4c7884881db1fc43008c21006e032c06980cf01da05cc12940ed81a6032c18a8221056e1d5c07641738fe218040eb82f90dda21243ae808901db220c14e8425012621aa01cc0ed11a200e418882f90a1e05cc421869506c60194028821308d21a94315805501460f441ed83d904e2189c0a2891302362bf20b9c8d101da017c01c831105f20186287806114161fbc3168847048a263c369864f06c61b7c10340618a1e211c0ed869506c60194028821308d2022435284230c56018402a811907b6244a076c2fb05fa003c17c850f02e603b417c889b06c2210c0ff87de80df0a9c17c820d1096083414283c500de09dc0ab420d81e60a9c17d82fd001e00e41e2820c850b0f14037815701e60a9c17d82fd098a02bc106c0150199030631180c081ab108c06a85ee839708340e5428380ca2472112c06504490a0637a80da84f72dac0fb427988da0ffa13acabb08a908be2ee891c80930a9c44d8049031201e41178caf0e0e131426081090b32036a085c10b062108be03c8caf078a09ea104c95b0dde1da45418cdb0b1a1c0c2eb822e8093005402440e7995e275a024c89b04ea01e4222862b0a7613cc4488209078a0334263804901cd09d644d82090f6a0f140c98275119a143c13d427580f20f1413a835504f909d603c82750f9a13a426088d3044d09d6448820900f222041e284e904e9082613c820900f20f141b5827d995e09ee55d86ac84f301e427b853b098109de1b58cae841301e427b8b6b078a1304104854508d20edc55d86aa84eb033426181d107da23aa139c10901b504de09b80fe84df1fc4043883484db06c41f54119834a068c03e410f8232043c27780f083ff18040ff426b822a07220b8c4e902e104063da8021030e0402113c29d044e166a133c0630291095e2aa80cb1125091e03180da8487052407e834e848313d411dc207098108de02884c0846b081c263403386ee081a00dc40311b600cc00d8a74824f04240934171853a166c0b88b6b0409) (ReplayFast.packedGroup 6 0x1ed4084ccaf002e09fc06d811b0212085c0fb411b995e13dc13d40c9803e1ec400b802c805700ac0ed409180a21312015c02b0f6900e609e83e0805700e444886010022000433d8017078a007c13f809110f220d4441802d09d600ac40f804510d60a0428780cd0f3a054c20e837f043e024c37f8742812300e441980ab01920f1400880010d1e09fc33d8017023a04bc287851f028e00cc08d880d15fa1b4c30f8090825f224400880010cf6282c32380e90c62024208ec017078a0d04074850f098200cc6a740e980021a3c008867b002e2244505864706f218c43a1873f02f21ba2064c0ab01921fa426040c984fe000434788910a1e282c32386310022000433d8017110207c427580c900b60e140748260816313dc27588608157007c43b4039802200040018832803f12ac0ed80ab007212ac0ed80b10382230c000869b0cf6224400884ab03b6180403c80f102b20f040bd830d0676285c0e384b503f2007a07ec4ab01e100e625581db007202ae05580f0807312ac0ed8833007202c608e80f0807300440ed8001000619ec058869b131e1b4c1ce8955048a0b8c09780390c3e2bf2058c4ab03b6224405889c501e102c625580f100020044001867b112212ac07e81db0c0201e400b83c101620dfc3a081838e1e1b9406ec21b01b905ee058830c81fb03f425580f1000a056462841798ab206820b2c18b0ce103f60ed84ab00f22164255816501fa05c61ba80f081fb03cc2558079002e09fc127829101f9059600080110d3e07c20aec011000231d45e28559143a2a5207ec011000219ec448868f0a36235c50586310c5a12ac03c8017106603f41bc8245012103f6008851b000212ac03c87430e8a1ba439285590ab606fc0cb40d1844a339201ac00510250046008803510ed00e600b800114a61b4c3ee8afc806b00e406881b1002201e400b8035052203c201ac89b02ba03440d880170022224414b8035042a0c8c0ac862b11ce1b0443488fb01fa167a0aec89103b600443da889b18de053208ecc6f112103460088877002200140c781db00220a34055c0d1112100e603680118072005c0088207015600cc18f40ab851602aa008c0110072047209bc67b073e19640b640ab80722162008c011007308ec0ae8017007213d40c7833305fa02ac18840998362081c06d814700c6049419e890919ca0f8201cc15d047600e4279816516ce0bec0078363060e211a01cc09900861ed4419803909ce05940ed815d02e20be41b1883b107e00f4069813682e3076c1e2818302f205c4434403982ca00040ae869f0cf600e4260417191221804000867b002e062c570803d1316033c13b4165813220720aec01711360a5c29d8b5b04c5026600b809906ba0dd410381b1108e04c40bd4155838a0b420a4c65507e104f61238908819b283c057c23309b5028e03e81c5069d023e27c81490b420b340f7401781460ddc05780a306da216400b808f000a06c410380cc815f028c1bb808f002e028c00284f302ba22440ed81e10c66081c44384c68147023c00b800100922164002809984ca226a047c017000222440ae81db000a078404786330a21023e00b8005095622440ed81e102ba000444d80af0f6a023c0518187027a2b54000889103b61ed40018099029f22040b888688147076c0028caf05ee20cc00183431102039c0518868815f00040248859002e001419982fd05ee0bec1888833015e000c3f484c2827b22440f081870002145459c8601164222dc47586350ec60ffc12c899d043a2e6208cc0891091028e01e819f13650286327825712a902461ce898f0da60b8c3b0406787d60f8c0d68908802f20741b8881d06e6000402481db002e2164030c89b00bb085403340179122000402481e906b2005c44d87b50e3e21dc02accaf0495013e33d820f115a097200bc00106b20124008827f1136211c23780f311221804000867b164207a4001830d0416220435a83c10162285c19d801710d100ae113810b0b35005e0e384b509e20fe4138879c80230004024885880030554015800106c616da006c601087a061c45c852306c62ce44ce8a7701f62c740488631092a1db437b871700ba04f40508be6800300ac56a804f03b6224430081550002005c0158681000a0bec17c88470d2a02244c78ad30232053c18888d100ca003431580a300aa0f6c07c816505110036008802b0002005c188804f02aa00340ed86811122180411f8a610d261a94030851f098a0f3413941a384261044262414f802e00ac09fc2fd049904661e2838502320c6c18c807f019e22cc57d8ae08217014407ec50b028d013e00b802b009e0002015c81d00560dd40aa402b81fa22440aa80170002042c0ae81db17a231bc1ae81e5108e21dc01582d319ca230c12884dd15c2053c41980371165042e0aa810b01f902e609f834e815302e4054410b81e6076c11f87af067903f60aa80170002042c40e83750f6a0d7442381b701f9042e0ed8155047e042c3d3833d03130d7417f87aa821705540c7881d112205540ed8001065a0d7413f8017078a20cc0428847052221dc0348009020a042c0bac05108d102160f2860107ae0212015c1b707c206dc0ce81ad005505a613f829082c3180411f8a7702e603ea0aac15511360584002415582aa226c0b0c01700022b2c22a40d183ca)))) (q (q (ReplayFast.packedGroup 6 0x28dc04c81f1020501ce1e284ca80af00741ba8131003a0c240398015067a02442f880ad07da0214053800f013a013c10381b1028e036c095812300c6031c672807d023e015a081c08b0331013e0ed883310d21ed401e8c05009d02b61e284cb00d50246075806f0152031c042800f00a204ac0a3814b036206740d6810303e201f416583e280e7049c03980ad00ca11a41ba80908037143c0ff400183960002006c00d00350436006810c81b303640004029805200020accc290001055e3bc800080b301640004019803200020a8c43f000104e609c8000829f2aa4000414982ce00020a1c1bd000104ee0d98000826b07ec000412f95560002094c1bb0001049e3b28000823b302c000411b90c60002087c8970001042643d800081ff222c00040ef8c0e0002076c151000103ae0b78000800f001c00040e997460002073c1fd0001033e54680008193336400040c7881e000205fcb79000102e64708000816327bc00040ad818e0002055c63b000102a62e68000814f171400040a1801a1002039c0730001023e3208000811b171c00040858826000203ac5c9000101be2e5800080d7173c00040658812000202fc60d0001016e0b5800080930e0c000403592360002019c0010eca181c047401d803a226a016c00118522342015c00110c625bc468401d803a207200fc00105fa0bec00780d91852068c0ba401d821e0be450c800104920f54468401790e21f6a006c5b500030034000802b06de0122006c0ab001a010c015801185fe0132006c8330056007c0ed8001002222440f28375002e013400680f30006021418680bf015a00b4019813511020004008800301622dac00b801d098607cc093846880670004008800311060074435402d805604ec000867b002222443008017178a054c2498164803f00440008017003e203c13a802b006a0d8c22c401f801a005c016881c803b000411780a1108d00363da800d0056224405a89c503b50036021801f10ee1ed40ed800d103a00740198833000219ec00888910686000c0158187007a03fc065899d014e2ce43008017110209dc68880930aaa2c1a019c833002200040018011029e0002006c011000219ec448802b003e005c00688790f6e216c41a881f030e017c3f883430c022ce40b080a701da22cc0b9831c801b00ac0088523000222440ed8a0b0c5a18c43da889100220004015867b0c02148c347801f002e061c0068b390b1a145446b80a71156075c0f6815c8057007c01581570022000413e803305ca0192019c05b005600d401980110002224400f815700ea17cc03781db12ca282c0f381d70a1e0bdc26084f709d6204440a855d00d60524344407580220004015803500de007c0ab803300ca076c02d88910c0219ec530868f06260bdc505850f0a26147c03a8397072a0f241e384c109ee13ac40888150aba1d2c2c58b0f092610dc115825480df0a2c032405b80560294032802b006a2244318862d00021a3c0198313002219ec00f815703b601bc3da82f70d4601d41e4808d102a13ac075805a811b0044466800080eb00043478011125a06e440a855509d6284a037c0010022064c35188cd0b121564054839505b22d5a019c01f0056055c008800104fa00cc015803503b6216417287e7121a0002032c02b10b100ce000802b006a004433d8891003e055c00b81db0c0221640328a0b06d21a4c287806f0f6a00cc4058393000605b40dc88150aaa15842c084eb01920f3c64e82d905c20fb410440658056216401a835705ca0194116880a80cb2244318862d000219ec008839302da0b8c1a88760806b0004024885a8057007c43b802b05ee019465781db0172224400b80cf103900ae032869f0056007c0088001112219ec0ed860100ea20a401a8bd103ca2714107804f18fe308404688570efa07d418a82e30a5500d600f8034819f03bc0fb4075819e019400b8caf000200ac44881db0c0220cc03a804b0c9e255407384c50aaa032c43483ed09ca00f464740cf878a015403240b980ca32bc31586ae80cb019444d40a99122000433d80110d1e1a9431888d70c8e097c46d87131842306c53b406580021a3c01580110cf622440328313078a076c300804303ca2f441ae80a90d4a191c46b808d017218c40f588db15c20ac448f40a99122180400881e50a261a8c05489c4819320542cd881080cb02ac44d806503b502e6448800100220d7434780171416191c318817c80cb20cc05c80010cf600ac44880110c020f140018065048a08842fb81df123e317412c865501d2075c289851f115501960158065000219ec44880110686180400b839d0da6294c4aa864f131e0b8c10d80cf0dbe1f6431685a90dc6079c2de4065908e0f1401580f3017208fc00b80390a1e04ba01cc3c5045200e4004808a8073036c0a3803900ca04a4467833c817300040158891002218040f28bd1106622b4027808d0a26147c3518142811706740d68ce5121201f40e280b9011500ae08d81590f6a00ac448811d003e042441480c9102602140ed411d8f6a076c01580ab002e224408e8835005a021440f411d805600440008017078a05e441980030112076408e880c82f3224404288328057007c01587b5021221da015c02b02b305643db82f703121e9a0acc0170022000409ec1f1049d00ae015811b8156) (q (ReplayFast.packedGroup 6 0x3b4045400b8002002400f833d085e202c3d387db010e194c013800b03a200c2013c001004e073c11e400b8956028c076800b0a9a12040354027835a06740a0890919ca0552012c0730116002a00fc15100be01ba004c00910ed005e000867d0bf622b41078221010e25fc60a8c5d0242056c4e386e10dca00dc0c8874904aa153c32a83a88013002444d82f70e32055c184801f05f20d84000801710461eac2e8883e8013002444d87af10390066000867d0302101461e40098002005400487b7106a1fc4110819b02ae220a004c01500320022010c00110161f6c044880c8033055c1b9800110161e9c3ed85d11029002600a80e50011003e18380d9001d0026000880b0f4e1f6c11081571016066c40a4001818e0024036800100fe006423c82ff029e04bc287881d0156030c25d83ed00d60c0c1ad80be8033000417f80330002006403f804504fe01740978303042204e40a78001065a0024012806b09f61bcc20b401981ce1ed400480190042009c23c807f00121ed405380b1025e061c27f850f01f6032c2c488cd0aaa0612013c00100fe00640148009004e00be1b8814c804f000403f8019005203bc00487b500420404017802706e223bc3fa851d135e0fb42468070804f082c409401980fe000400c80090f6a21dc02d80270085016e02d87db06b2344a00cc7b5001204bc28780b304220c0c1808877001e006423480cf07da207405e84ba808b011401440c586b2230a014c14f005224e203fc0c700fe039a027c35d009d02be0c7889a813701e40d7862f015d018e65d88128017066400583e11212018c0998266811f023c3544001801201b4000809b018a0174004837101e10316004806d01630a5c0a1409b818e026c685800900da014c000881d0162226a05cc28301b502c61e281b1001202a614888768017002c48480d0814704b406b400181ce031c000406f815201bc1f6862b0a3627f44814001800201fc048c0a7103a0dc45658c33023a044a03fc89b103a02ac1ba835d06e6013e1e281af108e0a44045807301d90006004806d001200140518001009e053c40e837104fe01f60a780b901660d641118846809f028c000814f01562074026c7b5007f076c013c1dd0e3d000605180011066000c44080ab01aa023440e800301e619ec1e281db10d21abc287870b02a600fc1b881dd06b209fc0e380b304220c344238469018a185c027806b004e0fbc45587630e1e0372013c6af042202cc23486170a1e12d433a891d004e01340a2404f8c2e1abc287800907da037c25a81450cea0136092834d0c52194c32f86bd0d7601f41d18cdb00fe1c0a01fc6af0a1e054c38581db01e600940e88019061a03143f98090804b1aac357800900d6037c2408417025200941ed83df0f7a3392000c83300062204051800101560134046881d0d5e013c1f6803f00d5013e287870b009d00fe0e88c50800302ac004811b0162043c0848075001e07441f680f5007e1abc2878481130e001c000882a807f02ac08d81090162003c08781d101ea052400180ff007e0d64183883e81ff01d400482c91a42001a07ac0f50f521c7c40540f5882a0c1c406871f0f55028e05180e7801201b206ac0010099028e05180c780120012055c00910ed028e051889b06e6026a051c1631136002440e80e110ed026e00480f080e704b408381ad033a2424051404d81de109c2f380fe8013002417b8009009a011617f803388e62072015c301060602aa004c009003a00cc0398045009200ac214809b116200ac04d80d5018e131206ac533005902ae0ac800e813702ac06a4009803a00cc004853b01350026004801d15760432039c03309d603244688045863e002600e80ad003a0994004804d0066011401a8473007d011600e8009009a00cc25584eb006a082c4058045101900261e2834100120074039804b0d5501ce01984eb01922472026c01d00e6053c073804d029e04ec48e40738132207200ec89b00e6226c00e8309063e03961ae83c5001204ec04840c183e20dd412740af86ba1f7a019c033015e030407284ab0415039e65786ae81cb010c01940c18602053c09d88ca815f0074488889b003a0b942658033027624e201cc37306b22f82019c03300721ed406080ad95960432053cacb028502660a7813b11a100e601c889a806700cc04c82fd01cd00ce019809905fa0bec007808502b2033c45840998066026404ec4ab0416207204cc099027e07443da809d10390296657812e813b0c3409780b5195d02660a78445029e01ac419814f0276234440e8003025e1ed428784bd195e02d40c38b3b1101015e3028aee80731a7c02b801d00720dcc1ae8019012324744234039803a00cc1b9837506ba0f1400a8847001200e4035810500a2031a019c01d0066029202bc0a5003900ce44d883300ae007401983750481023665281da8067007402b809106e600ca02cc50f0f3500ce1ba827f000604d400c835d006624a441f4033803204d40a884eb0066130c007808d00b1024600e8373003a0dd413f800300d201dc048888109d602bc26185e508d2029c07a8a36812302a407580c680ef09fc02880910f3632e202cc4eb01ca285411b8111040a01dc02c405780ae226a048c12d0216143202bc05700e70dcc00e4057913600741ba8057003a05440398309067a) (ReplayFast.packedGroup 5 0x2fec01e841f1a962f6c4668b590c2e155c32c817f091e003200cc00106261a0c1e2868f06ba235c00d82ff000232e420f86510031006e00282ff1075000e43b8003103a00541058001000a029409788b10c26076c41980eb12fe021c0e886b90081003e0ed8cb30f69000e00a800900060004002881d06ea21ac43c8835016e09bc3f884eb0cb202244bf80c910921ae41d28d1100821bac18287d71831000e000800901e600543418005078a21f440e800310f2217c41487e512fe0884043803b0d720e941d186550a26147c0418c0711b5000e0008683000a21f407983c5000620d405b800f0fe1002e287803a80070dcc0008683000a21f413f80f3078a20cc001835d00ee002c3ef883f001f016401d400b80d20c1400784688013005400480050016004e1ba886b0f6e2d943f8400b8002207c3ed880b10221e9c043843d16fa196439040098002001443e881d001221ac41a87b704de1fc410788ad0cb225fc60a8221138e1ae43a982b480130cf440e8373001203e40a081f1033228da004c35d108e07c40334005800a006c004805d005e02c2002c005004a001400580090122012440e8011000209fc43b801f00522202005c0050016002404880f30062000433e842f1066207400181db03ba004c1864031800219f40798009085e0f140a1812f00962074287883303b621dc26485fb010e022432c803b00262a7c07b400b8012002c04e80a6800b00240028297011e057c08e8468803709940044005803600c400280ad001100c600d800500360bdc005401b8012006c0484029893e06043e388c28037006c3da8009103a00a401f8876805321dc013c0bd029e04bc287871f097607441f6806a803700240ab88810f6a207401080a5003604ba010c3c506e20d6402a400b82ae025a004c89b0042002427980e88013226c004800b009205c2012c0490009002e44d80010016009445787b505ee00240c38523078a0d8c5be8881119a157c000883303b6021c0698c6918420afc08b400b8016226a012c89b02ae0086002800b831e0026004802100160012010c89b00120bbc0d8881d035621dc005c06509e608d2004c009006a014c005401f89e223b2005c009113609fc00583c505222072005c04910ed002600481c11136007c1b9801f001606d4406401f803e002c004889b004210bc28d80fd0e160d743d587df017a1c7c5e98c2704b6078c0ea8b5d0141008602f80bb02a20cac1348be3046228340a08242803f000400583c5002a007c41a81190fe1007e010835d10461eac00b87de8017002c004889b09560252005c2ff1136002400f833d00160f140d78291004a))) (q (q (ReplayFast.packedGroup 4 0x360018007009a03f2003c001000600242558005029e04bc00a881d0a1e184c385800f01e600340088211000d0036000814303b600140468869025e143c34183c5009620cc264808712fe054c006803b0d723442007c81d004e1ed2004c00301fa2444001800901fa003c060889a801f000407e8005002a21f4007883504de1fc4044897f0cb20e9400d82030101006e0008835011221240798683078a09fc01d850f0171003e1e2837502d1003600080870cb20884341818b0dd60cfc0c140098012003401c800d00060054007889b095603841ae809b0f561f7c0bb80bd1331003e002886b01c21ee2006c009103e00341b08914801b0004001800510221e9c40f851b0d0617e40068691185a1a3c46b8009078a00543ed82ff007a203409b8adc801b124c422400390ee000c0068005003e21a2006c00d103a00140078021014900660028868801b003400182ff00c50036001800d00360004002832d08562f1c00c801f000a01ea00fc001000a10ac5e3832d0d9e220200dc001000a0cb42158bc7003204f41ba886b0d9e220a00cc00110221b3c40a400d903a003401c8002801b000400a8003103a001444d86130f6a076c43e8375003213f400684c080330004215802b00a2033407684bd00e90036000850f0d06001400c886b1106) (ReplayFast.packedGroup 3 0x20740ed8003000a10ac00c8881000e1ed40b880b50fda0652003c3c503620a4401188768007001c0018090800f000c0038009103a002c44d83631185002e08a80c50002076c13f800501c60632004c007000602bc00080f3000a0f1441981db10d202340448c15010e08844bf82bf02b6020c1d48a3f0e9a024c2498775083e027a003c053000a001c00a800900262072004c81d009e226a003c001000e00141e2881d03b608fc44d88770c26132c03a80851271001e1e28833103a226c0ed87b50002022400b40038006002400380fd001a031400080f301fa1a0c00283c506e209fc419801500fa21f40ed800b0d5d)) (q (ReplayFast.packedGroup 2 0xb2002c0790003000442c4003863e000600182f7106600040ed80470007000c003800500060bbc0c788e9078a207412080a8800b00140018007800e11e40018060800f02c444d4005903a0dcc40e837500022074002800703b6000c004820710d21ed420f8b8300ad00260d881ab10ed001e40e83730002) (ReplayFast.packedGroup 0 0x28003003a0264003836b0001001e00e8003195e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 6 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h64 h74 h89 h94 h120 h122 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4010,(R u1 Z5 1),(R u1 Z5 1)⟩,Z902,(R Z1735 u33 33),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z338 7),(R (R Z4143 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1058,(R u101 Z1936 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u121 (R u89 Z1276 89) 121),Z2276,Z3388⟩,⟨Z768,(R u30 Z1525 30),Z2439,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4033,(R u65 Z62 65),(R u65 Z62 65)⟩,Z926,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2719 37)⟩,⟨(R u1 Z398 1),Z1115,(R u57 Z2070 57),(R u30 Z3167 30)⟩,⟨(R Z625 u5 5),Z1384,Z2344,Z3471⟩,⟨Z790,Z1569,Z2485,Z3868⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4058,(R Z163 u3 3),(R Z163 u3 3)⟩,Z971,(R (R Z1844 u44 44) u164 164),Z2796⟩,⟨Z458,(R u71 Z1161 71),(R (R (R Z2166 u74 74) u105 105) u122 122),(R (R Z3235 u64 64) u191 191)⟩,⟨Z682,Z1447,Z2370,Z3601⟩,⟨(R u1 Z823 1),Z1595,(R (R Z2566 u58 58) u178 178),Z3963⟩⟩,⟨⟨⟨Z285,Z4106,Z285,Z285⟩,Z1007,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2847⟩,⟨Z520,Z1199,(R (R Z2220 u105 105) u123 123),Z3319⟩,⟨(R Z728 u143 143),(R u30 Z1509 30),Z2392,Z3663⟩,⟨Z877,(R Z1653 u94 94),(R Z2618 u179 179),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,Z1752,Z2677⟩,⟨⟨(R u7 Z342 7),(R (R Z4149 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1075 u69 69),(R u101 Z1940 101),(R u57 Z3013 57)⟩,⟨Z582,Z1288,(R u101 Z2311 101),Z3415⟩,⟨Z772,Z1555,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z940 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2748 u113 113) u125 125)⟩,⟨Z443,(R Z1124 u94 94),(R Z2086 u33 33),(R (R Z3205 u122 122) u125 125)⟩,⟨Z631,Z1423,Z2353,Z3495⟩,⟨Z796,Z1577,(R u57 Z2493 57),Z3943⟩⟩,⟨⟨⟨Z181,Z4063,Z181,Z181⟩,Z980,Z1852,(R Z2800 u120 120)⟩,⟨Z462,(R u71 Z1171 71),Z2170,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z702 u94 94),(R u89 Z1485 89),Z2374,Z3608⟩,⟨(R u65 Z843 65),(R u30 Z1609 30),(R (R Z2588 u113 113) u122 122),Z3971⟩⟩,⟨⟨⟨Z293,(R (R Z4110 u56 56) u120 120),Z293,Z293⟩,Z1018,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2856 u103 103) u120 120)⟩,⟨Z526,Z1210,Z2251,Z3324⟩,⟨(R u71 Z742 71),(R u30 Z1513 30),(R Z2408 u39 39),Z3670⟩,⟨Z882,Z1657,(R (R Z2642 u113 113) u123 123),Z3992⟩⟩⟩,⟨⟨⟨⟨Z35,Z4022,Z35,Z35⟩,Z910,Z1756,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u71 Z361 71),(R (R Z4154 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 Z1090 30),Z2026,(R u57 Z3110 57)⟩,⟨(R Z594 u74 74),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2330,Z3427⟩,⟨Z776,Z1559,Z2465,Z3816⟩⟩,⟨⟨⟨Z155,Z4045,Z155,Z155⟩,Z948,Z1819,Z2770⟩,⟨Z450,(R u7 Z1135 7),Z2126,(R (R Z3210 u94 94) u122 122)⟩,⟨(R Z647 u69 69),Z1431,Z2359,Z3519⟩,⟨Z800,Z1583,(R u57 Z2506 57),Z3951⟩⟩,⟨⟨⟨Z185,Z4071,Z185,Z185⟩,(R (R Z992 u28 28) u148 148),Z1863,(R Z2805 u120 120)⟩,⟨Z499,Z1177,(R (R Z2193 u44 44) u171 171),Z3294⟩,⟨(R u7 Z707 7),(R u30 Z1501 30),Z2380,Z3632⟩,⟨Z864,Z1637,(R Z2593 u122 122),Z3975⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4133,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1023,(R u37 Z1908 37),(R u57 Z2921 57)⟩,⟨(R Z545 u67 67),Z1222,Z2258,Z3351⟩,⟨(R u71 Z749 71),(R u30 Z1517 30),Z2418,Z3696⟩,⟨Z889,Z1724,Z2647,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4028,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R Z1761 u97 97),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z369 71),Z4160,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1103,Z2055,(R u57 Z3117 57)⟩,⟨(R Z598 u74 74),(R (R (R Z1363 u25 25) u28 28) u155 155),Z2340,Z3445⟩,⟨Z780,Z1564,Z2480,Z3824⟩⟩,⟨⟨⟨Z159,Z4050,Z159,Z159⟩,(R Z964 u67 67),(R (R Z1839 u44 44) u164 164),(R Z2777 u56 56)⟩,⟨Z454,(R u7 Z1145 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3231⟩,⟨(R u30 Z668 30),(R Z1442 u124 124),Z2366,Z3550⟩,⟨Z804,Z1588,Z2560,Z3959⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z4075 u56 56) u120 120),(R Z190 u67 67),(R Z190 u67 67)⟩,Z997,Z1868,Z2824⟩,⟨Z512,Z1187,Z2203,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u7 Z716 7),(R u30 Z1505 30),Z2385,Z3645⟩,⟨Z871,Z1649,Z2607,Z3980⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4138,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1047 u5 5),(R u37 Z1913 37),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨Z551,(R u121 (R u89 Z1268 89) 121),Z2267,Z3382⟩,⟨Z759,(R u30 Z1521 30),(R Z2430 u103 103),Z3743⟩,⟨Z895,Z1729,(R u60 Z2655 60),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4011,(R u1 Z6 1),(R u1 Z6 1)⟩,Z903,(R Z1737 u33 33),Z2663⟩,⟨⟨(R u7 Z339 7),Z4145,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1064,(R u101 Z1937 101),(R u57 Z3010 57)⟩,⟨Z577,(R u121 (R u89 Z1277 89) 121),(R u37 Z2278 37),Z3390⟩,⟨Z769,(R u30 Z1526 30),Z2444,Z3753⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,Z928,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2729 101)⟩,⟨(R (R Z410 u25 25) u137 137),Z1118,(R u57 Z2074 57),(R u30 Z3178 30)⟩,⟨Z626,(R Z1392 u123 123),Z2345,Z3472⟩,⟨Z791,Z1571,Z2486,Z3939⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4059,(R Z164 u3 3),(R Z164 u3 3)⟩,Z973,Z1847,Z2797⟩,⟨Z459,(R u71 Z1163 71),(R (R (R Z2167 u74 74) u105 105) u122 122),(R (R Z3236 u64 64) u191 191)⟩,⟨Z687,(R u30 Z1451 30),Z2371,Z3602⟩,⟨(R u1 Z827 1),Z1605,(R (R Z2567 u58 58) u178 178),Z3964⟩⟩,⟨⟨⟨Z287,Z4107,Z287,Z287⟩,Z1008,(R u101 Z1891 101),Z2850⟩,⟨Z522,(R Z1205 u56 56),(R Z2221 u123 123),Z3321⟩,⟨(R u71 Z733 71),(R u30 Z1510 30),Z2394,Z3665⟩,⟨Z878,(R Z1654 u94 94),(R Z2619 u179 179),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4017,(R u65 Z22 65),(R u65 Z22 65)⟩,Z907,Z1753,Z2683⟩,⟨⟨(R u7 Z343 7),Z4151,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1076,(R u101 Z1941 101),(R u57 Z3014 57)⟩,⟨Z591,(R u30 Z1305 30),(R u101 Z2317 101),Z3417⟩,⟨Z773,Z1556,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3767⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z943 u3 3),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2753⟩,⟨Z444,(R Z1126 u94 94),Z2117,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z632,Z1425,Z2354,Z3500⟩,⟨Z797,Z1580,(R u57 Z2497 57),Z3944⟩⟩,⟨⟨⟨Z182,Z4064,Z182,Z182⟩,Z982,Z1854,(R Z2801 u120 120)⟩,⟨Z493,(R u71 Z1172 71),Z2185,(R Z3261 u125 125)⟩,⟨(R (R Z703 u74 74) u94 94),Z1487,Z2375,Z3610⟩,⟨(R u89 (R u65 Z845 65) 89),Z1614,(R (R Z2589 u113 113) u122 122),Z3972⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4112,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1020,Z1905,(R (R Z2857 u103 103) u120 120)⟩,⟨Z529,Z1213,Z2253,Z3325⟩,⟨(R u71 Z745 71),(R u30 Z1514 30),Z2409,Z3689⟩,⟨Z883,(R Z1658 u94 94),(R Z2643 u113 113),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,Z912,Z1758,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 Z362 71),Z4156,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1091 30),Z2029,(R u57 Z3111 57)⟩,⟨(R Z595 u74 74),Z1341,Z2332,Z3430⟩,⟨Z777,Z1560,Z2468,Z3820⟩⟩,⟨⟨⟨Z156,(R (R Z4046 u56 56) u120 120),Z156,Z156⟩,Z950,Z1822,Z2771⟩,⟨Z451,(R u7 Z1137 7),Z2135,Z3211⟩,⟨(R Z651 u69 69),Z1432,Z2361,Z3521⟩,⟨Z801,Z1584,(R Z2511 u33 33),Z3954⟩⟩,⟨⟨⟨Z186,Z4072,Z186,Z186⟩,(R (R Z994 u28 28) u148 148),Z1865,Z2806⟩,⟨Z503,Z1182,(R (R Z2194 u44 44) u171 171),Z3300⟩,⟨(R u7 Z710 7),(R u30 Z1502 30),Z2381,Z3635⟩,⟨Z865,Z1639,Z2594,(R (R Z3976 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4134,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1028,(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨Z546,Z1225,Z2260,Z3353⟩,⟨(R u71 Z751 71),(R u30 Z1518 30),Z2420,Z3701⟩,⟨Z891,Z1726,(R u60 Z2649 60),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4029,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,(R Z1763 u97 97),(R u37 Z2712 37)⟩,⟨⟨Z386,(R (R Z4163 u56 56) u120 120),Z386,Z386⟩,Z1105,(R (R Z2058 u103 103) u120 120),(R u57 Z3118 57)⟩,⟨Z599,(R (R (R Z1364 u25 25) u28 28) u155 155),Z2341,Z3446⟩,⟨Z785,Z1565,Z2482,Z3825⟩⟩,⟨⟨⟨Z160,Z4053,Z160,Z160⟩,(R Z966 u67 67),(R (R Z1840 u44 44) u164 164),Z2784⟩,⟨Z455,(R u7 Z1146 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u30 Z671 30),(R Z1443 u124 124),Z2367,Z3551⟩,⟨Z809,Z1589,(R (R Z2562 u58 58) u178 178),Z3960⟩⟩,⟨⟨⟨Z264,Z4077,Z264,Z264⟩,Z999,Z1870,(R (R Z2829 u39 39) u56 56)⟩,⟨(R Z514 u3 3),Z1193,(R (R Z2217 u105 105) u123 123),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 Z722 7),(R u30 Z1506 30),Z2386,Z3647⟩,⟨Z873,Z1650,Z2613,Z3981⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4140,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,(R Z1931 u166 166),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u121 (R u89 Z1270 89) 121),(R Z2270 u124 124),Z3384⟩,⟨Z762,(R u30 Z1522 30),(R Z2432 u103 103),Z3746⟩,⟨Z897,Z1730,(R u60 Z2656 60),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4012,(R u1 Z15 1),(R u1 Z15 1)⟩,Z904,Z1750,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z340 7),Z4147,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1072 u69 69),(R u101 Z1938 101),(R u57 Z3011 57)⟩,⟨Z579,(R u121 (R u89 Z1279 89) 121),(R u37 Z2291 37),Z3412⟩,⟨Z770,Z1553,Z2450,Z3754⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z932,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2736 101)⟩,⟨(R u65 Z424 65),Z1121,(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z628,Z1421,Z2346,Z3473⟩,⟨Z794,Z1572,Z2487,Z3941⟩⟩,⟨⟨⟨Z178,Z4060,Z178,Z178⟩,Z976,Z1848,Z2798⟩,⟨Z460,(R u71 Z1165 71),(R (R (R Z2168 u74 74) u105 105) u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z699 u74 74) u94 94),(R u30 Z1457 30),Z2372,Z3603⟩,⟨(R (R Z833 u25 25) u145 145),Z1606,Z2579,Z3965⟩⟩,⟨⟨⟨Z290,Z4108,Z290,Z290⟩,Z1013,(R u101 Z1892 101),(R (R Z2853 u103 103) u120 120)⟩,⟨Z523,(R Z1206 u56 56),(R (R Z2222 u105 105) u123 123),Z3322⟩,⟨(R u71 Z739 71),(R u30 Z1511 30),Z2401,Z3666⟩,⟨Z879,(R Z1655 u94 94),Z2626,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z908,Z1754,Z2689⟩,⟨⟨(R u7 Z344 7),Z4152,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1078 30),Z2011,(R u57 Z3015 57)⟩,⟨Z592,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3424⟩,⟨Z774,Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3774⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4043,(R Z87 u74 74),(R Z87 u74 74)⟩,Z945,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2758⟩,⟨Z446,(R Z1127 u94 94),Z2122,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z635,Z1426,Z2356,Z3501⟩,⟨Z798,Z1581,(R u57 Z2499 57),Z3945⟩⟩,⟨⟨⟨Z183,Z4067,Z183,Z183⟩,Z989,Z1858,(R Z2802 u120 120)⟩,⟨Z494,(R u71 Z1174 71),Z2188,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z704 u74 74) u94 94),(R u89 Z1490 89),Z2376,Z3611⟩,⟨(R u65 Z849 65),(R u30 Z1620 30),(R (R Z2591 u113 113) u122 122),Z3973⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4113,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1021,(R u37 Z1906 37),(R u57 Z2919 57)⟩,⟨Z538,Z1219,Z2254,Z3327⟩,⟨(R u71 Z746 71),(R u30 Z1515 30),Z2411,Z3690⟩,⟨Z884,Z1712,(R (R Z2644 u113 113) u123 123),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,Z913,(R Z1759 u97 97),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 Z366 71),Z4157,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 Z1094 30),(R (R Z2034 u39 39) u56 56),(R u57 Z3112 57)⟩,⟨(R Z596 u74 74),Z1358,Z2333,Z3441⟩,⟨Z778,Z1562,Z2473,Z3821⟩⟩,⟨⟨⟨Z157,Z4048,Z157,Z157⟩,Z952,Z1825,Z2772⟩,⟨Z452,(R u7 Z1139 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3225⟩,⟨Z652,Z1434,Z2362,Z3524⟩,⟨Z802,Z1585,Z2541,(R (R Z3956 u56 56) u120 120)⟩⟩,⟨⟨⟨Z187,Z4073,Z187,Z187⟩,(R (R Z995 u28 28) u148 148),Z1866,Z2817⟩,⟨Z505,Z1183,(R (R Z2195 u44 44) u171 171),Z3306⟩,⟨(R u7 Z713 7),(R u30 Z1503 30),Z2382,Z3641⟩,⟨Z866,Z1641,Z2600,Z3978⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4135,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1041,(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨Z547,(R Z1231 u120 120),Z2262,Z3359⟩,⟨Z754,(R u30 Z1519 30),Z2421,Z3703⟩,⟨Z892,Z1727,Z2650,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4030 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1765,(R u37 Z2714 37)⟩,⟨⟨Z387,(R (R Z4164 u56 56) u120 120),Z387,Z387⟩,Z1106,(R (R Z2061 u103 103) u120 120),(R u57 Z3123 57)⟩,⟨(R Z621 u5 5),(R (R (R Z1365 u25 25) u28 28) u155 155),Z2342,Z3449⟩,⟨Z787,Z1566,Z2483,Z3854⟩⟩,⟨⟨⟨Z161,Z4056,Z161,Z161⟩,(R Z967 u67 67),(R (R Z1842 u44 44) u164 164),Z2786⟩,⟨Z456,(R u7 Z1148 7),Z2154,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z674 u142 142),(R Z1444 u124 124),Z2368,Z3598⟩,⟨(R u1 Z814 1),Z1592,(R (R Z2563 u58 58) u178 178),Z3961⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4078,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1002,(R u37 Z1876 37),Z2843⟩,⟨(R Z515 u3 3),Z1194,(R Z2218 u105 105),Z3317⟩,⟨(R u7 Z723 7),(R u30 Z1507 30),Z2388,Z3651⟩,⟨Z875,Z1651,(R Z2615 u179 179),Z3982⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4141,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1053,(R u101 Z1933 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u121 (R u89 Z1271 89) 121),(R Z2274 u124 124),Z3385⟩,⟨Z764,(R u30 Z1523 30),Z2435,Z3749⟩,⟨Z899,Z1732,Z2657,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4013 u56 56) u120 120),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z905,Z1751,Z2676⟩,⟨⟨(R u7 Z341 7),Z4148,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1074 u69 69),(R u101 Z1939 101),(R u57 Z3012 57)⟩,⟨Z581,(R u121 (R u89 Z1280 89) 121),(R u101 Z2304 101),Z3413⟩,⟨Z771,Z1554,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3755⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,Z935,Z1799,(R u101 Z2742 101)⟩,⟨Z441,(R Z1123 u94 94),(R u57 Z2080 57),Z3198⟩,⟨Z629,Z1422,Z2348,Z3488⟩,⟨Z795,Z1574,(R u57 Z2490 57),Z3942⟩⟩,⟨⟨⟨Z179,(R (R Z4061 u56 56) u120 120),Z179,Z179⟩,Z977,Z1851,Z2799⟩,⟨Z461,(R u71 Z1167 71),(R (R Z2169 u74 74) u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z701 u74 74) u94 94),(R (R Z1473 u25 25) u157 157),Z2373,Z3604⟩,⟨(R u65 Z840 65),(R u30 Z1608 30),Z2586,Z3968⟩⟩,⟨⟨⟨Z291,Z4109,Z291,Z291⟩,Z1017,(R u101 Z1901 101),(R (R Z2855 u103 103) u120 120)⟩,⟨Z525,Z1209,Z2250,Z3323⟩,⟨(R u71 Z740 71),(R u30 Z1512 30),(R Z2404 u39 39),Z3668⟩,⟨Z880,(R Z1656 u94 94),(R (R Z2641 u113 113) u123 123),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4019,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z909,Z1755,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R Z360 u136 136),Z4153,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u30 Z1087 30),Z2022,(R u57 Z3106 57)⟩,⟨(R Z593 u74 74),(R u89 Z1316 89),Z2329,Z3425⟩,⟨Z775,Z1558,Z2464,Z3810⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z947,Z1818,Z2760⟩,⟨Z447,(R Z1128 u94 94),Z2124,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z641,Z1428,Z2358,Z3505⟩,⟨Z799,Z1582,(R u57 Z2503 57),Z3948⟩⟩,⟨⟨⟨Z184,Z4070,Z184,Z184⟩,(R (R Z991 u28 28) u148 148),Z1861,(R Z2803 u120 120)⟩,⟨Z496,(R u71 Z1175 71),(R (R Z2191 u44 44) u171 171),Z3293⟩,⟨Z705,(R (R Z1497 u94 94) u125 125),Z2378,Z3613⟩,⟨(R u89 (R u65 Z851 65) 89),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2592 u113 113) u122 122),Z3974⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4132,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1022,(R u37 Z1907 37),(R u57 Z2920 57)⟩,⟨(R Z540 u67 67),Z1220,Z2256,Z3328⟩,⟨(R u71 Z748 71),(R u30 Z1516 30),Z2414,Z3691⟩,⟨Z887,Z1723,(R (R Z2646 u113 113) u123 123),(R (R Z3995 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4027,(R u1 Z39 1),(R u1 Z39 1)⟩,Z916,(R Z1760 u97 97),Z2700⟩,⟨⟨(R u71 Z368 71),(R (R Z4158 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1099 u150 150),Z2048,(R u57 Z3116 57)⟩,⟨Z597,(R (R (R Z1362 u25 25) u28 28) u155 155),Z2335,Z3443⟩,⟨Z779,Z1563,Z2475,Z3823⟩⟩,⟨⟨⟨Z158,Z4049,Z158,Z158⟩,Z961,Z1831,(R Z2776 u56 56)⟩,⟨Z453,(R u7 Z1143 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3226⟩,⟨(R u30 Z664 30),Z1437,Z2365,Z3545⟩,⟨Z803,Z1586,Z2547,Z3958⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4074,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R Z996 u28 28) u148 148),Z1867,Z2821⟩,⟨Z509,Z1184,Z2201,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z714 7),(R u30 Z1504 30),Z2383,Z3644⟩,⟨Z868,Z1642,Z2606,Z3979⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4136 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1046 u5 5),(R u37 Z1912 37),(R u57 Z2926 57)⟩,⟨Z548,(R u121 (R u89 Z1265 89) 121),Z2264,Z3373⟩,⟨Z758,(R u30 Z1520 30),(R Z2429 u103 103),Z3742⟩,⟨Z894,Z1728,Z2651,Z4001⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4032,(R Z61 u130 130),(R Z61 u130 130)⟩,Z922,Z1773,(R u37 Z2716 37)⟩,⟨⟨(R u1 Z389 1),Z4167,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1112,(R u57 Z2067 57),Z3158⟩,⟨(R Z623 u5 5),(R u89 Z1381 89),Z2343,Z3469⟩,⟨Z788,Z1568,Z2484,Z3866⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4057,(R Z162 u3 3),(R Z162 u3 3)⟩,Z970,(R (R Z1843 u44 44) u164 164),Z2788⟩,⟨Z457,(R u7 Z1149 7),(R (R Z2164 u105 105) u122 122),(R (R Z3234 u64 64) u191 191)⟩,⟨Z680,(R Z1445 u124 124),Z2369,Z3599⟩,⟨(R u1 Z821 1),Z1594,(R (R Z2565 u58 58) u178 178),Z3962⟩⟩,⟨⟨⟨Z284,Z4105,Z284,Z284⟩,Z1005,(R u37 Z1885 37),Z2845⟩,⟨(R Z519 u3 3),Z1196,(R (R Z2219 u105 105) u123 123),Z3318⟩,⟨(R u7 Z725 7),(R u30 Z1508 30),Z2389,Z3661⟩,⟨Z876,Z1652,(R Z2616 u179 179),Z3983⟩⟩,⟨⟨⟨Z334,Z4142,Z334,Z334⟩,Z1054,(R u101 Z1934 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u121 (R u89 Z1274 89) 121),(R Z2275 u124 124),Z3386⟩,⟨Z765,(R u30 Z1524 30),Z2437,Z3750⟩,⟨Z901,(R Z1734 u33 33),(R u60 Z2661 60),Z4009⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478454 ok2478454)
