import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1717932 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473717) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 16912449603) (lf 123708011454609) (lf 123708011454609)) (lf 9298023808194401632412) (lf 15369789603)) (node (node (lf 95118293049477) (lf 3457381) (lf 95118293049477) (lf 95118293049477)) (lf 100617059377319) (lf 125908377182341) (lf 13429720636300764741676)) (node (node (lf 46732801187861) (lf 15033171975) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486564) (lf 15101206733) (lf 1900760)) (node (node (lf 102815008792731) (lf 13892943916) (lf 102815008792731) (lf 102815008792731)) (lf 1482805) (lf 1810525) (lf 3482023))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 15436734566) (lf 15235080355) (lf 15235080355)) (lf 4228309023) (lf 1044961022799544484)) (node (node (lf 1433759) (lf 3342703) (lf 1433759) (lf 1433759)) (lf 89464347790445215167578120) (lf 647245) (lf 139104127393965)) (node (node (lf 117108525670533) (lf 13087473688) (lf 117108525670533) (lf 117108525670533)) (lf 11745452199) (lf 51132995624981) (lf 1135045110511911098)) (node (node (lf 121506840682645) (lf 125356405981236) (lf 121506840682645) (lf 121506840682645)) (lf 34638307581975) (lf 105181121531399715726917660) (lf 3326223))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (lf 29140078338053) (lf 1441187619047604256) (lf 1071984270166769830)) (node (node (lf 11879587985) (lf 3539325) (lf 11879587985) (lf 11879587985)) (lf 10994736881380318609451) (lf 1679437) (lf 17248886961)) (node (node (lf 10671562903) (lf 13087506460) (lf 10671562903) (lf 10671562903)) (lf 11879702701) (lf 14564352151) (lf 1139548160517701820)) (node (node (lf 10805829787) (lf 12482797626) (lf 10805829787) (lf 10805829787)) (lf 11585104751532957843482) (lf 9298167940976811278492) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3244381) (lf 40134926082057) (lf 40134926082057)) (lf 125906229502117) (lf 1614019) (lf 1908905)) (node (node (lf 12013756563) (lf 12080701492) (lf 12013756563) (lf 12013756563)) (lf 11068262641749675245580) (lf 15906480269) (lf 679987)) (node (node (lf 10330573015638421454856) (lf 11274879016) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3557187603) (lf 1777817) (lf 2105569)) (node (node (lf 18143888220177) (lf 123158187999296) (lf 18143888220177) (lf 18143888220177)) (lf 139100906021045) (lf 12986944728738600517712) (lf 3424553)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 14227767368) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4362592315) (lf 1876069)) (node (node (lf 253969) (lf 3408231) (lf 253969) (lf 253969)) (lf 8486285992611741450374) (lf 12027628456416746422278) (lf 139104127639781)) (node (node (lf 86321931657363) (lf 15435874311) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 1728595) (lf 8389615723)) (node (node (lf 120409073868947) (lf 126455380754476) (lf 120409073868947) (lf 120409073868947)) (lf 1387137825643986964) (lf 68725718605909) (lf 3383707))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 125358553464916) (lf 1351717) (lf 1351717)) (lf 106115691372719) (lf 61029942616103)) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (lf 128104447402149) (lf 876611) (lf 7449960495)) (node (node (lf 7822230220957885309074) (lf 116558433779736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16040583343) (lf 12544200349672429731908) (lf 208915598884956)) (node (node (lf 8117414157133615939732) (lf 105565330604086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11437512780695877238806) (lf 139103053766813) (lf 3178773))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (lf 95119098552483) (lf 141300197728417) (lf 57731273269289)) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (lf 102815948431523) (lf 6241755205) (lf 1153052362329948336)) (node (node (lf 6715326495144419672198) (lf 116558702215196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879686313) (lf 118761350283414) (lf 7986733119)) (node (node (lf 12819095707) (lf 13893058618) (lf 12819095707) (lf 12819095707)) (lf 7010609527555859234970) (lf 6510338079) (lf 3326235))) (node (node (node (lf 684626317392527492) (lf 3318163) (lf 684626317392527492) (lf 684626317392527492)) (lf 8412490009117514285188) (lf 1613893) (lf 7315742763)) (node (node (lf 46730922074131) (lf 12483354682) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292645) (lf 647239) (lf 2056371)) (node (node (lf 119307280490633) (lf 123156577386536) (lf 119307280490633) (lf 119307280490633)) (lf 3959840803) (lf 1794139) (lf 3162371)) (node (node (lf 53328528777233) (lf 589891) (lf 53328528777233) (lf 53328528777233)) (lf 106115557138605) (lf 141302345490593) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 16912449608) (lf 2886000675) (lf 2886000675)) (lf 4362592303) (lf 13134550210374361710628)) (node (node (lf 647215) (lf 3178861) (lf 647215) (lf 647215)) (lf 22542605918217) (lf 44535120453641) (lf 15906676941)) (node (node (lf 117108525670547) (lf 85772107743256) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 1745107) (lf 1007707)) (node (node (lf 18143888187405) (lf 105565196386356) (lf 18143888187405) (lf 18143888187405)) (lf 103915996881045) (lf 53332555767837) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 126458870415456) (lf 29140078338083) (lf 29140078338083)) (lf 864796144299262110) (lf 108203214782563847118798886)) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (lf 1044931881915957384) (lf 1794253) (lf 16040943791)) (node (node (lf 17044108140563) (lf 138548666662936) (lf 17044108140563) (lf 17044108140563)) (lf 35737416622121) (lf 12544200349672429617172) (lf 139105067180253)) (node (node (lf 1302559) (lf 12214460470) (lf 1302559) (lf 1302559)) (lf 104465887019158) (lf 139103322218653) (lf 3227927))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (lf 125905692565667) (lf 9445602264933595480224) (lf 15638257893)) (node (node (lf 1812127763) (lf 10201653272) (lf 1812127763) (lf 1812127763)) (lf 837765199746654370) (lf 14832771277) (lf 974947)) (node (node (lf 18143619768329) (lf 138548935098396) (lf 18143619768329) (lf 18143619768329)) (lf 12953460905) (lf 53332287332425) (lf 1720442135784439870)) (node (node (lf 14966841503) (lf 126456320278586) (lf 14966841503) (lf 14966841503)) (lf 9224218816401005428890) (lf 1008928926708908190) (lf 3522845))) (node (node (node (lf 24740957921293) (lf 3440993) (lf 24740957921293) (lf 24740957921293)) (lf 56627600613411) (lf 46734143692805) (lf 9224444023324234498218)) (node (node (lf 15944596496389) (lf 1597575) (lf 15944596496389) (lf 15944596496389)) (lf 130303739125925) (lf 1695943) (lf 137454121795762)) (node (node (lf 972865490711134344) (lf 98967589650476) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148170915) (lf 6376087635) (lf 3252619)) (node (node (lf 53330676293657) (lf 14227767363) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472877) (lf 9445746396616225063072) (lf 3457325)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 15034081376) (lf 11476967587) (lf 11476967587)) (lf 4228341815) (lf 130307766132901)) (node (node (lf 1433745) (lf 3244399) (lf 1433745) (lf 1433745)) (lf 26940786647049) (lf 99135754527527676485877828) (lf 15906480301)) (node (node (lf 99516071190661) (lf 100065759117336) (lf 99516071190661) (lf 99516071190661)) (lf 11879702699) (lf 1728659) (lf 16980599003)) (node (node (lf 121506840682651) (lf 12080242740) (lf 121506840682651) (lf 121506840682651)) (lf 846776247694688404) (lf 51132995575837) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 138553901154406) (lf 55528357437477) (lf 55528357437477)) (lf 35738356162593) (lf 131407143526599)) (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 32438613270563) (lf 1794243) (lf 17248919785)) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 35737416572945) (lf 990910679573217476) (lf 139104127525053)) (node (node (lf 2080595991) (lf 125356540198966) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 139103053652125) (lf 3408153))) (node (node (node (lf 40134925950981) (lf 3424597) (lf 40134925950981) (lf 40134925950981)) (lf 99517145063557) (lf 565315) (lf 15638257833)) (node (node (lf 10403094675) (lf 11275395112) (lf 10403094675) (lf 10403094675)) (lf 1417261) (lf 15906480325) (lf 1007699)) (node (node (lf 10330320810210796666888) (lf 102265856147496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1466419) (lf 15101272277) (lf 17249050849)) (node (node (lf 53328528793629) (lf 12885491776) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187741) (lf 53332690051105) (lf 3309863))) (node (node (node (lf 9887797121270329483268) (lf 3539297) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540203047) (lf 55531042021381) (lf 68726792478765)) (node (node (lf 46730922074117) (lf 1105999) (lf 46730922074117) (lf 46730922074117)) (lf 130304007577765) (lf 53331750395977) (lf 17248887001)) (node (node (lf 32437539397651) (lf 11543273516) (lf 32437539397651) (lf 32437539397651)) (lf 12282388627) (lf 16846135515) (lf 3326211)) (node (node (lf 106113677893785) (lf 15301640259) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 6778806307) (lf 3309873))))) (node (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 8264866511433774596240) (lf 16913031292) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 15772475619)) (node (node (lf 112711552966797) (lf 3506533) (lf 112711552966797) (lf 112711552966797)) (lf 127005875314855) (lf 954875284410613892) (lf 15906726117)) (node (node (lf 46732801122309) (lf 15033491552) (lf 46732801122309) (lf 46732801122309)) (lf 8707709976289488486540) (lf 14027432081) (lf 17181769944)) (node (node (lf 102814874558611) (lf 116559775957036) (lf 102814874558611) (lf 102814874558611)) (lf 1387137825643986964) (lf 53332555817045) (lf 3514795))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 16912449615) (lf 12013887651) (lf 12013887651)) (lf 106115691405495) (lf 1062975421309026468)) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (lf 10920940888539839889416) (lf 876621) (lf 9298226494919463764140)) (node (node (lf 117110136348821) (lf 10201137176) (lf 117110136348821) (lf 117110136348821)) (lf 12819226795) (lf 46734814781461) (lf 2072701)) (node (node (lf 121508719763613) (lf 126455917625396) (lf 121508719763613) (lf 121508719763613)) (lf 11437260579116744491030) (lf 123709890977949) (lf 3457297))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (lf 55528894341157) (lf 1441187619047604256) (lf 1908841)) (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (lf 10994736881380184383522) (lf 5436448837) (lf 1153052362330144976)) (node (node (lf 12282175639) (lf 10469572636) (lf 12282175639) (lf 12282175639)) (lf 11879702697) (lf 14564253847) (lf 1153060608667254972)) (node (node (lf 10805829783) (lf 13087752250) (lf 10805829783) (lf 10805829783)) (lf 94905178124557991190806554) (lf 9298167940976408625308) (lf 3195163))) (node (node (node (lf 79791760605864921497911300) (lf 3277149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125905692565637) (lf 1630403) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 12214255623) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11068532859376786292772) (lf 8707854109071898083468) (lf 13651140118577370775602)) (node (node (lf 10330573015638421438472) (lf 11274936360) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3959873587) (lf 15101272277) (lf 2105537)) (node (node (lf 35736342732825) (lf 125357211287616) (lf 35736342732825) (lf 35736342732825)) (lf 103916399599773) (lf 12986944728738600517664) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 15033172040) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356211759) (lf 59930430971941)) (node (node (lf 385041) (lf 3457383) (lf 385041) (lf 385041)) (lf 8486322024707295297670) (lf 12027736546106338197510) (lf 130307900350637)) (node (node (lf 99516071190675) (lf 15436144742) (lf 99516071190675) (lf 99516071190675)) (lf 3288719403) (lf 6107603027) (lf 8389615707)) (node (node (lf 981871590655615122) (lf 138550008840236) (lf 981871590655615122) (lf 981871590655615122)) (lf 1387137825643986964) (lf 68725718605853) (lf 3178761))) (node (node (node (lf 78582687194285503361908741) (lf 3211591) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 24741763391523) (lf 126458065109076) (lf 24741763391523) (lf 24741763391523)) (lf 106115691372703) (lf 61029808136231)) (node (node (lf 1140957193) (lf 3539315) (lf 1140957193) (lf 1140957193)) (lf 128104447402121) (lf 12175328519692063703106) (lf 7449927727)) (node (node (lf 7822230218758660702340) (lf 123155503644696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1450033) (lf 12544200349672429731860) (lf 1711436586065690716)) (node (node (lf 8117414157133615939724) (lf 12214362166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11437512784544503480342) (lf 139103322218709) (lf 3195157))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (lf 99517145063587) (lf 869299194305052832) (lf 57731139051561)) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (lf 129205167038635) (lf 5167947789) (lf 1153052362061512880)) (node (node (lf 1253401) (lf 123155772080156) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 122060287819926) (lf 7449862207)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 9224227824150620029098) (lf 12913153249393756454942) (lf 3391773))) (node (node (node (lf 756683911430455428) (lf 3342687) (lf 756683911430455428) (lf 756683911430455428)) (lf 8412526037914533249156) (lf 46734412161093) (lf 7449960491)) (node (node (lf 29139004465171) (lf 12885426183) (lf 29139004465171) (lf 29139004465171)) (lf 130304007577771) (lf 778319) (lf 1859795)) (node (node (lf 7969714099905612644488) (lf 125355600674856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 6376104027) (lf 3187075)) (node (node (lf 53330676293661) (lf 1597512) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 9445746397716005191888) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 14227767375) (lf 6644129827) (lf 6644129827)) (lf 4362592287) (lf 13134568224772871192612)) (node (node (lf 9961593105864873607174) (lf 3309933) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 57727112241189) (lf 57729796874309) (lf 15906676909)) (node (node (lf 117110136283283) (lf 92369177608216) (lf 117110136283283) (lf 117110136283283)) (lf 7449468971) (lf 14698586323) (lf 1007675)) (node (node (lf 51129505521685) (lf 12080144436) (lf 51129505521685) (lf 51129505521685)) (lf 103366241173668) (lf 68725987057741) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 138553498501216) (lf 55528894275619) (lf 55528894275619)) (lf 864796144030826654) (lf 108203214755541699262988326)) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (lf 1044931881915941000) (lf 1925325) (lf 1076488969238724782)) (node (node (lf 30238247673875) (lf 92369446043676) (lf 30238247673875) (lf 30238247673875)) (lf 35737416605737) (lf 121510599237781) (lf 139105067180221)) (node (node (lf 2214846487) (lf 13893025846) (lf 2214846487) (lf 2214846487)) (lf 100617260679318) (lf 139103053717709) (lf 3277079))) (node (node (node (lf 1122313) (lf 3227987) (lf 1122313) (lf 1122313)) (lf 125906229436579) (lf 1153027620231053472) (lf 128108608659625)) (node (node (lf 5570224147) (lf 10469212167) (lf 5570224147) (lf 5570224147)) (lf 1053937981860438178) (lf 15906513101) (lf 974931)) (node (node (lf 48930482233367) (lf 94569274638376) (lf 48930482233367) (lf 48930482233367)) (lf 11879653521) (lf 53332287332377) (lf 1720442135247568958)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 9224227823600260169882) (lf 1843297) (lf 3391779))) (node (node (node (lf 24740957888517) (lf 3473761) (lf 24740957888517) (lf 24740957888517)) (lf 30239724216359) (lf 55530236715013) (lf 1941613)) (node (node (lf 29139004497941) (lf 589831) (lf 29139004497941) (lf 29139004497941)) (lf 130304812884139) (lf 1827023) (lf 974951)) (node (node (lf 972865490711117960) (lf 100067101294636) (lf 972865490711117960) (lf 972865490711117960)) (lf 12148170899) (lf 6376087579) (lf 3260675)) (node (node (lf 53330676293649) (lf 14228676692) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472861) (lf 1859683) (lf 3522861)))) (node (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013838499) (lf 15301640271) (lf 12013838499) (lf 12013838499)) (lf 4228341807) (lf 128108474179749)) (node (node (lf 1695889) (lf 3260783) (lf 1695889) (lf 1695889)) (lf 57727649128457) (lf 99135754527523827993837576) (lf 139104127590605)) (node (node (lf 117108257235077) (lf 102264782405656) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 14698569875) (lf 16980598971)) (node (node (lf 121506572230805) (lf 13893009460) (lf 121506572230805) (lf 121506572230805)) (lf 103366241058964) (lf 68725718556701) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3490121) (lf 11074183301) (lf 11074183301)) (lf 29139809902597) (lf 1441187619047604256) (lf 1071984270166999238)) (node (node (lf 10805715085) (lf 3441021) (lf 10805715085) (lf 10805715085)) (lf 58826892337187) (lf 1925315) (lf 15906709713)) (node (node (lf 87421443301523) (lf 102265050841116) (lf 87421443301523) (lf 87421443301523)) (lf 11215841098488869093392) (lf 990910679573217428) (lf 1153060609606910172)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 9298167940976811344076) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3473749) (lf 22541666230281) (lf 22541666230281)) (lf 125906229469349) (lf 581699) (lf 1908965)) (node (node (lf 12013707411) (lf 11543085063) (lf 12013707411) (lf 12013707411)) (lf 59926672416811) (lf 13758931085) (lf 1007667)) (node (node (lf 84628054144109948558278664) (lf 105564391079976) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3691421747) (lf 1777877) (lf 17249050817)) (node (node (lf 35736342749209) (lf 12885549120) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 53332690018337) (lf 3326247))) (node (node (node (lf 9887797121271134789636) (lf 3375461) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 88859811084653856798556166) (lf 97926681079912863791333380) (lf 68726792429645)) (node (node (lf 46732801155093) (lf 1695879) (lf 46732801155093) (lf 46732801155093)) (lf 130304812916909) (lf 53331750395921) (lf 17181769944)) (node (node (lf 50031738724379) (lf 13087637548) (lf 50031738724379) (lf 50031738724379)) (lf 12550824099) (lf 14832853147) (lf 3350935)) (node (node (lf 106113677893777) (lf 15302418532) (lf 106113677893777) (lf 106113677893777)) (lf 139100905906333) (lf 6913024035) (lf 3375413))))) (node (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 8265006124671624773784) (lf 647240) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738356244535) (lf 15504007331)) (node (node (lf 918828891648401540) (lf 3539301) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875298467) (lf 1026932878448541828) (lf 16980484331)) (node (node (lf 83417800140907063963435012) (lf 15301640199) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8707709974640019669132) (lf 15101206673) (lf 2056315)) (node (node (lf 120409073885339) (lf 123156845821996) (lf 120409073885339) (lf 120409073885339)) (lf 169328347856932) (lf 68725987057755) (lf 3522821))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 16913129596) (lf 15235113123) (lf 15235113123)) (lf 106115691405487) (lf 1062977070777794724)) (node (node (lf 1695919) (lf 3359091) (lf 1695919) (lf 1695919)) (lf 10920940892388331929608) (lf 745551) (lf 1957999)) (node (node (lf 117110136283269) (lf 10201194520) (lf 117110136283269) (lf 117110136283269)) (lf 16040452267) (lf 48933972254741) (lf 1711436586065690716)) (node (node (lf 6936696433977169445004) (lf 138550545711156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11437512784544503578662) (lf 139103053766869) (lf 3490065))) (node (node (node (lf 188423) (lf 3260747) (lf 188423) (lf 188423)) (lf 55528894275589) (lf 175926222913568) (lf 57731273498697)) (node (node (lf 14027202705) (lf 3383707) (lf 14027202705) (lf 14027202705)) (lf 10994736881380318601250) (lf 6241787981) (lf 1153052362330144944)) (node (node (lf 12282159251) (lf 10469629980) (lf 12282159251) (lf 12282159251)) (lf 12953460911) (lf 122060287918278) (lf 8255299679)) (node (node (lf 12819112095) (lf 12482838586) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 1826911) (lf 3244315))) (node (node (node (lf 92918464454789) (lf 3342685) (lf 92918464454789) (lf 92918464454789)) (lf 125906229436549) (lf 1728707) (lf 7449976939)) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (lf 11068532857727317475340) (lf 1695823) (lf 2056419)) (node (node (lf 88520954929301) (lf 13892911144) (lf 88520954929301) (lf 88520954929301)) (lf 3691405347) (lf 14564368537) (lf 17248821441)) (node (node (lf 53328528777241) (lf 126456722931776) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 12986944728738332016672) (lf 3522857)))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 15301640264) (lf 1335331) (lf 1335331)) (lf 35738356211743) (lf 13134568226422340206660)) (node (node (lf 647185) (lf 3539303) (lf 647185) (lf 647185)) (lf 1384489) (lf 1035941177349128326) (lf 139104127639725)) (node (node (lf 117108257235091) (lf 16912449543) (lf 117108257235091) (lf 117108257235091)) (lf 3288719399) (lf 5704933395) (lf 8389615675)) (node (node (lf 981886983952621714) (lf 100067638165556) (lf 981886983952621714) (lf 981886983952621714)) (lf 169328347742228) (lf 53332555767885) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 29139809902627) (lf 138552693194836) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309487) (lf 65427854647335)) (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (lf 1044931881915957412) (lf 1695949) (lf 13503516619794991923246)) (node (node (lf 7822230220957885309060) (lf 125354526933016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 26941189365801) (lf 12544182333624451366932) (lf 208915598770268)) (node (node (lf 8117414155484147122316) (lf 13087719478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 855784546461073558) (lf 123709890928797) (lf 3277077))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (lf 125905424130211) (lf 1153027620231151792) (lf 1621353597059760200)) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 129205167055019) (lf 7315628109) (lf 1153051262549885104)) (node (node (lf 18143619768341) (lf 125354795368476) (lf 18143619768341) (lf 18143619768341)) (lf 12953460909) (lf 122059885166742) (lf 1720442135784570974)) (node (node (lf 12819095703) (lf 123157785346106) (lf 12819095703) (lf 12819095703)) (lf 9224227824150620029082) (lf 15101321435) (lf 3440925))) (node (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (lf 1368103) (lf 55530505183301) (lf 15906726059)) (node (node (lf 46731190509587) (lf 12886007872) (lf 46731190509587) (lf 46731190509587)) (lf 103915460059301) (lf 909391) (lf 1859763)) (node (node (lf 972865490711134356) (lf 126455112319016) (lf 972865490711134356) (lf 972865490711134356)) (lf 12282405043) (lf 6241869907) (lf 3195139)) (node (node (lf 35736342700049) (lf 1695811) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472885) (lf 9445746397716005191840) (lf 3391789)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 87650737709102135901454371) (lf 14228774996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 34638576148527) (lf 13134568226422339960868)) (node (node (lf 1187975) (lf 3342701) (lf 1187975) (lf 1187975)) (lf 26940786663433) (lf 44535120437257) (lf 16980484301)) (node (node (lf 99516339658901) (lf 94568200896536) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 14295916691) (lf 8255266875)) (node (node (lf 10478164982626875818004) (lf 13087703092) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 103366241173652) (lf 68725987057693) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3408201) (lf 10000375941) (lf 10000375941)) (node (lf 29140078370853) (lf 126459138850916) (lf 29140078370853) (lf 29140078370853)) (lf 860289795624386718) (lf 108203214782563847118569510)) (node (node (lf 3288604689) (lf 3375485) (lf 3288604689) (lf 3288604689)) (lf 1400875) (lf 1794255) (lf 16040927409)) (node (node (lf 30238650343447) (lf 94568469331996) (lf 30238650343447) (lf 30238650343447)) (lf 26941055115281) (lf 119311307415701) (lf 141304224653533)) (node (node (lf 4228128799) (lf 116560447045686) (lf 4228128799) (lf 4228128799)) (lf 104465886920854) (lf 121510330736797) (lf 3326231))) (node (node (node (lf 22541666164741) (lf 3375445) (lf 22541666164741) (lf 22541666164741)) (lf 99517413531813) (lf 1153027620096835744) (lf 1908967)) (node (node (lf 82814444134824463330082835) (lf 10470088732) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1053944579064430763) (lf 14027432077) (lf 974899)) (node (node (lf 18143619751945) (lf 98967321215016) (lf 18143619751945) (lf 18143619751945)) (lf 12953460881) (lf 48933972287513) (lf 1720439936224313406)) (node (node (lf 18144022470681) (lf 12885450816) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187765) (lf 53332690051161) (lf 3457315))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (lf 56628540153895) (lf 55531042086981) (lf 68726792478821)) (node (node (lf 46731190542357) (lf 1105992) (lf 46731190542357) (lf 46731190542357)) (lf 103915728511141) (lf 1958095) (lf 974903)) (node (node (lf 1269787) (lf 102266124582956) (lf 1269787) (lf 1269787)) (lf 12550856883) (lf 8255135771) (lf 3285391)) (node (node (lf 106113677910173) (lf 15033172035) (lf 106113677910173) (lf 106113677910173)) (lf 103915996946589) (lf 6913040483) (lf 3457327)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 15302516836) (lf 15235063971) (lf 15235063971)) (lf 4228341791) (lf 1062977070778040516)) (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (lf 10920688686960707141640) (lf 99135754527527676485877768) (lf 139104127590573)) (node (node (lf 117110136316053) (lf 105563317338136) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 1744981) (lf 16846250171)) (node (node (lf 88521223348365) (lf 116560312827956) (lf 88521223348365) (lf 88521223348365)) (lf 1499191) (lf 68725718491165) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3539273) (lf 13221666949) (lf 13221666949)) (lf 55528894308389) (lf 175926223028272) (lf 1071984270166999206)) (node (node (lf 10805715081) (lf 3473789) (lf 10805715081) (lf 10805715081)) (lf 58827831877675) (lf 1925339) (lf 15906709681)) (node (node (lf 100615582834835) (lf 105563585773596) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 972894631594852500) (lf 1153060609606910140)) (node (node (lf 6375596055) (lf 138550679928886) (lf 6375596055) (lf 6375596055)) (lf 11585104751532957909034) (lf 8265136760400524181660) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130181) (lf 680003) (lf 15638241449)) (node (node (lf 14161191059) (lf 11543830572) (lf 14161191059) (lf 14161191059)) (lf 26941055082509) (lf 15906611405) (lf 811091)) (node (node (lf 10330573015638421454868) (lf 11274838056) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3959857203) (lf 14564368537) (lf 17249050849)) (node (node (lf 53328528793625) (lf 13893107776) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 53332689952801) (lf 3375401))) (node (node (node (lf 95117487743109) (lf 3391845) (lf 95117487743109) (lf 95117487743109)) (lf 88859811120685952352403462) (lf 125908377247941) (lf 68726792429613)) (node (node (lf 29139004465157) (lf 14227767303) (lf 29139004465157) (lf 29139004465157)) (lf 130303739076749) (lf 53331750363153) (lf 2097384)) (node (node (lf 10404368998033204142098) (lf 11543314476) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824083) (lf 16846151899) (lf 3449251)) (node (node (lf 123708011454621) (lf 15435874371) (lf 123708011454621) (lf 123708011454621)) (lf 7084401006900703232156) (lf 15504023779) (lf 3391797))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359031) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624773776) (lf 1695816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244511) (lf 15772442787)) (node (node (lf 139271) (lf 3359079) (lf 139271) (lf 139271)) (lf 6715398561535624495238) (lf 1630279) (lf 15906726061)) (node (node (lf 83418980732527781374738436) (lf 15301927012) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707709976289488437388) (lf 1008921229322190992) (lf 1024123)) (node (node (lf 102815008776339) (lf 125355869110316) (lf 102815008776339) (lf 102815008776339)) (lf 169328347856916) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 123159530176596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405471) (lf 1892455)) (node (node (lf 927837191354318982) (lf 3391859) (lf 927837191354318982) (lf 927837191354318982)) (lf 10920940892388331913224) (lf 876623) (lf 7449960551)) (node (node (lf 7822122132367603810436) (lf 13892780056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226791) (lf 51132995510293) (lf 208915598884972)) (node (node (lf 8117288054694580748428) (lf 102266795671606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11437512784544503578646) (lf 121510733455517) (lf 3490067))) (node (node (node (lf 319495) (lf 3293515) (lf 319495) (lf 319495)) (lf 88255274378863047984037892) (lf 141300197744801) (lf 57731273498665)) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082665643) (lf 7315529805) (lf 1071986469257216176)) (node (node (lf 12282224791) (lf 13892812828) (lf 12282224791) (lf 12282224791)) (lf 97318390276241) (lf 122060287918230) (lf 7986864223)) (node (node (lf 14966595743) (lf 12482895930) (lf 14966595743) (lf 14966595743)) (lf 138001528610971) (lf 6510338139) (lf 3277083))) (node (node (node (lf 92919001325701) (lf 3277151) (lf 92919001325701) (lf 92919001325701)) (lf 6641602578041397330052) (lf 1859779) (lf 7315742819)) (node (node (lf 29138736029715) (lf 12482723847) (lf 29138736029715) (lf 29138736029715)) (lf 11068532859376786243596) (lf 663631) (lf 2056403)) (node (node (lf 119307280507029) (lf 116559507521576) (lf 119307280507029) (lf 119307280507029)) (lf 3691405331) (lf 15101272217) (lf 17248821441)) (node (node (lf 35736342732817) (lf 138551351017536) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021021) (lf 12986944727638820388896) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 15435874376) (lf 2885984291) (lf 2885984291)) (lf 4362592311) (lf 13134568226422340206628)) (node (node (lf 647199) (lf 3211625) (lf 647199) (lf 647199)) (lf 26940786663461) (lf 40136939708425) (lf 16980484325)) (node (node (lf 99516339626131) (lf 16912539772) (lf 99516339626131) (lf 99516339626131)) (lf 4228259887) (lf 12470404363979179180050) (lf 1007723)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (lf 99517816152213) (lf 68725987057749) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3260743) (lf 10000343173) (lf 10000343173)) (node (lf 55528088969251) (lf 125359358771296) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309471) (lf 108203214782563847118798918)) (node (node (lf 2214731785) (lf 3449251) (lf 2214731785) (lf 2214731785)) (lf 1044928033423917192) (lf 1679555) (lf 16040943847)) (node (node (lf 1237015) (lf 126454038577176) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 12544200348022960848916) (lf 141304224768221)) (node (node (lf 8117414157133615890572) (lf 12214403126) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 104465887019174) (lf 123709890863261) (lf 3211543))) (node (node (node (lf 1368199) (lf 3260753) (lf 1368199) (lf 1368199)) (lf 99517413499043) (lf 1153027620231151776) (lf 15638257893)) (node (node (lf 3422724115) (lf 10200743943) (lf 3422724115) (lf 3422724115)) (lf 129205167022243) (lf 14027432133) (lf 1007735)) (node (node (lf 13745439023113) (lf 126454307012636) (lf 13745439023113) (lf 13745439023113)) (lf 11879686289) (lf 1777753) (lf 1720442135784570942)) (node (node (lf 14966579351) (lf 125356808634426) (lf 14966579351) (lf 14966579351)) (lf 9224227824150619963546) (lf 15101321375) (lf 3490077))) (node (node (node (lf 24740152582149) (lf 3408225) (lf 24740152582149) (lf 24740152582149)) (lf 30239321546787) (lf 55531042054213) (lf 16040943787)) (node (node (lf 46732801122323) (lf 1105987) (lf 46732801122323) (lf 46732801122323)) (lf 95119232770189) (lf 1712335) (lf 1728691)) (node (node (lf 972861642219094152) (lf 138549740404776) (lf 972861642219094152) (lf 972861642219094152)) (lf 12550840499) (lf 6241869851) (lf 3227907)) (node (node (lf 53328528744465) (lf 1695939) (lf 53328528744465) (lf 53328528744465)) (lf 106115557073053) (lf 9445746397716005126304) (lf 3440941)))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 15033172047) (lf 11208532131) (lf 11208532131)) (lf 34638576148511) (lf 128108474425541)) (node (node (lf 1302673) (lf 3211631) (lf 1302673) (lf 1302673)) (lf 57727649128487) (lf 57729796874249) (lf 16980484269)) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (lf 91277957943850287122169894) (lf 1794259) (lf 16980599019)) (node (node (lf 10478164982626875768844) (lf 12080185396) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 99517749035156) (lf 68725718556749) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3424585) (lf 11074117765) (lf 11074117765)) (node (lf 24741763391493) (lf 138553766936676) (lf 24741763391493) (lf 24741763391493)) (lf 1581121) (lf 128108608413863)) (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (lf 32438747504683) (lf 1925327) (lf 17248936113)) (node (node (lf 10256524826167014998022) (lf 98966515908636) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35737416605713) (lf 121510330671253) (lf 141304224522429)) (node (node (lf 6375612447) (lf 123157516910646) (lf 6375612447) (lf 6375612447)) (lf 855784546461073558) (lf 139103053717661) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3391829) (lf 40133852209157) (lf 40133852209157)) (lf 95119098552453) (lf 1597507) (lf 15638257833)) (node (node (lf 10134659219) (lf 11274616839) (lf 10134659219) (lf 10134659219)) (lf 1053944579064422562) (lf 14832738501) (lf 1007715)) (node (node (lf 48930482233365) (lf 100066832859176) (lf 48930482233365) (lf 48930482233365)) (lf 7084346957107568115856) (lf 53332287234073) (lf 2105597)) (node (node (lf 35736342749213) (lf 13087801408) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187757) (lf 53332690051153) (lf 3178789))) (node (node (node (lf 9887797112474236461060) (lf 3514795) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540137507) (lf 46734412128261) (lf 59930565189677)) (node (node (lf 29138736029701) (lf 1695751) (lf 29138736029701) (lf 29138736029701)) (lf 97318390243469) (lf 1712209) (lf 7986798647)) (node (node (lf 32437673631771) (lf 105564659515436) (lf 32437673631771) (lf 32437673631771)) (lf 12282388643) (lf 14967087323) (lf 3293443)) (node (node (lf 106113677910169) (lf 15033983072) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971885) (lf 7181475939) (lf 3178801)))) (node (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 15435874383) (lf 11476983971) (lf 11476983971)) (lf 4228309039) (lf 1062977070778040484)) (node (node (lf 1433735) (lf 3309935) (lf 1433735) (lf 1433735)) (lf 10920940892388331929636) (lf 99135754527527676485861384) (lf 130307497500845)) (node (node (lf 99516339626117) (lf 10201096216) (lf 99516339626117) (lf 99516339626117)) (lf 16040468655) (lf 51132995625029) (lf 16846119099)) (node (node (lf 103914654638229) (lf 123157382692916) (lf 103914654638229) (lf 103914654638229)) (lf 30239992635415) (lf 105180088500219139439820828) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (lf 55528088969221) (lf 175926223028256) (lf 1044962122311188646)) (node (node (lf 11879456905) (lf 3506557) (lf 11879456905) (lf 11879456905)) (lf 10994736874783114616866) (lf 1053962173398220994) (lf 17248919729)) (node (node (lf 10268893331) (lf 10469531676) (lf 10268893331) (lf 10268893331)) (lf 106114751783085) (lf 990910679573102740) (lf 1153060609606779068)) (node (node (lf 6375858207) (lf 105565599039546) (lf 6375858207) (lf 6375858207)) (lf 11585104751532957909018) (lf 9298167940976811344028) (lf 3490073))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 40134926016521) (lf 40134926016521)) (lf 99517413499013) (lf 811075) (lf 15638241449)) (node (node (lf 10403111059) (lf 12080021511) (lf 10403111059) (lf 10403111059)) (lf 59926672416805) (lf 14832738445) (lf 811059)) (node (node (lf 10330573011789929414664) (lf 13087604776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3557187619) (lf 1843417) (lf 17249050817)) (node (node (lf 53330676293663) (lf 116561118134336) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 53332555735073) (lf 3408169))) (node (node (node (lf 95118293082253) (lf 3424613) (lf 95118293082253) (lf 95118293082253)) (lf 100616656707747) (lf 125907840311429) (lf 68726792233005)) (node (node (lf 46731190509573) (lf 14228185172) (lf 46731190509573) (lf 46731190509573)) (lf 6936768500368374268044) (lf 12396576851988690042896) (lf 2097368)) (node (node (lf 10404369013426501148690) (lf 11543371820) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 6863008549520194945170) (lf 14967070875) (lf 3457285)) (node (node (lf 106113677861009) (lf 15436636262) (lf 106113677861009) (lf 106113677861009)) (lf 9298023808194401697964) (lf 15772459235) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p1717932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ff40ac4bf18aa603ec5f44bef86de0f741cc4bed82c22df42224beb8bea191c5b58bab0c1d2fa60b187fd070d2f9e27e849c95f30ecc1d8832715f12d1e5ef8b470e512f961cb86ef0a792f8e43885e697c30fac1cd4bdf8b1e14aa5eec6d90a552f6e1ad838497b304d40998a5097af08f41704ba988de2ea25eac38917a71b842954af78b8a15323f1caf70fc52f465a3852a979f1d945e6c55f0dfd2f2e3b18a56972b0d2c19f80a6961307942f34afd8e4a220658488808f83155c5ca47bf95fa1efa3ddc8af0f751e1e3c387c08f331e640494bc98ffa058a5e3c4cf0d992f1609183949787020c18247818f021f8a5e0c75b0df9296e374801501ae296c1d9832707612efe201844e977b1ba41c94bbb94aa0a9a3f0c8af0fc12ee61308398976f193c30f4bb581ea2e525d9c75714ad2ec62218a5594aa1f825d7c1450765210e42184aa975b078c21f4a978fc6228c3de4857952e215a5d5caf30fbd2ea62fa860c974f050c2a44ba58aa607c40ae4ba38ac21c025d0c101173f16445cd4b9d8c221b742964b9b8aa211bc2984b998ac21bfa5cac1e517292e5e2aa8b9580c2058a5c9c5670dfd2e461f8875b0e852e3e0a183b0971b03ec2964b8b84fe0eba431c237054d2116431877589561dd44224b8981060c1a5c3c273082a0e925c2c8770f7d2e0e1d983af025e100c5c0c15d16ff10ec5beca550f752dee1f282cb06092dde1ae8a8696b72d6c12e8b7696f30db41d94b77855e187c31084d90066120a5bac14307652dce37b827507492dc6537843c96df011402383a896db183c36b872696d7191c13a829e91871b6c36a88c2966309d432482a28417082c39e84d716612da632d8b678ec61bf25b2c1f1156e1c9a5b1c0fb07192d8606c857b03152d7e1ea8ae08f5303040534107800e041c3b488b10f512d761f6873e96b7097424086208b9b173428b854496b3103c21e4b5794ba22d25aac343014d2d4e08d853c907f0d541a280a68ed71dac41f84aa96a30d741c24b2f91661db23aac7070e4d15fe45788ba84171d0c39f86850d2a2cba102c205012e082a057c0b1015e110a0e5c1cb0afe17423a9c7550d9e1d4a5a7c71307792d3636a86db0ea12d2e36b86db0c222d2652783848ebb1d745134b47917621664578858968b1bd420c83a696871b6c39447cf8f9e029c0c0842f07991f3e16387ce9683180430f4b3f908212aa3e7c42d07951e0e3c187ce967b0db41ca4b3b8d1e278a59cc2c907a12cde08b8b358b6e144429d4b01884a2c0219ec33d014d2cce1f3873e85c30d6c1c542c585c20b9c33482c496631c5c597c719097d2cb62db83f30e7d2cae55488b49653108c1d84b278bea2c0a592ca950a592c8e5718444964317f430e4b1f849e0e6258ec24f162d1f2e45c87ca9637111458ccae307192c5e1fb8392905f22744174b158e0e19f43934b138e1a1ca2588c255161f0d241594b0d8db21ca2585c7570df92bd61738af50e4d2c2645188bc960f09fc1bb83b2960b0e24581ca4f0c212c0621380a695ff2204451885a95fb21dc45f4afb863a2be60e280a695ef1e0440047d18f0e1f4257ac8bd0fe3228c3f84af3917221f2578c24b07252bbe1b8839295db1a5c39e4aeb8c2217d44f24ae98f5e1f0e45987c28fdb22e43f64ae787da0e52572c37302160e52571ca3f10391f9e45987e694e729cc3e54ae186de0e4a56fc7570e0527ce4f9801a95bb1d6c3814adb91fe285405347ef8fde21fe457887e9387270c474801a8fd31f1c44e87e895b30d441584ad793221d6c4d248c3918610f256ac6510df52b4e2028a6295a31d34567caa910d92b361b9839495971bb43104ac994ba1f72563c6010c412b1630386f09587156c37f4807900e23143db4ac1812612ac3cc88b310812afe25e85c08f13201c3c4881b087d2af632d86fa95771c6c2db873e9573194437e4ab794de111243ac87710e9186e37c861b0a792ad62b287009567178c45bc8b7117221ba558c5110a912abe207843e95370dcc089839491871d3c54d88c290231e1c4084aad8b2207ac2f14aab8c861c02554c8c511852a9e1b683b0954b1c6c3784887910e18c2551c5fd0c792a86464880b915e202a54fc55b0e01144e28986f0953b07c42214a9b918a206a402c78710092a6628885448ffb1ff454bc8b90f712a5642e88029527166c3944a9184520aca452c8a50dc52a3e114861e8f17024c031879711621e2a546c12307312a2e03f83068f4320c43bdc0930ef61e82544c07f014d2a1e11a8384950b090c1c24a818cb62a02541c69304c2187a540c6930c3d29fe072839494fb08f41c24a7b8efa22ea42ec78310b929e61ae838694ef0c1c181821905ad29c60f88a7094eb29bc21f4a7391722072538c43f0e5229be40e8a6d917222da535c5650dfd29a61f6844c94cf21ec532c8c5110d298e37b833304ea10ec530c3a514bf206c52ec8c5100d296e00d828901ae0eca52cc00b002a09a252bc6610df92956457881e94a7065c0ca807302f205dc528c00701261db445987988ee3001c3b7c7710edd293e4008a4d91462202525c35b070d20963c38824949322e442b4a4781ca0e62522c00709561dbc45688428efb1df43ff4a438e1a1c9a520c807074d28fe45c87fc947b195c14182b0947727144e789cb08de14a225dc4bb0035) (q (ReplayFast.packedGroup 6 0x10f440d8a5d16e62b764978ad38eae298a545c75914c7195437d49eb939626744948967145a26d44a4898313d61e5c4ef8a5b87da1d6c501c743178227be35e84548f2f153c50989f1080a2eb40f183331036207c4118a5d10261eec3f089ad0abe282451380610f820584078879713de2f623cbc07109fa1e5a4f5c9831292259c49489eb13f6277c4ffc75b0dfd27ee1b18405175a078c199881f14c61f845158a0900c2155c51387590df62b543218a2913e708e415349eb930625244b3892913d600541b989f313be0fb456e875b07261d0c30c826893e710145d681e30666206c40f882314ba204c3dd87e1135a27cc50449f7825e2d124f9c0610eba27be137822b053927ae4a48929024e229c106837115ce277c2028bad03c60ccc40d881f1046297440987bb135a1d7450449d78dea0e923aeca1313e201840b181610eba03c45ec49ad86c609cc15b83a50d9e0ef23aec0710f2e13dc27e8a270eba17c24cac59503d606524bdc3e300fe0bfa4afc9f5142e2404528494187c62a2a490c2c9189e0062483c35b11660e1c47fca3f101123ee2ff86f091eb0df41bd84b891e30d7c1b0877091df060421783c891bb0194063433f87ae0cfc1a5857a830f17dc452413b86fa145409d818701c515ee58080a703020f220c4c57b0e3e062446ac37b07a122e6499823d129922ce1ad83a691630d6c1d241898e3e12e40c4837d07a106260c484b88faf005c45342478ed21dc43eb88430cf6091a457c30305fe1a1c3498019001e09aa456c017111522ae0088a5a8f9f0f8c3e748a986c62b4a00dc9030035228e48788a2913b234444e489b91ca226a445c8ed111521de4708876914f23fc4f94869921621a2429c8d510a5213e483884e908f2364423483b91ba20ea41cc8f5107112fe47d84be88c70144231445791de115a246c4f10919206647d8818891713a4245448989d21222245c45b0915122622d8488897f23c425f4019803212fa007c00f097d005e00b84be803727dc00d48a39406006a44ec9210035226e4d6801a9117275c00d4877932a006a434c9ff0035214e4a0801a909f27ec00d484792be006a41dc97b003520e64f5801a903327bc00d44b98972006a231c4630035115e22b801a88cb119400d44af895e006a230c4610035119e233801a8ef320643bc47db90321f6a3e4c8190f911ed640c87b48f1f20643c744ab90d212aa049c8690125001e43480068ee722743b94837913a226a416c89d109d143e456850e8f6322b43d84827915a20b240ac8b3167d1db6459876c8f5722cc3d5479391661e4a3c2c8b10f0900ae413802a8fcb209c3f247f3904e1fca3d1c8af0f451fd645788368f3f22e43cf479b91721e6a3eac8b91029035643b80d48f2f21dc3cb47d390ee20ea18bc8a3062d085645182148173228c05c477791461dda3d3c8a311151e9645188388dc722ac37147a391521b8a3cfc8a70dc5143e429850e8957211c25543178fea0c5a10ac7d504291e6e3e9821481ab1e9c06a40b98f4602e23cbc7a50171024e3cf80928f0b1e5c049477f8f36024a015c78500551dde3bf802a800f1ddc00347738ee6001a3bcc779000d296e00b8a5a97b301145ec4b5b801e2d6a3e7c3750f9d21062768840976b15445da420b88c2082a3c5c0430f15317e1ba83b096f71a345bd4b4586c62d1213ec04704f909ee023827a8a1f117428744ff89ce13fa23dc45908f51ab627686ac8b9713ac2e540638086018a245c0490915122602484888273011409c4137808a04da602c4f518092c761b88b1c89071184241406b809601aa034c04b00d1141e2778506829301340a44289809e0a22143c04f050d0a2e027828a8ba313cc2e8448588c21212359c4f50d651236231848c96c3066c5b041cb89e6072a62ec5f50c61316e5ee8728879f0f3c0494c59826e2cbe0038b2f0f5d1db63b6800698af11bc24d4c5584ea0a8a40bc827102d314e1df88c58ff6204e462881295f7030457d48a5918a22921a0c34f0682029a628c2c90795313e38e83ca8edf05f4003876f0f89210625586ad108222cc44b4c4d8a8e1bac31e4c4b91761ca2624c1470761311e5e98386988b137426f8302988729ec1c64bd197a21ca21d6c7ff014e0dd4026804f07591ffe4e487fe987f0dd41f18c3e98830dd461fc71d05960f2a61ec913047a24b261dc4d109ba1b2261cc3550a0a1b2243ec8b910fa185261bc46f186b309c2944c338132025c21a4a41918a29023cec7070e510f3e44e879c87930f3c37483c8986308f44c34c2f86b62dca616c5790af60f32606c70706b63032615c6990d91221e46288868fc70e243f1829e98532dac3f18388984f1b742918610984b04fc2a34c2380661882610c4f509e219022bfc7070afd307e352874e983b07340534c1b885610a40534c19848608d44b54c1786b62a1a60ac4f509de1b2a609c6d90a513046369852a8b8717f431d45bf8b8612c42df4c0f8daa1b4c5fc4c0d8afe0e1a605c12f0a8d1ffe47480a68aff1ffc2bf8728981304bc603c5c50a8d30162fe85ff0d65300e12482c905fd30061ae838a97ff22ec3924bfd8e0e1d423b4c8b10ed2001a3c6c8ad0f19145e2a4854b0a2e17425fdc55f0a8d2fe61c38a95952a14aa56fc66115bd2fde38685950e512fd60798be8909321242554bf3870e) (ReplayFast.packedGroup 6 0x1d7600387eb057d17be202818d0dfe153c2f78c9b07760fdc4ce893701ea078c5d6881f0f762e5c4cb45ef89e613bc50a89470bde32aa1ddc73f0e861c5c38c86a1001d06360c683bb0eba1e5c4c7475d8eba1e5c48b475d8eba25c43cbc3f9023e06bc01b839a8ebb1014657881b1552204c52e8cb887770eec49d89751396246c0f18c8d0eb90eee3ab818d003a0eec48a89291222324c59f43bb877624d44c181e319061d7607a8a8b189d0eee2028caf10362aa44098a5d06c61bd43898b4f168a2dbc3a882b9026604d42e289fb077632343cb43bb8bda078c2028caf1036204c52e89ad103e1eec41183bb0eba154c63049fb927e322a3aec333129228244fd875c8777289c637894a831b0eec65a84ad0136028c25a899b010a0fe40d781ab021e063265accb5131e1d5c1fc873f0e861c5c38c8695193932d60c78363080a32f448a8917123e233c65783f9103629745548cb50eb232ea65ac405195e206c554881314ba0d8c0c7873f0e861c143398cb3168a32d406881b9046e322a65ec40506c632f41fc8971195e206c52e8b73134633163ab8cc38caa1bf265ec757197932e620289ad06c62dcc37a8713168a1d3c3a88133026a32e265ec4050e7e1d0c37287050e2e1c6465e8a5d103632bc34a8cc1802e006441d4cbd8dea10141b18b73168a0e94099813504da09cc65e8989197f195434a863f002e00642314cbd995e206c4098aa90e9e32e43a84cbb92561bd43898b450ea232cc0de85c701a205f4574813699731c4c0c78cb3169e15cc15e817d0f8e20dc3564cb797560a9a65ac333196610f40ba881d03561fb403682e699670ccc21e83bf0faa2072658ca5d16e5291e1148a46995f0ccc21e43bb873a0eea656cc8d18df31bc6304ca996e62b2414f4ca788321bd41b18b4514060e9264dcca71952326c4a889d301ea078c202843f1943207c3dd8b971421326e6508757193532ae202836303c62eb440d881d103e208c52e8a490f7621d46084c9b995624dc1fb8c9a9957101407a81e3175a207c3dd8b9719560fdc4cb4cab81ea2e5c39f87430e2e1c643508019002e20e2654c99d145a0fdc3ab89ea994f24c448b83f70eae329639f87430e2e1c643508ca38032005c44e4ca1931e0fdc3ab8c9f8e7e1d0c38b87190d42327600c80171385326e39f87430e2e1c643508c718032005c4294c1181ea058c0ae805500b631c42c885e70a62139c22c8a0318220e92638c9f5142e280c4eb49eb8e7e1d0c38b87190d421f5e00c87d6877727ac1dd8c7112aa25644ab893312de326452d895a9933244c07a854f080a078c5d6881d103e208c52487bb10ea058c2af896112d216442f384950a6131c61dd89eb18e2262c4b8891512e6320c52d8976990724d42a78c6098e30eec4f58c83131a26f448c893918e2325e52d89a898e303d42a7833303c6111440f87bb18e1320e1dd89eb190624c448d89171222324c52d891c992710141b18333087a206c52e8b73102626b441188751552153c4918c930abe24aa649c405123e16440f585e70bc613e41b186f50e262d3c3a785c7057a2102641c9eb191a1052501c2731905105664a854f082a280c3ad8c87192624f220acc95082a2542501cc95082a24dc501893c992b26fc4e98a5b131d105620a8c918eae31ee3b189e6882b31ec508890d1402288c37e8643082a323e2af8a32882b018407a859103ca1f043db87b90f7a297440987cb0f02065c63c8071082931ee2a7855f191e324c63d80611406265a63dc1e50b2203d40b187b70f721ef43dd8a5d10261f2c524878110e2065c29885e30bce01c4039845909d631ec4cb88df192131ee1f686fd089e190c2018c7918f626b45ec4c9383ca164407a88eb13aa276c4ec80610f821edc3dc87bd0f76297440987cb14921e0443881970a62179c0388c91892631e420aca53082a26b2647c9e1133e280e1f68a0293df27bc3a14c8d8666153c630893b11a624fc4a1840500c210f440d881f10262aa43dd855f129607c4627816101d203e409a8c8b86c61bd43898b4f077e1d4415c85730edd32263e2817c87770eec63f4c878eb61d644f04c85856e2942641c26f17b1320611c8bea98ff31f44f387630dfd31f63ab86fe97c71eec5f14c7b82be1edc52e8b4498f309bc11582a28f4313a43d0848a877727ac1dd897312ae246463bc93918ee15544d74c778666078c222881f0f7603d4638c16300c226ba1ddc3bb18e224442aa894298e32a2c489855512c12a2e54589150aaa25f2545c33318e224c448d8363080a10f440d8a5d16e624bc5458c75925631ce2a8892298e315544e28c6f83c615544548c6d942231ae5698a0e98d303d42c885e70a62139c22c8bd887770eec49a893b126625441998363080a10f440d8a5d16e6319e569894e98cb19442fe8c638c42166630f84d909050eee631895312b2258c46b895d12c2244c1b18405175a03d40f1881b103a207c4098a490f7605740b1805700ba0eec2bac2b9169d0eee09980f506c61de45ec82b707760ef42ba86d90e2a14ac2cc884898c7318459f893098c303d40f18c4f989e10144ba89c5066601842228b7d02c5313e21f881b103a207c52e88130f7605740b1805500c2016c4f48a0512fa27144d6836317b209bc11582b9074a1b443cd4b3f922a246c1998363080a))) (q (q (ReplayFast.packedGroup 6 0x20444028b73071228e411e8ad5146d0e864f389a50742038607280f512a20fac07081af006e2f821d0c9d308321c4c37a89e706c6288c500890d179a28cc2a983a11012203c4058a49170a23241c187510e9e1bf45b48655146e28e450886ab0d4e2e6c2c6841487432dcc6618a3883b302240ec89bf1396246c3ad8cab192a25d41ad80fb046a0e244018801170a1e0c43a87810eee1d6c4e388e71392108420f83a107e624ec5fd89cd0d761cec38b8719193a32b6280855f0be132760078c9c8d77157c37d86bb0be12fee2a9838303ca16441e7815d0bc606543e381330b8e05fa1d0c4030eb6114419583a1195a15544e243a187422fec14e4cad82be2fee03089c48eef1d6c6558975046a0d6c07d83891002200c3e98b850ff62aa452e8b7313a21d6c6558975138e270437a83a7074a04bc136827304de27140308555172e2fec39f83f3127607845ec80730eed2fee37286e70e0a1d443a785c50d4a15345fd863d090e273432185dd093932ae1f8808a989b0fc44fd48ff91fe0e2215fc093079e1fac3e382bf02fa0f0a20ac5c70b922b021c1c05b03de058a0ecc08903b2105420c875707063132608c33500e20b9a3bbc4710eed20de5698a3087070d8c37a8713106e27ac4c18235070620243dc88c716e622c43a8874f145609b42e286a51412304439f83f3129203cc3e08a270abe17b2608c6e50caa18f21c1ca15070228fc3ea838318b203cc4a449eb942a0fc41ddc3bb13d520de38986f506c603ec64f8c8d0ff6200c52e881315522e1442e887516e622c43a8874f04da1a9441b898915a619544be855f0c7a2e5c4c285fd0bb22e6c4c348378dea22c41398b45026a04cc1b18b730e262d3c1df82bd0d5a20dc2b988670f8e172c608817c994b260434a8ca09823154c2e981e5182132860078cc0993f1a5c5c84c7f802e213a626c75713be0d8c64687fb14ba2dcc66189e4935b14342954415883226b46268a5b12e226743ab8c9b07e6105463f4c9b93361d0c39f86850d2a1c64649c019002e003c43b4c4d935a324c4f089df0eae0d8c3898c9b16e631344f24c9b8dea26444bb880910162bcc46487510b8a17b420a83f913b21d0c339868f13c608e4237864b0c29324e3ab89771322277c64989dd06c61bd464d8b73074a27941368ad3082a0fe43a1873f0d0a1a543728719001e32fa64dc99113ba277c4078b8513b22ed45cb893d01ca0fe40d787430e7e1384342868f0dd21c641cc8019001e09a2649c9dd03ca24f41fc87430e7e1c5c38c86951907006400b800f111526b64d68ad793222b5c4cd83f117221cfc1dd868d0d421c6400c801710ed26b63ab82f987ee1d0c39f86e9115a115417c8b16915b1cfc38c87430d421a344ee83bb003222b20f4caa10e9d076648e8a5b0832245c3ad818d122a0d8c4948a870ff6204c52e8927124a233c48f8b73135a24bc62c8911020207640f48591190507a640187830ff6204c0ca819702ee05ec03880750ef6294c42482b90e2a0ef20ecc75b031a24541b18a870ff629745b9892f19061fec52e88130eb6063448a89ad124a233c0f481d9079e1ecc1b18713168a0efc0bc813698b30fcc3a1873f0e0a1c5c38c83bf02ea06a40d5803509c2005c095418d924e0fc462c4089831a0d6c0448a2d1262274c07d840514f21fec51f8a5d103a2dcc21f8a3903e228cc645c65518df1d84557c55f0df502261ad80891396246c3ab8aaf12ea32341998a3f103a2d62557c35b01160fec646893b147e078c40e8aae81172724637408986b610140458c571916323447e89f11426260c657823510360e0c52e8813155203cc07b8088991710143fd8a3f14ba20745b98caf087e26240f88c4d1309315e48a8297995e207451f8a8681170d6c16c829718ae322c646894901e60e0c11d808a991b03ec1c34c8b880a1fec51f8a5d103a2dcc5d6843f129e07c4626894a8fd305f43f482be852f10141ad8929052e244408083870ff628fc52e881d16e610fc49781eb190724ac626c75919850a5e49383fb0eae31620c6c18d145a24c44e989a5189a262c14b8cad12a10a5e4988405195e206c52e8813103e1eec5548a2314022434516818f052e153c2af8a11146601840f8816102c604cc6414297831e0a5c4984089968a04cc0444297880a0d8c657881b14ba2aa414b86f50e262d146598751026604d42b9817d0b961f244354297880a0d8c657881b14ba2dcc51c8a231402243451682971421320e07c8089991602246534c4d989a28b2630c7130e9e0f0c189866b113f024c44f86ac989b10144988c4d12a2078c07a8ca1175931361fa8c6107ea038408788a3167f0dc42f7c24f072503860d4839501c20dc4451429786c6101437a83a504da2d14097871303e2195414b844310362aa43a787510d4a171462642978aaa01841b184050dea0e941398b45026a2dcc19c8297194e1e8407c8b3e831b063462b85ee98df0eec64f4c618102047c0d74c598776329262bc3fb189f1d5c4fd4b6f86e6043c1ca4b3f82c611c43de87a509352a2e3258c5693f71a5c3a145ef831a17bc4e489fb131d17be0c685ef122e249c4fdc3f719361d5c1dd479781a209bc62c45ef8eae17ba045c40506c623f44f88a1312922eb437a8713103629744098aa9168a329c1d28b4f0e9e04cc045826f0cd6) (ReplayFast.packedGroup 6 0x26e44828a1b13f209b4186812f036619541d983b50f32115451a837906ee100c1f98271109e320c4a64cdf86560d74321897d141a195450784530bea100c30782db169d03561ae8c8d100229343c087fb10262014401864301f60a9c3f1804300aa018402d826d12fa28344d78a0513d2195450785f50c22183c23a86730e861cec1f986e90e0a250c1d786f308061b8c1de850b01a9320e389801d077e05e43b64c4d81f626fc4bb8b77046a196c401880113b2320c4f14a8f85ce0b8c03b82bd0ed61e42456c0fb115a196c6268a8e9907155442e8a4d192904c622a844f08562e5206ac0fb06ba0ae415b82bd108621243b8877b0a1a05e409880d4972327746414a8f937e278c1ae823d191a200c400885d149a33844ec48ad81f62a3c45683f1137e278c1ae823d0df632342a78803100221745268c9513b122b65e088ac951f03ec34e87430e762e441fd86e5137e24f430e86fb06ba11a42a78c8d1006217429885910abe2782461c75701f6230c547865b178e2d8c401880110ba293466f8333130e25f4670c5551929337e32d8bc716c628fc40e88010f02190c153843d00c210244e24a8f81f6196c5478cde98e32d8c3fe8b96951f190c07d81e30d2e1d0c1fd894d11722d8c4a1880310021554237885d149a2e72461c75701f62a3c461832b066631c44ba8bc7130e29e440188010df62174526854f192a25f2638ca8f01f631c466fccdd139e08f45b18803170a2e5c4e24cdd81f632b653c8a3f103a3286204843e98e3078c34b87430e760fec38b8719199a251c36685011863003c63848c38eae2a3c46189cf047a2d8c4e2880100c2192c3c082a6978f08d46184a8f951e0cac1998ca10d3a1cec37287170e32187c30e822916c628fc40e8cad13922f1c64e4ca193021a3c366873b0dca1c5c38c861d099e3282656c69d0e861cec1fd86e50e2e1c6430f840904c6094421f8bad10a633344a380170a021b32547c0fb151e07c44618aaf13992c8e022804302bd230e07d88c2951f2c8c656869d0e762c6c3728a8e96472c8c53c4cdb881229e40f88ae3087d051e0a3854899b31e9c4004cad92ea2b5e11a8b1a93df1044209877e918727bc53c42f9811206343ab82f9131e326c461899115ae2da41f989710dfe1bf44d089370472153c321865501ea265c4d1846f0bea1844441885d0a6216442af899e994b17d4323860e992f13fc3b5884a9187326c46186430cb6265c4d08061192e25c434b83fb0e7624dc38b87191706324c656899e9187326c37d855f133e265c0f88061118626843258b83126e0fec4b88c97866608e41d04b8381ea164466c8bb4918710dc64d89991326237c347873b0dca1c1438b87190c3a187c64984090982133c21f86c30d9a206c352832b05ea0c7c4098aa911861d4c4b88357077a17242e380a9056e0af456042f9831a2e0c64b82f90dfe1bf43218c7707da0fe44bb893d0cb6195407a89e313ca17d411c855f13c227642c88b9b08de216c526861098ef1bf41b682f90e861cfc0ec83950d7a1a1434a87190c3200ec22a826913ba00625c1c18d170631da62bc69719492e0e37f854f0dfa157c5c183f707f2333462b8333130a25f449a865b176a03d42c8898719b31ee45248b9a98af190c1b68445103e1eec3f08cc900c2196c62b4b838dfe157c2a786fd06da1d0c39f81d9072a1c5c38c861901ca00ec34b8695194a09a4199821700322e0c0f88a1898ef33641fb83f918ee25ca66cc74319af1cfc3428cd58d2a1c646654cd38fca1e1c6644c97992e2632668c1f10889324e4cd8c92999f08e43074cc986da0a9c152822904da0e5c1d980e5025e057a62bc94318ae078c07a8cc8999b07c40f1894a999726cc00c800f002e226a664c29f04da2e0a663c327042e0a220a3c1470ba21512660c10f111532fe2a980f50b2214aa65ec06113b132ee1938288976f17f45db4c578452265c506836d04722c5c4be43a1854e1e0441083a083b30db41c9418d923606340ec4bbf81de040c522418d8eae0d741c0892718ae24740c689150dfa08d43218923196a24b42378655125e17d4308887b110a204c402838b020224441f98bbf18b132d632d86fc98af1d5c62b892d187a2d44401880110ba293465a8ad30df624bc32185f5124632e62378610996b2494467891f0a9e157c495892308de192c3088b9d0dba17dc2fc80ef020614a4655c77918f7160c2c6884898af0d74347865b0e861cec372861f0c3a102401f8c5709060bd45e349ef947e20741d0c4090879076648c891b0eae245c37e86430dfe153c1b6855f1256248c32a865b125e24b423785f503b2184443d888315521f4c42e8875074224741f689ee8743190c49288cf123e1c4c20486f30ea21d3c35586a707421aee27e84f908290e862e4846f093e017c02c83cf082a1eb42c68b9b0a52179c28681eb020907661148239162e2452044c08903b228b44f3893113a631ec35d83a097f717d4319477786222f6235dc0fb06c6288c50086f50e26106435d8a330aa61ddc5b983a5147209b432a8a1117f6217c44288cd0e9e1a9431e85fd146e08f464ac64b08de2e725fdc3630f0e20141c183890476329a3bbc7131012202c51f88c916ee0e243a7898b047a1a941a68a370d26196c36246bb88321c4c37a83630abe17b42e28751119a)) (q (ReplayFast.packedGroup 6 0xe5401d824f198135062a98bde94e3163c5384d3f956e1ca269eca6d0e5134ee35286c29a7322ec42c85289a3f285c68f4d3786662d9269ac94f021e21a2694cd1d1a5134ce2e28bfc836706cc0de85e29a63047c08788a6853f0c54188829e9a5f0c44420427d84fa0a8a5c3c363170d105e1b18135082d34b642185f90ee134ae469893f158134a66938ac103b6104c21f4d278662104421e4d259086209c2444ceb87260e6c1b9837119d52e765798a4908f208fc5ce4d2386722b02449c13902c112ae34084ab11253486354874e9a3f24044fa8ac09a3b0ce40f684449a37252c1fa898483bb077409a8160908b21142cf4d1987d60fa449a4d1783720efa1e1c94b021e047c00d4213914a084c1e14d1589ce13ac2f04d1386e6226a688c45d08b214a2677c5f919dd343e4bf88db12f22b0246cc3ed16ba23643a1442b88aa10ac22748639a1e1dc402a88629a1f08ac137829e9a1b0e9450183a69a1707b43bf4d09891218ca683c08309c5105e20b83a69a0b03a45224d03944a00640078017114534062e2875099ff07c421f43a1942a0e82651c7190e2e249c0078ca299fb1a3c39d4cfb8e2e1c6463fc68f18fd33e634a8b9098ff287434a8019001e31fa67bc68f130d33d638b8719192533ce09783b08843108420f879899e323c44214cef845e183a676c10f19d7047c4e14ce980b607b40b14ca3924e1c5c38c8ca299cf08a414f4ce583d610fa671c10f023e2272670c1a706c626aa66fc5830bc5336e022804302c132ce1f683f91279326626284c30a6131de1fb83f9126931a623284670de1316627384eb0bc9132629584c90a59306622e84590a592cbe5c28162880f076c203843e920f0ce40f684429053076c0de815c88f72cbc09c41b78f0a1e64414876d0a1a14ac29684c908f506d60da81b70ea1231627684eb0e99069e22e845f1149038638985c9034d035611785f9184e2292044c08912b2259c4b780d501c2255c202875712261bd438988c5120e32645d6881b103a29745548a49168a1d4409785c518b1241e49983f90e861cfc46cc7170e321a54229c96508a5231648988d912a903864ac80d512ae256c52d871308321bd44b3875706c6244c4aa80fb118a24cc1c389070ff6200c0978a5d10262aa442e83a5169e1d443a78315042217140708c1918b3151c2f68509197e25a260cc0fb070e200c43a885d0a9e157c5f4896912c2015c02e8c6881c3079407085ed12d12316489896712aa03ec4b28387118a3162070c1e501c12c9e5a28807174922b608f82df84be0e6a06ac96512ce244c4ac80d512aa0db459387570dfa1bfc45686430cb619544b0896b12da11bc2fa8c19178e0fe44998c7708120b7a63bc54f0a62157c2c88968978f1d5c37e865b06da1d0c0ec873f072a1a5c34286950e3200ec00c826885bf217c42d8825149a1104306861105be2f1a60cc1f101c12f1e4a98229162d22b6456895a964f039407a839507f224ca06ac96701aa244a229c00f0032005c42340d581aa256c07d845311b31bfc66f80e088a71d6466d896881ab0d7407d896511b21d6c37e864301aa254c5b4865512d630644b0896d08de2c9c1c540e18abe25a206ac3f10261022604480d5137a28b449889d308a6269407089e71422177c37e86ff0c86196c32a8a37147217d4647846f0aaa01841b68a23140224345c18951178e03941cb839504520fd4308898b110a0ccc6694bc783e211bc2aa806102c61ee43de8b8514922bcc3d288230a5a338424f8445087e1434117823f09fa0cc42038a508bbf28442aa806106da1d84519840903e210fc40f87bb0fc22e5c5da816101ca25440978397072a0ecc11483f504da262c199829c81c3243c51280e10ec61bf45b486ff0c86195451b854f142228e45e3846f00c217d4308888511061e1c3e9885d093e14c42af8a330bbe16440ad8951025e0fac5538455085710ac41f445381f6114c4f38a79100620045c2885d149a31dc5088b97196607c451b8a330cb62aba66fc0fb19b532ce07d823d19c131de3b08cdb1465114e07d89eb16d2200c4008a3710ba293411e8452989b0e5410b803b021e228a5e3c229047207641f4898a93d70d7464648c380c228423ebc81d0879114e6708a1085eb142c2c1852a834f10743a8418d80a6058a06ac08901aa272c49489b5031a26741ae8757034e277c37e89eb0c86260c11a8b690caa28a45048a2b070a01842fa87fb1002204c3c08a4d054e183c195867305b6114c39d84030e0a0ef20d3c9cb133a0d7449481a714520bd411e83fd95c60e1217ac2f513060eee2048cae8743003c3eb42f5942a0eec1fd894904cf10245d641a7886e272c4ce835d142a196c34787430e761b9438287170e32187c30e8409007e0bd44c183fd04ce32cc00a801902ea04ac26d81a685eb00fc50a82f504a21b3445384cf002d063649489cb0eae1bf4321818d1306196c5048a2900c208e41d089df115b0fb463b43a1831a260c19983a085f30fe439f418d942a0fdc1dd40d58112063417c8757118622b437e8c4d01aa196c5e340d58c8603ec06a865b0caa1bfc4e289cf13a2153c23785f5190718444428883100a21741c486e1171903561ae8c8d0ff6204c4018b8510021e0432d8a4d10ba190c07d80d50656337c0308555172e3384151815f016a) (ReplayFast.packedGroup 6 0x2df40b048b7916e1ca234dc02f00760aba320c6590c8118d61948430892f24ec67689748923271409689d30e0e1d8c4df8ddd12361d844e681f10d360e7447389c71bde1be42ad89cb0b1e29c43948413116a230445f8a65104a1e1c43a84450bce178c19580b70e921d2c4f787b11be625646f880530922125c51e82b113a209b431a4df19be2058a6f9c061172e37c60b080e9027137be4e2812d13a61c1c3b189bf1bba246c3b089cd03e21a6c4e488e911ce27044e387010caa198432d89d1091a25644e786f30a2e018406a812f139605842888a990f6e1eec0a385c51552207c43885690e9a2ff42f28d271a3a1a9c20984f9158137b633a87549a8b351424f4bc7978e21ba6eec7610ac227244748701028619546ee4ced87ea33b26f5c5810b2a14ec08b893a8d3723a43b089cd1bd62714246869a9bd7153c0dac6550e01055e45a88c1155220944028d1d1a4e37ac11d822d02ae0e1c36a88f10efe27bc0da843e82af039c0ab87711bd137ae1c6838501ee055c4788de993de10fa6f3cd470452183c6f2c8810e59378e2ca879c958f196c5634de18eaa103c53a4ddf87d207626eec48d0a2d376e39f86b90e8137662fa8d709baf2e542264dd58dca187a6e9c5490a8a073c06b8148983f2aa460f4daf9b5e33fa28bc54b0a92145c37781d118911e4612a8b1680ef1e143c88076825b1d5c0964dd18a8618fa6e4c70f1b91373e24c862f14ca20ca439c873093137360f984449b97144429c4dc98e222b026bec6030de132de08d853d006605ba34dc54f0aae154448d8d7d139504b66d889cd1732246c56189cb0aa61a6c4df86fd14ae371c321865b0caa256449d89cf138a274423785f500c236d44c783f91b9204b467589750ce608a41998cb70c1d371e37e8a570cb6371a6e4c6971586272c5cc891b1b6227341fb873d025a1ba449d839314ae09846e3c959139e2e0c4e24c718dba184a602c0fb18e11b3607987c0863f1b34361831f1809329611e8ca4977f160c2c68bbe9b8b158448d4dc38ab6272a6e0c6590df936be5718386993b0d6c53e408b811625d25e3ca490a551ff61c687fd0f812f065248a3a8d371d6c34d8b991235296e5de873c8d372f0434d887d8cc22562096c9c90e861cf42d485b91b5d04a6094800b02591e4e1f68b3c8d371d6c43e89a70dfe156c4e289cb0d3603ec6e0898e8d371d6c37f854f051a2f0432189c914b624ec1f9869b139e11bc3c9898f03b2370c5e3469b993a1cfc3a187190d3532764e485a90b721a6c64e8dbf8e2e1cf252dcbc11b62296c4e6487d97821d6c6d889cd1b7e263c56189cb138a21f449d8a5b9706196c4e7487d9b820fb45e086430eb633ac1148dc314b61d0c0e986730c322e5c4e787b908de21f26e1c22917821d6c6d889cd139216042d485b9193a1c5c39e86730c3236344e74dc187da1d6c4e480e501ea0e5449d86e906e60dc45ae873d138616a42dc8685001d36fe6df80e501e603ec49d89cb166b156c59a4dbf938a36c44e68bc10caa27441ad86431382271c1c38dbd86b6155c13a86f700c236f43fd8803100229745c2878116e60e0c59882a5045a08ec1878bd89b7b0ea4403815e9b7721744074db995c632326dbcaff0a5136d607d87929b6722943fd4db18eb22f326d7c717193936b62b186fe9b571d645574da9855a0abc05f80689b4f07940ae4da58c4a14d4380420b8d1e1cf41058da38dca18726d0c40f134d367e5b98a5f088532ee65d8aa69b3b096412589c29b370db41ca87370dfd21ce3d288729b2f094413184ba8d372724344869b19392f961cb8be506e60dc46cb4d998bfa18fa5ddcbbb0889365e24084609b2b269c38689bc9b2710346c8c1df087d2fc60f88bf094c307c437b8a71087e1b6c5304d8f8ab62a62415c6d30a1a18cc3b6882b09113636237864b17362bfc30a4b5586422d526c5cd89114631461bd8c509b130df40c183cc96ab087c169435386a62d526c3c35b081e0e9a641c25506de0f741c94b298076049a592c37516511e4e11e8c830dbe1b74592838880f306540cb81bb00f21e4c3cc4d839b0636163b08bcc990708f46414d839b06196c51b4d83946619844b78b83142135666ac8d81838605226bfc5390a7600f424240f180aa03c40b14d7d82862ac26bdc37706f211826bcc36506ce1db2615c34f0a0630aa55bcab70e5935de3dd887099db0db40ec8395049e33b26bac36d07ea0e540ec824f1a6135ce3b18d689ae3359c33e88bd949a22f43934d6f86da05840b1812f01ca0ecc6a3826d04520a726b6c5510a620bd42358ac081ab15442c78729117621fc42c88b508de192c5cd8d631ab614a433d86750dc21b4c2868c271092035411f877898f3018432486f704ea2cc463c83a9054a08dc19a8bd89ad729ec5894d69869a0fa422a4d678cfa333a6b2c3eb0729358e237864b1ac3183436e85289abf0efc0688669877a0efc334817d0f9221226aec0f503c62e5a6adc50b0b1234e43944d598a9a15140a486f9039a113a568cad10bc1355e49b83ef12e135561ca839b06e60dc413082651075354e5e78a309aa32f3c4c24d4f926a2dbc41d4d35929e047c69a4d4d9272047c44d4d4b823e20e26a4c3f5021e0e626a3c36d072d35163d2885a99830fd466041d582ee07540ca4d438fea22ea660c36d03b2)))) (q (q (q (ReplayFast.packedGroup 6 0x35046fd4a038922269c37a887d00a611c44ac812d13a60acc158826d1162263c49dc25b04aa24ea0a8c491134e1bd409689d30e0e21f4029847112b2377c39388b514ba389419582b104da280c4df840f1bc205441d54e25825a274c47487070e4e23044128491134e2d647084e2386560ac2703c5110ab614ea6cec7090cf21c9a43ecd8508e22564330812d13a6377c43e8a03137e27346ce8dfb953e272a6cec1f1088a20745368c238b1e1e72501c76311d311c452b895890fb21f46c289cc90fb23a46ef887d131e04b44e989c58b1e270e2a98a94927725d433e89ce90fb23a4195847112b224ec0728d9d137e36144e6887d138a273c12d82b3072e1bb461189c2938b377c4e285550a3a12444d38609081e280a43ec47110f924ee6ef88e908e225644e28555127626fc70387b902c607c46fd4e0788e225646ef812d13a62c346fdc9cd1b8f157c70a4b0d94da29242c78b0c9277377c47489c50aaa0cac09689d3179e27342c7893b02c61ee45248a6d161b2c346a0493b9bbe074c0f2893b07d636f63b184549b3b11c44ac8ddf01ca03d449d83eb17c20e541b98d9c91d3272c47489cb139a36863b08ac291d3174c2ad847112b2377c0a5849111d21c0432c848d11cd33ae139826f14a128ee1c38e070e5111c623889bf14762744602c763198528ee23889bf0ec61bfc24889a704ea2714324855b0abe273451d898f06b6301251dc9cb08e226fc3b18ddf00c22da46e38a3b12761f7c1f582a3045233aa602c491134e377c4e286490abe27342ad89cb1382271c07d8dbd1919270e1b88373138511c623889c4959f07c4483c5530b1e178a238c491134e103c4838a9f08e129863a88acf0bc5239e288855b1b1e2ac46e981cf0a76124e2bb85d088e311c4199897506720cc44838ddf0922269c09689d31396124c4e8827518de29844e644939bbe272c2aa80610922269c47386270926273c325846f18de27340f88a3b0f7220d40b0849b026a1e8251dc12d13a6272c2c789cf0c96377c2aa88e71382271c5248af3173628ec6b180f901d2142c613867b178319d41178a44940704b44e989cb0b1e377c0f88a71087e1b645e0881c8927377c34985fd18de2edc54189cd0452263c0f88c0488e3377c03089070922269c09689d31382271c2388c6f139a155c0f88dfb1396163c6d08a9d1036207440f882314ba29243dd887502c2058c2f380f9092613f42948a030dc21b4c1d24dfb8922269c2078dfa88e312444d3840f1bbe01844838491134e04b44e989c1138e37ec4e5855518de27340f8858f153a207440f882314921eec3f087f510ea11c40b082a50bce13f45014dfb9bbe01844838491134e04b44e985110ab61bec3b089cd0dea155c0f88a9d1036207c55487bb17fa30240b044719bbe03e4238815f093614b46fd812f090e14242a44e1f81d203e43b64907920e19544e849078c86377c24889a711ce27044e386f704ea196c4e289cf00c2368470f882510221f9448383a507560a8c152836506ce04d411f833114a1387e32189c50cb6273c6d085f51bbe018431388e9091a12444d382750dee04b44e988e71382271c41e8885111a233431886a517fa1aac35385c51b1e272c2aa846f1752184424f86730cf608fc11784f71c3e0a9419583390d921054710c7611399387e3ee87e114ba207c1d5890717b1102e206840b10221f9415182a5047e08bc19c8bd90f3235e41d44ddf9bbe271270ec28f11821ca270dc275081e1bd4383835b11620a3c40488c1119a28fc39387290e9e2ff464e8a87099a1a9c2b584aa851f0d6c412880510220a3c21e41e98dea18fc31d826d0d4a07a44584e198cbe1c026efc91b1bbe256470bc5611c2b19843804e138b1e1ca26d0c4911b4138463b189be9c1f1c2c3944e0b8e521c9c266858510850a3e1d2828f070937be37a870706b637d41d2828f070a1fec3be8aa9117637ba6fac7071012202c53688c91bdf1ca42ec8bfc9bbf246c2b086ff123637344e685610922269c09689d311d2239c4e089c70e02377c6f789cf0caa1d8c4e8848d137e1bdc13a8707081e035439489cb116a2ac452e812f075537be2b08deb8cb61c026efc58f139614446f54dcd8ec22e626e2c6510e01370e19c8dcc892f1d8455e449189221bfc6e28497137e382c24b89bf092237d44c78cb5139e1bf432a89d10bea271452b89590c861bfc09689d30ab6272c2378def0b1e2e6c42d8a4d1ace18444ba82291bbd125e24886ff1b86124437f8dc5092237d44c78cb5139e1bf44e2846f0caa27442fa86430dfe125c42f88851bf61844706c0e50452351a24bcdf5131e124452b89590dfa271403086ff0a9e190c3c38cd31aba0ccc24b4e0b979e2732704c0f303c62f265e4838c9c0f03942c0853a9c0b0e341c28e0381ee23c2700c7990efe1db447880e7070d37d66fa89cb09222b0a6ebc1fb03ea306c6eb4df5825a274c6fa854f0ac2157c48d89cd1bff163c54a4be397c6058a6fec65f0df92a5607d8a95118222ec4028859188d2a5607d8b430e52323436c8a949bf7153c09689d30a62163c2af89cc9bf311bc6da4df78b021e726fac4910dfd37ce43f88bb0ea92d2e11e8615169622f26f7c0e501f603d44c7893b1acb0db46b24b478b1e2d1a559cab30e5137765548bfc99db20141c24a3d887e) (ReplayFast.packedGroup 6 0xc61c08403036210340dd89b506ea140c4a483e3187e0f2c1e68185074200c434c8b8880630b241358031114d140e2ca8e2f032900c61638adb05960e8428180309c071c1c6f687550e5219ec2c28ac08a8728fc536838d070a380c74443778caa0a1410e863f06ee0ecc2a187009d6f3a0c1d78227064610c2390cc69097612e43904e63822a398a75ac23b045a1dc2759c6910d06340a758cb6f15e239644514eaf9b062542756cb4d16e527ce32589f29ba7058440383aa9adb2ec4152440b84ea1bdc030840b1ad9002e2888a991ba6073c73c800b029133663238cd89d5720444424d878dea361a66cc5f50dee09d45eb8cd90c6535b613a86f700c220443f28b7307562cc41528365047e0ce41988bd8948f217c442852d148e1842692c6990d0e340a357c2cb0d0e1abc3384c198ace0ba236ec45d0db920ae22d8d248c83196432041b7983206da185c30b1ad91b7636e882a855f197415741bf98b206fa742c4591d091aee27586ba9bcb19146f24dd787de375a675c04719d5105627584149a4b13ac69244678dd6119a6c5c3e31b1534ae4a28d2a9c870a34044457b87b215ea490c37b12412be673b8af89c63194c718487d8d3221f26adc70b1ab523663af88d89157002c4554ba98c8a2ea26a4c3731a911e8602487a09aaf1d847214a038d1e280a68ccd191aad34c60918d3099c704546714cf78d2e33da09dc10d027538a638e8e28891b014424648ff82c22a5c14e43a986b603ec47f83a89d5320443714aed8eae2bb2753c11904b20e5a5abc2cb07a11e26346873c89c71e2445842ed8e1a10145ab42e98cc21d8438140c788e60914308407d8bea1914307403180fa002c01f803105da0ba417883cd018e138c0cc818a884b10941e8821905a510b61b683ed072a0ecc072842c9d4b03ec237852c9d47108c1ba83ae9a4b171c6924d998ca6366230bcd8f0c2e15dc0a34617953e156c2888d8f028e14e42be8617090235ec2894ea18b022e6a216c12f02b50a061ba8281085a0eba233c5390a7600f406b84669a8b35142944e9f87e63a762dc87429d371bbc2a24e3380ca0aca017c00d005e1a6c01e82b30c420c6c2fe828a959703d45cf43438ac61c02034c66104b60d0c1578acb0cc201a404c8e33051616663008599158d2fee3228bfa9d3307242184e978cfa358274ac519028a1532749c2591a8e3a4601782b29d1f19142fa8cb88c8319043804e8d89fa07cc2f34e8b87c6060c0d64e899bda382a1a1c6610e02096c5db85fd0d7e1a4431082b30066156c24142af85660abc1a186bf16820a2a565c02f00662b2c1cb4e878db22982742c46d08e62912741c3b3039a0eba740c7070e99134e36286cb09a6030c2834e7f94ce18ba72fc94d023e397a734c3df1cd139962598e649ac31cac45d885910fe35826f2c58f1bca2ea273ec24b04b2119273dc5c51b1d39a673487269cf314f429d84d7090939de026804f076539d61b9810f072d39ce32285f508de216443f8b9b0c220394114839685630ab401882b097170ddc5c54e7181ae0ec2737c46914922e32736c6730c3918d6141863d075e0ecc0e686349cd71bcc20886ab0e9d2f1e0f58591178d39a6386812c9ccf2dbc72c801b15e30dc45784e59823e3962732c4bd0b79398e1ef83949cc303d42cd8bd09cbf213c087894c9cbb1c6c1b783e10799396e49c83f916de395c1b8889b1a9a396612c839a9caf24e45b78393072a092c6a64e558eae28ca729c757145939463b189e49c9f19d433d88489c9b1d8c4454e4b8a7614e408984609c9322ec58a4e47990e28ca722c4230899108637a84210f3217243a84bc7978e178a721c76313c139063b189de9c7f0f0c6a344398f7e056a185c45d08b214ba107c1f308720ef4107830b14a11c561e787c7158205f438a83be9c7b07c47154b5786c62dcc5ab87289c770ddc14283b29c73200c3be885d1176316a71bc37708c537e62aa864b1bf109ae005801504d538ce15680bf055d38be08080f3125118e66e082830cb218e47178e329c6b16545594baf86f22eba719c6b70561190614186590c8218f42a186ed076538c62fe825d049a118c31f4e2f80960a0c32c8c210c8218fc37286ed0c0a0ecc1d78c69039a0ca403280a6986328fc53683850db61caa4a3c947186138b667e858117f1314e32c87008f53314c1c241c183821ea2715c0610aae058a714c71b0e3e340a713c323064e089a712c0a3014a10d2577c25315dd38864b9823512ad38465ee8724951b0fd45464e0f847a0d8407383888b0f161c2e385e29a5b17dc6964dfb828615745584ddf8b16383a581c53b0a7203942348b03071906fe18785e70bc602dc0df877e97a70c44186863081d703ac1c34b2b870a1b7c3084a038c9e2c824e0c5b90d2a1d0249dc30705fe1a1c16b486783f6219a474c6af0c0618f243ec3491711219e0fa80a6892307e422a447194ba29245e983a682a32cac3a7412d88e2256433088e91c2223a46ef8491134e103c096881b19fe3882096c491134e103c0a886f5025a274c383887d00a611c44ac89c1138e29745548bfd0e9e1994501832b16b2207451f8a4914da1ca4266856b0eea219c6fd826d055e08a449d8bdb131d24ee2388959025a24ec4e94dfb8922269c37a887d1bbe04b44e983ab074a04d40a786e10b96)) (q (ReplayFast.packedGroup 6 0xbf64bd89c280ff0b24009800d08ce0f8c1bd808300fe0064580860711aa1c740e487cf0866389c19482fd0ce125ee1648013001a119c1f1837b0492300c4bd80830032181c46a8e270392029a346c6a10d1a00624e1c3030d3222ba311c24f1519136e34f8018890b0d6c7558b7283370b24009800d08ce0f8c1bd89c3033609443008e27090a11f400c868b11aa0c140e48a88890b180412885390c4616d434580188337270c1648013001a119c1f18e79090a14e42da819b11aa0062242c2c907c60dec009800d090a136426b84db17860c0c10e8afb03560f1c37849c38592004c006846707c624841e485b50106060429c84d911eb0d0418147fd9a4e380a3b3c43d0e5b2b8c64e470b8e7a137439f470380be2f9a360c41913ad1ad651f8a6d16860e1a358c36f072912ce2598abe8cdf16942d98cca8b47111421f838d070a0ce44f780fd81fa23c2270c5d1012e071c035816a89a303cc3fe446787c6061438f88f51671111e07d852a871703e45ce41f981d226b205fc6f10a1214aa042c39b07260dc46a6403791ca26cc04281fd03f626dc26884471602269c3898037017e26f44d888e313562b0c5b48a57136a26e41c58956806f26344d9808503f623942688b01134e1c4c43383290646111c0fe81f9123207d441f803709a626ec233867319ae26f439388c1100a2b0c4f589b488cf1c4c3a186c90d8a26f432d86611372141c2338083060502fe01b8743017e335461244d38caa134a26ac1390599134604288e5136607d441f87630899021675f808506aa36f225ec24111e10c7e3be8e48859f1a5466541998b1e14c2042c4bd12e600dc47289b30332269c58082cf0896113c0d583c906560d441a2875f0d7e1b040368035010a255c4de84b309b61c1c16982190c4a13444dc41999b7a26cc4728713097a25cc01b832b06a220fc4ab8763089e07240d5806d006a021426d84e109aa06644de84d1063e26e2268c67d04722bd218fc65b063e187225ec037035212f40e48763089d12f647289b3107e36f2167cb01030220fc22541998ebe3a7a05fc6850e8500de47289b3059e02fc4c681990ece16bc0fe84bd107e0d341aa8037089d12f60cc81fd0ece11520ccc0bf131a0b3c0c7819912ae0e6c12c82d11cad06664db8d6b0e0e1d8c0cc89b51ad626c447189ab196a26e41c5c0d5135d0b461b88d12859b07bc02d816083331d8c2d689b71d8602fc4c68d6b0e460b3c2c088e513660b440e981f510ce07ec0cc883f06121ac41668d95073611341ca8a9b06461bb43778371113600fc29e838b0dd219c21c5c54f0cc6238c4d586730e5a22fc43a8ab30bce1aec4d742d19d8602fc4c682cf071635cc22a83950dda1ba41b783710dfa0b4435e86b50ce100de0e4839b034a00dc042438b868a115205fc4d10ec60e2c6b582cf0b0226d405f84bd0af624642d189c3136d15ee2b08702897b3aec4ab872311ca26cc321865b135e26e42378df912321154227883f069a1c2c21389730a9e365474b40bf87161d8c6b589b51d76255c39182cf136612cc25e85bb0af6196c4d789b91bf224642b3816d017e05ca2bdc4b30e4612f455785ba8a6f19f42378d6089a31d8c6b585811d861e7426888c106560d441a687e51c42255c53589af1232018414e82a704da190c32488e9137513463b1845507171d8c6b581fd0e460e2c25984bd158616ea166cb01059a0f221c5cd6b11ca26cc43381f5107e07f44db81f91232074c2c08ec3136a154c07d838b0ce614dc3dc886f0bce13dc2bd84d10d9515ee07d8661135e2e5c4ab4537949229b4708438b83fa23944d9886703ea20fc0fd838b09a2141c36444d1865211321c5c8e51366219c0fa883f1ad63b0c4da81f9123203ec26886c9064a31141c542cf8ec636fc4c68ebd171226f4072838b097a12cc4de8dbf131a15ec75e897301ca160433785bb0242044429b889b04320b3c56389a714f626e2337c57b0cde19b461c8dbf1d7a068447289b308aa113c1a88b011802269a1c5c5811d860e2c4da45a38b4616bc665438b8f3a230445d880510b2295c710838b0dc214ac763c54f0dfd3b165248bd49d770d4422a4dbf9d7a25cc0728581031e36fa2bdcebd12e603942c0818f0af636fe08f8123021e226c6df89bd06e226d457783931cae26e411489570cfa2f3c4db8d8d135d36fe2d485b9184a1c5c665457b9d7a23944d98ebb06a20d141aa857b134e30046b5cb89137930064c68e2101ca16046b58c0094f719f41218a7a91ab1c7446a4b898ebe16a42dc8b891b7e332a761c5b50b4e332a760c37d11352e2626e8b8894f71c346008a7b0e553afe1a68dbc9d7b0d3475dc1a11b793ae638f8185079937762d4873e984b1d7c5ae8c1d8e7a27045c4c5a90d0a332a18ec6850e7902fe0258455089e0c7405f8c1c8e1705cc0b6804b039a20fa384c5191849150e1e787b30271140e20789b888cf17d44ab89730c8e35c2206ccff1bba206a135c92d143627e44828a3712d6055c39441bb86ea14445588d8f028e01340e5871f0a2615dc1e9822508cd00c64f88a1311fa08f40188543103a10442098d1d0efe380c46088051c0900c611e8609051a07c40a589f1142623f436d87050e1a1c2438583851396200c3be8783103e22ec6688d1d06560cc4199898300622b0433d85930e59) (ReplayFast.packedGroup 6 0x5a4156402d8692198460a876313ba13c42798755116a22ec52e887f016a09b417989b3050609fc510824905fe0acc01682ae849308a403e8a06816b0d243308c150ec627743b08a1905ae288412480b51365092627884f3055a0ac412482af9d2a206205ac7070eaa22d45548e6b0de617d44608805104a297445d89ed11ee139419e835b05e637845ed8d931b0e1e8c13b80b5048a034c528428b87ae1132126cba9140d01a6034896483d30cdc560416989e2029427a86ed06da0dc431d828a80d309340348bb3144901a625b84ad0e461a8c0b4806913b905a63b182ea80d312dc25687230d46198416a80a503d2266c12d82d305160dc4563839704b637f470c82af0a6a05a403442d589e213d42e142d38cc237f413f86bf1d260b5440c41e9896e12b439186a30cc209b43398dfd0eaa1afc3b088b51182286452e88250f0e0b4c15981e905e626cc13f881900ce00cc493862103e233fc376840306a3014c70c854f19e60582179c35b081e275a0f4c7070cc213c4052801505aa26cc145840f0bfa07a216ac4f109e63a52169c6730eaa230440284f109e608a410b825d17b6206474a89b2849b19cc25b84ad1766289435182d30452093412d825d1032266c3aa88c1100a2f6c5d789b285a712dc256865d0d450b265b08394844712d405284b7056a0b2434b8c5718fe0b541698b55044608643398bb312ca08e41a88c2114420bcc1e388850fca18f43af8c1506563a8c5b589b28c7b029404d84ef09ea0d5c3ab86ca878f0f1c4b2435192ca19cc35c86551442281c179864f047222143f2835113ba3a8c4d98b3100c22e6449343518fe608e419982e285e70f6c1f089dd133632943f7863c85af195c61042c9896e12b451282d705921a8c4c084b7014a0b4c5aa821905e6277415a8673013613bc27a865b06a2266c32e896506ae0ccc3658761143212d425b84ad15de0f7c4a381eb0b2a2ada32ec65b055a1afc6fe43518cb626044ee867306a21afc3aa88c10fe618f415689648c7b0ccc11a82e286a3029404d8c1514ae0d5a19ecb5914de1d52179c6730ec60bac4b28ea313661d54460880505e6305c4cd42f387aa2bba175c65d06a23052164c33d05920bac60a82f309bb13c42798d8e85e71a4c50e8a250ce628543b08a191bca281a164ca250d26287417982f105ae0b2419e867309ba19844b2868b142a190c503846f169618f2345c96513661d544608805193a266c1b783990226049440c464f994a18f6570899a89bb1c1c50e866112ca07644cd88bd19490cf65128a21067a287425b84ad0d460bcc17582f105ae0b2433984f109ea19546108c150c7609b43b187610be6277450c82870506320c4d9899b0dea103c4588df509c50a1e38380a512ca0a1c0ec899b047a1c9c19fc8bb10fe183c3258a06867b12dc349864f16aa308216bc0a5096e272416b82d50446086410f82eb05e60cfc19e8a20867f1a4c19f8a1d0ce60d7426d84dd12c916be11e8ca5149e2d4226ec6610559136e11e8b4919490f1e652833f8726266a19ec65518410c0e2dc85a900310bf621e8a6f1629003600688d50d3218f203fca2901f624b2006c3e300260b2403f88d5001a23bc17e41ab849e0762006c8d507c6004c164807f001a0cfc0d5400d91aa0f8c00982c900fe0c0c1e38afb001a092419e830503021372006c01306060f8c03f82c911aa00341e38afb0656100c4ad895706821a640c08305034a093c0728955087a119e5718a4a878f0b240d5430391aa0f8c00982c900fe0f240c082fd868206aa006c2c907c6004c17e800d11ea0f2217ec8d507c60b2403f81ab8d320c0a006c8d507c60b2403f800d0d320c12006c01315f60cac201828d11aa13041a3862307c6003423382c900fe136c114824f05fa1c141e381ab034a16042d780e514f61a2c4c889e313ca26a41ad8c288d170a34391868b0fae268c4c6899d134219d43ee47d78d6a1f5a3eec6f30bea191c13a8b6b0fba1f7c5328aa9149218cc3a88b9b105523d60c0834091ab0f8c009800d08ce0b2403f801911aa060447a8013001a119c3438018968737cc6524b3983e201846b643ab946a08f44d143a387561b541d14abf90021df452688bb16d918f603f82c907c60c1410b863c924331142dd463d87c60b2403f863d06051a3645d86df10fe183a31ec21d0caa18f435b86fc868f01fc1648013001a119c1f1868d068e0c141818229042e0874127824906560cfc1a082fd030223bc382871b079226f44d2896f13ce100c57d89210dea069451c80e50caa2f5c31e8c1f0ff512162428ca489bb13740d54921881e2482546ca5d1552361c544cc090ea1270e6fc89d892f737e4505492196d62b24617468d8d1a34921a3c3e30026003423382c900fe136c51b871b0d2e0bf4127830480ff004c006846707c6020c03f8920867b004c60183470679136e12884db06091a2e345897b134226344aa8beb134525ee21e8c3110391a2e4b789bd146e2fac51c42fd86f60b241f183cb07a2072403f8013001a119c1a082fc8c470dec31182c90026003423383e30d1624841e4808303020d0460189c28d1725ec009807f15f61a2c0e483408d170b24009800d08ce0f8c0d588d50b6a006226dc68b09b529ee5178969133e26dc3b389e092f701fc1bd86230592004c006846707c6))) (q (q (ReplayFast.packedGroup 6 0xe1c14c84f285230ff411d822d0a8207c437a80e501ce13741488cff088a104c3a482990bc621e43c38cdb08f60582148c22d047608d437a881d103e20844118a3f0f7621d466d8c590bce178c3b480070ee61d243a385c910961fac3d98139059a0584700806105220a6427f831709460b0a2a0c1f10d9e1b54656840919420394073881b103e208c26e88130f7621d41df8cdb0bc615cc3b985c909cb1f1c0be43fd83e213941fe44f58ab62b4a279c8030efa21d440f85e309df1d2422143fd8daa0ff422244e589de1392278c29502c113be0f886d5070a200c3be8875103e33fc3a484c58bc613142f244e586720cc40f886f50daa0e14401877d170a21d440f8cdb18b233fc209874913de1e142f287b1109613fc715806101ce224a26ec93f13e22cd450044b7945a25442da85a71a0512d67038a2c895b1c6c67b8740884b201441286d519fe0e1468e8d27082608ec1168e0085f71e1c41283b3075e04bc20181610886014c71142d586ea0eca169cdfd158628d45078ea514550abe3ad83db0e79037e1fc80de8543047c04081ac82d310941e640fd81fa0e3206fc1151679029675a88f101de0e1a04dc11d0aca2ad45f2861b04a60994034c51508c900b604d89dd005a2f3c50c402d89ea13bc016809b13ba1d8c361866112ca01a450e86c9069a260411c8655144217d4503832b0c8613c427980a5124e155c0308d8f142a11bc6fc8611133621ec442888315521f943e982a1093609b413a862d0c5626cc1b68ea3075e272420187130e9d029604d89dd01471d8c5cc409b80d2287401684ef09ea026c33086c70d860cac1a487570ec226045128a190cfa0bf4383833d080610245b289b3025a249c1ba8b8e813710dc01684ef09ea25940528a250eae1b0c32a80df1366026c37f899b02d2286417d8069143a08f427a84ef005a1d5c3618a070d920cac32180a282d3281c0348a1d1b5a159c50a8df9124d037e0528a250eae0b4c4b284f509de00b40528a250eae1b0c32a8a2104ea103c50386c90656190c37f85611672249a052c96501be1d840528a1881bf259416980a5940e01a450e89ed11ee139438384dd01aa2852051c06103e22eea04dc02d014a026c27784f50eae1b241ab83f702d21cf2034c02d09de13d432d86c30eae28943b08a1909e213cc051899b0e0201a44e282fa8147026c01684ef09ea196c36380a50d861d8c157835712ca27743b08a190eae289416a8a21096a028c25b84ad1506098437286ed07260f741fa89c90862251c06f859505da26ca157c4f509de00b432d86c30ec627743b08a190eae2894363832b095a0abc4cd825b0a82187c49386ed19a20e5c40e80e51b4a2c3450a42af89ea13bc016865b0d861d5c512876114320abc4e28ba3124d150612d861f0c4a1bb455a83970232120a242c23507190f1e1b78e62867f0f841ca42d784c22fba164c1f30ef50a1e13a83a284af095c01a830684d309541cd422386c61b02110c3ed016b07645948b3c805b00b433984b5096e02d450e8c7f0d263acc4c082211366196c1118b6713b9088e199833c8443196c16a8a2113020a34052809b0e0e2d9c4ee8357066630543b08a1904420dd411184b5096e12b43aa8b651182249c4128e63088a07ac4a34223866627b447b84e5133608d43aa8af5116a23045548825100a39ac21e8445070a0e3420981f306be0d840118a50844327744e4840916e21d5206fc2d5014a1c041b68aa7075e0a24300833e816b00b414682230ce6029405184b7095a182405a89810d461d5c14386bd0caa288450382d701be0db437f82c904d20fb43998431154e0ebc1448221067f150437842698dfe153c1b68609051a13c405280a309e607641ca803b04d2085c1d783b30862059c22a892703a601846c7842d142a1ee45798ba885931c6c1f08ddb05920f4206fca21051a266c6528885104a20145bb812d01be100c2118caf13b9037e1ba871b096a029405183cb07a60f9c0c580df002a0a241db42fb8ac2249a16bc655144226cc19f82fb13920d8c16b84db13350b5e3ab898105ae0ccc53489dc85f719544d98a211302028c1e382d705f60ccc4ee43c793360d6c26d433f9366195451080a50146100c2198e2505f612144cd42fb87da1c6c1b78ddb07a22d8457342d7936632044c042878c1212dc2568b0b0d4502d6016828d0ce613c425a84f50d2e349405a82d71442195431d8c210be618141438229067e1d5216bc67305ad0bae11e82a285af281c38384f109e601a427784f31752093443f8a1911761d8439285810abe17aa169cbcd14310abe26e8a14849b163c124cafd175105a637481d904be093c1ca88ab103102d625a8d250ce60bec27884ef09e613d40b48a190ec21b2c32a8a21140e1d5445d887f016905a64f688f709ca12d425b84ad0eaa230445d8825100a21fc1248c150ec627740b4899b047a2d4409683e3128e07ac2d14169896a12dc25683f507ba05a2124c4f109e619545108a07016b2ea4034cd8f142900b61118673096a259403486930d2e34941a48a1d0cc230543b189dd005a1d5446088250492266c05a8755117621fc45a8a5d04da0bcc4d9828314422a7c1268a1484930d243308c150ec627743b08a19096a12dc2568c8307ea05a64e4894708123392016c661069200b44cd82550726) (ReplayFast.packedGroup 6 0x1522327ca11146e37e45164621809a013c1da41318c4204c21a8c351056518f64028a868c5b16cc5c8430386062584322896c8607192c3238a0e801714440058548805b00b4181400d805a00321a3c02d068d188e0168622838300b40e04621805a375a28bc02d0a2d186e0168866826300b4098420b805a082a1a9c02d06a510ae016842a801f00b40074017805a005a2f9c02d172917ae01688ae803300b400c45c3805a306a2d6c02d15f50eb601683ac868300b41a045a3805a2be223fc02d107d0ff601687ce86ef00b458040a7805a029a174c69f08fe1892169c0fb174906ee1f38aba833714e401e853a80ff1bd40dd819b00fe26f20cdc6f50376066c2ad89b501f6157c4db854f05d101fe0dd86f50de626ec03f85ad12ad06ee0cd854f0de606ec2ad855f145628c407d82e905a628e2174c6d30d9e2d1a169c6f30376066c2ad8a2b00fe25b42a786d30daa2c2c37c83fd05a506ee0cd855f06ee03ec0dd82830cb2066c2a7814b1b8213d45d7812d05d2168c6ab8c9114f2163c71c437783760a0c32c819b1b82156c3208baf0d6e0ab41588377114d06ee0dd819b0a9e01fc36986cf12d225bc2ad896701f62d1a0ddc1bb0b5b196458545a381f61b4c36a840914f236bc4018a0b145e217475244f585062ebc320865906ea18e41a142e98bfa38c45ad8da88377066c2a7807f0da61b544b4855b12ce258407d86550eae2d9c4ad81f119ba256438d8e2d037509ae56989ba833701fc379826b12da0ba4379807f04d625b40cd8a2b14622b7c4e28a3884d709ac03f819b09e915fe2a9857d8aaa282a27acc5312ce25a456989c512dd06ee4b583fd1d49066e03f86f3033638544b6419b805a1bcc03f81bb0a221b54629896312ba235c32a8c6f15a62d9c4b4896f12b607c42ab83170b0216542c985851c0e14e449980e5007a04446568be91b5e0e1c423895900ba1044209877d03362b0445d8d9d12a513ce06d837b113506ee5078a9f0cb2258203fc1bb00fe1bcc279855b09ea150672886fe89eb156c3b18a6289e71bcc277c9e509bb195454f44ad8daa10962bf83848757180c38e86ae8523270c4f141bb80fe1bcc36986d5037627944ef84250a9e157c4f089d91bf2278c1d5829113cd0eae07d83aa884b03ec56989e71386278c56a8d570aa60eae2c78c0e83771bcc60281ba868737441d941bb94562da451a8df9141d055e068817d15d204e203fc02d037601fc37a86f30daa109403084ef0a3a0d0c50f8909137628c4246855f0a221734558812f009a05141d5860902ae12b426e8dcb070e2fcc01e847d08c21df40f681db1af6180400c881f11761bc4331871d1a4e1d543ce812d0ef613341dd88950d01055e379807f068628c448489fd143e13bc212806103761b3c36a85810b5a1ca44a7815703c62fd21d5c6f30a220e0436886d5075628d41c2864b0efa2c0c45d8df686871954277834309de10940dd807f0da21b3c36a85110ab613cc517823d0c960e14581877d0b02312a279c07f0daa13cc3be8385150e08a4223898489e700b42fe81bb09de01fc2ad85110dea26dc50b89f51202207c45d87550f3a19cc2c084cd176e1874703803b08fa13cc69486630cf22614128801b06f2051400b86f10afa151a279c02d0a2215a46ef8147129601440888461050a23a400c44ef884a06ec03f84ef09ea289c6fc8a2f0bfa194427944f5991613ba279c6d30daa03ec646855510061df442e88bb0a5a1d542348e6c89df109403f86f3146228ac6fc8a35096b196c63744258de6283c03f8c8b141506ee03f81bb1466323c13541bb837601fc379842514621d6455784b50cb628d225ac6f3084a12b403f8a310eb22abc321855f0da21b5411e83891002293430884691b9628ac6fc8c6a895b039407d84dc884b109403f8ad30abe156c5138a0b1bf2280c517442580fe1b4c36a846915a6153c2af855b144e2e341fec85f100a3232161cbab0c210a46646880310ba2e342348a02837706ec2a7858100fe1b4c36a855f0ab6289c07d8bf8837706ec135c7610dfd06ee03f86f3106e28ca03fc6f30522153c2ab8c6d005a0a442a985570a9e07c42e986f502960b0c13585810b2616142ca807f0efa207c45d8ca1088a34746938cff025a0ccc2018413141a37b40188d0f1a56003470381110242226c23181ba80ff1b541c28387047a01fa135c723051a1b3c36a872904d6230411e8cec85870a442ab86f3141e0a442a78dc4852307c4379814b0d9e1b541fe8229047a0a441618425095a2d942228673103a28fc1c380e500fe2edc26e44ad85860a441fe8235047a07c437984b51472262426e80e5195a04b41f284ac896b0b0c1fe823d096a28dc27a8a28896b08d411e8229176e128e67b869313151096161829107fa08d411e82290de6052c14c84a301ca01fc26e8425176e33dc25a442587fa08f414882c30532128c07286f3029601fc21284dd9c0e28aa03fc0e51c0e01fa212c23504522edc33986930eaa25fc4bc88db084a2302251c1f10daa2fa2223c693176d0b0e1fe86d505860a645f842c38daa36e4668429187fa07c4369858105860a4407d844710be2164412878710e2058c2f1829909dd0b0e1fe81f10daa03cc161429183e2160414883178d9e2acc394874914e90a462c083fd03e21b5414882c397d2)) (q (ReplayFast.packedGroup 6 0x9d43238c2f0bea2024406880f14ba202c5248af30f4e21d440d88c9194a1844319863103be199423a882a898b02cc2f3410982122de20efc7510ea61b6438787110d5613140ef8b5294bf297c1114be98e463954105c65b04152d3619c81e708852c0642a885910e22aa452e8751134e2d343a985e10e1e1c441d284f916012f1e3898bc7025a03945c442c983be0b2253aca750f392f9e13083929787304c3a74bbf808a011c1d14bab970e2d6419c8e0297472dbc1cd839506e2006c12f8265130a28bc5cec33305f92e564608825195d2de61be8b7897130dbc19f4b79827e0f125b8ca8712ed1266383858f1c3906ce74681b30f42126c24c829509f2110c6e485dd0ea11eb61be83c48ee711bc5248947173614a4117823f0a1a1dcc3d6810496ab16e467a4b5383e61dec6e48c7b0bc2130c2944b4984ca006a5a3c73f0e161cf42d4868508a52ce634e87d6966b097c1cc4b2b80b20a546bc83a4963311e43084b0f8cd61052580c27310812bee0c18d890dce038a4d3ca5d15523ab2360c40f0812269a1e2c5190d8105be13a84431b3e207c1ac87e119ce0e6209ece79007e14f2083c35f06c2041a034c2430719019e1b68067027a05ba033c067009604741cb824b04b601a473c416f823a05bc1cb8ea7009a092c73e84610a79089e13f8b8b0c023adc1e28226827b042c09e816e93f319845874621809a013c04e809f0c420b54218453f9296166c011820791821e7206fc0df06da39dc08e8d9b067e0e5c29f853b007e145423282171d060ebc2188207013201ac0b94905946e286c48289f91392253257cc3e512e12bd621f881b103a2aa451f8b4d07091cce2b081b50e652ba6127801a915f22bc29d862d8b4a18b228bc36d028602f428b8e3b0216046423149c99bc62304011c825100a03f2000c235066627240f987990fce00044608d9d162a2aea000c001100a1fcc011838c95ab08d458c8cae8b4728e42d18ad495bf1a943a94171881205c256bca2d157e2b564608de2957f20144128a1311fa27c407e45a3900a209448489fd143e03f60eb80eb81fa0d8407541d79a4e075c21f898108890b162fa86471acd05b61f08392817b050c0b7816d017a168a011c02305892aee07f8d270e0e1e7439385930b0a12ac56081f31391205e49a8de31315087e1ba821e82e30d744128805102e05c421f4ab78bb610fa557c5c719bd081e0e28207086129ee33082b294d30d4c1594a558496096400d4a51849609644454a4f81ca0e5a512c119072d288628486d9143b34042a64a198e9e39ac35384148e8b1b5c3a28630942b2a9c6638b78940f17d42378db70c21280e1fd875715da1a5c38b87190e8616e435f49ed8b521afa1a0c69306820c1a3ebc71b0fad23be51f8a49188d179619988ee86431d5c65a421f843e0c82262c443098a179419c8c96843f0edc10f83ca86430edc1e583210511277612f801a93af07ac71a49c9866611124e1c3dd136710f421f833303d624d24cdc0cb020d260619c89ee83af075c0f3877e81fb3ad407e40ff8826364207ec0fd070903b62c88a49173e251c07680ff045e1dc24b2c77f13de0cc422144839406135c241417196a229e421e823b02e125662378af3149208f43088947192a17dc2fc8bbe928f11bc5798a49186a2e6a493c1df0bc5120e501868f090600fc5db48818e361cf230ac8810c2923de04b806a853f21046938a55053d23d646688c7100a2bcc59548ef887a206c40e8aa9147e2d3454348e9846a192c6b8867d0dbe1a7a1ddc33315ad040e11a83ba819f1c1c2c787291182201445a8aa9070a0e34067835f02061db43b8879913de17245fe417181de05c21ddcb5115c60eea46acd171abd22f60f886cf0aa6163c5388749156522be38b8d7c8d83060c07142ab8dda0a0c15586c08fdf003c00c87ee912b12045a948938f42127243dc1ff03ee029a433c6f5137920fe3798a389033144408b81730a7a00cc73c47ef802e22723f5c5810b2a381c08b893c8fbb003c00b8019109d1f5e1f2873c8f9f1b3c709452f8b1e2ffa107c6d30da2183457f852e840f0264103417183be083a03fc17100fd17a6369846f0aa214a203fc07f0acf1bcc37a89ba895b1bd44d4407f8caa01fc5d182b18dea24620b8c17109590aae3298b5a82e31f3c158856718a6050c38086ff091a2e9c2a586ef0bd22dd415581708f9f0ac42b081430a2e1c0435bc65909190ac603f863d0cb20a0c3208baf0f9e370435b863905620d0a3e7c07f18a618f23a3c6d10e8d1da60f58cac8e8f192c65c44ad895a1d1c2b386ff0ec212b21bcc14306f22a7a3a3c07f191618f2256c4ad0dfe158425686fd00fe195431e44ad80fe1d1c3ab8655174612b231bcd390f3912b632a807f122624ac4988a9f09590de62888dfb196e18dc1bc8b748e8f18f4399c5610dab050c24685168c7b1bcc49744ad9252163c2568229187a2edc03f86d50ce61a4c3aa89150c7a230237cc47d16411b2e5c2815c8d8f2714487463f8b5216e466542b18dda0a0c31f82b106f11b0614183791b3106b60d481ad038602ec104437986f238da2acc55908fa372a35fc017001e006400d46b989ee1b2223ec48108fa12fc00b801908c11abe00b8019001e21a2351c6010de11a7e55f83848d17006441c465d8d0a33e232bc04d00a2) (ReplayFast.packedGroup 6 0x206c40e826b147e1c1c543898a8c6732bc21e843f1bde262a2f2c58111c626c44de8ec30e0e1e7433188b511822aa44128bfd0e9e349c21f85c50592363c45086ad012f189c246406b8e66025c4ab80cd0ac22cdc2ed893300d625520c5c3cb03160f4204bc0cd0ac2025c2edc5110cae047437f8e070a7a1cdc1cd8a9b072a00fc1b88460812f03342b08b370a221ccc04b898d081e176440d84f317e91766672893689e729744d38c09050d09ae2078a8c812f1ccc2b080cd04d62cdc2798c6700d7103c28881eb087e206c40e8a5d147e361c525812f01ca151c703853d0aee174404b81c702d600cc03545458c0a152a279c40f185e202452e8a3f103626cc3ab86970df61f5c32d812d19ca22e45a8426b966e24e44d889ab11c6144401188850a8a1b042ec89b904d608f438d85f50c8e184458184690cde14f4086811b09e62b1444d45d98e36144444a85d90cde381c08684f30d46226a2ecc71b0bfe23ec2a58ec08a8b2cdc49c81eb04d626ac59b893911c626c401188cd0c4e15142e2848d1b1d152e1bd8aa48a8b179457a875112e608f43898cf7025a1d5c3eb44e394ba2aa41d38c0917f9119e4fb854684c707ac131416f866622a40b783e10259033606689df16aa279c383895b11d627544ed85610e02276432d80d513c50d063fd8bd682831cf42d4865c819b1584399814112ae259c20780cd03d61644233895518fa25bc6f188b511761c040da8aa90cb625844b6848d17fa25ac2e28e9b1ce509362c881eb14c21b645e340cd8e6605044ab840f12ce25744b18561029624cc5aa896f0e0e163c1a08955078e04b41b18729116a22ec38081b510262aa442c865b12c225b41df8bfd01c225ac1268b9b0ae6033433d86688683163c3838957081e1ca445a88c111762974554882510b2361c1798bfd0e9e10fc07f831503e6176c1a044998a1a04da1a0c8d712c61dfc3d88137052b03bc4d6422d87f627ea0a0c561028207ac595840f18fa08b45168263887e20745368de2845b103c0f5814b0b2229d4500890d0a4a189c11685c50b9237ac508848d146e15442a2846f0c6614246dd8528845b07ac207859114ea269c4368aad0aa22842076c55103d6110c5a683310efe1e643d080ec83bf04b452f8ce4839311bc2a88b011d0e14a20c5c1c9031505c610c889a828315840a58b2b0282234c49f894902e231f44a881df0e02196c4a1822d129909463ab8abc82e305044a48b2b081e158463e889312a10506595840f0ac22d540a08a2d0e0e05c45fe874f0b8a09444ce83c7036a1c040968a2b091a196c1b1854514522dcc28485f51d5109462e38a2d142627c42078e1b051e23043aa879d0cca164c2ec881509c6225c0d9c2730d5905c65168a1313e223f420788cd118e20944088a6d195e260c147899d022a0f1c1fa812d1aaa03fc5d58a2882832d5459581710ac205040d985250e0e13ac6f581b5121227f451a80d5141d08b62c78707081e15443b9880910de3a3411687251176216443f8d62845b17242e384eb0cea19ec20a884904e61ed41d283a306ce04da0d9c5c90b8a103c0d987070b1e0bb409683c71326237c31385c5081e265c24685510a9615140978509050e2024407880b149221d446485291d1a11ac50c41b38c4e052c500890d134a37ac1e38a37025a17d4319848d06c61c4c40485450a121e7a0a0c40f06b60a5c0ef898b121e243450085c90b8e17142b08709028228e432a822d146e28442e484eb081e1544237864b12b22074404883510de231c6c388b104e606ca116c6090bfa128c30f861d04c6094423041418b8a1c24207835b052e262c3138c2f052a202c51b88c9028204b4389822d0e9d0506487800d07c6228c0408263068212340a0854a83bf103c24c417196562d540b8840f0ac2077c44985248ee71544325877283bf103c13a89a7116a077c09683c7184626920efc71304462a843a841719802103c1ad82971316288c4868a0102e204b400685610212228c5fc8a3703be14960da8a3883bf08f42078c2f0c8e1494404895903bd2fe64c5869317f2098c5db8a389803103c14788cd17f92fe632d86090c4e30bc40588c917fa1d44487898b09461c4c096810907c60034451808104c6187c1a0848d0dd605042a449598aa225625edc73f0e161cf42d4868507412d562b08c7c8fd32fac4b8875715da1d165aa8c9a845b1c4c207835b052e202452e8a3f0faa206c53c8bdb077e0ef469380ef045a19ac3f44295847a0d6c13a8c2f0c8e17d4404880d147e2bcc3d38bd70e8a309c3cf41b3852a06ca5facad313452fae1fc83fb12e12de63ab89c10e7e1cf42d4868519252d4e1be818316ae005a0c2c185001d2cae39989b50ac21ccc4d889ab11c631f44de87070e0226bc32d80d513710296383858f0e5223044128d27100a1dfc05280ce8e831c6c1f382cb05e218fc3a04b198eae307439f4a678a1a2fe2105c7570415224e2c78bfd118e20ae536879c82e31c4c3a8817111991fe613a8c5c8e2309d4111409381261fe419d40ed8c9603b42378809106a2cac24d44678202119c21f46338bea191c13a8b73050e0d9c09781370a961ebc2438d790c66299c355c23f163118c61ac86ef18160e9a14ac5d90bae110c19c8295112514963238c2f0bea202451f8af317ae149430841df881e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec3a88b8d16c60d0418e8ba50b9200a423d449988ea14c2249c65905060ab2081c0fd02061024096849307ca0f9c24c891489271024096871b15da24542498499922238bc0f583bb096d124e20484930259040e08180fd09320fec1f2891109ae246a24cc10301fa126448d84d712221d5c57686970e8616e465144d79c5e1da2081c0fd122a135c48884e107ce040a270c0fd122a1264081c91b020612da26bce2f15aa12de5d98912893303f424989111c5e1644672881d18e623ba249c71b09031d5c223c9c10e7e1cf42d486850fdd0f4e51f8ec4837f06fc3d883c782720dfe1b080ee86f731ec3da81388683117422c89f1171a247a18fc55301f607c408689650f620c7c42f81f917aa04e44018b8505a50c7e40287871c1e04e4169431d808a23f416988ce85db19f46f042cb8dda0e5a164c3e70e7e0a5c38589ec852f1c8c72a831c84d70c7c54241f38cc22a7a0e7c7fb116a28ea0e3c1c70ba1072e12082310ed9069e0be816b8f9231ea09fc40f04c6009a09dc115117504de45a88c11552209455b8bfc81fb385c00040278b1e1e7445f8875021a22ec42c8d11081e1c1c45a8aa90e9e01ac460882514ba2efc5ac8105062203f43cc86e11af22f7c0138528822b21fc42c8c710a5103f61d280fd074d04362e4892681df03bc533410583e6110c05b85e681fb01ac07e852b0db212643a787b3062a0f3a07ec06b019604dc3d787b30f560f3c0828315004e2f0a035c4ed09d61d4a000c5610002240c08680fd133e2d5403540fd821a147400089e112d21ccc4db840f120227d450b80fd14661c1c70d8c01051e230446687550f3a1d3c33284cd0ad6210c42280eb0efa207c693884081fb00044f089690e6626dc2b08837081e24044fa8a17185e202452e8a3f103632bc4c28a0301fa252a086c00113c225a439989b70ac2289c5aa810d133e04540da8a30822b28cc207827502760b6408a859b05da27341b783dd072a0e4c085811915d104564a58d1b022a2e8a09dca33081e2614657881b103a297453682230f3a27342cd83c7129504365138a330e0e27844b489b7081e27d450b828f1c360d6c46088cd052e1d543ce874f0cca13342c4876b11221a046978766820f252c1e18b6f13ba0e6a066c7231caa2af201cc1a50352020c17781890b7500062b081b5000200e406688ed0ac204344c8806b823a041c035410d800200e406685610a22279c39989a90fd604240728c0c8213381c2468d8f0a92073c2494039819a00044ad87331352158428885db13220d6c0848403083226fc38d803901ca043408d888b06f6152c2a28601044a27944f183d319b2072c2438d8e8073176c4c8851112b6381c29e85a50b662e440d3813f13c600e4445813b0ba21c2201cc23d08d200fc01c89d916f6192c4bb8a87100229345698aea827f144444a813f11150426000895b0e66158406685db132214444d4810901ca043408d888b04d626fc38981170ff632741c689e3045208d430089770d3a05aa135c5110a96151430089e513c613cc1a041098002256c3998561019a176c4c885111352381c2d285b317221c5c08489bf0e26045c3fd8c9d13c622542ff88fb0d1204fc1bf821b02d7196c30f413f827e1384384411794ba2aa454488b28213381c2d285b317221ccc2ed89911352045c3fd835b150e04240b58976834f181c2a5416b8e2e2bb208bc5110a7a1ccc4d48a5d09e622cc4f2812f115e15142a3837d0ba2222c0e3803302d504261f28b7080d71444703853d036a135c24681090b810006399800112ae103c035896f022e098c4994117800201ac066811712de1c1c39989570ac2144470386570b02041c4aa826b116a1ca2084c5771b1d000603580cd0ac200040848733034e103c28882c9103613cc2928263036a253a164c2c919ca24dc08e8e07036a0b2c2c0894f05da04b2165c9c30d610b266728950834f26f44c68939023a07ac13186c106de0e541ee89730666111440e8a6d162a26e40a8c65b153d04263998561019a01ac00081a7081e045c2888e070cae16d42d3810719262694084881b14ba2aa42798bfd13461714301863109c61bc41b1871d0259042608b8e070b4e16d464986631332237c2c085110a7a195c2078caf12e210f421f8d2706560b244508109025a1c1c20782ed0e521ab40a8410982120f8c31182cb08c202042f541a791ca2634083c1170a22381c561809b027a20640d1839a800301ac3998001096e103c399806b000212dc1ad80cd0a3a052c083881b103a297451f8a6d177e361c1798c9d04de30bc5438385120a205c0d382290902111c2d1410799ca041c4a844b791c626ac4d889bd139224e2240c35b070a292c11d899a834f280438381a6820f10f46f7843e8003033408b818f00d614742b087330296144470386570a7a16042408403081e102420984110d8226f476181090e0e1ca438e88c1104a201400083e30c460b2c23083cb112a0d6453e8502800326c44d588e312e638845438001020e0e32240c0cd022e381c2d385b50b021584288853d0cae063c035851d0e661794319866f025a1c4c13587fb103622d464e843f1626074c25b8a371d66196c24085ff0c3e365c09f870902d623dc2e8466f822e144429e865702120f8c31184610102003c01f82cb0d0e0c12319c35b0c66) (q (ReplayFast.packedGroup 6 0x27c447e8e0513de02960548c49075901ee209840f145a1c1c0f88a1313e223f456b803100f61fec401877d15522e1440f88bb1b861d543ce8abb13de161433386650f621d342ea80a502ba04e406983611149029607b80e711e2143c452407b8e0e07c4702838d0f2a27bc07b8d1d0672016c40d881d10422d945548a6d0f3a382c2c98d9d0cca01ec3a685d7017100a63838a1313e223f467f840d103620742e38aa9147e29b43a787550f3a19942668849108638140148231048202943bc40298052210c2558233048a091c052c8f101ce36ba014c23d046a12aa001c0c5014a03ec0018a1713ea240451980290806103c2048413082226dc0968375037e08a40eb8969076204bc14a8985048608c41208a2f1c32153c54a8597019a1ee40ae81ed036e3802066ca6d1b3a033214ac375076204bc07d89f900a60a544a58ccd0b36056435a87b8852b0dd41f18c3f10fa3ae435f41d78452240c48089f5142e08f411a8a2f130a196c349861f0dca033c29f41bf881e26dc204812d06ea100c07d8b6310062e140db81ed163602c46798158836f1df445d879d0b121d5426687fb1552104420987071202285c3bd8d1f10d619942e5874c80531c1c481890113ea285c07d8187005225a433081b713d62d8c6468a4b025a08a436f89b7037e26141a484931462075c21f843d03da076c0498e6b118e232c53687a70eaa2f4c339860b019e375451741d78e0e206c40e8aa914da1ad43a787550b12165c35384ab048a03320dfc0fb036e32341af8b630e0e24044fa8a17048606fc1208a2f1c32153c54a85890b2e210c6ce88b511822aa4412878717fa1d3c21f843d10520c440f68e00836f1c1c3fd877d1552207c45d874f087e10f43aa879d062207b40ed84cd0cca162468f4029830e240c48089f5142e03ec56a8029130a27ac5b18a4b025a08a411e89b7145e196c349861f0dca033a0c3c94b199a06162cd8a74819f0ff41a7894080531c1c3fd877d1552207c45d874f087e349c68e87550f3a076c3cc84cd0cca162440a4003818a029407e89c503e21b1c66e812d0052100c20789bd06ea000c4b7866105022e2c1d8812f05a61ee43dd8a3f103e2d8c2228c49028a08a419580a71c66228a001c413081e2714511890d0aa603ec00189510b2223bc40e87b903ae13cc1694003938a03ec0f883bb13161044209840f080633740968a23121a28042a983e3030a0ce44f7877b0f62033c5f8838700aa018414c829b0ff6200c3be8b8510ba21d440f82d3000636d418f84750a3e31ec6e481868007154c0014185880607c466e812d138a103c4de8c4106ea06dc114823d146e128c32d861f0dca362c1e682e9030906de4e2840f137a07c466e812d0aa603ec0db80a90706016c1fe87b90f7a1b947148a3f14921e0434c8389054e1b843218b8d08d2187432741b7938a103c2088413080607c466e812d14462434500855301f627bc3d880cf07122b8c0db40cf921a280407d86e1019e23c451b84a3003a015432d8d8b02c61b943dc8e6f0c3906de3bd81f10aa603ec1c487fb10062e1442e887505a638f40b1805500060c7c2c68c7b1b9217dc0db813884771aa442141cb80aa058a0dbc50d1149000e0db80030271033e07d86e111e2015423c816310ae2e32052c0fd125624c40e58403081e104c2088919014a198431080cf081204b2067cb8b119e247c492837505020ec46248145014e0d4c44e80a900ca2a4406740a58b1e1e744608825119e247c49289131b8602920e5c58f0f3a22fc43a88bb10b2230441288b515521c1c467891f124a2ff43a785c904760a3409b843d052a041418880cf0f321e143fb81cb067508ee2c7879d116a2aa45fe85c9117e21d44608825119e247c49289131a4e04dc08280a4820722ec3ce40cd947e1ad41c3858919e10296067823b0149031607e8723019a24a451381f11ca6040c096871308120d74650881b103a208c4098aa9147e21d45a7874f062619ac35284830cb61a3c37d86c30d8a153c27b80c50bce141c2c084cf1b4633f2241c9f111fa28a453c8b510466091407382430eb9040e51381f10206252407984c907ca120a264c103129203cc38d81f115da120e4c183bb14ae259a081c71b07ce2f6a066c72301fa040c49584c91caa033450183e5199a2734241892b13d6200c5c280fb097b2e5c50540cd8e4624ac72a80fb130a03346668a57077625a2241ca5712d10c762418cfc819b24ac07d818f07ce12f44e689eb0e2610241ae87fb10061df44098b8510ba207c5a783bf056e1c8c72a8901142e295c06689690a9e0ccc674843b03b61dec1e788650f8e142c18e852a8a17142c286817c899303f40818be9097b1c8c72a83c7925628bc52b834192f625a218ec4c90ade1682164c7231caa1c6c16441bf991a12f45b1410381fa040c07d855303e23374096871b0682103c20981bf07ca0f9c292881d0f7221bc222831d174a058c62c80b113de1ec41e389350eae0eec52b89328a4b154c07d8a3f11de2d8c2c08591126a1d5c67e8243129913ce3d883c6837f0d04209840f020607c466e812d0e36154c07d80fd09c223bc40e87b910de111418e81bf174913862c084d78eae1cfa1e3c591078d0d0608180fd005307c42a980fb087e36bc40d881d103e1b6c370835b06be0d845548a3f1492) (ReplayFast.packedGroup 6 0x21e0188079000a160c2c685910b0207c42a980b1010e1c4c05781d715e204ac0e48e5b06c62c9c0218135026633fc40d8a5d10262aa4111806b0e9e1d4418a8a19079e139463041d78e260ee40f8872301fa022467f881b103e2aa43dd8cdb03ae030410480a1189e0d5a0ebcc4f0e9e1a943a8897914321d5c2698988815f00c403c80af0009072649f810f023e115a058c03100f2001407280af8b02022e26b86e90729021e2c08757011500160f88553016204b43898a610b8e001404381bf015e08cc08241bf903e208c3dd8875098a058a043c55303e2021c07280f5167a072410f805b0672110c40d881d103e208c4128aa914922bcc3dd87e110ea05842f38e8d09f606fc68881e8837f075c0df421f9266254c3ab8aed0d2e1d0c38c87170b72114a0ebc7190e2e315c059412b83922bc40ec812b0076353a002c1f1016204b467f85530e2629842e485c709d6206c40e881f104629744098aa914921eec43a874f19b6011c07280f501f203a400281c995e20e6c1ca825904aa0dcc41d4005967a001438c87171a22315c0598ca71266114c3ab8e9c816724e431f87570e85001638981bf06c6088c18a87990392001425482be816307c42a980b303ae08c410f80b701622f8a119cd7702c508c62e4810d14c221bc5248bdc843f05ac0eb81f119fe011e2a985e7155e206c40e881f155229243dd80aa8087011402180471ba5077e0f885c9021a04d4530886d0db62902059c36f03e2154c221881b103a207c4118aa914921eec43a810d0bce077c0598a7f02c507a607480f900d60a9c14e827504de0e7c70f8771111e210c326870f0bee1d3c37186650a46184a0efc5530bce2abc1b78a7f0157154c66d806b02c614c464c84590155075e1b78a7e839306fc0c08aed12a506fe5768972829f09cc14e814f074506de4b98741127106066bc8d0c803f007c03b416f888a29cc0ca408b8e7e1c6c045412b86da1e42055c495025501be17382e300de02ac15e82b91a0a058a0b5c879104a33fa0a0c64b128d045626184c7022904ae27f884d109620543c2870f1a4101e60018079018b2ecc4aa40218042031203cc0310006267c09581f10aa6266446f8141126e16440128d5d132d009607a87b90f761f2c524881f032e14c4222843f1a4e347401284cb066601e20a0c3e717d604b41998713081232bc40d881f15521f843a786a5132e018415389f3053a190c32489a104da2a8c4d1412b8062000c4cf812b126e082c4d08b83132d04ae00180f78eae1d145bc40ef80c2265a076c0d719762eba03acbaf024d00c607e8003122e12dc63a892b01a624442c881eb0052233c48f80ed01ca03bc1fb83e1006224540968cc5049a206c40e8713125e2aa43e5874f1cd6065c353807500e21052077c591041624b4491864b128e207467240d387f2034a076c757005224ac467891f0e4603b41fc83e100620814488812d1c86206c41181eb0e261ce4554887514c21d3c2f386a509ee248c3618e8d09f2195450c892e81db00a44958b3d0416246449680d3122203bc49581eb119e247c49289230c96251c0e4881d0b9203b2077c0d3122207ac105892d167a24643ab80290c8e09d40b789150d2e1f5c0ef40d38eae120465185b9019b1a543a140a58496096444e403187ee10f419989148053100c2078409123204b41b68aa7075e0f8419f839301ae085c01d889c800703f4001891d13c2277c2a980291bfe279a014c0fd000627844ef891d01f61c8c052800300522ecc4ad4029800600a439180fd13c2277c48e855301f623ac4ed8031127a034c4df835d0832106c20e838910062e141c1877f0f6203342c0891d1c86074c71589d8819b03ec07780cc8063154c07d859107a61ee401840d38e361c8c00183e71922050403d40cf8bfa0aac31a40cd827232f40af40298e4603f400189e1123a277c07d8029014b324406685810b2224f403d89bf13d6200c5c280a4819b1c8c648855301f623bc3dc80a5814a08f411a89e312ee082c1fd8031127903162a985310bce058c0598c99092a13fc031878f10a102e609987788053000c07e891d13c2277c3918b630ff6200c4098aa9192200a4052ca5712b5024e0be866b02d500a65c2855301f623ac4ea8383005216042c8858d127a01ec4df871306ba2d3c3a8874f06262c3a03dc71b166500a607d8553170a0e0c42e82f511d6276c29581f90dc21b643a8874f0b9201ec49e8029137e0efc5a7817d06261f0c3cc402987ce00a203dcb8500631f044ec402984160a42001c0fd018a000c4948a2711fa27c45098a2d03e200a4201840f0812104c20889b5025a0dd403d82290062259c14083b1025e024c4c18243046209045148e190a9e02944f78e010ee2200c07386ca814b04b41ba80a481270dd41d8812f13f2014c049894901e6378c3df815881270dd461f83e310fa3ae41d040318452103c4da8409025a100c516828d15ae00c411a89491452260c32d83e30d262edc30f86e5019e013410f407b9252289c1c08a2d0052103c4da8409025a0dd420884130806284c4f888fd00f6259c14083b101721df440f88bb19a2378c3aa879d0656252433985810b261614066898301260f8c12b80d7025503366ce81e88127284c47e898301260f8c05481ad03020eb205cc40f136a102420189291426))) (q (q (ReplayFast.packedGroup 6 0xc439488c1117620943c387f310b2334466d8d1103f20ccc4f787990f1a1ec409c8ba502c203d407c8e1f00c613e435d801f0cf20aec1724031881204b41b7840f080600c40f4895312e6312473b83b105022e2c0a283ad10760964032866114d107a61b783dd19060e4c1ca89570076093c1d88145108d00c62a981f1081204b41b7840f0806163c383803112e60ec4097897d00c2058469e87b88063154c204812d06de163c38383dd072a0394018845d17a100c6204812d06de0f741ca83930076098412781e901ca07c42a98c59082610440188b0d0f722c8a0f4c4030a0639c442741378b1e20ac43741058e5229bc66840ff8b1e1c1c21b851d0006001407780fd005a233c01389250e5222d446088bb117e04dc554882510b221d409f892317fa1d3c082843d01fe24642e286a506220db4320848d125e3a5435380a5149e0c2a0efc1f10aa621b443c8a5d155220943c38a9d02ae06da0ebc417154203820aac5531036207c0aa87bb02ad01be1b18713066632bc40d881d103e297440987ed0f762d1446a815700de2a3a0e5cbb90dda2a0a0dbc339066206da0abc0f9039505565548a5d1a1a06dc36d836706ca1d3c3b8823a816b154c0ef81f10bce2abc221881b103a207c4128a5d15522bcc3dd87e1015603e40a781b700b63a3416684fb03d102ae40f87bb103a292440d8aa903e2154c05880aa804f000c00280ef01fa24c4489858f004e100c2078409123204b41b68aa7075e1e744608145104a04ec48881eb088a0ccc48a83dd016904ee1ef8b3d03b2085c671402781fa0014498858f000603bc131891102aa098c488858f027624643ce8137004d055649883f50f3a2e5448a413b86da0e4c59e8ce3049e094c48a8b9d125904560c4892081df0454204812d081e26341ba84110826100c4d2858f0e0e03f448b80ef0cc20ec41408b8b116e07c42a989991326237c4708c49028a0d4c05388770152019401882b304ba2682077c409025a103c4c6837508060ec40978955134a163c0f885530f3a23043c380ee822b269438380fd14e2245a077c0ef02c1022608f88a280631dec428858f0e0e2abc2f38031158213fc33a807988de04ec39240318cf604545ff402d8e0e29c2002c03100f200140168155176602220aac403081e10244db814d825a0db438d83e11cba055c1e5408992d2078c04489850666041e21d805583c603d402a408992d203d40f1818f07ee0224195875715da1a5c38d87190e2e1d0c05fc5bd0117311426f8c3b064a29da044c44300ab207c3dd84bc805b001403c894b07f20154733802c80ab0fe4201840f081226dc096836d167a1c6c6c4808b079500b60028079006203f4083802d0afa26dc4b4833312960fe448089f5142e1c8c02a81d303da076c0a680bf139a02243898caf06c616042d485b91036207435f8a5d10262aa45248663170e329c1df87510a621dec2b98477109102fe164894a80ab110c40f87e102aa016c02a80be82ab0a9c505864b17d228ba05fc81b14ba27d450b8ca7059204b2016c94b07f20db459e81d90786086410b821d07663a0c1d7812f01ca25a41998723059210c465780990652207452480bf0412153c04486ff005a1cbc39a8670817f1c8c5c081d3011216040168717017d041e4a583f9020e26120a6c0f901d205540a68ceb07462b2414e41bf81f203a40a683a707461b6c1b2874f062a257a083cb1d020d001603c8031000a0f84096817d816600862c880f508120082059c3f911a624fc4a28c7707c204b4204871303e2154c21f881b104629744098aa910ea03843a78aaf016624e41b18b45044604cc5a783bf062a084415e817d0f8a1f1c3e48771079e31ec07c81be81670f840968409087e207c3f087bb176631dc1fc8933066635bc0308942815f038c1938e9880d7164407a802183e2154c0574005806207c42a98079000a01ac201840f081204b472e8175016603d42c8816f032a0ccc3e687cb0f7621644378163004214c20abcb3d01b2022a059c36f0e360f2c72e8b8901b2022c6a68219072501ae0f8855300d603d42c880af99ca06fc023406b83e2154c0eb812d0e2610fc40d881d103e208c4098aa914921eec43a806b01c22abc057839d06da2cf40ec80e502ba04bc0ab83b3077e0f0410b86e106d60af40e4837b0a5502be0f88553087e208c43a8aaf103e1eec66d871310362aa43a780e100d6204c52e808706c62d141118b4f077e0c5415e80af026605f40b187c70f920f3c0df805d13d231ea057c1f1087e206c409808706c62d3c15e8a5d044608443898aa90e9e0c541df8553104621d4557881f0f76336c070806b01f203a40be80af0f8a1f1c2f38771079e13f44f44087810e1c6438b82cf0165075e2a9871b171203945d9812b016207c438d833308861384023c82310ea07c42a98231008d06de0358d0d03021b6c210412b92661d5c5a34087963224e2002c07901fa0014201840f081204b438d836f1cba0f2c043818f17120364045812712e6097c1c9408786de1c6c1e58e5d010e0364045897318a23532045c1d90c4200ec10c8c68810f0dbc59e81b707310016018855300f200142c08591010e022c07280b11766087a058c1f107060ce45bf40af9026160c2c6859101ca03e40748521167a338463d88430ee21f241b4817d0425) (ReplayFast.packedGroup 6 0x1bc010801f045202145d989328127007c114802d00da01ac0968043086e03f4037817d010b00843898a01144625bc04289bd06c6075c5088cff014a206c2c18a5d10262aa45a28b4f077e1d3c0998092810b254473a8d4701ca022467f8b07103e04bc3dd8ba480df12dc498404380d604b4036802d003e02dc0f88553004203bc0218cff103e208c3dd887519b6055c55780b319fe206c55480e1103e1f844098a5d0e2628044a889bd036e0fd41b18b450446262c1df81330526218c644404380d602dc077812d0042154c0f8806d005a007c114839307361ba4377837306e2039404281c9164e010c0ef812f011201bc08f84630a9a171427085e280df07c42a9804303be316407280b1005a007c21b80fd0a3a08140938e43003a1604653806f165e203a044c08912a103be2a9806d005a007c114843701fa14740ec8d4701ca33fc05880470b02390c0cf8204816f01ac096806d005a007c114843701fa147449880b712320d8c07783f707f224544888205066608e40f58e431b3e24b439b8ab9125d03be1b1891f119e1c4c1c9839b06e60dc4671889d12220074672881b14ba204c55483a5168a0efc0708796816f10dc07e802d126201ac00f82290a3a0db40ec8b1707f2245410282391c8624b439b8cb480d701b4016801f045210dc07e836f01560e4c49883df00d62542036c43701fa007c016806c81570dbc0b6406d881e1024201812d06de08a41cb839301ca0f841ee83df126226f44c58ccd12a22a9c2c8812f174a1ee43dd87cb103e065c16e8444805b02ac21b80fd0a3a000c036802d122d02ae21b851d000601b4204898f081e26341ba8403075e007c07e89170156255414189a304da154c0f88229016e26842fa858f0e0e1e745598997116a1d2c3228886816f0dd40f8865f11c2163c3ce88c118921e1c1a983508157103c2098411133202aa05ac4d50f3102ae2a981f10b1e1e7446088bb104a1e1c42c8d1d19a207e414c802702c101be2a980b10532011c54e406d8e0e007c114806d14e2154c0f8858f0e0e10242078411082604b41b78137072e31642f380e5161a2f4440e87b90a1a33445d280b7004d01b62c7801f045210dc28e800301fa233c48f879d116a22ec45f8aa910b221d449185511d1a04fc48c8d4701ca0bd4036812d08122ff42c7879d116a2aa438384090e9e171c2a888bf10ea3a3445d885910262f7c29886e108d62d3c50c83130cd62102036c58f0f3a22fc43a810d1176216446087d1104a2494467822907720dbc1cb839301ca0f741ef8bdf122a244428681eb132a05fc0cb87c705ba0f3c2088440803f10dc28e8005003e288c50080fd1262243400180ef00de25bc036835906e60dbc1b8836d025a228c36089bd0e26008400e89511cb20fd45088cff1316029440d8a5d10262d141de8133057a0ae4655406d886e1474002801f00de25bc07e800301de24c42a981f114462804036812d0e260084204895102aa262c67f881b103e208c52e881315521eec43a80e1155e2844052858d01560d8c5a283bd077e04cc15e81a681571d3c35287510aa607c45118a01121a26f43208a390d4e28643ba805d0f6637c2052c4090e2633fc40d8aa90e9e1a940f88553104621d4557875101c2204c52e80211446280448685e71d1a13e40238a1901d228e432089bd06c6088c18a871480db10dc28e8005003e01bc4b780fd000603bc49880a512a201ac2c8806c814b0f7c758406d803e10dc28e800500de25bc00180ef01fa24c42a981f1121e100c20789bd05020ec41d78b8b025e02bc102895101ea2e943dc87bb0f96207c4388197088a179c624814500da0cac27b80a711ba228a037c43701fa1474002800301de007c49880ab025a00844a880b50b061634037898b07ea04140aa406f825a02942a981f1144628044868caf066601bc40f89bd0f761f844618d6e82ab0fd41c9839516de00ec12788a2816b10dc28e8005003e03f4498800301de02ac096802112a202944878a1100c202d44c583f501fe04165b78371115a228a05ac55303e228044868caf0666207c41187bb0fc221d46b780b5137903fe1fa8393072a2dbc01d824f0e4102ae21b851d000a000c077801f01fa24c4052855303e2288c500890d06de02ac2c885830b1a25441ef80af16de0e4c1ca803b01ca228c058834713160ccc54e8b8102aa04bc16a89bc815710dc28e8003000a03bc00f80fd126202940b584370a3a000c00280ef06de007c07e8931014a154c0f88aaf021a179c50880ff131601ac1998951153a0f7c53f80aa81ff0dbc2a9803107ba28dc1ca814101ca1ee45cb40a58806102420789d3137a0dbc1d780af12a2164405240af86de0f7c6268392814b10244e9836f0806103c4de83af04da0ec4097855303e22844030816111fe1ee41998141131600c451b406586da39dc1cb826504a61c840a28baf0a3202bc553406380622454199844103d624441ef839515de338a018c3dd17cd009e0228542803f163c38384370a3a000c00280ef01fa03fc2018409081e04b41b7801f004e246473b83b1075e0a045c5813b0e52244446081eb1892051441280a7014a22742228065065629ea00fc4370a3a03fc2c787070006001407781f10aa604dc2f3801f016e041200fcacf0aa6163c0f885e718b2104c208840f0e0e)) (q (ReplayFast.packedGroup 6 0x1f545368b4f05b61c9a02ac01f000a25a421b851d0006267c07e892b005a011c0c3818f008626141b68055103a29b458a8a2f04b6089c71f4055886e1474001801f133e00b407e892b000a25a4023818707be27340c78043130a240450b843d080e0cac19783370ef621ac33087010a9e01541148a5504b603245178b150cfa22d44608aa90fe62ff40368d5b0b9501b64808a1708f211d44af807705720b9202acd47055a09fc1e140478086261450b84030812103c2088413139a26dc1b783e107be28cc4a58ccd0e0e166c07a8729118220943c387d1088a065c19b8073076204bc0ae81590aaa1e2a021c3dd007210244e6402d803e00144b4802d176628ca016c043003e00144b484370a3a000c4cf80fd1256399c0c34005803e10dc07e892b0a3a000c4cf802d000a00e44c28333008e28cc1fc894b199a041a023c4370a3a000c00f899f01fa24ac01680050072261419989f5142e1c8c3838187087a0bf40c783df10362074517812d14ba204c5368e690f3a19cc33f85890cb6011c1e1805504ca006c064806d136e0d8c20b866880db19cc02383c3086e0192035c1ed0f3101566a38bb7136e1c44518403987ee0fd40c38a32800b007c0028039047228bc1158237086e1474001899f045207644db805517d228ca02ac333005a10dc07e801f125627d44808a17087a0cf440d881d0ce619e433f8a5d155229b45db8bfd0f3a28c42b582870172212201cc01f007228cc4c28437005a03f44958a03129601545d64039803e261421b851d0006267c002822903b226dc01680fd125624044818a170e0e061c0c78d4900720f0c00d8bef010204b4035879d0e4e160433982a1035e0c141838319038100e621b80fd003e24ac0168187031e1c1c4c2851d0006267c002822903b226dc4fa8901142e0034096836300d601b2002c4370a3a000c00f899f005a03f449589f5142e00145198707030e063c01c812d012632bc199881b103a0bf452e881314da28bc3ce87270b2e1624339865b008e0f0c59e89b706c60212049c01f086e14740028a33007204b407e892b005a061c0c787070006267c4fa8901142e261405283c3167a26dc1b1806b0f3a1c9c2cb8589012627d44808a17080e349c68e8ac10cea28bc32d81ca80d722d40358a5d04de088a052c01f130a10dc28e8005146600e409680fd125600b40c3818f0e0e000c4cf89f51202285c106824f03b226dc1b1806b00db1e7439385970b1201b4049c81b14ba204c042c8d5168901b633989f51202285c21e84071a4e34741958ac1060219d41128a81145d01ae1b18707116a230452e8813155220945a28b87082e2d3c1df8bfd0e9e3474068866b0ae60afa01cc43701fa007c495802d0a3a00145198187031e1c1c001899f13ea285c1b78039066632bc17e881b103a28bc52e8aa914da1d3c3ce8d9d0e4e165c2c488150ce6225c32d804707862cf41cc89b704ca006c036828703660e8a023c253168100e621b851d0006007c4cf836f01fa24ac01680051466061c0c78903130a00341e18b3d073226dc12f801b030600e40e9806d010a020c2c0804700d5020e0c181ad1d16038c04186e70a362d4a042c01f086e03f42be892a80d701ac5c0406d825e0f12035c15d00d611c43db40478a3a007c4818437000a03f4495802d1466061c4c28003133e063c00683c306de0e6412f801b030600e40e9857d086e03f400f892b01f200b428e80051466061c4c2800d0006267c1b7818f07860e6412f801b01920b5c5178b3d136e1c1c4fa890100da011c221881b103a207c52e8aa914da1f845fe874f0e4a053c5b586750cf61ab44208899112e15c43b88d790bf21e8a023c985001a006c0c180c9136e0ee4519843701fa24ac4fa89011206285c19583310672021453687250cea011c0d8843301320c8c10481150351011e4808a170f32011c3f382c0810b20240358181026a1e62036c43701fa007c49580f9005a14740028a33030e0034001899f06de063c1e1839904be006c0c182d7145e2cf44db870713ea24044818a1715f60f2409782ef058e06940e180a7015201b4221881b103a207c52e8aa914da1f840c082870e9e1c940a788970cea1ab2036c06b14922bcc505864b186d01ae40487b909e20e8a023c9f51202285c3cc8ceb12be06046bc85f9042a2032016c43701fa007c495851d0006267c20489cd00860f841ee83df146626144a58ccd0e0e00b2021c4370a3a000c00f899f081227341b7840f136e100c010402d8666166c69f402183b22a9c59e83af0076035c10b801a803f10dc28e8003004200b44d280c5086e03f428e8003003e008401689a50086245c2a981f11332264c46f8047126e01ac5f583e7046e08ac67f812d1036207c411871310262aa43dd88750e9e0384557806d1c56265a036c55301d2387c3b787af077e0f041b18313016901ae01084370a3a000c01689a501fa245c00f8043008e03dc49b40478aa6063c07a85910bb202c40234043922e0314204898f08261044207855303e2266446f804307ce0f9449b897101ea1644012833302de0e0c0ae80d1004d010e021823904162682021c409131e1c6c5768970804301b4016801f045210dc07e806b025a010c037808501260e4c1cd837306e2008408f8bb3108d008621b80fd005a01b4035812d0086) (ReplayFast.packedGroup 6 0x1b3c237864b00aa26144bc88db12fe035200fc0011b0a00144ce88fd142627c45048a2d1452259c51380610e0e155c0718983010626d4075801f047e08bc20781f1147a10346f081330b8e02d200fca2700c228b432589f1142623f420781f10e0e007c2068de117761d3c2e380b682bb0e6c1c983711a6103ae20781f1000a28242ab864b0e0e01844f88a1311fa189c0c38275091a20f444688cd1ba605bc5fe8e6b025e04cc35385c703061aec06f849f06ca3a12071c67d1a6d020e0008a090aae259c51680611aea2524131805f0806097c1278aa7028a229a02fc00103c607646a383dd01ca04b40718162807f00fc23040238c96104420980230b1616744608ded1a46377c560805f03ce2eea031c5011a7500a611e870700fe008c46088cd0eaa377c3a7867b1bda0a7a000c001010600a40758083005201fc21b806281d710dc075806380c603f20a1c759158503ae37986f5134605b44c640638ec229aa014c08300c600a2064c707081e01fc64e81810ff623044668a5d1bda03240ae406380fe10dc0314029800200a44ce40838002020c0a18e151225020e48b8143034e24c412880eb1232103c03f8005125224b404185ab0b6e24ac488872d19c9020e0418adc81d7094456980eb00fe0014494892f0106169424681ac810724b4323807f000a24a43ab808281d71d6437d8643092e01fc00289290eb216ac56e8083925a0a3461e8083124a247c46785f516061b9c39d8673194a16bc442891b104a20143f981bb07ca0e34488891501d60ccc60882e713de064421d41ad8a22051a0d5c64b0e0e01fc011888511821b8c30780c71bbe37b433d8cf0834f245c0a18925123e069c48c8e1b036a24ba0d3c91702860a3403f800512521c0432181a7036a24bc246865b125a30f42fa85111532051c2bb8b02834f245c03f80051b4224a20a1c91700fe00142ad892881bf17d47548b72810b1a5465140838e7e1d0c3738ca309b214e2036c0830b6a169c042401f919a231c4128a6d1b86364c3fe4001803e00040368565086e368407e81b50acd01b61c08029003e00044da84370dea018a00fc001070200a400f892880cf0fdc576401f8356156c31387010cb612340054001870200a4036801f086e037c2b280670001037e21b8967034e28ac3798c1901f901b600f8381005224a40f98912803f050c1468381005210dc0d6801f00da06c42b280de836328ac2b08516803f0e04014801f028606b4516816d147106b621b86f300c5050e1c08029003e24a4498813b8eae2b0a00fc28d086e007c000cdcd0002050c09d401f803e0e04014892903571374497401f886e1bcc00f80639b9a03f200fc7070e460db41c08029086e24a400f891102462f141ef83f5122a248c3248dd900ca24b200fc91f119e1bcc3138707124612343248da1125616540318b3d153e196c49685f51bce3764394867b003e22d44608409155220945fe8b4d1431018e3798707024a044c44e81ab125a37643948063116a10245548e7b17f906ae32d87010a6a094c5634063922a007c0d54029800a00a40d68cc5027500a600286f30052245c0a189a28053001401481ad0276195464587010a9e15841b686d30d9e10dc498892b1246163c3e78bd1118222ec072882510b2351c2f4892d04b601940318912827718f42b086ff0ec21b52052c36314ba204c5548223169e1d3c18a866b014a1ab43ed88a0805300140d68409025a0dd42018b8f0e9210240968403005218f4645813a835b0ac42b381438ac206d209dc375035a0dd41d78143171e04ec48841438762050c5c786cf124624ac2a889d6835b2e3c48b4143828624c20a6c437080610240a641718806103c3608e5d06de1c6c1f080ab17120f2c01d80d902e106a6114839a834f158462940298052245a052c3630e26029411141a588ee14c20cfc645140d05be37b816e822f01fc08b41878c96102a0c2c7570bbd033e32980ce83071b4c510418180fe0a3a0bec45f1a5900be12e802e80430db4010416f8c8e1fe20b6c56106f105ae03f83a8810b0f8c042403787d600da0aec07f116505661f4826882a71c6c157414f8d1e3aca09fc36d05a104de1f08af880ef197c12d8da900ee0b2c5ad411584b60762086c6970fad041e57f8ba880d7076c0354105802e003c34540ef9aba038e5be8266819332743fd8a5d05e609cc20787670ea21d3c19c81bd113d03162d8807a81731c1c21287290dbe22ec43f8610816f19ec33a8d2e816b1de472740b18162207a054c555015100166c280048167076c685408992a2043c04440b18f761f8466440a983c6166c012c0251ab902961de821104f5024e03082a4810b2d4c38e801680630dbc018408183c6061203bc69b1b51011e383804680db1d645c94055962a19f411c8614808f166c69c8a9280872bc441c402d8bea191c667401f92360f7448a4005803e00b45198005176625a2016c01f005a01544db402d803e10dc28e8003133e00b407e892b000a011c0c383df139a063c38389f5142e0d8c021881b103a29744098a6d168a105c1df87290e4e04cc2b785970cd1010e00f84370a3a000c4cf802d01fa24ac0028047030e0f7c4e683630e0e010c4c28901142e10f421f8407065e0cdc3bd886b00da20244638b4517fa06fc0a985cb0ae216245e8406d8e0e)))) (q (q (q (ReplayFast.packedGroup 6 0x184012402992aa26844cf864b00c21d6401280c503c624da012c23900d50086236867b0936350c3934007800e00846c28025005200c421b81f3019e28b441f8004805300a4018c867000a07cc51640298cbe1c0427a8028804b00846c280070002052c4b78025025a00c4389840914220184519855703e210dc21f8a3d1036207c0978aa90f7638f40728065134a01fc00187510ab61444603402592de052c012803190ce0014516855b015100965198a1106ea00a432885fd004a28b428886f10e3a1c7c0a786f8804b17f432883750aae07c44868a23000a01fc4d28701068602bc4a88591004900a641f8005145a156c04040218062008400380010296017c05480290a22195c30b40a98052239a040c5110cae0dd424681091562363c0a380d70aee1c7c6e5819b0de2180423040778e3e144a02fc55b0041014e38f847c808f14442e688fb0ab100c601080070ac6125a010c437016a0084017c07f0005008605a80070002052c21b80210cbe00c4504899d144e01dc12d81f10aae09b4017812d081210fc40d881f14ba1eec11189b5022a09fc6a38d3101ca10040298162805f052c12d8077009e2824513855703e2197c383836f072e0e4c1ef89490b2a0c5c02389b5005e103c6328c63024e298424686eb01ae2bda023c36f07260f7c1cb80e50296011c201842f087e0d4c40f82b30f760632023caa7189205141a98e91024d00c600286f50062011c00286f3086e033c45e8a308063001437a8047000a1bcc32f837500be1c02010c0b50e0e001c0008437004204b4204803114122674513896703e210fc40d881f14ba2aa43dd8e3d01ca01944da86f506c6088c3a78b7304da1a94515865b154500c600286f5008e00143798707086e0204538899f14620db432d85fd036a01941a1828507850086010803114122674513896700c2155c0f8836f19fe28f440f812f0f7638f4072826312920f7c3d6839904a6099445340318e0e001437a803114e226da018c707010229c44cf894b07be2dbc0ec8aef16910086201840f004228244ce8a2712ce26d40308aa703e2155c018812f13060ccc5f64021881e00140238403000a22f44808a171416267c4b480a900420f7c4a540b5896a001a059c7550d1a1a7a041caa914ba1c4c5448b4480d70ccc5dd40638336392a02ac36f07be2f12029c0531621001e0008007029601542ad8029004501560038da10073156c00f8029836a1232011c55b0015007e2ad85111b1e051c25885771afd001e00f807f000a28b4003807f000a259c03f84371b8e000a003c07f000a28a44f88a1311fa001c4da8e1b0191001e03f843700060014514823d0ec22824325800100c227c450988fd073a01ac5158655000e00e40118028807300e411e870711d2260c4f88a1300fe10dc00185d30002015433183ab108a04b42b7840906ba1ea202ac07f086e000c2e98a1313e208f4325803900aa1c1c474898301062d2c47a86730cea21142b4856b0742018c3a64083929216044f88a1311fa174c2348473010602cc2b483a0816721142cf85f7016a2182041c5010d32341a003c64b047a109405c879d06be0d8423988c1000e20943f287d91a4e09f2035c07f000a28245148039086e000c11e87610c96018438389f1142623f42e986270bea12345a1867500d6160405b854f010601540594083847a27c450988fd157e06ac0418023119a04bc0c140b780fe001447e8a1313e22824514806b0b022d0c33a85f5007210dc001823d0ec2192c03087070ba6382402a855f016721142b580b31c0a02d44008a4d018d02ce50988fd00fe10dc00180b703a602cc2f885ed061214142e78ada816f2eec4c08af4816b01fc70288f11b6501ae325823d0e0e109405c879d06be0d8423988b511821db43b88aa9104a39ac68e806b1bd1020e030823d03c603cc0d586e117e50156370869f084a19d42b688448073192c236867b1695007e0008d85003e26744d28997133e00142aa858f03e20c5a00fc01f1b0a000401c86f30dea38540418a2b00aa26d2041c6f50de6020c51c89bd00ab1954141864106da0152041c6f5008e1bcc1b6805f917a28c433082830c8201561a18baf0c7100e600f8d85000200145048a2d1452289c2ab81f1007226d4207826312920bb44c1825507ea057201cc6610002001401c898304aa27e46ba805300be252201cc36d000a19f458a88b5118222ec53288250f0e0bec43f843f04da0a0c2018a2b154e17d43228bfb025e18342478160803f3614000801f0da21b4c01c899d11be264c4cc89a1134a265c4aa899f00c21554237864b0b1e07c42f48d4510be216c42c84f90f0e29344388e3d02ae1d1c3068aaf01d22f0201cc6f50d9e000401c8a2d1452259c51389b501c6020c4c140398dea1bcc36986d1000200e451b896f147226f45088a330caa0db4030855508de192c5c186fd12a206140aa812d13160f7c1998cd3148d00e637a80010072011e45e89b680731b4c01c896b12c225a42aa846f0b1e18da01cc039117a28ba01cc055007222f4505403985b21bcc36986d10d9e01842aa846f0c96011c05a885f10b6216466987a5149a22ec198833909361d1c306845b09d2122c3d082290cea209c20981d91c1600e205ac6d30a5a14a4072858f1a362cf202ac6cf00aa25f40718a0a80ab) (ReplayFast.packedGroup 6 0xe7403289bf12ee32443838d570ec223ac4ed89d5014a256c05a807d132201fc11a8b7706ba10943fd88030efa164c2c2881315522e1445d80e10226051c6ce87b1158207bc4ec85571c560b340738138816b32443838d570ec2277c017858f0aa605c44c8893d03b22cf45b782290076276403c888b15de278a052c1f313be00bc0b88991127a07645b78a5080fb07640168b3c806326fc4bb8c910e0e1d844d48363083201f40188991005e156c2888117039d01f66ab89bf0ec2042c48e89a9083212b44bb8c910e0e02944ef855b0a2201f44c881170ff62dda052c8eb13aa05c4052407d821624744df89a908320d8c256807d0ab614444f1810913b2138c07281230f6e036a032c757137e25dc6ab8c9111d627541ff8401017a063c48e8065135212b401880a513be048c03e855b0212278a052c41906c61c1c2c785530f3a22d445d8a5d10262aa442c8417170e2dcc1df83bd010e1d3c5fe81f90ae60af43b780b5108100c66ab80bd123a26a420c8363095a3244383876111d6276c4ea895b0016277c4ec857f0b1e1e7445a88bb14ba204c55480a50fea088c1de81130e9e2ff401886290c560af435d849c80fb26a420c8977162a22d452e8aa90ab614445fe85c508cd01963ab840107fe25dc648806513be054409189d913c6351c33e8b15045222ec43f807d09dd01963ab83ff017a2474200897719221c1c6ab851d0b1e154c08c88bb10b2276403289e31736383403c40658eae196c0328391021e047c2cc888a82331d5c648813b0e5205442c789de80a71c7402941099b4223b45f28dc504a6099444585150211042e25680fc817b042c6e680fd095a15841b680bc8217042c08c888b06e2373407e86f3095a27941428b748137026c535417182e2216445d8de282e303d42a9859b0a6205c40f2886f0b361ee407a85530bce276424a816282e329245368c5a82db0f6c44040798cfa01e20aac35d150901b6006806d0242222a089c41b077a0c4c3a740db8f8224f2042c0d901b60212016c03b04520e441c7811302aa222c129824f043200b44bb415b8e361cfa068c1e502d900b64f18113111608344ad8123127a047448e80e511d6276c4ea8da113c2079401680d1137e056c4f3816d8b2a06020adc72302b5034648e89e112b603444f3815b9922055a068c93d03ca1654068871f07a205d40ca8783117e378a068c93d0b2a19f40f288eb13b6062c0b6870517221cac26088c1117622fc3c387d110fe21d40ca819700e627642ab80610222161c0ad80d102f900b6445820d12b6039447685810a6605c44df818903161c1438d89e70cfa1cac45d887f005a06d44f241718b02247449e89e103ca256c47589db13aa05c40c0862d13cd060633e870d0e5623043e887f31822294c15b832d05c505c625986850e2e1c8c648873c82db1c740c541578e861cfc38c865c82ab044c528414f990e1cf20a6c0fd00fe26420a3cd9d1c1501de32d85fd16421a0c3488077172104463258d6680db0444036400380fe19843b08a9f00050516000875b12ed04ee4f189e712ee26fc33e8a42826f19f45b6413393c625dc11c895a825f085c10d83ae822b08f4153406d87c60df4036400b8ab62a7c70c86b7001503e62028bf714de3392077c55b144d03b633e824300f903ae08f8d4e815f16342c18527015d038e3428c56819f20cc24d40c9891a1532063c341145d01762c6849880af1a1463f403180ba015c01840c58b22065205cc11f04ca0e6205bc82d0f8d02d607c81a4816323143838a22815f05f4308408786d215d2014c71d0051021638e8b5680d71c5c3ee4047810a1d0a018c3a5074e09e413b8bd8802b005407640079bc603cc621400180022ecc00340298cda0f42012c55b015d00060008321000d00060008007004a04ec4b34025800a1bcc662896c8003001c3ab8ac3004a02e40038001086e031c02381f1005204b4018899d00fe0312018c0ef19ba00c2014c029018d011e5178a271bf2267a012c0070eae2b0c05c8047000e000405b80b5025a02dc0308757010e28a450989f1144e192c0f88557004a01ac4c180a915da16042bc8717074216e44a48ce51036207c4118a5d0f7621d471e80f11d1a03946538b3d136900961fb80251305021e03080050aaa03bc37986f5019207c4058808707f224e2058ccc5146a0c0c4a780b107f22c7469a8b3c816f282400286f3198a283a05ac71b07c22bb405b80050aaa02d205bc0611452289c4c181f100d502d6030871b07c22bb43ab86f30dea03240f880b50dfa190c058ccc5016e02c2064ccc51461031e4cb8a0900fe001205ccdb1000d00c601880b8818b000c4ce40b98fd224da058c0b1088502de1998988816b26e4035897281530fdc4fd406b86662ec44f9405f81e62f22023c007176600040038409025a017c0a580a900d6156c0238db1015f371424688e6808f14442ad871b06ea2a942fe848d010216ac023406b8e3601ac03f86f313461d5c18e406b800a10dc4b3899d00061d640628b391292260c0f180f30775017e5d980a900be265c03f80050276282202fc0a9027600a638d8437005201fc00180050eb203146d58a2912ce2524321806103c60094035898280531c6c014805e815305340b8406b87ca2bb202fc971026e2bb2014c02903e200c64aa89a10c96)) (q (ReplayFast.packedGroup 6 0x242437e86ff1796190c2a7896d141e08e40308ac3145600c43dc87df106a07744f982a315160cd418687a080cb10dc728806d1456019405780b50ba6354a05ac0f51462079437e8a0f1596217c3c38661172e25b203ec7190e2e1aba014c36f171202ac2138b61005205a2036ca9b00da2cfc03e839a815f028c497406580ca253a052c3450899024e34286ae8107164458440819706283a03ec12510d101de02f808301020db403e8393072a00ec37e86ff00ee024c0c7812701ae0ecc1548a14812701f41b683950726242c4a78d35025e170c0fd842a810710dc728408186da01f41c98395007603941148a1f13fa24245e28a9b023a253c0368869125e26241068af115de085c4b68a35158600044f28d530eb63a8c51c80d113a101f603e8a310ec21bfc03e855f146101f603e8a2b00be0f541f583ed07d227444a78a3913121c3421b85410b22153c5b48b67146a190c29b8a0e80fb00047288ac280ef0db41c9839515ca00ec0b3886915e22852036c25f049e21a2032cb6f167e34d416f886880bf00044f2405583ca017a029c455089a07fc1bb403d8e260efc5a7817702f23212017c76315850086162867d15f900661f88aec802f059406b8d80801f12fc00c800f002e11842328538800f15845ba86ef174d000e0018006803f17d4237864b05862cc2003ca570dfe276466189e512b623ac4ed80210cb6278c01e80bd123a2b0c2af89df13c2001c4d48039003e04ca003c9d913be11bc05e891d0bea19240038d47167a08a4017861113ce220c659885d159500f6010865b007a278a017c9df0b1e02f448e89d90aa217d4237864b11d6276c3088031033e220c37086d910ba2b2c49e802f198214dc4bb403d9586277c4ad89911bf22e6448e401f8ba6000c4ec803d003e264437e8cc10cb624f45c189e2807b00844ec89a9000e23ac4ed865b0caa278c4f28df91706264449e83f5035200e6030855316621f7c018c64b07162bcc5248141192a03a4057402f935202f448e89d900c2192413a800713b6275440487df16e600bc151830f045231e44bb8bef083226fa017c6490125008600186fc801b01fc2fa86471cfe3292003c9d9000e00c44f14007807a277c237802f0c1200e44f0800d01ca000c5cc891d000e1bf452b86430caa256c4f28015170617d40938cc10266008430889e7110632cc42e8ea102ad001e01c8006807b000c561402f805e264405e891d0c1200e44f080e50006295c4ad802313be2e0c01e893d07ea0fe437e802113cd008e011855b14c6123201ec003005e264452b895b017a24744d4803913c200340728b83127a043c445803d173616042c7815713cd00f6106846f00c2192c2ab89db13aa215442f885b007a2aa43c387a513ca38ac1c181dd093e126c32a86050bba121c3d0863b083e2b7a01ec2750bea215442f885b14ca1e1c3f28a4d02de0e0c0af82a50d561dda017c03d091a00e403288e7005d00f601c8003005e156c531400d801a278401cc0031799003601e803b001a279c01c8053024a047c4ef893d017a24740018a5713b22e0c4ad40538ba6264403f80fd1322174c0298121005d014e0018ac3025100e64f18b3b0cb61892006c0e5001a277c09281210236264449e891d03ca00c44f1800314ae256c4ec823d00c2155c5e44031800632d2006c00d017a047c005891c804325dc2c786610cb6256c4f1813313b219f46c6401f8a3a00ba006c51d0ba6001e0178990800732443b08d5700ca2474010800313be00bc4c88007001a047c005400d84be019448e800d0735001e6488d570ec2019448e80210006277c0178991001a001c00f893d010200961b88b1e803f05c448e400d87ea002a003cc911aae1d840328003005e2644010875713be2474003800b82e224f2003c8ed021e222c1b8800d01fd000e3b08065123a007c25689a90042355c64880031322001c4df84190ab6239c288800b090e256c0128031024624f45fb8083116900c6288855b021239e2012c5110ab6106409281090a7a278c23489d90106155c030864b019d001e1ee836f004a001c0928b34804b0dbc1ee85ee800f0f7454d888a800732443b08d570042007c01289e313520d6c032891d095a00c44df800312b608f40038425127a16040368e06806326a41ad87070832156c28884e3039d00960328024803f1d84032891d1922355c00f893d02e200e44ef401f804233044c88761005e00c40da8701091a196c00f4031804233044c887610ab600ba010c031004226a2018c761006200e60a880388063014c3b08065123a00c44bb8d571922277c05a817107be24f2010c0530ec2019448e803112ee32443838d5700ee278c010893d07be01544ef807d15e23964040cb6f111501f64f188eb13b627544ad80d513b1008658a88bf10ea22ec43f88c10f0e0e74032891d0e0e23ac4ed817103ca277c473800b090e256c4ec85570c9601843e081110b0e03c40108161019605f203bc65b153e1d84032891d0062014c1b78d571922277c0b8893d07be02e45b78aef1115014e4bb876119222644017805313520d6c135815113c5014e4c8876100ca2474018897719222764017855b00a6278c00f8b150486123446088bb18a6201443f895b070a1b7c08840538a22156c1ba808100ee17f402986f080cb02f40a640318062) (ReplayFast.packedGroup 6 0xe1a042c07b138e0554116897e80db1d6c01f40658e26271a029c4e909da18ba01fc0010005001e1eb80068037070c62f4015803600544cf402187aa014a00dc01b1256008401f80bf0df900fe32d8661018e03ba010c0bf0dfd0076572811d0aca0e541cd86ef06e200fc29e4015802a24ac00dc0bf1731005600a8a2f00022da44f040158002355c0668a270002278406b80dd003a1c1c010814b0222261459f810f002a2d7c1c9839b012e00d46b4834d00da24ea00ac0cd144e00044f080d701ba007438380210222261412f8097072a2cfc00d80d9021e0a340a58d69069a01b422681c50082030c00a8435010a019461586c90d7e0bc438f83d0821f2cfc0c78b6f13ba043a088c0d701ba0074162887f1c91008600e83eb07d2252c4c2859b004103760008d5700bd035e4b4800117962782066c0011aae044205fc0011aad025e1b883730035007600e800113c10076519875b173228cc3ad86ff0236252c495855b144e03d42a780cd0b0204544cf8a3307da1d6c21b8a0b0dfa190c00e865f01c228bc2fa846f0a62216c5268ba90c2219cc1148bbd029d0076519875b022a267c495855b0dfa190c5058a270a9e03342c0811b12960fb44fa8a1712d204a405f839315c2076437486ef06e604b44db873d0e16049c33985bd003a15dc06b8a2f0166025c6ac80c881af018407a846f0a62083c42a885f10b629743c38a4d170e33bc08c40bf9256156c5058a330eb604544cf86fd12d204a408d80cd0076049c06b80dd026202fc52c41318eb60fb405980c90aee071c2e881d1089d04a60308a27022a267c51983ed0eb62cf4573839b136e1ba4114873d0c3228bc00f80f0819b04544cf8a3307da1d6c066873e82430fb41c9875b14b22b0c110411b822a267c51983ed0eb6046c17c80cd8e321c5c06686be823704544cf8a3307da16e42d486bf0e2e0a5a05fce6507da1a5c1a6873d02da1c6405f40cd8ebe033201ec087007904660b1815f03c22f6208bc149039a070c228411580fe28cc08a8a27022e00146434117822a289c65a8b99078d04560008e470223147407786fe821f252c5f0839306e20f0a085c991179e267a060c4231c8a01f6227831b03860304020405b84ea17d41ad807f01f605ac1708cd90fc604d43fd8801091229943c0883117a60bac02d877a800f001c02981f7019d001e003807c8213001c09840a5800e029205cc0070171026e003809a807f001c01f4053800e014a031c00700c503fe003861a81e7001c21540cf800e17ca053c0070971027e00384ba813b001c2324095800e12ba027c0070b59012e003847e808b001c1bb4041800e029a01cc3f30b6e2cb467d87428027011423d401181e6369a004c3e102b5001e02580cf0012004c00880070ec602ba003c013001200440038b991139001e00480130022211c65a80130022002404a809f013a2b6c000888b000e013c00d88f90082213c41c8df9170621dc42983eb00be00e4114823916be0e6c41d8d73069a067449d40658c4e019202fccc300bd032631380c8802b189c00a40f1998a017a074c6270acd039e31388aa81c3196402f40db8c4e0a22065c65500bd02ce55c805e809f00045e788ec8097004c0048011015e1984027804b15b101460308c54800f036c00380e1009b1d6c561400791ca0134468804f00a2001a026c8e5009a013c06588e10166004c0088009114e0ed420183b30dde1c4c03f805113d61fec5548a1c81c3004c0088009015d036e48788e500a2013c06d800711a1036e00980110012033c45380b30196238403f88e500a2013c02689eb0ff62aa41d983b50dde100c699854c819f0144026855b1561032e4728009027e39da059c8e5013e027404a804f0026002402680110ffe0dd41db8423015f0004445406586521aca02fc05f00ca354a049c3f10f1102062c78b1280fb1154227834b06ed01de38d83db0eb61cfa032c00113ca1d8c50780651346020403b896d047a02cc4e8835d00fa253c1c28803170a00044f286cd015d01f600089e5019628e41f980d100fa024c39f40cb941e01944d1808100ee25b411e80b313a20d741c2877d11762004526800113ca032c4c4834d07de124403289a30e1a020403b896d047a0d741c2880310021df445d864b0f021f4c3fd8aa900fe287c4fe8909125e155c030811505460c340708e891c06209c24587028197020403b896d0c9601944d1823d026d02961ec80b903f6186c1bb80a48173113c05c8454816700044f2890b0166032c1bb83d9014a033a068c6951d3d033e00089e501660f6448580cb06ee186c22740cb87b20d540fd845481730d541bb40b38002279405c83db07ae28e44c480810cfa01944d1807712da08f418180b28173253c05c8065134600044f2834d1312242c23f8427068a0cac040807712da08f422781c110f6070c1e4892f18be0ad407989bb17ae20043f882e30ce619f40a98a388173253c03289a3010201dc4b6823d000227944858e4500a626ec497835b01e60e244018b850d9a283a049c73d0b52024a03bc07714ad02d6288855d0a75020651a800116d2279203bc0011ca10196032805e80db0264050820280cb02bc03283eb129e354c3b1806d158628aa036cbcb12da0204036406580ca01b65b48a3480cb354c3b18065131202bc03b89bb143e))) (q (q (ReplayFast.packedGroup 6 0x25d4114897308320112025c0d512e20fb401e89870e4602ec06080cb12fa012c0728123023e260c41d8371072608a404d8e8f110621745cd85810e7e1d0c38c80e2809703544b883ed0e4602ec1ca86e90e7a012c07140d592fa2f2c4a9872301761bfc01e8987016a37e42ad8982819b0db409040c792e224d468c80eb1ac903066a88006816b01cc05a40bb828a262a039c763000d01c60398071000b0d8c00240b984862c12051c46f1609027e0f284391bc5003e04f80a7012a031c007409d8a2a0272050c3db02b605b4616805680db01b40864099869a24ec17f809901420c8c226844b019a01ea01bc98d006e24e204dc76300bd024661980cc809716a417c401b87aa03cc722801b009501fe0bc817b013501de22a8041860e0c0405d81c50081014e1c08001002a277a010c76300be028c0298403125200543b18bcb12ce00844da8419083e272c05289491c5e01dc4c1834d051501de1ad89f1090a1fec4008a5d0f020244504402180a62f2c4b38403002a1d8c5b48a290042252405289cb06ba01d44c184db0cfa28b41f9844d089e07d402540219796259c0108a0880a7014c5e5896680eb0fbc0844053925200543b18437141201d45b48a29047a014c4da80c113961c4c03b80211291014e0298c2e80ef0d74030807f047a01144da810913062ddc26d87fb1002204c3c083bd05b627ca03ac0150ec600844a480a507e60fbc4e58a2d13062ddc4008b69149a03b451440219252018400a876316d21bfc514854f007208f402a40158ec6267402f8b670c86198432d8967145217d400a89cb0e2600841f483ed130635c45164021802a272c5b38a090cc2259c4ce876300be1bcc010844d08aa100c0e280a31252013c4da8c33008a08a406e815d0199013e21481d9167a03fc01d807700e9011613a836300a22b241d24021802a272c5b3865b145219844b38643133a1d8c02f832b069a012c4c18239008a03cc01040458656013c0e18aa7004301944da401596ce282433089670cb626743b1805f07aa2b841b780a501720e54114803b01ca00541a6804b14b207dc093401583a60f5422680211c8a011449489b5002a38ac54b805080830c8c02040c193be3a8c72080c11649032e1f58b6e816b2e6448a403d96d200fa002c0050079016e002805a80630014018409b800a2912013c005004d02460028c78811f001406a408d800a1dea03bc21701b501961b1841904ea32a2029cac900a100ce1f681d8803b2cf40738220800f00044bb4005800a284c03b8a23140a007400380650b1e154402940079d8e001c3218a05000a284c03b8a2309d2139c52b896301ba163c68a88710fea12745cc80611249007600e806501b900763678a0500ee288c0028a130b1e154445b8d14800f281403b8a23000a284c37e80650b1e154468a886f14da001c3678728800f1bf403b8a230e0e28140028a1300ee288c27584ed09ce01942c7855115a1001650280051332037c03b8a23094e12942508091011e0234288855b000e155c492801d023a1bfc04d80b50a7a39e409e80331a8e28940b989b106de068c22489c71a5603e44ed40078ab6144450280051332037c27484e7000e047455a80b50a7a190c2c0846910e63452003c55b124a001c70a8962800f156c0658a0500c22aac5028077144613a427380070939032e37980cb153d037e561806580f6019206ec0390dfd01de06e8757140a32d437f8ac31436153c50986f300ed037600089db0eb6017a02dc64700b5036637b80de81af1c4c08940518c92014200dc1c5003503362e98202818f174c2e040c38ba616f2059c5d30b7502c62e985d0812f174c2df40158402005203dc765002900e62af8014801b07f400a400789d613b40664005800a032c03f8007124a00340368a23018e00e404b8014801b00344b180050166286c0038925140a37e403d4007800a032c000800713b5003600280e1001a2c2c511400d800a01fc006892514ae00e400a80b11426025e2a980968163038454f409780720054391858f00a734544368aa90161003652b807f00721d8c07e4005812e001470b8962800f1d8c2bd4005812e001427684e900fe281400089db0186286c029800d047a223433e880512fe2d443b180070259030e0008b6913b5025e04b8015124a001427584ed09d2139c03f80c312c628142ab864900c21274066c83315523a02061c0150cc2031c27584ed09ce01fc2a980c2818f2a7c50940c38b1e1c1c5684097979a00e63b28064800b288c01c8a05000a24942ab80859b620052002c0851446025c5098bcf0009025e3ac8a6a810b281401c8a23002a01b42a8807b9586284a032c00113b500e65118039142601944b1807f140a01dc50d800113b61d6c6fe407789da13a427385f50c8a11bc6e740538bea1914029406589d2139c03f8a050c9200143ad8b99124a018424e8833107a299440280530dbe3232002c07f000a276a01cca230072050c00a4039944601fc01c886d1552019401c886d14ca1604511806d09d613b4273807f15a21b5c02986430df900e6511806d09d6139c2f08c590b02021401c835d025a01ec03b894503d6276a042c4eb09ce17842c087fb1552288c03f8065807e231403b8064807313ac27385e118b201b40428097128a00e401f40858b0202144a280978326) (ReplayFast.packedGroup 6 0xfe00080030ec637e4014cac30041002601883ed00161c8c21b812d00e60164004802902a500d64a680a50259005e0558b89017a2ca2007c65b0cc225aa006c0fb19b2012411e805a801700345cc8041001600fc02f80c7002e338c007805301ca024c4888035113a0dcc067822912462e7c42d8a4d1d1e026a01ac00b007e017c063801719c601fc01a8b5f0131010600b803f005a2da4496402d801a2e6200bc02d0126052c007800d007e1bf4029805f018e002c0728a5701360304054844d03a6100c0278017009a02fc03b8040809b022c05d809f0166001c0d087190185010637985530e0e021c5308d410b8a1424064402d801a00fc37e802d0296017c063800f00a6002c0728093009a033c37480511736216c04d80c1015229345d4844d0ce60102028c5810b1e1cfc05f404d845200b4007800d00a611bc01f86fd0126154c0a5805f018e002c072809b1d1e220c42e8b9b0332160403d80be805b024c007800d00a6154c0a5803f00be031c00580e5007a283472f81e514ae026c06080a912d6113402789b9005a04b45da8ae10f7a08a43c08050805b28344b589b900c20d8c0608163089a1edc2018cb0804b032c6a5400d80021d8c001400b801610dc02f802507360e5403f83731c9a002c02f839b00fe0e541b98025015e211c016889d1aaa213c00788a7012600344298b8310710036005804d001a017c1cd80630122028c0fa81ae80c7002c02f8025072a0dcc1cd807f005a118c05386ef167a024c22a811703ea02c42a6404d8016017c1ca86e900cd00b6005805f004a0e6c03f839506e610dc7268b9880170004007809300ea277c0058025005a01fc566888a805b024c03a800f13be0e6c005c0b500f2002c4f3400f809a00b405a8095001e049403f839a809b0134016c0d1010a0274016800d00c500b6068809d012e0004016855b02790346068803f001a033c37780638ab6018a068c00106e2000c067c05f0725027603f8085013902fe4988d830111024e05f80dc81171c5c04940078116001a006c00d000d01b603680068133026400340418082001a066c2d90199031e59f800680530b6401440938126001a05ec2d914b1009601280068033006400340bb821a001a033c067000d02ce5768006815f056400340a99ad2001a051c0cf000d027e64f800681230bdc003408d8d2e001a042c24f000d01fe12f800680f30fd4003405f87d2001a013c06100be027c27e802680e31c646ee405993c601e44e7402b811a214200ec75b003a1bf401183ed0e7a2d740428aed01a61af42268455038a00a40484023803a00f43af802b004624a2015c085015224442c880a3000e1c6c48d801d12320d8c20c8ca3098200f449686e9119e247c5e589130472248c2a8846f015e3634298867710aa217c409807100fe016401540af81ca040457389168153328c3af80d081471c6c651871701171a841f8875f069a022c64f401d8eae007404d80ae808f2b0c494401d9766000448e89ff0dfa2da4321892d0166248c2fa80a90e36328c48d86951d3e244400e891706ba2b0c4948e2f0145007665186951d3e0fb43c980470a660072054c001123a248c5d98b69016624b40428019158624a4054888310ba02e448880cd1742245a05cc3f3088d02d61fb8006816708a461e8033122d02be000891c808f2d741f6804681532da44968e8f124502861ae80b8812f09840034095963a001a03dc0a9000d01e651b875f13420dbc05040779412163c5084075817a2472007ca9b015d003621b83e9167e003403d80751536003c12f8e4c801f2a6c28e839b02ba003a03ac3e9167e025c06588ad00e900366b48ac3001a025c06e400d87d22cfc00680cb03420e6c12f8074801f0494299800e80eb025405380b2802704e400987b30bf609c44178d08806300044c8809b0002042c06d891701aa19844aa80c71342265c05a80011322237c561899d006222243dc8079000e01dc352816f131a01d45da893680f3036c48b80d50cc2255406389a1132e00044c88079047202ec4d24077932e031c4d08645016a2b0c4ce846f01aa19844aa80db122e01842ab88df000226440188835093e13dc1a686c90ce61a5c5d489a510fe1c1c29740318aae2924579803115962ea411482390ce6001c68c834d00ee113206dc0b51731035605a86fc818f00045b4899081830d34003401f80c2007a05dce8f11062174565893707e603da05ac7630002264203cc7070aa2163c11c8078810f1c1c42a8859155222ec438874f0e4a179c35286730d7101fe38983bf010e01fa03ec96109b62832039c71b007a273a02fc5951611011603e844c800f01cc06a8a5712a602ec003805f018201144c5858f16d225f44c380db12e60db400d8e7312ea22ec5fb80bb016a052c003805f14ae254c4be8b69130e036c4b9836d070214740638d190726038607980df809e04ba06dc0b500c2001c1c080c1003e2e0c11489351a322f8473a8393023e0dc441d40d5816a01144c580c112e22b0c4e2898281772b0c4c14045800e1c8c05d804514ae254a025c3ed1596216c5268e8f175208a43398a5a808b25f4025893501aa25c41f6803d130e1c8c05d80c1016a026c022873d0e7e19cc07185a51306041c5654045851a012c06a897107da00f405a814b0dd21c6c1c980cd01d2)) (q (ReplayFast.packedGroup 5 0x34007c00f00022d9c001400d800a024c004800100061d8c5618b69004226e42c78017040d0026000800300122da45064009800a024c01689230002000c3b18009006227140144009800a00040018763005a248c04980091286002c1f580cb01362c5445d887f058a258472c8042801300242ca81e50e0e1ca446088bb117e2b0c3e8885910ea00842a980f500ba07e44838083155e03140cb85c9015a13fc05b817e801316540f288f317ee22d446088bb117e204c55487d110b221d456180210aa632fc07a805d01061b8436981d5032e02b427f80d70055001e000809b0005001600080030ec61bfc01c8005002a00f40038bb312d5001e0028013002a00f400080030ec600644a6802d125a008404d828d141a001c046800d0062002400f801d1371001e016892d00c20a343b18019129a154c0a98011025a1c5c38c87dd000e00744dc801f006208d402a401d8e22201c5da401987e601c402b873d1d3e01aa00bc02d125a000400187630f0e20445da8711006900560008003000a2da451b4013800200bc00140118ec6006439e83ed0062003611a84d0800b00040018005005e0082002c0050002000c3b1800d14ae25ba006cbb30002000c002800d002200c41f680f10a3a18243b1802d11b2004c095804b12c1004e1f6800b0dd21c5c38c873115ce0e4c22980bd00763a7c09340118002000c3b1801100da00640458bcb0e32001c229401181f603c42fa800100061d8c1218b0b1766190c4b0846f1d1e0284441812d10ba02945658932801b0014016806e800b00040018763005a00144988023017203c400c89110472248c0238e8f1106217400e8ba10061001614686090002000c3b1801515860084508855301e200144a180a507e601c4096800d06ba01f43398e9f0e7a1c5c082400d8002000c3b18943014a04b41f980f111e60084146802d0062002c006803700661e4c07980df0049003611c87130c8e17d413a871108320d8c404880d01b20e2c3d386dd05721e6a002c0f10de6191c00080030042154c4f488f3051a1824016818f001a00c400580cd002e08e44d7812d0e22019420c8809066a1f541c58004801b03d42c881e50c8e154c4f4823d001a00fc6da83d300d211e444487b910060dfc0088783002606e4062403f8ec601b400c808b0e32001c082401f831e002c0168b67019a360a00ac557007e0104018800b04720004001809b00c20a343b1802d1586005400f8e8f006e22143c3804512a235941f58089009303840ec40458002000c04d8763005a0fb407981d3009e10b40228aa680830004001803f013600c43b1818f15861bf400a804b1d5d) (ReplayFast.packedGroup 3 0x100061d8c06e8007005a00040018b69125a1d8c5618021123e233c002870700122f2c0478912800f000400187630052001c002800d01261c1c004858f001e00c4005867d0491003e2c780fb17362164081400d8002000c04d80090126001400080030ec600b4379800d073a2da4007828d158600844e280310036004409685c9002625346b283eb0092397a009c58f0aae020445d885903f222fc43a88b51552204c38380f51cc2009c37080d68023024c002800100061d8c0068b69158600842c780090aae1c1c55981d303ca03cc1f5894c801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717932 : (runProg 6 (evenMask 217) (s1717932,get4 s1717932 0) p1717932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h43 h56 h58 h60 h63 h64 h92 h100 h107 h120 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1717932 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,Z4099,Z804,Z804⟩,Z1550,(R u121 Z2523 121)⟩,⟨⟨Z290,Z3780,Z290,Z290⟩,Z948,Z1758,(R Z2776 u56 56)⟩,⟨⟨Z459,Z3925,Z459,Z459⟩,Z1124,(R u120 Z2051 120),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z628,Z4007,Z628,Z628⟩,Z1288,Z2329,Z3335⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z4123,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u63 Z1572 63),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z330 71),Z3825,(R u71 Z330 71),(R u71 Z330 71)⟩,Z993,(R u37 Z1873 37),Z2799⟩,⟨⟨Z484,Z3947,Z484,Z484⟩,(R u71 Z1167 71),Z2124,(R Z3155 u127 127)⟩,⟨⟨Z691,Z4028,Z691,Z691⟩,Z1358,Z2353,Z3390⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,Z881,(R (R Z1630 u30 30) u64 64),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z368 71),Z3879,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1047 u5 5),Z1905,(R u120 Z2903 120)⟩,⟨⟨(R u107 Z526 107),Z3967,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u120 Z1212 120),(R u107 Z2200 107),(R Z3209 u122 122)⟩,⟨⟨(R u71 Z733 71),Z4051,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1471 u30 30),Z2379,Z3439⟩⟩,⟨⟨⟨Z161,Z3745,Z161,Z161⟩,Z908,(R u101 (R u65 Z1692 65) 101),(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨(R u65 Z430 65),Z3904,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1097 u30 30),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨(R Z571 u28 28),(R Z3987 u100 100),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1245 57),(R u124 (R u107 Z2259 107) 124),(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z769,Z4072,Z769,Z769⟩,Z1533,(R Z2456 u64 64),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,(R Z4105 u100 100),Z809,Z809⟩,(R u63 Z1557 63),Z2541⟩,⟨⟨(R u7 Z304 7),Z3786,(R u7 Z304 7),(R u7 Z304 7)⟩,Z966,(R Z1787 u43 43),Z2784⟩,⟨⟨Z467,Z3929,Z467,Z467⟩,Z1129,Z2064,(R u57 Z3110 57)⟩,⟨⟨Z644,Z4012,Z644,Z644⟩,(R (R Z1312 u28 28) u58 58),Z2335,Z3341⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,Z4134,Z864,Z864⟩,Z1584,Z2601⟩,⟨⟨Z334,Z3837,Z334,Z334⟩,Z1000,(R u37 Z1883 37),(R u63 Z2821 63)⟩,⟨⟨Z489,Z3951,Z489,Z489⟩,(R u71 Z1175 71),(R Z2138 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z701,Z4035,Z701,Z701⟩,(R Z1365 u28 28),Z2365,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z891,Z1648,Z2657⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,Z1054,(R u37 Z1910 37),(R u120 Z2909 120)⟩,⟨⟨Z540,Z3971,Z540,Z540⟩,(R u120 Z1221 120),(R (R u107 Z2220 107) u123 123),(R u63 Z3230 63)⟩,⟨⟨(R u71 Z745 71),Z4055,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1494,(R u63 Z2392 63),Z3449⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3756,(R Z189 u100 100),(R Z189 u100 100)⟩,Z913,Z1712,(R u37 Z2710 37)⟩,⟨⟨Z444,Z3908,Z444,Z444⟩,Z1103,(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121)⟩,⟨⟨Z587,Z3992,Z587,Z587⟩,(R u57 Z1253 57),Z2276,Z3317⟩,⟨⟨Z773,(R Z4079 u100 100),Z773,Z773⟩,Z1537,Z2471,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4112 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u63 Z1562 63),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z316 7),Z3810,(R u7 Z316 7),(R u7 Z316 7)⟩,Z973,Z1825,(R u120 Z2791 120)⟩,⟨⟨Z473,Z3939,Z473,Z473⟩,(R u7 Z1139 7),(R u121 (R u107 Z2093 107) 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z663,Z4019,Z663,Z663⟩,Z1331,Z2342,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,Z4148,Z869,Z869⟩,(R Z1603 u127 127),Z2616⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1021 u92 92),(R u101 Z1891 101),(R u120 Z2836 120)⟩,⟨⟨Z494,Z3958,Z494,Z494⟩,Z1187,(R Z2143 u58 58),Z3192⟩,⟨⟨Z705,Z4039,Z705,Z705⟩,(R (R Z1390 u92 92) u123 123),Z2371,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z897,Z1656,(R u124 Z2675 124)⟩,⟨⟨(R u1 Z398 1),Z3896,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1070 u69 69),(R u101 Z1933 101),(R u57 Z2920 57)⟩,⟨⟨Z551,Z3978,Z551,Z551⟩,(R u120 Z1226 120),Z2234,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4060,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1498,(R Z2432 u127 127),Z3458⟩⟩,⟨⟨⟨Z261,Z3760,Z261,Z261⟩,Z921,Z1727,Z2748⟩,⟨⟨Z451,Z3914,Z451,Z451⟩,Z1109,(R u101 (R u71 Z1997 71) 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z597 u92 92),Z3999,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u121 Z1270 121),(R u37 Z2287 37),Z3322⟩,⟨⟨Z777,Z4085,Z777,Z777⟩,Z1541,Z2487,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4119,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u63 Z1566 63),Z2580⟩,⟨⟨(R u71 Z321 71),Z3821,(R u71 Z321 71),(R u71 Z321 71)⟩,Z982,Z1839,(R u120 Z2795 120)⟩,⟨⟨Z480,Z3943,Z480,Z480⟩,(R u71 Z1158 71),(R u121 (R u107 Z2106 107) 121),(R u121 Z3137 121)⟩,⟨⟨Z682,Z4023,Z682,Z682⟩,(R Z1339 u122 122),Z2347,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z877,Z4160,Z877,Z877⟩,Z1614,Z2632⟩,⟨⟨Z360,Z3875,Z360,Z360⟩,Z1028,(R u101 Z1898 101),(R u120 Z2896 120)⟩,⟨⟨(R Z519 u43 43),Z3963,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1199,(R Z2164 u122 122),Z3204⟩,⟨⟨(R u7 Z716 7),Z4044,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1447,Z2375,Z3433⟩⟩,⟨⟨⟨Z157,Z3710,Z157,Z157⟩,Z904,(R u37 (R u1 Z1666 1) 37),(R u124 Z2682 124)⟩,⟨⟨(R u65 Z418 65),Z3900,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1076,(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨(R Z567 u28 28),Z3983,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1235,(R u107 Z2250 107),(R u124 Z3302 124)⟩,⟨⟨Z762,(R Z4067 u100 100),Z762,Z762⟩,Z1529,Z2439,Z3505⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3764,(R Z270 u5 5),(R Z270 u5 5)⟩,Z935,Z1732,Z2762⟩,⟨⟨Z455,Z3919,Z455,Z455⟩,Z1115,Z2022,(R u124 Z3095 124)⟩,⟨⟨Z605,Z4003,Z605,Z605⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3327⟩,⟨⟨Z796,Z4091,Z796,Z796⟩,Z1545,(R u57 Z2497 57),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z806,Z4100,Z806,Z806⟩,Z1553,(R u121 Z2525 121)⟩,⟨⟨Z293,Z3782,Z293,Z293⟩,Z952,(R Z1760 u100 100),(R u120 Z2780 120)⟩,⟨⟨Z460,Z3926,Z460,Z460⟩,Z1126,(R u120 Z2053 120),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z631,Z4008,Z631,Z631⟩,(R (R Z1309 u28 28) u30 30),Z2330,Z3337⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),Z4128,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1580,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z331 71),Z3830,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z994 u28 28),(R u37 Z1876 37),Z2804⟩,⟨⟨Z485,(R Z3948 u100 100),Z485,Z485⟩,(R u71 Z1169 71),Z2126,Z3158⟩,⟨⟨Z694,Z4029,Z694,Z694⟩,(R Z1362 u28 28),Z2359,Z3395⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z882,(R (R Z1631 u28 28) u64 64),Z2647⟩,⟨⟨(R u71 Z369 71),Z3880,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1048 u5 5),(R u37 Z1906 37),(R u120 Z2906 120)⟩,⟨⟨(R u107 Z529 107),(R Z3968 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,(R u120 Z1215 120),(R u107 Z2205 107),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z736 71),Z4052,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1473,Z2381,Z3443⟩⟩,⟨⟨⟨Z164,Z3746,Z164,Z164⟩,Z909,(R u101 (R u65 Z1698 65) 101),Z2700⟩,⟨⟨Z436,Z3905,Z436,Z436⟩,(R Z1098 u30 30),Z1957,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z572 u28 28),Z3988,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1248 57),(R u124 Z2261 124),(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z770,Z4073,Z770,Z770⟩,Z1534,(R Z2458 u64 64),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z810,(R Z4107 u100 100),Z810,Z810⟩,Z1558,Z2554⟩,⟨⟨(R u7 Z305 7),Z3789,(R u7 Z305 7),(R u7 Z305 7)⟩,Z969,(R Z1791 u43 43),Z2786⟩,⟨⟨Z469,Z3930,Z469,Z469⟩,(R u7 Z1132 7),(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨(R Z647 u69 69),Z4015,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1313 u30 30) u58 58),Z2339,Z3351⟩⟩,⟨⟨⟨Z61,Z3644,Z61,Z61⟩,⟨Z865,Z4135,Z865,Z865⟩,Z1585,Z2613⟩,⟨⟨(R u7 Z335 7),Z3841,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1006,(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63)⟩,⟨⟨Z490,Z3953,Z490,Z490⟩,Z1182,(R Z2140 u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z702,Z4036,Z702,Z702⟩,(R Z1366 u28 28),Z2367,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z892,(R Z1653 u92 92),Z2663⟩,⟨⟨(R u1 Z389 1),Z3884,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1058,(R u37 Z1912 37),(R u120 Z2910 120)⟩,⟨⟨Z546,Z3973,Z546,Z546⟩,Z1222,(R (R u107 Z2221 107) u123 123),(R u63 Z3231 63)⟩,⟨⟨(R u71 Z746 71),Z4056,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1495,(R Z2404 u43 43),Z3452⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3757,(R Z190 u100 100),(R Z190 u100 100)⟩,Z914,Z1723,(R u37 Z2716 37)⟩,⟨⟨Z446,Z3909,Z446,Z446⟩,Z1106,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121)⟩,⟨⟨Z594,Z3993,Z594,Z594⟩,(R u57 Z1254 57),(R u37 Z2278 37),Z3318⟩,⟨⟨Z774,(R Z4080 u100 100),Z774,Z774⟩,Z1538,Z2482,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z830 1),Z4114,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u63 Z1563 63),(R Z2566 u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3816,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z974,Z1830,(R u120 Z2792 120)⟩,⟨⟨Z476,Z3940,Z476,Z476⟩,(R u7 Z1145 7),(R u121 Z2096 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z665,Z4020,Z665,Z665⟩,(R (R Z1336 u92 92) u122 122),Z2343,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z4151,Z873,Z873⟩,(R Z1604 u127 127),Z2618⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1022 u92 92),(R u101 Z1892 101),(R Z2858 u127 127)⟩,⟨⟨Z496,Z3960,Z496,Z496⟩,Z1193,Z2156,Z3193⟩,⟨⟨(R u7 Z710 7),Z4040,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1391 u92 92) u123 123),Z2372,Z3427⟩⟩,⟨⟨⟨Z141,Z3701,Z141,Z141⟩,Z899,(R Z1657 u92 92),Z2677⟩,⟨⟨(R u1 Z402 1),Z3897,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1072 u69 69),(R u101 Z1934 101),(R u57 Z2921 57)⟩,⟨⟨Z553,Z3980,Z553,Z553⟩,(R u120 Z1227 120),Z2236,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z758,Z4063,Z758,Z758⟩,Z1499,Z2435,Z3479⟩⟩,⟨⟨⟨Z264,Z3761,Z264,Z264⟩,Z922,Z1728,Z2753⟩,⟨⟨Z452,(R Z3915 u100 100),Z452,Z452⟩,Z1111,(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z598 u92 92),Z4000,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u121 Z1271 121),(R u37 Z2291 37),Z3323⟩,⟨⟨Z778,Z4086,Z778,Z778⟩,Z1542,Z2488,Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),Z4120,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u63 Z1568 63),Z2583⟩,⟨⟨(R u71 Z322 71),Z3822,(R u71 Z322 71),(R u71 Z322 71)⟩,Z989,Z1842,Z2796⟩,⟨⟨Z481,Z3944,Z481,Z481⟩,(R u71 Z1161 71),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨Z685,Z4024,Z685,Z685⟩,(R (R Z1340 u92 92) u122 122),Z2348,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R u65 Z69 65),(R u65 Z69 65)⟩,Z878,(R (R Z1627 u28 28) u30 30),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z362 71),Z3876,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1030,(R u101 Z1899 101),(R u120 Z2897 120)⟩,⟨⟨Z520,Z3964,Z520,Z520⟩,(R Z1205 u56 56),(R Z2166 u122 122),(R Z3205 u122 122)⟩,⟨⟨(R u7 Z719 7),Z4045,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1468 u30 30),Z2376,Z3434⟩⟩,⟨⟨⟨Z158,Z3712,Z158,Z158⟩,Z905,(R u37 (R u1 Z1672 1) 37),(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨(R u65 Z421 65),Z3901,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1080,(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z568,Z3984,Z568,Z568⟩,(R u57 Z1239 57),(R u124 (R u107 Z2252 107) 124),(R u124 Z3303 124)⟩,⟨⟨Z764,Z4068,Z764,Z764⟩,Z1530,Z2442,Z3506⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3775,(R Z272 u5 5),(R Z272 u5 5)⟩,Z940,Z1735,Z2770⟩,⟨⟨Z456,Z3920,Z456,Z456⟩,Z1117,Z2026,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z609,Z4004,Z609,Z609⟩,(R u121 Z1279 121),(R u101 Z2311 101),Z3328⟩,⟨⟨Z798,Z4092,Z798,Z798⟩,Z1546,(R u57 Z2503 57),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z807,(R Z4103 u100 100),Z807,Z807⟩,Z1554,(R u121 Z2529 121)⟩,⟨⟨(R Z296 u69 69),Z3783,(R Z296 u69 69),(R Z296 u69 69)⟩,Z958,(R Z1761 u100 100),(R u120 Z2781 120)⟩,⟨⟨Z461,Z3927,Z461,Z461⟩,Z1127,(R u120 Z2057 120),Z3105⟩,⟨⟨Z635,Z4010,Z635,Z635⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2332,Z3338⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z4129,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1581,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z332 71),Z3833,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z995 u28 28),(R u37 Z1879 37),Z2806⟩,⟨⟨Z486,Z3949,Z486,Z486⟩,(R u71 Z1171 71),Z2132,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z699,Z4032,Z699,Z699⟩,(R Z1363 u28 28),Z2361,Z3397⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z884,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2650⟩,⟨⟨(R u71 Z370 71),Z3881,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1049 u5 5),(R u37 Z1907 37),(R u120 Z2907 120)⟩,⟨⟨(R u107 Z535 107),Z3969,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u120 Z1217 120),(R (R u107 Z2217 107) u123 123),(R u63 Z3225 63)⟩,⟨⟨(R u71 Z739 71),(R Z4053 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1475,Z2382,Z3445⟩⟩,⟨⟨⟨Z179,Z3749,Z179,Z179⟩,Z910,(R u101 (R u65 Z1703 65) 101),(R u37 Z2703 37)⟩,⟨⟨Z440,Z3906,Z440,Z440⟩,(R Z1101 u30 30),Z1958,(R u121 Z2939 121)⟩,⟨⟨Z573,Z3989,Z573,Z573⟩,(R u57 Z1250 57),(R u124 Z2265 124),(R u124 Z3309 124)⟩,⟨⟨Z771,Z4074,Z771,Z771⟩,Z1535,(R Z2460 u64 64),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z4108 u100 100),Z811,Z811⟩,Z1559,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z306 7),Z3792,(R u7 Z306 7),(R u7 Z306 7)⟩,Z970,(R Z1814 u100 100),Z2788⟩,⟨⟨Z470,Z3935,Z470,Z470⟩,(R u7 Z1135 7),(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨(R Z651 u69 69),Z4017,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2340,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z866,Z4138,Z866,Z866⟩,Z1590,Z2614⟩,⟨⟨(R u7 Z338 7),Z3854,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1018 u92 92),(R u101 Z1889 101),(R Z2829 u56 56)⟩,⟨⟨Z492,Z3954,Z492,Z492⟩,Z1183,(R Z2141 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z703,Z4037,Z703,Z703⟩,(R Z1388 u92 92),Z2368,Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z894,(R Z1654 u92 92),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u1 Z392 1),Z3886,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1064,(R u37 Z1913 37),(R u120 Z2911 120)⟩,⟨⟨Z547,Z3974,Z547,Z547⟩,(R u120 Z1223 120),(R (R u107 Z2222 107) u123 123),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4058,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1496,(R u107 Z2409 107),Z3454⟩⟩,⟨⟨⟨Z247,Z3758,Z247,Z247⟩,Z917,Z1724,(R u101 Z2736 101)⟩,⟨⟨Z447,Z3910,Z447,Z447⟩,Z1107,(R u37 (R u7 Z1974 7) 37),(R u121 Z2943 121)⟩,⟨⟨(R Z595 u92 92),Z3994,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1265 121),(R u37 Z2281 37),Z3319⟩,⟨⟨Z775,Z4082,Z775,Z775⟩,Z1539,Z2484,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z833,Z4115,Z833,Z833⟩,Z1564,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z319 71),Z3817,(R u71 Z319 71),(R u71 Z319 71)⟩,Z976,Z1831,(R u120 Z2793 120)⟩,⟨⟨Z478,Z3941,Z478,Z478⟩,(R u7 Z1148 7),(R u121 Z2100 121),(R u57 Z3123 57)⟩,⟨⟨(R Z675 u30 30),Z4021,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1337 u92 92) u122 122),Z2345,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z875,Z4153,Z875,Z875⟩,(R Z1605 u127 127),Z2619⟩,⟨⟨(R u7 Z342 7),Z3873,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1023,(R u101 Z1895 101),(R u120 Z2892 120)⟩,⟨⟨Z499,Z3961,Z499,Z499⟩,Z1194,Z2158,Z3198⟩,⟨⟨(R u7 Z713 7),Z4041,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1392 u92 92) u123 123),Z2373,Z3430⟩⟩,⟨⟨⟨Z155,Z3707,Z155,Z155⟩,Z901,(R Z1658 u92 92),(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨Z410,Z3898,Z410,Z410⟩,(R Z1073 u69 69),(R u101 Z1935 101),(R u57 Z2922 57)⟩,⟨⟨Z557,Z3981,Z557,Z557⟩,(R u120 Z1228 120),Z2238,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z759,Z4065,Z759,Z759⟩,Z1527,Z2436,Z3483⟩⟩,⟨⟨⟨Z267,Z3762,Z267,Z267⟩,Z926,Z1729,Z2758⟩,⟨⟨Z453,(R Z3916 u100 100),Z453,Z453⟩,Z1113,(R u101 (R u71 Z2000 71) 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z599,Z4001,Z599,Z599⟩,(R u121 Z1274 121),(R u37 Z2296 37),Z3324⟩,⟨⟨Z787,Z4089,Z787,Z787⟩,Z1543,(R u57 Z2490 57),Z3540⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨(R u65 Z847 65),Z4121,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u63 Z1569 63),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z327 71),Z3823,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z991 u28 28),Z1843,Z2797⟩,⟨⟨Z482,Z3945,Z482,Z482⟩,(R u71 Z1163 71),Z2117,(R u121 Z3149 121)⟩,⟨⟨Z689,Z4025,Z689,Z689⟩,Z1341,Z2349,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R u65 Z70 65),(R u65 Z70 65)⟩,Z879,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z365 71),Z3877,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1032,(R u101 Z1901 101),(R u120 Z2898 120)⟩,⟨⟨Z522,Z3965,Z522,Z522⟩,Z1209,(R Z2167 u122 122),(R Z3206 u122 122)⟩,⟨⟨(R u7 Z723 7),Z4048,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1469 u30 30),Z2377,Z3436⟩⟩,⟨⟨⟨Z159,Z3713,Z159,Z159⟩,Z906,(R u37 (R u1 Z1677 1) 37),(R u120 Z2686 120)⟩,⟨⟨(R u65 Z422 65),Z3902,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1088,(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨(R Z569 u28 28),Z3985,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1242 57),(R u107 Z2253 107),(R u120 Z3304 120)⟩,⟨⟨Z765,Z4069,Z765,Z765⟩,Z1531,Z2444,Z3508⟩⟩,⟨⟨⟨Z285,Z3776,Z285,Z285⟩,Z943,Z1755,Z2771⟩,⟨⟨Z457,Z3921,Z457,Z457⟩,Z1121,Z2029,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z621 u5 5),(R Z4005 u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1280 121),(R u101 Z2316 101),Z3333⟩,⟨⟨Z800,Z4093,Z800,Z800⟩,Z1547,(R u121 Z2516 121),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3572,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z808,(R Z4104 u100 100),Z808,Z808⟩,Z1556,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z303 7),Z3784,(R u7 Z303 7),(R u7 Z303 7)⟩,Z964,Z1765,(R u120 Z2783 120)⟩,⟨⟨Z462,Z3928,Z462,Z462⟩,Z1128,(R Z2059 u100 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z637,Z4011,Z637,Z637⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2333,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,Z4133,Z859,Z859⟩,Z1582,Z2594⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3835,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z996 u28 28),(R u37 Z1880 37),(R u63 Z2817 63)⟩,⟨⟨Z488,Z3950,Z488,Z488⟩,(R u71 Z1172 71),Z2135,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z700,Z4034,Z700,Z700⟩,(R Z1364 u28 28),Z2362,Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z887,Z1642,Z2651⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,Z1051,(R u37 Z1908 37),(R u120 Z2908 120)⟩,⟨⟨(R u107 Z538 107),Z3970,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1220,(R (R u107 Z2219 107) u123 123),(R u63 Z3228 63)⟩,⟨⟨(R u71 Z740 71),Z4054,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1489,(R u63 Z2385 63),Z3446⟩⟩,⟨⟨⟨Z181,Z3754,Z181,Z181⟩,Z911,(R u101 (R u65 Z1704 65) 101),(R u37 Z2706 37)⟩,⟨⟨Z443,Z3907,Z443,Z443⟩,(R Z1102 u30 30),(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121)⟩,⟨⟨Z576,Z3990,Z576,Z576⟩,(R u57 Z1251 57),(R u124 Z2268 124),(R u120 Z3310 120)⟩,⟨⟨Z772,Z4077,Z772,Z772⟩,Z1536,(R Z2461 u64 64),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R Z4109 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u63 Z1560 63),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z315 7),Z3794,(R u7 Z315 7),(R u7 Z315 7)⟩,Z971,Z1822,(R u120 Z2790 120)⟩,⟨⟨Z472,Z3936,Z472,Z472⟩,(R u7 Z1137 7),(R Z2086 u43 43),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z652,Z4018,Z652,Z652⟩,Z1322,Z2341,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z868,Z4147,Z868,Z868⟩,Z1591,Z2615⟩,⟨⟨(R u7 Z339 7),Z3861,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1020 u92 92),(R u101 Z1890 101),(R u120 Z2833 120)⟩,⟨⟨Z493,Z3955,Z493,Z493⟩,Z1184,(R Z2142 u58 58),Z3187⟩,⟨⟨Z704,(R Z4038 u100 100),Z704,Z704⟩,(R (R Z1389 u92 92) u123 123),Z2370,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z895,(R Z1655 u92 92),(R u120 Z2674 120)⟩,⟨⟨(R u1 Z395 1),Z3895,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1067,(R u101 Z1932 101),(R u57 Z2919 57)⟩,⟨⟨Z548,Z3975,Z548,Z548⟩,(R u120 Z1224 120),Z2223,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4059,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1497,(R u107 Z2415 107),Z3456⟩⟩,⟨⟨⟨Z259,Z3759,Z259,Z259⟩,Z919,Z1726,(R u101 Z2742 101)⟩,⟨⟨Z450,Z3913,Z450,Z450⟩,Z1108,(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121)⟩,⟨⟨(R Z596 u92 92),Z3997,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1268 121),(R u37 Z2285 37),Z3321⟩,⟨⟨Z776,Z4084,Z776,Z776⟩,Z1540,Z2485,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4118,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1565,Z2570⟩,⟨⟨(R u71 Z320 71),Z3820,(R u71 Z320 71),(R u71 Z320 71)⟩,Z977,Z1837,(R u120 Z2794 120)⟩,⟨⟨Z479,Z3942,Z479,Z479⟩,Z1151,(R u121 (R u107 Z2102 107) 121),(R u121 Z3136 121)⟩,⟨⟨(R Z678 u30 30),(R Z4022 u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R Z1338 u92 92) u122 122),Z2346,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z876,Z4156,Z876,Z876⟩,Z1606,Z2630⟩,⟨⟨(R u7 Z344 7),Z3874,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1025,(R u101 Z1896 101),(R u120 Z2894 120)⟩,⟨⟨(R Z515 u43 43),Z3962,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1196,Z2161,Z3200⟩,⟨⟨(R u7 Z714 7),Z4043,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1393 u123 123),Z2374,Z3432⟩⟩,⟨⟨⟨Z156,Z3708,Z156,Z156⟩,Z902,Z1659,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z415 65),Z3899,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1075 u69 69),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨Z559,Z3982,Z559,Z559⟩,Z1229,Z2241,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z761,Z4066,Z761,Z761⟩,Z1528,Z2437,Z3488⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3763,(R Z269 u5 5),(R Z269 u5 5)⟩,Z932,Z1730,Z2760⟩,⟨⟨Z454,Z3918,Z454,Z454⟩,Z1114,Z2011,(R u57 Z3014 57)⟩,⟨⟨Z602,Z4002,Z602,Z602⟩,(R u121 Z1276 121),(R u101 Z2304 101),Z3325⟩,⟨⟨Z790,Z4090,Z790,Z790⟩,Z1544,(R u57 Z2493 57),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4122,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u63 Z1571 63),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z328 71),Z3824,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z992 u28 28),Z1844,Z2798⟩,⟨⟨Z483,Z3946,Z483,Z483⟩,(R u71 Z1165 71),Z2122,(R u121 Z3150 121)⟩,⟨⟨Z690,Z4027,Z690,Z690⟩,Z1355,Z2351,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,Z880,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z366 71),Z3878,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1046 u5 5),(R u101 (R Z1904 u69 69) 101),(R u120 Z2900 120)⟩,⟨⟨(R u107 Z523 107),Z3966,(R u107 Z523 107),(R u107 Z523 107)⟩,Z1210,(R Z2169 u122 122),(R Z3207 u122 122)⟩,⟨⟨(R u7 Z725 7),Z4050,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1470 u30 30),Z2378,Z3437⟩⟩,⟨⟨⟨Z160,Z3715,Z160,Z160⟩,Z907,(R u37 (R u1 Z1678 1) 37),(R u124 Z2688 124)⟩,⟨⟨(R u65 Z424 65),Z3903,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1089,(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨(R Z570 u28 28),Z3986,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1244 57),(R u124 (R u107 Z2255 107) 124),(R u120 Z3305 120)⟩,⟨⟨Z768,Z4070,Z768,Z768⟩,Z1532,Z2450,Z3509⟩⟩,⟨⟨⟨Z287,Z3778,Z287,Z287⟩,Z945,Z1757,Z2773⟩,⟨⟨Z458,Z3922,Z458,Z458⟩,Z1123,(R Z2034 u56 56),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z625 u5 5),Z4006,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1282,(R u101 Z2317 101),Z3334⟩,⟨⟨Z801,Z4094,Z801,Z801⟩,Z1548,(R u121 Z2519 121),Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717932 ok1717932)
