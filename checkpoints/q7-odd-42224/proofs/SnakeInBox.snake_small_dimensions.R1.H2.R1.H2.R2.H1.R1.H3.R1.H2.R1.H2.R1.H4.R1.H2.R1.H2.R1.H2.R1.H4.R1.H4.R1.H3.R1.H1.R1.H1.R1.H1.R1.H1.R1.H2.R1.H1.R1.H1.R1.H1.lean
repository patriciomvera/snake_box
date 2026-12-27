import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 155653) (lf 155653)) (lf 29139809902627) (lf 13758931077) (lf 16980484269)) (node (lf 3288473613) (lf 1400875) (lf 14698586323) (lf 25502392412)) (node (lf 30238650343447) (lf 35737416572945) (lf 68725718556749) (lf 3490073)) (node (lf 6375596059) (lf 9076653868811560468630) (lf 127558517031076) (lf 3342667))) (node (node (node (lf 11074084997) (lf 1835104) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 15637979273) (lf 132507192058031)) (node (lf 1812127763) (lf 1053937981860438178) (lf 990909030104334484) (lf 210014640521278)) (node (lf 48930482233367) (lf 132503030833297) (lf 121510330736797) (lf 3260711)) (node (lf 1318945) (lf 35738356244527) (lf 9076870067985174806694) (lf 3277151))) (node (node (lf 92919001391241) (lf 10847144907794660253730) (lf 7315529805) (lf 9445818463007429755056)) (node (lf 46731190542357) (lf 1062946280693858444) (lf 1777877) (lf 3285391)) (node (lf 32437673631771) (lf 12550840499) (lf 1843297) (lf 3424565)) (node (lf 88521357631641) (lf 106115691405495) (lf 7315742819) (lf 3359083))) (node (node (lf 95118293082253) (lf 22542605918217) (lf 62128917192781) (lf 1126035161941164210)) (node (lf 99516071190661) (lf 12819226795) (lf 14832853147) (lf 3244303)) (node (lf 10477894764999764770828) (lf 12148162708) (lf 9445746397715736690848) (lf 3408193)) (node (lf 8265006124671624773784) (lf 1441187619047604256) (lf 62129722466349) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 14295867589) (lf 1957999)) (node (lf 5436219409) (lf 10994520702001000833058) (lf 14698569875) (lf 141304224768237)) (node (lf 10268893331) (lf 91882494582086001678942224) (lf 139103322218715) (lf 3244315)) (node (lf 86441664369572614550798358) (lf 1414164371814563866) (lf 61029808365607) (lf 3244369))) (node (node (lf 13221666949) (lf 12148121765) (lf 1044953874766020744) (lf 1974385)) (node (lf 12013707411) (lf 11068532859376786292772) (lf 14966907031) (lf 141304224555201)) (node (lf 10330573015638421454868) (lf 132504104607889) (lf 8265136760400524181660) (lf 3424553)) (node (lf 53330676293663) (lf 35738356211743) (lf 16175145191) (lf 3375457))) (node (node (lf 756688309946753156) (lf 127004935774371) (lf 7315628109) (lf 679987)) (node (lf 29139004465157) (lf 4228259887) (lf 1777817) (lf 3424517)) (node (lf 10404369013426501148690) (lf 12282388643) (lf 53332690018337) (lf 3359031)) (node (lf 123705863954585) (lf 106115691372703) (lf 16040960235) (lf 3285391))) (node (node (lf 918820095555379332) (lf 10920688686960707141640) (lf 1513262256791060496) (lf 7986798647)) (node (lf 117108525670533) (lf 16040583343) (lf 9224371956933029675162) (lf 3375377)) (node (lf 121506840682651) (lf 1499191) (lf 6913024035) (lf 3522881)) (node (lf 2617548835) (lf 141300197630113) (lf 139104396091627) (lf 3416479)))) (node (node (node (node (lf 2483101701) (lf 1409068) (lf 2483101701) (lf 2483101701)) (lf 99517145063587) (lf 1630279) (lf 7584211047)) (node (lf 10805715081) (lf 102816082665643) (lf 12544200349672429731860) (lf 140754468946156)) (node (lf 100615985488019) (lf 106114751783081) (lf 139103053766813) (lf 3440925)) (node (lf 14966595743) (lf 855786745484361882) (lf 108203214782563297027211302) (lf 3424597))) (node (node (lf 22541666164741) (lf 1368103) (lf 181426532859980) (lf 13577312604388730732592)) (node (lf 7748434236364146507923) (lf 97318390292645) (lf 1108004269683425430) (lf 141304157438144)) (node (lf 119307817394327) (lf 3959857203) (lf 6510338139) (lf 3244331)) (node (lf 35736342732817) (lf 34638576148527) (lf 132506789404841) (lf 3490145))) (node (node (lf 42333143965709) (lf 127005338427555) (lf 15906513101) (lf 2023635)) (node (lf 99516071190675) (lf 7449468967) (lf 15101272217) (lf 3547567)) (node (lf 120409073885339) (lf 1482805) (lf 12986944728738332016672) (lf 3522871)) (node (lf 123705863938201) (lf 864796144030826654) (lf 16040943787) (lf 3441009))) (node (node (lf 148437157003280) (lf 10920940892388331913224) (lf 14027432081) (lf 16980599019)) (node (lf 7822122132367603810436) (lf 35737416622121) (lf 68725718605909) (lf 3211543)) (node (lf 990879889489084556) (lf 11437512780695877238806) (lf 1859747) (lf 3342661)) (node (lf 11208532131) (lf 1153027620231053472) (lf 139104127639725) (lf 3539325)))) (node (node (node (node (lf 2483200005) (lf 1490998) (lf 2483200005) (lf 2483200005)) (lf 12148056227) (lf 14564335815) (lf 7449960495)) (node (lf 7674638256168252833928) (lf 102816082649251) (lf 119311307530437) (lf 7986864191)) (node (lf 819742003801809042) (lf 97318390276241) (lf 139103322218701) (lf 3178785)) (node (lf 12819095703) (lf 1126002723126591642) (lf 135805726941351) (lf 3211609))) (node (node (lf 9731907717) (lf 56628003282983) (lf 15705260236) (lf 9445818464107210014928)) (node (lf 29139004465171) (lf 792728653582860428) (lf 53332287332377) (lf 3195139)) (node (lf 972861642219094152) (lf 3691405347) (lf 123710025195679) (lf 3457327)) (node (lf 53328528744465) (lf 4228341791) (lf 1908905) (lf 3359079))) (node (node (lf 42334217674757) (lf 1035923583082487970) (lf 15906611405) (lf 2056371)) (node (lf 117110136283283) (lf 11879702695) (lf 6376087579) (lf 3326217)) (node (lf 981871590655615122) (lf 1387137825643986964) (lf 9445746397716005191888) (lf 3244351)) (node (lf 106113677861009) (lf 1441187619047604256) (lf 62129722712109) (lf 3359091))) (node (node (lf 11678236816) (lf 8560081976655523119240) (lf 1728595) (lf 16846119099)) (node (lf 7822230220957885309060) (lf 26941055115281) (lf 68725987057749) (lf 3375385)) (node (lf 2214846487) (lf 1107989974220161190) (lf 15906660517) (lf 3195211)) (node (lf 15235080355) (lf 46734412128261) (lf 139104396091597) (lf 3441023))))) (node (node (node (node (node (lf 286739) (lf 116558433779736) (lf 286739) (lf 286739)) (lf 29140078338083) (lf 1745093) (lf 15906480301)) (node (lf 5435957261) (lf 32438747504683) (lf 14295916691) (lf 208915598770268)) (node (lf 1252017190694215698) (lf 62126769446953) (lf 68725718556701) (lf 3522841)) (node (lf 4228112407) (lf 1531963) (lf 129757540286628) (lf 3440973))) (node (node (node (lf 13221568645) (lf 1884262) (lf 13221568645) (lf 13221568645)) (lf 12148088997) (lf 1044953874766020804) (lf 131957436268718)) (node (lf 82814444134824463330082835) (lf 1417261) (lf 990910679573102740) (lf 210014103650366)) (node (lf 18143619751945) (lf 106114751733905) (lf 139103053717661) (lf 3309863)) (node (lf 35736342749213) (lf 35738356244511) (lf 1908841) (lf 3293535))) (node (node (lf 10268844169) (lf 10847144912193109418018) (lf 5436448781) (lf 974931)) (node (lf 29138736029701) (lf 1433647) (lf 14564368537) (lf 3293443)) (node (lf 32437539397651) (lf 12148170915) (lf 53332690051161) (lf 3473717)) (node (lf 106113677910173) (lf 106115691405487) (lf 7315742763) (lf 3309933))) (node (node (lf 112710479126669) (lf 57727112241189) (lf 53331750395921) (lf 2023543)) (node (lf 117108257235077) (lf 16040452267) (lf 14967070931) (lf 3260687)) (node (lf 85837127537679366701088780) (lf 99517749035156) (lf 9445746396616225063072) (lf 3440961)) (node (lf 8265006124671624773776) (lf 175926222913568) (lf 68726792233005) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 1277980) (lf 1335443) (lf 1335443)) (lf 29140078338053) (lf 117111747289221) (lf 62129856929895)) (node (lf 82209907429036952849055752) (lf 10994736874783114616866) (lf 1744981) (lf 141304224768221)) (node (lf 100615985504407) (lf 97318524526761) (lf 123709890977949) (lf 3277083)) (node (lf 10805829787) (lf 11584834533905444192282) (lf 108203214782563847118798918) (lf 3342673))) (node (node (lf 13221798021) (lf 11611185285) (lf 1044953874766004360) (lf 13577312605488510992432)) (node (lf 14161191059) (lf 11068532859376786292748) (lf 1108007568621060294) (lf 141303419248833)) (node (lf 10330573011789929414664) (lf 8855234388183685070992) (lf 9298167940976811278492) (lf 3457321)) (node (lf 18143888220177) (lf 4362592311) (lf 1908967) (lf 3408225))) (node (node (lf 1155085) (lf 100617059377319) (lf 7315496973) (lf 1666396739890462770)) (node (lf 46732801187861) (lf 7449485359) (lf 15101272277) (lf 3449251)) (node (lf 87421711769747) (lf 12282388627) (lf 53332689952801) (lf 3408183)) (node (lf 123708011454623) (lf 105015911309487) (lf 15906726115) (lf 3309935))) (node (node (lf 918828891648401540) (lf 10920940892388331929636) (lf 1513271052884082704) (lf 2023655)) (node (lf 117110136348821) (lf 1450033) (lf 1810525) (lf 3457297)) (node (lf 121506572230805) (lf 11437260579116744491030) (lf 1594332549051342882) (lf 3547567)) (node (lf 2885984291) (lf 106115624206496) (lf 132507057873069) (lf 3441021)))) (node (node (node (node (lf 4630585349) (lf 116560312827956) (lf 4630585349) (lf 4630585349)) (lf 11342749859) (lf 2670663) (lf 62129856897071)) (node (lf 11879456905) (lf 102815948431523) (lf 12544182333624451366932) (lf 140754468946140)) (node (lf 10671546515) (lf 132503030849705) (lf 123709890928845) (lf 3490077)) (node (lf 10671579287) (lf 1126004372998078634) (lf 128108608643271) (lf 3473749))) (node (node (lf 22541666230281) (lf 30239321546787) (lf 1794253) (lf 132507192107241)) (node (lf 1220629) (lf 97318390292621) (lf 1108007568620961942) (lf 141303352131776)) (node (lf 720660063086346376) (lf 3557187619) (lf 6510338079) (lf 3309867)) (node (lf 53328528777233) (lf 34638576148511) (lf 15638257833) (lf 3514795))) (node (node (lf 42334217707533) (lf 127005875298467) (lf 14832738501) (lf 2023603)) (node (lf 117108257235091) (lf 7449600047) (lf 1794139) (lf 3383707)) (node (lf 102815008776339) (lf 169328347856932) (lf 12986944727638820388896) (lf 3359035)) (node (lf 106113677893777) (lf 860289795624386718) (lf 9224444023324234498218) (lf 3457393))) (node (node (lf 1302673) (lf 97318121824421) (lf 16175079633) (lf 16980599003)) (node (lf 7822230220957885309074) (lf 62125695688745) (lf 51133398294557) (lf 3227927)) (node (lf 990878240020267148) (lf 11437512784544503480342) (lf 15772475619) (lf 3227975)) (node (lf 11476967587) (lf 1153027620231053472) (lf 16980517101) (lf 3359103)))) (node (node (node (node (lf 4630814725) (lf 1523770) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 15638143175) (lf 7449927727)) (node (lf 1204243) (lf 129205167055019) (lf 990910679573217476) (lf 7986733119)) (node (lf 1253401) (lf 132503030833321) (lf 123709890863261) (lf 3178789)) (node (lf 14966579351) (lf 9224227823600260169882) (lf 9076870068535266394310) (lf 3227993))) (node (node (lf 92919001325701) (lf 56628540153895) (lf 1679437) (lf 9445818464107210014896)) (node (lf 46732801122323) (lf 1062946280693907620) (lf 189121973354520) (lf 3227907)) (node (lf 972865490711134344) (lf 3691405331) (lf 15101321375) (lf 3178801)) (node (lf 53330676293657) (lf 4228309039) (lf 16175145129) (lf 3408231))) (node (node (lf 42334217805837) (lf 1035927981531652258) (lf 14832738445) (lf 1859795)) (node (lf 86321931657349) (lf 12819243183) (lf 14967087323) (lf 3178765)) (node (lf 981886983952621714) (lf 169328347742228) (lf 8302034753247350751392) (lf 3277119)) (node (lf 123705863905425) (lf 175926223028272) (lf 68726792478765) (lf 3539315))) (node (node (lf 1187857) (lf 1044928033423917192) (lf 6107603027) (lf 2072701)) (node (lf 1237015) (lf 62125695672361) (lf 53332555767837) (lf 3408153)) (node (lf 4228128799) (lf 1107989974220161174) (lf 15235326117) (lf 3244363)) (node (lf 8338730055520019054755) (lf 178125984538628) (lf 139104396091565) (lf 3473791))))) (node (node (node (node (node (lf 141839281831940) (lf 1245208) (lf 141839281831940) (lf 141839281831940)) (lf 29140078370853) (lf 14295801989) (lf 139104127393965)) (node (lf 5435957257) (lf 32438613270563) (lf 1794259) (lf 208915598770268)) (node (lf 1252030385236402194) (lf 62125695639569) (lf 68725718491165) (lf 3162395)) (node (lf 6375596055) (lf 1414164371814629418) (lf 129757942939812) (lf 3178833))) (node (node (node (lf 10000375941) (lf 1966192) (lf 10000375941) (lf 10000375941)) (lf 11342749829) (lf 972891882010476680) (lf 131957436235950)) (node (lf 10134659219) (lf 59926672416811) (lf 14967054487) (lf 141304224686305)) (node (lf 48930482233353) (lf 132504104607913) (lf 139103053652125) (lf 3375401)) (node (lf 35736342749209) (lf 4362592315) (lf 62129454243881) (lf 3318163))) (node (node (lf 11342585993) (lf 96218610196643) (lf 6241755205) (lf 974899)) (node (lf 46730922074117) (lf 3288719403) (lf 1843417) (lf 3326211)) (node (lf 50031738724379) (lf 12148170899) (lf 53332690051105) (lf 3506485)) (node (lf 123705863954589) (lf 106115691405471) (lf 7449960491) (lf 3211631))) (node (node (lf 95118293049477) (lf 26940786647049) (lf 62127843418129) (lf 974951)) (node (lf 117110136316053) (lf 12819226791) (lf 16846151899) (lf 3293455)) (node (lf 10478164982626875818004) (lf 99517749035156) (lf 1859683) (lf 3473729)) (node (lf 8265006124671490523280) (lf 141300197744817) (lf 13429734148749316948012) (lf 3375485)))) (node (node (node (node (lf 10872832132) (lf 1376296) (lf 10872832132) (lf 10872832132)) (lf 10773096719422698307588) (lf 13758931077) (lf 7584211051)) (node (lf 9731940489) (lf 10994736881380318601250) (lf 51132995624981) (lf 141304224653533)) (node (lf 10671562903) (lf 106114751783085) (lf 139103053766869) (lf 3326235)) (node (lf 10805829783) (lf 105015911211163) (lf 108203214782563847118798886) (lf 3375445))) (node (node (lf 7231862348606289805445) (lf 12148056197) (lf 745549) (lf 13577312605488510795824)) (node (lf 10403111059) (lf 11068532857727317475340) (lf 999917878626533526) (lf 141304157569248)) (node (lf 10330573015638421454856) (lf 1466419) (lf 9298154428528259072156) (lf 3522857)) (node (lf 35736342732825) (lf 4362592303) (lf 15638257833) (lf 3440993))) (node (node (lf 24740152582149) (lf 127005875314855) (lf 100344827939109294114897932) (lf 2056439)) (node (lf 46732801122309) (lf 7449468971) (lf 123709622493337) (lf 3482023)) (node (lf 102815008792731) (lf 12550824099) (lf 12986944728738600517664) (lf 3424567)) (node (lf 88521223381137) (lf 105015911309471) (lf 15906726059) (lf 3375473))) (node (node (lf 253969) (lf 10920940888539839889416) (lf 15101206733) (lf 16577781943)) (node (lf 117110136283269) (lf 26941189365801) (lf 53332555817045) (lf 3490067)) (node (lf 720662262378037388) (lf 11437512784544503578662) (lf 1892579) (lf 3178821)) (node (lf 2886000675) (lf 140750441922736) (lf 16980484331) (lf 3473789)))) (node (node (node (node (lf 2483134469) (lf 1474612) (lf 2483134469) (lf 2483134469)) (lf 99517413499043) (lf 1892551) (lf 7584210991)) (node (lf 11879587985) (lf 129204227498147) (lf 12544200348022960848916) (lf 139105000063196)) (node (lf 12282159251) (lf 132504104607919) (lf 139103322218709) (lf 3522845)) (node (lf 12819095707) (lf 1126004372998078618) (lf 131407143526567) (lf 3490133))) (node (node (lf 1188972292932182020) (lf 56627600613411) (lf 1925325) (lf 132507192107217)) (node (lf 29138736029715) (lf 130303739125901) (lf 1108007568218308758) (lf 3162371)) (node (lf 7969714099905612644488) (lf 3557187603) (lf 1576312652513886238) (lf 3391789)) (node (lf 53330676293661) (lf 4228341815) (lf 1974505) (lf 3539297))) (node (node (lf 24740957888517) (lf 127005875364007) (lf 15906480325) (lf 2056419)) (node (lf 99516339626131) (lf 91277957943850287122169894) (lf 6376104027) (lf 3178761)) (node (lf 120409073901723) (lf 169328347856916) (lf 141302345490653) (lf 3391803)) (node (lf 123705863938193) (lf 1581121) (lf 1941613) (lf 3482023))) (node (node (lf 1433745) (lf 792726454291169416) (lf 15101206673) (lf 16980598971)) (node (lf 7822230218758660702340) (lf 62126769446959) (lf 68725718605853) (lf 3277079)) (node (lf 990879889489035404) (lf 105015642742935) (lf 15504007331) (lf 3342663)) (node (lf 12013838499) (lf 140750441808032) (lf 16175177933) (lf 3383707)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1572928) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 95119098552453) (lf 14564253833) (lf 13503521126143666995246)) (node (lf 1543675923) (lf 129205167022243) (lf 990910679573217428) (lf 210014640652382)) (node (lf 18143619768341) (lf 106114751766673) (lf 139103322218653) (lf 3211559)) (node (lf 14966841503) (lf 1564735) (lf 9076870068535266394278) (lf 3211615))) (node (node (lf 10268778629) (lf 56628540137507) (lf 5436448837) (lf 8892402629997261095088)) (node (lf 15944596496389) (lf 1062946280693907596) (lf 189122443157528) (lf 3252619)) (node (lf 972865490711117960) (lf 3959840803) (lf 14967070879) (lf 3375413)) (node (lf 53330676293649) (lf 4228309023) (lf 1925227) (lf 3457383))) (node (node (lf 9887797112474236461060) (lf 1384489) (lf 8707854109071898083468) (lf 1859763)) (node (lf 99516339658901) (lf 16040468655) (lf 14832853203) (lf 3162383)) (node (lf 1286173) (lf 99517816152213) (lf 9445746397716005191840) (lf 3350935)) (node (lf 123708011454617) (lf 175926223028256) (lf 68727060930637) (lf 3252619))) (node (node (lf 1140957193) (lf 1044931881915957384) (lf 5704933395) (lf 208915598770268)) (node (lf 17044108140563) (lf 35737416605713) (lf 53332555702301) (lf 3424537)) (node (lf 6375612447) (lf 1107986125593821334) (lf 129757943185604) (lf 3260747)) (node (lf 1351717) (lf 14295867589) (lf 132507057627309) (lf 3506559))))) (node (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (lf 24741763391493) (lf 1613957) (lf 9298240007368015970476)) (node (lf 3288604689) (lf 58827831877675) (lf 1728659) (lf 208915598770268)) (node (lf 100615582834835) (lf 62126769446929) (lf 123709890978005) (lf 3195163)) (node (lf 6375858207) (lf 1414164371814629402) (lf 1892455) (lf 3211601))) (node (node (node (lf 11074183301) (lf 2064508) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 1044949476048404616) (lf 131407344877742)) (node (lf 10403094675) (lf 11068262641749675245580) (lf 14161600663) (lf 141304224686273)) (node (lf 10330320810210796666888) (lf 132503030800529) (lf 9298167940976811344076) (lf 3408169)) (node (lf 53328528793625) (lf 35738356211759) (lf 197919610052710) (lf 3342687))) (node (node (lf 11342651529) (lf 100616656707747) (lf 5167947789) (lf 811059)) (node (lf 46732801155093) (lf 3288719399) (lf 15101272217) (lf 3350935)) (node (lf 10404368998033204142098) (lf 12550856883) (lf 53332690018385) (lf 3522869)) (node (lf 106113677910169) (lf 106115691372719) (lf 13355938164705535475754) (lf 3260783))) (node (node (lf 112711552966797) (lf 57727112224777) (lf 62128917192721) (lf 974903)) (node (lf 99516339626117) (lf 16040452263) (lf 14967070875) (lf 3326223)) (node (lf 10478164982626875768844) (lf 12148048020) (lf 7181492323) (lf 3506497)) (node (lf 1335331) (lf 141300197744801) (lf 16175177963) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 100067101294636) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 14295801989) (lf 62129856929839)) (node (lf 10805715085) (lf 96218878664867) (lf 12544200349672429731908) (lf 1153060609606910172)) (node (lf 12282175639) (lf 132503030849709) (lf 121510733455517) (lf 3391773)) (node (lf 12819112095) (lf 138001528610987) (lf 108203214782563847118569510) (lf 3391829))) (node (node (lf 22541129293829) (lf 6641602578041397330052) (lf 876635) (lf 13577312605488242360368)) (node (lf 14161240211) (lf 11068532859376786243596) (lf 1108007568621060246) (lf 141304157569216)) (node (lf 10330573015638421438472) (lf 3691421747) (lf 1826911) (lf 3195179)) (node (lf 53328528777241) (lf 4362592287) (lf 16175145191) (lf 3473761))) (node (node (lf 24740957921293) (lf 100617059360931) (lf 14832771277) (lf 2023651)) (node (lf 86321931657363) (lf 4228243495) (lf 14564368537) (lf 3514795)) (node (lf 102814874558611) (lf 12550824083) (lf 12986944728738600452128) (lf 3473719)) (node (lf 106113677893785) (lf 864796144299262110) (lf 16846282987) (lf 3408241))) (node (node (lf 385055) (lf 10920940892388331929608) (lf 16174948557) (lf 2023607)) (node (lf 6641530511650192507012) (lf 35737416622125) (lf 53332555816989) (lf 3162391)) (node (lf 990879889489084564) (lf 11437512784544503578646) (lf 1925347) (lf 3227973)) (node (lf 6644097059) (lf 140750441922720) (lf 15906726061) (lf 3506557)))) (node (node (node (node (lf 4630618117) (lf 102266795671606) (lf 4630618117) (lf 4630618117)) (lf 11611185315) (lf 13356277897) (lf 7449960551)) (node (lf 14027071633) (lf 129205167038635) (lf 12544200349672429617172) (lf 140754468831452)) (node (lf 12282224791) (lf 106114751766697) (lf 123709890928797) (lf 3522847)) (node (lf 14966579355) (lf 1126004372998013082) (lf 127008828350631) (lf 3539285))) (node (node (lf 92918464454789) (lf 30239724216359) (lf 1925339) (lf 132507192107185)) (node (lf 46730922074131) (lf 130303739076749) (lf 1777753) (lf 3187075)) (node (lf 972865490711134356) (lf 3959873587) (lf 15101321435) (lf 3457325)) (node (lf 35736342700049) (lf 4228341807) (lf 16175145129) (lf 3228003))) (node (node (lf 42333143932933) (lf 819750800968704162) (lf 13758931085) (lf 2056403)) (node (lf 117108525670547) (lf 11879702699) (lf 6241869851) (lf 3227913)) (node (lf 120409073868947) (lf 1387137825643986964) (lf 141302345474265) (lf 3522875)) (node (lf 123708011454621) (lf 35738356162593) (lf 68727060930667) (lf 3539313))) (node (node (lf 1433759) (lf 1044931881915957412) (lf 16174948497) (lf 16846250171)) (node (lf 7822230220957683957892) (lf 35737416605737) (lf 53332555767885) (lf 3326231)) (node (lf 2214846491) (lf 855784546461073558) (lf 15772442787) (lf 3162443)) (node (lf 11476983971) (lf 1613893) (lf 16175177901) (lf 3408255)))) (node (node (node (node (lf 10000343173) (lf 1736788) (lf 10000343173) (lf 10000343173)) (lf 11611218085) (lf 15637995657) (lf 132507192090855)) (node (lf 1812111379) (lf 837765199746654370) (lf 972894631594852500) (lf 210014640652350)) (node (lf 13745439023113) (lf 132504104607917) (lf 139103053717709) (lf 3227943)) (node (lf 8191210140627843104918) (lf 35738356244535) (lf 9076843046387410583718) (lf 3244383))) (node (node (lf 11342520453) (lf 56628540203047) (lf 6241787981) (lf 9445818464106941382832)) (node (lf 29139004497941) (lf 1062944631225090188) (lf 15101272277) (lf 3260675)) (node (lf 1269787) (lf 12282405043) (lf 123160269373598) (lf 3391797)) (node (lf 87046200935750735069642768) (lf 96111964126363120197550110) (lf 7449976939) (lf 3211625))) (node (node (lf 9887797121270329483268) (lf 26940786663461) (lf 1712209) (lf 1728691)) (node (lf 117108525703317) (lf 11745452199) (lf 16846135515) (lf 3211535)) (node (lf 18143888236565) (lf 12148162724) (lf 9445746397716005126304) (lf 3375425)) (node (lf 123708011454609) (lf 1441187619047604256) (lf 68727060930605) (lf 3449251))) (node (node (lf 2214731789) (lf 1044931881915941000) (lf 1745107) (lf 25502392428)) (node (lf 30238247673875) (lf 62126769446957) (lf 68725987057693) (lf 3473689)) (node (lf 2080595991) (lf 1107989974220062870) (lf 129757943185572) (lf 3293515)) (node (lf 24741763391523) (lf 1679557) (lf 16980484301) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276e25884b313b3121429f49d780420d9a4eac35510e612424e9c4ff0d011e063c0843093a312e406389cc939f0d041b249cd825e1cfc1aa49cb8baa1a524e4c32f06e1271e28b84cb094523761be837b05ca23724e2c5d10c791076257841d0969270e1b1865f093d27062b38569106126fe27c8490937b0cbc1a949bb820203fc41b49b9865e0d5a4dbc35711af1924248472b91ae1caa4a1c943092126d633f88970c6126ce18e830d00f11cee39d80708e0706bc2a946fd8fbe1bf2368c6d10e051b7e36f807093631cfc09749af873a0fca4d6c7630e9a260a366c6cd0e5526ae1428830907b1964326800b014a20f41be82e506f51ca63ef8728935308a41b249a78b5215fa4d2c11506f91dee3bd8430934706b41ee49a18cae193408784b0933f12e40dd812882b702b40ad499d87ee125a4cdc6550b7215fa4ccc10f06f5265e2d6857e932b031c249499387fe15f2031c06302e126462dd8640931f091c1bc498d8812160a3bec20704e11b0621886c10ef9262e03382c0832708dc1d8836c82b7064c0ad47018f661c02419c6550ade20cc347483b880e16023a0c83b0df91b2e3a086cb0fd61a124c4c33110b9261e19f837c90db072443649858ada19ac20a85ab0b3d260e334823b06d9245648a867e930316b413b497f908a0f6a456c645115925f6330839b0902064c0ac497b83ca1a44229891892f306ec44d867e92d314344b44977818e0d6a4bac34707820e524b9c0a709c2056235bc0710dba1adc3c284688eb71b8c3e4875a92e3089413d496f832225b604a807892d7102424d4969890212824b3c56d080616ac2c04965844a103c2c049638a6e12142554961821601e24afc1a107b925761d583da92b7120424d47f38fe61fd439e4959907e1f92189c31300f1255e2f389558ade15f24a9c0e3093d2546194831500f11dde35b87770861253e087841509612536198835292971f8c35c494990a219fa48bc5c90c460ba4171839283cb1a5c34985e90bf2245a0f0c1e100e607924a3c19709ce14fa4a2c6450d41250e3f587918fbe1e424a0c7410d9624fe3f58680927b199c1da836e927711e425749398e2601e449bc14d079a0e52389c2910e2524d6172827c9267100c2be493188f613c424a492f8caa1a52496c415096924ae2b8857e92531de4218471387960e4a367c6cf0e25249e19f8360924b0a4c1cc492381be148c48d46c78dee10c4363878091cb0f0c4724921831624261ca8399031e242248fc30b00f1247626780df0269246e20184a2923319c448bc67308712456350891391161f92488c27d03e209fa487c3c106f52436439849292170d3c1a6800c92130b8403c4907842609ea482c8bd07c5240e308858c920315b42be48ff842a0d9247ec6010afd1c3e3f4870e91f70f8c47cc8bd06b523de2f9857e91eb088c1af48f3882a19ac25848f18906127a477c64f0afd23b6326839491ab177c15788d50cfd23ae201858091d3091c1a4837c91cf091c13a48e5878a01e2471c24b11b7236c1e3837f8ca60dfa470c24706920dda46fc2db11bb063c03c48db878e0dda46cc2130b01235e36687428e2313ec0b387110d961d043c883590c92125238ac6d10e2923563f687378faa1cda469c31100f12346108835e919f0d0c1af48cd868608541af48cb89021272459c65b0ae222cc24f48c98a061a12463c4150b3d231637888c38fc61c1a39ac7e90e6923061a280d106c122fe3008690917b20b43b048bb899e034c09c48b98fc61cba424c8490e1d22de1a0835e916b134441048b381a60032458c5b9044609ea457c3250c7d16262c4869e8e431f2439048ad91220f6a377c7e10ddd0f661cf83d89157222c3d448a98cba1602453c83f0e4922961da86a08e931d243fa86f8914701c421886df11431f8c3bc46d38da61d2224cc65b09321602369c6d30ebe0f7244fc5170939227628a849c913721141f147b18f661ec23f3c54d0fce1fa43d5489988fe12c2441c5a31105225e42187ce912b222c3e64893868a03641b048918d3e21ee43d87f28ea31b443a8488f89f606d42a6488d881e160a445c7f50fe5222633a86608f731ee42c648878ada16b42ce4885832602b408c48838c2218aa440c1ad07c521fe297869c90fb1fe43a6c7df0e9921ee3fa875e90f30d543a3c6d10e8d21de23f84aa8e7f1cfc3f486fa90eb175433f47d98c961a043ec87f50fc921ce3ca874490e3034c241849c90df140c340486d83b601e2435c7d90c951b5603880350dba1f8436a486981d60d92433c6690b1a191c1b8486580c20b02431c7750dcf01c436386e690c313fc2a6485f827e067a42ec20506a5216e030809890b307dc12d48578bee08a42bf4855864e010413e485386621a141aa8851905e1faa3cac6cf0f29213e1988354909b06ec423484b908a0f72424c7e90ec1211e1ee8681108b1d84421c7e90fcd21063fa87b887b319a417b823b07b20db43af883f8fea1d2241ec00d04b202941be483b8fbe1d8a41cc16702ca01540a18141106f001403886b90fc61b7a35ec0050d771af435d4835865e0d523b4c6d10ed11e3e3f4878e9067142428c84389063001421886bb0fba1dea296c4370a5920be3658740905b1fa439f473b8dba1f8439d41c583aa071403c44fd88c213f42a9482b8806126a414c2ff07b5) (ReplayFast.packedGroup 6 0x1a842a5863094d70cdc4fb84b90cce29ac538c7ff0ea229be4c1836d14db208c118898494d71f3439286f90cce1a8434f86090c22208c2b68a3b04d609c431882330062152c5324a3b8cd6168c51d4a69903a205433386a7104a1aa441083371022299c34a86570c9a296c4058a45107e222c4c1893d0d42208c07d852f1259291627d81af13ee12e433386f90f52291427e854d0aa61d3429887f90d3e183429984671145299e300881094cb04bc09480331375298e17c804f055d291625c81af1489298634b869314bf19c433985ff0871290e23e849093ef199c11b861506da1ce643e869e87b3209c40f880510360e7c1ec80c7109e20b43b08a4f07b60f7440883030376209441085fb0d4a1a5a1ecc81b100a207c52188110e7227dc1ec880a9487209c40a8a5b1486089c1af865914bb180434a4a5b919a039c1b0836702ea196415b869481cf039c06a800c90bb1d84416885c94b3031c1aa4a578b8a01c43e5861c94ab0d1406a8360882314bc20884ac8fc31714002c0050e660a2a39cc39f149e1d7c4458753107e1d941cf87e1066e260c333893d0d3e1a8407f81010e7123160a388c50205294e20a859b14a3196c255473982ba0bdc5288385027e13641438171028e012c38588c30e720e5c3ce861d006606dc04584670a69294617b83db070e1ba43b04a4f85ee0f6a453c23b1306229c1354a4d876a199c19b893d143e0db2521ca4d096e207c402881b1016205419b839f035a23344d1800d0ebe1d9c1a2883f0f620d844c180ab014a208c33584c5082a208425a84fb14852936402881b1016205419b839f119a268c006875f068a20fc1b0898301560294525c8f31045292634986970ce219cc523c60508712916060812f025200c401987e3143f08dc50f4a438a5e15324fbc4b705ee206c405839f018206b41ed875f0ec21d8c3c786fd098a04bc0948821147e13ec4fb46bb89b21aea41cc3370df21bec41f87530e1e0db43f081670466013c41c4a41850620da51fc03300620cdc41f875306da1f8450fc23313751fd609586f9107e24f21ecc2f7035a0f8c3af888b107e0e7c1ec8823082a287c3fa84ac943f14bc33386a09253172431148ed850a0e123fac0fb12791fa61a183608fc7199c1b647e1866e0a0c1c247df80c20ae23eec65709391f6e17a85d7114501061a38293041e091c0fd864f06fa0de408583cb00f2010418c82748fab0f043ea83eb061a26cc08587d28fab0c5c1f547d3868e0ddc1bd864d0cda0e4c14982588f930a4c42d84388f8f0d3c50f84388f830cbc3b583550f7b20b43a547b78cf213a23d9c67902ae14dc27447a58ade19823d1c04308ee02623cdc333066a1af238dc6790e360e523bfc30d063a1dfa3c1c65311d91dfe4728079029a0e423b9c34d07311dae197836e8ebb0cbc1b6471b82ae0032106c6b50e3608322f5c2bd0bd610e21ecc33707b11b163ae86c48e1b1d7438646f78eba1bda36cc75d0db110c63d2843080e31e9403840058f4a00123aac7a50f451afe3e486be8e731f243e3456b8fba15aa396c7dd0f351c7e3ee871e8de71f7437947178fba1dca382c7e312511ae63f186b88d931f8436446ed8fc21c120c4c76b03111bae3b5872c803b1f7c00e46e98fd21d52051c7b301450b563ea82d481171f5404546e58faa1f4a370c7d50f79171e3fa85c68c971f6c32545c78f82171a2b5c7b70ad511363c1844c88631dfc21842d58e720b520c4c7170311028e37680a281171bac04546dd8dd2022a038c6e500e11b2636e80708d871b84038401d8d920072002c6c300091afe35f80048d8b1b140024939868e24e2388c0cb0e211c4e1a3871291ff0d0c47f493d866e24f2458c0471161216616f885892e705ac4b94a3d8cd628ee20a859a94731bd41cbc39700e1252e002894b0de127ce28189f2946f0cd419982090d791b8e34f862b05e61a743158187060a1b8c1df4a358c9e160a450c535086222843ce46b98d72001201bc03704e928ce3aa87e90fed237e3f5867e8eaf1dac3ab47538fea1d4a04ac09511bd28c62b881fa945f04541bd486b8fea21aa187c321061e01e2516c2930725216e33b83928f8b010c42d46bb828e001435d87088ef310c430e87790fc61f12397c4af0cb61672383c7e30e0e1cbc0a38003051528ae337811706f5235e46b835494531a04513c85106b528964a186809447011c09e4a21868e287e33b8297072528762fb8584943705641ca47198e3201c250cc6090b411c6636e87e10e31285e10f8584942b01d403983d293e7032c4f944b3847618442c744ad895a1944259475b8cd6105425946e38eb601c21cbc7c90dc50e461cb86590721284e19789829423137c270839490b711dc42d47b98fea1ee2507c415095528361ab872b8e5609aa505c10f095d28261258378940f18fc32084590b9210e2502c4dd09b612aa227c453089e108a501c60910fd28061f783f50332234a4ffc3c9078e01e24fec32f10b927ee19188d293f3043c09d452d886a14b24fbc643092127d62da857c92e300fc4b849f392820d524f8c0fb095d27be07d852f095d27b62b6856f0c4d27ae337866093d3083c14982b893cf0a4c0fd49e5808a09f24f1c33106b1278603081cd02e91ad63f086b500091dbe3ee876e93bf011c13e46d78fba1b5a4eec5f90d1d)) (q (ReplayFast.packedGroup 6 0x15c42c14a9f80ca00b2138c27103d209ba307c60f0c552a761d9836e953702dc4184a998a5e1a8254bc60914792a560dd83dc95270e94548c30307b52a3e1fb8582951b17cc34741ab806606ac0974a8b877a0eec36f4a898f361dea543c333066a082435e8a44836706cc2a94a83836a0f7253dc4ed0a99298621f843d092d135626a85348a8b19ac2d5854487430bc41d083da89ab11ec26a84909297031c427449392960412222c6c90dbe1db435c847d0922124c22283fa82f705ec0be86a0802f14cc00b4a19876e27d630a869e925f24bc2c1400f801e2032025c167092e012c1fb802c8e6f18242ce472184622862380c22706cd1a26333839f066e0f743af883f0ea6222c49e836d070a0e1c02d86a10d3e03fc08082d103da13640a382410e421c2a22ec0c714e1016e1d2801c801f003c413401587922542007c0151036016c00744578cca208a007c00f14c10fe630886650d390a0e20a85a0801f201440f8815018e003c41286a70d4a20745378820801f207c4028819102a031c1fc881d0d52208425c8331001e195432c864d0ce219cc34484390e020d5c3a286cf0f2a1ec414182eb05f6204422b880b035e13ec22e44579316019c115821702ea05c4053800c8507207c40288150e022a0c25c80c708ae0a0a380c1fd0a970ffc2c1428386ae28343a282310e020a0a22bc805103e205406381af1016152c0fe858308ae10340ba8171014e03d22a5c3570a962a144114283825203ec1be400f801e1a5200bc3b90d41003e2ea881f100a12e440a8331018e29f430085ff102210e410282fb1312134c39e87450e86028c3a987010f2a1cdc4058059055e0aa40258285050605d40b8813f014e0e1c07a83b9001e1b2436186db0d7a11f400b43f986060fe4427406387fe27d202dca6110320cfc02d881d06c20d7c0138a7b0caa193433886730d1210e403180f1107a2a161ff85ab0af92a0e2d1899280c70cfc07381f106f20df44ff815b00c529ee19f835f06c21a543378027067e29ec07880ab0af2198253dc21901cd296e19f871080b7206c402881f14f620943528821074a296c4088a770ec21d8c3b3870f0dfa1ec402d880b1506195433886730d1210e42da857f0afa086422b80e702e92a0e2f9869480b712e40dd80c109f6267c02c816502ce154c0a0814300b611ac08286f70f152a062ba882294b712e40dd85fb0d2a19c4339843914b6202c06084fb13461d843b3870f0f1e1ec422ec167092e154c02583f708be117253dca7b1031225644a862a94f729ec40d4a7d8ce217b434a42ab85020aaa53dc303150229f42d58a7a950319b453d4a7d867e29f434a8a7f8caa19c4339857d07fe10e253ec3030d1217fc2f68439090a19842b68a7b87b2208a53cc8bd06a529de1d28a4e94c70e944d140a3840a25dc3a187370e8a298c15782a900b601540514a7587ea0fbc1e489b294e70e7400e40a3818e0cc41428283050e1dec3c086bd0dce11f40a180fd014529c6427882d0ec201761d283dc802f265400b844700b929be1d2884f037622f41ee49f793ee12c22a5c7430dca1cf444585a50c221994317854b0d3929ae3af888b0d4529a610288fa948b0eb41d786c2947f17fc2f68438901306ec0d6880893ef045c29f84aa933b12e406084fb092120e617282588feb101c2be47af867e0d7a388c22906bd1bfe2cd859f0dbb0b9c3114545882a15b44c2859b05ce188c12b85c903e215fa226c0cd10610fe64168761074a0f6a1ecc3a507b6098e43d801d8cca184434f4015904e206c1ec83b5002a00740f28824840f19cc349401d903e201400e88210d261a5c338867308721144029c4c50ac5007602b8053101600742ea869680af29244084015900a207c40e83370d521a9c41088250cce12e44fb8207018e0054029898910161cf43a2801d11161c042ec85e10d42016408f4015818e0cdc4fb84b90cce2044226883f0ea6222c49e875d0d421a7c07f82330a62183402b8033060a06e4233805904c61bec37f882d01160d5c22580151061015e29886670eba08cc49e810101fe0cdc526811f0716082402b83f9035e1c42131c30508ce016437d86ff105a1b941ab82630c610e2e03883970e661c2c14581470715113606384b90cce0cdc37c873d0f1a01641ab81fd040208245268a650c021d3434a87f90caa1a842c185451339081e40f8805103a1aa441084b90cce1a9c412833714d20bec029880b003a17642f08207107e29ba103c6f9040e00cc0dc846700b21b74059804b02e9081e19b89f70cce047c53886a0823f14c429988a280b300cc0dc812e80a712e43338337018206bc27d8a45107204a451f812e803b0bec19b89f70972199c3fa883f111624f41b686a10d3e03fc11985310c1a007405980c5023a047c0ba8a4d0d8a012c2338781011613dc3d78552803b24f407f84b900a62934103801c80a70bec01981b908ce04bc37f808b00a60134418401d927a040452686e700621e0423084f700b20fe400e844c8feb0bec19b89f70cce1fd405980b7018a05d40b7804b027e29cc3a586e907160a1414386c50d7a29aa539c93d149a047408f84670db929ae3a7874d0ff21a8429885330f021b0c23080330372022a3fac7cd0df20bec19b89f70972199c535820703fe29940dc8a4d13761d343fa87f904ce) (q (ReplayFast.packedGroup 6 0x1c6c5c183988f071e0c1cc83c305412ede33785b9176a2df45d5800d0cba20ea5dac32316f12ece30082c0975f03a40064037843a00da4e5c9cb0c552e3e2d9866d049a1054463859f06460c445d7441b896a106c25748c7849a16cc5c788c68e2f14c438b49718b7225c25c7c65d0c9e09342d98b8e9763100c4aac5b912a92ebe32e8baa975b0fdc2ea8aca975727fc515807897530d1c12583cb06f12e9e24d849d005202940064ba58a4a1a5a593c009003e2c9c014827f0b020b642b6825a9227244c00e4ba3832a0f3a5d0c487022a12d25cfc14f02e506661be819906f12e763208b7f0c7d2e6e108822100192e662908b978a1e10e2566c3451599263e1a4898e972b120c05284a097172e2c5124b9380c205c25c4c33117112e462ef867e9713031c27c8b88971f0de413e804513fd280e20a8a3d140612aa30dc665075a186c34f4b8d807e089413f4ac5836a13ec56248d1868623421bfc67506fd2d665ac83ea971719245c4c94106b12e1e1da801c970b127406c800c97070b841504b818cce2a2c36f85330d412b16562854c96fb0d2c4ff8b7d00f12dfe2e4862696fb04441bd4b7b808e09fa5bcc04504fd0f5e0de83d7070a07ac1628836913b12fc44e4b77866e260c4acc9590d012dd61a4825306f92dce09b801f02752dc613b809304f5200e06580bf100526961a589a496df02fc1aa437f86820e521bbc37f06ed25b60c5896c8bf317e42f4843896db19ac4434b6b8cf210e25b4c2e105ca07ea467c219119d2d9e24480a709d113be27785310a9913d627a868092c319b44b042c98592154c2a68089030e1b0a5b2c0b906a92d8e2d48900956f16a455b4b618a4a17e434a4b5983a62d625afc61f0ae628f25aec32504ed2d6e18d898a96b3070c03c4b5782de05b422d806a96ab15b44c28ad514792bae20a8aea96a7004c36a4b518bb619fa5a7c1bb07c52cd627c84b916692d3642187db89f21a0211bc3070bba1f6a119c237046620da08cc19b02312cee1aa8b3b0d011d3e334874e96972b9c36f48ab8d4222ac2a64895912a1a7a5a4c12b168f02dc06286b8968b13c44514b4395ce0dc25a0cb3f0fe21a0259fc32f0ed21d1c3a88b3f07b51ce6333859f0b3608c430487390eb92cfe1b6825f06a52cf618081bd07c526b61d589ad0c220c0c45649b193620d6a59dc0b309d6127259cc35b06a6030c3cd4b378dbe1b0c35c879b016a0d5259ac0c70d021fc43f587470f22235a599c6df0412080419a86b896630eb41d788a2965f175c33f4b2d8fb619fa595c4030b092ca630a860d114528de1ad8a3706a91f9e3f38680964f007c013827a90c306bc4304ac5958a1eaa592c47f10552c8e257837d05ca06741e74b218c222b8258fc6950caa15fa58ec4b10956066c052811893b712b425889db0cbe06745154b1b875a0bd41f04b1981ba0d8258bc4050935254e2028952962b190431c82dd0c4d287e320863905ba27b23b8c6490c86287a362c6c50ee12c4e45e8354958b1e3c24840f983760f82079c0f3000e03e2469cb13158a27fc0e188d307d92c4e0e98b1186460fd2587c6710d211d261b8874902552c3611d8a0c961721ac39e4b09860625724d6c303075626b44ae474f8b4a08ec30883710e9e1632583c571043223aa582c1af025125ee2f9869112f619542be4b03842e08ac006489786c6270c1a28343112d2c06338866091ef16dc47b4aff899e127a44bc40f00191a0e34188970c590ea61d48afd83520f720c1c37106da1afc0c186f5020526fe25c89be95f704ec09c81cd01ed26fe19780c7137e21cc1aa4af98182250e281894310dd2bd616f8af490c7030c431812f0df620b43c7835700362652431c0110026218a516c34d14592bde1a7814f07291f0633380cb0f812bd60fb82a086270c9c18947c187561f02579c32f07560dba578c21b116d2bbe10d87ae921f0cfc1bc490d868e243a431c90d06ad162e2c6858b0472218c2094aed88e610aa3a7c6e10e9d02f601880bd025d25864ff837906f609544b04aeb8cde043c44c4ae986920d2c0064ae786720cec35c4ae588061604571c65b093d2b8633f8adf912e18aa56ec6fd0f592b6e33f885106a52aee0608503157621ba56cc94112952b5e18f83f495ab0b9c12b4ad384522872568c57110ad1c361c380a1028f0e141c385c3028e1c343c040538d56014a55cc47b09e22ae434049b58bbe0bec4da48a9845222a43884acf822a121c4794acd81aa0d92565c4b909f22aec33e488186062202564c34506860032563c4150b36167c4fb82e7086e188a562c9ff07dd2b0e25c89be958313e44264abf866e0ed44c183b390fa00721d8c3b307621b0a55ec489068a198255dc7eb0f22125a55cc7eb0f22123a029c47300a52ade2b6885687472abc55b418582f206142a6417787460f740bb838683270cdc0c94a9d866e040454e460f85e6183a55bcab5114606941d783dc956b0bc41d683da8e2f1dec38b8412956719b42ba82530b391f0e2df88a28bcb0ed434f44318bca10c43e14ab18c321a7a557c301036e0f8a556c17f070d2aae28085dd0cf9203e196833706ca08a44074aa9825e125c01883fa954f15b42d5857e925b19ac496401587ea00541f74aa583fe1af43bec0310ef907fe0ff823304d5287e1b68a1f06dd2a8e0db86c29543) (ReplayFast.packedGroup 6 0x131433388190cca208c2e1822b042e2b3c00645c38cca15464d38822897f03f441082650c8a12fc27585170d02202c3f880bf10f112fe07e8821097e2c921fec2650c8a296441787630fd61a045978aab07f910fe200846d08450ff627883a284cb209c13280fd0cce199433188211046206421f8551103e12a41a4c49b113a00a4567841507fa00344b18439069215d45804551887e099433388190cca208c07e882104ba046c322866314b220bc3b18551159e10544b185c3104a1a945af85f90b5e11cc21c84290c8210043bf45c38cce20643318a931522206c1ce8675068e0e4c1bc81f7080e00322a8c64514b220bc3b1866710321994411866316c620945498a9110360e7433a8347072629741bc8a7d15e910fe07e82d5898a2082133c67514b9099613288270a32142428e8665104610e4405826716be2092133c645017e2c4c4404265904203f633386650cc6150407e84b70972098641188190952207c20a8c2510ee27dc27284db0cc2126c24e802915d103f607e843f03fa19944118967103d03f621f81bb0cca190c0638b3501fa0c0c132812f0df61e3c4ca83f7186d03f60dd8b35018e10fc10082090cca190c61984f709da15443b087630eca1e3c37e86e5132a04a4097805907ee0fec13382610eda1dbc3bb86b5148a03f4222861905aa170c3078c368aa306ec063843f040208241f083ad075e15443da87ab0da21e3c02c84448aa306ec1f0869b075e0eb434c8c3309ee117440d8b35018e273421f82010412154461a87970f261b443728c2c986b031c3328643132a0fdc61a8c37904620945b18826986b119c2224c2d837604bc02c86c904ce1e142358c2d0c5530ce0dd864317d61e5c3c887690f5a30d24e6c43f0376190c27589cd186e031c5f587970f221da436887ad025e15341328c32939b10fc0dd8645017e273261bc1bb09d630c43f386810d36212a4e6c9cd06aa099461b443f837610fc53c4c378e8a20bc3d88763186b1534619c69b07c129e63228a7907c530be4c28822958f208c40c84a9103e13046128ac6887f10fc6174c31903e202c2918826887f06ec32283530e8a20bc3d88763152a1a6c2a6843f0aa130be180830305e206ec32283530e8a20bc3d88763152a0ebc34d86c90aa21e142354c2d8baa209c615c6750d2930a6286851f0871309e1a3837c984b15d432d8415098223cc43b89f709b62e9a611c33f11e93086065884e933319bc1a389988367119c0d94c1585fe30525c1cb830729307e337837897df2fbc1ad4c1d81ba249a60dc219045a3066241800c982f18442d282fb182b177c5704c1381ba0d9a600c8ad10ba0f6a2f0c5e118011c7635c86150e393046083837c981f08141ad4c0d8cde2662605c51d0d2d2c661a08b18981308a44e74a5194a21682603c23b06d5009610e80250581301610d836697eb0cdc5fa437586ea1682213c0210056109a601c09d06e11f8e19783ab0fc5300617b820505512ffe19d80ff06e12ff62928bc78a2210e25b4c199175201e24f7c61110450ece45e883486e70ecc509436b86e619141b5489191222a42492c5c905051cfe336825306f10c3e39f8128856f0adc1878675104d0ade0048925056e2f1c413477f8126012215bc2b7104d188e33b8622857b20fc4458af313de1a8215bc6750d2a0a4c15b82bd0efe19d428e86b30d211f2606388048bd717ac15bc009124a019c15b87c8841f0924107498d931a28b432a8009124a1dcc3e445eb8012249414985ea931b00244928293056e17ae10b85fd057d098e1318a90861f0d3414983930732065415b8009124a0c3c2f54773842e180c4c645fd8bde2ff215bc293001224941a6806700c210e447285770ee619dc0ca893907a22da417482b70ba517ae15e85fd0bd52ff6301843897f70ff4290849a97f30cbc53c895c97ef1a4422c869297eb0ed43f14bf390861a025f8c34106c12fbe064879a97db19cc34a492582a219e4485892497d7031c2484a43816e290a38ec71d04852fa61e1839097cf13e456c4bcb8b6a2f2a5f2c20b0f352f8e14e877297c305440b84bdf89f2125a5eec94906b506e60dc803302592f6e33b8bd987860a6c1c949b78f1e26da5ebc5b50afd1dce33b877297ab179c2bf4215842a00325e9c67902a20e5242dc5cd10b52f462f48690979f0e5c5e6c6f502091c6610482010d7906fe38c81be93cf25144c1420f869a15d410789e695e7199c579473784621cda3dbc1510f6d2f2e32d857c95c72b8c2be4bc99266100c2678ae28d1f143434747838c9a1e0a4a7c66f129d227623f889c965b0c1c5964a038cd6280a563c66f158d1e0e3298782918f19b44634ba78cb62e9a007c25d001d27de33789f68f930d343e4494f8992253a5adc5fd16b52d562d58b54907b001c41e471b8cf21c6a01bc319006d2e362dc8b8c934f15b44d34a858ada2a12031c5f500c51ece24387b2924301cc49049a58cde26925d0c66f17412d7e2d78b5e96c717cc5b14bc78be2291a5e2c67716d52bb62688aec97871694181826a969700cc0188b4a978303841108362977f0a5c1cc4b778be21a42369c6d30eb90e7e1cf8b768e831d040944bbd832a25ca5ddc403093d2ee63b183e0895311fc40f44a58952129421249d9833a27625c1c3c3073207cc150471b82ae0d3c0058007086e)))) (q (q (ReplayFast.packedGroup 6 0x1a0441343d786621da43a3875707ae0f72624c8150d42016c2978549104a12bc624865b18d307f45eb4a7b8a6229ea0fbc80b036a032c27d8c4714e2235c413881b0ec219d41a383dd073a07da624cc4900b9078e0c781e3079d319e1ee83db010e0bbc0df4c65989e0d8a631c39d074a266440d4aad86962ab2630c69f0c36185c08f4c478a06311a41cc347184e20e41bd48d7905a1e3c46b4c5f93c201e262ec3db07ba0c040df43a18d2a1a4c2f986b285bf0cc402e83a102ee06fc1d2808707b507de0fb82de97af17cc5eb4c5b8c022a820fbc38103ee0e4a62cc51102dd0b7e1c0839305be09620afc15f070d315e1808a4498ab068c0d886c297df1c645f7444d86660cd42264afd875e2bf25f7cbef06a5314e34986950bf61aca1ebc94d109e0f6c10483d696eb19b45ba4c5183521532627c0d1189b03840064c4b8cea1a42624c8bd129929a617b8a68988f032c4f98649144931161028c4487af02ec1eb4c45929a22f453b4c4390e60d6a620c657090a17e434a4aad890e0454058894717411c36556870c8d3706ec25c84f915821a6c3f3413191a20d84098835e920f15d44834bed97da10e261fc0d901da003261cc14f016125c6126897115d130d62ba85a091b717bc2c148c7986e095446d47c58696231a2aec7c51271115e126837680a7014c22b4131804e0032029c053100a1324331855d00a620143338819021e30d40ec89ff026230e2293c3290c8104c60ec81c7026201e412a837688a7114c2934c3d881e30ee1158582986b30d461cc37b06ee2ba412a8b73186f07640e38078986b27fc619c04302752436087890c985b17d42f38438984b2ff44054a9f81b62a7a5fdc2250426003247ec21f11f92fae51f8aa6874f0e9c17a83da975f036c5b1c0cf00192b1e1be837704ea2ba253cc285106d1016202849e8f8b0c840e687c494df144c21c49858b06180c2f784390a0e256a483c2530b3d1dde2678776913b091c48341e380ea078a1ebc1a907ad1abe02180788abb157434cc6671031157602986630aba20143328823049a043c1be865f129d09d601d8b730272025401382748c1f11fc4a7455d94de1574332882300a6201408784c7158d157640e880d14de183c41386af104a15740fe86651046014c40284c70ada16ac41d89848abb0c0c0298805098e1994411869914f213ac0d0855d0ac614ec44e4b258a320982589c3a510352c0606f880a958f15b45af88f3090a1eda537c053100a13240298805021e19944118663082a276a4c2c985159e094c00649f795d228bc00649cd81ae2eba208c0fb082126562f68582928317542ef857f125f087c408490588fe13045fd48c7890e198244ec98508ea095403c4409881210e243cc30f06ad218e20486030b091ede03184388f270ca423b8a0688171484205477f898a145459247778b5615b44998a3f0902143441546b58ada087c2c0464583e2095a2e1c2ff169d046608c84aa89cb14bc3f344a78c06129a205c0e90816128a253c22b081a1612130ca11087100de01b800c80a7199c40c86651046014c4068663087e098441386431042129c06384f909722892253c2610cca208c40f84a70fe21d1c32286b4894f12a440f88270d0213ac2e142618cce2064332882300a620343318261087f09342d984c5159e10544b1859f0ae615d421c843f0019098613080c70cce2064332882300a6203441084e5104a129c40d8a6f103a0c9446344a780a62034332882309ca20942d886671032093433183470efe0df432d84a70b3d1396272881d0cce2064332882300a62e3c40644e5904218a4130864507aa06ec27287770d6613ac02b42618cf6199c332866304c2207a3bfc667103219944118663068e19d42b686608eef0bfc4828a588dab15b453e86fe89cb12e43218beb0f221eb43cb86d10ed2031c029864503762c6c4cf8c3310c604bc0c283070da9113e5af85af082a21dc22784db08710d26272866084c3209c24584a91032208c26082610a2a0d2234cc64501fb25041a940538d3213ac07e86651046014c32286810fe21d1c35ac35303fa259a34cc0530c33122c25485c287cf0f9c1bd45c3898220aa07ec0530916199c3328663104e03f428a84c104c103f633388190cca208c07e881d00a6198c34c88250c32170c41046998d4e2d8c5468409123118662a08665104616ac314866500a6122c3338663158d099624287b680a7199432186450cc6208c40f80c700a6209c30c882109720994408820506ae1d143ca8beb132a13ac1fb856d14fa2d8c20a85ab0dfd099640f8053104e1994411826501fa207440f8053104e186441084b9018e199c40c811b0c86191433183570e8a1e544ce8beb132a202c27583f70c0224bc52e822b042e196433a800d001e04540e988dc8c33014c41386671032183e33286630b87208c6178415098a16ac1298963159e003451f8407120112fe52485190a1210e41fec67116ed09960fe8601154d014e13280fd103a190c063864514b21d143ca8ac3104227cc40581d7105e1fac34084eb0cfe175433388190cca208c6178053159e16ac1298825001a177c1d1c407102208ac2c242658c86031c3228a590e8a1e5456182d481fb191407e8265104212fc40f8a5907fa20bc41287630fd619fc34085d5089213c41d185db1022) (q (ReplayFast.packedGroup 6 0x40c04d800c8ed703440848047027100be410802f1039102e4c6865f0cae1204241800d0726102c14b8438832b0e4c0ca8398857b0eac15e474d836a212a1d9c8f3082a284a017c02f09920ecc40a847f01ca2eea1d9c191005e13243a6880d08fe20641d589e70ed606d405983b293cf2c043b5c3ab093a13ac5a088268e9b1324017847f0322248c40c832f0756202c0da83dd0ec220b41aa80b317751cc620385848e5f1d2c3fb876b0eba1a7c07d82310c121cba380cb290d3d1bde23e8102832b06540ac46c78606184453583e081c3038438045e18676040a2a3c74d17e9063e33a80cf069e053c57b8399052e0a440c7816d02de019c5e3439f869e053c5df8438851b0c0c527883910ba30043b080cd06661e6c30a860d0e6a1cc43bd828d0bc1078e23e89d4805f00bc40e408b8aa6020c0b1405184762fd2017c80d03c6064458483ab103e13ec0da8847104e2a0c3af888b107e1d9408d839f16ca208c3588983180e14c4299854706761a7c30d81030c2e1bc437a86f70f022b9c1cb8051060200bc045439f83c6132458483ab103e13ec0da8847104e2adc54187670f621d843c7875f107e046c447852f073e1b1c4088229135202cc62789e7092d1b1e3b387b1103e223c299852f036a13ec2a984ef0ebe0eac17b86c715aa208a363c7610f1e1d7c41f83ab1306301c324833b115a123c0818617087a1b1a55bc81f102a27c606583b387660f724f3c3f718b5078e0f1880a8ff317e435941e383c620321cfc65313e1078e4f38b09103e078c41384f907562c6440d839f0d02208c3f88769149e2adc40841e39612078c4f3474d8e9a1fe435048ff97e2206a0f1c19116ca03741d5882317de20fc3af8a4f102223fc1148acd03c600325f7c23b1306301c5fa832d01f6206c1b283df0af52b56445883f15a927c6196865f13e20dba56ac4150eb6284e07d8a1293cf20344f38b090756207c56a881493cf279c4064bd7902a2044197885c93cf279c58447218a5e196c4a286a30e420db2509c66b06d60dbc11889450d3e14bc3048a5093cf0eac0c88815065e21744088b651046284c3a5883f0e9a20b43af87f913ce0e8445f8bfd0d6615bc5eb81fd16062534575881a83c700f40f14bc1810a154a5b2c4150cd616ac2b6854513b22f5a575c0cf15d52cce62783609647032c41a4b098322206255bcab71612209257dc67518a52bae1a7810907bd2b5641384f91681217642e8a4e953f0d3c1ef418f831e0f424f3c6750ce619c4350881b0872017421d81bd18c1276e0a88c5893b3167c2cd81f115a922261a0888888a717ac00642c38ef20b0c12b402d80ca05d40b6802d09c2114a4d0c14f15ee195c05846b1907e222c4f3457b845a086400643df890e30e20f1c40704562a7a0c8c191008e078a13ac0e506c62f04108800c83c719bc264819103c609d41ef445791160fe21efc10f18d623a4626427581a2041c09c41e3904220740f186b10322132413a8827104619bc08789a118c6202c02381b513a604ec3f287f111161da4350801d0d3e0f7c29788250c120bac25785bb0c7e197c2bd4275849a19b408789a508ae23a413a800c934331ac06789a0929f1a4c348885b17f9078e33781e29177038c00641e38322253c0f1457b812e23720f1c4c918d6011c087813b12de078c04a857b171a22ec0fc496f808e043c09d837b06ee197c574824b095e25bc5c6457b8b72011c087813b068e19d44cc88dd012a025c5c6827f085603dc2bd80ab0cc1253e0c884c9129d26860878c6b11d2036c006494f808e16e444e8baf18d5251e4a6873d105e1d4c3b182de92770a5c3eec56f0ba51cfe06f87dc835311dc2144191904220740c884c9104606a4399c33f021e2f245ba8c4e8353064441184c915d606a22a1c9d3083f1fc41ebc7690e8e107a0d4c81f101a20540c888230992150c40587330166036c0678ae9001a1cfc1ce8839102217ac40d833114e2213c1eb81a9037a1cf441787ff0ea61d8c34f8385156a2a4c52b4839840a23e45274543903e20540da80cb14e2150c40d4733903e203440a819110461324624881b074a0f5c3ff810f0d4214bc3ad4543882a26840878347129e1d6c4a389d9072906460c88820883f07dc145cbef066a2d920fbcab518aa0f7462b83e28323207426481f7051606440718416832313240c844178cde043c23f8ae916460dea145c1f7189202cc07280df01c6034c4068815101600340da893b104e13fc4e98bf30fe21d843a383e3156a2bf459941f9868e19bc087847f184e00340fc888883ef20e4636881b103e1324337810f13b607dc19f8c4f183a261c1bd81f903e2078c09d841f082e16020fbc10f0cde0e9440680b30b0e132440a884f07ae0cc46228a710a8607dc39e87ff035206f406d80cf0ea61a7c30d8071001a0e1430b873303ce0a2a425c84b13a520e62c384c9068e19bc0878839184e0dec0058009049e07c41e680790d5e0d7c57d4c6d899231ae0878bc9027200f45744c4989920d1c5e4c66f021e04e409b809111b91f7629187dd0d290646087819096670d6c1aa8301166524ee40a80b314d2204414983470cea28b41cc83cd12e60e8244cc5b517910646337889908fe12bc24e849f09b6105c29f81910269124649d84908a8720541d283d70fe21ffc3508c490a86) (ReplayFast.packedGroup 6 0x13440584fb0b1a03040dd84b901121d843b187670f1e1bf43d8812f14f628e42a9808514c21e1a044c811009a202c27d858d018212e448e8a63103619d462980890f561e3c24b83f70b6a2b4a044c80b14c606ec27d80c1097229ec4478a390aa606f429780890876110c53085290f2e137436887150252058c07d80a1029224b438588230c360e5a044c4b9037613ec2a981bd147229ec3148786809b163404486b3104a02dc40882ff037612e41f0875f0ec21d8c3b3888b0e6a1bf43d88a7b059204b427587990d2e206c2ea804d057904b625c81bb0ece1ec41648a7b0ebe222c51c855308ce1c0205bca4907fa2ff2044c91d074202242758908809b0abc154804d00fa0a1c1428a9b025d02262c6808909261ffa044c58d074224742d781bb0c5212e453d8a390aa6117c54a87610ec61cd43c786fd0b7617ec408808908c6110c2208a610166031405b8bf110361a7c15782ad059629e2044c1bb09721e1c0428089010604bc09680b3018a02dc07d83df10361a7c15782a70b7e26aa1efc34107be1ed22fdc21b063617ec5ad82bb12462ff45f647b597360d921d0c80d0b1a0e842d7c7b509271da454a43a1892613ac1d043898d4214bc62085af0d2a314c2fc881104ca13a440d813f07121a7c14382cd023d16be32a869f18c218242d788228927247424982f71319124e2c6895f0ec612e40dd8553147224743af883f11161bf439487610e6a29ec314898d132a1e1c02c8033037202cc06280b704d208c46178bef046a124a4cac44308820aba3c3c46b0f0e1e143828ab10d9126362da88110742215c2b78bfc92bf2a542c645af8b5e28f21d0c3a114fa195433987b6927f0b8c31349238bd22712132c51104c9247643288148d171a2c00749098be6088c2db8b1e8b1b00b440242cf859e163243ec6090c7921ae2ff86948db312e42a9812f010a298423580350db21e2a432c1b510391e6633a8692857b1a7c15e86a08ea30814218473b90862d442c446f18a06211a190c93906422192369c73d105e222c3b187eb0d3e0f7455a8aaf0cfe1a040d286df089216fc2788704800712e40014445806204ba001c4450006041235cc5490402082435c867f0fe21da43a38aaf166d1ae606385dd0bae16243b08aaf166e228c41784f1127d16264168bf306aa13c45444549818e25dc47d882f036e1fac3408aab165e2d12261c94b074a20bc3b1882886871a4c5fb8342897729645f28976893b1b9c3d3853488a717c414b82ba875314445f04343942214a2184c73b06110b2627b84610aa50af62998b2884eb15bc2bf420d8a4a181434a41e38f6a154a0e6c82d136d06d640f81b5005a20844028b35104d0706336824d110d06d601688051042207c0dd845d103619d40da84eb074106d601688051042207c25c80c70376235c3b086fb0f562bf454a83e3133e0eac16486f3020a064619a81e282f31e6c1a941698806259c60d849e826b038c459410384762f0a064c32f13e6040c39e875f0fca26f441a80c90d02006405d84f10a0208344e081e90c961d443f14103865e0eac41f888b10d616243f140c987560f74633817902f621f4579402f80b60f643ff830705ea1da43a3875707ba0d540bb802e81730d14068836280db15bc4ca402d805a2082017c0cb037d00b640e802d005e01b4072836711262e6a036c815005a11fc0c8806d098600bc08d88190756209c3a6880b01be02e441f83a9057a2bcc40d80470ca6193407d849d123a07340b4890881730cbc39e87e5167501b6016802f00da02e423f876b04ea0d0c4a9800c81732054081806d16120eac016811b1246202c0da8a830da61d84416848b137a20d40f480b901921ae43cc84ba820701b4584802d0756046c23f8923101606d436983ab15061d7c41f8af30ece1ec43b0882d137a20d40f48019016602e435c849d0de213ac51c810280db130c016403b94d62042016c81f026a00bc0c8881d1032263440c802d104e13e41d586810fca1fc44458769038100b640c83ab0236209c40584f900da231419785490d0203f422987f103fa00ec06d802d0ed2257a036c11b00da20da4c6c3ab036a27c441b48c5902a086c1b3884b81ba202a41bc6f51029152641384f90d02206c1d487e480db209c27c806d1021114e5758452826b207c40e802f0dea205458483ab13ce202c264802f0a9204d440845499016263401743a9865e0eac41f875311162bcc1c380170d42028426c88c4826b0eac09a873d0ebe20d41d480bb106d07061ee85490d4104d641f87e304622bcc07d888b008e0eac08d85b9185e212c11e89bd106a07f410580b3017609e435c81350de2070408183130a66209430886a294d72bec40d4a398a663142509c873092d01b619783ab03c601b43af83a9106d01b619781e3075620fc4458af30fc6284c3b088d7019a01b2509c3db07520bf41778a39020501b6118806d047a30ba0f1c0bb03c506f60de83e10112154a37ac8d1189e1afe1b38361068a2e6a037c0dd14aa2e6c1b3406d8d7e1ae437a810300de01b45c0498d843e26324f3c1b5156d2636300898d17fa19c42b788bf11ee1aca4c6cb1f0d2e16dc35948378e7a1d7c41a89bd07b6033410182fd05de20da425c3ab0e7a20bc41f876315e61f8c1d483db046208fc17582fd0d8609e437982250426))) (q (ReplayFast.packedGroup 6 0x1a8426c8778873f0e140f68240824b1fc43f587ed0dd61e44372826f0c62048e092812314c2170a144c7e50fe2222c3b4869f0d420f6c1ee861502fa0c1c0df4237829e0e7c0b74127905a210c1a98b2f1511006e55584f105ea069400d4001875a0ebc0008307148a1b9c3d38011046e19fc3f2888b0a6a0fe200dc237060e1b7c45c82ff165a1c143f287f10ace171c3a3828906662962008c0c709e2006c5144001875e0eb43088001085a14042ee8bf30d061fdc232849d07f100061d783ad0a92031c35881b707c61d843b188430b1a2fcc37e8b2f0002004427886c1179a049a358c3af075a15243088a450dce1e2c00d8b310bae2cbc3f686e508d218b200dc0c709e21a043f887eb0e8e1e4452c893100361e6a2fdcaab075625741d383dd0d022cbc18381a5168916263408bf30fe21d843a38aaf14b22a1c4bb411d87c623ec3b082090b1100ee11d83ab000615042fd8ab507ba2abc0d286e70eea1e9c08e86b10fca19fc3408501114616fc2e0869f0ff61b8401d46b18a6a1ac208ec4f108f61a043f2883f180e048408e8a248bf71d7c3b0883f11161ac44218c070d3e1a0408086170a0213c445045e986060eb41d786b88b8700cc35b439f8a16146c1cf8677087116be55a83dd02fa31722c8c3410e2116364218b2f0b1113de0d686f089db2204422886e805f0cc41d2802e8927146c0ba446387ae1fc443744478c7e19042f48626888b0cfc1be80a502610c4e2dd8313088a092c13b41118222052c05844458b760c4c5bc80788103020418444438cde263c4fb443f904619b421f444183ca146428484390bf22c3a209c1d101ba04f21fec66b14a50b2635282c885b316ec02384d104f609fc16c831310da0f7e086813a87432b1c09d824b10d90d8e5b1880a844f16cc5b840d190460344336833f07160d8c12a8c110af50346068857b0f5d08561138214871713444368137027a042c3574389867e131c337810f179223a46274301919a2cca178cc1d10150b262f9883311ed0af6278868085530e744cc42a7886e19dc50d42a5973620320f0c6e910860e14152867e81e306dc36f40b7907e222c5fa87370d3d02862e284d90715017e10c892a800720841ea848b10ca000c40a404d81422f3a001c00303fa0d9c02f804d101a202c46880e680bf0aa4164805e80d32bbc01282c1057603c422d80690522029c03983d106fd01361ea848b00060a9c16482a9005a209c25c81fd06ce02cc05b804d09d613b427b82f1001e078454a875f0ea6222c1c482bd10490bc600182c905520f540fe82a7104e0d9c059804d09ee13ec27584b9016e19d434986b3152a1d7c3a9888b0712202a026c4b9016e013454a42c980060e9440d8341055f07f41af42a787aa122c43282a710290ab6073880a854f000c15382a883c720440f1880a854f07f415342a987aa1632153cac1074a22dc40d400387aa122c001428784520a1a14dc9a90cba215a143c5f710ae18f415d829113d90a160628444837b121c08a84ae8077104c2c84003805a219401d8815000606f41ce83ab074a0a1440281bb104e13e4340881910361fc4337833f14561da45d4837b00f20f8c2e18115008a0bac4128b9b0b6e09fa142c3a510222bc440d41e38bd6039a001c02d10ca00ec40a81e3100a000c40681bb05ee209c27c889b0d01000e40681bb09720eb41d783ab050a030441389d3169a1fac3b086fb0f2207dc59e80bd133e1bcc0014285874a0eac40588111032206c2f5833f0443039c4d441e3805a00ec0dec8051582209a0b5c5350eaa1c8a0b1c52510d504b63a083e0807700ec4104089867e0d8c1108211173627dc08a8487134a02c41728ba280bf13ec06081bb09722a0c044804d8ece1ec40dd84b900be013205bc1bb00b20c0437e8bb881131d8c3b386fd0f622f04097405f8a6622aa026c4b90aa629ec3af876111161e3c25c8a61011100ee02683a507560e7448e803b09d613ec40c881b10160cfc33a837f129e1a540a887f8807700ec2c681bb009a0eb41d783a507560e7448e881910360cfc1bf813f0116203417b805f00f602dc40580c1010902de33a8393129e24dc0a886b300f22d8414d843881170cfc5f880a70261017e33a839306fe04fc0dd805f010a202c4a78af702a21acc5b085f908721a5414e816b001a08b41b2408587c621240b2405f8dbe19d405980c1168e0d9440581e715ee08b4006403b809a0e9402f84eb0075017e2c681bb009a0eb41d783a507560e7425c891d1032206c4088a210cea0dfc629813f09c22ff4294880b08762fdc06086b30c522bbc406805f03561bec37e870f0f5a022a02fc6e70d921e2c36d846b03c61b4438a80bd00be058a026c04d101613ec2c680c1037612e40428a830ebe1d843b3888b0e1e1e3c3d88167092e29ec51c8553088e013c044c2bd0f0d0216026880b09f6163406081bb0972022441280850ffe1fdc3fe87690da21e3c3d883e1163604bc24b8a39037a0c0c5a9408581122094408804d101613ec2c680c1037612e448e80b70ec61d9c37e87b1025e29ec51c855305921a7c0428b28816f202c0dd83e114c60c0c40d8af110190226026880b09f6163406081bb097218a404487ff0fee1ff43b486d10f1e1ec41f0812f092e28e42a981bd0026298423586d90f0a0bc436440898c52) (q (ReplayFast.packedGroup 6 0x1fc40a8037135a07b2146c88b107e06040bf894506dd090633a816702c213ac09f86950732175415541ed9046201437a8b64837f1c6c2bd417b819205ec1ed83dd1522068c17a80cb005e032440c832f0f8220d462a873d0e8e1bcc38f883f0dee1f8c445801d048207bc325417b81920f6c1818037901a20dc402402f81922014017817b006e1d7c3b08753111620b40df80d18176206c198884f129a1a841c28387019a07ac06841bf9016307440a40418b5a010201bc0c9006e05ec01780030a820f6c18382f502ef0f740bb881a806f00dc017880501920f6c17f88c5102105ee4028037005e18a4064807f000619d433d880b183a074428e881503da20440e082ff105202cc3b0876513b620b437281bf104618440bd88ad0b460d4c51f81fd163d06fe3368ba9071505ee30889ca82ef06fc0be83310d4228cc0bb4037806e00bc40280030a82032440d880d1016307440a8a93128e0cc43af8761040208243a9888b105a0e1c35080bb01a3060435d4037805e201431480c900fe000c33a83830cf620344058c1d0a3a205453e81ed02c6204421c84d3051900be4028629006e03440178761105a206c0bd8c21102900be314803701920f6c17f80d10006150440d881115de205419880cb005e0d54411873d0cda0934445869f0c12221a068c629006e032440d880d06060f6c3b0882d1842032413188050006034440a417d87ba0f6c043817c8bf7199c2fd46b78ae624922e3c4c90b8d113e260844e8a8f199c2a346b5868e2da2344c6a712f518b610b8c5a8c2b19bc48645fb8cd61cba2f4c66715a917760298b3e8b8f19bc4b745af8cea253a227c66b089d151e1da8546892719bc4fb448d844a2c9a220c6a50881104e1a789a082230d2c0884335899e254a180c5ad0d690ade2b887728513014c3ae41bd8cde06f2121c66d120d07b615b8939175e2782020c56d11f900de03f80c9100a07b400186750dea205406581c110221c4c01b862514ba180428c8509127610e201bc041068e09343368c2716d2041c01b41c190520bfc3af8761111620b41aa88ad003a07020f6c07f03da0d1c33a880d10220c0c1ed8761105a1e3c180881501960d6c1aa81fd0c9222b452e860113de13ac2b68a8f092907b60f688c10af622da0f6c80d102a032c41c40bb8176049e19a8354824b045c03c40c9824e2012050ca3f0d2901fe0008826803713440924001904a028406480c7000216bc40c400180020284064801b1046090c03f40c98002028403f825d000615042098819065e27cc144867f0d0203240f688228193000c2a080c9091a171a209c80500020bc440880a100fe000c2a082a9043e104c40d802f1046093433685ad12e206644c08b71123d104e34084eb10de202c020811d175e0f2c1e68c5e85531f94445801d0d3e07064118609038100061d580a100fe000c2a08819024e201400088230487093461741ed8b5a15b44a04127874a206c1d582a9103104761a3886f0d02202c27581d114422f4c09384388143047420984f705e201fc12e88151022086c121881b0f5e206419b8689034a06dc249883f0ea602845fa81ed0709124e3af87e50bf5028619b883f0ea6222c49e8387070a1a8434f8a1901fe0282121c41305e2204440a811d09ee090c03f44698bd62f4c1c98af705220a5c00681c508d210e2209c41300fd11a6032849288270e9440a881b04e30d0447a424383c6301208ec07f0006150408e824304e10bc617f897f172109c64028289118a2e44408424384ba140c43788470fca1fc40d881a3107e222c3b4801d0d3e0f6c30a82ff1046205440288110d861bcc38f817b1032090c40d893d17ea0cdc37b824103de1f62121c21b041e313c1b3417b8712000a08ec11d00fd04960238412823b0eac0018815100a0e2440c407f904e0494412807f101a000c2a08a9111221d7c3b0860d1116210c3508681155613c4382811d0f3a05ec29a407f901a17a418183af075a0eac1d2839d00061504402881b1032118c405811d037e01fc03d82431022081446a424383a224e42f58a210cf210e428d812780ce2ebc0ba411d86060f8c3b08843165e1a04555811d09e2033405d877b0e32049a092c827104a203417885dd09da0c0c0018541102a202c09183db0ec2210c5c8881104520d9c46780e68247208c2b6881509da202c181839d074a0eac1d683af10361a0c1a08b910bbe2f4c3f887ed0ed21b9455783e3148a1b9c38f878b0246168c092843b087219dc42d8af70af615fa092c4690c5a182451d41238fd61e443f886eb0bbe26d4092812304e2090a178c80d0bba0c0c40a880510461adc40a83db0ebe1d8441f8753108621bc5c88aab0cfe1a04405868305e213c406e880f10321c341b746b7873a0e941d5881b10320d04336837b06f2041c129857b18c91ac60ba806500191a0e40a88111036078c60445dd904e20942ee880d135a20622eec80d0c22169460a881514b620422e3c3ab003a1fcc41a412d835a0304096401b8036170e00e87f3129516be41a882f0ec61fac2fd401b8c2200743ff87f70ed2210c5f983db00360f72078c1a501e116361978a588a931d7c2d7444d907221745a8844c82fb05f40df449d834a2a8a232ca91117a25da216c7e50fe2222c3b485af0d41064e19b883f0ea6222c0c983870d3e) (ReplayFast.packedGroup 6 0x147433a802f001e2054063807f101a20e4042ca5d102101fe00780a107560e74034806f0006202c40c834700fd00961a38bd30cea2bdc49c85eb08d2288418c800d148e0092026c17f009901a6034802f0182003c24583d5102a014c0da80850ebe1d84445882d106a2064045801d087d022e0078815005e03040428761105a0d54196870f035a01bc33a8383073a013c4088395027e05942758a5c809f0ebc05d80c1035a12ec3848a45009e05840b384f30291021601781ad07ba003c050802f035a0f8c03783ab10320e7417f8811000619d45108347164a2972034c069005e003c06081ad00de2054406803508ca07f43008aa704c6208a034c0690ec220b41d5839d005e003c06081ad00de19d440a880d103200d451b8713148a1f4c03d812480d300bc440880c806b20544068a691021003e007808900d2161c04288190cce000c2a083ab005e003c01a881b066e268c3af883f0ea6222c54e838714321a840a2816b05e900d601781ad02ba01a404288190cce000c1d5800f101a01bc08d848b01160f843af883f111600d425b85b30bd20ecc297865b152e1a8a045c3d505d60bfc408821b097e273c07c821b08a6273c10786750cd61a5430284390f6614dc24284e9001a2224442801f096a165c2c98278806b01bc33a802f018206b4034866b010a20643338003075604b41f080fb0ec21e3c01a86910d2a13ac2aa8557092100d6017808510320eac09680fb00d2199c001806f006a20442f88605087214dc242892c806b00bc0428819035a03041d583e10ec61bf409787610f1e1cd4387812d020201bc1a08667000615040078241009e015435084d50f3e1b5c01a4069801e01a4044c089101501a6042882310320eac01780691036016c43d89a280d300bc0d6815d010a208c40c83ab001e2034037811b09160f5433a808b0ffe1da41f082eb05fe204410d89cf14ba1804034408b810a022c40c40f98d1a01a2045c3ab0039022640688d114aa039c1528366810b003c1ea880d010a198c332808910450216017806f067e003c406808b101606b40428aef10220bfc1ea800307c21d7c337888b01f20226126844517e2022207cc33f10461844351852f026213140de408b94aa04c2042c39d074a206c045837e801f021400786990005003e0428699010a00bc181806f0cf6046c2458819075626b4411866b01f2202c28e81231036003c0d083e10ebe20fc4458bf50d421a7c118818e8247202c3358629068219d445b8bf10d2a039c48b857503e20a0a07cc9ad104619ac1d5802f060606b41f0875f107e222c20a84c50bd21c841d94085860601bc0178629010a198c32186651046048c0bb882101f21d8420a878f133a202c61785ab04a61b540738511155a05620bbc08500de19944118663082a1314567896302b315ec5f54123810a1994411833f00de18a424583d5073a0e9440d867502f61acc2d78342810b05dc001802f060601bc33d811b09160214336812302b2202c28e800f034207141f082550ebe222c350869f031f14bc3048415098a29420acc177010a19b4001833f005e0c0c4d1875f0ec6222c3948415098a1a8434f852f0c120ff425585a30cb6168411882af04d5048e0428003067e01bc314867502f60f341e580790246202c28e81c50d2a245c0ac866d08ea10542628acf0ab6258c2d086b70cb615d4006843911e6100401c84a482b3094c0738bf082470f2c33a866d02ba10542628acf12c6065409186910d2a14642aa84390eb615cc2e88374824719d448b85cd0872181457a8c35054102161818823010a0f6440d4085904605dc001806f005e19d404283cd0246202c28e8695147e14dc13241238cea1694308833f02ba06b409186c70d221a5429785190a12155c0de843902b215ec5f1800d00da00a41b24177874a206c0bb839d000601bc0bdc33f0cea0e4c1bf866d0c5205ec4058af70a3a2f4c34a885b122e10e4106845108aa2bd420a84c50b4210942ba800d01ce275a0bdc66d02ba10542628acf12c6056408b81970eb505de1d2881b073a000c042c33f00de0dfc09f806f0cea00bc18188230c22169403f880b035a048c060869509d602120b1ca211021048e18185d50c561f5c3b4888080ff19d428e8bd302c629f421c406f8c5201fc03780a180a62052037c62900fe199c40c862900fe199433183d5067e208c037880d049a26941bc8199173602841e782e916d9028612682270d6901be314807f0cca208c413830300de206c1d282f107b620443b088430cfe17541148aa680df00bc41384ed10160e0c03782f11022078c05080d1842a273a050c115153d01be017862900fe209c27683030cca014c34181230bbe25e2017c02f00a62054017866710322014017866500b900de411803710310176411803789921cca017c0c902f607b4050802f0ebe1d843a9888b105a2014405880d00de034440a402f814207b40bd802f000615040648819103600dc02e83db074e021c0bb40a183da05ec0178629019201fc00183d51032201440581d10a3a00dc0c7881110521d84416832f0cea0d5405989db0141063e0c785eb175e1ac217ac337073e2fd20f6c0c906060f6c3af888b0d4214bc0178819135a208c402800309a217a20bdc17b0ec220b40178819164607b2155c88b13e907b6314802f1032))))) (q (q (q (ReplayFast.packedGroup 6 0x41c40d4123875e0eb459b41078816041a08ec1ad017e23e41ee41078bd6038a07ccb171709038e28b889f162e035c00640c980a61cf4416888b153217ea037c56f17a9016e2838a6e8083034c45d401b808207f4402801b102a014c1ea802d00de133402d851510e2032400680e3102a0814201862d1021016e02081fd100a006c40a805307aa00b403784cd00b6038e40680df880616e4038c8eb026a2b9202dc04103fa201400d881500a60f54016806f099a081402d840310220324459898480b7006c40a882700de014c1ea8805005a13ac28b8681083e202a020c0e30036205406f8819065e0eac402806f00a60f5401680710a2a133443880c9001a084c164882501f22044020860104ce208c39f881b00b6202c3ff87690e8e1d5c1ee815f06b503e607180710036205402983d5100a00b40378515099a21c4064800d04260b2441280df10320bfc5fc40e381be2064037801b102a014c1ea8805005a01c428a84cd101a1ddc41588230cae26b406e882481bf01c4402806f0036205402983d5005a145426680c9082e2014037801b102a014c1ea802d0a2a133443880c903f103763528a8c8193103c06e40718036205402983d5100a00b42a08827019220641d5832f137a03f439e882f105a20fc44587630fd601c4144869f07ba19fc0d881a309ea141416887c28193209c00d881500de014c1ea8805005a032402384030b722bb441280df05520bc433f88110baa285a06fc805073a171a064c01b102a01bc02983d5100a00b4064880b01be100c4e340c9803620344138815100a014c1ea802d00de13340ae83d70fe219fc34085d509d60324201882b073a0e9443884a30cb6197c32886571036038c2c1800d03e207cc4be838081bb038c25140c980a60f5c3f887ff0cfe1a0427a869f089216fc3bd828b105e1d8c5488a4f0861022e2b685a9134e15f4121802b80560032037c01b102a014c1ea8805005a207c00788250116209c2f986a5106631a40458827103e003c412801b102a014c1ea8805005a1a942f9806f0e7a222c26885b508e6190431c82dd0c1221b443f85608117207c00788250036205402983d5100a00b404581fd01920b64406407180a61d843a587f700e10326064808b0036207c40a805307aa2014016854101ba047407c88188117201400d881500a60f54016881f001e209409185b509a215040458819024a2034023889d001a041c33783a0824b049400d881500a60f54402802d0a82207c0458819001e20942318947085a202c40d867f0d0213c4280844d102210c42ae85bd0caa19e43db41258036205402983d5100a00b42a0881f0116318c40c41238b6a00f42038aec823b014c32389f3001e0814216867f0d0211242e084f1086103e6029832f13e60eac00785dd085a1ffc325867f0d021a7c23d84490b7e1d42078c331103503760fe801b102a207c007882500a60f54402802d0a82118c102880b102217dc06e842d0cfe1a0422484f1086216fc34f87ff0ed21d5c1ed82df05d6206c2f5832105760e3c08e40dd903e003c41285f70036205402983d5100a00b40e8839d074a206c1a385eb064228845e98baf0caa10e411b8583081a0032045c05307560cbc4de89f30e7a20bc41f888b0ec601c614486a10d3e0b440be406f8d4a25341ad881b0166032c40581d11816276c2fc40378ade179c499401b900a0d4400d881f01ca0f5401b88190cce00b426688970af6120c5dd40698892051a01bc3510036201449380e5103d006e00d86650cce205401b8804805f02c432888dc8037006c4138003004b003c2208824803700bc40d80691032201440a8003004a01bc038880b0036000c40280711016074406e8541001e10b434084eb0a02022c4088c13042a05bc05684d1026d022e53b8b5103261d7a038c337001e1bc443781a303621f943f8883f0ea6222c3b48bf5070a1a7c4ae82c714ad01be017881b00d22064402881500061504012806f101601c400dc01b101901c619b823b1306151c41f8548805f01a440c8815004a20140458587005e000c2a0800f0de221bc0d181b10fca1fc444587690d3e1a844ae82cb072e01c43d087cb0c3a10bc29a408b900a208c037802e80ff08dc10a406f900a003c41280030de221bc0d187e5107e222c30d8c550de6131c037880d0ed60a9416c406f930617846034069801e2094001844100d2209c4028815067e000c2a083d5021e303433784c70712261c5e4880d05ca02cc06e886d079e202c09d853b10de10743f884790ed2250c0fb872d097901a640a880500d20f2c1e68079000621b4001810f098e30ca034c33f181900960128814805f2c644054025873a0e9440d8805075620641a08c0c801f003c0298069004a00bc40d894b08ba130c198873d035a06943a9888b070a0e1c50c869f0d421364078860d0e0d01a65898025804a014c007c00f1029009603f8069001e01bc017811b09160f5400188151016031c0458025102220a43b081c1105a028641a8818804b147433a85eb004a03e4006806501420c641858079038a05340b840f9869e053c57b839905c20a5c0e283d102e208dc0ce806716ce10e2050c21d00ca114c15c82c1052218140e283a90871009628e8675127200940ea8061063205c40ba814f071a03d401387de811701bc00180691016) (ReplayFast.packedGroup 6 0x9640f8025000100460608ac48003006c41380010022208401b88190c3213ac0ea4037904e006c00888210376000401b881500b60f743a68069101601bc40d405b80020e9440d805b101601be1a3848b095219bc30c890502ee2e5a02dc3a510360d1c1ce8037102a006c00880010806209c410848b0a8606d440681fd095216e433786190b0a05dc22c8260806f0004201882700222084245801b006e016c54a8761108612a430c849f09d603b406c86870af600342ea8aa080b7006c000833f006e01fc4068403104e0044410839d074a206c0b5881105ee2d3c3b0876510861b9406888250b6a01bc40584ff0d0e175404080d915c5013e2278822806f130400040118002132c201805b009e2054008881104522612008c04f102a004440c8001006e209441384cb05fe25743b0876510861b94068404f8002016c20184cb0036039c0278811130a08ac10b81fd001a047424180e31015013e073801b0002016c20188270996122c17880c9104a1f943f885b511161da43a38581009e0f741ed81fd0596051a073c00100b6100c26580e701f22044406821f1309004600084cb00fe00444068037104a098c090c82312ce05a4083c0d90af5016e265865b0ade016c41540f98002132c0738811020e202c2018827003604b43f8867f0d02175422484eb024a20ac5e5882481cf000420184cb003603243f887690e8e04b440685b901ce202c28b89c71056273432d88d881cf006c0d680bf07c60d6c17e812280230e9440d8347073a209c00084cb003600440b08811101606b403f880d05ee0f8c3b0876510861b940688825006f16d430c803700b503462ef868709d620ac32d84830af6259c4758883104503260008403104e132c3408b910cfe13ac41285d5179620aa03fc4030b72088c2c081d115c9013e34f86a30cc6199429788230952283a008c4cb073a0e9440d8a2100b6004451686570cf20702008c0f9090630fc0684001904e006c40f81ed104e207c00788250b6a006c027807f1032199c0008815018e004441a873d105e131444587eb01921a7c340867f1046185c278850108610006413881f009e006c27b880b001e20942da800103322042000c827103e013c00d807f103213dc073881b066e000440681210ebe1d8441f8753108624f41c386810cfe135c280870c824301fc40c80e710360cdc00d804f001e20944ae83dd03c21d2c49e8121031d0006413881f00fe097400040e7809e006c27b880b06820d7c52a857a80ff013c007801b00fe206c073881500a6031c008845d00d2213c19881a5036e0f6c39e86d302b1039e027801b09ee202c00788250b6a0cfc073881115a20882073c1f7009e003c41285b5149e1d7c3b0888b108619fc2ea84c501022b3c0de88230a5e1994350408180be15ec398800c80ff013c00d84f71016003c412807f102a020440680111022087c2fb899b0641004600d80110ec220b44218bf309762d4427885010ef5004600d805307ba0f6c0c981a5036e0bbc00886c28103006c063805309ee202c00788250b6a20e4369881112ee17dc0fe8a1d06420ffc5e2407f809e006c27b880b001e20942da81f300fe05fc1e5880d038a293c3b088430d0219fc27585d500be039c1b3816f029e15ea027c00f104a006c1ce83a50756206c40c81f3102a05f4406804f10160204408821f063617dc4c581368103006c0638081036e0bf41f188fb0ec2082c5f985010e75020600d83ad075e29143738011097605ec4a4404f8036031c1d683af074a003c0d6886f0a061fc43b487470e2a0f8c0b3804f010105f600d800f104a0e741d2881b075620640f98815068e16d4231880b0cde0dec08a817d102204dc2f584a7001905f600d85890a0213c40638a69036e05f20f9c34708e607cc0fbcc23101907ce2da806f101606b443787f10ed20f8c17582f7050e2042037cbd300de039c1b3857b15ee195433b87b680df16d42b8821900c601bc21c41ed90421a6c00141e38fe6213a0acc3090ea60b141c24137873a0e940ac881a826b0d0409b407f9016204419f813503c60f2c03f8364826b0cfc09a41d5875621320e8c571187d0706204849a836b274c05f8a26824b2cbc44084f50ec204943bd41b18b9a0e620d1c0bf13610666568885701ce19744d4418f8b6e006c1d584f71016199c111806f031e064c3b088430cfe17542bf805f0cba039c1b2419395820f741ed81a5036e0bbc1cb86e70f4205ec29a8914831f134c55c843907ee00ee2fa8584800320641d588270cce006c4068a4f0ebe222c34f86090ec2210c151800f007600045eb867f0d022d4441185a90baa178c278856d0cd6167402f82c282fb0eb41d7817d148905fe1a388f48247082c101812282fb228c25d885116a105ee2f185db0f0105de33b87a482d7302407680d91442003415b8b6b1459058628b80eb10d22f4c2bd8413172a2bdc33b840882bf13c423d8a2482b30d1c5108bd30871051e59c849c824b20b4092413783c60d8203fc1c500fd04d6408880b03c628845e98439139e146c0338b9f042904be2fa857c80d304bc03441318cf21982097c1ad017e29c2034c331074a014c3af87610ea6222c4168843070e1a84427867f0d02060426c80b500d102de33380b6825b1da43a38aaf148a049659c8719016a28da083c39d074a)) (q (ReplayFast.packedGroup 6 0xb1416f84090845112615582651265111e162832087730f5c34b41c183820ee4349444580f22544161863e888322d40ee840e804b19a401241f98cce07e2096c4330259006e029801a851b199c14640d3899e034a1bfc66506fd06f62d281bc874f16ec1d341418992050221fc6670bc910c633388a483830ebc0e0402d80ea00b2217c6a7074110b62a086ac884b1504295441f8a8214a220ec5410a7d10662b08820882f156c41044158abe2082209c5591041103e2b1882083bf077c41041c9839220820e5c1cb1041103629b88208817142c41044058a122082200c507104107760ee882087fb11d441043e388e620821f0c53b10410f7629c882087b7144c41043d98a3620821ebc51910410f462368820879f145c41043cd8a3a20821e5c6ab10410ee628a8820876f1a9441041d783ae20821d9c6a910410ebe2658820875b17b449943ab8bfe0b5a0e0c6570ce219cc0e04287856e0b1414343a9843e07521d3c32513bd0e962da817912650a0e14182e90b920b921d0c001103902de1da80b682f3100c26788b2819b28dc38c80cd02f10e7e10f82ba872f0adc1628b1c813b0cc40298681024a03f43f2883f0ea6222c04e438f85ce096a15fc2970bde0afa1c6c9a5078e0962137caa504de00cc36142b18b6a23aa108c21104920ac45ae429b8c120a6a0edc24903b5037e2dc883a81a7100c06f8213044a003423f80d3093d0e2e2b8800c8713100c572849909410e0e132866086ff16942ef82fb0c2222520a0c2c502810de62608a4a838330a40e043758bda2ec200cc06900310dbe35389dc86db23941ca41bb85f606ea14cc10b06ed03be01380ee80b70d3414c805a832b002c14985eb03290d9623f82b70cc10d4622c84388687239403c892107d50cf6574810f16e50c8626084aa863702fc5824319817e20d208cc119096109062c3824081f3161c07c430f8b0e24fa049c587012507560ea882283b7076c41140b7816e208a185c587088d022e045882286132764411430796ca208a182c60f10450c0e5ba88228603231c41142ff8602208a121c24310450bf65c7882285ef24b441142f59406208a179c58716290bc639c882285df28f441142e98dfe208a172c90110450b865aa882285bf2d7c41142dd92c2208a16ccacf10450b5e542882285a32a9c41142cd9566208a165c54510450b262c3883c858f259c411425184a2208a12ac25510450926124882284a7094c41142c5882a208a161c62110450ae630f8822856f19ac41142b18b62208a157c5b310450aae2d588228553161c42c42598b0e096212dc58704b50a6e2d08822850f167c41142838b36208a13dc599104509d62c3862484d7165441142678ae6208a132c56d1045098e2c3862684c316a4411424d8bce18e2122c2290ade236a04fc09f07de0c8c472424185d2189a11fc047021e08544718c36847b19d43ea8713186d00160028352805319744858029187508de1e083470725089e23383050c6108863378a0a8437084c4734215899227e2107c19906a508361f783f50652239207cc47700ea16ec31f8b7f01f1082e0fe80fc80e3100c2678070840716d449941fb85f61df20fcc3bb055500ee1a08bf1116e0f144b9803b170507ce27d870283db19ec34541eb85620b5c15041e987ea0fbc1e489fa83c317f455041a3835e068a093c5b5053502d605a812683b7011c2d9827a83ab15b44cb406f96a201bc15e877a83a316e43984141890e0424258409f87ea0fb40ec88e480330e1c1c2814102862902002c17700320e141c3869f0b8a07ac04f8004813b05dc00c83b5127a2fd41c2869f013a07a43f041c585f628320dec6130472163a0ddc20504d506de2da897a8127024c03a847717390666417819881db03b420241b187ee2b2a0d6c30505e6228a0d2c5df0d0d06663f589d283271dbc3c4418f8cee19820c0c205065e08ec395835282ff0ee41c381810d4105f6472885a82f70a741c94177876e0e14166869e82e7029c054803682d7210441f86110b4a08ec4334169865e27ca0b0c5b5035100b60ed8c370059056632e834b12ca00320a3c5ef04e904de1a58a2e825f0c3c41a412d881204ba092c68102472144427411d88b2181a081c173011e05ba07cc4771321039e20c864081c7059c225868481bb0cbc198881681a313ec0b240c98bfa2042037c50100dd01fe2e88af480df178c3434069867a23b202dc24503f500ee33b81b0806f19dc5df403581aa104a00dc3311616213a007c00f019a0046105835a801f1af43cd820306a5000e1ff803a8003000c201801110320eac00d8001001e143461485150a4628fc2b7806d1762202449981fd101a0f742da85ab0ec620944118729020500961b6836f047e08f44dd4011800600041ea877f00222044300800f0a3e30a448c856f117e24cc2da86b28023006c00080030efe20840dd848b0cf60a8c0088815001e14346148c31147e02fc5d8803480230004001848b067e003c28f8c29123212a433787a4801f1864001c001103e003c4128037103e003c41285b5000217cc008880b004a000c0298665102a208c040841501aa2ab2012c5f30d4a20cc28e806312320372008c81f001e20942da80010be6006c0128821000612e432180530cca004440a88230a5e020420a8ba0806f206433384410005) (q (ReplayFast.packedGroup 6 0x19a42ef82fb06fe18ac1dd83bd0f9a1f5c41f86eb17fe09ba152c39d07d90a7e1f1826108450a360ee83b307dd0a06298869c82870b4c1674069870e01a40a140f9842603e2125c011103105ee33b834d02f5091e2978456847f27ec4ef4189834e0ef40c44235916a077409e421d89fe1c0a10dc0bd14c907061d981c081230adc048420b875e0b220c4c101051a14cc0c441f7832e10020f2c2650b02160c1308606831f10bc0f2418d8676300a0c5c04d070505161e583ef028a0fb20acc8b5081105160e58950812311fc26080908247100c23f8619093e13ac0598124822f094c5408261050d044615784bc81f315c423a40f38cde03ca048c2c51496024443b40f384ce063a04bc5a5096502460cd841c811f08d4481408d8476126203dc60b15c10116286895a8033203444988d1054a30fc1b3401183ee203411f82fd022e0e8403d80110b6e006440f8403043627fc022847700971304215402f8796112c1f94011901a08fc17e8117074201ec00c881f048e092c402802f104e012c00883eb088608fc406807b07420bf408b8019103e023432e84ca811b0874236808f1765012e1258247003200bc4138275103e20140088b590032207c123808d0096196c2418481001a2fec51f888c811b0d1c33a839507d608dc0c58af5054e001c221404b8032207c123824b053e19bc1f5808d0b72012a046c04d0d2a1f74614404b809a0564330837b0af20634048827e805f00bc1e0821a805f2054402881b005e202c05f8123104a207c33f8b910baa204410f85b9165500be40f89cd102a0cc42dc8b8d080600342418111094201e4275820b1769006640a824b100a0064413802f104a012c22583eb028a0e741e0881b06620ddc14088108097209c40a84b9085a311c469880a805f00644138805102a00bc1e5804b07920f0440d8b8903fa0c4a025c019104e00bc1e584f9100a12e440a80c704961a045c587f10fd607f422187150f22012c5ac880a809713e425c80c7091605740d780f3007e012a017c08d07d900662458019085e234c079842f0b76092c07c830b07e6025c03c818d0be60f845fd834b005d03e6217808d81f227fa00cc48b048e092c046881b07820d1c33a8b5900320fac1a18237011e0e7c150821f17650e7e1e083470cea10d421b885b083e1a52046c08d073a086e5c6844282071d1c4a5408d811a201200cc3b30032113c1f9408d902a170c412407b8742203403d8c1f0b72134203dc4cd101900660ef83b307e5004640a83c1103627fc1ce8827104a29cc3ff87470eae00444088331070e04fc00c8b6f1015006629181d3172500461e0881b066227fc03d839d09160e1c09f8011101630c40e981710206023410d89cc80230cc405f801100310a061e0881b073a0f2c4128a730ffe1fdc3ab8843070a19fc14085d5073d0dde4898b9084e718fc32085c90481045e1d0880d13f60f24188811711c20ddc1398bb6822f045c4fd42fd87420bf440644d1879227fc4fd89e4899b197406f8ae8847f203411f83a0805f01cc0c5802e8997180461e429987920a62263c047116a04ea262c3cb1049130e020881e897f140c5f942dd95d20b721c4c5b9071101be4618148801f210c007806e897b2a04124828689770c8420a44b1916a288a0aac155072112b638c86c289570c941f544a5899e20aa06fc22501bd06de35381b6871f24441c7449d808e133c09e41eb872a0fb41c8867703d5054e1a7836d02a601e224cc053139111d62dc88ea88db19bc4ff8a09175511961e58ad6805b0854087802d11b9003e05d800e87c315fc31d82e713d90c9e0e583e1083103e619380f883d301ec012414593fe077c0f44143828605144184455856e0b14502445385aa104a225c1cb03be01e21f8c1d707e1111e0fe81b4888b011413c4091812201e20e4c1c904ab22d40878c2f058a12b412a844a8813043c0ee813b067a0f7602189ff1819072613088b507c60b7c15b82c5084630bc170842907fe094421c86af140a07241ee440189ce1072190c3cb03be072c22242c98902100441542b988fe0adc162832104c2102212cc33f13d5093615c824c83db077c19483f083470adc23f844681bb15f42bf83f703fa310c24b404d8742246412c846508a6297c22a81fd0cea19541dc82c908da037402688031002031c403404d8cca206c40f8805101612e427d894d035e068c0e68745006600c43a586fb0fee1b3c0318a4d025203444128a19009903761dc81fd0cea193432c8ba503da0684239847501f60f9c06e83570e7a20fc40d849180a2206223ac81b103e201419884b910f111ce3e4881e88db0b2412c846508aa07f433a846d10362064028874b105a2532236c25908ca097422a864d0cb2043c23642c985922052236c37d06f60f1e1e381f084b3297c16b891883e307c412c4469800e002c1174465923220342dc8a5f0caa264a231c9ff06f50ee61d983b888bb077c4ff42c988ba168c22a8229044607f433a881b0af6203440882ab0b6a209417d846305922062231c337076a229a164c2c9124d117652f8a7e88ab19cc32a8a3f0a962462229c671082f30a430c43dd87ba105a1a4c4e3069111463c78ac2889f072c03c444d87fa077c20c4423858a0b5421140b9844602e2225c4c907c201e435783fd085110261f183af081a) (ReplayFast.packedGroup 6 0x440e85a308e62054402804f10362cd416a83cb07c60c9c0388951078600ba038c2d507960f8c193836f12a2202c32085030baa0d943428851181d013e402894b105e1fac5f382d507960f8c19389510c8217546168685081a13ac209404b8d12209a024c65d0fea2ba2010c80509720c6a00fc0010b462074107804f0b4a209420189570122007c4138c29031d007e201804b0c32045c201825d0126007c02484cf074a0cac61680710415007e201801f00420c7c5728071075d024e08b840312ae01d40498263076e0ca41b28071902a100c4ab820500e230b421c82030a42107440581b5100904865cc880a8123013c2d185a5104a083c0488117960e30fc28440918806255c237843907c60244413807106ca0c7c10181fd045605e408b880480e32054240825d040a045c402841d00e20cd40d184a4822f20542408403036a202c28784a1016627341ad8571105e24cc3f58874812314340c7404f800220742d1804f075e082c04883e307a20ff4412843904ce0b1c224812101920eb40fe8815104e0a3c181817d1035024602782b90122045c02783af0b46097420182c708920484064842b08d200840068049059a01d44944091809e0ebc40c82b9104a11240908090822f013c15c83051032013c412844901ca082c048ca3f102a0324413832f073d013e04885a3065a013c08b41a3845e137c0fa866082330e6c40d404f899e0b140d1804f05de14f416186af0351045e196820f0b4609740488481058a13040d1804f05de0a1c29e82c300f211dc2148039022e002c16c8256822f0b1408c811700190cb610785a30806142a181c265065a0c0c1f08ac886070e7c40a40ef83ea2734054835d01dd083e181864f0b46169441289330be630b4413820b0c9e23ac0fe865109822eec415850f101619bc40c820f07050ba615b82e8865311dc19441c987c60fcc1e582c505aa0724214840f009211543c945118a22202a098c34702611456287880a8537194432d829a87b70f6c4b54313880e0c4a289c2ab056e142e1628282876f0f2c1d0437986f20edc20283e30771114e16a840e8773103422940bf818202fc409437987420edc1bc85f9077210e2007c82d001d0dbe1e5836e873f08141cf40eb81d6202a284c47f09822eea1eec40304160782016c3dd005902ee39e87e50175141e11d81bb0e4e20b44fe429584ea0a5207ec20501f9060e3f287f1107e1d1c0c144f78776060a1e7c3cf10150a3e198839e849f093c1478a308813075c405420d879608340a240e58806133c07288f1081113d660c8afe843f0d942a840cd862e087a05dc0bb057a2aac59780cd0ef511b60ee846c8157099402687af124e0964055857a89db0f2c1e441e1842e07821f8c2d5064d0dbe4a883f0818f031c281849710e61632106c8e503be0832195c365063e15f45718027116509f63a58bf484e70dbc13e41a78d7a069c361402f879609cc01742958aee0a542e942db8ce213b2151c3f5142a0b6c19542918522204210fc21f102106fe15181be854f0a9c40841e585460792279cbb310210afe15f881081c303844084195832a2042234c2a308d10ea61d4881085ff0bfc408403b854600ea276cb77102108f611e8810805300a4408411d854604720b9c173102113a61518b56828f051c4084037806e204203fc2a300fd139e2c8881089c7218c40844d991fa204226bc9a9102113561518b8289a30a8c3c144cd85461c6a265c2a315e912f65818810896722a440844a78e22204224fc7c7102112664d9881088db1f54408446793d22042232c713102101860308810856b0ad4408428f851e2042159c2b310210c361868810852f0a5c4084295852a2042227c2a30c0d110e2f7881080cb019440842938526204218bc317102108be151822e80d70a8c035432b85460caa150c2a30541019e03388108883180c40842bb85762042160c2c1102108ae1158810863b0c7440841e9873a07a44724291809a22fa100c2911021021e233862f010e153a0c1c32f030608041a944358276029409e420988ca20420c1c32f06a620d41048182885f0f8c2da8640883b196c19a817883c30784408440981ca15ec4e1418d8baa1804204862a830706340c14127824e2042204c2fb10210ba616282e8853720fc4458bf50d3e08c414d44018196278a1f6c9ff07d90fce1f1826106410fbe2ea85df0b0608a6114881087c308b4155883a878b23344084245848a20421b2c5f710210c0e32686530c9e0d9210fc5b9043e2dea0dec6111082222c34e811f8b4a184423384610a66162c2b3811f0e2e06f20a0c66f042a043c0a0803d060600320aac3c502a90f5e1e484db083106a60d4807886530ca431e43c987c611021bcc67117a10bde07d82f6809f2a0432d84c106f2013c5d343bd880a0f5c21c420f865e083a1ddc23b14d90e7e2ef8ada842f085c40843519776246c24083508727233c4608c4f06cf15ec1b343858bbe1b2c4de4383820e20521bfc85710210dbe488825a86870cdc1da8384811f15a4047431f943a2042189cc3b10210c2e53a88108507099414142fd89f219f2119c667077a2a2c1198b4285a70c7c40842cf8a3e0dba164c1b9047619a41b88c0706720eec1de8a8b16962d22153c65f0cae12142438393145a003414b84a7087109be30885a50476)))) (q (q (ReplayFast.packedGroup 6 0x242a011c11709d617540118075101a08340aa8379104e024440c415584c2008c13282ee80470e840aa881908b2172421c84df09d6083440d85d506f2209c34287e5107e0cdc01183b517ea20344c18a6c82ab045c1d040238b9210e4319863706f2088c13b82e704fe18d413183a10642084413d826b0412079455e8023001902b620483f480eb16ec1f183cb115d01ce03a807307a602b203bc43700ee0a840aa400b8016206a0f9c15112e907b60ce83f483d701840b841e98a5e0bda0ebc17105660e420e9c0e9183101ee029835b06aa28dc323877b165e01ec30587e504be1ee20e8c5151195073e149816702a20e620e5c0fb0e9d00de0a78036827b00f406d813c83870ff404c41bf876a0dda0aec15d083d06f60ae842481ef057407b416d82da202a0b8c171101506ae1e6880a83530f6440541a38816202a0d0c1c310150186030880a80cb019440540db81b6202a074c0e91015067e0e9880a833b073c40540cf819e202a06bc0d71015035606a880a80cf019c405419b8a42202a0cac525101505460a8880a829b0534405414f829e202a0c7c6650379047e332811e80f7175c03d4189879612ea086c4fb0219060e16f8512811f199404740978cca025a0bec2ab04a905d625c81f282df085c1274167869a06520b0c26507c103ce1a380f282af0984126414b8ade0eb2096c671025904562028114810b01340424145844a074209bc66f026d04b62f687dc8227169440c881f102a032c089412780a6060a071c50501c504561d9820682270cbc10282fb1619001644587530662014c002884e821b03040d7816681df0edc45a83e303ba0f5a073c1f50916130c07740e1808e13245bd89fb038e0f7a057c20b075e100c2da8957087204b432d83da815b0f2c0f640a58142205204acbd31015024e1498398805b05d4405401f919e2cca00ac0e111820f140064003800600b400a825d0595002e5fa87bd1645000e016801504ca168c12e800b185e132416282ef05be0b9c322800308721214525810d0d5e058403c400b802a18a42d387bf005a007c40f8001103a168c402826504ba0adc16282e1060e0c24005800903ce209c0e48b4700de20540408bad0b0101be59a88048093177c5ee40359292213a016c5a3002a00b2017c16f101500b63378265058a0bbc121802d001a2ba42438ba10cc20d242e787b705d100b613282ef058a101c14182e50b0218d421340158002169440e801f0b46207c412802d036e209c049802f002a17541b28c2d006a15ec00f881f0b4a2094000881d036e209c17e87e5107e1ebc0ab8818806b0d1417e87e5107e0974266881b00a2206408a81370f5e0f1c1be40158b4a2094000881d005a168c00f8093005e005440f81b7104e020402f8049068a1994460880500de0d84052837b006a2062037c4b900be06dc413839d06c20ab425f87ab0fee07cc34f845f10f900d625c809b09f21a043f287f1107e1b44028881b00de202c01a80fb059101be27c86810fde1ec43f287f103121c54368883f097206bc0608af909de02f40d580d10ee2012e0378a8a80930d1427c895107d20f944608361100a0ab405280a7097206bc272819e802b00b42d18081068a017c2d28825000220740db8827003e024c017881f0cca012400a804b12a20c544b6809503862df41af880b103207ac1dd84bf04fa206a025c1a109f2190431d860908be230440284b90aa61ea444582a50d3d00560248081000e017c00a880b055a049c27481f7015e052c05684af096a25440734015836e209c33289d30fca1fc43f587ef107e222c36887150f221ec40258951022600544608819100a12e44ce80c1035e014443082850c92034440d852f03d2217a025c63b0c1226bc34f402f903e051401783e30796202c0be83cb010210bc024800701aa2544169814b09d100be40f814507c60f2c0db882704ba0574281818f010210bc50f857f0afa01241798639068a254418a82d300c607c41fb852d0b9e0f2420784150096201425b819b033a206c0608497070200bc3c6418f87c605f6616817985aa103420c414587c60f2c0db8827034207740e5844b03ae20144a8880b018210bc31f85030baa179c187824105ce243c34288190fca1fc441f871500a2059440d813f0721024e2d28825000220740db88270b46194c326809307960f8c337881905aa0c9c4a8842f0c7e17542f38c2d061e0904206841309d613841cd80919036024434241178796005422e8144812719bc2d288250002207401681b7104e168c327837f003e207c40c81170baa179c61682fd0fca20fc049857b02af22dc028881a8127002c049881b02ae134208bc64f00c60dfc3268653036e209c47780810126206c0df804b08720ca42e88399014e0d82049c7db01231f9441f8050809706fc21c8bd902a5012623b8526805b16944128001103a168c016804a805f20fc248402d805a20542d28825000220742d1802f0122046c00f881f0cca13e434087e50fe219bc024402d902a007c2d28825103e000440e86650b46012c017811b012213e4016881b0d021f943f88615009320fc3a384f7103100b627c86650d021f943f884c9107e1d1c248802d067a01240e7836510160814200409187960f8c0ee88b50792106426d804f940e0c9c4a8402f902a007c2d28825103e) (q (ReplayFast.packedGroup 6 0x1d0c366873d11161d4c198880500a6207c33f817f057a2aac59781770baa1dec0d688a305a215ac01981fd03de09a208ac4070456160207bc815100a000407acb35103d03ce002866f04ca04c407980c905ae10e203fc3c104ca19bc33082ab046e0bbc617807f054d039e2ea885281bf043c18040cf85560994533823d05ca0b4418982dd042e00ac0308043019e04ca00fc3ab0cde00041328a6700ae0214189801f15d2062a04fc66f069611a40c582d1091228fa04ec46b03260fea04ac2c1004e053c07a400f868e0f0404a4005801e0e84002808b8766013408a8a3f0d21002642581f6800b00140048629059500261d08005001e0024412402f82a2135445b400590320014138881b04ba0224000881f104e140c0cf85d50d0a1f9433381e8800b209c04f8004805300b405c80db0526085c15d4005902a001440c880d065e037c1cf80c901cd001640a8819101a0cbc000881f09a600a440d83b501be0e7c05d89f3013a20fc3a980050a0224f4417870d11bd00a640a8819101a0cbc1d08001103e003c33c80df073e27cc0458409034609340a8802f00c200a41b640df904a0e840078008813f03dc0d583a1104e003c0a281dd01be027a0a2c819102a000440f8805028a177c0d8c67f10a216320a2c0c9075103de4138819102a0cbc33383a10002207c00780f7019a20144f981a30362206c4a581e90e7903de21b8433035618a440a8001103e209c1d08819001e177c227867f028a1fc43a3858d100a077404f88b5008e03dc11a41b1903220541978001103e27cc03c83a883570e844128325001e13141f1842f00ea069e1dc8c2c81bf000413280df116a011c25880f7886a03da088c3b3009a06ac34940fd868a035426b400985560b8400481c881730c744728064816f0f2c1f182d306ca190204fc409116a011c21a813d001a084c0ed409184ca0b5417a408b834601e200fc4dd02b9003e1d0800f003e07540db82ca803f206440a82650556007c40d83b5056e0b14178401f801e0e840db82cb001e099406f82b7022202440eb800c801f0e8404f800f104e0584564808b003e2012045c2ab0002207c13282e1011608643f485d50b0202cc0d8409f801e203440c8815065e000440f882709f203f4413800f1032000440f84f9013a206c0b4826505560b841778c2f042e073c128821f0c45003e000881f104e13e4132825d055e003c111819f0112160405c85d507ee201434284b901821fac3c88bde801f209c40a82af0002207c27c881904ca05a40d3800f166a1a043a588050fca0adc0ce80b7013e206a0d3c819102a209c000881f02d213e41d485d506ca19f421687eb034e1e44402847309722f7c1fb82fe83cb0ffc2c241d7869e062a0eac2af034323d446886bf068a123400640b9916202e412481610019067e11181d4813f0abc0cf842d013d067e255839d11ca0a24118885481cf0ea4045407982a207940cf81a111ca01e2061c265055607aa045c2b704ca0aac162830905a1000604580010806133c15583ab0296011421c408b849e0c1400040178aa211a4045400183ae19bc07381d703e6209c4028001002d02d6057882480030da4125820500060004029866f04ca11242ea867f0fca1fc43f6888b0e8e1bac372898906a602d41ad881b0666030c1198c2d104a06ec38e86e2802f075c0f98805104e005c224820b0191005e1b4824b0006014c33782650892175406483650466209440d867f0fca1fc43f6888b0e8e1b9450c8017129a02d411384ac81cf100c22482c7147e12044b480e7031509562c18443087107b60f682ba849f209c0f982c703fa20644de882f0fd621d4224424d82a205c20f9c1f3102a09341558b06849b30fc4934233890204c20f9c81503e6039440241f791820d9a0f9c11b03af122c0fb850882cf076446e40398cea08cc0e78975068e0f040f9814f029a05540b1800d093201840cf8039087101960eb8498805b00b4017806700ca053c0a8843902ce003201bc0370019015e1d982db077a015a119c67508c9059e33b816681d30dc41b5833b0465035e06b80e88483073c23386790cee019c21c4137826e2e841ce8a9880f301e4100c201072108464f187f3087d02661d9809903ba0842117c03f001908965f18bbd02f500ee1d9822500760a32112c3b303ba0a8c14641eb85de07ac36e8286842328042634209901a20140ce8208815b0f2c19280ac80d30cdc1da834300d210fa0f4c2c5111620fc1da8431127a0a6c0f440698b8a01a20fbc81f095213041cb40e981d200320f6c31d09320c340a6815303ee05b20d3c31703d9021e5218087034e15320cdc19b0871009619b83b10049083e40a824b08e626e2104cb010939081e49a8272806f0d3c01b40db81b60d8a0fbc065001907d603087a283af05340eb41eb8b96172417741cf869a073a0f2c15103d605c447282b50721077e1c7863a82b719cc347403b8cea1e6401d8c4a82670674016813302da14440ad41798336019c016415586da053403c4117861606840cf849907d902660ef8b10807300e423880988123121c06f800c80eb008c1d04071906a303c125402386f2209c1e585d509d60f8c0118815185a16d405784db09be1384077881f08e6214c40d82d502f21134193844b11ca254431f82e300e20e6c406865d01be) (ReplayFast.packedGroup 6 0x18443f882810e8e01ea004c4030b6a111c18f40078002001427f8007102a200c4028819103e06bc4df80a5065e12e406388d713a211f423d8745105e04bc3a580130d9e1fac080810d01c605941fd807d0eda1dbc37680250291001e0028509016620544e987f10e8e0282002c007001200140038827102a000445a80170036305c41284c509da03bc1f185b5009d006e2048062802f000445a8409019a012440688250b4a005c08b813d15d2006c4ff83e500c2010c0e1401b800203341f582eb061a12645908299021617540f8813b06f628d421088ee802f00042048819005a0dcc40d839d002e06a40d184390192127c33b817b052e12f406d81ec802f00a403c80c8800f001400b801b104e201404488190066001c412826f0001001e00280170002006c40c8033041a206c19b85b5011210240398051076a1d2c3748387027e00e40d480750102001c06a805c80730f8c1db84528067022400d8819026a012440d8825005b2afc0004017800200144138805005a005c01c8409076e0f8c2298075006310bc1f88950802f2054406824b006220942ef80170362207a00bc3cf002e03e406b4031815a2032016c815100a00c4024881f08e620940198067005a206c035c001109e20bc3f5833100a62b6405d84f10a021d4c445817f07f22cbc450402d878200b2033c8151032000411d832f0b4a10241b98abf073a206c1f582eb093202e4506814d0352068c0fe839108720acc15f403380020124412880d0496004401986111036078c21f40498b6a02da018c403075e0f3c1ee84a303a6126a002c005001200140ce8827102a00c403280491032019c0ce8063901a011c2dc84c9086a2fec07040498002046c40f804900720822018c815104e0014066803100c6203440f881900cf000427c823b0236049c34040658cde043c10a84c900860cf42314063800a045c216819d05a60fac0fa89fe80630674018405d80d605b2024c5b50091016e2dc823e8093100c2678b011132255c1a840318806133c580841d177605e40e88483097a0952002c0050092006c413808910320174402803110361f6c3f2883f0002006c40c8051011100c600d881901120d0445b82190af60ab40a78001013619a411d84b9090e02c407d805b018a00c409587490df61924228405b800219a411d84b909f2019433e805b0f1a018c3cb4065800219a411d87e50fe2018e41f86d1037203a202dc0010cd208ec25c84f90bc6016c4ac837080b7192419c805b091d017607e805d104a000409a805f957e206a02ec3650b6a017c1d1800c80b71b141fd4049800a209c0378814807f13345fd800102a2133421b85b9009201dc00689fb007e09e412d84cb17d101260a88679086e16e42b8805b069a0554191844509960e62019c5b9062e24bc0158241028e10e433c815100660f0c1004033800216e412d844504f2054c1174005800a207a017c341086e19e4017402b925e16e422081e4800b00140758508800b00144138815002200ac2b88033040a012440d83c1001e18640bd819a8093253441787eb051e19fc41285d5040500e660b8824806b0f040b14005904e00040028805102a20644068003047600ac0f3803313fa08140c0873d0e860bb417c883f0d9a02341368031137500ce2b88403042e07842c184810a2a175403c84a1103602cc01a402b81ae142200fc56f0871001641380050b72100c40a801f0056255c412402b81f2097412580d7003e005c2b784eb08ea07f41c2401f81f2035c090801788060e24250848317f5001607c85b9125e138c0a384390a2a035c1c44001800a005c05583a1002e00141558001003e18a416a80c305b2020200fc01702c200141558001002209740e488248003209c00b800500360584000881f13a61f943f58c2f11161e4402e82c504a62014006899d0c8604da00dc7af124e03542bd4017874200cc00f80050022005c00d8379104a0bec40a8001103e00e440d802b0baa28fc26980a300922012015c0050022097400f8017013e0aac13282d10afa00ac16282428067006c00b81110741006e1d0801b002e06dc0194039809a0d1c03f40338556000440f88050972205423982650066030c06e4033802e013427580c30d29007e00b801f00ae0e8200fc3a1002e00cc002801f019e0012019c017000a007c000881f100a12e440a800508e6005c04284eb14ce00e4078826505560b442be81fd07ee284c1ab402d8812003c0b180c9087206a4033817100ca025401640178066005a024c17d000900ce1d0801b800a037c0a04017904e2054002801104ba000440f8805003601241028977105e1fac01988c90baa177c1628017104900ce40a80490002001400882050cb200ca024c65701e6206c40a800108e6213c39e888b01ee0aac02980908037209c40a80050022000440282ab103e099400d820512ee20bc3f5804915d2101c43a857c8093209c40a801b100a000440f8005002208144bb87450f2a03dc23982ab0cde099433084790092140c24a83f7053e15f40c1842307a2113a024c815000200140088205006703dc23983a100920aac002866f04ca209426283e300c6055c21c81a30692062200dc0f7102a0014000847307420aac3378265016e209408a8ae90cc211e403f881b003620540028011000211cc427882f0fd6))) (q (ReplayFast.packedGroup 6 0x6740ec881b11ba032c32f89e30032091c39e400b800e006c0064009800e005400240078002206440a80070c220024001880d0b4a08ec17d81bb0e4a1ca442084570fa2047c3174003902a000400680470b72097400386111032000c40f8005009a1324070806303fa2fec0ce8c37038e0424065831100b604e410882070552029c05481188013000440a80071032000c40f832f001a00140268a67019a02144068abf103600b406584c9004a1cf44dc81fd001605741ff845b0b0613cc32d865d063a1264004819706d9002e000832f09ba138426d8009080e242c1ca839d06e500260008585146a160c20d85650395001e00088190006207c0068005104a004c35385f3101a005c625823b0015000e000800d000a100c06984cf083a00244068045104a000c51f85830a0e08ac10b8006803700141488a6700ca043c33783e70cba0c4c574401989920882009c0131049005e02686930d22144451f4013800216d400285f30d4e011c19281df074d0036006808b0009003e0e08004801b0034402800f18461ebc467822d0af600041c68492801f000400281b7104a1844007881f0972206400981af09f6030400c8017101a169400e82fb0df21c943d487cd017a04a40ff84ef09fa18ac07f85d9106100660008005036e209401184e700be2032009c001036e20940448abf10360d0409a802f147e30ac6128bdb04ea04b414e82ad11fd003e0078819124e233c61f400f800200140db882500322afc40d80050c3214246148225187d0036009801b06d2201440a8011103e11cc0068027104a003c00084fb035e12e40c784610df21e343d48aa90042290c3b681850dde0412007c4fb097205d446b87aa801b000425c8815002200140268027104a18442d2800d040a0bec007869509d607343dd87270f561f3c04781bb03f618bc11c818f023e1e34043400f800200442d28815147e063400787d70206206a006c001000a009c0268a67010a14440ca8c25003e0c4c0148ae9001a05bc14a40298cde01343e2401b802600a440288151032207c23984b9003600aa00ec0010b4a06bc420818f03f2023c2a98add0435006e00084fb035e12e419786111646235c0c889d5025e1d143d587f708f6040436781b3087e006c00e402b8002205440c832f08e600ac40685a5157e08ec40d802d040a0712016c005009a299c04281cf184a15bc189803680570004002881f10322054402802b005a28fc01f881b0b1a1fcc5c3402d8b72097440a8473103e013434a84eb184a15bc4aa857f07ee07f424b8873041d00ae2dc800509b202140158511003d00a64128027836e0012009c00500260056201804d08fe1864284866f0a1a147c00f84390cc201b40138ae88027000400480130806001430c8509104a00542d18c29102a2064406806d157e141c40d81730979005630c851f0a1a052c21c4009880600142da8008802700141ba84168013013435385f3059e15f40ad801e800b209c0048005002a00b40094007808213d2002c0070012001440a8029103e140c34087f10e8e032c2818071024a05a440d846d103100a6000840301a6082c057841d101a209460b83dd0192010418984f4801300240098029005b000460b880d049609c40df881a805308a43d788190046203401684e710350096000884102d6115c2088096804708a43d780178b720682009c007104a13142da83e305aa0c9c4a886410046069a004c0010012001c00283d50cca005c0128805102a207c05f86810fca1fc4420888b0e8e00741fc80130632061c2d2806b13e60a2c323875902860efa012c009000e00144028825102a131440f80bf00920f8c038882f0fd623242ea8030802f00240028503103d00260008007075e082c201847f0c3214241ed84eb002e03b406c838b0012203405a86110b4a0fbc01281a505f62b7a012c2450871005e28480b30c3213ac00b88150d0204943f88747106a303c21c881b006a206200bc61909d6142405986810fe21d1c009c0110149001e4138007072600140038017103e13fc26488150196009440680131032019430a866f021e076440d88dd0cba2ba4203803d0272009c07385828027000408d8012804b00140038017103e2054065825d0b72038412581fd065e06641ac40178992046c06980e508fe203440a8953002e0194337810f15d2059a00bc0011032004e11d812713a5001e4138005000e004c00b8805067e129c1b4824b103e000406084b909fe305c4e984bf0fe21fac3d587150f220874086849714c20154041809c802f100c23f86190a12130407680d90716096426f81bd187e11640838aa08027004c00b88051032203440f8001000a030425c81af09fe12fc3408af902be1f9c3a586fb0fe2192423e853300a2016438a89830037012c06840178026001c00285b904e2201440c881f103612e44378abb097e1f943f883f70f561fdc3a98715096605d4086843d00aa01a2009c001000e0014201847f0c32142426080ed01b20e2c0048819101a30fc564857b05622a844128459037a10dc27084df023a2afc049881a8013088c23a4007800e205407a8804800f001c1b48005102a20141258009040a06d2004c0050a1202cc003881506d2092c00188050982186400488250246206c1a383c1142206f421d800109fe2fcc3fb805313a6) (q (ReplayFast.packedGroup 1 0x340038159000200140038379104a003c08880570006044c4064007801a0e4c0038011004e209440a800d0012207c00582050002019430a810f0cde) (ReplayFast.packedGroup 0 0x1d08005001a001c1bc8057000202640ac803a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h50 h58 h60 h61 h63 h64 h92 h94 h100 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u107 := (R (R (R Z4144 u43 43) u60 60) u124 124)
  have u114 := (R (R (R Z4155 u50 50) u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3939,(R u1 Z5 1),(R u1 Z5 1)⟩,Z866,(R u100 Z1751 100),(R u114 Z2797 114)⟩,⟨(R u7 Z337 7),Z1023,(R u121 Z2096 121),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨Z499,Z1199,Z2346,Z3437⟩,⟨(R u7 Z720 7),Z1393,(R (R u114 Z2591 114) u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4150 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,(R u100 Z1860 100),Z2839⟩,⟨(R u1 Z398 1),(R Z1072 u69 69),(R Z2168 u122 122),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨Z553,Z1224,Z2373,Z3503⟩,⟨Z758,Z1555,Z2646,Z3754⟩⟩,⟨⟨Z184,(R Z940 u3 3),(R u37 Z1908 37),Z2911⟩,⟨Z453,(R Z1128 u94 94),(R u107 (R u100 Z2251 100) 107),Z3324⟩,⟨Z602,(R u121 Z1268 121),Z2435,Z3566⟩,⟨Z785,Z1580,(R u37 Z2706 37),Z3801⟩⟩,⟨⟨Z287,Z973,Z2025,(R (R u121 Z2945 121) u122 122)⟩,⟨Z480,(R u71 Z1169 71),(R u101 Z2311 101),Z3385⟩,⟨(R Z673 u30 30),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2486,Z3615⟩,⟨Z807,(R (R Z1631 u28 28) u64 64),Z2769,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,(R u114 Z1755 114),Z2806⟩,⟨(R u7 Z344 7),(R Z1044 u5 5),(R u121 Z2109 121),Z3186⟩,⟨(R u107 Z523 107),Z1205,Z2358,Z3445⟩,⟨Z728,(R (R Z1471 u30 30) u61 61),Z2607,Z3691⟩⟩,⟨⟨(R u65 Z70 65),(R u114 Z908 114),(R u100 Z1869 100),Z2859⟩,⟨(R u65 Z421 65),(R Z1098 u30 30),(R u107 Z2214 107),Z3306⟩,⟨(R Z569 u28 28),Z1228,Z2377,Z3510⟩,⟨Z768,Z1559,(R u114 Z2674 114),Z3758⟩⟩,⟨⟨(R Z188 u67 67),Z947,(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨Z457,(R u7 Z1137 7),(R u107 (R u100 Z2258 100) 107),Z3332⟩,⟨(R Z625 u5 5),(R u121 Z1276 121),Z2442,Z3572⟩,⟨Z791,Z1585,(R u101 Z2729 101),Z3823⟩⟩,⟨⟨(R Z295 u69 69),(R Z991 u28 28),(R (R Z2033 u36 36) u39 39),(R u57 Z3014 57)⟩,⟨Z484,(R u71 Z1175 71),Z2325,Z3392⟩,⟨Z682,Z1341,(R u57 Z2503 57),Z3619⟩,⟨(R u1 Z814 1),Z1652,Z2781,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4014 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,Z892,Z1765,(R u63 Z2811 63)⟩,⟨(R u71 Z365 71),Z1051,(R Z2140 u58 58),(R (R Z3206 u94 94) u122 122)⟩,⟨Z531,Z1213,Z2365,Z3454⟩,⟨(R u71 Z740 71),(R Z1494 u94 94),Z2620,Z3710⟩⟩,⟨⟨Z155,Z917,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2885 u64 64)⟩,⟨Z436,Z1103,(R u107 Z2220 107),(R (R Z3313 u124 124) u127 127)⟩,⟨Z579,(R u57 Z1242 57),(R u63 Z2385 63),Z3521⟩,⟨Z772,Z1564,Z2680,Z3762⟩⟩,⟨⟨Z262,Z956,(R u101 Z1934 101),(R u121 Z2937 121)⟩,⟨Z469,(R u7 Z1148 7),(R u100 Z2267 100),Z3339⟩,⟨Z635,Z1288,(R Z2460 u64 64),Z3579⟩,⟨Z797,(R Z1604 u127 127),(R u101 Z2742 101),Z3828⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z996 u28 28),(R u100 Z2050 100),(R u121 Z3136 121)⟩,⟨Z488,Z1187,Z2335,Z3424⟩,⟨(R Z702 u94 94),(R Z1365 u28 28),(R u121 (R u114 Z2523 114) 121),Z3641⟩,⟨(R u65 Z840 65),(R Z1656 u94 94),Z2788,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4047 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z899 114),(R u100 Z1849 100),(R u63 Z2821 63)⟩,⟨Z386,Z1060,Z2145,(R u63 Z3229 63)⟩,⟨(R Z540 u67 67),Z1220,Z2369,Z3469⟩,⟨(R u71 Z748 71),(R Z1498 u94 94),Z2638,Z3726⟩⟩,⟨⟨(R u100 Z180 100),Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2906⟩,⟨Z446,(R Z1123 u94 94),Z2236,Z3319⟩,⟨(R Z596 u92 92),(R u57 Z1250 57),Z2412,Z3540⟩,⟨Z776,(R u63 Z1569 63),(R u114 (R u100 Z2689 100) 114),Z3784⟩⟩,⟨⟨Z266,(R Z966 u67 67),(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨Z476,(R u71 Z1161 71),(R u37 Z2291 37),Z3359⟩,⟨(R Z647 u69 69),(R (R Z1313 u30 30) u58 58),Z2482,Z3609⟩,⟨Z801,(R (R Z1627 u28 28) u30 30),Z2757,Z3833⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1019,Z2064,(R u121 Z3150 121)⟩,⟨Z492,Z1194,Z2341,Z3432⟩,⟨(R u7 Z710 7),(R Z1389 u92 92),(R u114 Z2574 114),Z3663⟩,⟨(R u65 Z853 65),Z1730,Z2793,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3951,(R u1 Z15 1),(R u1 Z15 1)⟩,Z869,(R u114 (R u100 Z1752 100) 114),(R u114 Z2798 114)⟩,⟨(R u7 Z338 7),Z1025,(R u121 Z2100 121),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨(R (R Z515 u3 3) u43 43),Z1200,Z2348,Z3439⟩,⟨(R u7 Z722 7),Z1447,(R (R u114 Z2592 114) u122 122),Z3674⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4159 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z905 114),(R u100 Z1865 100),(R (R Z2856 u103 103) u127 127)⟩,⟨Z410,Z1076,(R Z2169 u122 122),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z557,Z1225,Z2374,Z3505⟩,⟨Z761,Z1556,Z2647,Z3755⟩⟩,⟨⟨(R u100 Z185 100),(R Z943 u3 3),(R u37 Z1909 37),(R u57 Z2921 57)⟩,⟨Z454,Z1129,(R u107 Z2253 107),Z3325⟩,⟨Z605,(R u121 Z1270 121),Z2436,Z3568⟩,⟨Z787,Z1581,(R u37 Z2710 37),Z3816⟩⟩,⟨⟨Z288,Z974,Z2026,Z2999⟩,⟨Z481,(R u71 Z1171 71),(R u101 Z2313 101),Z3386⟩,⟨Z674,(R (R Z1338 u92 92) u122 122),Z2487,Z3616⟩,⟨Z808,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2773,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3977 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z881,Z1756,Z2807⟩,⟨Z360,(R Z1046 u5 5),Z2117,Z3187⟩,⟨Z525,Z1209,Z2359,Z3446⟩,⟨(R u71 Z733 71),(R Z1473 u61 61),Z2615,Z3696⟩⟩,⟨⟨(R u65 Z71 65),(R u114 Z909 114),(R u100 Z1870 100),(R Z2881 u64 64)⟩,⟨(R u65 Z422 65),(R Z1100 u30 30),(R u107 Z2217 107),Z3310⟩,⟨(R Z570 u28 28),Z1231,Z2379,Z3512⟩,⟨Z769,(R u63 Z1560 63),(R u114 (R u100 Z2676 100) 114),Z3759⟩⟩,⟨⟨Z247,Z948,(R u37 Z1915 37),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨Z459,(R u7 Z1139 7),(R u100 Z2260 100),Z3333⟩,⟨Z626,(R u121 Z1277 121),Z2444,Z3574⟩,⟨Z794,Z1590,(R u101 Z2732 101),Z3824⟩⟩,⟨⟨(R Z296 u69 69),(R Z992 u28 28),(R (R Z2034 u36 36) u39 39),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z485,Z1182,Z2329,Z3395⟩,⟨Z685,(R Z1362 u28 28),(R (R Z2511 u33 33) u50 50),Z3620⟩,⟨(R u1 Z817 1),(R (R Z1653 u92 92) u94 94),Z2783,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z894 114),(R (R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39) u43 43),Z2813⟩,⟨(R u71 Z366 71),Z1054,(R Z2141 u58 58),(R (R Z3207 u94 94) u122 122)⟩,⟨(R u107 Z532 107),Z1215,Z2366,Z3456⟩,⟨(R u71 Z742 71),(R Z1495 u94 94),Z2623,Z3712⟩⟩,⟨⟨Z158,Z919,(R u101 Z1891 101),Z2886⟩,⟨Z440,Z1105,(R u107 Z2221 107),(R (R Z3315 u124 124) u127 127)⟩,⟨(R Z593 u92 92),(R u57 Z1244 57),(R u63 Z2392 63),Z3524⟩,⟨Z773,Z1565,(R u100 Z2683 100),Z3763⟩⟩,⟨⟨Z263,Z958,(R u101 Z1936 101),(R u121 Z2938 121)⟩,⟨Z470,(R u7 Z1149 7),Z2276,Z3341⟩,⟨Z637,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2461 u64 64),Z3589⟩,⟨Z798,(R Z1605 u127 127),Z2748,Z3829⟩⟩,⟨⟨(R u71 Z320 71),Z997,(R u100 Z2054 100),(R u121 Z3137 121)⟩,⟨Z489,Z1189,Z2336,Z3425⟩,⟨(R Z703 u94 94),(R Z1366 u28 28),(R u121 Z2525 121),Z3645⟩,⟨(R u65 Z843 65),(R Z1657 u92 92),(R u114 Z2790 114),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4062 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,(R u100 Z1852 100),(R u63 Z2824 63)⟩,⟨Z387,Z1064,(R Z2164 u122 122),(R u63 Z3230 63)⟩,⟨Z546,Z1221,Z2370,Z3488⟩,⟨(R u71 Z749 71),Z1499,Z2641,Z3727⟩⟩,⟨⟨Z181,Z926,Z1905,Z2907⟩,⟨Z450,(R Z1124 u94 94),(R (R (R Z2247 u36 36) u43 43) u60 60),Z3321⟩,⟨(R Z597 u92 92),(R u57 Z1251 57),(R u107 Z2415 107),Z3545⟩,⟨Z777,(R u63 Z1571 63),(R u100 Z2692 100),Z3786⟩⟩,⟨⟨Z267,(R Z969 u67 67),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨Z477,(R u71 Z1163 71),(R u101 Z2304 101),Z3372⟩,⟨(R Z651 u69 69),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2483,Z3610⟩,⟨Z802,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2762,Z3841⟩⟩,⟨⟨Z334,(R Z1020 u92 92),(R u57 Z2070 57),Z3158⟩,⟨Z493,Z1195,Z2342,Z3433⟩,⟨(R u7 Z713 7),(R Z1390 u92 92),(R u114 Z2577 114),Z3665⟩,⟨Z859,(R (R (R Z1735 u33 33) u36 36) u50 50),Z2794,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z3957 u60 60) u124 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z875,(R u100 Z1753 100),Z2799⟩,⟨(R u7 Z341 7),Z1028,(R u121 (R u107 Z2102 107) 121),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨(R (R Z519 u3 3) u43 43),Z1201,Z2349,Z3441⟩,⟨(R u7 Z723 7),(R (R Z1469 u30 30) u61 61),(R (R u114 Z2593 114) u122 122),Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4162 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u114 Z906 114),(R u100 Z1866 100),(R (R Z2857 u103 103) u127 127)⟩,⟨(R u65 Z415 65),Z1080,(R u107 Z2203 107),Z3304⟩,⟨Z564,Z1226,Z2375,Z3508⟩,⟨Z764,(R u63 Z1557 63),Z2654,Z3756⟩⟩,⟨⟨(R u100 Z186 100),Z944,(R u37 Z1910 37),(R u57 Z2922 57)⟩,⟨Z455,(R u7 Z1132 7),(R u107 (R u100 Z2254 100) 107),Z3327⟩,⟨Z609,(R u121 Z1271 121),Z2439,Z3569⟩,⟨Z788,Z1582,(R u37 Z2716 37),Z3820⟩⟩,⟨⟨Z290,Z982,Z2027,(R u63 (R u57 Z3010 57) 63)⟩,⟨Z482,(R u71 Z1172 71),(R u101 Z2316 101),Z3388⟩,⟨(R Z675 u30 30),(R (R Z1339 u94 94) u122 122),Z2488,Z3617⟩,⟨Z810,Z1641,(R Z2776 u50 50),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z3996 u60 60) u124 124),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z887 u50 50),(R u114 Z1757 114),(R u63 Z2808 63)⟩,⟨(R u71 Z361 71),(R Z1049 u5 5),Z2124,Z3198⟩,⟨(R u107 Z526 107),Z1210,Z2361,Z3449⟩,⟨(R u71 Z736 71),Z1487,Z2616,Z3707⟩⟩,⟨⟨Z87,(R u114 Z910 114),(R u37 Z1875 37),(R Z2883 u64 64)⟩,⟨(R u65 Z424 65),(R Z1101 u30 30),(R u107 Z2218 107),(R (R Z3311 u124 124) u127 127)⟩,⟨(R Z571 u28 28),Z1235,Z2380,Z3515⟩,⟨Z770,(R u63 Z1562 63),(R u114 Z2677 114),Z3760⟩⟩,⟨⟨Z259,Z952,Z1931,(R u121 Z2935 121)⟩,⟨Z460,(R u7 Z1145 7),Z2262,Z3335⟩,⟨Z628,(R u121 Z1279 121),(R Z2458 u64 64),Z3575⟩,⟨Z795,Z1591,(R u101 Z2736 101),Z3826⟩⟩,⟨⟨(R u7 Z304 7),(R Z994 u28 28),(R u100 Z2048 100),(R u121 Z3040 121)⟩,⟨Z486,Z1183,Z2330,Z3408⟩,⟨(R Z699 u94 94),(R Z1363 u28 28),(R u121 (R u114 Z2516 114) 121),Z3632⟩,⟨(R u1 Z823 1),(R (R Z1654 u92 92) u94 94),(R u114 Z2784 114),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4031 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,Z895,(R u107 (R u100 Z1799 100) 107),(R u63 Z2815 63)⟩,⟨(R u71 Z368 71),Z1056,(R Z2142 u58 58),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u107 Z535 107),Z1217,Z2367,Z3458⟩,⟨(R u71 Z745 71),(R Z1496 u94 94),Z2633,Z3713⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z921,(R u101 Z1892 101),Z2888⟩,⟨Z443,Z1112,(R u107 Z2222 107),Z3317⟩,⟨Z594,(R u57 Z1245 57),(R (R Z2404 u39 39) u43 43),Z3528⟩,⟨Z774,(R u63 Z1566 63),(R u114 (R u100 Z2685 100) 114),Z3764⟩⟩,⟨⟨Z264,Z961,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨Z472,Z1151,(R u37 Z2278 37),Z3351⟩,⟨Z641,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2464,Z3591⟩,⟨Z799,Z1606,Z2753,Z3830⟩⟩,⟨⟨(R u71 Z321 71),(R Z1017 u92 92),(R u100 Z2055 100),(R u121 Z3138 121)⟩,⟨Z490,Z1191,Z2339,Z3427⟩,⟨(R Z704 u94 94),Z1384,(R u121 Z2529 121),Z3651⟩,⟨(R u65 Z845 65),(R (R Z1658 u92 92) u94 94),(R u114 Z2791 114),Z3881⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R Z4076 u60 60) u124 124),Z61,Z61⟩,Z902,(R u100 Z1853 100),(R Z2829 u39 39)⟩,⟨(R u1 Z389 1),Z1067,(R Z2166 u122 122),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨Z547,Z1222,Z2371,Z3500⟩,⟨(R u71 Z751 71),Z1553,Z2642,Z3752⟩⟩,⟨⟨(R u100 Z182 100),Z932,(R u37 Z1906 37),Z2908⟩,⟨Z451,(R Z1126 u94 94),(R (R (R Z2248 u36 36) u43 43) u60 60),Z3322⟩,⟨(R Z598 u92 92),(R u57 Z1253 57),(R u107 Z2421 107),Z3563⟩,⟨Z778,(R u63 Z1572 63),Z2700,Z3789⟩⟩,⟨⟨(R Z269 u5 5),Z970,Z1957,(R u121 Z2943 121)⟩,⟨Z478,(R u71 Z1165 71),(R u101 Z2307 101),Z3382⟩,⟨Z652,Z1322,Z2484,Z3613⟩,⟨Z803,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2767,Z3854⟩⟩,⟨⟨(R u7 Z335 7),(R Z1021 u92 92),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z494,Z1196,Z2344,Z3434⟩,⟨(R u7 Z714 7),(R Z1391 u92 92),(R (R u114 Z2588 114) u122 122),Z3666⟩,⟨Z864,(R u100 Z1749 100),Z2795,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3971,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,(R u114 (R u100 Z1754 100) 114),Z2803⟩,⟨(R u7 Z342 7),Z1032,(R u121 (R u107 Z2106 107) 121),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z522,Z1202,Z2356,Z3443⟩,⟨(R u7 Z725 7),(R (R Z1470 u30 30) u61 61),Z2594,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4165 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,(R u100 Z1867 100),(R (R Z2858 u103 103) u127 127)⟩,⟨(R u65 Z418 65),(R Z1097 u30 30),(R u107 Z2211 107),Z3305⟩,⟨(R Z567 u28 28),Z1227,Z2376,Z3509⟩,⟨Z765,Z1558,(R (R (R Z2668 u36 36) u50 50) u60 60),Z3757⟩⟩,⟨⟨(R u100 Z187 100),Z945,(R u37 Z1912 37),(R u57 Z2927 57)⟩,⟨Z456,(R u7 Z1135 7),(R u107 Z2256 107),Z3328⟩,⟨(R Z621 u5 5),(R u121 Z1274 121),Z2440,Z3570⟩,⟨Z790,Z1584,(R Z2722 u61 61),Z3822⟩⟩,⟨⟨Z293,Z986,Z2031,(R u63 (R u57 Z3012 57) 63)⟩,⟨Z483,(R u71 Z1174 71),(R u101 Z2317 101),Z3390⟩,⟨(R Z678 u30 30),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2499 57),Z3618⟩,⟨Z811,Z1642,(R u114 Z2780 114),Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z4000,Z35,Z35⟩,Z891,(R u114 Z1758 114),Z2810⟩,⟨(R u71 Z362 71),Z1050,(R Z2138 u58 58),(R Z3205 u122 122)⟩,⟨(R u107 Z529 107),Z1212,Z2362,Z3452⟩,⟨(R u71 Z739 71),Z1488,Z2619,Z3708⟩⟩,⟨⟨Z153,Z911,(R u37 Z1885 37),(R Z2884 u64 64)⟩,⟨(R u65 Z431 65),(R Z1102 u30 30),(R u107 Z2219 107),(R (R Z3312 u124 124) u127 127)⟩,⟨(R Z572 u28 28),(R u57 Z1239 57),Z2382,Z3519⟩,⟨Z771,(R u63 Z1563 63),(R u100 Z2679 100),Z3761⟩⟩,⟨⟨Z261,Z954,(R u101 Z1933 101),(R u121 Z2936 121)⟩,⟨Z467,(R u7 Z1146 7),(R u100 Z2264 100),Z3337⟩,⟨Z631,(R u121 Z1280 121),(R Z2459 u64 64),Z3577⟩,⟨Z796,(R Z1603 u127 127),(R u101 Z2740 101),Z3827⟩⟩,⟨⟨(R u7 Z314 7),(R Z995 u28 28),(R u100 Z2049 100),(R u121 (R u107 Z3041 107) 121)⟩,⟨Z487,Z1184,Z2333,Z3422⟩,⟨(R Z701 u94 94),(R Z1364 u28 28),(R u121 (R u114 Z2519 114) 121),Z3635⟩,⟨(R u1 Z827 1),(R (R Z1655 u92 92) u94 94),(R u114 Z2786 114),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4034,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u114 Z897 114),(R u100 Z1848 100),(R u63 Z2817 63)⟩,⟨(R u71 Z369 71),Z1058,(R Z2143 u58 58),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u107 Z538 107),Z1219,Z2368,Z3467⟩,⟨(R u71 Z746 71),(R Z1497 u94 94),Z2636,Z3715⟩⟩,⟨⟨Z179,Z922,(R u101 Z1901 101),Z2889⟩,⟨Z444,Z1121,Z2223,Z3318⟩,⟨(R Z595 u92 92),(R u57 Z1248 57),(R u107 Z2409 107),Z3531⟩,⟨Z775,(R u63 Z1568 63),(R u114 Z2686 114),Z3769⟩⟩,⟨⟨Z265,(R Z964 u67 67),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨Z473,(R u71 Z1158 71),(R u37 Z2285 37),Z3353⟩,⟨Z644,(R (R Z1312 u28 28) u58 58),Z2473,Z3596⟩,⟨Z800,Z1614,Z2755,Z3832⟩⟩,⟨⟨(R u71 Z330 71),(R Z1018 u92 92),(R u100 Z2056 100),(R u121 Z3149 121)⟩,⟨Z491,Z1193,Z2340,Z3430⟩,⟨(R u7 Z707 7),(R Z1388 u92 92),(R u121 Z2532 121),Z3661⟩,⟨(R u65 Z849 65),Z1712,(R u114 Z2792 114),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4137 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u114 Z903 114),(R u100 Z1854 100),Z2833⟩,⟨(R u1 Z392 1),(R Z1070 u69 69),(R Z2167 u122 122),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨Z548,Z1223,Z2372,Z3501⟩,⟨Z754,Z1554,Z2644,Z3753⟩⟩,⟨⟨(R u100 Z183 100),Z935,(R u37 Z1907 37),Z2910⟩,⟨Z452,(R Z1127 u94 94),(R u107 Z2250 107),Z3323⟩,⟨Z599,(R u121 Z1265 121),(R (R Z2432 u103 103) u127 127),Z3564⟩,⟨Z780,Z1574,(R u37 Z2703 37),Z3794⟩⟩,⟨⟨(R Z270 u5 5),Z971,Z2011,(R u121 Z2944 121)⟩,⟨Z479,(R u71 Z1167 71),(R u101 Z2310 101),Z3384⟩,⟨Z653,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2485,Z3614⟩,⟨Z804,(R (R Z1630 u30 30) u64 64),Z2768,Z3861⟩⟩,⟨⟨(R u7 Z336 7),(R Z1022 u92 92),(R u121 (R u107 Z2093 107) 121),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨Z496,Z1197,Z2345,Z3436⟩,⟨(R u7 Z716 7),(R Z1392 u92 92),(R (R u114 Z2589 114) u122 122),Z3668⟩,⟨Z865,(R u114 (R u100 Z1750 100) 114),(R u114 Z2796 114),Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
