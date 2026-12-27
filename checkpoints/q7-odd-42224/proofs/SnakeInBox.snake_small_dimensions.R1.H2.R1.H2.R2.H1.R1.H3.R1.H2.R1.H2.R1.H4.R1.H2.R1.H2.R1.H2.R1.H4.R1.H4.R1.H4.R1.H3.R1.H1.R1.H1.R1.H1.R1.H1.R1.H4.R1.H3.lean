import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2487947 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116561655005256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 53332555817045) (lf 3178785)) (node (lf 927837191354318982) (lf 66524279136281) (lf 129757741613220) (lf 3408241)) (node (lf 13745439023113) (lf 117111747322053) (lf 139104127639725) (lf 109961363914776)) (node (lf 53330676293649) (lf 1827023) (lf 16980353213) (lf 548918))) (node (node (node (lf 2483200005) (lf 15435874383) (lf 2483200005) (lf 2483200005)) (lf 3288719403) (lf 139103053766869) (lf 3359035)) (node (lf 10134659219) (lf 106115557138605) (lf 66528037642343) (lf 3391869)) (node (lf 1269787) (lf 56630687899719) (lf 62129856897071) (lf 105563585773596)) (node (lf 2886000675) (lf 186922681532436) (lf 17114734817) (lf 13087752250))) (node (node (node (lf 1368199) (lf 138552693194836) (lf 1368199) (lf 1368199)) (lf 62126769446929) (lf 53332690034775) (lf 3408201)) (node (lf 46731190509573) (lf 69823350956079) (lf 136905372803301) (lf 12483354682)) (node (lf 10478164982626875768844) (lf 8560262142083443769480) (lf 13577312605488510795824) (lf 105564659515436)) (node (lf 125906229436579) (lf 118761685827734) (lf 3293443) (lf 13893107776))) (node (node (node (lf 24740957888517) (lf 131956697071716) (lf 24740957888517) (lf 24740957888517)) (lf 1532051) (lf 1585320401457250336) (lf 3277151)) (node (lf 99516339626117) (lf 12953575613) (lf 68727060930667) (lf 16107044871)) (node (lf 10671579287) (lf 7315628109) (lf 843831) (lf 102266661453876)) (node (lf 96768164659336) (lf 119311307448473) (lf 3244303) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 126457259802696) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 68725718605853) (lf 3457325)) (node (lf 5435957257) (lf 66524816023577) (lf 131407277777095) (lf 3539313)) (node (lf 84626873552489231146975240) (lf 117111478853765) (lf 132507057627309) (lf 117657945423896)) (node (lf 123705863954585) (lf 62128917192781) (lf 8523604031) (lf 1695798))) (node (node (node (lf 11074084997) (lf 16643981391) (lf 11074084997) (lf 11074084997)) (lf 91277957943850287122169894) (lf 139103322218709) (lf 3375425)) (node (lf 1220629) (lf 139100905971885) (lf 66527500738633) (lf 3506557)) (node (lf 10404368998033204142098) (lf 8486430125394151096454) (lf 140203907735787) (lf 116558702215196)) (node (lf 29140078338083) (lf 121510599237781) (lf 16980582625) (lf 116560715481146))) (node (node (node (lf 40133852274697) (lf 126458199326806) (lf 40133852274697) (lf 40133852274697)) (lf 12953460911) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 86321931657363) (lf 140200686117039) (lf 15638241481) (lf 13422878792)) (node (lf 8117414157133615939724) (lf 1679555) (lf 132507192107185) (lf 11543371820)) (node (lf 12148056197) (lf 119311441764553) (lf 3449251) (lf 125357211287616))) (node (node (node (lf 86321394720901) (lf 131956831289446) (lf 86321394720901) (lf 86321394720901)) (lf 169328549208084) (lf 1876069) (lf 3440993)) (node (lf 6641530511650192507012) (lf 12953460897) (lf 68727060930661) (lf 16912449543)) (node (lf 1318945) (lf 15906513101) (lf 206716307046456) (lf 13893009460)) (node (lf 127555161342088) (lf 136904298930329) (lf 3211543) (lf 15301640259)))) (node (node (node (node (lf 873787397950718084) (lf 139651399532616) (lf 873787397950718084) (lf 873787397950718084)) (lf 11068532859376786243596) (lf 68725987057741) (lf 3211569)) (node (lf 11879456905) (lf 172627285327898) (lf 130857454854310) (lf 3424633)) (node (lf 84122774184073) (lf 125907840311429) (lf 139104127393965) (lf 131951596797976)) (node (lf 106113677861009) (lf 62128917192721) (lf 140203706269886) (lf 15301640246))) (node (node (node (lf 13221666949) (lf 17046683727) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 121510330736797) (lf 3506497)) (node (lf 46731190509587) (lf 1564735) (lf 128108608659657) (lf 10201653272)) (node (lf 120407194837147) (lf 12101532530700077023300) (lf 140203773452463) (lf 126454307012636)) (node (lf 55528894341157) (lf 120960574849172) (lf 16711950529) (lf 126456320278586))) (node (node (node (lf 10268778629) (lf 139652339056726) (lf 10268778629) (lf 10268778629)) (lf 16174686381) (lf 140202699612375) (lf 3211601)) (node (lf 117108525670547) (lf 1581121) (lf 1925227) (lf 14228185172)) (node (lf 2214846487) (lf 1925327) (lf 1040505) (lf 123156845821996)) (node (lf 125906229502117) (lf 136904298930391) (lf 3178761) (lf 138551351017536))) (node (node (node (lf 253969) (lf 136355548954736) (lf 253969) (lf 253969)) (lf 103366241058964) (lf 1603338648727093284) (lf 3391845)) (node (lf 30238650343447) (lf 1630403) (lf 68727060930605) (lf 85772107743256)) (node (lf 53330676293663) (lf 15906611405) (lf 208915598770268) (lf 125356405981236)) (node (lf 58827026571307) (lf 9150593986187708924056) (lf 3490073) (lf 16107724912)))) (node (node (node (node (lf 2483101701) (lf 15033172047) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488486564) (lf 68725718556701) (lf 3473717)) (node (lf 7674638256168252833928) (lf 139100906021045) (lf 1908841) (lf 3539321)) (node (lf 720660063086346376) (lf 8412634141899923931268) (lf 62129856929895) (lf 94568469331996)) (node (lf 8265006124671624741008) (lf 8855446076609906966672) (lf 17114833089) (lf 16912449590))) (node (node (node (lf 188423) (lf 125358553464916) (lf 188423) (lf 188423)) (lf 35737416622125) (lf 9298167940976811344028) (lf 3227973)) (node (lf 46731190542357) (lf 69823350956091) (lf 16175145191) (lf 12080701492)) (node (lf 18143888236565) (lf 128107668906183) (lf 62129722499121) (lf 139648446742556)) (node (lf 11611185315) (lf 122610110881943) (lf 3162371) (lf 139650460008506))) (node (node (node (lf 110511187435657) (lf 136354475212896) (lf 110511187435657) (lf 110511187435657)) (lf 1532085) (lf 1843297) (lf 3490133)) (node (lf 117108525703317) (lf 1441187619047669792) (lf 15906726059) (lf 15033491552)) (node (lf 6375596055) (lf 1053962173398220994) (lf 1040487) (lf 136350985551916)) (node (lf 30239724199971) (lf 136903762043033) (lf 3178765) (lf 1695811))) (node (node (node (lf 1695889) (lf 139654620758136) (lf 1695889) (lf 1695889)) (lf 35737953558581) (lf 129757943210180) (lf 3539301)) (node (lf 118208171548823) (lf 55531042054213) (lf 132507057873125) (lf 102264782405656)) (node (lf 53330676293661) (lf 778319) (lf 208915598770268) (lf 138550545711156)) (node (lf 58827831894059) (lf 14967087323) (lf 3326235) (lf 16913031292))))) (node (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (lf 129205167038635) (lf 68725987057755) (lf 3309861)) (node (lf 5435957261) (lf 35737953542169) (lf 1062977070777794724) (lf 3457393)) (node (lf 18143619751945) (lf 125907840344261) (lf 139104396091621) (lf 10201194520)) (node (lf 87046200935750735069642768) (lf 1958095) (lf 139104127525053) (lf 1597494))) (node (node (node (lf 4630814725) (lf 15436734566) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 121510733455517) (lf 3391803)) (node (lf 10403111059) (lf 106115557138589) (lf 62129454243913) (lf 3416479)) (node (lf 32437673631771) (lf 98531217821735768159698950) (lf 69826572574767) (lf 13087506460)) (node (lf 11208532131) (lf 1531274456545656852) (lf 17114734785) (lf 109963645616186))) (node (node (node (lf 1630343) (lf 139652204838996) (lf 1630343) (lf 1630343)) (lf 11215908654132681342992) (lf 69825498701911) (lf 3424585)) (node (lf 46732801187861) (lf 34638576148527) (lf 16175145189) (lf 12886007872)) (node (lf 121508719763613) (lf 8560262142083443753096) (lf 13577312605488242360368) (lf 11543273516)) (node (lf 12148121765) (lf 999917878962077846) (lf 3326211) (lf 116561118134336))) (node (node (node (lf 42334217805837) (lf 136354743648356) (lf 42334217805837) (lf 42334217805837)) (lf 102266662305938) (lf 1585320401323032608) (lf 3318163)) (node (lf 117108525670533) (lf 12953575585) (lf 68726792478821) (lf 16107233392)) (node (lf 14966579355) (lf 100344827939109294114897932) (lf 712759) (lf 105565196386356)) (node (lf 127555161342116) (lf 136903762026649) (lf 3260687) (lf 14362894422)))) (node (node (node (node (lf 1335443) (lf 131954818023496) (lf 1335443) (lf 1335443)) (lf 26941055131661) (lf 53332555767885) (lf 3522861)) (node (lf 3288604689) (lf 1531963) (lf 128108608413863) (lf 3228023)) (node (lf 10330428900450345598996) (lf 125907571875973) (lf 139104127590605) (lf 123155503644696)) (node (lf 88521223381137) (lf 62128917192777) (lf 17114718431) (lf 14227767350))) (node (node (node (lf 13221568645) (lf 16644694136) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 123709890928797) (lf 3408193)) (node (lf 15944596496403) (lf 139100905971869) (lf 66528037642313) (lf 3539325)) (node (lf 10404369013426501148690) (lf 1646665) (lf 140203907735783) (lf 117658213859356)) (node (lf 55528357404707) (lf 120960776315076) (lf 16980582593) (lf 117660227125306))) (node (node (node (lf 9739988966106397196292) (lf 131955757547606) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16174686383) (lf 123710025195735) (lf 3244363)) (node (lf 99516071190675) (lf 140200686117023) (lf 16712081641) (lf 1695751)) (node (lf 8117414155484147122316) (lf 1794253) (lf 16175177961) (lf 13892943916)) (node (lf 15369412773) (lf 136903762043093) (lf 3514795) (lf 126456722931776))) (node (node (node (lf 95118293082253) (lf 136354877866086) (lf 95118293082253) (lf 95118293082253)) (lf 1387139475112755220) (lf 59930162274341) (lf 3490145)) (node (lf 7822122132367603810436) (lf 565315) (lf 62129722662989) (lf 16912539772)) (node (lf 35736342749213) (lf 14832738501) (lf 16712016089) (lf 116560312827956)) (node (lf 127555161325704) (lf 136903761928345) (lf 3277079) (lf 15302418532)))) (node (node (node (node (lf 1089541) (lf 14227767375) (lf 1089541) (lf 1089541)) (lf 130304812916909) (lf 53332555702301) (lf 3375413)) (node (lf 14026940553) (lf 855787295844155546) (lf 127558852591782) (lf 3449251)) (node (lf 119307280507029) (lf 125908377182341) (lf 9298240007368016167116) (lf 136349643374616)) (node (lf 123705863905425) (lf 101553901283135817486237712) (lf 17114833145) (lf 15435874358))) (node (node (node (lf 13221798021) (lf 17047347326) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 139103053717661) (lf 3522881)) (node (lf 46732801122323) (lf 35738356244535) (lf 15638257893) (lf 10470088732)) (node (lf 120407060603027) (lf 12101424440460528091144) (lf 8855513644349823500462) (lf 131951865233436)) (node (lf 55528357404677) (lf 990910679573102740) (lf 16175079617) (lf 131953878499386))) (node (node (node (lf 110511187370117) (lf 125359358771296) (lf 110511187370117) (lf 110511187370117)) (lf 12953460881) (lf 140202699612319) (lf 3391829)) (node (lf 117110136283283) (lf 35738356162593) (lf 7315742763) (lf 14362001415)) (node (lf 2080595991) (lf 1794243) (lf 991335) (lf 125355869110316)) (node (lf 125905692565637) (lf 123709622509721) (lf 3211529) (lf 139650862661696))) (node (node (node (lf 9961593105864873607174) (lf 138554572243056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228325431) (lf 1603340847750348836) (lf 3424613)) (node (lf 47832447000599) (lf 1613893) (lf 68726792429613) (lf 94568200896536)) (node (lf 35736342732825) (lf 1695823) (lf 25502392428) (lf 126455917625396)) (node (lf 32438613270563) (lf 6376104027) (lf 3522841) (lf 16643981379)))) (node (node (node (node (lf 4630585349) (lf 15034081376) (lf 4630585349) (lf 4630585349)) (lf 8707655931444491223180) (lf 68725718491165) (lf 3506485)) (node (lf 1204243) (lf 103916399599773) (lf 62129454243941) (lf 3187075)) (node (lf 972865490711134356) (lf 8412670170696942895236) (lf 69826572574827) (lf 98966515908636)) (node (lf 8265006124671490523280) (lf 1744981) (lf 17114800369) (lf 17046683702))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 9298167940976811278492) (lf 3211591)) (node (lf 29138736029701) (lf 35738356211759) (lf 136904835915977) (lf 442375)) (node (lf 51129237069845) (lf 119310502109321) (lf 62129454063665) (lf 98967589650476)) (node (lf 12148056227) (lf 119311441649815) (lf 3195139) (lf 13087801408))) (node (node (node (lf 13490135177) (lf 138553498501216) (lf 13490135177) (lf 13490135177)) (lf 1482915) (lf 1585320401457348688) (lf 3539285)) (node (lf 99516071190661) (lf 1441187619047604256) (lf 130857723322538) (lf 15301640199)) (node (lf 6375858207) (lf 5436448837) (lf 1040471) (lf 138550008840236)) (node (lf 15503515811) (lf 136904298930389) (lf 3195149) (lf 1695939))) (node (node (node (lf 1433759) (lf 139654889193596) (lf 1433759) (lf 1433759)) (lf 31339772813337) (lf 129757943210148) (lf 3359083)) (node (lf 711652314142883974) (lf 55530236715013) (lf 132507057873069) (lf 105563317338136)) (node (lf 35736342700049) (lf 909391) (lf 208915598770268) (lf 139650057355316)) (node (lf 10994736874783114616866) (lf 14967070875) (lf 3391773) (lf 17046683715))))) (node (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 53332555816989) (lf 3195179)) (node (lf 2214731785) (lf 66524816023605) (lf 1892455) (lf 3482023)) (node (lf 31338296188949) (lf 112713432342661) (lf 132507057823949) (lf 13892780056)) (node (lf 88521357631641) (lf 1712209) (lf 139104060407996) (lf 13422362678))) (node (node (node (lf 78582687194285503361908741) (lf 16107044943) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449485359) (lf 139103053766813) (lf 3277119)) (node (lf 1237139) (lf 139101174472885) (lf 66528037642341) (lf 3441021)) (node (lf 32437539397651) (lf 127008023060679) (lf 110621361578709332299202606) (lf 109961632350236)) (node (lf 1368227) (lf 1531274456545656852) (lf 17114603713) (lf 12482895930))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 11216124826914795126800) (lf 53332690001951) (lf 3457353)) (node (lf 46732801122309) (lf 34638576148511) (lf 136904835899593) (lf 1597575)) (node (lf 121508719730829) (lf 12175328519692063703106) (lf 13577312604388730732592) (lf 13087637548)) (node (lf 11611185285) (lf 122060220711062) (lf 3350935) (lf 117660629778496))) (node (node (node (lf 9887797112474236461060) (lf 138553766936676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1482805) (lf 15101304993) (lf 3342687)) (node (lf 117110136348821) (lf 12953559217) (lf 59930565189677) (lf 16643981319)) (node (lf 14966579351) (lf 14027432133) (lf 13798732086665336766518) (lf 13087703092)) (node (lf 1044931881714614408) (lf 136904298930377) (lf 3326223) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 136352864600136) (lf 1597587) (lf 1597587)) (lf 11068532859376786292772) (lf 68725987057749) (lf 3457327)) (node (lf 5436088337) (lf 172627486793770) (lf 131407143297191) (lf 3252619)) (node (lf 10330428900450345598984) (lf 125908377247941) (lf 139104127590573) (lf 125354526933016)) (node (lf 106113677893785) (lf 53331750363153) (lf 17114718399) (lf 14362001462))) (node (node (node (lf 10000375941) (lf 16912449615) (lf 10000375941) (lf 10000375941)) (lf 16040468655) (lf 123709890863261) (lf 3440961)) (node (lf 29138736029715) (lf 139100905906333) (lf 132506789404901) (lf 3383707)) (node (lf 87421711769747) (lf 44535120437257) (lf 140203907735727) (lf 123155772080156)) (node (lf 55528894275619) (lf 120960776315028) (lf 16712081633) (lf 123157785346106))) (node (node (node (lf 9740205138888510980100) (lf 136353804124246) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12953460909) (lf 140202833862871) (lf 3342667)) (node (lf 117108257235091) (lf 140200551866527) (lf 16175145161) (lf 1695879)) (node (lf 8117414157133615890572) (lf 1925325) (lf 16175177905) (lf 116559775957036)) (node (lf 15369281669) (lf 119311441764505) (lf 3522821) (lf 131954281152576))) (node (node (node (lf 95118293049477) (lf 138553901154406) (lf 95118293049477) (lf 95118293049477)) (lf 169328347742228) (lf 1603340847951945796) (lf 3514795)) (node (lf 1237015) (lf 581699) (lf 62129722662957) (lf 17046683655)) (node (lf 35736342749209) (lf 15906480325) (lf 16712007896) (lf 117659824472116)) (node (lf 1400875) (lf 9150593986187843240136) (lf 3408153) (lf 15435874371)))) (node (node (node (node (lf 872488965) (lf 14362001487) (lf 872488965) (lf 872488965)) (lf 130304812884109) (lf 68725987057693) (lf 3391797)) (node (lf 11879587985) (lf 103916399665325) (lf 1071984270166769830) (lf 3473785)) (node (lf 88520954929289) (lf 8412670172896167502018) (lf 9298240007368015970476) (lf 138548666662936)) (node (lf 8265006124671624773784) (lf 123709085556937) (lf 17114833137) (lf 16107044918))) (node (node (node (lf 7231862348606289805445) (lf 117661971955796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715651750) (lf 139103053652125) (lf 3547567)) (node (lf 15944596496389) (lf 35738356244527) (lf 136905372803303) (lf 11543085063)) (node (lf 120409073885339) (lf 12101532530700077023240) (lf 9372026984762365821102) (lf 136349911810076)) (node (lf 55528894275589) (lf 1761367) (lf 1144052859925168320) (lf 136351925076026))) (node (node (node (lf 13490004101) (lf 126458870415456) (lf 13490004101) (lf 13490004101)) (lf 16174686353) (lf 140202699579551) (lf 3424597)) (node (lf 86321931657349) (lf 35737953509409) (lf 1630363545496281130) (lf 14362402902)) (node (lf 4228112411) (lf 1925315) (lf 991319) (lf 126455380754476)) (node (lf 125906229436549) (lf 136903762043081) (lf 3227913) (lf 13422362691))) (node (node (node (lf 1302673) (lf 139654083887216) (lf 1302673) (lf 1302673)) (lf 4228309015) (lf 13134568226422339960868) (lf 3457381)) (node (lf 84023517546408279781031942) (lf 46734412161093) (lf 59930162339885) (lf 98966247473176)) (node (lf 53328528777241) (lf 663631) (lf 25502392412) (lf 131953475846196)) (node (lf 58826892337187) (lf 6241869851) (lf 3195163) (lf 16644595832)))) (node (node (node (node (lf 2483134469) (lf 15301640271) (lf 2483134469) (lf 2483134469)) (lf 8707709974640019669132) (lf 123709890978005) (lf 3522869)) (node (lf 1812111379) (lf 139100906021037) (lf 66527500755045) (lf 3219847)) (node (lf 972861642219094152) (lf 8412670172895966150788) (lf 62129856929839) (lf 10469425180)) (node (lf 1335331) (lf 186923151433796) (lf 17114800353) (lf 105565599039546))) (node (node (node (lf 1122439) (lf 131955623329876) (lf 1122439) (lf 1122439)) (lf 35737416605713) (lf 9298167940976408625308) (lf 3227975)) (node (lf 46730922074117) (lf 35738356211743) (lf 16712016103) (lf 1105974)) (node (lf 10478164982626875818004) (lf 8560262142083443769540) (lf 13577312605488510992464) (lf 11543167020)) (node (lf 15369281699) (lf 122060287959238) (lf 3227907) (lf 109964048269376))) (node (node (node (lf 7379382255801213173892) (lf 139653010145376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1482899) (lf 1585320401457348640) (lf 3211615)) (node (lf 117108257235077) (lf 11806208975238511067168) (lf 1941613) (lf 15301927012)) (node (lf 10805829787) (lf 6241755205) (lf 1040439) (lf 139649520484396)) (node (lf 15503581351) (lf 123709622493337) (lf 3162383) (lf 14227767363))) (node (node (lf 1695903) (lf 35737953558553) (lf 1062977070777794724) (lf 3285391)) (node (lf 963857191810515078) (lf 55531042086981) (lf 139104127639781) (lf 10201096216)) (node (lf 53328528744465) (lf 1712335) (lf 16980484317) (lf 12482723894)) (node (lf 102816082665643) (lf 122060556427418) (lf 3490077) (lf 17047249022))))) (node (node (node (node (node (lf 1335429) (lf 125357748158536) (lf 1335429) (lf 1335429)) (lf 1053944579064422562) (lf 68725718605909) (lf 3309867)) (node (lf 3288473609) (lf 66524279119897) (lf 7449927751) (lf 3506545)) (node (lf 31337759285257) (lf 125908377215173) (lf 132507057823917) (lf 116558433779736)) (node (lf 106113677910169) (lf 53331750395977) (lf 2089087) (lf 647222))) (node (node (node (lf 10000343173) (lf 16107823216) (lf 10000343173) (lf 10000343173)) (lf 3154468903) (lf 123709890928845) (lf 3350935)) (node (lf 1269907) (lf 103915996946589) (lf 62129454227529) (lf 3473789)) (node (lf 50031738724379) (lf 7896134315035445444742) (lf 132507192090855) (lf 13892812828)) (node (lf 1351717) (lf 121510599237829) (lf 16980582641) (lf 13893058618))) (node (node (node (lf 40133852209157) (lf 125358687682646) (lf 40133852209157) (lf 40133852209157)) (lf 11879702701) (lf 69825498701855) (lf 3490121)) (node (lf 83418980732527781374738436) (lf 96114251522628260181950494) (lf 16712016101) (lf 13422362631)) (node (lf 6936696433977169445004) (lf 1695949) (lf 16175194349) (lf 109962706092076)) (node (lf 15369347237) (lf 123709622509781) (lf 3416479) (lf 123158187999296))) (node (node (node (lf 9887797121270329483268) (lf 139653278580836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 169328549208100) (lf 15101272225) (lf 3408225)) (node (lf 117110136283269) (lf 12953559201) (lf 68726792478765) (lf 16644104312)) (node (lf 8191210140627843104918) (lf 14832771277) (lf 2039929) (lf 109963242962996)) (node (lf 127554490237064) (lf 123709622395033) (lf 3178773) (lf 15033983072)))) (node (node (node (node (lf 1597603) (lf 138551887888456) (lf 1597603) (lf 1597603)) (lf 11068532859376786292748) (lf 53332555767837) (lf 3178801)) (node (lf 5436219409) (lf 172627486793754) (lf 130857454854342) (lf 3408249)) (node (lf 10330428900450345582600) (lf 117111747289221) (lf 130307497500845) (lf 126454038577176)) (node (lf 123705863938201) (lf 62127843385361) (lf 17114587327) (lf 15033172022))) (node (node (node (lf 13221601413) (lf 16913129596) (lf 13221601413) (lf 13221601413)) (lf 12819226795) (lf 139103053717709) (lf 3473729)) (node (lf 46730922074131) (lf 9298023808194401632412) (lf 136904835916005) (lf 10200743943)) (node (lf 102815008792731) (lf 57729259970569) (lf 140203773485287) (lf 125354795368476)) (node (lf 29140078338053) (lf 118761551593620) (lf 16712081601) (lf 125356808634426))) (node (node (node (lf 9731907717) (lf 138552827412566) (lf 9731907717) (lf 9731907717)) (lf 11879686289) (lf 140202833862815) (lf 3457357)) (node (lf 99516339626131) (lf 864796144299262110) (lf 16712016073) (lf 14227767303)) (node (lf 2214846491) (lf 1794255) (lf 8892402629997261095088) (lf 117659287601196)) (node (lf 99517413499013) (lf 123709622509769) (lf 3547567) (lf 136352327729216))) (node (node (node (lf 112711552966797) (lf 139653412798566) (lf 112711552966797) (lf 112711552966797)) (lf 1387139475112755220) (lf 1603340847951945764) (lf 3539297)) (node (lf 30238247673875) (lf 1614019) (lf 68727060930637) (lf 17046757502)) (node (lf 53328528793625) (lf 13758931085) (lf 2072701) (lf 123157382692916)) (node (lf 32438747504683) (lf 9150593986187843141784) (lf 3424537) (lf 16107044931)))) (node (node (node (node (lf 1409359877) (lf 14362992726) (lf 1409359877) (lf 1409359877)) (lf 6936768500368374268044) (lf 68725718556749) (lf 3424565)) (node (lf 14027071633) (lf 103916399665309) (lf 130857387475110) (lf 3506553)) (node (lf 119307280507017) (lf 7822338331541218279556) (lf 1957999) (lf 139648178307096)) (node (lf 8265006124671624773776) (lf 132505178546321) (lf 17114833121) (lf 16643981366))) (node (node (node (lf 73735) (lf 123159530176596) (lf 73735) (lf 73735)) (lf 1450033) (lf 9298167940976811344076) (lf 3195205)) (node (lf 29139004497941) (lf 35738356244511) (lf 132506789404873) (lf 11543830572)) (node (lf 1286173) (lf 12101532530700077006856) (lf 1974385) (lf 138548935098396)) (node (lf 10773132750418740527108) (lf 122610110881991) (lf 1135043461647171776) (lf 138550948364346))) (node (node (node (lf 10268844169) (lf 131956428636256) (lf 10268844169) (lf 10268844169)) (lf 8855301943827497320592) (lf 9371954918371161129118) (lf 3473749)) (node (lf 99516339658901) (lf 1441187619047669808) (lf 16040960235) (lf 15033171975)) (node (lf 4228112407) (lf 1925339) (lf 991287) (lf 131952938975276)) (node (lf 1368103) (lf 119311441666201) (lf 3326217) (lf 13423370312))) (node (node (node (lf 1433745) (lf 138555109113976) (lf 1433745) (lf 1433745)) (lf 11437260579666835849238) (lf 130307766132933) (lf 3506533)) (node (lf 118207768879251) (lf 55530505183301) (lf 68726792233005) (lf 10200989720)) (node (lf 35736342732817) (lf 647239) (lf 208915598770268) (lf 136351522422836)) (node (lf 58827831877675) (lf 6376087579) (lf 3244315) (lf 16912449603)))) (node (node (node (node (lf 4630618117) (lf 15302516836) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488437388) (lf 123709890977949) (lf 3359031)) (node (lf 1812127763) (lf 139100906021021) (lf 57731273498697) (lf 3375485)) (node (lf 972865490711117960) (lf 1630279) (lf 69826572574823) (lf 102265050841116)) (node (lf 2885984291) (lf 186923151433748) (lf 17114800321) (lf 12482797626))) (node (node (node (lf 1237127) (lf 136353669906516) (lf 1237127) (lf 1237127)) (lf 62126769446957) (lf 1826911) (lf 3342663)) (node (lf 46732801155093) (lf 69823350956087) (lf 15638257865) (lf 12482723847)) (node (lf 10478164982626875817996) (lf 8560262138234951729288) (lf 13577312605488510992432) (lf 102266124582956)) (node (lf 99517413499043) (lf 122060287959190) (lf 3252619) (lf 12885549120))) (node (node (node (lf 1155085) (lf 126459138850916) (lf 1155085) (lf 1155085)) (lf 1532067) (lf 12986944728738600452128) (lf 3244383)) (node (lf 117110136316053) (lf 1441187618644951072) (lf 62129722712165) (lf 15436144742)) (node (lf 10805829783) (lf 5167947789) (lf 843863) (lf 12080037940)) (node (lf 1035923583015338118) (lf 136903762026697) (lf 3211535) (lf 14228676692))) (node (node (lf 1695919) (lf 66524816023607) (lf 127558718357668) (lf 3342703)) (node (lf 1253401) (lf 97926681079912863791333380) (lf 130307900350637) (lf 13087473688)) (node (lf 53330676293657) (lf 1695943) (lf 16980484285) (lf 12885426230)) (node (lf 102815948431523) (lf 1810525) (lf 3522845) (lf 13422420040))))))
set_option maxRecDepth 524288 in
private def p2487947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cc3d545bb8b760002500c0bf13ff103446249f980ae24aa310c43f0b2117de356862080d710644fc405980b201aa2dec129000216f42fb49fd8ad212ac4fdc5a30f29180603985dd0d3618024fcc0c30c2d27de06182688cfb0ffc2ba45e38cfa178a4fac36707310e5e2a8896280d70e5c03549f3838a07aa18ec2ef063927c62ab873c93df0c941de469181ee0efa2e4c5c90d2127b60e3847e88fb071c23e49eb805611fa4f4c4a1095620224f3c36b06ce0cf2484c05b023d094e129890893cb15542ab878c93c702a413449e18aae1dfa4efc5570ded27762ab879093b71294237419b83361a424ecc4f309e221824ebc57b13ab1a9432ac6930caa0e724e9c38b0a8927460ee8531092110f62ab878e887310f41a584388b7301542dc461784d2185c0cdc19b0ae9273e076843f077d27360e6847a8c731a3431c49cb80b607a22eac68d0ba92726295848e938f21442b1879a937f0a0c4df490587161a8648286a0938b030c462c269118a0e7a4e1c4330761193620a8574868b19341a249c189ba16124dfc0bf137b043c2f8c5f10cda26ee30d826893730f7c2b649b787be24924dac42107f9225625284e9112a15a24d9c40d0cb226a2480c38b0ad2240434849b1854609c24d7c67508dd26b6486846c9357016c19f49a9881a0e7a4d3c0f101de22924d2c2f908d9268e1cf86598cb219b43548574934303b421f83c4933f15e449bc937073d26761ea8924932f132c263899710e9266e2b9899991aa15124cbc4e910cd2656263847e932719d4236499182ea118a489c5710ceb244c33a498f8cd225da2f9c4e90ae517be34985ee8b9f173c2f9498d847e0a2448b498b85061f4a2efc5df00e526261448987847e25fa4c2c06f0439260e31982da930321bc2b0879a92ff05e448bc9170ad125f6256847a92f7238423149798b5221724bbc38b08c5192e325834492eb05cc16c49638aae1e6a47fc1ed0519232e47f89628ca7232c3294973899e25ba4b8c2f9094e11d24b7c3eb0ad925b60bf810a92d70f642b64969899e20424b3c40f073d259617c83a092c70be41d24961838e11ea2e3c4a50362171a0a4c12102d2052230ac0bf0741171e13386150b8e1a3c2b44115822a0782450c8a10ad1257e037821e92bb15a4085869712b719b42f84959861611fa454c8a90bdd255e30b85c98b921a942bc49438966250a4aac945039a079c23d847f06da00ac18b4953864a12c42494951847e13c44a6494f8966078a4a6c2b30ae6252e45782d6929305fc312c8e30ae50b1e03982c70bc619f43124895912a15ca2f3c4c70b7307340f340c78002031c2dc869b0bcd251e18384b108fd25160e6831308fd112e22583bc918f231c3104943837a11ea4a0c24b010124fe06e83ae927b076c249405380a60c2419f43fb8aae1c72116c095045a02020cdc6930d4906560ca80750335058e0b183fb08ad24ee05f826892730acc2ba88af05b524de35289358d261952499c61b0b97172c32c83a292570934495451f8a3e14f2324c649068924c6159828e8bfb172c2fe492f8aae1e2a496c2df0c56171c32983a0925706e40f0492981b20fd621983ac85970fdc1fa845e85930b241658080834707a40d181ea924f10342314925899e15b2491c8c507412486286847a8bf71a8c2fd491f8a0611ea48ec1c3123709440f5426f84de235e46b861492330c941e049178d22172431682de91af171c46b491589e615ca485c211121615ca489c6850d4d2446008890f85de0bc419f490d8cea1a1432b45ff8b9e17fa485c6a70c131a14304490984920202338c6a30ce1241e33885c70d021512482c5c70cce118a481c341067e0d9418e490188c6172433445f5889a0efa2f4c5e90d3a17d247fc46311b3236432948fd912618aa302c69d0c0923ee0e187528fbf1f7c00848f987d60f8441f48f7860e11e2339c6930ce51e863d086c1002123d60e5827091e7172432a83a491e3037c1f0811c91df20dc421859d107d23b61f583d7109923ae26481cb03cd1486290851911d301cc1a285df0d3a1922473c3570875239621583ac91c722bc16f48e18c6219ae336866a91bf0f8c2b648dd88ba236e35088d98d46199a46bc62b05bd2356456868091a7131c23d48d1881e05e422e416189661242051c161014603ea467c44308b92336134861d8b9e1872465c6a30bd9232626e8572918f1ab434f48c5916e186a461c0cd0759230620c85748bcb10641cf45d180e601342ee869b0ba1171603985c50bc922fe20a845c80d701ac04c48bd8362099a45dc3d9100522e644b86a4916f172c32c48b582fe22c2459c8af05b122c616c8575115f18ac456c6a30d4122ae2b087848c3f1ab430f48a98d2618b2453c141027a01840928123114b000403985bb0d3a177a2dfc0010b7b16fc2de48a38d0a19d2450c68f0b8e1854134489f808a08dc0f246338b9e18ca44ec6a30ca5226e03a8077059d226600083450b7a1a3432548978b92185a2e1c0010b8a170a44ac6a10d461a3a449c6a30c29224603982450bba1a6c307488f8f461ebc3d4888d85f20e721aac3550021222e1c4841308c522263c984a10f29221e18383aa893b127442f84a110c11276252849d10d122163c884a50f29220e3da875910e20acc440c23f05ad21fe13c827f0eed21f613c827d0de9) (ReplayFast.packedGroup 6 0x11fc23d850b00b902861e083bd02ca028407d48e191c2118246cc40f0fea236422e4aa98a6a2a2c23c45d980e617640324aa7897a15b2552c38b08c12a8e3d58aa18ac61df254fc2f308f12a7612082de952b143454a4a9b8b262a5c3dc4a9991b20e7254bc55d0ef92a560e3853485830b0411d82dc952712f42ac87b095230c7c0228334951f15743dc4a8d861224fa391c3910e452a2e019805c8be317c40854983930619ba506c17901862832544c4ed0a7d2a1e1c588cb817205d420788ca950b158c3d54a8388da24341ce4a8182e60e7c329810a8ff3103c1c581790ff129fe0ba810a94fb07240dd87a08ff3118c3fc854494f30ebc12e825b14f129ee1e483ae923f130c48f4a7986260bba2bbc57711aa150253bc2bd02e20b6253ac0bf04f627fa4dfc17f137d29ce16d854514e317743174a6f8172250620c8937926e2302491c23f09e20b6c457857284d70f2c1de401b8176006408785ed1126227413580230c29006600c801b1245095612a8940942b12f44368a150b3a156443d4923924609aa0aac13d0282055403385db0bbd29b631e864a939f256c335810b139e117250ac0b910b605d420784cb099e131c439880f142a2192535c3ab075a00c418c4a69814a03f2471c8e30af5299e2b988d50a7d299612e87a094c7228c353857294c315cc46a853c942315cc45c826685eb0e9450882f511d123ce05c841911e6230252fc25d04b607440ea862694bb09743134a5b8e3a038433d4a59881a23cc2b84a539182236c5294a5784ba096c3414a55872205f44934a53871605d449345218a8a14fc1c883890a412946206838b0ae20cdc31186a4858b103445a42c3858a0b0c2e048f391e61a92522c8191489293e0fb820e82a305440ac845c94970adc52582d8949b0384067864e9497053c1474a4980da0532517c27104ba096c5174a4784ba1a12522c6d70fca23a2521c17b05bd290639682a70ea128fe15182a10e3128f620b84ef0ae10dd61ba837908b528ee12e867a94730bac1ce4a37896211ea51ac1731319286e036803489d7284c50d84eb0c6d28ce417800f001200343454a318a06142c413800f001200340084a2f81c21e82516c17905b128ae2dd85bf0bbe14743254037807200dc0864a29854a0aac390454386ea0dec2a14a2785520aac38c4a2586ea0de42304a23906216643df435d873e0d741d04a2182da0adc16c4a1f8a1a161250ec16d02b2042a50dca1308ea0bf431b4a1981c2285e0e78270941702fc5054a158716232a509c4df08dd2846200839e941f13f42c248fd91fa099a3ddc7c10f75282e13482b914151bbe00486ee941b235c1344a0b91fa0b624fac517091d269e338864092e319e423847d78ed21f5a4b3c17f02e61cb24aac789001e0024006867a8ffb22743fa47f98cd61a1a3fac0b912cd14d6257847a8467123c24982330a691fc62e1840108160d123f5c66b08c51f9e2e685dd0a8a150c26e851708f2123c179831f06611f8e1ea84bb0ad91f7e07682768dc7002437147db8b56164c3e947d7801e003400486628f77003c00680090cd91e0e07080cf0d051d9627689708e8b096c3454723871223a2303c0010c0e07ea37fc5630ed91836306862a8ddf003c00686468dd7100419146e3801e003434146dd847e151236cc4af0dab11fc23d836d00b91b46297848e8d930efc4f246c58476138447446b78b8a1992359c52f09b51ab6130825f06a51a8e1b8836d0761026602780988d3b047c08c83cd01f91a6e12f869385de0ec20ffc1fd03fe0bb404040118dc60042346c6d90d251a2e375868c8d0b1ac434546838dce1a1233dc6bd0d0519b6361867a8cc71ae4336464f8da21f7a324c6d50cc5191e359864e8c8b1b7432446438dde191a313c6b70c890dde364864286b31b341ac42f180860bc2193c37f064d0ca61bf832885db1b34313403b86ee0bb401d43598d8a0d62007c00f06b100260048358801b00341ac40118fe20042349c7e700211a363fc80108d171bfc00846858fea0042341c783002119ee3dd80108cdb1d9400846638fc60042327c723002119263f580108c8f1ff400846458e8a0042321c7d70021189e3ed801086a70d4c00842f185e200421a4c34900210bbe17780108bf3189c2fc45d78c4e175a000c6630001159634685648c7b1a3431e46378d3a19222ddc69d0b7518d634e86368bb71a742ed40738d3601ca012c6350049182e31a860a8c471a4c321460d8d46188a2f0c66d0c8d0d8e342836284531a1411445dd8d0a1a0a2e6c6850c89135635684d48acb1a2c2b244d58cf613521b1c64f06c508a6306822880e7177403945c18bc201ca012c5cd004900062e08000921f00e44d3490380122552480c4ab120123ae48789028ba300dc2e84525896611f2029c3e100a5112602d88ea87270dec292437d86ea0e4a17fc2eb05fd0c8e1bc8448809b00dc026404b806e012a01dc03b064503d601c80f4862f0df44fa422d870608b202ec2ef062d00f601e805c87330df41cc40fd807e03f207dc03f01f514ce1c1853283bf01040ef44578702115a18ac2ef06290c66177831886370bbc18d4535870614d2193c2f1064d0ca6178832882c70e040b140a3807e028a504c0c31345281e192848e93570c944d545e38bc601ca502c4b308fd08d60ee82349407)) (q (ReplayFast.packedGroup 6 0x8dc0f5805503c616742c9859f0f6226dc54d8ab9834a2a8612e866c953709f411f878b0f1e1e6439e8a9794de26cc38e80a9151f0a9c13847b3815226ca3d8c7b10f661dfa3d8c2830f612a1620a817511b929f64568914911f10341ce47b38ec609ec37d47b190fa1d7a169c73d047e1e52110c18105a60a340cf822111491eae05d8047021d02460f1809103cd1ea60bc841511b91e9614182d88f471cac3cfc55b0e711e760e681bd05e2124a3b0c55b109d1c9e44982668ddf1c9c377473f9532116a38fc56d0e720f2c2ad872a8a1720ac27e850b0dc51b0625f83250929138e27185728d7f105414380b70c2d1026204857482bf047c0af811c8d43155c3be467d835a16fa256c4ad08f1141e128895e88d7141c4b042bf895a2722042c089010a1182098c13107f9005e3be87b1002e09f415f879c888f1a842bd416f8716174200bc77d0aba1ee400b87b90b3e1e7200bc46b0f4a1e7c35f8a9b0f6e1df4360816f010e1ec40bf8237008a005c22382bb057a01cc2ef86ab0d52176c30e85ff0cd609a43b0859b0f6608fc39f81c315ca07ac38f84cf082a1e8c0a080471116019a223ca9b0f6e1ec40bf84590efa0b642b1862b0f562a4c22387a8848b01cc16c401782de005c3d8817f0d82021c3be87a5048a1aac35486330cd629dc16c82bb0ba219f4231838b15ed19f6054877d15361edc1ff840d0f522a14307c3cb075909160548a9b0f6e1df444787a90ac61eac1e5867c80e70aec15e85c500e6183c2ba840308222b241a2824509cf139c2b9488f95362b843db46c195361edc360862b115a16743d6888f15c21ea2447c77d111e0f2c542488f8b3a1eb42b68a9b0f6e12642658ab9099e1ecc4cd838b0f451b063d881c108d716743d641c182fe0b7a0b7c16f15421eac0e0846b0f5107060b7859d0d821ee20b7c2bf0f3a05bc3d8877d0f5a05fc16f862d0bde070454d87b7057e1e743d687b102fe05bc44787a907962afc54d87b70f6205bc15f879d0f5a223c3d48a03879615b2447c17f05be18ac4568ae0857f2a5c2cf87b88383280c086416f8efa2a3c0b787b103821d8454d8a010f6d070655087ab02de08dc4ce87a3038229f43ce846b0f5a2bac15f87af039607ac4f58af0857f2a6c3db87a307361df44478ae90f660afc2cd87b895d72a6c3db84cb098e1ecc44787ae88d726743d18a9b0f6e0f442b68ab509322ae433a87ae83831ec40b78aa10f561df40e0879d08d617b4087817f151f1eb42ce8a8e88d726743d18a9b0f6e19c454987ad07a215b455c846a83831ec40b78aa10f5626743d18a9b0f6e16c43d681c1021e17b4549c89d135107063d88a9b0f6e05d438f81c10f5e16bc44787b294fb1ec405480b90e3e26c412e8a7c82df1ea40b787ad0b3a2a4a551c0ad0b752a4e3dc87a90f5a1b061ed8a9282df1b043d880ff08b205bc3ce8aa3156f0f2c4db856d0b3e12f41948aea82df11643d8817f136e1e8c0b787ab088f0f2c579416f8f622a6c3db817f02de1df435f879f0f4a03cc08685ed0bde22b4316866905b20afc3dc859b0f66090455285730882111a362c241088f13bc362416f956e1eb457a8aa10f560f543d183cb0f521df43d880f102de04342f7866915361edc2068aed08c6111c1c587b915ef166c3d94af58f622adc3d6816f15421eac579c7ad0ada2afe25e84cb157e1eca55bcaa10f561ec455b816d0b621e7255bc3d10b6216b42ce879d0f661ee43be8a9b0f6e2ad43d784e9156d29961348ad10ae928be0d3847e83830a8c51781c103aa2992578c25b14c92bbe0bf8aed881a1172575c3cb04d60f040508165075a0fe422b4ae995361edc3d482c50f612b9e338846c815f02bc05e85ba934f11b44d38330921b24344d2446b8efa12642b584c70f5e2694236846f08d61ea2572c2a7145d2ae654d87b70996131c55c87b28f631be43be85630ac21eac3d88ae387b22a9a570c40d0ae92b7e2ba857306c2100c32548d5913a0e7228fc57111aa147a56ec2d705be29dc15d818111d12b6e25a856c95b312bc2b64ad782ca03f256ac445088223a2569c41513312b4605483ff07592b3e2ef85bb015a09a2566c4f1133526664cc857a959713c42bd488f85f2129c19584e908d20e6c20689ad111d1386270857295931b142b94ac7817e26a246ec8dd0ae92946015803303cd136632d861d1275081e0e2806d043e085c26c8206917f05d445f4523915a15ea28dc40d058a15d4354866b0b12117217ac38b081a15c435286a70d5224d42ee866b0a7a295423185230a3604140b782f4820f13a417c84a714b2041c5284a93952615b2562c4e9094e266a561c667115a15d2560c3d10ad92afe24c8a9b0f6e1b0426784c70f460ca43d784e9157e1ea41de843f154a199c33888ad08da15ec17983ff07552afe274838b134a249c3358676957b22b42b946758ae619d44d24abb89460c8419a48db8ae2236c22d4ab989d21eba55ac4c70ad91e8613480a9075919f633e83ac8983130423f446b85e60ebc05480d301be039c07286f90f421c7c0ce846b02e62a6c3db879f0f4a2adc3dc859b0b3a1ecc3d6841515692ade2b982bf11652ad601188e30af6090411d86ab121e173c085446b834e0bcc26e846b09021eba559c0df075d2ac6179846c955f10342bd4aad80ba142c1b585849557) (q (ReplayFast.packedGroup 6 0x2df638a827b0f312dee17c8ab096f321a42b0879496ef157c4254b758f9609f43c94b738f0a09ec3b34b718ee609ec3c94b6f8f16158441d4b6d915620225b5c78f0ac221525b2c99f10712d7e3e2827d0f192d5e3c7827d0f8d2cde3c5827d0f852ba611f84ed14e705fc1c58a72959b21b42b0879884db06c413641e9883e0ff20d2c0bd0b26167c2cd859d03d21ac438087150df61c44385838b166e2d5c38681cb098e2ba455a8b5f0de209741538297159a128c387853508fe27441b68aff0a2a076c368852f06aa0c9c1db85910056226c0d24b5f871610540bc8ac308c52b3637d8715159a1bca5abc0bd0e020e2c25384e916be1c1c22386f101ca291c1538b570de5111e20a8179088d2d7e1c5840d133215ec16a86a90cd6249a59bc1e9166d2bb6218842300112aee1d783ad05e60ffc558c91308d926be1d783ad06d60c620f4c59f03d21ec2169c38b16c107a60f484bd098e15ac24c859d0b36167c2c9858715762d7405e8b5916be26bc13e878f05a61e424d7c0bd16b21f1c3e4838b09d22d8439081070ae61f0c35280e50ce61c8e55883ae83d316742cd859f0b2602f43918aed16b22d744d78b650f8e0e2c361856d017a097412d866d16d61f0c1e58945064e1f143e484e9094e07a453089f50f952dae1c5840d020e15d43e486a50d5211fc49a866b05e6249c08283a496d309740708b6784b619b25b2c27d0f1e0e2c0bf82d30f222a6612e825b08fe19ec17983130f16103454c892685a713a41c5827d16c21c7412e82d314b709c412d8a5a85a70a9c1698ac4935f02f45ac81a70396070c4d7827d05a61e3c3c88b6387162b124d7c7c909d2129c4d7857296c305d420a844696bf070c0e581a7017a2d645af87cb16b61f225afc27d05a61e3c3c88793071613a4253890716292d763cc827d0fa12d6e0d38b1696b31ef413e878496af08fc5624b0787162b3611f8acc95ff078c048825695db166c2c38abb95fe2cca391c59f0f6107a6251899b0ae608dc35281eb0c46011455d402983c600a40f4404f849e013c4f940bd8e462c1c05e87b10b3e2bb2391cb0716ae09ec3914b57960e02f44ce8af50ac61d7a5aac4f10ae52d462ac886c968f156c4224b4596261c5a583cb07017a2cde2cf8b0996121bea1ccc1cd03d50da61b4839895d3072c523825b04ba11fc0188684948f09c40dd81c9148d02f64ce80bd13531c242b186f6817b02f44d48ae9166d2ca62c987d095d326a405e899d136e2ba4577cb290f892a860dd81c915412ba62cf884315de2ba4138825d04b629bc32180e10e712bbe12e8a97837607243214a5584ba293c12d868c949f03845a449a98aba1c8e4ce8afc817b09f405e89b70f150d6e28b8540817b02f45a241a584ae07aa05ecb510b2602f413e8798817b2d5413e8b47034a02f41ad81c3152d0d6e13e873c817b10340bf84f1133e15ec35586a50d5218cc49a866b05b628e44d4839d14aa28944938aef017a0d6c22284410e46096400b4723881a13c42bd86ab0c160ad435d85d9149e1c8a5aac27d16a9267e05c899e96ab24941f2878e96a70f944924b5185a2156c57247fd8ffa18aa5a7c71d05562d3612e825b0cf6296c5a4c1c904e12d1e5a38b491697156c5994b4996922bfc3884b4996920b442cd8ae50e2d2d262ad8b47933a1c2443e8b4584fa2d0e4ce878c968321cc2c98874863b0db418e4b3f8eb6164c3ae4b3d8f8608fc3a64b3b8ec221ea59ccb3910851d563e5823f0ea92ce62ad8834966f1f6c3e8859f10f52cd659a85af0b5621ca59ac7cd0b4e1f42599cab90fa62be62cd87cc958f16b42d887cc8cb3103432c8ac690fb1f142d7884a834b21f40d287b10b3e2be45764b2f89d22c7e2b886a5126a26a20d2cb1f034a07240dd84cf165d2cc63e185ab10812cbe2b683df04ba193a596c3ad0756034c1774b2b8d4a245258fc4cf0ada06940e1887d07ca0f5458f8b2b04fa0b4c2d3879896572c642d587c50ab61f6a58fc1c903762c7a594c5630efd0b4e13e82d2964f15744284b1f963e09743244b1b96361fd2592c5bb03ea135258fcb1f16470974346499f8832267a58fcb1f04ba19b4590c27d0cf52c7e2cf840d1366041446e825d0886190a58ec78b04f61daa542c44315092c6e49a86a515c1236622188d89633213c54dc5630f3123660ba88d890fb2a6c38b887d0b361c4243eca9b0e2e06942cf86fb10fa1bda58bc4e914c62c562748b109627157437b4b11893611ba43ec87d047e070c3794b0f8ab61c22584c87d0ded06960d2899d0e122c3c2cf8b08961f0694267823703d62674384805503c61bec2af870f03b61bdc342825d10f92c364d9871496171c24584c55b0e2d2c1e38b8a9b8ab62674384498b93161dea0d2c1a515362ae4582859b15c92c163e68aff84fa1e5255cc59f0b5e21d254dc4cf046e07ac4ce81a500aa078c57f8a9b157216bc57d4a9b933a2a6c2d7877504f61e52581c7c70b5e215a580c5af10792bfe13e8afd8ab61e3257dc55b10952a6e2ad87c4834b2a6c267823703d601540f18af9133a069412e855b0c912be64ce8af78ab62bd63c6827b0ed92bae2ae8aea95e715743af4aeb8ab21e4a54dc4cf046e07ac02a81e315362bac576c77b04f61e6a575c1a504ba190a574c2a314de1ce2572c7d3157f09f43cd4a9b899e) (ReplayFast.packedGroup 6 0x2cba0a8c90d0a9904165c789350cd2196c2e7863304ca041405f817f058225b42c4801b021e118c0a8824102dd1e264e0846c8e9715642ae855b0f121d2a3d3c9cf13751e263c98769897a280a3a5caa710911c161e488868bd3069c26e85348253027c09485e901e90c2e18582ee8b1305fc5c7865b126a18cc334845d0b120b72377c8fd05bd1b36435884d101a254c43146cb907e1cd421988768d8b210439b8431084628ca301c433084210bc377451f909e183c420438385e628ba1c0c86b099621a203ccbb710562ee403c437f897a237a03cc079176620ba1b9c17f13190d46179832186422bd21a7c18115390bb6061839e859f07245e2407980f21b320dbc8ad14c901fe1c584a3081a147a03cc0790f821e242cf82ec80fb0f6455a40018002180c0db407980f201f403f82d1059e1e241c083830b220bb203cc2590f121da441380790f4e0d3c40f84e90ae61aac30e86330d3e17dc3ec86cb06e609e4159894d04d22ec4525828f048208ec01081ad013a22921a7c34f10462ed4366434f8ac21e221a3c4030d8901e63b4807917750bb62ae883280f30dfc1c0878904f22f0c03c8bc105b2155c2b1882b102e167440d83c502fe03dc3824079904e1e245e18bcb047e1d2c13c856f0f12209c29b834f06a20d1c2ab8561178220ac41182d90b3a2ed412f881b0a260bb40bc81c50dde0a6c03c4bc38f12209c31588ad0aae15842b9882b104613a45e14bcb84f22f0416b4bc981c201b40a5441b89de106c2bd4bc781be0f8c53c4bc581b609c24ebc2f909d2275a4d8c0d713612f0e40f8bb5895e2ed248fc1cb123d2f061c0838306d11b365db882a84330acc51641ff87fe161203cc6cd069e01f403c8351068e0b5c16c823702f2086410f86ef00da07fa5dfc0a9034e09c25bfc1c516fd2ef60e182709227244c5814827904e2edc415859b177720cc5dcc55d0f112ede2ab8788976b0dfc1c1848e86d30ac42c8431d8c6e08e411e85de81270c7419e88eb01260da2483c4a70716241a5d9c5931065234e0de88d2976309e41334baf940626e40484bad8aba1e625d5c40d11c52ea641e87750e22280442b4ba790c621c42748876974b13a423a4ba3860210c41d5426f816e05cc1374ba187b20fac0484b9f8fa616743e34b9d8f3616743c74b9b90f22e6642c85a110e12e5e433859b10c1239e1a688e6972b10842178954972703445b883b097230f7c4434b8f817e0e7a2e4c5c90ad12d3609b8b4c97170c4c1d84b898b7e2b7a595c89716552e0620683a496e7168c5b94b7f80da087a5bec1c90cf52dee2798b7a96e716bc3cd85510f2d2dc6218842312a92d7e0fe821696bb11343484b378bc617ac07a4b09880623a2300c5d70c7d060e300818295db097412d8a4f0d152b561d68aed135d2b261de80a102ca26bc00280fa8a4f080c27d852709b5271620789c4826b04d41fe4a8181722a02556c2831275150e1208ac88a43150c2904a2b86f628aa555c2eb16110c6e556831a94170de456a4019818a0062481c0071555081e00382068f3b0a0c50544c98992240a284c4b30f39141e28485068d37098434d45498a922cda581c49f1349130607f84c08a072b1c58144ad8a0612b2526c0e5149928c627e8a308dc720ac3714af184b22bc2194c04306511ed600b87b48ca7194c3fa4b5985461ac2540c4191501179e02885e716af07ac11581de81fb057c07e4b1d82fe08fc4714b0582f225da53fc0f314fd2bde20a857a95eb0e2c251833095cb0e2c1984aa989e20b4a213c41d084e003a238c2fb036a11c2291c4f10a4525863cd8563133a2142358c25d04b6293c321408d893e11ba045c08d011615022dcc0e30d05153605f896486730f1419c83be805300a40f181b90d05132626485b8888712cc249403f807e010c1e04327891e08cc1a684d7155102460218326807b024401e81e685eb00ac0f5428781c6198a083c5ab101d041607f8107017a04145b94107820e09ee13d82870f2d041e3bb82810ebd041657980ff0f621ac42d5854d04f61e1c35d8781020a2dc4251855b15ea280c58e810705ea1e4426e84f112c21cf2082cae501fe1ec42d5854d04f628ec2b886b107161a9435489350cd6116c2318443020a2bd4501839f16392b9613d86bd01fe1ec42d5854d08b2103458e8ab715ed28ee274879109ba13c429a81c70e791ac625e855916e115365be877889831ec435884c1034a02f451d8007039215345bf84c715ca2c142da847f120615b4015831107a207ac193822b03be123c23d8b378426135c28a4b058afe2732572c4c7039209c4465c03108fd15363d88a3b09822c140d28ae5017a2d642a684bd16be2d742d48b5707162e044658b8b166d2e065a7827d171228a45274b5f897a15b4572856f0b6a0f445af454d834a15345724a3b8f6206945728a3b16eb15743bf4a3b84fa27ae12d8a3a8a9b15645ba44c1834a02f426585af0b4e16b45c087b116b22b945ae8b5717162cdc2608b8d16fd130626581cb0a9a27ac26584c108f6141402e4b8d881a15d4352888d926a22325c5ca0316bf156c5af4b898e3a09f43904b8785f22e164ea8914871b0e340c08462961f0f2c5874b8389c62b7a5c0c1a5168915360f5854d08f52c2617b82fb11311ac636186bd04fa1ac23d8c7b116112dfe3e4827d0f21)))) (q (q (ReplayFast.packedGroup 6 0x20342538859071605fc37280930fe21d6448682690c36225c4ad866b0c5a09d4085490d81c6203443b839b015202dc39a86cb055a270c2c282f309ba269a47bc0e3119b2134452c5630f2d1fc60d8823f0ddd1fa607180930fb30e5c43c47ab87922e8a3d3c3b10c7a0bcc01d83308f4b12c438283c9064a279c21d430d86260c341ac800d001e0bba3a5c9ff10ed1c9e41f884d078e1d2a33ec8ad0e4e19f45c146db860e1994435855f109a0f2430bc705075e0ffc05486168ccb12c44a388f7034e1374508465982fe0f241838705075e0ffc05487a68bd3103458f42f590f6219c421887505ea21722c5c4df0fe1091641a85630f15038e04980e306f6091426cca65173d0dee40b859f13010bd640d8810848b024c07184bd048a13642b782f50b3e196217ac0930f3629d44214245952a280c2cf8aee81c7024c0718b9d0ac20bd4122886f0b3621a2122c2f509b20a0c2b380e301260914477893b112e1a942b984dd0c3622dc25e856d07ca18541798479172e1534408859b10150bd626c82830ace038c049824511de24ec44b86a50ae6137430d88b709d20bd42638a9f0c290bd6433859d10a509165ce8561152a221c2ce856d097a2152071c4d90506024c07f826508b205fc50080e31086204c3ee86cf0f16166c2b18ba9106a09144ce85ef112e20043d5826904ce0e2c05682f5107213a40d68ac50ae616fc120823b0d561fa42e042f589b20a0c50080e30f161f7440986cf01fe116413280931086166c5d48245112e099c0d38563106a26745b784bd0bd21b6423f823705e9038e2b38093152a166c07188fd0f2a280c2b084bd0701038e0498a950b3626dc26c82830ade159c07f858b06f615ac25e80e3065215843ff890c86f71364141858b0db6225c13381a704d202ec33985ef136e05fc50189b3135a00dc1c584e9094e06b4562857308da298411b824104761aac175837b03d62b3c31980450f4a055c086458b81262a5426c8283156a131c33283cb175e09a413388a5015202dc0d3890d0fb214d43688443128a1a8c247847f0082076c177800d0b160e9c099458982b62a9226cc09312f22a7446480ff09b206942cd85930b3e2d0437487d1105a1624436855f109e2674407817f017e024c4df8269118a012430d88970802256c335862d0f3a2a940e08159064608ec35b458981262a7446484d90b3e164c3e880ff034a166c5a0897902fe052c59f882d017e12f4466865b0c2a0bcc4f688650a9a25b226cc09312f209944b0887b1022169c2d587db1682262c0bf814b167e162443384c70a1a071c24182f309b2185254ec093152a164c58c876915992a563cd85610ac621bc3b4885094cb16c42cf885c905f069c4174a4b8a2e13745304a3b856218824bcca3b12f221ea51dc5931467167442d48c99086164c4204565919211e2099c13307f909d60bf81c1069e289416c823b04ea055c2b285c0945f029c1fe43e587aa0f9440e4a0f847e07024b6c93b112e18b430d895b017e05fc4df896d00360b641a782df139f055c11185d09383217c2b087909377229448645e982fe25242f486ee836f224c0db49b38f0a158c40149ad8f22253e2b1884691c305fc47082d8914b1584452490d8f26158c42448fd8f2a235e2b1884a914b157c3c6488787960f6c40ec8450ac61e3a3ffcac907811fa63198a76848b05fc31686a5069e09140e0451382060cca071c6db112e099c0d38269015a02dc05d87870f021aec38e879109d222f40d689490ae61cf42dd8237048208ec34f86ab0bbe17dc3198a4b0f6a097c14d82610cf601b410b821f0406144c5b880e28db718b435281c10ae615d427484ef08061e4440e86db0fd229dc2a1466582fe186c44b895b0cd618b4352834f03820b642b9857509c208ec27783ff08062e443ff8037144a2a940ad85c511d219943c0856306451ffe3c287ff0d8e1f5403948338716186c44b866b0c5a29dc1a782df047617143328aa508c60fcc191465981262e7c3e886590f8520be26e847a8a4f149c131482b82fe186c44b895b0c5a1a940e082d904ea01cc024810c904f09d416c407980f22b52129c07904a5109e03c842684ab01e412a400980f20022006c0790019003e03c800e859301e4164408180f20202411c73d0ac61d3a40fc23b05ad206e20689d6902f1dfc2b087ca8fb31c742b1872a8f83158c42740e381c60c3c1d945098a12253a3cec0bf050625b2049c55d0aa2024c3cb474b815202dc47287348b13153432d861d15590b061d5803107590a7e2108105885e1b8a049c55d012604143cc40938aba024c2ad878d07961e2c05f83d113661e3a082c55d0126156c3c683d50f0a0f443c783cb0f1615643c987870aa203fc13285ab0b4e1ec43bf879502fe04140a5879d07fe1cf43da8a95053a1e442c284a705f2153426e89ac82c714240a8c4c90079024e2ae855901fe09943a587930f16024c2d887b10b521e6449d88970d4a15cc51d85ad0f29024e2ae874b0f1602fc3c7809313661e62049c55d0e961e2c3c785590f2612f42ad878d0f0e15442c380ff04ca169c2d587950f621dfc0bf81050f3a0ffc20787b50e3a0a7c2c284dd01261e140a5873d152a1e442538150829708fc46b893a81270a7c19283bd02c60b040498055067e00c4017814a8583283c119416f881a) (ReplayFast.packedGroup 6 0x11645cd85970be621da07ac93b112e1a9430d88b70036038c22c80930c2a0bcc2cb8877173615cc26e84f10a4a1d62005c09301c61f6407f801b0252155c4f2844d0b2e0f1c3648799077a0c9407a800b0f2222542d08794801712cc0b1800b029503d62ab89e5089a0f1c1de83250f0a1b240ed848b02961e4425480f50ad1052e4a280a50cf504a604980e30fb203fc00d87cf0f2e158c426844d0b2e0f1c1de8877064a203409485170a56123424488710296218c5d384a70be61aac353861d0bba2ec429f81a7046e078a0a5c84d078e11341de832502c6002c080412981c61e5c00d80930fb20e6c2cb8877029605842d0886310e204a42f9414b8736038c3cb856301261f6400d884d089a0f1c2cb8877077a11640ed848b0202218c09485f3173504a600d80e30ac61aac30e872704d10406426844d078e0efc4a280a50d0503d60db868e8177165c00d40a781a216e201ec5010dc5006e05385570f1e006c0538557007a1fa43c580bf118a1034080401b814e155c3c780a70aae00f43bf878b1276186c45b8615112e18b4335895b017e05fc4df879d11420b7c00d8a2505b20cbc04389ce814f00f43f480e310b220fc05f812901c6216401e883f0fd2029c49d861b12b61e7407680bb01fe03d419483f1078103d60718a0110ee20a4195814a814f038c3f4803d107e02fc42c80f5014d109615887de814f038c3f48859007a20fc05387ce857f109421a86e2814f038c5008877014e218c414893b0c3622dc2a6814b92da06d2053c0e3017e029c094c7cf01eb16643a540a78966038c0bf8a0110ee24ec30d88b70c2a0bcc25689ed10e2052c3ac403d8fd200f405381290aa603d442f859910da225415f43b7965622f207ac129014e154c01e87e901ea0afe2d1886881eb029c09485530fd200f442a859910da038c05d80f5101220843f683b513d20e2c2b488a10d1e1a5c05488ad0bc215d427083ff0f4e2b7a13ac4fd0901089613480a9157504a607180a70d3502ee05d85530aaa212205dc84d0abe21aa053c0bb0aae029c01e87e901fe08940948791112a2dcc3ca41298aae12cc094878513fa090e34c868f0c3a22b4133882f0ae5089605d8557007a1fa4080c5990f3102ee053803d0fd2038c42c81010b320b442d180e310c621dc37287f3076a12144388ba70ae61aac352861d0c4609a445e8267015202ec05b80ad035a1cd42e185bb0c7e184401d8275101a0e2c2538ac5066a29840248225048509d61e48325097e1eac1d686d108461b8a080c0e301fe04a4406859910ee1e5c08085a310e1040625980e3071604cc2b9869f0d561a9435386a90c3e187431185dd0cd609a413381a708fe0bcc080844309220c7c28b8333113e1502080c2f3096625140eb81db0d060294080852f091a0c3422883c482030e2c247831f0666040c0808aa5147609da099c4dd09e211ec0e3875882530f24192830701420eba053c9e511ed00f601e85570efe00f42ab8553014e1e4a07ac3c9060e185a053c0f5007a155c2aa87e9025209d425c852b0f1e1aec3c087870d7e1c745038785014e02a405d80ad057e04cc3c842bf895215a433e868e826714ac25c82bf08d625144e8849103b619ec1d98b7117260eb418683b702650ece27c86b304c2081213ac0f5007a155c3c786bb0f021e1c3ca817f112a1e443328785095615a448089170d321a3c34b8411080618cc456866b0a86162416c40f581ea278401e41e58a8a14f423782370a2e069c24a8a9103c903d601e80f50fd2155c2ca879881eb00f42a9809302520ecc436885510d205fc2698329101227a413a85691202245c05480bb016e02b434c83ff0eaa1cc431980f50761134e2a983c90cb2127445080a9016e0fd439843b38aae1e3c2ab87e9012603fc0bf87990f2a0ecc3c284ab120215a44508917131a0ffc34c80a9017602dc056873d076218cc38e80f5855a287c17980f505b10ece1e48325097e02841d686d1172903d6111817f0ad21a5c3358a250d32173c01b868f0ce2155c2aa82410766056c2f186610bd60c8c07a83f3021a25dc2e843b3954a1184403853908d90d861b088610952202a1b0c4ab094a201a0abc39b0c061b12094c9e5007b038c01e869a814f05fc0498269137a184c30d8897009217dc4ad862d0d4a042c0e082d90ae615d4326815704460d8420182c711d204a42698290807b1fa407187cf10b200f447b817f0dca1fcc41483b3097214ac3cb86db04d2099c05d80b7015a069c39a80a710c622f40d687590b7e09445c181eb0d56011431985cf104e0432053c52b097225144be847f092213e418681db084611441fe80a70d051b6e3cb86e50fe620a44158a0710190ece071803d0ade16da180c3c90db60c9425f83bd10c61b4422885f30dc61aac18089e70c3a278c1d9403d807a038c34dc86b0c7715843cb427584d2186c4ad866b02162684552403d8fd2038c43b803d036b1654438403d890a038c43b88590f9e05fc37287f310521fa404980ff11ee0ed43cb890d101a00f44318275106600ec5d882690c7606b40da8aa2807b038c07f8877121a20343cb83b502fe1b9c37288290736024c13284b3106625145d88269034e02a405b803d08f61b2c0ed850b0d36098c2288a2e921b0f2419284bf020b0ef405086d108a204141d6427581c6)) (q (ReplayFast.packedGroup 6 0x1e205dc4a708da0bcc17c83af107d01e601083f100b221642cb88770b0e2e6c04d87970ac621342b0886b0f9e09e40058713064a016c18089ab08961b4447583050dc501ae07b811c80b3008404d88630f2e158c426856110d61f3c13c800b0e261b9441483f100b21654080813510e205c43ac8201038a046c0dc87350d060ab40ff826280b300843cb809b10c61f3c13c887700b20edc3ac405980421e5c2b0886b08b216dc1f8852b10ee026c4318563109a1f3c13c800b0e261b9c128807900d62e3439a880d1232016436080f903ba020203cc0210f2e158443584590b6e12e41f8852b10ee158c426809b0f9e09e4005871304ca20fc05d81b70aea18ac355861d04d202a450389af000a001c29383af075a0dac03c86e30e6a11440bc859105620b6209ac3f100421e5c2b0886b0ac6213404d88630f9e09e400587130dca20a42ca887102020e6c0b887590402046c14e8735097e0ab42c283ff086a098c09a417184f206c427687f1047e099c0b8818102f2186444b8609114618b410884730a7a134a14ec101073600841f8859510e21e5c2b0886b0ac6213404d88630f9e09e400587130dca20a4104811b04021cd4156858507fe0afc21a852f04c6281c09ac3150269098e07b8919077e203421f838b05f21cfa100c179141a030c2078241047609a430d88970bfa22dc316814107460b641af801f02a904d637382ad0b0a0afc359820106aa014406a8a1a8237137428885010dc611441de831f064a2034253838b05f2269a080c02107e2165443887970ac221ac2b1884d0136218c3e7827900161c4c41f89290e6a05e43f887590202046c09a87b505660b64314862b0bee224c146826903da02a4359829f075904d614e8539053e161208dc57d0a22140416086e3063211444f74101875e0eac06e80cd0afa0a7c34182010d65026e01087cf026a21dc3cb856110d612cc2b1884d00161c4c04d83cd07a620fc42c840d15c21aac352861d126a0e0c5d8409b80421f3c09a887707e21b9c00587130f2e15844358563109a088425982790b0e09941318859173611345ae81330ae61aac319861d176209a40d380a908f611fc1b68101107e017403580070e6a026c08d86e30eb214bc1b488808137113420f809a820312cc08083ad03b6109c297849084c700843e7813510ee0fc400587130f2e15844358563109a09e422c84ad0b6e15d4295869f0d56058430f861d03ae2ec40d3897d0a0a13e437184510b2210941df413580421e5c2b1884d00161c4c09a83cd05a904d601083f10b2a21c43e787970ac221ac25982250eb208fc2cb88590dce002c3898563109a088413c8265107e283439a830b0c56224c5d881a708f611fc481857f026a0c6c0028262861712cc112859504f21b9c4418261026a250c23c89cd05dd04d62be850b08a204d216ac02107e2165443887cf0f2e158443584b3044a1d6411f859710b209e4005871312521cd40bc832f05be069c315847b112615f43d04225838e2482110c4b307ae0c9402d895312320cfc0ed80f70615046e28784ff0dc500861f88021102e002c08d89bb07b22ad44e0859b0b3a164c5bc8b6b159a13a42f986ab0d4a1aa430e86730cd608841948b6d171a0e2c2538b6f158a11b455d826b05e602a421f83ab04d20ffc16a845e844326744dd411b8dee15843874021801612f401086fb12d62bba010c02107e1031e570840d0929026e09a8262804314fc27e84bd0b3616742c9802112d6026a052c11b023e03e402b80808137002c13287b10e2a1c2c38687010e222e342f984e9094e1c1c35583cb0449008629f84fd097a01f42c9859d0b36002c13287030dfa1abc37b87b10e2a1c2c3808711068e0e2c0d3853508fe137417985730d561a9430e893504d2008444787068043008405481a70a6a13742b986ab0c661a7c2fb86af0dfa1c0c1cd83cb0626183c1ff80a501361a12052c19d04be005c1598a2d018e0a3a04dc5730d5219ac34f85f70136029413083bf002e10fc4a6822108bd14fe3f184fc8a7b0aec40f44fd897a002c4d488df048a14f404889b30b262c642c3859b0b3a23f427e8b8d135a27d41c58ae1081a1a9449a839d05e611e44f684dd104608fc2bb453d897a002c4b789a889df166c2ce8856868f099c27788970c5a1a9453b8573068e15d2063c09d018d14e610186b289df099c377889702e2060431686a505ae15cc2ba84e1057613bc58444fd973a158c42244d386be007c2ec405983160162256c40d107e0f3405d42258c3a0892034c1cd00d200d2110c1710441125635586a50c3a24d4133838387060e721f8c3f110f212362ae879687e30e5413d800b15c62d121cacaeb13010cf65ba87d2865f05e4377427b938e078e2ae8afc82c715b4071c4bd099e0ca205dc3ff082a0eb406c87348127264c2f9401b89e6255a005c00b01c609ea005c01b001616941cb800b0036038c04985a510f1002e00580bb0253154c07ac5570f2502ee071869b0017006c07180930fb2002c07a855713ca1e2c49d861b116e185417980bb0f2215343c283cf097e0c9422586d1067a0e544aa40bb81ea002c2ab878b1276186c45b861505e6225c35284b3017615943cc40bb8126038c05d87d881eb002c04980e30fb2006c41f893b112e1a9409480f510c504a607180930fb2) (q (ReplayFast.packedGroup 6 0x58c4ce826b07822ad40b2845706961084535424d899616d2121c99d0f7908d625384ed07161b72110c725133a1caa108c25b04ba0b3c336420184b6031c0ffc27104ba01e20f2c23f037b260c4bb41b980f209c20dbc4ed047e241c3b24191838a06e433d418d848e2d7a0b8c1bb16f9059e0bc84151161052e06d8a16826703e41e1412d89d21dc2094c4bb12dd02260448462823700bc18c411780da295a08ac9af00660eba089c4cb123501764e6805d08f104462af87c481bb169c43d40d9849e020206ac40f05d9033633589768167036405940c985f22352063c0cb01b61a0a062c935131d02ee25783268167032406a864e80f306ec0e4868280af15b425a85b4809705fc28d4029884610c43eb401981ca0fd2005c019025200642ab8057005216843ca85a50032155c00587910efe015c14280290b2e22543cc400b8032155c3bf805713ca002c37b80b30f0a12ac14280290966165c3cc82430ad100a602b80190aae02ec4fd80190aae015c4f2800b0dee02cc3c280290f2212a405d878f00961e6403c84e9071615cc530899b0d4a1a9c28b82370c4619cc2ee89db034e06c439e80c5018e033424b8a9103c103361e686bd03ba122c04d83c1014a03dc06e867a818f076c4958a91092d03161e686bd03ca07ac0ed81dd00a2026c33d80cd014900a605d80190aae015c4fd80190aae015c00586f700961e6405d86bd0966274404d878f13ca02cc3c2838b095600a43c5840d096602cc3c286bd0aea268c35280a90c4624d4088839d05e60314247851714c2137427885250e79031618f83bb066a011408c40298032155c02b89e500161bdc059878509561e3c1c580bb0d7a12cc4e8809b00961e641e68029014a033433d81db1286292c0b040bb8032155c3c7805713ca002c37b80b30f0a012c3cc877f050a044c3c884b3017615a42558795018e14ac0b081db096627942ab83cd0296031422886c8822700642ab877f050a012c3c7805713ca002c37b80b30f0a1e642548b8d0ad21e2c34783cd036d031e063878a818b14ac0b081db096627441e680290cf611ac06683b302e102ee00c82850485012e00c855700ae012c2cc877e809700642ab804b0f1d022e2ca879480970064142855700ae279400586f701661e142aa85530b2a022c3ca8791110a0e2c2b486990d1e1a5c31986710bc211c405d878b05f20d3c02540bb850a0f34494871d02f22284568890081670f5c192805b097e26ac368834106ca255422883bc811716543ca84b3044a1cf411f80b30f0a12ac1c5808a81671af4110408b8ad21f9c34a404b86620cdc01d8601009501a60cd856880af0e5c00c4029862624fa010c16911b90066010869b0016008438986e700320fc42d285a30b322164438887700520e6c02b88631036203402d84bf0f2e158c42688ed064a24644d588eb01f200cc12981ea80af008400c83f10b4a21642cc887700521034005871300ae0634504873480af008400c83f10b4a21642cc8877005210342d1887100161c4c373811b022a0f5c40680570776044c08b80f901ee15d44d186a5018624d439a839d05e612cc4e884430102076c034868280af0e2c206800b00421c4c2ba89a30d3e1a9435386a9018a030c05985f7126a17743358735073a249c22d82f3087e02ec010879700161c4c37386e50fe620a400c84b300a2274402b82c90102059c090812d025e1a0c3da819d03b606f414785bf02c2120c161851709ba022a08ac3f1004200642d288590b3221dc014811b0f66008400587130dce044625989d1014900a6010801907e2166443b85a310e2169442c800b0e261b9c41f813310c62e9c08d83cd005205a40c8818d030e0ba439a8081082a14c42b886a50d5219cc33581dd0d8220341c584a708be11bc21f81a7022a0efa014c0210032002c38983cd0f2e218c37385730d3e1aac2fb861d03fe02a406e80cd04d209b434182730eb2076c12f892b049a00a44fc87b502220b2414683c1077e07b42448455046a02020ffc3cd023e074e028805b135d06b6028811e8267008441f801907e2166443b85a310e2169442c800b0e261b9c08d84ad026605a40c8818d030e0b8c04085310aea1aa433581350f4a20341c5862108bd05c618683ae826b11442c841338042002c389801907e2166443b85a510b212b41e685a310e21b9c259822113a204cc4a2880d014a0e2c066868303b612442848517046e15da08dc0211199040618981d3090102ee0548118813706440c38080810b2eb443d407195f621d2010c0190b3e00841ca405996a221ea010c00b0032167c2d585af0b620b440108aa700b20f641e5871100e21c5202ccb0b167601641f583e305ea156c41a887d108e206c40140798f221e1440d878a80e31c3438587070fc6206c3804059968e2172010c00b0b3e2b6413d83d91689006601087970ac621343e782790ac2002c38986e50fe620a41f885870136218c02c83cd07ae0f4c41f880d10b20be45c688770b2a21c4253838b0032224c44e8671176209a41ce846d08e206b4059858a8033002c320866706620cdc01d80190c7e18f42eb865f009601c41c686eb01090166010809b10c61e5c3e7827907e2161c02c88591736165c2d08877174e17cc35586a50c3a19cc13480a900f202ec406407980421e5c2b0886b097e) (ReplayFast.packedGroup 6 0x721e7c2ab0b2606e215ac7b50566102a0bdc7ad05661e3a01cc6b70645007601c801d056a05ec2c9801c856b15542c98797013f0acc045c2590f69007601c801d153500e61e7803905661d7c15982b50816022c29b85970f1e1e1c0bf844b0e3a02e425a873d013e22241128884813f02e40bf897f0ad225741208699013e17fc09e44b58a6e08fc4c6892d1112221417981cb1409112e09b8b4e81170acc045440b8b261e5a1e7c01d00720d7e1598798807309343af824d007200742c98778849b096412643038aae2d3a09ec40f02790b563ca855710e109363be820f8aae1ed201cc5570eed0076062801d00720836005877a810f021c4de417b8aaa1dda02ac4b5139100e600e81bf0aae007401c82b3041e16743cb4039803a00e410782bd05760b4407f87b102f60154205893b10321f9436b88970c5a1a942708a3d066e150c5218a4480ab05ec00e8039041a1ed416880ff0f621dbc0bf840d0aea1aac35486330cd607045078977046e1cec3b384cf04be0984331805513e5083e3af840b0f1d05ee00e803902f508363bb840b10b105ee07f82d10f620e6c5d4817b081613bc42c417b8b361dda01cc039003a0b4407f87b102f606fe005875e82f7007415d82bd0b3a1fcc37288290eee24ec44b862d0d4a05ea01cc5a10b3a21c200ec259018a00743dc82b30f35007601c85670ade0ac4168801d037e0acc3c7817f081a154c46e8793087e164429585b6837f02bc01c401d8072279401c8289056211342d08591015e0ad415b82b30f0e1e0435d8795112a1e4400e873d037e054c2b441bf85121a643478633115a05ee19b84e1147a23a42a18a4282a71e5444484ab0a5e109c3c28303079e0c940df401d851208fc27885730d5618cc16f8173003902be12c86a0807309643da82b3007203143cd40658b361e5201cc2590f6a0acc3cb82b5056616740a987870f1e05fc20685750d5618cc2cd82df0f2a08fc39e80390e3a070c153825d14b500762b986a5126a1aac305817b063a176c057820f00ca0072057c1f703e602bc1264155882e0b52032c41702a90076107820d003a01921aec28904fa054c3cb42d589ee15ea0aac35f073900e60308a810072106405c88c10d561a942e785ff126a043c0a083a5010e00541af815480c3018416f424d849a0d744744275949e1c620dfc44b12a90216266808480af073c12e8056818b1544025408580b62472038c275053d012e025848c80b3002c3b74057802206fc3ab404b810a2674042804b124a169c1ef80708097015c04284cf1372012a02bc0c5010a161c168876107aa015c02c41638ac620d2062cb53010b021424640a7814e0b52042c0c5010a161c2d4816303c512b61c588e0818b02142d380c4892f08fc0d8826e892b0f1405183fc88e303941538a4914ad0f6e07380d30d050b5612f829b029a09841db424d880e268a042c48d0b0e021402582d50b0e0b4412681e285ab012c16a83db1569054e16884c0809712540a9804b08e112562d680c588e203142ae879481a303441d6438f84820e3c562448984be1222248c2c11659122621588e501a30eac16080d105dd0b5616a815303c603fc24487690651122e07380d3002112261e587fe85ab0b540a9855d0f1615743cc804b8aba0b44260804b0f1d120e0e182a708e709c412d8a4c85ab16b42ac807107a215b4553883b018a0e02038c58716720314038425580161dda0d1c4cd04aa068a019c03305dd054e24682d50b0e054c1bf839482a7054c238c55d0f1510d655a870c85ab054c3838713161e156416a430b81ce034c34241538aba03142c38b450f2e0e5413d879507b22b6a062c0c500162bca04fc153013e0c2a062c55101890b7632f85d500990316062848c8373096c12e87830371031621a82dd0ab615745a78b430b5205cc3c2878f0fea103c062446b91961b5221ac5370aa215742c382d1072a09ec3cb84bd158216d216ecb130aa215742c3839504f62b8c3cb41bd881e05e40de42838e2608043bb422589660892012c0b5004906060c082dc84c70734131426f850609ba0bec4bf0869009617d8024811305f404441638796058a221c1cd119510d61eb89aa88630f84546437b95d60dea213c4b313d910961538bc8883f0a8c5a6440b850628021b7c2a11779046e1b7811a82ef05dc16f43f582e602e408543f1896611ea1e1c23f12962d521dbc06d0d05054626381cb02a10ece17c84a708d90c760b6831c86031cdc067830087470bac2364061915e2302012c0610366011c01289708697129c1a543a189d20be42b986a5126a0e821cbc4a7034e0d2a1c8cb5714a10e263c2827f10190e0e13f879886d30a9c1764365847e2a221a5c2f909d2298c5d2434783860b2219bc4070ae90cbe0e48646864f070c0dd81c90c4d0c760bd85de86370974138825b06030c0439b43198e2a0a2443b43158f061cd2186c29715d90c2e01c8b36860b096c52e430181c21a2a17ac1c903760042044c62d0c6217bc3358089021d0b76120839112f60b72176c25b04e207240e18a5c85d3106445842e388160e2423142d5954e1c3a161ca7705850b2606b8a8e85870c7456e401b803622f215fc25b04ba2a5c5e28642855b032c06d8642853b12f449e4263800e098a136c25b059e2c8a131c4c70bcd09361268a0282c7))))) (q (q (q (ReplayFast.packedGroup 6 0x6be0b981ae827b1e5c00c875910ee03744318b990e6a13cc09e418189e610542bd86a50ce61aac2e7817311c608e411e849f011a0094223846d03560cb4487810c81bb00640c08254815b02dc13488970c5a02b406e8a2c83031d6439a88770f2e072c0c084dd09e221c44be814883031d640b98181035f08fc31241818f2e2e6409ec4150af61aac319809f145900fe1c584a30a89006601f8593007e1d6400c825480cf06c45d840198b2e216400a883f026e15bc3658797055616542c2887109ba283c11f862f0bba096415a8563109a00641e4880d14e608d424c813d10c500fe0338181007e1cf43cc8065035313c40f8403f807e019c0c081a9026103460e0834f00e500fe0338181035205440bf81af05b20b8c01f800b0c5622b448a8770807f05fc16c862b115a0ba41e5803f0ae615d426e83ff11a60342174c00b0dfd0b8e00a824d80161daa0d7c1af049907c611f8948835f0acc3da81f10ac620543f0876d0da606ba0f8c3cb007e166c0f883ff05c60ba4291862a85d31dd43f788250dc206ba171ca0f03821dd43f788250dc20372126c01510261b3c3ee876b035f037405641a982fe005404f81a90e9a1d6c2cd82d90eae18ac45685f30ac606bc3a941a9802a027c0bf81a9108203942cd89b710e6203c0f2856307fe147a0d4c015013e05fc16c862b115a06a42b181af0ae6166c4ec41af898e280c4a2825d04b619220d4c59b16aa20f20c0c0670eb21e5c43b818104a902b60e0862b112622b4133826909ce06a40d780ad1711037615e82bb047a01cc45c80dc83e3097c068418182fe09643da82b305b218ac4568181122a218a0c0c2b302fe0b6400a862b115a20fc0c08b5510e10606261813d928a295a098c00b0e75037613381a904ce06bc567406780ce03243da84ef0b3a216c3c789510ea1032600a883f0f2e2164215800b0eee03942b1884d078e0eb2033c06704b2002c2ce876e80cf096412a4059907e03b4079884d078e17d2026c453026100ee22883be803f03243334015803e031455f801f018a258c00a401d89d20eca00ac0c5003e00ec42e805910ea037443d80150e72054c106401582fe007416c86310cd60b8c31685ef0c5622742fd8629018a007c3fd88310172103c09e814111a2043c50e818112ee0e941fb8015009a17442e985db0c6a18dc03382ff09ca07c428e84d482a70aac35840dd803e0b442b785b48077007c06289c708b2007c062805910ea21e43fd88310dda25e401d83d1124a2b0455a8aa71022265c4338b0310dd0166062801f10f2031400f85ad10ba12d406e403b803a19e433986330d4a054a00fc0ff003e06941268059003e00ec05c8173003a0ba440e8593019b05cc3cc884f14fe22a416c405980b2007c4ce824d003e00ec0b9801d018a164c16c82e90636216c3188b41081e033218dc805096a203a186c5ed113a0b7605c85e4849b167400f40598b36007e01d8173003a007c144805905b2155c3fe87990b2e1e3a00fc01f0075056605c8936811324d435288c08093067c146401f817205cc00e80c506ba1e5c16c862b0c5a18c42fd889d0bde19ac0248871049a165c42c83f5021e23442078a7f011204f40ac814112ee0e941fb8323003e0b72024c5950b420122162c3c506720ca2126c173003a09340b9801d05d221da126c55705d21e62107c563109901660b9801d05d100ee1ae800b007601642c981fb8eee155c3af41e988a2125202cc03b00b20fec2c98734833b166c399405980b200ec2ab844a80b30f3c01dc03b00b20546005877880b300ec0a8859d096a01620a8c25500df155c0df403b833a01bc2ce885b02fe1e643fb882d003a0e6c2cd887305b218a4315862d0c62187c2fb86710c4619ac2b182e3109e2674407838b12ee1004566848502a2219425382f9134a0cc426f8a6d0075054639b830d0f6e158c427899d0fee1ba407f81cb02a21b6418d81d700260a9c13b875b01e203bc146828f03e616f20cec19d03d212d4396419d80de159c00e819d052e1ed4162859b03d2290442b89510f1d06760ce806e83d31674037419d803a0b142ce8a5480df01bc27b819d07f607ec15385a103d107ee25a843c83d300742ab873d07861e520dcc8b30ae5067639a8297054e1d6400e87b5058a03143cb8951173505b60dc873480df01bc2aa88a500dd054e16c82d702da083a037c4f7049a0074162806f0aae1e343c086bb0f0e1e3c2d08795112a0f0c3c8873d033a15a424c8153095622245038784833b007434c868f0c6622b427e406f803a093416280c510521fcc37287350f2e213442c8b9b089a16844a8875900de14242fb828f051a04840f6842d0b1a07a437184d1033a18ac456857309ba136a0cec1ed0eb21b9441482d905ae14f411b831d0c0a070c0fd825d042e06741db442d849a1e5c00e88290fe61b9406282c5173614242fb828f02421cd442c85a112a21d64037884d089a16440f4842d0dc5142600e86290d3e13f616b8a21041d10b629781498ac221aa037c42d00de05242b984dd174e07444af8985046e07b416b860d0519052634f86ab0bee18cc147814905b113de43b84d38aae1e6225ac01d0589102e2ab8734841f28f419b8542809321dc5498858803b0074062820d018a00743cd82b304b2083a01ccaa5009200e200ec00b06ba) (ReplayFast.packedGroup 6 0x1cac4258803027625da039c073098e021a013c0470072006412c806d04b21de407f80ad004d00a602380390032005404f8029056201642ce806d0b36070c24189b712ce01d416c856b0c5a18c444385ef0cd6021c08580f3014102b616683cb0b1e0efc13080fa814f013c315409f802a1e643bc859b090616744db8873013e1cdc42d880f019a12b4501843f01c609aa014c0470072006400a80290f6a01642ce806d0b36070c24189b712ce01d42b58887010e0acc16c86310cd6158c050c72b1096200c04cc41512ed021e3ca878500e60e2c54c4075954e26ea039c71d0f2a1e14032879080db1bfc3af405981fe00ee1e5892514062ad407187fe805b08241b44029808e00e400c82590ebe1bfc013c2d104b20f2c2cd87750d7216743b780270c1e0ebc1b580290e3610ec228826b01c61ab44a283090ee201943b340298d72097c14d826100520d5410181c500da0a4c10b818d025e0362013c2590796166c3ba80ff0d7216743b780a101c6016438d819504c203a416080270062239c016807b00ea115418b8591068614cc3b38427025a0b4a016c0e9005a0b0403980fb010200ec127809906ce10ea039c24703fa098407480fb038a0b04016803b08760dc410d405984be09841434039802a091400a878b007202a442080470032002c2c38209002a1dac2cd825905da267441e87b5054e2004159872902e625d44778631071610543f54039802a2104023800b002a161c3b5859b04b220f43da80390f15013e456864c809b13a441c4039802a058c15980150fba1b3c40983b5133a2004477817f071612b416c86290c5a18c42fb85ef0cd60a3c146810f143a118c1658323082200e432e81f90c6d011e12a80470b2a21c42cb8859002a20fc2b7801905a203fc1548797013e0134054825914ae013c516862d0c4601cc2b18059109901ce3da859710b228b431485f7002a20fc14f857d11fe1acc0a44059943e16141d683b110c600f41e482f303d2203418f84a715c9013e41f87350d9611c4212815d033201dc1278206809b006400a883f008e1e5c0e1809f0552165c42c817f05b218a431585f70bf609643da8563109a0134147828d024207b4027803d0b0a08741ff805f028100f6288803c809f11444da404d855205b2023c019008e005441f816902e605fc39a8859085611c412a40478032013412a887705a2070c16c86290c5617dc456804710b216dc12882590f6a0a340f6804f0c9a1cd2027c2a7022e085a023c01505b218b42f7862b115a18a42fb861f0f2e161c22c8059173602b4107879704120ed412c87b5008e0a3c084813b0ae9011e13b81d70fe61b942f9828f051a04940d082270ac2138436680470c0d01363cb8877002a20fc373801905a20acc3da809f0eee029c42c85b704a201cc42680f30be202dc39a829b04be0984341806d038a2dfc283818d09f6152c371804f0846013404040738032094404f877705661ed41588073016e1cd414d825f04c21a0c0e28b7f0a0e13ec2a381350dc501ce3f988290dca09a444b862d0d4a0b7c0438072814f006400a883f0f2e027c3bb82b30f6a1b9c02c85f1016e1cd40538467091102b60648734814f10ac12f80a681570acc0b3407180161dd2032c4e905a50066032859300ca00642c380150dca20a43f9883f0eb21e5c39a81b5047e165c42c8a0f0c5a17bc0558777016e09bc24b8a7f034e218c42680ad00e22032056ca0f0c5a17bc53f86310cd618bc0b989771116101405640ab8f2e083c3cb859710b202ac507862f0bba18ac3388015107e03fc078886309da08d440683c9020a21ac24d80dd01da0342082c3c9064a0412068ca0f0c5a17bc06840ed802a20fc507862f0bba08d440683c901da24640a440f1802a20fc0e580f100e31c14183807081e3005441f83b510b2283c318866b0c5a17bc31781730f2e1fcc41486e50b0e20344bb888b07fe101405680a9076203be1898a56815b2a9411f810f0216287401c804701de0c8c15d865f0cba16fc31b81d903ea147411440ab841e126450786310cd618bc2ee862d0bde18ac338823f02e6005441f87f30dca02ac43184ed046a203425f83c910d602b406880dd81521c8a068c173021502b624c80ed01e20b14290843f080a1172055c4b30291019600c80dd00ca02ac05680d1027a1d6a0c0c3710a2904f6507862f0bba005442089b7101e08d443284c714062c62068c415016a1cf420a80b50e921d0c35a80150e9a05fc4db874712ee19bc3338633115a034451640b589e22c72056c0150e521cdc38c84f1047e283c31785dd136e1c941c585450a8212642518517175e123c39840ab815628cc056859d0ea102b627881ae81571674396406581ba01942cd887280cb0374032859b0ead019606e84ef027a0674032841502fe161c00a80ad0b36276441e86e10fde2094430857b0d3e1aac35488e30c66173c335823d047215b453b85c50bbe0f2c1ef867f16c222fc425880b070e110453f8181058602d40558393164902b600c801505a2166c41e86e10fde20940f880ad0ee907c60e58259055e096c2458270833b132c26784c7097a1e543f7882510c2202c0c08380827b00640ce40dd8032005437288290fe61d643cb873510ee05cc06e886303e204f43bb80b700ce02b430d885912b6016408541f189e6)) (q (ReplayFast.packedGroup 6 0x63c04e431b8b66027218bc5ad01390c361ee809c85df10a404e42e987d20272173c59701390b8e2d8809c85af169404e42cd87a20272165c5a901390b162ce809c833b07f40ce42bb838e09a214fcb3d10790a761e58226811f118c22e808f1415093e26e8202848f093c1238080813b002c3b7809d087a21620e2c1c50ad909b65d0819a819b244c113409d819a1c2c04e826c82f7097406f83e304e2096c00183ae813b096c14f80cd0e160aec12e868d053a15bc0bd8805013a214c076c07d04aa131c0288995012209a4076819a82f703344b9870a813b0334385825d0d1a036c04e817b05ce06b20bdc0cd04ba1a3412c8017013a0b14396829d0be61a94339869f0bee13a400982650ade1b5c3f287c7055e05ec1048149051a04941138b15058f067c00042c5853a17cc34f85f709d21b5c40c8137054629043e3817b071e248c0a4828d029e07bc0c1409d894e0a7427480cd0e1609743468259002e004c36b87e507c620dc17c8ab1080e106420b872d14820a8c3e3823f02f60e3c1a58a670742248c0a481ab029e027451542bb819a1c2c14e81a70396214c14f82bb01ea2014114834b106d0aee0e58853053a2d6c14fc5670a0613bc14f42b589d2267a14fc04b10b903363c780cd0aba1362066c0ff0ace012c066885c853b10f442c829d0f8e012c4bc429d887a21642d5885a81ef07f407b4291850a171a0b2c5590421038e0ee808080430f2c1138ab500e2058c13583cb0782059421f856701c609743e6804b10ea2d04277803b01be04b40e983ff00421a72071c26b0b62038c2cf816508ae0a441fc80df0259038e1e58a0301c60f0204ac095010100ce06d825d0021000e00180328347000c0d1429b8006124204dc0030135029600180a48527000c5e3429180062ada143c00314f109de00182ee84df000c1a9425380062442116c00306a9085e001834882af000c116408180060202094c00304a5045e0f8847e809b013441e40b38b5e15ac10b404387920ef2020c00307360d54323815701661a4a013c00306920d4c1aa802700821b8a013cb210ace012c0138642808300e40944003808215840014041822e010c02081d9033904a60058662822f045c37340f5825203d2134c3f101e901b6242806c80ab015407a4225844a03d2131ca0501e9097e14e80f484ab121413140bb817603d20b0c16101e9091624283948467109c07a417d82fa03d2114c37f01e9089e55380f484471b6407a421d940e03d210bc23301e908463f180f484172b6407a4207946e03d2101c53501e907760ee80f483b7076c07a41fd864a03d20fcc53101e907d629780f483e312bc07a41e9897203d20efc4b301e9076625e80f483af12fc07a41c5897603d20dac4b101e906be25b80f4834312140ef419d892603d20cdc48f01e90666242849c82ef14ac07a4163890a0ca20aec4f11579045e2ab8003822e000c4f5409982f2026209dc051073104b61e683ac81eb03d4005877281eb05dc3e586df01ea21ac025886f02c60574436813b01be16741f188df10aa2f1c2cd885f10d217cc354866b124a038c404812d03a60ef41d6838b023e10fc1ff816908bd04b61f180df025a001209dc1770f9603d4025886f027621aa0b1c1770f9603d4025886f10d6058c2c9886c82c720ec07a886b02ee1f2c025886f002a1c3c2ce885502c603d441d81770f9621ac00a870f098e072c131896f0da9057607a886b02ee05720cac41916f50636235827082ef03d443582d106f505ae091828e82cf039c1384109926a042201bc289006e059a0aec15d0f95058e42f840d12e6166c40489d710d10576025859310dd052614788c70ae504f627c8505001104ee2b380cd0e1d04d62738155066e192a07bc0f7078104be20a8aca81d30c4c0ea8480800b26bc1d7800501d1015e3ab82a100ae09c2096c3e3124904762708409083623a42a18176822f002c35c410f86b2003c004800d05de0eaa085c4190ae21aa405c85ca814f194c05341098cd2233a082c30d014d03f658d872081f7156c01d87c481e71f342cd833c81e309745b340dd867a03643e886c301ba1f0c5e387c90b0e2ccc27488df09320f8c06f8aba81d300ac02340dd867a2ca406e807d01ba131c07480910ade04443e5848f01ba0e6c10881cb0db211fc23d805101db0c442a481ea81d302b406ec9730f92037407485a90fa103a63e487bd01ba0fa456384e90be61a943398b03154e1f2a06ec7bd05f21f1c19e80d90fa210341ce89350d4a15cc2748af881b3164c19e40d181fe03360d280268193102416b82d902d6150a05bc4c708f902b6262896e814f02e453f40a18096210c00a8716813f002c3b14037882a066c04f82090512029c0e08223082a05fc2b4864d0f521aac354837902b6173c335803708c6023c29d8890813f0a2405381c1044610542a8817f13e208f42aa85570c9a1ea434f86ab06f2056c2fb85cf0bfe00dc2f182c70cc20c8c1fb8291041604fa027c04f0d1d021e02587590b561d0200fc01f12ed01d61f189b7135d01ce1e689e480db00ac1c840598f921f4448a8740808f03f408e40398aae27aa014c2bb04720b5a013c0470b2600660058039008e006401480270f6a016403680150b36070c241859d136e2c644b3881d00e60acc16c86290c6217dc3358563051e) (q (ReplayFast.packedGroup 6 0x1c42087c00b07cd01fe2ad870900161bd44ce870110361c341cd81cb098e156c384899d0b5e1c040c6871105420b9404381eb09e201fc111802b022d00162b3826f021e0ffc0688355000a26dc10b4005936e0f8c14982291566058c1b5800506b21144135426f821e1f4406e86fb04de1c841aac0e5005909be4db87bd01e6019416987c909ba2ad41d380b6842f159c0c987150de21c0402581790e2e15d42cd89050e21064e06e86fa821f0824150825b05c6064c12e832704ba0e6c1388473021d064e150825b0326097450c8216821f039c1d4810e842f085c137835482b31e640ac820c87cf071c579877a877b135c0cd43218a262e020e3c3e90dea071c3b583e30779071e2cd877507d21bd41f382c50716164c3bc832b0b3e1d8c40d840d0ee2071c043823f09e226642bd84a30d4e177403e8541012208ce28b83ec838f164c3bc859b0eea0b141f486f507ce206c3b881c700fa1db20e3c1c705e6157c2c987790b361dd416283e90dea0f9c40d82330ee1071e2c987790b361dd416283e90dea0f9c40d8771081a0e6c1c5832b073a195c2e685dd00fa131c0e3876d01220c841f682030446145c26e813b046e15021f3c76707d60f9a1f4c59f07d10fb60f8819a87d3159c0688762877b1d7c2b08226867f10541f44097868223ac19f809707790fa60bc88e287cf24943b343dd84ee11fa197c3fb0e6a0b8c1fd832f0e6e1cd41ee83e70b3e1ce21f3c5590ab60764501872a82cf096c0b343dd8e5e1ca440d82210b3e1e7a197c5ab0e69059e12e832f02ce191a1e9c599029d0f3e27284f507250f1e23183f308c10f0e0ee81e0878307744e543af882a26421bac30901ce0eba182c30901ce29ea13ac0df04f5021e4f88086833b0dd4134413183ae0672043c759079e021c2cf83c6810f04c4182808702620f041e1836907a628fc13a43d387ba0f3c1e08175010e1d6c20a875907861d743ab86a90cd625dc46783d30e8d0f761e080870c9a1d6a1edc2f3022d0f4e4ce874e838b0f7c0e243d183e211e21e3c3c70e810f3e1e786f287870f0c3ac43cf879e158439e43cf8eb20f3c3a9807d10450f3e3ac83cf01ea1d1a1e7c75904521d341e080870eb6206c1e1875687831d6416282e30781021e3ac8593010e1d721e3c759009603443ae43c38b3616bc1e0c75d00961d021dfc25d04b601e41ed8270877b00c408f43b7944e1cda0e6c313039a00d21bdc5bf01820dea1d5c9d515c10e5e00587708127126c2748092868f01444f9410f845a09bc10b8359021d062647688bb1019027604e818901010ba611e823907010afe19b890884f7016c1f0811e8497034c0738216841b1d7c0cac41f0e39053e066820c820b13cc2bd40cd819a0414421879b0ac6214401d87d8820b033438b80150fa61e6c5ac87390aae21e453285ab1572041443d8a53102104160668717002a1f4c2d58b5909b202f44ce887b0e720414428411389522692066c7d90496210c13d886712e6204415f819504ba053c3ae834705521ce443d8419019a21d4089805104b6190a066c81b09d203320a7c2e9029e1f4a174c195057e092c13d89731022210c43389b1054a0a842d7873910f61d7443a841909e6206c066c2e90199065615f824b04f625cc408884310ce070c3ae83970fa60a9415185af10f61ce40ca8874872f070c3ae814f84f625cc0a7424b848a08a43ec41e78396001c028813b03ce092c0d0427b84f601f43ec4195894e0652115c2e9156902560ef81cb08fe00ac018813b0306047c0af822b01290e3e11a8a7105b50c5e09281270755081e048819a83a3074410342cd8716111a0c1c1cb03be112426486d482a70f941668090829f2044433818310ce2044168814f06d2054c39c83b7108605ec06f83e30b020eb20a7c81110ce21d410482d1059625e40a7884302f6037c18b82590f710c5e174828b055e0c741d6414f872e053a0a9c15306d1060e18b85a710f613cc2b986a50306210c26588de83070be42068654829f0edc39c82590f72035c17c80ff04e20aac3cd82b310f613cc0a485730d3e1a942fb8935051a07bc0a7888f062d053e43d82d10dda21d41b48923071e053c0c143b7876e21d411f84a709da1fe44bc82e9083203321dbc2f9062e169c2078b8510f50ece21f804286e30a941384047825a230c023413586e204d208ec371023903261b880c887570dc444c42c386e20b0a0c1c37103050e861b88aaa87330dc4474439586e213aa1c9c3710c6d0d161b8834487230dc42ef438186e217021bfc371121d0dee1b888a686f32da406b801501c2033c12d868486eb072c47d437186e20de441443718ace0dc4416837f10260dec2068ac306e9001606f83e300090dfe1bf8381102a158c3c3438186f20a74414437f8ac21e1a1bdc82905c60b143df804b1061010e0fe8042833b076c0ce437186e20de62ab878686e30dc43df88290096164c418437186e216ac414437185a2154451140b38b3e02ca00cc35d003109e613c89f681ef0f5c07b436988b216d21b3c45907d9065e22c819686b3116421d435588b210da1a9c45907dd0d3e22c85b68327116421c409d832602720c4c18901390d26232809c8687107404e433d878e027219cc3d301390cde1f3809c8653113c04e4325889a0272191c5a101390c76215809c831f) (ReplayFast.packedGroup 6 0xabc2c9802d01da0262078c973100d03b615487b30031026600c80cb0e89018600380190b3e16ac12d80610aba0ab2030c019015200141548b0d0e0d00b60038019000a0aa407080db0de21c1c0da871511821aac319802d0326167c026c07f0e2d00b62b380a1034a0862003c04d002a0184076804d002a006412e802d01c20aa4003872101321f443ed855b0f8a2a1c1214099802a03f2003c0ed0552013400c825d005a001c054859f0b56158c59380f102de005404c8a87060103c619583d5042215b42ac896881db0974016804d01da00543e4859f0aba219a076c0190062070c154800701fe02a423f848109ba081c2f482ba809b006412e802d038600c4002804d132a20e2026c0050032097401680e10e520aa423480ed05a2167c2d78b011662210c02682d3150a20040b2883481db03fc2b387c301a20a7a056c5ab0e6d026608387bc80c303cc2d78010805b03fc00c800501d6096c52683790b3e157432140198542006200fc2171071006600f8019000a0aa42b38099002a0bb4137805700e200b405081a5042e1c5403086f0805b006404c82ed003e159c025802d0022166c066402d80ae09bc154802d0e5e21944b9840f02f223044828806805b09bc00280ad098e00b204cc01f0ace00640258005108620e42c98a5f01a22ad426382ed0e0e23e4016c0ed0da9007e2b3801900960014154801f1086166c464801101a200b4383872912e60264400401f803e006400a86f705da09bc00f85670032012c1548973019a166c00880558f0a206c3cc401f8032005415482af05da015c0e7826f00aa1c541db840f02f225cc2cd8011003e203a02ac019002a0bb402b82af0ace0aa43da805512e6019619d86f080ab00641578015055201942cd801110361f54363805480cb1c042cd881b0021015600c85670f6a0acc1548ae10d3e17dc14689310d4a19cc20682ed00ae0abc2cd801110361c940bc8123024a049c49c8237048208ec1c0839100aa097412d837680ab004c04384990b7e067c1ca4019800a0aa40c987c305da09bc02b80fd0fa100161548005003209bc01980570fa203cc0c98721136e1ef403282d30f92137407480f080330bb406980e7000a2d9c2cf807104b60064019825d04e2039c321855d13d5006600287d301ba03ea002c567009603342c9825b04ba0b241a381c301ce00641548005075a0ec42b5806c801b0034004834680330b942b782a9000a006417282a904b60bd412e829b07960f8c0488055068e039c1d88313060e1c3438080990e210d1e01386848677069405543078ace034200cc25b00320c1c06f830a860f00641d683e3005a1bc200cc56705ca15bc00c42f587be0a6a172c5670592164c068871485930aa406f817b07c609bc00283ac85530b141544217842e1f2215dc715142a0c02154c56705520b8c3bf82e30aba1f4a157c5670553012c066429f81421f0a043c347010d040608080868297052c043420984120a7a123c247010d0606104818080b3082402c403d807a021a016c02d010d02160428086844b089404341918322021a153c2c9010d0a861b78086852b082457f425f8412145210ac215010d084e109808684af1404043425189fe021a127c20904ad081610482048437086c04342298a1e021a10fc21f010d088e10482ae840f143404341cf852a021a0e1c1cf010d0226128808680e3070c0434057854e021a019c2a1010d00862a4820680230b5401987cd0ace088c0688711002220f40108b77045100462b3803304461f34068871112e6202c02b856f07360b1415481d9044e2e8412f82bb00e21dd412e81cb002203b40c640718552159c01982230f9a0344388897310160b1415d81d900ae1034127839d05e611fc03888b90111093e02b865b126a18743528089049e15ea15dc057171a2182154c5670066088c16287cd01a21c444b9880b00ae10345bb807d10c20be41d5408980661f340d38bb10f2901c602b85670066088c57082c480af00cc3e6856700962d02019c2bb0e22002c3ba805710e6096c12e803305e9015e15d871112e6022418382bb0e220b4403887331016015c154886081130aec38882d1044e0f645a5884a80af0be420c800b0eea127c04483a501522dec02b42bb860e159c07f800b0eea0b9415d8732860f1e54580802111ad0bd617a837080432674010407180e20b96151825d04b6293c00842bb90e21c4400a8b350f9a0b8c15d89350d4a193215dc711002a1f343fa82e285532d2c03e884a830f01ec0c380a480a703dc0fe805b03ae04c40298252836b164c2d581b484df0aa404341b58e2e031437d41af835e087205bc1d5036a256204cc38b09d2111a030c6fb00c202641aa40618df61054030870104de1c445618b0480c31bec2628707124a27141f381cb00c208dc0f5833b1329026604c89b70e01026637d8099047e021c20a817907160b941e58463088e1c2433484dd0c4602dc1a882ba813310540bc82df00c218ac3188707115a19ac2bd812f09ba021c05b830701321c02030c17900c10b9637d82e506ab09bc38842e58df60b94354866b0132249438042e5882a15ec274843484df159c025859b0e2d07ee1f381fa84d70f9c3bb827f0ebd088e43a804b01e507460e88086800b00140434217802a1c320b1c709002a20d203fc07f0b5e)))) (q (q (ReplayFast.packedGroup 6 0xb2c3e8411181c2033c3364045808a267408840458412156407987bd0946001426381cb09b21f6c1c587d109e2103455789990d4a08dc31181eb14c201142438334841315643de800501e61f242768b030cee22dc4b28193017202a407984d910361f445148103954209c205fc0f30fa213c43de838b0412199c49380bf020628043b141038396045c1798a58817f159c05f8103031e0ccc0e583da8413103429180f283f3035c02b82ec826f04dc1114147826e0d62075c13701d501f60a3807c80af015c03e4185830a01f20a2c14500f9050e0a1807c81c3038403e418b831601f20fac43300f907b6155807c83cf0a8c03e40cf819e01f206bc0d700f907862c38368829f16440a741cf8652053a0d4c2d7029d06860fa814e833f11440a7419d83f2053a0cbc529029d05de0bb814e82d7168c0a741678b2a053a0aec593029d05562cf814e829b0a240d440a183e202820a5c27f0431050626181e6827f00cc0a540fd8b2603f209ac35d0269000600280008273014c3e141358efe130414087ce8193092c35140c38832030c13c889712660bac064412b901a01944054127856e05aa077c6e500ca1b8206ac01500a603fc06a810081c7145c310814e81ab08a4128800c81a31c4c0328710819b1fcc03287ee81970b9c0a740c7910e21da04bc1eb0056295a049c28504d5021e250897e80f70a5c03e405380a624bc41f4053818a01dc02980050499014e06288c900ca20f427882d1041203140a7856700a603443838ab507d62e84400838b00f61a042a28541094608ca03dc06502ba20f2029c0c5029e0b4441c8053125e20fc032883d04122324162807b16c6200203dc92f107e03140a780d112e61c1a03bc2c5029d014e497805280db02240f4808680a7026441f40498646053a01ac325029d00be1f0805280470b3c0118271037609743224023859e032c12d86448027213409881fd03ae031c02d88ed02fa057c04b80cd01c62942000c7970dca1fcc132807710e2035443b801300f6015c01981cf00fa1f3c3da82b30002218c01180ef107e230403b80d510ee01ec0e787b50f2e00cc3e782b30d3e17dc14681ed051e015c03e801310e201c413287f30dca0004431802301de20fc20c825b14ae01b40178477043608dc49c81391281008e01a80df004620fa01ac2650fe61b9403b887101aa21dc009807b00ae01f401987cf039e1ed43cb82b30002218c0388a570902014410a80348047035443b807b00ae01f40548940800313a40498b170be60524011869f024a17dc024800081ab09bc03dc14b14ad004e12d80c705421f3c038825b018e1e5c153825d04e2096403e86830f6a0acc03d883f08622034009807710e21b943f9826501aa13a42f984a702921a7c3528127024a17dc339828d0256067c237412b894e000423a8a13074101ee3cb82b3002601dc12d80c710e21b943f9826511821a7c35585f70c6624c4146812500f6203406a82c70695035643181df033a084c09d407b80a2075c0438237048e0b6c0af8179066d01de12d80c700ee0a843e740778096053c16880c70a6e295c12e81c3054e022402881e103d607a40d0807700f608c42968b9b0b22065c0b340c1829a01f2058c3eb1149020e14580830d4a24d406a8259031d020e0bc840d081204bc273813502aa18e41a283930bf21944060865b126a17fc33488d108c611141be8083028204fc058812a81830e741cf80c105fd082e211807c84071e141ba867a809b01343e841e38f160b7437b41c780ca14dc18d8159173506d6005818e814b15440ac409d813a0ce405241ad89ca11ba0d2c00f0f79063e1f3877682df0b1407e4167823e04641dc8ad682cb155c431415980961f3a072c0e500f9054e2cf80fc824705f43c6411d881a2e1a084c18f00f903f607e814f07b2078a083c065002103f61228226819318b4352853d0836047415e80c881f70f5c06640f7863a01f2069ca7113a5009e06f80d301ce009c185407d80fa1c72066c1d700b604c407b82528177036c0d6407d80fa102a056c065058a0f944438153017501f605687210ace012c39c807d0b26002c0e3800502ce0964111407d80fa1cbc0568721019a159c025873901a21bc439480fb12e61c9207dc0650e66206c2c98736819b02b4390856700960b1439c40ad80fa0194197873280fb033417180ad01f601f439440fb819a131c2cf871e8143082c05983bd040501f6066859f0e72019439980a1073610343d1855b0aea01f44ce82210d4a1aa4378838b0c4624d433589770ab202ec08b831f05e60c82066c4c700ca1ccc2b3872100961ce406886f100fa08ac4b988df0b261c9404887290e6e0e2c2068099047e13c42bd89990d4e128c2ee835b07d902860e5810e8133001408740658b36159c29b800b07ce033402585af01e5013638a80151081003e380801510010036007800c8033297c1038480800f27ac06d86f6800b00140038019009a00b2030c109073d013600280070f1616ac0268007055209943cc840d02b1013600c80050ace018405082a90e0e06d40c9804d0e29018600c8007000a167c016c77f0f16005437b4019800e006406d89ea800f159c045800700320014154806103260abc2c9802d0e0e1c541bc8064805b0014016801901960264076c25b0c9d026600380610326) (q (ReplayFast.packedGroup 6 0x1c340b9835d05be18ac456806510c2057403b812f10c902ae03489dd10c6012c00f816f02ba05e4032886110ca105409786a90cd625dc078402f87c200bc478815f14d1014e0e481bb0c89007e03482590f5e1e44159825b04ba1914001870d05a2007c0e4827103da2194055805313ba218c032816f12e6041c4ec840d100e08fc1c58923133215dc0b484990946145c13680ba81570b4400f80030e1a096c12e86450f2202941f18164814b072413880bb0147050c1d64069800a018e4ee8862803f035c072801e80af05dc0a7403d8672073c099402784ba1d12006c38700c5002618b828e80070b4400a81390206097412d835d00060ffc006802700d2009c02b8003007a0b4400a8139020603fc12d825d068e00341ff835d04b20bbc217842103ea0314004857d0146136c102822f02ce053c21f845d0cde18cc50780108147065c0d08199146a0042013c057001a000c07f810304b609741a382d1002a04e418981d5090211fc24c802705de10840fa89891461009e08180ff04b609741a381d505a2005409c831308fe126402b8003007a00342b3898d004e029416a402784b609741a381d506261204013820b027a004202bc2d1002a04e408180ff04b609741a3800d00060d7412c81c300ae0c4c06a801908fe082c1a18499006e15a43db87990d3218cc0a540578206096c12e8003007a00341ff835d05a2005409c80a305de03140b380111202155c02b89e48147003400182d1002a04e4081825b04ba0ffc1ae806881130d7c3db40698aae27943cc879100d212a402bc7850792080a01ec2d1002a04e40bf80dc801b000c1ff810306ba03fc12d825d068e0964168801502721ed4006803d000a1e5c43b82b3116a03dc1a1817301aa071c43b8ba7037100f6006810304b21ed41ae803d038e012c03b879710ee2544438403d801a040c12c87b500060ffc1ae80ff04b609741a3817f00ae00f404480650f2e21dc15984f3037102261ae8089020e0d741688015027202d450787990ac618bc42785dd079608d41ba880e8113022443b4057801a040c168800307fe0d7407f825b04ba0d1c00a8139062607540138481041604f402b86cb011302d4438405785a2005409c810304b603fc12e8347062607544ca403d90c6219403280b510c1009e12d831303aa120423f80c9028e0d5c2618180801b003408182590f6a0b4400a8139000607d4177817f00960ffc1ae80ff04b609741a380050f2e059c00882190ac618c4426866b12ee0c14406400d82060b4400a813901fe096c12e8347001a0dd41ef83c91199003608182590f6a0b4400a813900060bbc0bf83ff009605740b38797101a21c415981e48007040c07f825b04ba0d1c16880150272009c12c82c107622e2c17983090236000c006804b0f6a015c0ae80cb02ce1e5c431880d06a6064c43882b315d221c41c5804b04de161401e819f07fa028c1e2831f06621904338820880af1ed41ae80890156031c00280c10f2e21dc15981b900ae2e9a063c35d0f6a022405580c710ee015c09a40c785a20d7400a813900ca183c44380c713b20442055c04b05a2005409c886310ca201c0328005110e2e5c4ec80d281130b4400a81390112218c3c8860f129d02263da82d1002a04e402b81930022183c25389b280af0d7403281c70f2e21dc0bf82b3037202ac26e84f300ae022410f400d85a2005409c80ff0206096c12e8347004e0ec41848b8b001a277425480af8aae1e12006c10304b60b4400a8139004e03fc12e834717162774081835d05a2005409c80ff04b609741a382c10ad21a3c456802717160ec418480af001a07c4001811b0422245426942118d1e22b434c863306ba030416c82df05660ae411b8799009215cc01b84dd00ae087a0f8c56705a20d3c0f8400d8ace0b4400a813901fe040c12d825d068e009c1d8830f06120bcc1608b8b06ba0314065816706a60d842b4868f0d2e19c42f0821104de161412b8011001a067c1fe80a3078a0c7c1048ae5100d08461b08373002108261378788815f02bc08140c182d205cc02b80c083e30cf44f2419386c2004443184a7101904d61ae82d5026a25443cb41358aae22543c841119366041c069c23f01a6283a063c2d1002a04e43db879910ca203c43982b309da08fc253855714e6031a081c00b03f503ce1e0809a81d7005402940dd82e603da06cc80f10ca210425482f9150502fe1c187d0814f04d437d86f704fe1c4a052c04900ca0c6c052409f86321f42006c00d0f75018e27a841300c60bdc1b1406187220f3c2364059803a27843e7404583e20ef41e8401d813e011406c87d101e60014278801d02722ad42b6825d0f92126412d866d01ce2aea022c01d02720f2c577401d813e03cc032800503260114053801d03e201640308a290fa213c455786a50c46072c134899506da04d412e825b04be19b426b80b703360c7c05f406180b2011400e80a703262c6c3e881cb0afe09a202cc01d008a02b4113401d8f92029c00280f300c228a43e880590d4a19cc00e80450f7a084457740618f92011406e87bd00c20f941134061832602e40228b1b081e05d43e887db00c208443e240dd8412064a053c193026a1dfc081804501ba0e6c0ec822704b6044412e80eb08861f2410487bd04220f9405387c4841303cc17c8a8711e6) (ReplayFast.packedGroup 6 0x13cc57b86a5082a223201dc009001e00d40bc8007003e014c01d84ed047e015409c89b70f2e1c4c43b827d067d01561cd8015009a1c4c05e8baa80a7001c029823f006a007c2768009001e05e44b9879710ee2bdc19f86ab0c6609cc16d405380b6040c004800f000e00442668053027223e406f805f02be04dc0d1843104c2094a029c035003e001c004810710ee13cc0078af70d5617fc34f85f7082a1e5c07780cd020605e4045893905660a344988127047208f40f9812506f60ba2023c4a70ff10026004815d01550026081800f000e00d40bc801f018a08fc00480fd04b21e5c40687b505660e3a004c007018a00d4081800f00b6002409c88f901be017c2c080468013007c1cd89730f2e1fcc372820105321ed400480138ac6004a004c23f02f20acc16d862f0bba18ac33886290bee13b4588849b08da06ac0d9836505fa1464004403d894a261a007c03d001e0c0c037803d801e001c01a8023036a07b4062803d00a6005409c80e50101014e0f68a4704b6014a01ec1ed0046007c06b805f0402096c1388139034e07240db8070801f001c00f800f00ce004403c803d00ea0154035c55302ee01f202ac05500061c0202ac567095229f434780a70ad100f601e84d3001d00f600f8007001e019c0088103007a04e4047806b011e007c003800f00ce0044081803d00aa04e2047c557001d00f606e85570aa61e140bb81af007901f60d789e480f327840074067803e003c0038035094a019c02c807906e61c5203cc557029a1bda033c035001e001c00f8059052207ec033855700aa01ae21889ea80ab015401e406789a604e425284ed01a60374206855504fe2ac43c6855300370bcc0be8784801f008c007801b0077000c068401b803e00d40038023001e041c06680ef10ee1e5c00d80d70076017c033827507c2028a033c0070046041c3cb801f006a0334077801b041e015606b83cd014a26ba01dc023020e033407788770f2e006c06b801102721034082869f0d4a1aa42fb89350cd600ec03d87b505660a340f781f7023a04ac02d84cd00aa24e411b81eb00f2019c426818900d5019e1ce82fd011d01560b4811f0162062201dc10710ee033407787970402006e0c7887f00ce225c00d862d0d4a104420184e30585003e0118007006a007c0078797007600b44db805500eb000c38a405589da15cc35385dd046a1e1201dc1b5001e1e5c01a801f12e601d402a8138801f06d40118007047e007c2768035001e01f401d88770e26029c4a4403b81ca00ec4db808100f61ed43e084ed0ae62544042c6a706ba177411a87008103000c523407d836a003c0728007003e13b4011803500be01ec3da82b300ea21dc2b986a7124617740b4823504f6203203ac0e507c6029403a405f82f60802007c1b50046001c11f801f09da00d409c801500be1c54389881b001e02f44a6808a80bf007c09c81b50046001c11f803501ae017c03d87b500fa21dc206881b127220340b4805b023e158c0c4407d803e08fc276897304b601f440784a705f208d4573868080fb0974206881b12720ddc0b480bb07b226ca02fc007004606d406b801f027208fc276803504e2069c0e481bb036e09643da82b300e221dc20681491272242c090816900be01f2038c97304ba0dda027c1670021001e02c804f0102001c00186f6800f03fc0df807104de001c13840818aae0164005818f000601a2036c18b030a0202027c0590006013c269804f10ee01a4087404f80b200d400f80d5009e02d44ef84a90022002c2ab875f010a1e12027c0b5020e0044027809304fe029c4f5855300d9013e05a89df0192013c2b440d580b200d400f80b513be1294274800b112a09fc13581f90aaa1e3406a813901be0f3455d40d584fe13a42aa878d0ace206c223855307120e140fe805b03ae0f5c1a040d3827210342e44053819e014a062c15d02ce21c201ac1a900690306060801e816b06d4034c00500021c4a01ac059000600d437b855700d100d6034806f016a00d2034c06900b201dc055c0030e2501a601a830d001602ac0c74035819600d201ec5550f1900d602c8139006a034c00a89de806b031409c806909a6007c06e80d500de0ce401a8691015e155c0b885530079037627984a90ce901a609c80c501aa0ed40b78059003e1e5c43b800b031e01a44068561002501a6034803509e605bc11f84a701e2037453340f1856208fc19c80f708322b2c355863305b605a407840f786720424078c0bb14ad03564f280d481bb145c0a740d582de2332062c059018a04e400a89df0272034e00a80c780ee1c4a062c01f00b2031426980c7018a00d419c86910272012400884e9019210642bd86a50ce6155c0c881130f0a154c01e806e819307e403740c78272005403b80c702c6155438940c793ca031600081b481831294008403d80b60cdc0eb80fb03fa08740f580bb007a055a05ac30d0157037c0e983ad0692047a034c0771735018e27485c880a703841a34023803a1f3a00fc39700c600140348865003e1f2401181e700a6054c38682e300ca276443082d3136e201a029c06910ca007c3e481e700ca00144ec8839133e054c386402380ca0014034886513b2008c12d870d04ba014c322827101ce2d940704069803e16ac3e4401f80d22774431806510c208fc025801f0156))) (q (ReplayFast.packedGroup 6 0x24d45c04039836a00d601c803500de1544005808900c600dc00f802700320a5412e805303b609dc040857f00b500e603780350aa2006401c806180c6007c0198027001601c412e81db04ee020403c805100d60d9c030805b04b204dc109406180660db406b806d04e204642a483bb033500e60058024806b01bc02e806f0016018c00f8027008a00cc26e82f3006a079c2ab878b0f32042c37b4035806a096c12e803904ed00660ce801880bb0a94031825b006a007c12e803904ee014a022c00b00e2097400f81dd03b600cc04d82770176020406d806b00a20d9c09480f90231009e00f805c8033077403040138116021400980188037009c008400b8016006a003c045000d020e5c58006801f003c0414093815a001a047c0a1000d006600c8006811b0a1c003408b840e001a044c225000d02160808006810302dc003407d839a001a03cc095000d01d60a0800680e7074400340718306001a035c13b000d018e0ef800680c30584003405d84d2001a02dc18d000d015e149800680a7098c003404f822e001a025c0e9000d010e02e8006807b0954003403b8daa001a01cc443000d00de48f8006806b23d4003403388fe001a014c311000d009e26180068047131c003401f8396001a00dc1fb000e077c4a281cb04ba096c1ee401384ba0022007c469000d00360258022800f001c2a8800f001a00140da400d8036003c003804b00460b8c0098007005206d4007804b0046009c00f815316aa1aa4335800d00660e2c37b83af032900ce003855b0ab20a74401401f8052004c00f8033103600343c54033804e00343c24029801e001c02580230aba16ac3cc4027804e003c01481c4804f003c0038033005203d4009801f004e17cc35289350aba078a019c00f000e012c01182e3000e003c013804b0046054c4ce85ab10821c5446c884e804f003c00380270096008c019855d032900ce009801f031e06c42f98b170d56187407a80bd04cd009e0da8033000e012c01181e704b6009c003804b0b56008a019c0070096008c01781b4804f0c04013402f83ce05b2014c559000d009e5a480268027001c2a88012803715440034013820e003e3cb800d8aba001e00d8007001e040c019800d006a007c017802902d60304009825d064e09c40738038802705ac00882b500260a043c54029806a001c0068103005e003c019801f02d6030400884e9005200dc07282ec806f0a8406780e101d900a62068028805f001c007810300660014006856f006a0efc150883f02d62e9c05485e8805315c435289350ce60e7c5df846e8037003c0818069000e277c09f803880271054031400d801e004c002800d09ed004e0068150801f007c0068037002213b4009802f001e00d400d84d3025e1aa433580290076155c37b82d30f0900ee2aa85570dee1e343c583b3117d00a64cf89de803700bc003800f0206007c009800d006a00dc00880c109da134c20a8555003600a449780df13ca0f3408a81d3030e047c09483c3013500a601e803b106a0f5c02d81d70052047a01ec0df01b603ec41a401b90362ac42ab801b13c900ee0eb827b01360924079402f800e040c00982650aae0832009c00d001e001c01a801f006e0044276803b002605543cb88770e2604bc16986a9101a19ac4cf883f117e10fc021820e802700ec00f8037002213b40818007001a003c01a81550f2e21dc20a8013107e0efc06f82e1005e20340c9838b14c2038c46d4013806a007c081800f0736206c009880c807700dc0818007001a003c01a801f03ce05541df883f10ee004440d880d0f2e083c0f38131062a07fa01bc16b000d00be02d81d711f209ec014c15f025203ca007c553000e055431d400d87a6001e00380588013096c13b4007801e001c01a801f02060024014800d094a26244ef823f094a13b40bc803d04fe1e1411a87f90d0e04e433580df12ee27941ff812c801b00a401a80090ace003c0038179003e0044017804f006e12a42a981e902ee003426e84f509e6139437487f7013e15a44bf86990d2e08dc11c823d0c6619ac2a78a2d070a11841e3815b073100362b380a7095205e44bf8569047208f434c868f0d2e1a5431985cf0ce222b4335800d145a0e8c57b82b10dd21c543cc82bd029e10fc22e8461080a0b0c03081ad05f601d201bc80f006e1c02017c009003e001c0b3803b003e00d40078103001200a40b38567005e04e406f8053071202fc25480731575014e05784a90ad21a643478633115a28b457b804784b20222017c00f006a103c1cd801f000e0024014816701b203740574029806a002400f800f000e00a4252898913be016c08180290012003c0038035003e154c023813901be00ba023c4a509da103c2ab855515060bcc09140298052002201dc4f309a500a60358010804b155c01640098206003c0038035003e002401d802509da08fc014804700a62bdc042833e80a708fc38a880f046a1a24319835d0381011e038823f09da014c11383d9008e26ca029c23f09da126c3fc88aa805314dc0c9880d10ee0e2c569402582f2004408380cd02561e5c43b84f315ee105435586a50d5218cc2e786730cd6014c06880a712ea111c45f838d00520ac421f8057093e0234236802500eb06ac196837f0219014e08388770256014c038c13900be019e12c813680a7) (q (ReplayFast.packedGroup 5 0x540108019003a013200cc019000e00840758024803b00540028019003a001c01080eb01a208fc09c84f1155e1a9c2ee8027007e0692013c021002a001c00c80eb01a21c4c00e8103017a096401689510df10086001802700421c52013c007004b1c4c005815c80430014003800301a21c4c4db870109460064583801d800e040c03480038006006600a8058802f0c340464015800e002c00781550f2d003e2b08004801b154c43b400b8ab20012003c553000b00542b38005000e00340ae4007802a16ac002c01503b201940058007000a007408780990272004411f8021003200942b6800f101e011c0de400f881e00740bc8099047e159c56584f10d4a111c49a838b14720624007801712721e12012c04d034a13c41664021802a159c006807680330054032800b000a043c00880f5009a001c09c8099006e007411f856702f20152002c01503b2002c2b680250032009400a81d9004215b40aa809300ca002c0088005000e009c20780290e2a203c05c817512ee199c44e83a505e6007c027402994de01fa013c84110022aa43834025804a008200ccba1033602cc1a684d70085001e00a8567000e01dc171800c800f0054010800503b201940058019000e03d40f0856d1742007c013819b009e00ec0d0802904bd006600a806500160084008800503b2159c0178031003a003409c804d034a08fc20684f1071615ec35386a90bba19ac2a0845b003e006428b843f009e00ec02d802b00f6053c0f5889b049d00c600a81d90016079c00f805a805f0054032800b00420044012801d009a00b400a8005010202f44a88af0804b005404081d904b615b412e822d05e202ca003c01503b2002c07a856d174202cc047834d1516001a010c10f002b00bc01880cb0042002c41f80390f9e00543cb802f006201244388877004a0114034871300ce0802012c021001620fc01c87cf002a1c4c018802f0212009406b8063003e009c1008019013a00cc15f809701220db401a40458dca063c43f80c2807300bc01881a8806f13742788072806300842464025836a008601780210aa2032a010c55100de00bc0058063003e009c00c803306da0094038825d03b609dc040803100d6016c04e8020804b002c01785510352009201ac549033500be0298039005e00d43cb800b107e022401b805d008a21c43e78299002a08fc12e87b50e260acc03881bd03b62034040868280a700e401781ed008b00e4132802f006a002c02e828301d61f3a017c035001620fc01781590f9e0054389803900320182017c00b006a20fc43b840d00c600e400f8027005e00cc02284dd05e61c4c2bc80b90d4a) (ReplayFast.packedGroup 3 0x1c0048103000a007c0118003000100260078796800b25cc0054003800a00f400540018076040c00580df002e000c00580090002040c06f826500220a0c0098a568013002c00680010206037c004827f003e09c44f580138096160c0414009800a040c00480010026003411f80870031003600a89e080030014008800100190066008800109ee002c08180df002200040fa825b04ba020c02040118016015c08740018ade040c00380150016000406f805f04b204dc52b80510106051403e400982060014005801104ba01d400f801b001200ca005c019000e002c00180c68033))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487947 : (runProg 6 (evenMask 217) (s2487947,get4 s2487947 0) p2487947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h30 h44 h58 h59 h64 h84 h89 h91 h92 h122 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2487947 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4105,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1056,Z2330,Z3469⟩,⟨(R u71 (R Z333 u69 69) 71),Z1404,(R (R Z2592 u113 113) u122 122),Z3827⟩,⟨Z548,Z1749,Z2788,Z3948⟩,⟨Z778,(R u101 (R u71 Z1999 71) 101),(R u128 Z3200 128),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4122,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1132 7),Z2361,Z3589⟩,⟨(R u65 Z415 65),Z1537,Z2652,Z3874⟩,⟨Z599,Z1773,Z2813,Z3965⟩,⟨(R u1 Z823 1),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u128 Z3298 128),Z4052⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4138,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,Z2383,Z3653⟩,⟨Z458,Z1562,Z2684,Z3908⟩,⟨(R Z678 u30 30),Z1869,(R Z2883 u64 64),Z4002⟩,⟨Z899,(R (R Z2220 u105 105) u123 123),Z3325,Z4069⟩⟩,⟨⟨⟨Z264,Z4154,Z264,Z264⟩,(R u121 (R u89 Z1280 89) 121),(R (R Z2460 u44 44) u64 64),Z3754⟩,⟨Z483,(R u128 Z1636 128),Z2755,Z3931⟩,⟨(R u71 Z742 71),(R u37 Z1913 37),(R u59 (R u57 Z3014 57) 59),Z4018⟩,⟨(R (R u84 Z1017 84) u92 92),Z2264,Z3385,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4109,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,Z2339,Z3531⟩,⟨(R u7 Z341 7),Z1413,Z2626,Z3832⟩,⟨Z567,Z1753,Z2795,Z3952⟩,⟨Z791,Z2025,(R u59 Z3230 59),(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1151,Z2367,Z3614⟩,⟨Z440,Z1544,Z2661,Z3878⟩,⟨(R Z621 u5 5),Z1814,Z2834,Z3971⟩,⟨Z869,Z2156,(R u128 Z3302 128),Z4056⟩⟩,⟨⟨⟨Z159,Z4142,Z159,Z159⟩,(R u84 Z1213 84),Z2408,Z3663⟩,⟨Z467,Z1588,(R u84 Z2689 84),Z3916⟩,⟨Z702,(R u101 Z1890 101),Z2889,Z4006⟩,⟨(R u84 Z904 84),Z2251,Z3333,Z4073⟩⟩,⟨⟨⟨Z284,Z4158,Z284,Z284⟩,(R (R (R Z1311 u25 25) u30 30) u58 58),Z2541,Z3760⟩,⟨Z487,(R u128 Z1652 128),Z2764,Z3935⟩,⟨Z758,(R u101 Z1934 101),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4024⟩,⟨(R (R u84 Z1021 84) u92 92),Z2268,Z3424,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4113,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1102 u30 30),Z2343,Z3546⟩,⟨(R u71 Z366 71),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z2642 u113 113) u123 123),Z3860⟩,⟨Z574,Z1757,Z2799,Z3956⟩,⟨Z801,Z2031,(R (R Z3263 u123 123) u125 125),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1172 71),Z2373,Z3618⟩,⟨Z447,Z1553,Z2676,Z3896⟩,⟨Z629,(R Z1839 u44 44),Z2850,Z3975⟩,⟨Z882,(R (R Z2168 u105 105) u122 122),(R u128 Z3309 128),Z4060⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4146,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1221 84),Z2420,Z3690⟩,⟨Z473,Z1606,Z2700,Z3922⟩,⟨(R u7 Z710 7),(R u101 Z1896 101),(R u59 (R u57 Z3000 57) 59),Z4010⟩,⟨Z908,Z2255,Z3351,Z4077⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4162,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2565 u49 49) u58 58),Z3776⟩,⟨Z499,(R u101 (R u65 Z1698 65) 101),Z2768,Z3939⟩,⟨Z768,(R u101 Z1939 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4028⟩,⟨Z1027,Z2275,Z3437,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1124,Z2348,Z3568⟩,⟨Z386,Z1533,Z2647,Z3864⟩,⟨(R Z593 u92 92),Z1761,Z2807,Z3961⟩,⟨Z809,Z2061,(R u128 Z3294 128),(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4134,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1184,Z2378,Z3635⟩,⟨Z453,Z1557,(R u84 Z2680 84),Z3904⟩,⟨Z653,Z1852,Z2875,Z3979⟩,⟨(R u84 Z891 84),Z2203,Z3317,Z4064⟩⟩,⟨⟨⟨Z185,Z4150,Z185,Z185⟩,(R u121 (R u89 Z1268 89) 121),Z2435,Z3713⟩,⟨Z479,(R (R Z1629 u30 30) u64 64),(R u101 Z2736 101),Z3926⟩,⟨(R u7 Z723 7),(R u101 (R Z1904 u69 69) 101),(R u59 (R u57 Z3010 57) 59),Z4014⟩,⟨Z928,Z2259,Z3372,Z4082⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4166,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1395,(R (R Z2588 u113 113) u122 122),Z3783⟩,⟨Z526,Z1726,Z2780,Z3944⟩,⟨Z774,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3183 u30 30) u58 58) u61 61),Z4032⟩,⟨Z1038,(R u101 Z2304 101),Z3449,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4106,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1058,Z2332,Z3495⟩,⟨(R u7 Z338 7),Z1406,(R Z2593 u122 122),Z3829⟩,⟨Z557,Z1750,Z2790,Z3949⟩,⟨Z780,(R u101 (R u71 Z2000 71) 101),Z3204,(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4123,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1137 7),Z2362,Z3591⟩,⟨(R u65 Z424 65),Z1538,Z2653,Z3875⟩,⟨Z602,Z1791,Z2815,Z3967⟩,⟨(R u65 Z840 65),(R (R Z2142 u41 41) u58 58),(R u128 Z3299 128),Z4053⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4139,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1203 u20 20),Z2388,Z3654⟩,⟨Z459,Z1564,(R u84 Z2686 84),Z3910⟩,⟨Z694,Z1870,(R Z2884 u64 64),Z4003⟩,⟨(R u84 Z901 84),(R Z2221 u123 123),Z3327,Z4070⟩⟩,⟨⟨⟨Z267,Z4155,Z267,Z267⟩,(R (R u89 Z1282 89) u91 91),(R (R Z2461 u44 44) u64 64),Z3756⟩,⟨Z484,(R u128 Z1642 128),Z2758,Z3932⟩,⟨(R u71 Z746 71),Z1931,(R u59 (R u57 Z3015 57) 59),Z4019⟩,⟨(R (R u84 Z1018 84) u92 92),Z2265,Z3386,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4110,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1079,Z2340,Z3534⟩,⟨(R u7 Z342 7),Z1447,Z2630,Z3853⟩,⟨(R Z569 u44 44),Z1754,Z2796,Z3953⟩,⟨Z795,Z2028,(R u128 Z3245 128),(R Z4041 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1161 71),Z2368,Z3615⟩,⟨Z441,Z1545,Z2664,Z3879⟩,⟨(R Z625 u5 5),Z1818,Z2837,Z3972⟩,⟨Z871,(R (R Z2164 u105 105) u122 122),(R u128 Z3303 128),Z4057⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4143,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1215 84),Z2409,Z3665⟩,⟨Z469,Z1589,(R u84 Z2691 84),Z3918⟩,⟨Z703,(R u101 Z1891 101),(R u128 Z2896 128),Z4007⟩,⟨(R u84 Z905 84),Z2252,Z3337,Z4074⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,(R (R Z1312 u25 25) u58 58),Z2560,Z3762⟩,⟨Z488,(R u37 (R u1 Z1666 1) 37),Z2765,Z3936⟩,⟨Z761,(R u101 Z1936 101),(R u128 Z3095 128),Z4025⟩,⟨(R (R u84 Z1022 84) u92 92),Z2269,Z3427,Z4092⟩⟩⟩,⟨⟨⟨⟨Z35,Z4114,Z35,Z35⟩,Z1117,Z2344,Z3563⟩,⟨(R u71 Z367 71),(R Z1497 u125 125),(R (R Z2644 u113 113) u123 123),Z3861⟩,⟨Z576,Z1758,Z2800,Z3957⟩,⟨Z802,Z2034,(R u128 Z3291 128),(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4131,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1174 71),Z2374,Z3619⟩,⟨Z450,Z1554,(R u84 Z2677 84),Z3898⟩,⟨Z632,(R Z1840 u44 44),Z2855,Z3976⟩,⟨Z883,(R Z2169 u122 122),(R u128 Z3310 128),Z4061⟩⟩,⟨⟨⟨Z182,Z4147,Z182,Z182⟩,(R u84 Z1225 84),Z2424,Z3708⟩,⟨Z476,Z1614,(R u37 Z2710 37),Z3923⟩,⟨(R u7 Z716 7),(R u101 Z1898 101),(R u59 (R u57 Z3001 57) 59),Z4011⟩,⟨Z909,Z2256,Z3352,Z4078⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4163,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u59 Z1348 59),(R (R Z2566 u49 49) u58 58),Z3778⟩,⟨Z503,Z1712,Z2771,Z3941⟩,⟨Z770,Z1958,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4029⟩,⟨Z1028,(R u37 Z2278 37),Z3439,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1125,Z2349,Z3569⟩,⟨Z387,Z1534,Z2648,Z3866⟩,⟨(R Z595 u92 92),Z1762,Z2808,Z3962⟩,⟨Z810,Z2117,(R u128 Z3295 128),(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4135,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,Z2379,Z3644⟩,⟨Z454,Z1558,Z2681,(R Z3905 u91 91)⟩,⟨Z659,Z1859,Z2878,Z3999⟩,⟨(R u84 Z892 84),Z2205,Z3319,Z4066⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4151,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u121 (R u89 Z1270 89) 121),(R (R Z2456 u44 44) u64 64),Z3715⟩,⟨Z480,(R (R Z1630 u30 30) u64 64),(R (R Z2748 u113 113) u125 125),Z3927⟩,⟨(R u7 Z725 7),(R u37 Z1906 37),(R u59 (R u57 Z3011 57) 59),Z4015⟩,⟨(R u84 Z947 84),Z2261,Z3373,Z4084⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4167,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1397,(R (R Z2589 u113 113) u122 122),Z3801⟩,⟨(R Z540 u91 91),Z1728,Z2783,Z3945⟩,⟨Z775,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4033⟩,⟨(R Z1046 u5 5),(R u101 Z2317 101),Z3452,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1070 u69 69),Z2333,Z3519⟩,⟨(R u7 Z339 7),Z1407,Z2594,Z3830⟩,⟨Z558,Z1751,Z2791,Z3950⟩,⟨Z785,Z2011,(R (R Z3209 u122 122) u125 125),(R Z4038 u91 91)⟩⟩,⟨⟨⟨Z61,Z4124,Z61,Z61⟩,(R u7 Z1139 7),Z2365,Z3610⟩,⟨(R u89 (R u65 Z427 65) 89),Z1539,Z2658,Z3876⟩,⟨Z605,Z1799,Z2831,Z3968⟩,⟨(R u89 (R u65 Z851 65) 89),(R (R Z2143 u44 44) u58 58),(R u128 Z3300 128),Z4054⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,(R Z1205 u20 20),Z2389,Z3656⟩,⟨Z460,Z1565,Z2687,Z3914⟩,⟨Z698,(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64),Z4004⟩,⟨(R u84 Z902 84),(R (R Z2222 u105 105) u123 123),Z3328,Z4071⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4156,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1288,(R u128 Z2477 128),Z3757⟩,⟨Z485,(R u128 Z1647 128),Z2760,Z3933⟩,⟨(R u71 Z749 71),(R u101 Z1932 101),(R u59 Z3024 59),Z4021⟩,⟨(R u84 Z1019 84),Z2266,Z3390,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4111,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1098 u30 30),Z2341,Z3540⟩,⟨(R u7 Z343 7),(R (R (R Z1469 u25 25) u30 30) u61 61),Z2639,Z3854⟩,⟨(R Z571 u44 44),Z1755,Z2797,Z3954⟩,⟨Z796,Z2029,(R u128 Z3246 128),(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4128,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1165 71),Z2370,Z3616⟩,⟨Z443,Z1546,Z2674,Z3881⟩,⟨Z626,Z1831,Z2841,Z3973⟩,⟨Z873,(R (R Z2166 u105 105) u122 122),(R u128 Z3307 128),Z4058⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4144,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1219 84),Z2414,Z3670⟩,⟨Z470,Z1595,(R u84 Z2692 84),Z3920⟩,⟨Z704,(R u101 Z1892 101),(R u128 Z2900 128),Z4008⟩,⟨(R u84 Z906 84),Z2253,Z3338,Z4075⟩⟩,⟨⟨⟨Z290,Z4160,Z290,Z290⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R Z2562 u49 49) u58 58),Z3763⟩,⟨Z493,(R u37 (R u1 Z1672 1) 37),Z2766,Z3937⟩,⟨Z764,(R u101 Z1937 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4026⟩,⟨Z1023,Z2270,Z3433,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1122,Z2345,Z3564⟩,⟨(R u71 Z368 71),Z1531,(R Z2645 u123 123),Z3862⟩,⟨Z577,Z1759,Z2803,Z3958⟩,⟨Z807,Z2048,(R u128 Z3292 128),(R Z4046 u91 91)⟩⟩,⟨⟨⟨Z87,Z4132,Z87,Z87⟩,Z1177,Z2375,Z3620⟩,⟨Z451,Z1555,Z2678,Z3901⟩,⟨Z635,(R Z1843 u44 44),Z2856,Z3977⟩,⟨Z884,Z2170,(R u128 Z3314 128),Z4062⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4148,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1227 84),Z2427,Z3710⟩,⟨Z477,Z1623,(R (R Z2722 u49 49) u61 61),Z3924⟩,⟨(R u7 Z719 7),(R u101 Z1899 101),(R u59 (R u57 Z3002 57) 59),Z4012⟩,⟨Z910,Z2257,Z3353,Z4079⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4164,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u59 Z1360 59),(R Z2567 u58 58),Z3780⟩,⟨Z519,Z1723,Z2772,Z3942⟩,⟨Z771,(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z4030⟩,⟨Z1030,(R u37 Z2285 37),Z3443,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4120,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1127,Z2356,Z3570⟩,⟨(R u1 Z392 1),Z1535,Z2649,Z3868⟩,⟨(R Z596 u92 92),Z1763,Z2810,(R Z3963 u91 91)⟩,⟨Z811,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u128 Z3296 128),Z4050⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4136,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1196,Z2381,Z3645⟩,⟨Z455,Z1559,(R u84 Z2682 84),(R Z3906 u91 91)⟩,⟨(R Z675 u30 30),Z1865,(R Z2880 u64 64),(R Z4000 u91 91)⟩,⟨(R u84 Z894 84),(R (R Z2217 u105 105) u123 123),Z3321,Z4067⟩⟩,⟨⟨⟨Z189,Z4152,Z189,Z189⟩,(R u121 (R u89 Z1271 89) 121),(R (R Z2458 u44 44) u64 64),Z3752⟩,⟨Z481,(R Z1631 u64 64),Z2753,Z3928⟩,⟨(R u71 Z733 71),(R u37 Z1910 37),(R u59 (R u57 Z3012 57) 59),Z4016⟩,⟨(R u84 Z950 84),Z2262,Z3382,Z4085⟩⟩,⟨⟨(R u71 Z331 71),Z1400,(R Z2590 u113 113),Z3823⟩,⟨(R Z545 u91 91),Z1729,Z2784,Z3946⟩,⟨Z776,(R u101 (R u71 Z1988 71) 101),(R u128 Z3198 128),(R Z4034 u91 91)⟩,⟨Z1051,(R (R Z2325 u105 105) u125 125),Z3456,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1075 u69 69),Z2335,Z3524⟩,⟨(R u7 Z340 7),Z1410,(R u59 Z2611 59),Z3831⟩,⟨Z560,Z1752,Z2792,Z3951⟩,⟨Z790,Z2022,Z3211,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1141 7),Z2366,Z3613⟩,⟨(R u89 (R u65 Z430 65) 89),Z1543,Z2659,Z3877⟩,⟨Z609,Z1813,Z2833,Z3970⟩,⟨Z864,Z2154,(R u128 Z3301 128),Z4055⟩⟩,⟨⟨⟨Z156,Z4141,Z156,Z156⟩,(R u84 Z1209 84),Z2392,Z3658⟩,⟨Z462,Z1579,(R u84 Z2688 84),Z3915⟩,⟨Z699,(R u101 Z1889 101),(R u128 Z2887 128),Z4005⟩,⟨(R u84 Z903 84),Z2250,Z3331,Z4072⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4157,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1310 u25 25) u30 30) u58 58),(R u128 Z2480 128),Z3759⟩,⟨Z486,(R u128 Z1648 128),Z2762,Z3934⟩,⟨Z754,(R u101 Z1933 101),Z3052,Z4022⟩,⟨(R (R u84 Z1020 84) u92 92),Z2267,Z3412,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1100 u30 30),Z2342,Z3545⟩,⟨(R u7 Z344 7),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z2641 u113 113) u123 123),Z3859⟩,⟨(R Z572 u44 44),Z1756,Z2798,Z3955⟩,⟨Z797,Z2030,(R u128 Z3247 128),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4129,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1169 71),Z2372,Z3617⟩,⟨Z444,Z1550,Z2675,Z3895⟩,⟨Z628,Z1834,Z2843,Z3974⟩,⟨Z881,(R (R Z2167 u105 105) u122 122),(R u128 Z3308 128),Z4059⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4145,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1220 84),Z2418,Z3675⟩,⟨Z472,(R Z1600 u91 91),(R u84 Z2693 84),Z3921⟩,⟨(R u7 Z707 7),(R u101 Z1895 101),Z2908,Z4009⟩,⟨Z907,Z2254,Z3339,Z4076⟩⟩,⟨⟨⟨Z293,Z4161,Z293,Z293⟩,(R (R Z1314 u30 30) u58 58),(R (R Z2563 u49 49) u58 58),Z3764⟩,⟨Z496,(R u101 (R u65 Z1692 65) 101),Z2767,Z3938⟩,⟨Z765,(R u101 Z1938 101),Z3158,Z4027⟩,⟨Z1025,Z2274,Z3434,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1123,Z2346,Z3566⟩,⟨(R u71 Z369 71),Z1532,(R (R Z2646 u113 113) u123 123),Z3863⟩,⟨Z581,Z1760,Z2806,Z3959⟩,⟨Z808,Z2056,(R u128 Z3293 128),(R Z4047 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4133,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,Z2376,Z3633⟩,⟨Z452,Z1556,Z2679,Z3902⟩,⟨Z652,(R Z1844 u44 44),Z2859,Z3978⟩,⟨(R Z885 u20 20),Z2201,(R u128 Z3316 128),Z4063⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4149,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1232,Z2432,Z3712⟩,⟨Z478,(R (R Z1628 u30 30) u64 64),(R u101 Z2729 101),Z3925⟩,⟨(R u7 Z722 7),(R u101 Z1901 101),(R u59 (R u57 Z3003 57) 59),Z4013⟩,⟨Z917,Z2258,Z3359,Z4080⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4165,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1362 u25 25),Z2579,Z3782⟩,⟨Z523,Z1724,Z2773,(R Z3943 u91 91)⟩,⟨Z772,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3182 u30 30) u61 61) u64 64),Z4031⟩,⟨Z1032,(R u37 Z2291 37),Z3445,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4121,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1128,Z2359,Z3572⟩,⟨(R u1 Z398 1),Z1536,Z2650,Z3873⟩,⟨(R Z598 u92 92),Z1765,Z2811,Z3964⟩,⟨(R u1 Z817 1),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u128 Z3297 128),Z4051⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4137,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1197,Z2382,Z3651⟩,⟨Z456,Z1560,(R u84 Z2683 84),Z3907⟩,⟨(R Z676 u30 30),Z1868,(R Z2881 u64 64),Z4001⟩,⟨Z895,(R (R Z2219 u105 105) u123 123),Z3322,Z4068⟩⟩,⟨⟨⟨Z247,Z4153,Z247,Z247⟩,(R u121 (R u89 Z1279 89) 121),(R Z2459 u64 64),Z3753⟩,⟨Z482,(R (R Z1632 u30 30) u64 64),Z2754,Z3930⟩,⟨(R u71 Z736 71),(R u37 Z1912 37),(R u59 (R u57 Z3013 57) 59),(R Z4017 u91 91)⟩,⟨(R Z969 u91 91),Z2263,Z3384,Z4086⟩⟩,⟨⟨(R u71 Z332 71),Z1401,(R (R Z2591 u113 113) u122 122),Z3825⟩,⟨Z546,Z1735,Z2786,Z3947⟩,⟨Z777,(R u101 (R u71 Z1997 71) 101),(R u128 Z3199 128),(R Z4035 u91 91)⟩,⟨Z1054,Z2329,Z3458,Z4103⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487947 ok2487947)
