import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2487445 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123159530176596) (lf 286725) (lf 286725)) (lf 4362543153) (lf 15638241481) (lf 3539287)) (node (lf 5570224147) (lf 1925315) (lf 62129856946281) (lf 3383707)) (node (lf 53330676293657) (lf 136903762043033) (lf 17114587327) (lf 10469457948)) (node (lf 62126769446957) (lf 1585320401457348688) (lf 3359011) (lf 13087801408))) (node (node (node (lf 319495) (lf 131956428636256) (lf 319495) (lf 319495)) (lf 55530236715013) (lf 62129722712165) (lf 3514795)) (node (lf 47832447000599) (lf 1827023) (lf 1007735) (lf 12885426183)) (node (lf 55528357404707) (lf 1810525) (lf 16980517057) (lf 11543167020)) (node (lf 11437512784544570728486) (lf 13134568226422339960868) (lf 3473719) (lf 1695939))) (node (node (node (lf 7379382255801213173892) (lf 139654620758136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 98531217785703672605851654) (lf 139104396091627) (lf 3309933)) (node (lf 10404224882845128286226) (lf 5704933395) (lf 7986667575) (lf 15301927012)) (node (lf 15570698376) (lf 123709890978005) (lf 3285391) (lf 475190)) (node (lf 8389091357) (lf 130857454854342) (lf 3178821) (lf 17046683715))) (node (node (lf 1433759) (lf 7969930299079227113608) (lf 69826572574827) (lf 3408249)) (node (lf 10805829783) (lf 12618104422856248672278) (lf 8255266875) (lf 10201096216)) (node (lf 4228259887) (lf 53332690034719) (lf 3260687) (lf 12885426234)) (node (lf 69823350956063) (lf 66528037642313) (lf 3293515) (lf 14362992726)))) (node (node (node (node (lf 1597573) (lf 136353669906516) (lf 1597573) (lf 1597573)) (lf 106115624206496) (lf 9150666052579048063176) (lf 3277149)) (node (lf 14295474329) (lf 6241787981) (lf 62129856716849) (lf 3506559)) (node (lf 87046201075363972919820304) (lf 119311307448473) (lf 17114833121) (lf 109961632350236)) (node (lf 11216124826914795126800) (lf 1585320401323032608) (lf 3211559) (lf 116561118134336))) (node (node (node (lf 1368199) (lf 126459138850916) (lf 1368199) (lf 1368199)) (lf 97926681079912863791333380) (lf 59930565189677) (lf 3424613)) (node (lf 86871620378758) (lf 62128917192781) (lf 1007699) (lf 1597575)) (node (lf 30239724199971) (lf 68725718605909) (lf 16711950529) (lf 13087637548)) (node (lf 11437512784544503480342) (lf 15839568068) (lf 3522875) (lf 14362894422))) (node (node (lf 253969) (lf 8486430125394151096454) (lf 139104127639725) (lf 3309935)) (node (lf 2214830107) (lf 1744981) (lf 206716307161144) (lf 16107233392)) (node (lf 58827831861283) (lf 139103322218653) (lf 3416479) (lf 13422362678)) (node (lf 8388976669) (lf 1071984270166769830) (lf 3211591) (lf 116561655005256))) (node (node (lf 2214731789) (lf 647245) (lf 69826572574767) (lf 3506553)) (node (lf 1318945) (lf 999917878962077846) (lf 1711436586065690716) (lf 13892780056)) (node (lf 7449468967) (lf 69825364451415) (lf 3227927) (lf 647226)) (node (lf 69823216705567) (lf 128108608659657) (lf 3342673) (lf 15302516836)))) (node (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 680003) (lf 7449960547) (lf 3277151)) (node (lf 1745053) (lf 14027432077) (lf 13577312605488510992464) (lf 10469212167)) (node (lf 123708011454621) (lf 136904298930329) (lf 17114800321) (lf 117658213859356)) (node (lf 16174686381) (lf 7181492323) (lf 3309867) (lf 126456722931776))) (node (node (node (lf 40133852274697) (lf 131956831289446) (lf 40133852274697) (lf 40133852274697)) (lf 117111478853765) (lf 68727060930637) (lf 3359079)) (node (lf 1261025489527685128) (lf 62128917192721) (lf 8121147495) (lf 1695879)) (node (lf 10847144907794593103878) (lf 53332555767837) (lf 1144052860462039232) (lf 116559775957036)) (node (lf 66524816023577) (lf 61029942616135) (lf 3350935) (lf 15302418532))) (node (node (lf 647199) (lf 40136939708425) (lf 132507057627309) (lf 3441009)) (node (lf 2214846487) (lf 186922681647172) (lf 16712007896) (lf 16912539772)) (node (lf 3288703013) (lf 9298167940976811344076) (lf 3383707) (lf 14362001462)) (node (lf 1564735) (lf 66527500755045) (lf 3408201) (lf 126457259802696))) (node (node (lf 5435957257) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 3375485)) (node (lf 53328528793625) (lf 123709622509781) (lf 69827243663455) (lf 125354526933016)) (node (lf 12819226795) (lf 140202833862871) (lf 3424537) (lf 15033172026)) (node (lf 140200686117039) (lf 16175145191) (lf 3391829) (lf 16107823216)))) (node (node (node (node (lf 1613957) (lf 138552827412566) (lf 1613957) (lf 1613957)) (lf 1613893) (lf 16040960235) (lf 3408225)) (node (lf 30238247673875) (lf 778319) (lf 13577312604388730732592) (lf 442375)) (node (lf 8265006124671624773776) (lf 1794139) (lf 16980582641) (lf 131951865233436)) (node (lf 34638441930775) (lf 13134568226422340206660) (lf 3326257) (lf 139650862661696))) (node (node (node (lf 13490004101) (lf 136355548954736) (lf 13490004101) (lf 13490004101)) (lf 8412634141899923931268) (lf 68726792429613) (lf 3539303)) (node (lf 1261038684137005064) (lf 8265082710607389065360) (lf 8523800663) (lf 14362402902)) (node (lf 15570698406) (lf 68725718556749) (lf 3187075) (lf 131952938975276)) (node (lf 4362559517) (lf 108203214782563847118798918) (lf 3473729) (lf 16643981379))) (node (node (lf 1302673) (lf 12101424440460528091144) (lf 139104127393965) (lf 3359091)) (node (lf 4228112407) (lf 1761367) (lf 8389615675) (lf 94568200896536)) (node (lf 96768634470540) (lf 9298167940976408625308) (lf 3326217) (lf 16107044918)) (node (lf 35738356211759) (lf 66527500755017) (lf 3162443) (lf 139651399532616))) (node (node (lf 10805715085) (lf 1925325) (lf 132507192058031) (lf 3473789)) (node (lf 53328528777233) (lf 136904298930391) (lf 14093884496544902529086) (lf 138548666662936)) (node (lf 35737416622125) (lf 53332690051153) (lf 3277083) (lf 16643981370)) (node (lf 1581121) (lf 132506789388489) (lf 3359063) (lf 16913129596))))) (node (node (node (node (node (lf 286739) (lf 125358553464916) (lf 286739) (lf 286739)) (lf 4362543137) (lf 16712081641) (lf 3359067)) (node (lf 1234031379621265427) (lf 1925339) (lf 62129856946257) (lf 3408255)) (node (lf 53330676293649) (lf 123709622493385) (lf 140203706269886) (lf 105563585773596)) (node (lf 62125695672337) (lf 12986944728738600452128) (lf 3227941) (lf 109964048269376))) (node (node (node (lf 581639) (lf 136354475212896) (lf 581639) (lf 581639)) (lf 55531042086981) (lf 68727060930667) (lf 3539297)) (node (lf 47832446984211) (lf 1958095) (lf 974947) (lf 12886007872)) (node (lf 55528357404677) (lf 53332555817045) (lf 16980385985) (lf 11543199788)) (node (lf 11437512784544570728470) (lf 129757943210180) (lf 3506487) (lf 14227767363))) (node (node (node (lf 24740957888517) (lf 139654889193596) (lf 24740957888517) (lf 24740957888517)) (lf 98531217821735768159698950) (lf 132507057873069) (lf 3211631)) (node (lf 10404368998033204142098) (lf 6107619411) (lf 2039929) (lf 15435874311)) (node (lf 1400875) (lf 139103053766869) (lf 3293443) (lf 12885426230)) (node (lf 4362444829) (lf 130857454854310) (lf 3195205) (lf 17047249022))) (node (node (lf 1695903) (lf 8560226109437932765320) (lf 62129856929839) (lf 3424633)) (node (lf 10671579287) (lf 12618104419007622332438) (lf 8255135803) (lf 13087473688)) (node (lf 7449485359) (lf 69825498701911) (lf 3293455) (lf 548922)) (node (lf 34638576148511) (lf 13282196222757368004680) (lf 3342667) (lf 15033172047)))) (node (node (node (node (lf 13020217476) (lf 138552693194836) (lf 13020217476) (lf 13020217476)) (lf 1597507) (lf 1925227) (lf 3162463)) (node (lf 1253509) (lf 7315529805) (lf 62129722695761) (lf 3539327)) (node (lf 106113677910173) (lf 136903762026649) (lf 17114833089) (lf 10469629980)) (node (lf 12953460911) (lf 6913040483) (lf 3227943) (lf 117660629778496))) (node (node (node (lf 1630343) (lf 131956697071716) (lf 1630343) (lf 1630343)) (lf 117111747322053) (lf 68727060930661) (lf 3457381)) (node (lf 117658348609670) (lf 53331750395921) (lf 811091) (lf 13422362631)) (node (lf 56628540137507) (lf 51133398294557) (lf 16175079617) (lf 109962706092076)) (node (lf 35737953558553) (lf 129757943210180) (lf 3195197) (lf 15033172035))) (node (node (lf 385041) (lf 8486466157489704943750) (lf 139104396091621) (lf 3342703)) (node (lf 6241394717) (lf 51132995625029) (lf 1693419988264484920) (lf 16643981319)) (node (lf 10994520702001000833058) (lf 139103053717709) (lf 3449251) (lf 647222)) (node (lf 1423172670513840156) (lf 130857387475110) (lf 3227975) (lf 117661166649416))) (node (node (lf 5435957261) (lf 876621) (lf 69826438324327) (lf 3539321)) (node (lf 18144022470681) (lf 122060287959190) (lf 16980484317) (lf 116558433779736)) (node (lf 7449600047) (lf 69825364418591) (lf 3277079) (lf 1695802)) (node (lf 69823216672815) (lf 15638257893) (lf 3227987) (lf 15435874383)))) (node (node (node (node (lf 9592613182895642705925) (lf 126458199326806) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 811075) (lf 7449960491) (lf 3318163)) (node (lf 1745029) (lf 15906480325) (lf 13577312605488510992432) (lf 10470088732)) (node (lf 106113677861009) (lf 136903761928345) (lf 17114734817) (lf 123155772080156)) (node (lf 132504104607917) (lf 1876069) (lf 3522861) (lf 131954281152576))) (node (node (node (lf 9739988966106397196292) (lf 136354877866086) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125907571875973) (lf 68727060930605) (lf 3424615)) (node (lf 1261038684137005078) (lf 101553310987325458780586000) (lf 8121147479) (lf 14227767303)) (node (lf 15503581351) (lf 68725987057741) (lf 1144052859925168320) (lf 123156845821996)) (node (lf 8254906427) (lf 61029942616103) (lf 3375425) (lf 15435874371))) (node (node (lf 647215) (lf 57729796874311) (lf 139104127590605) (lf 3457393)) (node (lf 4228128799) (lf 186923151433796) (lf 8523849851) (lf 17046683655)) (node (lf 7315267629) (lf 8265136760400524181660) (lf 3178761) (lf 15033172022)) (node (lf 35738356244535) (lf 57731273498697) (lf 3424585) (lf 131954818023496))) (node (node (lf 3288604689) (lf 1695949) (lf 110621361574202983892762670) (lf 3391869)) (node (lf 53330676293663) (lf 119311441764553) (lf 69827243663423) (lf 126454038577176)) (node (lf 16040452267) (lf 140202699612375) (lf 3490073) (lf 15301640250)) (node (lf 140200686117023) (lf 136904835915977) (lf 3424597) (lf 16643981391)))) (node (node (node (node (lf 1105927) (lf 139652339056726) (lf 1105927) (lf 1105927)) (lf 46734412161093) (lf 15906726059) (lf 3440993)) (node (lf 47830433718291) (lf 909391) (lf 16175194349) (lf 1105974)) (node (lf 2617548835) (lf 6376104027) (lf 16980582625) (lf 136349911810076)) (node (lf 31339772698647) (lf 13134568226422340206628) (lf 3359031) (lf 13422362691))) (node (node (node (lf 10268844169) (lf 138554572243056) (lf 10268844169) (lf 10268844169)) (lf 1630279) (lf 59930162339885) (lf 3228009)) (node (lf 972865490711134344) (lf 8855446076609906966672) (lf 8523800631) (lf 15033171975)) (node (lf 127555161342088) (lf 51132995575837) (lf 3195139) (lf 136350985551916)) (node (lf 8389140539) (lf 108203214782563847118798886) (lf 3506497) (lf 16644595832))) (node (node (lf 1433745) (lf 12101532530700077023240) (lf 9298226494919463764140) (lf 3391859)) (node (lf 6375596055) (lf 47834326425623) (lf 8523833451) (lf 10200989720)) (node (lf 129754184655018) (lf 1826911) (lf 3162383) (lf 16643981366)) (node (lf 35738356211743) (lf 66528037642341) (lf 3195211) (lf 14227767375))) (node (node (lf 14026940557) (lf 1794255) (lf 9372026984762365821102) (lf 3506557)) (node (lf 53330676293661) (lf 123709622509721) (lf 14093884496544902398014) (lf 139648178307096)) (node (lf 62125695688749) (lf 53332690051105) (lf 3522847) (lf 16912449594)) (node (lf 4362592313) (lf 16175145189) (lf 3408215) (lf 17046683727))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458065109076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4362477601) (lf 16175145161) (lf 3391835)) (node (lf 10537345157) (lf 1053962173398220994) (lf 62129856946225) (lf 3441023)) (node (lf 87045020344130017658339344) (lf 123709622493337) (lf 17114833145) (lf 10469531676)) (node (lf 62126769446929) (lf 1585320401457348640) (lf 3309861) (lf 12885549120))) (node (node (node (lf 1122439) (lf 138553498501216) (lf 1122439) (lf 1122439)) (lf 55531042021381) (lf 62129722712109) (lf 3375461)) (node (lf 47832447049751) (lf 1712209) (lf 974931) (lf 1597447)) (node (lf 1315075282931302404) (lf 68725987057755) (lf 16712081633) (lf 105564659515436)) (node (lf 11437512781245968597014) (lf 15839592677) (lf 3522871) (lf 14228676692))) (node (node (lf 95118293082253) (lf 127008023060679) (lf 139104127639781) (lf 3244399)) (node (lf 10404369013426501156891) (lf 5839151123) (lf 206716307161192) (lf 15436144742)) (node (lf 58827026571307) (lf 139103053766813) (lf 3326211) (lf 548918)) (node (lf 8389140525) (lf 1071984270166769830) (lf 3227973) (lf 13422420040))) (node (node (lf 1695919) (lf 8560262138234951729288) (lf 69826572574823) (lf 3449251)) (node (lf 14966579351) (lf 12618104422856248573974) (lf 2072701) (lf 109961363914776)) (node (lf 7449468971) (lf 53332690001951) (lf 3326223) (lf 1597498)) (node (lf 69823216705591) (lf 132506789404901) (lf 3178833) (lf 15034081376)))) (node (node (node (node (lf 1089541) (lf 139652204838996) (lf 1089541) (lf 1089541)) (lf 565315) (lf 7449976939) (lf 3211615)) (node (lf 1745049) (lf 6241755205) (lf 62129722499121) (lf 10200743943)) (node (lf 106113677893785) (lf 136904298930377) (lf 17114800369) (lf 13892812828)) (node (lf 16174686383) (lf 7181475939) (lf 3309863) (lf 123158187999296))) (node (node (node (lf 1122313) (lf 136354743648356) (lf 1122313) (lf 1122313)) (lf 125907840344261) (lf 62129722662989) (lf 3506533)) (node (lf 1253401) (lf 62128917192777) (lf 1666398940256026706) (lf 13422878792)) (node (lf 56628540203047) (lf 53332555767885) (lf 1144052860462170336) (lf 11543371820)) (node (lf 66524816023607) (lf 1892455) (lf 3326269) (lf 15033983072))) (node (node (lf 647185) (lf 1646665) (lf 132507057823917) (lf 3375473)) (node (lf 14832345229) (lf 1531274456545771588) (lf 206716307046456) (lf 16644104312)) (node (lf 15704899755) (lf 139103053717661) (lf 3522821) (lf 1695798)) (node (lf 1423205656265441308) (lf 1908841) (lf 3293511) (lf 123158724870216))) (node (node (lf 2214731785) (lf 745551) (lf 69826438324271) (lf 3187075)) (node (lf 53328528793629) (lf 118761685827734) (lf 16980476124) (lf 117657945423896)) (node (lf 11879702695) (lf 105784551419033653416149022) (lf 3375385) (lf 14227767354)) (node (lf 69823216672799) (lf 136905372803303) (lf 3277139) (lf 15436734566)))) (node (node (node (node (lf 1122437) (lf 131955757547606) (lf 1122437) (lf 1122437)) (lf 1614019) (lf 7181459499) (lf 3342687)) (node (lf 116558702772356) (lf 663631) (lf 13577312605488510795824) (lf 11543085063)) (node (lf 123708011454617) (lf 9150593986187843240088) (lf 17114734785) (lf 125354795368476)) (node (lf 12953460881) (lf 59930430971973) (lf 3178801) (lf 136352327729216))) (node (node (node (lf 9740205138888510980100) (lf 138553901154406) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 125908377182341) (lf 62129722466349) (lf 3457383)) (node (lf 1261038683667218440) (lf 101553901283135817486237712) (lf 8121147447) (lf 14228185172)) (node (lf 126455515504774) (lf 53332555702301) (lf 1144050660901912768) (lf 125355869110316)) (node (lf 11585104751532957843482) (lf 61029808365639) (lf 3408193) (lf 15436636262))) (node (node (lf 9961593105864873607174) (lf 44535120437257) (lf 139104127590573) (lf 3482023)) (node (lf 6375612447) (lf 14832836821) (lf 8389615723) (lf 17046757502)) (node (lf 7315234853) (lf 9298167940976811344028) (lf 3211529) (lf 15301640246)) (node (lf 35738356244527) (lf 66528037642343) (lf 3457353) (lf 136352864600136))) (node (node (lf 5436088337) (lf 1679555) (lf 132507192090855) (lf 3416479)) (node (lf 35736342732825) (lf 136903762043093) (lf 69826438225983) (lf 131951596797976)) (node (lf 16040452263) (lf 9371954918371161129118) (lf 3522841) (lf 15435874362)) (node (lf 105565935485086) (lf 16712016103) (lf 3473749) (lf 16644694136)))) (node (node (node (node (lf 73735) (lf 125359358771296) (lf 73735) (lf 73735)) (lf 55530505183301) (lf 16040943787) (lf 3473761)) (node (lf 30238650343447) (lf 1712335) (lf 16175177961) (lf 475143)) (node (lf 6644097059) (lf 104576584825608357357961242) (lf 16980582593) (lf 138548935098396)) (node (lf 34638307581975) (lf 13134550210374361710628) (lf 3408183) (lf 13423370312))) (node (node (node (lf 13490069641) (lf 139654083887216) (lf 13490069641) (lf 13490069641)) (lf 56630687899719) (lf 110016824881924623630434348) (lf 3359083)) (node (lf 32437539397651) (lf 5839167571) (lf 7986798679) (lf 15033491552)) (node (lf 15570616456) (lf 68725718556701) (lf 3227907) (lf 138550008840236)) (node (lf 3959791645) (lf 108203214755541699262988326) (lf 3522881) (lf 16912449603))) (node (node (lf 1302663) (lf 12101532530700077006856) (lf 1957999) (lf 3252619)) (node (lf 6375858207) (lf 52232641372183) (lf 8523833435) (lf 10201022488)) (node (lf 129754184654988) (lf 53332690034775) (lf 3211535) (lf 16912449590)) (node (lf 69823350956087) (lf 62129454227529) (lf 3244363) (lf 14228774996))) (node (node (lf 14026940553) (lf 1925327) (lf 9372022478413690945710) (lf 3539325)) (node (lf 35736342700049) (lf 136903762043081) (lf 14093884496544365527102) (lf 94568469331996)) (node (lf 62126769446959) (lf 53332689952801) (lf 3178785) (lf 17046683706)) (node (lf 4362592305) (lf 136904835899593) (lf 3424599) (lf 17047347326))))) (node (node (node (node (node (lf 1106053) (lf 131955623329876) (lf 1106053) (lf 1106053)) (lf 11806208975238511067168) (lf 16712016073) (lf 3178845)) (node (lf 1286297) (lf 5436448837) (lf 62129856913457) (lf 3473791)) (node (lf 87046200935750735069642768) (lf 136903762026697) (lf 17114833137) (lf 13087506460)) (node (lf 11215908654132681342992) (lf 1585320401457250336) (lf 3162407) (lf 13893107776))) (node (node (node (lf 1237127) (lf 139653010145376) (lf 1237127) (lf 1237127)) (lf 97926090784102505085681668) (lf 68726792478821) (lf 3391845)) (node (lf 84023517438318590189256710) (lf 53331750395977) (lf 1007715) (lf 1105987)) (node (lf 1368103) (lf 53332555816989) (lf 16712081601) (lf 11543273516)) (node (lf 93696104730989123407757334) (lf 15571132612) (lf 3359035) (lf 14362001475))) (node (node (lf 95118293049477) (lf 7896134315035445444742) (lf 130307900350637) (lf 3285391)) (node (lf 1286173) (lf 102157552558725185994768402) (lf 1693419988264484920) (lf 16107044871)) (node (lf 58826892337187) (lf 139103322218709) (lf 3350935) (lf 1597494)) (node (lf 8389140509) (lf 127558852591782) (lf 3162439) (lf 13893173320))) (node (node (lf 927837191354318982) (lf 8560262142083443769480) (lf 62129856897071) (lf 3473785)) (node (lf 14966841503) (lf 122060287959238) (lf 8389501021) (lf 10201194520)) (node (lf 4228243495) (lf 69825498701855) (lf 3358995) (lf 13422362682)) (node (lf 69823216705583) (lf 136904835916005) (lf 3211601) (lf 15301640271)))) (node (node (node (node (lf 4630585349) (lf 123159664394326) (lf 4630585349) (lf 4630585349)) (lf 581699) (lf 7315742819) (lf 3244383)) (node (lf 1286277) (lf 7315628109) (lf 62129454063665) (lf 10201653272)) (node (lf 106113677893777) (lf 123709622395033) (lf 17114800353) (lf 116558702215196)) (node (lf 12953460909) (lf 6778806307) (lf 3326247) (lf 125357211287616))) (node (node (node (lf 40133852209157) (lf 138553766936676) (lf 40133852209157) (lf 40133852209157)) (lf 125908377215173) (lf 62129722662957) (lf 3539301)) (node (lf 31338296188951) (lf 53331750363153) (lf 8523817079) (lf 1105999)) (node (lf 10846928735012479320070) (lf 68725987057749) (lf 1144052860462170304) (lf 13892943916)) (node (lf 66524279136281) (lf 57731273482311) (lf 3277119) (lf 15301640259))) (node (node (lf 385055) (lf 44535120453701) (lf 139104396091565) (lf 3408241)) (node (lf 1302559) (lf 186923151433810) (lf 16712016089) (lf 16912449543)) (node (lf 1417261) (lf 139103053652125) (lf 3547567) (lf 14227767350)) (node (lf 1423205655862673436) (lf 62129454243941) (lf 3342663) (lf 125357748158536))) (node (node (lf 3288473609) (lf 876623) (lf 69826438291503) (lf 3219847)) (node (lf 35736342749209) (lf 122060220711062) (lf 2089087) (lf 123155503644696)) (node (lf 11745452199) (lf 105785658223678075989245982) (lf 3408153) (lf 14362001466)) (node (lf 96114251527134608856825886) (lf 132506789404873) (lf 3375445) (lf 16107044943)))) (node (node (node (node (lf 1155205) (lf 136353804124246) (lf 1155205) (lf 1155205)) (lf 1630403) (lf 109412288176133265261609002) (lf 3375457)) (node (lf 1237015) (lf 647239) (lf 13577312605488242360368) (lf 11543830572)) (node (lf 8264866511433774596240) (lf 9150593986187708924056) (lf 17114603713) (lf 126454307012636)) (node (lf 16174817457) (lf 59930162274341) (lf 3309873) (lf 138551351017536))) (node (node (node (lf 10268778629) (lf 139653412798566) (lf 10268778629) (lf 10268778629)) (lf 7822338331541218279556) (lf 68726792429645) (lf 3506535)) (node (lf 10330428900450345598984) (lf 132506252353737) (lf 8523800679) (lf 14362001415)) (node (lf 11812520072) (lf 68725987057693) (lf 3162371) (lf 126455380754476)) (node (lf 4362559533) (lf 61029808136231) (lf 3440961) (lf 16107724912))) (node (node (lf 1187975) (lf 12101532530700077023300) (lf 130307497500845) (lf 3539313)) (node (lf 2080595991) (lf 120960776315076) (lf 8389615707) (lf 85772107743256)) (node (lf 90673421184014633310388236) (lf 9298167940976811278492) (lf 3227913) (lf 15435874358)) (node (lf 69823350956091) (lf 62129454243913) (lf 3490121) (lf 138551887888456))) (node (node (lf 5436219409) (lf 1794253) (lf 140203907735783) (lf 3441021)) (node (lf 53328528777241) (lf 123709622509769) (lf 14093884496544902529118) (lf 136349643374616)) (node (lf 1450033) (lf 1843297) (lf 3195163) (lf 16107044922)) (node (lf 139650795946142) (lf 15638257865) (lf 3539285) (lf 16912449615)))) (node (node (node (node (lf 188423) (lf 126458870415456) (lf 188423) (lf 188423)) (lf 55531042054213) (lf 1941613) (lf 3490145)) (node (lf 47830836387863) (lf 1695943) (lf 8892402629997261095088) (lf 1105978)) (node (lf 10699552938607316860963) (lf 122060556427418) (lf 16980517089) (lf 139648446742556)) (node (lf 11437260579666835849238) (lf 13134568224772871192612) (lf 3424567) (lf 1597519))) (node (node (node (lf 13490135177) (lf 138555109113976) (lf 13490135177) (lf 13490135177)) (lf 98530627489893313900199942) (lf 132507057873125) (lf 3391851)) (node (lf 50031738724379) (lf 6107603027) (lf 7986798647) (lf 15301640199)) (node (lf 127555161342088) (lf 105181121531399715726917660) (lf 3252619) (lf 139649520484396)) (node (lf 8389091373) (lf 108203214782563847118569510) (lf 3547567) (lf 16913031292))) (node (node (lf 1433735) (lf 128107668906183) (lf 62129856929895) (lf 3375481)) (node (lf 86441664369572614550798358) (lf 12618104422856248672326) (lf 8523833403) (lf 105563317338136)) (node (lf 3288719399) (lf 69825498701915) (lf 3244303) (lf 17046683702)) (node (lf 69823350956079) (lf 66527500738633) (lf 3260747) (lf 14362001487))) (node (node (lf 1812127763) (lf 1794243) (lf 1974385) (lf 3359103)) (node (lf 53328528744465) (lf 119311441666201) (lf 14093884494345342271550) (lf 10469425180)) (node (lf 35737416605713) (lf 53332555735073) (lf 3277089) (lf 12885450816)) (node (lf 4362592289) (lf 16712016101) (lf 3490135) (lf 117661971955796))))))
set_option maxRecDepth 524288 in
private def p2487445 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2019c01d0065090e01182428483008c120423f804608fa159c2950565029e00f80a6846f085411b4041804a010215cc29d057105be14e82ba8157009c05540a9804e02a209ac16f026926ae014813486eb0a841ba4239842a08e223dc2a308f5092e10b824a848f085c123447d854611f2124c2170491038e01380e2935311941c583ba934f1dd41ec8766934b09141e049a3857a02841704965848a25922b0c56100a926861f583a68a7714ec002499f86b6140a2a4c32f0a912676333886b074116a62df85a88b4f1a042d3499b89a612bc2a4c54909d119661ec84c48c871a0432c45db84e211c42ed866f0c85266633f865e932f0d6c173497f8ed625fa4cac4d30bb2219643284e8931312c44c4499387c213122bec57d00a926461c0824f05bd263e35c835b05d1191e02a81050afb156c336857c8b5f11341d541f780b601640fb41ef83de16bc02a45618c8e1582467c4af119d26363b8877d06c61dba460c2bd118213224c5c2bd059d26261ea84c4930f0fdc1e048e5832a23924c2c5f90cbd10fe1fd843f0749260e25482cc93030af41714359855a12621aac35904ee0d524bfc69f00cd25f604b835b05d525ee161835d05bd25e626984fa92ef12cc26245378cda14dc00245c58cba17124bac4b312e70f6c26245578cba155a460c8c10599236605080f705c20e142fec8d90bf925c641b84bf0ebd25be40d84c10ebd178e2f1827092db0c844b5c41f09d925a618389548ae715cc3108669099119ce157825a8a931524339441d883a127a46dc2ad099a198e46d866292cf0c4c2038965807e09924b1c32f059d258625482ce8a7f027404c853e9283087c4a0495f855a09724aec219083e0ea24adc35b05dd256648882ce92af0bf44aac40709a1254e05089518982068a2cac1870b2a0152315c62b073123de07b83888c5723dc31548eb8c36250a2bac8eb0ae515c633285708a9f153c2ba455d8aba01524a7c23d129b0e2c1dc494b80aa1794336855a9293197c264494789660af4265894591820b3a436c2ad02020974103886d0ba5250e1568388919f12d43af45dd8bba09c2444c8cf126917c644485f092830e2c1cc48f9880e23e21bdc37b016524fe08080b2927b101c3ec493b91a20e7249cc21f11ad24de1988935843e0b4a499c21905a5177e25883d90995150613885410bbd24c60b7814c925f133405986690c4215ca496c233074d24ae12283e9078d24a600f8021034917e634085f88b5f158432385ae924f0ffc09e4925845e0fa41d3492389621322490c4af0991247e26484b50dfd176625784c68a7314e42ec8270923b11941b184fc92370e2c1cd4919830a245e1588498922b01bc036820692271034208839889ff0af417044fd89fe128427e49118cee17ce33285f2921f12ec0f281a2921b1194248490b848a0bba484c5db04e1241e0db877a91eb0d8c27d47ad91ea1e32383c7ad00151a4e38386930015241625984c8920712d426441f183e207cc03348a7865e0e22318c8a70c61240622a83a491ff112c1d248fd832205022a5c6510a96198c26247b18f62002a47dc24505d923e618984d08a93152433084c88dc71a3c371800a91ef195433c47818d461e0400548f58a361e5a479c38b07a20e72478c1d1041123be0058215042e09923ddc6cd0f76002a476c18f028123ae310867a8c4f189c2a488e98cc21312473c29d053e099a3cec79d0d5a002a431c8630c4d23960c5806691c7193c470c6750c4d233646688c691bf07240de877a91bb08bc1d448db871223662a5861a91af0af416848d58a96198c26448d387b6131a2bbc66f0aed234625582d08f6f1b243db800a919f0e2444dc89b0be1233646084ca9197230416948c99192063c0c8879291931c940cb87389107220c31348c786620b4a462c401074d230e0c78136918321a433048bf879a04f245ec08d10111e963d2800a856f0adc13348bb87aa131a45cc6b50fba019a314c6650c511d963b2869f001522de284878c916b1f5c29187cc9167045405d48b18a9617cc16948af832e04fa456c31305fe205a455c401027922a633f8616914f1a0432648a583ca13ea2cdc59b0d0215b2451c46708be228602a82710aba19bc2ed461f8c42187a44fc30b09a12276339889b8cea186244cc8790c9d225e33f864c8c67199431945a58a9e169244ac33101f60e1233fc6810cfd224e31986650d092246332866281c7038c054488f8d0a167e332859e911b1a14445c6650bf9222633a856e8cb319642564887857a0cf4167488580aa00d42ad866d0aa515962e7854780aa151c2b248838a9219842634881866e0e1243fc127027515462cd85510cbe131a43ec44d074921ee18087ca90f319d4339487790e2197a43ac127027121ce340863090e31a042cd486f8cc621b633285b68a7f001402a853b0cde157229ec0050a7e14f2435c6550c5516f62a785bc90d319d42f84867800a09c429e865d0bb9151600285470a89219633988638cea1982430c055031216562ad866d0b29217e3b387730eda217610f82cc85030a04005485b8982216605082e290af04b423383ba90ab02940ed81a290a70aa419a838890a31d5c1ea8758909f08bc16b484d909620a41ea882a90970f6c1e8883090931d541ed8758908f1de40db873a908b1a6c35181ad0d99) (ReplayFast.packedGroup 6 0x16042dc4a7385ea0b9a52ac95314aa18fa535ca6b0a521e5c538c1b90ef529be11f8a6d8b961772535c82501ee0cc4201840707fe20ec3eb89cd105d29a609388c294cf15ec2d0423985ae006411c45c3844e170c2aa4a65875200643b2489789ee225c2484a638ae2186a530c1c714bf281c3804a5d89720d8c27b4a5b85a6270410d88a094b317c405a4a57873212ac1664a558bae168a529c897092d294638b8a4f811e182a526c6ff1497023c31048b1865e22c42744a49856203fc4534a47855a03dc45348a38932124c15882a91145291615e8962948707944d18a41911e254a458c8b10ced28fe4cc84fa947b034406d83849477023c31d4a39871e12b251bc1630bb528d61c6839883c702740f14a338bba0e3c29e4a318d221c1445049d78bc228244eb88a0945f079427c4a2d84e21902515c2bf059911b623684f8945303c404e80b6944f118427c4a258e26288e047863c94430ce450fc43109d1287614a82990701286e108820d059928664948698942f0a5414d84909267107c2738933075128564d989ed1141284e3f387af0d7e2282502c9151409275622f83b883c7078c0d1494b9386275421685e08567124c24c816912960aca508c7f90012002a507c44f08b228363f880090f6d282e25984fe941307b40f5855c940f023c3b24a0581fa02e2501c0f907111ed624c87b50562157219fc607067d280604786e288c714ec29e855d08c617724ffc16309f127f6191838493f7007c00e80b693f3142c2918826916f22dc3cc49f78a12141c41049f5852a0a6c24b49f385120a1c16949f1852a0a641c3440f8822103c24948d78ff6142c3c2460985520cb41c04607859e0a34168433f8a82182419f458993c215342b086070c220aec15e88d7059e0a3419f432b8a76162218ec5230a422082065c0cb059d02fe15f80bf0656278418e49ef93c20aea4f6c211041a0b424f5c7e30a3e1fba4f4c9e90f32141c3c949e98a16148441e49e788aa13b24f2c60d0575278e07780db0165278615f831b059d277e15f832306be0c720f4c4df01b607a206ac0d301aa13ea084c57d0211277614d829909ed276e10882130c85276626f836703d11ed624c849305521ed20f3c4df03ce275e23484f893ab270c1d082230bc1274e22e83c2927f243c2cd893e93a310b42ee49cf83ae11ea4e6c2ad1111272e30b83849393119425b84f6938f0e1c4e2c48909f9270e210838d0735270615f8323059d26fe2308421092507a60f484fa937b225c24949bb805a02e24dbc81f136e204a354c7870d5126e63c682f90f1526de15e89ac936b002434949b3803e007405a49b183be07842a1462f856a14e42f245d191c217421cec62f073926be08080f50e2526b619882ce9347137c3d2490987ce0e9223dc4df0f4105d61e083c702ea11ea47ac4f7111a0b7a3e1c323065a178a3dfc2af054e1af23dac4610bc11ec62b385810932125c20f845d07460f0410c87a98476095a3d2c4b911e90fce17e83f309a11e8625b846509f11e7e2a185cb04811d1e1c583bc8e5300243b2470780121eea35ec35f06ce2282041c2c10132020a35ac2c1059d1ac628e85050f311aa600487808d4b16ac2ae4681811e1eea0b2c4df09f206d40b284130ceb015432484708cdf0aa4450466d8c220aea332c51d0a361e3232ec2970aca090a149c65d0dfa06dc3804237874e0e9414982368cbb06e40e187228cb712ec0d046558a8e1852329c18f0411156e1af83630bc615042ad8545071e190a31fc4c1134518f635e870680171b4400546218d36188231dc6b50f49184e35c86128c171b1430546358d821ec2302c6d50c09180e34b8602850b1ac414245ed8d5e17b22d8c01b0b61085e015821684171a9c1054135805204d2125c29f0495091e14f824684930a7c12445ff8d6217fa121c2970485090614b8240847f0a5c11f4243841e090a120c20f048108fe107823e850b1aa4142400980120a12005c7bf001518863a3800a8c271ea4005460b8f6a002a302c7c30015180e394800a8bff1e8400545ed8f3e002a2d8c6a5001509fe13f800a842f085c005420b8416002a13ac2750015085610a800a8b5b16c42d645998b6216622c7c5b10b1d15662d8855884e3184c13840558c260152002c6130009173630985cc858f197416345eb8cba18ea2c5c65d0b15160e32e85828ad319742b445cb8cba172a2f0c66f121114ee337853a8b8719bc2e145ab8cde16aa2a6c66d0a99161e33685868b8f19b430545bf8cda171a06fc5bf01bd004e2df80128b2716fc2c945d38cca174a256c6750959158e33a85628abf19d42af45d78c4217fa2eac6210bad160632a86528af7195431a45678caa175220bc681082d0c76340831c823f1a0408f40838d02020a256c65b0959105e31e84168ac718fc20b431d8c060c722afc60506390b1e2f582c68ab717b416342718bc209c208fc581023d037e2bd80de8107159c04140558ac601522a6c55b00a9150e2af80548027153400940058a86001229fc01f0a7d215626088548bb70a6c2ed48db87c2236a442c01d1109215e25f885692370f4448d48ab87f623f2239c03f115504be010812e8263008409842c784220b1a15ac295056908a6106822888e30a6c238436f853611ca1b6c29906dd0aee14c836c844f08341134035803a)) (q (ReplayFast.packedGroup 6 0x224c1df49df80fe29843bd49c587ae08f412d489d89d222741c045fd8bfa0b7a4d8c33701121c024a6c3cf096e11944a649a9879e26a24a7c4b908ca253a44dc42b0ee521b61ff84d08c3b128c253860790ca13122dcc1ad098d168e17682e701ca02a22cfc7a1094e0ee22bdc4890cde136c27c45658b46167c2eb8685153101fe03f851d0ec21d040d5848f8dba121e045876488430cc44d6889b07090c661fa84d083c3091c1e0409f855a0e1a03fc5050efa14643bb851d0ec2146c3b8857b00fe0c64210809f03c20d9c0798487070e123c54f85b3040d121e30b86230cfe16f427e8487040d108603f857b0a3614743b085190a0a1df43bb8771055210844c6830105fa0bd436e87670eda04041ee83d7065a1dcc3ba83890b72188c2e987230b7a060410344218a361dc428c8777055215ec28e8761084218241c3876d02022a42210c07f0af6133c28e87610a3214143be87770d3e185c43884210eda0bd41838767048e0f5c3ba886d078d108630c88690c2e19fc2bd851b0a3a1d8428c85050efa1ddc3b884210ede0af4303442185fa1d9c2b384a50952174c27d431980fe15ec267851b0a3a1d8428c85050efa1ddc3b8831906be108430e86170c321594434876f05fa0bd43b3876d07ba0c8c15f8773059a29f410c83a28c3b0e1c1c0810106462a4a2b2c4dd0cfe174c3d2442186be0ab454f87670c2e0c4c18386dd0eda04044fe409f8af6146c28e87610a3214143be87770ee2027c3b3831305fa0c1c36e876f131a1db425c82bd084211942b284db0722297425686828acb040434e87630ed2159455144218ece0c1c3b682fd0ede0af418986dd02021a743b18769084217742e58241153a159630085f90b7a185c545866f070d108625c84db08c2297447a868b0d1209042de861f0b962a2c1c382b10a85027e03f857b0a3614743b085190a0a1df43bb8771055a0f741eb87730eea108426d8461013e16e43918181092a193433f8a5d0ede0c042e986dd020215922dcc455121115961038a75092910863ba87730ee20ab43be869d0ec61da42f08565131a0c0436e81010ba6187435e846902fa2a2c21085b88c3b04040c28031040e16dc2b880b88acb1a743b485650aba040c0c283870c4616f42e982068acb1dcc0ef846902fa13f434384218b02125404fc41f121101fe2bd84cf0a3614743b085190a0a1df43bb87710d3a1d8c3b48421013e03cc08080fb02061b74189830106161d9c3b7876d055a0af42b3861d0aba15dc2b2807f0bc118760ef846902fa294c27e4567865a086c30480c191360b3203fc4b909ba0c8c1c086170bf2277c27f807f0181159615e82ad09b6118452e86830d0e21a42c0856705a1027e34e87630ed2187415682b105521d9c18982fd060e1b743b7876d057a2a7c2d9861715160e141918aa1013e222c342856503c227141034565897226c4450824109b6118447a409f8ece0bf43b784b9060e1db418986dd0d3a1da454e84ff0482027c2b24aa18d3a1d8c3b48aa10d12175c551c63f0e812a86232891d14ba078426d88a0953f0ab43b382fd0ede12e4183876d06261b7415482b10d3a1d8c3b485f90cfe2a7427f809f13620904232891d14ba077c2d0c4db0b4126c62e785cb0a8e26c423484fc8c3b0e1c30b88710c3a1174232877510da0f0a54ec2fd060e1dbc3b684b914ff0af416f486d824e1d0425d87b183ba068230ec3870c2e19fc2e984fc8acf086410f85670ee510862bd84cf0a3614144c682fd05ea1d9c3b684210432087c1d387728acf124420f83aa88431da43b1869d0a361dc428c87770a0a1df42bd898d05fa1d9c17a876d0a3a1d8418086dd0202133c3d8886d055a108430e85670b02097424b802d02ee050230ec2ad02021a743b187690b7218743438a8b07120cb431c85d383ba1d02210c7690ec61a7443682ad06ce0d8c3ba8a7f0b7218741c4832d1516197435e82570ba61944248841f084224243b94a8b83be05f41034a7f8ace160412b849702fa1972436c2ad06ce0d8c232846908c2197435e832d04360e2453f82568f630ab4080818500622a2c24b846509ea1dd4103886d0b72087c3d887729517195c4e8c54f0171217e21089d08af715ec3a0463988ca1e8427e84db0d79168626e88a08b3b087412b457b89a20fd426884070a321ddc282877d0eea119428e876103ba12ec28d84d1079a1dc434f876704920ab42bd85a10b3a023453986dd06b6040427e88a9070d168623284bb0c7218cc2d2868509fa0d6c0d1809705d116763b68767055a2a2c23281dd09760f3434e87630ed2215c1dd812707fe1dcc10f8a9d0f4213f425484db06b60ba404b81a30b3a168443888690ace16cc42f825d065a245435e4a9d8d121a1c2ea858104ba125c0168177026d2a2e1c58a8a8af71df423287710ede263448e823d0d121a1c2eb857b05be12ac1dc4a9b89ba13da337c2b10cdd2a6617084a90f492a5e232890d0c6318c41dc4637877218dc31985d70d0a0b7c2548a5c952b0ab4444c0f706622222549c76d15230c2c36e4a8f857a0b3c16f8a8d90d217ea545c3ff0ee52a261fa8774950f024c3b24a8590ae14fa53dc76b068629ea541c0f701652a064de8a5c94ff159c30e4a7d8ed61114229872894f70d2c3944a79931a0e1253bc3fb11fd29860dd8a6094eb) (q (ReplayFast.packedGroup 6 0x1e425a874080f30f3403f87790bd6197c330866910d2187c03c877b021603843b983db07be0f443bb867f07c6113c503829287c713b419087750ece1ddc283877d08ea1db41f182ce88eb147c3b88507064229ec1a684750e02269407d8a7887c712a415e876f134a11742e984f881c301e43bd8a7701c21dda085c761079a01fc3bc8765003200541d381410ee6065c08541338a421dda085c3db0eed01e603c877700fe1de41ed877301c315d43b240678216019a03cc8a70c9a17ac1e6807f0ef217dc3b983d10eea0f8c0cb865f0cfe01e4295877102660a9428a877d01c226943b740e18cd2187c32f84d306c6038407483868267065c295877100fe1de43b5869f093e145420f877d1336134c19b8701134a1dbc070810b021e019c099813881c319fc47887a480f3065c22e847908ee1df426984f709f20d6c0e8852b093626340ae824504121dac34f807900ce038417745f7879a17da326c3cd00fe1de43b383df07c21dcc3bb85f790fa0f8a2f5c07f09921de2037c06f00e212622bac07f0ef20f341f083a704661d9a24ac07f099a1de20cac07100da0e1a0c5c883123501fe3a089b1031606ac3b0807f0e46063c3b28015002e23b409b815907ea04d203fc07f03ee1dea0c5c19503160f341fa84031136101c26787750eee1d9c52989b1015a01fc3bd869f0a521dc454882ad0ede2264559832f0ed9062e0c5802d00fe1dec53087610282063c1f1c72303ef072452f41e185ea13420cac07f15261dea0c5ca53136202b43a0807f0ef61dac34f869d0ec61da40fb8197031e062c0ca87770e46019c21980cf0a221df426984bb0a521dc41f1876d15661dbc4c680a103c2193432b864f0bf219fc2a7887905c2297405b84e90586118407f833313ad07863a089b10d3e02b429483e30eda2acc3b780a10ee201fc3bd81f7032e1ddc3b585110efa134c0ca818b00ce033c0c78723086617dc34e87630ed20784345868310f213a41928333156a03fc1bf8a970929078634f89b1015a14a4559876f0ee201fc3bd84d314ce29743ba845d154e25a40f043e38a521dc403f877b03ee065c3bb869f0ed614443be87410976134c0ca818b00ce033c0c78723086617dc4d8869d0ec61da419784e90ce219f433b86790cf619fc2a785f30b02187c52483e3017227042ba84f70c122a5a2bac4f506fa12521f1c1f7032e1ddc4d885290ee201fc3bd869f0ed614443be84d3031e1c8c219832f09d219ec30f8a490cf2160433b85f30ce219fc3a084bb032a062c03380cf0bee130c34e87630ed225e427c87a106be11a42308a970f6a150c2f588b114b6088c1f141f795321a7c4d880ad0a5207dc3b68ab30ede2ac43a080a109821dc403f877b0d3a1d8c3b484d306c629040e881eb0412149c0748777016e15b42b885f90cfe186c1708a5d070e0b0c230866e83ef14a43b885f700fe1dec19785110a4e1df43bb84d303ee082407489b100fe1dec53280b90aea13a20fbc5110efa074452089df0ede07dc0a089b1015a255c00a804093bf1d0425d807f0ef6134c1e6840311362a9c4de87768bef01fc3bd8a610ec2277c52c876f0a52255c3b88767065e17dc169893504321dcc53ac3ff074d17de4d8807f0ef629843b085290ee217dc2a780b901ee297a52cc9df00fe1dec530876113621d040508a59057a01fc3bd89631549277e3b689df14ea1dc24efc9b1015a1a7c4ef8761156614444d8876f0e8202841bb817700fe1dec3be898d09a629040e882090a4e03a43bb80b70ada15c433f861b14ba12241c34ab780b6010255ac54f016d2a4643684d10ee61444293877d15221dda559c2f512d213441fa824915512ac63a089b1013a2ac42b680b495631d044d8887112a6076c0f68761153314443be4a678e8212fc03f877b0a522a62300c4bf014208f430082e30956069453383bc8c0312fc30085a503492abe1978384948301fc3bd84d30e8226c43b88a410f492ab62a7868a955713ec454838495530bd42d14aa3897e028411e8980937b26f427c4a898f4211944de49b18dba26c447c8766936326c436e45d18732174412b49b19362277c288876093631df455189b0913701fc44d877a936301fc3bd8a610ec22a244d88a650a4e1dda4d8c07f0ef6134c4d884e8951319e42c08a88936301fc3bd8a610ec226c4552c5290ee126c603f89b10ef5226e20183ff11361dda551caa906021dbc185876d057a01fc3bd83110ee20cbc3be8aa50e8212ec269869d0ed217bc2f985f90cfe19dc30d84ff05be25e427b84e9154628f411e81eb09061034157867495530c043b7830b0eda0af403f877b0622258c3b84a8989a22a2429385290eee1dc415683d714ca2432553c3f508061dd42328776954b0c04188898c95471dc403f877b06020c2c4c6876d065e0e02550c1d101d2082244cc4d309d2226448649b1865e26c43b643ed87da134254fc3e709a1224e23288928bfb17f41c0435d86ca0d744504a9d8732129c2744a998a221df44c684d308ca13da54bc46908c22282549c77d0a22229a548c07f0ef610ac25c83cd07ea101c3ba876707160ab411e8a9688370ab41eb890c829b011c0ae81590836053253ec0f71101299603f877b083e10ac5328772914f29843b0462d88560ab44a088a70c3e18b253ac52914a7277c3b048938f42) (ReplayFast.packedGroup 6 0xa7c03282a3078226aa561c72f0fe22b0c56387f895871cbc2938ac288b71cbc3f8827d04e62b243fc845b15862b2e1fd80e095931fc4563c76b0a4206dc3c34ac58c4e0e6a561c1c50f0d196632c87c69583024c2ff4abf8132069255ec08f0bfd15462a8865a957714143fe4ab98d0613e242cc2bd10b12ad625181a0932f21cc33f894d139208ec4cb4ab388562652558c4d30f492a9e1808313048d2a963cc850f0f19196e0f2865a952f1334548c59b0cc12a3648483b882e305c40ac4a83865e181a53cc3df14df087c23c4a31865e0b4a508c197041127d6023815c93a713ec0b584f68b3721a443c849a8afb15f408341a7816e166c0d34451824e274a221c451088628422adc9db0ab515ee14a857a93af12ec4eb42b380420aca2fbc4c10bed24261078908918312cc460455b8532156a4ebc9dd13ad105e14a8416856727d4159458985321622451c9f51145118e14d8462821f27c4087462d87ae18b23dfc2990f7d283e25c8a908cdf0a6c54b44e3852a19ba1aec29906b902fe27180be927f06ac49f48f5897223d235ec2990d79242614c8908874708341d1494f8e1628c24a0c3cf129d07de0df81f68b7312d42dc43d387a625020d4c4bb0351195e05686568cbb008c32e410b8896042a500c091147527e60438a0093ab112450748b793f222da394c76b0e511c1e3fa8706934f269c3bc424b8056092a124c02b04911de603f87788a8b0afc16085450b9e178c11f89d4924f17c44d6416d806e249c0a0816d1355299e07d8942891b028454140ab8322127a02cc2ad07ae095a01dc059007602ac05d4417891a105a52ac08f0c090bae1b18a5482e705cc0ac425f85de097c175490986c60d7c537489b885e05ec2494633846a0ea223dc6330d0a11ea444c3c102ea106448442478056091a40ac1b700fd15d61eb84650ae9195e5528657151a0ffc332c019074d195e5528a3f0cae02bc332889b102a146c53c82ad154e22240498a66954f023c5534aa58f0206ac3104a3f88fe149c28c8a3f102a2a9444dc08f11362a9e37f81ab0e052a9631081ab13611d1e1e9874695330abc081838895270abc1c34a3f8a321be42938a3e95230d8c3d284a905bd2a363c781ab0ea92a0626984f694f71c54047863494f31d4c0d5878c94cf1d3c0d5878894a7024c37146318c62124251fca610dbd20563ae81ab0f2d19963c181ab0e91080e1e784651501077e25b81df08de13e2057c957015e1bb433286fb04061be428d86ef06c6280436b89690a3a1bac36f82bd084303ec2104203815e080c377830d12a9080e05786650df6255c376820314f6120e15e84830be6258a241c32f06c6134c33b861b0d0a13a41c0848314b9199605785110dbe1414326ca610df102be32680af0cca296c28886b110851996057864d0cca1e0403f808f0cfb070438146658a2201fc0e086378c0a023c38f40af8c9a255c33286370e861d4429484b90ea602bc54646378cca134c272820312ae205431b807f03ca14a44b487ff14761c3c40080f70cf918de27284ef08fe101c31b48158cca1394277820308fe101c31b89570a52205444d8a24902b12ec05788150e22226e0e0807e902b023c30940af86c602ba332c64d12ae205425d896912aa277c1868665113620641b185f7131b1c74047800a913712ec28e878b06c617dc441c703107b023c3c045f7857a17da410c1e5134520563a1869f8a3a1d72326c1ab151a299c0d5864d0a0a29843ae464d835619344aa830d0ea519360fc898d06c604040d588831499080e40a8203107a296452984b910420d8c32685270dbe02bc4b4869e815f0af453c80af147e258a326c20314a6208441e8a59102a01fc4b48807113607943ac42038406193437a4203840607e4286898d0df5080e1018a910dea146437c4a91840606ac54885190eb1220e1988882952306ac3ae4203902a080c54881ab0ea614943ac4a918dea1494377420386c62a44101810114f12a4653d81ab151b25a43a74a7b92d21baa101c36309a612e419786db03ba080c5554a79865e220a40ac9570dda2054533c1ab14cb255c3a84883870a220c30c4a5b8d621e5a52cca590a4e147441d4a598f2614643cb483d907a1e64286879294a714942948792948320c42938790947f2a3427f48158f16149c40a4a3390f213a24efc7890a3a202a4dac1e508f526c63c085270f6d26a610a82d68ccb1994412498d8f3206ac3af48f1897628242ae836709f5122625c83630bf219fc27f81990f491216269836311e229742448485113923c6341868910f2187c274848d0701236622a83aa8bd710ac26985ea914f12dc4d4483d8a22149c41e48218f1a149c410489b89a60cbc3d28683110721a44c5469f8f12149c403467d89722004405870f06c60cdc55546578f2619360d587588c6f18dc26845eb89d212dc2f54637861a14ca2fbc33111b117ae232867110e617aa0d4c1e5035117ae1c583cf0775105e3378489082d174e38689b4818303041c04575847a12e41b18637094e12ac47a4537895e06b449081dd147d0f261fb82450791126e4b084e888f30b442558398864f0c9c1af838488eb0ab41c043e5871a28ca1f1c32706be0e021d1c5370b82089a087c16107120e1403b80dd0a85042e1f283a280cf043c03340e1832e04e203cc07f0ef2)))) (q (q (ReplayFast.packedGroup 6 0x5a42b04adf94ee14d256ec29b053213f256dc74312fb29340dc874088eb0d8c23a455f8586157a482c97d09f514de1b181ad03ba241429b865f0cd212a426d84dd10e217e433f861f0342215416f84fd070e05a41db82ab89c611c42ed864b0556151a56cc73d03761c8a4eac28b13a92af62328abc88430cc407d8aab0952108256bc66f0b4213e256ac4fd09f61374337456789fa13ec23484a90ace1682516c9c7040d23ce2d084ac8b2f0af416080a68af7022c3db418980ee01542bd8597031113c61c583d106be132433088e10cd616f432f867f10e623cc10f822309e213e43d081df08d628b4546c10302fe081a278c4db09e22a32569c4e5099219a430f866111c211940c58a2d083e10ec27685e3064203cc1c24ad180e20e22516c18b11e6088c4eaca2d08790d2e1a1834a81e703cc4ea419f803e00840cf4acd89a628843374ab9850e0b322fac22311820a3c1d0457d80ea15f214fc5f5094e0a7a039c073157123ae16c89210cbe17e433f891d12de1e9414b824109b6137447585c9065a1782564c6210eca085c26f82ef06b614da33ac53709fa136c50c829b0ce9167632e859c8e6b1cd410f872a958f12b427983ba958307740eb8740957b21cc33f83bb094e272208cc119017509ee13d82e095772a4c2624265807e08bc200826485af0d0c16b4ab980ee0e1a4fec35f13f92ab6093813c954b022c31e4a938c3e19a2536ca0b130b261426441df89f2077c23586bc8197032c1c24a0f872211ac2568ab88423083c10887a706c60b7a501c01f00460b921fcc44b07f20e924e9c0f9152525c61c28065064617824b7c36314fd1e7e14b879e923b19fc2fc820f141e1e9a488c01f0046260435b48eb8cd2187c32f867f0bf20d8c3d28a0f11820e0426d84dd04820a1c53648e789da113c29a48e590d224d2471c0f30709233e04587ba913f17cc475489993a6176c27b488987ce2222042c0850015223600486e280fb01f424f4447888e0ea2281c3730a0508ce1f582ff048a00fc11982648ffb10ac3fe486b8e6611242ff485d88aa0ea23fec3dd0c551fe6252885c8feb25c43f8c4b709761d5a3a8c96f097612e43a847e18df61f7625d86da8f8f0c0418c47b187ea101c1244787919e21023a6c345069e1c1a374c44507510d2e1a585fe8cb3196441583df0fa519661f083db0f9d17fe004863c8acb187c1c041f7865e07da1e0c02700560bb21a6c34d15490a8e151851112e10d362948511104d0b5e1a586a880c7018c472406780c6019a004c063001107c603181f085471d0c25f87908543006416b429f90d60e62144c32f085607de0fb8962846708cc10a427d8af2030a0fac5190e3102a6404871b069a20fa032c38505120e1a031c06300ca1fd40fa84bb0e9901963d8806380ca018c3fa84c90e9a06bc2ff40638cb21fe4054829f0546018c13e429d87ea227a055c3630ac9018e03183c10f0e07d4055829f053a15d43e3840705421ba405781010fc21f741838267005a1d3405081dd016e2ab448e47e1815607d41e0878700c615d43e382a10dd21d341b181dd0c7e223448e42a1880e0c4c4734063853e0a843f080630fcb0c04173476b87a6238c24840a98a361f92031c7e1053e018c15080a905dd0196032876a8fdb25b41c443c18cb214743fc406580ca1fd432c87f9078214743c343c180ca1fd40fa865f0cfe02ac14f82a3139e09f63f683f5078107d632c8abb0ff1019613e876b0f0e197c33f887101560a7c032806305420a8c3a681f5035a074c0d08503024e1ff41e589cf0fd91fa61588a028e5f06bc4a945ff8bfe1ba213ec76b0e9a197c43886590ff20a7c150827d0bfe1ba40d7895303461f84386c09705dd17fe04585fe8cb32b040e08abd0e19174e21583db1505161615683d7065e2262002c0050b0a04922dcc3db0b71116e020813684fb079428587fc84f712a44e44273843e10ac16681f7922213a208fc38f023d02ae3f880ab03ee149c3c341f781561fc420180ab0fe20a8c14e81f70a321fe43f4849e815709ec3fc82a3053a07dc3f88273093e02ac56481970f0d02ae3f8827303ee0a7415180aa84f709cc0fb87f1053a0a8c24f85210f0e1dac0db872e84e71fc456387f90a3e1fc43fa8ac70ff2116c32c83cd098a19a430f8acd04f609f4139876b0372021c2e94acd8fe207dc3f286e90202141c3fe827b04fa09cc2768321070a2b342e98acf83721ca2566c7e506c61f8414f806305420d34202831701520ba2563c65903762b0613e827b04e61ca24eac1030a8d1cbe0c8872e8fd3064456446598fea1fc43c383fb07e210143f487ed0f8e12c429585210fca19643fc866110d2275456087dc9587005c0ae49d5865e24d24cec2db077912761b187a515420e1222dc4af0a0e1ff2221c21f133a132a0fbc7f103ee110c3fa840303222b1c09c44438f621fc40fb844d0fd209ec4ea8443093a116c330874d098a13241ef81af0f8e23f401f86e88f6312d43a6445b90f2107c13d827d04e61dac26c84e9038206ec2e987870a561f94048832f0fb907de3f8845b15861fd40fb8787159a1fe428387fd095e1ec456784c891cf00fc47347b18f0e197c43887b1159f06b43a647b18ffa12bc09387fd0f0e1ec43a64acd8f0e2b260e2872e83ef1cbc29081f70ff1062e1e8818a958f) (ReplayFast.packedGroup 6 0x58c0af84f9111e196a0bfc4df15560d9c2dd861f02fd096653180b882ff0e244fe85b30b6a16dc33f88690ae205fa0d3c01f003a00840d3417f93f62b7405c82d312c227cc106817e81e72b04079418984b209741ec824282ff095422c85e881e703cc0c4871b02f306e43bc40f38312042c08084e5036213242b9865f0cd619a433f85bd0c3e081c079817f02f2070c0c0871882ff27f456e8331065a1c14278871882f304040d884c90cd2187c4fe865f0cfe2b7433088690cd616f450d8389108e0aa427840f3821604040d884c90cd2187c4fe866b0b7a081c32f867f15ba1984470854f0ae6062420e81c302a605e40bf8705126a0c8457b871515f203cc26d838d09f60e6c1b383df073d03ce19686bd01e524d6382847f0362132432f867f15ba19a430f866b0b7a19840808567070a0e2449a88e5054e1c542d0823903be1c5a20ec47f021604040d884c90cd616f432f867f0a9e15cc272884706621072423c10103621324334861f13fa197c33f8add0cc221a4335854f0b7a286c423856707122bac46389f3017209542f44189831214d2423c1b1099219a430f81010712159c3308869143619ac2de89fd0cbe19fc56e88ff143612a455c89c68313042c0c485e7835606c43ad45d1937604ea0c4c1890642174447388468ba306241908af7065a042c080857308fe031c264865f0cd61984334867f0b7a153c470861f15ba081c2e8841d151a06dc0a981790bce0d9c56f84f914ea2bc435e4a7588221dcc1cfc39f044a221405c45e789f6179c2538a98883b04041038add06420cb42b9847f083917460858101099219ac2de82070cbe19fc56e866111c206241908af706460cb42b9847f018e29d454681b702a605e4569836706f22b7c2e88af184262a622e8c4f906c60d9c56e81df114219742088773043e0f7c2e84adf894e2a642d04ad38992197c33f8add0cc223841908af706460cb423f84fd09f6129c26d8a990bb62b4c3b94a99841a0e7c3d74a758202132433585bd040e197c33f8add0a9e0cb41908573083b107427d84f906ce058c43087b9922a02e220ec4e5138e239c3934189821604040c4868b0f721a120c4c10b0202062420e86230c361ee62de8891040e24840bb8847089e057402387ba883b040423f89fd0ace0e2420e85b50b6e21a42b88891124227cc3dc8add020215cc2f4874d80e202e220ec1010ae611fc49a87d5080a250c103817707120a9439d844f02b610743a6493595d604041c4856713fa2b74264866110d2286c4f985e88313062430c861b10d2224449089348313042c080857313fa29d40c485b510d224d656f89351059062608087b907120a9c56e80c709ca250c0c44a7587120a9c1528a990ace2b7423f80c709ca132433586610b7a21a44728207143605dc4ff81b702f2168427c845d0ee6112c1fd849e93ff271c4ff88608313159c0c484f9138f137c26d84dd039e16b42f14943836e1de22f3c9f1070e13ec15a84db12e2179a2f4c2b50bce17942f0854d09b611b22b9c6cb0ae627ea278c207030a271a220c8c70172003c2f4441d88821072085c2770dde042c27886f7147e27e405786f50dae1b9407d83311286186443482d3126e086453a86f089e3042c13b8421835a1b6a085c27708421bd428c827708421bd437786f715e22bd426486690c3e1984434866b0b7a197c33f88710d1a1b8437384e515d60b3c08584a9057a1bc427d84f90dda2394278845d0dca1bcc1e4812703421b6a57cc4c90cc223844b5891a95ef112c276410b859e12a427d82d304321a34370810b0de6077c4f9838901f62bca210c2770dde2bc42108af586622bce4fc86d695e3077436d442195e209dc377868d0dc21b9c4fc86d701f610841af836706c61bb44ab86e51286185c31186190cfe16f4434820715160b4c0c2821b15ad2bc623f853482cf059c1dd45e985a60e2405c807113e6095415a80350ab217a246cc3ff11b1116627c845909f52bbe0ca80b683eb0cc40fa4aed82be2182570c22305a52b6e19682a90711271e545820715ae0d9c4e34a7389f211661b3866e869f0d3c22c84ec8e9b1d3447348ff831213e242ac4dd06be13ea13bc2770b3f022c302453788ca21cc33f859e84ef09dc3c68771010e14da0b6c3ff02d914de0dc871286870f7c4894277811a14da11cc3f111fd039642a895714e60bb443680e506ea09dc1a182389593022c26884030f6d28b60458692923b298447148eb81161882471c08b001514de29b8ae890ab1ec426847e592ae1e0a29bc53715cd1f0e38489570e2114de56d81dd0a6e022c10b80870d2610841ad83630fca184a29bcae90a6e2b9a33ac11b026114de56d8ae303ba02b446789210cbe21c40d18675012e0cc43e182d9123a14da3e1c08715921c4233ac1dd1242197c33f8871033e19a430f866110d219ac2de8aeb0ace19d229bc9210cbe21c40ee8537034119d60d08ae10345159e1b388e28313081c1c48163031114de0ee89210cbe19fc56e8871033e17e41b1853711d621544b784fd020608f40b485670ce903ce19684fd15ba1f0c2ed80f314592bae081820700ee0e22574c08b0c752b9e045878095cb0f7c2624ae3835a233a475c9210cbe19fc2fc887103ba0d8c475896f09fa0edc0d04ac981162b22570cadd059e12a42cb84f90ad6)) (q (ReplayFast.packedGroup 6 0x27e446c86d685bb008c01083bc83d324d425d80d109de07a2083c0d1020d07a63f0875b0fea1d443ac830107d903460f482dd1582034217cc76309be276a16ec1e9095e000c0d884c90cc221a4335854f0b7a197c33f80f5037227ec4f6876915820cec3a040d1895e000c0d884c90cc221a4335854f136627b400181b1095e132433585bd0c46197c33f8add0cc221a42a780f306ee034427285ba83d307a40bcc17904f907a6068800300fe129425c84bb149a299428d80f50e921d4c4d68331113d0476332823681a311fc29784af097613bc0fc87f50ea21d6c1fa82f90a65000e0688003095e12ec27787f50ea21f1c3ad40d18fba000e0cd893f000616dc44884c900fe1bdc043871a800724fc053808708fe14bc03f893f014e047437b86d900060f541ed86f311ea1bc2001c6dd0db601fc37b819b08fe14bc56080f306ee24fc053811d0db21a341a485d90cbe1984438867f0cb6243c0f389cf03d21bcc47a86f100060614103896b01a104760db80870db9029e51686d68007238433f83db0dc21b9c34680550a8e15842c686150ad60b742cb81310006046c08e80a70bea23ca068c5d90cbe199c438858101a215f424c40d181a2068a49fc1b9091d035e43880d7034524d603f88fe9203088c2168a5685bb21c423282dd0f4123fe46786f691eb0fac48048d983721b722a2c2bd0a89223e26d888e88870f7c22147f187ee1fc22a2c4a50a8922a656e8ad68217134c08540138442004a155c29b0555224e4f88970911f12dc507476b87ae1daa423c4bb0aa117a60e385e88afb0a542be4839852a27521f2c4b71579039617a80e48427084c1f24815897225ba3f8c2ff12c9062e258818a8f3f008c3cf42a38fe20a8a1a5c347069516ee08584fb13c616ea19dc19b0c4603cc1bb80f50a6e2a2c050809d0ac218444f784fb15aa0cec4b0453781ea02ca297c07f09de07e429742dd89fa14dc26e81a305ba0aea340c3eb0749188e07e8185040d17a60dd85e7810e1c02085c4db09ba042a2ddc4f909f611a42c4410b8952042a2d9c339086e13a217cc2f909a101fe079851b00fd1696384808f0f3901fe03f81b909e329844c6439d8fbe0af414b829b053223d2100c87112a507d60b485da8087083410983988027010c091802f00260e720cdc17f0bce07e432b817f81e6066c0bf8ae312f905fe079817f03360c4418c419b8db606b40fa86f682ff07ec0bf819b04021d5c0d68832840313c407985a50a3e298410045a5907206b43ac44f195c61d6c3a0845989be1142100c83f035a1d720cdc17f03f603cc28d819b08b220d20cdc0f306222b24079831110da146c4718201038e0baa0bfc1fb01e61b6c37981ad0dee05fc51f86f50a3621b437c82010de105fe05786e5147e1bd41eb82f90dda08f40cd84d302fd066e3d088930d12066c2eb8980820f147c41c404b8096041a22cc1c7010e1c5a228c7a113322622210c0870e110ade20282b684030f3c215820085d7021c38a420189a608045444293841e084c1dc41f594c205fe28d86f881e703cc0fa8a2482cb21c433f865b08a213e2079c0f314c22b040bf82930bce04042b981650992197c33586610cfe16f44348add084227b4175416582ca05fc13e4421820205441034165852604040bf8ac10bce15cc0e1833102f2059426442eb820219a430f89fd0cd616f4103854f0cbe19fc05c891502ca0cc419689c709e213ec1b385ba82cb19844348164852707e42778277158205fc37b81df15e607e4277827709921984434868d01f60cc40e1816592c205920efc4210ded05fe5608a6103f213bc13b807f09be16cc2d28101037215c452682eb127e025c0ef808f042e184c0bf82ef12ae0d6c3ce84fb1152027a0efc5b303f213bc13b8a61158201fc2d281b90ae22934175810105921f0c04a851900321c6414988d914f627340ef8323065a11622d9c1f90cae01fc0fc84ef04ee16964fc856783721b5a13ec6810e3503ce27781f901e6159c13e807f0ae3002c0dc808f0e39159e27781f904fa1076261839f83761de219fc1bb0db909f6079853082cb2aac1af82990cbe19ac33086690cfe16f4434861f1436159c47f40f381e605940fac1b90ee105960798a2482170cfc4b040f3821603cc32b80f3102a05920bfc5190f6d0596079816503ae01fa0b2c0f3021605fc0b2807f03be07d428c825883bf137c1988101030a081c2d985b70cfe15c44d184fb06b602e40598031012e10720b2c10b01e605fc191832d06620404272807f09be11641cf8a4d127e069c04e80990b4a16cc43885a70cfe196c56e84f909f605a40ef856104fa05922d2c101034e081c2dd868b0d12169430f865b13e22bb22ddcadd13fd116626f84590b6616d42db867f10d215c456e89d909f2079c2308a1488b3137c080820702ee29340d3839f08b21a2c2a785a50172196c0168127026d0e7e382808f0415096604787b682ff04040bf839f122a0964575439f8b6e16ec2b8861f15a202e20bfc10102fe069c34c417f80fe04040bf820709be2aac1b3835f05320e7c30b86230c3219fc2a7886909f202e416981630a86155c430820d001e19bc10d8034873f01fc080817f0372081c26f8aab06c60d9c14c835b0712293449f8097083a0ab41cf441d8f86023c10b879d0c260bf4174439f90c2) (q (ReplayFast.packedGroup 6 0x27dc3d587e30d7606dc25a89030e66197c330834f10e221a447081a3034202640a68321068a0b3c16985ff057e086420586e9103a0f6c4808225114204a4433414d89da279c20f8171103901e607982eb0a12031c272837301b2057c23f80790302061432f866b0cc219a443885bd0a9e21a430f82070c4627ec0bb817d02e6069c0a6863c82e7057c1b980d905d611fc07985090302061433585bd040e05f42a789fb0c4619a430f866110d2197c4388079018e13940b981a793e2069c52689f113da05220d3c741039e12d40d1809d0d49052e06c807902961d020b9c2eb06e614240af8181069e036403c87531206197c33588710b7a1cbc103880f02ee18f40b989f50a0621aa0c0c0d900f203cc39087330d2a1c9c3968723120619ac2de82070c46052203cc1b7030201e4103886f0929057e175850906e6130c06c855713ee12d40d384c909ce197c33588710b7a153c10385070eee06dc0f181a102be0acc4304185920615f4266414b830a05f426180f30a5e139c481865f0cd61984334854f10d2187c059809d0142052a0b8c3db02e1076e0dc871c8293240c334861f15b612d432f88710342057c0f180550b1a150c397866110d219ac2a789c1082e22840a4841303b50ace08080d90f7107fe26588770e5d076e2e584b50cbe21c40d1809903421cbc33088690cd6153c439853d026202e40ff83d5001e08fc46883b882e3240c333858109321984434865f10e212d40ed89f3056505360238171029905ce023817302990ace15981a086e70dcc282817886e70e7c2b8877886bb15bc434888684c316dc44885b510d215ca12fc2ef04be09220ffc4b50bbe197c33588710a9e07ec05c41fd865a2b82071c37301c507ee018802f0151036606c80f30ebe074c3be41db87be132c4318a6e83ab0a5c14c842081b307ec06c41b38662251a06cc2eb0a1206cc0ea80d90a0e13ea0eac77903a614143ad41b38ee2074c3a940d983fe076c25984c90cd2187c56d847f13e20b6432f85f91222199c2c080d905d60af40fe8261036606dc0ea81d313b6190c390857d0b761574207835c84c31d040ed84b30992199c2c086690c3e19ac2a7865f0bf20bac28482d903fe07f40e8863f00f214dc1bc82608a6f125c1c3845d133d076e07982eb03fe298428485f50a6e1d043bc87710e021da434e81da8a6f06e40e986fe83b701e40ec81db099a14dc33086690cce1ddc434861f0b02270444a85bb0b2117d60638a0703a629322ddc2b10fda24622c8c65506d90d761ae8892861f02841874589857e0b3a2bec85111ea21222abc5070eb1052e02a85910ac218442a185570172270420b836d0296027c00080348ae726b425284c8882f158430889c1017227b41b68387013e221400782d1095212ac20b45378a0e1dea273c7f30fc612d408084e713e114be36586bb096a04042b944f1853213c206cc0d901ba0c3a0d5c7df035513ee3bb81d30eb113c614b8a7f0fbd139e46a861a84c30a9426182c9015a0c543b782bd0142230442d80b70432093c11d802d04c21d9a210c4b3130a29fa0d5c7a70d6e228203fc1b1035601fc3ad430f896629b20ebc08f0df903d64ee84d30fed03ce01184af03621324335854f0b7a197c43880f301a2075c07a81c30a6e0c3c01181b1017227ec257851f0fde1d640ee809d040e2454430815f03410c3e1b481d7804612bc07980d103ae1c6438081bb0a3e1c720ebc0d1004612bc07984210a3e1ddc26f81b10992197c33f81d709f613e436384e50cc221a4335854f0b7a21c41bb89e3061e1d62210c42113190c3e32d8169061d10860dd8a06861f28142c442eb86d213c215bcad9038a241a0f4c1b90eed012e025817f95d21baa083c405020d012e025817f05d61bc20bfc0d1009620ac0f481c70a3e20ba025c0d103d21464025893f0a3e021c38c404b958214640f483690096021c38e404b804612bc29781bb00960f7c3b381c5056d012e0dd81c5004612bc297837702fe012c3b382b7807e101404388fd0df905fe01184af02fe131c33088e110d2197c439838b09ce10841878405007e0adc11d8aad0779139e10f83d309ce0b4a1b4c1c714e1039646a86848097008c257817f098e197c33f84d309f2198443c85b312f22384434821f12260da40258a1b09ce010a025c0230cbe19fc25784f901a2012c0724369865228aa025c0230cbe19fc56e866b0b7a12bc0bf80d106d20dac2a08a370bb615fc02582068a3303440f486f50a3e1932072c0e5009e176a19dc0070dc507a601184af09de07e413b80f30dd5041e01f88fc81cb27742f089e5113102a60d081a3025a04ac29f40238046041c16480e50676139427781f90ef2250c39d81b90152239a083c0e50046202407984bb0eb502ae05080ab12a503960728779004606e4048871a81cb0cec01181071011008e011833b09de146c072833b004607a43bc851b0a3206e40fc8657149a290c04887108a3306e45124023867614643bc8023063f28ec0dc870e81c70bbc071831e8ad7024c3dd433b86760e7c41f439187220ee20b2c4bb02c901fe0fc86568047034403f84bb0eb10076011801d04b50fb633f887109be2414487433b94c20cec1a4c09300150a8615089a886770cec25d875d0976071c526433b80fe298440541e9867602340f48ae90677) (ReplayFast.packedGroup 6 0x1b22220c44109860cec003863d01ee1a4c168837b062d110619d869b000e18f408086a301e20c5435c84b5035e132433385810cc221a416882f30c7600a40128137004a00a44618697138205dc0cb86c9088204f4353801b07ee100401e86c1085e228a220c02907b60f54360892b0d890dee1648a00862b1a6c25a833b035e1324335854f05a2001c31e84c305b20c54164848d06f5103e4618602872b03fc577435d831600441cc42d186ba1a6c25a82d1067606bc264866110d219ac2a780070c7a0e5435c802b0b450e5634d8007091a262c1bd435d8d3612d4168833b035e1324003863d07821ae4335854f0cbe17e434d81af000e12341ae837b94021a4a1aec63f01420dea184c1af013a03c449742d1800e023431d863d0d3612d40148025004e0b4405d80e9021a1a4c1988309117e1312184c02b004e198433488690c3e262c4c7838485a3001c046863b0c7a1a6c25a84c30056009c3c088450992198433488690c3e021c349889506620d6c4c582e90d710a8e22583aa84cb001c285860484bf001c31d80d104ab147c36442298056009c17982ef0d5a0d6c003863d0cd2187c04f80f702c3024434940ed855a0f8c23a8363066a0e1c4e980ed0cde058424b41f5861209920f8c33109a904fe01b814081d71564325403d807a1e443ba81b914a1039e26b832509d102f626f88a480cf11c4325835f06ce0aac2ed8333071203fc2a34061817a020a02dc09d01d602ca01ec75709ce02b4030803d035e28fc419403d80c200f422f880514a2139c3ab805b103e019c290883480cf03dc3f587b30d860d1429381171065018601e8a511052117c402883100b6207c19884e701ee1d5c3058019074e0ffc20088330fa206bc46d405b807a20a4273805b03a21d5c362860b0cca14a400a83cd080220cc12484b5035e132c32f88710e5e068c0d08813012e049c177813701ce018a01ec03d1066139c02d81d103f21ecc3618a5108be2014033883500c20cf45208511054614a42158837103e166c45880f70c321a0c1118aab14920c9c5394067807a1474419403d89ce016c0e8803d106a019c39b8a51027e03dc3ab81af096a132432f866b10e2153c05c802d14d20682033c03d106a1d5c27381af096a016c0e887b30d8607c452885210a161324418884b106e197c33486670cfe187c2c081f50662019a0fac0f7070a214c1c4832706ce0ac445481f38cde226a0f8c03d106a04fe291881e807b00f4033c45f100900f6030875709ce06bc25a8393007a2134295881f065e019a01ec4e70eae06bc25a805b0996198443488e1007a0cbc40f813f059611e4215852b106104fe1948339035e12d4265866110d2197c438806103a21fac3d986c3095a068c1c7838d0132219c11282d0807b1d5c273805b035e12d4265866110d2197c438806103a21ecc3628947059e0b4c40982bf0446087c0d181a10fa2025c09381f5106e07cc0f88063007a140412f813e83eb198443c865f0cfe266c27c81db085607d2033c54909920e54465406189b21dd202dc4e700b6294422f880509f603a43ab87eb0f661b0c0308833035e019c40f850305b2045e19881af096a132432f866b0cc219a433f854f10d2187c05c80b3118e27044b0838509660954038809d001e0a1c11485c10b8e153429c836d03d611b2033c523022d01862078a5080b7117c40284fb0d8a016c033871700c21cdc0e4835d1069018627d86c500b6019c38b80611066103e28e8117881e20d2030c4fb00b6110437980e90eae12d40d784c90cd6153c05c802d1356230a02dc4410de6117c40284fb0eae016c0308a4f0e2e045c22985230a56145c41988351062212c41b81af067a2aca229c45f100a13ec02d806108a6045a281c377102626dc2f8848c89f7117c402820906ba20d40c78737037e1dd21aec51d0a16148c2908833106e1fd440f835d09cf110437944d581da0e121aec8310eae1fac3d986c3035e132432f866b0cc219a433f854f10d2187c26a82ad05620aa4528833101ee231c4b089c1017202cc007809d0cde0d7427c44d594a212ce19888f6892b06bc264445f8126182a229c50f0a52149441b879101a220c2220c08b0c15105e32f84cc881f07043ba440b8c3a0e6a142c2eb0f2908c6118821480130a1400489a884f712e42fc867f04f50fb62ba8aa90f150e7e0f283ec8723137c5174373857a249c246435d83d622121a7cae70cae1b7a1a2c35d09190bae52c82b78f02023c381820f83821d82102c205041d0ace1b182bd0c7e17ec130c86912c5083e079878a840b1d0c32b8a4283c318ac27441db89aa109c27441cf94021c3a0d3c36305c9061628c86ea8303117c1c8417d88a622320bcc023101a01e437d4173860221b20b8c2e105be02943cf416189ee13f40b085a082bf008c39d851d0e49053615b87970e4a052e0df87608293074c397412982f203f628280fc81e70bd407940fd94c201e450081db0ef103ce0f087b10b4503be202822f0b5d0166107820d0f3601643d9407981e601e43be81b90c6d036633586610cd2153c434861f088101e603f807905d60dcc2838509135e036407980ef03721c14348870b123e1c64389866b0b7a081c31181490dfd03be06c87710eee1c04130814b040d01e6175837301b2142403c80ef01fa040410287710ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x27c407a81010ff614443c2430b89860ba400284e500f20cbc3c28a1d0a22185c3fd867f01e90c162688299052e0a54185830106221f6c3ef8005065e0af42fe42ed85360a5c14a83cd08060ffc3f787e708560e2c31842e98fe6143c29482a18ff6008c3c242778bf221cc16f84ab04ed0a064c487ee84ff04044f84277852e0a6c1dc416583ca059213ac3f7154e0faa002ca230e2600140e0877084cb0f842634233848a168a118c4b10c4d085625a849483c312842538ac4825310044964005800a07843c68023104e2a9409486ee83c30014411851d10490016552800480c30bcc1e34005800a1e34377807903c22002002c825154a0c743a984b503c2200451280c709861bbc0d78005103a025433283cd0782100426587cd062e081c32f85a30bf22a8c4074005944a031c0f08005083e10bc399818f15860252002c8250ea612d437781af07b6132c33088e110d2197c0f08801144a031c35d87e308f2088c1128771017e025400a801700c2084c1cd800502421ccc461818f02ba07ee224893102b1001640086ef0cbe018435d87ab037a00120f0c0930c79071e32d890f026202641954189824e0ba20aac15502a2124a0b0c9991175052601886728007000c118413b80060a8208cc0030465038e00182148177000c13f4063800623ba02fc00305010176001827480af000c031402b878a0e9a014c36701aa0e12012c00303f2009c37183ad09de09dc13a827f0502009431d80d10a3e1eda013c00300f209d413f828114022b3c349402586ee0c141a58008800f0cbc1ee821f0856071c25484ab03c1000e0038003004a1b8c0b08781004e00ac0fd40278006133c0c44025800606242678003000e0624203879d07fe18d401480e3029218f402f805d00ae009401380bb01d200ac302813b0a0a0464005862d117100ae00380030312101c3ce802901c6052431e802b004e15d417686128053000c015802906ea0992001c0030d990eb62578022807b1a0401e4059875a01620b2c16500790c6618c803c8813268401e4239847200f20b6c3ad02d90fde444803c846708cc01e43f58fe200f214ec29d00790fce485803c87930f2401e43f1934a00f20bac17500790fbe1f9803c87d72a7c01e43e9930e00f21f3c3ad134d0f2e492803c878f23ec01e4245848a00f21e2c3e700790f0e1f8803c87830fac01e437587ea00f219dc3f700790c561f4803c85f70fbc01e4135875a04d2177c3ad13550ba61e5803c85a30f1401e429f878600f2132c3c70079097e1d6884c84ab11dc01e424b875a092a124c3ad08f908a61d68408840f0eb412441fb8a221812071c0e30d91071e10f832f04e60a7c166411980061b3402e8057004a009c1858089023106260148025027905860038003004604a4302414980061b340a485290d45052600380030d9a008c28786048277000c28886cc81c7000c09d86d50046038c351413b8006143436640e380061b342018029004a22ba00dc3290b11000e02b805f00ba000c45c801b011a1a3a00dc05700be0174071869b035a12d4264801b0d72197c438814912fd038e00d86b90d36038c02b805f00ba000c45c86a3011a0cec05081af02c2197c4388007040e243c0fd401b80ae017c02e80031172038c17883c08007038c34d84b50056009c16480030d72006c0d6807909921a3c32f82fb0cfe0ba41ad83710daa07744bc825f0da1006e351800701c607ec351813b01c6000c35c81c70676058433485d50cc221a4335854f0cbe19fc2d388710036081a085c1690341006e07183770d5e1a9c085869b035e1ae425a802b0036009c0f1890f0cb602f40f2839113de02641ad89e102d2183c306861105d2172c2bb856105ee030c35681b50062104c05c85e100ea086c0c4413b8276081e0038764838f009401382fb116504ee0148025000e06f4207400381c6001c09d878100f2071c368820700060952103c1c70da2001c07185090c09071e003813b0f0201e40e389f90d2504ee0718007027607ee28b86048277058432f8871000e1984434813b0d261a6c043833b035e0284487876482c31a6c25a8161098904ee07188870a461b42071c69b096a001c31e813b0c76038c19881fb02c2131432f86610cfe21a4103898b0d71081e003876503821b4434d802b004e0bbc1ad80bd04c907ee003813b0c7618f407183310d3612d42618781108a1324330866910d2187c44a835b059e00ac01382bd05de1ae20b0c029004a22fa071c0070d26021c071413b811a038e003863d06761a6c0d784b50992038c31d8441062a1ae4334861f0056009c09d86d112b62aba09dc00706761a6c0d784b50992038c31d80790d46130c1688317062a1ae432f867f0eca09941c880bd06b6009c485803d08ca148436440e381c60c5435c82d105e61ab4220869b096a0cec0d784c90cd2187c003863d00ba00ac01382ef06b60dd404f86c90a0e1b4453e816081c70b4416a83150d72001c114878101c6001c3c0869b067606bc25a84c90cd616f4220820702ee0c5435c82d105e61ab4334861f0cbe21c431e844b0d3600ac01480250d4e1abc01381fb0d8a04ec17783f106b6027c364444b8d3612d419d81af0992274433540e38d3600ac00381dd01c61812114c69b096a0cec0d784c9062a1ae4168833b0052009409b81970452) (ReplayFast.packedGroup 6 0x5960b2865e833706bc4a34153855a119420d8153092d05ee0f2845082330d8c4e44101907a021c04780790dc503ee36c80790e4903d6233817b092d03ce1b680e5804a183c30685cb0bc208fc0c0405380a2142c3ae405194961bfc0e08740809b2a4c1c2402582021fcc01287f701e61f6c137826d04d2014c028804d03361f140d8823901ca1fbc13f8a13023211043fd84d301ea0e743428891098a26241e680fb02ea0fc420c83a4823306c43c281010fe6066c3e2823901ca1fbc3a581ad0992197c439826f009a014c028826904da03cc3ed81d5035601e4373827f14260a6c14b811907aa0efc0938472847306c408087f3004a1fdc07987db065e0f1c12a8025036204043f980f30fb61fdc19586170cfe03d43fd861b112217e4278832f078e066c3e2826f04da09a40298051009a14543f7827f1312284c08c831d0dcd06c6080850f0fe5066e08087f30a1e06c408087f301e61f6c137826d04d2014c028804d0472284c07282770fdd039608087f3004a03cc3ed847708da1fec3c2819b01c909de08087f307c20a8a0d8c1010fe600943fb80f30fb60cac30b861b0cfe22440d884c901ea264c3fd87ef0a2a095613b8784836304043f980f30fb600943fb832b0c3221a4197826f04da09a40298051009a0a6414a84a109621fe444e8a13083e00f2080c0250fee040417684c30542129401287f701e61f6c1978a1d04c21862080c4c3004a1fdc07987db05420cbc50e861910d204042528962820303cc3ed80250fee0c2c18286e681e70954079808d0fbe040437340f3811a06c407987f284ab06c43f9826f04da09a40298051009a0954174828103550ba6260874a85030bd418c4255897e1d2a080c1b10fe6009414c8297020106c628781b10fce09543e283df0501095612a808d0dcd09560d887e704fe1fbc12a83d1050109fe1ed854b0695095613f87fb05320a5c17d825507e21f7c1e2865f0bf20ba21e2c31d099109fe01287f705320a6c54086890d0a187c448827f0dce248418ec1af0e9509fe13f8a1d04fe00943fb833701121c2a0d8c1b105020f341d34281804a1fdc13f8299052a1314334861f07020cdc048870a84ff00943fb826f04da09a40298051009a0a6414d829505420c74220846d0ff61fbc26984af0502225c20f842b04fe284a18ec2a10a1e0c743fd84770fde0a043c282a104ee0f142634281854209bc136826900a6014402683db0502284a1e2c31d0ff611dc3f782a104de09b4134805300a2013414d82950cce16041a58a130502124420f82a311ba1f12140c2a107aa0f84140434b804a1fdc14d829508560f6c248431d8f0a009415084af01ea1a14448827712410a863f9844b08060a82151c29b052e0a5426286690cce17542c0825712ba1242072c0e501e90a061e587c484ff0ea40d8c2350bd903ee1ea83e1048a1f12012c02513d6009407d84530ff503ee07d8785004a06c406887db068e08be178813a81f70fac012c0fb0f0a13ec2f6802509621424373826f04da09a40298051009a024c047874b0fb6253c0d78331078d03ee2818277045e19a430f89f104fe03ec37380870e1508be4918024836306c43f9850507f21fea0d8c02504de09b4134805300a201341a587db03620f341ec83d507a21f143f78a13045e0a8a0d8c1b10f0a0c743ef41b18fbe00941e281b10cbe0a021e2c02507aa139a140c28100490d2e3ef8025097a0a6414b8a7f0bf2197c1a5878505031484140434b852e0a6401287df097a29fc2fc865f04ee132218ec02504ee06c420b4277835a1d2a0d8c4bd05320a5c13b402583621fcc2878024836306c4280402583621fec01287c50a0e114c3f783e1078a131420f8669063a13b211cc297052a0d2a0d8c0250f8a06c425c84af05361d2c3b48ae513320e420d8c26f04da09a40298051009a284c01287c5047200f43f7841f036212e63f983f9804614743c241b185320a6c14a84af07c212e444b41298a420f04332805f02e900960d883f90fb604a43c280930049144e046823287f304a43c282c901a201e402583f90fdd06c6094878503621f6c03c86e70a13022c2f641b1811a1fec373845302521e1428481b104fe186c44884c90a1f12d43a5450982521e14281c7f30046140628287fa825304a427dc51d0fe5139e29087ee825314843f7812903f2235c25784e709890c7630f831c825309bc136826900a6014402683db142604a42f644e783f2235c25782990536197c33f84f70973137c3b4411781ee045a054c4bf015105c626081708157130405540d78976035a176c2ed06e9069e25c81a6872312ec1c840bd897602f21d6c3fb0b5d066e1d6819a86ef0ddc29944d586ee14b223ec3770a610c5e1bb831686af0ddc1ab435386ee0d4a1a8c37706a10d561bb853485730ddc15c416f86ee05ba1a0c37706a900161a08004822b045400242f185e2001217bc2f700090dc61b8800488ef144c002446d8a5600121a3c34700090c46188800488bf147c00244538a120012225c5290009110628b800482230444002440f8a360012201c50f00090fae291800486070c0c00243c789922a4c50e43c587c2152c50b434b87be087c12b85d50cd21312195c32f14390c761908a1c861b0c34002410182020ba617280a10e95040626182e9000a17e444586170d0a)) (q (ReplayFast.packedGroup 6 0x131414588648207134c32f8671098a13a4245828b056a179434e8254819300040f581ed096a043408180c90282032e19b84d306c60af424485ef0c2e032a081c10d00aa00040ee81d106c612d43cb81410662040c41d81950332282c50885f901d2272a0cac4c908422304334824f0ac903261b184c90cbe17e450182d9042203220a0c00103ca05043b640c98cc219a433f861f0191050600081e5150d03260648a80821b00040f2870106f60824000819503ea0734279805503a20d8c25a8a11032e04340a084c90cbe19a42fc861f093a28ec129c63f065e1be20a0c055035e1bac37c82bd09120502104c00103ca07743b041f5832a000402a81d106c613bc25a84c30d121a142eb861f11221324262819905ca094c1c380e9142211f20e6c00103ca01541b184b5036b2a043bd417189de05c20cac4ef00aa05c626184d48267043409940c989a60d8c19b888113a6266c1c080c9081a0a9c2af8298828317bc4b141338412065c26a40ed80d60af4166899102e1015602a800103ca123a035c4b307090196230866f09c601941c08335061501561b180a1096a106432f85f905ca08ec43881af00020694093806b0cfe0b842548a5d08ba0b441e681eb03da280c334861f0cd6153c1ca80550c92163414d85ab0f3e12ac16c82110cce160433088e109ca07940ee8131023604cc07681cc82670f34238840d07360f041e1882a8147028c0d241298cfe17e41b184ab014a0b7a051c99d158d01ae035800103ca077405140a5894e0ed452e40a382661d82035c00106c626241ea865f04f606741f24001800201aa019c3d507a200cc12f878f0a4220ba019c3cd07ce1b7401f81f502820fe43c44001896a00040d782bd00660d8c16c80a30bde185c32f84c513120f6405286830d12175c1088815075e223c25684df09ba030c19882cd07020e1403a8494814b0d8c41084fd01860ec41988a8e814712d400081af057a00cc1b182d90bf219fc24482111406282c40a882109fa0294061846f07620cc426286610cd221a430f82cd07020e1403a8287063900ce01981950066137c16c80a3048e01ac15e84b5000206b40d784ef01f204a406183310a4219644a284c480670b64051824700d612d400081ad035e13bc24485ef0cbe13144c5803301f204a42908658814701ac1b180a30bf219fc40a84fd0476067e22e83e8814700040d7806b057a17bc05182cf00670cbc19880330e39065626984df0ef5028e2f78001035e01ac15e80a309be26b4061c5e70db9028e25a8001035a06bc03580f90bde093415e836305b213bc3d2868b0d061a242d485d70422282c40a80a5014608ec12084ad025217242bb82cf06460cb4198827f018610541c681b50bce1bc2081c3e1157611d2035c001035e01aa07ccae70dbd01ae0bf8049811a294a019c0870df1000625a894901560d8c16c84b510e217e433f819f042225443d284fd014a12a426e84db08ba068426482df024e05a4334823b076e175430f82d105560f341c0804904aa01540b8831d0aa61634146825d00660004098404986c612d433f87a5099219a430f84dd10e2067c16c85f9042213f426d8951014a06840b484a905be0edc1558381070e049c22e823b05a20f342ea8ab1104201240ca80f90206097414682770b5a0732034c06900d60e1a259c07507010126024836305b2133432f86690cce17e433f861f0b0208443d284fd00e612a426e84db05be0aac12083810b92172c13f8645051e1264238407386c601ca033c0b300ce02d21a2c4d312f213e40d1846101b60a5433642d3842a2a4419c83290976079410a81af0cbe1984438867f10d21cbc0f18979072227bc23082a5852a1842131c0930d2506360d880b4815f02bc40680930c0902be2cf86fb00f21e643af80af14aa1c7c3be8263108214740c6426380f21e643e086d3035e0854335854f0382210c1f5848d022d06360e08842815f063410f87d9044608642cf86fb00f21e643af87c1015e21043c381af042a197c33586610cd221cc2a788690c3e0b4c42183eb13d229541ed871f091a0cc407b84b300b6270440d80b9070a0a940798245005a0cec13140af8b3e1bec03c87990a3a29541a680af12ae210c38f8345103506362cf86fb00f21d7c0c6866105a6210c358821510810b4e52a871f03821df20c6c59f0df601e44348a550e3e0b4c19e833103190bbe470886907b610ac23c418d916e210a09ec86911c2295a01bc037027e04f40c682ee892b0a1c1a5447390e2197c4904467896a12543754419835e248220bc99909ed013602684cc87f3065c40343cb89a605860b087a0800b001442743c78b9a19221e2c227077f171411c42e38b8600d2084c23d055a17542eb89c505c60b9401782c506ca01b629e81d480cf01b40844025804a019a076c02501d9045e0128116873b009442f434b804a18ba195c02510cd02a601280a8863b00942d04213804a084a185c0250c8d0c16012854485f700942ca42ed804a23c2174c0250c7107be01281ee8547009454242a1804a1ed2084c02502110a6e0128a08853300944504297804a252a138c02504e10a56012854084ff00942f04277804a178a137c0250a8d09b6012856084d300942ae4055804a015212ac0250a9908e601285dc83ab00942a141b1804a14fa0d5c0251109) (q (ReplayFast.packedGroup 6 0x7e4145850b051a148428e86f10dba09dc36d86f701da1bd43f086fb0506137c0f2810508a20c541228174820b1b6c37b84ed083e09dc34686e10dca0f8415686e301261bac18b84c50b46197c3348667047619fc2ea861f0b020e440f389d904ae096c230821b00de0412145c6db0dba1484285851d09d60a2c37a86fb0dee1bc426f81e508a200f2146c6dd0517142c28e86fb03961bda0c3c38b08ca12ec32f866710e619fc2c0894d10ae07a411f80770b9e172c2cc839d0922124c15881868397294c36d81e509be09dc27780ed098612ec34686e10a421bd41ed8451098a197c334867f0baa02f40f389d909f221541ad845d08c2138c0e586eb0dca0c5c10f87a905cd09ee37b82738a0a14741394105855a09b435e82990afe027c1f1810484ef114c1f582738df609ae0c286de84cf21e44348223130616ca0d3c1a70345094e0db86dc830b1b740c280910acd091e22380de8457279c06f416f889a037a0b1c49902c61242089c4170989030603c86f0815721f406f40858fae149c41d82ad05b2091c1b184ef0eba0af41fb882f043e0304042886912710216198871d0bf602141294033815607ac0f680a106c6119431f827b111615b430b86850c120e54019403b860e101c4b3803f0456099c0b7811300750436215810c84c3023437180270f01002622582610592280400442618682023c130400981260b54004426180ba02ec1a8425f8eba0704526425d8666287a00dc01b054a27ba12ac32f1465052619784e88257087c269842b04e613a425587fc821308f42ea8149097a1804050812b025a0422127c42b06b1064e0c980de832b0654249419983321c6c2258199049e1c7426c871b04c61c54215870f065e001c27487c30cee17cc522424f8a3a1c6a120c38b043e088c18241998e2a066438e86ff09b210ac1ed8705096a28b436b82630e1e2a0c16984410e3d066638a81990a161c7a110c1af014d06661f586ff014e015438881e509be12d43828691035e10640b0865f0cd6198433488710cfe035c47085d5121e068405e83910132049c22e846107921c240cc821f044208742ad42098a1602ba03ac6690baa19ac2a7803104b601d405b41f585e20b9a0ecc1d9071107a61af8a9a83bb1bac04886d683b30c6c1c3416782d6059a0afc319107d055e178839e8207060c48b40ed8df60004376407788ca08fc2e785cb01da24342498077055209bc0f682e881db109421a8909153608e206fc0ed02ae037a076c72103ba03b206fc6fd04121c8407687270d2a040c398815f0e7a076436c80df03d207d408b40df81be1c9439080ed03d20004285873e8413037c39282410e7e142c104424181be1c9412087390a420822120c0ed0e4209040eec1af03b9090639182410e46137c12780ed0e420594481424f86761c8c120c0ed0e4208460f284588413057c39e420386f2124206bc0f103da035a0fac39301da1c8425a872b0e6a0f7c46641e981be0fac39241dd8db20766045860283af06bc07b88da839b0cdc47b4005860600120e5c33b07e106060c0832a81f721cc4388857025a076455a40df81f61c8a06bc09d01ae0d9c06f41b5844e003c05c40fb83721bf404881b90dfa07e4398808701f5069e03c8aeb147a07542b48597059d012e03c804a834b12440b182fa821706bc25a86bd03d6042c27c419d8b1607520ccc16907be0d0c3df825d04ae00c41db865c832f0dbc1388648832b0e6451a838b06dd04ce24981330921057e39181c10dfa055e0478602828313dc27c81ed057504ce03b82fa825f0e2c232894d0732093c248412987720ef40b4812e81db180c0eb80ed01d21cf2086c4d3090a080a081c0930c0503b639d850502be1cfa040c08101420b1a074c1c10ef103260df8778814b07a438c40a3837a1de2004c05f017601741ab800880e722b443d87d480d7049c1e6845d07660a7a032c4730cb5015651686d7014206bc48f865f10e2243c3804033863a2972000c055000207740e8836309de130c0198141057a01a40328199141617ec13086f90f2e04cc38e406586c6050400081e500aa1084032877a80d306bc1874065896a0d8c264865f0cfe2a0400085f905b20844334861f0cc219ac2c9887109a600cc06481eb03ca0774051806b00d201cc199832500ca0b6c25680a508220904065c5cb047101960d283b7048217242e785ab04fe163c209840d039619d40ab403380aa00040f28033066e1dea019c0cb096a132432f867f00aa00040f28363036a00040f68363096a032c264865f0bf2280c0f586690c3e01ac12a85e5070a03dc1c080e905b208444398661019207940ee80a3034e0b7c4bd819d0956019415a826b05160aac4cd824b00660ef2051c87310e207ac0f6879f02520ec41db80a281d312d41b180010992197c2fc8a0305b20844334861f0cc221a433f81eb03da0af4198842101da0b340358381014a0a1c18e84ac8197015400081dd03a20d8c27784c30332040c1988a0b019617e43cb8617070a13540748a10820706bc0008199019201540f581ed03ca077425a8103150e202a081c36309a60cdc08186170c32186c2fc867f10f222441728a8109d213142068481076209041e3847082070cdc269836300d60e0408185f90cfe276c50182e105ca2a0412a82c30f3e179403283b1056a) (ReplayFast.packedGroup 6 0x2260bc80a480772ba4272817906ee05e4057857b053a0434044803b00ab10cc004403b89a613a414e81790af619c433c867f0b02015420d803b02e6053a01dc29d02f2092c01d87ca821b119425b84d308560e2c1e7810d07321894314867f0cee194427b820309d1043608883cf071610ac23284b709a6083404484e90bd619c433c867b004221cc33f85810c3e043401483b909ee1e840f48491114608fc1be85cb021d044621584d30836193c43c84e901130cdc0448024816b06ac05a410581fe01bc05c403f85fe00fa053c111004901ae37c895310310096012826280ab134c08c405387360e640918121074500f633385810cc223840ca40258dfe009412f82210e3500960b2802500a61c04053871d04be1c6c48f866110f2134c51084af0cbe19fc43887050dfe01540f283910cb60d140358329007a2652029c71f0e02014c381816503761c72029c701014e110201ec1650e3a0094029803c814f059438e825f0e36009448f866110f213640298149007b107c215803d0e29018e1ed88e110d229ba01fc33b007e018a012c0250e0601e436b81650e3a014c38c83c3038a064409f8692804b1c6401285150e3d009605386ff04be1c6c25781650e3a134c02987050d2208540d7865f0cd221c433f861f020a1524380865b072202f40b4840d0049059615e870305121c0415e87030a161bfc38f805304be1c6c26f82210332247c1e0816480a7014c38182bd80f2029a082c46d0e31014e5168105057a1c7402984d304be1c6c25887050dae1bfc02a8215035e197c3308549133621c433f886906721c040f18391017a11ac00d4105883e0af438e81050e3210ac38a82bf0d25041620f8a2d020a1c541648095057f00641d44105945a107c15e871d0872064c164815d002e0252029c0530dae097c38d871f08820af438e832f0a2a02944c4866110d221e424d841f0856041438a40538e3e014c15e871d057e06fc38042bf857a1c7412f871b0e3e110410a866110f221a4197818f0936107c1638692857b1c0412f871b0a42142c38c871f09be11440f286fe8513148438c4271887a09c4320426384c61c3a12fc28904be147438e425f84be1c02144c4c30e06008c38f8505083a1c72139c0db06d9097e0df800882f31434261847f0a4e05e4175420b8df201e440542059032134c40d41ff896a06bc0ff41f781fa1e72095c3a707520f3420f8a8281fb00243dd80e3042e093404680870c761a4c07e861305fe18840958635040a07dc00581070af60fd44c482e70cd20d6c30f88950b62082c3c081870a16167a102c3d107e907de02e805f01760704394412b81c6231207ec08d0c76021c349833100121eec071898b10d2198407e8635074e0f344bb40fd811a18ec00487bb010e1a4c198898b10d2198402e80bb00be25d40838a0c8057188404586da8013002401580fd0202147401584c304be1de2080c7430e9e01e436d40fd91d600ae26187790056002409580f905a2141407e86eb0df2040417040fd810e00ac09580f905a2141407e82cf001504ae07e802b0a3a27e400581c10d2503f6015808f01161b5c13981c10df100ae26180fd00f21de4178802b01fa01e4095808f05a607dc381834f040a1e5c3588a430f162a543f2420580f219f20fbc02b05a603f4095808f015a144428e82bd040a07dc16a832f09b210ac00382891162166c3cd86ab0fb2129415f82230c321a0c0f28a490052079c45442d580f20bd454a898c857b0af4144898d10860d8c2fb428989b20a22102c81903821c420fbc24d05fa0fbc26882d5065e136421584e90ce2265c49e402b825603f40158079098629ec3c7851d01d220ba0a7c9570f9d00ae2618779003200ac1698079011e02b41d382050752133c103841f0516168c17882d5065e13640fb859b057a18643888a470f9503f6004812b011e1c3c26180fd03f203a44ef40fd815a130c3c480fd029d0bd63c1851d0fad0bc61758527014904ae056800905a60254500802701c6085c08089b10a221474302800b05660cbc30985a3099e0bf41d3879d025618d2060c0c110050b860e086d6848308941204261844a24ea102c3fd1259002604982df0f021444004813b81260982004c51d05920b4c2618779040a0024500808d04c6024c52980f702761814005862105ea137c19b84bb03ca2aac1b18612840b0b7c16980f909861de43cc8ae704090b7e04682db8126009e01386e2818303043c742d388060b4a16ac6f914d62632169c4c30ef2130c0bc840f08961e5c57384c305a6053c04882ce85a70704080870285a3130c0bc42cf837619f20bcc023015d053e0bc878881bf217406f414d829e0532166c3ad01bd03be07780de820f041c06f42c79586037a161c65301bd0ad645580de855723b406f42a79186037a022c04501bd0a9622480de808f011c06f418f831e037a14fc45701bd056e0ad80de82bb057406f428d889e037a145c45501bd06460c880de84b319844348a3083f7134c30340a5814a07e43bb82590e3206f40e080df119220ec3db8015002e2b0c0fd88c2814b1e4c12c80a484af0ffc08e421b88f6229a09bc137027200fc114415982b2037a0bec4af098a198443489c0822712bc23283d5022505d626d8a26820b022c07183a881db0a2c07684ed051a1bc4222817c81db)))) (q (q (ReplayFast.packedGroup 6 0x8c432f866b0cc219a43338121024621cc2a7886911c2187c2c0839910a6040c0d58053044e003c2e080b9016216fc2c381af013506ae12089ac81fb067c013804700e303f415740358aaa183401a836d00e20e0a0cfc0270386011a0c6c42f07b608543338581020619ac2a7865f0bf206bc25a877f0f06031c0c680b5836202d20c6c19f113503ce0d5818c81d7215c15180b5861202d201ec03d01d600d2023c04701e603f612a80a481e703cc4be80f300f2009c06082b7037203f415f86dc81fb16e40dc86690c3e02340dd82030ece022c07e42b781e60afc16742a7810e0772013c0f3010e009a079c04713d203cc094c1bb01261e02079c15901820f6c03c877f01f201fc3a184cd096a197c33586610cd217e4439854f10d2187c44180f706622a54246805b15b601342c4878301661e2c079835b018e1c3204dc129013608fa105ca3d06ca13fa0d2c2230279011e0d282bd008e1be417581a4808f011c0d241db865e0a9a023c5e9067d00960ae815b004a011c09a845a834b0adc3cb40118856039c1ed8a9d0816076c008820b050e0aa407f80f1034a126212bc2ad0856039c1ed8281153a076c07f80f104ad0b8e07983f2850f039c1c481db050e2a720dac4cd0cc221e407388e10cd6153c20583a107360ccc1c683bf03690b7e17180c080f302bc03c42cf8012071437b407980f20b7c167407982ce0b3c0dd8079123a0cfc0e842eb94e2021a173c22110f2238443484390d6a04f420581db09d2089409084d706550b8e1ed80a484cb0994161c2c30cc10b3e16782e182ce1e5a167c20f01220b3c0b2879285ab087c1ef88cb09890b3e06081bb11060cf40ac842b07b60b3a169c3db08560cf415382d1894212944ac84e8859f1d0c25a82a6858721a44708a7884ef10ac153426f88562a5a0e8c2770df1009e047802682b300cc3ca40d583a20b0a060c2d1105e03043c783eb01aa29ea08bc2a502910356167882d01aa21a4330875502b2085437840d5859e20b43d786bf01aa0b4c40181590de2262c08b875481ab0cc416a406780ce0354497414189a609bc566861502810b660d781b3022d0b5640182d3812618d2167c2cf105e0b4631a87730382023a167c0c10a3a1e3a060c1f905be0564060404d81ee0132162c4b50eb90afe0fc82bd80f20b7c0dd4287850e082a15cc2f30a2507d616f804a830b06140cac0790329057e0af81f483bf01fc0ef86de855f07243cb423187a208c448d42a78b3623a214ec0c9107d08ce1798232851312bc140c663099101ee03d82b884af087414c424586b6025c1f9403380660534004423b83920242019cae70d6200cc0dd82eb081e0914126823b040e0fb211dc40f01f21ac412b878b0e860d3c11d425780660a040dd42458f0600cc4b481ba8477290c3b0403381f201fc3a1803315ce0b241ba8319110601143b086650f1e08ec3c183ef061a0dcc3c5423b85d62a540e087ac8067002401986b102961e5a019c24505d603e411d877f0d421d0c03f803312ae1e2a122c23b061a255211dc24504761e0c175878f069a001c52d423b840e1e0c07c800915ce0bac3a182450f1e10bc1e9823b0c4a17e455185a30f150916164825684770bac21783d30c4a18a443986511282106c4dc40c78476091442c878a812b031c1a94045818e0252012c045004903360668024808f011c012408f811e0092043c087004909d6277835484cf13bc26a426389de11f2124c4ef049102be22080ae84bf145405742558a0e02ba127c511015d006e4f6801a80cf26cc03341578976055a0a0c4bb0281092e1c5835c84430ce41334161896e0582106c3e112bd082e10683c4840b0f7412742038662299a007c00f05c500de1fd803683a712bc4b941a78a4206ea03fc07f034d071600488ce8097012c0ca41bb832a1e220cec19d0f2d069e3a18657035e1e520cec45f014906660e981a6832b0c7c3b64131833a04c20b3c453015d059623b80ae82bf0dc40574159811618d20a7c1af042a080432f4149802a005c153818f1262056209fc0930c250466105879680ef079439740138c860e6c00982c500ed02a61c68429073500be01780a88077100c01d41118e861d3c06887588217008c3ca409181220092042c2af021501de090853c80e7021c49b802480ab021c4c58331004900ee0bc80a5015e130c011803b0a3a2b9a01dc055007602bc2618023015a03e422588f9001210bc08884d3029219e42c0867109860214003807309a20f341ba86ab0f3619fc43984b7071625343d0816700ee1d22088c085001210bc2618819060223e43eb82ad02be11943b54085815a130c01180f9022223e416c810f0109044600484c30191015601d8179098602bc02a831306020c4400480a50232053c13a8465027e043c0888a5d08660954341414f8f9e204441782ad06c6134c1978433113904fe05784d3040a15d43eb411180e62064219858480ab23e402a80af0986008c2258ae680ab0c6401d8111015e04fc044805502e61f3a09fc179014a05e409f805580aa161209fc7d309061f2a088c1110233147426180af00462b9a088c4c3015e008c3cb882f089602bc0bc883b04ea1f5c2ba81731031043e3eb8575103100ee01d80af0986008c04689de807702bc261802300762b9a086c16701ba04ca01dc03b0895) (q (ReplayFast.packedGroup 6 0x3fc090812301da10640d7865f0cd619a433382f90a9e187c2c0803d020b11a444d40ff80be028c060842f0462017c00380a308fe0b7c25780c1085e03b420c81af0cbe19ac330866710e219fc06b88e10b020e6c081838f01fe1d9c15c876c81ff196c0f38130809f001c051805f08fe0b7c25784c50cbe21c4027801f0042036e0d4869c809f017c060842f08fe028c16f8007095e131433385810206198447080430cd2187c013866b0a9e197c01f80f9009e05f4090812301da06bc06b81f3007900fe056800701460004045879d0c2600fc06d848e81f3001c051800103ea017c23f82df01821dfc35087830f162b9c1358419030e0ae40dd804f0242048c0c640f38d7a2b54550838681e3028c02f80070182074c33385810cc22384335854f0cbe21cc438847f05be12bc2178465071608c41258857092604840c182a301e607b40d140db800e017c23280a308fe0b7c25784c3018210bc26f81e5043626f40938177026d013e05180c100be10bc23f82df000e12bc262866111c2010c0be86670b02040c013865f0cfe07844e1829713ae013c176406d828a051c03640c981261e72051c0a30192036a075c44b04f9036e13e898d000e008c28e815880bf029402f846d01b6039e272814c81b7029402f800703ea11b40ce405f80be029206cc5211015017e02f80d90a42237a06cc00703ea017c0de8760819f14843ae40c581161e72054c0f706620364490409b812e197a02fc0a9000e026c26980c10872017c2578549010e02de04786e3035e293204dc98d0a42001c0fa8882812f19fc43880bd048a243a041c295065615e4062808280f32b9c135405f814a017c0bc84e50539017e003800f00461484142405788d6158a013c32d0876069200bc27f053500460ae80170089001e02f8027000e015c03c80c10136025c12f82df002202d60e08a868023097c05282d303f21acc00880b1835e1d3a04bc079004e015c04d80c104be0b7c052842b012e02a604881ce812f0cbc04b409b800e015c074800904f9025e16881da80bf015c02f806103821b72030c1c1090d017e03c8057000e0b3c01380c104be0b7c052842b054e076c25a8a4c802303dc19b84cd11b61984334866711c221e430f858104de004202bc0070012026c41f802700f203041a4880b00ae1be402f825f10760b7c03081af0eb9018654a87d7066203dc3de84cd125e06cc026865f0cc2025c06d881906b621cc43489ad03fa270425282e280bf026c4c640578136238a029c39b094628641094047801205243dd403d807a03fc05a403d816602640d8853d020a0ac40ec839c8027093c104883e801f20fc0bc883a800f030404d8053014a015c16f800f000e01e401e81c9002500d625a821513261b92009c42f0d9e1ef437c875d01ee06bc10a84b50cbe1984334866710e2238430f858110a6040c01a87d7055a027c0ec81630ef6078c13681d5053218441c684e100260db201ac0f7035e1ef4367824d006a202c49780970142018440c4035842a199c2c086690c3e198447088690cd6153c32f8871096a06bc07b833103361ad402389c1061202e40908123006900f600780070182015c04d807900a6029416f81c9007a01560468ae8807b0b142178331098a198443488e5027a1f5c10c83f500aa2062007c027000e030402b809b03f201e412f80a505be10bc0438a4d096a263405881af042a06fc330866711c221e42c0804301ce1a7400782ad040a058c2488257066605440548196801f1334330805f0872199c2c0810310f2039c0df865f10e203ac06781210246054424c82a9001e013c0b48abf08c5003e333858109320aa4335854f0cbe21c40d880b71452003c01e40cf899a198402f84390cce1604081887901ce23840f080a9036a033c12e827f01e2058c13440eb88721334333858109220554067c4cd0cc22384205837f0369011e217810308860e6c130838f016a226c0b4816b1569001e04d88df00f2015c0608027008e026c12f80a5085e0f444c68989025206fc3338121024616040818a4d01820f4403c80a5096202c44c4866111c2010c1c5865f10e60b74334861f10f219ac2a78871035e001a058c1db03b9017e19782e680af026c013824f053900b6047805e800f029406083d107160e6403c84b10986009c0fc88570546001c05b80cf01e228a402b80b1005a0934128822910fe1d1a05bc1ef034502c614380b70666003a003c3d10716001c07540358a7600d2023c0b10962030404d8053014a10bc02389930cc223841e980f9010d06060e480868163030403c80270162026c12f80a50302093c41f80071179060612787d4825310e411840fd83921d72058c24d008f030403c808700a60294023809b016203e60e4808d101502c625883cf085e0e2c19889890462072432f86610cd2048409186cf0f7a1d742fc887310d204f430f88570d6a088c3f4853b0b9209a40f8820b06c208fc0c0409b8412009a023c047004d014e12f8026808f093c467402780f20304013819f008e1e0c07e8ae70dbe2a540944047833e009c0238079018203f4029815900662b9c36f809b037608cc3c589750cd6153c3a181df0919026e0ac8ae70dbe014c1ed803303be0cc407b81590366013449782450f15014e0ac824d0efe1a8407c84b107160f6c21780f71312) (ReplayFast.packedGroup 6 0x2e00380690096002c0ac844b001609f400587790382001c034804b00160564013800900870fac41f400b80d2010c00581ce8087001c034804b0086002c44140438072002c043800b016e002c043800700d2012c02d80c100160f6c2158995149a03041ed80070bb21984215802700c6010c34686dd0dca063c0358847067621d2021c0c107b6001c2ec86610cd6153c4d982ef00d608941658a5f018210ac1ed80070bb2198447080430cbe19fc43884d3095e079c51c81c680b70fac4c6800b801601a402d880b03821db202dc3eb00ed002e03b800b067a020c01c400b80ee02540e8800b035e0fac3ae400b80ee0fac01c809503a2001c06081d30cce1604335854f0cbe21cc43883db012e01dc005875d004e063c4d9800700d2012c02d8089067604e4093865b0ef5002e0138077031e107c163800a812f01dc45a80390182025403b8027000e12bc0348265083e063c0084083800e12bc06083db01050256003807708da029416f84af0182025419e8276812b0fac4714083885607ea03bc077000e01a40258ae680ef01a4003826b0096130c041819d08fe077c088876100d206ec00380c103a619ac2a7805b0cc22384434865f0cfe21c41ed804b0efe12bc26f81e7017e01dc0f2865b017a058415d860f0c1a162c33a82968113009c00380c10716119442b81328107001c034804b041d008e011815880d3023400381f5004e01cc03681d100d2001c06084c3095e0f6c262865f018e0fac1a44073801215aa036c0b5012101ae0608007095e234c33385810cbe19fc43983db0856134c013838b08ca0f2c08689c880d30234003803904d6022408581df1242197c15f8007012e1d0a01cc46d0149005602a832f00a6001c25780c105aa014c02a806900d6029400a8749004e101415580390c41005600380150dca06bc05485a4802b02940138193065e001c0608405002a08540d7865f0cd619844cd854f10d2088420f842714361ad45188225072e03840ad89b31382049c0a1811f06550056202802705560054371406b80aa014c00380a5095e030403580c5043e0964572406b804e041a034c05500a6001c033c4c309ca098a02ac0a500aa069c405405580a6001c02580a5000e12bc060805515ca1984434806900ce148449b898c80d301cc0604055804e029402a80670a421f5c20282ab002a002a033c0271192029426180070f2e09ac146815d03be02a406684ec80ab2b9c29081070fad014e0138009000e011c272805308fe099a029c00700a6012c0ac8027014a01541e182ab04fa00540224055800e202402986f7008e1d6c159881700aa0934103805f862e168a02ac0a5000e012c0ac80270faa101415580390f75011e0138009000e20fc013804b02b209f4023827905060a9404a84ec80a7009c0e2404f85ea1f52013c04f0476009a027c069009e009c02981bf0ed9014e003805f08fe028c013805503f2001c01384d300be028c23f82df095e030421781c9037e29340fd84c506520ce432f866b0cc2199c438867f0a9e238443c85810086026c177822500da06bc03389b30142027404c814100a6060c090806a80db009c0df86dc80d726fc04140698302009a02ac4e502e1013e0738027804e017c00380a308fe0b7c25780c1085e015402784c50cbe1984034806310161d743bd88710df206bc0f2815700d5013e02783eb00d3013c013805f000e028c23f82df095e030457282ad0cd2175400e80a30182017c2178027000e12bc572866100c601b4034804880db028c060805f085e009c00384af15ca1984031817f00d300fc060805f085e0ab423f80a305be001c2578ae50cce160424c81770922118404d81030cc2238402186690c3e175432f867f00da19ac00081af01ae167407940558182017c21780a3000e12bc0138ae50cc2018c02a404f800e028c257805f08fe0b7c0fa804f15ce074426280690376197c26180c78e86077c04bc0970ec1026e02f8007014611fc16f81050181025e438807702ae1e2a036c6670b021984470865f10e6017c00380a308fe0b7c060842f025d01a600380a3095e030402f847f05be009c21782c30989013e00380a30986017c01ec47f04e9009e013803d0eb9009e013805f000e028c23f82df095e00f43eb804f10161dec26f81e5011a07440d781ff098e058404d8818809f00f43eb87bd004e001c02f80a308fe0b7c25780c1085e238c0e881af03a603c432f86670bf2160404b8819014201a4036804e812f197c05181d1035e001c04b877a807b00f401383ea809f06bc100403d800e07d43a1800703ea1e5c013805f014611fc16f84af098600f40e881df098e197c438804f03760d1c117878b00ee1d82027c0c10146017c00384af08fe0b7c261803d03be131c33385810cbe17e401381d103ea1e0c3bf842f01e2031c027878b00d202840a7806d86d613d44c081eb0926060c3cf404f85ee168a01ec00703ea2b9a013c03d004e00fe3a780930c41009e34c8a4d0146017c23f82df018210bc00384af098a1984470804302fa199c2c081030cd2187c01388690cbe19fc4d68331095212ac160847900520e6c112866f02420cac0368562807b001c02f80a308fe130c133803f01f2001c0518001009e00f409f87fe807b00f435980930b6100f602f8007014611fc16f84af0182))) (q (ReplayFast.packedGroup 6 0x643dd402580de003c00d800100420f5c41f81530011008600681f9009d0006000801780de006c3ae8745001a1d2400783d5096e1314310865f0cd2199c00c867f0baa187c2c0806d00ee0faa000c00f003600041f5802c8003003c261801b00020084012802d00de0f5423284b701da06bc266865f0cce21c4439867f0b0224a41498016805b01bc1ea86f9035e13343bd865f0cfe00a2012c4c3001e0004010802d00de02041908089001a063c01281d701d900b6037800f00360034103834900be043a010c06f001a081c3e580c900bd003e016801b0072008402a800e8073033c3ac4021803601bc25b800d014a14843eb86f907b2015c0d7877b024e154200dc021003600ec467801b0042045402384d3039201bc03e802c8037011c0748039008e0084022801b007d011603784d302f61b7454381af0089011e01080eb0072029c04981bf14bd00e60108038805b01bc052801f006e038c023402180de134c25b80070392008423f84e50012099a010c06f096e134c00380a5039201bc010819302b604d402b4007801a0244047802d00e6073c02e80e3017600540038706811b025c006808c812f00342d2409580de043c007409380de0354269845080fb0354228407780de12dc23281e9055a106c00e849701ea10d4212818305d20a6435e80d3013d010603780690092008403c803d0082092403e401780de12dc23281e9055a106c24b80f5086a10940c1801705d1015629080a4803701bc19e83d509a612dc2288113131207ec06e8661084610c4434801a808b01bc1ea84d3096e17641e5865f0cc219fc434887913920374022833d14422654211801b910e006a022c74f0eda00a64da806e801b00340148046802300340228010809721a419e804b0b3500c602380310432107c19789830a9100a602a80e280230044014406f80ee0154071806e811b07043b3408581120214071806c803f007c052400b80160b62003c12b000d02261458006810b18cc0034083848e001a040c22b000d00de01b800680f72bdc0034005800a001a03cc43f000d01de1e0800680e70474003406f8812001a036c0df000d01ae0b9800680d30b34003406581de001a031c16d000d016e11b800680af2b2c00340558cca001a029ca77000d012e499800680930ad40034047874e001a022c29f000d00f611a800680630e94003402f8752001a014c3ab000d009e0558006804305bc003401f87f6001a00ac3ff000d00461168006801b1004003400b8726001e0108011001a002c3d18007011a1b82003c00d0016001c3a284af00521062006c1f5000d002e006800b00222ba2006c08d0017004402480150022007c3a7800b008e004437580f7000e030449086690c3e06ec27280d9100e214c335854f0cbe19fc35984af0eda02cc02284df03ca02f404c800d02ea156a00fc0070016007c13589210cbe19fc00a84c3006200f406083d10716009c00389210cc223843a18793119200bc146818b04960e640ad8143026a014c3c1821d0096136c02b404b81820f441c5800b008e03dc00389210cd2187c193866b0a9e197c4398871095e004401382390b06012c092811b0c860eec27981a080a7001c00589210cd6153c02380f7080a1742018c00700161d0c000878b098608cc01e800b004e1e4c464828d07860574018829100f500c6013828d000e127c22e8030805f001c490865f0cfe1394017840d00630e443b0402f8016011c07b8007124219a430f8327004e09c441c828f0511007e52980150016001c023801101ee248432f866b0cd2199c438854f0baa187c2c089fb007e035c00f80530016011c07b8007150e02e40f28031005d007e003800b002200fc000804701ee0c9c29082df014a214c02a82ad003d015606482b9027d014e06083d1000e002c0008521030e029200fc053092219bc230801e80a7011c005896d03ad005600880150692202a00ac011002a012602480b10dd501260248093035e188200ac04700160cdc00384d3095e0304008801500da1acc375874f08ce03dc32f866b0cd2266c14088710cfe153c30f8427086e29f419380850e9a0d2a00fc06f003d011e04880468097020405940478022073a010c02700e6014c005401f80160ab4060825b041a090c10e80ca802b001c06083db1565004600582c9002a01540038047001611fc2618275000e011c25780c107b6131432f88710096004400f802101b61a62025c007008e12bc06083db098a00a617c865e8023018c0568007008e12bc060800b07b61314334861f0cc221a432f867f0592009c02d8065066203dc3f4896110a600a4025818f0c42045c008404b8016001c02384af01820f6c262865f0cfe05f433784f90cce1604164804b004e275c0f582fb137d01960318007008e12bc06083db098a197c33f8a5f149a023c0d7839100ca085c22e84650311018e00a800700c61be4076826a80c7001c02384af01820f6c262865f10e2018c00f80210d3206a42474063800e011c25780c100160f6c26286690c3e018c19887e90cc221a450d86670b02197c33f82c90096009c0be848703ce276417d8269137e0a84216827e80c7001c164804b00f2001c023805b0182030c04381ca80b711fc02384c3000e099c005404780160b240238015800e134c164800b0182014c00a84af0ba5) (q (ReplayFast.packedGroup 5 0x2940068001002e131c334861f003e00740b380090005007e00383690001006e034801b01c5000e0fb8002800b0014015401d8116000a004c2030011006e001803700dd006647c8002802f0344004400180022b9c0014013919e000a008c06f00c6000a005c00b00b5003e258806e801b0f540374009801600040dd4007810e000a002c0ad00070004002800300120462001c003000e00140ca827a800f000400384c303bd001e003800500060654129400780de000400280090232020419081bb000612c40ca81d10992197c003810104aa1bd41ea80fb0cd2187c33088690cd616f4438868d03321b72004ca610005001616d800380021b7c03f8001000600340078013055d000e000800f000e0b84000806f00661e54258800907aa000c0dd84cb0cc2012c006400380de00040198795010a1e5c00483d5001a003c36f80070006081c3c1815f0f161d0c000806f047a00cc3ca84b1098e197c2fc86a101421804100807505ca04b406e81c103dd000e00080110006001404186a88027001c0b3400f800201bc019879500120f5425886df0efe001c266865f0cd6198433488730a9e21a430f800b0376003407b81b310a60cc446d89c101660394139804c801b0004441400b800204ea004c0010dbe01fc0008793000e05940008007001206ec037800100661e54258801f13d21e5c264866110d200c2004c007001202440008070801300043c9801f004d001e000826b057e0004003826b000201fc000879300de000401183d50bb2197c33f874300521d82003c00108fe007c0138007030a00240a5819c80130004003800900a60462003c00700020afc13540078002002c22f87970476001a005c00b001a070c048400d8002008c261808504c5002e00080090f2e000403c82d700f5002600080670045001e23f801f00d206440248065007a2adc02040018016001c3ad8a4d001203f40008208800f0004057800700160004009400780de12fc00580070ef1002e006800b00020824471400d80160184043400b8002005c00582090eb9002e00080af002e002c07686f880170004104806f001e003426183d5035e1334334801700160ab42ea801d00b2042440c806f001a081c1a4805e801700343cd86ab0dca025c064800b0f91005e0288001001e02bc03784b1001a00d40468669055a187c00b800789b20704003401794be073436e400f8002097c05240018036000400780ad001a23fc01d806b0a3a0252007c001001e005c03780ad0422123a000c01b0002006434f875a8033000400d80190896010a00cc06f003600040108779001e00a434385810836107c012851d005e) (ReplayFast.packedGroup 1 0x8019002a004400540018026000c00081c3000600040db8a5e8007000c00081ad0009000e003800f0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487445 : (runProg 6 (evenMask 217) (s2487445,get4 s2487445 0) p2487445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h26 h30 h44 h58 h64 h82 h84 h90 h92 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R (R (R (R u90 (R Z1336 u82 82) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1340 u82 82) 90) u92 92) u94 94) u122 122)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u73 := (R u89 (R u74 (R u65 Z421 65) 74) 89)
  have u10 := (R u74 Z440 74)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have good : Claims4 f s2487445 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4133,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u30 Z1617 30),(R u84 Z2689 84),Z3724⟩,⟨(R u1 Z402 1),(R u101 Z1899 101),Z2860,Z3881⟩,⟨Z777,Z2259,(R u128 Z3247 128),(R Z3964 u93 93)⟩,⟨Z1197,(R (R Z2456 u44 44) u64 64),Z3477,Z4066⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4149,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1728,Z2754,Z3763⟩,⟨Z503,(R u101 (R u71 Z1999 71) 101),(R u57 Z2919 57),Z3909⟩,⟨Z871,Z2329,(R u128 Z3305 128),(R Z4000 u91 91)⟩,⟨(R Z1363 u25 25),(R Z2567 u58 58),Z3577,Z4084⟩⟩,⟨⟨⟨Z189,Z4166,Z189,Z189⟩,Z1788,Z2781,Z3816⟩,⟨(R Z620 u5 5),(R u57 Z2074 57),(R u57 Z3015 57),Z3928⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),Z2356,Z3324,(R (R Z4034 u91 91) u93 93)⟩,⟨(R u30 Z1510 30),(R (R Z2641 u113 113) u123 123),Z3632,Z4101⟩⟩,⟨⟨(R u71 Z330 71),Z1866,Z2808,Z3859⟩,⟨(R u71 Z736 71),(R Z2193 u44 44),(R u57 Z3123 57),Z3946⟩,⟨(R u7 Z1137 7),Z2386,Z3386,(R Z4050 u93 93)⟩,⟨Z1563,Z2664,Z3668,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4137,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1653 u92 92) u94 94),Z2694,Z3746⟩,⟨(R u74 Z479 74),(R u37 Z1907 37),Z2869,Z3885⟩,⟨Z782,Z2264,(R u128 Z3293 128),Z3968⟩,⟨(R Z1205 u20 20),(R (R Z2461 u44 44) u64 64),Z3500,Z4070⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4153,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1735,Z2760,Z3778⟩,⟨(R (R Z540 u73 73) u91 91),Z2025,(R u57 Z2924 57),Z3914⟩,⟨Z928,Z2335,(R u128 Z3309 128),Z4004⟩,⟨(R Z1367 u25 25),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3596,Z4088⟩⟩,⟨⟨(R u7 Z304 7),Z1814,Z2788,Z3824⟩,⟨(R u30 Z655 30),Z2117,(R (R (R Z3075 u44 44) u58 58) u64 64),Z3932⟩,⟨Z1041,Z2371,Z3331,(R Z4038 u91 91)⟩,⟨(R u30 Z1520 30),(R Z2645 u123 123),Z3644,Z4105⟩⟩,⟨⟨(R u7 Z336 7),(R u37 Z1873 37),Z2815,Z3863⟩,⟨Z758,(R Z2218 u105 105),(R (R Z3179 u58 58) u64 64),Z3950⟩,⟨(R u7 Z1148 7),Z2394,Z3425,(R Z4054 u93 93)⟩,⟨Z1569,Z2676,Z3696,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4141,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u37 (R u1 Z1677 1) 37),(R u37 Z2712 37),Z3754⟩,⟨(R u90 (R u74 Z485 74) 90),(R u101 Z1935 101),(R Z2880 u64 64),Z3897⟩,⟨Z800,Z2268,(R u128 Z3297 128),Z3972⟩,⟨(R u84 Z1221 84),(R u57 Z2499 57),Z3524,Z4074⟩⟩,⟨⟨⟨Z159,Z4158,Z159,Z159⟩,Z1753,Z2767,Z3784⟩,⟨(R (R Z568 u10 10) u44 44),Z2031,(R u57 Z3001 57),Z3920⟩,⟨(R Z940 u20 20),Z2342,(R u128 Z3313 128),Z4008⟩,⟨Z1413,Z2600,Z3613,Z4092⟩⟩,⟨⟨(R u7 Z315 7),Z1822,Z2795,Z3828⟩,⟨(R u7 Z710 7),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3936⟩,⟨(R u30 Z1087 30),Z2376,Z3341,(R Z4042 u91 91)⟩,⟨Z1553,Z2649,Z3653,Z4109⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R Z1888 u5 5) 37),Z2829,Z3873⟩,⟨Z765,Z2250,Z3225,Z3954⟩,⟨(R u71 Z1169 71),Z2414,Z3434,(R Z4058 u93 93)⟩,⟨Z1588,(R u84 Z2680 84),Z3708,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4145,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1712,(R u101 Z2729 101),Z3759⟩,⟨Z496,(R u37 (R u7 Z1973 7) 37),(R Z2885 u64 64),(R Z3905 u91 91)⟩,⟨Z808,Z2276,(R u128 Z3301 128),Z3976⟩,⟨Z1347,(R Z2562 u58 58),Z3551,Z4078⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4162,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1761,Z2771,Z3792⟩,⟨(R (R Z572 u10 10) u44 44),Z2059,(R u57 Z3011 57),Z3924⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),Z2346,Z3318,Z4013⟩,⟨(R u30 Z1503 30),Z2615,Z3617,Z4097⟩⟩,⟨⟨(R u71 Z320 71),(R Z1840 u44 44),Z2799,Z3833⟩,⟨(R u7 Z722 7),Z2170,(R u57 Z3112 57),Z3941⟩,⟨(R (R Z1123 u82 82) u94 94),Z2381,Z3359,(R Z4046 u91 91)⟩,⟨Z1558,Z2655,Z3661,Z4113⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1892 101),Z2839,Z3877⟩,⟨Z773,Z2255,(R Z3233 u64 64),Z3958⟩,⟨Z1184,Z2437,Z3446,(R Z4062 u93 93)⟩,⟨Z1606,Z2685,Z3716,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4134,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u30 Z1618 30),(R u84 Z2691 84),Z3733⟩,⟨(R (R Z410 u10 10) u25 25),(R u101 Z1901 101),Z2862,Z3882⟩,⟨Z778,Z2260,(R (R Z3263 u123 123) u125 125),Z3965⟩,⟨Z1198,(R Z2457 u44 44),Z3491,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4150,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1729,Z2755,Z3764⟩,⟨Z509,(R u101 (R u71 Z2000 71) 101),(R u57 Z2920 57),Z3910⟩,⟨Z883,Z2330,(R u128 Z3306 128),(R Z4001 u93 93)⟩,⟨(R Z1364 u25 25),(R (R Z2588 u113 113) u122 122),Z3578,Z4085⟩⟩,⟨⟨⟨Z264,Z4167,Z264,Z264⟩,Z1791,Z2783,Z3820⟩,⟨(R Z621 u5 5),(R u57 Z2076 57),Z3052,Z3929⟩,⟨Z1023,Z2361,Z3325,(R Z4035 u91 91)⟩,⟨(R u30 Z1514 30),(R (R Z2642 u113 113) u123 123),Z3633,Z4102⟩⟩,⟨⟨(R u71 Z331 71),Z1867,Z2810,Z3860⟩,⟨(R u71 Z742 71),(R Z2194 u44 44),(R u57 Z3124 57),Z3947⟩,⟨(R u7 Z1139 7),Z2388,Z3388,(R Z4051 u93 93)⟩,⟨Z1565,(R Z2671 u20 20),Z3670,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4138,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1659,Z2700,Z3750⟩,⟨(R u90 (R u74 Z480 74) 90),(R u37 Z1908 37),Z2871,Z3886⟩,⟨Z787,Z2265,(R u128 Z3294 128),Z3969⟩,⟨(R u84 Z1213 84),(R u57 Z2490 57),Z3501,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4154,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1749,Z2764,Z3780⟩,⟨(R (R Z545 u73 73) u91 91),Z2026,(R u57 Z2926 57),Z3915⟩,⟨Z932,Z2336,(R u128 Z3310 128),Z4005⟩,⟨Z1400,(R (R Z2593 u82 82) u122 122),Z3599,Z4089⟩⟩,⟨⟨(R u7 Z305 7),Z1817,Z2790,Z3825⟩,⟨(R u30 Z668 30),Z2122,(R (R Z3076 u44 44) u58 58),Z3933⟩,⟨(R Z1044 u5 5),Z2372,Z3333,(R Z4039 u91 91)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R (R Z2646 u113 113) u123 123),Z3645,Z4106⟩⟩,⟨⟨(R u7 Z338 7),(R u37 Z1876 37),Z2817,Z3864⟩,⟨Z759,(R (R Z2219 u105 105) u123 123),(R u128 Z3198 128),Z3951⟩,⟨(R u7 Z1149 7),Z2401,Z3427,(R Z4055 u93 93)⟩,⟨Z1571,(R u84 Z2677 84),Z3701,Z4122⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4142,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z3756⟩,⟨(R u90 (R u74 Z486 74) 90),(R u101 Z1937 101),(R Z2881 u64 64),Z3898⟩,⟨Z801,Z2269,(R u128 Z3298 128),Z3973⟩,⟨Z1223,Z2541,Z3534,Z4075⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4159,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1754,Z2768,Z3787⟩,⟨(R (R Z569 u10 10) u44 44),Z2033,(R u57 Z3002 57),Z3921⟩,⟨(R u84 Z950 84),Z2343,(R u128 Z3314 128),Z4010⟩,⟨(R u30 Z1451 30),Z2601,Z3614,Z4093⟩⟩,⟨⟨(R u7 Z316 7),Z1824,Z2796,Z3829⟩,⟨(R u7 Z713 7),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z3106 57),Z3937⟩,⟨(R u30 Z1091 30),Z2377,Z3351,(R Z4043 u91 91)⟩,⟨Z1554,Z2650,Z3654,Z4110⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z1889 101),Z2832,Z3874⟩,⟨Z768,Z2251,Z3226,Z3955⟩,⟨(R u71 Z1171 71),Z2420,Z3437,(R Z4059 u93 93)⟩,⟨Z1589,Z2681,Z3710,Z4126⟩⟩⟩,⟨⟨⟨⟨Z88,Z4146,Z88,Z88⟩,Z1723,(R u101 Z2736 101),Z3760⟩,⟨Z497,(R u37 (R u7 Z1974 7) 37),(R u128 Z2887 128),(R Z3906 u91 91)⟩,⟨(R u1 Z814 1),(R u37 Z2278 37),(R u128 Z3302 128),Z3977⟩,⟨Z1349,(R Z2563 u58 58),Z3572,Z4079⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4163,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1765,Z2772,Z3795⟩,⟨(R Z597 u92 92),Z2061,(R u57 Z3012 57),Z3925⟩,⟨(R u84 (R Z1019 u82 82) 84),Z2347,Z3319,Z4014⟩,⟨(R u30 Z1504 30),Z2616,Z3618,Z4098⟩⟩,⟨⟨(R u71 Z321 71),(R Z1843 u44 44),Z2804,Z3835⟩,⟨(R u7 Z723 7),Z2185,(R u57 Z3116 57),(R Z3943 u91 91)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2382,Z3382,(R Z4047 u91 91)⟩,⟨Z1559,Z2658,Z3663,Z4114⟩⟩,⟨⟨(R u71 Z364 71),(R u101 Z1895 101),Z2856,Z3878⟩,⟨Z774,Z2256,(R Z3234 u64 64),Z3959⟩,⟨Z1186,Z2439,Z3467,(R Z4063 u93 93)⟩,⟨(R u30 Z1607 30),(R u84 Z2686 84),Z3718,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4135,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u30 Z1620 30),(R u84 Z2692 84),Z3735⟩,⟨(R u74 Z477 74),(R u101 (R Z1904 u69 69) 101),Z2863,Z3883⟩,⟨Z779,Z2262,(R u128 Z3291 128),Z3966⟩,⟨Z1202,(R (R Z2458 u44 44) u64 64),Z3495,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4151,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1732,Z2757,Z3775⟩,⟨Z512,Z2011,(R u57 Z2921 57),Z3912⟩,⟨(R (R Z885 u20 20) u26 26),Z2332,(R u128 Z3307 128),Z4002⟩,⟨(R Z1365 u25 25),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3579,Z4086⟩⟩,⟨⟨Z287,Z1799,Z2784,Z3821⟩,⟨(R Z623 u5 5),(R u57 Z2080 57),(R (R (R Z3073 u44 44) u58 58) u64 64),Z3930⟩,⟨Z1027,Z2365,Z3327,(R Z4036 u91 91)⟩,⟨(R u30 Z1515 30),(R Z2643 u113 113),Z3635,Z4103⟩⟩,⟨⟨(R u71 Z332 71),Z1868,Z2811,Z3861⟩,⟨(R u71 Z749 71),(R Z2195 u44 44),Z3158,Z3948⟩,⟨(R u7 Z1145 7),Z2389,Z3390,(R Z4052 u93 93)⟩,⟨Z1566,Z2674,Z3689,Z4119⟩⟩⟩,⟨⟨⟨⟨Z35,Z4139,Z35,Z35⟩,(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3752⟩,⟨(R u90 (R u74 Z482 74) 90),(R u37 Z1910 37),Z2875,Z3895⟩,⟨Z796,Z2266,(R u128 Z3295 128),Z3970⟩,⟨(R u84 Z1215 84),(R u57 Z2493 57),Z3505,Z4072⟩⟩,⟨⟨⟨Z141,Z4155,Z141,Z141⟩,Z1750,Z2765,Z3782⟩,⟨Z546,Z2028,(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3916⟩,⟨Z935,Z2340,(R u128 Z3311 128),Z4006⟩,⟨Z1401,Z2594,Z3604,Z4090⟩⟩,⟨⟨(R u7 Z306 7),Z1818,Z2792,Z3826⟩,⟨(R u74 Z696 74),(R (R Z2138 u44 44) u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3934⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),Z2374,Z3338,(R Z4040 u91 91)⟩,⟨(R u30 (R Z1523 u26 26) 30),Z2647,Z3649,Z4107⟩⟩,⟨⟨(R u7 Z339 7),(R u37 Z1879 37),Z2821,Z3866⟩,⟨Z762,(R (R Z2220 u105 105) u123 123),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3952⟩,⟨(R u71 Z1161 71),Z2404,Z3432,(R Z4056 u93 93)⟩,⟨Z1572,Z2678,Z3703,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4143,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u101 (R u65 Z1692 65) 101),(R u37 Z2719 37),Z3757⟩,⟨(R u74 (R Z488 u73 73) 74),(R u37 (R u7 Z1962 7) 37),(R Z2883 u64 64),Z3901⟩,⟨Z803,Z2272,(R u128 Z3299 128),Z3974⟩,⟨(R u84 Z1225 84),Z2553,Z3545,Z4076⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4160,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1758,Z2769,Z3789⟩,⟨(R (R Z570 u10 10) u44 44),Z2034,(R u57 Z3003 57),Z3922⟩,⟨(R (R Z969 u81 81) u91 91),Z2344,(R u128 Z3315 128),Z4011⟩,⟨(R Z1473 u25 25),Z2606,Z3615,Z4094⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1831,Z2797,Z3830⟩,⟨(R u7 Z714 7),(R u74 Z2156 74),(R u57 Z3110 57),Z3938⟩,⟨(R u30 Z1094 30),Z2378,Z3352,(R Z4044 u91 91)⟩,⟨Z1555,Z2652,Z3656,Z4111⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1890 101),Z2833,Z3875⟩,⟨Z770,Z2252,Z3231,Z3956⟩,⟨(R u71 Z1174 71),Z2432,Z3439,(R Z4060 u93 93)⟩,⟨(R (R Z1600 u91 91) u93 93),(R u84 Z2682 84),Z3712,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4147,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1724,(R u101 Z2742 101),Z3761⟩,⟨Z499,(R u101 (R u71 Z1988 71) 101),(R u128 Z2896 128),(R Z3907 u93 93)⟩,⟨(R u1 Z827 1),Z2299,(R u128 Z3303 128),Z3978⟩,⟨Z1358,(R Z2565 u58 58),Z3574,Z4080⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4164,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1773,Z2777,Z3801⟩,⟨Z605,(R u57 Z2067 57),(R u57 Z3013 57),Z3926⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z2348,Z3321,Z4015⟩,⟨(R u30 Z1508 30),Z2618,Z3619,Z4099⟩⟩,⟨⟨(R u71 Z327 71),(R Z1844 u44 44),Z2806,Z3854⟩,⟨(R u7 Z725 7),Z2188,(R u57 Z3117 57),(R Z3944 u93 93)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2383,Z3384,(R Z4048 u91 91)⟩,⟨Z1560,Z2659,Z3665,Z4115⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1896 101),Z2858,Z3879⟩,⟨Z775,Z2257,(R Z3235 u64 64),Z3961⟩,⟨Z1191,Z2444,Z3469,(R Z4064 u93 93)⟩,⟨(R u30 Z1608 30),Z2687,Z3719,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1631 u64 64),(R u84 Z2693 84),Z3742⟩,⟨(R u90 (R u74 Z478 74) 90),(R u37 Z1906 37),Z2866,Z3884⟩,⟨Z780,Z2263,(R u128 Z3292 128),Z3967⟩,⟨(R Z1203 u20 20),(R (R Z2460 u44 44) u64 64),Z3498,Z4069⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4152,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1734,Z2758,Z3776⟩,⟨Z515,Z2022,(R u57 Z2923 57),Z3913⟩,⟨Z917,Z2333,(R u128 Z3308 128),Z4003⟩,⟨Z1366,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3589,Z4087⟩⟩,⟨⟨Z290,Z1813,Z2786,Z3823⟩,⟨Z652,Z2086,(R (R Z3074 u58 58) u64 64),Z3931⟩,⟨Z1030,Z2367,Z3328,(R Z4037 u91 91)⟩,⟨(R u30 Z1516 30),(R (R Z2644 u113 113) u123 123),Z3642,Z4104⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1869,Z2813,Z3862⟩,⟨(R u71 Z751 71),(R (R Z2217 u105 105) u123 123),(R u30 Z3178 30),Z3949⟩,⟨(R u7 Z1146 7),Z2392,Z3401,(R Z4053 u93 93)⟩,⟨Z1568,Z2675,Z3690,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2706 37),Z3753⟩,⟨(R u90 (R u74 Z483 74) 90),(R u37 Z1913 37),Z2878,Z3896⟩,⟨Z798,Z2267,(R u128 Z3296 128),Z3971⟩,⟨(R u84 Z1219 84),(R u57 Z2497 57),Z3506,Z4073⟩⟩,⟨⟨⟨Z156,Z4156,Z156,Z156⟩,Z1752,Z2766,Z3783⟩,⟨Z552,Z2029,(R u57 Z3000 57),Z3919⟩,⟨(R Z938 u20 20),Z2341,(R u128 Z3312 128),Z4007⟩,⟨Z1404,Z2597,Z3610,Z4091⟩⟩,⟨⟨(R u7 Z314 7),Z1819,Z2794,Z3827⟩,⟨Z705,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u128 Z3095 128),Z3935⟩,⟨Z1076,Z2375,Z3339,(R Z4041 u91 91)⟩,⟨(R u30 (R Z1525 u26 26) 30),Z2648,Z3651,Z4108⟩⟩,⟨⟨(R u7 Z340 7),(R u37 Z1880 37),Z2824,Z3868⟩,⟨Z764,(R (R Z2222 u105 105) u123 123),Z3211,Z3953⟩,⟨(R u71 Z1167 71),Z2408,Z3433,(R Z4057 u93 93)⟩,⟨Z1577,Z2679,Z3707,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4144,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u101 (R u65 Z1698 65) 101),Z2722,Z3758⟩,⟨Z493,(R u37 (R u7 Z1971 7) 37),(R Z2884 u64 64),Z3902⟩,⟨Z806,Z2275,(R u128 Z3300 128),Z3975⟩,⟨(R u84 Z1226 84),Z2560,Z3550,Z4077⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4161,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1760,Z2770,Z3791⟩,⟨(R Z571 u44 44),Z2054,(R u57 Z3010 57),Z3923⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),Z2345,Z3317,Z4012⟩,⟨(R u30 Z1502 30),Z2613,Z3616,Z4096⟩⟩,⟨⟨(R u71 Z319 71),(R Z1839 u44 44),Z2798,Z3832⟩,⟨(R u7 Z716 7),(R (R Z2164 u105 105) u122 122),(R u57 Z3111 57),Z3939⟩,⟨Z1099,Z2379,Z3353,(R Z4045 u91 91)⟩,⟨Z1557,Z2653,Z3658,Z4112⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1891 101),Z2837,Z3876⟩,⟨Z771,Z2254,(R Z3232 u64 64),Z3957⟩,⟨Z1182,Z2435,Z3443,(R Z4061 u93 93)⟩,⟨(R (R Z1605 u91 91) u93 93),(R u84 Z2683 84),Z3715,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4148,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1726,Z2753,Z3762⟩,⟨Z500,(R u101 (R u71 Z1997 71) 101),Z2908,(R Z3908 u93 93)⟩,⟨(R Z833 u25 25),(R (R Z2325 u105 105) u125 125),(R u128 Z3304 128),Z3979⟩,⟨(R Z1362 u25 25),(R Z2566 u58 58),Z3575,Z4083⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4165,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1787,Z2780,Z3803⟩,⟨Z609,(R u57 Z2070 57),(R u57 Z3014 57),Z3927⟩,⟨(R (R u84 Z1021 84) u92 92),Z2353,Z3322,Z4016⟩,⟨(R u30 Z1509 30),Z2619,Z3620,Z4100⟩⟩,⟨⟨(R u71 Z328 71),Z1852,Z2807,Z3858⟩,⟨Z728,(R Z2191 u44 44),(R u57 Z3118 57),Z3945⟩,⟨(R u7 Z1135 7),Z2385,Z3385,(R Z4049 u91 91)⟩,⟨Z1562,Z2661,Z3666,Z4116⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z1898 101),Z2859,Z3880⟩,⟨Z776,Z2258,(R Z3236 u64 64),(R Z3963 u91 91)⟩,⟨Z1196,Z2450,Z3472,Z4065⟩,⟨(R u30 Z1609 30),(R u84 Z2688 84),Z3722,Z4132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487445 ok2487445)
