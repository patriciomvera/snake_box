import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (lf 18143888220177) (lf 12953559221) (lf 1013431976446263456)) (node (node (lf 110512261243017) (lf 12080021511) (lf 110512261243017) (lf 110512261243017)) (lf 92370051022980) (lf 1614019) (lf 1958065)) (node (node (lf 46730922074117) (lf 11274838056) (lf 46730922074117) (lf 46730922074117)) (lf 33538393350181) (lf 1827023) (lf 3162371)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 136903761928345) (lf 3309867))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (lf 106113677893785) (lf 69823216705567) (lf 61029942616103)) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (lf 127004935774371) (lf 116561454579844) (lf 679987)) (node (node (lf 99516071190661) (lf 1597484) (lf 99516071190661) (lf 99516071190661)) (lf 11879702695) (lf 1745107) (lf 3547567)) (node (node (lf 981886983952629915) (lf 819267) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3359083) (lf 13221666949) (lf 13221666949)) (lf 2886000675) (lf 140200551866543) (lf 1071983720075411622)) (node (node (lf 3288604689) (lf 13087473688) (lf 3288604689) (lf 3288604689)) (lf 57727649128457) (lf 12101532530700077006856) (lf 16712007896)) (node (node (lf 10256524826167014998022) (lf 13893009460) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35737416605713) (lf 972894631594852500) (lf 3211543)) (node (node (lf 103914654638229) (lf 14228774996) (lf 103914654638229) (lf 103914654638229)) (lf 34638576050203) (lf 15101304989) (lf 3375425))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 40133852209157) (lf 40133852209157)) (lf 29139809902627) (lf 11806492703664705601568) (lf 136904835670185)) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (lf 1044931881915941000) (lf 12175328519692063703106) (lf 16779018428)) (node (node (lf 1261021641035644936) (lf 126456051843126) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959873587) (lf 14564368537) (lf 3490077)) (node (node (lf 10805829787) (lf 126458870415456) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 9371954918371161129118) (lf 3457353)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490133) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53330676293661) (lf 1564735) (lf 7181475939)) (node (node (lf 1155085) (lf 12483354682) (lf 1155085) (lf 1155085)) (lf 30239321546787) (lf 1613893) (lf 1908913)) (node (node (lf 46732801187861) (lf 13892911144) (lf 46732801187861) (lf 46732801187861)) (lf 11068316684945203691532) (lf 53331750395921) (lf 3260675)) (node (node (lf 10404224882845128286226) (lf 116561118134336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464594523139899412) (lf 6241869851) (lf 3457325))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (lf 106113677861009) (lf 106115691405495) (lf 108203214755541699262988326)) (node (node (lf 1302663) (lf 15436144742) (lf 1302663) (lf 1302663)) (lf 100617059360931) (lf 15503794375) (lf 2056371)) (node (node (lf 117108525670533) (lf 14227767340) (lf 117108525670533) (lf 117108525670533)) (lf 12819226795) (lf 1728659) (lf 3178765)) (node (node (lf 18143888236557) (lf 2031683) (lf 18143888236557) (lf 18143888236557)) (lf 11437512784544503480342) (lf 51133398294557) (lf 3522871))) (node (node (node (lf 188423) (lf 3244399) (lf 188423) (lf 188423)) (lf 11208532131) (lf 7084410014100092207262) (lf 57731273269289)) (node (node (lf 11879456909) (lf 116558433779736) (lf 11879456909) (lf 11879456909)) (lf 10920940888539839889416) (lf 119311039013063) (lf 8523833403)) (node (node (lf 10268893331) (lf 126455917625396) (lf 10268893331) (lf 10268893331)) (lf 11879702697) (lf 14967054535) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 1695844) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 94905178124558541550600218) (lf 69825498701915) (lf 3506497))) (node (node (node (lf 40134926016521) (lf 3408255) (lf 40134926016521) (lf 40134926016521)) (lf 29140078370853) (lf 106115691421873) (lf 1957999)) (node (node (lf 10403111059) (lf 13892812828) (lf 10403111059) (lf 10403111059)) (lf 32438613270563) (lf 5436448837) (lf 69826975096895)) (node (node (lf 119307280507029) (lf 12482797626) (lf 119307280507029) (lf 119307280507029)) (lf 3959840787) (lf 16711885001) (lf 3424547)) (node (node (lf 10671579287) (lf 2031716) (lf 10671579287) (lf 10671579287)) (lf 33539064438813) (lf 53332689952801) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1597573) (lf 1597573)) (lf 53330676293649) (lf 35738356211743) (lf 126459072495778)) (node (node (lf 42334217805837) (lf 1597575) (lf 42334217805837) (lf 42334217805837)) (lf 56628540153895) (lf 46734143692805) (lf 974947)) (node (node (lf 99516071190675) (lf 126455112319016) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 123709085524113) (lf 3350935)) (node (node (lf 102815008792731) (lf 16644571200) (lf 102815008792731) (lf 102815008792731)) (lf 103366241173668) (lf 104576584825608357357961242) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3506533) (lf 9463472261) (lf 9463472261)) (lf 8264866511433774596240) (lf 106115691372719) (lf 128108608413863)) (node (node (lf 1695919) (lf 85772107743256) (lf 1695919) (lf 1695919)) (lf 8486285992611741450374) (lf 57729796874311) (lf 137454121795762)) (node (node (lf 7822122132367603810436) (lf 2031660) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 51132995510293) (lf 3244303)) (node (node (lf 18143888187405) (lf 13893173320) (lf 18143888187405) (lf 18143888187405)) (lf 105015642742935) (lf 51132995575837) (lf 3473723))) (node (node (node (lf 1237127) (lf 3342703) (lf 1237127) (lf 1237127)) (lf 11476983971) (lf 1581121) (lf 15638257865)) (node (node (lf 11879587985) (lf 16644243480) (lf 11879587985) (lf 11879587985)) (lf 128104447402149) (lf 8560262138234951729288) (lf 2056411)) (node (node (lf 100615985488019) (lf 105565330604086) (lf 100615985488019) (lf 100615985488019)) (lf 11879653521) (lf 122060287918278) (lf 3490073)) (node (node (lf 2214846487) (lf 2031823) (lf 2214846487) (lf 2214846487)) (lf 7010609527555859234970) (lf 15101321435) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 10200743943) (lf 84122371432581) (lf 84122371432581)) (lf 55528894308389) (lf 869299194305052832) (lf 13503516619794991923246)) (node (node (lf 46730922074131) (lf 126454307012636) (lf 46730922074131) (lf 46730922074131)) (lf 58827831861283) (lf 5167947789) (lf 115457138711701987074490430)) (node (node (lf 119307817394325) (lf 13893058618) (lf 119307817394325) (lf 119307817394325)) (lf 12148170899) (lf 136904298930389) (lf 3309863)) (node (node (lf 14966579351) (lf 17047683198) (lf 14966579351) (lf 14966579351)) (lf 33538661785629) (lf 12986944728738600452128) (lf 3457357)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 106113677910169) (lf 34638576148527) (lf 13134550210374361710628)) (node (node (lf 10470137988) (lf 1695879) (lf 10470137988) (lf 10470137988)) (lf 88859811084653856798556166) (lf 55531042021381) (lf 1007699)) (node (node (lf 117110136283283) (lf 12214255660) (lf 117110136283283) (lf 117110136283283)) (lf 7449468967) (lf 1728595) (lf 3457285)) (node (node (lf 120407194820755) (lf 14227767363) (lf 120407194820755) (lf 120407194820755)) (lf 103366241058964) (lf 14832853147) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3424615) (lf 10000375941) (lf 10000375941)) (lf 8265006124671490523280) (lf 140200686117023) (lf 1071984270166999238)) (node (node (lf 5435957261) (lf 100065759117336) (lf 5435957261) (lf 5435957261)) (lf 57727112241189) (lf 12101532530700077023300) (lf 16712007896)) (node (node (lf 17044108140563) (lf 105565196386356) (lf 17044108140563) (lf 17044108140563)) (lf 35737416622125) (lf 12544200348022960848916) (lf 3457297)) (node (node (lf 85837127663781805736230924) (lf 126457259802696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 100617260679318) (lf 123709890977949) (lf 3277117))) (node (node (node (lf 13745036271621) (lf 3539315) (lf 13745036271621) (lf 13745036271621)) (lf 15235113123) (lf 70922862583857) (lf 128108608430249)) (node (node (lf 1204243) (lf 98966515908636) (lf 1204243) (lf 1204243)) (lf 1044931881915957412) (lf 630851) (lf 16846119099)) (node (node (lf 1253401) (lf 13893025846) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 122059885166742) (lf 3277083)) (node (node (lf 4228112411) (lf 126458065109076) (lf 4228112411) (lf 4228112411)) (lf 9224218816401005428890) (lf 140202833862815) (lf 3342663))) (node (node (node (lf 110511187370117) (lf 11274616839) (lf 110511187370117) (lf 110511187370117)) (lf 55528894275589) (lf 565315) (lf 140203773452463)) (node (node (lf 15944596496389) (lf 98967321215016) (lf 15944596496389) (lf 15944596496389)) (lf 12483674283) (lf 778319) (lf 140204511707326)) (node (node (lf 972865490711134356) (lf 126456320278586) (lf 972865490711134356) (lf 972865490711134356)) (lf 12550824099) (lf 136903762026649) (lf 3424553)) (node (lf 35736342749213) (lf 12953559227) (lf 123710025113761) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (lf 35736342732825) (lf 12953559197) (lf 1013430876934635680)) (node (node (lf 7379382255801213173892) (lf 12080701492) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 98967120789636) (lf 1630403) (lf 16040927441)) (node (node (lf 46732801155093) (lf 13087604776) (lf 46732801155093) (lf 46732801155093)) (lf 26941055082509) (lf 1958095) (lf 3195139)) (node (node (lf 32437673631771) (lf 109964048269376) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136125476) (lf 9150593986187708924056) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (lf 123705863938201) (lf 69823216672815) (lf 61029808136231)) (node (node (lf 1302673) (lf 819207) (lf 1302673) (lf 1302673)) (lf 100617059377319) (lf 1630279) (lf 13651140118577370775602)) (node (node (lf 117108257235077) (lf 13422362668) (lf 117108257235077) (lf 117108257235077)) (lf 12819243183) (lf 14698586323) (lf 3178761)) (node (node (lf 981886983952621714) (lf 1597540) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512784544503578662) (lf 1810525) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3539307) (lf 13221798021) (lf 13221798021)) (lf 6644097059) (lf 140200551866527) (lf 1908841)) (node (node (lf 5436219409) (lf 109961363914776) (lf 5436219409) (lf 5436219409)) (lf 10920688686960707141640) (lf 114912455614661) (lf 2056315)) (node (node (lf 10256632915856606773254) (lf 116560312827956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 35737416572945) (lf 990909030104334484) (lf 3227927)) (node (node (lf 6936696433977169445004) (lf 15033172047) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 94902964506261946789871642) (lf 14832803997) (lf 3408193))) (node (node (node (lf 40134925950981) (lf 3416479) (lf 40134925950981) (lf 40134925950981)) (lf 55528088969251) (lf 96718788228421268288176160) (lf 7449960547)) (node (node (lf 10403094675) (lf 13087506460) (lf 10403094675) (lf 10403094675)) (lf 1400875) (lf 1794255) (lf 2089087)) (node (node (lf 1261025489527685128) (lf 16644489270) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3691405347) (lf 15101272265) (lf 3522845)) (node (node (lf 10805829783) (lf 16644833376) (lf 10805829783) (lf 10805829783)) (lf 35738222026781) (lf 1843297) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (lf 35736342700049) (lf 35738356244535) (lf 6778806307)) (node (node (lf 24740152582149) (lf 12885426183) (lf 24740152582149) (lf 24740152582149)) (lf 56627600613411) (lf 46734412161093) (lf 1712305)) (node (node (lf 46732801122309) (lf 116559507521576) (lf 46732801122309) (lf 46732801122309)) (lf 11068316686594672459788) (lf 53331750363153) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 123158187999296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136010772) (lf 6376087579) (lf 3522861))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (lf 123705863905425) (lf 106115691405487) (lf 108203214782563297027211302)) (node (node (lf 1433735) (lf 2031623) (lf 1433735) (lf 1433735)) (lf 127005875298467) (lf 8486430125394151096454) (lf 1859795)) (node (node (lf 117110136348821) (lf 15033172012) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 1744981) (lf 3195149)) (node (node (lf 51129505521691) (lf 2031811) (lf 51129505521691) (lf 51129505521691)) (lf 93696104730988573316399126) (lf 53332555767885) (lf 3359035))) (node (node (node (lf 319495) (lf 3260783) (lf 319495) (lf 319495)) (lf 11476967587) (lf 9371810785588751483038) (lf 57731139051561)) (node (node (lf 10805715081) (lf 123155503644696) (lf 10805715081) (lf 10805715081)) (lf 10920940892388331929608) (lf 119310502125705) (lf 8255266875)) (node (node (lf 100615985504407) (lf 16644472884) (lf 100615985504407) (lf 100615985504407)) (lf 12953460911) (lf 14967054487) (lf 3408153)) (node (node (lf 8117414157133615890572) (lf 15435874383) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 94905178115550791936065562) (lf 69825498701855) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (lf 24741763391493) (lf 106115691421857) (lf 69826438324327)) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 58827831877675) (lf 6241787981) (lf 115457138711704186634747966)) (node (node (lf 88520954929289) (lf 13087752250) (lf 88520954929289) (lf 88520954929289)) (lf 12282405043) (lf 14564270233) (lf 3522851)) (node (node (lf 12819095707) (lf 17046683748) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 70925010329633) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (lf 88521357631641) (lf 69823350956087) (lf 57731139264581)) (node (node (lf 9887797112474236461060) (lf 13422362631) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 30239724199971) (lf 55530236715013) (lf 974931)) (node (node (lf 117108257235091) (lf 16644374568) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 14027399313) (lf 3391749)) (node (node (lf 120407194837147) (lf 139650862661696) (lf 120407194837147) (lf 120407194837147)) (lf 103366241173652) (lf 14967087323) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3539301) (lf 10000343173) (lf 10000343173)) (lf 8265006124671624773784) (lf 106115691372703) (lf 131407143526599)) (node (node (lf 927837191354318982) (lf 92369177608216) (lf 927837191354318982) (lf 927837191354318982)) (lf 8486322024707362447494) (lf 57729259986953) (lf 8523800679)) (node (node (lf 7822230218758660702340) (lf 17046683692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8781505959783715651750) (lf 1531274456545771588) (lf 3260687)) (node (node (lf 85835946946058649289785356) (lf 116561655005256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 855784546461073558) (lf 12839366271999406604316) (lf 3506491))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (lf 12013854883) (lf 35738356260913) (lf 15638257833)) (node (node (lf 14027071633) (lf 139648178307096) (lf 14027071633) (lf 14027071633)) (lf 97318121824393) (lf 8560262142083443769480) (lf 2056379)) (node (node (lf 12282159251) (lf 12214362166) (lf 12282159251) (lf 12282159251)) (lf 12953460881) (lf 122060287918230) (lf 3522841)) (node (node (lf 4228128799) (lf 17047347326) (lf 4228128799) (lf 4228128799)) (lf 9224227824150620029098) (lf 140202833862875) (lf 3211591))) (node (node (node (lf 92918464454789) (lf 10201653272) (lf 92918464454789) (lf 92918464454789)) (lf 55528088969221) (lf 106115624206496) (lf 17114718439)) (node (node (lf 29139004465171) (lf 16644276252) (lf 29139004465171) (lf 29139004465171)) (lf 10994736874783114616866) (lf 12249052440094493409292) (lf 115457101795695841518534718)) (node (node (lf 119307280490633) (lf 116560715481146) (lf 119307280490633) (lf 119307280490633)) (lf 12550856883) (lf 123709622493337) (lf 3326247)) (node (lf 14966841503) (lf 11658617006051033448476) (lf 12987084341976450695200) (lf 3178833)))) (node (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (lf 123705863954585) (lf 34638576148511) (lf 1603336999258325028)) (node (node (lf 139271) (lf 14227767303) (lf 139271) (lf 139271)) (lf 88859811120685952352403462) (lf 97926681079912863791333380) (lf 1007667)) (node (node (lf 86321931657349) (lf 12482723884) (lf 86321931657349) (lf 86321931657349)) (lf 7449600047) (lf 6107603027) (lf 3482023)) (node (node (lf 120409073868947) (lf 14228676692) (lf 120409073868947) (lf 120409073868947)) (lf 1499191) (lf 14967070931) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (lf 1335331) (lf 105015911309487) (lf 1071984270166999206)) (node (node (lf 2214731785) (lf 102264782405656) (lf 2214731785) (lf 2214731785)) (lf 26940786663433) (lf 12101424440460528091144) (lf 2040040)) (node (node (lf 30238247673875) (lf 13087703092) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 1531274456545656852) (lf 3490065)) (node (node (lf 103914654638235) (lf 16644636744) (lf 103914654638235) (lf 103914654638235)) (lf 104465886920854) (lf 14832853205) (lf 3326269))) (node (node (node (lf 22541129293829) (lf 3252619) (lf 22541129293829) (lf 22541129293829)) (lf 8338730055520019054755) (lf 70922862469153) (lf 16712016073)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (lf 8560081976655523119240) (lf 876621) (lf 2056413)) (node (node (lf 13745439023113) (lf 116560447045686) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 15101272277) (lf 3326235)) (node (node (lf 4228112407) (lf 16644735060) (lf 4228112407) (lf 4228112407)) (lf 9224227823600260169882) (lf 17114587355) (lf 3375433))) (node (node (node (lf 92919001391241) (lf 11275395112) (lf 92919001391241) (lf 92919001391241)) (lf 99517145063587) (lf 581699) (lf 1144045712428351662)) (node (node (lf 29139004497941) (lf 100066832859176) (lf 29139004497941) (lf 29139004497941)) (lf 12483649698) (lf 909391) (lf 140204511576254)) (node (node (lf 972861642219094152) (lf 16644522042) (lf 972861642219094152) (lf 972861642219094152)) (lf 12550824083) (lf 136904298930377) (lf 3457321)) (node (lf 35736342749209) (lf 12685107381) (lf 1013431976714764496) (lf 3342673))))) (node (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (lf 53328528777241) (lf 12685058205) (lf 1859683)) (node (node (lf 7379454313395251101828) (lf 12214919222) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 98967322140804) (lf 1728707) (lf 16040927409)) (node (node (lf 29139004465157) (lf 109962437656616) (lf 29139004465157) (lf 29139004465157)) (lf 11068316686594672508964) (lf 1712209) (lf 3227907)) (node (node (lf 32437539397651) (lf 12885549120) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136125460) (lf 1794139) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (lf 106113677893777) (lf 69823216672799) (lf 108203214782563847118798918)) (node (node (lf 1433745) (lf 1106020) (lf 1433745) (lf 1433745)) (lf 127005338443943) (lf 12027628456416746422278) (lf 2056419)) (node (node (lf 117110136316053) (lf 647212) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 14295916691) (lf 3227913)) (node (node (lf 1286173) (lf 15435874371) (lf 1286173) (lf 1286173)) (lf 11437512784544503578646) (lf 53332555817045) (lf 3473719))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (lf 6644129827) (lf 140200551833775) (lf 57731273498697)) (node (node (lf 82209907429036952849055752) (lf 10201194520) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10920940892388331929636) (lf 119310502125765) (lf 8523833451)) (node (node (lf 87421443301523) (lf 123157382692916) (lf 87421443301523) (lf 87421443301523)) (lf 11215841098488869093392) (lf 990910679573102740) (lf 3277079)) (node (node (lf 8117414157133615939732) (lf 15034081376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665770) (lf 1008927827197329564) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (lf 55528357404707) (lf 11806492703664705503264) (lf 7449960491)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (lf 32438747504683) (lf 1794243) (lf 70927023792191)) (node (node (lf 1261025489527668744) (lf 139650191573046) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3691405331) (lf 16711950553) (lf 3359011)) (node (node (lf 12819112095) (lf 139653010145376) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 53332690051153) (lf 3539273)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (lf 53328528744465) (lf 69823350956091) (lf 6913024035)) (node (node (lf 24740957921293) (lf 12886007872) (lf 24740957921293) (lf 24740957921293)) (lf 30239724216359) (lf 55530505183301) (lf 130857454665904)) (node (node (lf 83417800140907063963435012) (lf 123156577386536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719403) (lf 12396576851988690042896) (lf 3293443)) (node (node (lf 10404369013426501148690) (lf 12885721152) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996995733) (lf 6107586587) (lf 3359023))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (lf 123708011454617) (lf 106115691405471) (lf 128108608643271)) (node (node (lf 1433759) (lf 2031751) (lf 1433759) (lf 1433759)) (lf 127005875364007) (lf 1646665) (lf 1859763)) (node (node (lf 117110136283269) (lf 819244) (lf 117110136283269) (lf 117110136283269)) (lf 12819226791) (lf 51132995624981) (lf 3162383)) (node (node (lf 15944730714125) (lf 17047249022) (lf 15944730714125) (lf 15944730714125)) (lf 105015642841255) (lf 53332555767837) (lf 3391803))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (lf 12013838499) (lf 9371810785588483047582) (lf 1621353597059760200)) (node (node (lf 11879456905) (lf 10201366552) (lf 11879456905) (lf 11879456905)) (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 8255135803)) (node (node (lf 10671562903) (lf 139650057355316) (lf 10671562903) (lf 10671562903)) (lf 106114751733905) (lf 14564253847) (lf 3424537)) (node (node (lf 1302559) (lf 15436734566) (lf 1302559) (lf 1302559)) (lf 94905178124557991190806554) (lf 12913153249393756454942) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 55528357437477) (lf 106115624304816) (lf 69826438324271)) (node (node (lf 1220629) (lf 123155772080156) (lf 1220629) (lf 1220629)) (lf 32438747488291) (lf 5436448781) (lf 115457138711704186634616894)) (node (node (lf 119307817394327) (lf 109963645616186) (lf 119307817394327) (lf 119307817394327)) (lf 12550840499) (lf 16711884953) (lf 3211559)) (node (node (lf 14966579355) (lf 16644882534) (lf 14966579355) (lf 14966579355)) (lf 35738221977629) (lf 70925010313249) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3244383) (lf 1335431) (lf 1335431)) (lf 106113677910173) (lf 69823350956079) (lf 1603338648727339076)) (node (node (lf 9887797121270329483268) (lf 13422878792) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540137507) (lf 55531042086981) (lf 974899)) (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (lf 7449468971) (lf 15101206673) (lf 3424517)) (node (node (lf 102814874558611) (lf 13422362691) (lf 102814874558611) (lf 102814874558611)) (lf 99517749035156) (lf 14832853203) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (lf 8265006124671624773776) (lf 140200686117047) (lf 127008828350631)) (node (node (lf 1187857) (lf 10200907800) (lf 1187857) (lf 1187857)) (lf 8486322024707295297670) (lf 57729796874309) (lf 8523800631)) (node (node (lf 7822230220957683957892) (lf 100067638165556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450033) (lf 1531274456545771540) (lf 3293455)) (node (node (lf 85837127663781805736280084) (lf 123158724870216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 104465887019174) (lf 12839352759550854397980) (lf 3522875))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (lf 15235080355) (lf 70922862583869) (lf 136904835915977)) (node (node (lf 14027202705) (lf 92369446043676) (lf 14027202705) (lf 14027202705)) (lf 97318121808009) (lf 8560262142083443753096) (lf 17114816731)) (node (node (lf 12282224791) (lf 13087719478) (lf 12282224791) (lf 12282224791)) (lf 864788446912512144) (lf 118761350283414) (lf 3195163)) (node (node (lf 6375612447) (lf 123159530176596) (lf 6375612447) (lf 6375612447)) (lf 9224227824150620029082) (lf 17114603743) (lf 3227975))) (node (node (node (lf 110510650499205) (lf 10469212167) (lf 110510650499205) (lf 110510650499205)) (lf 55528894341157) (lf 106115489988768) (lf 16040911023)) (node (node (lf 46731190509587) (lf 139648446742556) (lf 46731190509587) (lf 46731190509587)) (lf 10994736881380318609451) (lf 663631) (lf 140203773386943)) (node (node (lf 720660063086346376) (lf 123157785346106) (lf 720660063086346376) (lf 720660063086346376)) (lf 12282388643) (lf 136903762026697) (lf 3375401)) (node (lf 1318945) (lf 106115557187765) (lf 12987084341976450596896) (lf 3211601)))) (node (node (node (node (lf 873787397950718084) (lf 3375457) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454623) (lf 69823216705591) (lf 1603338648727093284)) (node (node (lf 253969) (lf 14228185172) (lf 253969) (lf 253969)) (lf 96218610196643) (lf 117111478853765) (lf 811091)) (node (node (lf 99516339658901) (lf 12885426220) (lf 99516339658901) (lf 99516339658901)) (lf 91277957943850287122169894) (lf 5704933395) (lf 3514795)) (node (node (lf 837756402579759250) (lf 15033172035) (lf 837756402579759250) (lf 837756402579759250)) (lf 30239992635415) (lf 16846151899) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (lf 2617548835) (lf 105015911309471) (lf 1044962122311188646)) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (lf 57727649128487) (lf 12101532526851584983048) (lf 2040024)) (node (node (lf 30238650343447) (lf 109963242962996) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 990910679573217476) (lf 3490067)) (node (node (lf 121506572230805) (lf 139651399532616) (lf 121506572230805) (lf 121506572230805)) (lf 855784546461073558) (lf 14832853149) (lf 3277119))) (node (node (node (lf 40133315338245) (lf 3449251) (lf 40133315338245) (lf 40133315338245)) (lf 1351717) (lf 11806208975238779502624) (lf 16712016041)) (node (node (lf 5570224147) (lf 102265050841116) (lf 5570224147) (lf 5570224147)) (lf 1044928033423917192) (lf 876611) (lf 2056381)) (node (node (lf 10330320810210796666888) (lf 123157516910646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187619) (lf 14564368585) (lf 3391773)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 14967070879) (lf 3408201))) (node (node (node (lf 110511187435657) (lf 360455) (lf 110511187435657) (lf 110511187435657)) (lf 99517145063557) (lf 680003) (lf 1958121)) (node (node (lf 46731190542357) (lf 102265856147496) (lf 46731190542357) (lf 46731190542357)) (lf 33538393350187) (lf 1712335) (lf 140203706269886)) (node (node (lf 972865490711134344) (lf 139650460008506) (lf 972865490711134344) (lf 972865490711134344)) (lf 6863008549520194945170) (lf 123709622395033) (lf 3522857)) (node (lf 53328528793625) (lf 12685107357) (lf 1013431976714764448) (lf 3227987))))) (node (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (lf 35736342732817) (lf 864795044787683484) (lf 6913040483)) (node (node (lf 7379454317793297612932) (lf 12482723847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1368103) (lf 1859779) (lf 1908945)) (node (node (lf 46731190509573) (lf 11274936360) (lf 46731190509573) (lf 46731190509573)) (lf 11068316686594672508940) (lf 53331750395977) (lf 3252619)) (node (node (lf 50031738724379) (lf 13893107776) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 6376104027) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (lf 123705863938193) (lf 96114251522628260181950494) (lf 108203214782563847118798886)) (node (node (lf 1695889) (lf 15435874311) (lf 1695889) (lf 1695889)) (lf 127005875314855) (lf 12027736546106338197510) (lf 2056403)) (node (node (lf 99516339626117) (lf 1695788) (lf 99516339626117) (lf 99516339626117)) (lf 11745452199) (lf 1794259) (lf 3326217)) (node (node (lf 18143888236565) (lf 15436636262) (lf 18143888236565) (lf 18143888236565)) (lf 11437512780695877238806) (lf 53332555816989) (lf 3506487))) (node (node (node (lf 73735) (lf 3211631) (lf 73735) (lf 73735)) (lf 87650737709102135901454371) (lf 140200551833759) (lf 57731273498665)) (node (node (lf 10805715085) (lf 13892780056) (lf 10805715085) (lf 10805715085)) (lf 89464347790445215167578120) (lf 110514274869385) (lf 8523833435)) (node (node (lf 100615582834835) (lf 12080414772) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783081) (lf 14564352151) (lf 3326231)) (node (node (lf 8117414157133615939724) (lf 819279) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 94905178124558541550665754) (lf 1826911) (lf 3473729))) (node (node (node (lf 40133852274697) (lf 3383707) (lf 40133852274697) (lf 40133852274697)) (lf 55528894275619) (lf 11806492703664571285536) (lf 13355992209000575549482)) (node (node (lf 14161191059) (lf 10469629980) (lf 14161191059) (lf 14161191059)) (lf 58827026571307) (lf 14631420098) (lf 69827243663455)) (node (node (lf 88520954929301) (lf 105565599039546) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 15101272217) (lf 3391779)) (node (node (lf 14966595743) (lf 15435874404) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 53332690051105) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (lf 53330676293657) (lf 35738356211759) (lf 15504007331)) (node (node (lf 24740957888517) (lf 1105987) (lf 24740957888517) (lf 24740957888517)) (lf 56628003282983) (lf 55531042054213) (lf 1007735)) (node (node (lf 86321931657363) (lf 11275108392) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 15101206729) (lf 3326211)) (node (node (lf 87421711769747) (lf 126456722931776) (lf 87421711769747) (lf 87421711769747)) (lf 103915996881045) (lf 8255135771) (lf 3408175))) (node (node (node (lf 78582687194285503361908741) (lf 3457381) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123708011454609) (lf 140200686117051) (lf 128108608643239)) (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (lf 6715398561535624495238) (lf 40136939708425) (lf 1728691)) (node (node (lf 6641530511650192507012) (lf 15435874348) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 46734814781461) (lf 3211535)) (node (node (lf 51129237069845) (lf 13422420040) (lf 51129237069845) (lf 51129237069845)) (lf 100617327796375) (lf 53332555702301) (lf 3440955))) (node (node (node (lf 1122439) (lf 3309935) (lf 1122439) (lf 1122439)) (lf 15235063971) (lf 9371806279240076607646) (lf 16712016103)) (node (node (lf 14026940553) (lf 126454038577176) (lf 14026940553) (lf 14026940553)) (lf 92919941079177) (lf 8560226109437932765320) (lf 2089211)) (node (node (lf 12282175639) (lf 102266795671606) (lf 12282175639) (lf 12282175639)) (lf 12953460905) (lf 14966907031) (lf 3473689)) (node (node (lf 2214846491) (lf 2031695) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 12913288357382577569822) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 29139809902597) (lf 106115624304800) (lf 69826438291503)) (node (node (lf 29138736029715) (lf 10469802012) (lf 29138736029715) (lf 29138736029715)) (lf 58827831894059) (lf 6241755205) (lf 115457138711704186097745982)) (node (node (lf 88520954912905) (lf 12482895930) (lf 88520954912905) (lf 88520954912905)) (lf 12148170915) (lf 123709622493385) (lf 3227943)) (node (node (lf 12819095703) (lf 139653412798566) (lf 12819095703) (lf 12819095703)) (lf 35738221912093) (lf 12987084341976450695248) (lf 3440973)))) (node (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (lf 123705863954589) (lf 69823350956063) (lf 1603338648727339044)) (node (node (lf 9664831620) (lf 1105999) (lf 9664831620) (lf 9664831620)) (lf 56628540203047) (lf 46734412128261) (lf 1007715)) (node (node (lf 117108525670547) (lf 12080021548) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 1008921229322158224) (lf 3449251)) (node (node (lf 120409073885339) (lf 13423370312) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 16846135515) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3408231) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624741008) (lf 140200686117039) (lf 131407143297191)) (node (node (lf 1140957193) (lf 98966247473176) (lf 1140957193) (lf 1140957193)) (lf 1384489) (lf 44535120437257) (lf 7986798647)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (lf 26941189365801) (lf 1531270608053633044) (lf 3326223)) (node (node (lf 85837127663780156267462668) (lf 13422592072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 104465887019158) (lf 15101305051) (lf 3195197))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (lf 12013887651) (lf 35738356162593) (lf 136904835915945)) (node (node (lf 7674638256168252833928) (lf 10469343260) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 792726454291169416) (lf 647245) (lf 17114816699)) (node (node (lf 6715326495144419672198) (lf 109963377180726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466419) (lf 122060287819926) (lf 3244315)) (node (node (lf 2080595991) (lf 14227898452) (lf 2080595991) (lf 2080595991)) (lf 9224227824150619963546) (lf 15101321375) (lf 3260743))) (node (node (node (lf 92919001325701) (lf 10470088732) (lf 92919001325701) (lf 92919001325701)) (lf 55528357404677) (lf 1597507) (lf 17114718383)) (node (node (lf 46732801122323) (lf 11274649640) (lf 46732801122323) (lf 46732801122323)) (lf 11678343330) (lf 647239) (lf 140204511707358)) (node (node (lf 7969714099905612644488) (lf 12483067962) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282388627) (lf 119311307448473) (lf 3408169)) (node (lf 18144022470681) (lf 106115557187741) (lf 12987084341976316379168) (lf 3244369)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 88521223381137) (lf 69823216705583) (lf 1892455)) (node (node (lf 9961593105864873607174) (lf 15033171975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100616656707747) (lf 109964384813188) (lf 811059)) (node (node (lf 117108525703317) (lf 548908) (lf 117108525703317) (lf 117108525703317)) (lf 11879702699) (lf 12470404363979179180050) (lf 3522821)) (node (node (lf 981871590655615122) (lf 15033983072) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307581975) (lf 14967070875) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (lf 2885984291) (lf 140200551866551) (lf 1071984270166769830)) (node (node (lf 5435957257) (lf 10201096216) (lf 5435957257) (lf 5435957257)) (lf 26940786647049) (lf 12101532530700077023240) (lf 16712007896)) (node (node (lf 84022336846697872777953286) (lf 12080242740) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941055115281) (lf 990910679573217428) (lf 3277077)) (node (node (lf 103914386186381) (lf 14227767375) (lf 103914386186381) (lf 103914386186381)) (lf 1531963) (lf 15101305045) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 3187075) (lf 22541666164741) (lf 22541666164741)) (lf 24741763391523) (lf 11806492703664705601584) (lf 15638012073)) (node (node (lf 82814444134824463330082835) (lf 105563585773596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1044931881915957384) (lf 876635) (lf 1810621)) (node (node (lf 1261025489527685140) (lf 12214632502) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3557187603) (lf 16711885013) (lf 3440925)) (node (node (lf 6375858207) (lf 15033204832) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 17114587295) (lf 3424585))) (node (node (node (lf 110512261177481) (lf 1105964) (lf 110512261177481) (lf 110512261177481)) (lf 98967322140834) (lf 811075) (lf 1958097)) (node (node (lf 29138736029701) (lf 105564391079976) (lf 29138736029701) (lf 29138736029701)) (lf 26941055131661) (lf 1695943) (lf 70927023611969)) (node (node (lf 972865490711117960) (lf 12885450816) (lf 972865490711117960) (lf 972865490711117960)) (lf 1482805) (lf 136904298930329) (lf 3195179)) (node (lf 53330676293663) (lf 106115557138589) (lf 1013431976714698912) (lf 3277139))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x940138af30c86196433089ed13d2252c000c6070c3220bc38d879913ea016404e80250046000c000838b070e0f7c1ac813f03112bce4fa8137016a015c00f8af295eb0fac4984af394c623cc4e888ad13562bc62b58aec95df10fc1db4aed82f605f40878213003a02cc14e8aeb86920b7a574ca4f07112a06551846693eb2a0402d89f500ba241432d89129503016c02c89f51166017454089048ebb218c3ae4ad788ce2b1e551838a9503298c48949f580ba01644fa88c30cbe01644fa86bb11a1284e2bd86b893eb01744fa8a131502248a535c3ed158e29ac4d94ac7954a26d42bf86c0956719cc37c49f593ea284c1f680bb00b202740128023004e008400180011566190c32c866113da27a43038619105a20bc38b871b0ebe1e640dc83890b120d641ad818d027f2aec09f4ab38042009c01180250176284c4fa83ed15661b045408930956716042be8a95154a278a547c7450faf21343eb4a8788161172541c4a90aa9284e02e8a130cbe19744dd4a13826e017402b801f1426224402a8883112a22b454185811581284e02e8a13003e015c0108027004602ec09b818113ea2a1c55983ef14c626ac4a58a9b14ba27f4088817b158e03aa543c01f00ae008401389f5017a009416e8a8714c624c44d5894b07de29741ca8111003a0a8454789ec950f27a4531c5810d8127d600f80570042009c01180b500b2017405d89f514c62a0445a4a63917a21cc46088c3116e297432f88b510e6230454388c90802298a543c8c710e62ba40598401069e2a1c465821d08e92a1e5438ad707d210b445d4ae9868e0b7c1968a3695cf0a7c1ba83b895cb0d641c34ae3845a15fc0be4ae1886a1be256fc01d15bb120424184d095b70e1c56cca170c312b5e54383dd08d92b5621680b295a720bc429880695a30a8c21883ba876705f40bd8219022602cc00e82a306ea0eca567c323159b07940594acb869202ca1d9c43107652af638d8798955f13f427f84d2954b16b40dc875f0e2e1e5c40283890d4214e2543caa515791d8e39087628f13214c3c449f580ba007c4fa8997112a260c4918a81127a297420089f293eb04dc05d805d0046009c0108057003e27d448e8a870cbe2abc5564aab868e02ca543ca87125621fc490837f14ba2aac55e85ad100a1c5c3af81b915930f744f949f5826e02f405d80250046009c0108057003e27d45408939069e197c5564ac590c620aa540c0bd004a008c01083f115020e2a556c2e105be092414149f58cbe27d2542c27b072127d654181a513ea120424184e5130213442be85c508021b841a784750d5205c41c949f5958a27d40298a85111927d652e837f15922ab4565827b080227d2565c34f05c12b2652e8181159209ec4fe89f502220f740bd80eb0afa146429b88050e2e1d7c0dc85ad0802262a564ca5d05ba0b841ca839102220f7400e82a1069e2a3c4c74ac78afa146429b89e3154b20142d68aa4958b27a4561c58115312b0625084d09567248443f8917156624c255fc4a90c792af62d6853a95771d043aac8610ea91e16431878495732ac43cb4ab788020e4a55ac37102220e4a559c9fd0b0204440bd4ab190ba1e1a555caab12452abe1a7891c955b24e454189889557245c541892895531e64553c71b105e186a552c7170ebe06e254fc3ed153e0e04551c9ff0f852a862bb811302f52a7e1f6845c8eff21843bf4a9d8cbe0b7251eca3d0eb92a6e4a58a8313b52a6633086c09337266c00e4a978a1e134a54ac5810aee276a549c89d138202ca548c50f0c052a3e3038a8d8616186c545c78715132174416496b92d6222400e4a878afa08b40be4a85869e0b7a541c1250aee05ea540c7970e2e1e1c185486590ca117a53fc40b146129f6532881c94f728b43ba4a7983da067a53bc6d109cd29d62af86bc8f3f1e7c433874894e7027c270872f10c21f9a538c64f0d7129be2e186e094db16fc29f4823904a208a535c5790d7d29a6290855494ab0dc408c839290cb1bac52a88649073217441c47a98e421ea2533c5ad041217ca532c86710c9298e1c88393023227f2530c36b076d297e36986b094bb0dc41b7801c94b707a4074815694b314842a94a5790d61e8e42e87a294ab219c3e0479d8e421e72529c5210aa1294633f85fe8f2b1e54431874a949f20243cd4a4d8226149429f4a4b845602ca42ac8550d451c8e04f806f0e5a217c3914a498fb21cde04f87110e6d291e1348382948b09d41c14a43843a08bc0594a4184e20e0a51fc20f08c1202638e8808947b218c3e14a3b8af21af251cc5150bfd28de200846c946b1adc303826d0522185c3138a33905220d6433883494631adc19e829108ba0e8c517c7c1145b219c3cf4a2b801a28a600b8280944f093c3084a258cba1aea511c85d0f8928860dc81b5011e06140c18a1f8012027c38188610e5d287633e86ba8e0f0024382c7070e09286e1c186071433185c50bc799142b214c4174a138d7626ea508c5270ab1283e1ac8384941b11743e5c7210f95282e21a843f080d200e43188029413028c0528448940f03b41cb4a0580121384382885b0fd1280e38b879694031e7c1d249ff90c61e52113c227042e02ca4fec27b04fa00724fdc653054e0b7a4fcc48f0a6527de12582f693eb0e441c9827d022200724f9c39107260444090827b0039) (q (ReplayFast.packedGroup 6 0x6461fb819117b5094e12986b09057218c415861c97d32f4c29941918dae10bc1fb834b161206441e883d506f20bda5f3c0a50146113a500c86714012f960a685d70aad2f8e28084fd0c012c4e25485568e67213439943d78ce62c4c5d743d187ae1aa41e84be184e224b25efc35916652f762cb859907a9128624084a097b710bc2384bd98ca219cc3464bd7895215425eac3870ef60b125e9c69d0a5e18625e8c1490aa5000e1db83b50296000a5e7c2a307692f3601f8134979707bc0594bc9886610c40594bc784ea09a44874bc5869a2aaa5e1c445088e02ca5e0c14f02f92efe28184fd0d192ef6349853497771a543498ba2977304dc2a94bb78ce61bda5dac88901652ece1a8807f05bd1c0642f870100111f4642d87d09763020416f472590b61c925d7c6730c712eb62aa85570a4e17825d5c9ef0d6e25925d4c0cb006605bc0414ba7973a25325d2c5650aa52e8e1c28ba1949e14d25cfc5c30a42150a5cccb9911e92e761f58932973703ec5c84b9987de24ca3f6c7ed09c12e5e5178460972b040c5c84b938c0e191c5978b650c2d2e460b2879507092e3e1ad83df07092e362dd85a0959b0ee41db832d15992e2e41085f697132b4c30a4a138cb6284a5c3c6990a692e1609e813b143d2e0e1388ae49703123c5b14b7f870e2af635085348ef72af43bd47538aca1af23a6c85d0e991c8639087528e5f1cbc04f4b7d86b609c41c08b7b8f2a05925bcc7c50f462cca5bbc6550d711c6e38d877a863f0c7c17c4b75854e0ed25b9c40908dd2dc651182cc8ef321743bc4b6f81fa2d425b6c2cd08ca288e511877896d7054c1dc4b6987c62da23f4c7e909c12da6101846096cf1dec429874e96cb2b143bb4b638c0e18525b0c14f0aa92d7e14382c496bb083c0af4b4181d22d025adc10916b316b45aa4b578c321a7429b4b55891e14ea5a9c56d0d792d461028b4f80d605925a6c57f0d792d2e0a783b69693040c29b4ac984ea2b225a3c16b05ad29de36789ad13a629da5a2c29f07691fae1f0845e8e17138438587ea96870a3420c83a2968307a40d14751904a1d4259fc3b9076a04dc204815f08ba2cf6511874c96770f941ad8a4696730dac1dc4a4b8436292a59bc14f07712cd632a86f096671adc14883a29663012402583a6965f191c14882c490cb1a6c34a8864965b0a4432482c8964316ec5904b2b82060e2a142c37308520f5213fc27f001e0a12594c0e30b32067a593c229069a11ca3dec36d0721109e04f84270e6621343de4b2583ce2c8e06880b29643148c2a14b1f88021b8258ec5d50ded2c6e2e885270aa12c660a580b2962f148c29e4b1582461502589c6a50df12ace3678ab2961f1b3c37b4b0b8a1e17ea474c8e911c6139a584c353069602ca583c51301650c96068832501652bf61ad83df07052bc6303861695db21843814ae383d60672378c4a9150608e6355863c846708cc0518238817702f405d84648cc7198c30a41ed83da167c2f046ef8de21a3c3774add8d920f1256ac6950d361bb2564c6191583285c1c149f5929609c44f4480590ba201202ec6b5083a0e9202dc3e511ed01660c8843d07a9000602d8059000222cc02e890513ea244a557c32d05bd2a9634e861a831312a42ac400180b2000402e81888ec31f9c270471d8e3a1d8254ec3eb11692a1e1ef8a869537110422180b294d70f9448e4a5d8baa1bea4fec3e1122d27ce08f882d8b86148429f471787fa0f52388c373087a0eda360c74709c21c443f643b388562b5214ec3eb11ad000600081370176017405a80250046009c0108057003e0ecc5848b07053a265c44a89bb14ba27cc1ee81b30ebe1c5c416856d15fa1b0214ec137160e0dfc56188ad13562a6c52e8a6b03661d7c38b8805155e05f40bd8111053a086c552429d915a26ac4fe801d13a202cc14e8a9c955f15f4552c53b0b5a278a535c9ab115a2b221d9c05d076628944dd45798cba1b021d9c01f00ae02d41d981370af11e5e36b85c30b030ff437045798af226ac45689d10cbe2bc22bcc5810cc205ec56e8aaf023e2bb456e805515810ece00081370176017405a80250046009c0108057003e0ecc56188f312962c2c4a588f303661d7c38b879707150ece4cb89b1112a24f447289bb14d6260c57189b5161e06cc3af87170f2e2a944d985790766255c1ac8388961f0fc44914a6b87da29ac0d986430cae1d7c4db89b90e2e181c416861896170fc449840018002016c489805b00b20004459805d13ea2412531c65b0d7127d632d8a62800327d402c801f00022c2c58788b096231b3c3704b0f90e6230452e840507260e4408a89fc961b10242314b0b803e015c02e813713ea00045838b09823a05ec5858581115a26ac5844b0b932e2254584ca5d080a27ca558c30b15622012583c8e5158623ca582c5c31607100c3704b018a1e15f43014af387d60f7c48d400193ea04dc02e805900ae00045794aff886e10e40594afd8c86195c4db89b90c0e186257dc2df04920b82579caf3031306244614af988520eda579caf3137623cc4c882210ad605f2579cac313062394110856d02f9000e15180b280030174001893d13760174012802715e61b043218657136e00044dc4af78c0e2b62579c05900ba15b4461482f949e14da001c05900060626468813f8cc202762b486c08007) (ReplayFast.packedGroup 6 0x102c207839f12d225bc5c2825f0d72190c16242e781fa080c19e84670f8a1d340af816500ca017c02387c310061e1439a82e706c629fa173c96f12d204ec19e80fd095a2e1438387010f9e29fc35085350a6e16c42d4849b0fd209b4173830494ff080c5188b7712f11cd610180fd067a119c3e2874d02ca019402f815f0f821eac51683611096228453f828904be0ba41d186910e6929fe35c8655139626945c249ad81fa16b42fb853b09ea11e45c2458f8b1e235c46e88f311aa0cf41b083e10816117c3e08a2d166626ae53888f08b1f163c316c3e307de246a2c7c9ab11ee23e447e890710f2240448288b312260d842058b6901fa080c3e087c30f8a1eac401874d02be059409b806100ce0f0c11d82e90ff22b741b8852914ee155435884a70c5a1ae21e1c13b01fa0d843878b8505ca0f0c1e2858f0d321b2c29a85b10fd926ae4d189a7933623424d1c0fd0406267e4cf840b123625b419e806b08ce2cf40b2499f88c21f043e187c5145a1eac3a6815f02ca017c0358065132a26bc491896d11420d845c2828904be0ba41d186910e61266e45a88bb067a0d84205845f0f8228b4599899794e2233a471c9731286232448589db12b623ac49488e30e5a26244c0c4010d76255634484748e5b0fa44df899908162da4101833d0f821f143e48a2d0f561d343bc88a10ad215944d989d500d62d440b180f90e5a24845c2472d811a142c396493b826e0a1c59a490384da0b32471c92911d6242c4648903002e0dc4471898908020a041c848e387d20d842058b6904060cf43e087c50f9228c451687ab0e9a1de44ec88a111c601ac44c89218512097c161490391d60fa446483610262211411d836f156e26242058b6904060cf43e087c50f9228c451687ab0e9a2764450889911c72ddc4d948c18d6a0e8a44cc9bf133201ac0b28163113203e45c248a186c20a34172889d87461a3c1e24899811a1cb4282850b0c062752448c99d1386227c50f488f86b2216c1c2888d93fe1e82433c6d90b41218e1bd837909c9218603e851301ad217e1ae835f0e0d215e36c885707a92176357854290b70d641d2485986b20e8a42bc19b09c9214e00c8844909b12042a1484b86c229fa00ec8a10039210e4398842908322b4420483b910a20ea412c88d104920664418818908b22744cd480f9152203a406c87710191ffe45287fe8ffb22bc3fe47f990f61fe23f8c87f0fe11efe44a87be89cf1b445c644ab9132139a241c055090511de4478476894f13fc255447b89ee11ea252c4f7094911ee23d84a6894b11ec25244e79122139a00dc01b09cd004600884e680330064273401d933e0072421c8c1003921064d5801c9077255400e48259302007240cc93b0039203e4d3801c901b238c00e47ff934600723fec9ad00391fe6481801c8fe3248400e47bf932e0072272c4e50039120e241801c88ef11dc00e4485890a0072240c4810039121e243801c8e1f1efc38747bb8f7e1eea3b9c7bf0ee51d6e3df875a8e8f1efc3a347278f7e1c9a04fc819013d002640c80088e13213438447ef909a212a3f1c84d0ff1147e42d851e8edf216c3b7474390b61d0a3eac85b0fa91d8643087608e07218438147b790c21eda395c8610e551c7e42f871e8f9b217c42242478f9a091a017c7cd005d1df63e6877c8f171f343c5476b90ba1daa39ac85d0e691c5642e87148fbf21743ef473190c61cc2386c8630e191eb643187ac8ecf20943b340df904a037a396c8250e591f8641287e28e7b214c39e40c590a60312389c8530e251e3e429883a8f1b214c3f0466790ce199a2c8c8670b211cee433873a8e73219c39c46a390b21a8a3b5c8570d45199e42086668ed3210c3334591901a16423b3c80f0b21147e3fe851e8ecb1ffc28f44f38fde13ca39ec7f109e50c763c7831c8e771e3418e42478ed6091a39cc765048d1cd63b482468e631d9c12340df8e7a037a062c73901891cb639d80c4813f1cd404f471f8e5a027a38cc731013d00be38f802e8e2b1c5401747138e3200ba386c713005d002638680088e131c24004470f8e1e0022510c3e914412e160248b8489c313ec2704a7f87c229fa51ac64714691c8e023872297670dcc1db4ba98cbe2eca5c6c52317192cd62b48b3480bb0d8402e429b80960a6a14cc04b0531147e23e851e8a1b13d4286449b88f2126a338c4fb0ce1173e27c85ce8b9b13e42e6406f808e01ba036c04700d9129e02684a6894b013425241438092050a0a0c04902810c962818324964b14045924085809e0212041c04f0105145e27e851682af01440ab42b380a60aca158c05305610abe02982ae856b014c15a45e18a02178224fc481093d289e2438a268c23121c308467b8a0619ea255c4830955021e027808686570cac17b4b29809e2ea20dec1bd165107b628081ec94b7014452d4c058c0e189a601c43508e530062ea85fc97ff12a431c4bfd8e8a1cce399809e95db002457687408e071c0c0044bfb80e60b5a5fcc48f09792fde14882c88f6b1f343da4bf58f261eae43387aa959f03445674bf382a60eda42ac5d30df51f9e43388548e0b062c00487050ead138627086710fce21844234bf182aa0eda5f7c6a90df5165e2cb85930df52af655e838497db004c028800b009e04d40ba4beb829e155a5dac97117692f6e45982711199))) (q (q (ReplayFast.packedGroup 6 0x80c5b48c1f01fa1f044cf8a2d166622722c7c58f102a1cb4475458f8f9e102c1b087eb0f8228b4599862d0d721a1c2c7865513b21cd4478458f88161fac3e087ab0c5a28b41b08b330b1e1a3c1e282e9134626aa2c7c58f041e102c3f587c10f5618b451688a106c21f2441187c50e9a2cc41d183a5051204ec4d1889911ce23842e788e48f9f102c3f587c114ca1eac51683610c5a1ad43648add00ba2cc437582e9027604f427d88e30f9e205439647cf88160d843f587c1145a2ccc3e28779067a18b435c89a30caa1f3c4d28c089347080c20587eb0f821eac3168a2d11421f143a687c913462262471c8e11821226619e88eb113226ca2c7c62d13aa268c47640978b1e238c05380af09c6250404b84050396071c08a81a291c7238c49b84050dc21b4460c48e3985e238c45a4c2f88160d846178405122e1fac3e08a2d166630de4a48c358c9e1aea444c40b07c222841b08b330d6a1b2402e86eb0dda04ec09e8888985f102c37086a50d861b4453b8c2f145a1f043f58c338032006c3f84c2f8d6a102c1b08b3300ba0e8c09d813d050e0a34617892f1863193c31e80190036120a617c7eb0f821eac53286eb11121bb2616c8b51176238e45b83610816101437086c3119a09b44714c0b8d56154249dc3a312760e92444c6c9034a0f844448add0b160bac0c587590fde19c2503cb650599238e19e83e11112117c0c087c3038e1e14044830a91130cf41f0845f078e1eb43e1487784ba281a3f5c33d0fd5163e1cd88e310ee302c2c788c7102a249a43bc62d10fe222443b88730816248439a89a298572ccc53d82c49853107435a836100ba309e60383a2984b15a44724c23803600644214c19803600644b544d1895205940af8057026e134454184890a3214da5dec0fd02ca057c02f8065183216b42fb853b09ea11e46038bbd074530664ce89c313ca301c46048538036214a605c8e31816306447c88fd11f623544898c21130223fa610c8b301fa102c1018b690f861f143e488030e9a208c0b285690aca241448685ad0bee12dc29d4c199816238c60c8931122e22d448c8c1f1302247260fc8d70c5a15a44d14c199816238c60c893512c622e44a788db183630764c0895098370fa407e833d0406119c3e2874d02ca01ac2b489569833302c4718c19117622dc45888d1176e260445e4bb78ad2102c1b083e9067a117c3e08a2d16661eac45087c9104629944618bb70aca232a386c107011e1244031826b0e192ede467840b07d222fc2d682090bee17cc28385c71836234c53b8bb698370d8435a86c915ba1bac2e482eb09c130664718921096a26444a584011831301e1468c0698331b843688c14896b2e3425a83e9182512d65c68c130ad212d2609c8d91302237a5c6c967130224da25ac565182625fc25a806b130224f225ac2050b5a03f40b287490e961d3c3a68a2d0f561d74401871b104206e429d85f30bee0234047847909f22e3449e888109692e3620086bb0dc211bc3218a77081229245c688a1170925fe10285ad01fa222c4bf8985130601ac5a887490e961d3c3a68a2d0f561d74401871b104206e429d85f7011a12d625a8a491442305e20c88a09827262c4c08944924318b419e88151352273c4bd88f3081603f410189a308be1f043e187c510061d342b1816502be278c60485ad177920562b4833d0c5a268c46e887511ce2384472840b00d6117c3e087c50f9228b43d58a650e9a1de441188a10aca23b4107899f02c603c4080813d182224842e7c13d170a1c1c28588150bee17d42d285ce98230d8435a86c915ba0f1c37682e90b161c12605c8e30b1e30446078c1318161af44b14c15803600644204c138d7a244a607c6bd1261302e6078c0a98231af44684c0f8d7a25ec1f488f298172ddc531899112f623cc4a5840101fa0d844e788ab13521b8435386c314ee10746058b8d00ba017c03287a10f4e1eb43a883c715ba057c0e7818505d230361728a1e98171ad409b85531506171c4f686ed14ae2cca604c06500be0d8451687ab07462284603c28917091f3e32182cb05221f3a5bbc6bd132225ec479894b080203f44dd806b139e26a437086a70d8629dc5bb8b8d82c21e7c02e4b77883a1ad407e836100d604dc2a985c70dda21bc43487a90f6a1c8440183a311420f1c0b28289035608045c284910a7529fe3a68b8a878703f42d6853b08f217dc27a8049135a10641e14a498512097c16446878d0e180a23dc4f7149211ea2c7c8e30c5a163c48c896311f622e446d833d134f080c23387c50e9a03f40b2806b14c6255a2c7c62d0b1d227635c8655125d21e62e385d513e21ad436486ec8f9f190c32a82cd04da279a316c62d11ae0f8446e458f8b1e1f3c46b88dd11e6235419e83610816117c3e08a2d16662ddc47847cf895a1f3c47b88fd120e21e448088b312260d842058b6901fa080c3e087c30f8a28b43d5875d10062b143a6815f02ca04f44d38a7f07861c8c1748293113929fe01280270d72190c5ab890e934f02340dc85ad152224323e7c9a70f9e24c448d836108162da43e08a2d166629c449747cf840603f419e84670f821f0c3e287ab10061d340b2815f008e017c032813705ce26a44e7897b0816212c1e189ed04762a0c294884085cf03f4101833d08ce1f143a6815f02ca019402f877905ce) (ReplayFast.packedGroup 6 0x11c4352833509220e9c143829112f21a24340863a89230e7c16182c500d6190c04e896c8783246c134835902060e1c3cc87890f361f843a8879314ca28b44b78969078225f453b86e107ba100c46e8c2f0caa25d410285ad172a057c5dd805f184d0f065998979123625bc4b486b5074a0e8c49d8137050e0a34144896d00d62d3c1e086e1080623741008b85011e12421e0c6a50d4e1b0c37686eb0b8e19a42ac8ba50c76128c4ba86430bd212fa099c097026626444ed88d10e26102420e89f114ee24c437083dd0802100c4a588f3078229744f1471391a2276c4c883610e2627c453b89310d0e0f742008403129623cc59d8793145a1eac59988a113da24843398b1d13c51c4e46889db0d6a1b2449886870802252c59d87930f3628b43d58a650ea2202441186ed0fde1baa343c9d1096a1b44370458f83d607cc2d044b58022305220dc88d070d106604f87330f021d64179818b07990f0e2e485cb14e50e06032820d02c904ce04b858f096a04cc204841d14ee0e044ee89290df219a433989d7146a27621c0c41d14ee1b841ee8419083610241b088990f261e6c3cc88230702100c389826912fe0f0453b86e112fe0f0c53b86e107ba1e246178a2d06c21a1c35b8291074e300439cc2e90c1a1ce2600c71b0aca1ae4600864300be0b22600c13b185a1ae2343c5650d0d0f0e53b89e50df2277c3348673146a27821e0c26906c222643cd882310121c743a887930f56040c10285ad172a057c0da853500be01941cf83c307821a7439c497f880629dc47a86f911de307c3348a348e2724cc46b86fb0b8e297449584d1840a16b42f943819326287437c413386c225fc09984d1125209a41c087a1166630d44ec44d194ee1b8420183dd06c2040c44c87930f361e6451687ab0ea220243c48b3309a209a44508c1f12421a1c600868f111e21641448713185f0cfc046830a8e2704f409d8713011e15944484c018f120f1c1e28183030a0ba4600833f05fe1c4e2b28c2e892312443894c2f9122017c38984910ad226d2343c6b90d0e29c44f04c2d8d0e2242600c30b011a023c600492191321e6c4118809020608142d68b950be614d402384f908fa248260fcc3511e130060c1818511222ef62b286870d71134649988d709a224ac32ac56518011346599892f16de081449185690caa1342099c3610d6a1b245de892904d20e043d0874b10d22ccc02e88590dda1bac4ec8137050e171c3348b35136604cc370840311d603ec5a889d50aca17f2099c6a502650e0649483e513820dfc4ff87ad070200e407d88ea977b1b2435a83610206304c3c9879b145a1eac53287511012208c599805d10b21bb43758137050e1fbc4978b3514e2248c2b28b4f1256179c5aa892c8fdf1ad442c828d00ba04f409d836116661b2437183e515ba0f1c17586710fde162c40b87590b9a2ef40c54c11924e30425dec5e3040a2ef2609c10316762f841c34c11802230ca604c0190ffd25fe1b0891d16761e4c5168b33186a263a444c51d0a6912d6444841d14ee1b844bf89810806250c25a891692ff29dc3708989123a25fc49c48899112260448b894317f2100c25ac4b50d792fe64a086e10da22dde00d801900222062444c989123a24e44448a770dc225fe1ee8405096a298c5bb488992fe262c4c483610d922fe45998889131d2fe635a891d0f421e8c562886b0dda171c2fe857b1306263413689ab891e192c30e497f927224744c489ab14ee1b841ee8405182612d4531897e9357247449c89891356261c1b086b517f22ccc1d1898f050e29c425a84050dc21a94368801118612fe649c898713121e9c3a88bb716de2d3c46f80ed080a1b8435486d1072e006c0088280976f1af42b489829357261c10288df080a1b84368899f8036006400888248b1f22f44c088b50b1e102420e88d314ee1be43348673119e28d4466458f8b1e22da490c79b0e3a1e4c3d581b50372060c0c3808d01221cdc51087ed05d21b2c1e2458f916a0f941b08a470f2628b41b08b33186a233a099c64f0c7500e620186e10d861b441e38181038a071c01c80190265025e04b89db11a225ec205858f02062e3c4ff87c310f31fac498458f812e25ec2058361139e23444ed89a9129624c41f087eb0f821f145168a650e9a2ccc4f6858f124223cc10180fd133e057c4d584a9026e278c43c85568b1f10142c749ab841e1eac1f0840b145a22841b08b5d02ca017c0328c09170a1a3c4d1c2e90789238e09381151081025e04b835911c625cc45d810315e6246c44c833d04d227fc56b87c3041e117c4ba8409082625f44cdca7714b9238e1ac83df0816238c4cd8899148e24a24cdc40b0f2627fc51687c316661fac230892f041e222449548e387be22d43f5889d8f8627fc523489982060e12444c56514e1205635286f68f9f1b2437583cd062a199404f884f0ce11cd600e872d86e204541c945cf8aae154c02a85270a52006c24242e78c962fe2004c0090f020bca04bc09705ce173c39689368b9f30b42e789170e5b101409381cb00760e5c35486e08b9f102c1b087eb0f8228b4599858f080a30da2c7c40b0fd61f0453287ab145a1b844448a7685cf18b42c788dd123625cc45d8203124203f4173899e8b1f18b404b801f0b1e22d446488b1176e266a2c7c40b06c218b42c788d71252)) (q (ReplayFast.packedGroup 6 0x103422f4c5591a2276c389c10306b60f741c2893104d21c4c4f189e90f3228543cd8809020604cc4dd850f0ac6180a389c40311e6040c1ee83850f36208c404871d0ea2307c1c08b6f174a08142d685cb0a3a057c0dc87130bed071e364894b06b6040c45689d1139e22ac4d489f5126212d41c383e50b0a1e4c3cc80df0f561e24479830b0112071c0c08193078e10242068991161211c260fc10307ba100c1c288f30f36081460f4c438a36169429a4a1b88421bb209cc97b11a2276c34383dd080210144c8893111e60cf410184670f861f143c2874d01fa1a1c1ee89d1139e22ac4d489e9096a09b42c2830b060a30bc048808f05d20b9417587ed0e1e1cdc09c815e8e27024428681430e8e1fea060c097018225cc4ad871312860d6c35d8643125209a41f2864f13ae286c4ec4b0d95460e0a429c01110a5266e2068b688e2723244b986bb0c8624a432d89b313ae01ac136871313121004586471392520cf41f082cd0e361f1c233845f040610344758a770af7101437040c1812e1c4c4cd857b0d76310c5f086430206030432d864f12da25dc4bc848f0c0e304e30c883310621e7440483870d422d22060c65b06b6304c3c987ab0f361d443cc871b142a2024321810318b20cd462b806b169e04cc16481610182257c45189c7134224b4143830f026e074432783e507720eec39784751806279c1bb83750812100c4f5828b0ffe31544774c578c86315a62cc35b18261e6450a871b0c860b340358c57936e193c57889b898ab1b2400f83c7030a1c0a621c10312ce247459d82690cb61e6c3cc898318862632624c1850795037e1348b2b0f321e243cd8c2f06160c14048808f01bd310e4048a150265037e081835b05d20b9417587e90fda1c1c39b851d030a04e406f499f930e267a2bdc1030af62bcc5f08b2b0f361e644048a1518860cf4496865b0266248a621caf302062f8459589ff0f861e6438d864318860b3422f820f00d61024624840d18a7196c4b64c4997c22cac3cc871b0c860b340358a770cb62f8459587990e3626f452e8c52977b2e3c2068c488af7040c2bd833d12362f844968b8f0f361e6435c8809142a04cc2b489228af7040c621820f177a25dc4ba82710d722bcc2bd8b2b12da1e64035864b0e360b325dec103171e1e6438d86b90ad22ef46294be184d22f82629c92b13be26d4134806b0c960b32628c79b10122d22627c049008e0582621ca81188531363bd82cc95032e3c1ef8a80989710345c783df041e31265518460980330042aa4c478f1e1e62621caf3123630761348ad6934f105420b87189337025c38989a7126e2fe44cd89390806245c35e86bb128e236413686430cb6193c07e893d1292123c30386191062202429d85ad0aca25124cdcbf907ba3074321865b127a251c035899a983b2fe41ee86b90ad224f403589470c96266e48b833d04da2dc44cd4c1b81fa16b460d8b6e934f1c4c4d38c1d0d7a1aec3218b0d0802101448e88df0c9e03f44c6898f0c0e09b46214c45958a1f72621c5650ad2262c4c185ad16aa123c4038a150c312c3635d836b0dc224841c986890da200fc23a8281130e006a4d3c713161a269a61dcc3b188320cc30c4b3f87c23042586c6bd0d7615942b48b3f07ba10146188b0d067a24ac49188d716de03f42d6892d18371d2c4018b54961b190c1b584670f8a1d343bc8c2700d62c3259fc6bd0aca0dac370892107261b44076803f167e25c43f74b3f98220a0419e83e10492006c59f820f1389269e4a78c4107ba101448c88db067a306c4d34c418dc230fe3688c2c987b285430b4c3b8efa1c846134c1d983a24d261cc03f05012dde4a08b7696e72dcc1ca4c3384da185a613c36b059a0b2c12e8287072a0ee4076813702c12c364728b0d040603f4613499b88ce117c1078409081a25144cd894c9863083c10188ec985b256400d8011003220ea613c2c5050e2cfa60fc5ad104617ca60cc3b9182b0cb412482b0980305542f08550974b03f42d68534971b0cb41584b73802e003c0984b0d936e09b4491492186d60e42389c8bb12421c4a4bfc64715e1255607b810b140924861ad837f118e248445e88b50d7a1aec1f282690ad2190c46188cd091e193c46786070c3220a441987ab0f3a0e2408488b108062dcc01c4921919a2f6c57e879b0f32202450a892114e21ae446786430cb6181c461893b891e1862490c8c510e222fc2b285691196230c247864b0c322d5c34e86090c1603dc08585330e1e22862d285ab0fd91c4e45d88b70d76190c35e85650ad2232c461864f119e2334247860709a218644148833106229943e587e11012208c38988bd08022552389c643116e231443888bf0e26234c53b86e107ba101433e88b511621be419e820916191c4e364840d0d661bb4375866f0cd61c4c443c50b0a0e0f0a389c5cb091e130403480630e660f0c39f85ab16aa14cc2fb851d04120432268c26d1169124635b82910c8e0f0630386288267192c2478b56812f025c099896712f625cc45d8b8d12360d640818269070e1e4c3cd8799145a1d4438e88230e360f04204849112fa29dc37d86e10b8e100c46e865509a225d2248c96f110e1ad4212842309220f7420188dd0e262ef44ba47ef80223062389c381040a16b4399815f0be606d43ac813b0b920632248c4090dc2) (ReplayFast.packedGroup 6 0xd3423a482b9056253c35e85690abe25b44b989690206314c49b4969856e1aec321897112d223742018977091e304c49b8d0118a125a63a9898112e920ae3a9897512d224dc35e8a750ad225cc4b6882b11ba260660d89769057314c20086bb0c8631a412e898103ea2d3c4bb874b091e20aa680c9711a05314e200897101da03f41c988dd0d520dc41b78b1f12d616f4008496992d203b407d810311ba25cc4b7c55f105925a635d8c530ea625d435d864f12f2190c4b4896f1a020d6414886b700d634143c9879b0f3228b43a8871b16660e0459682cb04c209bc1888b849a0b0e9c3cf81609a0716f43f74d01970625da67fc64b091e33da67ec33d198533ee30a8cf995a614ca67bc10318252d8e4038a1516c533d632e88fc99e71b3c3584cf1840a057a517cb33145e1192677c7c508b933b613e827b12d533ae51182ca96e32dc42334ce98822339e0ff846099cb05f40bd821f0269338e527838499c3083c5ca4cdf8abe294a197c32d065e1be266ec6930a3a18a438187d30949336e247864b16aa2b4c30e4251864e0942012c0ff004a05943a589ff10060e1c0168b4899a709e41c34025804a009c6694cd986f606541ea425184a20bda565c351159528fe37f8a3e99af0d6420983a499ab00fc0984af986e62be2609c27118261a7c34e8cd3905e0e1a668c1b50372076404a872b0e5d304e1388c12999f1a4c5d24c1998322982666c50f09a9332e29e853f0082127a58ccbc9076a0edc1568b189993053c5344cc786ea0ddc2404cc586c60d943814cc384da2e4a636c6b70522189c3348c6d074533063a68820997f0dac0b18165026e03b41dc8cab050e09741614cbd80d6192435b8291165a29241d382cb04d60cfc5c24cbb865e0aba65cc5650d7132de07e8203169d32d63a989e09967235c39687f0993b23c40938c9c9963236c093883a995f049c3df4cad82a614a45414cab86d60e52654c37106de2102653c18303ee06d2652c43508dd328e5e4846e99432014544861d0c2a097434e8399193f03b429b4591830e164264ec8f1022a203a64dc51d0a6d32663048c3283a307440ee85f2992f049c08a8844992b0c6418982c499270c4c2704b4386c22d0a648c7e90c161c1a647c33b082a117a646c6511917183c155863a98d30e441cc837106de31a25abcac5100612641398b569913050c0b14c87883a1baa336c66d0dd532161a1820b08cd320e0fe813d02c50f3621a83b6848b1f9c12283cc99030dc441d4c7f88fa11e42994c6b8c1631aa63ec5270d61215642a8b1e818311d4060846e980f0e8c60383a498f712943144c7981e2281263bc36b086a0ed2429c9c110a531d63708c238da2231c0088c2298e71b444cf4c718da230264e4801b00223022637c6d116ed0326064847498db102437c4425884a108c3974c6b84c6185a634c12712d5308e46386d11845319e12e82c498cb0f8c631c20908c11c2e277870a92a710343f54097812e0d844a94c618b4a17ca62fc049008e058a62ec401080a237a62dc36b0725316628685f6984313ac274853a8fef101446b47d18bea14343fb849b8c2e1f4424d4bf5890a121c3584af789ea13e42fa44ef8a6a13bc29b470b8e16204c2d94aed96661f3a540c75102c9161e28d85870a69286e0818b8e8b23146c2d285c90b2126b628e81d595da050a0e9c6c903ba286a0e3c1d303aa1bb204bc47d08fe1f9a02dc6c90b96286a01cc09711fa242c48981c711f600e402d8a770dc226b420288d518421af24d6c8f915021af202dc8fb081622cc35a86c900b626b46108b690f821f0c5168a651006017437681370b8e2bda4d6c8d5080a1b8442ac6d10cab242442a405b916623e460f820f0ea6243201cc8fd1216071c47d8361116623fc4c088f90072040c48a8a770dc20f74201838511aa1e6c3a888091046195448682050b5a2e945ca815f0bee14ec2f98519026e12dc2e385530ad2241201cc6c9083a1ad44858361116623e4081803911aa0f9c1c2888f0f261e6c09b8a2d0f56299440483a315ba1bb437583190482171c02d89ad15ef154c2fe8519174a24324d6c103070a1e6c41188090aca15a45c8890d120a018403389ac80b7081457b85fd121900e6459890b11f2040c484805b070a2fd401c4af7840a2bda62bc05d0f3e2d7260fc103177b0f7c5de41c79212242c45988fd038e23e41b58c1f0d761af4321865b0c9e24144878911091e181c628840511aa2e2429d85650b5a2432628c36b12421b841c986d1007e006c1404c1f81da03f41c9840511a9071e48581c711652a065408af78aca2432540c8b31216040c5c789ff0f860f7c484820f177a118448a8a7708121bec2ed88558022006c00c87f88e27196c04e41c786b6040c35d864300b623dc32d864f121e2f1c4828911091e2bdc1c44139891e31441c440c188662c2204bc0970182276c468897b12c604e44a5810306b6071c4f88a770e260f7460f899118aa040c1ad838513fe1f0c4e88a8108be083c20489e310aa1bea60fc9d1086a1bec2e38c1f13c621562e984b48e27252c1ad89d113ea24c425a838707ca27fc3e1871313220cf456b87eb041e102442a89e28e2710d423886810df1071e4a588d113b6071c34387131322315619e8930838f252c1ad88d113b6040c0e383dd070a27fc3e18c551322)))) (q (q (q (ReplayFast.packedGroup 6 0x23321d4ca7b165d0e861d48695074137d615583b49be71e540af4df18d3e1a441d14def99fe26f26f6c10311a137ae3698a6e9b970d646e58b32918310744604de986da0e4a42fc10510bd379e081853496af04045ab4de581e222226f1c5c11a6132c61cc839106de32c26efcc3f1bbd35c636b8d7099030dbc640420d841a01940b14b7f90062dfa6f0c6d9032e0f526efcb1f1bbb16f46164bcb809e11d42378323019a2f2a5e8c52917a1376e39987450285098613782610e0d376631f86390d4a183c5708d3b055d375e2ea85670bf937563bc8cee9073181c35a82910c8e18a441e88390f5221ac6e9cad51665240e32589029ba3058c3cf83a89b9f14845298d0703e2363400681569b9b28544bf4c478c8e311a6e5c7a91065335e35a8cd6988f181c35b82911706311c3144877901620cc29b88770c3137262bf857890cf065c4334cdd88fa33724d6c47d1359066e009819a94db14845364dc780a6015431f4dc589fe140c31f40df87e2037a66ec69d19b9077e57b81de975f011c5d74d9988f23662443c4f9110d347e0258d1e9a4f1adc69343c389f20f0a6d5c6ab1b5534561f68d14935b01244d64039856e00e2566cd8b1599164636685908e730d9c39c419b8db2066a5c0c645170135b635a8d6c88f7013423d4c978256325a253c055094d36e64e980111b71370e2be8ccc975f019402f8bae88370d64081841b074d37063d486a28ef71dec1c14ba1821216b45d083889b7f0b8419082b49b7b048413e83949b771e6450a89f6972f2e5c42c4db993a6006c00c87fc9b6f1f142324daf8a42276a4fbc6070c8a185a2cdc1f30b361782215c42b13ee0f6242bc36b08020e4c1dc80ed1b5d066e0cd837b002e003442b832986520f626dac37710812fee1a68bfa9b6709d44984d7588520dcc1da4abf854e196455f86ad054e19646ba4db1807210a41fc846e9b5f04dc0ae43af8d5e0ebc2ac4bf197922fc40594dad86e60a8c21d83b49b5714f429f804101c2121a6d4c6af0aa125a6201896880e70d3403982e09b4f03f45ac4da58c1e0a8431d43c18c8a0f02333c2eb0ccd368e0f5844a9b4314a40a985589b3f142c10885f69b3b142c2604d9b8d3229f26ccc48d092628126cbc3b903de0ed26cac1f30ab119ee33d868c9b2711d423684370429364601b82d69b1f09ec13e84849b1b127c2a04d8b80a2014c1dc4d89854611141da4d8785b200d416f4b4586ea2d126c2c2a7077135d66ba83b505be01fc5e44d838d66105433786ea982708242d68c129b0308244584a8586de2a126bec1271af935fe369836d07f60f526bec27d073135ee2d186e09af31fcc2864d778a7e14f408c848086530ca417b4d75809e014c16f4d73885211b26b8c4370cee1be2212c6b5084a1cbc2e586ec9827304c2f94d6f8a06140437b4d6d86c210741d54d6b87f60e426b4c08105c1115e03f82e0861b084422b83c5047e0c3450f497b87f610044bd840d1321359e1078b4e9acb03fc030816485df1fa4177871894db156c5364d638ba61b5437d4d6186ea357e15583b89abb05e4019817c9ab7003c1584d59806e12826abc3750905355667f89de9aa70b6406682dc9aa3042407d88c896d70ddc5b54d098a42156c6844b2383c22c8a25ac9d10969353e32c84a90c7d353605780b1089d31f636a8c7c9a970fa41e34a1189ca120c0288a109a9312ac00c801b090a120c2ea85590aa2159c0ab4d478036006400884ab06fa2fd2548c56f1521351629b869d0c291fbe4b887ee8b4f169c2e485f28ecb1fa43b286c50fcd32463048c909a870d341a38bc9016635060a583ba9a7f053c2b08a689a7b1b3c6948ab3161210dc5834d3b8cf210dc37c4d398cbe0b8269bc28705b534d60a5817c9a6705fc0f1817a9a6329dc37041df862217dc2f980c303be1c62697c76f0e3134b6189830f0c4d34ae04084d297df03cc1c24bd9905625ea579c2710c3908561128215016524de5798936960f2f646948b06864b10d4237846d17de0c92664c4a9199134a633986f703e61be2693cb3305221a7c3134d258a0a1a32691c35907053486290855f0a7d347e1468289143d34760f881569a37193c1eb4d198baa15442ab86a70a52055c0f786fa975f331439743d78ce60f5c5d7863f0c1e0cb415747ef8bb61fba53ec6ed14fa17ca68bc0f102021c0a622c615188a12e268ac0fb04062dee5bd838a9a2715d45314bef83c6079c5f74a7f94fe0592688c033007e0b72687c03700860b72609cc13103d34362a983b9065a07cc2254d0b93fe0e2a5f7cbef076d34262df8cca9a0f15542a881f101c2055a628cc51147d1ca62ab8555175a1abc0f98bf081271c7c39480928a9b153431e4c698d8a31a2681c4b90c4a20d43ed4d018a4214f2634c6c714e52c5608e8392940f048c2a0803702f525b62dd853e91fb127458a482b8ea625d45a988bb14ea25cc41589670d76289468086430cb6193c47e88dd12ee25b44bc848f0c0e01ac67b8937080a31a448d825d067a281c30b4d018d76289447e865b12ee306c4b64cf584ea123c5528b48994703ec5a8497f84e225fa4aac5a50b562552629c6570d753146551838494830d645204c13900614d2555c20f08c9260633e86f6905720ac5a988ba90571aec4158cf492d325a46518bc9042a2aac2364969844a) (ReplayFast.packedGroup 6 0x3b42448ada8fa329d42c547cd8ea22d423bfc52710cd167652788988b171acc2ce858a8a9b15341dc477b949e0e1a2cecc3513b21af42b489e719fe26e22c5c0050d261a544c889db0206162c4f1893104d20e1c3cd8809174a379c47985a308061a1a2c5c6b313da27a467f82f51375135e06d818b1576050a17ac4a90ac61dfa002c4d70d66162c2ce89e70d66167417a800513c232e432186910d2a09c450c838685eb03b408182f48b3b00142ce8a708c6b2d9430c458b89ae001422886b50d661b8c4f189ed12c6162c3bd89db1b5e29b429e87cd06ee054c5b5855314d20edc15686350bae297c22547cd808221041ba860f0d621b4425a477b8b162bd4349869511321e6c404877b09122d223cac4a90eff2c6c25a477b8d6627b400289e313d233fc4dd84a90ca2143c266458b800a278c2ad856313b626ec67f89e889af001434986950b46135c3bd89e30b7e17044ed858b11e51dee002859d8aca157c2b489d51aaa26d22c5c10307da2e8a26bc4d70b4616dc2df85c10d6612d453889d911e2040c1f68bba89d71a543bd82cc89af001435989e114e2278a229c9ed12c636bc4ed89bb150612a44ac805114a630042ce85930d6214f429f8041198d0bd669089d8800b2f8400242c1841e1bfc3478695177a10341ef88c701da03bc3e087c50f9225bc3d5874d10460f1c62f85f30b161c242e587590315001610786ff0582001417a810301f6114c1ef8bd907d60f744e2449b92b6170c46d44538d2a2c3423342f5841e0b0400286ff0d2a0e1c3cd8a030ea2208c3e28c5f1ace0e0457b8465082a105c374871f03a235e42fa42c18d2a017c07f8165048f1e541c3400586860cec19e820f0dfe1a4400282c107da0f7c229849b0b96091c27484d7020603bc496861b106620c441182f489b7276c2e188f289af1a4434a83870f32285430d892c848f1bfc107833d06760d0c00282c107ba0f7c229849b0b962f6434a8247070e1e6c41185f70b4626c2123cbd909ae1ad407789b10b4617dc413872118be1c6404f872f0e861e040a182470576058a24dc4db0d661a540e8881d104e207c532879d0e422b14377838718be19c407788470efe091c15e898712590b0610786ff0d2a0e0c3cd8a0310461f1451f86e903a317cc27585f4800b0d0c19d820f0dfe1ad434a800507061e6c501875110461f1462f8af7147e105c37489a70e3e17d43a187f30a1a2d3c03580ef191100161a1833b067a083c37f86b50d661a4c348869507ba0fb41ef845313920e1c3c9879b0f3229943a888091046285462f8d6702be059457b82c1000a137c0e88b490f9a172c24d87188f9b1a443e841d18f9a172c0e885f50b6a14343f188128f9b2bdc399871f10261fcc2da8c58800b2bdc3e685cb07861c64002874302851f362fa86ef0a1a19c43e687f293932f6408189c5938a26c24b7c9a911c225bc4cc49c5925227062e185bb11d126c636986e085eb2bdc3908c5f0d6a1c64399871f013e1cbc3a188130fe61e040a1816300d60aec123850d0bee17d42e485b4848f1a4434a84d909b61c0c17a8246930f1a4430b48c7881a231a4b8c3730771256630786ab095215745418a53180201442c98daa92830f741f683df11e637ac5ec4927891e2d22484c65d13d9231e1ef84608aff10142bf48c186e62d2a280c27d0a01217e244861c885710ac1ea47478e8e2282392c85f07150a6e697829a8aff047462d45258a4a1212280c121073113fe1f58865113a117a271c20517351136134838a86ab0fb463142f987f60e4a036c06d0e4a1c62159cc0b0c8109fe108873684af0a441d040b186c22302057c4011242335462d40a793a227241aa82b7014e02c405789270d76190c344864f0cb627344d882f913a609fc159836b0d7a095c22684010dba112c53083b5056209542a386b0889b1af41b582b709fe02c4057850112420e4c01f828104920ed41dc844b02d211d446381f500d6337c42b89c10e960f6e5628b8084af1b4c1fd86e104ae0f62159c9cd04da0adc4a0897f10661f2c3ce877d16762f6415984090852261c19e83eb08be0b3422e86ff00d607d44e288c70afe2f8a159c3730da6138c05880af07a60f6c1fe819f01d2005c15883bc84ff193c4e6892712b2113413f897106c20acc4a082fd87ca37fa159c92712120cf451b898684ff0adc32780b10566256432d89b1139a249c057827f12122a2c19e898684ff249c13682b7128209fc4bf8359172637fc1ee82fd1c0911364ac82f90c9e273405880af081211346a68a8b1282372c4bf4a8b88021b4c1b686e107b206f455b490992b2330c493450384e20b2227ec4350df90d56703890885f31b3c6b74257837a0e4a053c4e301620b8c6088c0905f20bdc12882570496381c484826d1c0637144e68a8b1c1220cc3be80a7177e0cd46ba8b2f12b1029e05880a709fa140c1aa868c9c1324244bf83911281380e4848e09139a274432d89b11516380c702c26d10661df470289871aea2564596806b16a6231a702c77d0f1609b419e8b2f060a25641f5892112812a2e1ee83f907f6261c4a0897f15163812704c64f13a1381e51289d095732ae41824e05867a09a41824e0392fe1ef44a04e0184e225fc50b8afc9bff09c4560897e9bfb16f400d4dfb8b821b826fcc3eb06b231426fbc9d70206)) (q (ReplayFast.packedGroup 6 0x1e6c4048ba51bce23cc2d18b0289c703544f183d713b61f8c4dd806b000a03544f886cf16be03541ee840309c623ca3f1c0d513b61f8c1eb4acf895219cc3288dd88fc714842ae89c5000a03544f8837f13d227d456789ed0c8e1dec3f14b5f8ef61b8258ec67316392bbe1b98aee94db1b3c2ea85210ab616fc536855312de1b842fe80e1038204ba4a0c5fb09d716dc25a43d78d2a0dfc06a891313ea0f5c4c88c0113d213ac4ed8103070e1e6450a86910c2e1b3c32389ed0ce61bdc2e984b489d71a4434a85bf12820e0c3cc8a150c2e186c3258489137615bc58b84b487af13ac60080d506fe1a4c34a89131322278c4ed820f020627a44fa8cff070e26ec3cd879914061d44404871b0f8a03fc6f381370b460f5c6448931067a2f2c22e89ed0812191c5af83ba9797083c19e8bca99130f7458843d792c61adc4f684a907ad151624e854498971b5c1b986b098170dd46da44eb81aa244c60580d5132226ec03589e90c9625042758930981703544898c010aba03541bf86951322278c3e889e913ea0e1c3cc8a15181625fc4f64c0b8952302c1ebc65107ad302e10786cf01aa0dfc34a89f5156619cc3288941081211146e3838315b6280c19a8cee9803001406a89f0938b014402a8554908f2a6c37d86f90bbe167633b80b2864b30044de42c1864a2b8206ac0050d7a0b0406a8c3519be157c64487531316278435b895d18160f742ce45ed8d9e32922c5c0511389035651285ed1896001453b858b186a1af453a80d5080632945e48847020616b45dd4ca5886a1bec2a583b707760dd419782b089c71a5427145ed800a29dc2c582c10d7a056434a88ff14ea15a44c4898302062eec03585a30b5a2e5437088df03ea17b41fe8038989700142c58c3505821af44c989ef0d6e259453a8569137a289400289dd0206056434a891500d62eec5ca85a303ea17b46d84c0b886a329423680d118161aa46c583b506422bfa605c43515c21bec192854b138b014c1dd458b800a0b0461a858b14ea0f7451280d5800a29dc37085a30d76302c625867d178e2b8406a8bc88b17162c4e24cd58cfa2b82600c91517e327ac67f89dc97c729dc537459d8d261a544ea859d18010b065f882c10d7a1a4c66a855f17c61e6c4048565180330044ea4cdf8aca279266ac2c10d7a32262b487531369318e4ef8b8113c12fc635d800507be2f6436983dd07d60b041f686e1189627942e088f4858328941604be38d2a22641c18bf113ad0b0661a86bb18161c4c53a8c630d261a545f18c89121e0b044854c89841e190c34a806b172a13ac4944be38d2a2f8c4824c6387ba0fac62cc6cf18971b8433e8c110b261bda605c6bd000a24544f58a750ad237bc4ee4c01924e277a5f8c27512512f8e4dc8be19bfe26da5e5c45d08122aca275c269067a13aa5e4c95b0d6e27625e2c6b712bd2f0e5e189050c8a24425e1c64b0c8e26e25dfc5bb0a46332a5d6c5211b9e15525cdcbc717c223da5c9cd1d0aa1029e0538dfc96cb029c5e54b51814e2f12591c0a71b252c660538b22961b029c6a14969814e25a2584c0a71a912c1e0538d4695ff029c5f84adb814e2c1a394c0a70e5108560538214959f029c69e4acd814e2c62565c0a71595030605380c08023029c0084019814e00622e7c0a70b9d006e053801a957f029c5e44abb814e2b3a54dc0a717852a2e0538a9a9497029c57f4191814e0642001c0a70005290e0538acc946f029c5d64a19814e2c224e9c0a7149527460538a428767029c1d940b3814e02ca113c0a7044d27362de8c10938b254435b898e908f236c35b88f08347070c0e58599034520460f685528e03029c5ee8019002212ac5fa45b58dc237ec2db88e88b170f744c986cf0dc2267c2cb85bd087e237c1f38bd885eb165c60842c18b6a226209cc3e5071103fe0818b5c800b1ad42c589630d6627b40028913054e1a4c34a80ff020604e417a89bb13d2249c405879d058226446ba8bd90e021e566d983888e030f9449842c18d2603fc2c586b313da04e417a89bb0d2a2bd444c879b1012249c4f44139814e03fc08186b50b16258c35989ed000a244c15386930d2a278c32982c117b2211c4c8834f157e0b644dd893104ba27a41f281388b6b293c49342c18b160b044f140ff8b16276c07f86e30d661ad43ca84ad1a1103fe35986b50b16258c4f6800512260dfc4f189c505822f6407f8991054e194c1a782d91b0e0a0c1ba860f0a9903fe2c588ab13521a3c34a86ff041e10341ef80ff18950b062c586b512c61acc4f6800512260a9c34a83731aea0ed44c884090dfe083c4f4893107d609d4586846081ff231c07f80fb01de1f043e187c90f5627fc41183c5078e2bf411f82c10e021c242c488110eb216d40c585cb03a127261fe8dea938b162c37186b30d6a276c3ca84ad1b5e1f324c3c40308e925be29e80410a7d211e37f8c4a8fa303b407d882d11e51f36665877b8b7612d22c5c6b3186a001448889090d75035634a81030ef61a4c6f340cf819e035416f42478952294c2c984b4800b1f444f4837f13ea162c2958daf000a264435a86b30dc61a543ca87cd09b616fc07d824713c51f3632586950fc61a1c498855b07ba100c52389e311e61e6c07d87cc848f091c5a847e38d221a5429e87e30a7d1e5629589ed137615743ca84528fc7) (ReplayFast.packedGroup 6 0x3344898b511b2611d407683dd080624c4479813504ea00fc1c480730f3619644048b5b1375033600185ed115a001446880310d9e34ec69089e906fe2b3c4178a4b00fa1a544fa80cd07060e1c1ee80ed16ca05fa066c2b70f3228544e8407d800a17b4468800302fa261c066807d08ea26ec1ee848f07092b3e4ed85611bcd27464e88acf137520be55980308fc7000c3f180308d2300fc4204031800a17b446888ad00061a4c34a89f10d6a258c0a78a9d17b2375c49889e907ca09d434885670ac215ac4f189db1376123c0188abf130e20bc1c4469184ea000c00285ed11a21ad44b18a9d17b20f940a78dd7115a1a4434a8dcb02fa05e455f807b01da01f4489838913761e643258c3c9baf22b41148abf13f2372a4c3c0ed021205d447980cd130d27e6114821902da02cc15683ba806317b44f4800511a21ad44b1814f00060dfc1db83bb18160a9c48989f513a220c440489f916b600c411088f28063168c2d688f30806046c0e5803102e9372e45683b70776302c1568d5d1a4308a410c80b28bdb000c35e856d000a30d46e583d70d7a28942f643d796a60f5a54ec14f15f11b5637b85490c7119e62ea88ad161e19e44e984eb1bad144636a85db0ded000e28886cf153a000c4b186b71a4227b26f5cc8911e5379e290877b199612a468e8a529b9f15844f94dcb91721adc4674dc78032210a6c9c17902fe053403d80b2870b1a4c34a882f07092c260088b0895a715b453842ed8d9e1be2001c511000a2a7445688d11322364c0a78dc713da000c1dc83bb1b620dd454d85610ad6159c4ed89bb15a6278a001c2ed053e0a8c00288d11b8e27b40a788ad0ac215ac2b389db1376129c4f18ad3000602cc2ef83ae95a70014468869300f61a3c564c8f3021216b429a880910622e044f4468f843e05d4178c11b021e2102176c2a3000a23440a788ad05e201ec0be82ed0456278a176c8ad000a234415182f11b8e0bb425387d116c10bc60a7800301661abc56442ed800a23440a7808102fa2bbc5ec83df01a20bb412e8d3885df1a4c348861515a614e2176c00511a2053c040817d043e23cc06880b503ea05ec076829f115626a44e786930d1e1a541c487930f361eac38e88091b96210406a80d9022610244ed83c7078a16b40c381830a7206e4278802905de1c1c17682f114e5372e040803f1a71371e0a788ad054e0ee41dd8c0b088e01dc6e34dc9926209d44f44dc7959627ea6e2cccb1b6b148c25a4db1915a0ee41dd86bf1815287e1748a1e9b272a744c88d9312262bd44f686951bfe27a26c9ca9d1a5e14426c4c2ab0c792a765128a9c8007362c54d8002953b001461a8a9d1a79355e0528234953b001434a8b531166233c54e8dff119934f65a988bc861b07fc18646b980fa02ca288c5110d7227c435a896293f31a4c4fc46b98d722eae5d586b30d6a2582688c5bd1b711ae632780050cc215b435c466191a61ad445c4511800a144433089f1115a234435989ed18070a9c0a783b91816194c585c077054e0eec1dc8d471a222aec0ba46bf80ee35740bd8abb007e0b5a330c6611b922c2a330cb0b0ada053c39486bf0cae19842534b0b800a314c1eb49d18d222c2a288c51113e21acc4f6899112260014468837f0d221a5457a89e913ea0e0c3cc8a1513a215ac2b089bb13b62c2e325893a93a31a444e889bb0c961864244848f13b61dec68049d1829e2a0c3e8c5270969144635e856d0d76001432783d791a61acc46740d598162fcc42040058a221f441eb80d5000a27c44568d3d13da175435b8963086a1bec3548d8915fe27441a68c0294db158c2ea8b0a8a2303544f48d3d13da1adc4b188ad0fa200144f885d51aae05641bf86930d2a1b3c5368a5d13b62a6c44c879b1012249c4dd85630a2225026b7cd6309690b0636782c09acf0fac4974c0187be25aa5ddc98907be25ca3e8c7d118020f5c06a89e3115a276c08186cf1a7a27b435b89631ade26446b38bbb0b5a25a44794d6f81aa34f44f686b712c630043e889db0206278c347869515ea22645dd87930f3616b42d287ab0ea203fc6b78409087e2f641e38d7983ae135a6b7cc0101aa35326b3c3dd115a0b026abc0d515ea2642644c5bd09691f4664487d1180203544f686b712c6355621a8d4d8d9e350a644c7d118020dfc64486cf0ce62acc37b842f1a93176c5834c8987ae300464487d09a8f1ab4153863d1b0e138a6a1cd1d0df532261538435076a1aa464444c58a7e13142a14b9f887e0dcc1de4ac98bbe154a553c2a301651f4606a88ad1322300434886950d9e34f44f686b712c62bd442387d1137627a43228aa701da03ec4798b9f09122b244984aa781aa278c60086cf1a7a27b429589911b5e2bd445686b712c6211c3e884a7041e1a541c2879b0ea2057c09b8d1d0ab11f461eb80d50d221a542ae865f00fe144c4f487d109aa0e1424489310f3209d45534d3d98020354697c6cf1a4319cc37b8d1d8bb612d2063c1c50392078c06382369a3316f437044e386ee355a1ebc0d51226138c1eb8c0101aa05641bf89e90d9e29b452e89db086a33fc4b189bb0d6e158c4f684a91a3133be00c80110036007266fc4ab0032006c2404c898ce62b825e5c0190036004440747e3886a2aca271c0d5000a27c44f184e30d9e040c06a83d706fe1a4c34a89f5070e))) (q (q (ReplayFast.packedGroup 6 0x129c5b08a370aae1abc05680a30426166c0bb83bd1ab602120b6c4ff144a05b44f84aa78cbe2b2c57d416d82da289427f42ab83ca355c225416d93c605b41b584ff1abe05b427f82ab0ad6129c1b58ae7144605cc69d484d84fa12820b6c16d13211f8e03b811b034605d410980b282db05b461e46e78c8a27a2258c4851099068e03d821f02e905ce1bb87e282db15ac0b641718b162a9c1dd416d829e0aac25384ff02da05c435783730ab2171c4a588f317b210340d141718a560aac27f816d096205c45f6817301da053c25386ff076e0ee42048287053e252c4d488ab13da26ec479829d041216b40d185c70ab2368428c84850a6a00fc400880b100a20d453287cb0ec6208423181b90bee367c19a84ed19f20b843218af089630aac27f816d029e129c25886af06ee0dd41b985590b8e36542d688f289630aac27f816d029e129c37f83b707721f8c2048287053e252c4d488ab13da26ec42088f3053a01dc10485ad021205d452180b50346171c2ac85190a6a20044058805106a29943b18821037217dc2768cf90d2e1b9c57884b10c5533e637f86eb1b0619ac1e14af18d2e1b9c31341a38b5a082437f8a7d0d32068a347cb8111dd05b60a7816d021e046c60583b9053e21020b6c14f094e33e40b686af06ee0dd41b985590b8e27b437f88ad10822f6403b86c9081a05d434786ed03ea084c437886901661f2c56282a308c60cd416f82d70c86097457889e89b2b1bfc4208bd900ee1b24206817503ea29f20b6c14f1b160edc1dc816d0fc60a7c196817500ee01ec2428d95016533e667c8373105d33e60a78d8b076e0ee40b687e3053e0cb40ba807700f6255438880b289ff15b44f88e110ada13fa60aca61182a2ce260cc607091e33e430c44ff93c62c342b68c3d09fe0aac2bf88f30b5a15fc479820913da22ac4d489cf0dfe0dac2b58c19029e26ec6eb8b39076e2f6419684090d92112c1588c03047603b4498833d08c61f043e187c914ca1d744118d831b3e28826ebc36b07f60e4c1c881691bad30661b583dd07260e440b48c189baf2ce41248dd689ff13fc708c56d132113fe27f856d13c5383e36983fd0dc2382e2de8cee89ff13fc2b6894a971b0dcc4b88b8d076d13fe27f856d13e1307653b83fd1a221b8227fc4ff161b15b448944ff89fe2c342b68c3c961b0a742b686ff18392af62d68109148e1f0c62a8466948f27fc4018abc89ff382c37f82ab0ada15844ed8b0d159e15b42b089db13da22b445589a9139e053c37f83730da60164498833d04d20c9c204843b1bfa13fc05987c10f8619bc05a8a6513fe291c1c5835d06be2b540858e0d8e06172c39743278da60dcc1934e0b8ada2bd2193c3271c131b4c70487168d73013c35c49d187fa2744704c1970035381e48b83ef11b138161f688d69c0716f40e24dfd87d60cf422f4327877a0f4c19382b09bf70a9c0a78b389bdf044409088249bcf0cf44954c0398060e526ebc36b1b160fec3698c5b1b9704440908bf49b8f046c40c4d938686269a392c1f9040e1c62130c2610e4907462f981d10b4a1d82673c41719cd1c9639283829b1316b44018b5917d203d408382630e0d0c3638c89a70676119214ec3ed053909be57e8b8f08be09bc1864c018bc21562305c48f158a200c138860a92ab300440c460b8c322fa409986090c1625525f4c48f158a200c5f48b5493fb07fc2f949378b7a1952417c93707be27f2155c82f06d60aac1538c531672357e0a381691a771e541ca42ab8ad620bc61a82aa987b15844ed42ab86d6053c59c83b7055a0aac5118393072a300c1fd844a9807028c0f28175006a0212511c11102422102417c82f18a622b460149878dd613846478a23192920b65518afc82db05b4416482f829e15b42b0856b1296278c4c889f11226276c4dd8b0d105e261c087811b1816357c4204b0d8dfe0f745868c1d91e608240848b8b92622d9619e8c1c961b1bfc1fe8acf92622f644fac269159d0c3607b830c905f15b4489882f06e62f644f8899113c61bfc4a589f512622b3e57e8aa312a5281e156843b0779261e47983ed130d20be2b6882f1225274605381c4905f15b44a5882f1261261e4a5810913d227d45ad8a4f071520be2b6899113e2278c37f856113b60fac19e8269105e15b44c8833d0ad626ec2b089db029e27a42478c890fa2261c41681ca930f022425a86d10d621814546482f91e608240848ad6905b087c521481187da0e2a3f1c52902a603ac0f68da08f2b09ec13e88408d2b0ddc2948153102203aa282c8050a0a2e2a348ca8507261a441c846798c1e36222f6c0350086133a1c2c12b10590cbe19e892e832b0654075429b829e158469f8a070905068e0848c12826b004400d8dc6819b11ec25c40c980960a6a03ec21f02ed00c63298b0b0e52138c1dc4005854e0eea001c005000617b445688d1006227b435986b713e2258c21a814f076e0eec35483750df60cbc15885df164e02ca039c2a7161900c600285ed11a222b400180310d9e34ec69089e90fc6258c56780730ad626ec247882f087210bc525807d01da04244c388f30292100c06481a280fb17b445680030d261a5429b880b0f3a2e0c4898b5108ea0f743ca407386fe000c2f6800511a200c445686cf1a763484567852b0cf2278c4f48695105e10e4525807d0292) (ReplayFast.packedGroup 6 0x21a45ec8ac50fa50336247864b0b96104c19e8acf0f861ddc3ee8465058a08442f4828d019909ce2e585c713d2276c45589a9082627b414886470c0e09cc3d087a5158a1e3c31484a30de2185a139c6070c8e0a44599825706ca04dc0a085570e82128c6628629146609ca378c25d1a6907fe4f4841313b6101445589a9139e047444e87b713da07fc4dd86f10f4621ac37686c913a22f62378c83917b202c402e8287026e19443784839823a27420ffc413080a2274325848f03fe1e843d18ac510d61bb43e986c917b107fe247864b0826101444e81ff10de21a43e58ac50fa621e45ec47d38fa22fba0ffc48f0c96104c20288ab139e22743768ad50dde1a5c34c86c90d8a0e8c5ec828d06da21dc49887cb067a119433881ff10a11ede1bf84130522191c3038a0710721f044148b81094a1f4c3ec87b704e6331459987a50f461e3c43586270dda19bc36481ff0f9a118419e83f284e709cc55e4b1394ca28b45894bb986ae1abc5dc83a4962712a458982b3826e0aca69dc9131976104c44e826312950ace1d083a5050e1a6c56a86eb0b8e19a41594d39817e17da633cda90aa20e5c355865118cd34d66d483969a4f16ec67740698ac201a2517ca2f126101a62b6806899cb0db43698dcb05f101a603489e2961b0d0c1038464945f0cf41f7845e80d301a470845ef900220144108a65145a1bb45038ad50dde17bc36286c70746141c517406980d22c3213fc0ed13a101a62b6806883ff07fc13f406980d223cc65d856b082633943e189311a1b26ec4ed85ad13d2192c1368be899cb082437f8cc998aa119265dc03112c501a62b0806890bf217c59040698ada01a239fcc3513c101a64f1856d1226264439f806893a30db417c473f80622742034c89d00621cfc2b5811d080a0e644dd839304ba276c4d4836d17b227a4034893107c2261a44ec6ff13211cfe4c8894b0062258c131c35912620fac44e8dfc821b123c4018be916aa14cc13182730a3a1c2439f810c992b065c7014c678c7a18e41248cba97df0db45f783970c0a097430c4bef86da297a49bc9370dc12e2e6ee86e0959f123c562826d19322fa430c85ab0b4a1a5c6f88a2f0dd5261e325848f0dfe0cf4136845f0f821f0c5328ac517d2326430c85ab0b4a1a5c4c3406380c60aec66283a2957b126430c4aa1925a123c4914a378b9617242478ac50dfe18645f486970c1216ac2f386eb0ec2119464a83430e5d28be14684e0940f28b45328dd286c7104c206894e80d3192437f89cf135222ac4ed89e912c6123c3038619105220cc516883514ca1df45998d27165a0d8c1b28ad50cde018c0348e0c93a3104c4b141958a5206523e6c29108ca28bc3e283570ef2319c1cb46959b1a010c2a040318d2a00c44f8478184ea0e2a292c08100ee013c092839504f614946c644c7824a05ec1ca8dbd00a209ec6c784810a8105b6088814702f5016656583510296290c69a403180b2289401840799542048c241403182da016403c858b054e053c01842ab87fa3224370429b8246210203cc0590f02053c0b684c7010205f43e682a315ce01e42c5829b05560edc06a86af007e154c5928d38853702040a78ae7053605f41b988c114862aec069865f05c2135401f84a08f9b25c415583ba8f030164263808102da1e043e6482d80362fd2263c16d094e131a14dc14f0a422a8414d47cd829e01e42638ae70236120a2c5c05100a602a4055858b12e2112a3c0c147021e05ea394c4610f821f0c53289ff15aa0e0a02cc0590d2b05b435e44c7829e1ca202cc9e300b22642179c36b029e31843948d61010b0444090848280b302140b689ed00b201f61b5814f18c235845114059810a27b40b6807d00b109be3e5879d04dd01f62958daf19921f3202cc913129602144f686ff00fa23cc02c80ed0236043c60588411bea102449882c787d609a45638dfc80fb276c4a586ff10590166489894b0dfe2b3c0b6805880e3123c4a3405987fa0dcc3698059029e1a5403e8a37140e0154059821f02ee01c44e88482810b02144f1426f87da09bc130c26106be2fba137cc8f0e4a11846c98466810b02144c84079829e1ca4630817b00f2129a042c16d010a09bc1798123058d0bce30f816d098d0b1e0a785210b3634341db426f810a1bfc69d8125023e244c5c5894a810b33940428bd9081a276c48986ff02da053c137836b0afe2ce41db88f3050e0aac498862d041205f419e805708c61f144f487790c8e09b4163426f881a1b2448988ab1352273c07686ff12962bd45c7826f06b627d45de8abd0f2621bc0ff82110236043c3d586eb1b06027c4208add0cd61e0411d82f299cb187c0b68373029e1ca46c58b8d12e20edc2538017001e0aa4124843d01661ae46b58ce4810b05b4042894b06d63182042c61f02da276c55e814f010a1ca4630817b00f301e42714d3b82da0dcc630c14f02f605e40658a42898f053c2634b8b91e608241f6894b01da2e2a61ec97f13d1131e5348521094e154c29f85410b26131c2f081e702ed0c9e4e088ea80fb0ff41b986d300b2021451b832700aa01f2193c3fd064d09be1ef835b0f961e743da826f08c101f621e843b01661ae403e47178da61c5c5f6c19709692bc62e48c60957b1bfc48988f3105b08241f68abc8b371abc2718b6089ff20b44634085829e)) (q (ReplayFast.packedGroup 6 0x22fc46288c30c962fa42f787c30b96018a3aac727116208244668c5b11720be437f86470f1a22d2393cc230af108de01888d0839300ec2f681c90396144c0f0823685f31024209840d117220ac1b58a61076a0fec17c839101c2092401f88428b67017c0174317862e189a037c53b0bee059405f8c21096e143403787270ff51606369858089df1d543974009801226442778591944a23fa2c4caa5124d13be0048031117a26244c8898d19fe2eda13cc05f02c9024e28e87e68013024c018802d1192275410786ff09de20ac5dd86c9081a0d6c46387c10f861eac53289ff15ba1bac18a86651332226c4eb8b8f15fa099c13c80ef04ea0022277c9d50bd223ac1f680fb0dfe083c4948b65098f28944854495891e186a20bc33d04d22b1c22e42c78a3614740c5402d806200b4163809286ab0d7437042c79196277c512890d19fe098e38989b483bf13bc2c485b2805b024c01886ff058e040c1078c1f105600b4209841703be0f741fe83550f861d2c40f846704c62d740b28af7017a269c3a1849511ae2d9425eca2511a90d5608189ff148e2cac2d688d704ea23ba0efc02d082e104c04982c70dfe083c60f882b0da6040c01883551af6291c3e1874b103e119c13181df16b912562d684c686bb2f742e2402d858e00c401683dd06a900b610781030dfe118462887c10f861f1434d86a106b20d741af8a6513fe200c3a686ed16922cac1d4826316ba172c01681d486ab0fb41f588d701260d54163447d892a14ea1aac3eb0dfe083c60f882b0da612f2163c093006211f4163840d10561bfc1aa83fd0b2222d21aac6ff116a0d542c8c8b11aa208245b2863086ab10342c8882a858f024c01888b5058e22c41aa83fd0fa50d560188093116a0d543e9c7d3117522263c487b08fa71bfc4fa8630858f1bfc6a882c70c6328944594355806211f437f8591116235442d68355148e1f0a2c8c6d30af31b84292c5bd02690b6e15a82da882b27fc5bf4093806223444f189db0a4a16b42d589e915ea36cc4f186ff041e307c5ec86d311e60ff408188ab139e0e2c56b879b0f32280c3a887890f8a05946738a3f017a1024209841519b2258c1b98e0907a624c442082e3003e024c1844525806223444f189db0dfe040c10788ab15ea291c3e1874b103e339c51f846716ba104c0efc1df0e86131e0a1827386be09ca23ec3eb006222d21d4c47d08f226645a488be84c7012444d80ff10e100c65a98030847b065c6dc40f781ee338c444416b95b2348a034c3a9166500c64f8857913c601a451d8030809f148c4b64031932201a451d823d00d200c43e981250a4227cc2a0853f0b76013c1318bd1098e0dbc6d48553138a12040b5827d11fa164416b84a70c620b82263c525098d098e0f385e0809f04940bf8179009e01dc292814904c508f64a5806914762bd43e98cbb00d2104c37f81590a4227cc4d488ab11e608245cb86ff08260d543e08a2d19ae1f2441187c313fe348c507823d005603b407987030a7e1d042d189fd02811f4e2b080688f8f05ec09b8d6c8b2305fc69980d1046903160a4879480d300c451289db13221f4c0348413113a00c40ac898707ba10141fd89cf135222ac4798bd912620824364836118ca1f043e38a2d0f5629942c8805d1a962b7402d818505ca0ba417581410e821d143b087030e660244284800106820312034c94b0fa60564034893093fb172c4fe410d88ca17dc189810c8d83042c24c8a2f149e14ea034c8ab1352273c209889d07d627a413a8d230f261e6c5018a2d14ca20243e28cd708be11846748a3306820ce407b851d0d8213bc0344a3388be33a41a0833917fa0502139c0f704e508461088465018617da517c10b19a514065428ab50a022092503cca9072927364028a89154a14ca4c3ca8514460e641c983710f29222607b8c9a90f313ec27c86ee90ef14c4648861a90a70ff464a47d3997615e6018856d0af10d1646d8345080a1cb413d827d1075179e10483ef08c10d1646d84050e5a32c2034c5e718d21bb2018c0690d7a278c1a28991068a00c2131c36f090100c6131803100d2252c09287cd8ef636d429f47b78ce2138442885090e6d0ace54184a905651e462dd8c088f1b0cf442587cd07f62f62131c9130dfe32ec2098262833f067c00b8ce48de314740a046c181ee2222031c20908ca2c3419d87190e5e11ec03145ef891e17bc6cd8532833f1b4c1b683fb19ca0e44127824b0d620f4c1ec852703d6067a2f4c3fd0da61b842de88528bcb29c42534557880a245a260c6e10b7a2dda25ec9cd0dc100c6018834580d21af2139c51d174500c6018899084af0a4460241ff852202c2018c0311225043606180cd813e1e441a24031806201a465d8159021a0334498410d913a104c51740638c96362424787a10fba018c25e40cd8f92208c44e89db14ce172c2e382090b5a17dc2d387c30f82104c4d489cf067a0fbc06689ed16263432066c7c310061f0451684131666095c350836510ca14cc0a0866b09d21b02018c8f3122600c465d89db1a76101408e806902b227a40ff85c704e6187c06689bb0952319a066c8ab1352273c1bf8413113a192c24780cd0f421e9451687a3021a1c6c3c687c110d6179c2f28a3708ca0afc26040cd891e192c2e389a9082622745dc839704ba24c44c380cd07c2) (ReplayFast.packedGroup 6 0xee435885470d79001e41586ff041e0fcc4cd86c914fa172c2e484f901da04040788251061a207451687ab14ca001c375430d841e1bfc2fb80ed18b603c4080882b07e61b2453e823991ee247c37f820f08ca24644cd85cb0b9213e419d830d0e661cbc3ac818b0faa0d842e584f90d921bfc11c8d1f0e0e1e843d287a30f5a1e3c43587cf19f2183428384a50c52191c49643f38d9229f42e585c909f21f043e287c9145a1eac532874d10461bac62f80b901da03f408080f1000e09465428399072609f41b887f0800f316c364891906c202c418c872f0472001c26e84188187083c37f84b708ce09fc43e8251018602f453f43299982059213fc6ff0b9627f453e881f10062e1a128c4b708ce0db436983bf04a20e4c13f8a85072200fc3f880e3065235fa13fc20f0dfe0fcc40e8827103e28b453287211006059448f853b170e009c375831304fd0fce10786ff15ee17dc05c8a3f11ee0cec39b87330e5e1fec3dc83f3125a306c28684d9184213a42768801101616cc516823884a312dc1b686d318b624842c5803f0b062a145fa80e101c625c412883d88b07316c490803f08ce1bfc326881d104e207c53287cb100621e451f8b870dd6160c18980cc8c9b316c490803f08ce083c37f8af7017228fc47b8583877e0cec39987b907e60694098801701c230d45c640b98bee2bc43e087c30f8a2994401874d0171119e1b68466808f0124023804b1ba114be10786ff0b9627f409e8a7d103a1a6c50044b786da083c37f84650f821f0c3e287c914ca200c3a6882313fa17dc25b80bf08ce05921cec0f1020221e416682c305220a241ce8d170e0e20fc3f4864d0d8a1824351852f0c3512de2fb8af106da119c05c427f90f209fa05ccc5f10f2059429d8c2108f202e2233c0ed072509fe39782399232031c47b415b851a0b0c0ad83a0818f3314603408b811610342048557018e16b45ec88f317da35fa063c93100c6022c20684130812155c4b18bd91afe03a4489833d018d03a61b589d101c61a42063cd7f0302083c37f80e9018e06561f78467147a06d2074cd7f01fa031e5f688f28117022c47985ad00c603f445589a9139e083c37f893107de179c3e087c30f8a1f24532875d10061d3441181b90a76059457889fd0bee13c404680b9896e19b2045c0630172168c498808b10de1f2c51f83e113622f62045c557047202e42d18195126226a44e785a50b56018c37f820f115600c406386ed0b8e03a43e087c30f8a1f243d587850e9a208c0e883410d862f641f0830b060a022c05b82eb05d231e40b240e98b8e03a20cac6c917b212d41b6819b0d21031e49889e90b4a16ac37f820f115612b42478583032a1bb42e387d10aa6031c3e280e98e3e28fa063c1371352273c2d1874d02c6057c03080ed01e214b464880c70ed603a41ab8690832b27a434b86990d922f6425a836d0c36066c41887951012327c1cb410d8da2304205cc0630dfe083c05c886f10da1f2c41187ba8173018c11c8557021a02e4413881f0f96200c51f893107c22f6437f820f0f1a1a6413f853481731bfc43c820f11562bc44fe85f30bee171c3f587c30f8a1e14401874d135224c405c850909da308408080f10d862f6436483e10dd60c2c1848313143d02e64d486ff10f2083c455866d017e030c05c816502c603b409b819517b20f84185419586da06543b047eb841e1bfc3ddc5f30b8e28fc38f89308ec31e541cb410d80c61bfc107810d104e207c3e58803147e24c41f08bd90ec21e363c68a7c821b018c4558239056e002408687c513d2123c4e6478d8b8e1b0a3b0c6990a66123c4f4410d8dfe083c2f989a90bee141c2e38879034a28fc086871f87c22f64361c77f096908e611c8912821b1bfc4fe810d0d861baa11cc063041e1bfc11c88270f963322361c6c90d8a1b1c1f987bb0fd917d63258be88473018c37f820f11562bdc578878d0f821f0c3e287ab14ca2b143a687791352231c11c85a30b5627a40e88381020203c443b41d1937626a437f81d10b8e1f442fa84b512621dfc2d08bd903021b241f083c90dd60bac18a83c28beb26a437f86a50d861bac67c86690fd627b20e8caf70bea1bb428686c503a21fd211cc0630f1a1f0453287c50ef2231c4d4820f0dfe2bc457b88ab13fa17dc11c83430cda1c7c4f4423980c61e343e286ff041e17cc2e385f713fa1f04532874d0ef2231c4dd89a915e22bdc45589e90e3e19b4032820d059a0b0c09b86430c8e0a1c4f684a90472062238fc4e9139919b628687f50fe61d8438f86c50cd9231e035893113d2227619e89028fd719445ff478d80c61bfc1078cc88aaf1e3400485570fa7289447c406f804e01ba3bfc5bd0efd155e0318009128a1e343e983dd041e1bfc49f88810aae23642d687eb196e226a3f5c0fd0e961d343ae88030f8a06e429d846708c2323c642802909e20cf466845578dfe0ff42ab882b067a10343f587c50ef21c4c49e806b1206251a3e9c78d00c600244a287d311b2251c60d889b8e2624f23e9c009098331bc260478d8012252a3aacb6b0261018e0188009116e08dc31888cb0bde22c42d6806301da16b4466871319b6230a393c6d3105517be202872680c7232c37f8063080a0fec11986df0071018e17c88cb18b622e4466872711621d54467864f013a232c10486ff10e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28944f14007800e00e4495826d13bd00e637184510a56002401c894b00721b8c228852b0012001c3e9891704da251a01cc2390072011c04d800704ba0e6401c8047011601bc01c805f122623cc54288e280df011c11c803900de24c202fc047007208e402f809b880a24c403788f280bf001c11c8039008e09741cc80ed013616ac2d685a30dfe02ec10788ab00be1f043e287c90f5629943a68823169e0744479405f8dfe017a04dc6ff017602e402fca3f15560c04498404780721b8c22882368073001c12e8039008e0e441cc837106de017c0938a250ff1017e22886e30062083441580390c62045425e4047841a20ac01c84510dc600c40c58630807308344158245022a017c106824504f220ac08a820f0472001c12e86ff07220e6435486af06e20dbc0768cb10136315c02380c7026e00e409384830ab2171c6bd85f28073083c37f8047018e2bdc07680bb000e114437180310a5608cc0988039003e168c614810115021e9a13cc239000e097437f84510dc600c4295892119560f740768a3f017602e42d18039038208ca122c4510dc600c41228006841b083400342398472001a122c4d1119908e6206825d17b208461b68d6a841b0db412e8d6a82031bfc05d82bf01722aaa003c6e308a214ac00340e38092376a063c20f0dfe20744138a2d14ca1f2c3908aab00d21bfc1a1833b041901a6080827880c714a40a98552800f018c2ab8007042201a40718a25018d038e2048413081a2574066c82b06d61b4c1fd8d7f01c60f4a063c90d01fa080c49583ef067a11743e2874d169e098a04ec03f145204c2034c211000e155c4768405013a01a45428d7d0e6902762028409082610344ae882b06d6316c3698cd9019a0f4a034c007121a155c476821100c624ac19e823912ba383c4ba89df07c20d8403489e10c9e29c4122820b03f6031c035809d1369031e44f899d138615a44da864b12061dd40638a2d16861cba122c45d0f8a1d343bc8569048a01ac4da40c78eea1ddc5168b57018d09160b182cd058604dc143829113c22cd44da864b13bd08e6486833d13be1aec35e86430c9e15a44f089b50c0e01ac2478c3a8423001c4f141958e162e1a003c55700c6001c1fd81951056062e02f81158b5a03f4206820f0dfe04545b4405f880a21d447088e70fee0fec415840d0d920f7410786ff08c21f043e48a2d0f562994411805b0dd62bc410888db06c20174058813b15ba0f1c18c824105d6062c3ab87590eb61c1c39988a10202017a108c3fb105610341ee84610f8a1de43a68a250fee101446a833d197e01ac61286bc832b155c003808b00c5025e1b5839504fa09ec3ca80d502a614a45b580eb065a368a045c40511e624c44bd806f8b5a03f410786ff0421001e0458063041e1bfc2ab8007012e1024209840d105635fc0c0823901fa16b41f78195036a0cf43af875d0e9a201440f816500de14ea11cc6d306da35fc1e980c301c7316c07180cc812f083c37f809701fa16b4108c5e7022b017c05c4097841e1bfc108882b0d920f8423087c10f861f143e487ab14ca200c3a6882310f2016c578809707360dac62d892101da057c09b84d707720f1c1e482490d420da4175809b0a6a1d1c0a14097841e1bfc1f084610f92208c57887c50e9a317c36487c114ca1bac02d88790f5628b4061836100ba02c456e83c706320bac04b813b031605943ac875b0e66017c05d80670472228204bc20f0dfe0f8423087c10f56030c1b08add05d628b405882410d9229943758319078e1f244118af10f8a1d3462f805b10f20404078818b012e1d5c3ac85f7022a1c1c399850b0473240409f8994818730fc06142118dfe1b4c4e880ed144a056c05d820f0da61bfc19e84651af602e63e48823041e1bfc13f80b8841b21e460380c70d36109208ac20f0dfe0cf423287c910462bc43e287790e9a1f0c56287c114ca1f2c023811500ca083416185f71b3e04dc14382910a120e744ca8b351349056e49b88d4822b14bc107804702021bfc19e84650f821f0c3e28a2d14ca200c3bc887902b61cbc63f80c681872e2c46d40078116155c003840908261034415836d0da60f4c6bf80c301c62464066c9210b1600fc1258bf48187316c48c40bb841e0e041a1874d1b6d025e3d585a50b5616b4076810101e214b462d809711421fa4383875b06ce062c122409b91c204540938476800f00c400480630aae022c00380278b4604343704007841e1bfc061882b0d9229f42e48007004e017c05d83290421017e3e287c90e9a208c69c8164804f1bfc107809b01da316c12888f700ca0d0c23287c10f861f143e487cb14ca2b143a687791046058c2fb8d9f0a12246448f839c800f21f4061882b0dfe083c1f984650d9229f42e584f9000e017c40e8827103e28b4532872110061bac0b2815f0a760c4c01384790e321d0c11c80cd1852246211cc39b1bca050a02fc0c310561bfc10783f3133611943648a7d0b9613e402f82b7061a08e41a2430d84a22a14490803f1965017e10786ff0bee030c003882b07e611943648a7d0b9613e4186805f11f608e60668313061e1bac52b80b080bf1bfc10783f30d9229f42e584f90dfe083c232833b0e661d644cd85c912320d8462b813b031608e402f81650e9228b43d58a6515d90c36086892118b60dac61c8249049e) (ReplayFast.packedGroup 6 0x9dc38187410281069e0fc87250e861dbc090c6f10532090c3b5410186c22b741e382e505d206140c1800108ba1c940d4876f0e0e090413b830b0f121e92000c36115ba0ba417287c10f8a28b402e82410eda1dc4381809f020e023c13b849900021c5207ac33313da001c08a83fb17b2101447983dd03162344080896306c20ccc498833d13da273c4d488ab000e178c4f481210f5e1ecc3d587ad0f46201438e87c110d201740588b4308ba07e410387250e66027c3a18817109e1bc43b586090ce21bcc0d3818501ea06dc28685a90b99069e3788d1f020e126429b4121866624c44f4826d06c20cf44e789a911562b741e382e505d20bac0c28183030e048434e81c7040e1c940d381ab035229cc3838497156214e20e3c93104da0cf44e789a9115611743e087c3145a1d743c280b1185e347c2968a7282430d841e38183030a2b74174833313d209b419e89cf135222ac00381c708ba081c09041c786c226a445588d10f821f0c51687e700ba146437881370e82159c54187030e1a26ea05dc4f9089502161998007022a24c41fd8bd9080a23cc1ee818b139e26a445688ab11a214ac042896306c202ec489824b13d226ec1ed87a100ba02c414b8295038e1ebc5448b80838f0f6c3e183c7030a060c0e3845d040e1c9414782770e0d071e30383410e662e043a288290de21f9a05dc11507f62f641b08931080a23cc1ee818b139e26a4455833d1666212c3d087a50f5a1c6c56e83c705ca0ba40c287250e0e09ac59789e8810b0ccc00386e308a202ec042891281770ccc003893108a227a413686470c0e0dac0e38619091e26ec2be80bb18c1071e08a8931067a0f744148833141a04541fd8bd912620cf40ee87ab080a23cc1ee818b139e26a445581f9040e27a4303826d02420d9c1b481c6851f181c09041dd85ca0a3c337873a838f09b438c87070932023c546412195ba0f1c17282e905d606140c381a90e5e1c0c53984971519031e199894b013604844b181c70666001c08a83fb17b224c420288f307ba062c4e789a91156178c0ee82890f82031c230845f03f20ce439b809f103621443b882f910de1ea43da824085f31bac376867109be1732144c361145a1eac53280b115ba1bac18c8665048219c43b9885083bb0d844a987c10f8628b43d58a650eba01740588c1715ba0f1c37586ed03ba0a243328185030e19c4270884910a216c404887070e6e041c10381b8838f0ccc003811507f62f641b08931080a23cc1ee818b139e22b445588d10a560be4489824b13d226ec30383db0f861e84434846100ba360c0e387250e861bc43f3882917010be61b08b7912a507462dc84b482430ccc468894b000e1b8c228836b024207440a78b4b0ace318459c832d0176112c253847883a3187c0e841218666252c09080068137026c20986e30b6610345ec837308122d2c17c409b881a2f6420983331296234404d89628b6719844b18ad31755163615383bc8b17075c06d80e281d310242068bd901d235fa066c6e308a2102420680cc8b07004441642f991a20be445b4039962a04741b880390731155e67683988a5f214c25a424186c21b2412080b08a5b023c2d88107037114360fc850d18d229cc28d87668a1b161c39b881b0b9903e648988d1130e252a017c0f9005d142e3228c18848f157412342578d6e095a106ca250419124e325860a805f124c017450989f61eda27cc1ef1805105e1f5841685571b4c15540e987f603a223fc47f192113a600586be89bb002c585435f8006223a07bc35f01ed13664e485e889af002c3f142578c8e095a20dc003083505461bb815089a715dc47e44d180a236aa25ec00310b512de001885888f3159c5f24237823a08da23bc5bf1a4d119e2008a8488c70dac640445780a2055405941b78b6202440db409b86e610244bd8c5b01360e42212c20301fa057a20cc6c50d8e065634c819487e70d6444c43ed8da60fec1b683230dc216dc00c801100360a040988396879332dc59e899a86c710241b186d31afe1b842cc8c2c873b0c8c703434597be2234520434399fa248a199c753000d0ca61ef872707ba0fb42da43238b82160218fc4cd06273564269430d8f8a1d343bc8c2684830f141208298859701ac165402f811e09dc030802f18810c064038a1517010bee1b583b50772365c07087950d220844202844b02620c8c019c03305ad063e32f8acb05860a8c16c415182a2063c07542c38cbe2b2c22b80b281ab2d1406a427f8ba212d213dc57d0102053c0bd405980b22ab205dc115071e288c1b5857d0a1e25043718211029e175c59c80bb076d096e17d8332841b194c4c383fb0222288c1c6820d0542096c18f82d884f336fc687424b8102197c6e1884d0cbe02042be82dd05c20c8456589d3029b05340be42458dce27b211cc8ad029e2d846d88ae70a52121415189d31ab908de0878dc6841b1a943078dbd17e907460038b4d13da04062b3807c810b0dac2b3814f18c204045738084818f0fbc10380c683171b245ec812187f60456275868682030dac2b3814f18c22d842c58ae70242044424240c78682118a05dc2a9089502e632f8a968137288c369824b07a5022e3ca891280df235413e880c80bf181c3238c32808300cc0208ccc808f163428e818c807323dc13d827d0fe1001e01c8007121a)) (q (ReplayFast.packedGroup 6 0x74c00082e50b1502e62ad80b8838f0fac13a872882f30dac0bc41a7867a09b45b6419f910e366425c40cd880a35f43968a85108900265128009019a29d448540cd86661acc061cc351221002653a80c30ea603340208451041a086c10786ff033e2f640d38943000600220d3cc1f034d067e106821b0dfe071c1ee819e8437277c4ea8cff1289071e36986e104360ccc0018947128a130460d88d8818729d43a980cd0082088c0e38bd901861bfc4ea83330d661cfa061c22300d6030c4eb89d5041e24a40e6c3e10361030e035833307921acc35a873f041e0734061840511b5073661a89e717860732111c9b306661acc61a89b8838f1b4c1fd86e104360ccc35981c70dfe1cfa10dc06b13ae275426c8929064e083c1f781b0838f01ac1fd86b30d6a1cfc10781c70d76190c0e641c79232071c1f780c2839b30d419781cc841b24f44d980030665081e1348b7a834f245c1f081a680131b8c004894283f309c43258c4d03bb09c457e41cd861a11920e3c95f036224620dbc011093d06c619e8dd5120506ae07d8b7a819b010420680cd17b106a62f28bac819b289406681a9127a000c1998a75136506a606681ab0dfe1b9422a845914ea0ccc4a189d712162754138864b00d60c8c16681a911d506ae0668413081229d43718451033e06ac0018329001106ae1ee893506e613045fc839d06b9067e3718451033e000c0048333064632e44eb890b11d6190c0358203022624a20cfc19f122d06a607d8d0b0eed067e0cf820f034f23e44a3864b00d6044a0cfc8f9128e2514325806b02260c8c10188d8819b104c06683fb06c5062e2ac8a5b0b4105e652a869082a70adc6c282a70ca6054c22b808b1aa5044e1368112813f104c04f8a3e82270cf45b8409b92de35da042c39907220dbc64b4041813602144a58dc900810366089829a80830214468809b1296000c3718451006201042b988ad0b7e29340bc80d9024202044208a9104362a9a0bcc08511a2010404d894b00061b8c22880310b7e15cc06c891302f2258c1ac84130f9a2a44076811f03ea23cc62a8a9e82f3036404288d10082026c4a580030dc6114401885bf0ae629340908841115a1f3408a8a91023e274c0b382a9077610ec20341218246151206cc09b010a252c02080030dc6114446880310ae602e62df8dc480b3010c2404041810a026c4a580030dc611444688031115a01044f680591226194c06c857d0a1e02e434684b5159616dc10d8b0081b3021404d894b13d236cc04288d10136252c00186e308a200c44ed804100b2244c0bc896308262bd44f68653115a03643c98a2d14ca12dc14381210316181434b863b0cd219d437989d30b8e12d42db85fc8317026c042894b11a2000c37184510062276c57a80d90f3228544f48495137505e64f68567054e053c6d84059810a026c4a580030dc61144468803100b226ec2be80f58a1e12d42db85d10bf502e6456867513a613ac3014059810a026c4a588d100061b8c228803113b627a41388af501b21e6450a89aa808302144f4809b1296000c371845111a200c430f860701ea01044b18af501720164040865f199a122449882751552348a02cc0850136252c4ed861f0c0e2bd402c40b9800611440188af513b615f402cc9bb048a123c6d9816a8083021404d894b00061b8c22888d1006227a407a88ad024205e4040865f04f602e402084e300b105e6090808511a203d430f809b1296000c37184510062129c11c4121810a234404d894b00061b8c2288567006103d604288d10136252c00186e308a200c44ed891304e22bd406c8dcd0f31036657e838b17b203b408488f3044614ba04fcaa31a45021606c8a3b01b2021400186e308a2027a042c09b010a250a06cc09b0c6222dc06c8a71119a048446586ff00060ccc46488c5117e21c446780f50b8622c4137883312fd03d60018333119203d41ee8c748243000c19988c90652265c07ac8cd056e2f6c46288bf10e225fc700883311761f2c3ce878b13920e2c45888b504c20cf4617830b134e06c422e40d9916e000c199855f1191031e08b8129108502ee3038dc11665026e1bf80850dc6114405d809b01b2276c4b181250d6a031a06cc09b14760dfc042809b01761b8c228895b0d6a027a05dc37f010a026c05d89db01b227b42b0807c81b3049437184510d66031e01885730f9902ee04d837f010a1b8c05d8b4d147627642b682f281771b8c22886b3013f2d34018409b86fe02144648a7511a102163718451010a1acc35a809b1296234445689ed12c6053c03e856b06d636146b08b39076e288c156857f033e02ea04dc0850dc630d41eb408581360ccc4a580c7066602144f68007022a24c41fd8bd9080a23cc1ee818b139e26a445688ab11a203d448986531bf6258c1b080d9066a0d0422d8339034e1ebc3d1805d016204dc14382d905be0e3c045807b013e073405986750ace1a345e885f902f1027e399809f0e8a1dc409041a786c22b741e382e905d60bfc0c28183030e027c38c8a730ee21c1c2d88241020e1e843ae81b881b30ccc003811507f62f6446889ed122637ec4b1836113d224c420288f307ba062c4e789a9115a22ac08087af0f621eac3d187890f820174058845d026e07d40fc81a705ca0a4c0d480d90116159c106817883530f744d488ab060a) (ReplayFast.packedGroup 6 0x1f043e18a2d14ca2b1403189ed0c0e185404d86c901c602c204dc09f0002001c295800912c6010420986b501d2278c37f855d12620e1447985e70f8228b4532806313da181c3e18ac50eba0fbc4568daf013608ec68084b50b0a14fc0768489041e273c45589a90c36185413b80f5027604f438787090e0e1d640c681b5036616bc18187ed0eca19ac43240f58d6a0e941d0869b01c7188408c40638d6a36bc1594009813e24c404f806313c61bfc020820f000e14ac00484db11e627a407180f5129609d427f8bd906e612d429188671bc2171c20481c681eb027c00488f3000e00042ae838481c7027c4f186ff0082083c20283fd12962f6413a84fe80c7027c003852b0012136c47981150002001c2b7809f0f9a070454840098012027c07480631296278c37f8041040603ec5de8bd901c6001a004c09f01d2018c4a589e30dfe010410180fb177a2f64003800102b21b8c07a877b06e61b4c2958daf022614fc4b789590011018e04f8931013e010410181a5000e0fbc07a806302e71dec34341138a5636bc52f4063813e278c37f839b000e14ac00084ad0dc625ec1fd846117b21f043648a651b5e114c35986ed0b8e018c2a98155033a040627384b481eb001c2ae800081d3027c00380010ade03d2016c07f1225001e04f89db005a027c4b1809f00021ad4003850f022a158c089402d813e276c4e789a900020104371845102e603a40d3894b000600b40818af50bc6143c0e98b2b0f261e6c5018a6510121f1408088f30b82180c2fd893103ea171c20b845d12260cd432f868d0cd2106437941a782e6027c4ed800100820564228836b020223cc2028115000e1acc4f68651195a12a433c8c8911c60722080c173013e276c0008041040603f40d389e3000e1bfc2d686930202141429a41a78002027c0b980f482271b7c13f85fa82031acc08989ec81d3027c4ed804101d2252c0e9810115ea2caa080c041013e10242068bd906e61c5c479879b0ea2276c2128137076d03a62068bd90812027c4ed80410dc625ec074810082e7027c00081730dfe158c4f140e9881a2f6404f86ff13c601040ac80e907d905ce04f89db000201040ac86e308a2069c1ee81ed12960dac08a80070d6627b432884a90cf208340b988f2841b0fbc49841ed813e2bd20d3c09f13b600043718451034e252c00185630059074e6e4894a834f027c4ed800100820564371845106d6069c0e988f3080a045400386b313da1944254867902e73224471817303930e5c0e4884083a7027c0008041040611843e188030ac6278c6678006834f027c4ed80410dc61024206897b17b2040608a8d7f13c6001c0f686930dd2040407e8c12833f091c4f641198dd61bbc35985c713da36bc5eb41138952194418f40ef88ee1b8205cccfd1255027e389800080b725bc66f853c80130ff4097801706f618443584001808200244d488ab139e26ec000894b000602e45ec840d0d920f7c1ad809f13c6083c37f8a3f0f821f0c3e287c90f5629944ff874d10460f1c56e805b0dd61bb46b280ef0cca0c542e488870bee044c11f8afc82271c1438385af0fd1027e004809f022902e6004809f01c602e2080c6c311e5038e3698b5e81730024000894b13b62bd4071409f80820024000894b000626ec45589a908a20f7404f8bd9081a1b241ad80b913c6083c37f8a3f0f821f143d58a650e9a0f1c56e805b0dda35942e480ef12620ba420381a50e0903be07780db02bd02e66848100813f044c0048001129601041fe88f301f6080c498810107ba26ec4f4827507161e6c3cc8a030ea228543e280b913c6027c51f815f12c6102409b83730b1a27dc4f64113801200044a5804107fa23cc07d820312620f744dd891300d6081a080c0090002252c4ed83dd01c726ec020893113d2040c13a848f07161e6c3cc8809142a1622000c00901c61dec00480010d0d038e071800102020024020815908a2276c00386b30d6a08344f6896306da0a9c5b5869081c700244dd8041122601ac08089e30dfe083c37189e90c9624c408981a707c20fbc2048bd911e635fc0f686c2812f038c0a182e50e820f141b387028003002420288f312620fec5ec897b07ba01044dd810113c61bfc10789cf115626a4371845113d200042f381cd0f821f143e489130e9a1f7c41185a7012e258c35a819e812f025c076812d0232057c420813715cd067e3648a650dfe1bac3768a2d051202c402e86451b06188c33582950276067a000c009080a23cc49883fb17b225ec1ee810113c61bfc0004101801204546848009008226ec4bd83fb17b224c420288f3040627a40e689130d920f744e788ab1352056422889db091e03f408083390682074c2d1853b1002202c3d5876314420d9c4d1420d8dc61acc35a89ed12c60a9c17d8096820303f42478203039a1b2422e87c10f861f143d588030e9a14dc21281650d4201841e383db078a060c08082e91359074e4f489db091e0fec5ec86c9080a23cc498897b07ba1b8c36e84b50a4e17442d0818103a6258c1b083c70f5e1ecc4028a890e3a14dc0d9869d0606186a0e9c36b012e1ac417d82a7053e18420e6c06b039900060208b690f8a1d343e188030f8229943d5800913d2080c36489bb139e22ac4d489db091e03f41e4842502ca14dc03386a10d2614741e283c707b6))) (q (q (ReplayFast.packedGroup 6 0x14ec5d28da709121a4c4dd807f005a133c04c84a3007634dc31540b78dc212d429385db0b421bec1e78ae3002e0ddc3088c7c804334bc4b18061013e278c2d689a9139e03f4101802513da1adc08c845d0f821f0c3e28a2d0eba200c3a681b902ca008405b80090d422e9208cc061013e27b468e84b50a4e000453b86f70cee19a437d89630d6e278c2d689a9139e22ac07e8203004a114408c8bd9089207bc2ac84a3126227a419c83410c0e055c3d087a50eba1e3c51082950c55055e1b086b701fa0e8c004829504ee126451089cd0ebd046619a8061013e347425a8527000229dc37b86770df611440d28115115a05641198a8b08861b7c33f867d1262066c62a8157122615642a984a7099600b404c800f00760b6a08ac6e1096a144429385db0cee168437d83cf15c6066422440ff9536045204fc09f00c206940008a770232297422384b50b6e03fa08cc43f1add03fe2938b1d0baa29b42d084a71b420672053c5d514ba110c58485b70a4e16841e786e0813f00040ac8a77163a12d42db8a6d094e074a030c119013e0184618802511e6040c51288d5082e235a030c00114ee018410b809f023206544158a1b0f3620243a887930f560d6c1cd8103004a14ac0ac81df189e0ea42d18ba3170e146c1e38d7901fe057c4e1892b03f6082c053421787fa10fc1b981ec83bf16044158a1b0f3620243a887930f560d6c1cd8103004a1c4c51281b1041e03fc6218d79078e1a645a48aa1082e243c49389048363277c4da8cff12190656644809f023216045ec8a1b0f36280c3e28751000229dc3708061000229dc0128931115a278c25a8847041e03fc28885270bb6117409b86730cfe16842ac84a7037606fc016409f813e04644798a25142623544728cff11dd029e1ad80a7078a0f1c17287330eb2204c16381df1745029e36586cd0329027e2ea8b0f0b8206c4009800b002a284425540618232000c01280010476029c47088e711b60d641f987930f3228b450a8713096e2394143809f034e23b4478806119c1029e11d8119042e1c4c2de85a3020630b460483f3014e004400c879b0f7e20245aa423d8b5611f210bc217023108ee08c88f31912085e1bf8193800229dc2288581160e144429385db0b4219dc37d8193089106d619181b5160e085c2e98d63161e0cc4224423986b20d6c4a741b58b820c8c58385d314a22c3a08cc119036a2514107894b122e289447c8025067a11743e18ac5128e017c61b41d38a4e176c0c541b5823223642e0888316ee174c58781b18cee19fc11385fe823304640da8025186223cc51286bb11aa1c4c47788e500d606c43fb8c58836b06d41b581d2836b000453b81b48383079422441b5880a086c5c58b11144a16f432a80111812006400d8c1119fa203c2418d1a8233000408c875311e5027e2f18a770d1e027a0d9c07f099d069e538864f0ce618fc31d8549102901860338061001102fe675845c808f34442bd4025804a000429580bf129a011c5128713064902fe000802514ee102405f836b13e21af435d8a610a8e0ed4358862f04aa1842089c0fd0e42059407e82030e421d8c21281b5037202dc2c540bf800200944b2840b12fa29dc204852b017e044c4a68b9d000200944b2852b081229dc205897d017e044c4a683f30f361e644048a1513e21c4c4de893319ea27aa089c36d1afe08f40e040bf8ea6011e012800113e100960898239004a00042048a770df610245ec835b07be176c60480110032006c5598a25101e37fc3fc4025881200940008a770df6176c1b9813a804b00042048a77022600941ee83eb05ea1b82012c11306fe00042048a770df63524000840914ee1bec02380250365011e1078a5d1862069c6774025822610442078239000229dc2048a5d08121bec20482ed15660fcc3cd810306b22e440018793145a2cc441188090e3a0efc2e386690bb61c4c11d83fd004a23a42d68ba5031a17c402384f5017e13ba012c10306b22e444f089b500ce009211dc7130dc2006c00880190b4630245aa87be8473000453b84091a85088e15588f283a7000453b81d284373224343420d8b261b820f6c6e10b2e04ea0e9c57b0b7a04ea0e4c25905ed07061fd8354827712ac0e04119880a378a089c119022610240008a770275044e204840b0225070600c85828227000453b81c10226350a0e3c25f05161ce20e0c00114ee1bec0d9c5db1859069e2ed877e831b16b40da411988121b3c08c882b0df6176c5bb86fb0bb60db41fd86e100361c0209dc6fb0bb62dda08cc40902321b3c09d87ef0df504ee4a5840906da14ac1fd86fb1622176c38080a70b8904663678a5c804b227c4e187370fb20fcc3cd87510f2620d41ac810300062e440af839f0276046434e860d004a224208cc62b0c4e12cc25241158df61be42ec859c8227298437d80f58a961af2016c335067a00b406b40e98b3e29e2071c6d70db236e204fc8f511da2c74478409b88fe1862037c36705d22b72031cab5150a018c41c811d0aad018e46e806f042101060848810800f0dac5a54001813e27a404f80070ef60002004c3a3074a0a5c14a8b848003027c004896308260104003852b000203a44f18daf0aba14fc076893100c637e44a54063800e027c000800912c6104c07489e30dfe157468089310a5612241c288f30bce) (ReplayFast.packedGroup 6 0x1af40b48241034a04c407083b905a23052120c23f06d60e4c1c888a911e2327406d8abf044a030211fca7513b210044c7823b80422d4c467416986d60e441c98ab5007e05a44078a85182908ce01688ce845308140d542278222264203cc0810ac2053c69f8ae700f205ea018c0030a4e154458d85db006100f601e84a0842f000c1ad86c90fcd082e3298d4716e9052629481490aa9080e23a846d04520eca0fdc6c9078e2b740c18185181907e6562805f125107b6200847483bf193c3398dd883a708a423a41d187d61e020e4c4ab0036004400c8481090a14f20dfc021005a277453a89f083770f940dbc35b1bfd06d603581f88353100c2e18a6f0d4e1b440db85428337100c6388a6e833315b459b86af16c1054e3648c868227181c247864b0c6a2cb2088ca250e261af44c18c35131e23fc4458985131a054c5a988bd14ea15944c4898b0222254408981948223260c4c4848f16a622f43038649022232ac62d825d0c3220c462e88091b4d054e4c68a75131223fc0a98938832b01ac59687770327192c5ab8ac5100617d409980f100e105e632482ca82232edc4c68a751312123c3a9898b01da2d4c45e81790d762894321864f11fe263c60d8607022618644188c5d101204420bccb53117a262449c8cff0b2104465aa85a30221055e5c18799142a1c6c32582710c0e311c59684af0c31054e67f8d3c828b2b641c441198a261a3208ac00113ba0084469411198e61b82006c00d002e0514141811102e900de01b82788227263448e826d11fd03fe1b58d8b17e9036e124824d076903361158d210061030e1b583b4816f0ddc5f940a79be6283a016c02d14ea0084263802d805a029c489802113b61b3c5af80c314162acc05b40c38d9e22b442380a506d6054c05bc77b016d029e05389130042242c0ac80bf9a26157c0d440a7944a00b405340b9873e0f02053c02113b61144367877b0229026e2af89d480d30b545034047852a1c1a016c021008e00b4367821701362f644178a25121623e41ad890f17360e0c3cc8a151a2624144fb80c2805b011c48989310042276c053894b13d201a44f1820f04ea0fac45680b917b22bf43cc8a03142a1f146a684091536117425a821b0a22176c339867f09ce27b40df81bb13ee00b44dd40b980421e5c4ed40698d9e22b407f84b5014a174c03440a7880a05e2023c021008e029c49480bf11ed029e01086cf008e026c37181a5019a029c4ad88fb093602e2066c3dd07d62f8c4a140a7808e29d405340bf8b8602e62af8521027e332a053c0210d9e011c04d89bf1332250c0018359014e083c05f89d7013e1e4c3cd8a03145a1d443e2845d06821c4c05c89b313b2359400440bf881617a45ec40a780421b3c22881b513a9026e2bd85c3019a242a023c0470135027e13a8d22813700840d284db0325011e01081a509b61b3c2bd402584ea27da010c001004a00845d38025004200045cc8001004a29dc02340978112381448b408987de0fac46c40718b561694298809a804b00840128089053a01c2044c0250c5a0082038c0250042381c01083dd000229dc1b681ed004a14ac21f844106da1b8405385c50b3231f40e483d8804b000453b802107ba1b842de8025000229dc01083dd0dc216f40388b3f17b101c60008a7700420f7437085bd16ee0db409d402587d63042010c001004227c40448915000200843a989e5041e0094038408980020084043ca2513e101c6499833d08ba1f143bc8713137a01ac48189ea80d322b411381d1147101862478b888043008461a8097073601a4010806101fa080c0128a250e26021c04485ad00e211743e187c5148e1d3449e8cb711f101c62d6871301fa027c4018a470a7601c449e409f8e2603f4101874b084a059405e809f127a24144d782bf06762cac2c5879b0e3a063204fc74b106e16b438980fd040632dc48388f91222000c487860716b22f0c04f408983622512043c06900421c4c04b8a2508a201840d281590466000407e8203004a14ac35e86bb06d600a46c581370a96151c212874b0e9a1d743e2845d066a02fc2d681b9011229dc67988470dee1844341800f010e035a05fcde71219025e0108c35012d02e63278a710ce6144436a86ad0275025e04b80210e2601a403080b91372255c4db8343120902e605c891113ce306c4f040b98406009405c8095017e257a04ac0fd012902fe487892d00d61924148833d017d02e64ae89df0172243204fcd2d0226202a04bca25004102561808b5880d31d4c010402986d629841dc84450562005c0078249026232aa010c02107360004030809f14ee278c2d689a9139e22b445580fd040600940148ab30ce634a4222843f15361bdc5ec80b50b8e025419a8acb08ba244c49887c10f861f143d5875d10061d340c68ca7170e109403480db012d025633985ad115a2b6c4dd89e91b4e306c40289131042194c69285f0805300841cd800100c2027c53b89e30b5a26a44e788ad115603f41018025108e02d408c845d0f821f0c3e287ab0eba200c523874d031a06e45c3853b129610940c081d701b613c401481430e821cac04a809717b210fc6bf4119800201840d2809f14ee0084456884713da0e6c4f185ad139e11440ac823301fa080c19a8d1d0dee19a433f867d126227a462a83390c0e244c089880b107a)) (q (ReplayFast.packedGroup 6 0x1e02194c49900d90c8619a8b2e84c7102409b84bc82730c844ea8139004206c65a988ca82730c844ea8b531196098c08189df131612b424781b105e604e42d1853b100e2854194413982d220ac1ad8b81106624ac3ce827502710e9e37083a18da233ba1cfc3e707110c86295809b81361af2188c12501ed076e2148d7301a311bc19081e301a202ca036c29106b2000c1d38bdf03b62cbc2818311017a01b2032c2910c0e0d64001810308362b946238bd5027a1e4c3cc84a5106a1c6c3ec8d2d0a06019439b42438a421ac2005c00b04850e7600589688483002c12042258016089212cc00b04b1033600580cc80b3002c02c42038016080a161c00b0585063e005818e8583002c1604073801601ca1cbc00b1a410c36005830c871f002c5a8438d80162c8a1c5c00b16310e160058afe842b002c10a43838016331a176c00b05d90dee0058aca86f3002c5fa40c1801603021b3c00b10c50d8e005848686bb002c272435580162b7a1a1c00b090909360058abe848b002c55d420b80162a6a103c00b151507ee0058a4a8323002c0c841d5801628620d9c00b1649065600583b28167002c05940ff87d207ea055c3f10899012602481d480ab15742a8404581f633c200ec00b09ca12d40058021108a05642428487090200043fe802d0156206402a80451076312c4b58955003a11dc2e1820f025e15042ba87bf00d62df43ff4045801600844228159090a120c1cd80448157002c00087fd090a1b3c010884502b2120c07f80458abe0112054c3fb1361007600586cf090a121c00e8b1f104a008442284b119e60e34588401d8016121424384e5103221046798b1106fa0f740508825004200b44228055039215d42b887bf003a01ac10782070fe102863678cd50d75015600580ed01f62704258405396c2053c2b38c0080a3197c28981b2808b2e4c2aa401580161b2420e8361090a121c2418a2d14ca02c402e8b33050e04dc14985590cd2171c37940138cee10dc37e400b848a002c456805500a2157c534400b802a002c0098045108622b42b686bd11590116005801500261fe400a80130016028405580a91526014c126801d115a225c02287ff04161efc18a819504da1fc2105c8ad0ad2298c45641ab8c3e06aa038c20b00e1077e0ef8070806f187c01b40298c3e00a20d3c1a700e10d0630f867a8677369403843339b0a01c2197cd6100e101f603e807080e701cc03843298c3e318a193c61f17910c966a380708647187c5d54005800a01c218cc61f19490c5661a8070861b27e403843038cf201c217fc4dd00e10bee2a680708313062403842f99a9e01c217acab300e10bce629807085db2b3403842e3991a01c216dcc8b00e10b36538807085972a0c03842ad855a01c2152c2a500e10b1e31b807085430a8403842bf895201c215ac67500e10ace31980708563183c03842a7854e01c2155c65300e10aa632b8070853b1964038429b8ca201c214cc61f05610a5630f82b485271904038428f8c7e01c2144c63b00e10a0e31e807084ff18e4038427b8ce601c213cc61f144d09de30f861084df187c253426193f601c212fc64f00e109363a988ac848f10bc36b86f8848b2894456419980d62fda029c0150026002c1228845048e220c442805500a622b451286bb10f6196c452889519fe06644394245915a091412386bd110615d41ad8895186a2894038887f114a2e6c1f28dbb1489091e442800b08c6362a122c885015602a40508bb500a2014c5cf88af002a004c0058373077a10a4000882481d31b5c37c86fb048a0cac1e983d106f603a2122c01706f203a41ea407193da01c465a42418102053c11d8ad11a4108ee2b58bc082d31b4c1fc86e080e327b40388713137101c64f681691292279c11d891104e2091c4bc835b00e223c41f383830f3620243a88ca316b6233c51d89d880e301c44c7840304820934370422587ee096411282150766091212cc46f04b211d2123c25f048d09661a983b2848f01c44c783f911e2091c0b4894900e2263c49783f111522864216834b066a279c11d891104e211bc58c8d2103c60f444678bb305c603ec4b08ab91705091e47881691292279c11d891104e201c44c788a91ae6080c4b088cf06b203ec1c3879b0ea2328c123423b944a27b2119c08109a62ab20d5c513014a197c33d413387f235ca07bc5210ac214fa038c9e702d2252412c89ed000227bc07b89d904662444138807111e2082468989b9021628ec467410b80d606aa07bc23b13d901c603886bb13d901c60b4826113b2097c4bc825913da25244e588a70c86242432d89e7122226e4247827101ee2bf43cd879910122854099810b17a601c429942619b9e27b400089ef04662444497833d02d2252468989b904be25e446781b513cd08ce15b8a3b0465097e126858084b305a46b38948849b16f45e541f7827a07dc0af416993ce27b465a892f13da09340b489611396229c35d8a250c86196c48889b904da01ac53a89d903261d2c3bb87dd1906240c16482e7067e0c3c23d4255825606a20dec36d13a2084421681bd085509364678b5313d9092e1a7846c848f26e438989ec848b0d2c236424388ea11bc2198b5084831b445e5423f880224820b4c9ed047e29d44ec8241131e008446781690d79090653a836b047e0e441c9803f0d76) (ReplayFast.packedGroup 6 0xe5a263c3f913622f7460444b185d60b942554327869e0c9c23643a7926a377c46d42cd854e35d20dac3a71a2230744be89f114ee15ec4a6893313d606d437088d3080615b44c98e0105990e161268bcf0709125e5f3823082a30a945754147828e043c0d18151016512162de857a81d30fd407441f983f2276a125c435049510b633f86fc871b0d440d541f996a6076c4c48929144a242c464831513ae1c4c4d9806b113a07e43bb433587fe0e32193c24d045e002a18cc7ab07a10bf60c28187097d09ae209855084b310b4229421d843a08bc059424783b6276a100c29100d606640bc8a4904d60cdc19f849683b70c545a982fd1192021412389dd144a242c0ed895b083a108c4b9822511d635444948359133202ac3c98799145a1c6c25887131365076e512890b010a275c0ed88eb044a09620edc479010a289448589d704e2232422882050d76196c4d9810b04020f9c0ed897285fb131c38988c9010a11444d9820113ae09c417e895b03b6096612c897285fb12145ef425986b60bf4494420187ba080420188ea8403232403580850d7a275c2088271045102164a18401040225cc35d865b13661974485824713ba250c18a86b304b211b423a840903ca2d4c464821512b62f9c12f825d08f2021411842158862248462d8215007e09243aa425f85220d840cc8a7b0745096610089730d76275c32e890b0c86250c18a824713ba0cd40ea892904da097c060825884bf0cd412281e314c20966243895a84031aec32d89b30cba242c4a1831507ea1ef41b6822504b20e4c12e803f01da08040ea8a2b043204c2100c1f507ea08046b988c912b62d3c5b38198848f1aec5a988c904be1974485865b1366275c49486cf00d609b430386430632256c1938291165a1dd451688350c4e31b43348361048e25ca18cc25f0cba1b3c18c86bc83b726246ba81db15f111f62cf845a8627106c14d842d057e0c4c23e405b889a016a0dac1b517e21c4c4de41b584d214ac68989eb137a01ac266833d036a25f426c8d1511e9133653b8993099a2c141f888f4899b344c4de806b14ee09a44c986bd160a103c11488f489970ffc396440d86d61ac202ac52100a90ca6206832887a310341e8406d881a01b2032c40d00c9032620680c881ff103407f4193881a064a25fc40d140900262068008897310345d744b3881a3662258c40d1979037e20680de8957103453944a9881a1cda253c40d0fd1126e2068718892f10345c24427881a109a24ac40d0e45124e6f689da8493092414c448786c210741488c2a890b29ec0cc412f834a04ba1e0c3c10181120645a80211239092e200824a88ff0874059447d857e10b4266447b8a42332a212c42503f5015615f805488f3104435e44658cfa1442206c40d144a273a206c90708ca273c2068713135e13dc27a8a75138e26fc303848f188911962068649139e1c4c4d744638cfe1bda206c315139d0f461f483d080cb191c03240158d6a0052004c6b7001102ee35b80ba877b0ef424941998c920662074c42f01d1016e206805a80c70adc0314039856e00e21ebc65f07ad0f562b583d482a71ad40a9409f87d6027a066c0a5019904862bb81208463178c11842358bc608d2230c5e30b89117e2f1851688b7178c2f0409b8c02026a22cc5ff013511562fe809a88a717ec04d422b8456026a117c22f0135087610e809a889b174404d444b8b6e026a116c22d013511162ad809a8877159c04d442d8ac6026a215c57d0135109628a809a8837143c04d44198bae026a20bc5d30135104e2ea809a8823159404d440f8ae2026a206c56f01350fde1fc834f04050fce15f8282877b273c35d825f139e0fcc4df83bd120e04fc1f989bf000626bc4e384fb09ee13d43038645091e340a1dec9cf0e26273c27b84f5000626bc3248b53118a040c03584bf0fb61f9441a879d077a1a7c1c3826912490fce4e7855f0d7a273a1f6c6430d750f6e1f88a4487af0d3c5d843bd89ee13ec31243a7810e2452194ca410f321c6c3c98a2d04e2181c1d08647065205aa1d0c60704e21924247816a85df0e5c1518b4715a109861de826085530afc68341918cbe35a2074cd71032203a2100c3f50405064610a819083630a9c1a78ba9049a01c209cc27b0df1026e4f181b113c604e44c58021013504e64f18b5313c604e432d86bb13c504e61d088ed11960f5c4ea80fd074e168c4f189b50d7604e415489df091e0c0429d413993c604e44a288cb07ae1aec32189b513aa0e9c2d183a111da10044ce89c3121a0f6c1f683910f7a24841b8882b12ba04c400f89df00d603f4247853b05de20044058807145a1c8450a8b4318d608021f6c8cb07ae26d448683db074202721edc06b13aa04e44a289e30802316c1cc895d04ba277c089831487af11dc1d340af88020e445158a75015d0e8609c89451c160e842bd43c187820cbe10c81d482cf10044908c5b007e28ac14080af02ce0cba1d3c139128a10041d343d5857e05221c5c27b0ded0b2e155828e850b1574165427984f21ac2099c6d307f204cc214828508de0d1c1c5405b88ee016a1e9c33508e5016602c8d9087a301bc07f420182ca05841008b84879f0ac41ba86b080f301e41378d3e827304e44f143c983de078c23843c1818211b42188396877b01c403d824c8767093423943a987e2)))) (q (q (q (ReplayFast.packedGroup 6 0x2de1c6824c80f305cc4ed404392960a8c4688931016e010c21a8078816f3554081813317b224c405b839d11e60a8c4f88079068211cc06980b303c6079c4f485ad0c0e09d403987930f36085c404851916aa15642a984c9137502de1ad86430cbe26ec4f48607091e016203cc9f102662f641ce88f307ce22ac4d48409049a02d41c680b71375010e067847f08e500ce0458057000a244c03c894b0066276c2498043076a10a45ec835b049a2ea44f489bb0c0e1914066404380f200cc4a580050926276c489809700ae0d5c1b98c0b17b2361c02189bb0c8627a430380cd891e24c402cc3e504ea0512021cc0b0cbe361a019c0791226022c04b8057000a234406683bb00860ed41bb83751816055402c803308e6170c11884768087234406683b518162fec021877b0065033e1178472819b252c45589a90812093421a8429016a27c45ec8ba9073a05cc4dd88f307ba24c405bc9e901f60d6c30382750c8a0e2401783190f2501e603c823f0115026e0f485a0812f244c1a7808b800a234404b8990810f010c6c840339816217401f803281071e6c3cc8809142a351202bc91305560a9c02b836b1b2e0dec16c807996d6022a038c40118b5015e498891305560a9c00288d1115626a44a5800300f2025c4c882cd03620d3c5ec89bb064a0b7c16c8d8700e20d6c02b8083081210d405a89f107ca09742908b6b010e21044f4824f06060b6c17d84a30cd2026c1c480ed0d29026e36487930f361eac53287e115ba1bcc17282eb0786221c24684ba810f11140434097800200b44f8408785560a9c1a7832716d60c946c3807108d621041dc83850606033c2a7809a80f3252c00182ab054e234445589db092600844c882cd03620d3c5ec832505be0b646c3807107ca0d6c1dc805704ba020c2048435026e0e2405a89f10f261e6c36487ab14ca1d4440483c7078a05740e782e505d612a440d88510ce21bac37985870bd61732002c0051225018e20b844b08b1007e0288043058500160a78ae7000a15ac00f826f054e2dac04b8482803f007c002856d00c6053c2ac8001007334744f8401f800a15ac2b6801f029e2b9c35785190d4e14a459b837905460a9c6de84d71b5e26ec564894a800b053c57380b7000a2d840a48342800b02dc0a78ae709062f4403c808718c205bc0b68b37054e09bc52180d301da0a1c00281e5048a018c01c80011532252c4f88aef0dea2f644f480cd0c861a32066c60706b6000c13784a30c5220f43ce838904ba063a05bc0b716c2149c5a984b4816f001403c808718c200fc59b82a703ca063c1374087800a053c1d684e90b3501e6002814f02fa3574040807b0b362cdc15182a7010e02ca00fc005029e10ec00f859b166e0a8c1538079148602cc198808783e609bc5f5407980f608ac0be401f887600140a78d5d09d208ac1d68a42800b053c5a586af000a10ec2cd85531aba10641158170800b00142b6813f034100164608bd9000e053c0028079010e018c00083bb05462d2c35780b700722b9c4a58841135222ac4ed89f1003e01dc26b88f3041203340d0855302f6177c5e6818e819b16b408480030c0e0a1c1ab856b04d609bc247864516b60ebc0a288011016201c40285c704ce20d43b18a151042189c0c681b90be2198c27682fc810f021c2b689e8810f068409f89e880c7053c573805301d6209404b80e700a6033421d8063029e2b9c0758825024626240438939028e260c08d88df06022d6a066c053029e2b9c0758825028e260c043893900c6048c4c4811b11be00fc03b817d034213a412281e505460a9c17080b30c8608ac06680e68343053c5a580050d5e09bc5b0414780ee08ec031856b007e053c0a38b4b0d5e154c0f3818e828f09140c840eb80a603ac561899081d7014c5b582a70a5209bc7088b6081cf014c4c640cd891e2d8c5ad4063829e2b9c02980cd104a0ddc5b580b718c20a8c153856b04de018a066c053029e01dc708817a812f0aac17f4087829e2b9c029836b06662ce41db8def054631842b5826f00c636f4412406398c210ec0a78529028e03ac6d081eb0b3e11f457781a08073014c1ee80390a0200e40a780531272000c031896711822bbc6d6843d016601ec0668e1102f9018e01c805314d500e61ee8063077e0f8c1f0882f0072235a031c14f00c600040438aef1235018e1ee814f15ce0fac1f78063105e025c6d68711046e068c05940d588663502029ca2500a609044dd407386b60e7a029c20b04ba01cc256826f00f2053c54e8ad1053e2b9c5ec839702fa05d42b6843b01da00fc4d488ab13b6288c1788c0b108203544a588f3079a0e140738da1081210cc001835b07ce16b44f880b500a6171c1c486c90b0a1e4c3cd87ab14ca20241e386f30a76060c335866f091612aa167c6070c8a24ea14fc20b059e01ec12683ba84d715ac2b689ba841701cc135800b04160a7c177834702ea0d3c0c8847308520b84321865d01da0f7413089bb14462f644f4894b0c0e123c1ad8db3028903fe03780fe868f082c135807b05a60eca198c081085605f2177c20b05460bba105c26b0016082c1c784691a810bbe0a583b1164e02ca135c34705dd098606c89da80e701cc130420b85ae0bbc03d83b2840f1114290826a83831bdc37d820b040e0cc40e042a185620a841f94347868e) (ReplayFast.packedGroup 6 0x14609382de80572d4c015404d8206311c0268064805700ac02880a080cb09c403240a181fe0e6c05f81db014222cc36783150e26057446188b10212055a050c0ff073602fc0ed8103062a1c4c013827501ea0b3c50b8ae480a30e6c05f84790d760cd43678465028500ae4d08b53119a00ac512890f014203fc01386bd01d211b418a86bb0e262f641ff8643136e23bc035805112be2f141488361017e091c20880fd02de2dba028c46d07fe298463b836b062a29d40288677053209245b940a1944a243c0158b5305ea009c5e380a102c21c4c4db416192be067c1ac88cd03321ddc4ff8386805700ac078ca25121d00ae5a9802b04f61444604402b886a257c2178bd906c210244668b330f4e1d443d2871b05222f140fd80b51146268401387130d7626dc321806b04be05e410081611492058c015833708f202fc12380f10e0e07f424d419f873602fc6fb40f59186224c032890480a303d427e401f8146014400f84a082e3006c0b84193899632ba0c7c95112b6008445c412b8256275a0bec029117105ee2dd801082e30064008801d803a210a095c12b131905be3a78d050e3608020b6c803158a14d434e8c3282d31b4468c406d82fa03840bf40238522095c138883d0f3a1ea43be8023170501764c6805d12ed008e011806c826b04d46118b1f0b76234401486bb1846100458f814f0bde1a2433e814308da11d40f281bd0a22125a0a1c461163d00a646883151846234401488bd0d76196c461816d02d223340a78a751192050c418880902ba22c40578b5b116d05762018578805305b4468800111a629dc0b788b70d761af40ae8a750052152c4c0416f800229dc469816f087e1bec2ed813482df23340b688b31c0222ea0b6ca2511a105a612e8bdb047e22da0aec4050275054e2268454829f11e446841438d76196c46682cf118501661ad805882771494588412d8202252a02ec94706da131a025c3ed004e04b409d804b129627c4000899108021a1a025cdeb13d204b44f8814317b20fa4364841d06c2192c4dd86b513520af415c8291051a012c25a8585089616542c9814f05d60174617830b0122010c27083c30f5a21a4379405d8f0628b402e81370311053e56e88890609050e09d894b025a27c4000899107ea0db436984b5037a2f7209dc9e90c9626ec09689f1000226444d482bd0572190c148828700960d641f982bf0d4a1ab4158828f0cd20cac0a489db0626050c2d18c8911e60f6c1f881090f261e6c3d58a650e3a053c5ec83f907b2166409d414f8d6a1074364804302a61bcc2f581b8828700044c889a90d0e0f7420183f91482050c479414985621aac2ae8285033e13420a1cbd90f261e6420e87ab0f12050a0a3c44b0969050e021830a8267006c0088019090504b61488643050e04b43258133137609ec15f828e827f105c25a4133850e0a440d3412d8c861aec4f4412b80422332094c2b106c5049e57d8294824700b4459411786c2107456e405b88ee148420d805b08a5044e23b8d010826294c26184528093050c02487450c1a0a2c3eb8c7a82030c5423c8a751286009c5a988b70d76197447c8947113603fc4a68001127209b408040ff8d7a251c389893d16a622dc07f8410821b01ac08940ff9102289447c806b01fe250c0108939004e09b40c987dd05ce128c0ef8101859e20c44048da711b2100c26040ff895a2ddc077c55f177d002e16082b7069e002c2368431049a034c1a0865d0009037607d83a881b70c6c18b405780ae258a064c3e90d92352c03782fc818f2f844824015802a276c0ed8988802b00542018226802b12b406e80150b8609545fc401581ba12b40d480dd01b6170c0b98d3102d220ac58286d100360d6c01383e5022e04a408f80ed018e1ffc13a8a45144a1e4c3cd87990caa00543a8871b142a017c035864b169e0e04164890318d607f418780c881d71b4c4bb40e7800a258a06ecc7314dd036e2e180ef0da2006c00c81c90022103c42040d1892a108c0044023804600ac164409386ca024a067c0d108d9004e009821d08b1033614e82a0812f085406d4027819a009c0ac8481125229d449840279262033c066892d012e245c200802711ae037447b82f308ce09440738929012a04fc49140e794aa04b43f840dd92621c4c491802711ae025c48b8401126224b406780cd062a03743708c110b76025449440dd856e009c04b8917080224c406681590d521b3c3698a77072202bc191891b04ba246420e825e804f025c48b8401126224b426580e712460374076812b024e24a43f8836f0722097418a82cf106220240138b5481bb025c48b840107261aa42428c10812f24c406e80ff012e23dc49680cd19fe03aa07fc0cd012e23dc49886bd0d7624b406788d70cb6248c60d855f125103ae494810d1609039e389893081bb1c4c49140af86d602ba067c9310822303a066c93116a622d205bc5bb162d025e51289308117037428f4043811e0234019c36101fd009633582eb0ed21ed456e4005804a00141b5891300660a8c045809700ae0e1411f82d1016e07b2012c0051226092c045400581163554489800500ae025c04580330086009446840b781a60d02012c9db12960a8c4f4807908060fe4479893117b200944dd80b7035611cc05981e703c20402012c0fb04ea01cc3cc8a150049)) (q (ReplayFast.packedGroup 6 0x71402241bb8426011208dc11b008906d610f80448357088402241a987fa01120d3c4030089068e1ff8044821f043c022411d823a01120cbc19700890686371844e833f1b8c22d40958dee02520cdc6fb0129066637c8094832b1bf404a4193888202520c7c443012905fe21c809482fb10dc04a4179888e02520b9c5db012905c62ef809482df10bc04a416b886a02520b4c6770129059e13d809482c710fc04a41618aba2962086c3e9021900ce1f4803280870fa402140258d9600920aec3f9037902fe01580be82b70084194413f8b5a04fa081c3610205044e0158112822b00ac08a41578d96199a0a8c001037d053e0158686810b0d44042413985560542032c02b02e500b614e8bb080271144009814f004207e44e48bd900020254107802d004e0cf4032813908ba1f0c4ff81dd02a504e600080950d9e009c0168409027206ec0a9c02b13d1053e1078001012a00b4013833d00ca01140558a030f8a11742048001012a009c01680ab0f322854367802b187a04e20a6c02b1375052601588aa828f00ac4684143805626a2067c69d0d3e0f74013840304ea2e8402240c386d6030c06783b6827f03f410281b8827712b4040826b1ad20e3c10c814c82570194691410388160e8a023c047093502f605e8d9c802b03ec0818015008902ae07d80aa824f126c255870705d60da462441238396011201ec03d099d02c61a5846d056a0cb4147404b809602c208fc3e50161044e09683f506da26c45ee84b4817f04b408980be822b16b4089804481ff29943648667022a12ac1e180fe822b0cdc172841f0639044e201821a81bb037409641118292090a058ca41111a02c2086c30b060a024425840e9805626ec32589e8813b16f4022405b80b603d4225841b0219016e07a86d10896004c58f809d025a00ac02d8493004e27a413a89db01d226ec022848f07520166041879b0f32202450a80590c3504362268258821703f407d894281d303d422586d11606004a04ec43b01ea004c116809c80b703d4225844500b611ea009c02b002603a404a410185d20bac25f40ff88421bca07ac02b0969025e304861680c70f742018097141d004e015813f01ea018c0098425085903d6015814680c700ac09f86cf08c6018a035c171133d018e11380f5005601ac010814f0456018c25a406b8d9e0e2c015806b13b503d601581470d9e070422c40f182fe152c0ba40eb856a1ab415282ab051103a60008990819b101402240c781da04745ac8044818300ac48940bf8802059c06040598d3a184c29b40318ad60afc02c8031002102ee08483a8815f047c022409d8896054a04bc0fb0089025601589f0810b197c08c406b840e1114089826e80bb14841424059853a020406683d506a9011601588f2806f003c01b402b8d7a104402280f1008a0164074811100d623bc5a988cd03b60c5401582b70e2626dc013804d02020174042895f03fe1e7c5b7406b880605a460440598d7a0114512890f01d204440cd8b530aea01ac0138c0911de23344db86d1163e0162035c0450f210166080804d84d202fa022c04501d203ac0884045944a03a40888045009a01640808401062a215436d815b012a1c4c4824059804e040c18a860701d2044413a87130d7628943218905091e0b3c02c8831105620241128da711a901360228b530c610116074811116a60114611815d062a009c458826d0e26230c0268a75119101361678831101204d45ad8100808b0adc01580e9022201ac53a8713062a0114472822517b20134013835b07ca031a026c0e9022223941128bd908060c5444981db056e2d4c080802700920e9c11f80710182025c0c9404984da1b243238607052207fc20e83610f421e9405d8b570f1e33741748730808b0c54359864701d204440ed899511260adc5a981a5008a040401380af013a09b44ab8bd903fe121c1f4841d0f420cfc3d68b570065011607e85ad040a191c4ca8271009a009c67b841507520fc424c88370e961e6c13980450e3a01240eb818c81df28546194085834a2d4c057406b81de03d4080802704da03a4088831500d60adc53a8085021a0b3c1d388330e4203a4088831516a6100406081f5042a215c0678a6081eb03a408880ef062a29d404a808481df03a40888cff01d729d40ed40bf840a0fc4085402b81d204445a9802b11a6289418a81b513d61c4c48a802711ea26f4035826d017e04041f88228817f00ac4de81b511ea27ac5a988d3015e025405f824681d300ac5a98a75022902861fa80a104060d4c0ca405d82021004228882b01d601740de80a8814311bc197820281130d646ff402b96a61c4c015811101d220ac050808901de00ac0b8811081430ff426c802102750226015812b024e044438980a101d220ac0138479144a027407f808904ea048c07a88c911d6083c08540f580420e840be409d842202744e840e980560444074802914ea00840fc40e9817e11e40158111031e102c1b0812701ea289401381f907c2008409185ef01d103d6093802b0222063c20580ff07be03d4464802d068a04aa093c6cf005604441c585db02e103d607f802b031e044438980a1004e04ac13a8645091e181c0b540e99b0228c2011c647004502864618021136501961f58026805700ac50e851080571b3c35d86890cfa2b84512802b1859) (ReplayFast.packedGroup 6 0x7e4096802700ca0fec5ec801d003e1024027407d803a102c425804f839a04440a6403382e603d2003c1470066001c51d877b0621001e0a38227004e013c1f7805b041200cc0a9826d067a07e42d6802b012e0dac0038b3708120a1c22e87c30f8a17d43bc814d058a191c03e4097805629dc4b18cfd02ce00e404a407d8ad601f2027c033008329dc04e80968067089c013803300b6054c096804103f2051c03281a500ca054c1368a7701ea1b7c29180b10aee048402780b706ce03b424480a915520742058c0f50ac22efa020c3ef04120cf453b8041021216b43cd8a030e3a1f140c681b908ba050c0a4808f011a0244204801f03b201043cc8a150e361e4c41a800307de09b419e86070c8e056c06d82c51932070c2134033825a054c1138a77013a1b840d48bd91c0200cc07a409d813a03d2054c6050d61028e0a580d505320dd41db409b8056039a04cc16705561a32020c2710081025e06686e080df197c119406b8da60574054405d83aa074a02ac16b0185012e1a68018805305ac0cc401d8052012c0ac836f06e20074010817b03f10136015896280970564014837108a200840fc836d0d521b8400080cd00961abc354806b02e6163c0ce84e680971aa40cd817300d500a6009812c803f059c0cc401b86a611ca00cc17f02fa02ca008c029003e059c53b8095041a007c0b38a77033205f40b580110266006400d812904fe0a4c15582ae807b2f641f2812c8067059c07b4029803e29dc0b38199080205ac0b7809502e62c1a00fc0f5003e00a4200802707f200cc01e81d5023202cc025804d054a0be2026c29b00560afc14782870099012e15682e30862096a01ec6d10162012c293803c8097149c01985dd0311007e33f801e807b07c404d401f816200a420081a70066007c01e855d0392013c05b849d025e038402e403d807a007c3408029056a02c40d383f907ba00cc01581210aee0e5c04c81c9016e2184244809700ae08e44f48bd91226258c025819e807b007c01486dd016210040d383f900660a6c01e80550aee34aa02ac0330362016c2ae8054807b06c409982c70566148c1eb84c50d620394097800f06f9007e01982bf006600f40d8868100521b7415a80b108020fe414d801f00de35a404085ed155901be0378b06807b00a401586810dba0ad433480b100660a6c25a858501d202d4085803d0802069c01383f907ba016c01589a9115627a44ed8bd9025a244c0a380dd0212033c1ad800301be08143c9879b13fe2e5415d8809047a03fa01ec0a3072e1ae401e80d682170afc01940e9857e0c7c2b5806f8166149c2ee806f031502c636f8028812f0e0c176402980660afc014407587222adc515803f026101be22b8188805303d436880330dc216542c9802900de01d404b818902aa0ec40ea846c812f00cc14d80b1055d01d6158825280df00a407a86d10dc2164c2ca806500660a942ac834f003e0f24059402981ea1b44019806505360a3c33f828305620ad437085930b2a02742d1802b00b601bc1e08029040a36840c4835d026e115c2f68075047e133c085848902be1d2c401853b13b501be07a86d100660a6c14786e10b320a0c35682b1056a0bdc1ec86810b26165403780b308da07bc2ac406f81460684236404d93d2244c5ec8963023e04b2019c033009a015e096840100c90136019805b0056000c4d488ab13d226ec03283dd07f2009c0d38bd904ea0d6c02680e900ae03d41ed8585083a1b243c987990f5629943c481171a96010c03782eb05ca06040c28183061612cc27385c70de6324c28485af0e790136019806507f22f641ad802b13d2009c13a81a707ba26ec02d809712c6015c02688d1021a0e243cc8a15005627a409c80f50a561b4442f83cf04c10436015803313d226ec04b896300ca069c013805b00ae013446883f917b20d6c13a83dd115626a4076810501f203d42c2885f105220cc3d5878b185e0f442048421061a0f4c08641398a4603d207cc02b0f99025e03283f917b20d6c0138275034e0f7401588ab07b601c620e86c90f261e643d58a151a9601bc04b8185030e12cc30e4033829a00cc038802b13d2244c02b805986b20d3c02d802b13b6123c01380bf034e0164075849280b3009c13a805915c902fe13a810916b20fc45744071806603d4368802b025a244c0028401163e0d3c03881ed165211b40f2813902ba0682041c12d080203e2019c14d01ea00ac15b80e9010607e40c9818f020e03f409689a9115627a405f88d10802009c2478963014209b46508bd90f5e1e1c1f4841d185e00ca0c9c1a7013a053a0c7c05b03f216b401589e9004e09b466d4083804e020c076802b13d2276c249848f021206ac57981a7013a20cc0de879d032e2cec5ec4083856e009c5e3805b005627a44ed848f19fe020c66d88d1170616b44b181a7078105b60138b1f0b4605b2075c1ab08e901c61a7840100e227440f68ab708da03ac0f281a082330a6c08c40e382ce0b2a042c64301c600ac489807f010a058e07a80f782e60252042c02b13761b9c0b3407f831e0dec0c980b302c601fc042805102cd02be05780f6833f09c45608af280ab148402e8055055207c4027819e83870a2c17e41a5834a101a0e0c1a5046106fe0d28234826306940984099834a02620cec1a5033901160e18044837b))) (q (q (ReplayFast.packedGroup 6 0x181c0058829145a1eac41a809307560f1c2488183094a2a3c0a0400b82a605641bf805f0105001e01580090006000411381a3130e001a004c02b001604b400481490286000c000822700f200441fc8bd9001e054c13a801500e603cc082835b00061b241f8815304ea25fc41488330f56071c3c5800d0e0e30bc17283d10842126a00ac01502a5003e09680030002089c005807907f22f641ad86c902a6004430389db00b600241f881490286039c20e800f028e03ec031820506be1e4c3cd87ab042e1c7408b8043078e0bac0dc81870b5e022c253400f8006039c20e8001044e03041a7812d06b6054c008805b00120fc413a8149028600640a6864500e22b9408280030d92054c303802513ee20a454487ab078e03240d7848d001d0066290806e801700ac096800902a6000c00082270022002c05d80158f32285402f400b82a6016c0968009000600041138011005226ec2d6810907e209d40a180c101ce0d6457287930f3628b43a8871d0016051c0fb813f0d8208a404680d08017197c1a7800307ee09ac04083d702762f645568287007e1f1a004c0030002002411340038006009a003c1a3035604741c98de907320dbc1408035007605d409180450b322d02001c0030022001a001c153000e000c53b840100aa002c58f80f5009a164c51a86690129002e06080070006002c233801b026a100402a837f00b6054c0158057069e07e40f6846d003205f4065829500422ea432180171375002e200801c8007000c096801b02a6002c01586470c0e234405580ef0f31002e0038009834e0072001c0c10036001c228805b02a6007c005812d07e209d40018607005605340a1814701ce19140178015040a0d641ed8229028a029c3c98067095e28b441a80b90011002e0a9805b000e006c00f81a7001604b4032814d00b2013200fca77025a00ac0a380e7003e01940318793145a00cc0b082630335007e1ac81470292050c0158a7704ea000c303849313b62b943c9879b145a202411e8c43006602540cd8669081205bc00c83a3074a2f6405a8297027a055c255401d813a053a00dc00700361004011846d065e11ba009c8370fba004a00dc153003a006c003805b005604b40a6801f07e200a44ed806507f206dc5ec402984ea16b405f86a10a15007e0d381ab0292050c096827500ca0f044ed804d077a00b43bb832108e1007600d814d018200ac0738153025a09d44fb815306b2001c00e88330f3a0f6a00dc01b000e00ac200801f0782258a00fc007003e006c015891302a629dc58f840101ea28d42c98669032a008e0bf805d0031006e0a98007003e008c09683f101820224026801b02d229dc014401b82d60e5c00d80a30165008e0a98007003e12b40a4802b122600ac09681ab02b2069c1e08963004619a40168471032a05c40ea402d825a10240b7803d0689007e003808100a60d3c32f802100a205a40198194803b06ac0d3846f009603aa00bc60700c2369a009c48f0b5a181c5c08cfb105220cc4188a890d32146c28e87ab0f1620245ac8107001e04041e583c5001a06b40c180db04ca0c1c05e8126801f024428384f2801b0c240d683ca800f089c003800d056e05440a3400d8026001c015800d002e07e4092802d0692003c00e807700d1007653b819b036603c200bc00d029a016c003801314ee0adc0158005130e0fec00f81530062005c53b80390335005e0a680070056005c007c37b03de003c16982d5003900c618080c6802f005c02d85ad000e29dc15b8005130e0fec00f8153006201dc654839504ba142c28c827880630adc0028a09001e06fc2248175065a031416b400f83de07940ba400d802600340fc8a95024a03e2006c0070cbe020402d801314ee0adc0158005130e0fec00f80170a5600c41a4800d052a003c250868b0ad61352018c65f01020adc002819100a21e5405280ad037e15ac036402d824a016c0038a77056e00ac002898707f6007c07a8b21093e003c13e8037010e19f414a832d033100865578050803f059c00f8095141207cc1bd80b301320a94016845e803b00ac53b8395195201dc16e817505ae09143428198801b001c040865f05be0b741bd8795001a079c0f2819a802704b40098147002e009c003805b02a604b413a82b7004207e401580e702561e6450a8a7700ca069400e82ab02ce007c19d808501b2217c25a401d84ea0adc01580e702561e6450a801d13ee0532010c12d056e008417980e706b202fc01889ba80430adc04d812d021216b413a800307de08240958359028605243c9879b140602fc516871d0f8a05340c681b9011e023400e8bd9150e040c0c181850672011a00ec65f14ee01fc019819a802f0104113812d0026051c0a98027025a001c02d8017138202ba00bc227056e00ac073809f0f2628b401084bd026e1e6450a827514ee07e400e84ad010209ac0278169002e05dc08d80330b9d013e53b8162804300ac205822317b1007615b802b01ce053416782ab02ce007c19d8095081200740f984bd096e0dec09b82870132038c22f80d30a9201ec0bb401d8236043c4204017836a06ec05940078182001c53b805b02a6089c0098021041e04b40fc8041004e00ac03283fb17b201f44b1801d0a4210343bd80f504ee05cc00b819b0b4205e40ce401d94ee089c10780130042) (ReplayFast.packedGroup 2 0x1e843a58337074605940fb84b8800b00041138401003a00ac0608005069e07b4236806b03ca068405281c0800f001c01581590292050c0018001044e00241bf81530802020c008807904da02841e086b30c8e04545ec804d07d20d8400585f50025002e0ac837f01060a44001841d06c20fa436486b302a6)) (q (ReplayFast.packedGroup 1 0x100402b801100f200741028005056e191c00b800b009a0dac03a400b82a60044323837f0802007407e80030d660a440248bd902261b4c204816d1986) (ReplayFast.packedGroup 0 0x4e016c0158007028e05240a180030002089c004837f02a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h92 h107 h118 h120 h122 h123 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,Z769,(R u126 Z1539 126),(R Z2486 u128 128)⟩,⟨⟨Z187,Z3903,Z187,Z187⟩,(R (R Z913 u86 86) u114 114),(R u101 (R u65 Z1692 65) 101),(R u120 (R u118 Z2889 118) 120)⟩,⟨⟨Z455,Z3985,Z455,Z455⟩,Z1087,(R u101 (R u71 Z1999 71) 101),Z3317⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,(R Z1309 u28 28),Z2269,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,Z796,Z1569,Z2601⟩,⟨⟨(R u71 Z319 71),Z3926,(R u71 Z319 71),(R u71 Z319 71)⟩,Z947,(R (R Z1763 u102 102) u114 114),(R u57 Z2928 57)⟩,⟨⟨Z480,(R Z4004 u86 86),Z480,Z480⟩,(R u71 Z1161 71),(R u121 (R u107 Z2093 107) 121),Z3339⟩,⟨⟨(R Z649 u69 69),(R Z4091 u114 114),(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1362 u28 28),Z2325,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z823 1),Z1594,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z342 7),Z3947,(R u7 Z342 7),(R u7 Z342 7)⟩,Z989,(R Z1844 u44 44),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z515 u43 43),Z4024,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1196,(R Z2167 u122 122),Z3424⟩,⟨⟨Z690,Z4115,Z690,Z690⟩,Z1461,(R u126 Z2371 126),Z3614⟩⟩,⟨⟨⟨Z156,Z3868,Z156,Z156⟩,Z866,(R Z1629 u28 28),Z2693⟩,⟨⟨(R u65 Z415 65),Z3966,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1022 u92 92),(R u37 (R Z1888 u5 5) 37),(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4045,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u57 Z1248 57),(R u107 Z2253 107),Z3456⟩,⟨⟨(R u71 Z733 71),Z4148,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1502,Z2432,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3713,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z774,Z1553,(R u57 Z2493 57)⟩,⟨⟨Z247,Z3908,Z247,Z247⟩,Z919,Z1712,(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨Z459,Z3989,Z459,Z459⟩,(R Z1101 u54 54),Z2026,Z3323⟩,⟨⟨(R Z620 u5 5),Z4070,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1313 u58 58),(R u37 Z2285 37),Z3531⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,Z801,Z1580,Z2618⟩,⟨⟨(R u71 Z327 71),Z3930,(R u71 Z327 71),(R u71 Z327 71)⟩,Z954,(R u107 Z1799 107),(R u121 Z2941 121)⟩,⟨⟨Z484,(R Z4008 u86 86),Z484,Z484⟩,(R u71 Z1169 71),(R u121 (R u107 Z2106 107) 121),Z3372⟩,⟨⟨Z654,(R Z4097 u60 60),Z654,Z654⟩,(R Z1366 u28 28),Z2336,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z840 65),Z1600,Z2657⟩,⟨⟨(R u71 Z363 71),Z3951,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z994 u28 28),Z1849,(R u57 Z3118 57)⟩,⟨⟨(R u107 Z523 107),Z4029,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u120 Z1215 120),(R u107 Z2201 107),Z3432⟩,⟨⟨Z703,(R Z4121 u114 114),Z703,Z703⟩,Z1471,Z2385,Z3618⟩⟩,⟨⟨⟨Z160,Z3882,Z160,Z160⟩,Z875,Z1634,Z2806⟩,⟨⟨(R u65 Z424 65),Z3970,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1028,(R u37 Z1906 37),Z3230⟩,⟨⟨Z576,Z4051,Z576,Z576⟩,(R u57 Z1254 57),(R u107 Z2257 107),Z3481⟩,⟨⟨(R u71 Z742 71),(R (R Z4155 u60 60) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1508,Z2444,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R u65 Z23 65),(R u65 Z23 65)⟩,Z778,Z1559,(R (R Z2537 u114 114) u117 117)⟩,⟨⟨Z267,Z3914,Z267,Z267⟩,Z926,Z1727,(R u57 Z2920 57)⟩,⟨⟨Z469,Z3994,Z469,Z469⟩,(R u7 Z1137 7),Z2055,Z3328⟩,⟨⟨Z628,(R Z4076 u60 60),Z628,Z628⟩,(R (R Z1336 u92 92) u122 122),Z2299,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R u65 Z62 65),(R u65 Z62 65)⟩,Z806,Z1584,Z2630⟩,⟨⟨(R u71 Z332 71),Z3939,(R u71 Z332 71),(R u71 Z332 71)⟩,Z966,Z1824,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z488,(R (R Z4014 u60 60) u86 86),Z488,Z488⟩,(R u71 Z1175 71),Z2135,Z3385⟩,⟨⟨Z663,Z4104,Z663,Z663⟩,Z1384,Z2347,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u65 Z849 65),Z1606,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z368 71),(R Z3957 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1000,Z1868,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z531,Z4035,Z531,Z531⟩,(R u120 Z1227 120),(R (R u107 Z2217 107) u123 123),Z3437⟩,⟨⟨(R u7 Z710 7),(R Z4127 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1494,(R u107 Z2409 107),Z3635⟩⟩,⟨⟨⟨Z178,Z3895,Z178,Z178⟩,Z879,(R Z1656 u128 128),(R Z2829 u56 56)⟩,⟨⟨Z444,Z3975,Z444,Z444⟩,Z1041,(R u37 Z1912 37),Z3236⟩,⟨⟨Z585,Z4055,Z585,Z585⟩,(R u121 Z1271 121),Z2261,Z3505⟩,⟨⟨(R u71 Z749 71),(R Z4166 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1517,(R Z2457 u44 44),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,Z790,Z1564,(R Z2565 u58 58)⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z3920,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z940,Z1732,(R u57 Z2924 57)⟩,⟨⟨Z476,(R Z4000 u86 86),Z476,Z476⟩,(R u7 Z1148 7),Z2064,Z3334⟩,⟨⟨Z638,Z4085,Z638,Z638⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2311 101),Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R u65 Z66 65),(R u65 Z66 65)⟩,Z810,Z1589,(R Z2641 u123 123)⟩,⟨⟨(R u7 Z338 7),Z3943,(R u7 Z338 7),(R u7 Z338 7)⟩,Z974,(R Z1839 u44 44),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z494,Z4019,Z494,Z494⟩,Z1184,(R Z2142 u58 58),Z3395⟩,⟨⟨Z678,Z4109,Z678,Z678⟩,(R (R Z1391 u92 92) u123 123),Z2359,Z3602⟩⟩,⟨⟨⟨Z152,Z3841,Z152,Z152⟩,(R u65 Z856 65),Z1615,Z2683⟩,⟨⟨Z387,Z3962,Z387,Z387⟩,(R Z1018 u92 92),(R u37 Z1874 37),(R u121 Z3150 121)⟩,⟨⟨Z546,Z4040,Z546,Z546⟩,(R u57 Z1239 57),(R (R u107 Z2222 107) u123 123),Z3446⟩,⟨⟨(R u7 Z719 7),Z4135,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1498,Z2418,Z3651⟩⟩,⟨⟨⟨Z182,Z3899,Z182,Z182⟩,Z884,(R u37 (R u1 Z1666 1) 37),Z2850⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R u37 (R u7 Z1973 7) 37),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z595 u92 92),Z4060,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1279 121),Z2265,Z3510⟩,⟨Z761,(R u126 Z1530 126),Z2470,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,Z770,(R u126 Z1542 126),(R Z2487 u128 128)⟩,⟨⟨Z189,Z3904,Z189,Z189⟩,(R (R Z915 u86 86) u114 114),(R u101 (R u65 Z1698 65) 101),(R u120 Z2891 120)⟩,⟨⟨Z456,Z3986,Z456,Z456⟩,Z1088,(R u101 (R u71 Z2000 71) 101),Z3319⟩,⟨⟨Z602,Z4067,Z602,Z602⟩,(R (R Z1310 u28 28) u58 58),Z2275,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,Z797,Z1571,Z2613⟩,⟨⟨(R u71 Z320 71),(R Z3927 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,Z948,Z1765,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z481,(R Z4005 u86 86),Z481,Z481⟩,(R u71 Z1163 71),(R u121 Z2096 121),Z3351⟩,⟨⟨(R Z651 u69 69),(R Z4092 u114 114),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1363 u28 28),Z2329,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3809,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z827 1),Z1595,Z2647⟩,⟨⟨(R u7 Z344 7),Z3948,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z991 u28 28),Z1845,Z3105⟩,⟨⟨(R Z519 u43 43),Z4025,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1199,(R Z2168 u122 122),Z3425⟩,⟨⟨Z699,Z4118,Z699,Z699⟩,Z1468,(R u126 Z2374 126),Z3615⟩⟩,⟨⟨⟨Z157,Z3875,Z157,Z157⟩,Z868,Z1630,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z418 65),Z3967,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1023,(R u101 Z1895 101),Z3211⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4047 u60 60),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u57 Z1250 57),(R u107 Z2254 107),Z3458⟩,⟨⟨(R u71 Z736 71),(R Z4150 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1503,Z2435,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,Z775,Z1554,(R u57 Z2497 57)⟩,⟨⟨Z259,Z3909,Z259,Z259⟩,Z921,Z1723,(R u120 (R u118 Z2901 118) 120)⟩,⟨⟨Z460,Z3990,Z460,Z460⟩,(R Z1102 u54 54),Z2029,Z3324⟩,⟨⟨(R Z621 u5 5),Z4072,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2291 37),Z3534⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,Z802,Z1581,Z2620⟩,⟨⟨(R u71 Z328 71),(R Z3933 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,Z958,Z1814,(R u121 Z2942 121)⟩,⟨⟨Z485,(R Z4010 u86 86),Z485,Z485⟩,(R u71 Z1171 71),Z2117,Z3373⟩,⟨⟨Z656,(R Z4098 u60 60),Z656,Z656⟩,Z1367,Z2340,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3822,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z843 65),Z1603,Z2663⟩,⟨⟨(R u71 Z365 71),Z3953,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z995 u28 28),Z1853,(R u57 Z3123 57)⟩,⟨⟨Z525,(R Z4031 u60 60),Z525,Z525⟩,(R u120 Z1217 120),(R u107 Z2203 107),Z3433⟩,⟨⟨Z704,Z4122,Z704,Z704⟩,Z1472,Z2392,Z3619⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,Z876,Z1635,Z2817⟩,⟨⟨Z436,Z3971,Z436,Z436⟩,Z1032,(R u37 Z1907 37),Z3233⟩,⟨⟨Z577,Z4052,Z577,Z577⟩,(R u121 Z1265 121),(R u107 Z2258 107),Z3486⟩,⟨⟨(R u71 Z745 71),(R Z4157 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1511,Z2445,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,Z785,Z1560,Z2544⟩,⟨⟨(R Z269 u5 5),Z3915,(R Z269 u5 5),(R Z269 u5 5)⟩,Z928,Z1728,(R u57 Z2921 57)⟩,⟨⟨Z470,(R Z3996 u60 60),Z470,Z470⟩,(R u7 Z1139 7),(R u120 Z2056 120),Z3330⟩,⟨⟨Z629,Z4078,Z629,Z629⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2304 101),Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R u65 Z63 65),(R u65 Z63 65)⟩,Z807,Z1585,Z2632⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3940,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z968,Z1828,(R u57 Z3010 57)⟩,⟨⟨Z490,(R Z4016 u86 86),Z490,Z490⟩,Z1177,(R (R Z2138 u44 44) u58 58),Z3386⟩,⟨⟨Z673,Z4105,Z673,Z673⟩,(R Z1388 u92 92),(R Z2353 u62 62),Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z851 65),Z1608,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z369 71),Z3959,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1002,Z1869,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R u107 Z535 107),Z4036,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u120 Z1228 120),(R (R u107 Z2219 107) u123 123),Z3439⟩,⟨⟨(R u7 Z713 7),Z4131,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1495,Z2411,Z3644⟩⟩,⟨⟨⟨Z179,Z3896,Z179,Z179⟩,Z880,(R (R Z1657 u92 92) u128 128),(R u120 Z2837 120)⟩,⟨⟨Z446,(R Z3977 u60 60),Z446,Z446⟩,(R Z1046 u5 5),(R Z1931 u54 54),Z3237⟩,⟨⟨Z587,Z4056,Z587,Z587⟩,(R u121 Z1274 121),Z2262,Z3506⟩,⟨(R u71 Z751 71),(R Z1525 u62 62),(R Z2458 u44 44),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,Z791,Z1565,(R (R Z2566 u54 54) u58 58)⟩,⟨⟨(R u7 Z303 7),Z3921,(R u7 Z303 7),(R u7 Z303 7)⟩,Z943,Z1735,(R u57 Z2925 57)⟩,⟨⟨Z477,(R Z4001 u86 86),Z477,Z477⟩,(R u7 Z1149 7),(R u57 Z2070 57),Z3335⟩,⟨⟨Z644,Z4086,Z644,Z644⟩,Z1341,(R u101 Z2313 101),Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,Z811,Z1590,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z339 7),Z3944,(R u7 Z339 7),(R u7 Z339 7)⟩,Z976,(R Z1840 u44 44),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z496,Z4021,Z496,Z496⟩,Z1187,(R (R Z2143 u44 44) u58 58),Z3397⟩,⟨⟨Z681,(R Z4111 u60 60),Z681,Z681⟩,(R (R Z1392 u92 92) u123 123),(R u126 Z2361 126),Z3604⟩⟩,⟨⟨⟨Z153,Z3854,Z153,Z153⟩,Z859,Z1626,(R u120 Z2690 120)⟩,⟨⟨(R u1 Z398 1),Z3963,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1019,(R u37 Z1876 37),(R u126 (R u118 Z3192 118) 126)⟩,⟨⟨Z548,Z4041,Z548,Z548⟩,(R u57 Z1242 57),(R u107 Z2250 107),Z3449⟩,⟨⟨(R u7 Z722 7),(R Z4137 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1499,(R u107 Z2420 107),Z3652⟩⟩,⟨⟨⟨Z184,Z3900,Z184,Z184⟩,Z892,(R u37 (R u1 Z1672 1) 37),(R Z2858 u117 117)⟩,⟨⟨Z452,Z3982,Z452,Z452⟩,(R (R (R Z1074 u69 69) u86 86) u117 117),(R u37 (R u7 Z1974 7) 37),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z596 u92 92),(R Z4062 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1280 121),Z2266,Z3512⟩,⟨Z764,(R u126 Z1533 126),(R Z2482 u128 128),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,Z771,(R u126 Z1545 126),Z2488⟩,⟨⟨Z190,Z3906,Z190,Z190⟩,(R (R Z916 u86 86) u114 114),(R u101 (R u65 Z1703 65) 101),(R u120 Z2892 120)⟩,⟨⟨Z457,Z3987,Z457,Z457⟩,(R Z1098 u54 54),Z2011,Z3321⟩,⟨⟨Z605,Z4068,Z605,Z605⟩,(R (R Z1311 u28 28) u58 58),Z2276,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,Z798,Z1572,Z2615⟩,⟨⟨(R u71 Z321 71),(R Z3928 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,Z950,(R Z1787 u43 43),(R u121 Z2939 121)⟩,⟨⟨Z482,(R Z4006 u86 86),Z482,Z482⟩,(R u71 Z1165 71),(R u121 Z2100 121),Z3353⟩,⟨⟨Z652,Z4093,Z652,Z652⟩,(R Z1364 u28 28),Z2330,Z3577⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,(R u1 Z830 1),Z1597,Z2650⟩,⟨⟨Z360,Z3949,Z360,Z360⟩,(R Z992 u28 28),Z1846,(R u57 Z3116 57)⟩,⟨⟨Z520,Z4027,Z520,Z520⟩,(R Z1205 u56 56),(R Z2169 u122 122),Z3427⟩,⟨⟨Z701,Z4119,Z701,Z701⟩,Z1469,(R Z2377 u102 102),Z3616⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,Z871,(R Z1631 u28 28),(R u37 Z2716 37)⟩,⟨⟨(R u65 Z421 65),Z3968,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1025,(R u101 Z1898 101),Z3218⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4049,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u57 Z1251 57),(R u107 Z2255 107),Z3477⟩,⟨⟨(R u71 Z739 71),Z4152,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1505,Z2437,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,Z776,Z1557,(R u57 Z2503 57)⟩,⟨⟨Z261,Z3910,Z261,Z261⟩,Z922,Z1724,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z461,Z3992,Z461,Z461⟩,(R u7 Z1132 7),(R Z2034 u56 56),Z3325⟩,⟨⟨(R Z625 u5 5),(R Z4073 u114 114),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1320,(R u37 Z2294 37),Z3536⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,Z803,Z1582,Z2623⟩,⟨⟨(R u71 Z330 71),(R Z3934 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z961,Z1818,(R u121 Z2943 121)⟩,⟨⟨Z486,(R (R Z4011 u86 86) u114 114),Z486,Z486⟩,(R u71 Z1172 71),Z2124,Z3382⟩,⟨⟨Z657,Z4102,Z657,Z657⟩,Z1378,Z2342,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z845 65),Z1604,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u71 Z366 71),(R Z3954 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z996 u28 28),Z1865,(R u57 Z3124 57)⟩,⟨⟨(R u107 Z526 107),Z4033,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1225,(R u107 Z2205 107),Z3434⟩,⟨⟨Z705,Z4123,Z705,Z705⟩,Z1473,(R Z2404 u43 43),Z3620⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,Z877,(R (R Z1654 u92 92) u128 128),Z2821⟩,⟨⟨Z440,Z3973,Z440,Z440⟩,Z1034,(R u37 Z1909 37),Z3234⟩,⟨⟨Z579,Z4053,Z579,Z579⟩,(R u121 Z1268 121),(R u107 Z2259 107),Z3500⟩,⟨⟨(R u71 Z746 71),(R Z4159 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1512,Z2451,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3753,(R u65 Z26 65),(R u65 Z26 65)⟩,Z787,Z1562,(R (R Z2562 u54 54) u58 58)⟩,⟨⟨(R Z270 u5 5),Z3916,(R Z270 u5 5),(R Z270 u5 5)⟩,Z932,Z1729,(R u57 Z2922 57)⟩,⟨⟨Z472,Z3998,Z472,Z472⟩,(R u7 Z1145 7),(R u120 Z2057 120),Z3332⟩,⟨⟨Z631,Z4079,Z631,Z631⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2307 101),Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,Z808,Z1586,Z2636⟩,⟨⟨Z334,(R Z3941 u86 86),Z334,Z334⟩,Z969,Z1830,(R u57 Z3012 57)⟩,⟨⟨Z491,Z4017,Z491,Z491⟩,Z1182,(R (R Z2140 u44 44) u58 58),Z3388⟩,⟨⟨Z675,Z4107,Z675,Z675⟩,(R (R Z1389 u92 92) u123 123),(R Z2354 u62 62),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z853 65),Z1610,Z2681⟩,⟨⟨(R u71 Z370 71),Z3960,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1008,Z1870,(R u121 Z3143 121)⟩,⟨⟨(R u107 Z538 107),Z4037,(R u107 Z538 107),(R u107 Z538 107)⟩,(R Z1229 u86 86),(R (R u107 Z2220 107) u123 123),Z3443⟩,⟨⟨(R u7 Z714 7),Z4133,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1496,(R u107 Z2414 107),Z3645⟩⟩,⟨⟨⟨Z180,Z3897,Z180,Z180⟩,Z882,(R (R Z1658 u92 92) u128 128),(R u120 Z2839 120)⟩,⟨⟨Z447,Z3979,Z447,Z447⟩,(R Z1047 u5 5),(R u37 (R u7 Z1962 7) 37),Z3257⟩,⟨⟨(R Z593 u92 92),Z4058,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1276 121),Z2263,Z3508⟩,⟨Z758,Z1527,(R Z2460 u44 44),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3758,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z794,Z1566,(R (R Z2567 u54 54) u58 58)⟩,⟨⟨(R u7 Z304 7),Z3922,(R u7 Z304 7),(R u7 Z304 7)⟩,Z944,Z1753,(R u57 Z2926 57)⟩,⟨⟨Z478,(R Z4002 u86 86),Z478,Z478⟩,Z1151,(R u57 Z2074 57),Z3337⟩,⟨⟨(R Z646 u69 69),Z4089,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1355,(R u101 Z2316 101),Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z814 1),Z1591,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z340 7),Z3945,(R u7 Z340 7),(R u7 Z340 7)⟩,Z977,(R Z1842 u44 44),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z499,Z4022,Z499,Z499⟩,Z1193,(R Z2164 u122 122),Z3408⟩,⟨⟨Z685,Z4113,Z685,Z685⟩,(R Z1393 u123 123),(R u126 Z2365 126),Z3610⟩⟩,⟨⟨⟨Z154,Z3861,Z154,Z154⟩,Z864,(R Z1627 u28 28),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z402 1),Z3964,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1020 u92 92),(R u37 Z1883 37),(R u126 (R u118 Z3193 118) 126)⟩,⟨⟨(R Z568 u44 44),Z4043,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u57 Z1244 57),(R u107 Z2251 107),Z3452⟩,⟨⟨(R u7 Z723 7),Z4139,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1500,(R u107 Z2421 107),Z3653⟩⟩,⟨⟨⟨Z185,(R Z3901 u86 86),Z185,Z185⟩,Z904,(R u37 (R u1 Z1677 1) 37),(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨Z453,Z3983,Z453,Z453⟩,Z1078,(R u101 (R u71 Z1988 71) 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z597 u92 92),Z4064,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1282,Z2267,Z3515⟩,⟨Z765,(R u126 Z1536 126),(R Z2484 u128 128),Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,Z772,(R Z1547 u86 86),(R u57 Z2490 57)⟩,⟨⟨Z191,Z3907,Z191,Z191⟩,Z917,(R u101 (R u65 Z1704 65) 101),(R u120 (R u118 Z2897 118) 120)⟩,⟨⟨Z458,Z3988,Z458,Z458⟩,(R Z1100 u54 54),Z2022,Z3322⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2278 37),Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,Z799,Z1579,Z2616⟩,⟨⟨(R u71 Z322 71),Z3929,(R u71 Z322 71),(R u71 Z322 71)⟩,Z952,(R Z1791 u43 43),(R u121 Z2940 121)⟩,⟨⟨Z483,(R Z4007 u86 86),Z483,Z483⟩,(R u71 Z1167 71),(R u121 (R u107 Z2102 107) 121),Z3359⟩,⟨⟨Z653,Z4094,Z653,Z653⟩,(R Z1365 u28 28),Z2333,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3820,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z833,Z1598,Z2651⟩,⟨⟨(R u71 Z362 71),Z3950,(R u71 Z362 71),(R u71 Z362 71)⟩,Z993,Z1848,(R u57 Z3117 57)⟩,⟨⟨Z522,(R Z4028 u114 114),Z522,Z522⟩,Z1213,(R u107 Z2200 107),Z3430⟩,⟨⟨Z702,(R Z4120 u114 114),Z702,Z702⟩,Z1470,Z2382,Z3617⟩⟩,⟨⟨⟨Z159,Z3881,Z159,Z159⟩,Z873,(R Z1632 u28 28),(R Z2722 u54 54)⟩,⟨⟨(R u65 Z422 65),Z3969,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1027,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3225⟩,⟨⟨Z573,Z4050,Z573,Z573⟩,(R u57 Z1253 57),(R u107 Z2256 107),Z3479⟩,⟨⟨(R u71 Z740 71),(R Z4153 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1506,Z2439,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,Z777,Z1558,(R u121 Z2529 121)⟩,⟨⟨Z264,Z3913,Z264,Z264⟩,Z924,Z1726,(R u57 Z2919 57)⟩,⟨⟨Z467,(R Z3993 u114 114),Z467,Z467⟩,(R u7 Z1135 7),(R u120 Z2054 120),Z3327⟩,⟨⟨Z626,Z4074,Z626,Z626⟩,Z1331,(R u37 Z2296 37),Z3538⟩⟩,⟨⟨⟨Z61,Z3780,Z61,Z61⟩,Z804,Z1583,Z2624⟩,⟨⟨(R u71 Z331 71),Z3938,(R u71 Z331 71),(R u71 Z331 71)⟩,Z964,Z1822,(R u121 Z2944 121)⟩,⟨⟨Z487,(R Z4012 u86 86),Z487,Z487⟩,(R u71 Z1174 71),Z2126,Z3384⟩,⟨⟨Z659,Z4103,Z659,Z659⟩,Z1381,Z2344,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z847 65),Z1605,(R u120 Z2678 120)⟩,⟨⟨(R u71 Z367 71),Z3955,(R u71 Z367 71),(R u71 Z367 71)⟩,Z999,Z1867,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R u107 Z529 107),Z4034,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u120 Z1226 120),(R u107 Z2214 107),Z3436⟩,⟨⟨(R u7 Z707 7),(R Z4126 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1476,(R Z2408 u43 43),Z3632⟩⟩,⟨⟨⟨Z164,Z3886,Z164,Z164⟩,Z878,(R (R Z1655 u92 92) u128 128),Z2824⟩,⟨⟨Z443,(R Z3974 u114 114),Z443,Z443⟩,Z1038,(R u37 Z1910 37),Z3235⟩,⟨⟨Z583,Z4054,Z583,Z583⟩,(R u121 Z1270 121),Z2260,Z3501⟩,⟨⟨(R u71 Z748 71),Z4161,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1514,(R Z2456 u44 44),Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,Z788,Z1563,(R (R Z2563 u54 54) u58 58)⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z3919,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z935,Z1730,(R u57 Z2923 57)⟩,⟨⟨Z473,(R Z3999 u86 86),Z473,Z473⟩,(R u7 Z1146 7),(R Z2059 u102 102),Z3333⟩,⟨⟨Z635,Z4080,Z635,Z635⟩,(R Z1339 u122 122),(R u101 Z2310 101),Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R u65 Z65 65),(R u65 Z65 65)⟩,Z809,Z1588,Z2639⟩,⟨⟨(R u7 Z335 7),Z3942,(R u7 Z335 7),(R u7 Z335 7)⟩,Z970,Z1831,(R u57 Z3014 57)⟩,⟨⟨Z493,Z4018,Z493,Z493⟩,Z1183,(R (R Z2141 u44 44) u58 58),Z3390⟩,⟨⟨Z677,(R Z4108 u114 114),Z677,Z677⟩,(R (R Z1390 u92 92) u123 123),(R u126 Z2358 126),Z3599⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,(R u65 Z854 65),Z1614,Z2682⟩,⟨⟨Z386,(R Z3961 u86 86),Z386,Z386⟩,(R Z1017 u92 92),(R u37 Z1873 37),(R u121 Z3144 121)⟩,⟨⟨Z540,Z4038,Z540,Z540⟩,Z1235,(R (R u107 Z2221 107) u123 123),Z3445⟩,⟨⟨(R u7 Z716 7),(R Z4134 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1497,(R u107 Z2415 107),Z3647⟩⟩,⟨⟨⟨Z181,Z3898,Z181,Z181⟩,Z883,Z1659,(R u120 Z2841 120)⟩,⟨⟨Z450,(R Z3980 u86 86),Z450,Z450⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),(R u37 (R u7 Z1971 7) 37),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z594,(R Z4059 u114 114),Z594,Z594⟩,(R u121 Z1277 121),Z2264,Z3509⟩,⟨Z759,Z1529,(R Z2461 u44 44),Z3691⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,Z795,Z1568,Z2594⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3925,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z945,(R (R Z1761 u102 102) u114 114),(R u57 Z2927 57)⟩,⟨⟨Z479,(R Z4003 u86 86),Z479,Z479⟩,(R u71 Z1158 71),(R Z2086 u43 43),Z3338⟩,⟨⟨(R Z647 u69 69),Z4090,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1358,(R u101 Z2317 101),Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z817 1),Z1592,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z341 7),Z3946,(R u7 Z341 7),(R u7 Z341 7)⟩,Z982,(R Z1843 u44 44),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z514,Z4023,Z514,Z514⟩,Z1194,(R Z2166 u122 122),Z3417⟩,⟨⟨Z686,Z4114,Z686,Z686⟩,Z1447,(R u126 Z2367 126),Z3613⟩⟩,⟨⟨⟨Z155,Z3866,Z155,Z155⟩,Z865,(R Z1628 u28 28),(R u120 Z2692 120)⟩,⟨⟨Z410,Z3965,Z410,Z410⟩,(R Z1021 u92 92),(R u37 Z1885 37),(R u126 (R u118 Z3204 118) 126)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4044 u114 114),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u57 Z1245 57),(R u107 Z2252 107),Z3454⟩,⟨⟨(R u7 Z725 7),(R Z4147 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1501,(R u107 Z2427 107),Z3654⟩⟩,⟨⟨⟨Z186,(R Z3902 u86 86),Z186,Z186⟩,(R (R Z912 u86 86) u114 114),(R u37 (R u1 Z1678 1) 37),(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨Z454,Z3984,Z454,Z454⟩,Z1079,(R u101 (R u71 Z1997 71) 101),Z3274⟩,⟨⟨(R Z598 u92 92),Z4065,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1288,Z2268,Z3519⟩,⟨Z768,Z1538,(R Z2485 u128 128),Z3703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
