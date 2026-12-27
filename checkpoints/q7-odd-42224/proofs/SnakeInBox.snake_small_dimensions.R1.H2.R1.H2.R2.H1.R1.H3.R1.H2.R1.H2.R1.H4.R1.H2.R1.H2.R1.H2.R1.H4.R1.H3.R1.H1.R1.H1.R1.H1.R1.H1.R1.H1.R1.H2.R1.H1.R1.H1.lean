import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 15436734566) (lf 141841429446662) (lf 141841429446662)) (lf 132503030800529) (lf 69825498701915) (lf 3244315)) (node (lf 14027202705) (lf 69823216705591) (lf 1071984270166999206) (lf 3375457)) (node (lf 4362346513) (lf 8560262138234951729288) (lf 132507192090855) (lf 1966087)) (node (lf 92919941079177) (lf 1761367) (lf 1711436586065690716) (lf 12482797626))) (node (node (node (lf 882795696314450053) (lf 123159664394326) (lf 882795696314450053) (lf 882795696314450053)) (lf 1396146124410372118) (lf 53332690018337) (lf 3309867)) (node (lf 6715326495144419672198) (lf 140200551833759) (lf 132506789388457) (lf 3506535)) (node (lf 12013854883) (lf 7315497029) (lf 16174948529) (lf 14362542166)) (node (lf 102815948431523) (lf 1777753) (lf 17114833137) (lf 109964048269376))) (node (node (node (lf 92919001391241) (lf 139653278580836) (lf 92919001391241) (lf 92919001391241)) (lf 136901614297257) (lf 7181492323) (lf 3522875)) (node (lf 120407194820755) (lf 581699) (lf 9224444023324234498218) (lf 3391869)) (node (lf 125905424130181) (lf 1958095) (lf 1859795) (lf 123156577386536)) (node (lf 4228259887) (lf 123709622395033) (lf 1144052860462170336) (lf 1736899))) (node (node (lf 1302663) (lf 9224218816401005428890) (lf 9003074085041039229124) (lf 3293515)) (node (lf 4228112407) (lf 125908377182341) (lf 132507057823949) (lf 12482723847)) (node (lf 127004935774371) (lf 1522266157846519874) (lf 8389615707) (lf 138550008840236)) (node (lf 35737416605737) (lf 9224371956933029675162) (lf 3482023) (lf 13893173320)))) (node (node (node (node (lf 1597573) (lf 2031823) (lf 1597573) (lf 1597573)) (lf 417827) (lf 69825498701855) (lf 3522845)) (node (lf 1237015) (lf 69823216672799) (lf 132506789404901) (lf 3490145)) (node (lf 106113677910169) (lf 1695949) (lf 140203773452463) (lf 16912449543)) (node (lf 8560118009301034123428) (lf 47834326425623) (lf 16980353213) (lf 13893058618))) (node (node (node (lf 581639) (lf 16644751446) (lf 581639) (lf 581639)) (lf 100617327796375) (lf 12986944728738600517664) (lf 3375413)) (node (lf 119307280507017) (lf 175926223028272) (lf 136905372803273) (lf 3244399)) (node (lf 3020202019) (lf 14832771277) (lf 1007667) (lf 16912679036)) (node (lf 837765199746654370) (lf 136903762043093) (lf 17114734817) (lf 117660629778496))) (node (node (node (lf 6198790635083801870468) (lf 139653412798566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 136902151184537) (lf 15772475619) (lf 3408193)) (node (lf 119859250970779) (lf 1630403) (lf 68726792478765) (lf 3506557)) (node (lf 1026915284114751620) (lf 53331750363153) (lf 16980582645) (lf 16644374568)) (node (lf 7449600047) (lf 1794139) (lf 1135043461647171776) (lf 15301640259))) (node (node (lf 927837191354318982) (lf 138551351550138) (lf 9003074083391570215076) (lf 3277139)) (node (lf 10805829783) (lf 127008023060679) (lf 132507057627309) (lf 1597575)) (node (lf 100617059360931) (lf 14698602707) (lf 8523833403) (lf 12214362166)) (node (lf 11215841098488869093392) (lf 8389369947) (lf 3326221) (lf 16644636744)))) (node (node (node (node (lf 1597587) (lf 17047347326) (lf 1597587) (lf 1597587)) (lf 12282388627) (lf 123710025195735) (lf 3211559)) (node (lf 87421443301523) (lf 106115691372719) (lf 136905372803303) (lf 3391845)) (node (lf 1008911880453079184) (lf 1794255) (lf 9372026984762097385646) (lf 11275534376)) (node (lf 8560118009301034107016) (lf 12617996333166656798742) (lf 1720444884832075870) (lf 125356808634426))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 855785096552530070) (lf 15101321377) (lf 3506485)) (node (lf 972865490711134344) (lf 175926222913568) (lf 9150666052579048063176) (lf 3482023)) (node (lf 6778331173) (lf 15906611405) (lf 1666398938913718322) (lf 102265856147496)) (node (lf 11068262641749675245580) (lf 119311441666201) (lf 16980582593) (lf 16107700288))) (node (node (node (lf 5167521805) (lf 16913465468) (lf 5167521805) (lf 5167521805)) (lf 11585104751532957909034) (lf 1603340847750594628) (lf 3547567)) (node (lf 761889) (lf 55530505183301) (lf 68726792233005) (lf 3408255)) (node (lf 56627600613411) (lf 132506252353737) (lf 16980549845) (lf 105564659515436)) (node (lf 12819226795) (lf 104576584825608357357961242) (lf 3227907) (lf 1966275))) (node (node (lf 5436088337) (lf 35738356244527) (lf 1612349146651181126) (lf 3473751)) (node (lf 12819095707) (lf 1646665) (lf 139104127393965) (lf 1736711)) (node (lf 8486285992611741450374) (lf 121510330785989) (lf 17114816731) (lf 14228570166)) (node (lf 132503030849705) (lf 8389369933) (lf 3260687) (lf 1736911)))) (node (node (node (node (lf 13221568645) (lf 1966292) (lf 13221568645) (lf 13221568645)) (lf 20669939748) (lf 9371954918371161129118) (lf 3408169)) (node (lf 118208171548823) (lf 105015911309471) (lf 136904835915945) (lf 3359079)) (node (lf 87650737709102135901454371) (lf 1925339) (lf 16175177961) (lf 1245251)) (node (lf 58827831861283) (lf 999917878962176150) (lf 17114816751) (lf 138550948364346))) (node (node (node (lf 84122371432581) (lf 139653010145376) (lf 84122371432581) (lf 84122371432581)) (lf 106115288719529) (lf 1859683) (lf 3424567)) (node (lf 972878685320454280) (lf 12953559201) (lf 7449960491) (lf 3449251)) (node (lf 125905424130211) (lf 909391) (lf 2007219) (lf 11274936360)) (node (lf 8707655931444491223180) (lf 136903762026697) (lf 16712081633) (lf 13422362691))) (node (node (lf 9961593105864873607174) (lf 7010609527555859234970) (lf 130307766132963) (lf 3457353)) (node (lf 4228128799) (lf 117111478853765) (lf 139104127639781) (lf 3539327)) (node (lf 56628540137507) (lf 8265082710607389065360) (lf 16712016057) (lf 125355869110316)) (node (lf 16040583343) (lf 14967070931) (lf 3293443) (lf 16913031292))) (node (node (lf 10805715081) (lf 35738356211743) (lf 128108608643239) (lf 3359067)) (node (lf 1318945) (lf 128107132035269) (lf 69826438324327) (lf 15033171975)) (node (lf 1333091880732508196) (lf 1098999269854716114) (lf 2072701) (lf 16644489270)) (node (lf 132503030833321) (lf 139103053717709) (lf 3211543) (lf 15034081376))))) (node (node (node (node (node (lf 1106053) (lf 1966159) (lf 1106053) (lf 1106053)) (lf 1466419) (lf 53332690034719) (lf 3277083)) (node (lf 7674638256168252833928) (lf 69823216705583) (lf 1044962122311188646) (lf 3408225)) (node (lf 6509830161) (lf 8560262142083443769480) (lf 140203907735783) (lf 1966215)) (node (lf 128104447402121) (lf 48934106587207) (lf 208915598770268) (lf 13087752250))) (node (node (node (lf 73735) (lf 125358687682646) (lf 73735) (lf 73735)) (lf 1396149973036613654) (lf 53332555800609) (lf 3391789)) (node (lf 7896026205551422750854) (lf 9371810785588751483038) (lf 136904835899593) (lf 3539303)) (node (lf 8338730055520019054755) (lf 7315628109) (lf 8892402629997261095088) (lf 15033630816)) (node (lf 129204227498147) (lf 53332287348809) (lf 17114800369) (lf 12885549120))) (node (node (node (lf 110511187435657) (lf 16108011622) (lf 110511187435657) (lf 110511187435657)) (lf 136901614297241) (lf 15504023779) (lf 3277119)) (node (lf 120409073901723) (lf 680003) (lf 1941613) (lf 3416479)) (node (lf 125905692565637) (lf 1712209) (lf 1859763) (lf 125355600674856)) (node (lf 7449485359) (lf 136904298930329) (lf 1144052860462039232) (lf 14362001475))) (node (node (lf 1433735) (lf 9224227823600260169882) (lf 9003074085041039229092) (lf 3342667)) (node (lf 6375596055) (lf 8412634141899923931268) (lf 132507057823917) (lf 12483354682)) (node (lf 100617059377319) (lf 14430150867) (lf 8389615675) (lf 139649520484396)) (node (lf 35737416605713) (lf 1810525) (lf 3514795) (lf 14228717640)))) (node (node (node (node (lf 1204359) (lf 16912449615) (lf 1204359) (lf 1204359)) (lf 3959873587) (lf 69825364451415) (lf 3522847)) (node (lf 47832447049751) (lf 96111964126363120197550110) (lf 136904835916005) (lf 3514795)) (node (lf 123705863954585) (lf 1679555) (lf 9372026984762366017742) (lf 16912539772)) (node (lf 8560081976655523119240) (lf 12617996333166656897094) (lf 9335178535360133824700) (lf 14228602938))) (node (node (node (lf 1122439) (lf 138552827412566) (lf 1122439) (lf 1122439)) (lf 105015642742935) (lf 12986944728738600452128) (lf 3391797)) (node (lf 101715631349897) (lf 175926223028256) (lf 136905372803241) (lf 3285391)) (node (lf 6778298403) (lf 14832738501) (lf 811091) (lf 17046896766)) (node (lf 1053937981860438178) (lf 119311441764505) (lf 17114734785) (lf 123158187999296))) (node (node (node (lf 7379382255801213173892) (lf 2031856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 136901614182553) (lf 15504007331) (lf 3440961)) (node (lf 270363) (lf 1728707) (lf 68726792429645) (lf 3539325)) (node (lf 1026915284316102788) (lf 12396576851988690042896) (lf 16712114405) (lf 138549740404776)) (node (lf 11879702695) (lf 6376104027) (lf 3162371) (lf 15302418532))) (node (node (lf 1187857) (lf 138551150198956) (lf 9003074085041038983332) (lf 3359063)) (node (lf 12819112095) (lf 7896134315035445444742) (lf 139104127590605) (lf 13422362631)) (node (lf 127005875298467) (lf 14430134419) (lf 16980599019) (lf 109963377180726)) (node (lf 97318524526761) (lf 68725987057741) (lf 3162383) (lf 138551887888456)))) (node (node (node (node (lf 1597603) (lf 14363033686) (lf 1597603) (lf 1597603)) (lf 12550824099) (lf 123710025195679) (lf 3227943)) (node (lf 100615582834835) (lf 106115691372703) (lf 132506789404873) (lf 3424613)) (node (lf 1335331) (lf 1925327) (lf 16175194349) (lf 12215058486)) (node (lf 1400875) (lf 12617996332616565440534) (lf 1720444884832075838) (lf 126456320278586))) (node (node (node (lf 1122313) (lf 16107962464) (lf 1122313) (lf 1122313)) (lf 828762948696850582) (lf 15101272273) (lf 3522869)) (node (lf 972878685320454294) (lf 12953575613) (lf 8855486620552901755048) (lf 3359091)) (node (lf 6778363941) (lf 1695823) (lf 2056437) (lf 105564391079976)) (node (lf 11068532859376786243596) (lf 136903762043033) (lf 16980517089) (lf 16644571200))) (node (node (node (lf 1207006484530069517) (lf 17047683198) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 11585104751532957909018) (lf 1603340847750594596) (lf 3178821)) (node (lf 1279072873855795212) (lf 1459208065542299714) (lf 13429720636300764741676) (lf 3441023)) (node (lf 30239724216359) (lf 132505178546321) (lf 16443547861) (lf 13892943916)) (node (lf 16040452267) (lf 14967087323) (lf 3252619) (lf 2031683))) (node (node (lf 5436219409) (lf 35738356244511) (lf 1612349146651181094) (lf 3490135)) (node (lf 12819095703) (lf 44535120453701) (lf 9298240007368015970476) (lf 1736839)) (node (lf 8486322024707295297670) (lf 121510599237829) (lf 17114816699) (lf 117659958689846)) (node (lf 132504104607919) (lf 123709890978005) (lf 3293455) (lf 14362001487)))) (node (node (node (node (lf 11074117765) (lf 2031828) (lf 11074117765) (lf 11074117765)) (lf 1499191) (lf 9371950412022486253726) (lf 3424553)) (node (lf 118209782161559) (lf 140200551866551) (lf 128108608430249) (lf 3408231)) (node (lf 11208532131) (lf 1053962173398220994) (lf 16175177937) (lf 1245263)) (node (lf 10994736874783114616866) (lf 972895731106496662) (lf 17114718399) (lf 139650460008506))) (node (node (node (lf 92918464454789) (lf 16107995236) (lf 92918464454789) (lf 92918464454789)) (lf 106115288719513) (lf 6913040483) (lf 3506487)) (node (lf 3959676955) (lf 12953526433) (lf 16040960235) (lf 3187075)) (node (lf 125905692565667) (lf 1712335) (lf 2056419) (lf 13892911144)) (node (lf 8707709976289488437388) (lf 119311307448473) (lf 16712081601) (lf 1695811))) (node (node (lf 1302673) (lf 9224227824150620029098) (lf 128108474425541) (lf 3195211)) (node (lf 6375612447) (lf 125907571875973) (lf 130307900350637) (lf 1245191)) (node (lf 88858040197222780681601030) (lf 8855446076609906966672) (lf 1121530463204868280) (lf 126455380754476)) (node (lf 1450033) (lf 16846151899) (lf 3326211) (lf 17046683715))) (node (node (lf 14026940553) (lf 69823350956087) (lf 128108608413863) (lf 3244383)) (node (lf 4362346527) (lf 8560262142083443769540) (lf 69826438291503) (lf 15301640199)) (node (lf 1333088032240467976) (lf 1098997070630109380) (lf 1711436586065690716) (lf 138550679928886)) (node (lf 106114751766673) (lf 1135030266232520908) (lf 3227927) (lf 15301640271))))) (node (node (node (node (node (lf 1204357) (lf 1966287) (lf 1204357) (lf 1204357)) (lf 450611) (lf 69825498701911) (lf 3391773)) (node (lf 10403111059) (lf 69823216705567) (lf 1071984270166769830) (lf 3440993)) (node (lf 6510092321) (lf 8560262142083443753096) (lf 132507192058031) (lf 2031623)) (node (lf 128104447385737) (lf 52232775720983) (lf 16980484317) (lf 109963645616186))) (node (node (node (lf 188423) (lf 126458199326806) (lf 188423) (lf 188423)) (lf 11437260579116744491030) (lf 53332555735073) (lf 3178801)) (node (lf 88520954929289) (lf 1581121) (lf 136904835899561) (lf 3309933)) (node (lf 1351717) (lf 7315496973) (lf 1007715) (lf 1966232)) (node (lf 129205167038635) (lf 189121973370952) (lf 17114800353) (lf 13893107776))) (node (node (node (lf 110512261177481) (lf 16644882534) (lf 110512261177481) (lf 110512261177481)) (lf 106115288604825) (lf 15772459235) (lf 3350935)) (node (lf 120409073868947) (lf 811075) (lf 68726792478821) (lf 3441021)) (node (lf 774711505958748292) (lf 53331750395977) (lf 1728691) (lf 126455112319016)) (node (lf 7449468971) (lf 136903761928345) (lf 1144052859925168320) (lf 14362894422))) (node (node (lf 1433759) (lf 106115557187757) (lf 8707908163813707907236) (lf 3342673)) (node (lf 6375858207) (lf 8412670172895966150788) (lf 139104396091597) (lf 12885426183)) (node (lf 127005338443943) (lf 14698586323) (lf 8523833451) (lf 102266795671606)) (node (lf 35737416572945) (lf 68725987057755) (lf 3547567) (lf 123158724870216)))) (node (node (node (node (lf 1335431) (lf 16913129596) (lf 1335431) (lf 1335431)) (lf 12550856883) (lf 69825364418591) (lf 3522851)) (node (lf 1252030385236402182) (lf 106115691405495) (lf 128108608659657) (lf 3539297)) (node (lf 106113677861009) (lf 1794253) (lf 8855513644349823500462) (lf 17046683655)) (node (lf 8560118005452542083208) (lf 12617996333166656897046) (lf 2089087) (lf 117660227125306))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 7010591510958326464662) (lf 12986944728738332016672) (lf 3424565)) (node (lf 119307817394313) (lf 1441187619047604256) (lf 132506789159081) (lf 3309935)) (node (lf 3020234789) (lf 15906480325) (lf 811059) (lf 94569274638376)) (node (lf 1053944579064422562) (lf 123709622509721) (lf 16980582641) (lf 125357211287616))) (node (node (node (lf 7379454313395251101828) (lf 16913399932) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1116998273120780456) (lf 15772442787) (lf 3506497)) (node (lf 221197) (lf 1859779) (lf 68726792429613) (lf 3359103)) (node (lf 1368103) (lf 132506252353741) (lf 16712114389) (lf 139649252048936)) (node (lf 12819243183) (lf 6241869851) (lf 3195139) (lf 15435874371))) (node (node (lf 3288473613) (lf 1564735) (lf 1892455) (lf 3408215)) (node (lf 14966595743) (lf 8486430125394151096454) (lf 139104127590573) (lf 1695751)) (node (lf 127005875364007) (lf 14698569875) (lf 16980598971) (lf 12214460470)) (node (lf 106114751783085) (lf 6510321741) (lf 3211535) (lf 139651399532616)))) (node (node (node (node (lf 873787397950718084) (lf 15034122336) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550824083) (lf 140202699612375) (lf 3326247)) (node (lf 118207768879251) (lf 140200686117047) (lf 132506789404841) (lf 3457381)) (node (lf 2617548835) (lf 1794243) (lf 16175194345) (lf 12483493946)) (node (lf 32438613270563) (lf 122610110881991) (lf 1720444884831944766) (lf 16107651130))) (node (node (node (lf 40134926016521) (lf 16644833376) (lf 40134926016521) (lf 40134926016521)) (lf 855785096552431766) (lf 15101206689) (lf 3359031)) (node (lf 972878684850667656) (lf 12953575601) (lf 7449976939) (lf 3539315)) (node (lf 10773348923201055662114) (lf 663631) (lf 2007267) (lf 11274838056)) (node (lf 103915460010125) (lf 136904298930389) (lf 16980517057) (lf 138551351017536))) (node (node (node (lf 95117487743109) (lf 139654889193596) (lf 95117487743109) (lf 95117487743109)) (lf 11585104749883086422042) (lf 1603336999258325028) (lf 3227973)) (node (lf 1302559) (lf 117111747322053) (lf 132507057873125) (lf 3473791)) (node (lf 56628003282983) (lf 132506252353681) (lf 16712114361) (lf 14228488236)) (node (lf 12819226791) (lf 14832853203) (lf 3260675) (lf 2031811))) (node (node (lf 82209907429036952849055752) (lf 69823350956091) (lf 1612345298024710182) (lf 3539287)) (node (lf 14966579351) (lf 12101460473106039095364) (lf 9298226494919463764140) (lf 14362001415)) (node (lf 1384489) (lf 9003002018649834406084) (lf 16846250171) (lf 123157516910646)) (node (lf 106114751766697) (lf 139103053766869) (lf 3326223) (lf 14362992726)))) (node (node (node (node (lf 13221601413) (lf 16913170556) (lf 13221601413) (lf 13221601413)) (lf 1396149973036711974) (lf 1843297) (lf 3457321)) (node (lf 118209782145171) (lf 140200551866543) (lf 136905372803301) (lf 3424615)) (node (lf 11476967587) (lf 6241787981) (lf 16175177905) (lf 1695896)) (node (lf 10994736881380318601250) (lf 999917878962077846) (lf 1148555359906676926) (lf 12885450816))) (node (node (node (lf 92919001325701) (lf 16644866148) (lf 92919001325701) (lf 92919001325701)) (lf 136902151184567) (lf 7181475939) (lf 3522871)) (node (lf 1270064576834289691) (lf 7121298999747529801888) (lf 16846282987) (lf 3219847)) (node (lf 95119098552453) (lf 1695943) (lf 2056403) (lf 14228455464)) (node (lf 1433647) (lf 136903762026649) (lf 16711950529) (lf 1695939))) (node (node (lf 1433745) (lf 9224227824150620029082) (lf 130307497681061) (lf 3244363)) (node (lf 4228112411) (lf 125908377247941) (lf 139104127639725) (lf 11274616839)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 8523849851) (lf 16107536428)) (node (lf 35737416622125) (lf 14698569883) (lf 3350935) (lf 17047249022))) (node (node (lf 11879587985) (lf 69823350956079) (lf 131407143526599) (lf 3277151)) (node (lf 6509830175) (lf 7969930299079227113608) (lf 13503516619794991923246) (lf 15301927012)) (node (lf 1333091880732508168) (lf 1098999269653364932) (lf 208915598884972) (lf 139650191573046)) (node (lf 106114751733905) (lf 1826911) (lf 3277079) (lf 15302516836))))) (node (node (node (node (node (lf 1335429) (lf 2031695) (lf 1335429) (lf 1335429)) (lf 483379) (lf 53332690001951) (lf 3490077)) (node (lf 945853788618670227) (lf 69823216672815) (lf 1071983720075411622) (lf 3473761)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 140203773485287) (lf 2031751)) (node (lf 6789194545579406164104) (lf 52232641470487) (lf 16980484285) (lf 12482895930))) (node (node (node (lf 319495) (lf 16107880534) (lf 319495) (lf 319495)) (lf 105015642841239) (lf 12986944728738600517712) (lf 3211569)) (node (lf 119307817394327) (lf 35738356162593) (lf 128108474212521) (lf 3211631)) (node (lf 2751766563) (lf 14027432133) (lf 1007699) (lf 2031768)) (node (lf 129205167022243) (lf 119311441764553) (lf 17114800321) (lf 14228652096))) (node (node (node (lf 110512261243017) (lf 138553901154406) (lf 110512261243017) (lf 110512261243017)) (lf 136902151184553) (lf 15369789603) (lf 3375425)) (node (lf 119857371898002) (lf 1614019) (lf 59930565189677) (lf 3473789)) (node (lf 1026915284316102818) (lf 53331750395921) (lf 1126034062429536434) (lf 16107503656)) (node (lf 7449468967) (lf 9150593986187843240136) (lf 1144050660901912768) (lf 15033172035))) (node (node (lf 1695919) (lf 139100906021037) (lf 9003056068993060733092) (lf 3195219)) (node (lf 86441664369572614550798358) (lf 56630687899719) (lf 139104396091565) (lf 12886007872)) (node (lf 127005875314855) (lf 14295916691) (lf 8523833435) (lf 105565330604086)) (node (lf 11215908654132681343016) (lf 6510321755) (lf 3211529) (lf 16107765832)))) (node (node (node (node (lf 1335443) (lf 17046683727) (lf 1335443) (lf 1335443)) (lf 12282388643) (lf 105785658223678075989245982) (lf 3178789)) (node (lf 1252047977422446598) (lf 106115691405487) (lf 128108608659625) (lf 3375461)) (node (lf 123705863905425) (lf 1925325) (lf 9372026984762365821102) (lf 17046757502)) (node (lf 8560118009301034123400) (lf 12617969311018801217558) (lf 69827243663423) (lf 123157785346106))) (node (node (node (lf 1368199) (lf 125359358771296) (lf 1368199) (lf 1368199)) (lf 855785096552530086) (lf 12986944727638820388896) (lf 3473717)) (node (lf 828750302635278472) (lf 1441187619047604256) (lf 136904835670185) (lf 3342703)) (node (lf 55528357437477) (lf 13758931085) (lf 679987) (lf 100066832859176)) (node (lf 1417261) (lf 136903762043081) (lf 16980582625) (lf 126456722931776))) (node (node (node (lf 3020038157) (lf 17047617662) (lf 3020038157) (lf 3020038157)) (lf 1531963) (lf 1876069) (lf 3522881)) (node (lf 761883) (lf 1613893) (lf 59930162339885) (lf 3383707)) (node (lf 30239321546787) (lf 123709085556881) (lf 16980549861) (lf 102266124582956)) (node (lf 11745452199) (lf 6376087579) (lf 3219847) (lf 1966147))) (node (node (lf 3288604689) (lf 35738356244535) (lf 61029808365607) (lf 3424599)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 130307497500845) (lf 1695879)) (node (lf 6715398561535624495238) (lf 121510599237843) (lf 17114816747) (lf 13893025846)) (node (lf 106114751783081) (lf 8389402717) (lf 3244303) (lf 1736783)))) (node (node (node (node (lf 11074084997) (lf 15302557796) (lf 11074084997) (lf 11074084997)) (lf 837769598262853778) (lf 8265145767599913156766) (lf 3375401)) (node (lf 100615985504407) (lf 105015911309487) (lf 136904835915977) (lf 3539301)) (node (lf 2886000675) (lf 1925315) (lf 16175194289) (lf 12886147136)) (node (lf 58827831877675) (lf 999917878962176198) (lf 1720444884026638398) (lf 16644522042))) (node (node (node (lf 1188989886728839174) (lf 138553498501216) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 855784546461073558) (lf 8302034753247350751392) (lf 3408183)) (node (lf 7969822190145161576584) (lf 12953575585) (lf 7315742763) (lf 3252619)) (node (lf 95119098552483) (lf 778319) (lf 2007251) (lf 109962437656616)) (node (lf 6936768500368374268044) (lf 123709622493337) (lf 16980385985) (lf 139650862661696))) (node (node (lf 112161729912964) (lf 103916399583387) (lf 1603340847750348836) (lf 3375433)) (node (lf 2214846491) (lf 125908377215173) (lf 132507057873069) (lf 3506559)) (node (lf 56628540153895) (lf 8855446076609906966728) (lf 16712016089) (lf 117659287601196)) (node (lf 16040452263) (lf 14832853147) (lf 3285391) (lf 16912449603))) (node (node (lf 10805715085) (lf 35738356211759) (lf 13208364209366475784230) (lf 3342681)) (node (lf 14966841503) (lf 110514274869385) (lf 1957999) (lf 14362402902)) (node (lf 26940786663461) (lf 990910679573217476) (lf 16846119099) (lf 16107618358)) (node (lf 97318390276241) (lf 123709890928845) (lf 3490065) (lf 15033172047)))) (node (node (node (node (lf 13221798021) (lf 17047388286) (lf 13221798021) (lf 13221798021)) (lf 1396149973036711958) (lf 53332690051105) (lf 3244331)) (node (lf 118209782210711) (lf 140200551833775) (lf 132506789388489) (lf 3457383)) (node (lf 11476983971) (lf 7315529805) (lf 16175145137) (lf 1736856)) (node (lf 102816082665643) (lf 999917328870719638) (lf 17114833145) (lf 13087801408))) (node (node (node (lf 110511187370117) (lf 138553766936676) (lf 110511187370117) (lf 110511187370117)) (lf 101717107875993) (lf 6778806307) (lf 3359035)) (node (lf 102815008776339) (lf 565315) (lf 16040943787) (lf 3375485)) (node (lf 125905692598437) (lf 1827023) (lf 2056371) (lf 117659019165736)) (node (lf 3288719399) (lf 136904298930377) (lf 16175079617) (lf 1736771))) (node (node (lf 1695889) (lf 9224227824150619963546) (lf 130307497435301) (lf 3260747)) (node (lf 6375596059) (lf 117111747289221) (lf 139104396091621) (lf 12214255623)) (node (lf 100616656707747) (lf 6107619411) (lf 8389615723) (lf 16644407340)) (node (lf 35737416622121) (lf 16846119067) (lf 3449251) (lf 13422420040))) (node (node (lf 14027071633) (lf 69823350956063) (lf 1071984270166999238) (lf 3318163)) (node (lf 53330676293663) (lf 8560226109437932765320) (lf 13503584176538449985582) (lf 15435874311)) (node (lf 1333091880732491784) (lf 1098999269854716100) (lf 208915598884956) (lf 105565599039546)) (node (lf 132504104607913) (lf 53332690034775) (lf 3195163) (lf 15435874383))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5be017816e82e700bc0b94419867e1062171c2c705c5142e1a0850a8a1f0d0428745118682144220dc33f0835105e19f841685df0b2417742eb85920baa176c2c905d906ae0e981aa84bf097c02c45f18ae61672145c5f10515262e01d81868c831944320463f8d9e18fa0e6c07d039917d636785f486db02441b680868cb70c1c27e865b0d7a1a9a4c4c0410171027e04f8230930f08342ba81a504b52616098883a930704842a34981881a102c45942f3884e0bcc1c5497f89c604fc23246438aba15fa2f8c64300b1097e35585f084b3097c29f82588eb304c43ac497d840a24a24bdc78f0f3610143c642e5858e0b924bcc095073125de04d8398832f065c128497586820cf424248eb846208bc04b88ea8c5b1574316497384da25c627b859287ab0f541e9839685270a4c14880688bbf25242ef82188e8704cc096874292df081444648cd83fa23324b6c29f054201a24b5c09b016d11ae020808288cb11ac29a846492d3133441d4909888611fa316c62d121215fa4b3c08907fa0e620d5c4bf035525960d0812292c714d40b28505090125861008045031d257e115818e922314d4488494f86be0ffc1c548cf8aba1652329c2d30ca6172e35d85cb0001195635b86548d0b011c0c7466f878a12bc023830482f71a1433740eb8472233a056c39b073a0da420c40ab8e56214c4a780eb01d203b4032807900661c3c05680ab12c20134003895f109e1d343f6870f0fba204424e8491108221241768171026210ec1ce8235105a1df4173815702f611d434c861692c302ac056885311b2257e2ad854d103d257609984cd0bbe222a4adc5490b8925662b1895787de15fa331c663060d25561b1837a929f214c4a787b702121caa4a9c8730555253e39582a5129e01943878811112202ac40f83c50a9a25462ad84a90b89253e429894d8b5a213a4a5c4a311c51826102822086ff08cc11881d50c110dde1bb853706fd2526294852d0b02251e34a8452928b0f14257804706012366255884e83f70b9c23a41ed83f607b4034469591b21a5230ec4e3093a118a2f6c5ed00b117862f0861c92870254043494182ce08ba35cc5d302fd186e35c861a927f122423145d38ba6186a49ec09d0465197632e83069277026c1cd4939895e0f142ad4937813608c249ac09b126708fc1184931891e118a497c0a5030d197e0af822e8baf0c1c2eb865e925b073c08f81ac85b70b6c23345df8c5a18bc2ef85e10d8a1a542c0852508a5224608588909257026c119492982ae0872493c48f0311249601280270441248e22985250af9229e29488a681df151c131836501dd248612d82590aee03be07780c682f7055c0bd466b87ea24820a5c6cf0cd5051e0a3800702950f5e1eb80c68c8717c4355864292430d941be491f88860b5c2468466923b154c0a082e108cd246e280844908fd10462088369072d246604b8068922f09ec15446cd8d9a1b3c314491583e201a2489c4d5088a1182488c1670905243e21d8452921b0bbc24d82ea921715742be49098d721b12239c43b08e5241e2b48250920b14a42ca49038a4a14a4480c45510e321c410c48ff826220f221ac0e9086923f6140821e91f714a42bf48f983aa063a47bc2d708c1181e32d83068bc7178c30348f5826e061a116c4050b2906ce14d82308363058c14b822c833b06c40d984b7033923ce2a08378879b0f3c1e6842a91e3229435f48ef831e046c0c848ed851a08c2475c16300d123a60fc813f03211b0e22184608c0b1b0c30248e7854208c2472c1670319238e2a5855a8a9315242ad48e18ae6098a46fc55d11bb13342be48db8ac615fa21ac4350221236635886c691af057c107823291ab10ec22a48d3802a234616382c90601233e0b18291046907360e6860981d601a22f2c5e50c1123360f780688d231b0c34848cb8322063c08d814891930d941bc432786060c0419382e48d0b177c34248c78a820dea2ffc6bd0bfd188e3618622918b128c2ad48c38c561922460c3bb0169104e20983e08f831f0400a48bf86a20c0a45ec3c50776206a45dc24b048a1eca45cc367010d1a4e35c86928f071e0c3718014914f229c15448b7914a1a0222cc4590a8d22d614085949167016418385ed0d7a196a458c2cf06f522be43d82b08d131a2c34448ad877a156a455c4290d831b04361868291530d8c1cd48a78b26226644c86cc8d3b1ae434e463d8bca18f2452c6cf0d99228e36986398d7218e2450c6d3113f1ae4337489d86ca151a44dc15708e5226636786468c671794319489786c60e5a44ac4c30af91ace298857f0d661b3c35f489386ce0de2448c10f00d117d635985308bbb01642ee85f4911f0fbc214488d825a0862445c1330431222608f8172910f138c2314885840201040c74883840a0872440c131043121fe43186c490fb0aac43dc64910f31b0c360487786da151a43ac68f0d331b3c34c48738c8e18d636786348ba71ae432545d18002174c2e848718c5e21be358869490db081c10c486b840a0862327c5e50c9d21a608282aa90cf09140868865808202ba431c5df0c59218618386630bb700042ee85da8c571b0c315485f80b207a42f586bb0c49173e02c85ed0b9b173c2e6800090bb12540b3818e862f0c5c00a485b8116101c13c838d0a5e087a42cc3e707fe10a242bc2d706e9) (ReplayFast.packedGroup 6 0x16e43ca415593aa090c3c486e30ab6055404d861d0f2a168c25482ed013d1a762dd879482ab090c2ad81550f261876248879482ab05543ca417b82f60e2a0aac78d0486156c3c7861d043627d43cc87810f0e16ec2d184a9095612743bf879b12f61e14398879105ce10ec34e847507de0b9c2ae857f0d7e1b240a5868907220554213469d8aba1a6c350869d10f2182c369890b129e0e4411684c50996197407085fb8bf6023230ec6e30742275c3ca85b90f1e18744ee855b09521e1417683a313ca1e324fcc3990466075407b82a28c3b0e84248842593ba156a0aac08902ae1d940aa814d0f2a0d241a282e707461c543cb8243046608d42a1853904da1094092812d02621d3c30e8790884b1b843c0878713ea090c3cc82330406086431488630296192c362894f055603fc21288b30abe15fa4fbc90b04f621f24eec54d0f1525c634383908c7722944b840ad8c7618e430586d313b9027e1ce839b015a151407b809e93e315944f849f58b5a1e524f9c36306e927c62b388b293df11242a349ed86f627ae00c80b493d310641fa837893cf159c2c849e587421c544de878a93c70b641bd49e18a5611c24efc131121d27761c685270459276e082842a90e721cc34549d9840a22024ebc2430e2927561de878a93a711c4350869d0c161b4c1c585271369274617389b08d0f182c35045f38be61a1a4e7c13b02860c5a4e6c69908e9272e22184828d731ae415849c98a8a0de24e3c3bb06f5271613c89c381fe0aaa4e0c3a9112d22762a6889c922b080448a421f840a09ec10f48ed841a23b248cc23b052608bc118816d123126fe1af8860937b026c45449bb834e048a4dcc20f04220b1a4d8c9b90a5a14ac49489b1071526e60ab84750d461a8431e860b125214bc1c549b78aa60b5c23388c78a6a231a457c8af0b051b1e43786c70af926d62028590825f133409749b3890611fc0ebc1d702dd26c6305863a84e714dc23040d784e6035c15549af838e070c0bc40d781ae094a4d6c52b08e926ae32e843f0ba126a60ef827d0551269e225816b090126960f288b28d4b049c2e644d38502164a183c4d3060e1a924d1c70d0fb622ca4d0c7010f9e22ca4cfc29504610cd619a8337084d26761b485469337052c1c7466989ee1302272c80d00260024008866889bf137c272499989ce13c43ea44df89be13ac3eac80500260024008801489cb20ec3fe84e5002600243ea4289811208c2143c289050e17b24cbc2cb059a151a4cac335066e10b2138c1df04e20aa22a7c4ed0a9e162a4c9c0d901b616524c8c2c3058a17d2142c56908120a124c7c4a3075e238a142c2850b291d660968758931b09f413f85d892c315a413a822c825f04bc22948fd8ba605e2479c569045923ae221848b08c5238623f848303ae143a450c59111420e2a444c15710af10ec23a478380121e0a3eec49709010f8607880f707c11f0600487c08fb3100420488b28fab004432847d19146164a3e5c6490c562232310c0590d5a103a0cdc4b900030004310819a8f8b07841544783802600443c147c18026004433347bd8a0e11fa3cfc7390e6a173a387c5330a7a0de2385c5070892130237ec53511e51bde106813702be08cc1178097052e01a402081f7030d06c604980bf015e06c4020806883db0a34132823b057a07b404b89608de718ac31b46ef8aa611142a346e9841a0a6c47046cf842a084c18a46bd8aa6215a35dc2090ba1104e01d808281870d942bb80c307e6104a35bc401080a198c2eb83610bb610fc2fa46b58aa611a2358c215117102fe10a8367012202fc04346ab8a6614f41bd469f8a7215141be468b840a087a307c405119d172e163837c826b172c2e8860f0cba132c09a40158e060052334c70b0cd1199e38386668cc31b9c330467f8de61f0232cc6f70cb1194637e86508c8b1c3c3224679867a23f218dc6ef06350b2601882c88ce700bc44442ef867a0bba175c33d05d50bb619e82ec8c2b1bbc30a431b8dd20c6a009c01306350026004831a8023004418d40158fa20052334c7d90029199e3ea80148cc31e7c00a46598f8a0052328c7cb002919163ee80148c2b1ef400a4315862a0052164c2c900290b2e165801486170c2c00a42c7858e0052166c2cd0029184e32286148bd319142f443078cfe0c1a02cc67f00b1000633f80008bab1aac2ea460d8d6e184a2fdc6b70bf517be35e85ee8c0f1af430345eb8d7617aa08cc6510231039e32880e680eb1a2c03a460b8d1619ca2fbc6b10d3d17ce358865887a31b3c1e845318d6a14c21e8c67907a10d8633483608bdf199c1b043078cc20c1a08cc60d0231039e30580e680eb17dc03a40598be601622f5c5eb00b117662f780588003176400045d58baa0002179c3a305e5234611f88ea8cb70ce432d432791a20c9a4b0c20d04612436256896091fb0b2448641b1841a06c221ac07f086923a610588fc89ff1284474415b804e056a046c02501190576013815c86c30b0c1b044fd867213fa1a5c3350695103e19c84fc85a70cdc2074037857e0b4a011c023006d023e012808e92c712544b145f1853617c248fc553123d19ae2a8866a809b00ac026404980560122025c02b00950d6619d835886b70cec1ad435786760d5a051c02d0145028601680a09113073c4444171805e05c2286c3410a19)) (q (ReplayFast.packedGroup 6 0x6c600581b08def003437b444d889a26ea35bc3370d6d0e4e1af8392838326540e04797892a1e5a506c3371419053e013814e93030cdc4c041b1847e06c23ecc3370fb1194e15f8652937f0b0c4df49a3901e268a4d0c80313411bde11f86f68f3f1b743cf437f94960dfa055c079015527ee24789fa931707dc4c549d38482274a50dc24b143524fe221893e9377084c4dd494386d6250a4ccca2d144123ae2a588ea8f7b13744cc470b8ade1c2a3c4c4490f791e0e3c487828f8320243e04679806219e2177c03105dd0bb601882ec82e3047c0b84a6d833e096a535c0e9014529a603c804c815702ac0884435808e02e4181843501691a96352821892a7254c4414a6785ae0dea532c3f307ee004a531c0b306f602d403c82d70099298640d8363105126f61d083a30e4e20a44de881a93c3052c34c89e1071d297e108866694bb059c4e54a5b851a0834117498b827a262a4e5c48f13950bae01882ea94b308340b18297045d27fe2a689fe94af112c0b08480873f0dac04e839e8c4b15343124a558692041c2174a53869210b20fdc43b03f52946202822d0a4e0e2a34ec69d071503ce11980f3045d293e00c8186949b0dec1bc82cf07c6114434a858286570dec1bc832b05c5292e016802f04651b0636085828d0f149429384750d0e0e3a524c189002e063a523c1f70076291609e81908cbf083c32f4a438a820df24d6c9ad071d290608b815a947f09f427d8592947b05040c84a3b850223ca51cc5ad106528de40e8a358b5a2062518ca31146716ec2d8884c94631ec42d687b4945f288c3db85a30f6128b62dc85bd0f6128ae3d485bb104d28a633085bb0029289e14385ed08121652512c8ef02e5288e2d385bb109d28863d585bb1065287e3d38a1d8b762062500c54d1401286e257804703212826022819093eb083c0b582328a2f10641e985ea872722940a5855d08160f441c988cf01ba023221bc20f0591106e20d843688fb059c24c847d141227d428b818e94331014508c105141f1574505c3ef115524f6108893c9413150c224822f0b36143a4fdc443028204e4164848293eb00ac0b3849912ea27ec241853b0a86112c119822f132e03cc0ec803b00d1274e24c89110ab5228617383a3080a274c292852b114113ae40484d909d61f024cec57113392776009801100120c6c10b899693af157c262857c93570f9c200842883fb10f44d541ef848a07f40f7829300d2275604b8234939b024c460495781360eac45448f7813602ba2efc1330bbd04d6095813491cb251c46f451387d2144a45bc2190a52082447d85d10afa0fa41f88a088fa3115416783768f3708fc4724799847e025c05b40e9817203a405a4797847e059c0c780b9016a03a448a41c1838210bc214807301ca17623c8c12b0b991e3609585d0836f06ec0db84d703591e1e280844909011e160aa879685d30ba44de47818aa623da3a7c9ad071518961d4855a8bd715341b183a906f107a613b82790bba17ac312874f07ca0fac33181e90ecb157c264857c8e9f17ac312857f0b06157c2b088b309a207a2398c74f099a1e420a7c153029e173a38aca0b0afd1a7644f855d0da61652212c595116e10a20bec3d3083105560be87850e2a1e344fa87990d3a1dfc4e6879b02aa1d9421287310f021e1c3c9c15704f61574102888302ee18dc36586d90c5615f42bf8593119e2764446832309f20f2c183478d8d3a1dfc0aa8765139a1e6c13d89f50f32157421287310f021e4c0bb86cb0db215f42bf8593119e0c8c25a83cb0f1a110c3c889d90f1f196c431864b13511e360aa8765139a1e6c34e877f04f627d43cc855d084a1cc40be878502ee1b643c582e90f1a08b44eb878e82ef081432786330c7a05dc154478b890611fc0a684f70fa2220a38ac4a90f2910960be87850e2a12bc12583c5084918762a688ac82fb1c540be861d0e611b8e2b0894f141e15fa30ec24b13aa1e2c2a6861d0ab51b8625288e28c3b12ac3ca45598aba255a2aac3e50a2715842bf42238afe15f419183e50cb905f638a81550eca27d43cc822304921dfc10285550ab205f43ca85b90b461e3c3cd827b0a260aac32386490c6a18ac0bbc21d02ee0862289c55d040a187410e8177043218a443188a50d8a144a30ec55d0c6e18e443c86d30a2715fc20f88ce82fb05543b2817d055209ec508417d82aa1d9410286490c56276410c8791024e144c37087810b9a05f2289c12502aa1d940a681570f26110c47584810a261e520bec64b0c36191c31a81550eca1b843c3888304ee09e42f6803502f9088e4ee871513ae1e3c30e878d07660bc40aa876513ea1e64371855b07de1e5424885a30b761e4c176879b0efe055c2ae827b0afe1e2c35f88a90c6a02241114a1784da03e415e497b85520ac44e28277020e22ca30ec97b0f2627543c5854d0c3a156a50ac48b11c5284e0f28107056125ee4bd8a118f3627362d1879493631afc29589cc92f71a743bf81550eca275c13d858d05ce0e043c7897b074626c2507c8790cd905ee0bd8426941b101c1ff88b294170f8c1bc4a09898a1972503c6bb0be905564ee8154940b0b5c1bb4a0384fa09fc4594a01895e27fe1dc855a915722ac2bf49fd8d8215fa4fdc499090905560aa871493cb1aec4c643af875e12bc2ad48f191e2242a0aac15513af) (ReplayFast.packedGroup 6 0x233618d8466886f084421b465980120044009865889e313c4400c8010022002432848ad801205121a5c34b084d0c6e17082dd0636004400982c691570b742778464836708340d948a790de086244bc20f14bd1af624684430f0213ac1b283f50d792246016802f0469221e0a6826d04691d6608d816e8e8718cc44640a186c602841cd472d8e861d6439648118a820dc4234480d8a82130c23146ad85ae09cc3564809827e110c443404b8096296a402c04b119920060258a848ffb012c53241ef809607ba3fcc04b13b9027e025809e8f2f012c3cb47f5809624623f8c04b1229002602580088023012c00841b1809606c237bc04b0ded004e025801283db012c0f6429380960a4a0e6c04b03991f86025896c8f7b012c468437f80960dfa3ddc04b112101a602580688f4b110c27187808f07110c16e85470aea15dc3e0476f84ce1d7a3a9c20d0ada151c22483790e770fd41fc87c08e3b01ec040818e8ddb126425443db87b6151a316c62d04311b1e224857514410aee24b89fe856f0aec15b82308d3b16b424b87e6863b10a418e842c89cf206c428875f109615442b684e70b15185613a82aa8b9f0834119451d908a12ac42144e98932092c45640ad880a02b2254c2410ab50e7e106893486830414158433f85ce0e2a19ec41d0b890cee08a85ce866721e44ac42a7824e0a2635d8218823f047c0b74067914e1f2c154404b9012012c38e824b0486019c400876f0e760a243d288050f760ccc2d685a3101a1e4c408428980962024124871c80972014404804b0b761e92025c2890ffa2024025880506760d0415384ab0a46076c0fc85ad0b461d4c4068811099a248c46f8a9704da09d435f876f0f0a1a6438e84e9041a20041178231029a026c30a87f4854f2024402851d0e76202440287bb06660a9c3b785a31022019c3c9880080cf2024402849100cd0a9e39d87831012201415387e1095227fc3f842a7901220142d188110b721fe414487fd02620cf419f87f10a9a27043fa840507461c741de855b0922200417388a109f213ec15381050d7222ac01a839e89eb02241c842a7880a07941cf864311561afc15388a5119d0e7e20287bb0dda0ccc1f183e507d60de4459835d04fe1a72144c39f100a202424e85bb09ea1cec2d6880d0b4620443d2828910021eec19987930ede090c38e439f900a202424e839f11c513d64028809093a1fc454788e3077a1c72274c167153d1396049823289bf24241834439820e1772189c8790ab10c461058a7e86130eac44b4159880a08b450b84288097202402584c3100a0c4418981590ffa137c27184e50ea60c243b785a3152a2042184c49d051220043a987830b761e942dc85a30ff220440f087bb0dda0ccc096890b0d7e1b2c452864f0c6628fc15482b1043209fc08382090b9d0566402815906110e7e38e83bd0fe10c262278313061216b427a4067867a019c1a0847f12ea112c0b74159809605d42618805067a0c441a087bd09d20e7c2c681591002124423f8439152505662618159073f168c40841598aba1b1a025c4c3100a0c4439d804b09c61ef427487fd101212ac2d185bb10221e940ac890b0d7e1a6431a814d00be1dbc0b38241100218541cf87f48c2b1fc450081fb0fc10e7e31287f082b307e425585a3102216ec3d2890b0d7e22942dc87f9153e20041cf81590edd0e7e19e833f04822a6452481370c2a0e7c55141598aba242c35f88a5147e1b2c32786350f761bb41998a9700be27dc4e2815900de173a3c1c31106260cfc18483410ac615743c185f110212426331812b0bb5012e39d880915222014025851d8b5a2032025c5bb0f4a2a3c0254289867a0d04484404b86260c242bc84f50b462044255814d0986242c28e85b90d7e1fe431a82890322012c02f876f02be185401e871c80bf081413d821c8097001402f86e10fe229d41de804a8513130c48586cb0c661afc452814b067a0cec19f8125023606040a0845f10d6185417f876f0fc2059c1cf821110021b843fa83a1080a183c173826d05120e42548c4c3100a0c4c1848a9d101a13d454881250272050430a88090b72168c3fc881112161afc36588a50c6621ac3b78241127a2a8e10887f5045e09b43074a9186260c2427a84a1101214745484aa18c0e07740f185ec953b2a74402487190e2114a54fc49512e92a762d68808953704cc4874a998482062254bc91710f6242a54ac90b0d9618cc4b746c78d8e277a549c8110aba1cec0988947928e15f2548c189151f092c38e4a8d826221c44ef4a8b83b2144252dc0f314b201a2491c2a910f6237a437c62f10c621bc3628922847b08f452d49678c6a229410f89670b292a26121892a94df05845374985930a1d1a543c7930eed2a1627884dd00252a0e1d983c505d52a0615488c313b116a642988350b52212a53fc2810439279615882ab043207944f24a7d8832016c076804d01611ab61dc86bc839316540e4859080b301643564a7b89aa118a4bcc36b12f129e62658a7787d6160a0e8c0f3045e048c0e882a294eb12a44ff4127824e1742272c4e109aa1392539c23b046129c6482892894df084c225813712c902861b1889701ea0cac00280a089d313a426b84e49443069426b8501098109ce2a082729377154c4638460932b1e044c8c2d70776231a35bc9910d6d))) (q (q (ReplayFast.packedGroup 6 0x13e30f862b0c4607840968aa5111a09f44c68209009e067237fc8470dfe1ffa378c81d0de21ffe36585588de318cc32787ef0de21efc4f246ff8c66193c37f87cd0ffe2792275c4eb106927c6327863313cb0a9c4d48a9705562a741584859863a216445946cd8136027c03c80b50d9a0bb24e1c09b06c618444fc823092770b5c24f82fa8d9b00fc21b4079813602d4059807906fd13ae3d9874909d61e1440d846d0176270c42886cd105226544b046cd84ea15a404d836312760e642a983fd11fe1654366886c93871e1413a881b0aa221a432388a512c220a44c3c09b127513ae4c3809b09d5265618986d0930f206c05d89e509d713ac2e148d5938626a42ae86430afa0fac1f283071166041c55144eb849e206c3a480bb020a1dbc324864d0c561a4434484ea85870e8c1614653893e2652275c82908da0bbc40d8705043623544de87e909d620f447f843b13be086422a82090642194a275c55105ae19ac1bd84eb04e6127c42548d5820a101438287d3100e0b0c21487e907c60ddc16782d7107a23fc46a476f8af22a8c3b7898693cb1d2438287d3100e11b449d85510aa6214447f81050ab21b2c327863313c924ee454836305da0e641bc837b07a60bdc20c80ed0161227e2a98a668ec315643b04887893e26da419c1e50bb1108621082aa8c23151421b893a8bff2a2430a40bb81762aa405d88528a5704dc0c381eb03ee01a2212c097008e08fc3f8818f032208ac1148a8506a61ef205dc0bb077a109440a44e7895620ca23ec4ab1031109605d83bd0f4e02ec08283bd07660e845538405141e28da1f3c163030d02ee05d883482b71734308815a871722941c540bb81761eca1c5c14b0d320e2c293852b0b2a221c23a40bb88fa0e8440387d30e0a211440d88bd07561fa455380bb0112039e17384050722227c36980e68177206c1d58aa708fa211445e87e90e0a1f4c40384e70742086c04684770f090236082840505ce15a413a8961040e109436c86d70daa0fb41f3864f0c82182c34485f7055a094c1c8838b14a602ec295808c88ef1014173820d13e21b5c36a860b0bee0e2c29582e7047e17fa046c08d0bf217f4303825f09f206fc23b49f1847e08344f8826d046127c620282e70b2a294429286710bee17fe23a814d0465039e082840505ce0e4433a814b0d0226ac5298429063a039c13f89f081cf16542cb856509f622cc06780e68587041420282e70bfe1b6436b864f0c161a2415589c30722294c16145ff820a10141738aaf0722253c1c58a510a4e09fc13e89b5011a13e42fc85fd0bfe181c12f80bd07da014418e80d30bca1a32557c105080a19d40a5864f0d020aac4e189ab14a60c744f8c27d116627c427c89b48b970b2c2e548d19122234411a4aad8b2628fc27c87d882f71b8c1c5817b0cda0d1443c857f0b06157c1834aab868a109a554c3bd103d2a9e41483bd10252a960f082a90c8e1924452862b120a2232376c20d04b608bc0b8c1cf02e117ee0d284c0858717ec4c642c185820b0c3e18405071500ae01586ec83b307642434a0b820a282a551c1e105612a7e2028167045a164413684f7045e150c2434a538206294a54ec1e513192a5e07d81010bb1270e13f89c2950722940a582c114a21f0a40bc1e106811d564b086d110f220743aa88df102d11f6273847d0e0e2a0c1d583bb05d6212c54ac23f02ce12542418543046603cc054885c9507206c23ec23f02ce2a0c24c847c89cf245427383bd0f4e0ef440f83bd102a0ef41d08a95143328644094a95877a20742d68a93877a20622e9c65b1352174c4d74a918392196c2c84a89918621b2273c915074220d43d988530e9220a420284e7020a206c50783bb10a21fa4544875f04ce2a42273c83510a6245441484050f661d241d0810510360eec3f48a0f1512139c548c785151f09d444cc86911322582544c4050e0a1f4c403842c89cf261c326868908520f8c27349878ebe2144155873b84da261c39d84e6885b04140f082b10c8e192432688a50c561a24446842d120a1aec1a4898c922b0ecc48a49ef892217122b5c56b13dd24462258910950b005c00f82fe94ff026c1d5895713da0b22510c34305e9272e2a98a20886308fc0b38431139610dc1194a65847e059c11a41ef82ce07ba52fc03900d1296e0b381ef031d2886170837a82870b840a186b4942f04340848068856f29cc15b8293008602da4fbc4e109aa1f024eec1410272199a4e9c0b30172026402080689317168c2d288328ca3002400880130ca125d6020810f017121763f8885c92db08fc119839d112d1426284848691eb262c0fb88f50ccd24d632f822f0cce15144f1492387ee1f0248cc4ed08d124460b584829003292c3f087bc8ddf1bbc18d44dd89ba2002486c81307461f8a01cc03901711bb60218068886300f411f8167046a08cc47181cd015d0e7601e80b484830f0c376809b04820ebc25482ed12760e742a284311512060c05b46ed82ce1bb429c8a88890b126425782ec88fb244424184850a8608cc117809303b211f2018c1670932090437689d312b614e44b1803105d603cc4868068922b0eac40d447b8136153423d8624921316e439247438c3a204a23dc36312ae27b423d8437151119e63a186ca890f121c33c848091c7150c0b38483149210da468c16300d1) (ReplayFast.packedGroup 6 0xef43a4802f074200cc1de83ab07761de43f4882904f610144e8810502ee254c33a868d0db2054c16089ab063a02ac1164033806620520ebc1e502020aba019c7a70e7a00bc40d83c507660e84019827b0ee100ce3b887bf0fde204c3f1840510d2191c326863502962294344885b120a294c01940ff81fe10e20a7c87d0c85044600e82e2804b0094056892481771f2c3e240ab8b2e159432d404f890611fc08d81d68067053c10e40318c6a2294538402f805e00c4019804f047e027e46c861c811b0cac00f837a806700bc018804f048618740198491109d00ce017804f0062090c3a6803314ea213a019c02f0f6e20e408288490062090c30e80bb101e1f6c38687ed05da13ac41683a305ce213c24e85ad10822154098809f006602ac35c80b303ca077c044808d0c5221bc0a584cb098a28341c8409f826202d405c80e901120444035808d0c5218bc437814b13c2178426584c5072226bc506408d916e086435f852f1335013e01788528063207c017c04f005e00c43d3823f00fb187425587b0806302ec027802f006201f411f881509ce1872018c09f006101f6027823f005e00b405d86e100fa00f40208047011a153430e84ab030606140ec8093012e01a41958a590a8215140e882ca83b3235c11982110029023605d802f009e01f402382ed09d6010401e823f005a0234049809700d2076c151408d808200f411f88d70cfe08441bf80b280fb013c11f802f0176023403e861d1402076425581f1055b0e8c3f341f1847e1874073c4ab104d01f611f807d05de0ab4486408d809e08fc01780bb03e2187450081d90956023441380890a3a1f9c38087cf1006039a156c4af086907c6027823f005e02ec03e81f1054711f44ad41f18b5a286440e407d847e1b8404d84eb016e1214176855b0a7214dc1bf839900b601f403f8419032219bc186801f05c9076e52c815502c61b842d684ab03e22a644098755026e19fa030c4ab00c100be017883483b308fc366402f805e170a0e6c4f7090d00be3d981db0176013c017823f005a027c0b3896d1052024c082881b03b20e8c3f48047093624d40c781cd01710766414840502ce25b4044823f05461a0421483e303b2272411741d988520f8c0b3896d012e08fc156804100d21bf40ec42ad90ba212a151c405029622941c68527153d09760b3848f13f61e6a04fc167047e026c04f893d11ae0e7416441db8aa2206a083c03d0655018e02382d7094e0c02030c7f1031d00be05d804f047e00bc023806105de00b44148105020e024c04b825d0f0a09d44b086d90c9e0ab40ed884b095a018a12ec02d14b201a412e85c6819f033c129425d895a1af2083c047011b08fc05a4063884a23bc4694061809e08fc05d86cc805f013c11f80bb05da027c41482ed043600bc40387d30e0a21143f48785137a0232017c2ed100e1f4c38288450fd226f4073808908ed00b6016802f00c2018c44885cf0545013e083825d009e090c05d838b096e27bc2ad438b820e0974027824301760e2c25b89508717041c418804f01761f9417684eb10420e2c25bc54d10290e2e083874104ba20dc3d5855d0df21f1c3fb804f048602ec2ad85c5093a20bc098843b13e21a5c35186cb121e07ec28988b713ae132c0a8865d0c5226fc503425d820e28e4027424f8a5214944384107809e090c08384b70f6a097430e85c5092229d43d782ed0f42255c3d4840507460b9c127877f12b21afc0a584f50715093e121861d09221ebc3da8a750f420bb44ab87a9114213ec1d184050dca1e8c10d824f0ab2283c35f810301fa229414588ce896f041c0278579146111261ae88b084bb1e9c083c04f0486185430e825d0b8a124424e8a7505da255c083874b0e7e1cdc20283a31421041e1768957089205542b48275040e041c47986d90da2193c319864110f20944440883f0ff61bec3e4890b096e2352083c20704ea15a441588250dea1f0c4118a8d0262132c43685ff0c52041c4528aad119d1126121820d0892101434e8131020a1bfc3b7826d045e08c40a6808908f21fac37587df0f72188a34ec83f0ff61bec3e4862288f307ec1d182e712e11126176895710561fcc37a87c30c45097602785ad04ba1d1a216c11702b50b0e22485fa84bb02ec02782430c2a1cec1618a150b5a211c02782430c2a187405d873b058628542d6820d0ada1d4c202869d0e021f3c4018985020a0e8c3b7842d04da1d74117823104ce097423c8093012e227406342c38b5a090c30e82c309461ffc423c15504ea209c47986d90c66261443647ff8486187416184a30b5a1d4c121856d080a08344c281050ede09b411786ed029a099c3ae81e111fa2a8a3b7c2ab0c8e1924452862b120a0862161c5ad04361d4c1618a8f02a90b0e12787e710861c043e7880305851d4e2d688268e771534121847b130d185639e86150de11af61a983028c2b28d402744eb8486027e04d809e809f20d402787b28327064c091404f89d621143a487050fa6201c05d881b020a188c428804f0f0a15a413a86150c8e22944b08595105229841fe89768c47156430fc9f10d95013e2a8804f14c21d4a027c405020a1dbc32686890c9218ac32388a50af2093c38287d3100e0a9c027875f04ce1cec0cec4050fa6201c11689050aca159c10c865d11fe0c7435e83a30fd1)) (q (ReplayFast.packedGroup 6 0x271440787db0e1a053a0bdc24b0dc105564e28154829f053c4bd409f8496027a0a7c1e5029d0556550897a829f077c4d14115804a25340128852809b21ac15482ab110601bc0df833a8067193c31982b1054e20ca018c81f004b00cc012804d006220d4078c24b049a187206ac55d04f618d4452807d0d160e1c467408184f618d4452805f0b2605340e6407d840a09ec31a88a50bea017c2378592809b009451c8025106900ce40a802582f6009401887b3117601f2012c17b006600c4012824b009a00bc06a827b029e153427482ef04960ef40788047095e020418185211436063c092814d10d61bcc02f40f19056202c38487d70fd60e8c07840d582f600cc2a6803109d200bc012824b009a0bbc1de85c5095610d43b984050ef615743b583a3141501361268624806700bc012877904f6053c428402582f61544018802f004a0ef412584e90b5a055402680810eee09ec082886912a6191c3268027114a1a243a98405045a15942b3876f022a0ab4452803315060c74430408184960ef4028c047095e251418182d5010101360aa855106c6270445480f513d10096133827b004a201c3e9870510521014082889910d2254c32386490c6a2294302821f045a165c04585650ace071c3b781150b9a17442f686010cba02f41f6805101a50096012826704f605ec3e98705020a21a44a986470c9218d4315821f01120d8c1c0855110d604541bc85cd07ea17e404780d500990096133820504f605ec1d083ab0776009440387d3154e1fa4078c27b01e1099e017877884c317b42ec8791051105ee3d3802f0ee209ec0bd814f1039093625585c4833b1afc36588a50c9e1084467417b946a206a0aac4850a9103c620280ad0116041443489530c8e19344528689045a165c5298565038e2162040c35b00ba0204512871c80670ce419b8596806300c43d58741005e1dd413d86f90f8e1fdc01988370aba1e4c0ed81770d961b6448586430b2612d419183cb0cba1e3c1534033806600c451c4033906a00c6019802f01e200c43b3873302aa15340ce87b50aba05ec102826106f20f8c157824d0f5a04c4316424d8a9a0dec1bc89cb0916110c16b85c509c623ac027813b05d6198412683d312f1098601787670f6a08142ae82610f5a04c41f7862d0f6909861b383650a9a1b9c24585c504e60dc418d82e10b9613543c3811b11d5076636b86d50c1617dc12d41a791f624a20bdc0310e6600bc3b387af02ae06743da80f102aa15340198205034e07643d4826706f60b3c13087ad080a1ed42ae854d0f3a1e8c1bc837b07c60b5c15787a1035e0e8c1738643136205ea0ecc1a7005e1d9c10287af0a9a0dec0be82cf0f5a04c421d890082fb15342f5837b05ae0bb44e0839b01ea05f20d3c7b5005e1d9c10287af06c61ea413382810efe07640d387ac83b30d743da82050dca1e743d1813103b218a435f88b6834f0d8c3d4836706ca14f42a087af0f6a15742a686e70b8a1274139837105c20b5c18d85cb0f4213540d38669114109ce1bb827307c6138c15742678c1e228c4be4261826210ec22a868f0c6a1a640ec82210712222212dc3a305ce1d3a0ecc43b0d3217d42c781d8849b0d8c4e582d7049a19820cec031033a0552126c09514fa25e20cec5ad0f61055601887b2809b10641cc4031805e00c402640c78d7e15fa018c031005e0b0413d802f00620b04102819d10d2191c32486350c5621e44ec897d111a086434e8761024a1bfc47584e30b8900c60178031009b1cbc078819d0066013439f84050e5e09ec36e87350e72041443489530c8e19243268635114a18ac344821f045a165c04585650ace071c43581150ba21e7c32e83ed068e10aa018c2f7033a03c4019802f05ca00c40aa827b02ee1b644b08752806315b4102827b0a9a00c4082886912a605dc3238649004e054c0ab868d0db218d4315821f0432276409280c706f20f8c1fa83f904b6093427684dc84b71024202808f0f861a942fc424d8b2a165c21584290aca159c27b833904b6022c1d1824d0f721f3448f87c884b719641618824818f099c2b6854506ca0d9c06381a504b6162c2a784f084b70d941fc858510221942063c25b018e0982018c20504f602ec4348757020a191c20280310ede1d6c092872d0b5a247c17582a285cb067401782e4864f09ec4b342f7805e00cc078819d05ca013613d83630a9a041415586470c6a087c044839b073217ac1bd83d30832016c07680b100320bdc02642e58b5a1dda126c40f0cb61abc1a385dc829f04141f7814e833b00bc126819d0e920b044288829080a076a0cec749006603c4126802f0ef209ec08281770556254c34686d90c92009c0ab862b0fa620a442282a703390936017824d0e920b04172885104f615740ed817708021b2c36c890b0c86164c25a83eb083e254c3e981530cb50b9640387d30f262142160c6df0ed21db4311877a849b1d24126802f0ef209ec08282ab0c9218ac47f886a849b00cc0788363139600bc2a8877904f6093408282ab0c8e18d410f808914c503c607887a6855f1ed43a886790afd0a8e2458443009e238426c88ea815b02b434540f18e7a206c51a86f0818f03c406341f1842a21da0edc27b02ee1b644674025804a1bd20ecc15708e502ae193801f060100ce01983bd106a00cc1de87b30066) (ReplayFast.packedGroup 6 0x1c143e98066818f00b43a487e910a2201c38287d3107a019c13e827f13e20fa41f886cb13ae269401ac513116600d408086b8815b00b440d408b8782011c093823f0f360734177404d878208fc023839f128208b2025c845092a1c1c12f81670f2e25b401e809b01260bac4888666805b1634152804d015a012c0bd804b033a1534152858d009a02b4012802d029e054c397874504f6122c22185af0e96157404580c70f1618d445282eb11060e242c94153854a163401285b9054a163401285af054a16340568843109a1ddc1fa848b0886157413d80c702ee1e2c36582eb05ca242a0a7c58d054a009412185b9029e210a033c61f0c8500b6026858d054a00942d7804d0b1a0a940128153009a00b42c682a5055e0092016c04d033a012c2c682a5004a00b42dc81db0f9e2a1a016c46d0b1a0a94012854d015a090c01682730b72187417689570fce209c1c580670eba0fd4449817f0e1e0dd42a083b5139e136c35a82e1058e07440b481a30a2213020bfc893041a05fc1f683b30a162a2c25f832704610fd638087cf10060e321bac9cb06ea26e41d943ed841a05fc1d98541076a136c2fd43b586ca0c6c1bb43b386ea116c2a3417f8a7a15d42bb831b06e9019e0f087c5025a2a9403386490c96102c20684f909f621e430d890b02fe134401a89a087171634152846d004a09b413a8795041a08c41178097012605c419389cb07160de20bcc1e1025a05e430b86190d3218ac23a852d043106c645281c88097012c0d8804c855f16e43a3424193b21bcc4be41b18b1a0a9401285af02a716e4426404b809a163415280250b7220ec026819d0b1a0a9401281530b720b04421858d054a00942dc80ad00961ddc13d80c70766209a025c58d054a00942dc81750e021f3c401824b0a9a086c15782410fce209c1da804b0f0a04d62ae81b10c860f8c48584cb13ae237c103843b0a26197430683ed026a1a3c3e843ed8c7e1a64452825103f628fc52041b1840e1afc31f8699114a09440fd8a3f0859012e2c682a5004a0ed40168a590f7606c402588df0eba1bdc00a8387807a02e2025c2e70876157435f86c50d32229434981fb08e228fc467814d09f21034205804b00d626841688386876b09b413a8795037f083408a4153809a1634152802502a616e441d4153809a16341528025037e16e43a3858d054a009405688030f9e1c0442181530eee090c1da83bf826215744f886cb0db2242c28985930996275c2e943b58b1a0a94016826d04ea1e541068231045e025c049816b02da00543dd8a5e837f01340ce858d054a00942dc81be876703541d6c6470d7e0aac0688642871b15741c641bf88da15742c682a5004a153405688030f9e1c043a389850f261ddc12181bf075a0ecc1c6837887671c043e7880306c6209c0ebc55d13e21a5c36586d913be275c45b88cf147e132c43189810c96075a1d6c58d054a11b4012826d04ea1e541068231045e025c0498171064e0de418e838b87e60fdc1eb8015002615d413143278a8214f4077419d833a01320a9c55d04f627640bb86290d961b6431a89d702a61a2a0cec58d054a00942dc8818815b0f0c012404d809a0e2a045c55d0c521afc435871512160494406404d81160eb438f854d015a1c4c13d83b3018e1c84026860f033a1b64321864f0769031e2ae83630bd60c9c1f180c6876b108c15543b392121c8a056c711095212ac392408b87161c7c1da872307521c8420283a11421013638d87190db61c4c13d80ad0c1e022c36c864f0c6618f402643ad87161c6c38c86db1212188c39142e589860b921c6c3e30c3e15fa1c5c7290b5a1c921c4c4f7029a1f72083c047020d0c4621d84550d2a15fa014c029004e11d20aec20b0c6a18fc4528311120e164c0e384b902ba103c30986ae870f132c22843718012004c4cb415d841615a40ae8310866b2624034404b841a012a192c2430649037e19a80de856f08ec15b41d1841e0742162c3e50dc5045611f811481e3292c07842398472296a12fc3c104bd0936005824c83fb0b140fe434b86c629fa19dc48f0861012e525804a80cf07840334337801a14aa197c23f10010c961d9847a863b0eec4f142e9874e0ba217bc48910110b9625186ac858712243d242c18a9a13a2088c32f0221047e0e7811e856304041584081864e0202157c3bf013d0ab624c855a82a72764314863500be054c13d8a810b2a164c0f280e30c41076e19b81da85471574316857f0a5a1b14349845482bb094408b815c83b7076c3b64273877e252a133c4ad0fe22824034425f875a0bac54a424d8f7602e40598041012201a2116c2ef024d07362568047078206340c881cb0fe21eec04c80b6837f156c2dc84b2829f0f0c50a4127895a22fa08ac89112ea1ef2078c0f30fe2061a06fc5dd0fb219941a540bd89ee148a04fc4af095100c625a865c805f159c2008594804b00bc012877d0f6e0454429803101e21d3441c880f0fb61c3404f86cb0c9e05dc4e28277020a00ca04fc115004a214c0188855005e20e41f787b70efa203c3ed870d11b615fc2c1855f0ac2027c3a68127063e0c94082814f0c921934302862b0d12034c153842b01be180405e414f820a271443482b104ee079412f85d90c060a9c31885e3017a034a093c80f0fb61c3432e814f0c9218ac093886a829f)))) (q (q (q (ReplayFast.packedGroup 6 0x2a8a045c215059102061eb86fc80fb0f94037c4d10992198a01ac1330069019e270846080bf15dc18d404b880a096a01ac4cd11c900c62c682a5005a1c9c012884b0b6600b44258031024a1c9c2c682a5004a02b41db8035110e00d401688510aba212c01881250b1a0a9439380250e0e201c38287d3107a23fc09987490ebe011c25681f90316022c0a6877904f6017c4a986370c6a18e443c86470da6242c2bf89d7122e233c2c98993099601bc1e581c3116500d6016884b00620494393858d054a009405683b7006a012c2a984a1009a028c063844708ce232418d404d888a29ea025c03502ea00b4428855d0e4e16341528025015a0edc026878504ea012c3bc80670c6a22940ae88e9119e035404483fd105229841cc406784ea0eb2025c04d0f0a09d4016883d006a05d43f4885110961c9c2c682a5004a02b41db88070e0a1f4c10d817b009604d4414404d805a212c01a8031107a04cc3af80ad0b1a0a943938025009a019c03e88450d8e0204051c3f3124502060168727015a00d442584950ef221442ae858d054a00941db86fd0146020432386bf055603442bf40a386c60bac3c5407d805a1c9c2c682a5004a02b40188125006a20f4099875f109607e40338779009a214403e80070342028c05883e30ffa190c22686bf029a18d444140b1805a1c9c2c682a5004a02b41db837681470444171832d037101f6016858d054a1c9c0128851006a01340568031024a20f4099875f109607e40338779087601f41ae846d0aba0edc05b85350a7214cc05183e307e60fdc32187c10d7e135c0d2863b0981028e0168727015a0bb42c682a5004a00c40928035107a04cc3af884b03f2019c02683b70e0e0ddc08880a30cce0b8c05f830d069a0cb40dd81b904ae067c4a187bb0835028e056802d0e4e16341528025076e0ddc3bc884b006204cc3af81f9024a1c1c40387050fa600f416f80a30372146407d818a814700141db81a5033e00243dd80c30822028c05840fb829a05cc4418953037a18dc08080fb0c56098205bc83d06f20dec52683f307ee044426187c1034a06e203ec2050aba01f4359864701a20aaa033c3b7047e1bdc52c87070f760934033404d805a1c9c2c682a5004a02b41db826d04f606fc3bc4035805a1fa4428884b0062049439380ad100e1c143e98749026223fc09685530ebe138c49f884505da1e4c3bc895710520b9c05b802d0e4e02b42c682a5004a0edc428804d006223fc01a88070fa6212c2a98125025a1d7c271893f108a1e4c3bc8897018e111c098855d0e0a068409189f1029a1a8c3658475121615fc289844107e20c1a06dc4a7136d031e2a980351126199a05bc78504ea031a026c02d10a2201c38287d3071900d61708376806300c4016858d054a1c9c01285b3109500c601688070e0a1f4c428855d00621de413d8034806300c406d802d0e4e08fc023858d054a009405683b70e0e04541a884ad024e022c182801f009a270c3cb82ee809b12b401687270b1a0a9401280ad076e1c1c05b804c822b00b4425404d805a1c9c2c682a5004a0834026884a81b700b43a4803110a21574393858d054a009405683b7100e1c143e989f10d961b64485857f0a260c8c1f180db140a20f206dc9d7116e218c32589a9019e280c45988cf01b60aaa067c1e5056100c60bb802d10a2157440387050fa600c43bc8035840a21ac316862910c60fa41f88635114a192c3628883043e233c2c982ab1216071c07184b5029d00c6056803102ee00d401688510aba1c9c2c682a5004a0edc40387050fa605ec1758a5d108a06742bf83e3022a05fc3c2886d019e18a20bfc23f054a05fc01241158aa60a9401283b70229067635f86cb114a193c3198a3f05560a2454b417f876e05fa05bc23f05320a5c3f887bb00d201044af80b6822b272408a40cf91b6081c2ae863f019d00c60bb802d10a2157440387050fa620f40188779040a21ac316862910c60fa41f88635114a192c3628883043e233c2c982ab13ae071c071814f820222ca018c02d107a05dc01a87e910a21c9c2c682a5004a02b41db88070e0a1f4c10d817b105200c4025884a80631574173814f07d20fc401889d7116e18a443188a50c96233c51f82a9055601bc4c0417f8e0e0a6414b87bb066905ee4ab809b05da059c4b64177805a09b401a82750f0a1c9c13d8779041a16341528025015a04561db8114806310ec35f86cb0d8a1a64319869308e20a24018890e829f190c151862d0d7e0b4410489490d761734262865d0bf20e4a033c3870ccd00d60168851100e1c143e98749006a019c063c55d13e21b2c36c890b0afe144c2c98323096a197415388630c961f141834067806a00b43a48851005a02b440387050e4e1f4c1df846d0f26075c176877912ae20a201ac02d0e4e16341528025015a0edc13a827b0f0a1de4063806707c600d42a9820d06c6255c4f9878305d900d601688510e921c1440387d313e21b2c48584c300ce0fc41f48727015a031c2a9858d054a00941db83e31126113c3f4884b04f61de413e827f0e0e20a41758169108a053c220803482d3110c244893f08c224440a9c01f058d053e01688510e921c1440387d313e21b2c48586a300ce0fc41f480c7089e1fa413e827f108a0b9c23884f9006b0c1c0f0803480cf00b43a48851100e) (ReplayFast.packedGroup 6 0xcba208c21109c90b6e25382da8397072c3ac43f7821a0ce21d4c3bb12a90d36158804704710cb62a583c511890a5e10680c280c70b5c2a9806312aa0a0a0e6c2450d09048641a899913160fda027c28905ca0a3c027832d052e0d342cc8467024207320a3c2bb0752051a206c153149d102e08689888813162415e436f848a15141b783f901720104126804487f315141eb810d0522011206dc3bb01b50fde15280250e450ea60ff824d008209140c7839f8456219a16fc245056a27541e042ad847e0e7a130c0970019092e0b5833712e608ba04cc0a10c4a121404c89570e490286125872481330ea42a6862507ee1b8424280a113820264130884f006228b428b42618a9a0ea431284850dc227041b185a50b3e10542f5837b06560b7c1fd405184c22064123808907ee15341568827054a28c45178a2d00a226621fbc3a90c4a1214454405187020a0c1fb80510e490fde202855d01121f9c17383a307f222940e4859109f20fda1fcc681111e1c9407c83bd01650fde1f783a3080a283c04f8559058a036408186c913421a2455543f582961a644d643f387fa10144e0882687db0d8c2a3412f909604bc3924261877a1c92001c00304c1029e00180a6826b000c09a41538006054a1b8c00306e1099e001826682d3000c0b44061800601821f4c0030b9507be00181ee87af000c50b43cb8006274a11cc00304710cee001833a8783000c40243bf800626e21dac003139d0ce600183388767000c3f8431780061b3a163c003058d0b3600182cc862b000c18a430b80060c5a165c00305950a4e001830a83db000c0f6424d80060a4a034c0030fc1011600187bc801b000c034400b895a0d4c02240038e0e0034001800b002a28a42d180310c8908f6236823c816f11b405b417f82fe093208dc11b0499087e10f824c828f051c12643b1923609320b4c16904990eb652b824c873f250412642ad855a09321caca5d0499097612e824c809f013c12642e985d209321c9c9f504990e362b5824c83df07bc126438b91c6093217bc2f704990e26532824c870f1b0c12642398472093219dc33b04990dde243824c864b0c9412642c1858209320b8c46d02e10b0e161824c86eb1b1c126436b94de09321b4c93f04990d4650a824c869b26cc12643398fea093219bc9a704990cd6385824c865b1e24126432792c60932191c927049905b60b6824c82cb0594126416182c209320b5c16b04990c06282824c85ff141c12642fb8a020932177c44b0499059e0b3824c85db11b425942e58916093215dc49504990ae6247824c856f126412642b189360932157c49704990aae246824c8553124c12642a388da19ca14fc46d0a1905ce236817285331204126429789060932147c47f04990a36281824c8513110c126428388da0bba13fc46d096109f623682ec84f712241264275826613340f242738212095a130c047013606d40758a1684bf0dcc05c423d849208f4476828d041a09940b8809312410936126884284b704fc48c40a7942e029c07540638776018a0dac3b112d505260da801b0291095e04b80ae84ab00f451e411582be0452128c36307560de2127c20704a9093612687af0b762112126c8450062168c4244241893e1e02116c5691169088e2d885af0b3e0092110c3a30692109a0d8c55d0c8606c435f407d8afe01f42be421f888624c210ec1d70f6508261b4839708221054012417d840e15a42fa4147892a238c4a0409586d602541cd412f841216ec097401986560dec0028018825f092440c817d057605f41de854d0e060924421812f06c6263c18e81470eee20ec1208746828f026c30882b6825f209c2d3884f0e8e05f40ec840510860ef43818249054a08744be877713fe28c425188cf10762614368843b0d2221e409781470eba0b3c355837707c6236c3ca81ed051a0ae4376421d904e07642d3884f054a18e4369860f14610766152899882fb16c442685a7109e0ef42a68249054a26640be8a1503b20d8c1f7883b06f60b3c4c282a283b3213415289990b4e213c04f8a2a82fb0a944cc8a2d0fce169c42787470492210c0be8a2b080a183c0ec86d1029a055c43c8777047a25643ca417d877a18941b1817d0965082612482a5143a0ef42d38a31145a26641048a2b0c4a0d8c24288a9072e026428b4209854a28bc04fc9950c1d014616083bd0a9a027c02840e183f621d4487408f84420874070808e828f115421d884281b7036c2538063123a04e4164411b828e046c24341e5914e093c296894683c315a426941db872a0baa0ebc7b1145a168c0e9c0250e2d074643f888a839b227418d405f8aea017a00cc0190339070e2af84c50af506fe20283908327082c320863d043a09440a68192837b14cc29c828f14d9069652186b483470a0c12881c50b2506860af8336833b29ac05a417f82ca14220bdc1e10e8d05de2bf85830ac61cc20aec5150b39053e34a845681c7038c3454135821e285c01240598672016427e41278a8a15044b2412384de256443d886880cf0c6c033411582720622080c65d0ac2088a07dc13310d503562668a9a81a321cc15540c782c60a7c11b403b807604f40104045808a0bfa061c29b045d02de25f81d30a1902c62e886bb02520862056c15f0ccd01261dc84a305ae0c0417d807b0092005c4db40a39186)) (q (ReplayFast.packedGroup 6 0x8fc107841b001d00e6333803b0cce00f411f810b11ea05340b387e9016e0e0400187b302160bac01e80f3137a02dc173823f007a00e40578089008a0fd432b410b847e00f409e80a704ae003201dc23f007a04f4053803b001a22f43cc403b847e07dc02a8a4708d60be401d400f801e083c0af88f5065d03ce079810f021608fc00680a7027a058c0d08031021a234403484110c89043611f8093012e00340d080a7027a199c4c5864481e705fc0d24045874208fc02d81a103ee024c33380550076020c1678a20803f1514022400b8016007c13340eb85c2050401040ab8016099c1a983b3015502de05b8915016e08fc03c80b7013608fc1ce861081cf063428f8186816f02dc0738828816f08fc3a188288157117c24040a989420952053c1eb07cd018605b859d0be215bc496401b807a291200bc23f041e057c08a80f30765000e00b8061000616ec3f34003814e006c11f8047000612bc500832d078a0a0c05540619036005c3f483bb047e0cec0a4840b07f20a4412f81ef0639009e023823f139a206a00bc23f002e026c075811b07ae02ba00bc2f1014e006c11f821b02ea06040448093012e0f0400b83a1015201843e9882905ce277441e843b10360edc0868667022623bc13f85ab10a610140df84790ce217dc23884fb004d0436030823900c2029c09e875f002e006c0c08089074220a404989dd107a206c1db82e7037e212c336869101aa16d44284061802e16ec54940178302025c17880a7047e005c0d283f9021a0f5c126816304ba1b8403080450a72023440c425d802e0694086824d03020fe404980a7047e011432f853902a6122200bc0a7002e01040c2824d04ba097e44b804484bb12a40f7c5390089069611f80b8830303ac1eb823f015e046e053823f030201041268234814f029c08d816302930f5c11f840b04c202ca08dc23f05be061c020824d0236011209bc4351095029e45e823f014e093415a8041073e061a053c17f014e046c00d823f126e05240a6816302be06940448093012e02a41e08191057a155c3f483c703de21442da8587026e09fa0f7c3a1078206442ab882905ce0fd435f868703de1a8430581bf0473214c2d5884a83df0f040c88557105207ec41e84a1112a04da0d2c11b126505fe1e1848c829308fc16f82350152061a0a3c3ef0b0504de1db8553026e097c2348121081214ec222841d053e1672090c3d3024104de2a981a507d1046e11f811b026e061c2118229015d04de08d823f04e60f0208dc03d023616ec44b411b8422083c01e8014803708fc0b381ef0036061c191803d00820ce412685390a8a084410783890152041c33f401b83de08fc00d8041030a0e2c19c401b82fe043402e8239056e09740f7814702ce08fc0a482ad12560a5400d813705de046c28784bb097a206c1598239056e07bc0a3823f083a0edc05c42b3855a15441c6836f0566162a00dc167047e052449582ad052a08cc049817f021a017411c82b703de051c1a68153059a006c20980b90616143c187835709190c2e086823f017208e415b81ef028e059c1a6837706160d5c219430b8a8214d4194834f06fa0f1a166c30b059a143c1bb414982fe043411f88f702fe043411f83210422083c0a9817f021a08e415b825d03de051c1a6823f057a052423580b908660f1c1ab83290d3d05fe11c82b703de051c1a6823f067209342a185390a8a0844107838902a6025c04d800d02fe122c05c8431083a12361db881a886310c4204869f078d122e11c82b7014e12261bd881a8643089c05741a58aa6050417081a485eb0c8418f82f4890f043c085800c85970d9c16541dd83c6077422041f383e6091415d816503110dfe12281ff05790b6e0a082da80e301c4214433b808e0eec05c407180e2109a012c1e5098a18ac43c82190d7600920dac3ef0d82223a09ac1b5013604d41bf425d8676024c12e448580de29da241c05d06b112062cd852288ff0fbc31643758d52103a08ec28905f6013448984d50aea13041ba83df023a054a080c553009a233201bc0370caa110a012c025020111f601284de80fb009403e406f804a01ba23dc02510c111de012885e82ab00940aa4033804a00ca0fec02503f903fe01280fe851700941454473804a22da237c025144d11b6012897a83d300940f4445b804a26fa143c025050d115e01288b2860f00941834455804a175a228c0250c0d11360128662889700942ee4443804a1972220c0250bb10f7e002800f02890f6e00988ac87b30f641ed43dd87ba0f7c2a342af855e156a0d1c2ab05121e020adc5690345009e013815a80cf0c340334423848a108a0a3c245028d018e1dd8062885f12b4217440b848a102a001c23b000504d602e8134887312844bf441d883a17021e3c41d078d0fee20e83fa883310742e44359883a0d621adc41d06b50d5e20e8356882f107420c4121883a105a087c10f0241042e0858120869f0d3c090435586aa0482219c433024110d62df8120876f0edc09043c387860482218c5b70241074e2dc85bb0b46074a012c02508620482012c71b100e107421a80250b76200a21ac8030b46201a218c8070b4a16f440780310f4510be0ff81cc885b0d141f5842e83a7074c01880250e5510960fb81eb0019108e1eb8163125e03aa210c23f083f024c0d9441b8082) (ReplayFast.packedGroup 6 0x31437740ff81ee26ea03ec0ff00f904b6096821910c6192c40b4029887600a417381fb08e2054425a845a819303240c7413b800e1d1a087c4a10099003e087800e821b0434007401b8036003a034c1af00d104d60a1800e824f06bc1ed4121835e0f7a08dc36b001d0426161800e81d708f4007407780ee003a067c439001d02d6455800e81430bdc0074099876a003a035c1ed001d01860d784f280b307d40074051835e051201ec1bb001d00760d7826a803307e400740079096001c2a68818800f014406780a101d61c9449c88190132187425282c1107610ec4c583bd007a2934195801906f6041c1bc808d098625a400289ed003a03a4090800f084a06e4003822b00c100f605080510f6203ac39289391032026430e84a5058220ec21d80cf104e1f9c4c583a305ce0ef43e7854506ba00f43bb832f00d6010405c80b501f202241c783ef01e619b4338814b10f217dc34081c3085a016201ec36706ba15142a0821b040a067413a803d0306061400782cb024e1e141378563032614c2067c05101d6167c42640519446287404c882703b2101415280510e4a0b041418109019e1afc3f3814b05ce0e8c1c841198cea0e3a04cc54d01420ebc04c4109946215645114065848a019408483ca822b067c007400182560002071c0e501c5044e4f5805480af081402b410f821a154c35a814302760b2c1bd410d89b613bc3ea410b859608442a340f387de041407940f1806203c439540f789c6003a079ca0b0852149c340814b067d03c62d1872481070fbc041886881db0d4c021830481d7213c01881d681cf1ca4070c20508fd035e09d800e8027227c502854506ce0d9419883708013004c0048011059101f63b2807c81ab193c40b407d80fa1584242846c819f0ee42578945008e0b54181840b06b501ee09f800e80bb0d6438e805d00f603264778172818f026c29c823b14e6267c09a80430499030e1058281120d02be0448054815b27f421340ab84ca003a054c3ef13b5029e08480f50165020e32386490c6a21e40d3405380a617a4226407f87de0414457407784ca06f2034c1ab0352073c14c405b8802279a02cc43b0052215c23881c70fb213f402c86a70806114202bc6a50bf2023a02ac0b314d202d2003c007081901160b281868077002c3bc403982ca0732015c2d705560e1a013c4470426151a010c2070d7e1b2c31f864f0c66035c13880cf054e110200fc54d07720aba007c75d001e1d7a00bc09b0756255c1b1827d13da0e6421b8937125604d40ea80f70055003e2d185bb0ec600c43a8400b8e4e1d24425800b02ce0aec013400b801e1d2400187b30016212c0188853016e0e0411f8283002e00ec3f48047095a009c0b1803900b60a84197801f0a72008444b4039895a0ecc133800d0072232a01dc749001e00ec425800b016e0e041418017107a1d7c3c287050fa626f41738045029a07ec350860b129e07ec34d86910d4610ec09982071536133c263844d0bb6065408c404585e21d24007803b1096002c05b83810506005c41e875f00061ecc0188853047e10440138045041e225c01e80e702a601544b683c70d3e0f8c2d0885101aa1a540bb40558a7e0e0404b822710361a7c090815c808b1d2411f80030f6600c442980b707020a0c007803b137a212c0058017107a1d7c3c28705065e08cc117806b0082022413680f1024a011426685a110a1011610382e701c22a6c347863f029627841c78391038e149c203819700b100ee00187b3006216a2013c0030f6600c4429823f110a0cbc0348897046a292404b83b2802f08fc00b8163008a00ec2438027112e08a401e80ae804f005c0b184870942000c3d9803110a608fc1978027008208041aa82550902020c2708056808b005c0b184a100061ecc0188853047e0114197802700b602aa022c5430a720b6c44b40178942005c11f841113ba199c01e80e68077128400187b30062214c05b8381047e00ec197802700b60104100822b0322277405a83c71172154c05780c900fe0f7422e8480807702dc1c0823f0a86225c114891d007a0f1c05a40278942000c3d9803110a608fc19782310082080404989dd0321002e425875f00061ecc0188853016e0e0411f820d036629640618027065e022404b814d02ce0804141800b0fd216a401d80a9107900ee1738381050600c442989bd0d0e0fd435f85a111ba214201cc3531509009e44b80030f6600c4429823f083e02b40614021863a206a007c749047e003c0138667007a04f4053803910360eec16c80e9004201540064039807220f440d803d00061ecc079823f09fe00c442982e10aa603ac02a832f0a86096c20c40398fd200f400187b30062214c11f80b7089e00e410681b3018603cc1978089029a059c523847904fe0ff428a85f08073113c01c800f00061ecc0188853007607e4425403b847e00f409e80a7030e006c0b3827f00760cbc034800d0a7e03b40ae403b80aa06dc2d08268804f1d2401c800f00061ecc0188853047e02dc00282110126108420880c7065e239c3c2814d02ce01040fb810f00ee009c3f4881b06ce22e4064830d063215c40d6803b107a0b8c0fd866b0d360ccc428403b827e154c0c884590371009e01387488073003c00187b30062214c11f80390422024c432832e801f000c3d9803110a6))) (q (q (ReplayFast.packedGroup 6 0x1c1400a86da81eb1de400a871281d305b4180814281a7009406480b680e7132c03940c983b204da05bc031043902a61ea80f5072d010e00a803f008501ce1f882d1029e160202dc0250062016c051821c80b70094018821d109602a40398434803f229401280df087a10fc0fe86b70ba2007c02d40a9804a00c410e8017014700540c04017802e0094018808d0439010e021809c811b16d4425406d816e028a012c02500da009400a8239004901b6511872680cb01b438882470e4d01161d5808d020e019405c83c1008a0f5a039c3ef01be13342ef4039808e0ac445e833b01d20f0401c406d848a09243a44053820e02340c84025804a087201bc8f9019100960128053027e037c0728175028a05fc0c18851007603ec102886312ba192c36283eb07ca275c0aa402580a600940ae8006804b0094428814500a5009610e8053027e037c1f7802501a6132c262814502ea00ec0c1817f006e1b2c364864f0c661794344886b025604141a0886908f604f4039806c806f132c262818302fe15542bf847d006e240a012c3ef01a6132c262814502ea00ec0c1817f004a1b2c364864f0c661794344886b025604141a0886908f604f41a4806d80da04ba012c4cb098a00ec0c1817f0aaa02a40a480248153155422a867d0c921a0c4e2846d10d207a452a834907460b4c05440d3828a05d401d818302fe0604003801903ca049409583ef0b06034c35f86cb0d92061431a864f0d12011c256818b029a041403f88690c1204f43c685db00e6070433b80a9070a0e92069c14502ea00ec0c1817f0b061b2c364864f0bca1a244e2810500fe21a409e878d14aa0d24036867b074602a406983cf05a504be1e680d280a7014c072c12f01bb05744254053814e014c00bc01710a1014e10e80df030605fc09f815f07de04c40f284c50996014c35f86cb0c9e18cc50988690682220415381df0a5214bc220844301ba03941e840538262079426584c5020a0fbc2aa84730c62218c2f1864b142621a41a081df08ae037402980d282bf09d406f40a381461f020a1c2a9053104fe0c685a88217192c362834110d2078c0f440df9076074c41e407180e2037a04cc44501ae04d40858098807300e41eb41338a7602dc0518009051d030600880c106d904761778982822720a453083ab0136044c1bd40f181e202ec0b740f5873603d408e411f8b1a107208ec58d082d04362ce814281e70bfc0a140f1853a050a077c4150285036e146814281770a6c0a140b78ae2050a051c56f0285025e2b98142810f083c12540838422021a009c553002501561d180f2800304cc0004005800a015202fc36700bd020613d811c806f0afc01b407d8aee07c2027c1d313ed00b64c880da804302dc1ca838105d5003e09f81d3031e2134010877702ee074c0c7813f000e05fc09d884d030600843bb804f001e00b40a1844f0ae604141f7808304da09dc13c80330d1a1a8c36585550b0615fc292855f060e0c7c05483fd0b3a13dc44d404f840a05ec4b780bb0146218c13b864b0d8a01f2010c0f1005a050c0c7813f03a6001c0bf813b109a060c007824302c60ef42a5804f0f0a0fbc010404f8ae6083414d82970366107c0b8809701de020437440218ac6008446d400f82be0b940e9813b031e03c430e82430eee0814096802d0286074c003854b01e20b9430e8243009e1ddc1de8289027e21340c7819305d60d8c4e5800f133a0c5c0bb400f8512001c007810d06360bfc19a811f0531064e44f82d706ca003a0c7c02d031b262c0a14187838a066a0c2c7e903a61f9a0c1c70503a61c020c0c72703a61c920bfc7d303a61f3a0bbc1230f0905ce12283d707560f2a0b3c23b048a1de44b7874880cf154c187806682cb09ec22282fb0531058e40d815f83a620620aec5a10285014e28989d714f2014a0a8c0190576006a0a4c12b08f504fe018812f8b3e050a00ac5a70029027644b8338805727dc0154087813a0d8c1ee808681d7072c09f875881b322541b44079847601e2051c0a3111902be01887b2814f1d2404ac1d3027501560498054806b0d8c1d3889e803f07241ba401783a6213200ac015028600c400b82230f69005e519801583a62a4c0a180150062266200ac1430062287c2bc81d3067a09240a1855d0a9a05141f78015089e04bc00b801f087600d43c286430d7e26140be8449062100d6124801f0876074c0a28143006a02540758776812b02540a1401783a6050c00b8777012b074c09d813101c1005e0e9844f0fce1c043e78579067a05141f7824902861874176832505d6209c1f9801706261a0a00bc3a30436157401882210852036432181b10d7e0a2c22584410c7e229435789b50196103c2e88199049d00562bc81d3067a02bc1b1854d0492074c0a1812f10760d444c789cb002e09f43bb89c1012a0a0405380150f0a105c2bb8026815f15e40e9833d028a09240a1814910760d440ae82e105ae1f9c1d182e702a202bc0df415d86a2074c0ae832d0fcd0576202854d0746054419f835d06f5054e1a2845682a30c4c3364149806228aa0a2c1d3000d050e42981d3109d015e35f86cb0c6a18cc02b40db8aa60b5c06d8367138d044607b8368807b272c18e837b011a044401e414180d608341fb413f8906148a09ec27904ee081423b81d103d1017e02f82150d62) (ReplayFast.packedGroup 6 0x206c1dd80cf109602e428d807480130eec014804d01a5001601a881a8003001400780010e3e0054002c81b000306040008015001d000e01282508003000406e80af011a000600180090002212c0c0809501b6021c033828f0266001401182ea800b06041d5800480030024001884b004a025406d808700ce00c406b8337051e04cc066800101060b22004c0030b52006c00180091096060404a808700ce007c03680228013006c3bc8205000600240088749025a08e43d9401f8302009404a80db010e019c147829902660bac1d5836307da0474034821712f20dec07780c30ff201142604011812e009404a80a500ca004402c80f300a60b2c2a38317042a01ac1498061007d002604b8181004a025406d8087051e0a64008800906ca009c00f80f10776076c0864011812a0a3c0c08025005a01941d6801105d5008602383fa8037000c2d480030036212a00fc02506ca01f401380710629006e01280a10126007a008c08b07d9000e00180ae8013009404a808700ce0202002c087012a019c0028181004a255c04d8363073201c430883d901860024028816b01cd00160c0802d0041000e00d8851002204dc425855d004a0604002882900060254043802b05d60a3c03c84f7098623c44da402b810e06040128029077600ac0768365063a0272008c01b030200940028011109501e6042812100f1020e0128095018e00fc04182ea8103020409380c28107020c035402f805e001a007c00f03ad006e05b88510036212a02cc0a5012a009404f80590976011c030401b8e4e1de421a855d00360494070401b804a035c06c86cb0c6625bc0b3874903fe00940508095010e0194033801b018601640c4819103e60d940b0804107ae0b1c0068091017e0304059853f06e60f8400e837e804f15dc01340018132000206cc0d90001019e0338000805700ac00040e782ca0002010c0210001003e007800081bf043c00040d782220002016c02d0001017e02f800081a703fc0004035806a000203dc07b0001033e4c88000809f013c00040cd826a000205ac0b50001032e06b80008027004c00040a181420002013c0270001031e0d1800081870404000408181020002031c063000102e61208000814b0ae4000409f843e000204ac2890001024e0848000810f09ec000408586d2000203cc169000101de067800080930124000407592760002039c653000101c64e5800080d70c6c0004017802e0c1a032c91d0001016e26a800080b3119c000405382720002026c49f0001011e16e8000808b117c000404385c2000201fc461000100f62318000807311940004037888e0002018c0f7000100be250800080530b5c00040258aa60002011c00104f6154c16b81a30776244c009401180020a242a9827b00ce042407b846105d604d40b483bf0762024c45c83dd0021007e00082890aa609ec07b80db0222019c07582988037000413d804c802f113c000c001004a02dc3e980150e3100060b18025016e028c00b801f01be0094000801b0262034c2ae83ef0ab20c4435f86c50d92052c34c86930d12277c265872700461fa413e89571052101401482f28047009405b800100b6006c393823b01be007c06985590d8a1a4c4ef84cb098a1b2434486bf114a1a6409883ef0aba0c44167843b0e0a0bc40178539018e20a41418405013e06c41368023045e01ac0a6878508ea0a140be838300e100be02d8025016e006c39380d30ab21b2434480df02620fbc2ae8311059e1afc21d83a910520a0c202809f04da008c035878502fa0d744e34023917a009405b823b01a603e4215834305fa00fc05288970461007e01280b70146009405b804500b6009405b800101be006c098872702821e1410380d30ab21b1434986bf114a15a411d870502ea212c01187e900e6007c229817d098a1adc548835f1052044c1d5853900f1008e02d8025016e05043c280d30ab21afc4528569047622f402182a9139a02e4043866707ae0b6446380e880370254005400182c6009405b80f5004a02dc0008015012a16c401280d301be04c4073400181be009405b80d3000204c407080448003009405b808d0e921c1410280df007210ec01280b701a621442ae83ef0ab21acc35f86c906ba18fc452868900ca1c9c00d87e900461e140ad80c303c208b427c800100e61ada011c7e901a621441f780250aba02dc02d80590156047c0958025016e016c1d5802300ee05ca011c025016e016c0558025016e016c02c80530656146401e401b90a2037c06980250ab21c9c05b80650d7e229431f86c9040a0fbc2ae803908761acc3a487050062016c178801b0f0a0a040ad88f303c2094c01784f90bde0d842f3862708de115406580cd0046079c1a380748037011c01280b700b6016406980ab023e12b4217801b006e23bc151866704b202144604039804a02dc07a8025007202dc5198025007202dc022c08d10a100e610280df004a02dc069805b0af215741f785590d7e1b2c36486350c7e2294319868913b2019407d80950e4e1d2401c87850502030c51d81e1045a298441483fd07560e640448187022e089201cc025016e016c02c80d30156046c08f80390fd20114095c829020f0e8c0ac404580b605441658025016e00e40228172800b000c11d83ab05d2026c002839306950116193804481f7)) (q (ReplayFast.packedGroup 4 0x42002c0010302000c2bc8025000a0e84053806304fa1fa41d1882914c209441bd804704120fea002c13b004a006c00381050e0a1f4c053803b005e081408588630c72086409281290162037c2ed8005079201bc03f81b501c60772003c0010302006c00a813b004a00c408280a7001600ec017801900ee01ec0918007008e010c06f803d0f0a199c03680050a8602fc062805f011203441368263022a0a8c00680410315006e00187b2802b02dc001c0a30192000c11c401184a20c241bd83d300410016027806b0071000e046881b00061c9c000800504fa255c38287d310a21fa4414855d137a0b9c20288a109f613e41f78a0f015a0b1408180fd02a5001e01b80cb0079000e0468001000a000c38287d310a21fa43bc87490ab2055c35f805702961a640254003903600043938245000a001c01781ff000621443bc85590d7e2294008801d0f0a00c403d80b503c2017405e40118ef200143f488510fa61c1400381ff005e091405585590d921a2435f8635040a03840928129031217542e6814d0bfa220c04782870746101452940038e4e091400381ff000a21443f4855d0ab20fbc35f86c9114a1a24083882914c200041d5800504fa02a40014005800a0054002871f0002004401a8282802301241238a00800b000400282830e4e) (q (ReplayFast.packedGroup 3 0x2dc09f4001800600140008851016e0392002c003001d000600181810af2001400583a1016e1ecc4258007025a081410387790f0a025c000801100e50006000827d137a1fa2003c1810002002413e87e90746001a005c0030302001405b87b31096002c09682070f0a025c0068073117a004602d8012801b000c0c08001016e1ecc09682070f0a08143bc80bb0a5e080c13e87e912ae20a41738179029a08dc06a80890231002e001818100021ecc42587d30e0a15e4004827d0fd20414003805505ce0ffc203800b0d96193c01981df0681002e1f78105028e15fc2af801705ea17cc2164007830200944148a610756) (ReplayFast.packedGroup 0 0xb180030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  intro h10 h14 h26 h28 h30 h52 h56 h58 h59 h60 h64 h123 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4123,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1227,Z2385,Z3445⟩,⟨(R u71 Z370 71),Z1566,(R Z2642 u123 123),Z3758⟩,⟨(R u14 Z772 14),Z1868,Z2833,(R Z3931 u56 56)⟩,⟨Z999,Z2170,(R (R Z3183 u30 30) u58 58),Z4051⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4140,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z1365 u28 28) u59 59),Z2442,Z3524⟩,⟨Z540,Z1598,Z2686,Z3791⟩,⟨(R u65 Z851 65),(R u37 Z1911 37),(R u128 Z2905 128),(R Z3952 u12 12)⟩,⟨Z1054,Z2223,(R u128 Z3292 128),Z4067⟩⟩,⟨⟨⟨Z184,Z4157,Z184,Z184⟩,Z1429,(R u57 Z2499 57),Z3596⟩,⟨Z638,(R u37 (R u1 Z1672 1) 37),Z2748,Z3874⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121),Z3992⟩,⟨(R u7 Z1137 7),Z2267,(R u128 Z3311 128),(R Z4086 u42 42)⟩⟩,⟨⟨(R u71 Z327 71),Z1498,Z2588,Z3668⟩,⟨(R u7 Z722 7),Z1758,Z2791,Z3907⟩,⟨Z947,(R (R Z2086 u9 9) u42 42),(R u57 Z3111 57),Z4015⟩,⟨Z1193,Z2325,Z3335,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4127 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 (R u26 Z1244 26) 57),Z2392,Z3458⟩,⟨Z493,Z1572,Z2674,Z3762⟩,⟨Z790,(R u101 Z1889 101),Z2850,Z3935⟩,⟨Z1018,Z2185,(R u128 Z3200 128),Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4144 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1381,(R Z2458 u64 64),Z3563⟩,⟨Z581,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2690,Z3821⟩,⟨(R u26 Z869 26),(R u101 Z1933 101),(R u57 Z2925 57),(R Z3958 u12 12)⟩,⟨(R Z1070 u69 69),Z2252,(R u128 Z3298 128),Z4071⟩⟩,⟨⟨⟨Z188,Z4161,Z188,Z188⟩,Z1439,(R u121 Z2525 121),Z3615⟩,⟨(R (R Z649 u69 69) u78 78),(R u101 (R u65 Z1698 65) 101),Z2762,Z3878⟩,⟨(R Z915 u90 90),Z2029,(R u121 Z2973 121),(R Z3996 u60 60)⟩,⟨(R u7 Z1149 7),Z2276,(R u128 Z3316 128),Z4091⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1549 u78 78) u90 90),Z2592,Z3703⟩,⟨(R u71 Z736 71),Z1799,Z2795,Z3914⟩,⟨Z954,(R u121 Z2102 121),(R u57 Z3118 57),Z4036⟩,⟨(R Z1205 u56 56),(R u14 Z2339 14),Z3380,(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4131,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1277 121),Z2409,Z3500⟩,⟨Z520,Z1584,Z2678,Z3776⟩,⟨(R Z808 u78 78),(R u101 Z1895 101),Z2857,(R Z3940 u12 12)⟩,⟨Z1022,(R Z2195 u59 59),(R (R Z3232 u59 59) u64 64),Z4059⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1390 u123 123),(R u128 Z2471 128),Z3569⟩,⟨(R Z594 u74 74),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2694,Z3830⟩,⟨(R u26 Z879 26),(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3983⟩,⟨(R Z1097 u30 30),Z2258,(R u128 Z3303 128),(R Z4075 u56 56)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z4165 u60 60),(R u14 Z262 14),(R u14 Z262 14)⟩,(R Z1469 u30 30),(R (R Z2562 u52 52) u58 58),Z3620⟩,⟨(R u14 (R u10 Z665 10) 14),Z1724,Z2773,Z3882⟩,⟨Z921,Z2054,(R u121 Z2978 121),Z4002⟩,⟨(R u71 Z1169 71),Z2299,Z3321,(R Z4096 u56 56)⟩⟩,⟨⟨(R u7 Z343 7),Z1555,(R (R Z2615 u52 52) u59 59),Z3721⟩,⟨(R u71 Z745 71),Z1818,Z2799,(R Z3921 u42 42)⟩,⟨Z966,Z2148,(R u121 Z3143 121),(R Z4041 u42 42)⟩,⟨Z1215,(R u14 Z2349 14),Z3386,(R Z4115 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4136 u42 42) u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2432,Z3509⟩,⟨Z526,Z1591,Z2682,Z3784⟩,⟨Z833,(R u101 Z1901 101),(R u128 Z2896 128),(R Z3946 u12 12)⟩,⟨Z1041,(R Z2219 u123 123),(R u128 Z3239 128),Z4063⟩⟩,⟨⟨⟨Z178,Z4152,Z178,Z178⟩,Z1425,Z2488,Z3575⟩,⟨(R Z598 u74 74),(R u128 Z1648 128),(R u37 Z2716 37),Z3861⟩,⟨Z894,(R u37 (R u7 Z1974 7) 37),(R u121 Z2934 121),Z3988⟩,⟨Z1125,Z2263,(R u128 Z3307 128),Z4079⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1494,Z2568,Z3656⟩,⟨(R u7 Z713 7),Z1753,Z2784,Z3886⟩,⟨Z932,Z2059,(R u128 Z3096 128),Z4011⟩,⟨(R u71 Z1175 71),(R u101 Z2313 101),Z3325,Z4100⟩⟩,⟨⟨(R u71 Z365 71),Z1559,Z2624,Z3733⟩,⟨Z758,Z1856,Z2817,Z3925⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2166 u74 74),Z3158,(R Z4047 u60 60)⟩,⟨Z1221,Z2372,Z3424,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1235,Z2386,Z3446⟩,⟨Z386,Z1568,(R Z2644 u123 123),Z3759⟩,⟨(R u14 Z773 14),Z1869,Z2837,(R Z3932 u56 56)⟩,⟨Z1006,Z2172,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4141,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1366 u28 28) u59 59),Z2448,Z3528⟩,⟨Z545,Z1603,Z2687,Z3792⟩,⟨Z859,(R u37 Z1913 37),Z2908,(R Z3953 u12 12)⟩,⟨Z1056,Z2228,(R u128 Z3295 128),Z4068⟩⟩,⟨⟨⟨Z185,(R Z4158 u56 56),Z185,Z185⟩,Z1430,(R u121 Z2516 121),Z3610⟩,⟨Z641,(R u37 (R u1 Z1677 1) 37),Z2753,Z3875⟩,⟨Z909,Z2011,(R u121 Z2943 121),Z3993⟩,⟨(R u7 Z1139 7),Z2268,(R u128 Z3313 128),Z4087⟩⟩,⟨⟨(R u71 Z328 71),Z1499,Z2589,Z3670⟩,⟨(R u7 Z723 7),Z1761,Z2792,Z3908⟩,⟨Z948,(R u121 Z2093 121),(R u57 Z3112 57),Z4016⟩,⟨Z1196,Z2329,Z3337,(R Z4105 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1248 57),Z2394,Z3467⟩,⟨Z512,Z1574,Z2675,Z3763⟩,⟨Z791,(R u101 Z1890 101),Z2853,Z3936⟩,⟨Z1019,(R Z2191 u59 59),Z3209,(R Z4056 u42 42)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4145,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1384,(R Z2459 u64 64),Z3564⟩,⟨Z589,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2691,Z3823⟩,⟨(R u26 Z873 26),(R u101 Z1936 101),(R u57 Z2926 57),(R Z3959 u12 12)⟩,⟨(R Z1072 u69 69),Z2253,(R u128 Z3299 128),Z4072⟩⟩,⟨⟨⟨Z189,(R (R Z4162 u56 56) u60 60),Z189,Z189⟩,Z1440,(R u121 Z2529 121),Z3616⟩,⟨(R u14 (R u10 Z653 10) 14),(R u101 (R u65 Z1703 65) 101),Z2770,Z3879⟩,⟨(R Z916 u90 90),(R Z2034 u56 56),(R u121 Z2974 121),Z3997⟩,⟨(R u71 Z1161 71),(R u37 Z2278 37),Z3317,Z4092⟩⟩,⟨⟨Z334,(R (R Z1551 u78 78) u90 90),Z2593,Z3716⟩,⟨(R u71 Z739 71),Z1813,Z2796,Z3915⟩,⟨Z958,(R u121 Z2106 121),(R u121 Z3136 121),Z4038⟩,⟨Z1209,Z2343,Z3382,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4132 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1279 121),Z2412,Z3501⟩,⟨Z522,Z1585,Z2679,Z3778⟩,⟨Z811,(R u101 Z1896 101),(R u128 Z2887 128),(R Z3943 u12 12)⟩,⟨Z1023,(R Z2196 u59 59),(R (R Z3233 u59 59) u64 64),Z4060⟩⟩,⟨⟨⟨Z141,(R Z4149 u56 56),Z141,Z141⟩,(R Z1391 u123 123),(R u128 Z2478 128),Z3570⟩,⟨(R Z595 u74 74),(R u128 Z1636 128),Z2696,Z3833⟩,⟨(R u26 Z882 26),Z1958,(R u121 Z2931 121),Z3984⟩,⟨(R Z1102 u30 30),Z2259,(R u128 Z3304 128),(R Z4076 u60 60)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z4166 u60 60),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R Z1470 u30 30),(R (R Z2563 u52 52) u58 58),Z3632⟩,⟨(R (R u14 Z676 14) u30 30),(R (R Z1734 u2 2) u42 42),(R Z2776 u56 56),Z3883⟩,⟨Z922,Z2056,(R u121 Z2980 121),Z4007⟩,⟨(R u71 Z1171 71),(R u101 Z2304 101),Z3322,(R Z4097 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),Z1556,(R (R Z2616 u52 52) u59 59),Z3722⟩,⟨(R u71 Z748 71),Z1819,Z2803,(R Z3922 u42 42)⟩,⟨Z969,Z2154,(R u121 Z3144 121),Z4042⟩,⟨Z1217,Z2356,Z3388,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z4137 u42 42) u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1341,Z2434,Z3510⟩,⟨Z529,Z1592,Z2683,Z3786⟩,⟨(R u65 Z840 65),(R u101 (R Z1904 u69 69) 101),(R u128 Z2899 128),(R Z3949 u12 12)⟩,⟨(R Z1046 u5 5),(R Z2220 u123 123),(R u128 Z3246 128),Z4064⟩⟩,⟨⟨⟨Z179,(R Z4154 u56 56),Z179,Z179⟩,Z1426,(R u57 Z2490 57),Z3578⟩,⟨(R u14 Z602 14),(R u128 Z1651 128),(R u101 Z2729 101),Z3866⟩,⟨Z897,(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121),Z3989⟩,⟨Z1128,Z2264,(R u128 Z3308 128),Z4082⟩⟩,⟨⟨(R u71 Z320 71),Z1495,Z2570,Z3663⟩,⟨(R u7 Z714 7),Z1754,Z2786,(R Z3895 u12 12)⟩,⟨Z938,Z2061,(R Z3102 u123 123),Z4012⟩,⟨Z1182,(R u101 Z2316 101),Z3327,Z4101⟩⟩,⟨⟨(R u71 Z367 71),Z1560,Z2630,Z3753⟩,⟨(R u14 Z761 14),Z1865,Z2824,Z3927⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2167 u74 74),(R (R Z3179 u58 58) u64 64),Z4048⟩,⟨Z1222,(R Z2379 u78 78),Z3425,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4125 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2388,Z3452⟩,⟨(R u65 Z424 65),Z1569,(R Z2645 u123 123),Z3760⟩,⟨(R u14 Z774 14),Z1870,Z2839,(R Z3933 u60 60)⟩,⟨Z1012,Z2177,(R u128 Z3198 128),Z4053⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4142,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1367 u59 59),Z2450,Z3545⟩,⟨Z577,Z1606,Z2688,Z3816⟩,⟨Z864,(R u37 Z1915 37),(R u57 Z2923 57),(R (R Z3956 u12 12) u56 56)⟩,⟨Z1058,(R (R (R Z2247 u12 12) u42 42) u60 60),(R u128 Z3296 128),Z4069⟩⟩,⟨⟨⟨Z186,(R Z4159 u60 60),Z186,Z186⟩,Z1437,(R u121 Z2519 121),Z3613⟩,⟨Z644,(R u37 (R u1 Z1678 1) 37),Z2758,Z3876⟩,⟨(R Z911 u90 90),Z2022,(R u121 Z2944 121),Z3994⟩,⟨(R u7 Z1145 7),Z2269,(R u128 Z3314 128),Z4088⟩⟩,⟨⟨(R u71 Z330 71),Z1528,Z2590,Z3696⟩,⟨(R u7 Z725 7),Z1763,Z2793,Z3909⟩,⟨Z950,(R u121 Z2096 121),(R u57 Z3116 57),Z4034⟩,⟨Z1199,Z2332,Z3339,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4129,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1274 121),Z2401,Z3486⟩,⟨(R (R Z514 u9 9) u12 12),Z1580,Z2676,Z3764⟩,⟨Z801,(R u101 Z1891 101),Z2855,Z3937⟩,⟨Z1020,(R Z2193 u59 59),Z3211,Z4057⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4146,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1388,(R Z2460 u64 64),Z3566⟩,⟨Z590,(R (R Z1630 u30 30) u64 64),Z2692,Z3824⟩,⟨(R u26 Z875 26),(R u101 Z1937 101),(R u57 Z2927 57),Z3980⟩,⟨(R Z1075 u69 69),Z2256,(R u128 Z3301 128),Z4073⟩⟩,⟨⟨⟨Z190,(R Z4163 u56 56),Z190,Z190⟩,(R Z1442 u90 90),(R u121 Z2532 121),Z3618⟩,⟨(R u14 (R u10 Z657 10) 14),(R u101 (R u65 Z1704 65) 101),Z2771,Z3880⟩,⟨Z917,Z2051,(R u121 Z2975 121),Z3998⟩,⟨(R u71 Z1163 71),(R u37 Z2285 37),Z3319,Z4093⟩⟩,⟨⟨(R u7 Z337 7),Z1553,Z2594,Z3718⟩,⟨(R u71 Z740 71),Z1814,Z2797,Z3918⟩,⟨Z961,(R u121 Z2109 121),(R u121 Z3138 121),Z4039⟩,⟨Z1210,(R u14 Z2344 14),Z3384,Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4133 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1280 121),Z2420,Z3506⟩,⟨Z523,Z1586,Z2680,Z3780⟩,⟨(R u1 Z814 1),(R u101 Z1898 101),(R u128 Z2890 128),(R Z3944 u12 12)⟩,⟨Z1028,Z2201,(R (R Z3234 u59 59) u64 64),(R Z4061 u56 56)⟩⟩,⟨⟨⟨Z160,(R Z4150 u60 60),Z160,Z160⟩,(R Z1392 u123 123),(R u128 Z2481 128),Z3572⟩,⟨(R Z596 u74 74),(R u128 Z1641 128),(R u37 Z2703 37),Z3841⟩,⟨(R Z887 u2 2),(R u37 (R u7 Z1962 7) 37),(R u121 Z2932 121),Z3985⟩,⟨Z1119,Z2261,(R u128 Z3305 128),Z4077⟩⟩,⟨⟨⟨Z285,Z4167,Z285,Z285⟩,(R Z1472 u30 30),(R (R Z2565 u52 52) u58 58),Z3635⟩,⟨Z705,Z1749,Z2780,Z3884⟩,⟨Z924,Z2057,(R u128 Z3091 128),(R Z4008 u42 42)⟩,⟨(R u71 Z1172 71),(R u101 Z2307 101),Z3323,(R Z4098 u60 60)⟩⟩,⟨⟨Z360,Z1557,(R (R Z2618 u52 52) u59 59),Z3724⟩,⟨(R u71 Z749 71),(R Z1839 u52 52),Z2804,Z3923⟩,⟨Z970,Z2164,(R u121 Z3149 121),Z4043⟩,⟨Z1219,Z2361,Z3390,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z4138 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1363 u28 28) u59 59),Z2435,Z3512⟩,⟨Z535,Z1594,Z2684,Z3787⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),(R u128 Z2900 128),(R Z3950 u12 12)⟩,⟨(R Z1049 u5 5),(R Z2221 u123 123),(R Z3263 u123 123),Z4065⟩⟩,⟨⟨⟨Z181,(R Z4155 u60 60),Z181,Z181⟩,Z1427,(R u57 Z2493 57),Z3579⟩,⟨(R (R Z625 u5 5) u9 9),Z1653,(R u101 Z2740 101),Z3868⟩,⟨Z902,(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121),(R Z3990 u42 42)⟩,⟨Z1129,Z2265,(R u128 Z3309 128),Z4084⟩⟩,⟨⟨(R u71 Z321 71),Z1496,Z2574,Z3665⟩,⟨(R u7 Z719 7),Z1755,Z2788,Z3899⟩,⟨Z940,Z2064,(R u57 Z3106 57),(R Z4013 u56 56)⟩,⟨Z1184,(R u101 Z2320 101),Z3328,Z4102⟩⟩,⟨⟨(R u71 Z368 71),Z1562,Z2632,Z3754⟩,⟨(R u14 Z762 14),Z1866,(R Z2829 u56 56),Z3928⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2168 u74 74),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4049⟩,⟨Z1225,Z2382,Z3427,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4126 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 (R u26 Z1242 26) 57),Z2389,Z3456⟩,⟨(R Z436 u74 74),Z1571,(R Z2646 u123 123),Z3761⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),Z2843,(R Z3934 u60 60)⟩,⟨Z1017,Z2183,(R u128 Z3199 128),Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4143 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1379,(R Z2456 u64 64),Z3546⟩,⟨Z579,Z1614,Z2689,Z3820⟩,⟨(R u26 Z866 26),(R u101 Z1932 101),(R u57 Z2924 57),(R (R Z3957 u12 12) u60 60)⟩,⟨Z1067,Z2251,(R u128 Z3297 128),(R Z4070 u42 42)⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,Z1438,(R u121 Z2523 121),Z3614⟩,⟨(R (R Z647 u69 69) u78 78),(R u101 (R u65 Z1692 65) 101),Z2760,Z3877⟩,⟨(R Z912 u90 90),Z2026,(R (R u121 Z2945 121) u123 123),(R Z3995 u56 56)⟩,⟨(R u7 Z1148 7),Z2270,(R u128 Z3315 128),Z4089⟩⟩,⟨⟨(R u71 Z332 71),Z1535,Z2591,Z3699⟩,⟨Z728,Z1773,Z2794,Z3910⟩,⟨Z952,(R u121 Z2100 121),(R u57 Z3117 57),Z4035⟩,⟨(R Z1204 u56 56),(R u14 Z2333 14),Z3352,(R Z4110 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1276 121),Z2408,Z3488⟩,⟨(R (R Z515 u9 9) u12 12),Z1581,Z2677,Z3775⟩,⟨Z802,(R u101 Z1892 101),Z2856,Z3938⟩,⟨Z1021,(R Z2194 u59 59),Z3226,Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4147,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1389 u123 123),(R Z2461 u64 64),Z3568⟩,⟨(R Z593 u74 74),(R (R Z1631 u28 28) u64 64),Z2693,Z3825⟩,⟨Z877,(R u101 Z1938 101),(R u57 Z2928 57),Z3982⟩,⟨Z1076,Z2257,(R u128 Z3302 128),Z4074⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4164 u56 56),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1447,Z2541,Z3619⟩,⟨(R u14 (R u10 Z659 10) 14),Z1712,Z2772,Z3881⟩,⟨Z919,Z2052,(R u121 Z2977 121),Z4001⟩,⟨(R u71 Z1167 71),(R u37 Z2291 37),Z3320,(R Z4095 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),Z1554,Z2607,Z3719⟩,⟨(R u71 Z742 71),Z1817,Z2798,Z3920⟩,⟨Z964,Z2144,(R u121 Z3142 121),Z4040⟩,⟨Z1213,(R u14 Z2345 14),Z3385,(R Z4114 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4134 u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1282 u90 90),Z2430,Z3508⟩,⟨Z525,Z1590,Z2681,Z3783⟩,⟨(R u1 Z823 1),(R u101 Z1899 101),(R u128 Z2894 128),(R Z3945 u12 12)⟩,⟨Z1032,(R Z2217 u123 123),(R (R Z3236 u59 59) u64 64),(R Z4062 u60 60)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4151,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R Z1393 u123 123),Z2483,Z3574⟩,⟨Z597,(R u128 Z1642 128),(R u37 Z2710 37),Z3854⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),(R u121 Z2933 121),Z3987⟩,⟨Z1123,Z2262,(R u128 Z3306 128),Z4078⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1481,(R (R Z2567 u52 52) u58 58),Z3652⟩,⟨(R u7 Z707 7),Z1752,Z2783,Z3885⟩,⟨Z926,Z2058,(R u128 Z3095 128),Z4009⟩,⟨(R u71 Z1174 71),(R u101 Z2311 101),Z3324,Z4099⟩⟩,⟨⟨(R u71 Z362 71),Z1558,(R Z2620 u59 59),Z3732⟩,⟨(R u71 Z751 71),Z1848,Z2806,Z3924⟩,⟨Z971,(R Z2165 u74 74),(R u121 Z3150 121),(R Z4046 u56 56)⟩,⟨Z1220,Z2366,Z3397,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z4139 u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1364 u28 28) u59 59),Z2439,Z3521⟩,⟨Z538,Z1597,Z2685,Z3789⟩,⟨(R u65 Z849 65),(R u37 Z1908 37),(R u128 Z2903 128),(R (R Z3951 u12 12) u42 42)⟩,⟨Z1051,(R Z2222 u123 123),(R u128 Z3291 128),Z4066⟩⟩,⟨⟨⟨Z182,Z4156,Z182,Z182⟩,Z1428,(R u57 Z2497 57),Z3589⟩,⟨Z637,(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101),Z3873⟩,⟨Z903,(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121),Z3991⟩,⟨(R u7 Z1135 7),Z2266,(R u128 Z3310 128),(R Z4085 u42 42)⟩⟩,⟨⟨(R u71 Z322 71),Z1497,Z2586,Z3666⟩,⟨(R u7 Z720 7),Z1756,Z2790,Z3905⟩,⟨Z945,(R u57 Z2076 57),(R u57 Z3110 57),(R Z4014 u60 60)⟩,⟨Z1187,(R u101 Z2322 101),Z3333,Z4103⟩⟩,⟨⟨(R u71 Z369 71),Z1563,(R Z2641 u123 123),Z3756⟩,⟨Z768,Z1867,(R Z2830 u56 56),Z3929⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2169 u74 74),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4050⟩,⟨Z1226,Z2383,Z3443,Z4122⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
