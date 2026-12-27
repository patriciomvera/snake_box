import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2229633 : Store4 := (node (node (node (node (node (lf 57349) (lf 9371810785588751483038) (lf 136905372803273) (lf 3359063)) (node (lf 10256777044239291965446) (lf 876623) (lf 1085498367919587504) (lf 3473785)) (node (lf 1368201) (lf 52232641470487) (lf 14093884496544365527102) (lf 548908)) (node (lf 31339772796951) (lf 1585320401457348688) (lf 3195179) (lf 13422592072))) (node (node (lf 40133852209157) (lf 12953567392) (lf 1941613) (lf 3318163)) (node (lf 10478164998020239958028) (lf 5167947789) (lf 16712130791) (lf 12214255623)) (node (lf 59927477723179) (lf 123159866687688) (lf 3416479) (lf 12214460470)) (node (lf 66524816023607) (lf 7181475939) (lf 3506487) (lf 16107823216))) (node (node (lf 647199) (lf 1671365) (lf 62129856929839) (lf 3424615)) (node (lf 53328528793625) (lf 1827023) (lf 16712122600) (lf 12885426200)) (node (lf 7449600047) (lf 53332555817045) (lf 3260687) (lf 123157785346106)) (node (lf 1423172670715281436) (lf 56631493189671) (lf 3547567) (lf 136353804124246))) (node (node (lf 3288604689) (lf 12101532526851584983048) (lf 9372022478413690945710) (lf 3342703)) (node (lf 123158188531856) (lf 132505178579089) (lf 17114816699) (lf 12885426204)) (node (lf 62125695672337) (lf 69825498701911) (lf 3244315) (lf 136352327729216)) (node (lf 96111964126363120197550110) (lf 66527500755045) (lf 3260747) (lf 139654620758136)))) (node (node (node (lf 1161964990027055108) (lf 35738356260897) (lf 1925227) (lf 3490135)) (node (lf 1261038684137005078) (lf 1794253) (lf 1007715) (lf 3219847)) (node (lf 1908913) (lf 1540282755446358038) (lf 1148555360443547838) (lf 688172)) (node (lf 30239992635415) (lf 1585320401323032608) (lf 3391789) (lf 139651399532616))) (node (node (lf 13490069641) (lf 581699) (lf 62129722662989) (lf 3440993)) (node (lf 6375596059) (lf 14027432133) (lf 17114783959) (lf 688135)) (node (lf 11068532865974057410602) (lf 6376104027) (lf 3522821) (lf 123157516910646)) (node (lf 34638576050203) (lf 15772475619) (lf 3440955) (lf 17047347326))) (node (node (lf 1433745) (lf 98531217785703672605851654) (lf 69826438324327) (lf 3178857)) (node (lf 53328528777241) (lf 62127843418185) (lf 2056315) (lf 1695768)) (node (lf 11745452199) (lf 53332555767837) (lf 3490065) (lf 136351925076026)) (node (lf 69823350956091) (lf 13208337187768711561254) (lf 3227975) (lf 131956428636256))) (node (node (lf 10805715081) (lf 128107668906183) (lf 62129722499121) (lf 3457393)) (node (lf 10699552943005631823907) (lf 132506252353681) (lf 2048236) (lf 1695772)) (node (lf 12953460911) (lf 105784551419033653416149022) (lf 3391773) (lf 14362001475)) (node (lf 140200686117051) (lf 66527500755017) (lf 3178833) (lf 140200686117051)))) (node (node (node (lf 1170973287317045253) (lf 35737953509409) (lf 7449960491) (lf 3178845)) (node (lf 32437673631771) (lf 1925339) (lf 811059) (lf 3408255)) (node (lf 58827026571307) (lf 122060287959238) (lf 3187075) (lf 15435874348)) (node (lf 11437233557518980268054) (lf 123709890961569) (lf 3457327) (lf 14362992726))) (node (node (lf 42334217805837) (lf 46734412161093) (lf 13429734148749316948012) (lf 3375461)) (node (lf 86441664369572614550798358) (lf 15906480325) (lf 16577650871) (lf 15435874311)) (node (lf 11068532865974057410572) (lf 6376087635) (lf 3211529) (lf 136351656640566)) (node (lf 94905178124558541550600218) (lf 13134568226422340206660) (lf 3277119) (lf 15435874388))) (node (node (lf 113261375897744) (lf 126457663258823) (lf 110621361578709332567638062) (lf 3457387)) (node (lf 53328528744465) (lf 53331750363153) (lf 8255266875) (lf 819224)) (node (lf 16040452263) (lf 12839352759550854397980) (lf 3277079) (lf 12885549120)) (node (lf 69823350956079) (lf 131407143297191) (lf 3375433) (lf 16107044964))) (node (node (lf 14027202705) (lf 8560226109437932765320) (lf 13577312605488510795824) (lf 3359091)) (node (lf 56628540203047) (lf 6107619411) (lf 2089087) (lf 819228)) (node (lf 16174817457) (lf 140202833862871) (lf 3522847) (lf 16107044931)) (node (lf 140200686117039) (lf 66528037642313) (lf 3277139) (lf 140200686117039)))) (node (node (node (lf 581639) (lf 11806208975238779502624) (lf 15906726059) (lf 3211615)) (node (lf 51131384569883) (lf 6241787981) (lf 2023651) (lf 3539327)) (node (lf 10994736881380318601250) (lf 123709622509769) (lf 3252619) (lf 102266795671606)) (node (lf 135252682399910) (lf 1013431976714698912) (lf 3359031) (lf 1695844))) (node (node (lf 253969) (lf 55530236715013) (lf 131957302051020) (lf 3506533)) (node (lf 1318945) (lf 778319) (lf 25233924152) (lf 229400)) (node (lf 7449485359) (lf 14967087323) (lf 3195149) (lf 12482895930)) (node (lf 35738222026797) (lf 1892455) (lf 3440961) (lf 123159664394326))) (node (node (lf 5435957261) (lf 40136939708425) (lf 132507192058031) (lf 3211631)) (node (lf 123708011454609) (lf 101553901283135817486237712) (lf 2056411) (lf 17046683672)) (node (lf 62125695688749) (lf 1826911) (lf 3424537) (lf 123158187999296)) (node (lf 69823216705583) (lf 9076843046387410583718) (lf 3490121) (lf 136354877866086))) (node (node (lf 47832447000599) (lf 647245) (lf 132507192107217) (lf 3375481)) (node (lf 15503581351) (lf 186922681647172) (lf 1720444884832075870) (lf 17046683676)) (node (lf 3959873587) (lf 140202699579551) (lf 3227943) (lf 13893173320)) (node (lf 140200551866527) (lf 16175145191) (lf 3424597) (lf 140200551866527))))) (node (node (node (node (lf 286725) (lf 9371806279240076607646) (lf 16712081641) (lf 3408215)) (node (lf 31337759301641) (lf 876635) (lf 1085498367919390896) (lf 3506553)) (node (lf 1908903) (lf 47834326425623) (lf 140203773386943) (lf 13422362668)) (node (lf 34638441930775) (lf 12986944728738600452128) (lf 3260715) (lf 126457259802696))) (node (node (lf 40133852274697) (lf 106115624206496) (lf 62129722712165) (lf 3342687)) (node (lf 1302559) (lf 7315628109) (lf 16712130775) (lf 12482723847)) (node (lf 59927477755949) (lf 136354476007638) (lf 3449251) (lf 13893025846)) (node (lf 66524279136281) (lf 6778806307) (lf 3522871) (lf 16643981391))) (node (node (lf 647215) (lf 1630279) (lf 69826572574823) (lf 3457383)) (node (lf 53330676293663) (lf 1958095) (lf 16712122584) (lf 548888)) (node (lf 91277957943850287122169894) (lf 53332555816989) (lf 3293455) (lf 12483067962)) (node (lf 1423171021246398492) (lf 61029808136231) (lf 3178821) (lf 139652339056726))) (node (node (lf 5436088337) (lf 12101532530700077006856) (lf 1974385) (lf 3375473)) (node (lf 2886000675) (lf 132506252353737) (lf 16846250171) (lf 548892)) (node (lf 62126769446929) (lf 69825498701855) (lf 3277083) (lf 139650862661696)) (node (lf 106115691405495) (lf 57731273498697) (lf 3293515) (lf 106115691405495)))) (node (node (node (lf 872488965) (lf 35738356228145) (lf 7449976939) (lf 3539287)) (node (lf 1261038683667218440) (lf 1925325) (lf 1007699) (lf 3416479)) (node (lf 127555161342088) (lf 1540278906820018198) (lf 1148555359906676926) (lf 14362001452)) (node (lf 34638307581975) (lf 123710025212121) (lf 3440941) (lf 688207))) (node (node (lf 13422952585) (lf 680003) (lf 62129722662957) (lf 3490145)) (node (lf 4228112407) (lf 14832771277) (lf 17114783927) (lf 14362001415)) (node (lf 11068532859376786292748) (lf 6241869907) (lf 3547567) (lf 12214632502)) (node (lf 67623924883483) (lf 15705358563) (lf 3522875) (lf 14362001492))) (node (node (lf 1433759) (lf 98531217821735768159698950) (lf 69826438324271) (lf 3359083)) (node (lf 53328528777233) (lf 62128917192781) (lf 8523833451) (lf 688152)) (node (lf 12819226795) (lf 53332555702301) (lf 3162391) (lf 139650460008506)) (node (lf 35738356211759) (lf 13208364209916567142438) (lf 3260743) (lf 136354475212896))) (node (node (lf 14026940553) (lf 119311039013001) (lf 13577312605488510992464) (lf 3482023)) (node (lf 1368103) (lf 8265082710607389065360) (lf 2048220) (lf 688156)) (node (lf 16174686383) (lf 105785658228184424664121374) (lf 3440925) (lf 15033172035)) (node (lf 106115691372719) (lf 66528037642341) (lf 3211601) (lf 106115691372719)))) (node (node (node (lf 73735) (lf 96716463925156082222497824) (lf 109412288176133265261609002) (lf 3195229)) (node (lf 50031738724379) (lf 128657491869900) (lf 679987) (lf 3441023)) (node (lf 32438613270563) (lf 135254830153943) (lf 3195139) (lf 16107044908)) (node (lf 11437260579666835849238) (lf 123709622460577) (lf 3178801) (lf 15033172047))) (node (node (lf 9887797112474236461060) (lf 55530505183301) (lf 13429720636300764741676) (lf 3391845)) (node (lf 12819112095) (lf 15906611405) (lf 2039929) (lf 16107044871)) (node (lf 1433647) (lf 8255168603) (lf 3227913) (lf 139650191573046)) (node (lf 137451705688234) (lf 1603338648727339076) (lf 3350935) (lf 16107044948))) (node (node (lf 1187857) (lf 126458200178887) (lf 132507192090855) (lf 3539307)) (node (lf 53330676293657) (lf 62127843385361) (lf 8255135803) (lf 15435874328)) (node (lf 16040583343) (lf 15101305051) (lf 3326231) (lf 13893107776)) (node (lf 69823350956063) (lf 9076870068535266394310) (lf 3408201) (lf 16643981412))) (node (node (lf 7674638256168252833928) (lf 8560262138234951729288) (lf 13577312605488242360368) (lf 3391859)) (node (lf 10846928735012479320070) (lf 12470404365078758056002) (lf 69827243663455) (lf 15435874332)) (node (lf 16174686353) (lf 123710025162911) (lf 3359011) (lf 16643981379)) (node (lf 140200686117023) (lf 13282196226605860028488) (lf 3293523) (lf 140200686117023)))) (node (node (node (lf 1122313) (lf 11806208975238511067168) (lf 16040943843) (lf 3244383)) (node (lf 51131384602653) (lf 7315529805) (lf 2056419) (lf 196615)) (node (lf 15704899755) (lf 136904298930391) (lf 3285391) (lf 105565330604086)) (node (lf 16510337207) (lf 1013430876934635680) (lf 3408183) (lf 15435874383))) (node (node (lf 385041) (lf 55531042086981) (lf 1957999) (lf 3539301)) (node (lf 18144022470681) (lf 909391) (lf 206716307046456) (lf 360472)) (node (lf 7449468971) (lf 16846135515) (lf 3162383) (lf 13893058618)) (node (lf 35738222026781) (lf 57731273482311) (lf 3473729) (lf 14362116182))) (node (node (lf 2214731785) (lf 57729796874311) (lf 140203907735727) (lf 3244399)) (node (lf 105563922088080) (lf 123709085556937) (lf 2056379) (lf 360476)) (node (lf 62126769446959) (lf 53332690034775) (lf 3490073) (lf 12885721152)) (node (lf 69823216705567) (lf 9076870068535266164902) (lf 3162443) (lf 139653412798566))) (node (node (lf 47832447049751) (lf 745549) (lf 132507057856689) (lf 3408249)) (node (lf 15503646887) (lf 1531274456545771588) (lf 1720444884832075838) (lf 12214255660)) (node (lf 3691405347) (lf 9371954918371161129118) (lf 3260711) (lf 13422461000)) (node (lf 140200551833775) (lf 136904835915977) (lf 3473749) (lf 140200551833775))))) (node (node (node (node (lf 548869) (lf 1581121) (lf 16175145161) (lf 3424599)) (node (lf 31338296188937) (lf 12175328519692063703106) (lf 1085498367650955440) (lf 3539321)) (node (lf 11879637129) (lf 52232641372183) (lf 1148555360443678942) (lf 647212)) (node (lf 31339772698647) (lf 1585320401457348640) (lf 3309867) (lf 131954818023496))) (node (node (lf 9739988966106397196292) (lf 12953452704) (lf 62129722712109) (lf 3375457)) (node (lf 2214846487) (lf 6241755149) (lf 16712130743) (lf 12885426183)) (node (lf 59926672416781) (lf 136354006221000) (lf 3482023) (lf 12214501430)) (node (lf 66524816023577) (lf 7181492323) (lf 3359035) (lf 16644694136))) (node (node (lf 9961593105864873607174) (lf 56630687899719) (lf 62129856897071) (lf 3506535)) (node (lf 18143888220177) (lf 1712209) (lf 136905708339416) (lf 13422362648)) (node (lf 12819243183) (lf 51133398294557) (lf 3326223) (lf 126456320278586)) (node (lf 1564735) (lf 13208364209916567371846) (lf 3195205) (lf 15033204832))) (node (node (lf 5436219409) (lf 119311039013063) (lf 62129856946257) (lf 3408241)) (node (lf 3422871587) (lf 123709085524113) (lf 16846119099) (lf 13422362652)) (node (lf 11215908654132681342992) (lf 69825364451415) (lf 3326235) (lf 13422362691)) (node (lf 106115691405487) (lf 66528037642343) (lf 3342667) (lf 106115691405487)))) (node (node (node (lf 4630585349) (lf 35738356162593) (lf 7315742763) (lf 3359067)) (node (lf 10330428900450345598984) (lf 1794255) (lf 1007667) (lf 3359103)) (node (lf 1400875) (lf 1540282755446259734) (lf 1148553160883421374) (lf 15033172012)) (node (lf 11437260579666835947558) (lf 123710025212113) (lf 3457325) (lf 1695828))) (node (node (lf 24740957921293) (lf 811075) (lf 62129722466349) (lf 3514795)) (node (lf 6375596055) (lf 15906513101) (lf 16577781975) (lf 15033171975)) (node (lf 90673421238059478307651596) (lf 8255152219) (lf 3383707) (lf 126456051843126)) (node (lf 94905178124558541550665770) (lf 13134568226422340206660) (lf 3195197) (lf 15033172052))) (node (node (lf 1695903) (lf 127008023060679) (lf 69826438291503) (lf 3391851)) (node (lf 53330676293661) (lf 53331750395921) (lf 8523833435) (lf 14362001432)) (node (lf 16040452267) (lf 51132995575837) (lf 3211543) (lf 12885450816)) (node (lf 35738356211743) (lf 13208364209366475784230) (lf 3293511) (lf 139653010145376))) (node (node (lf 11879587985) (lf 8560262142083443769540) (lf 13577312605488510992432) (lf 3506545)) (node (lf 56628003266595) (lf 5839167571) (lf 16779149532) (lf 14362001436)) (node (lf 132504104607919) (lf 105785658223678075989245982) (lf 3473693) (lf 819267)) (node (lf 106115691372703) (lf 62129454227529) (lf 3342673) (lf 106115691372703)))) (node (node (node (lf 188423) (lf 11806208975238779568176) (lf 16040960235) (lf 3277149)) (node (lf 1270064574955225115) (lf 1679437) (lf 1666398938913718322) (lf 3473791)) (node (lf 58827831877675) (lf 135254427492550) (lf 3219847) (lf 16643981356)) (node (lf 11437260579116744491030) (lf 1013431976714764496) (lf 3309873) (lf 15034081376))) (node (node (lf 9887797121270329483268) (lf 55531042054213) (lf 16175177963) (lf 3424613)) (node (lf 14966595743) (lf 663631) (lf 25233924200) (lf 16643981319)) (node (lf 3288719399) (lf 6376087579) (lf 3326217) (lf 105565599039546)) (node (lf 16778772667) (lf 1603340847750594628) (lf 3375425) (lf 16643981396))) (node (node (lf 1140957193) (lf 1646665) (lf 140203907735787) (lf 3178861)) (node (lf 53330676293649) (lf 62128917192721) (lf 2089211) (lf 16107044888)) (node (lf 1450033) (lf 15101305037) (lf 3375385) (lf 12885590080)) (node (lf 34638576148511) (lf 9076870068535266394278) (lf 3424585) (lf 17046683748))) (node (node (lf 30238650343447) (lf 8560262142083443769480) (lf 13577312604388730732592) (lf 3424627)) (node (lf 10847144907794593103878) (lf 1531274456545771588) (lf 69827243663423) (lf 16107044892)) (node (lf 132504104607889) (lf 140202833862815) (lf 3457315) (lf 17046683715)) (node (lf 140200551866551) (lf 136905372803303) (lf 3375445) (lf 140200551866551)))) (node (node (node (lf 13745036271621) (lf 11806208974138999439392) (lf 16040943787) (lf 3277151)) (node (lf 10478020867438799962124) (lf 5436448781) (lf 16779231458) (lf 229383)) (node (lf 26941055131661) (lf 136903762043081) (lf 3326211) (lf 12214362166)) (node (lf 16510279846) (lf 1859683) (lf 3424567) (lf 15436734566))) (node (node (lf 647185) (lf 55531042021381) (lf 62129856929895) (lf 3359079)) (node (lf 53328528793629) (lf 1712335) (lf 206716307046456) (lf 12214255640)) (node (lf 4228243495) (lf 137453853442267) (lf 3211535) (lf 12482936890)) (node (lf 33539064438813) (lf 61029942616135) (lf 3506497) (lf 126458199326806))) (node (node (lf 3288473609) (lf 44535120437257) (lf 8855513644349823500462) (lf 3285391)) (node (lf 123156108132496) (lf 132505178579145) (lf 17114816747) (lf 12214255644)) (node (lf 35737416605713) (lf 69825498701915) (lf 3522841) (lf 126456722931776)) (node (lf 69823216672815) (lf 1908841) (lf 3195211) (lf 136355548954736))) (node (node (lf 10256632915856673923078) (lf 876621) (lf 132507057660081) (lf 3424633)) (node (lf 126456052433063) (lf 186923151433796) (lf 1720444884831944766) (lf 12482723884)) (node (lf 3959840803) (lf 1843297) (lf 3309863) (lf 117661166649416)) (node (lf 140200551833759) (lf 16712016103) (lf 3490133) (lf 140200551833759))))) (node (node (node (node (lf 286727) (lf 35738356260913) (lf 16712016073) (lf 3473751)) (node (lf 1261025489527685128) (lf 1695949) (lf 1085497268139327664) (lf 3187075)) (node (lf 1450121) (lf 1540282755446358086) (lf 1148555360443678910) (lf 1695788)) (node (lf 34638307680279) (lf 1585320401457250336) (lf 3375405) (lf 136352864600136))) (node (node (lf 9740205138888510980100) (lf 565315) (lf 59930565189677) (lf 3408225)) (node (lf 2080595991) (lf 100344827939109294114897932) (lf 17114783975) (lf 13422362631)) (node (lf 11068316686594672508940) (lf 136354476007624) (lf 3514795) (lf 117659958689846)) (node (lf 1531963) (lf 6913024035) (lf 3391803) (lf 17046683727))) (node (node (lf 1302673) (lf 98530627489893313900199942) (lf 69826572574767) (lf 3539303)) (node (lf 35736342732825) (lf 53331750395977) (lf 16712007896) (lf 647192)) (node (lf 16040468655) (lf 53332555767885) (lf 3440913) (lf 131953878499386)) (node (lf 35738356244535) (lf 13208364209916567371814) (lf 3211591) (lf 126458870415456))) (node (node (lf 82209907429036952849055752) (lf 114912455614601) (lf 62129856716849) (lf 3441009)) (node (lf 3422904355) (lf 132505178546321) (lf 16779149532) (lf 647196)) (node (lf 11216124826914795126800) (lf 69825364418591) (lf 3375389) (lf 688195)) (node (lf 106115691405471) (lf 62129454243913) (lf 3440973) (lf 106115691405471)))) (node (node (node (lf 4630618117) (lf 35738221944865) (lf 7449960547) (lf 3539291)) (node (lf 1261038684137005064) (lf 1925327) (lf 811091) (lf 3383707)) (node (lf 32438747504683) (lf 1108007568621101254) (lf 9408965512754617893054) (lf 819244)) (node (lf 11437260579666835947542) (lf 123710025212065) (lf 3522861) (lf 14362001487))) (node (node (lf 24740957888517) (lf 1613893) (lf 59930162339885) (lf 3539297)) (node (lf 6375858207) (lf 14832738501) (lf 16577781943) (lf 819207)) (node (lf 11068532865973856059404) (lf 6241869851) (lf 3178761) (lf 131953610063926)) (node (lf 94905178124558541550665754) (lf 1603340847951945826) (lf 3326269) (lf 819284))) (node (node (lf 1695919) (lf 117661570236615) (lf 110620845065368920025317422) (lf 3441003)) (node (lf 35736342700049) (lf 62128917192777) (lf 8523833403) (lf 15033171992)) (node (lf 12819226791) (lf 12839366271999406604316) (lf 3227927) (lf 109964048269376)) (node (lf 69823350956087) (lf 131407143526567) (lf 3342663) (lf 15435874404))) (node (node (lf 14027071633) (lf 7969930299079227113608) (lf 111225344864161882050265136) (lf 3539313)) (node (lf 56628540137507) (lf 6107603027) (lf 1933532) (lf 15033171996)) (node (lf 12953460881) (lf 140202833862875) (lf 3522845) (lf 15435874371)) (node (lf 140200686117047) (lf 66527500738633) (lf 3195219) (lf 140200686117047)))) (node (node (node (lf 319495) (lf 11806208975238779568160) (lf 15906726115) (lf 3162463)) (node (lf 1270064576834289691) (lf 5436448837) (lf 2056439) (lf 3506559)) (node (lf 10994520702001000833058) (lf 135254830145734) (lf 3227907) (lf 17046683692)) (node (lf 12752183462) (lf 1013431976714764448) (lf 3326257) (lf 819279))) (node (node (lf 1671309) (lf 46734143692805) (lf 16175177933) (lf 3457381)) (node (lf 14966841503) (lf 647239) (lf 206716307046456) (lf 17046683655)) (node (lf 4228259887) (lf 104576584825608357357961242) (lf 3178765) (lf 109963645616186)) (node (lf 16778748074) (lf 1603340847951945796) (lf 3408193) (lf 17046683732))) (node (node (lf 2214731789) (lf 44535120453701) (lf 140203907735783) (lf 3309933)) (node (lf 123708011454623) (lf 101553310987325458780586000) (lf 2056427) (lf 16643981336)) (node (lf 35737416622125) (lf 123160135155916) (lf 3408153) (lf 117660629778496)) (node (lf 69823216705591) (lf 8781695141208057757862) (lf 3457353) (lf 131956831289446))) (node (node (lf 47830836387863) (lf 8560262142083443753096) (lf 132507192107241) (lf 3252619)) (node (lf 12282355879) (lf 186923151433810) (lf 69826438225983) (lf 16643981340)) (node (lf 1080969475564880016) (lf 140202699612375) (lf 3211559) (lf 13422420040)) (node (lf 140200551866543) (lf 132506789404873) (lf 3391829) (lf 140200551866543)))) (node (node (node (lf 40133315338245) (lf 12953567408) (lf 15772442795) (lf 3293535)) (node (lf 10478164998020239958042) (lf 6241755205) (lf 17114800375) (lf 360455)) (node (lf 59926672416811) (lf 136904298930377) (lf 3350935) (lf 109963377180726)) (node (lf 35737953558553) (lf 6913040483) (lf 3473719) (lf 16107044943))) (node (node (lf 385055) (lf 97926681079912863791333380) (lf 69826572574827) (lf 3408231)) (node (lf 35736342749209) (lf 1695943) (lf 136905708339416) (lf 12482723864)) (node (lf 7449468967) (lf 1810525) (lf 3244303) (lf 117660227125306)) (node (lf 35738221912093) (lf 61029942616103) (lf 3522881) (lf 131955757547606))) (node (node (lf 5435957257) (lf 12101532530700077023300) (lf 9372026984762365821102) (lf 3309935)) (node (lf 123158188531870) (lf 114912724066449) (lf 17114816731) (lf 12482723868)) (node (lf 62126769446957) (lf 53332690034719) (lf 3195163) (lf 131954281152576)) (node (lf 69823216672799) (lf 62129454243941) (lf 3244363) (lf 139654083887216))) (node (node (lf 10256777031044749778950) (lf 745551) (lf 1085498367919587536) (lf 3449251)) (node (lf 1450151) (lf 1761367) (lf 1720444884026638398) (lf 12885426220)) (node (lf 1499191) (lf 53332690051153) (lf 3326247) (lf 123158724870216)) (node (lf 7084410014100092207262) (lf 15638257865) (lf 3539285) (lf 7084410014100092207262))))))
set_option maxRecDepth 524288 in
private def p2229633 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174029803b0072002c00d80030002226c0d0807d0d7a153428a855f0b0205dc17186bb01b60cfc050886b0ad221bc29080970b6e06a410c40db872a0e6c05a80da82ef081436a88af032e042c0a28176915f1b2407d80f70da601441f288af0db2110c23986670a4619f425a48af895607f40cd489b803a0014456889b0dad0abe15882af09cd226e44d86ba915b007400f86c500be016c00688ab8d96131c18f887f0d9d22a626a84e6914f115c28348a5873e228e1d988a1914218ca2e5c65d0b952286290867b0969227e12684ad06292276340880d1125226e0df805d00b6225e10e88578b7218f6291867d0971062e0c5821c84fb20941d94005800a017c02e805b003e0074029800d0016006c13e46358336146624b81b484fb1b04362827d0dae079c1ee840507fe1b5436986d1073e224c318852d0c7a0f1c22186d90d760fce36986d50a320fcc0de810d0d7e13540db41e78d761b2c364889700a21b4442b81710daa21fc1f5842b0d9e0edc06b86350442148c0f3858b0d7e06f4098485790fe1b3c06b822484fb1b2c35d86c5080e1b0444b885704f9226611280b3043d215e26084a1094a03f213ec6c5080e1b043688857021a131c18f84c10d9e125c1a4827d036e06f435f489782d2042c44ac14f043d224e1cf83e1076522460f38050911f18dc33585fa911303dc444488d865e0e0a445c14501660142444c1eb032d15be295856e8ff71fec319488782d20142442c66511071a2c3194303860621da440c07f09710aa60f481b484e709d413982a9048121fe43b83490c9121f61c485230c5121b617682f890d7049c050858d0cd615b22dfc3eb0b7d20ce40b821a8b7f086c0c5c5bf106612da002c01b0016003400e801f00b601740758039007621ac0c58185000a21b435d487b87ba0ffc1d9839f0da521e612683d890ef0d2417e48758a9a1a242af486d90da06fc10981270b6e1626345858890db1b1436086d110ae101420386d507e61b5a42bc10b02e21b54365842b0256162c29186350bf20ed4417c48f05f10fce21583eb076e0fcc095464987120cbe42b85f6860701fc25d4301905e18ca13dc6ff02e21c4a090c6330a4204820d5c56b0141048633d84ba81331a242c04005800a007435d407f900e19ea002c039007600740018001060201fc13d8005013204840c485150aee03d40d586ca85f718cc290866508e906ae00e800d05f617ec29286370da20e7c1da41898076000c2c0886f10d9001601c803b003a21ac0c58189030a0004180807f04f6017402d803d001600140018303042616d42db852d0a4219c42b48589014204c4197840d10da0a1428a85e10aee146c07a8563012e06ac368839f0b061b2a2c3c3e1096d160e17684948af70c7c263454b87ca12da181c0eb00760074000827b00ba016c00f800d0016006c001827d065e21b428a857701ea1b441818519873e10ac1ef813107620fce2c583bf8cfe18d213ec0a10ada14942c681310da210ac181427b80ba016c00e803b0072002c001827b04fa0efc0de80970232158c32e8582877f0efc098858d0a4a15b4050834d0d950c0e36286c10daa101418143c1814215ac29185f905f90c0601c803b000600042a5854d0a9e154428885150a32146c2af85810bde196c2bd85cb01ea21bc04b886d035604540de801d00ba016c0058301014215b4292858d02620efe21786d085f70bb417d430382e2042a180c0390076007443581850312062c02f805d003e00f4006800b000a0a8c1a681310b0e16242c5852d0a42148c31e86710d1a199433d8635060621d424782f3076a0c0427e83bf07820f121dfc3bf0972192423883f290eb1254439c39f0da121c60b88484878311d42284303807200ec00e886b0312007c01e800500020f041238303092921be1418093023121b62ee855f007a00e40028097022a0a12435c003000201f407985510cba15ea434c4a50985219e27c8865909e1892431c1d709f916662cc868f0aa9218602282850a7a217e34485dc90bb1354274485b870a21662de862b8c5a18aa42bc68b0c4d2156427866290a7136c0da46418cfe19022d1c52b0b4521461a480cd0709213e347868c909b190433f86929097136c24e48498cfe19f2423c8230cf121161b0838490870d6427c459d8cfe1672420c0fb03320f641ed83a902a6117a41fc6930c0b19fc302483d884213a241dc68b0aad20e63388494906f0114013853b0d0e14ba2a2c5cf0a3f011428f8544906b035c06c8050906714ac3424831893e20722fec49f0981149e29385fc905f1a2c2db482d903e19e2415c39f034220a625b88278cf6148431983ae904b18c4411c68f0c7920862da881f8d1e166240ec4030981206e25d8819842e205e33e88158cfe16e2409c0a1013e00bc04888118012011428986890a79203e00485178a32145a406c66b0c6d202e2ff8213101314ac2df48078d1617da402c35306aa0a4a401c39f075d01ae035880181fa042a3ffc2e902e612123fec2850bca1476004851f0a391fee345867a8ff301140b385938a761a1c2c947f787f203ec08547f58e6e1d0c39e823505e91fce03c830a8fe303c422283c68fdf0c24249818e8fdb0b2c1a583888fd71cb41f2872e8fd306940d086bc8fcf1f943e783e50fa11f961f583e10fad1f8e398819f0dad) (q (ReplayFast.packedGroup 6 0x19760248047040516c62d880448a8319742a0491f867606d248ec7410e960d8439f491b87ee115c242491985da0bda48bc91103312456242848705661054149491386720c3a421c43b108524460f681eb00a1221e0b78886921f07ec0fe80508a1b180433c450b8a1a125c285490d85860af4242490b85da0c2a484c173120f00a4085435b85e20d6c183490587d612d233ec67d0cfe199a299c6770a65240e18386010ba1240624b843709cd23fe034802a91fb100c26345e58bca0a1247dc83b05ed23e620384be90fb21f433e48f785da08d417c888f075923d61d283a70ff920860cf81c702f2084c41088e491e710042bd48f189160bda477c075102123b6075819c8ce308d433848e98636130a473c4971039239603c818e91c309141e4459382ca164c02248d181920e222acc67f0ab1157626a82df0f6d14ae295855c9037057c0d2818a8a7b14f40224633848a14961cf83c48a4701142f486870a750b7e26a85250f120b7c47287e087ab202410c42df89aa1f5416f83d48a4319e425c42df89aa0b7c468876287ab135416f876309b61d2c1ea83dd07c20fac3ed87df0a42148a2b4c0fb0339148e26a82df0ec6136c3a5871703721ea42af85250f120b7421b84b90cfa148c2dc821502aa121a290c49711c10f5626a82df0ec61ea42af84db0e96125c1ea87df086e1c5c0dc84bb0cf6148431988050ad21b643e6880301a6206c3ed88e1838a071c39988b381f6066231bc0cd031515a626a82df0ec6136c3a583d50fbe1c5c0dc87a90abe10dc36c88050f9a12f433d85210ad21be40638349112e049405043d589aa12f433d867d0a42148c31985b90cce18dc26a82df0ec614943c484db0e96200c3ed83ff0e2e126c24b81b902be085423681c7087622cc39942df89aa14943c486d90faa1c5c16f873311ca1f840d183d507ba10141ff84bb0fbe23a43ed43d589aa136c16f87d50e2e14943c488e50fc21b6439981a311d61ea426b849b092e239c0b881690fbe117c1f5842b07aa12ec47087da91cf135426d82df0faa14943c488e50fc21b6439981a311d61ea42af88df0936125c0858225043e006c01480b90166080c04780dd02a6155c40283d5090a148421087db0fce239a475c0ff044a087c059814f0405239620388d885bf135438b87d50a4a1e243d4855f09ae125c444819d033603ec08180ff03da1f6c230805105be236447287e091d319ec215852111cf18cc40148e587c212143ef842b11c712d4470c7fb1005237e15682ab09dd237617684bb11b701fc17b452589aa14943ea45f790b20e22292c4d5092e14941f783ed0fc220743ef452589aa17dc3f0852511b3125c26048d7859e0e2246ac1bb11a517de11a84b50cf614842fb48d1834a1b62292c2350a4a23422efc5df0509234e063821691a313543f083dd092e040c2fb85210db2067433d8733034612ea2fbc5f70c6620ba41dc83b0bed231e19f84ee8ce30e7c1d6463788561c5a292c3dd046a135424b84c30ce213bc19f88c30bf6149431b83b3073e0ff43ed4671846a10841db86370a4a17ec17e88c70f9a0d2437c4583873e0bb417c85830bea1a3c33848cf846a0fb41db48cd81a60222465c349118523261cf842b075d20be41783b2918f0c7c18d87890f86231611a886c918708d417e48c182be087245fc3e9097517860b884868a370a1428d85e0917b03ac1e448bb897a02242adc6830c5a156a40ac8150ab1201627784e909ae2012300c68f0c0122e60f181b48b63150432e85b0916f02d40368050916b115421a847e82d705ac02848b381f60f52453c4d5114d05d6202848682db05d40b68050916310d42ed48af85ce01422edc4370525051e036814700a1144628885db050922b6221836109fd22ae0b1852d85aa11d2070c4ef09d610d421b852c81bf037c02380e090f7017402d821a881f102c20783ac8bf30bb4184458d84c2017c12f4581873e0f1a1f9c4cf0359079e24684fc807705440a3810a803f19fc2fc401d83ae063a000c01d0036002c0068053003e016c02e805f000200ec36b86c10d8a1ae435d86d103ce21ec1ee840507fe18cc1f986d50da6148436c842b0cca15b6221846a8a2b12c40cd407d849a0c5a01dc8ab0d89000600e800103521ae2002c5dd0509000602d801d00160014000809d0d7100062b685250b1a15a429085b7003a002c02d805d003e1b14006805f11561b5c01d80390006000410e82190342071403e86bd0a9a066c28a84ab0b021b640e481190d7522ae20388ab0d71226e255819a9123068444b41f983ee07e4028487f86e212a4284486f83ca2242435c36109f91a36252819a881b07d40cd4119824e04c42068118800b007400286b8855f0abc120455f89ae14b626c8292873707c40f98050831305ac08541778d1615a2002c01f003a0034362800507ba0ffc20386d30da2229436b409788420cfc2734005803a22b436b86cb012e003400f86c500b6017c002887f0d9e0c6436682ed05f217e4291858b0ad617dc290867b0bea14b4346805d00a600e4005801b000205dc17186bb037e04c409380a108420a8c19f847f031210ec28a84e70a9a132426a807d0db2073c27d4177897206840bb86bc812f00740028097035306fc35d4097803a003402d805f000a22b436b86cb10fe1b3c00f86c5040a) (ReplayFast.packedGroup 6 0xd2416780cd0cd9267e321899e925f0c244978088897f0c7c25f49d381920222336c3890cda11d230bc3590c2d27460618216939f086423a85bb8be216ea0a4c149023526f647289bd0b6105ae0b9816a88cb08d41cf824511ee21b42fa85fb1046175c1e2846504bd273603c80889397091c2e485de8c931924461427785c609da4e4c48d09f5271e0bd8008938b156431449c386c213e24e0c4a3063612fa4dfc3ad091e0bd24dec5f30b41219e433838093771f1c47487bc9373175c2fd49b7812202ec04f40ad877e0eda052c0a5015a0e124dac17d0746179a0eac17900ea07524d9c45509ba14124d8c5df0746203a4d7c69d0dc621824b3c0051316259c430465783ae13ea142c2850cad112e22584fa935b10fc27d49ab8456089c17a49a9856a0aec23549a7811625cc43049a58e0a1a7c380886093471e5c3b686af10c1268640b8214933f031c40d407d895a01f24cec43d07892576112895d044107560ea818e92cb255c4b284290009266e25581ef03312666255899783de066a291c46d08ea04fc29182d6932b034c10b49938f1a0a4a4c8c669086e1d7a4c7c7a10525176e3e887990bb5263617183989317077c0ee853c8abf1b242af498981960e22343c4750d0e0b5429e434f92f20d3a4c3c13909f526161a0838493070054009808c93030d7c1c2497f856a0aec239429985320a5c17e497d856a0ae41c3497b85960d1c1c0497985ee0a7c17c434f8a3618541a7461192de14ec2a086110c3a0da4176886d05ee0a7c1a74977860a0f1204dc09b05ed0cde1778093068a25bc19b497592de0da24b9c22b044e0be24b8c0bf015a02224b7c2ef06520bda4b6c2bb057213e24b5c22b045a15824a9c4cf06c6254a343c47508da0b2c3434969899e07644b3c44709f525964ab83b7047600124b1c4a311d124c603c83611261258621485de92bf07241ec495d83da05b2344c0c906920b3c344495b888613e24acc38708ce13fa4abc42307420eba4aac2ef06820bda4a9c1db09f903863d280e092a32154236412d821a04b24a7c1c911a9250e3e389430f7925361a282f69297251c37d49498e3e251e25284c0928b1d6418d875692870bb44084941893e1294399408b802a004c045493f83a2074c294493d85b214442f445d39106174a49dc63b076524e620a845c926f034c06386ee926b1c8c1494933900e2042498c2ed119a0c24497c6010aa92106442846c8d131a24239466d8c5619b2408c34905ed117e267886a87b3133c33f43d387a60f640a8845e8d1f13e441f83068d170d041a385e4858f0b4416386728d1319b431583888d0f10fc002467f888613ea33bc5290b92092233ac39f079119ce1ae836310c103a608983a701d119ae38385db0e2519a63a982928ca710ac4674651859621821fac3f50981193e08788108c9b08dc17e45458b4217cc185424b856e1514125464b82be11d2321c6210db606e436f462d8942128c3de4621837606fc37e453f805a0b4429f461f8a3e188a30bc311062612b4128461389ca06d2154c4e10551183e1d085608a930d741b085e50a36152428e83a30ac10f5e1eb849907b516ce257884084a70afc129424f857e093a128c2bf04a1092e15b824a84930adc1244247856e091a125c229049509261148248848f08a412345af8b6616ba2cbc5b30b2d15fe2d9857e8acb16cc2b245538b66154a29ac5b30a690bce31082f2850b188414240458c420112306c6210c3d173631085cc8af319dc2bc454f8cee153a2e4c6770b91151e3448546800b1a2400240098d120022304c6890c25171634485c48b5b1a242d645398d1214e229dc6870a75170634386168163170405840118b8200422c7c5c10b1d125633f84948bab19fc2ea45e78d16179a2b9c68b0ae5169e34585a68a7f18b429f45f38c5a18222ecc62d0bb115d63358574828719ac0a145438cd6150a2f8c66b0cd117be33586428baf19ac2eb45e38d1e178a19bc68f066d03a634780e8892b19d424a45e78ce61252209c64f0825178e32584128b23194c20945758ca2104a2b9c64d08250cde30683368ae3183c19b42f38be60bca2a4c5f105e5151e2f782f2854f179c15342858bc60a120a1c591028503a62b980e88a8715d407440b18ae202c2033c54700cd14fe2a48066808b150c022453b8a760112294c53f008900462948010902706f44094915921a2452477c01511dd177615d85dc91eb08b447a4837802620da484c4051211200e1f08802803b05e400e40f3802e03ca07ac01701e90bce11582f288a30aec22842d9856a0b6211fc227047d113e15d844e86db0ae41b6436985720da21b5c2b906d5009e0098026804b004c012424b8032092a124c0190491091e00c824685af0ad416b4081802a02020a3c2c3028d22de16088b685d70af4175445d858611721bdc2c106f5117e161845e88c30b0c230458188861602496c4ad049a0f4a2d8c2ed00f20c222a0c541008907862d881e090bf0da4289c28510be1862004c5130011222e340880d076d16ae2e085aa8b4b1a3c2d2406d80da222a41cc37105c60c641ca45618d1e20e228bc0950012145c2b045dd850a113c2ee86890cb124ae427867886770cec19c850885570aac159848292530f9425a492789c610640d9492587de12ea491c36706ca2182490c43b0901))) (q (ReplayFast.packedGroup 6 0x8d416789b911852a2e392819f0ea92a2626a8509150f14140a9845d082a13a2542c49f13c7278c2604a6f851629ba041c083061927be2f98638939f034c16789ce93bf13c42ae849f14ae2a0a108c9f10da6127c261881d0daa13041ee86d110021b1426a8a850d8213ac274842104221b3c1c5850913be1412108c4d5093e084433886ca84230b3c31c83bf0c56199c23a846b042210ec4f789f4950b1b24541c4d5093e130c40e84dd10ba13ac11282b3072229d2540c74f033e1c7a421c24d125a210c1874a7f83a2113427d49eb819a0d244f5457b880e15ea400c4071002130253ec1d708bd20062038801098e118c18f849709d613a41598a75887229be148835694a3094c13848f990e61f12479c31f11f122560e288649003101c260889514a2127c24b84c7063e251c4008a6f11e61b6435e86cb039e0bb427586bb067e0bdc35c85ff019a06fc1ea4a6f840a067c53087290e4a0d840698a6f14e70d2436e4895880e130424b84c7063e251c50a8a7114e622543ab87590eaa29d438d4a7b900e29e648c8a77867e13aa44ac4070982125c263831f128e285444a87bf0f921cbc3d98a7586c213ac2d8833f14b6180a539c6d50d82225620384c1093e131c4f88947112929c620384c1093e131c4f889470ec61f7c44ac171112a042c1358485090e10542308153043d225644a80fc91e71b5447986ce94df0e1452d862694db0ac41204a6b8eae057c38548ad91da22b2534c75502be1c22533c75d02be1c42532c75b02be1c3a48bc10b0052245a456c44314a61904349819b038a22b2531c23d106d29863b1819f0e65297e20f814b8296046a499c1e3043d200620384c7063a0c7c4008a5f14c6067c53087570eb21d543b186e105da01e41b083091266180a530c407098e0c7c52f815513e6129424b821f14c213a40f281b70832046a531c801080e131c18f831d13e612944a087250e4e1ca436e82ed065f0d841974a61843e197411280b301b90cbe1a480c9065d200640086d914bf127c4f94a5d931614f41b184fc90e70e7c1ef83ae9003101c4a384070d7a131c365831f0d9e0c743668a5d13e21b4c260849706c20bb4364815510e6133c40288010d820844275833f13d727ac1c24801843e21bc0f28029100121ce1b082ed10d61a4434b85f30bf2060443985e694bb05540e2820b043e1b020c1c3610c02213c2fc818310d5296e403891894b30d244324a5785860b042824151890e12140a88a55882a11820cac17903ae0652529c39f07be0f1a528c4a509461c9c0cf86cc949f194423385e2949b12ac25887e106c21f02525c36f09be1422374c6e90525131625084c4923b09141b0891d0912123c34748b18f4a22c21edc4ad07fe09341ed4a49809a013c1014a4789be12a424e4a45837a06ba521c2f9091e0eb2520c491105128fe1a1835d070928f6167838093630e844d84a3b86860d741c04a358842209a453c4d51462129c453816d03e222ba515c0fb095e0662475c4a7114d006e32188050e92006c3a283e10e85006e39a801b01f603e440287490e7603fc3a183eb07de1d1c39b88eb09aa22ba00dc735146a1a1429583dd100a1d243a183eb0e8e05c435f810b044a006c5154a39900a1d241f58742946f0b8c2424a35900a12e43a448af923628c445749e986720cec4f4850494670dc42824a3188ae129c28280b70a0d016e02f805b070d28be1628484824304844014a2d805209c2515c0b9011d28a6069821c94030ff45004a278946207226ec16f02d205c424f839b044222dc284850b09ba27c422e436b8c320daa512c4930615219627e88650709288e03c8245121525464a884fa94431a4444183ac942b128c50a45d3875a174c12f43cb88860f2a50fc49f098528762f785fa943707440e988609433111c21f8860942f0b3c1f3856c937326e413149eb93d6189a50ac31d11f10f2e33f884d079514961ef84430a4916061ef85808c67110c3194a13894a23e225fc401097d28460d084b693eb0b3c1c345a18cfe12241e2459d88ce194426584fa8a6f16842ce85f30d2627d2197c811065e0e12019c53b0a6e00ca238c21b0b7611c2505c4cb1415283e17683068ba3097c1e288230ba125860e8815b0435108e2118960941b110c33f84ff099619ca505c4cd10c12826119825e940f1a4444183b2940b123c1e244c587fa1312501c3a909392806203825093ff133427c465185aa19424fec07911ca124c18449fb894a20724fcc48f076927de41183c493eb0c24245886a87eb12841fa49f3880e13024efc41513bd27c625083fd098127be1ac850493db10ac23649eb900e0bda4f4c1f108b924761e286450c8217cc34983070916270a402c6bf123a20143a08403080e1d0c3a387370e7a1b7c4f3c2cf0c9303241a4864893cb05bc11249e3820606724f0c4d709d11fd640387f493bb0bb417b89dd060d24764a38719100a23642fe84c109d6128c19f873f123a1cf417682f70bea18042d886be93bb201c3014805900a1cf24eac5270b4120164ea88050e8a1284260480593aa270439f88050842277418f87370e860f8c47b49df82a611724eec4c713ab201421083dd12c61cfc39e874307fa1d1447b89d493b70eb44ecc88f05e923de1cf88f693af20ec04447f585da1fd24eac4070e6d201639d88048cdb) (q (ReplayFast.packedGroup 6 0xa36176836113d5041e14687a108061e8416182bd020e11fa146c2c3057a041c3d0847f0f4a292455582bd020e0b0c3d0848302aa0f74146828f050e2a9c55987a9096e1a144048ab5051a0a3c14381c9042a06ec3744aa7857a041c16187a109060554146828f050e1c8c55384b70d0a202410a86e9037e1c1a559c4ab15652ad64ce8ab189b613a2555c1a50d912a9e16082c3038a073c552c50b0f512a2e06a851e9493041c3d082bd05861d4c0b8848292db05e4545490d846a222c25d482b910619c207ec3b901f9041e3d0882b020d04861f081209057040c07f890c9033206425c41078f4225b43ce8aa508420a34027804d051e0b0416185db154e1cec5248ab10e4607fc0bc882b1556142c3d287a90806128c267890d0f22100c15f82bd020e1e34536858304e208d43bc482b8ea6108440e87a507c220aa558c96d0f3a1084558819c9567135452b4ab1894a1e94557c3e111c52ab62558a5695570f8441587529553031c4104a4992da1e7421082bd058621c40b883dd080a2aa424b84d5043e06745244aa98ef20e7c275833f075e18e429388c30f192a9e26d81b692db0fe44b64aa5809e0a3c08d4aa381f625b2550c1e90a150bee1f682cf05f52a7e48b82c3058214143d44a9d863e0c6c12748cf919e0fb41df8667059e11aa54dc4b70fb12106420887295330e2c2824a978d2213ea3f9c2ed0fe52a4e26a8a9189d20acc2754a8b83ae0632420c44310812a0e39083c495031214156848094c311542414a4f846a290a526c4550a1528ce022865e943b05c41124a1983ca06d24f4c43509d115462a08551010126ee3ea81cf0e5516662cc818e92d702342cc81928a9325ac2a4459d856a1672291c0170a45146624b851892ff137c4dd472184521c824b6c2bf05860f5a2a4c2b90a91259e4b6896688d30ad4234452392fe148a308c2b90c21210e2568842858f0ae416349bb852227a24d7c2bb1431194615a865092470ae4491433789a60cda339c2b90ce51c8615c8720926318b44dd446587ce1192373c6e7135d18ce0cf89308a7f032c29f44e587be18ca074c17d01d1052e272814a8ce30f8c33847e9895228ca125c01904951f8e3f487e2940f12945264a05896206724e9c4b1062d272e3838292933b1cec14949418f4a0a4a3a4c8050e911476177851d0b9e1794123899c922f127c3db84a30f86245c25087db1282272c4008789152a1f524e5c49f0f6e128c3e18917128212843ed82ed0df21f5454a87890af61f344dcc8e11076204248ec235092e13a42758421067e27643384917893e1b62481ca1d05f1238603c89d2902b205404446138f520a4a234c469149d052e1488613029606da28cc51903cb06dc0f2811a911b0f9c12288798c02208c502830a8ba3078c0cc4499895e12640b785d084d30c5c1348312893303ec1ff849910f11c861b0835d1395126624c80fb07fe245a33ac4c909d91906215815908d9174e320869307b1174648885148b170f641cf8a06876300ec0428801150229842c589f11372174c2e88a8d059e2a2c32483b08ba30f9c4b1888d0c662a2c11a85d08bab0f9c221891c8b1b223c467458b8e5e067c3af43b18dba067c370427d87c619d2130c41b0939061616880d50711020e168838680d70f8c1cf88e0807701ac2018085100200ec0aa89fb098227c42518a9102d6028c54180830d8a1b3436986bd0da209140c283e3073e09843658a931215098611a86ca8107100c26084a313e22a044468a611372174c54b86fb010608d454540838806130438d826113e226e42e9839f07c6128c446824504fa0f142248083085e0ec431d86390b1e1764098829d04bd020e20184c10e36098438e872113e226e42e983e3094622341228017092e113448180f30106038c2c5883d025109860df86dc81071754302858d04c2248c04149038aee15f4002804506ca0bc4481858c952f2a2c54ac39f07c608d45118a9393de0eca548c7530d92067c3914a83880601ac4fd84c1094627c44008a830da21b1436686d307c60e7c12283c90c7e220c3658a8f846a0eca542c36110d6122c1834a83950222344dc85d315162486122823507c60e7c1e485d18c7e0546403886c80770fd4201808510020544162803a82a3121c54184848077100c263803b063601ac400894702a22a044468a8b137217442e9c75b033e1caa2e8c235048a0f8c1cf85d30ba2108449041518d8a1b2c36886cd0da6054411a824507c60e7c21d85d3084212020a8c6c50d961b4436686d3046a09141f1839f0ba100ee20180851002251c01d406b880602144008171098e27c44fd8151007700ec2408485055a0bac024806a80772a0c243803b08c20a2c03582ea95071054230803b809200ac01d415182e20544085802b00921ffc174846104471054243415182e205441c9822313bf053c07e4211890e29542424085906202143d08a83010a08443af819f150a1cba4dcc75d033e1cb2209c43d022a104a042c0850f322a0c04282110eb6067c542872a810b127c26083dd13e2084440089df150a2a04042888d13721d742328a8a94ef0df419049b993e20214446849f09820f740cf872d08ca1c92446c757033e1c9a042c4d5093e130c26083dd08c60c6c544835915162a3453b82cf1372021444688c2951b1ca40cf87589373) (ReplayFast.packedGroup 6 0x1af2118c3410d9e1a6c36186c70d72033455a835d06c60d843668a150d8a235c312862f0c4e213c40488070436258417e816304622aca1a0c6cf0d361b0c36b84b90cf21a14427880915ae2b4c19f8347068213ac2648ac715061aea56bc1c503922b5642986be95a71b5c25c86830c5619ec4038685101219e4427869b0d862af44aa82f705fa122c563823b0da12b4609e83c68a6b0bf41c4808f00be0a6412e82d9004e14d42f64ac789f62b1c27e408d80b6023204ec12501392b3e2758acd9522247c1ab4acb84760bf2564c34705960e221bfc9af15660dfc55644718886283427f837f82b60dfc238495992c2086c559836312b12b1e1b189ae958b10d41494573941621844d783a10ae5059e0b384fa958713341ae84fc8b43110c411884f0b41103e1f7840e816b02d41bd4ac18dee2afe0d0881893f30efc00f89f905e9192e1f6842b059e192a442c3631109059e10d83890272059a552c34709fe2adc34585dd15162a9255ec0d5043601941c44abb87de12d255cc15f11ae216642c8218956f0aec15c84fe85f710ac0af82fb0ca528f606681bf042d19461b08a3c8c2f185c27e42cd8ca2113c2ee8661059a147a55ac349019a219424589ea956726bc50584fa955b13fc27e84cd135d2a964ac821a8b3b17c43434595886a264a279c4350cd5059e03280450b3a16540b34285873e0f841ae84b90cf6220c34288090cf2213c4118893046a08ec27984fb0cfe24442248285150703540ae821a89e7132c2798a828863017c1c442858242224c11d828508612a2e0618a8a9547005400b819295430a5c17a49d180c2274254fc43b01d60f5a54bc70f046a1c0a53fc1cf03921c6244ec8bf046a227252bc2351125175e2eb8680940717e450142bd857a0c2251bc4b51256256a383c3e9048a1c1a514c95d0969280e18682450ef5276620289d88e0f12d43838678915b1d6c456875693b30b9c13a49d180ca0e1a4c2c35d1309264624a85a892070bb411a890309c91c1e427870692bb18ac34147078c02208c183848b091e13f438383c88a1b17e428684b8922313ec53f84490ce5047e08f83ae921f0e7c11a89d9076508ae1d284490bce2a5a114c22904561da41b083069187005400c830c9167153c49f48af90922412041c0cb010517362e6857c914f074c4e8488d86c2283a33bc2b70ced221e40388c2910b030c1c248758ca618e429382f890df135c501483585ce246a26fc4df06ee14123ffc4d50a0d1fa60b587f680e311fc03884808f5314dc28a47a5838a10ec1ac850a8f432424028479d880a28da3ccc7ff0a6d1e5626a85048f230fe422b83d68f1b1e343e883ef0f091e361f883eb0f011de622b87e88ea71d7c21a899086f314dc284850706f2116e22d80508e77101c3c4472386721412383c0eb038a065a311c15f14511266311836c809b013424c46c9809a221a26ec04d09b9181e02688ae8b670134453416b809a05aa2c5c04d12b90a4e02682928aeb0134488406d809a01b229bc04d121d07e602681f8873701341cd416d809a05b2248c04d10690b06026886e823701342d94051809a0142083c09510ea0202026c107009a046c3d284b9096a24a41f8879d0ef215d439181a30d910afe511860b0c0e168c2f788e509220f12147c3610a6d0a1e0e2819a840319c4442846a8237046c39d8287051e1e442518a1509821de43cc83dd04022a9415f8722851f27c43ce81070f320a3c203877908ca1e32147c8d909d1080608d873b020e08044f8879d0f1a08d42c5404d809a1e9414789f10f390a3e083804d0f4a0804221828f0e76136c34085f10e0e1e541608791142a1de41f382cf107a11aa160c04d0f4a0804383879505821c8c33c860106c21b242d8878c8e0f0b043918107009a1e9410084430cf2258c3c8857b0ef21b2403c888c858301343d284a5020e0804221867910461e644768a52851f01343d282010cf2208c08389f10f3a0a3c39189470f32101c2928779048a0afc3c8428f820e01343d2820113e21e7422184cf0cf2213c32b42018f52135454f404f82be06e43d0404d820e0b043a98685101219e4427878d02361cec383815f03720a3c3d08723009a2ab43d4404d8e761d4c083804f009a13c44af820114561e723d0c1a1038e0852147c73b020e1d4c34288090cf2213c027804d092e135416f87a10402257c10a879d034222cc391411b89b6013c147811b036d1e8626a84db0f52072439d457587fe2a8a287c22f04e10b0e21f8574858319e440f82c10586143c0e287a10f52135455081ef14ae1cec39184a902f21e4455586c893130b544c44aab834623923d0c50f09e21e843c8804f009a0a3c15f820309b6079215fc2bf0582274a3d0c1070a1e071433c884f0f421c8c0f1873b07b21e74464c4af0ad11e86026850f09e2013c0bf820309b61e82287c50f092e23243c887a18cf6201c14387a109d92326287867b1106041c256879d07ca1e644648706850f041c231828f050e10e2287c50f10a61cea287c50f0e4619e440f82bf058205e455286c90346239418b87908a1f041c28787a911661e742218679104606640758a530f31209627288250ce12a9e1f58a10954b0b0416181c503ae2a922a9c5530d152926210812a8f430cfc48c878c8a1f0b0416184d50956143a15ec48b12b5)))) (q (q (ReplayFast.packedGroup 6 0x31c4a787410e1a06fc09cc21702570714429411d80261bba04ac34f11e1021e409802d0141004e092811d00260ec404a868d038a2ad41ac82b906ba0d840a48805037604ac0438959100227c408387be810f06ec26780d30692081c0af8ab9043216d42db85b90b7a213c0bb88070ab218ac4b480a105fa2b24017802d044e2b1c41b8015010d04ae40089f10e16041e12889d2812b0ec436d84a50682200437882fb0dc9004e08e812502ce08c40698013069228f414681388027034c0098805099e06e410b85b50b6e16e42de85a5109e201c2ac862b156e254c22f8985012a05fc0448107035e06c424981150dc60bdc2a98080812b034c0dc82170b7a18ac4c285b90ab2260c26785b5109e13ec22f8953156e169440f86dd02f225b41f981af027e045404a808f0ac615942a0828d00461a2c3b48a150ec9004e14d863300260d0425186ec80270a6c26d80d302be086c2db85b90b121564047812b01a616e42ac808900ea16f43158ac9130a16d44278ab70026136c09c833f09da1084371837e85370a6c36e84a50683207437a429b89b6034c0af821b0b6e16e42c48559011e0a6c095c28500aa0cfc2768421025604340db429b81a616e42ac85bd0c562b244c185b5109e2adc26d8139067e13b421086e30dba11c4252819d01f61bca09cc5bd0c56034c103813882cf04740b38231838a0724429880482cf049408e816706921b6a0b3c0d302ce0a3443d823115790a362dc85bd0ab218ac218808e850b058c16a85f70435059e0b3880501a60a144a786da850b133c43283630b7a18ac09c4231938a023a103c363110a2194313880711e1059e26d81490df618cc38584a310a606dc52f884a8293136c252819d036e212c20f814882730e244c285b50b6e16e442788070ab204e2009c0150026005c4b5413993062adc04782fd11e20a641138230823b049408e81c5039204e40d281aa8273047409280d30ab604e40b383490dee0d1c1a4833f03a2074c0e481c501a612e434286830a56163c315897d050a081c0ae808f051a1b7c26d81b309da0434210812e850b12e4342858f0a560cfc0e280d3112e0a6c047805505090a6e069889709721a0c315897d0d0a163c295834706920cfc0e881d3038a023c1468285850a190a146c00b00650a1626d81b309da04345244167824a04740e481c502ce06ae429874882cf034c2ad84b90d0a1a0c295862b0712059c02f808e82cf034c25c86830c560e141b0897d0d0a14ac0e981cf127e153c04088cc827304740e48139067e13ac26d86fc82730494069855b023a1c540e981cf01a612e434286830a5618ac4be838507120d84044808f0102017c459411d824a034c09c87a30ee61ad437b834902ce067c3988715037e1f4c14687c1140a03ac07d87d9073e06ac34c86910d2e1a54404856f100e18ac10c80a105ee22140ab815d005e0474249853d0a8600220d5c1bf069206ac10c85b70b7a05dc403862b01420bf44788851054200b448841ab837e0d240ae81ab0c5e189c2b7880701420bf447882a1122221920d5c15d02be06fc1a4898510a222141c4835913a6094412a85e900620a6c0d5416782721bdc1a481250d6a1dcc3d180d302ce06fc51e85b50b6e16e42de884f02ee201c2ac862b01420bf4478808f130a22141c482a1005a08c612e8ac70bd1070e29588070c56023c11882fc82cf1c5409cc12501a6069440c84b90ab619e43428683109e2024315821b0272070c0b381bf02be1bd20e1c985156e0d241a386e3050a1bd20b3c0d3034a12e4341862b130a19e44278ab70cf6201c342880913560e240b382cb050904e609280d3034a12e4341862b130a1a14404821b0cf2213c55b867b110614ac2ad8819027206fc091815702ba1b8c0e1833f0de20d043fc84cb074213f41d7836307de0ed23fcc3470ce62a920e1c463034a12e433c884f0d0618ac34288090cf62a0c44386f08273118c09280d3034a12e434288090cf2213c295855b0272059e06981a509721a0c31589850cf2213c55b867b100e1a1429588091356059c4428389157a21dc14c808f04ba17a20b3c1a509721a0c31580d30712221433d880713561a1440489850cf2213c55b881902ce26ac2458aa103850ed61da823d106e023a09cc0d304362adc19f855b08c62b6427e84fb06c604e43fc887b011d2b6626484ea95072af40698389110a261455b84b90cf6201c4d582990bd1261e4c387f88387133c26584cd038616bc2f2429b852e0a6c4fc45e985b217ac2f480050a76132c225455b8d6a260c2ad84b892b30d2406984630076085c2db85b90b7a05dc40385590c56028417e800f0a690a1610d816312b108c60068534824b1b3c11881250dae00ec40086d50d721b14066834911ae189c40388cb0da1049611886cf03421af435c8349051a049436681c50a29049635d86d10d7203340df828d0d9a281407d86d307c212d4342867b101215bc44182190142049440142318d9e08c436a828515061ae440e8ab509460d843664675886e13ba142c6cf0dae2b5c56984b90cf6201c33c884f103e1a6c36186c705ee124c24582ed0da213f427d86cd110e0a1421d86c50da60f6c07580fb031a1af21a0c4b90cf6220c33c884f10060a14210867509f908c63678341150608c4569c3490d712a0e0e281cf0d1a) (q (ReplayFast.packedGroup 6 0x4c1be81cf0352067c096874902f2133c46a81bb0b6a207c2d2884f03aa06bc4b484fd01260a6c2a9412d8352031c0d581490e62073c0cf854f043616d442787d309b613a40a484210e2a06a40d581490e62067c06381cf043616e42ac808f0b6e220c403858902ee059c03a817b05fe004c1be87730d6a06fc096802d006200bc55689750ff215a630d8533004d107e0a486f7035605240bd82ff0e621f643d18773083e153e0af87148a27067c2cc84be883f06a4063844300260df40e7819f02ce086c03a85b50b6e213c403867f09fe122c26584cd12ea25e4289417b8356052439887a30d6a1f0420f83b90dee06a403c82ed039e067c0638167097e24bc0b1815b0aaa0d9c0bd441f82921f040d581490e6206a40cf8079039e1f6422183050aaa12fc37b4305903e213c4e488e4835706a40a486f7018e06ac38a815f083e004c182821b0f8216d4258884f0ad21f6422184ff06b2274c316831904a10c160d4814903561c540af80c702ce086c2da8823109e153c22184ff060a14943e941ab838a07240d5455382f2133c2a9896c90eb213c40f80a9014e079c0c7412d89b6028419f84ed036e10840964429847610a44df41a983521ae228ec2ed0a3921361f1891c8aa3040c2a8428581aa0a12115c4cb045521061f1890e907f0fbc4864413884a104a415cab71565154607d8550802308e400842cd85760b32100c3e7040108b611689b086f312ac1bc441389a2104a33bc0190ced205601489d88fff1354275462d89620c4a26fc4a909bd17a624f87fe881b12ac20641a98352052436b83eb0da106a656b81a9083e052436b84b70d0a202410a815f0d750afe27e8971057d168620f848d00260df406384bf12c201e403a85410c3a25d427e8aad069a23c225fc0c7011112360678163043510c633f839f1441025626584cd01290afe27d84fd088e184204ac48b0129052620f8013029227c43e782bf0fa2100c4fd86d113821cac3dd825300f210c43c08a230c16168c00e85f710090afe22181490026107c27889630af61eec3c0824507ce1b441ea872b13760afa218c40308610526009841f029212fc24689fb103a27c431686d30e5a01e437980c713ae231225fc9f10af61e0a0b3c0c702cd123600989f10fae258c4f887bd05da08d443a8710829305242d04431863e0b8c25f826d092e0aba1bfc0c7011229ec2ab41498292004c1b9c81d092e17a20a4c01312c6107c009814906fe10c42bd871f0f0a073c22183df102a123447283730b3d209620b83aa902b073c27d869506e717c41b98702886315ec3be437f82920dfc54a89030e5d052600984a50d3213041ee84310f0a0524381443186fe1294218437f8f7e110c1bf45a1802620542bd89630b421af436686c50bee08d440284cf02f2160a2d0c0130af61b343628013102a0f8c12286bd039e1b5434785a1099218c427484210ce10dfe1bf870a902b27ec34c86c50daa110c1bf86ba85f7091417d47f9846a0fb45214699863e284a1bfc3e706fd1a3e33f884d09c91a2e37881bf0e1d18fe26b84d90dd118ce36e81bf0df517de26d85e989d213ac54884350acb0d4c149456386a61ba22adc78f05da0adc15d82b90d1d05ee294881f0af223940c9817b01e9154e0d6850f81c603d21d6c227045a0eb220fc013020a069420f80e10a1d154607b80ff0421143e20f8105034a067c39887dd0a1e153e46487d88a1f069438a815f0fa610ac23fc3df108111c607087dc802300bc01080111275117e3e8843191da248220fc205020a0ec41eac4a513c50496458894106aa139a070c0e106aa0d4c4a088b113c1041608281250d7a06844f886d6876b0cdc3fe437f86e610ac4158664824b041456b80130d7a1b4c0d086d70076200436a86c507ce049426184a30d9a0bb448e86d0824b2004362803b0daa0f9c18d86cd048a168431881250d750dce0af89ec85f7208c476827c851b0f5434242778cfe24ac494427589da081e2108802820b041408dc8c90da50416368801302361b5c14686d507c20e7c1a086c5080a0b8c08284b10632281407580f7040e09d413b8243045e0f2417d863e820b004c08d86d7051a1b541a086c505c60f841dc8253096a19e433d8823110604140ce8497107a2abc36b434f80a2054c2424105880a0e7c07583c7087611fc2428421020a143c1d6434187c208d445242fb9106224a146c6d70d760f94368814982be0522103c319005201441b983128237004c278803b10021b54362811b0da6258c35d86cd0da210ac412411b87fa131454e811a8363071456a414988562102092c6530da1047620885dc802708140094015802a1542086c83f03cd004e092801302920474063820703622a34252881d13e21f2438687c702be06fc10c85b50b6e213c2c483d9021a20120d8c70d037e031c1468729042e16e42ac82fb02be1f2440e84a303610bee063828d0e520d0417d87c88683207425187b900f2059a17dc1bf018e085c2db85890b6a213c2d2881f021a1d04267817912da07541f98aa912be25a40d784fd0226024c07a829b86d218342be410d89b61f140db842b021a04a2146c4a513e2207438687c70f9206fc0af82130b6e220c47c842b0f89081e0e281cf0d1a1ca20d8c9cd0f71059e40a821a8293004c3e58125034a12e43428809023a) (ReplayFast.packedGroup 6 0x1e428642f981b6004c16f81c505f2129c20c8463097219e434286010a5611540e380790b6212fc1ac86df0a1606cc0a6c41d029a117222ac4630dba1fac063881b0df5106617c801301b60b7c0e2845509e6071c00982df038a11a43a381b3152213a420c843888d301e40e382ed038a127c2a08469133a0d645264541851e1ffc25f833f11f51156397849f08aa13ce1a9836f0679115639784550a1624d421a88a9067e0e3446e83dd1169127e1aa890085f3004c16f81c50a12141c525835910a60be4234c1c700f216c436f860b0a5612fa22ac72f08aa150449a40db81b60ab60e2889a81c32a4427484151281036e00982df038a036c24f8731038e1d240d98a9109d613a448f84191281036e06d801305be0bb40e2850710a61d240e386dd097e155c40388110e52292c17c40db80260b7c17681c500f21cc448b850906b21b7406d89eb0e51036e03c801305be1cc40e285e9122e14240708a4b01b61054454838b143d036e00982df040a24d41aa84e70e560ab44f884630e5a117423280490e3e0c7c06d42f9952213ca070c1c51136004c16f81c505f211a424f87310fba071c3a480e1159a1ffa234c469126e004c16f82ed038a14241ac892e88d3071400982df05da14241ac8469018e24ba234c6dd0dea071c147874885f301e417c41d1897201fc408412d83a2071c0e2820508d21c9c09687bf0d1a1f0437680c714d6225a096c01309560b7c284850706b2115434687c10dda158c3dc812d10a1158e52582930a8310dc1aa88a888d311a40e8451785de0bda234c1c5038e11a428a85168a6721fc2548a9106760d5a28bc01305be21fc254872901a614245398359025a0e12234c4690a2a004c16f887f09521ca4069850914e60d641c2862f1012188c37d44f389d2105449a44698a2a0be609c873083a3074426a81c502561cfc3a4887f0e82034c51c881b0df9045e02285850a8218742948533011e255417c836d022e27d4001802685f3150430e8955011e25cc1b6838713ea20dc00682f90916123c234445b952213a427581b30832159213ac349013d074e26a85090a0e0ddc22a8a91133907460e281d110a61d1a0e8c1c503a2135439f87ff152213a448f8ac483a313540e284a90a12141c548837708aa0a4a0cfc00b106d0546284850706ea116a09cc8310e5d01ce0aa8072825b18f4314406180c206d204ac1a5033e1664398406189c21be202ec717010a1c52009c149034a12e4342852b011613cc0a481a509721a14404813900ba09d410a812d002619e4427821700c202fc1be815102ae19ec403809482fb05f408983f2812b2adc4b9809482a32adc37e869f099e261a02ec13909e605240d284b90cf6220c342852b1012031c4a78217043a023c39c81c503a6074453f88c90a2a1d0c3a2873f02a2017452b8a628273004c09681390861025604a861109f904e62798149034a12e43428809018e04e2147c4db051d13ce009812d0a2e06fc31084db0e2613ac274835309e5145e28b864280e700a40394517802604b4218c4db051e1bd220fc4350dd106de27181b6820b041436542bf82920fac0af89a1096d041608286d08237135c149410582362b5c08241ab86a62452082c6bd020a1ae208fc41f09dd04160d58149020a04b436a84b90cf6220c34288090cf216942fb86bf0c421aec267817905360fcc1cf83e1023e0852147c4e9152213ac21a856282372b5c0d586d1025a1b540a481050bee1afc35d84cf0372046c25b86790d0a19ec4278809110613ec10a843b02aa23243698a570f3a1b1208dc3e1023506ae00986ca82f706340c780f101de23ba0a4c14903561ed20a4c17b142a0522086c07902190526147814902f60afc40087250f56073c03c84310cc204361b0810c886315ec0bd428f82f6101c4a3423187be10c20d4c517101e0d2c2ef4015802a0204087854d035a05f4004417b82f606a400987b4821b0a3c472810d13f906a60bd81a90f6905ee11882bf0d1e05ec251881d0ff208140a487af0f5a1ecc38483ed14d210ac37581bf139d05ee30d832111fa131430b817b0f561ec42ea87ac8d1f08c415f896313e2186c0a487ab0f5e1ec4122887b0e92133c34785a1033e12342da88d50dd521ee26d84eb152213a41a98293036f10640db47f98ef604b43c2466182921eb230dc1490ef5185e0a487b28b431c944fd87b2891b01e440f86010919166610283b08b13213c2678616891b2894472430580f2207c1828a9f0325107e21b855e857f06ac36540198032005c1e4429b82f2207c2d2884f12da0fcc27d813f0822154c227857f0cc106ae0a48013035304b42384167814e0052096c12d02ce06a40d5827583921b7a0d4c167025a06a40d284b90d0a2024063894f0dfa18844604167825a059c09581ab8352069425c867b100e1a14295808b12e606a40d284b90d0a20242468679109e2adc33d88070a56004c1be8095057d059e0b3812d0352069425c867b100e1a1429588090cf2213c063898312e604ac55b821b0b42057c46486fa82cf04b40d481a5097219ec4038679109e004c1be816702562adc37986e3012a09da0b3c12d0352069425c867b100e1a14063880911060814095821b02be059c533833f11e209da0b3c4db0e2209d4532412d82921bdc20f83b902f60bfc0d581490e62))) (q (ReplayFast.packedGroup 6 0x21641c24015802a12ac02a40158fb21f2c25584e7113607f429b816b002a141421d87d3073e027c3c3808107c6232c3e085f5048a27da04fc2e702e90206193862c806f003c04a88c9001e0254255801305be00dc02ac825093900de0078095034a04d401b801305be226c29b805303ea1d2402e87dd0a9e1f6425587730f461ad4273833f06aa0d4c4a0840900aa031c00d85ff0bf615bc04f80a1136e024c017803110c21ff422280ec80ab0d4c1aa8941067e24643e08371093a106c3ca4037801e025401b845714560fe43cc4037801e069404a801305be054408382e902e622c45308124801f04d40638469001d0056281833905560d5a007c13501c2031c00d87cb00aa12ac0078463042e16f4315885106b22324544400f80aa12ac009813501c20b7c3e580c70fba003c4758457146207ec282835902d6115c1a486070f0e1f4c465801f0c520fe45178382801f04d407087cb0692031c00d800f0f82071c00782530f82038419187d90fba015425581350f960d2400a836f084222c43e9833b123214dc2fd8815101a19c43c34015826a03843e583490f46031c45484210fa61c5448c815702ba17fc2fd852b0ade203425f808f014219c403b819e801f1f7402a817f002604d407082df0f960d243b987a30d6a031c00d82ff06f2014c01b82130b6a16dc2dc85a502ee201c2ac8275014223c417e84bf014e0a8400780810a9a14e401a801500e710343a44037802604d407082df00aa1f74052837905fe12ac0bf87cb06921e8c10280df018e050c282836f086e11e438a87d302ae059c2ff88cb0f0e00dc039414382aa03843ee805506ee0d5c15585030a290296454843511620eac5234055826a03843e58349018e006c009833d05fe01543ee8285042e16dc2dc85bd02ee15643158275014212fc04788d7070a029400583350ad20db202ac13501c20cf400982df09d6015422b8a3109be0d5c0b582aa80ab1cc409a80e10f960d243b987a3018e006c3ec8143042616d42db85b9103e05dc40385590142023c005805502f6124c4084143826a038419e84a90fb2050c00982df0a0a10ec39887cb06921dcc3d186b5018e006c0aa83250e920c5c134831304860944132848708421c543e9815702ba0e7c1bf859b0b3e05dc2f7881301de0f321bfc179031a05ec077823d102627e42b54325826a0cf4254814313660c940a5894086df004c16f84e8864b004c16f8a90828704d407083590f960d24063885b018e006c10b40e1826a031c23480e111920c92076c10f01da050a192c13508e2031c00d83250f820dbc19f854f038d0dbe45484210fb204d423880c700361f4c38a815f042616dc4418872864b004c070847105be118c255837110fe14140fd826108b901b6036806902150546255853702a1071e1098a5b0b6d041e083825309560d4c1b78a4b1152071c282853708ee11e40348395064a0abc138410789560dc44d9812506a6041a134c31704d20942083c77906e220e408340e1826a031c0708469067b004c16f87310f8201e41bf40e1826a031c23484a906e21e5400982df01c20d4c19e447188e204d406384688397207c29581ca88d3006c40c41cb8396023a09ac135034a021437b4411868e2b2a09ac1350026006c49b88190dee245c16f84111062251c10b85bd0c561bd437784eb15220cfc1ab88d706721b941fd8a888823006c49b88190dee10442318013122e0b7c2758a9106ae0ce44f88a88882324dc00d86dd158220c437a41ab852610d43e441938bb610d43e84135803604d437b88310dea1b6c0d58869063e1b940af89f10de2064c37941ab8026245c36e89f111d215ec37886f30dda2a543724135803612e43428809026a06ac37a821502be1b6a0d5c4b90cf6220c403801305be1bc404b86e505c612ac20288b503561bb448c886d067e08bc45484370dd2292c0fe853702d620d40148a508357101417187a9107205cc0d5413580261a7416f86dd026a13ac376835309520dc40e88794812f0fbc11a8a4f012e0bf21cbc8f5078e10442a141cb804600840bd4193885619c41808214826b01e400d84b90a1a19e4342867b103e20244038193042e085409a80bf019e034c30841c7931a0c941cb412b837e1c5a00dc1cb00360714009812b0e96071c34687328397006c00987e100260b7c0e581a509d60cfc4408918813f031c04f41678a56059c047445b863621a20e5c01b002607140e585150f850ab61f784bb0ff6293a0b3c0c70a5615bc25f809f014201540b341cb8026006c39981c702561d2a00dc01b055a025206dc34911b9006e00d801305be036c0e281cb03a612e433d880700260b7c53c41d38dee06fc38a41cb922e0be2096c53309d5006e06d801b0dda06fc385401b838a145406d801b0376071c36e401b8026071406d845b05be082424f84f30e7e1d0436f87390d461c6400d84a90396073425e81d30cf61a0c3408747100e18ac2f8895510a211a409644f381b6004c0e2845b05be2b3a24fc01305be2b3c3a4446985aa22ac04b838888b70b7c43f845b0dda06ec39f412d8c3e0db206dc0db025911562fe8a1f083b101c19040db855a036a17cc50709d60cec0e8ca9109d2105414940db81b6071417c841d038e004c16f82ed159e1d040e886de883b0bb439484b90cf6201c40886dc8833) (q (ReplayFast.packedGroup 6 0x12e433c86850cf61a0c427852b100e18ac10782cf05aa0b2c3798349019221dc4788955011e02240068075135e13ec0ee8836841f1bcc0f5c34911a1076e11086f3043e136c3a281c70e5a15740eb849703b6055405c84c90f361dbc35881710d92042438887cf0fae028c06b84c108561f1c3ec87b109721f941a4886512a21a041ae84470b39076e08484c10da6068c3ec41d3834612e20e3c1c313321f6c0e387b10de622240e981d9844a08840f686c883971ef43e389430192072a0e9c7bd017212443e3894303970d240a8c01f02a1071e25881c30396071c3a241cb8de60f543ec87b10962070c0cd8a05038a07b40f7857503d61b240818711044a014c05c80d900de1f1c1a481cb04221f9a0e5c1bd0fb6133c3cd876f0d6212d433c86850b4a213c2b7821102fa13ec40984470fad071e0f1819a83871d743d8800b0da5003e042800e829b068c1f48245029906ee05f87608367133c08a82c2833f133c0d783f30122193a0bac42f02620a841db41678c02213c15e416383ae16220adc4cf0cad050e18f8a6e817f1d7c0a1874f080202fc26341518c52211205fc1430e9e0c743ab86c10ebe10044a3871b0eaa0c7c3ac80bf0bea18042d8836114e102fe48c833f017d053603c8601091a21e43d2830c82871d7c0a18a270ead050e3aa875b0ebe27ec360871b118a17d43008a2313e21d7209dc83b11c104e627081b3029a141a09bc2e7090904d6271849c8257076c0d780a909f9049606681bf0439045e0a48857147904460a487b700161b62083c1d9035a04ec27d40ed8aba13aa070c289052210e2067c4db09d502fe27784eb09b21d4a053c88f11890296184830700f619da04bc4f909fe04dc505407385920b4c4154015802a01aa00dc2bb14661142007c00b0026006c4f8800f0f561ec437580c70e1206fc255817f0f5e11542d0869902be1dec34681c504260bec2da400f80161bac38481bf0026006c0bf800b001e1682030c0fb0f21006e009801b00e6025c063800b040a1c9453487ab00c213c448b84c1143e21ec20e409780161c240df800f801628543bd89630f5e003c3d6407380161baa030c7490c86208200dc013001620c43d9401380161ed2007c6230b76192a005c013001e002c09586f8801f002c009800f034a025400d81bb00e5006e00d874903721b6a00dc1f500c1003e00786430015003e206801305be003c005801b012e031c05f80cf01a6083c49b86dd0de21a74371828f09d21bd42108076812f003c0d380a5014e006c04b80130d3e1c3436d87050df60d2442b84b9050a086c33c86850cf61a0c0ad852b100e18ac25f88e100ea045a04bc15f012d029e052800f0016006c07080a7012d038638686db01bf0d2425c86850cf6070c34140a782aa06fc09184b90dea1bbc33d86830ffe220c315833f0de20e244018887058a1bcc48d86e4814b004c16f800f0016006c34584eb09d22a44319833f06a602941f585bf154e057c0ad81630d0a19ec295880711061b6c4e584bf081210a417b807505de2692052c035037e10c203bc3eb00ed025e42b821a810312ec4168aaa80ef12e434085f108ea19ec44188070cf2207c1568a430532148c11e82d7031a271c2f5403794b619ea01ac66b086a1c4a007c00f006a004c48b89f30026245c16f84e909d62a4c4188a1f08720c8420a8a98806b004c16f84e909d62a4c4f88963104a291c1ab400f83a6002e009800f0016069404a87e1007620043ef87890e2e1be44f8815f0fb60f9c3ea842b08ca19b43e1845b0f9900861f784bb0cf6201c44180968017004c007800b08d2031c37c400b8026003c01b87cd00421f7c37c80d30036085c2de862b159216e42ac85b7100e05dc2da8013001e1dd43d3834904ea0284428808f12e20a1446b82fd11e20cd40058027106e14c429c85c5000a00d411f83a1084e044422085e2806f003c00980370f8600843ef87e10af627c43ea878908ca1f6a01bc00f0026258c3f040218026003c3f089171039005642384ba801f003c042800f002a115400789f1006e0054009800f122e04d4063801b00421f1c1a48a8906b20152010c037002a004c0078917026a031c00d8a1515120d64010834900ab216c10b40218efe1f143e4870d02be020200ac00f13e20054007894707ba21a418f84b3026a0154052868d081a14dc3a4805305da004c48b80c70036029c01087830eee1c0c3c0815f042606742da85b70b7203ac41188070ab2294c4bc8337097e10f42228077134d0086063801b040a008423288c514ce202a010c2ed018e006c10286af0eda29943e787970426067412285b50b6e16e40758823100e15641e4808f074e0e9401089790769029e3c2845f0fad029602a800f002a21a418f8963026a031c00d87bf0efa1ef410287bb0e1629ac040c42b04260c043384055801e27ec00ac00f13e2004c007891711e6003c009891705be00dc02a81350102005439681390e3e1194395401580260b7c48b801500ba2012040c013001e245c16f84b3026a031c00d87270f1e1da43be87bd0f7608d402e874902f213ac19f82fd0bea072c2ff405d90962094274405586e22a1c43f40379062003a00ac01b02f201e4289400f801e02544648135001e069401b87cb0692025425580c70036004c16f805d002a1f74544815f06b2) (ReplayFast.packedGroup 6 0x10c020803d08351076140827f04f2010c020803d0d0217c44d4841b87d6268a1ffc05102da0c742424145837a05120edc0c903b50ff60eb8552873301741a74107899e041a095c4cf025500561f1801486fb02cc31a432786fa0c9a191c37d064503761be80dc85d70df4175437b86fa0dea025c3990095036606c804a81af035c025435386a6012a1c8c39100950c6618c804a87270e4c02542e985d2012a172c2e500950b8e171804a871f0e3c025438d871a012a1bac37500950dc61b8804a86ab0d5402542db85b6012a1c5c38b00950c6e18d804a87f710d421b829287f30ae415d84c909aa13e43d343f787ee1b1a18fc31f00950fde005878a87eb0adc15d83c487cf29a43d943db89ee0e121ebc251148d0de604f8207072904e60fa84ab02710c8614c85d08603122441384b482970a6c1bc40b581f624242ba83a680c30504228404b8296018402587cb016a130c24b84e9152223f453a40b580c2012c3e58a6f016a0a861a78407128e23640d4810989d22a4421c40b58f5a018419f804b0f961dfc19084a309820f7415087c5073e08d417e85fb101a0eca030c04b0f961ffc275849709b2236426182a1080e04241908225016a018204dc67b100e1a14404821b01360852146c25d0a0906ae0af828d0969012e025814b8eb21b3c00587ac80971eb436783010f9205c4112821f009602cc028806900de1f140a5899906fe04cc2a8877f140a06743dc82ed1099052e02887c902e2087c39481a307ae0af42438871086e06ac12e814b04050f5e07e889d12121dfa180c7c5060210ac386430186021ca436781a307d612ec33d8883100e1eb43778a43047a08ec356876b0f26255c1d7848f074625343fe43018e1a1f1421583b5120a1fec47c41f9857a05c421a8301090105160be819e80e3097415e85070a0a120403880b703f2051429b81fe87ab24ac2a543d380f200721e8c245121627bc338419f837a067a1dcc40505ce28b204bc3b9012d06a61dc81a882670ee40994139877204e2134c3b9127101861dc826880bb0ee402e400180c200021e7c4c500010c16182800084230ee410843cd877220921dac8c900010eae1fa8000875321bc00043a7945600021cac83500010dfe3f48000809b0134000407d80fa00021bcc84300010dde1ed800086e70ee44bf436f925a00021abc3d300010d3e4f88000869728c4000433d8b66000219dc89f000103e607c8000864b0f44000424d849a000218ec45900010c06229800081f703ec00042fb894e000216bc4ad00010b0e2508000857b0fe400042a187fa000214dc3ff00010a662578000851f0fec000428987ee0002142c3d7000109d61dc87e484d70ee43f3425d88ae0002129c3cf000109461dc83aa847f0ea400042138772094a107c3b908c1072e1dc8250838f1fdc00041c38492173407a40d187d611ca046c0d1011902f60058104812f054c2304083859e28ec328836106960e1c04180bd135e025c23941a9880a05c410f82250352277c08541a9816601a4135834e82670b9c0248405090a295404f40018002070a027c4b9102e013a05dc4cf10c5012e024804b01b901de03a80bb011100063e781330fae00043ec807712621f1c38887b10af61e0c053c0a70ca504ce00087d900ee0dcc3e3407780021f6436981c70e5a01dc3eb813309461bcc3d8803b042504ce03b87d7000220743ec40778e2210ac00087d90da6071c39687b10de601dc3c18a151002084a03bc58d1195000638886d300ee1bcc0648133038e1cb40d181cb038a1e6c3b786b1019e13ac27787450992136426b855d02f206f414984b9052a10dc33c86850cf61a0c34087d70fca207c2d2884f0a56220c31585f111760754522817d020e13f40478957147e083c33980010351083e06483850fda0e2451f836305aa20ac4d7864082670cfc3698077038e1cb40d181cb038a1dbc35881330992136c2ae8745097205e433c86f30b4a213c06481bd020e083a099c077152204cc10ec291036f0df41ab4133839613a4043874515221b4c03b81c5052610e423186f3037a071c39686f303461ec410983ab148e1f6c25c84cf053619e2043c1b7143101de3e3887b0f8e1bcc0e3872d0da6068c25981cb038a1e6c3b7874502f206f403b80b9092204cc0f887db099e021c27584ef09b2135c1498295086e1f5c3f28a9b0cf219ec40f85a5109e220c0ea8aab035e13f44ab809310bd021e3ed81bd09661e6c3b786b1067e0d541a9829309ae13a421a87e5153619e434285a50ade05f404340778de61b4c0e5822502aa051403b80a383e61b2203bc745037a1f1c0e3872d034612cc0e2876f0d62080c05180b7043a0cfc1aa83530f620a4c26b84e9084210d43eb87e515361a1403b856f005a0314050421d89d60e6426c84d711be0a4a107c4cf10ca0d8c1ae86790d061694427862b07e613ec1c481150599076e1a481a3097219e4342867b0d06213c29588070c56023c044887712aa23c41c281eb04ba017c03a800d052e08fc2e185c10a7614441b681dd0895072e3e787b104421b4c10f81710d921f5c06b86f30f8e076c3ec84dd0fb6072c50a89e70f05076e110821f0de61ec436480d70f8e1b4c0b881db038e1cb40d1821309d614cc10787da84270df43de813b1285083e3eb81c70e5a1e6c3b786b10346))))) (q (q (q (ReplayFast.packedGroup 6 0x5d41938314802b04e415c87b7002a26643aa401582720ae43d780590f6a005415fc1a50d9500563db84ab11da005215cc139048a01643da87af07c20e7c38486cb05721d5455d86790d0a208c40483c5034a1c1c37584f7037e234a15cc0590f6a04e40a68175807a162c15c8502829b0d84383413980b21ed43d7872502721edc365824504aa0f840d18079124a19e4300848d10f213dc501413980b21ed43928139117e19e40a686ca82731c9402c87b5024b068c3654059807a12cc253403d82721d5401e83e70e7900f602c81390eaa04943da87b3007a1eba02cc1390eaa04943da87b709e6287c3ff84dd0722089201ec1a7069e0f7c384842b09e201640aa821f044a0714059803d01ba04a432e82cf095a251a01ec05902aa087c0e2870902c21bac1a783df08561aa43b3827903b21eac392817902ea18c41db829d0ef608e4272803d0b56191a0bac6cb103e208c47284e510021dea094c56d10aa0f6202cc4cf069e110c38486eb037a0f7c21586a90ece016423786630cde1994427858f110604a40988175022a043c016833480b30d3c22183df0e1210ac02c866f08d90a76203831f098d0166267834f08861c2437581bd08561aa43b3858f025204c408a810f053a016415f884f066b0cd4339895a866b1aa43b382790a061eac0e289230a010afe22183df0856198c2364139824a1ed40a484af0f6d04963d787090f660cd439e81390e4a04943db83e70eaa073c28882be87cf136c154c087156104963d983eb07ce04941548754824b1ecc392870902be28440d086851012049437543e78f66138439283eb0e1210ac234875507ce28440d086850d0220242f8846d09f21c940d081c5042a14460df86ea89f310ec384842b0a0e048417d446983d2140a09cc3350e7a04e41bec1e3126608841be86c882731ecc3aa83e7066a1cf43d783eb0e1210ac09c87b7020a069425b86810be211b422183b4827307d409c83a6857f04140d282be866b1ebc23484f90a060cd41fec1f307361b2406c8224866b1ecc28181d90e4a05e40e283eb0e121edc26786cb0dd606f40d184b70cf2207c2d2884f1556075408383d9066a13f20ecc57501b2076219ac179099e0ff40d7857d066a18341b4450d812611ca281c21f0442035c36444f98f661d5437587af0e121b2c0d383eb133d11a637586cb01921ecc3d783eb0e121aa43b384b50cf219ec3418681109e18ac2f8846909e71edc2ae84e38ffe2174262ca91097f087421c44698fda10ac4a98969147e11540b08469022a111a257c00f0d9512b6203877a894f00ec418875502921eda147c28f0979128627584d909de127e21b859488071ecc1fbc4e909d62a4421a849e872718a41c0403b8806130425189470076131c1d58171090a28740d48a77072500ee01d82e982e2087a01dc43b0982128c3d589470e4a131c41887b70756071404b84150d9601e40b8803b090e0fdc3bd8a77048a1ebc174839f07c60b041e2873d0c8e168c00e43f7807605c436584c109461eac4a3872510621edc086840507ed0f561ea867e893f0d4c4c943ff81b2035c1ff428d8b9618720a2c2fb051900f601e8144810700f404141db807a076a211c03d0845067e01e819e892300f449e4397807a0e5a239c03d0ff905ee01e817a88e300f450d4469807a15ca230c03d141508b601e822c88bf00f454541e1807a078222ec03d0a39116e01e859288b300f452e4457807a2832019c03d0065115601e868688a700f449f444b807a262a223c03d10c1111601e8964888300f42884431807a146a002c03d000910a601e85e4883b00f428f441b807a14f2022c03d00890fe601e853a87eb00f42ef42e5807a14a2161c03d106d0aee0d188dc857303642ba42b7838a09da137c2e504dd026e176809b09710ad635d800b0dfd05a642e821f044205c40b488b704d2142a147c95d07090a06126831904d909fe1aa8428808309a4274403d807a01043cf82b704f21e8c16183f884f3128c18d84c2808300f402084d70881010e1aa84ee808300f44f48430807b1b1c14782b705760ad401e87a30946207450a879f0eee1e5c3c582010c9210ac36d403d8d8e0a0413f82790086010401e82b50f161b9c0f5895d07f10ade3c7828f08361e5c1cf83f50c8a17cc3c582b9056e283a20dc41b0f460a3c1ee841d0f3e251c3cb83e30eee20c447e811103521d4220ec28f050209fc13c8043008200f41ef89a288371e2c15b82b90f1e283c300867907f312d4147828104fe09e40218041007a0f844d143f785c6121a147c34f0f460a0401e804304f209fc020828f0eee1e2c4d182b7056a0fbc11a825f0bae12d2161c679083a213c21083f909d10a3e14783f70ea10a3e20d87a305860a3c260444189b210f614983550ce9106e140827f04f2010c020803d083611044d1441b883610f427582b9056a0cfc514838088830ae420d82b5087a13ac19f83810c4a213c1f5879f067a05c43d3821f038a2ada21ec2b905760ad426484d709b2157414983f910ce1e5c349833f109213bc25a843707d61e7a20dc2bb056a1e2c20d8431099213642ae855b0526093418c82db06aa0fe4277869508420ac421b85f104da1e7c1ee846a886313ac548842986a60a4a20dc4d709d2108421a879f0f2e106c4d488af0ccd106e140827f04f2) (q (ReplayFast.packedGroup 6 0x2464375403983461062012c02506c201e40e986790c020c34121881f0346000c02b819101d6016c42783090916270c21d828507ba07740ef88c30d0618ac342852b011a011432f857d089616b433b82f1091e0bfc11486810be219ec441858f03ae073c28780630072020c4d782a3054a11540e0812f08b5018e1ee844f08160ebc15e87d080b7000c1b08025034601e425c8679103e1804427805706120c340c8848b0786270a02bc493030e0c22012c00303ae06c2001c0250006068c176805706c20bfc02d85f50c4a19e425a892907d201ec34886970be608a42fc888d03020eec11585e7099a1ae41a482f507020e14031811680f70d8427f86b9077a0d244ee405b8006068c176805706c20bfc300884f030608a446185f9111a13fc03d86b9089a0ef41a484b50cf61a0c403862b05ea0e041c28063052e118202bc05b099e132402b802505da000c0d081a306c21b0435c8349014a1e3446d84b4814b05c411284e901720e1404387f50c4d016e02b8025000606840d1836110d6060c34b86250cf217cc25a888d0d821e340b8822501720e1c12d86c480af000c0d1802504aa0d8417f829b00ae180442781830452223427f84cd0996090c124843b0b8e0a1435c800506920a540808919048209c400f82c50725015e2fa80030346009417688110d7100e61f88a290ca1009609280038a4204341b082ff103e18044278aa304521fbc43584ff03ce01ec24584cd099610ec0c684b9060e03ac09f868304860f0c2ec862b050a0b341ee838100720fe402280a508c214bc2be829f04c6009400180f480730d84427886b09721a0c31584cd103e2a8c17f8601045213fc26587ef00f6079c0c6813f09160c1c1e182cd07020e1c075843b04860a141ee86810be21764342858f14fa00e4190805b0196035402b8263053e10a42ee843108820fd42d784750c2a19541a88235046e10cc40780e30382049a01cc03906c20bfc25e86790d061a04300884f0c5617c4114886b09fe0c8424584cd09960c1c16682490702171c2e480050cb60a8c23a844e86430d844e842b9899e12d433c884f10d61bb427e835d09f610ec4a986830bb21a74371827701f625a421f882b04960b341bb8a090dc905be4cc86f9096a1a042f8821f02aa05c40b786f50aea1b6c215846d08860e9a145c17903aa075c05d815b11ca0da421f84310c39094607d8320843b1b6410e800b0f6d087637c876305721edc3ea82df076a07641c687c3096212741e6825109da0a2c10e438d86920b7c1768811108217ec40684e907ae108440187e083b30764281437f81f6281215cc7b70faa0ae411a86d900161d8c16f838d0cf60dfc3f083d7922e1cec260438d85be13ac19f84e908420ae411e823b0d6e201c4418517045a0e341ee83ae871b0b7c15c82350f1213ac19f880712321f0c50a87e1110613a42108a91045e200c16b824d07ae0c64140838d061d0f5e0db8339062d0ae636c800b0ec60b7c0c485fb101a0ae433d84e908420dfc3f0891709820d3c338873a86ff2a4427584e90e661b640d184bb07d60f843ef81f902e2184c112821f06a602cc04383118cba037215cc80703130bf419f82df09d504e607c818880b303ec0ce4047900e220c4df403d83da065a00ac0590f6a00f400a82bf0eaa011c09c40158d9600f409c80470eaa034c02c87b50e1200f4288801505721edc25c86851012085c0e281c910a61cf215cc4d50ffe05142748339093d011e01e8015057a05c41eb8225043e0124023806900de0f9c1bf848504ba080a08bc2970921005636580590f6a045c15c8755002a068c39280c783de05a200ac0c7007a00543bd840500b21ed43d7831105721d5406380150ef600f417383d705c50ae608b84f10d9601643da87af07c200f438481a50aba144415c84bb01a61a1434188090c56085c0e283f7058a0e241c3833f06b2139c23c850a87ef01643da86cb034a00f43d780c7002a1dec2028311890e108409042b9822e13c42ae83f70079031e36580590f6a1ebc1f0803d0e1205540b88755034a14440c580c70dd5045e36580150ef601643da803d0f5e1edc09982b90e4a068c08b815502e21d540e783110b0e034c41941178d9601643da803d002a1dec09982b90e4a068c3db87090622100c3aa81cf022e1baa201c311007a00543bd813307af089410f833581660372099c17302650ae615c8311807a04e6231813885731edc15c86cb00b21ed43d783e1007a12d4341862b06221d5406984a1067e15444228a050f550c46188803c85731b2c00a877b00b21ed43d783e1007a0b1417184b50d0618ac15c8755062305c42ba821e8573034c1c4833f0941005601e8463002a04e620184d709b2127c0218992802b04e439280590f6a1b2c0d187af124a19e440f80150eaa00f40b883e1073e1c243b38225043e1bac0e283e70166004439e80dd02f2014c0bd401582721c9400a87ab04aa072c02c87b50f5e0f8401e8709034212ec34288090d96128415c846309d2100c24f832706720c4215cc4db0aba135c39e8a7f04fe06e44ca417586a60c9c4894139802a1eac09c87b70aba00f4274849f086a0f5a09cc1390eaa00543d58255039601643da87af007a041425081a50242108427484d702ea0c9c13f417589620c5209cc0150f5612c412a81cb00b2) (ReplayFast.packedGroup 6 0x39400440e783da0e2206ac4b50d0618ac07382f281870fbc25a86830c560e7c33c8823003207041138235046604fc00d83c504ae02641e3823901aa158407385468133182404c800509960d441c483810186117c24c40e786620cac1c040d581ca271c079409986660cb41c0403386ba27fa00dc06307de12d40e08233047208d41cf867910460064341862b0d0a163c42781e705060afc09180c301aa08dc00d803301320d7426684fd041208340e48823073e046409380e701c6158413e832b04ae0e02091c1c107de12d433d88830d0a202403181850436048c10b418587de12d4341862b030a0a0c1cf8679104600641088579039a006c27b84f5039e0e141c3832b04ae158413e80e5033d07361f784b50d0618ac33c8823073e0d7c0e68385070e0cb419582570ac2039413e42118cb6114c2284185830a0b440f6c329070d079e03183ef096a19ec0e08227046608d41cf867910460064341862b11061a1440481ed02460afc10880050862196411b861508a2086c1a881e6839b02bc0e6838704ae067a11bc0c301aa106a115c41d093107b603183ef096a07041138233046a0e7c33c882300321a0c3158685101207b4108c42707de238a0f6c005086207b432c861502ba11441a88885088d04fe1f784b50cf6220c03186790c02213c341862b073e208c00c81c1044e08d41198245078a0d6c035813f042208a621388028423001421884290cb2185422f845106a20f6c54241238246200a0f6c005086210a432c861508be11441a8821903cf061423841c1873e0fbc451414182822b4209ec13d01e5063e1a183ef096a1a0c3158185073e19e4411867b1106018c0668389070a063c11383b2831f10bc213839f07de05ec12b83b282f70e7c00c827d078a04fc3398451003619641af800480e30d2c17d825d057a01c43648480827706f42678a4502fa1432096c2ef068a0bd208bc1610a5902c636c80250d99019622182470b9e1724058856d08da0194165841d03be115a058c425085a1c844ff83f480af00f4398400d84221b6c00681170df6015c380869f0e121aec058818f03da076a058c1170df61c240c782ed13721b6a006c00d0e16045c37d80570d761c240c781a3004a1c5c3ff833f0db604ec48c400d822e1bec02b81e70d76068c384831904aa1c0436d8349019202c438b81d30cf21a1433d8683103e01d429588070c56023c4088877070a0e24006849306b2017c03e82c303ba05ea058c1e70e121aec36d81170df6015c0d1831901621bfc38084d510ba1ffc096870f152207141cd81e9038206dc02986fd09760c0c07081790cf208f419e881f02f5079e35d8057022e1bec0d187090db61c3c19d83e109761a0c315867b100e1a14295822b09de0cfc17e823d09d2015c277833f11e2045c37d81a30aba08a40f383d5019214d2115c42100ae1aec387833b073e0f8408b86fb034620a2084c49b047e0422114c1170df6136c2ae81d70df9084608b86fb00ae068c35d41c181621bfc0e0805680eb03040ef807483db015c3818a9707de0c0a0c7c0570e12045c37d81a30e1e079c210818f107e1c0a0c7c0b10dfe1c3c0f3842103da045c37d80570536140c0e28211031e0fac389827b05c60ffc112418f834612ec33c881f1482063a108c1170df601e438581ef86320cea0f6c1170df6015c0d1812083cf010c27784e906a6135c4e541e381760ca414541c187c20fac19e871281631c2410282b480eb01d443a8363016106c62bc82e4829b04fc1f7840f058e098c12f80230786092a0a1c3ef096a221c33d41178362050c08b89990e2d045e0e0811700ae12cc0ce814d0e1603ec19381cb0629053602b81170e06053407d41c1822e1c0c02b82990962053438541178d761c2408b870b05da06c40a189990e2e0cbc36d41178a2a050c08b814303de1c5c0f186fd099e15d40e2805704ee04cc38941b183b2050a08bc0fb0536045a0cfc3c5079204fc0794143856a1c2209ac4fb09fe12244bb412f847e04d202bc6bb00ae1c54097870f0db60d3c384805b0e06101c26388d90542050c275405b919617ec406805a830f197419a412f825e061c274818709ae136402189ca830f108438a818706361c2c384831f0e06067c4a583dd11ee1c3a0cfc4210e2a061c384831f0e060c6c38586bb00f20f4438741878e2a1aec43486fb030e125c251870b00f213a4210870f0e120f4414e870283230d4c275418789861c5202bc0570dfd060e3ff8a93097e21720c0c2b3097d015e02b8714825f0d3c38a40578292003c38b402f805e00b40bc80568203112408a85910b560fca01ec12f03b206041da803d04261f0407587d30202040c3da832304e624843c3403d83061f840c080f701d600f41da86d7030e1d2426786f701921f4c08185150f6a07141a484b10fc221941ac831313a60c9c132824304221f741ef83ca830f04bc0f185148307266409741818f6a04bc4cd87e10dae067424b86f7032e22e40e28749099e076450380c914b100f609786c901fe00f2097c6d700261d82092c29901f60a6c0cc811783da15d43648906814b15fc214408392f225bc002836a80f7024c048844680c724a433e864a80b70e7c1f18a8e80af05f40cf404586aa0d4c4c7401d8d7201e40d184b90cf2207c00e86df0cf6201c26d84eb067e))) (q (ReplayFast.packedGroup 6 0x14e21583eb096a19e4340884f0be225a44a98ac31056058422a404f820a1b02020c0010dae207402786d909aa0d3c0cd81fb00a601042824053809e1b640cd81c500021b5c206835900621b64042834f018e1b043658ad30c861ae40668054809f000436b881d0daa00c44a3834f080e1b4422186c5059e1b2c100842b00190006018869b0d86000436086cb014e1b541be86bf01f602d425a86790cf6213c441804f0db225a44a986d1074e07142ba8ac300a6111420d40fb80021b0407d89970db103ee05386d5125219e442780010d820df435f828707b102d61f881250d89029e36880010d821b2c01881710d720d244cc821f0aea01c40a186c481370f941b084cf146d01c609980b4809f00044cc86c0806f057c1f5818a8003041436c84d500021afc0fa81b48003041436c819b0a6e07f401b86d502d6000436286d1072a0de41f088a0806f00c40cd81c5001a06e40ce86b901f603341f281aa80630034018855d0db2029c03886d509d213ac368833f04fe1b2c35c841502321b040af804f038a00da027c0710daa029c36b80310db2157400684e909d609fc20a81190d82141c49384ab0fc61afc02786bc806f1b5c04d850506e21b3401b890481371b5c25484ab0fc6026c366411987fa140a018c1050d82076405386d7020a1b0436880710daa1af428181c502320cfc1aa827f0abe1ae4365840909d220f400680870d7e06f40bc84cf0d361b0c09186310c760efc08f884f0b1e08ec01884fb0262119c153412387d61a6c36183b7047a08ec09d88af0b51046608286c1014e1b5c28181c50da201c436a83eb0d361b0c27580cf09de13242af86bf08420a5446f82b102f2003436586b902321b1408f895710e60edc1d7829b047a123c1d1822d050204ec28683450d9a16ac1b28570823f06f40bc86310c761694427858f148a04ac083802f012620ac0b0813082330fac086c8a10ca5039e0bc8560814f1b4400680e70d960c6c366831f0d8a01c405386d481cf0f3c36880710daa1b2c13c8a1f0d9a1b64481829d0d8901c603880e681e70b8c14483fe81cf047c275407186aa09fc2af89e880031b4400083410d95000612a8071049e0002038c25d09be0fec26a807081cb135424e403b80761eca071c7df029202fa06ac2ed00f2151447240d389ae27a2068c00b0da1030e25984a3122e05243ab408d821a07740ef807906c2110c2d881670c0a1554312869312f6023423089c281770d5437440a9874a104a051c2d513a2034204ec17903ae0fca036c4b1061d01ae03582fb013901ae035899902d20e6c0f880fd00d9027603587ff09aa266442e82b305f20e6c0f880d900da03f424e81b704a61c8a04cc6dd00c61bda016c02d0dee1bc41a78073802a01cc42e84ef09d21be446c863f0886101c1aa800d0dca10ac46740738d720d3c378842100e60a7413c81d90dca1bb436e807907a101ce210834f0de2118c0c087ff09d61be446c8443080e233c3724061873e08d411d845c805b1bc401686dd00c612e433c884f08c6018437c84d50ffe2174548806b00e6087c1cd84bf01b101ce36480e1036e035a035c22101460892031c1a30d710186030802d0dba007437681d702f21b8c34e83d902b610ec35c81a3097219e433d8681103e17c40c680eb06ee1b94375883f084213bc031839102c5018e0d181d5100e02ec4b481d7099e0fac1128155001a10ac23a82c905a601cc0f182e506621bac32689b5101d018601686dd0d72007437681d7099e05e4371869d0346074c1ea86790d0a19ec341881f109e01d444185d9031a02ec0ad80eb087610fc1bb86e5029a08d411c82330a9100b61f5899903b21be40b783eb038a15d402982b88037266410e401987de018c25a86790cf61a0c41188830c560704113823300360334016815702ba018404c80190506039c12b817a80330e7c1f7801900d502661cf83ef096a19e441180190466089c341862b0cf6220c1c2834300d5018600d80cd07de12d4341862b00c20d0c4c0406187de12d4342801b005a06fc06681c10d0618ac33d88830ade19e4411839f00c20f1412b838701520274401406180c60fbc25a867b0382089c119802d02ae1a14404801b00c228f40d288830452001432c810508a101860168157003606fc06683ef096a1a1440481c10466089c341862b0cf6220c33c882300c60e7c10580990186229c057838704ae0f144018427000a1964030409987de12d4341862b0cf2208c1cf80e7030a0262061c39f07de12d433c882300320704113802d02ae0574119867b110601ae1148446805b006c0df80cd07de12d4342880903820e7c33c882300321a0c315806304320504016827d00d60f1c12b8259030a0e1c29f80af09ee08aa016c3ef073e12d433c8823003606fc0668685101208640a08891038208cc11380190d0618ac33d88830b1e018c4018427031e00142bb8659027a038c093802d088e11c40578061070e026612b83c480370fbc25a86851012070411a801b02ae0e7c33c88230282026406986ca81330afc10d401b838208cc11a8227073e0fbc25a867910460064341862b0cf6220c00d83c504ae026411b838901ce0d4430a8229086102661f784b5038219e4411839f00360f1412b83c7027e08e41198235044e0064341862b0132030c2be80d50ac2) (q (ReplayFast.packedGroup 6 0x1ea041c9730105026e0b9809a805f06f401740eb89a20402050c3490141039621281b2803b05cc00e40e3857a04e204fc173013d025604a80e2817b02f400a40e38e360ec40d1876081c31b5c02286d48143032405040d5836203d2014c02904dd03461b8821c8197068c0e983050cf1031e0bc8494806700cc16c40bb8e861eec1e9872a8133026405ac4d9032102c6089811508e50266069843c812f0e8421383ae80f706b4522810f00f501ce00a800b006101c61a983550cd101a6157826c80c708ec116402b88860802007c00f0dd500762028136801f018c00786dd005601c412886e0801f01c401580630dc2136c00786f7036a07a450c86f9025e007416b86ec805b1344307402b801e025c04c806300e21b8401686f50dbe01cc37c80970dba003c37b84b90cf2207c4b680eb057a05c40858225043e01a401580b301ba03ca04bc063076900b636f8071005a1b82039c06309aa01cc01686f480e705143ff84e915220ce420f406380c61b84038c00b0d71018e1f380730dea05c4038806310ba13bc10f84d7012e18fa038c0730dea10dc31f806380c601cc37a81710de2003c37b84eb1332087c19f8575028601c4372406380e61bd403184eb09de10dc31f4063801e1bdc36e8063097219ec44186f1040e217403986f502e2089410f84e90cba02cc26c84d701ba02ea039c6f1001e1bdc01686df06fa136c35c86dd034612e433d8883001e1bdc41e8802801f01cc37084b302921be400786b880e70d3c378804500e61bd2022c8fd0162118c02280bf02e2239c112839109d502c62318045017e0eac47e881d13f606a42518a76808b20c40224097812e0aaa051c6c500161dea04dc09f14da0ee2040c1a30101024e50a8756810b054448c406b8e361c9400586bc806b00d43d74061847a0182022c4b3022100ee11e882e806b03443ad40038daa000c26d803505521d7a01ac00b0f65000e01d87dd01261b540d187b30fa2026c3c28035053600ec3ee80930daa068c3d980030e8e05e4042811900d6075c051804509d6126c24b84d706ae090c12680d50f7d011619f8045047e10541b787bf1232275455540a389d213bc26b8044813700ec3ee8925046a19ec40382ad05fa108446340038136021401a80930f66000c035c7df00761f7416f806b0daa0a6c0d187d100421e1204dc09b0e8d000e049874703ae00ec3ee8003099e1ecc37a8349006a05e43b886b30daa03240e981db10ca19e433d835d0b4a213c403809d020e056c208811c806b1d1c049803b0fba1ecc05187df03ae00d400186d500761f7437a83490ee21acc0d180c903a6076c342867b0d0609d429588070c560c0c11e8534806b00ec3ee8093006a1b540d184d70fa209ac022839f097628d427740358e8e024c05187df03ae133c0bc803b0fba1ecc37a87710d661b540d184eb067e0d4c02284e90812064c01a826b073e06f425d86790cf616942b0880702fa0bbc17e80ab847608f423940a38f66028c27882df09c5028e08c80848127028c01d87dd0f66021439780930fa202ac07580c7073e00ec3ee86f5010a1b543ef81d90692032425a81430cf219ec3418823100e18ac1e383c908220e14224872081571ecc3978747010a266c3ef84cf0daa1bd450287bf03b2065c1a480c906c22252051c3b50e5d026e37a81bd0019024e3c6826b024902163af87b300161b5201dc03b0ebe12cc071800f0da900ee36a87d100761bd41a780850bea17fc300852b0126016c3c28407142a20044a387bf11c21cba049c03b069e09e414e81d90f7e1e14511872e810b00ec37a834f010a09e414e87bf118a1e12042c34900b624643c28a150f7d01762e9858080ab12d433d880712a9014e26589ac806710742f6400180aa017404286bf0672019427480330dae1b4400080530db205140704085852201940f2891e80bb0194275405580aa0194154405580aa00cc36b40558da21afc0328a91052613a420b805301ca1b62000c6d100ca13a427583390066000436a805d0d7e024c36c850508ee01aa000c6d700821af4018846306e61b640588001039605d2019c0410986130401986d500aa1b42019c06509d200c423d840108ee00cc10f822514ee02cc04384df0621015602086bd00ca13a4210803108c6060c1cc86d90d7e075c02a4065892e0212019c4eb152206da000c25507d600c434d81050d820194221839f006605fc00084b10d9a24141b0809b0cf21a0c3408823109e059c31585f1026a02ac051814103c1019608286c109e200c403286bd01620b5c04280530d7e029e425823f1431019614c800080670fac01886bd004a081434d86c312520e7c22186790d02208c42785f10a4a1fc4019824700ca173c2e48597084611ac23682d502c9014e00680410d7a00c434d86c30d96014c04986d480a7075c21583eb00a612d411d888a8127069c2788041006205c41128187043d021604980850da9024e365800d09b61afc35c81bd00821af40bc84d50db2075c2af82950da21324018869b0d860d2440e86d702861b1416e80a7148a0274017817d0122024c087811508e6111c11e80cb0781029e2d485a710921a4425a84fb07ba10ec43840858da2003402086bd09b61afc26a86d903ae157c14a80310d361b0c21580530dae01561a784c107be04a420382cf0d89) (ReplayFast.packedGroup 6 0x42c08c814f0e361cd41bb81790eae26f400a4005802a000c0058035001e095436080210aba0324202808d06920014079804b000e1d5c1918213123201a440a801f058a01443148383020e02fa003c04b01e6157404180510112027a002c6c1069201bc1f080c9011a1d34352871b012a0aec25d83030cf21a1433d86830d0208ec11e88230a56201c315808f00ee0bdc4aa84930032002400280ef000d00662988619004e0db402f838280270e7c1f089db047a08ec0bc88030c6200b42b084d3008611ca005c00f001a008401a80cd037e004c01b800b0042004c01a800d0032004c00180330aba008400780cd001a04040828071024e07141ac80b701f205ac2de80290c560b141c340198032028a005c021002600d4007800d037e03340058037806600da005c021002600d4007800b0019010604d80948017000c202800b002900ce25981a500820252005c55d096606fc066800b06921a6c020806b012a2afc4488137038a05541628071090e0f8421080328027003c0068021006a0294215815f0026005405183ed0cd9004e04980130dad029600180e10029026e0798058808f08ec0234033837e033425e86370d0a19ec341815702ba202444380470c5603e411d8851071202bc0194071820203fa020c0f30081008601080d901a615741108071023e0e3c2754073806a0fac00140718442087c06b8146804301cc0104029820a0af42424021804203cc2ae809900520344071812502a601c4273826906fd01c601080f30aba00a4071826100e100a601a86ff004200542ae802909ce03cc1da8089879a1272014c7570132000c2ae80f3067e01c448c85f50c0200a4130812680530cfc02582ed00de0fac2158359023a0e2c507805104860ed41cf846513b61d3c11780288107041c28a404b81e60292010c0150132000c00780350d8201bc1f5808d012a1c6c25d867b100e1a1429580770cf2180404c855d00421d3c05d875700f20bb42d888dd01120d64041833f01721024273809b009502ee18c80d101f60c4a010c06f0aba0082052c0f70271026e16d843880df02343b0404d81820d8c432404381de03a201ac04d016a00d42748043023500d601a875b009a140c1f3874301b2034c26780ed0fa602643e881d90e561b440d181c5016a01bc14984d7082e074c13b8679103e02ec16b849c80df003400780350eb6013428183e70e8606f406c80d3099e03b43e980990fa2076439586d1034607143b682950f5e074c13b86790cf6207c2d2884f100e25b40be896900a60cdc05280f4809b003c07687d3009a201c33d806f0fa21b4404d81d30e55026e07687d312520ed2037c04d100e19ec04d80ed0fa600d43ad808702e2089410f80b301ba012403784b507ba04bc242409b806a1d6c043804d0bfe14ac07687d30aba006c274872b079a127407d86d10f76068c470404d809a00d43ad808701da1f4c3b686af02e2089410f80b30da203743d7804900de0d2448c87bb03b61cac258801b033a026c081812f844604aa026c7af009a03b43e987d112520d2401a875b12321eec16b81350971013607687d30fa200d43ad876d0d5e1a0c315812f0f5e1b4406488d7123223c43c087bb03b61cac0268515056e006a097c3490f5d036606c89e481db00d43ad80ed0282055410f8225016604fc24b855d09b2236426189f3025e280418b8a7682830d3c368800f01da01143e88015027e125c2ae88d913e6110c1ee86890f0104fe022813d89d6131427440ed806a1d6c13c87bb002a1b4405a80450fa2140c0e2834f053a07643c0872b1446180c30288070d2604f427580ed099219fa09ec0450fa20cfc1aa88f1052619fc26b81d1122e049c1c584c28273042c0cc4035840a00d2091c0c9051d044e3c680030fa60fb43c340ff820a048a07cc1bf147a085404c815f000501ee0eb807a81c7034407d8126810305e404040e1808a118c070800b0ec1034e089811100a1025604a86c10d7a068436b409b820603fc242408780fa04042ae81050246049c089811102da014404384eb09d20ce45624087886e0b84241407d81a61364274807d010e05c4112821f01660a2407c848504ce038c04d40f9863a0c943d0409b85ce11f444c805080fb01f404380f90272026c028413982e20ba40598224826f21f425c407d81a61364275833909d2021c1448099008a0a1423c806900fa0c8a069c08701a60a4c16e8437026d01fe465807f1575021e09c84d902e213a4112821f11fe02cc04381c701c604c209cc1f9052610dc46f8137857a178209ac00103460ed439540c386b201f2046c08d002902fe1ac8124811b0d3c061808d0127245c4f9408d811a129409a80c3017e2854456408d826a02fc36080c30e9a1a9438d8095011a024a09ac29d0187030c3a7800d017e1d6c21582350ce218e4293818881871d3c360800d017e04dc38d875b085619c409a86310c02288c06184c2826f1d3c00688690eb604d605f842b0ce218c41df88230cce139450b89448267090c12687f30ead04c62788202825f13c41bd412b89e2083a093c50504390496284821c8247141c10e411f8a16087208ec375043904660fb821c822707cc10e411183e20872085c1fb0439041e0fe821c820b097410e410185f6087207dc4a9043903ce255821c800f001c1cb407b837a)))) (q (q (ReplayFast.packedGroup 5 0x1ad43b9800f04aa052403780350f6a1b5c0058503038a0f9c3a484cf02f206f400981ef0f820bb403c801f0bea24644368979068a08f411689910031007e40f85a50c02065404e817d0616043c0e14013801e06f402b8179000a133c35a8773006a000c215839f01d6004c3e082ed018e160c2d4801d847a08ec09d4013806a06f4001842b04aa0bfc009863110e5004e01a839f000a110c0bc84cf0b4a208c4278013035e149428082ef0122091c1468368803700d400183df073e05e400284cf08560f6402e82310d221a5407785e70bde0182005c00500ae1ad43b9814900de000c01a8349019202143e0800b05ae006c3a484cf03ae06f4026886506ba00742b385f50c4a02842088989005e26bc2d3869102b5007606484cf0692075c432835d009a06f42d2884f005e056c4b4805301420b340bb862703d5006e26d80a680170d24002800300ae1ad43b980350856002c3a484db08fe21cc0da815902c218c431c81c5109e149c2088456801700d400183df073e001421584cf03ae05e40de80eb0252017443282d5059603c433940038006026400580028027133c073400b802a0014005807d002600740028035001e006c0d180c90692021403f800b09660f8425a86830c5607ac1c28359003e1c7c19381cb00da1df200fc2c5000a10140b88871090e087c20a8153025500760058013006a019404384e908422aba00cc1bd01620272005c00f0032004c259800b003a006e06480de8017001405e80c900260d2401a80850eae01fc259839f07c212d433c86850cf61a0c411852b100e220c004862b10ee0e1411e800b012a025c39088bd1409006602780048027000c00281490376011401e8171044a087c1f380b30262012406e400b81920d2429a4009868e10bc0234005801a002408080050aba021c084849c8013157400280350042002c09e855d09d210d400780130aba13a400d842102e2087c069811101fa242409081a300121c7a009c01b0aba13ac19f84e908421b0c34d80010d7a03ec00a86cd0a320bb400986be80171574010813d000a003c00d8021006a01140b88015043e034c08880fd1212016c3c34005804200d4007800b000a1d3c00c86c113ce0052003c00700690066010800b000a00640018105057a04042ae8071024e02dc0b5802909022a0417587530092016419c80cf03fd00660058035001e00143a780210013016c00a40058016003c0068021006a001400a806f0d8200241f5808d003200761da809480330d2403780db0246030c3ab400980de001e2158aae800b002c04686c1000a0104001810502021574038801d024e071405b835900a2) (q (ReplayFast.packedGroup 4 0x10ac16b800103a6068c33c86850cf61a0440f884f00ea220c2f883af022e0e741d1884b0e7a25b44b480d48013002c001846300e612d4342852b00121a6c0d1808a8033001405e86a50012005200bc00308c6002c039810d0069004e18c814a800f002c00380028023000c002803507420392004c00b006a000c215846300e6001425a867b11060eb402a86810be2045c0048679109e0c044ab844512ce00fc22c400b806a000c00b8005029201bc009834f07be0e7c01882790856005400582350ce2119431886390d561da42d28527001e04b400881d907ce0bf43938749069a0062005c017002a00d4002814900de004c1a7839f04f2002c00186a70eca1df400782ed0a0607640e283e70e3e1d242678179018e160c2d480a90039004e00b800b002a006c00989490e3e21a40818a0514ed006e0018017059e0d3c01a8003085600ac0024013802e00140a4806f00161d943bd834f00260f9c3a44017806a002c3c387b5046a000c23181130d6a1dcc002814900de10ac02b80170dee1b5c06c85030582071405687490b52133c0bc81bd005e06b408a801b00f603140b0802305a6019a00dc34d05920a9a00bc7b500161e1c00180350dee279c36b400b80160a74005840711b204fa009c035000600140eb805d002e006a005c00500ae) (ReplayFast.packedGroup 3 0x123412180ca80271cfc0078a43066e0ebc01d80628013001405e80090e36002c0018035120a19ec44183b5000600d421588728013005401a800b000600142318073096605fc04a84b70d0217c433c8601000200c405e874f0856001c14d813300121d5c01c807901960d9c27b890b03ba11b40b086768013002c001846300e612dc33d88830cf2213c00180050016118c039803508560ebc180839d002500060008003001600d421580090e4a2abc1da4009801e002c001846300e600d421584b50cf6220c4038811091e0eba000c019000a002c01280090f561aa4001800b006a10ac5578003000a002c2318073006a))) (q (ReplayFast.packedGroup 2 0x2ac5214007802a002400080b50006002c2318073006a10ac06c85030582071401881a3120a19e433d881f100e220c551800700261cdc040877d05ae0ea40078293066e0ebc01d82950459004e00184630a06071400581a3000a00d44828679103e2a8c33d8883100e0364160807308560a6c0f780130346) (q (ReplayFast.packedGroup 1 0x52000c009000e00040018463001601cc00280350856076428186a10e3a1b7439281c507ce241438c86790cf61a040de85a5100e220c008817d066e) (ReplayFast.packedGroup 0 0x68001002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2229633 : (runProg 6 (evenMask 217) (s2229633,get4 s2229633 0) p2229633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h59 h62 h64 h73 h84 h90 h92 h94 h122 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u75 := (R u74 (R u73 (R u65 Z415 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z418 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z422 65) 73) 74)
  have u10 := (R u74 Z440 74)
  have u76 := (R u90 (R u74 (R u73 Z469 73) 74) 90)
  have u78 := (R u90 (R u74 (R u73 Z472 73) 74) 90)
  have u106 := (R u90 (R u74 (R u73 Z476 73) 74) 90)
  have u18 := (R u82 Z864 82)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have good : Claims4 f s2229633 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1603,Z2690,Z3716⟩,⟨(R Z519 u9 9),(R u37 Z1880 37),(R Z2907 u128 128),Z3862⟩,⟨(R u84 (R u82 Z999 82) 84),Z2183,(R Z3237 u59 59),(R Z4003 u86 86)⟩,⟨Z1344,(R (R Z2456 u44 44) u64 64),Z3519,(R Z4108 u114 114)⟩⟩,⟨⟨Z156,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2753,Z3756⟩,⟨(R Z678 u10 10),(R u37 Z1912 37),(R u121 Z3027 121),Z3905⟩,⟨Z1085,(R (R Z2271 u76 76) u106 106),Z3331,Z4039⟩,⟨Z1401,(R u57 Z2493 57),Z3578,Z4125⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z1763 u66 66) u97 97) u106 106) u114 114),Z2810,Z3787⟩,⟨Z765,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z3945 u76 76)⟩,⟨(R u7 Z1149 7),Z2330,Z3386,Z4058⟩,⟨(R (R Z1523 u26 26) u62 62),Z2610,Z3620,Z4144⟩⟩,⟨⟨(R u7 Z342 7),(R Z1842 u44 44),Z2858,Z3825⟩,⟨(R (R Z810 u76 76) u78 78),Z2053,(R u121 Z3144 121),(R Z3965 u78 78)⟩,⟨Z1198,Z2388,Z3445,Z4076⟩,⟨Z1574,Z2649,Z3666,Z4166⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z1609,Z2700,Z3722⟩,⟨(R (R Z569 u10 10) u44 44),(R u101 Z1891 101),(R u57 Z2923 57),Z3868⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2193 u44 44) u59 59),(R Z3260 u128 128),(R (R Z4008 u86 86) u106 106)⟩,⟨Z1355,(R (R Z2461 u44 44) u64 64),Z3528,Z4113⟩⟩,⟨⟨(R u84 Z186 84),(R u37 (R u1 Z1672 1) 37),Z2765,Z3760⟩,⟨(R u7 Z720 7),(R u101 Z1932 101),(R u121 Z3037 121),(R Z3921 u106 106)⟩,⟨(R Z1098 u18 18),(R u37 Z2278 37),Z3338,Z4043⟩,⟨Z1461,(R u121 Z2525 121),Z3593,Z4131⟩⟩,⟨⟨(R u71 Z321 71),Z1788,Z2817,Z3793⟩,⟨Z771,Z2023,Z3105,(R Z3950 u76 76)⟩,⟨(R u71 Z1167 71),Z2342,Z3397,Z4062⟩,⟨Z1557,(R Z2618 u59 59),Z3645,Z4149⟩⟩,⟨⟨(R u71 Z365 71),Z1852,Z2875,Z3829⟩,⟨(R Z833 u18 18),Z2057,(R (R u126 (R (R Z3206 u94 94) u122 122) 126) u128 128),(R Z3970 u78 78)⟩,⟨(R u84 Z1213 84),Z2404,Z3452,Z4087⟩,⟨Z1583,Z2655,Z3689,Z1583⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),Z1623,(R u37 Z2716 37),Z3742⟩,⟨Z602,(R u101 Z1901 101),(R u57 Z2927 57),Z3882⟩,⟨Z1027,(R (R Z2218 u75 75) u105 105),Z3318,(R Z4012 u86 86)⟩,⟨(R Z1365 u59 59),Z2474,Z3540,Z4117⟩⟩,⟨⟨Z267,Z1723,(R Z2777 u62 62),Z3775⟩,⟨Z728,(R u101 Z1937 101),(R u121 Z3041 121),Z3929⟩,⟨(R Z1102 u18 18),(R u37 Z2287 37),Z3352,Z4047⟩,⟨Z1471,(R Z2564 u18 18),Z3610,(R Z4135 u106 106)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1814 u67 67) u97 97),Z2830,Z3806⟩,⟨Z776,Z2029,(R u57 Z3123 57),(R (R Z3954 u76 76) u114 114)⟩,⟨(R u71 Z1174 71),(R Z2354 u62 62),Z3427,Z4068⟩,⟨Z1562,Z2639,Z3652,(R Z4154 u114 114)⟩⟩,⟨⟨(R u71 Z370 71),Z1867,(R Z2883 u64 64),Z3833⟩,⟨Z935,(R u57 Z2076 57),Z3211,(R (R Z3974 u78 78) u114 114)⟩,⟨(R u84 Z1226 84),Z2414,Z3467,Z4095⟩,⟨Z1588,Z2664,Z3703,Z1588⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1630 u64 64),(R u101 Z2736 101),Z3752⟩,⟨Z662,(R u37 Z1907 37),(R u121 Z2936 121),Z3886⟩,⟨(R Z1049 u5 5),Z2254,Z3322,Z4034⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z2485 u128 128),Z3572,(R Z4121 u114 114)⟩⟩,⟨⟨(R u7 Z304 7),Z1728,(R (R Z2802 u86 86) u114 114),Z3782⟩,⟨Z758,(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R Z3939 u76 76) u78 78)⟩,⟨(R u7 Z1139 7),(R u101 Z2304 101),Z3373,Z4054⟩,⟨Z1502,Z2594,Z3616,Z4140⟩⟩,⟨⟨(R u7 Z338 7),Z1822,Z2839,Z3820⟩,⟨Z804,Z2034,(R u126 (R u121 Z3137 121) 126),(R Z3959 u76 76)⟩,⟨Z1186,Z2382,Z3434,Z4072⟩,⟨Z1568,Z2644,Z3658,Z4159⟩⟩,⟨⟨Z503,(R u37 Z1873 37),Z2888,Z3858⟩,⟨(R u84 Z950 84),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R Z3232 u59 59) u64 64),(R Z3979 u78 78)⟩,⟨(R u57 Z1248 57),Z2427,Z3501,Z4104⟩,⟨Z1595,(R u84 Z2680 84),Z3710,Z1595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1605,(R u84 Z2691 84),Z3718⟩,⟨Z554,(R u37 Z1885 37),(R Z2909 u128 128),Z3863⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2185,Z3257,(R Z4005 u86 86)⟩,⟨Z1347,(R Z2457 u44 44),Z3522,Z4109⟩⟩,⟨⟨Z159,(R (R Z1657 u92 92) u128 128),Z2754,Z3757⟩,⟨Z705,(R u37 Z1913 37),(R u121 Z3028 121),Z3907⟩,⟨Z1091,(R (R Z2272 u76 76) u106 106),Z3333,Z4040⟩,⟨Z1404,(R u57 Z2497 57),Z3579,Z4126⟩⟩,⟨⟨(R u7 Z316 7),Z1765,Z2811,Z3789⟩,⟨Z768,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z3946 u76 76)⟩,⟨Z1151,Z2333,Z3388,(R Z4059 u114 114)⟩,⟨(R (R Z1525 u26 26) u62 62),Z2613,Z3632,Z4146⟩⟩,⟨⟨(R u7 Z343 7),(R Z1844 u44 44),Z2859,Z3826⟩,⟨(R u1 Z823 1),Z2054,(R u121 Z3149 121),(R Z3966 u78 78)⟩,⟨Z1202,Z2392,Z3446,Z4078⟩,⟨Z1580,Z2650,Z3668,Z1580⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1611,(R u37 Z2703 37),Z3724⟩,⟨(R (R Z570 u10 10) u44 44),(R u101 Z1892 101),(R u57 Z2924 57),Z3875⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2194 u44 44) u59 59),(R Z3261 u128 128),(R Z4009 u86 86)⟩,⟨Z1358,Z2462,Z3530,(R Z4114 u106 106)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R u37 (R u1 Z1677 1) 37),Z2766,Z3762⟩,⟨(R u7 Z722 7),(R u101 Z1933 101),(R u121 Z3038 121),Z3923⟩,⟨(R Z1099 u18 18),(R u37 Z2281 37),Z3339,(R Z4044 u114 114)⟩,⟨Z1467,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3596,(R Z4132 u106 106)⟩⟩,⟨⟨(R u71 Z330 71),Z1791,Z2821,Z3801⟩,⟨Z773,Z2025,(R u57 Z3116 57),(R (R Z3951 u76 76) u106 106)⟩,⟨(R u71 Z1169 71),Z2344,Z3422,Z4064⟩,⟨Z1558,(R Z2619 u59 59),Z3647,Z4150⟩⟩,⟨⟨(R u71 Z367 71),Z1862,(R Z2880 u64 64),Z3830⟩,⟨Z917,Z2059,(R (R u126 (R (R Z3207 u94 94) u122 122) 126) u128 128),(R (R Z3971 u78 78) u106 106)⟩,⟨(R u84 Z1215 84),Z2406,Z3454,Z4089⟩,⟨Z1584,Z2658,Z3690,Z1584⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1627,Z2722,Z3743⟩,⟨Z609,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2928 57),Z3883⟩,⟨Z1028,(R (R Z2219 u75 75) u105 105),Z3319,(R Z4013 u86 86)⟩,⟨(R Z1366 u59 59),Z2479,Z3545,Z4118⟩⟩,⟨⟨(R Z269 u5 5),Z1724,(R Z2778 u62 62),Z3776⟩,⟨(R u71 Z739 71),(R u101 Z1939 101),Z3052,Z3931⟩,⟨Z1129,(R u37 Z2290 37),Z3353,Z4049⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z2565 u18 18) u58 58),Z3613,(R Z4136 u106 106)⟩⟩,⟨⟨Z334,(R (R Z1817 u67 67) u97 97),Z2833,Z3809⟩,⟨Z777,Z2030,(R u57 Z3124 57),(R Z3955 u76 76)⟩,⟨(R u71 Z1175 71),(R u126 Z2358 126),Z3430,Z4069⟩,⟨Z1563,Z2641,Z3653,(R Z4155 u114 114)⟩⟩,⟨⟨Z386,Z1868,(R Z2884 u64 64),Z3835⟩,⟨(R Z938 u20 20),(R Z2086 u9 9),Z3225,(R Z3975 u78 78)⟩,⟨(R u84 Z1227 84),Z2415,Z3477,Z4097⟩,⟨Z1589,(R Z2673 u20 20),Z3704,Z1589⟩⟩⟩,⟨⟨⟨Z141,(R Z1631 u64 64),(R u101 Z2738 101),Z3753⟩,⟨Z668,(R u37 Z1908 37),(R u121 Z2939 121),(R Z3895 u76 76)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2255,Z3324,Z4035⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R Z2487 u128 128),Z3574,Z4122⟩⟩,⟨⟨(R u7 Z305 7),Z1729,Z2806,Z3783⟩,⟨Z759,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3076 u44 44) u58 58) u59 59),(R (R Z3941 u76 76) u86 86)⟩,⟨(R u7 Z1145 7),(R u101 Z2310 101),Z3382,Z4055⟩,⟨Z1503,Z2597,Z3617,(R Z4141 u114 114)⟩⟩,⟨⟨(R u7 Z339 7),Z1824,Z2841,Z3821⟩,⟨(R (R Z805 u76 76) u78 78),Z2048,(R u126 (R u121 Z3138 121) 126),(R (R Z3961 u78 78) u86 86)⟩,⟨Z1191,Z2383,Z3437,(R Z4073 u114 114)⟩,⟨Z1569,Z2645,Z3661,Z4161⟩⟩,⟨⟨Z512,(R u37 Z1875 37),Z2898,Z3859⟩,⟨(R u84 Z952 84),(R (R Z2142 u10 10) u58 58),(R (R Z3233 u59 59) u64 64),(R Z4000 u86 86)⟩,⟨(R u57 Z1250 57),Z2432,Z3503,(R Z4105 u106 106)⟩,⟨Z1597,Z2681,Z3712,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1606,(R u84 Z2692 84),Z3719⟩,⟨Z563,(R u37 (R Z1888 u5 5) 37),(R Z2910 u128 128),Z3864⟩,⟨(R u84 Z1002 84),Z2188,(R Z3258 u128 128),(R Z4006 u86 86)⟩,⟨Z1349,(R (R Z2458 u44 44) u64 64),Z3524,Z4110⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2757,Z3758⟩,⟨(R u7 Z710 7),(R u37 Z1914 37),(R u121 Z3029 121),Z3909⟩,⟨Z1092,(R (R Z2273 u76 76) u106 106),Z3335,(R Z4041 u106 106)⟩,⟨Z1413,(R u57 Z2499 57),Z3589,Z4127⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1773,Z2813,Z3791⟩,⟨Z769,Z2011,(R (R Z3102 u92 92) u122 122),(R Z3948 u76 76)⟩,⟨(R u71 Z1163 71),Z2336,Z3390,Z4060⟩,⟨Z1553,(R Z2615 u59 59),Z3633,(R Z4147 u114 114)⟩⟩,⟨⟨(R u7 Z344 7),Z1849,Z2862,Z3827⟩,⟨(R u1 Z825 1),Z2055,(R u121 Z3150 121),(R Z3968 u78 78)⟩,⟨(R Z1203 u20 20),Z2394,Z3449,Z4079⟩,⟨Z1581,Z2652,Z3670,Z1581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1614,(R u37 Z2710 37),Z3733⟩,⟨(R Z571 u44 44),(R u101 Z1895 101),(R u57 Z2925 57),Z3880⟩,⟨Z1023,(R (R Z2195 u44 44) u59 59),(R Z3262 u128 128),(R Z4010 u86 86)⟩,⟨(R Z1363 u59 59),Z2463,Z3531,(R Z4115 u106 106)⟩⟩,⟨⟨Z261,(R u37 (R u1 Z1678 1) 37),Z2769,Z3763⟩,⟨(R u7 Z723 7),(R u101 Z1934 101),(R u121 Z3039 121),Z3925⟩,⟨Z1100,(R u37 Z2284 37),Z3341,Z4045⟩,⟨Z1469,(R Z2562 u58 58),Z3599,(R Z4133 u106 106)⟩⟩,⟨⟨(R u71 Z331 71),Z1799,Z2824,Z3803⟩,⟨Z774,Z2026,(R u57 Z3117 57),(R Z3952 u76 76)⟩,⟨(R u71 Z1171 71),Z2347,Z3424,Z4065⟩,⟨Z1559,(R Z2620 u59 59),Z3649,Z4152⟩⟩,⟨⟨(R u71 Z368 71),Z1865,(R Z2881 u64 64),Z3831⟩,⟨Z930,(R u57 Z2067 57),(R u126 (R (R Z3209 u94 94) u122 122) 126),(R Z3972 u78 78)⟩,⟨Z1217,Z2408,Z3455,(R Z4091 u114 114)⟩,⟨Z1585,Z2659,Z3696,Z1585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1628 u64 64),(R u101 Z2729 101),Z3746⟩,⟨(R (R Z621 u5 5) u9 9),Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3884⟩,⟨Z1032,(R (R Z2220 u75 75) u105 105),Z3320,(R Z4014 u86 86)⟩,⟨(R Z1367 u59 59),(R Z2482 u128 128),Z3550,Z4119⟩⟩,⟨⟨(R Z270 u5 5),Z1726,(R u126 Z2781 126),Z3778⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1962 7) 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3933⟩,⟨(R u7 Z1135 7),(R u37 Z2291 37),Z3359,Z4050⟩,⟨(R (R (R Z1496 u77 77) u89 89) u94 94),(R (R Z2566 u18 18) u58 58),Z3614,(R Z4137 u106 106)⟩⟩,⟨⟨(R u7 Z335 7),Z1818,Z2834,Z3810⟩,⟨Z778,Z2031,(R u126 (R u121 Z3132 121) 126),(R Z3956 u76 76)⟩,⟨Z1182,(R u126 Z2369 126),Z3432,(R Z4070 u106 106)⟩,⟨Z1565,Z2642,Z3654,(R Z4157 u114 114)⟩⟩,⟨⟨Z499,Z1869,(R Z2885 u64 64),Z3837⟩,⟨(R Z940 u20 20),(R (R Z2138 u44 44) u58 58),Z3226,(R Z3976 u78 78)⟩,⟨Z1228,Z2418,Z3483,Z4101⟩,⟨Z1592,Z2678,Z3707,Z1592⟩⟩⟩,⟨⟨⟨Z152,(R Z1632 u64 64),(R u101 Z2742 101),Z3754⟩,⟨(R Z673 u10 10),(R u37 Z1909 37),(R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122),(R Z3897 u78 78)⟩,⟨Z1079,Z2257,Z3327,Z4036⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),Z2488,Z3575,Z4123⟩⟩,⟨⟨(R u7 Z306 7),Z1732,Z2807,Z3784⟩,⟨Z762,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z3943 u76 76)⟩,⟨(R u7 Z1146 7),(R (R Z2325 u77 77) u105 105),Z3384,(R Z4056 u106 106)⟩,⟨Z1508,Z2600,Z3618,Z4142⟩⟩,⟨⟨(R u7 Z340 7),Z1831,Z2855,Z3823⟩,⟨(R (R Z806 u76 76) u78 78),Z2049,(R u121 Z3142 121),(R Z3963 u78 78)⟩,⟨Z1196,Z2385,Z3439,Z4074⟩,⟨Z1571,Z2647,Z3663,Z4162⟩⟩,⟨⟨(R Z514 u9 9),(R u37 Z1876 37),Z2901,Z3860⟩,⟨(R (R Z969 u67 67) u81 81),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R Z3234 u59 59) u64 64),(R Z4001 u86 86)⟩,⟨(R u57 Z1253 57),Z2435,Z3505,Z4106⟩,⟨Z1598,(R u84 Z2682 84),Z3713,Z1598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1608,(R u84 Z2693 84),Z3721⟩,⟨(R (R Z568 u10 10) u44 44),(R u101 Z1889 101),(R Z2911 u128 128),Z3866⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2191 u44 44) u59 59),(R Z3259 u128 128),(R Z4007 u86 86)⟩,⟨Z1353,(R (R Z2460 u44 44) u64 64),Z3527,Z4111⟩⟩,⟨⟨(R Z164 u20 20),(R u37 (R u1 Z1666 1) 37),Z2760,Z3759⟩,⟨(R u7 Z716 7),Z1931,(R u121 Z3036 121),Z3915⟩,⟨(R Z1097 u18 18),(R (R Z2275 u76 76) u106 106),Z3337,Z4042⟩,⟨Z1447,(R u57 Z2503 57),Z3591,Z4130⟩⟩,⟨⟨(R u71 Z320 71),Z1787,Z2815,Z3792⟩,⟨Z770,Z2022,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z3949 u76 76)⟩,⟨(R u71 Z1165 71),Z2340,Z3394,Z4061⟩,⟨Z1554,(R Z2616 u59 59),Z3644,Z4148⟩⟩,⟨⟨Z360,Z1851,Z2869,Z3828⟩,⟨(R u1 Z828 1),Z2056,(R (R u126 (R Z3205 u122 122) 126) u128 128),(R Z3969 u78 78)⟩,⟨(R Z1205 u20 20),Z2401,Z3451,(R Z4085 u106 106)⟩,⟨Z1582,Z2653,Z3674,Z1582⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1620,(R u37 Z2712 37),Z3741⟩,⟨(R (R Z572 u10 10) u44 44),(R u101 Z1896 101),(R u57 Z2926 57),Z3881⟩,⟨Z1025,(R Z2217 u105 105),Z3263,(R (R Z4011 u86 86) u114 114)⟩,⟨(R Z1364 u59 59),Z2465,Z3534,Z4116⟩⟩,⟨⟨Z264,Z1712,Z2772,Z3764⟩,⟨(R u7 Z725 7),(R u101 Z1936 101),(R u121 Z3040 121),(R Z3927 u114 114)⟩,⟨(R Z1101 u18 18),(R u37 Z2285 37),Z3351,Z4046⟩,⟨Z1470,(R (R Z2563 u18 18) u58 58),Z3604,(R (R Z4134 u106 106) u114 114)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1813 u67 67) u97 97),Z2829,Z3805⟩,⟨Z775,Z2028,(R u57 Z3118 57),(R Z3953 u76 76)⟩,⟨(R u71 Z1172 71),(R Z2353 u62 62),Z3425,Z4067⟩,⟨Z1560,Z2633,Z3651,(R Z4153 u114 114)⟩⟩,⟨⟨(R u71 Z369 71),Z1866,Z2882,Z3832⟩,⟨Z932,(R u57 Z2070 57),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z3973 u78 78)⟩,⟨(R u84 Z1225 84),Z2411,Z3458,Z4093⟩,⟨Z1586,Z2661,Z3699,Z1586⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1629 u64 64),(R u101 Z2732 101),Z3750⟩,⟨(R (R Z625 u5 5) u9 9),(R u37 Z1906 37),(R u121 Z2935 121),Z3885⟩,⟨(R Z1044 u5 5),(R (R Z2222 u75 75) u105 105),Z3321,(R Z4016 u86 86)⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),(R Z2484 u128 128),Z3551,(R Z4120 u114 114)⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),Z1727,(R u126 Z2793 126),Z3780⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3074 u58 58) u59 59) u64 64),Z3937⟩,⟨(R u7 Z1137 7),Z2299,Z3372,Z4053⟩,⟨(R (R (R Z1498 u77 77) u89 89) u94 94),(R (R Z2567 u18 18) u58 58),Z3615,(R Z4139 u106 106)⟩⟩,⟨⟨(R u7 Z336 7),Z1819,Z2837,Z3816⟩,⟨Z794,Z2033,(R u126 (R u121 Z3136 121) 126),(R Z3957 u76 76)⟩,⟨Z1184,(R (R Z2377 u78 78) u106 106),Z3433,Z4071⟩,⟨Z1566,Z2643,Z3656,Z4158⟩⟩,⟨⟨Z500,Z1870,Z2886,Z3854⟩,⟨(R u84 Z948 84),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3231,(R Z3977 u78 78)⟩,⟨(R Z1232 u86 86),Z2420,Z3500,Z4103⟩,⟨Z1594,Z2679,Z3708,Z1594⟩⟩⟩,⟨⟨⟨Z154,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u101 Z2745 101),Z3755⟩,⟨(R Z675 u10 10),(R u37 Z1910 37),(R u121 Z3026 121),(R Z3901 u86 86)⟩,⟨Z1080,Z2266,Z3328,Z4038⟩,⟨Z1400,(R u57 Z2490 57),Z3577,Z4124⟩⟩,⟨⟨(R u7 Z314 7),Z1735,Z2808,Z3786⟩,⟨Z764,(R u101 (R u71 Z1997 71) 101),(R (R Z3099 u122 122) u128 128),(R Z3944 u76 76)⟩,⟨(R u7 Z1148 7),Z2329,Z3385,Z4057⟩,⟨Z1514,Z2601,Z3619,Z4143⟩⟩,⟨⟨(R u7 Z341 7),(R Z1839 u44 44),Z2856,Z3824⟩,⟨(R (R Z807 u76 76) u78 78),Z2050,(R u121 Z3143 121),(R Z3964 u78 78)⟩,⟨Z1197,Z2386,Z3443,Z4075⟩,⟨Z1572,Z2648,Z3665,Z4164⟩⟩,⟨⟨(R Z515 u9 9),(R u37 Z1879 37),(R Z2906 u128 128),Z3861⟩,⟨(R u84 (R u82 Z997 82) 84),Z2170,(R (R Z3236 u59 59) u64 64),(R Z4002 u86 86)⟩,⟨Z1341,Z2437,Z3506,Z4107⟩,⟨Z1600,(R u84 Z2683 84),Z3715,Z1600⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2229633 ok2229633)
