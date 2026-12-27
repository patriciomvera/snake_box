import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117661971955796) (lf 57349) (lf 57349)) (lf 135252682399894) (lf 123709890977949) (lf 3359011)) (node (lf 115459056910484) (lf 35738356260913) (lf 13208337187768711561254) (lf 3359063)) (node (lf 6375596055) (lf 876623) (lf 16174948529) (lf 14227767303)) (node (lf 59926672416811) (lf 972894631594852500) (lf 2089201) (lf 125356540198966))) (node (node (node (lf 581639) (lf 136354475212896) (lf 581639) (lf 581639)) (lf 1548349) (lf 53332690001951) (lf 3506487)) (node (lf 30238650343447) (lf 1613893) (lf 16175145191) (lf 3490145)) (node (lf 106113677861009) (lf 5167947789) (lf 16712130791) (lf 13892780056)) (node (lf 130304812916909) (lf 123709622509781) (lf 3227907) (lf 136351925076026))) (node (node (lf 9887797121271134789636) (lf 12684992669) (lf 15101304993) (lf 3473729)) (node (lf 1261038683667218452) (lf 125358554316997) (lf 15906726115) (lf 3285391)) (node (lf 56628540203047) (lf 1712209) (lf 136905708339416) (lf 13892812828)) (node (lf 35737416622125) (lf 136903761928345) (lf 3178765) (lf 14362001475))) (node (node (lf 1187857) (lf 69823216705567) (lf 13134568226422340206628) (lf 3244363)) (node (lf 12550643867) (lf 57729796874249) (lf 16175177933) (lf 3219847)) (node (lf 127555161342088) (lf 14698586323) (lf 16846135485) (lf 117659287601196)) (node (lf 1343636) (lf 14832853147) (lf 3277079) (lf 14227767375)))) (node (node (node (node (lf 872488965) (lf 16107864148) (lf 872488965) (lf 872488965)) (lf 66524279136281) (lf 15101305037) (lf 3260711)) (node (lf 46731190509573) (lf 1441187619047702584) (lf 9076870068535266394278) (lf 3359067)) (node (lf 10805829783) (lf 1794253) (lf 1007667) (lf 15435874311)) (node (lf 59926672416805) (lf 1540282755446358086) (lf 2040049) (lf 139650191573046))) (node (node (node (lf 40133852274697) (lf 136354743648356) (lf 40133852274697) (lf 40133852274697)) (lf 35738221912093) (lf 105785658223678075989245982) (lf 3391803)) (node (lf 10256632915856673923078) (lf 55530236715013) (lf 16175145189) (lf 3391845)) (node (lf 2617548835) (lf 14832738501) (lf 17114783959) (lf 125354526933016)) (node (lf 4228243495) (lf 123709622509721) (lf 3326211) (lf 12885549120))) (node (node (lf 253969) (lf 1564735) (lf 6778806307) (lf 3178821)) (node (lf 119307817394313) (lf 98531217785703672605851654) (lf 15772442795) (lf 3359091)) (node (lf 12282355879) (lf 12396576851988690042896) (lf 8523833403) (lf 125354795368476)) (node (lf 16174686383) (lf 6376104027) (lf 3211535) (lf 16643981379))) (node (node (lf 5435957257) (lf 106115691405487) (lf 1062977070778040516) (lf 3457357)) (node (lf 1286173) (lf 12101532530700077006856) (lf 1957999) (lf 3408255)) (node (lf 32438613270563) (lf 1744981) (lf 137454792966332) (lf 16107536428)) (node (lf 34638441930775) (lf 16846119067) (lf 3424537) (lf 15033172047)))) (node (node (node (node (lf 4630618117) (lf 125358687682646) (lf 4630618117) (lf 4630618117)) (lf 34638576050203) (lf 14832803997) (lf 3440941)) (node (lf 14295441557) (lf 106115691421873) (lf 9076870067985174806694) (lf 3162463)) (node (lf 14966579355) (lf 1925339) (lf 2056439) (lf 85772107743256)) (node (lf 59927477723173) (lf 119311441649815) (lf 1974465) (lf 12482895930))) (node (node (node (lf 110511187435657) (lf 139653412798566) (lf 110511187435657) (lf 110511187435657)) (lf 12685107357) (lf 9371954918371161129118) (lf 3195197)) (node (lf 12282175639) (lf 97926090784102505085681668) (lf 16712016073) (lf 3408231)) (node (lf 1351717) (lf 663631) (lf 16577650871) (lf 139648178307096)) (node (lf 11879702695) (lf 123709622493385) (lf 3449251) (lf 123158187999296))) (node (node (lf 647215) (lf 69823350956091) (lf 15772459235) (lf 3260743)) (node (lf 972865490711134344) (lf 126457663258823) (lf 59930162339885) (lf 3375481)) (node (lf 11879637157) (lf 132505178546321) (lf 2056427) (lf 139648446742556)) (node (lf 8855301943827497320592) (lf 6376087635) (lf 3326223) (lf 116561655005256))) (node (node (lf 14026940553) (lf 105015911309487) (lf 1062977070777794724) (lf 3195219)) (node (lf 10478164998020038606860) (lf 119310502109321) (lf 13503516619794991923246) (lf 3539327)) (node (lf 102816082665643) (lf 1531274456545771588) (lf 69826438225983) (lf 105565330604086)) (node (lf 11437260579666835947542) (lf 53332555816989) (lf 3277083) (lf 15435874383)))) (node (node (node (node (lf 78582687194285503361908741) (lf 139652339056726) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 94905178124558541550600218) (lf 53332690034775) (lf 3359031)) (node (lf 117108525703317) (lf 565315) (lf 66527500755017) (lf 3342687)) (node (lf 88521357631641) (lf 6241787981) (lf 2056403) (lf 105563317338136)) (node (lf 90673421238059478307651596) (lf 9076798002144061571222) (lf 1144050660901912768) (lf 123157785346106))) (node (node (lf 24740957888517) (lf 12685107357) (lf 193520556818524) (lf 3350935)) (node (lf 12282224791) (lf 125908377215173) (lf 7449960547) (lf 3457387)) (node (lf 1876133) (lf 1712335) (lf 206716307046456) (lf 105563585773596)) (node (lf 16040452267) (lf 136903762026649) (lf 3383707) (lf 136352327729216))) (node (node (lf 1695889) (lf 69823350956079) (lf 57731139264581) (lf 3457353)) (node (lf 50031738724379) (lf 40136939708425) (lf 15906726061) (lf 3473785)) (node (lf 15637717129) (lf 6107603027) (lf 16846250171) (lf 11543273516)) (node (lf 12684927125) (lf 104576584825608357357961242) (lf 3227925) (lf 126457259802696))) (node (node (lf 1237141) (lf 9371810785588751483038) (lf 61029942616103) (lf 3424597)) (node (lf 8117414155484147122316) (lf 8560262142083443753096) (lf 132507192058031) (lf 12214255623)) (node (lf 1417261) (lf 1531274456545656852) (lf 1720444884026638398) (lf 13893025846)) (node (lf 105015642742935) (lf 53332555702301) (lf 3473693) (lf 16643981391))))) (node (node (node (node (node (lf 286725) (lf 123159530176596) (lf 286725) (lf 286725)) (lf 135252212498582) (lf 14832853205) (lf 3457315)) (node (lf 1220629) (lf 35738356228145) (lf 13208364209366475784230) (lf 3424599)) (node (lf 6375858207) (lf 876635) (lf 8892402629997261095088) (lf 14362001415)) (node (lf 59926403964965) (lf 990909030104334484) (lf 2089185) (lf 126456051843126))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 35738222026797) (lf 69825498701855) (lf 3211577)) (node (lf 47830836387863) (lf 46734412161093) (lf 16712016103) (lf 3514795)) (node (lf 123705863905425) (lf 7315628109) (lf 16712130775) (lf 116558433779736)) (node (lf 8707709976289488486564) (lf 119311441764553) (lf 3252619) (lf 139650460008506))) (node (node (lf 95118293082253) (lf 1548461) (lf 1859683) (lf 3506497)) (node (lf 1261038683667218440) (lf 1630279) (lf 15906726059) (lf 3309935)) (node (lf 10846928735012479320070) (lf 53331750395977) (lf 2056315) (lf 116558702215196)) (node (lf 35737416605713) (lf 9150593986187843240136) (lf 3195149) (lf 15301640259))) (node (node (lf 1140957193) (lf 69823216672815) (lf 13134550210374361710628) (lf 3260747)) (node (lf 120409073885339) (lf 12101532530700077023300) (lf 16175177901) (lf 3416479)) (node (lf 127555161325704) (lf 1745107) (lf 1941693) (lf 123156845821996)) (node (lf 12617810068) (lf 14967070931) (lf 3293463) (lf 14228774996)))) (node (node (node (node (lf 1409359877) (lf 136353669906516) (lf 1409359877) (lf 1409359877)) (lf 66524816023577) (lf 123709890863261) (lf 3309863)) (node (lf 1243039678253408260) (lf 1441187619047702576) (lf 8781695141208057757862) (lf 3195229)) (node (lf 12819112095) (lf 1925325) (lf 811091) (lf 1966087)) (node (lf 59927477755949) (lf 1540282755446358038) (lf 2040033) (lf 105565599039546))) (node (node (node (lf 9739988966106397196292) (lf 139653278580836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1423171021246398492) (lf 140202833862871) (lf 3440955)) (node (lf 10256777031044749778950) (lf 55531042086981) (lf 16712016101) (lf 3424613)) (node (lf 2886000675) (lf 15906480325) (lf 17114783927) (lf 126454038577176)) (node (lf 7449468967) (lf 136903762043081) (lf 3350935) (lf 13893107776))) (node (node (lf 385041) (lf 35738356244535) (lf 6913024035) (lf 3195205)) (node (lf 720660063086346376) (lf 98531217821735768159698950) (lf 9224444023324234498218) (lf 3391859)) (node (lf 15503581351) (lf 12396644407632502292496) (lf 8255266875) (lf 126454307012636)) (node (lf 16174686381) (lf 6241869907) (lf 3244303) (lf 17046683715))) (node (node (lf 5436219409) (lf 106115691372719) (lf 1062977070778040484) (lf 3178833)) (node (lf 10478020865789331144716) (lf 119310502125765) (lf 69826438324327) (lf 3441023)) (node (lf 58826892337187) (lf 51132995625029) (lf 2089087) (lf 136350985551916)) (node (lf 34638307680279) (lf 9224371956933029675162) (lf 3490073) (lf 15034081376)))) (node (node (node (node (lf 2483200005) (lf 126458199326806) (lf 2483200005) (lf 2483200005)) (lf 94902964506261946789871642) (lf 14832738461) (lf 3457325)) (node (lf 1286293) (lf 12953575613) (lf 1908841) (lf 3211615)) (node (lf 12819095703) (lf 128657491869900) (lf 2023651) (lf 94568200896536)) (node (lf 59926403915789) (lf 135804653068487) (lf 1843393) (lf 13893058618))) (node (node (node (lf 13490069641) (lf 16644964472) (lf 13490069641) (lf 13490069641)) (lf 1548475) (lf 1843297) (lf 3244349)) (node (lf 14429659287) (lf 97926681079912863791333380) (lf 1925227) (lf 3424615)) (node (lf 55528357404707) (lf 647239) (lf 9372063017957162926262) (lf 94568469331996)) (node (lf 12819243183) (lf 123709622493337) (lf 3482023) (lf 125357211287616))) (node (node (lf 9961593105864873607174) (lf 35738356211759) (lf 15772475619) (lf 3342663)) (node (lf 972865490711117960) (lf 126458200178887) (lf 1639370194860736556) (lf 3408249)) (node (lf 11208532105) (lf 8855446076609906966672) (lf 2056411) (lf 100067101294636)) (node (lf 3959873587) (lf 8255168603) (lf 3440913) (lf 117661166649416))) (node (node (lf 14027071633) (lf 140200551866551) (lf 1892455) (lf 3293523)) (node (lf 10478164998020038557708) (lf 8560226109437932765320) (lf 13503584176538449985582) (lf 10200743943)) (node (lf 129205167038635) (lf 1531274456545771540) (lf 1720444884832075870) (lf 12214362166)) (node (lf 11437233557518980268054) (lf 51133398294557) (lf 3326235) (lf 15436734566)))) (node (node (node (node (lf 73735) (lf 125359358771296) (lf 73735) (lf 73735)) (lf 1126004373065261226) (lf 69825498701915) (lf 3408183)) (node (lf 14295441557) (lf 581699) (lf 66527500738633) (lf 3375457)) (node (lf 106113677910169) (lf 7315529805) (lf 1859795) (lf 10201096216)) (node (lf 90673421238057828838834188) (lf 9076770979996205891734) (lf 3187075) (lf 125356808634426))) (node (node (lf 42334217805837) (lf 12953559213) (lf 1585320401457348688) (lf 3375425)) (node (lf 14429905047) (lf 125908377247941) (lf 8255299691) (lf 3309933)) (node (lf 15369347237) (lf 1695943) (lf 25233924152) (lf 10469531676)) (node (lf 12819226791) (lf 136904298930377) (lf 3178761) (lf 139650862661696))) (node (node (lf 1695903) (lf 69823350956063) (lf 57731139018789) (lf 3490121)) (node (lf 1270064574955225115) (lf 44535120453641) (lf 16175177957) (lf 3506553)) (node (lf 96768164659336) (lf 6107619411) (lf 16846119099) (lf 109962706092076)) (node (lf 12617810068) (lf 14967087323) (lf 3326229) (lf 16107765832))) (node (node (lf 1269909) (lf 9371810785588483047582) (lf 61029808136231) (lf 3473749)) (node (lf 2080595991) (lf 647245) (lf 9372022478413690945710) (lf 12482723847)) (node (lf 26941055131685) (lf 121510599237843) (lf 17114718399) (lf 116560447045686)) (node (lf 135802505322663) (lf 51132995575837) (lf 3490077) (lf 16644694136))))) (node (node (node (node (node (lf 548869) (lf 125358553464916) (lf 548869) (lf 548869)) (lf 35737953558553) (lf 14832853149) (lf 3211559)) (node (lf 46731190542357) (lf 11806208975238779568176) (lf 135805189808295) (lf 3473751)) (node (lf 10551960982613777399830) (lf 12175328519692063703106) (lf 1007715) (lf 15033171975)) (node (lf 33538393350181) (lf 990910679573102740) (lf 2089153) (lf 16107618358))) (node (node (node (lf 13745036271621) (lf 126459138850916) (lf 13745036271621) (lf 13745036271621)) (lf 35738222026781) (lf 69825364451415) (lf 3309881)) (node (lf 47832447000599) (lf 55530505183301) (lf 15638257865) (lf 3539297)) (node (lf 123708011454617) (lf 100344827939109294114897932) (lf 16712130743) (lf 117657945423896)) (node (lf 7449485359) (lf 136903762043093) (lf 3285391) (lf 12885450816))) (node (node (lf 112711552966797) (lf 1548445) (lf 6913040483) (lf 3522881)) (node (lf 1261038683667202056) (lf 56630687899719) (lf 16040943843) (lf 3342703)) (node (lf 10847144907794593103878) (lf 53331750395921) (lf 8523833451) (lf 117658213859356)) (node (lf 1369121227842879504) (lf 9150593986187843141784) (lf 3260685) (lf 15435874371))) (node (node (lf 5435957261) (lf 69823216672799) (lf 13134568224772871192612) (lf 3293515)) (node (lf 12550660251) (lf 12101424440460528091144) (lf 15906676941) (lf 3359103)) (node (lf 1400875) (lf 14698602707) (lf 1810621) (lf 125355869110316)) (node (lf 1499191) (lf 14967070875) (lf 3326231) (lf 14362001487)))) (node (node (node (node (lf 2483101701) (lf 139652204838996) (lf 2483101701) (lf 2483101701)) (lf 1405158271937331224) (lf 15101304989) (lf 3326247)) (node (lf 10537345173) (lf 1441187619047669808) (lf 9076843046387410583718) (lf 3244381)) (node (lf 14966595743) (lf 1794255) (lf 679987) (lf 16643981319)) (node (lf 59926672416781) (lf 1540278906820018198) (lf 2040001) (lf 12482797626))) (node (node (node (lf 9740205138888510980100) (lf 16108011622) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12953559227) (lf 140202699612375) (lf 3506491)) (node (lf 10256777044239291965446) (lf 46734412128261) (lf 15638241481) (lf 3457381)) (node (lf 3422871587) (lf 13758931085) (lf 16577781975) (lf 16107372568)) (node (lf 7449600047) (lf 119311441666201) (lf 3416479) (lf 116561118134336))) (node (node (lf 647185) (lf 35738356244527) (lf 7181459491) (lf 3211591)) (node (lf 972865490711134356) (lf 127008023060679) (lf 1941613) (lf 3506547)) (node (lf 15503646887) (lf 132505178579145) (lf 8255135803) (lf 16107405340)) (node (lf 12953460881) (lf 8255152219) (lf 3260687) (lf 13422420040))) (node (node (lf 10035389090457605734408) (lf 106115691372703) (lf 1044961022799544484) (lf 3211601)) (node (lf 10478164980977407000588) (lf 119311039013063) (lf 69826438324271) (lf 3473791)) (node (lf 58827831877675) (lf 46734814781461) (lf 69827243663455) (lf 139649520484396)) (node (lf 34638307581975) (lf 1810525) (lf 3522841) (lf 15301640271)))) (node (node (node (node (lf 4630683653) (lf 16107880534) (lf 4630683653) (lf 4630683653)) (lf 94905178124558541550665770) (lf 8265136760400524181660) (lf 3522861)) (node (lf 1745045) (lf 12953575585) (lf 66527500755045) (lf 3277151)) (node (lf 14966579351) (lf 1679437) (lf 2023635) (lf 100065759117336)) (node (lf 90671650296583557193433100) (lf 9076798002144061571270) (lf 16712081633) (lf 116560715481146))) (node (node (node (lf 13490135177) (lf 17047617662) (lf 13490135177) (lf 13490135177)) (lf 103916399599773) (lf 53332690051153) (lf 3277117)) (node (lf 100615985504407) (lf 117111747322053) (lf 7449976939) (lf 3506535)) (node (lf 55528357404677) (lf 778319) (lf 2039929) (lf 100066027552796)) (node (lf 11745452199) (lf 136903762026697) (lf 3514795) (lf 126456722931776))) (node (node (lf 1302673) (lf 35738356211743) (lf 128658297356515) (lf 3375433)) (node (lf 1269787) (lf 1646665) (lf 16175177963) (lf 3424633)) (node (lf 15637733541) (lf 1728595) (lf 2056379) (lf 102266124582956)) (node (lf 3691405347) (lf 6376087579) (lf 3457297) (lf 123158724870216))) (node (node (lf 14027202705) (lf 140200551833775) (lf 57731273482311) (lf 3375445)) (node (lf 103914654638235) (lf 8560262138234951729288) (lf 132507192090855) (lf 10469212167)) (node (lf 128654538801323) (lf 1531270608053633044) (lf 1720444884832075838) (lf 109963377180726)) (node (lf 11437260579666835849238) (lf 53332555767885) (lf 3391773) (lf 1966159)))) (node (node (node (node (lf 188423) (lf 126458870415456) (lf 188423) (lf 188423)) (lf 1126004373065261210) (lf 53332690034719) (lf 3424567)) (node (lf 14295474325) (lf 680003) (lf 132506789404901) (lf 3408225)) (node (lf 123705863954585) (lf 5436448781) (lf 137455464104146) (lf 109961363914776)) (node (lf 90673421238059478307602444) (lf 9076798002144061472918) (lf 3195139) (lf 126456320278586))) (node (node (lf 9887797112474236461060) (lf 12953559197) (lf 193520556818512) (lf 3408193)) (node (lf 1253401) (lf 116561924391109) (lf 7449960491) (lf 3211631)) (node (lf 1368103) (lf 1827023) (lf 206716307046456) (lf 109961632350236)) (node (lf 16040583343) (lf 123709622395033) (lf 3293449) (lf 13422362691))) (node (node (lf 1695919) (lf 69823216705591) (lf 59930162274341) (lf 3162443)) (node (lf 1270064576834289691) (lf 57729796874309) (lf 132507057823949) (lf 3539321)) (node (lf 127555161342116) (lf 12470404365078758056002) (lf 2056429) (lf 13892943916)) (node (lf 1540260) (lf 14832853203) (lf 3211543) (lf 136352864600136))) (node (node (lf 1728661) (lf 1581121) (lf 13208364209916567371846) (lf 3490133)) (node (lf 6375596059) (lf 876621) (lf 16175177961) (lf 12885426183)) (node (lf 33538393350187) (lf 990910679573217476) (lf 9408965512754617893054) (lf 117659958689846)) (node (lf 104465886920854) (lf 12839352759550854397980) (lf 3522845) (lf 17046683727))))) (node (node (node (node (node (lf 1161964990027055108) (lf 126458065109076) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 66524816023607) (lf 15101305045) (lf 3227943)) (node (lf 46730922074117) (lf 11806208975238779568176) (lf 9076870068535266394310) (lf 3490135)) (node (lf 10805829787) (lf 1695949) (lf 1007699) (lf 15301640199)) (node (lf 26941055082509) (lf 1761367) (lf 17114734817) (lf 136351656640566))) (node (node (node (lf 40133315338245) (lf 16107995236) (lf 40133315338245) (lf 40133315338245)) (lf 33539064438813) (lf 69825364418591) (lf 3359035)) (node (lf 47832447049751) (lf 55531042054213) (lf 132506789388489) (lf 3375461)) (node (lf 8265006124671624773776) (lf 14027432133) (lf 17114783975) (lf 123155503644696)) (node (lf 7449468971) (lf 119311441764505) (lf 3318163) (lf 109964048269376))) (node (node (lf 112161730035853) (lf 12684992669) (lf 7181475939) (lf 3547567)) (node (lf 119307280490633) (lf 98530627489893313900199942) (lf 16040943787) (lf 3482023)) (node (lf 10847144912193109417990) (lf 53331750363153) (lf 8523833435) (lf 123155772080156)) (node (lf 12953460911) (lf 9150593986187708924056) (lf 3162383) (lf 1966147))) (node (node (lf 3288473609) (lf 106115691405495) (lf 13134568226422339960868) (lf 3342667)) (node (lf 981886983952629915) (lf 12101532526851584983048) (lf 15906480301) (lf 3383707)) (node (lf 32438747504683) (lf 1761491) (lf 15906611389) (lf 126455380754476)) (node (lf 31339772796951) (lf 14698569883) (lf 3375385) (lf 14362992726)))) (node (node (node (node (lf 4630585349) (lf 123159664394326) (lf 4630585349) (lf 4630585349)) (lf 1405189058262908952) (lf 14832804045) (lf 3195179)) (node (lf 1253525) (lf 1441187618913452080) (lf 9076870068535266164902) (lf 3277149)) (node (lf 12819095707) (lf 1925327) (lf 1666398938913718322) (lf 17046683655)) (node (lf 33538124849165) (lf 1540282755446259734) (lf 1974497) (lf 109963645616186))) (node (node (node (lf 10268844169) (lf 136354877866086) (lf 10268844169) (lf 10268844169)) (lf 12685107373) (lf 8265145767599913156766) (lf 3522875)) (node (lf 10671562903) (lf 55531042021381) (lf 16175145161) (lf 3359079)) (node (lf 87650737709102135901454371) (lf 15906480269) (lf 16577781943) (lf 136349643374616)) (node (lf 11879702699) (lf 136903762043033) (lf 3424517) (lf 117660629778496))) (node (node (lf 647199) (lf 35738356244511) (lf 15504023779) (lf 3227975)) (node (lf 972861642219094152) (lf 117661570236615) (lf 59930565189677) (lf 3252619)) (node (lf 126456052433063) (lf 132506252353737) (lf 2089211) (lf 136349911810076)) (node (lf 16174686353) (lf 6241869851) (lf 3293455) (lf 13893173320))) (node (node (lf 10805715081) (lf 140200686117047) (lf 1062975421309026468) (lf 3342673)) (node (lf 10478164998020038606868) (lf 119310502125705) (lf 69826438291503) (lf 3506559)) (node (lf 10994736881380318601250) (lf 51132995510293) (lf 69827243663423) (lf 102266795671606)) (node (lf 11437260579666835947558) (lf 53332555817045) (lf 3195163) (lf 15302516836)))) (node (node (node (node (lf 4630814725) (lf 136353804124246) (lf 4630814725) (lf 4630814725)) (lf 94905178124558541550665754) (lf 1826911) (lf 3178801)) (node (lf 10537345173) (lf 12953559201) (lf 57731273498697) (lf 3318163)) (node (lf 14966841503) (lf 5436448837) (lf 2056419) (lf 102264782405656)) (node (lf 90673421184014633310388236) (lf 8191327264458147414166) (lf 16712081601) (lf 117660227125306))) (node (node (node (lf 24740957921293) (lf 139654620758136) (lf 24740957921293) (lf 24740957921293)) (lf 12685107373) (lf 1585320401457348688) (lf 3326269)) (node (lf 118209782161559) (lf 125907840344261) (lf 7315742763) (lf 3359083)) (node (lf 1417381) (lf 909391) (lf 25233924200) (lf 102265050841116)) (node (lf 12819226795) (lf 119311307448473) (lf 3547567) (lf 16107700288))) (node (node (lf 1433745) (lf 69823350956087) (lf 1876069) (lf 3424585)) (node (lf 32437673631771) (lf 44535120453701) (lf 15906726117) (lf 3449251)) (node (lf 15637733513) (lf 5839167571) (lf 17114816699) (lf 105564659515436)) (node (lf 3959840803) (lf 6107586587) (lf 3490065) (lf 125357748158536))) (node (node (lf 7674638256168252833928) (lf 140200551833759) (lf 61029942616135) (lf 3391829)) (node (lf 8117414157133615939732) (lf 8560262142083443769480) (lf 140203907735783) (lf 11543085063)) (node (lf 128655344124075) (lf 12544200348022960848916) (lf 1720444884831944766) (lf 12214460470)) (node (lf 11437260579116744491030) (lf 53332555767837) (lf 3440925) (lf 1966287)))) (node (node (node (node (lf 319495) (lf 16107962464) (lf 319495) (lf 319495)) (lf 1126003273486385306) (lf 69825498701911) (lf 3473719)) (node (lf 1237015) (lf 811075) (lf 15638257893) (lf 3440993)) (node (lf 88521223381137) (lf 7315497029) (lf 17114800375) (lf 10201194520)) (node (lf 130303739125925) (lf 9076798001593970114710) (lf 3219847) (lf 16107651130))) (node (node (lf 9887797121270329483268) (lf 1581245) (lf 193520556802128) (lf 3440961)) (node (lf 31337759301653) (lf 125358017413317) (lf 109412288176133265261609002) (lf 3244399)) (node (lf 56628540137507) (lf 1958095) (lf 206716307046456) (lf 10469629980)) (node (lf 1450033) (lf 136904298930329) (lf 3326217) (lf 14227767363))) (node (node (lf 113261375897744) (lf 69823216705583) (lf 13134568226422340206660) (lf 3195211)) (node (lf 10671595675) (lf 44535120437257) (lf 132507057823917) (lf 3187075)) (node (lf 127554490237064) (lf 14430150867) (lf 2056381) (lf 116559775957036)) (node (lf 1540244) (lf 16846135515) (lf 3227927) (lf 139651399532616))) (node (node (lf 1728667) (lf 35738356260921) (lf 13208364209916567371814) (lf 3539285)) (node (lf 4228112407) (lf 745551) (lf 16175177905) (lf 13422362631)) (node (lf 26941055131661) (lf 990910679573217428) (lf 2089209) (lf 123157516910646)) (node (lf 135252682399910) (lf 15101305051) (lf 3522847) (lf 17047347326))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x246c0d0427184e60802120c14904e207f2108c58b0f61067643780ea82df06540ce84b702dd037601283cf013e035406e871100ce003400482850e460ddc33b86790b5a16c431e861107ae08841188241047a1c5c38987190422065248fc24507af024c0ef42859132027414243cf922a008c030802700d2027c06e893b004a012439e88cd0e860ddc33b85ad0d3a0f5c1e782070bdf214439c43cf813e000405485dd0b3e17bc06d83cf123e1d1a49dc297122b091441c42978e821cf43a783c10962233414b81a0887715442a98312879f0f541e7843a824b1ce4092874687af24541bbc0dd004a0124005800f0002243405585dd0b3e17bc06d83d7079e0dda49cc14900bd24de0e48160926b06dc02f4933889e11a2498c6e30be924be09c82b909b611c206ec0dd01aa027c483492d89b611aa06ec0dd004a003c00580690e4623fc495c7270dab163c396421184220a2a322c5b10daa14da280c52b04ee08020e8c72104fa1c8c0d083bb11fe1c9a0d0c5410a261914488813902be058c23581dd036214040d081d092270ef41d68803121a203a437c86f051d2376322854090c7118c328c9130d510efe360865081bb037424983bf01aa027c03480270016003c011886311b61f4447f87d5119e0ea446e87d2924704dc43b48d78046235a06ec3bf01aa027c013802310c6233c46d87d101ba1d6c09b816303961f6a489c5ad0da614da142c92303c103764898229004e01a4033802500920034005800f0012000447f87d507521f4c1ab83750cee19e42d685b10c7a17dc30880f3032a0fec06e859f0bba20e40548233040e1e3c125828491df0b34296839a91bb0d5c477853690b71b6442d86ac90c70efc48980d5013e01a403380610016003c01188cf077a233413e80e9011e20e406580810442049c1aa851502160804495877b040e0a3c43188dc9257088447f83750efe19dc10385ad0c7a08cc142824b0f3124a614789278c7e24662d886d50a75137e26f828e91cb0fdc07943bf877e232e09b88ea8c8b148429182d2877f008c004800f0016009c04f80d5122619143ad87dd119608a404780cf01020efc1aa89190fa91916322822911ca233c1e083bd119220841ab891987ee24641ba49258cf21b5c2fb491380d20094005800f12261c64490c92111a21c8a491c1d911b1248647f85930e4d247e1de88ce8d5b111424a84628cf71ab4363867a923b052448e48df8216017a280c5410a02148429188de923b09ac0fe491b86720cec17b48f591ea242a48cc67f01e617f62db85fc9227009c48989028c2f185c35441c7838e017a489c09f0016003c00480231225245e37186a891fb23f4485491591da14ea489c91311f3214447c491381aa20e40478221019e02041de835506ea19e42d885f701e60fdc11f87b091eb19e41fb88f48bc708fc0ee42978782034414b88388b4f169c2f1491185ee0bd419382c091ff242c1fb88fe921f16c434f490d86ae0dd2322c9010ed5137e32284df0a71242e1fb83789213177437085ee920f025446c49058a160dd2481c8510f4d24061e088ce91ff10fc459c8b30ced23f6476853c91f723b41bc48f9919a1eb247bc6a90b5a23c247ac5b111e717dc07948f18da614f2477c37511db215436948eb84860772437c86f0be923a609b8764918b233440540dd8096000c30788c501b9239e2c4872c91cb238446748e3892a14e2465c8cb0fa123861e083b71015237e16982f691bb0f041db853b1015236e04d88d986c6020246bc09f119d1aae36b86aa91ab08fc469c13903b9234611f8898824b0ef409280d0919f023c06748cd81360edc06748cb91960ee43ee48cb8136033a464c3c1075a205a463c4ad0272057a462c30301b205ba06ec65f0bde0134024800501ba230e0b683048c131b04304488589ae2212460c89d0d3522fe04d81de917b09742bb48bb80a60c142e486e10cbd22e609c87d6916f190c350c6a30d4122d61dc854091671b8c34e48b186be0e6a457c139115b02540f048ab8abe0772454c5550466220e0ef807b04391b9644186e48d671b5c35948a781620802452c23f03bd21ee04d8407076621ea255c4ab0a81228e39e88a187ee10e244fc56503bd227637386e49137088444cc09503bd225e2648454912b155428e48938dae1b52448c3630a39223e227849f0911223635786d09117107c21c48898dd6187636b861c910f1bac36b8682910b139418948838dce18ea440c35f072921fe24a88790fad21f6048887b86c60dfa43cc13910ef023c0f048758246017a439c6c90a1d16ee029802d0b8e1b7c2dd4871813a078a329c367073d174632985ab80a616ac2e844df8b6e1b7209dc4df027611aa33ec5b50cf921be371863c90db04e40f046af8dce1aba30cc6e70c3121ae03c820290d302c410148678a7a219614488638daa1b5c31f486181e603bc01c80d710bf001c029859d0dc2172242ec0070b46168242dc6c70d5921662db864490af100c207831290ab1b8c33b485387fe10241894851847e20e2427c3050cce16a600385ab0b51185e37186d2838b014c0e285c70dbe185a426c13703b9212e250814d02c121263c7879b0f2a0a9c1b84847814e108412a8845871614340f8484387f210fa420c3f1083210e241fc2b906f920f6413883b892a20b241cc08f03bd) (ReplayFast.packedGroup 6 0x84163434b86620d2a056c01d015902ae00e80aa86a70ce41a94431867a10c2217c33d085d131e19f84fa837306e42634111867a04422cec79d09321e3a243c52d059a121a1f0c3e100a5001e2ce80068c5f191c31746278dce189a4b0c0bb0401257e24c853690e71b9c439465f860a13c432f86e10d79257644e86d092b702dc1cb495982e6086a4abc2cd0f6925562ac84c30435254e24d853c92a3109c21288ba8b9b0db41b8439d8a5a223a1cbc3970a2a0e721f0c6c10b990f7e1ef83e10439253e3cc87a3083e1e5a487c357121e14ea1b6c50b06da118a4a6c35706e524e610081ff016a24e21eec0b101950f6e1ee83db0729252e136826b00bd071e0e681c684ef09d413b805e92931844368494786ae0e324a2c4a708d1131e26381749287073c4a0c03302c110661ad84190711243e47683708d0702941c58439121e1a0a1c2c383070a0d7c1e246678cce0c1249fc23107ad24f611781e2927710441bf493586fe0bc41c1492586be0e8c1bf48df840608040dd88de92430e64177839e922707f40a981e085eb0f04258803505e923e6283837291b7028442f48ab854e236a42bc0a503e1214e16284808c1f025440645e98dae17a221dc54f0ffe15441a6880d10ae10ec28c82bb0c1d17b604a837e8b6f16dc2f645c98b92014a2d6c24506d702740ef434d8a9e23d42a787ff08760dac3ef85ad069a20aa2d6c4e50272214a001c24500050d362d688ab069917d6368853a8b5b153c48988f90f750d362a789130f7615543d185ad092a20c441a85f5069921962c78822869b153c48987bb0aaa1e8c1a6876d04461aa6432853a8beb144449045ad8a9e244c3dd85550f46144441a834d0eda088c29e86d30b5a1aa42af85f50b66219c41889218492092c3c4814d03fd17d62a789130f7615543d18835069a1db4111858f1046077c29f86d30b5a17d404180930ea20fdc494818d01e50d362a7836b0fbe12bc3ff843b069a13842aa8551048604dc0e581a30a0606e40bb491b81261d42489c54f120b164441a46178a6e185c2d9490380f2077a1b5c55f0a9e0dac469882a91ff1274235436b8a9e0dac24d88f591d620da455c13111550dae2a7836b106e153c475c58910691b2604181e08cef247c3a845b9844a0a222d0c0bb04050dae153854f0ffe10ec18a87cb0e1e1ff42a1891f0ea214dc36886d30b7216b436486770d52168409881e111d6020c3b6837506f204d4099850b0a1a0d6447a836a91f3082c10387310f1221dc41c891f0aaa154c28c851103b202c410080811187043c07345a3826207822d0c6a90cee230c23180890a16111c224800706e216841f985a30cc3198418248f5899e213a461c6770d52230a46dc44508bd235e1eb8750919f0fdc43748c3920a118a43ac2a7121921be153837890a7145c256846a8d0302dc1004663893214f22d2c3050b4a198a33cc13d090117ae36d86a30bd5197608e88748c2702dc10145fb880617ea308c6e70d01183e04a83828bf70d841c141c98392017a2fcc45108d117be26a85b589c20c4a2cdc59b0cba0c121b5c50f06d6117a2d9c44508c1167e033828c897312d425c845e822304441f28430879f0d5c1c541a185ce01a4171419d8a9208520b8c5090aed05be404858f1005049636b8678804b09740f8400b857211a2002c07b03bd00060128005001e002c03480010e32247c490871081bb14c4100404b859a0e7a000c025000a0004025889b0e45012e01280050012002c03080dd001e000448f82210e421c441148225033a1c4c38b8727026e15540f1807d00f6087410f817102e6017c42981170ad20fac2738312804f197c1824001804a0014004800b01ba00040758124801b04dc001c09303c500062fc85b30c2617d42d6863d004a0014011800900160034030806701ba009c38e800f00d2027c0d0872f0e42012c024800300020a3c1458207049202a438a85dd04020f3c2cf85110a56017c307873104a21c5c0b780e50e2616c6117821c834312c40d08723076a22642a0851f0a4a1cc438a8257123e088414587110c8603ac0e8c5b50bf50686258836903a2049648f8710800b037404f80270016003c0048023000a245448182850249067648583f710dd049647c88cd119e049447a85ee824b0494489892501d5001606e809f00d2009c030800b001e00240118005050a245413e873d01d617dc2d88679033a1f4404d88db0196033c08383b3024d067647f890d0faa1f4c1d488ce800b245414288d7075a0ef4011809f119a068406e806900ce00940268049001a002c0078009000a00040ce87430e8e1d1448689290cee19e410385ad0b6220e4054869d0c2208cc12185dd087a10fc39b87330b3e0f241fa81950cbe230a0cec3ad077a03ac2fa85f70b5a16c431e869d0cf2246c4018801087a0674145841f040e0924406877b0a56080248dc8ff122524061038928918b10441af837e90df249407644b7883e15da1e7c14903f90a5e10e821f021624d20d0c0dd013e019c01380610016003c0048023034203a449d41a1813e0684481890110a21ee20d0c09f052e06843ee8839044203ac2fa85ad0c7a027c0ce828b049207a43ba83778a4a08020d0c27d013e0a5c0d088c5050a03ac2fb85b10cf2233c1de837907ee2082142c2211071068646683c10962)) (q (ReplayFast.packedGroup 6 0xf3c0f484b6941715244f34a09840a281e2c48784940b1634501c5890f6d1a0e1fb86829403074c12e81f693ff00cc0b149dd846608fc3d082510f711d062958531106e0a4e20f8816837b05340ff82030226128c2a080bb052615fc3a0816105de27744ff81bc85df0bbc16749ff829a080c03c89fd8466077a3a0c14d03fe080c08981b300f2077c11982788d971d0418946b3858a107c35985050a161b2a4cac2070a76095c4ca48858ff622122f7c7fb0bdd123e29684a5059a123a4fdc227042d27e61ba89f78a16117a4fac3f1083610e24c6c447131927ce05888cc932f02dc29883a7116104260698109019d24ce0a6852f03fd127624e893289eb12744cb445389ea114c24449f193de247c110884d08d927be3c585910f3d27b6034843c91ef23dc2d949eb80660bca4e3c4a3138d27a63728288847b08f41eb49e78aee230421c49e5810e001a4f1c523135d278612c825b1175277e25883b50a812776251848e837b15ec0de827893b7053416946538176194a4ddc9bb0d3926be1d589ae93b314944d74539840e14e2235c5690a2e11aa4dfc6210c3a196437589be93af16243cf48b387ee1b5c459843893ab248c3aa45c1829a080a01ec5c70b8200f24e9c903040527464598370939b15144e649cf86ae0e2232ac6af0ca90df61af837c939b151c45d49cb88a614724e4c40306fd271e25882d0938b029442b850d0715270e285846493830a2431d8611113a26fe1c58507096d26f64658754937721541b949b9883e10da359c47d0d6a1acc32c86eb0712141c4d1486b82aa21aa33dc67b06e121261ab8369109126de1af851c86530dfc19482be936b113c4d9c4a9125926c612a8288935f12c42a045c38a460e9444041b5836a05d20e7c0e1043907260e781c8845f04dc11781dc807f00fc2e185c8935b0b1c4d5c64f0cc10d6e1ad884e83ab075400349a98a1a0e224d3c5e90d3d26961eb87369347107c2b949a188be142c1b84987930e077a4cfc3d70e6526762928540911309740e986cf1112215a1ecc0d907b1266e4ae853a9333024c3a54997889e04ea4cac95d0aed264e12782889323111c22f498f89d611f24c6c661089221724c5c6f50e7622ea35dc25d0ae90c1618286ba89db13b42ba49898e1e1f2c45d423b847a08ec399498781261d1a3f6c29d05320dc2383c7ed0f861c1c45d404b8a5a012a4c2c52b04de07fa4c1c52b04de08024c0c4170aed16d627285b489cf138c273898089cb136c27289818fee0c4a2dac8270fde16d24bfc09f040125f60d2857492f70fbc21c401b803a006c0614979847e091439c4977883a10e2432c97510ca20d24bac5830b02207a4b9c319062e0de24b8c243048a1cca332c6670b3616a432481d70cca0aca198c331066a10f24b7c5930b22207a4b6c29d05320dd24b5c7e90b1e1fd2482c9050f7616043db49058b0a24121ecc35907de106c1ec49458a9204044a249698a92108c4a245e7814a107c2f3496784a215da149c1ff04060a4c4814965813e03024b1c35907de0dca4a2c2610aed0ade15b894489af154426b8568928709442dc48dd903a204c1ab86d68dcf096412d85ae8dc70d242cd866a8dc305b445d46df8a92094425b45e786ae03041c586110bcd1b5e04283f706e51b3e2a484b68d9b12dc3be46cb8ae6221c1c446c787de0fd433346c1868e0d0c35b46b9888a120235bc41b084622ea225c169089604ba351c58d0afe1eea34bc7ab06251a4609881dc8d17146c1ca4689882e10e2108c58d04211a1e0b3885e8ce719d434d8379087e0a841a082f88ba30ccc2e882ca88db19cc39982230e6d0af6236846b06560af2339c22504521d52120c037068e172a072c091016203940658241005e017a1f5c55b07d519c61cb83990a5a0b42334c4510a391996224887281cb0d8c05780e50101122e2458513091d18e619d88dc85a70cec16942cf86760b3a168c33b05a10b2e19982ca85930ccc16442c786660b1a165c29b05950b2614d82c8858f0a6c16346378c7218da306c6390c1917ce31c85f28bcb18e42f245db8c72176a2dfc6390b7d0d7634b835c860b1a5c18240538d2e014a2dec6970b79171636085c48c0f1b3c30345df8d9e177a2ecc6cf0bb1193e367864e8bab1b842ea40278dc2009a003c6e1000d196e370868a8c971b8432546318dc218c22e1c6e10b85171e36f85c68c8f1b7c34841058c8e041230ac6470c29006636b80188caf1b5c32b45ff8dc617fa314c6e30c51172e35185ca8cb31a8c34346038d46196a2ebc6c70bad0c9636383248ba71b1c2e945cf8d8e173a300c6c70cb112fe37384be87b31b9c1ec412f8dce04ba287c6cd0a1d17fe365850e897f1adc25f45d78d7212fa1ecc68907b10d76339835c8bab19c41ae43258cd20c92182c665060904be300812e8ba7180c09741058bfe0412036c5d300d9173e2ea806c8b97175c03640538b9e014a2e3c5c700a516be2e58052803316bc00c4861844e218246dc01d11b5197e19b865e8b77006c2dd48c7895e250a2d9c4950b6500960e9802489f700d44634143803e050a054c01d0151051600f8144828f007c0a3435d853a0d72279c33709e50d26198834885670a6415944f1866e13c2214c33508510ac614c82b0805b006c016402b803600aa165c02105950b2601082c8858f) (ReplayFast.packedGroup 6 0xaec189477985a20e523aec823081a1d42390c13d0d9709240fe41c78d3210a202cc059038d072602c81c88627016418940e580b20392340c059129509de02c82768cbb016449c461780b2237a2f2c0590cb90a5e02c829680bf016402f40758806103c521407180e201d40b043eb852a08021b2c36507d516c606d89090159148640584110e9d0c6621c8319087913f62088403081e1b2a11cc239039d128e25185211169139e20f89be867f0a84179433b86c60ca219cc2c507110c3e2f286c6861b13340cb4307883e0f3a143c355071509ee1ab841f137505de04f838e80b3185c02c405d827226ca02dc0b1019d016619f833909ce1fdc02c85030ff616442c0858f0f56016c02e820b10721c8202ec7fb00b2139c3fb8339067e140c2c885810ffe1eac0df805d0f2605dc111889e80bb1fec02c84e70fee0ce419f85030b2216042c7805b0f5606fc2aa853b0dba216414682490436072c02e830f02e9016e3f587ab037e088402d892882ef0944493828680b708843ff87ab00ba016c103820b0ef21c84119879304f20944145863b113a1b7c3f381598a621a0202cc7f70b1e1fdc3fd87f3092614dc36886dd0c32227442c805902b20c1c3bc827d00ba016c2b5827b09ce1fac3fd82070fee0c3419d828d037e05dc2d8807b048f04dc49e4177848e01741878177067b04dc0d1433b86760cf428c85110a86155425b87930fce13f4012430d84ae0c1e2c087fe848f0c341878307046e091c3c986cb07bb092c2dc4159892614dc36d86a10da222743fb85810ffe1fac19d833d07ba1e4c36f815887bb090c3f584e706760cf42aa856907da10e420f81598ca61f9a02cc7fb09261fcc3fb85370db61a8436e87eb04fa139c186805d00b60c3c183875d00b208841118a450aaa15a42c083ed0ffe10e420f87e702b209ec298886a82b30174187895e80b31fdc3f787f70ff61fcc3f5827d09260c34187830713a6081c10587790e4212bc3e785370da6215402c8083012e026c36588cf0fc5016602d805903be07841228159024e0f724e9c7f310b21fdc186805d061e0c1c14482490b021ffc1288a450aaa08cc4afc17504351a2e34584908fdf12a43f7489f83961d723f9c7f70b221eaa0edc13703b5157609881da8a73074c52944fd813e0e7a273c30d09ce13f227fc473029d13f63fb85390c2e1fec2c887ab09fa13fc52b84cd061a0c3c26d85b50b0215742b189d30a760cec19c833f0416081c3908779029a1fcc0ee81df12be054c04d889e93a71eac36886d30c32245c4e982070ef2053434885b30fe5274e09e89d3029a1a4447b87f293a71ffc3d5830d00ba016c18783070ef209ec12b81ef03a6086c52248f7892a23da30bc5890fed14e63ae87f714561fcc52b830d061e16d452c85910c2e1de43d587930496074c11184cd0b021ffc2a485890ff6125410385388c2f158c51587f3099a274c29287fb0d22125430b45398a721b4436e86d30c4e216448b8215050e05ec2d94a5984661554002821e945712845154a5780ba0c3c52b817492bf257c3e74a57845e0174187817694ab10942bb46cd8d9a1dfa529c25d03dd11a64d6847c870b0e0c1c284a708d1294624a853693f30a9c4fc4a4f80a61b0a10ec55b01c60872134c2690439293612b82510aaa1dba525c3e10bc202b2524c097142d0fae07183ea88d3146c2344a39805e032a4d6c29b135906f629781bc94570cec19f848a8ccb0a6433249c1883e2702510c29914551b0619a86c092a30cd44a846b7866a1ada4d6c3351359262e28d8a3886b70a741ad49898ffa26222f3c73f1315153610285e687b315341ec444b83ae112a455c497115523fe2958a2089bb113c47f42b789ba0ada2e8c0210ba11d0629287408b4314c42d046538a62194a24ec4db0939139e26c84e6948f1d741894a458f260c4a521c7fb062516762ce87a193ae1e82520c173043d147e28f88ea947f1ffc1894a3d90160d7c40b49ff888a125c2304269843e09a40ba41cd839a27fa51dc26703fd26b620f841b135917e62a18568895b0ae425685f8947301e41bf4a37810a233a51ac5890f0a08143db46b9892e1ae225fc16d097d28ce1b18382946302ec1bb4a2f86ce02ec1018201010205240878278930326041cf4a2d868e10fa11ac347087903e611a80e101f1214e24b844510a528ae15282a9109d28a620f84b70a0e0e22513c203022607fa435c1dd10d6077a512c08303bd0ca61948380944702740f04a21829209d40ff4a1f892e111415381250d5621bc23180830b4513be12c84ef0ae9287605c850093770fdc4dd4a1b84ba1b3a50cc0790401285e11881de942b09244f34a138aaa08cc10e49af923e1cd2496c1391259084611083d6817f239c1088525135e02fc508c589102902fe05f899d8b120eee2bf8834817f14944ef84b1133a0eec1d5841f0b121a0c05f83f7123e1d3205fc4390d361a743088855079e02fc4a6489f8a060bcc351c32b05811a0e2c488088757162440f421191ce28241088683076a0eaa341c58d0f590eae25885410a2a17b404a889e8423239c25883ab1412150429182108757239c1d58a09042308442c687af06ae16343518771083e247c3418738941f1eec1028788941b13240db81748987130c0ba48b3883e22ca4ddc9bb087107a620f8611113a))) (q (q (ReplayFast.packedGroup 6 0xfd4013431d84ae09443b742e7854e1ab215ec05b02ef00d4066c09b03c204e419d402382ee00bc01182bd0a2a023c0588081019a077c08380f5024d0af60bb802f0046023c0588617019907ee30086d882ef008c02dc08f00b5046624c82c50231026604c893a82af223424041198a6e1b44308817702310446047806e82170c6442088ba80df14c405b80cf019a01bc30b40ff80d610f2030c41b12f5008e43580ff104620c40fd881900c2023c1dc880d06ae0f043ef81e1026204e441584970cf6008c1fb8750804702c429283c10fbe0b141dc880d023e042c0118203027a05240a9815700be037c040851b057a20ac24b82a710a61954173410b8a4a0442030c08f016203fc41b886b106207ec411831f076e203401a82d510321ff43e580cb122a1d441fb810b0a2a077c0f08221026204dc09c876d1056020424a80d5020e14dc09386dd0da61b6c03085fd122e1a8407885b3087e210418e84cf0dc5042e48a810b04010c7e41b881910461ff43e587df07861264162809b03c204c409b81390eda20ac22285370da21b4c30886af122e1064429847d08c616cc0d582a5099e009c106c6bd09e507ee4188823075e0e9c1d68837101a0b443ef84990a6e1b6c3508a670ea229a445040ff81fe023c29281e101620ddc101815301960444085c9ab021504463fd80ca8217042c3f3827881ff02c404780ff10d61ec408883ad101e0edc401835710420b5438287e9103a0784098813702721d8c40d84950a6e1b44369889d122e16cc356831f099e0abc0ef82330f3215241288a550cc90446410881d05a21f5424c8111101e0f0c162809b03be078409881391036236429b86d10da61abc48b86b90d5a04f415081fd122a08cc2fd88c28367001c30281428233227439040ff816207ec3dc886b0f6a1a8c3d7841f0d92023c1db87ad06ae107c0f280bd02321ce41fb84390d361a7c52e861111260f3c29d80ff041a02a42d38624823300d4065811f149204643c981b30492297a364c7af0f721e9c1e18499058a191404d853703c21b4409c86110d5e1ecc1c486b90a0e04f436585768d4721ac3da8531074e0eb410087ad05a21e9c1248a6709321ce429b83f70da21b4c44e885513020dcc1b88083054e167643687b283f702c443581fb0b3a2384464841f122a1d3c450869b113a1b7c2edc9ab0f41167641782d10fba044440b83c3083e0b141b4809b03be078409b876b11b2035448a8a53046627743d086cf0a921bc4377862f0cb226a44fd4111811e04420fdc86b0b3a176c1db803503f6201c409841f14ca14dc24989ab0f3a06cc36f88c10e9507ee01a83b710d6167416981fb083e20044d5894f04a2298c0d9874507ee08943518537092a21e440846a384a2152436886dd0db6227442c86a10aea0a2c21f881509d206fc1a081630a060bcc09c86a283f700d41db8a650a6e124c24a89ab036607ec45a86c910f22012364c6c91183230445048b590f21d22364c357116a1b7c4dd86c90f3507ee4ff879714b21a6a0d9c097023e032c08c87fb0f2607ec0d946c982721b22535c23303b9299636886db113a1a844d5891513fe22d436f88a10f2927fe40088a10e89176e2ce886b017a0f0c1b4809b03be07841108131026e04e445c891514d6299419a841b083e1f043e9876110221d141b188d901aa14dc36e86d30bfa245c35689ff05420a9415484cf0706199c1f685db011603ba535c8130a6e1b4444e86df04661e72532c86b0b3a0f0c04d81e1027222e429b859d0786026c0f081390da21844357889d14d62994124825103fa1e5c3c7879b027a214a535c59d0786026c4fe48b991721f6424d88249173126424a88b88b3b21ac29883a7075a08041688a670b3a29a620b86528b3b09242ce88070fa2126429b86d1113a15dc2a488a393561e522cec59d0e960fdc4f3854913561e722cec59d0dde1bac35088930a6e1264451459d8aee15244d587370b3a28ae1fb8a2b0a6d299e04b81108e43184435783890a0e142c2bb87210901191624c864494cb15dc2a4878f0f2e0b14514411f805e047c0654a59913a29624a4c9490a75298e2578a5f14c3107c40a47938f2607f20d9c2790366058252fc493095e14dc368889d0aee15243cf4a5d8d361a7c308889d11260e242bc84770a6d26061aa85071301296e2ba84ef09d61ada52cc54912cd19ee22282a70cf6118a322c6450dd5295e29d895d1169294e3a783b90e85291640b83b91001290e14d829d0f82107c1c44a2b8db61a8421c49d38ad2136c2cc4307860e1d824e5c01d00420e3a4dfc5df0dcd26ae119883892bf1b7c3cd494b88720c641f780269273096c144490f883e273a484c89d0c220a6c51487c091bf007401089470e05231636d86a10da22274308841f096e28a448784370a8a151c1648317135522d63a286df0e6d0dee201840f06f61fdc189489f8da221be44e86de89c715a427185988b9b0a9c48b88550b9a21ba435c14d0a5e21a23ffc5b90dcb1b9436f47fb823e185a088c3670176020408886528fef15444e54501813a2312015c2e7034200aa05ac0b50a011fce2ab81ce8237048408d805e8fdf02cc06747eb8392212a32ec2770cb91f9e02b81268cd319a415d40318062017a3f1c37f05d60e0a3e7c40f06251eae413849b0fb51e4e0a4805e8577) (ReplayFast.packedGroup 6 0x107c1be8285090e081c3fc87c90e1a1f7441c824304661dac3d0854903a61b7c4f386f10dde0fe41f888590c5e1a8414589fb033a08d40e080d70dc1121e12b87ff051218ec30c889d1212195440787d50bb50df601180ab074e0edc17b8369122a294c103809b13fa295a156ca450fa6081c14282890c7e224c29f8493093612644088815055a204a17bc7870efa1dd44d5876f0dbe1bac32288930f061e1417a82930f010bd625082ac80e30ee401a84b105ea0bdc15a807086130d4c29189e30b8622c4255811508620c2420182bf06f90c96355812513860dc2055c3250d0602aa1d7c16d01ae042a1a9c9c70c710c9605583251405053e1fb843e80e30d4c02b814f00e10c96402825701560c941d785890a82298435143af84ae0ebc351841f14210c960558839063f09140fbc5890e9906c639e89e30e8902ae05587ad100a202c10382571072091411987430f2a031e49385b88157031c40280230b9e1ee441c897904660fdc3c5854904ba0c7c41c82330f16074c12e82430eae25e41fb82210f5e02ac368853709261c143d3803509f604f40d881f7013e033c041867283631c143d384930a920fdc37e87a50f52186c30f861d0c521bac4fd819d12d215d406c816702da13a40d887b3092a197c2f7803b0556134419241b18272058c0d884ff0f6a113c24344fb806a124c27d87b3122212544ab47058926126c24c87b30f6a1edc156c44f125902ae3d781d304ba152411086fd0f4a1ea405e86190c4e22741ec819d12d215d40b3816902da1c1434e869f10aa224c29b8793140202ac2ee8007004e0224156890a8f2713a409e84790f6a14b4247888f0f4e126c3d9470592d209742a483f70dfa1e943d480bd0e0a280405585dd0bc2009c1f08345087d1c162bb86fd0f4a04f438287a7006a1edc257816102be07240ec81088e0b0fdc360843e8c83126c2e645cf818e20142e78207123e20e43a782330c821e82380c1bf02c612bc419467d882e19c2320c54907ee095c4f38417083e19c440b45cf84ae02f441c8221048a08cc121888d0ff21f24386874f0f421dac0e987ff0b7218ec32086190c4e22741ec8025033a25a40b3816902da02ac2ee85e1004e001c1f0803b068a00040e185ce8c5b095c354462b884610e2310c28d087e0694382450f87ea197c2bc41d1851a01ac21f40c7900a031c3d687010f7e202c12b820710720884122823304861d0c3ca875f0a92074c3ff85b9100218ec31f8643075a1864313889d11261a843e88539033a15dc2ba853f13ea06ac0b684790cbe1b0442140c7900a031c3dc883912f208cc1fb878b0a1e090c0e887568a1f09742a487af063f107c4f341d1875a1e9c0e8822112f208cc1fb878b04ba074c43c87b3054e126c29b86d10da6189c42a89170b9a06741b8818313ed074646981d10f661b4c149c49b0a6d074642a83d70e720fdc46987b30936233c041855d0b99031e491880504ae0c7c103876b123e1d3c1fb883904661e842a480c70526279a063c83904661e840e98549123e1d3c11483f70e1a1f2412b80bd075a1f74419887910520a9c3c9842303a2031c315813d0c422804287828b0c76190c313862c8a1f1c343fc81bf038607040b185af0942177c41787cf088a0dc433e850e8c43186c31086290c5b1a840ce843f02ce05b4360462b8fba056c0af81bf09420a2c4178a1f0c7d0746114813103b20d9c059808101aa27ec315862d0c4e049435581d10c760dc4078828b0a160634232431f900a095c40d83c305aa0c7c464876b083e247c3a787fb116e228218fc2570a761b7442c831f0ec224543fd8744863f14ec368889d0c22186412b841f063e243c2bc817108f607ba40dc80504ae02f41d6888d0ff21c343b587dd123e1d3c1fb87fb0c7618f43218619113a215435088a1145a108c43c8829054e0dc4286850703de206c0f8488d84ae20e4420c2210d51206e3e785750bc206ac1f0480f866e0cd42bc48058046281c40245418a460d9c0598541138e0e6a402c0230ee21dec40289ab135e0c743b783f70a92279c20b841f0efa19c604783670166033c01a8670900b008c40289230ea5201601187870ee21dcc37c89af07ee08a44d5831d0ede15244f3841f0efa0eb43ba88050f02126c15385370da21b7436986db113a216448b86a10aea0a2c25c843f03821b02402c9af045204e4402828b0c7e224c29b84990f0a26d43c14805827206fc3c284a902c6031e06381e08ff708a414447e78d5a1ed23eac41f040e095c29d89950da21b6c28485070a8a151c30c8611113a1a840f78847071215e421e81ab08f617be278865f0d8a0d142d54099848a0264208851906c217ba345c8ef059a1a2a351c3f713ce141c35147cf86ae02aa3c9c9e70872141c4e8472181c22904189470580d607122f7c56908d317bc2cc4305888a125420d853b0da6245c36e88590da2227435786ad054e0aac234857514b613ac18286cb83860a32234c5450ada11a2345c09f0a5a07d40f8813d0a1205c42ba841709d21a2a269c069087d0c1647b86ad05560c1426946c988061f3a351c5491376275c332c08313f9195600e801f03e918964e984d70a32154c15d83828b4f0c5c1b843c1912a078c221833b8262118a18fc3870a761b44308889d1212243c25b8333059215142a388c50c9a)) (q (ReplayFast.packedGroup 6 0x10403580ff00ce105c20f80c50186020c043836f015a17841df806d0276076c3ac87550aaa0bf2036c2e505d212641654041860a04bc128825b04b213ec19083f70a761b6c350833102fe1b4c48b86dd0b6e1b4444e86111126095c494822b0c66177c02080c1018a27b420f80ac80830fdc11586350b8a18cc2ef864f0c6e0fb419883f502fa16641f784fb0046021c1b78041055a10f40368417083e00a409d89f10aaa138a156c43500d20d1c2b980c3055a02b4363890f09d60b22190c30509f604bc1a1831b84b6095c29d86dd0db616dc3508331087210fc20f831b010a030406280ad00d226fa18dc53b0db61a8421c841f087e1b742db825b04a2095c18d806900d6030c49480ad045618c42ee431b8a761b6c350833104b2096c128817f87c218d411581c5125104be18283d7025e1fe43e4870d0e9e02141fb8465040a1e1c46581dd0ed604e4114882904f6205c2d0813d029a20bc222831b0de21ba437786ed10b217f442a86a1051603cc1b9862b0382070c01c817f0a1a17242e98006863708a41fb831b051618f4321893110aa1a84079837911f22284190803714b50c6e11483f703860c6c352869d0bfa2154079837911f20c8452d89e68637070c11483f700c22284315843f082e194c16882d5056e00ec18d88f288cb0f5c097874f07ee0c14042870d0f921fe423282290ff618ec31e863f0c86227449888550bd21a840798379018a0184315843f064200dc288446b8b6e215435080c509ba0de2232c12f0687232c3b5412f87ae0c1410586a909f604bc1a184ff04521d321a1c3f70e9904be182820b0a761b6c35080610dba216414686d1113a203c36989170b6e13ec35483d709ea08a40c581c103861cec09783ed08d61d2425883430a8a111c2bb84610846126c232434387ea1adc287412f8e76082c29d86d1113a203c36d86a10dba2164369862b087210fc097864106861d244e682f514b61d2a27ac305041614ec36e88590da222742db84fb0d5213fc1fb84f489ff082c29d86db0d420184368889d101e1b4c42a86dd0b6e21643f684ff0c5610fc0e88085121625cc062851185be0ada27fc20b0a761b6c350843f0c561b4c42a86dd10b21b4444e880f0d5204343f685070b4e0c92232c46506de0abc2dd80c489eb0a3440783ed07ea13ec0be85770aea108c0d281c50b3e289406244e389c61d6417ec4e30ad21d94266898d08c905f62a1832509c61d62097c1d1051a0a2421c841f087e18ac030880f0a761b4436e86d30b6e21543f682b705fa0c5c4b98371010e1434283850b0aea069431085af0bde16ec0be85df10ba030c097813f0159135e192897d03890c962a485450a8e08ac31b866686370c5c18d8324856f0d24336866b004e171c2a284ec8277274c26b85170a3214442a984f5094e0adc09d8a4689eb0f1c3ad87d309ea1de227dc70d003617ac29d401186f2004401644dd801e00b21b2c40506c90c160118305093b239c3974305860a008c39382070e2a123c04180930e220fdc13d849d0e4a09242988a18893b020c465871309f60884122823303b21c4438b827b0a921c944f384170e5a1c4404182eb093a1ca2175c53109b6137425489b308e2146c03c865307320bac16844fb8106077409c80930e521c44114827b0e4a12762d0814d0e56125429b86dd0da621642fe8917051603cc0c685b2891f27f40ef8717048a1524128871107ee279c20f87250a6228ba182c0230e5a1624011872d0e4e1cbc27d83050492094438b807b14250c1618283f709550c16041853b0db61a8436988550dba2164368889d0c321bcc38d871f03a20dcc24e850d0a0e0d5c39485770aea1c94320830509d21c74395848f027a05340f7871489f7008c27d825113fa1c5a27dc84103bd12c629d86d3122e1b4444e85b3060a13342fc857688d7136c09c84a908d5127604183730a0e15dc1bc82a10de61c6c24e872b14b625cc21f44ab81261c42251c1a908fd00b61bc843f018a01a44b982df069200b4243c5bf0cdd0ebe4f680c286fb296c0b84361831a03aa1a9c4d902e6068a156c29b121e02b2143c2ab06f108e62aa8238821b18842ba40718a8e106c2bb402380e223ac03880230f121eec41b82071072091411987510f4602ae12580c680e301c41d58071104201c43d88023015626ac3cc40ab8efe081c29d86dd10b2095c48a85b90e8d01c605580711072088404d836300461dc44bc89fd04861e2c3ab825d03a60a1c086837f0f5e0fb420f8a0a850f152437e87a50f520e9c1db87af0f4e107c36786f10dde18bc35089fb033a08d406b816702da042a142c3611391026624d84b880e302ac01180990772128c2c4835300e203320bbc7ff102902660558023050a0ab404d828704ae04344fe8177040e1fe43e4870d0132205c3a788390f42107c121854903a61b7c3b586f10dde216431786a10516067410b81c303820eba0bbc0ab013627f4142810d00460ab41438257122a05dc31688170ffe1e820bbca570e9d043604d835f06fe100c0bb8671021a10c217bc1e102720ca20bbc09b02ee034a143c09b13560c743b7854906fa1df4366841f05ee1bbc4f38035119a19641f6809f050e0dfa1bec09b06be0dfc1f689ab0ede152418e867d13cd0ab611088be850b02ac1b48023074e0edc17b8257055a) (q (ReplayFast.packedGroup 6 0x15ac13e83690d220012020c7fb0e8d00f60ad856b04fa008c0cb804101b600f40bf80610aba056a030c56b04fa056c0cb804101b6008c01e84fb0106018429d86a90da21b74369889d10b2215440780ad12da021a030c061008205d2056c289030a0a32030c08301b6010413e856b0046056c0cb803d09f602b41fb816b00c214ea0b5c0db032e09f42b5802302b6010401e80ad0685021e36e8859051a16dc368889d018a167c03083f707ea0c942bb842302d50186369885511f2018201ec131041608140cd8a6b0f921c343fc87870a92232c0f081dd0ed6020c1108245007a0fdc04389e7082e107c20d881710660bac4148135026606bc145863b0c7a190c44e893110aa1a840798a37087e00ec03282b6835f07040e1885e82ff08841198243048a1aa43b580ad0079036e020819702b604c42b5827d00461cbc06d884103c609f42b58023032e0104397815b01b62104255827d0ad6008c29d86d310aa1b7442c86f302b604c41fb87fb00c2078c04188f881b71cbc38f871b0de604c42b5827d040e066c53587150a92123c465808301261c4c236871107ee09ec04389e70e4a105c20d80db051618ec31e863f0c862274498885511261a84079890b0a6e10fc01d806505ba0ada06dc71107ee020c098818701e61cb42fb82eb024a224c394890b08b614da020c15b026207740bf89d701b609f42b5802311ce010418f40db832e056c098827d0ad6008c0d7827d146a077406d831e835f09f42b5802311cd05fe0bf815a832f056c2b5827d0046065c1288131033629ac38b87a10a76232c36e81e103ba1d5442c85fd01060884122828f007a061c472419b94d61c5c10587a0832f09444eb817f826229aa0bec093127905d6049874e82c712f432f415b8ad609f41b48004803b0074525413b910e05c2097c36701760e62086c53112c101864f383350da21b7436d889d10b21a84315810c800b00141d58005060a2084105853b0dba2164030824504661d1c4a1879880c300144108305041614ec36e885900c2250c3cc88cb0ec608a4036c289049222a2030c987000b0c140118005046601844eb854904a20c7c1fb89e7082e107c020806d146901061fb808504a201042dc4061800a08cc121824504420c14011803d010a0fdc030820504161e1c4ee87a10ed615244f38417083e1d0440b8833145e07641758829025e01e403e85a10ca624840a682d0825f1c343e487f9025e04f40a6882f02760a2c0df870102c60f1c3ee82d109260e541aa867a8277152431d863d113a112c49884ef10c200dc079412f944e07240ad406184420914119803d07ee02141218061015a092412889dd063a14ec13d86dd0f2e16dc298897f0181018627d876b06361aa201ec74f0e6e082c12886a8800b0c14011803d000a28d40ef806100f20ddc12480db8d46105c20f806d8b1202fc0de881505a2194a030c06d03bd001601e8305000a0184061c24904a222a44eb406180c202b604283f70ff60106097804080c304ec4eb854904460a2431d863d0c7e190c313889d10aa17a4350880f12d21b3c03080db03ca077c04180c10b62085c10c850d02da030c1b9830f0159036e11182890c861a84030863f0bd2006c2a4863b113a15d43678969101e189c30c8a0703a614e40ce8217035605b451280db018a17c42f983e1025e00a436387c113c61ef209dc9fd00db162409d40418c861a840438040800b00f4036824904a2275c0028a1280db0c1401e806d07ee051a0b5c80f09ad030e049873a80db01b4512812f0b3e030c0e8412f8c7e190c2f486a109a60312036c06d13ae04bc4a181479196267a09dc0930e9904be2a489e70846190c3508a250081030e4d380c4810f108c31589e70d3a215447c406d944a155403681df045e1d4c2a6876100f601f42918a13043e283444a406d8aaa14940ef88cb00f201ec03e8203043e225426481b4808310fc030863b0c7a18fc44e88550bd2006c40780c506f225cc14c8510807b0c14097824904a200f41058086807b04bc1288249060a13ec020806d07da0fdc01e87a10e9e1554509856901c611a201ec3f507ee0fb412c825b04a2092429d86dd0db616dc30a86a10662030c14081c3144a031401e89a50aaa086c2b48165099a066a061c53b0dba18542db83ed02f20924494813b03be020c06280630186024c236413b925214ec36d86a106621b7430a85b707ea0fdc1f6817904b2096c1248a25018a00f406183d708d900f6004803c8187155410d856902ca0c32036c041060a04bc128824900da021e45487a080db05e427d825904b6094412b82490a761b4436e86d30db61b6435785b70c2a215435087ed0662018421c843f083e15c41a0806d145a0d140e1806900ca24a406280c3010e02b42ee85e10c96009c4f28609077e12cc0b5844d058e065c26684cf05660dc428685d3027611f40a3413b892627c42aa821b0b3206e40ba81af0a0501b629d86db0d4210e42b8841f087e0cc436988550fda1b742db86d10d5e1b6412c825b04ae1b9c2e485df0c0e02b406080c3010e27942dd82df0d820b6c170837102d6113423e850d028e174a020c12f04a2092419083f700821e8411c874e808304bc128832107da16641f783f507ee0c1427d825904b6095c011853b0dba1b4c36d85b7122e180c350833102fe) (ReplayFast.packedGroup 6 0x208409d80df003a15ac13e889913ba08cc3d0854905d6205c20f89e707da02b209dc01d01be00041d18817083e08a43fc87c905aa22644ee823302761e840df81c30a921b7c45689e70dde1bb40ec83ed07f20fc43508363087a0e0c1a482f10cda212c013882f088e133c0b684eb0bad059e00e856b04fa166209dc01d13ba08cc14586e50f41042e2aa82330ad1037e00e80df101502a600e80a8817f0d8c41f40ad86c617b200ec00113c60072010c0a50215007600e80211131007600e80ad0002074405e80bf0ef6200412b80a50b160bf4085c41f0275030e15a8312814713ac2ba403d8a3617b2010c00113c600040e880bd017e088416a8233048a1e84010803d036216240bb402183a2162c11987a1015a000405e80bf10061624184401d800227642c483b505ed00060008899014500060e880c3004215ac13e823313ba090c12287a10ed61d3c2a4800101460d7c00e87fb0c76186444e82eb0f0e14e401285770aea04f404f841709d20e74168839f1066144c02e40fb8a92035c211817113f5028e0618271000a202a000c0c3048a1d3c121876b04661e844ee82210fba09c441080210ff21c343e4856b04fa20a400080a30ff618ec31f86430cae1a844fa82eb0f0e152444e85750aee186407d8539092e13bc23d84eb027e0c3a051c0010466008406181d10ad6007613e820505d61e1a000c0c3048a1d3c121876b04661e844ee82211016060c0e885b90c7e17a431e88550c76227431380c31052152401083870fba1fe438687c910160a9c04281b5018a0dd4014850d042a085c0bf89450002059c00e403d84a20c12010c10b01461e84010856b0186205c13e8271104200f411b880b0e9e1484122809d0c49042e01080c3030622bc40540a3818609c4410803d0126202a010c0c310521f740e88817059e1c343e480bd04e220841e2803d083e202c44c822113ba08cc12182450f421dac3a785490dbe08dc4f386f10dde20cc10283ed10b219643508787032e0a2c0e080a3105e008425082b7029a262c24640a3883e125c16286b3071e13ac051810a8277139c42b813b138909c605480c3861a15ac2c58271061a22bc2c480c2861f1b0451082e281870744186858b01861f6c40a8827103e107c04987a10a920c2436f89e714121ba41f68917012a0d8c0f0838302620a840de882d088a125c231430d8b120bda184c815103e08dc2d6874c860b27a436f42fd815a200a17bc0ad10110bae2988095145d0b9e2e3866b06950b9604a82f685bb216444d828885b7095c05289c0859708c41b541d181be15ac13e849d03a2202c43d802283a312742b5827d03a2008c1dc809b06c621b41bf82cb0882034a165c0350651074606f849d0ad609f401185951011024e04a89fc804314940e840198042007c240400183a606740b481670c7618fc30c802501261814305800700a6022401c8135055e000400c40fb83a61864313889d0a7206742ba81ab097a024c278860d0d89007607d801c858f094448f8736856f14bc2e041b7843e06dc26142ad844a08a44ea87168127074c2a480930a710a8e44e861901fa03ec0b881f0853f08cc1e042978a561972085c331021505fe24b817e85030cdc2f7427b8662252a0bbc25102ed051e4b8814684e30e941844239853e263211bc2510ffd08ae11b83528243048451c412f8a6204ba107c52b04e10746297882e83731c544d5876e836b0214060417d826e05f20d7c5310c2503e6260845481ef0cec0f040438462010a049c21502560512022c299053e117a021c09301c206d407c80f7008a010c14b855b035d06d6200840b035f1c842ac83128307010410580df815a02a400240b98172037c040417f854e1114314891702fe0852020c041015a060c2c78004830720cc103878482ff22ac0c1846282231dd410387dc81b7232c3b040a98b1e20ca020c0db008202a4435800502ea1f62054c87901520014088886b0e121fc43e2882510260a9c24d89150a6e1d2c3698855122e0d5c4868371010602241fd83f303c2263419d40a9800a162c435882e8083036c02080ad015221e4002817f022206bc2a4817513561e3a0d7c005122a232c0ba87bd0dfe1f5c3e9873d0eb612541ab85370da21b74369889d10b221542ba84ef0aee13ac0cb895107f60aac1b84197845206e2054c0db008200140d7811110f2126429b86d10d5e18440f288df036a046416280a90a0a15b423e40a9884e10941628357093214dc3688611071a227440786db0c061b4c48b857509de13ac1628877093204c417387c3032e02a20dcc1c3051506d624c85370da6245c36e88591356204448a88cb08da0a9c35688ab0ec2062414541af815a036c0f28005041e2454311874f0222205c43c81ae82230ea408841af90520a9c24b84450ff21f241ab82c5011e078409884630cf61a9c1fd83f30d5e263c01341978bba178401383e1054606820bfc7dd02eb0ef401a805a82d70a6c14f847c82b70d5c19c40db8daa0012056c58b0009010612b8041010f0c744d58714808309441248005010e02b441c824903b202c40fe815302920102056c8a90e2d021e128887714d61c5a020c5e50195001601e80050ad609f40118245010e02b41218763008218fc44983ab0a762082056c25104661e62043c727041601861d58820800b))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc42a89170d420314060896d0b3e028405285810ed2205440f818b038205dc4b185c907c2171c34a866b085210e421e831904f60fb41a484b302160b844fc85b481db084401f406784e622a201fc04300ce00fc10588f4807f00fc0218067106a010c0338589106d03861e3877880cf15fc033820b007d018e1fa8286807f0024354400d844a08a403187a280130024021899c801300fc004800d008620dc10583570a761b4c42a86d710c900fe00680430ced0026021800d0012158c1a68249007e038411282290f461db410d819f14d50386021800d11ad00fe021899d0086003440c8249007e0434042800d008620dc10582490f12092c29d87a30dba284c2fe80d502ea219201fc00d008600242b18819049204343a882490f12092c3d1821d12aa28fc2708834801300340218819049200245188043001a092407082210f12092c3d1803f0ea208a4031c22f0ed900fe1a681ce8013010c124800d069a03840778433044215a440c810d001a010c41b83ed04fe08841a687fd0e1e09241b487890496094c12a853b0f461b7450983df0b6e17f406a81cf0ea21054042822901da0c540628063001200fa077c2210ad2208c07783ff081208941148a3f0f4625643b640e18086267400680e1008605cc40c40ef8ea21d74122856881c30034021883704160d341248789049614ec3d186dd142608cc08585fd01aa0fb4070808501dd036e2c1842e801b0034105857f00cf1604419400d83460032008c8a90e6d0036006806700221d1411480da80230924086800d00ce0044112824b0e6900460db80670492003409f82490b02284c06a89750e9a02141fb853b0dba1b4c36d85b70bfa2154350801101d904fe11087a1142615fc3a78229027e1daa006c067044206d4111824b0492036c086800d0ea506d60da81b78b021e7a0dac24900ce08843f9406780ce068e0d881b506ae16044ba81a30e9906d60d88245049206dc29d86dd0b6e06d451280c0836f06c429d86d310aa16041ab824912ea1e1436b824b0e9a1e7c12287f2836b14ac4bf41b1808616041dd8832834714ec47686d680cf019c2c0881480cf019c124824b021a05fe2c0878482ef10b41b240678492019c2c0810d102905d61fb80ee82e7092408640678492160c02185810f0a1e7c1298255077608cc509881f0f0a20cc03380850fe61d32033c53b0db61a8436988550dba16dc48087f50f8e1c2c02180c512c6019c1f085c90d2a10a4450843904f61d341f684b301c6042c0b985b482cf059c3fc417382e614ec1fa82ab11f505ce02189010a761b7436986db0b6e215448b86a1018a258c03383e10b8e22ec0e286950cd6133c214843d06920b844fc413b8fca04ea03ac1c900e9059e3f481658662246434f41419292273a09fc07b03b504ee3e08703117503860e7875080db01b444182310ea215fc3a740bf84160814504878680db155c48d806c80ff01fc28e406d8aae285c3a8404380860004105853b0dba216403680bf058e0a2206fc1d702d2067205fc06d0002082c29d86dd10b200144a180be80db010c000820b0a761b7442c806c8087001402182291196163c3b440bf8b1e1e7a021c0050086163c3cf822311961da203ac03300ed010e00280430b1e1d32021c221000a010c070840d021615540db8a12808302a443c8021804201d42c78808804301d42c7802100020104054853b0dba216402089150e9a1fec49187688043094401088a30e45008612b80750042163c3c2402184a2092403a80a90002010448a89ab003a1cdc29d86d310aa245c0ba879b0df61e44010878f10920a9c43a83fb07e6020c044823901ed02a636a80758ad609f401180050e45008624a849b12661f6200ec71702b21e5a000c0df0002007405f88290152100c03a88850959002e00e800b0f0e095c0e88205004102fe00e80df06d215ac13e80bf015201d4203852102761dac26c8599027e08943d0817303960cf209fc01d03a2002c3c3825701be02a420382050ad609f405f807502761dac2cc82890c76189c26c8787039604dc0d1822b02ca1e840e9819c8277037c000801d03a2002c3c3820504ae02a420388210042205c1d18369147a14841f680bf04521fec31d863d0c3222744988917027620bc09f80f301e2020c06a8381054211140f181310102027c0bb8462827f007400080df06d2002c3c381d1040a095c20388210042205c1d185210ff618ec30c889d027620bc3fc870d0f9200dc01c803b027e14241be413f83de07c40a0813f11b502a606f801d000207440058787040a095c0b388210042205c1d18369015105de0f881f50a1211e42ba416781be00041d880ac8277205c51e868a817f088400e800b0f0e095c0e8820501be0da400082330f4215240e980bf00ea101c2b0856710420b6c1448817147a18ec1d186190c4e2274012819d0aea15dc04f816509d2105c09d84ca817f007400587870442074410280df06d2000405f882105b6205c51e83a30bd904ee2898398817f000406f83b1003a002c3c382330f42074c122874f04ae07441028369128618ec30c8857015328f42f6400b81be22640e880bd0002007406f80a9017e0ae40b384db094e11c400581d908a201d41c240bf880e0ec405f40a9803a037c05485ad0e9d02a600e8829015200741a18167003a) (ReplayFast.packedGroup 6 0x30c18082ff05f60144027804d051e1f840fd8493093212543e687f5125e1c1a0fdc96b0fca030c0fd869b06610a3e147817f82fe1ea2147c333066a1f944b589cf0c221a6c00488a106de1c7a0fdc33506660c22061c0c306d505060fd85368187050406187cd051e1fd414986d1113a203c12482d10eee095c2c887a8851f0c0417f82fb00a2013c026870705be1fd20a0c7f9000204ee2c687a88187030c0bf87a906a60a3c13887fd0eee081c4cd830a81870dac0a0817f0f520d4c09d87e106aa0a141b1838105a6030a0a0c36b027602543f0413b82fe1ea41a9830105fe0bec028804f009a060c004814102761c7a1b7c9150e7d04ee059813a86d71ff42c087f482830cd4199814086cb0c6c43e4355876e0c3c38f820b02c90d4e0bf87a903671fe4000857f0ff905fe2c887f481af089c06b41678a9205fa00fc01f036501d602a807480af015c0b3434f88660f0a1a2c433078d049e2198126868710cc1e2433d88661662091c4330861008e0918022823b0474011433b8742008a197c3a900450cb61de8022864b0d3c01143238856008a190c58700450c7e1d980228637101c01143138b1e008a187c3b100450c3626a84e106250c2630886af0712142c184430b84ae203a184c333066e11f2182c57108710bf62d188f685ef09c451d426f89d209ba059c3ad016504861d380cc823702c4047891d0242046c340891301950bd60d684f280c3087428e402380460182059c2b90165037e1d3806e8047037c4b7897500450b1e1d182c684bf082c06340df92de1ec4393800910062264122874704661e644ba87270416208c12f853a81af037c06b41d183a203a44cb42f181360012176c5850f6d035e11380d685d70e8c1ca42e5895e0d444f541b188e6225a001c1b10005057e0af800282eb11cc0ba42e190d6000a07cc47301f10ade15b800285bf0bd400142db86f6000a169c7f700050b464998002859f1fac001404b8096000a0dec1bd00050b362298002858f23bc001414b8296000a15cc2cd00050ad627c8002829b053400142b3890a000a147c52700050a1e296800284ff1284001427b893e000a139c4a5000509c6297800284df1244001426b8916000a130c4890005094e239883a847311cc41e423189ee000a115c47308a908762278002842b11cc16940e988e60b42023c4730a65005e47b801708bd00161af83a706fd000e07487b5000a201c004872b1356000a002c09513fa000e001882f01d20852001c79d0006001441680e90f6a20740238783040e092c0e987c50e1216044188549132a14ec20d84230da21b6c30c889d0d4207bc2ba81ab096a197c1408323087d06d6228805c8007000c002881c812f002402040058b1e20b2001c0e90f6a011c3c1879d040e092c06380e90f6a10cc3ce8003100e001411840038e9608c407487b5008e1e0c20880030262091404b8433040e14d42b586250046209439588890a76204c369850106be245c1d183831172094a097c54911790306512837280d30fdc10480850a761b4436e86d30db622742db88550d420314060890b12c623e421c814f05be01a4050800f062e0acc32486470b8e166c214826309d903a62c8882c81c3082429d4047843a08fc44c82390e56087411f81df0b0a20c402388071332164c409881d11ba0fdc03bc1250369011e10e88a50a62087402382610f39011e10e85e3133208ac11c82710a6208740ec896101761684124826d04de1a0413588310a9201640aa8153109a0fac02385931039011e418836701d2201c298843307ee279c20b80e1025e194c1768077008e0cbc18584c70a0620b2138c8d10439098613389608473214410e422f8162083a10ec22f0f6a08740048807012a08ac417820b106208e43a589fd0a761e7412fc6dd10b2250a11cc7b5043a00242d68806843b20c411c881d0f6a1cac10e802107660af2129c2a108cd08e63da822b105e08c42b5843300461cac1058005100e02542198005100e16b43a588cb0ece27f43ce823784a2068a118c831045f1604416422b845608bc403858d0f6a002441c872a845f08ac44c40fb84c203ea115c535047e085610a87b4843b21e43954215800215fc41842118162047c14b4205840e14ea04bc09d012e201c004872a83eb0054159415f806a12940af41f18936075e50287b883a300d405b88cc839f0cb416040b386ce02cc1cd40d78a92085c0ce80d70d0d072e2a486ba836f13cc23f41b58d3e222a0d8c52d136d069e114828e8347000449387fa833f14ac0ff88c704ed05fe12f8215034e15d20bec0010ed616343ab41798772277c194417790b614ea0bac7e70f65059e091811b004503b619b8a4f09e501b614d829d0719019e12586a88087147c4ef83a5007f0d7c172400d82662172004c043001200fc076800d0ea1002601f82210086002410580bf00ce08943d08903041d019e03387a10446051a033c27300d9002600480ed007e11b40bc8067044a04fa033c03f08da05e44de400980ce002209fc8cb0e6500262c18009036204fc123858101061d3440f853b07ee059a09fc1b1007e04fc3b1873302e70fdc042853b02cf1b74369846b0db504fe11480ef8b021d32004c17d036200240bf853b0dba21641468665008600fc2c181b10a6a002427d81670a761b7436986db10b2)) (q (ReplayFast.packedGroup 6 0x15ac29a81e5070e011c053825d04ae09244f780d311a615540698a13043606c403f40af8e2e034c41c40a78182029c1048207015e15241a6889901a708cc11f878a815f030405780a70412081c25b86eb112614dc24a834d1132025411f859c8183029c103820901a608fc1ab80af083e030434d86d10a6e054c37486ef0cb20f3c48781e708ea17fc2a4814a82a708fc20f8a1b029722840b040c1814e081c10480d3047e02bc20f8611113a243c50d857902c211dc51540af8296152406080af06ae029c103820901a608fc46a816107ee16443d585370da621541b986651091052e06080af014e081c10481e90da214dc06988d50b221eaa060c0a7040e082405780d305aa0da420f838704e60304308889d03d2290c4878a1b0af2151c2a282c3059213a411f88d50c9a09ac0b0802707ee0c540ef81dd0106054c4a682c105e604941a08330818319d40538207041202bc0698357047e052c2a4816107ee03020b0c8390e2224fc38b414b814e081c10480af01a608fc36885370d3619d416a8357083e0e1c25b86e90dde196452183cf121e079c16485ff11aa1934325816107de0fd40138447029505861b98371086e116418b81f481a7107c38c883912f208cc1fb8a0b0f1502e601a83b701a502be0538209040e0d3444c80af047e1c62057c0a7012a078409c889904420d8c103856b11a21ecc119878b0a92074c50d86f10dd618bc44982170a6e0a4c06a84930f6e1e9c0408035076e02bc05c40a7814e17d20afc4db0ad1052e41c8728814f107c44e84b70a761b6c35085470c3219541c38611148615e42a28845014e05c40f781ab0a0e0e2423d828108790196032843c81ff107c07f40d9829a0bda05cc14b06d9010e05c8731120a00244068043115e20aa021c90501721cc4004880d123e1d4404987a311961db444c82210086057c1b181e1026223ac41b820b092a14f426f88f702ee097c36e81c10386133c268818d0542093c2fe8989070603641f680f082bf02e439889050012183a021c043037a0b4441b824901721cc44828009101a024c3d1891f02c1010e05c873102be20344688a0f0f761e2444c8093048a1e8c3a8824b03a616e431d861910ae2064021825f106d058612f875082bf02e43988009120902e63e5870f10f220ac05c880d11d620dc0af820d0fbd056e1628445054e1b4436986db0c221abc48b860302b6251c429847d034204040d584b901d9057e475883710f220ac05c880d006a057c19683ad10320d5c0b08495042a245429b87510da61b6c1fb88550d420dc421f82a106820ddc1794161922a1d44047832504e20ab43c4415f806a0c9441c822111d620dc43c80b906b209cc13889110f120acc0af816103b206fc084805912021eea1acc8eb06b200d4192805b008d0d6641a8325006a21e405c84af12220e4c338432586b21f7c01a88eb106e21e4415832510aa1b4c29b853b092a20d41678789040e21443dd432586b21f7c1ba803506d60a841b78835095e0c9417c436f817220341ac87df06ea0dbc48a875107ee0dac150803511d620dc29b86db0d4210fc1a082f906ef12bc41a437586b21f7c01a80b9101a0cb41d68819122a1d441fb894d01060ab43c480b10196015c30b42ad91d620dc05e885113fa1eec3d182ad00cf081c033436f806a124c43c882b11d620dc24a88350296023c084836d81a6015c02f414b829624da167c14d144e0b3a1b5c3590fbe00d405c880d122a1d441b5837106f20d5c0418819075a1fba08fc4d1099e047a1b5c0b9101a0fdc432435991d620dc05c880d10f220ac3e5870f041b0a9c24d820d0da6215448b8839048609143b6875100261344267883501120fdc189401389360a9c22f89f908ce2644285844900260dc42d483f307f607ea106c8eb106e21e4149882a82f309fc0a682cc8113215448b837106f20d64044836d023f04cc17f40df90aa245c4d040b990f2026c1b180b9106e147c0bc40b990ee04dc3b68131013621e441587cb01720af406f80b1063e0edc40c82b70fbe125422282c505261b4436986110d5e245c20c885308fa16cc0d584d1096a031e013820c817320e43c488510f7608cc12287a30ea2092c10380c6811b02c4046811f0172017a1adc24904bd0d56124825111521e5208cc41f02310d4e09a82a908c50d363d688510e450cde03c82b684630ad41188278866b0a1c15c83da81d7020c075433384161aa2198c69f086d0c2e2bd850286130f94091404d850e0d7c0264003807a000a06bc85d02c9002e00580d680d3002c034430180161b8a17fc00b109d0b9e00582e685f7002c4f041c580160712175c00b06b50b7e00586e68577002c45d42918016166a147c00b0b49009e005802683f7002c33341b3801616aa0c1c00b0b91014e005805282ff002c3304165801616ba0aec1390a2e05740b289b3101105960ee823f0a2e057421d809713661eda0aec5510aa60aec28b813909ca11ba09dc3e707d21472061c71300121d5a059c13911d1014613d813911a60b440a6829102b9013e14380b2809b0ae4175400b92d605fc0d9800b01860c0417f82fb00a2013c0268335066e0ccc0b2820704161ddc38f853103a224540d787e10bce04f40c188a106ce0d3434d851d0d5e110c241400b8fca25ac0fd87f90afe1ff4005813a83f7) (q (ReplayFast.packedGroup 6 0xa9c3f68088800b001445787b2800b157c2b280d3012a1edc4828313000a1dc42d18029093612543d3827106c624d41674029800a1dc42a4802908ae28cc150817508c609c422188908053245c36980290f5e24943d381f10a6d00a648b86d30d4e227425b85370492125416840058f4a1bf403f87af124a0d7c00287a707061c640f885370542082436886dd0da61b6c30c889d00ea245c3018028802b00543ab85910ed101d6132807480630d7c19d837e802b005413e80c3006226ac3aa407581420a8c2118104802b01d43af400f8562005400780c480eb0394018c0310ea6036c03a863f11260812040c09b017101d6018875301b6081c1ee891f0e6501ae0048020805304bc29c81cb0356126c04c86c105d20b8c014847b0ba1014618f80cc8067126c29b85cd0da500c60678031006616143b6403380d6027c019875b016a014436880bb0c220c1a035c03100d615ac01980b506d2036c29a8201040609b403a8761023605341a280e9019101d606d80330eb604640a6406b80661d6c06d82710a6204643b040338062034405a80330ec20d5c067803100d6260c3b688b301b901ae018805980f22292019c10d0062036c34080b7016a0da402c876906a202cc09c806b00ea00cc25788c7088a14dc0e782f3027a020202cc0590061033e4b78030816f178c01840b58ebe234401840518062036c29b849b093201443b2406b89261a0402c81cd092a02ca02cc14d04e60162030c47d090206ac0a1403180d61d6c018875f0eae036c030854f02ba15543b687650eaa126c128889912e2097c38982bd025201ba030c0310ebe0d8c3ab80310ebe01ac3ad80db016a1db403082710a6212643b080b70e26082c29f86d1113a033c072c0930ea902de05b80da80c31d5c018875f00d602d43b6875b01b6018438982e100de02de08c80ae80c300c43af851d0eae01ac05a876d0eb6018404a886d01b61d5c105806b0eb6126429f86dd10b200c43af80f9016e1044399894313fa1d5205bc0db041615a408580f512e1018606d820b0a3a110c0728061012a0b6c3b283830936254c15086dd0da6216448b8463053e04c43aa894301cd02d606d853501ee02d407282e1016d02d629581070e26026c43680b5015621a2083c0db01ee14d405e8975068614ac04a8381050a19a419440f78eb603dc04a886d143a02ac2d040f78a56147422180db01ca018404a83a705b61d9438983830936082c4a982a10da6245c07b406b8eae00c43af805b00d503d64a18754815b0c6c18780ac81cf1ccc4b88870819f1b7c189876880d7036c389820b1132088411989710eaa02540f08363026202cc06780db092a1bdc29e86dd0da61b6c42c89170d421ab4150838107060c3c1f685b909be264c21f824d00d60712067c0db06b60b4202dc3b7057900c63ab80db06d2030c07380970eda02d407a827504ee00c406781f9011e21dc02d886d019604c41d6876500e605340aa8215092a0bcc29b82a110b5033e061875706d2025c067876c81eb1d5c1b480970eda14ac45380c281cf030c1b4875701b614d4037838701ce1db447f8297005e20e443b81d900b602c41a7811d0195039e1b4809681cb09c42f6840f08060b4c52340dd8476267a06dc76b0afe05f43b640d182361c4a03ac681052a0d4403a40c987360e5c1f18122816f0d0c4ba40ab86c616b4295854f13fa14741158311098a039c48381f90176036c2be408d84e2053413981ff00b309b434080591281017e103874d01561e7a02bc057024d015610985090431008e04680550a6202dc19781af02920534011861700be051408b80e912b5008e017802301a102360ac805480df01bc02a40818586055a037c531016e0adc10180dd011e052403783ad01d201bc19780b706ce02340408653021e0f94184820f01cd0156064852b10d221dc02a887901920a5c01780e5064e0cac29580b1040205540a8830b1029039615f89f30581033e295886880ab0154064852b10d2055443b4055819e0394064887900aa15fc40b405581920a5c02a8815039214d4017852b016208bc02d808f04020844065802300e60d3c18588d901f204ec07340e5819214ac07240cf819e2052072c14d10d1033e0648297033e276c17240c982361ebc40c8001017a03240108811013622fc15e81e104420edc09881370fa61d8405888d9093626ac15b80d50a6e1e5c36886dd0da61524128862710b2245c10c828b030216ca064c11b0f5e21b404d80971001024608d87a7029602f4048802f052e1f7c43c802103a20af43e980c9063e14dc07286d110de1e3a048c11b0f4e052c43c80bd012200843ef82970fa202c429a80e900b6023c06582110a6e008c39e86db069e0fdc35086890ca502460a588790fae02c408d809111b2032c0678107063e14dc3698917113203d40f081270262015c356822f054217ec073414b893221fa094c129063d051601a832d01a104a629b895d0d9d0476011811d00bd0306189874c815f0c7c1b240a58e461c5c165871080ff01fc053825d04ae092445480ae80ff107c05280e10da218441c782c30c32082405380c103e604f403f889d0716141c4d184e904d6098c13289cb0db61a8436e85b7075e014c361860b0a161b4c48b81450252124c27884b508c209ec13f8826818314340f5838a80ff) (ReplayFast.packedGroup 6 0x1abc00c81650c0e0a9414c86db0d421b4c48b8439087a0fc416b82bb00c2133c09985b2803f001c24d85370db61a8400f83f112ed007e24d85370dba2164003800d0ff6082c103801d038208a405082a9054a0a9c14c86db0d421b4c48b85fd0da21abc3138445003e11f423f82c505ae10f407e8049099e16cc098817b00aa0082024c02702fe18142ec81430266022c1b085b2803f126c29b86dd10b2001c00687fb003a070411480a1054a0a6436d86a10da6245c3688627003e0b1416b843d084603f4063820b040e133c25d84bd0b6608640988021837201bc0cd401f893614dc36980a105320a9400e81c10dba2164003800d0ff6082c10382a9122e1b4444e86af0c22189c22b86b90042133c00f85b28043009c35e84f301f628a401081b900de024c38b400d803a07040038229093614dc36e885901420aa415282990db61a8436989170da21abc22282830092003449c80db020610f416b86b908fa007c2d984cf004e1af417a401f8266007a024c49b0a6e1b6c35086d10d5e111405c80e500c90036222849b0a6e1b44357801901420a64154801d0382070c0b282a50da6245c15d84cf001a16ca00ec0070452126c29b86dd10b2028422286d10d5e006436d86a1051602d400e86b910a611fc16b82d901ca10f412081030ae2030a00ec49b088a14dc36886af000e08a436e8859051602d448084df01420aa4152829900321b6c3508615011204c422e81330286181c306801d02ca00dc12080dd03320b640fd84bd08f90076124820b0092093c064801d0371022624d84450a6e1b44357800704521b7442c828b016a240405082a50532006436d86a10da6245c30a85b3099e022401386050d7a02ec0958195006e0aec17d810305ea10f4032c2d708f9001e24d85370dba216405082a701a2001c0e084450da21abc05a80ed0519001e06880a1054a0a9c14c8445093614dc36886af00321b6c35086d3122e1b7442c806508fa11fc16b82d9000e181421f80b907fa03b4347828f099e16cc099814301e2033c0c780a50b96039c0c140f1920226c40e18182800f126c29b80a10da21abc222806508fa0b5c23f80d105520a94153829900321b6c35080f101ea182c07b8873025a001a05cc0b9087d03de29b86db0d4203dc1ae40f5893614dc36d86a1088a1b44357801901420a6415382a501a2019423e82d701e211fc15480f510e603dc2ea40f18cb603c41fe843e81ef0f441e5843681eb04b40ea814281e30f4c1e6843680cb028406882a700ca03b4050849b0a6e1b4c48b86dd10b2039414680cf051103b6103820b135e01bc39185ad0e210296145828d04460292072c49b0a6e1b6c35080dd0606111436886af0032039430380f101da15c42b78257087210f41e582d710e61ae4096806081e3126c29b86db0d421b443578445083a039c21c843d079a0f2c16b8873025a1ae2072c6bf05be13ca06eca2d068e02e61e4843c80cb126c29b86d301420a6415280d1054e111436886af00321b6c35089170dba21640328223019e029406e8027051e1af434784f3051a0ff405c40dd81420a9c068849b0a6e1b4c0328223014a245c06782a9088a1b4435780190db61a8436e8859099e13ac2d98133031e03743028693051a039c0c1842901c9039e0818255087a0b5c03040c38366071a052c2070149019624d853701420a6415282a7088a1b4435780190db61a8436e88590186133c24d85370dba216436d86a1088a1b44357801901420a6415382a50da6030c25e84eb01a20aa448b85b30266019406ec6af00320a6400340658a6e1b4435780190db61a84302869301ba10a40c18065038603961a389ed0b95037629b86db0d421b7442c86d10d5e189c06d806105ae10f408180fd10ce0154052c20b014a26ba06dc2071361030e013828f01861af434781c309e60ff431582ba81a3126c29b86d3122e1b44308889d0db61a8422286af0032028414c82a7054a0b1423e841910a606ac06884cf0b6604cc15486dd10b2186406d8421000e06ac0c18a2d07fa217434640db858a0e3c003801f040e211c0f686cb03050346013828f0d7a1a3c27983fd060a28a2067c18b030a16ca064c5370da21abc162847d0356184400c8619018a081c42380d6818b0b1423e81ab003d030e013828f0d7a1a3c27983fd051602e651682fa816f1cb42c08730814b01bc05240b5835a128a050c445093614dc369891708be028426884cf08c606440c48133026a04c436886af00321b6c35086030dba216426f828b1202082c12480b3058a02dc30286bd017202d404480bb08fe0bd417d8571046902ee0d48142817309441268143036d02de24d85370da6245c222846308be1b4435781350266028400c800681130fc404440b5841626bc00eca6b003902ce030802b0b7a182a050c4cd093614dc36989170dba216422282990f8e118c0c4819101420fb42c0810b0516010c128878c8143126c29b86d3122e111414c84630262215404487ed0e76288c3df4089893614dc36d86a1145a133c22286d10d5e006436989170dba17f442c8229087e10e4044829b053205ac35c84630356062414581030ae203b2044c4d1099e111424d801900ea0b5c2318135032603c41ea811e80eb111400c86b908fa06ac35b84f301da1af420e80268053134426788550936)))) (q (q (ReplayFast.packedGroup 6 0x1d3c0178739006600f43a4813f000e1cf402d8743092a226c26f400f8e72015c38881f70e9e04fc01e87490066001c39e805b00be1b4c48b86dd0b6e00bc2688011001e1ab40c881891251004601e8749027e133c268873901de1d4402f86d1113a1cec32482910a8e106c03889670492004202bc03d0e9200cc0fb874f0e7204fc01780070e7a1d0c077809b076e020401a810900ad016e017874303ee1d3c10582070e22016c39a405f83ee1d3c01e874914a200ca01ec02f115e1d0a00ac095002900ce0178743113208cc39c802f0e861d3413f873700661cd413882d1029a0adc0bc82cf022608c427e826104d600f41c882ee80b30d7c1634033805e1d0c44c822103ee019c3a7402f805e0da44bc809701de1d42017c033005e1ce2023c33703bd00ce00488390e2100be2c8874c805701dc4a640218ee21dec0048714802b076c00a4019808e008400c802f0f6e03643c2822d0aaa00ac41988cb13fa00cc03f807b00fa2054134828705a5011e017896f0f6d00be023802f0e59006600c872d008f26ac010403385da20d200cc0210aaa00ac01787b7003208b43c28033101227f446a82ed00f601f40308047070e01cc4b74033805e23443db402f804200240498808804300844688059006600840178585106900ce02f879e805f00bc3cf825d005620cc05385491012021c3a683f70066074c01087c70e162144396808501c201a44f386d10da6106c313889d10aa008c0b381cb00c6058a019c79f005e00ac4198809004200cc41a825d00b2029c03a8073805620cc043874d07ee1f1c38580850412038403486dd0da61b6c12985b710aa1a8447e82af005901664b7802080671614010402f80b200ac419880900421e14039802f104e01e409e8585088a00ac41980870e9a008408d872d010a20d42f1813112de0fdc29b80330da21b4c36d86af10aa1a8423f848100c610e427589ac80f320243c2879f0042261441a8549010e1d342d08815114a01e44b781fd07ee107c50a405980421e1402c82b680e72354010405f810e1d341138048805f1eac11c808c80431edc0438021005620cc3cf8083005e01cc02f878480e700ac4198827010e1d3444c80730e5a082c1218015011208dc41a4089812a14ac0158833010e1d3450e825f04920b4405581fe80e700ac419809b057a07841db81370fb600540588007056d00be01588330106209c3db80870e9a0084404800907ee025c396883500be1e14295806f052e0e1c017808903c204c401980b110d21f6c15b80cb02aa085411c844500e6194419f846281130024047872c81071edc45788090012020a010c089101200843db4089815e1cb443287b7010e1d34015883304161e7c12885b90c7e224c015853b1065021e48a872d047a1edc004824511322022041c8790e5900ae01587b70a6a00041dd402b805601d6428872c805714d401580bd00e900ae468802a80eb20cc3968009140901b6037877080cb06cc3374061912a06c410f40558c32227429c8575027a09ba028c0310e31011639680450b221c62022c0b700630144495856b048a1c44018804480a702541238014808b01143944051913202a2024c8cb002900c63988001015209f401882070e2a08cc02485370926125424d8271029a0b44396871d059a289c11880950d9209ac1b187e28093000401882330e2e09442a48243002a081c38a822101521bcc38d86d10dba1b6c44e88590d421b3c2bb85750516065c39281a5037e1cb402485630a620d7c27485650a06157c1a0851d087e0fe435b84eb007a053415b839104d50126257827f000e1c72018c001044214ec36e8859051209440184045915e02a201fc243002900c611987168057165c40440278e4a0024400402383a609740ce401984ce22a2006c44509360064328800c8033111424d8863058a111424d81330046006434286110c021b443318207041602ca011c2c5000e111424d86b10d6a1abc48b86030da2117c17181a10cc61344105834b090e00aa00cc2c5093600640a081a08033214c162849b088a11f40d58133000e006410380230a790066162847d0356006403080c50c160a74036805302020ce2011c2c5088a126c36886d30db6184435789170c06006423e845f05c6026426882eb05ce0ce4080838c803f111400f82930da6245c00686d10d5e214c24d84df004604cc0c480450189008e14986d3122e1ab4150801f0526126c0118027000e025418d8a32804f001c0b74023888a1b44357801906d2025c0ad401f800e007c1b48021812e219200fc00709360b5429b86dd0b6e0084433801f00460c4c40a4023800e0b5407480230a520c8c024833b1101008e01380430492001c16a825102de03a419d88a90ede14c418d88b10062020c4b2401f81d2007c011803f00aa01444004055865e14a4191888100930c84404403f804e021c3c4402784ae010a011c7150e5a095c19087308043081c1058021003f007c011872306761c92010c7150efa04843bd401f80461c8c01f8724803b133c2688026801b126c1a94007893614dc36886dd0da61b6c3578859122e1a840508299054a001c00e81c1038600343fd8207003e0084024830301720b5c03a4049888a126c00c81650c0e06cc34c82bb099e16cc099814310a611fc27584288043111424d85370da2) (ReplayFast.packedGroup 5 0x4c0178341004626e4036401187ee0a4c00886d2803b010c1b4806b00fe1ebc37e87a507ee001c020853b0f4e1b4415c889d0c32097409780250066012a00dc019008600042c881d6802b0fdc042802c801b0fd4268800c80270be403d82f2801b0aac06f4007904e001c2c887b2800f000c0308826800701ac000827d0006082c44c805101360d8c00383b70035001e035800104fa082c02880cd00d6000444c8233007e003418d83ed04fa082c02883a7002601bc20f843901621a6c15b889d0122001c4af400d800201ac13e820b00a2026c1b182f107060dfc150831f002601bc05882b701220034322895e80270004103853502221dbc3be8781113e0a4a001c003002601aa001c003034600fc00a806a800701ac00982570492000c0358001003e1dd418e87810df21dcc24d82331426254c06a86dd0da61b6c2fe89170d42014c11484df0032070c18989f5003a04c40c380eb03c5007612d825903060074000849b004e119c15282fa803f094412b824900020124168822911521e3c00f879a8007000403580570006012444c82210466003c0d1825904b609443cd86fb0f1a238c03886db03861a840c189f5012a007417e400380ae01ac039827d000601441db809b11320d8c00dc56506fd000e16a80010a6a09f429d86dd0db621642db86a1003601f41248257149a0c7450980030466014c3be841f111610f418c83ed0ad201dc186804d00f101f6000853b05ba1b72039c06b00920b4412481a30027003c00981de80af02b4035404d834e1fec07f81c104b6015a001c3a300060cd4026404189360044478403180620026004804080b3019c38c8715040e1cba026c05900e6013203dc3ad0429012e20b809f009501ce08a8072807b01ec01e8696801f0914007407b8826003a03cc0e3001d01de2b5833c80eb15ac13c40738ad6048a038c9290001018e1fb806280ab152c02a4067817e019a035c06b008101a602087ac80cf1dc451a82090f710196189801880c7021407940438086160400c404180320104030c5810085017e48f800e808301043ca893f001e01241aa81a300821e54000820b135600c2020c041044608940a3404180020944199804080b70ad40dd826a80af01941a44055899e12fa01ec405001d00ce28a851b0a920152017c16902da0bfa008c855122e0042014c6fd0f4a111424a817508be04d408f4027888e133c2304017804e1eba009c09d001d00460148012801f1d342c880c10e7207dc3a780ef0ea2017c36989170dba216409f803d0e9200cc22284950e761bd4003873d00b6003c23080170266004406781c1038624e406b401183ee)) (q (ReplayFast.packedGroup 4 0x19fc09288550f16088444e85fd0d3e1b4c2a483d900c610fc29b810d006e00ec24c824901460c02001c0150006003c01e80208037007400d80188023004400c400382ba000a010c15f0005007e0da8002803b0874001401b80ba000a00ac8d50005004e2388002802312a4001400d89b6000a005c1390005001e43c8002800b22bc00140018002075a001c04900320c4c00c8591000e010c001801b00d2001444c40078b22017c009801b017a14d4005800702e6011c02c400780860da4035801b07ee001c042802b0f5e02f43d286fd002214d422284950a6e1b4436e86d30db61abc2db8855122e0034350890b08720abc00a80590d22009c4d686790b41002e021836900d6001c00d805f0f4a1bf400887a7095e004c1fb808500561ebc05e82210466034c00582b9003a0adc168811300b601d200ec3690a6a016400e80208017001c00d804306d201ac3d286fd00220fdc22284950a6e1b4436e86d30db6189c1ec85fd10aa003435080630dae053c21c8039006e143400583010ae20152009c04300a220e4021836900d6006c02f80d30442010c1b4806b000e1e9437e80110f4e12bc01a8013009e1ebc03f877104e20b3a009c04306d201ac00387a50dfa00443d383f7092a14dc36886d30db6189c1ec8917001a1a8401482a1055e) (q (ReplayFast.packedGroup 1 0x240224001920a0064032801500360014006800100621e9403480510016004400f8013054201240018173010a0fdc01580671216005c53581dd0cea) (ReplayFast.packedGroup 0 0x380050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  intro h16 h44 h56 h58 h59 h62 h64 h73 h84 h90 h92 h122 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4132,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1390 u89 89) u92 92),Z2359,Z3477⟩,⟨(R (R u73 Z436 73) u89 89),Z1608,(R Z2618 u59 59),Z3716⟩,⟨(R u7 Z723 7),(R u37 Z1880 37),(R u128 Z2905 128),Z3921⟩,⟨Z1080,(R Z2167 u122 122),(R u128 (R u126 Z3292 126) 128),Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4150,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1500,Z2389,Z3578⟩,⟨Z499,Z1712,(R u84 Z2680 84),Z3762⟩,⟨Z801,(R u37 Z1912 37),(R u121 Z3027 121),Z3950⟩,⟨Z1117,Z2250,Z3321,Z4062⟩⟩,⟨⟨(R Z272 u5 5),(R u90 Z1543 90),(R u128 Z2477 128),Z3617⟩,⟨(R (R Z569 u16 16) u44 44),(R (R Z1763 u66 66) u97 97),(R u101 Z2732 101),Z3823⟩,⟨Z935,Z2011,(R (R Z3102 u92 92) u122 122),Z3970⟩,⟨Z1184,Z2269,Z3372,Z4087⟩⟩,⟨⟨Z334,Z1569,(R Z2563 u58 58),Z3665⟩,⟨(R u73 Z631 73),Z1837,(R u126 Z2793 126),Z3868⟩,⟨(R (R u84 Z1021 84) u92 92),(R u121 Z2096 121),(R u126 Z3194 126),Z4009⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u101 Z2311 101),Z3427,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4136 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1404,(R u126 Z2369 126),Z3503⟩,⟨Z458,(R (R Z1629 u16 16) u64 64),Z2642,Z3733⟩,⟨(R u71 Z736 71),(R u101 Z1891 101),(R u57 Z2925 57),Z3929⟩,⟨Z1089,(R (R Z2191 u44 44) u59 59),(R u128 (R u126 Z3301 126) 128),Z4049⟩⟩,⟨⟨⟨Z159,Z4155,Z159,Z159⟩,Z1514,Z2408,Z3591⟩,⟨(R Z514 u9 9),Z1728,(R u84 Z2686 84),Z3776⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),(R u121 Z3037 121),Z3954⟩,⟨(R u7 Z1146 7),Z2256,Z3327,Z4068⟩⟩,⟨⟨(R u7 Z304 7),Z1553,(R u57 Z2497 57),Z3632⟩,⟨Z590,Z1788,(R u101 Z2745 101),Z3833⟩,⟨(R u84 Z948 84),(R Z2034 u56 56),(R u57 Z3118 57),Z3974⟩,⟨(R u84 Z1215 84),(R u37 Z2278 37),Z3384,Z4097⟩⟩,⟨⟨(R u7 Z341 7),Z1581,(R Z2588 u122 122),Z3675⟩,⟨Z652,(R Z1844 u44 44),Z2806,Z3882⟩,⟨Z1028,Z2117,(R u126 (R Z3209 u122 122) 126),(R Z4013 u56 56)⟩,⟨Z1347,(R u101 Z2322 101),Z3434,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4141,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1461,(R u126 Z2374 126),Z3530⟩,⟨(R u73 Z470 73),Z1634,Z2646,Z3750⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),(R u121 Z2935 121),Z3939⟩,⟨Z1094,Z2205,(R u128 (R u126 Z3305 126) 128),Z4054⟩⟩,⟨⟨⟨Z185,Z4161,Z185,Z185⟩,(R u90 Z1532 90),Z2432,Z3599⟩,⟨(R u73 Z522 73),Z1734,(R u84 Z2693 84),Z3786⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),(R u121 Z3041 121),Z3959⟩,⟨(R u71 Z1161 71),Z2260,Z3333,Z4072⟩⟩,⟨⟨(R u7 Z316 7),Z1557,(R u121 Z2519 121),Z3647⟩,⟨(R Z597 u92 92),(R (R Z1814 u67 67) u97 97),Z2772,Z3858⟩,⟨(R u84 Z997 84),Z2056,(R u126 (R u121 Z3136 121) 126),Z3979⟩,⟨Z1232,(R u37 Z2287 37),Z3390,Z4105⟩⟩,⟨⟨(R u71 Z367 71),Z1590,(R Z2593 u122 122),Z3699⟩,⟨(R Z676 u16 16),Z1859,(R Z2829 u56 56),Z3886⟩,⟨Z1051,(R (R Z2138 u44 44) u58 58),Z3231,Z4035⟩,⟨(R Z1364 u59 59),Z2333,Z3446,Z4122⟩⟩⟩,⟨⟨⟨⟨Z61,Z4146,Z61,Z61⟩,Z1471,Z2383,Z3572⟩,⟨Z479,(R u37 (R u1 Z1666 1) 37),Z2655,Z3757⟩,⟨Z785,(R u37 Z1907 37),(R u121 Z2940 121),Z3945⟩,⟨Z1100,Z2219,(R u128 Z3315 128),Z4058⟩⟩,⟨⟨Z264,(R u126 Z1536 126),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3613⟩,⟨(R u73 Z531 73),Z1752,(R u37 Z2712 37),Z3806⟩,⟨(R u90 (R u84 Z905 84) 90),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3074 u58 58) u59 59) u64 64),Z3965⟩,⟨(R u71 Z1171 71),Z2265,Z3341,Z4076⟩⟩,⟨⟨(R u71 Z322 71),Z1562,Z2544,Z3656⟩,⟨Z609,Z1822,(R u126 Z2788 126),Z3862⟩,⟨(R u84 Z1012 84),(R u57 Z2070 57),(R u121 Z3149 121),Z4003⟩,⟨(R u90 Z1331 90),Z2299,Z3415,Z4109⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1603,Z2601,Z3710⟩,⟨Z703,Z1870,Z2839,Z3905⟩,⟨Z1076,(R (R Z2143 u44 44) u58 58),(R (R Z3236 u59 59) u64 64),Z4040⟩,⟨Z1384,Z2344,Z3455,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4133,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1391 u89 89) u92 92),(R u126 Z2361 126),Z3483⟩,⟨Z440,Z1611,(R Z2620 u59 59),Z3719⟩,⟨(R u7 Z725 7),(R u37 Z1885 37),Z2908,Z3923⟩,⟨Z1083,(R Z2168 u122 122),(R u128 (R u126 Z3293 126) 128),Z4045⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1502,Z2392,Z3582⟩,⟨Z500,Z1723,(R u84 Z2682 84),Z3763⟩,⟨Z802,(R u37 Z1913 37),(R u121 Z3028 121),Z3951⟩,⟨Z1124,Z2251,Z3322,Z4064⟩⟩,⟨⟨Z287,(R u126 (R u90 Z1544 90) 126),Z2488,Z3618⟩,⟨(R (R Z571 u16 16) u44 44),Z1765,(R u101 Z2736 101),Z3824⟩,⟨(R Z938 u20 20),Z2022,Z3105,Z3971⟩,⟨Z1196,Z2270,Z3373,Z4091⟩⟩,⟨⟨(R u7 Z335 7),Z1571,(R Z2565 u58 58),Z3666⟩,⟨Z635,(R Z1839 u44 44),(R u126 Z2794 126),Z3875⟩,⟨(R (R u84 Z1022 84) u92 92),(R u121 (R u73 Z2100 73) 121),(R u128 (R u126 Z3199 126) 128),Z4010⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2313 101),Z3428,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4137,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1413,Z2370,Z3505⟩,⟨(R (R Z464 u9 9) u26 26),(R (R Z1630 u16 16) u64 64),Z2643,Z3743⟩,⟨(R u71 Z739 71),(R u101 Z1892 101),(R u57 Z2926 57),(R Z3931 u56 56)⟩,⟨Z1091,(R (R Z2193 u44 44) u59 59),(R u128 (R u126 Z3302 126) 128),Z4050⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4157,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1525 u26 26) u62 62),Z2414,Z3593⟩,⟨(R Z515 u9 9),Z1729,(R u84 Z2688 84),Z3778⟩,⟨(R u1 Z823 1),(R u101 Z1937 101),(R u121 Z3038 121),Z3955⟩,⟨(R u7 Z1148 7),Z2257,Z3328,Z4069⟩⟩,⟨⟨(R u7 Z305 7),Z1554,(R u57 Z2503 57),Z3633⟩,⟨(R Z593 u92 92),Z1791,Z2748,Z3835⟩,⟨(R u84 Z950 84),(R Z2035 u56 56),(R u57 Z3123 57),Z3975⟩,⟨(R u84 Z1221 84),(R u37 Z2281 37),Z3385,Z4101⟩⟩,⟨⟨(R u7 Z344 7),Z1584,(R Z2589 u122 122),Z3689⟩,⟨(R Z673 u16 16),Z1846,Z2817,Z3883⟩,⟨Z1030,Z2122,Z3211,Z4014⟩,⟨Z1353,Z2325,Z3437,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4142,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1468,(R u126 Z2375 126),Z3531⟩,⟨(R u90 (R u73 Z472 73) 90),(R u128 Z1636 128),Z2647,Z3752⟩,⟨(R u71 Z748 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z2936 121),Z3941⟩,⟨Z1095,Z2213,(R u128 (R u126 Z3306 126) 128),Z4055⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4162 u56 56),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u126 (R u90 Z1533 90) 126),Z2435,Z3601⟩,⟨(R u73 Z523 73),Z1735,Z2700,Z3787⟩,⟨Z871,(R u37 (R u7 Z1971 7) 37),Z3050,Z3961⟩,⟨(R u71 Z1163 71),Z2262,Z3335,Z4073⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1558,(R u121 Z2525 121),Z3651⟩,⟨(R Z598 u92 92),(R (R Z1817 u67 67) u97 97),(R (R Z2777 u56 56) u62 62),Z3859⟩,⟨(R u84 Z999 84),Z2061,(R u126 (R u121 Z3137 121) 126),Z4000⟩,⟨(R u57 Z1248 57),(R u37 Z2290 37),Z3394,Z4106⟩⟩,⟨⟨(R u71 Z369 71),Z1592,Z2594,Z3704⟩,⟨(R Z678 u16 16),Z1867,(R Z2830 u56 56),Z3895⟩,⟨Z1058,(R (R Z2140 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),Z4036⟩,⟨(R Z1365 u59 59),Z2336,Z3449,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4147,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1495 u89 89),Z2385,Z3574⟩,⟨(R u90 Z482 90),(R u37 (R u1 Z1672 1) 37),Z2661,Z3758⟩,⟨Z790,(R u37 Z1908 37),(R u121 Z2942 121),Z3946⟩,⟨Z1101,Z2220,Z3318,Z4059⟩⟩,⟨⟨Z267,(R u90 Z1537 90),(R (R Z2459 u16 16) u64 64),Z3614⟩,⟨(R u73 Z535 73),Z1755,(R u37 Z2714 37),Z3816⟩,⟨(R u90 Z908 90),(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3966⟩,⟨(R u71 Z1172 71),Z2266,Z3351,Z4078⟩⟩,⟨⟨(R u71 Z331 71),Z1563,Z2557,Z3658⟩,⟨(R (R Z621 u5 5) u9 9),Z1825,(R u126 Z2790 126),Z3863⟩,⟨(R (R u84 Z1017 84) u92 92),(R u57 Z2076 57),(R u121 Z3150 121),Z4005⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u101 Z2304 101),Z3420,(R Z4110 u56 56)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1604,Z2613,Z3712⟩,⟨(R u7 Z716 7),(R u37 Z1873 37),Z2858,Z3907⟩,⟨Z1077,Z2144,(R u128 Z3246 128),Z4041⟩,⟨Z1385,Z2347,Z3456,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4134,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1400,(R u126 Z2365 126),Z3500⟩,⟨Z453,(R Z1627 u16 16),Z2640,Z3721⟩,⟨(R Z728 u16 16),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3925⟩,⟨Z1087,(R Z2169 u122 122),(R u128 (R u126 Z3294 126) 128),(R Z4046 u56 56)⟩⟩,⟨⟨⟨Z152,Z4153,Z152,Z152⟩,Z1503,Z2394,Z3586⟩,⟨Z503,Z1724,(R u84 Z2683 84),Z3764⟩,⟨Z803,Z1931,(R u121 Z3029 121),Z3952⟩,⟨(R u7 Z1139 7),Z2252,Z3324,Z4065⟩⟩,⟨⟨Z293,(R u126 (R u90 Z1545 90) 126),(R u57 Z2490 57),Z3619⟩,⟨(R (R Z572 u16 16) u44 44),Z1773,(R u101 Z2738 101),Z3825⟩,⟨(R Z940 u20 20),Z2026,(R u57 Z3116 57),Z3972⟩,⟨(R (R Z1205 u20 20) u56 56),Z2274,Z3376,Z4093⟩⟩,⟨⟨(R u7 Z338 7),Z1572,(R Z2566 u58 58),Z3668⟩,⟨(R u73 Z637 73),(R Z1840 u44 44),(R u126 Z2796 126),Z3880⟩,⟨Z1023,(R u121 Z2102 121),(R u128 (R u126 Z3200 126) 128),Z4011⟩,⟨Z1341,(R u101 Z2317 101),Z3430,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4139,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1415 u20 20) u26 26),(R u126 Z2371 126),Z3506⟩,⟨(R u73 Z467 73),(R (R Z1631 u16 16) u64 64),Z2644,Z3745⟩,⟨(R u71 Z740 71),(R u101 Z1895 101),(R u57 Z2928 57),Z3933⟩,⟨Z1092,(R (R Z2194 u44 44) u59 59),(R u128 (R u126 Z3303 126) 128),Z4051⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4158 u56 56),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u126 Z1530 126),Z2420,Z3595⟩,⟨(R Z519 u9 9),Z1730,(R u84 Z2689 84),Z3780⟩,⟨(R u1 Z825 1),(R u101 Z1938 101),(R u121 Z3039 121),(R Z3956 u56 56)⟩,⟨(R u7 Z1149 7),Z2258,Z3331,Z4070⟩⟩,⟨⟨(R u7 Z306 7),Z1555,(R u57 Z2506 57),Z3644⟩,⟨(R Z595 u92 92),Z1799,Z2753,Z3840⟩,⟨(R u84 Z952 84),Z2049,(R u57 Z3124 57),(R Z3976 u56 56)⟩,⟨(R u84 Z1225 84),(R u37 Z2284 37),Z3386,Z4103⟩⟩,⟨⟨(R Z360 u16 16),Z1585,(R Z2591 u122 122),Z3690⟩,⟨(R Z674 u16 16),Z1849,Z2821,Z3884⟩,⟨Z1032,Z2126,Z3225,Z4016⟩,⟨Z1358,Z2329,Z3439,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4143 u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1469,Z2377,Z3534⟩,⟨(R u90 (R u73 Z476 73) 90),(R u128 Z1642 128),Z2649,Z3754⟩,⟨(R u71 Z749 71),Z1905,(R u121 Z2937 121),Z3943⟩,⟨Z1097,Z2217,(R u128 Z3307 128),Z4056⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4164 u56 56),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1534,Z2437,Z3602⟩,⟨Z525,Z1749,(R u37 Z2703 37),Z3791⟩,⟨Z883,(R u37 (R u7 Z1973 7) 37),Z3052,Z3963⟩,⟨(R u71 Z1167 71),Z2263,Z3337,Z4074⟩⟩,⟨⟨(R u71 Z320 71),Z1559,(R (R Z2537 u81 81) u97 97),Z3652⟩,⟨Z599,Z1818,(R u126 Z2781 126),Z3860⟩,⟨(R u84 Z1000 84),Z2064,(R u126 (R u121 Z3138 121) 126),Z4001⟩,⟨(R u57 Z1250 57),(R u37 Z2291 37),Z3395,Z4107⟩⟩,⟨⟨(R u71 Z370 71),Z1597,Z2597,Z3707⟩,⟨Z681,Z1868,Z2833,Z3897⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2141 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),Z4038⟩,⟨(R Z1366 u59 59),Z2340,Z3452,(R Z4124 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4148,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1496 u89 89),Z2386,Z3575⟩,⟨(R u90 Z485 90),(R u37 (R u1 Z1677 1) 37),Z2674,Z3759⟩,⟨Z791,(R u37 Z1909 37),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3948⟩,⟨Z1102,Z2221,Z3319,Z4060⟩⟩,⟨⟨(R Z269 u5 5),(R u90 Z1538 90),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3615⟩,⟨Z546,(R (R Z1760 u66 66) u97 97),(R u37 Z2716 37),Z3820⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3076 u44 44) u58 58) u59 59),Z3968⟩,⟨(R u71 Z1175 71),Z2267,Z3357,Z4079⟩⟩,⟨⟨(R u71 Z332 71),Z1566,Z2560,Z3661⟩,⟨(R (R Z625 u5 5) u9 9),Z1830,Z2791,Z3864⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z2086 u9 9),(R u128 (R u126 Z3186 126) 128),Z4007⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u101 Z2307 101),Z3424,Z4111⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1606,(R Z2615 u59 59),Z3713⟩,⟨(R u7 Z720 7),(R u37 Z1876 37),(R u128 Z2896 128),Z3909⟩,⟨Z1078,(R Z2164 u122 122),Z3263,Z4042⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z2354 u62 62),Z3458,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4135,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1401,(R u126 Z2367 126),Z3501⟩,⟨Z455,(R Z1628 u64 64),Z2641,Z3722⟩,⟨(R u71 Z733 71),(R u101 Z1889 101),(R u57 Z2924 57),Z3927⟩,⟨Z1088,Z2170,(R u128 Z3298 128),Z4047⟩⟩,⟨⟨⟨Z154,(R Z4154 u56 56),Z154,Z154⟩,Z1508,Z2401,Z3589⟩,⟨Z512,Z1726,Z2685,Z3775⟩,⟨Z808,(R u101 Z1932 101),(R u121 Z3036 121),Z3953⟩,⟨(R u7 Z1145 7),Z2253,Z3326,Z4067⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u126 Z1546 126),(R u57 Z2493 57),Z3620⟩,⟨Z587,Z1787,(R u101 Z2742 101),Z3830⟩,⟨(R Z942 u20 20),Z2029,(R u57 Z3117 57),Z3973⟩,⟨(R u84 Z1213 84),Z2275,Z3382,(R Z4095 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),Z1580,(R Z2567 u58 58),Z3670⟩,⟨(R Z649 u69 69),(R Z1842 u44 44),(R u126 Z2799 126),Z3881⟩,⟨Z1025,(R u121 (R u73 Z2106 73) 121),(R u126 Z3204 126),Z4012⟩,⟨Z1344,(R u101 Z2320 101),Z3432,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1418 u20 20) u26 26),(R u126 Z2372 126),Z3519⟩,⟨(R u90 (R u73 Z469 73) 90),(R (R Z1632 u16 16) u64 64),Z2645,Z3746⟩,⟨(R u71 Z745 71),(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3937⟩,⟨Z1093,(R (R Z2195 u44 44) u59 59),(R u128 (R u126 Z3304 126) 128),Z4053⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4159,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u90 Z1531 90),Z2430,Z3596⟩,⟨(R u73 Z520 73),Z1732,(R u84 Z2692 84),Z3784⟩,⟨Z833,(R u101 Z1941 101),(R u121 Z3040 121),Z3957⟩,⟨(R u71 Z1158 71),Z2259,Z3332,Z4071⟩⟩,⟨⟨(R u7 Z315 7),Z1556,(R u121 Z2516 121),Z3645⟩,⟨(R Z596 u92 92),(R (R Z1813 u67 67) u97 97),Z2760,Z3854⟩,⟨(R (R Z969 u67 67) u81 81),Z2054,(R u126 (R u121 Z3132 121) 126),Z3977⟩,⟨(R u84 Z1227 84),(R u37 Z2285 37),Z3388,Z4104⟩⟩,⟨⟨(R u71 Z365 71),Z1586,(R Z2592 u122 122),Z3696⟩,⟨(R Z675 u16 16),Z1853,Z2824,Z3885⟩,⟨(R Z1049 u5 5),Z2135,Z3226,Z4034⟩,⟨(R Z1363 u59 59),Z2330,Z3443,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4144,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1470,Z2382,Z3545⟩,⟨(R u90 Z478 90),(R u128 Z1648 128),Z2650,Z3756⟩,⟨(R u71 Z751 71),(R u37 Z1906 37),(R u121 Z2939 121),Z3944⟩,⟨Z1099,Z2218,(R u128 Z3308 128),Z4057⟩⟩,⟨⟨⟨Z261,Z4166,Z261,Z261⟩,(R u126 Z1535 126),(R (R Z2456 u44 44) u64 64),Z3604⟩,⟨Z529,Z1750,(R u37 Z2710 37),Z3801⟩,⟨(R u90 (R u84 Z901 84) 90),(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3964⟩,⟨(R u71 Z1169 71),Z2264,Z3339,(R Z4075 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z1560,Z2541,Z3654⟩,⟨Z602,Z1819,(R u126 Z2784 126),Z3861⟩,⟨(R u84 Z1006 84),(R u57 Z2067 57),(R u121 Z3144 121),Z4002⟩,⟨(R u57 Z1253 57),(R u37 Z2294 37),Z3397,Z4108⟩⟩,⟨⟨Z386,Z1598,Z2600,Z3708⟩,⟨Z701,Z1869,Z2837,Z3901⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2142 u58 58),(R (R Z3234 u59 59) u64 64),Z4039⟩,⟨(R Z1367 u59 59),Z2342,Z3454,(R Z4125 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4149 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1498 u89 89),Z2388,Z3577⟩,⟨Z493,(R u37 (R u1 Z1678 1) 37),(R u84 Z2677 84),Z3760⟩,⟨Z795,(R u37 Z1911 37),(R u121 Z3026 121),Z3949⟩,⟨Z1109,Z2222,Z3320,(R Z4061 u56 56)⟩⟩,⟨⟨(R Z270 u5 5),(R u126 (R u90 Z1539 90) 126),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3616⟩,⟨Z549,(R (R Z1761 u66 66) u97 97),Z2722,Z3821⟩,⟨Z932,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3078 u44 44) u58 58) u64 64),Z3969⟩,⟨Z1182,Z2268,Z3359,Z4085⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1568,(R Z2562 u58 58),Z3663⟩,⟨(R u73 Z626 73),Z1831,Z2792,Z3866⟩,⟨(R (R u84 Z1020 84) u92 92),(R u121 Z2093 121),(R u128 (R u126 Z3188 126) 128),Z4008⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u101 Z2310 101),Z3425,Z4113⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z1607,(R Z2616 u59 59),Z3715⟩,⟨(R u7 Z722 7),(R u37 Z1879 37),(R u128 Z2900 128),Z3915⟩,⟨Z1079,(R Z2166 u122 122),(R u128 (R u126 Z3291 126) 128),Z4043⟩,⟨(R (R Z1389 u89 89) u92 92),(R u126 Z2358 126),Z3467,Z4131⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
