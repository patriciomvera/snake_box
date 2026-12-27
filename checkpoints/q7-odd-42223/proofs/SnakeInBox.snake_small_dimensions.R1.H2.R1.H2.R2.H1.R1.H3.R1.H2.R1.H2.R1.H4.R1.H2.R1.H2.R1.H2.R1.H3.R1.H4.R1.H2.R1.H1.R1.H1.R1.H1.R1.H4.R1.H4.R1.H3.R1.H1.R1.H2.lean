import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2479550 : Store4 := (node (node (node (node (node (lf 286725) (lf 7449600047) (lf 1826911) (lf 3277151)) (node (lf 3288604689) (lf 16778674330) (lf 61029808136231) (lf 13423050824)) (node (lf 10805813403) (lf 12175328519692063703106) (lf 17248936173) (lf 14362001475)) (node (lf 99517145063557) (lf 47834326425623) (lf 17114816731) (lf 99517145063557))) (node (node (lf 1122437) (lf 11879653521) (lf 9371954918371161194702) (lf 11275395112)) (node (lf 12147990675) (lf 565315) (lf 7047274537) (lf 11274977320)) (node (lf 10805829787) (lf 7315628109) (lf 974899) (lf 126457259802696)) (node (lf 127004935774371) (lf 48934106603545) (lf 1153061709118619886) (lf 127004935774371))) (node (node (lf 22541666164741) (lf 16443187381) (lf 9445746397716005126304) (lf 14362001415)) (node (lf 84023517438318590189256710) (lf 125907840344261) (lf 7449976939) (lf 15302295652)) (node (lf 123708011454623) (lf 909391) (lf 2023603) (lf 15301640276)) (node (lf 468400752277372936) (lf 5973286937) (lf 3178761) (lf 468400752277372936))) (node (node (lf 647185) (lf 1107986675685179542) (lf 1876069) (lf 13087473688)) (node (lf 396334361072549896) (lf 44535120453701) (lf 15906726117) (lf 13423345736)) (node (lf 15235063971) (lf 15101206673) (lf 7986798679) (lf 15235063971)) (node (lf 15771984035) (lf 16846151899) (lf 3350935) (lf 15771984035)))) (node (node (node (lf 1335429) (lf 16040468655) (lf 53332690001951) (lf 3244399)) (node (lf 11879456909) (lf 69823216672799) (lf 4353927054535982366758) (lf 15033663584)) (node (lf 14832378013) (lf 1925325) (lf 15906709681) (lf 15301640259)) (node (lf 810740302977712260) (lf 4353827965996922093590) (lf 893021) (lf 810740302977712260))) (node (node (lf 1351813) (lf 3691405331) (lf 53332690051153) (lf 12214919222)) (node (lf 12147990661) (lf 1614019) (lf 57731139051561) (lf 126455112319016)) (node (lf 14966579355) (lf 15906513101) (lf 811091) (lf 14362001487)) (node (lf 127005338427555) (lf 5973401673) (lf 17249067233) (lf 127005338427555))) (node (node (lf 40134926016521) (lf 34638307680279) (lf 6913040483) (lf 15301640199)) (node (lf 100615985504407) (lf 918844288368394372) (lf 16040960235) (lf 13087719478)) (node (lf 123708011454621) (lf 1958095) (lf 1859795) (lf 125358687682646)) (node (lf 128104447402149) (lf 123709622395033) (lf 3244303) (lf 128104447402149))) (node (node (lf 1187975) (lf 101717107974297) (lf 486444291670442020) (lf 10201235480)) (node (lf 14564139161) (lf 3837319124235667931144) (lf 69826438324327) (lf 14362869846)) (node (lf 8338730055520019054755) (lf 5704933395) (lf 17114783959) (lf 8338730055520019054755)) (node (lf 401445) (lf 1810525) (lf 3211591) (lf 401445)))) (node (node (node (lf 1335443) (lf 1450033) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 3422740499) (lf 141300197630113) (lf 9076843046387410583718) (lf 12080971816)) (node (lf 4228128799) (lf 1925315) (lf 1153052362330144976) (lf 17046683715)) (node (lf 30239724216359) (lf 9076798002144061571222) (lf 69826438225983) (lf 30239724216359))) (node (node (lf 73735) (lf 12148170899) (lf 436900846807679008) (lf 1105987)) (node (lf 1237015) (lf 1613893) (lf 128108608659625) (lf 1474627)) (node (lf 53328528793625) (lf 13758931085) (lf 2023669) (lf 15301640271)) (node (lf 8486285992611741450374) (lf 6510288981) (lf 3187075) (lf 8486285992611741450374))) (node (node (lf 110511187370117) (lf 531458844581576742) (lf 6913024035) (lf 17046683655)) (node (lf 118209782145171) (lf 98530627489893313900199942) (lf 9224444023324234498218) (lf 12214501430)) (node (lf 123708011454609) (lf 53331750363153) (lf 16443547829) (lf 126458870415456)) (node (lf 8560118009301034123428) (lf 123159866572952) (lf 3211543) (lf 8560118009301034123428))) (node (node (lf 1433759) (lf 106115288703145) (lf 8707908163813707907236) (lf 126454038577176)) (node (lf 10671595675) (lf 8560262142083443769540) (lf 16040943847) (lf 17047224446)) (node (lf 6778298403) (lf 14430134419) (lf 16577650871) (lf 6778298403)) (node (lf 7315169293) (lf 6510321749) (lf 3195211) (lf 7315169293)))) (node (node (node (lf 1089541) (lf 11879702697) (lf 140202833862871) (lf 10201653272)) (node (lf 10403111059) (lf 140750441808032) (lf 7047274597) (lf 13087604776)) (node (lf 4228112407) (lf 6241787981) (lf 1153052362061512880) (lf 13422461000)) (node (lf 56628540203047) (lf 1777753) (lf 572024230268092478) (lf 56628540203047))) (node (node (lf 1122439) (lf 1466531) (lf 123710025113761) (lf 1105999)) (node (lf 30238650343447) (lf 55531042021381) (lf 15638241481) (lf 1695924)) (node (lf 106113677910173) (lf 1695823) (lf 2007219) (lf 17046683727)) (node (lf 57727112241161) (lf 5973385241) (lf 3260675) (lf 57727112241161))) (node (node (lf 110512261243017) (lf 828762948696850582) (lf 15369789603) (lf 12080840728)) (node (lf 1253401) (lf 7896134315035445444742) (lf 893035) (lf 126456051843126)) (node (lf 3615787041520735256611) (lf 15101206733) (lf 974903) (lf 139653412798566)) (node (lf 8560118009301034107016) (lf 14832853203) (lf 3309863) (lf 8560118009301034107016))) (node (node (lf 5435957261) (lf 833265998702641304) (lf 1892455) (lf 12215091254)) (node (lf 10671579283) (lf 8560262142083443753096) (lf 17114718383) (lf 1597519)) (node (lf 6778298373) (lf 50583441154130) (lf 1007707) (lf 6778298373)) (node (lf 4228259887) (lf 123709890977949) (lf 3178833) (lf 4228259887))))) (node (node (node (node (lf 9518817198302440767492) (lf 4058562945784431853606) (lf 53332690034775) (lf 3318163)) (node (lf 5436088337) (lf 16778608794) (lf 4353927054535982596166) (lf 1695900)) (node (lf 88521223397517) (lf 1695949) (lf 16040960209) (lf 14362894422)) (node (lf 125906229469349) (lf 52232641372183) (lf 2089211) (lf 125906229469349))) (node (node (lf 11074084997) (lf 12953460881) (lf 8265145767599913156766) (lf 1474567)) (node (lf 10537345157) (lf 581699) (lf 57731273269289) (lf 117659019165736)) (node (lf 10805829783) (lf 3984911095072614285324) (lf 1007715) (lf 139651399532616)) (node (lf 100617059377319) (lf 53332287348809) (lf 1153061709118619870) (lf 100617059377319))) (node (node (lf 40134925950981) (lf 1098979476296319140) (lf 9445746397715736690848) (lf 14362402902)) (node (lf 84023517546408279781031942) (lf 112713432342661) (lf 7449960547) (lf 15436513382)) (node (lf 106113677893785) (lf 1712335) (lf 2056419) (lf 15435874388)) (node (lf 468400752277356552) (lf 123709622509769) (lf 3211529) (lf 468400752277356552))) (node (node (lf 647199) (lf 1107986125593821334) (lf 486445941139456068) (lf 109961363914776)) (node (lf 48380659310600) (lf 40136939708425) (lf 15906676941) (lf 1572943)) (node (lf 11476983971) (lf 1728595) (lf 7986798647) (lf 11476983971)) (node (lf 128654538793122) (lf 14967070875) (lf 3178821) (lf 128654538793122)))) (node (node (node (lf 1597573) (lf 11745452199) (lf 69825498701855) (lf 3285391)) (node (lf 14026940553) (lf 1432213954964602910) (lf 9076870068535266394310) (lf 15302099044)) (node (lf 990879889489084556) (lf 1794255) (lf 17248886993) (lf 15302418532)) (node (lf 1368103) (lf 4353854988144777674774) (lf 8188166236) (lf 1368103))) (node (node (lf 1613957) (lf 12282405043) (lf 53332689952801) (lf 1572871)) (node (lf 85772108710020) (lf 1630403) (lf 7047028777) (lf 139649252048936)) (node (lf 14966579351) (lf 14027432077) (lf 811059) (lf 14362992726)) (node (lf 127005875298467) (lf 48934106505241) (lf 17249067201) (lf 127005875298467))) (node (node (lf 40134926082057) (lf 30239992635415) (lf 7181475939) (lf 15301927012)) (node (lf 118208171548823) (lf 1026932878448541828) (lf 16846266603) (lf 109963377180726)) (node (lf 106113677861009) (lf 1712209) (lf 1859763) (lf 126458199326806)) (node (lf 97318121808009) (lf 123159866687688) (lf 3260687) (lf 97318121808009))) (node (node (lf 1695889) (lf 106115288719529) (lf 486445941139210276) (lf 117657945423896)) (node (lf 7969822190145161576584) (lf 3837319128084159971336) (lf 69826438291503) (lf 15033958496)) (node (lf 1351717) (lf 6107619411) (lf 17114783927) (lf 1351717)) (node (lf 401421) (lf 53332555817045) (lf 3227975) (lf 401421)))) (node (node (node (lf 1597587) (lf 3288719401) (lf 123710025195735) (lf 3187075)) (node (lf 369322658980085779) (lf 106115221553312) (lf 9076870068535266164902) (lf 100066832859176)) (node (lf 6375612447) (lf 1925339) (lf 1153052362330144944) (lf 17047249022)) (node (lf 56628003282983) (lf 9076770979996205891734) (lf 572024230805094494) (lf 56628003282983))) (node (node (lf 188423) (lf 1499315) (lf 436899747296051232) (lf 1597575)) (node (lf 17044108140563) (lf 55531042054213) (lf 15638257865) (lf 1597620)) (node (lf 53328528744465) (lf 15906611405) (lf 2056437) (lf 15302516836)) (node (lf 8486322024707295297670) (lf 53332287332377) (lf 3195139) (lf 8486322024707295297670))) (node (node (lf 110512261111941) (lf 531458844581576726) (lf 106993846205060452603936802) (lf 17046757502)) (node (lf 118209782210711) (lf 98531217785703672605851654) (lf 1941613) (lf 117659958689846)) (node (lf 8264866511433774596240) (lf 12396576851988690042896) (lf 1040503) (lf 139653010145376)) (node (lf 8560081976655523119240) (lf 6376104027) (lf 3277079) (lf 8560081976655523119240))) (node (node (lf 927837191354318982) (lf 106115288703129) (lf 9003056068993060733092) (lf 139648178307096)) (node (lf 120407194837147) (lf 8560226109437932765320) (lf 17114718443) (lf 13422362691)) (node (lf 2751766533) (lf 14698569875) (lf 2056315) (lf 2751766533)) (node (lf 892941) (lf 6510321741) (lf 3244363) (lf 892941)))) (node (node (node (lf 2483101701) (lf 12953460911) (lf 123710025162911) (lf 1277959)) (node (lf 12013756563) (lf 1153027619828400288) (lf 57731273498697) (lf 109962437656616)) (node (lf 6375596055) (lf 7315529805) (lf 1153051262549885104) (lf 117661166649416)) (node (lf 88859811084653856798556166) (lf 53332287348821) (lf 572022031244836926) (lf 88859811084653856798556166))) (node (node (lf 1237127) (lf 1466515) (lf 9445746397716005191888) (lf 1695879)) (node (lf 47832447000599) (lf 97926090784102505085681668) (lf 15638241449) (lf 1474644)) (node (lf 123705863954589) (lf 663631) (lf 2056439) (lf 17047347326)) (node (lf 216195324652584968) (lf 6510288969) (lf 3285391) (lf 216195324652584968))) (node (node (lf 6198790635083801870468) (lf 1107986675685277862) (lf 15772475619) (lf 100065759117336)) (node (lf 18143619768329) (lf 8486430125394151096454) (lf 7315693645) (lf 139650191573046)) (node (lf 11208532131) (lf 15101206729) (lf 8523800679) (lf 11208532131)) (node (lf 1400875) (lf 16846135515) (lf 3326247) (lf 1400875))) (node (node (lf 2214731785) (lf 864792845495894168) (lf 61029942616135) (lf 1573020)) (node (lf 14698143899) (lf 647245) (lf 140203773485287) (lf 1695939)) (node (lf 99517145063587) (lf 48384216547396) (lf 8523833451) (lf 99517145063587)) (node (lf 7449485359) (lf 123709890863261) (lf 3342673) (lf 7449485359))))) (node (node (node (node (lf 1106053) (lf 11879702699) (lf 69825498701915) (lf 3195235)) (node (lf 5436219409) (lf 137450900242586) (lf 4353927054535982596134) (lf 1278036)) (node (lf 10537361549) (lf 1679555) (lf 16040960177) (lf 15033172035)) (node (lf 125905424130181) (lf 4353854988144777773126) (lf 2056427) (lf 125905424130181))) (node (node (lf 13221568645) (lf 864788446912512144) (lf 9371954918371161129118) (lf 1474695)) (node (lf 12147990681) (lf 680003) (lf 7047258185) (lf 123156577386536)) (node (lf 14966595743) (lf 14027432133) (lf 1007699) (lf 688207)) (node (lf 127005338443943) (lf 6510288983) (lf 1153061709118554334) (lf 127005338443943))) (node (node (lf 22541666230281) (lf 1499191) (lf 9445746396616225063072) (lf 15033171975)) (node (lf 100615582834835) (lf 125907571875973) (lf 7449960491) (lf 17047126142)) (node (lf 106113677893777) (lf 1695943) (lf 2056403) (lf 17046683732)) (node (lf 97318121824421) (lf 123709622509721) (lf 3162383) (lf 97318121824421))) (node (node (lf 647215) (lf 106115288719541) (lf 486445941139456036) (lf 10201194520)) (node (lf 12416393367) (lf 44535120453641) (lf 130307833233612) (lf 1695936)) (node (lf 12013854883) (lf 5839167571) (lf 7986667575) (lf 12013854883)) (node (lf 352293) (lf 16846119067) (lf 3227973) (lf 352293)))) (node (node (node (lf 1204359) (lf 16040452267) (lf 69825364451415) (lf 3309935)) (node (lf 11879587985) (lf 106115288670369) (lf 9076870068535266394278) (lf 15436316774)) (node (lf 1302559) (lf 1925327) (lf 17248886961) (lf 15435874371)) (node (lf 30239321546787) (lf 9076798002144061571270) (lf 2089087) (lf 30239321546787))) (node (node (lf 13221798021) (lf 1482931) (lf 436900847076180048) (lf 1572999)) (node (lf 98966248243332) (lf 1728707) (lf 15638257893) (lf 12215287862)) (node (lf 999887088878043286) (lf 14832738501) (lf 679987) (lf 15033172047)) (node (lf 127005875364007) (lf 5973401625) (lf 141304358772929) (lf 127005875364007))) (node (node (lf 79790579942186610048679940) (lf 34638307581975) (lf 6778806307) (lf 15435874311)) (node (lf 118209782161559) (lf 1630279) (lf 15906726059) (lf 12214460470)) (node (lf 123705863905425) (lf 53331750395977) (lf 1728691) (lf 139652339056726)) (node (lf 101716705222793) (lf 123159866687640) (lf 3293455) (lf 101716705222793))) (node (node (lf 1302663) (lf 106115288719513) (lf 9003074085041039229124) (lf 123155503644696)) (node (lf 155033153003538) (lf 3837319128084159954952) (lf 13503516619794991923246) (lf 15302393956)) (node (lf 2751766563) (lf 5839151123) (lf 16577781975) (lf 2751766563)) (node (lf 892977) (lf 6510321755) (lf 3342663) (lf 892977)))) (node (node (node (lf 1597603) (lf 3288670225) (lf 140202833862875) (lf 3219847)) (node (lf 1237139) (lf 140750441873584) (lf 9076870067985174806694) (lf 12886278184)) (node (lf 2080595991) (lf 1053962173398220994) (lf 1071986469257216176) (lf 13422420040)) (node (lf 56628540153895) (lf 9076798002144061472918) (lf 572024230805094462) (lf 56628540153895))) (node (node (lf 319495) (lf 12282388643) (lf 123710025212121) (lf 13422362631)) (node (lf 30238247673875) (lf 46734143692805) (lf 15638257833) (lf 13423247432)) (node (lf 1297054836638023696) (lf 15906480269) (lf 2007267) (lf 15435874383)) (node (lf 1384489) (lf 5973385289) (lf 3227907) (lf 1384489))) (node (node (lf 110511187435657) (lf 531454995955236886) (lf 15504023779) (lf 10470227992)) (node (lf 6715326495144419672198) (lf 98531217821735768159698950) (lf 7315742821) (lf 123157516910646)) (node (lf 1335331) (lf 123709085556937) (lf 974951) (lf 126459138850916)) (node (lf 8560118005452542083208) (lf 4501428942933745877018) (lf 3277083) (lf 8560118005452542083208))) (node (node (lf 1187857) (lf 101716973658265) (lf 9003074083391570215076) (lf 11275567144)) (node (lf 10537361555) (lf 8560262138234951729288) (lf 17114718439) (lf 13423370312)) (node (lf 6778331173) (lf 51132995625029) (lf 1040507) (lf 6778331173)) (node (lf 486415150853947404) (lf 6241820749) (lf 3260747) (lf 486415150853947404)))) (node (node (node (lf 4630585349) (lf 106114751733905) (lf 140202833862815) (lf 1278087)) (node (lf 10537345171) (lf 1153027619828400288) (lf 57731273498665) (lf 11274936360)) (node (lf 6375858207) (lf 6241755205) (lf 1007735) (lf 123158724870216)) (node (lf 96218610196643) (lf 48934106603593) (lf 140204578824415) (lf 96218610196643))) (node (node (lf 1368199) (lf 12416622771) (lf 8302034753247350751392) (lf 688135)) (node (lf 47832446984211) (lf 97926681079912863791333380) (lf 128108474212521) (lf 14362771542)) (node (lf 106113677910169) (lf 647239) (lf 2023651) (lf 14362001492)) (node (lf 468400752277372964) (lf 53332287234073) (lf 3326211) (lf 468400752277372964))) (node (node (lf 1155085) (lf 1107986675685277846) (lf 15504007331) (lf 12886147096)) (node (lf 48380659310614) (lf 8486466157489704943750) (lf 893029) (lf 1572931)) (node (lf 11476967587) (lf 123709085524113) (lf 8523800663) (lf 11476967587)) (node (lf 11745452195) (lf 14832853147) (lf 3211583) (lf 11745452195))) (node (node (lf 3288473609) (lf 11946770586) (lf 61029808365639) (lf 1278019)) (node (lf 14698111123) (lf 745551) (lf 140203773452463) (lf 688195)) (node (lf 125905424130211) (lf 50583441154116) (lf 8523833435) (lf 125905424130211)) (node (lf 4228243495) (lf 123160135155916) (lf 3277149) (lf 4228243495))))) (node (node (node (node (lf 1204357) (lf 11879702695) (lf 69825498701911) (lf 3211631)) (node (lf 2951695242168969035784) (lf 69823216672815) (lf 4353900032388126785574) (lf 14362574934)) (node (lf 14832345243) (lf 1794253) (lf 16040927409) (lf 15033983072)) (node (lf 125906229436549) (lf 4353854988144777773078) (lf 2056411) (lf 125906229436549))) (node (node (lf 1155205) (lf 3691405347) (lf 1843297) (lf 12214255623)) (node (lf 12147957893) (lf 811075) (lf 7047258153) (lf 125355600674856)) (node (lf 10671579287) (lf 14832771277) (lf 1007667) (lf 1695828)) (node (lf 127005875314855) (lf 53332287348761) (lf 1153061708850118878) (lf 127005875314855))) (node (node (lf 40133852274697) (lf 34638307680295) (lf 1859683) (lf 15033491552)) (node (lf 118207768879251) (lf 1026932878649893058) (lf 4501501009324950700074) (lf 12886392886)) (node (lf 123705863938193) (lf 1827023) (lf 2056371) (lf 123159664394326)) (node (lf 92919941079177) (lf 119311441666201) (lf 3211535) (lf 92919941079177))) (node (node (lf 9961593105864873607174) (lf 101717107974313) (lf 468429893160960036) (lf 13892780056)) (node (lf 88520954929289) (lf 3837319128084159971396) (lf 1957999) (lf 1572948)) (node (lf 15235113123) (lf 6107603027) (lf 17114783975) (lf 15235113123)) (node (lf 892971) (lf 9224371956933029675162) (lf 3342661) (lf 892971)))) (node (node (node (lf 1335431) (lf 16040452263) (lf 69825364418591) (lf 3342703)) (node (lf 1204243) (lf 141300197695665) (lf 8781695141208057757862) (lf 17046929534)) (node (lf 2214846487) (lf 1794243) (lf 15638077617) (lf 15436636262)) (node (lf 56627600613411) (lf 8191327264458147414166) (lf 69827243663423) (lf 56627600613411))) (node (node (lf 1105927) (lf 12148170915) (lf 436900847076180000) (lf 1597447)) (node (lf 98966516678788) (lf 1859779) (lf 128108608659657) (lf 1573044)) (node (lf 1318945) (lf 15906480325) (lf 549504032302579762) (lf 15034081376)) (node (lf 6715398561535624495238) (lf 53332287332425) (lf 17248821441) (lf 6715398561535624495238))) (node (node (lf 79791760533807327459983364) (lf 279253416822489110) (lf 7181492323) (lf 15436144742)) (node (lf 118208171532435) (lf 56630687899719) (lf 16040943787) (lf 13893025846)) (node (lf 123708011454617) (lf 53331750395921) (lf 9224480056518695862450) (lf 125359358771296)) (node (lf 6789194545579406164104) (lf 119311374549144) (lf 3326223) (lf 6789194545579406164104))) (node (node (lf 1433735) (lf 101717107875993) (lf 9003074085041039229092) (lf 125354526933016)) (node (lf 155037179559963) (lf 114912455614661) (lf 13503584176538449985582) (lf 15436611686)) (node (lf 55528088969251) (lf 14698602707) (lf 16577781943) (lf 55528088969251)) (node (lf 892965) (lf 6241869909) (lf 3162443) (lf 892965)))) (node (node (node (lf 873787397950718084) (lf 106114751783081) (lf 123710025195679) (lf 10200743943)) (node (lf 1269907) (lf 140750441873568) (lf 1908841) (lf 11274838056)) (node (lf 6375596059) (lf 1679437) (lf 1153052362329948336) (lf 13893173320)) (node (lf 30239724199971) (lf 9076798001593970114710) (lf 572024230804963390) (lf 30239724199971))) (node (node (lf 581639) (lf 12282388627) (lf 123710025212065) (lf 13422878792)) (node (lf 47830433718291) (lf 55531042086981) (lf 128108608430249) (lf 1474639)) (node (lf 1297089471455674384) (lf 8707854109071898083468) (lf 2007251) (lf 15436734566)) (node (lf 22542605918217) (lf 48933972287513) (lf 3252619) (lf 22542605918217))) (node (node (lf 110512261177481) (lf 531458844581478422) (lf 15772459235) (lf 92369177608216)) (node (lf 7895918115861830975622) (lf 127008023060679) (lf 7315742821) (lf 125356540198966)) (node (lf 2617548835) (lf 14027432137) (lf 974935) (lf 139653278580836)) (node (lf 8560118009301034123400) (lf 14967087323) (lf 3178785) (lf 8560118009301034123400))) (node (node (lf 2214731789) (lf 106115288604825) (lf 9003074085041038983332) (lf 1474716)) (node (lf 14698127515) (lf 8560262142083443769480) (lf 16040911023) (lf 1695811)) (node (lf 55528088969221) (lf 414379549934633028) (lf 1007723) (lf 55528088969221)) (node (lf 1433647) (lf 12839366271999406669900) (lf 3342667) (lf 1433647)))) (node (node (node (lf 4630814725) (lf 12953460905) (lf 140202699612375) (lf 11274616839)) (node (lf 12147957907) (lf 1597507) (lf 7047274569) (lf 13892911144)) (node (lf 3468267126628559306774) (lf 7315497029) (lf 974947) (lf 125357748158536)) (node (lf 100616656707747) (lf 5973401685) (lf 9445881521099734106334) (lf 100616656707747))) (node (node (lf 1630343) (lf 12416622757) (lf 9445746397716005191840) (lf 1106004)) (node (lf 47832447049751) (lf 97926681115943859833552900) (lf 15638012073) (lf 15033860192)) (node (lf 123705863954585) (lf 778319) (lf 2023635) (lf 15033172052)) (node (lf 468396903785332744) (lf 6510288921) (lf 3350935) (lf 468396903785332744))) (node (node (lf 112159850864772) (lf 9076626847213796245654) (lf 15772442787) (lf 10201096216)) (node (lf 48380189523976) (lf 1646665) (lf 893005) (lf 1597632)) (node (lf 12013838499) (lf 14027399313) (lf 8523800631) (lf 12013838499)) (node (lf 15772016811) (lf 14967070931) (lf 3277119) (lf 15772016811))) (node (node (lf 5435957257) (lf 16778674346) (lf 56631493189671) (lf 1597596)) (node (lf 981871590655615122) (lf 876623) (lf 9372022478413690945710) (lf 1597524)) (node (lf 125906229436579) (lf 1761367) (lf 17114816747) (lf 125906229436579)) (node (lf 7449468967) (lf 121510666272924) (lf 3211615) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6e1c3852d04a5 0x654242852b04a1 0xc4618880168ebb 0xa123afc15d03c6) (w 0x16fc2de476181ee 0x18442f945bd8006 0x1d8e00183010b6a 0x16d23b2c36f072d)) (q (w 0x171a2dac0030b6e 0xc03385b30c2a 0x764045851a8b6f 0x1192045c4bb0442) (w 0x1da6224876782ea 0x9423aec5630eb9 0x16fc2e7476b832a 0x14ac12a45bf80ce))) (q (q (w 0x11ba2e7c563090a 0x141c28281bd02d6 0x128439045078422 0x1dbe11682428edb) (w 0x12123b8c5510306 0x10042c94773832a 0x49c04c80d48eeb 0x171c30a85f08eef)) (q (w 0x3fa3bcc0670602 0x9d434a477b8252 0x12e4360477d84e6 0xf240a780ea8eff) (w 0x18fc39380728f03 0x1bfe37f80168f07 0xdea3c2c2d70921 0x90a3c3c39f06ca)))) (q (q (q (w 0x5ec1214789845e 0x1e3610b80728f17 0x1e3e10b81a303ad 0x1e4612c854104c1) (w 0x15ac2d047938346 0x1e5e29d82808f2b 0x15b41c9479984ba 0x15ac12e479b85ae)) (q (w 0x1e7e22a846c8f3b 0x7623d0c1a300e5 0x165a3d1c1d702b6 0x15a42d147a5880e) (w 0x17c418047a78832 0x1eae22c846e8f53 0x165a3d6c2d7072d 0x16623d7c5210a4e))) (q (q (w 0xb9a28ec59b0a3a 0xe1a2ccc2e900fe 0xf8c212459b86ca 0x130c23147b18252) (w 0x152424847b38982 0x16ca3dac2d70f36 0x112423247b78c2a 0x16c42f783008f73)) (q (w 0x23410480728b63 0x88c10d80728bdf 0x1ef62a185a08f77 0x1efe270845708d9) (w 0x11ba3e0c21900e5 0x32403947c382fa 0x13c422d848a8f8b 0x49404680728f8f))))) (q (q (q (q (w 0x172c30585de8f93 0x1544139876e8bbf 0x87413b829a8f97 0x8cc14047cd8296) (w 0x161c09380fe8f9f 0x6f23e8c27f04fa 0x9523e9c49d032a 0x1daa3eac033006a)) (q (w 0x12bc248476b8ac6 0x1f5e22a856d05ae 0x1f0e22a84b10f85 0x37a3ecc2c508e5) (w 0x17d23edc04b0782 0x17f42ddc3010b76 0x17f60b981c28beb 0x73a3eec19f04b5))) (q (q (w 0x12c423741cf81ce 0x1f8602580e28fbf 0xac41be47e3876e 0x1f9e066825c8fcb) (w 0xebe1d782b306f9 0x1fa6233852906f5 0x118a3f5c0cd0725 0x17cc18047ed8892)) (q (w 0x1fbe2ac86da8be7 0x11ba3f8c0d104bd 0xcc423a47f3895a 0x60c13882428feb) (w 0x1fe61b283788fef 0x151c29d809504b9 0x1ff60d3825a8ff7 0x121a2e3c5c700cd)))) (q (q (q (w 0x159412947ff859e 0x134c23a48018176 0x200e1be858b0562 0x16da3f6c2b30fd9) (w 0x1fda402c0b9016a 0x14941bc47f78aa2 0xde2401c803100f 0x14ec12d480987e2)) (q (w 0x20362a484949017 0xbaa407c5850f9d 0x17dc180481186a2 0x1e4e13587928bef) (w 0x204e2b384f50915 0x75a40ac0b501bd 0x2ec06f481780b2 0x179630885e49033))) (q (q (w 0xe1240dc5750b2d 0x1232201c36b0806 0x14c429a81a509ee 0x207e26781e2903b) (w 0xe22410c4b908d9 0x14d4238482386ca 0x14941bb447188ee 0xd241a1851888ef)) (q (w 0x169c29d85a4904b 0xd9416783888b4b 0x1e3610e878c8b4f 0x209e31084ab0c6d) (w 0xbc23b6c76d0d35 0x1aa2414c2a90556 0x1db63b684ab093e 0xbc2415c4e70ee9)))))) (q (q (q (q (q (w 0xe32416c32d064e 0xc52417c3d907ae 0x146428d83330992 0x20ce0d1825a9063) (w 0x1e8241ac4bb08e1 0x1e8612e825b0192 0xdda41bc0c70721 0x169241cc365073e)) (q (w 0x4bc14c483b89f2 0x12cc27a8518907b 0xb2e15482ca907f 0xa4a414c8291061) (w 0xff2418c21f04ee 0x19b2420c3030616 0x1fba421c3b10772 0x151c13e47ef8aa6))) (q (q (w 0x1ef4409427d8506 0xe0c243428389ea 0x172e30585ca8f7b 0x177e14585df00cd) (w 0xe52422c52906f1 0x1e021c7c38f0a7e 0x16821cac03b0072 0x184c2eb478189f6)) (q (w 0x19c09a85d78b8a 0x190c200838e826b 0x10b41708384908f 0x175e2eb806685c3) (w 0x21262d584f50a25 0x150411c881f0b41 0x1eec078827d0502 0x212e2c1821b0b56)))) (q (q (q (w 0x153a426c5af0531 0x212c14c484f82ca 0x214629984749097 0x8cc01d803d04b1) (w 0x214e066838e84b3 0x21562b880d304b9 0x215e1cf83b90cd5 0x181a42cc26d052d)) (q (w 0xc0427685f10c2a 0x17c62c2827e8603 0xfc42c585251011 0x2176068825c90b7) (w 0x119242fc5750b15 0xacc23548618a56 0x219615982e690c7 0x6fa433c3f10b15))) (q (q (w 0x15d44334869832a 0x21b6269886690d7 0x9522d9c5b30005 0x1edc2e8486f8176) (w 0x172c03345d18006 0x1ede2d786888b97 0x21c61b280bb070d 0x21ce2b682d70915)) (q (w 0xa6a43ac4490909 0xec3bb48778b56 0x1ec61a387b08eef 0xb6a40fc20d103d) (w 0xd2427f42db8556 0xb6615582d889ff 0x108216ec2ab05b9 0xd1c2114421868e))))) (q (q (q (q (w 0xb1e15482c68847 0x6ca212c3470849 0xf40d741b3807a 0x6c601e81b0835f) (w 0x35a06ac03b01a9 0xe402d40d78076 0xb2615482c880b7 0x17ba3e4c3470f91)) (q (w 0x12d440e45ef8692 0x30601980c0903b 0xb42061c0330185 0xdc16942d1806e) (w 0xb5601b82d485a7 0x13a026c0310099 0xa8415d404f8062 0xafe15082be8577))) (q (q (w 0x13b2208c33f0821 0xa8415e44ed8682 0xd4e19d8352857b 0x114a277c34109dd) (w 0xd40cd4453854e 0x1e3e135878e8337 0x1e623dcc4990f71 0x15b43da47998466)) (q (w 0x21c61d088708f6b 0x1fe243cc49d0ed1 0xd04180487b873e 0x201601988048603) (w 0x1e82412c8251051 0xe8c17047a184de 0xe2dc800285c3 0x19a2dcc5c900cd)))) (q (q (q (w 0x173403345c58b8a 0x114e302845280cf 0x16ca2e2c6130b89 0x18543d445b38c2a) (w 0x114e30a84528b93 0xa2e6c6110bd5 0x180c03340038c16 0x176e2f085da80cf)) (q (w 0x5a157c2af002d 0xc1400b42a98552 0xab61568016860b 0x5a14fc29f002d) (w 0xc3c00b42ab8556 0x17863178016861f 0x5a2f5c6f9002d 0x1bd400b46038df6))) (q (q (w 0x182e34c80168c0b 0x5a308c713002d 0x19fc00b46138e16 0x18be38780168c2b) (w 0x5a33fc703002d 0x1b7c00b46998d66 0x1b2636480168d67 0x5a330c661002d)) (q (w 0x4c18a40178e0e 0x2e00583148027 0xc5200ac0150629 0xa8c16843158c66) (w 0xb4e15182d285a3 0xb4216ac2a305a9 0xcf416942d1867a 0xb5619e82d485a7))))))) (q (q (q (q (q (q (w 0xb6a301c63b0c05 0xd1416c42db868a 0xb761a282dc85b3 0xaaa14fc631053d) (w 0xbc2f042ab807e 0x17ae31c85ea8bc3 0x181218ac63b0629 0x188430546058c6e)) (q (w 0x184632986108c17 0x1852309c64b0c25 0x193c31746158c3a 0x18be321867e8c3b) (w 0x1a62319c63f0dfd 0x18b4359463b8c4a 0x19fe31486c88c7f 0x5a330c6190cc1))) (q (q (w 0x159443840178c8e 0x1ace2d5884a8d33 0xc3a364c0130c65 0x14f424940fd81fa) (w 0x3c413e448f891e 0x1e5a36fc0730927 0x160c14046f58a82 0x1bee2c1827e8df3)) (q (w 0x3f62c380fd0501 0x1bfe07b85870f9d 0x1c0e1df83bb0cc5 0xa02383c58707cd) (w 0xefc333470b8a66 0x129c352470f8e5e 0x13ec24547138e9e 0x5d40e144fb8ace)))) (q (q (q (w 0x11bc19782c88f2f 0x5b40df47a988e6 0xad41be4829831a 0x212e0c68804856b) (w 0x212a300c6010821 0x54364484b8322 0x5400986148d93 0x4c005863e90e3)) (q (w 0x2c31d487d802a 0xde243fc0150026 0x2d4049488186d2 0x114402488386d2) (w 0xe5a442c0e301ba 0x4cc0714887901a 0x102c3bc4889808a 0xacc3f4488b880a))) (q (q (w 0x16e42e682d2911b 0x1e962ae87a4911f 0x22461a8834d1115 0x19fa449c22b0485) (w 0x1b3c00a800b0026 0x21fe35c887e912b 0x16c61a985b10bf1 0x17e616684e70915)) (q (w 0x225e019803101bd 0x1cda438c00b10e1 0x1b9443e4899892a 0x62c058826290fb) (w 0x1b2600586c89137 0x6f4223818b0919 0x12bc236489d88ca 0xb04410489f8582))))) (q (q (q (q (w 0xd9c1f583789043 0x228e00480ac9143 0x2c00a80130c15 0xa9c29748a58d3e) (w 0xcfc2c948a7854a 0x175c09b48a98682 0x4440898596826f 0xdec18e82bc8baf)) (q (w 0x178c2d9836906f2 0x30a15ec5c50b8e 0xd941b480c38ba2 0xfac20283d48ba3) (w 0x17fc20843d586ce 0xa94150837a8823 0xde418e837a8bc7 0xcfc21845ff8b92))) (q (q (w 0xabc2a748ab8676 0x114424348ad855a 0xfae1f5842e915f 0x702458c04b037d) (w 0x37200dc1bd0036 0x99412148b38232 0x5bc23248b58456 0xa2414385c6916f)) (q (w 0x102c098811e9173 0x22ee45c88050b8e 0x166a45ec35b0881 0xd6422048bf8aae) (w 0x230e10a81c29183 0x96a364c7270d91 0x15ac462c22b04ca 0xee405980dc918f)))) (q (q (q (w 0x232625c82c88167 0x232e128884b04a5 0x23360b6818d0379 0x16d42fec0410bf9) (w 0x99414b48cf919a 0x1eb62b687ac91a3 0x1cc438486490ef1 0x225c2f1877891a7)) (q (w 0x1154257846e91ab 0x16243f2847491af 0x113445b48d989a6 0x189e3ea8626916f) (w 0x1f5615282a106ed 0x236e19d833f0859 0x5a46ec04b05d5 0x237e34480a10152))) (q (q (w 0x1c621fbc5f507ed 0x12c17445f58782 0x23861b3837685d3 0x1fa2471c08101c5) (w 0x1232472c2b902ee 0x12cc2b7845d0356 0x23a612681c091cf 0x11362f9844d0b69)) (q (w 0x121a1b3c36706f1 0x43c3f148eb8a52 0x7ec0de410f8fb6 0xda429748ed83fe) (w 0x2a4050863291df 0x23ce225876691e3 0x23d634680a10c39 0x23de38e82d70e8d)))))) (q (q (q (q (q (w 0x23e61ad83c30889 0x23ee3a987230e9a 0x144247ec4e70b25 0x2022415c5531056) (w 0x130c29748ff86ca 0x1fe61d087f89203 0x240e34080a90c09 0x241633c80a90cfd)) (q (w 0x23d634680a911e9 0xdda47cc5af11f1 0x6ba483c4630a52 0x13743b3420f841e) (w 0xe142fc85929213 0x101c2c945f98aba 0x2ec12b490b8aba 0x89c11485b2921b))) (q (q (w 0x24460f08168921f 0x1f12479c4d711e5 0x9b412d825d035a 0x149e29385948f8b) (w 0x972489c04101c5 0x8843e049158466 0x1f060b181e28443 0x245e11d80f50501)) (q (w 0xb423e0c20b0f81 0x30248cc5b30bd2 0x94400181190ba6 0xb3c241400384aa) (w 0xb2601682c88183 0x146c288820909fd 0x200429683868413 0x164a1d3c0bb074e)))) (q (q (q (w 0x14a424145d38afa 0x2476058838e9237 0xe1248fc57d0ef1 0x15ec48f492186ca) (w 0xb26164846c923f 0xe34095809501a9 0x6ac13149238726 0x162a492c2350ade)) (q (w 0x62c24449278a46 0x8401481d49253 0x24ae097829283ab 0x17ca1e9c3d30601) (w 0x2ec2d3492d87da 0x5bc3b145a78ac6 0x14b41c4492f89aa 0x24ce48785c69263))) (q (q (w 0xece1d983f1085d 0xb3c1c4852d04a9 0xeae2b180bb0756 0x16da49ac1b701bd) (w 0x38a2dbc191031a 0x23ac1c24937825e 0x1fc03d843091d7 0x13d42b385a080ff)) (q (w 0x1f5c10788729273 0x4e4039493b88aa 0x87c13881d0927b 0x13c422d8872927f) (w 0x24f60a2893c9283 0x10bc042811d0b71 0x16824a1c1f90866 0x13cc3ca44fd89fa))))) (q (q (q (q (w 0x1f162b787c4928b 0x98227ec56709f9 0x87410b80730192 0x112c226426184ee) (w 0xdec2948462889b 0x25262d58294928f 0x9524a5c8070b15 0x15a43b24935926a)) (q (w 0xc3c31782ab0076 0x15440bf8788929b 0x253e19a87f48f13 0x21c2401c3f11005) (w 0x8dc3f846838d06 0x21c611a82aa8fe3 0x3aa012c0250595 0x49c06b42cb8042))) (q (q (w 0x254602b81d8824f 0x167a4a9c3a10dd1 0x165a4aac349068e 0x13e42d049578816) (w 0x256e050867a92b3 0x1a2a17ac2d705e9 0x18fa4aec6130142 0x8bc3c5495f8152)) (q (w 0x2586197851a8f17 0x1f7204cc099024d 0x8c0eb4127846a 0xf412f402383a2) (w 0x2a44ae425f8076 0x15d42c947dd8d16 0x126c22487fe92bb 0xdc406883968fff)))) (q (q (q (w 0x2596158847292c7 0x11cc10384550365 0x840ea802b03b2 0x85c49e41d58012) (w 0x20ca4b3c295052e 0xfc16c48338466 0x25a625e846c85b3 0x1e142a5853d0ff9)) (q (w 0x1e162b781a7096e 0x96a4b5c5710131 0x8744a8496d8466 0x14f4298846e92df) (w 0x246e48d838892e3 0x8ec008800701f9 0x540098610800f 0x6541d540fd8e76))) (q (q (w 0x25ce16787228757 0x24ce02280411265 0x3f24bac1630361 0xb6a07ec73b0016) (w 0xfc16e42db807e 0x116e22d84fa85bb 0x258a27dc4b31281 0x15c43f849418ae2)) (q (w 0x22fe1cf88be8fe3 0x227a410c4e31041 0x15f41ea489f88aa 0x244611c891087ab) (w 0x1faa3f9c4550fe5 0x16ac4ac47eb8ae2 0x1fb624d87ec92c7 0x24ea441c2291105)))))))) (q (q (q (q (q (q (q (w 0x159c141493b895e 0x169e1ce85a68507 0x23fa2e8c0330ba1 0x9ac3c249778736) (w 0x246e2b0891a8f0b 0x164a445c33f1115 0x159448649798aba 0xe9e2b283a6921b)) (q (w 0x1d6a2dbc0350b6d 0xcfc448475b8aca 0xc601889329123 0xaf2499c8ab1285) (w 0x117c48842bd8bc6 0x1e006800688bf 0x1e5a2e8c2a50ba1 0x1ebc3b545e38952))) (q (q (w 0x2446136825c8f2f 0x11743ca84fd035d 0x159c247848b0a86 0x1e5624e890889fb) (w 0x217a41bc371106d 0x13342f8494387d2 0x161c07b82808be3 0x25f6270846e92f7)) (q (w 0x25fe36b84dd10bd 0x1b5a083c10704f9 0x1b6c42f84dd11b2 0xcb446449818772) (w 0x25fa464c47508de 0x1acc36d89810aa2 0x196c33f816702ba 0x2a405280a10da2)))) (q (q (q (w 0x4241f486290d9e 0x168a083c6ad020e 0x77c13f41098a86 0x1b5a4bfc58503bf) (w 0x19c306498389ba 0x4cc02280e0930b 0x165c1008592930f 0xa5c09c87ba9313)) (q (w 0xa4a4c5c5ab052a 0x1ab24c6c0f10f76 0x57414085330ede 0x17c18481e30472) (w 0x42c13e821b004e 0x18a4367898d0526 0xe14369498d820e 0xbcc47c8401059a))) (q (q (w 0x1b2c45e835b0966 0xac41ba82b30b5e 0x219c3f486d90daa 0x129c0ba885f0ed2) (w 0x196c34983b90fde 0x294138805b0da2 0x15d426e86ad0152 0x18a435986db020e)) (q (w 0x214414043758d9e 0x78c11c845902ba 0x17c1848331066a 0x3c436f810b004e) (w 0x1fd2198c7bb0436 0xa0402f815d0a66 0x8e4004810b04fa 0x142c236433588b2))))) (q (q (q (q (w 0xfc41be450b866e 0x142c15886d10ed3 0x225441086cb0776 0x77413f85330b0a) (w 0x41407880f700e6 0x8e431486cf066a 0x3dc085410588b2 0x1384271805f112a)) (q (w 0x1b42082c009020a 0x9e219ac4d310ce 0x28c014802b106a 0x1ab2285c67f120a) (w 0x41419a850b0142 0xcc414c85af0daa 0x1b6c2ba83750dae 0x41c31486cf0d66))) (q (q (w 0x9c02f4105931a 0xacc1da8946804f 0x2132198c4a5020f 0x116436b43358446) (w 0xfc4433898109ba 0x16342ba83350daa 0xcd435986da866b 0x8fc33f86d10cb6)) (q (w 0x2a405280a10482 0x41431486cf0d5a 0x1e244c18866866b 0x2a4050867f0da2) (w 0x16bc36a85750d5a 0xcd44c5829d0db6 0x41411186290d9e 0xcd626e8866820b)))) (q (q (q (w 0x144a080c1010209 0x258a194c5190652 0x28448243758b06 0x40413e81dd0d5a) (w 0x4143678629127a 0x4162a389628203 0xe12285c36306f1 0x121c24485290b22)) (q (w 0xb3c2b283a90ed6 0x20423f4c4a3032a 0xc7418047f58092 0x14ac28f82509023) (w 0xd9405d8388906b 0x1a842538740909b 0xfc41d8894a90a3 0x95c290824e912b))) (q (q (w 0x1b042538690849f 0xc0c0a1868284af 0xe5a290c30b061a 0x15b444349058a92) (w 0x251e2b38954910f 0x25562ba88670e4d 0x42c07a80a90c05 0x8a405a82549303)) (q (w 0xd1c1a485a49307 0x25564aa872e9317 0x134c2d585af0e76 0x1a0c0a48440931b) (w 0xd1c181858b07d2 0x15d4185830d0686 0x262c39d8955131f 0x255637284d3131a)))))) (q (q (q (q (q (w 0x24fa449c2671125 0x1dba4c6c4bb0306 0x26460c1855104e2 0x180a4c9c5ab1315) (w 0x22d43c480290142 0xc0c35c868304ca 0xa5a301c30b061a 0xc3418186830286)) (q (w 0x24ac21749958616 0x1484149492b880e 0x1436136850d0a43 0x1436286826d1329) (w 0x1c5c02581ef0385 0x263c26e87330972 0x16bc4c5873b0422 0x145c2868667092e))) (q (q (w 0xd0c4aa83490b5e 0x26561dc87269317 0x137439985510c05 0x199c4ca83f11296) (w 0x262c39786b90e4e 0x221a286c6e50a1a 0x94c39b818b0162 0xd1c1a4876b04a2)) (q (w 0x12c3334603868a 0x1ae425c87cb0e2e 0x7040b581750e66 0x221e1088497037a) (w 0x199c4c5c0a50d05 0x1c5c2f1804b0d72 0x1cdc25684b30e66 0xc0c1088887032a)))) (q (q (q (w 0x14822f1c30b061a 0xf441c6452184e6 0x1c9a1a3c345068e 0xd1c4cac72b12ee) (w 0xd141a484950a92 0x15b44ca4347884e 0x12cc35c8521068e 0x178c0c581950e6e)) (q (w 0xd1e372850d0d9e 0x262a290c381090d 0x1ae4185830d0606 0xa2401880de8bc7) (w 0xce412a824f050e 0x5b4402498b8dee 0x5cc44486f70672 0x1cec4c58287132b))) (q (q (w 0x1ee24cbc6e51326 0x1cdc399899989ba 0x12c38b84b30972 0x109c3878997037e) (w 0x143436784970ab2 0x6fa4cbc5e30cce 0x1bdc19c8031132a 0x1c5a19cc0b9092e)) (q (w 0x1cdc0e084b30096 0x180c19c84eb03f6 0x262c39589970b2a 0x178c33384270e1e) (w 0x15644c9873b0aea 0x125c372850d0d9e 0x199c387898b0176 0x264c39d83470bc6))))) (q (q (q (q (w 0x143436785590dca 0x6544434339884e 0xd1e36784ad0e6e 0x1cdc4a3898f0e75) (w 0x1ccc26e81750fa6 0x8442d786cf068e 0x62c0ca8898868f 0x14ec2a183450692)) (q (w 0x145c3678347110e 0x143419c872f0b5e 0x1b944aa83430692 0x1c9c1f883ae8673) (w 0x1c5c28b85af0e5e 0x12ec25f821f0e66 0xd2437283390d3e 0x93a19cc9550686))) (q (q (w 0x15c43f34345832a 0xebe2a28396868f 0xce428885af0dc9 0x14361a4834312aa) (w 0x1ccc3c480271301 0x1c9c420886709ba 0x1cec35c85750d06 0x1b94148828f0b56)) (q (w 0xc2c035830d0606 0x144428a850d0e5e 0xd241a189550672 0x1ae058838a804f) (w 0x1e42148c163035d 0xe12181c25b12d6 0xc64218430b859e 0xf842a7430d885e)))) (q (q (q (w 0x14c16182f48633 0x1ce01380728587 0x1e8217ac0270f75 0x9c3594339804e) (w 0x5601380148687 0x4a1a4c0270dbd 0x9c0054013804e 0x88601382208017)) (q (w 0x24f21f0c0270f89 0x9c130450d804e 0x178e013878c84c3 0x1232013c02712cd) (w 0x56c0d7460389ea 0x1a7e0c587908ccf 0xe32359c11901c1 0x5430246b985b6))) (q (q (w 0x88c1af88248d9f 0x13d425984fc8dbf 0x153a27ec5ab05ae 0x2c30e46e588b2) (w 0x10b237bc013002a 0x2c0c4435386a6 0x12ac253871e8313 0x2c00a80168e1f)) (q (w 0x5431747178026 0x1e9a393c00b0026 0x8dc438472b8b5a 0x69c24880230e5f) (w 0x40433c40238a96 0x17d61dc85f48e67 0xce202ac05500e5 0x6ac248425f84be))))))) (q (q (q (q (q (q (w 0x4c00a86128673 0x4c33047378016 0x160420f859e8e77 0x1e360668914883f) (w 0x52e0a5813d00e5 0x9823c0c57f0f01 0x5439d4261834e 0xac239473b8016)) (q (w 0x1e36136878c8f43 0x164a19cc45d0671 0x19023d3c9890602 0x1eee01980371046) (w 0x24823e2c33d111d 0x28c31d47d3880e 0x1f9e2ba85948147 0x22fa420c8ff0e89))) (q (q (w 0x29c31f4871880e 0xe402a4887813e 0xcc01b838a80ab 0x242c23e852e911f) (w 0x1c0420383849133 0x25d248ac2a3054a 0x9fc12d893d8416 0x29434249478466)) (q (w 0x259e052868892ab 0x25ae0c3817f002d 0xe14294869f090d 0x5ec0c086328d3f) (w 0x5ec0c0863e92eb 0x262e05386109303 0x1cbe2a6872f0fd5 0x10c21f5c40507d5)))) (q (q (q (w 0x11243ca47eb810a 0x263e03f81c08f2b 0x1a7a4c9c35f05ed 0xb3c38c406b80d6) (w 0xb3c035469f8716 0x166c34f406b893e 0x1a7e2b787fc8b37 0x1ff615983f11071)) (q (w 0x26560c3817f0c15 0x163e297858f0909 0x123a4cbc2b908cd 0x1faa4cdc4e70316) (w 0x20d43de47eb8102 0x6542508797068a 0x122c0ad820e8f7b 0xc84235499d8922))) (q (q (w 0x267e0c781bc8643 0x93a4d0c0a50d5d 0x187201ac033006a 0x265a4d1c17f030e) (w 0x149c128417782ee 0x26864d0867a932f 0x247243ac19510e9 0x128424485cf059a)) (q (w 0xb14238491d832a 0x183c1a785be934b 0x229a1a7c4ed0602 0xb3c475460f8aea) (w 0x1e1a453c3a30946 0x1e2c44348eb8562 0x1242db427584ea 0x262e04f898a910f))))) (q (q (q (q (w 0x19a24d3c0a50d1d 0xc82421c3bf1086 0x139c28a4321863a 0x222c2fd83529353) (w 0x83427f43538b7e 0xa84234870889ff 0x8b413f4469854e 0x284054829e8bf7)) (q (w 0xc6c21949ab8cfa 0x26be26d858a935b 0x70a26ac4d50b15 0xe424d8c04b0956) (w 0x1eaa068c37101a2 0xc3c07f47ab82fe 0xa0413f80c902c6 0x294053825d04b6))) (q (q (w 0x8ac12185310a66 0x265207fc09f04b2 0x60430a49958306 0x82c3e849b38cea) (w 0x26d604a80aa8fa3 0xe761b2839d0615 0x26de15182a70905 0x28a4dcc0a50d15)) (q (w 0x2544039409d813a 0x702051c4bf0442 0x5b42da49518096 0xcfc4bc49bb82e6) (w 0x1b3a4bcc7290682 0x1442367c0130016 0xfd44d749bd89a6 0x226e44d80e0935f)))) (q (q (q (w 0x26fe01d80d300e5 0xce2148c20b0521 0x159c3c043398ade 0x107e2b4841e8f03) (w 0x210a3d5c5510f55 0x15c40684843884e 0x276052809c81a3 0x1f123ffc5610ffd)) (q (w 0x15841ce4037806e 0x1f162d58296873b 0x8a161c4b70585 0x15bc13040238a82) (w 0x97e137825e84c3 0x21d23e9c55d0fa5 0x9a407f449d893a 0x7560c281d481ff))) (q (q (w 0x166a134c2a70899 0x158445342a78ac2 0x166e2ae87bc889b 0x200a1a7c341069d) (w 0x236c1a947bd8762 0x1e362b8878c86a7 0x1f4a12fc56b04bd 0x158c24e48038736)) (q (w 0x21d62528862893b 0x94a453c5631239 0x45608b81150f5e 0x22b23d0c7a10f51) (w 0xda456c00b002a 0x208c070804b008a 0x149c400491d8742 0x3c408545278abe)))))) (q (q (q (q (q (w 0x136e26d84629383 0x270e24f84990e3d 0xaa2443c043110d 0x11b419c802d805a) (w 0x271622a84ad0fe6 0x93a4bec45712f9 0x266e05d85271336 0x271e121822f11e1)) (q (w 0x20021b5c36b070d 0x1d42498c0bb1262 0x1c743a386d50756 0x137c26c85f68757) (w 0x272e27184709393 0x2412266c4cd0509 0xe9a482c4010162 0x255433443a7880e))) (q (q (w 0x172420887a6939b 0x1433044119152 0x12fc28c49cf801a 0x23861f788e093a3) (w 0x274e36182d70d79 0x164a4e5c2c11395 0xb2423749a99352 0x119c49784628593)) (q (w 0x1332233c8e104d2 0x6740b444cd8b0a 0x22a62ba88a882d3 0x1f02470c4010d31) (w 0x19043bc44cf899e 0x28430846418e02 0xf8c3bd492f8152 0x27562ab89208ef7)))) (q (q (q (w 0x275e19e89210e51 0x22ca320c7290c81 0xcfc4eb48b38222 0xc5400988ac93b3) (w 0x4941f4810a862b 0x1004211842f0252 0x23061fd88c0915b 0x276e2cf84f3062a)) (q (w 0x22f645e83cf087d 0x277627184b90a21 0x24c24efc05705e5 0x256403949318aca) (w 0x2786169882292b3 0x278e3aa85510d85 0x119235cc3d10d71 0x8dc42e4927924e))) (q (q (w 0x2796271851a90bb 0xa9615182a50711 0x13be1a0898509dd 0x121a359c1110d65) (w 0x26162ab82cf093e 0x57e0ad815f04b5 0x7660c184bb03b1 0x279e37681750d29)) (q (w 0xe1c1c280bf006d 0x180e2b3860293d3 0xe2a4f5c1e104fd 0x23c434249ed880e) (w 0x13562bb84d493df 0x15de05087890c7d 0x25424f8c4070d31 0x11406f49518946))))) (q (q (q (q (w 0x6540c8811d006e 0xe2434c82551002 0x15da4f9c0bb06ca 0x4cc07045778152) (w 0x21e437649f5808e 0xbaa4fbc6950dde 0x171c1a685b30086 0xe4a4fcc7f50ef2)) (q (w 0x1a7a063c371018e 0x2692011c4b50046 0x3941c949a5897a 0x11543ef40e581d2) (w 0x1f7e1cf89d481d3 0x95410080bd13f1 0x14ac228844f106a 0x261420184890812))) (q (q (w 0x155c0ca82cf089a 0x2140e144038956 0x21609980450866 0x12e405087ab12bd) (w 0x7b40f789b0889b 0x1abc052865d12bf 0x27e422686e093f3 0x1abc26984dd0dda)) (q (w 0x113444a86e6889b 0xe8c1a8842c889b 0x1384271800a8747 0x161c2c286f6912b) (w 0x9ac0cf830293f3 0x27f611c827e93f7 0x27fe121822f11e9 0x2806053817b0c39)))) (q (q (q (w 0x1bba501c1810c39 0x57c30e4a058f1a 0x9943b7885d0052 0x1ae2503c5710dde) (w 0x21743e7877b0146 0x21542f1829302a2 0x2a42b8825d137e 0x193c09381a30c3a)) (q (w 0x14dc2998a050456 0x99442e88c5140e 0x23d2051c5710dde 0x14cc051893d13fa) (w 0x15c437788c5140e 0x18740c089468147 0x14cc42e80a302be 0x1bbc1328571140e))) (q (q (w 0x574014861c8147 0x14c43c8876f012a 0x9fc1328947127a 0x3fa35cc22b0dde) (w 0x1e4418180c51402 0x1bbc3e782650456 0x25c3af48558d72 0x606132876f0302)) (q (w 0x2640628a0301fd 0x67c0c0853104ba 0x9fc35c88550346 0x994115864f0f9e) (w 0x187204cc6ef0146 0x9740af8029012a 0x264299853b0ede 0x25611586ef04ca))))))))) (q (q (q (q (q (q (q (q (w 0x1d4204cc20503c5 0xd0c3ac40a38b5e 0x1a3432783350aea 0x28e14b87430146) (w 0x1a344ff80a11345 0x28c07fc9e30eaa 0x57e10d82948147 0x1a320c0c5690b41)) (q (w 0x193c14a821b0a1a 0x1374435419f8146 0x67c2d58759040b 0x524346419f8e86) (w 0x28c0cf87510c3b 0x14f408440a381fe 0x4262c1872a81ff 0x9cc33883b90e85))) (q (q (w 0x1f6c390419f8146 0x9cc33882710d52 0x24dc14c46b98146 0x1ae412681c10422) (w 0x19c4390876d0096 0x16bc13886a904e6 0x28c04a86d9033e 0x110c20d82f4833f)) (q (w 0xf0c1ad85af0532 0x193c0cf861d0d73 0x4b4078868c833f 0xbd439087db0162) (w 0x19c432782990d72 0x10042d786a904e6 0x1b642ac819f1036 0x9c40848759012a)))) (q (q (q (w 0x134c42f41098146 0x42235cc3e9033f 0x22fc3a141098c3a 0xa044fc88c10802) (w 0x52414c82f501e2 0x2ec11685af0c9e 0x9cc33881090e96 0x1a3405180950db2)) (q (w 0x18761f887428213 0x1d0a390c05d03e9 0x18743a8472b90ce 0x252c3a1474b8212) (w 0x9cc33883bf0e96 0x134c08487510146 0x7bc04285b08e97 0x2161df84d912be))) (q (q (w 0x10a4104885f092e 0xc2439a870d0696 0x10a63ac8405062e 0x7bc0de81910ef1) (w 0x10cc09981ed09b2 0x1cd4386864d10be 0x1d441df82710d52 0x28c13986710212)) (q (w 0x187418b80950db2 0x4243a884970b63 0xd5c3b685b08c3b 0x1014214861d0412) (w 0x1d4413886a90816 0x28c13986710212 0x10a63ac83090e96 0xcac14689c105e9))))) (q (q (q (q (w 0xc241048513064e 0x143c41e84308413 0xcd43aa432b8696 0x42c4a785138e86) (w 0x28c14681090ea2 0x16c446485128b63 0x240ae81670a66 0xd2407881e30502)) (q (w 0x145c10d822305ea 0x139c11682090656 0xefc327842912ba 0x9cc33881090ea2) (w 0x25436c80a30ab2 0x15d434683090e96 0x22b42d240098eb2 0x40c4ac820d0ad2))) (q (q (w 0x4bc09c850d028a 0xd0c2c186fb0df2 0xc1c3468009045a 0x4243a883bf0c9e) (w 0x2605182730ce2 0x193c14080f105e9 0x40e00489f9045a 0x193c0ef850d0531)) (q (w 0x40c00489f9045a 0x40c4bd86f68207 0x263468009045a 0x40e26e8175124d) (w 0x78447a4167894e 0xc2411689f904fe 0x15e41f6858a8413 0xc6c2028084841b)))) (q (q (q (w 0x1cd43868433085e 0x16ac3ac82710d52 0x4243a883bf0012 0x21605182730ce2) (w 0xc5c26c895f06a5 0x4c4346897b0dee 0x1c3432680850266 0x8b410482710d52)) (q (w 0xefc00485ab0eb2 0x9cc33881090ea2 0x36c4d640858146 0x89c00d81c10ec6) (w 0x101426081fb016a 0x26242ca824f04a2 0x193404282870322 0x9c435487350e1a))) (q (q (w 0x242d587590aea 0x19c40848751077e 0x1b64051855904e6 0x20844fc4085812a) (w 0x3dc34640958a86 0x13fc28a83570dee 0x278c04a827f0502 0x125c253876d0eaa)) (q (w 0xa3c13886a9010a 0x28c00485ab0412 0x1cac2c484d3045a 0x1d642ba81090ea2) (w 0x2637780090b56 0x97a042c4dd10e9 0x15ac3e6814b020a 0x9ac10f85ab10ee)))))) (q (q (q (q (q (w 0xa5c0af850c812b 0x8e44fd87ce8147 0xe1c0588910820b 0x8cc13f4109880e) (w 0x7ee03d82ea82bf 0xa02104c21f0531 0x97e00882390ef6 0x9fc13e823b0ef5)) (q (w 0x16842d1825f103e 0x24361425f8b06 0x14006863e8013 0x994312428f801e) (w 0x9663148259051e 0x18b41ca82730c49 0xee432386370c32 0x3431983b1076a))) (q (q (w 0x18b2184c00f000a 0x211c217431b8286 0xc2401f803b10f6 0x3ac0a186148657) (w 0xe401d828f04e6 0xa3e007800d000a 0x14147831b015d 0x262409a40af801a)) (q (w 0x10b432980830bae 0xe3c07284010ad2 0xde4403864306c6 0x18e4017832b10f6) (w 0x36400b8559007e 0xc2412c800f0c66 0xe401d80af01d6 0x18cc1f88005001a)))) (q (q (q (w 0x3c002800d002e 0x5c1f88632815f 0x3960078005001a 0xa3e29885370725) (w 0x2b218dc50b0c65 0x2b60578005001a 0x343fc88f10c29 0x248a195c00f000a)) (q (w 0x3c002800d0636 0xc6e12c8245007e 0xc6c2b487b10de9 0x2b41958643071e) (w 0x2bc4e7803f0076 0x2b60728309001e 0x2be3dc801f08c5 0x396056837f0799))) (q (q (w 0x3b442f83d51391 0x17542df86310bbe 0x4cc01781fd0b96 0xfc444081310c72) (w 0x5c4e786330612 0x9540078005001a 0x3b612c855904a6 0x94e32587d70c9d)) (q (w 0x9c410f84bf03ad 0x192a18dc03d0072 0x212c32788e50fae 0x18c431c81bf032a) (w 0x94a195c259007a 0x94e01e84a70942 0x121c294844f0bfd 0x16fc2e385ed05a2))))) (q (q (q (q (w 0x1dac0ca81c103f2 0x9643188639005e 0x20140fc81c0805f 0x23940b785b71196) (w 0xbc32787d70c96 0xc6c31082530656 0x18e416f86331142 0x1564184803d0c62)) (q (w 0x4c409980e50c86 0x1400680170c5a 0x3b406d8259016a 0xf44312800f139e) (w 0x12c434402f815a 0x1dac2c8849c81db 0x12fc25c86210c96 0x1f94179416f84b2))) (q (q (w 0xd8c3d6800902de 0xfc01c803b06f2 0xd2c20083f10612 0x15a4285839682df) (w 0x10cc200816f0c22 0xfc01d83f10766 0xf4401780e50c86 0x273c1848633015a)) (q (w 0x3c002800d002e 0x14b41848808805f 0x140068017005e 0x1a40378783001e) (w 0x1f40df402f80da 0x3c04e407d837a 0x185404e802e815b 0xbe002800d001e)))) (q (q (q (w 0xba04ec3e910f5 0x1a64200837f117a 0x16bc12c800f139e 0x1854056809d0292) (w 0xbc002800d001e 0x3c00680050c7e 0x53c13980ea815b 0xe601c803b078a)) (q (w 0x39601f803b051d 0x18dc0b7c4dd0661 0x1544072864b0786 0x39601780ad0c86) (w 0x209c02588e90fb5 0xa5c10882710c42 0x16bc16f82590532 0x2b43218039139e))) (q (q (w 0x3400786150292 0x1564017881b000a 0x15b4406428f84b2 0xfc01e803b0f36) (w 0xfa40f7885e8613 0x240ca81bd11f2 0x9c431082530612 0x16bc14c82970422)) (q (w 0x139c14786370786 0x190c2ac84010b26 0x18540a48259015a 0x15d4002800d001e) (w 0x6544a84253805e 0xa64108821f0c42 0x96601782590b5e 0x151424a881f04fd))))))) (q (q (q (q (q (q (w 0x193c2b683970a92 0xe3c1e1863704b2 0xf401d822d04a6 0x190c01c89cf007e) (w 0x3c30a8149015a 0x18b40178005001a 0x15342a289da8073 0x15a42d6894d072e)) (q (w 0x39401c86110832 0x2b4321803f0076 0x3c30a802f0292 0x1e0c3168005001a) (w 0x16036806900de 0x1892006c3ef06cd 0x13842884005800a 0xbe2c18180801f))) (q (q (w 0xb6a01cc4ad0011 0x11e416e403b88f2 0xfe22a8008807b 0x22034c4f50011) (w 0x1244004406d8916 0x2b6246800880df 0x22072c48f0011 0x11e40d94181892a)) (q (w 0x6c623c81b08367 0x22129c4b30011 0x15bc0044259895e 0xb6e25b8008851f) (w 0x2216ec4b10011 0x15b40044309896a 0xcae2b380088637 0x220d3c1a70011)))) (q (q (q (w 0x13c4004433188ba 0xe5627b800886cf 0x2216bc2d70011 0x68400441ab8356) (w 0x6960d280088343 0x220d6c1ad0011 0x1f5c00441a98352 0xf363da80088767)) (q (w 0x221e8c7c30011 0x20fc00443d59026 0x10ce23c876c8853 0x2222ac81d0011) (w 0x2274004445b88b6 0x122e473800888bb 0x22246c8490011 0x227c004448f91ae))) (q (q (w 0x125647b80088923 0x221f0c3e10011 0x24e400444ad8bf2 0x12c63f98008895f) (w 0x22259c4fb0011 0x249400444b59276 0xa0e1418008896f 0x22278c8730011)) (q (w 0x1e1400444f58f5a 0xb0e161800889ef 0x2219cc3390011 0x1e7c00444fb89fa) (w 0x13fe3c0800889fb 0x22130c2610011 0x1a7c004450b933a 0x159e4e280088a27))))) (q (q (q (q (w 0x222b6c99b0011 0x11e41d5456f8f8e 0x162630180088757 0x27da011c0230011) (w 0x3a4004447988f2 0x12fc1af89de8013 0x102c2eb842e81d3 0x16de39986c68b63)) (q (w 0x22ba061c0330185 0x173440285cb85a2 0xc42dc825513e6 0x6540de81bf0426) (w 0xb2a2b1c5630942 0xb2e39780cd04da 0x1ca2fcc17510e9 0x143e44073800a))) (q (q (w 0xbd600282f48bff 0xd0a2f7c0050bdd 0x141a44343800a 0xc1600283048693) (w 0xc42156c0050559 0x141874311800a 0xabe00282ae861f 0x882154c0050551)) (q (w 0x141f04221800a 0x1436002850c87c3 0x9a2f1c0050bc5 0x140a54027800a) (w 0x98600282608297 0xb22b3c0050acd 0x1404a402d800a 0x1600280a2812b)))) (q (q (q (w 0x702051c28f04c5 0x5a20f4c1bf03d2 0x1ca0b4c23903ba 0xa5c1038123011a) (w 0x50c3e8814a811b 0x184606487908c07 0x52c07546198bc6 0x188618480e48c3b)) (q (w 0x31a312c0690b3d 0x4f417a462985ae 0x5a316c295027b 0x162200bc22f0462) (w 0x205a117c039007e 0x1164157463184ee 0x9ac10f80228c6f 0x7860f083108c73))) (q (q (w 0x1afa1a1c50d0685 0x94c285464392ce 0x11bc10386668c8f 0x81e117803f091a) (w 0x208438b8581095d 0x107c16c448d807e 0x138424684e30e2e 0xfc03483d5040e)) (q (w 0xc2449f42078072 0x1d1a1eac17b0342 0x17e438e89f309f6 0x1c4c26e817510c2) (w 0xee42d582070e9e 0x190c33686a50e7e 0x27ca103c6d50ab2 0x1564430841f8bf2)))))) (q (q (q (q (q (w 0x3d437a850a891b 0x1afc4b5803f0072 0x1374389848c8c97 0xe24166864b0e9e) (w 0xee41b280bb0d12 0x1564321866d0d4a 0x191a325c16b0daa 0x1d9c38e8495088e)) (q (w 0x1d3c38984dd0bf2 0x111e3a3831b0d4a 0x139c3a985ab005d 0x2e41a285cf0512) (w 0x190c33684a1032a 0xdd41a1825e805f 0x1142dc425f8b56 0x97a1a1c8cf0382))) (q (q (w 0x12e44b243758ad2 0x11643a383ab0f0e 0x154446f817f116a 0x19b439f87950e9e) (w 0x80a1d5c6bf0c86 0x84c14384eb03ca 0x10402582bd0ac6 0xdd43a981e9008a)) (q (w 0x1b540ca83ab005e 0x237c0aa817f116a 0x154439687050c8a 0xee425087950e9e) (w 0x1afc321866d0e7e 0x62c49f402f8d4a 0x1fdc0108016857b 0xbc138821f03b2)))) (q (q (q (w 0x6741a440178d7e 0x12fc4b7893f02c6 0x1a2446f871d02d6 0x1264224810708ca) (w 0x9c400b874f09ba 0x5e35f873f005e 0x1afc00b83d511bd 0xbe147896c8043)) (q (w 0xc6c121864b0e8d 0x8b400b873f0a62 0x237a083c0210d7e 0x1cfc32584470f12) (w 0x8400b802f0d7e 0x1254129806e833b 0x5d42fc848d0e3a 0x15443a7871309ba))) (q (q (w 0x19b439f83b90a6a 0x1afc35280170c86 0x7640ce824283b3 0x5c01786d5020e) (w 0x41e01086bf045a 0x41c35f815b11bd 0x1dbc299827e833b 0x841168291033a)) (q (w 0x237a010c1070d7e 0x1afc08380210356 0x1e1c3a34021802e 0x1e8423983b30562) (w 0x5c11f803f0072 0x8435f873f0482 0x104408980b2820f 0x23cc24687a70ec6))))) (q (q (q (q (w 0x5d44d788e5116e 0x19143a7871309ba 0x1564352872d0e0a 0x81c3a9800d0aea) (w 0x1b54120801704e2 0x1cfc1dc802104ca 0x2ce35f86430cda 0x1c2c387610155)) (q (w 0x20843e087170056 0x12c42708473020e 0x2cc01f80390f42 0x8411e823f0482) (w 0x1bac32186bf002e 0x48c0908798802f 0x68c0e787928043 0x22cc4ab40b38296))) (q (q (w 0x24cc1f9892c820f 0xd0424141139156 0xfc446d4121867a 0x67639283b10247) (w 0x23720e7c3a90615 0x87c31841d98782 0x10b41f88724840f 0x219211ec33f0676)) (q (w 0x90619e833b0936 0x1ce20ecc4ab03b1 0xb5c037430b9152 0x2c2f543758636) (w 0x5a1d5c0150026 0x16b400b41498292 0x12362d78016888f 0x5a21ac435002d)))) (q (q (q (w 0x16a400b4147828e 0xd561aa8016892b 0x5a1fdc3fb002d 0x106400b435986b2) (w 0x105620a80168833 0x5a20bc417002d 0x106c00b441d883a 0x10de21b80168837)) (q (w 0x5a1adc35b002d 0x10e400b435d86ba 0xd861b080168873 0x5a1e4c3c9002d) (w 0xf1400b43c38786 0x53e0a78016878b 0x5a1fcc3f9002d 0x50400b44138826))) (q (q (w 0x4fe09f80168283 0x5a09dc13b002d 0x53400b415182a2 0x11162228016829b) (w 0x5a21dc43b002d 0x110400b443f887e 0x10f621e80168883 0x108200bc443002d)) (q (w 0x109c2114421884e 0x109621384248847 0x54a1fec42707f9 0x109c1e54153884e) (w 0x109e2d5883a8797 0x18a2221c35713b9 0x12fc103449b878e 0xef61de89f4840f)))))))) (q (q (q (q (q (q (q (w 0x18b22b1c55d13d9 0x9dc01145a984da 0x2ce13b80b28047 0x3b208ac55f0229) (w 0x15840e740ed8946 0x44608881348abf 0x1aa2d6c56513d1 0x53c222406b8ab6)) (q (w 0xe5428c45af8792 0x1f7a2fcc07305ea 0x2192314c33f067a 0xcf419d8631894a) (w 0x22d43714643876a 0x191e1ad851a8c8b 0x126422485550241 0x19362a988a88c97))) (q (q (w 0x1ce22f5c17f0bd5 0xcec0ec464f8c9a 0xbd44124653867a 0x48622481208ccf) (w 0x1ce2336c4190615 0x19363268671892a 0xb9a090c4990241 0x125418546898562)) (q (w 0x154c338430b847a 0x1932185c23d0616 0xc2e392830b0762 0x1cc02a835d05ed) (w 0x2482326c3c70836 0x18a43924671873e 0x6d427d86e28c53 0xbec17e86290c82)))) (q (q (q (w 0xbfc030806500c6 0x156445444fb8c9e 0xab416183aa8d1b 0x10641c6836f06e2) (w 0xf0c346873908b6 0x13dc0d086cd033a 0x190418d82d70766 0x19403180610c52)) (q (w 0x96417f82fd05f6 0xab627d869d0dc6 0xfc16e81830f41 0xb0e15686b70aa2) (w 0x11ca16ec1870bd5 0x20dc16e83718072 0xb9c1e284190562 0x1ce4332832b13b2))) (q (q (w 0x15643468653033a 0xed401f833d0676 0x12ac35b85510e4a 0xab438a82c30d3a) (w 0xe362a887a085cf 0xcec344445b8d6e 0x12ac39283b5067a 0xab438a82c30d3a)) (q (w 0x153c2c0864e8587 0x11b427183ab06e6 0x116c16e82c30f7e 0x1b34147822b0072) (w 0xab435b855105ce 0x190c39242ad807e 0xf0c1ad82f08587 0xf0c17842e785ae))))) (q (q (q (q (w 0xcfc4eb837385ae 0x8f41ad82530e4a 0xec4173864088b7 0x1940318061073e) (w 0x1c9417f82fd05f6 0xb5c14142e784a6 0x154c2ab87390c82 0xbec032806300c2)) (q (w 0x94c18582ff05fa 0x11142ff843a8507 0x25e432187150786 0x1a41ca87390aea) (w 0xcb419785110a36 0xab4398830b0e4a 0x13ee4ea872889ef 0xcfc19e82f705ae))) (q (q (w 0xf0c27d45578e4a 0x13dc16380250aae 0xab4392833f067a 0x94c1618714858f) (w 0xab4398823d058e 0x94c4328714847b 0x1c9419e833b092e 0x118a163c2ad0e62)) (q (w 0x1a425282b3137a 0x154c14187390e2a 0x1cc418587250a3e 0x1cc2141c2c7055a) (w 0x1c52161c2ad0586 0x8f414182c308b6 0x1c94091835a847b 0x18c438a4123847a)))) (q (q (q (w 0x1c9419e833b0246 0x17ba091c2ad0e62 0x1114288851b0836 0x94196832f0876) (w 0x94c1ad82e705ee 0xed4320871505ae 0x48c1cc839f0762 0xbec032806300c2)) (q (w 0xc2c39282ff05fa 0x4843984123855a 0x48c35b855505ba 0x8f632581228243) (w 0x8f446985510c89 0x19403180610242 0x1adc17f82fd05f6 0x5a068c3c301a2))) (q (q (w 0x5a090c35d02a2 0xeac06a83550282 0x15142bf85810722 0xc2c34687390b46) (w 0x35606886cd0786 0x3ac14d80cb0bc5 0x1661e18059029e 0xe4406784f900e5)) (q (w 0x168c2d280d50a8a 0x16434687390ad2 0x34436686b704e2 0x16618583c30242) (w 0xcf425081950911 0x33e09185550682 0x1b3406780590d39 0x263202cc6e301a2)))))) (q (q (q (q (q (w 0x1adc1a0833d1252 0xed412088d3093e 0x18c39281230aaa 0x18403282fb05fa) (w 0xf14429406185fe 0x194c06786650d9a 0xec37180610d3a 0x19b409180590e2a)) (q (w 0x1ca202cc1230aaa 0xcfc39280590ce2 0x1660918555067a 0x162030c14100e5) (w 0x87c4a44059833a 0x11fc12a406384e2 0xd9405d852f0712 0xc62032c5590772))) (q (q (w 0x105c21e40cf87be 0x3562d4885881a3 0x25a2075c0150311 0x106c22041238582) (w 0x67602c88048313 0x16e211ec0591109 0x1642f9424180b2 0xab602c85c48507)) (q (w 0x171a033c05900cd 0x1642df42c380b2 0xb7602c85f6858f 0x16ea173c0590b91) (w 0x16446a42fb80b2 0xbfe02c83f685fb 0x22e2185c0590ef1 0x16445d431980b2)))) (q (q (q (w 0x4de02c81368677 0xc219ec0590bbd 0x16409a403180b2 0x9a602c8268826b) (w 0x221a19fc059123d 0x1643b1434180b2 0xd7602c89c886ab 0x4421c4c05908cd)) (q (w 0x164201411180b2 0x16602c83428723 0xa0a03dc07b026d 0x189215dc2bb0bca) (w 0x88c14c43438656 0xd9c00743ab82a2 0x5440a085f8801f 0x154441043df891a))) (q (q (w 0x11141eb80fd0d8a 0x1bc4246835b002e 0x100e0d688c487ef 0x111417b882d0049) (w 0xf0c16b83df06e6 0x234222dc35b04a6 0xf8c21244678292 0x20bc09f80d0884b)) (q (w 0xb040d4801500aa 0xdcc1d984b505ee 0xd6c259831b05ae 0xfda02ac2530792) (w 0xd6c129803f001e 0xf24378814f091a 0xe3c0d6864c81a3 0xf2406683b305ae))))) (q (q (q (q (w 0xf5c393405580aa 0x6a60078445002e 0xfde2c285870d91 0x1b2227bc60909d9) (w 0x74a27dc4e109c6 0x10642d1455780ae 0x12fc32345a98ad2 0x16ee0a482988b73)) (q (w 0x245c13f81e10d91 0x1e2431945bf92f6 0x9cc2e2c09f014e 0x84c10a819c8b8f) (w 0x3b44a8882902e6 0x1f822e4c1950096 0xf044a88211107a 0x1c640ca85c70cd2))) (q (q (w 0x1e543a045df8d76 0x1ca2efc5df0bcb 0x173a0a8c14102a2 0x17ae0ca84a10176) (w 0x20ba2f9c3c30875 0xffa2fbc31b05ae 0x5042f143ff865a 0x17e61388295052e)) (q (w 0x17fe4e380a112e9 0x1ae1d4840700d5 0x182621f8327002d 0x1b9c13880270d09) (w 0xaf2312c6a1004f 0x15543dc848502d6 0x5a15ec4990892 0x1064090842700c2)))) (q (q (q (w 0x1794312406186b6 0x121600286848243 0xcac12f45e584e6 0x42a314c1210c4b) (w 0xd2407881db0e42 0x162c342828d07d2 0x88c3508175090a 0x84417a821f0436)) (q (w 0x18c62ba874109ba 0x165440d819107a5 0xf4e2ba855304a2 0x834320c8890615) (w 0xa2414385bb077e 0x162c295832107a6 0x21440ba890911e6 0x99413886d10d42))) (q (q (w 0x18f437e84850d0a 0x1794334874109ba 0x18a43a286310aea 0x16fa090c6e70242) (w 0xfc2a8882107ee 0x1e821e9c22d0242 0xe42a883d3047e 0x2a43738485007e)) (q (w 0xd0a1e9c1210d0a 0x25ec27d43f7882a 0x1a1411688f10f56 0x99424244fb8242) (w 0x9c2ef86a0890b 0x13ec25c86e707a6 0x8417a40278242 0x8613288d1052a))))))) (q (q (q (q (q (q (w 0x1b42090c3e90881 0x9e3738027090a 0x141a1e9c21f0535 0x18207fc5a501fe) (w 0xc9428840618786 0x1e24478432588da 0x51c039448584ca 0x30624f80c089f7)) (q (w 0x46c0ff87b309dd 0x208c3ff84830b32 0xb3c22482b3073a 0x9c43c5892e8907) (w 0x52424688fa89df 0xdf43c383e907e2 0xdf60b7868f0de2 0x1bc44a583f10919))) (q (q (w 0x216c1ad450789ba 0x87c15e84e70a32 0x141c25f84dd0de2 0xaf61be82b30e46) (w 0x13bc14e84550a19 0x1bc4347821f04e2 0x1d5a15ec507057a 0x1bc413882bd0ee2)) (q (w 0x1d144d386730772 0xdf60c1897c857b 0x118c0bb82b706a9 0x135445b858b0a46) (w 0xa0407c807282ef 0x1e2449740f98476 0x6742e685ca89df 0x141e05d80b90482)))) (q (q (q (w 0x18022ccc1a7005d 0x37a08dc11b05f6 0x19ea03dc0dd00f6 0x161404c45bf8f6e) (w 0x16fc140829504fa 0x123414a45bf8cf6 0x177e13585cb843e 0xa6a2f2c4070fd5)) (q (w 0xa4a300c48d029e 0xc2407281a50296 0x18a62738277043e 0x18c620385e5131d) (w 0x10c417289bb037d 0x12ac31881350482 0x2f412686290cea 0x3640e78385070e))) (q (q (w 0xb7c1bf82d90752 0x101c4c4861b0cfa 0x1e94144890b0aa6 0x16d40b68158839f) (w 0x14a426281e90086 0xcfc48581cf09da 0x19c120830d0c1a 0x93432a8631026a)) (q (w 0x101c05d80bd0492 0x186c33e83910956 0x19ec1438289074a 0xe4479868a8087) (w 0x186c033860d09da 0x179c48482be82b3 0x70c18e801f0b7a 0xd442f283a305da))))) (q (q (q (q (w 0xd0427380e502b2 0x954485818b031a 0x14b4292852906da 0xa1c0218387117e) (w 0x12ac20385590512 0xe9430d867d0722 0x7e1bf82df05b2 0x10b4021c81105d9)) (q (w 0x9440ff8341069e 0x15f42bd80bf017a 0x1e943ad851d0f5e 0x19f42558391003e) (w 0x101c1d285590c36 0xb4c2e684f6803f 0x1474292857b070a 0x56620383a50f4a))) (q (q (w 0x10c20e7c0830859 0x10a03bc07700f2 0x39424b815900fe 0x10b40c584e7059a) (w 0x14941c28481069e 0x2fc3d7825103fe 0x245428e857b0eb6 0x1e942be803506fe)) (q (w 0x10e2038559074a 0xd0402680010335 0x17042ec831d05da 0xab403385ad067e) (w 0xd3c24b842d0086 0x7fc166848101ca 0x139c12883850316 0x2f4292857d0af6)))) (q (q (q (w 0x1e9428e87af017e 0x156401a89150eb6 0xe9c20383a506fe 0x148c23e890a8003) (w 0x10e290858e806b 0x101c29480350709 0x10e0218254809b 0x19e2968249070d)) (q (w 0x10ba03cc03f08dd 0xb842d640bf839e 0x56605f836506ee 0x128402680670085) (w 0x101c1d28559032a 0x2fc01b41cf8002 0x200c44c83a513aa 0x15641b283f100ce))) (q (q (w 0xa1c1448407074a 0xb7c35d85750002 0x2ec1b5830a83ff 0x10b42608135069a) (w 0x156442f842f017e 0xa1c1448407074a 0xfc435d42ad8002 0x1ad42ba890b055a)) (q (w 0x7fe358862303fe 0xafe203855912b9 0x1bb2170c21f0525 0xb962bb86e70ffa) (w 0x1df432e89f10dcd 0xb9633d844d05ca 0x1a84334804b1031 0x7c33a42ed874a)))))) (q (q (q (q (q (w 0xe741f88158803f 0x1564139827105da 0x41438407074a 0x23cc180415985ca) (w 0x171425581cf0e82 0xfb41f986a105da 0x414382ad07e2 0xdfc48a8159057e)) (q (w 0xe942038559111e 0x2ec1538454839f 0x24ac1f886690bfe 0xb8410f81430a1a) (w 0xb7c20383a5039e 0x1a120acc15905ca 0x8b43fb868b040a 0x7e1728159003e))) (q (q (w 0x13423d84810085 0x19c1438289006e 0x5cc2d94043880e 0x13040fa81570336) (w 0x17b417385db098a 0xdb424082d30bd2 0x136447838704aa 0x130c16985cd0505)) (q (w 0x1341c0852f006a 0x1dc2f283f307da 0x7c1438043017e 0xdfc48a857503fe) (w 0xe944ae800100ce 0x19ea000c559080e 0x42b1401f889a 0xe944aa86690176)))) (q (q (q (w 0x44ea403583fe 0x61d28407006a 0x240201ac0fb04f9 0xa5c33d40438af6) (w 0x9cc0a7804d891a 0x1de33d86770002 0x16fa0abc09d0d09 0x1e2c3b789b3012e)) (q (w 0x566116867504e2 0xe1c206841f05fd 0x23cc43083210a52 0x56425381751212) (w 0x42ac84dd10be 0x2ec33d83ad0cfa 0x4da0acc0770caa 0x26c448e819b842a))) (q (q (w 0x200403289f3050e 0x2ec30d80010ab2 0x195434c840f075a 0x4dc070406580ee) (w 0x26c40258213042a 0xa1c4768526839f 0x3840cd81c283ff 0x403281ff0062)) (q (w 0xeb405d861b0cfa 0x195434c840f0aea 0xa1c127406580ee 0x37c49a8031036e) (w 0x6de1ef84408063 0x125c250848d06b6 0xc40e780650d02 0x156434c8401081e))))) (q (q (q (q (w 0xeb430d867d0002 0x1a2c3fb867502ae 0x195405d822d02b2 0xc6342867b00ee) (w 0x2ec06e812f0099 0xeb400082710cf6 0x13603b86550cf6 0x129c342817500c9)) (q (w 0x1544345804d0cea 0x123410440318062 0xc60188676809b 0xf3a032c3590881) (w 0x1de220843f06b6 0x55e19881a106e9 0x4fe0a6813f00e5 0xa4a011c2610045))) (q (q (w 0x2ce137821f0166 0x2cc13781c70f21 0x5663c9861c829b 0x177a0d0c0290165) (w 0x1e7439e874500d6 0x9bc11b80c50fe2 0x25d435d406b8046 0x72438c806b0166)) (q (w 0x9bc0ac406b8166 0x1ae25f806a82b3 0x9bc0ad86190f45 0x9bc14941c98166) (w 0x1e4405981c5838a 0x7240d08633018a 0x9bc035878f0296 0x68c0a581c480d7)))) (q (q (q (w 0xf2c2ef41a18166 0x18020e2c1a1040e 0x68413786110bc6 0x1d24446871a8393) (w 0x208c4388972839f 0x15540b58095039e 0x178c0eb84970046 0x2c40d0826f0c22)) (q (w 0x7241d881c502b2 0x12fc059817d00d6 0x9bc30885e303ae 0x23fc31740238342) (w 0x7241d880230052 0x2cc0e28159018a 0x3343c8402380d6 0x8e13781a10046))) (q (q (w 0x9bc0a680e70525 0x8e05980230396 0x1ae24b84a10b11 0x1bd204ac401002d) (w 0x54414d40b38606 0x101c25640c5891a 0xe72073c3650736 0x16c409a4095812a)) (q (w 0x15f41f58989017e 0xb6c0ab4135880a 0xcc41298374829b 0x125421441578356) (w 0x16ac2bf894482b3 0x107417a85168343 0x1b920e2c5ab0b3a 0x12342dc41c9846a)))))))))) (q (q (q (q (w 0x73e17a82928397 0xa520ebc14105e9 0x75c14a408d811a 0x2320ebc48d052e) (w 0x12ac45841ff8b56 0x81e17a85ba840b 0x1f12104c2f50531 0x23ba130c14f04e6)) (q (w 0x12843b9426f8452 0x111c2fc42a78ab2 0xda426d8388855b 0xfc1b842bf8a52) (w 0xb96094842485b7 0x2e408a840b023d 0xf8c0948422822b 0x8f6489823c823f))) (q (q (w 0x19e486806704a9 0x45609882890229 0xa5a098c29104fd 0x8e44f542ed84e6) (w 0x1ddc1cb42ff8b0a 0x7262b881c88603 0xc0e39e80010da1 0x13ea186c0010cd5)) (q (w 0x10142e9431d8276 0xbac04180e08643 0x94c1b942eb808e 0xd6c23587b90562) (w 0x22041068176867f 0x26241a9417787e2 0xafc1bb420d817e 0x12a41db82b311ca)))) (q (q (q (w 0xd061fd887e857f 0xd3602583b701bd 0xb0e4c480bf0585 0x5a1a7c3b90d75) (w 0x20c0fd413f827e 0xc1418783fc8107 0x1d5c1d9872283f7 0x1a407243058e9a)) (q (w 0x8bc38f874905ae 0xaaa117c4ab092e 0x2e00a800b0026 0x1e2155c1b901bd) (w 0x1eac04f84fd005a 0x105c17a43538aa2 0x12341ef851b0882 0xdae1ad85ae86d3))) (q (q (w 0xdb605d83a101bd 0x1c6401f83750e79 0x654255818b092e 0x1c9c4bd868686e3) (w 0x88c28a437389c2 0x39407c82ef06ef 0x1c393836703be 0x25c43d584fd005a)) (w 0xc6c38d882106e6 0xfc2a885410a76 0x125c0ca84ab0316 0x3bf)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69825498636343),(1,160627567726412864958653021312499385942020),(2,140750441873565),(3,1794195),(4,9003074083387744747622),(5,128657491853511),(6,6107627605),(7,9445791439210440949862),(9,128657491853459),(10,128657491853475),(11,9445732883617782431840),(13,468400752277372933),(15,12885696553),(16,140750441865397),(17,106115154387097),(18,125358017388681),(19,17181352020),(22,108312969625746),(23,101167352037478),(24,85770430505015),(26,14698234015),(27,3763460089245669244944),(28,15638241382),(29,13423403111),(30,14362927207),(31,15369789542),(33,4686004480508332490802),(38,106114214789216),(39,9740205143287027277828),(42,574473397164594652662899458144),(44,141568431885727010705488292658911910182918),(45,756688309946753156),(48,9445881501855260352608),(49,140200686035113),(50,9445732885816604360800),(51,292182262275129489041381335062),(52,17114718310),(53,1148542160934346793),(54,9076870068534930620518),(55,9076843043636752203878),(57,11678236816),(59,77379443800614570726457440),(60,9003074085041038721126),(61,29017466504890150285393926),(62,468396903785332753),(63,436900846807162889),(65,3837319124235667644433),(66,55531042054180),(69,77379960349964539169898641),(70,1153027619828326551),(74,5192831711501844954797100908585033),(76,128654740119714),(78,14831771733),(81,824256599484973158),(86,9076870068534930358374),(87,3984965150914137309189),(89,9113520335361215348888),(95,436900847076179985),(96,4353927053985891147849),(97,212945636025510547506212257796),(98,869295894964846688),(99,9076770979995400216723),(103,9076897086833958805682),(104,76775239059622357766029408),(106,140750441865369),(107,963857191877664914),(114,1071984267951915110),(115,4990047234985534171455083749498965),(116,905332389907341457),(117,8634058123377103929509),(118,3800358072196287201305),(124,137450631618704),(126,1144042962843959422),(127,5192928281707787777645264549257254),(128,106115087179830),(129,57181383393321),(130,9224241332199514988696),(131,38387896309796549677015065),(132,334869920387723469511734305750776665530450),(135,382846103252623385),(136,2324496937013815148550),(137,8032096675654088038385333802631174),(138,572010482681241625),(141,262472306053458114634186244119),(143,122609909063777),(144,9445732879216514170973),(145,73753182891143743806185641),(147,1107986675685204131),(152,1125999974347505831),(154,2576158202832879230026447457550342),(155,3541982045879048208390),(157,88521357631584),(158,106114751668377),(159,77379443782596874621624416),(160,106113677910112),(163,88521223315552),(164,106113677893728),(165,106114550341785),(166,968384432145981542),(167,106113677860960),(168,106114550341728),(169,5940563246247708852321),(171,968384433085505638),(172,9408776336827094974560),(175,16778715306),(179,6778748969),(180,1017909734395904163),(183,6778691657),(187,2190757759251507774866669353377798),(192,9076870065234516426854),(196,77379369991116979216572512),(205,29016027658858448791257094),(206,163424709612943488351884935172),(207,15905841244),(208,140203504705719),(210,96218610196582),(211,100616656707686),(212,348487695984125403165219733517171524632662),(213,100616522457190),(214,100617059360870),(215,819750800968704162),(216,783718705347706983),(217,819750800901554279),(219,633895426002997624247709122656),(226,77078282328929733648588896),(228,75566866768464819942514851),(229,8707768532430694457440),(231,106115221422238),(234,73753035317168062841823365),(235,12953518176),(236,360328107062009881),(239,5010322206977304289566658969018407),(240,129204093075588),(244,57177356419080),(253,995384587889705057),(255,1148524020200956055),(258,328785315336847385),(259,1153027618083414112),(260,140750441676958),(262,11602029752402043706506979018667421191080977350662),(263,1076460377775333538),(272,11879653534),(279,77075145792399124137164841),(286,217897396219599605996808568857),(288,1783450743219552262),(295,34088551759894),(297,15638012006),(299,125356406538345),(300,128108474212454),(303,17114775745),(304,1148524019999514720),(308,30529029805961730265759748),(311,4501537032622934777875),(314,1098983874342756505),(318,1392794),(321,1783483732595408962),(327,16577388646),(328,100067035119783),(335,89070240825411),(338,531473140380360726),(339,495452590436704297),(340,108312768168068),(341,3874212594788820262934),(342,1148524019999645792),(343,124805442584708),(346,414379549934559237),(349,262470492258837264976979705860),(350,139650124816510),(351,250091696365773243590698541062),(353,65134747961573578010833545138756894726),(355,1841997538375368710),(356,73753182904656193365049544),(357,65289927228437015951573145),(360,179226167279687),(361,179227241021511),(362,179227241136199),(363,118210990497894),(364,14362935495),(365,1099004216314462310),(366,1837526928123854914),(368,106115221495968),(370,139652943274081),(371,1769972933713297474),(372,31435318265738591692202009),(373,31435318265738588806365201),(374,1153027619626942617),(378,12953460894),(381,1806001730732261442),(382,2150158273793652753701125407055888),(383,1925283),(384,609133602644441523650286543000),(385,963870384339034196),(386,76772914432071059018268744),(388,15637749862),(389,262470491963644309505084358662),(390,7895891080516546781208),(391,120407396073604),(392,129203489095812),(394,75566940623005555088785586),(396,14462819345579271913478),(397,16577650790),(398,95668317429856),(400,572022031244861531),(402,633899053370824349284533289165),(404,1153052362061488304),(405,17114783846),(408,15235047526),(410,67076988084309),(412,1044943977483362406),(413,4371118938472626196593694367759398139850702852),(414,4648863258642112184326),(415,64987178881849890519646244),(416,8634071641872567345248),(417,1153061709118423142),(418,463904850170945558),(419,968375087236792473),(420,95668921409680),(422,382846103252574230),(423,12080324633),(425,8707908163810687656038),(426,262470491963644302907209203716),(428,14027432032),(429,14027399264),(430,224307687669826),(432,14026940512),(435,16040943718),(436,584377824357790933357278576736),(437,9445723868171183792224),(438,391859900516605960),(440,69214877376548750391320615),(441,8744788132914431148118),(442,8560307181928007909478),(443,8781713156155115053201),(446,9003069581441411489961),(452,141574247927619703263784386341938000871428),(454,8560320698774136987812),(455,999917878962077846),(456,2089328376143321511229624991162374),(458,16040452198),(462,463922444504834121),(469,140750441554016),(471,9261373532570748764310),(473,1031442525658071142),(478,436889297707253777),(481,119311441666144),(482,119311441272928),(484,119310501748832),(486,70125667499472766603804774),(488,9003074083387744739430),(489,1153027619828342944),(490,869294245227552870),(495,8560226105037402456160),(496,7121267469050499432550),(501,4685909893919766388768),(507,9445881521097921052768),(508,121510732996704),(509,121509793472608),(511,121510666215580),(513,9076667379610643980390),(520,172883715516359266756832274683508545830942),(521,122610245099616),(522,140202699612256),(523,122610244640864),(524,140202699579488),(525,122609976205408),(526,140202699120736),(528,1144036915530088545),(529,1004422578033639521),(531,140202632290479),(537,109962437927015),(538,122610379333728),(539,122610378874976),(540,122609573568608),(541,9445732885817342951520),(542,8191345279406278180960),(543,9445732885817342558304),(544,9445732885816805687392),(545,1153052361860161737),(546,9445723876418527690848),(547,141304358510688),(553,14499618279578013556770),(557,77379665139018312492826720),(558,40878588658308655252281199112474664996),(559,129203757678755),(563,9445602261084834865248),(564,125351573872676),(568,1062977070777794724),(571,553993337607725124),(572,1026926279431913575),(577,20937734515468317633197828346332389382),(578,8449478081104519077972),(581,1071967224515027046),(582,17248559200),(583,9003074083389892231270),(584,9003074083390160969830),(585,11409809565),(586,17249067104),(589,9076766468696171503718),(590,495452590638030889),(599,140754603163750),(600,1099008066819752038),(601,129207046316134),(602,69218936178212807294337126),(603,100616253915238),(614,130307899932826),(615,16040419495),(618,7181475932),(630,1648378493627318318),(631,9371977414926337810558),(632,8781695138458540515430),(634,8191322758109136601190),(638,9003074085041038983270),(639,140754603040870),(643,10779734354274032176319467837779868041422905065476),(645,609136625364764877852272533606),(649,828762948696875110),(683,70125113921492577663877265),(687,463922444504809545),(691,73753182891128349166551142),(694,574464024742419781414476505113),(695,1108014716520284262),(708,1148545463496261734),(716,101167352062054),(717,4685936913316762279977),(722,140754603065566),(723,3800421139085892444185),(724,1153061709118365792),(728,38387896309796549945917471),(729,14499438098204019703812),(730,14647012050793696116740),(731,1490998),(732,9445795925764081000544),(739,1031430429687881812),(740,257522660704736076456588943383),(741,106115221495904),(742,3252551),(743,4058752127205888016406),(744,25692736069540179337207812),(747,572024230804463647),(752,89070240825351),(753,106114751733918),(757,4058747614810167648281),(759,131403519107230),(760,15906726066),(761,77379443800615123703898208),(762,13422501913),(763,8154447287659701805158),(765,16778698922),(766,468400752277266437),(768,869295894964674656),(769,58337238589485757005750418),(770,900808995714924616),(772,9445732883617581105248),(773,756693807639068712),(775,69826907758642),(776,828762947891486873),(777,1026909785281298532),(778,89070912028804),(784,1071965574308085862),(786,17114341478),(787,100063477383175),(790,1153027619828277401),(793,89070240825428),(795,125909316288644),(796,106115154387046),(797,98966919331972),(799,105563989098628),(800,144295842289561565361020107379119323553798),(816,729666712316706840),(819,5192871329514251331994331001659550),(831,819744202422255670),(833,128657491853468),(844,423386199433338905),(857,396351403905458184),(860,15906611327),(868,128657491853396),(871,1053962173263970376),(879,633895425966095133299619405969),(890,2023578),(895,14698340509),(897,109961364119641),(899,999920078253867162),(901,16443130010),(903,125357748199465),(915,1053962173935091798),(921,12953501750),(923,1053967671761666148),(925,1053962173263577112),(942,4058752127206357917737),(946,9076798003793328914582),(948,53332220223556),(949,463904850171019305),(951,134152768102564),(954,1004372544080232558),(958,101716973527080),(959,128106594992228),(963,5839167556),(964,125906430894243),(965,1098979476296245411),(966,118210453495961),(969,869295345141883030),(970,6913040425),(971,4685936917165052977193),(974,1148519072331612310),(976,9003056068993060765860),(978,572024229395619902),(979,2576168112700570624422408457125954),(980,73753035317191153793925252),(981,1062977070777671843),(988,59380540940324),(989,963835197349601287),(990,9003042556540749619285),(992,15704875175),(994,140200686059680),(997,1031430429687971993),(999,16778715290),(1001,4685909892270431838278),(1002,50583441154115),(1004,73753035317191153861034117),(1005,40134926082070),(1006,125356473598052),(1008,396356902134743065),(1009,382846103252631577),(1011,69826908110910),(1012,38387195193896963911598121),(1014,486445391383535689),(1015,17047142519),(1018,31435650374687562276347921),(1019,1031430429688086697),(1020,50583374045209),(1021,138001058816147),(1027,67626139844693),(1028,53332220223570),(1029,1130504673822130342),(1031,15772082330),(1034,396347005456244744),(1037,69826907979838),(1039,16040419490),(1040,1099004218328064201),(1041,4353827965997123420182),(1042,633895425966095133300089233584),(1044,468404600568045576),(1045,77379960363496781145694330),(1048,106114214789273),(1049,1107986675685253289),(1050,54429986775078),(1052,50583374045252),(1056,1143983581094936663),(1057,10201342041),(1058,54432000311381),(1062,35666558697448435058401305),(1063,75566940623001156505100451),(1064,125355600715860),(1067,117657945448533),(1068,1153027619761160345),(1071,8523710556),(1072,486445941139071012),(1073,3984965149813551734820),(1075,67077457846357),(1077,69826236915797),(1078,130300315967573),(1079,4353823444802960932889),(1082,486444290798067748),(1084,59380540940329),(1085,6174728277),(1086,128657491853504),(1087,128657491853492),(1088,50583441154067),(1089,382836206641291283),(1093,2576128492272046993798200480104454),(1096,2576128492272047016320048250077190),(1097,1098978926540431524),(1098,130307497607301),(1099,5905784839),(1101,609121814252091692985545334792),(1105,98966986490002),(1106,1053962173263708200),(1107,67103352950386161659338793),(1114,1098984424232886436),(1115,486445941138989091),(1119,51682885672982),(1121,468396903650959368),(1122,1107991623487627430),(1123,1148524020133961894),(1126,468404601037856803),(1127,8052374124127189899089050991738886),(1128,1153027619761332384),(1132,73752924623181821686513749),(1136,1004350551364132889),(1137,396343706921345032),(1138,3837377679278167367685),(1141,13221158997),(1142,499956736397221924),(1145,58830852235305),(1149,633902075020948267349203140680),(1150,1076430138118160478),(1151,53332220239957),(1153,900819442149245000),(1154,9076820519591300816919),(1155,32644834507276465109377092),(1156,57181383442473),(1159,14499438109751106387972),(1160,9076667379610442473622),(1162,7895778485578060464195),(1164,212947450041573385342862540804),(1165,33249297426088779860983830),(1171,486445941139406884),(1176,3247018808627530489881),(1184,999917328065290387),(1185,14832099436),(1188,140200686059696),(1189,59379802636373),(1192,3800358068347996520473),(1193,963875879346937881),(1197,12886384787),(1198,69826908110942),(1199,59928282996761),(1200,9445777915215808602288),(1201,1148555360443310255),(1206,135252279746726),(1211,6510272597),(1213,14698299549),(1214,1099007517265797284),(1215,15772041391),(1216,864790645600198802),(1217,531454995149824019),(1218,463924643527991334),(1219,3579064689608527888401),(1220,572024230804963375),(1221,1144013822027309182),(1222,1031430429688012966),(1224,125907034874025),(1225,8560262138234951311496),(1226,1031423831544315944),(1227,4686004479955556556838),(1228,6913040420),(1231,3837386664484236722211),(1232,1573017),(1234,8707894637617837539461),(1236,584377823914875376269286883422),(1237,12148031555),(1239,67076987985997),(1240,328789163828871193),(1242,85772108750980),(1243,531485236149411907),(1244,125356473524324),(1247,968374536876777616),(1249,125357748199527),(1253,1044961021390299300),(1254,12147392536),(1256,9445804936813304217769),(1257,905332938588864598),(1258,423386749323616326),(1264,807172572689278726433300611094),(1266,9445777926760882086064),(1267,125357211844645),(1271,12148031572),(1273,2393542236975084184354286167466009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d42ca824d01bd 0xee40ef80ad09ce 0x6e424b803f06e2 0x129c11783050ab2) (w 0x77e0c581950956 0x164c20083010501 0xc142ac82450aea 0xc6c06c84ab045e)) (q (w 0xdd42a585490a86 0x1d2416b80e509ce 0x6540ef870f094e 0x1d220efc18b092e) (w 0xc06253870f05ae 0xaaa1b8c4a70d81 0x165412681d7077e 0xdc401f80ad09ce))) (q (q (w 0xc142ac84970aea 0x65425584a7045e 0x3640ef82790316 0x1af2155c1b5048a) (w 0x6540ef82ab0636 0xaae25386ec83bf 0xaac37083b30dd1 0x62c0ca84ab03be)) (q (w 0xd4c280829683bf 0xaae1ca814b04e6 0x77c33180ad0d6a 0x12ac0ca803f092e) (w 0x62c1d9831b0316 0x62c1d986e1032a 0x1a1a1b8c1950956 0xd6c0d443818286)))) (q (q (q (w 0xd4a0d4c48d0792 0xe040d4886709a6 0x1af42a888210e7a 0xdc4374866b0e36) (w 0xc142ba81df092e 0x62c01f84a7045e 0x1ca0d4c1950956 0x184c06580511326)) (q (w 0x31c1e68331072a 0xf1c18d837501ca 0x1c3c33787490602 0x6a4028c4a7092e) (w 0x31e0ca818b03be 0xf7c1b583d7002d 0x207a0d4c35b0792 0xa6413f85050f56))) (q (q (w 0xe543708151091a 0x14ec35a87230002 0xb64072806f0a82 0x1624063837f0956) (w 0x65401f818b092e 0x1b1447f802683bf 0x19ca117c3a50002 0x6e4068874506da)) (q (w 0xfc0c58589018e 0x3460ca849703be 0x10c27684530c0d 0x93412585950a5e) (w 0x21ea021c5750ab2 0x10c45f84010242 0x6540c6819106ca 0x1aea090c0c7094e))))) (q (q (q (q (w 0x34409081b9804e 0x31c117835b07be 0xfc0c584970b12 0x2102068c1df032a) (w 0x34424683a50002 0x62c24b8589018e 0x1bc4068c195007e 0xfc0c584970b12)) (q (w 0xfa43834121832a 0xac443e883901f6 0x1d427e882100e6 0xd9c28085310a7e) (w 0x3940378037072a 0x22fc1668401081e 0x62c09080431046 0x156424b818d0322))) (q (q (w 0x65401f84a70956 0xe7c1b280d103be 0xf2409f4037818e 0x165412389f30cba) (w 0x100407284e7072a 0x10c41188bf059a 0x62c000857506b6 0x125c0ca818d0322)) (q (w 0xd9425384ab0ab2 0xdc37880c7073e 0xfc0c584970b12 0x1b9c06881df032a) (w 0x202424a403781a2 0xe7c4ea84010686 0x16242a180c706ca 0x65403480e5059a)))) (q (q (q (w 0x6d4428818b092e 0x23844284043806e 0xd6c1b584410cde 0x2142068c001091a) (w 0xf7c06883e910f6 0x1d5c000835b0dda 0x31c01b870f0086 0x6540da8497094e)) (q (w 0xeec3fa82c6806f 0xd6c09f40438816 0xadc23b89ae818f 0x61c12c87d881a3) (w 0x48612984f081f7 0xc92046c08d04b9 0x63601c813f89c6 0x77e17c83c30079))) (q (q (w 0x8be1ad825307bd 0x13c40c584e7132d 0x91e16b831b00de 0x258c21384390389) (w 0xed433441c582a2 0x18624680610cc6 0x229a125c8570cd1 0x19cc12cc5750eea)) (q (w 0xe642ac824b00c2 0x202433440619086 0x92e03082a70a52 0xade0f781ed0379) (w 0x6c108848d0531 0x52416880bd06aa 0xfd417386550bd2 0x197c16f884507de)))))) (q (q (q (q (q (w 0x156429582550c2e 0x7e410a830a85f3 0xfd41bd82e30382 0x65412a811907de) (w 0xde42ac84a10ed6 0xc1417c8662860b 0x114429486170cbe 0x12842958195089e)) (q (w 0xa9c244824b0cd2 0x654250855900c2 0x6c48c40618cba 0x10641d7401b92a2) (w 0xb343a485a90ad2 0x95424480b10176 0x156429584490eae 0x8f2125c1950942))) (q (q (w 0x164c20088a70732 0x123414c824b025e 0x7e410887490a46 0x173c05d84890036) (w 0x1c2415384510c92 0x12843ae81951306 0xb4211ec6ed0ab2 0xefc08985cd0fc2)) (q (w 0x44c06d81e88227 0x113c05d801b047a 0x1d742e7848908a2 0x1c243248983054e) (w 0x6542508559093a 0x12842e440db80c2 0xb1c02088e28227 0xb442f485ed0b66)))) (q (q (q (w 0x6c0fc80b90226 0x44e25081950066 0x17d41ad84b905ed 0x6403a805b0732) (w 0x17a42f685b3058e 0x7e408983c105a2 0x2e422882cd0036 0xa9c244875d0066)) (q (w 0x15644c185cf136e 0x36c0ca84a1036a 0x44c3ae401980c2 0x12244c182a708a2) (w 0x26dc2f58019077e 0x12842e780610ab2 0x20243a04019832a 0x6e24e82a70a52))) (q (q (w 0x14a4030c8090d75 0x29433d40db854e 0x18fa089c78904e6 0x6406d81130f96) (w 0x6e047816b0036 0x14a400c80a700c1 0x364001801b054e 0xcc2ac89b70032)) (q (w 0x14ac0ca84a10b9e 0xe0b982a708a2 0x16cc2e1807f009d 0xc1c880bd0706) (w 0x26dc00c80d902e6 0x173c01985590912 0x6540f482a708a2 0xcc19e40038942))))) (q (q (q (q (w 0x7e403e85cf0232 0x1d740ca8003037a 0xfcc191401b8942 0xb4416e889105c6) (w 0x6c00083210b26 0x7b40f582c70bda 0xc0de807d03f2 0x156424489b703d2)) (q (w 0x6542e781190066 0x113c29184a10eba 0xec435d4003854e 0x1b9c00c85c70006) (w 0x12743a080030762 0x1222001c0030762 0x1af435a801b859e 0xd6c25c851a8067))) (q (q (w 0xc13981d6809f 0x1af437480618032 0x18424e86c080ff 0xf5c05283fe811f) (w 0x12e41b5801705e2 0x2f60a7848d06b6 0xfa415888390d75 0xf241ad836b05e2)) (q (w 0x123403080330efe 0x12842ac808f08c2 0xf40018019032a 0x1e1c373403380fe) (w 0xd6c25c82f10562 0xcc03f803d0006 0x65400d86e0807b 0xf200dc5590942)))) (q (q (q (w 0xc00c801b0792 0x1bb200dc03300fe 0x6e019801b093a 0x962019c0030919) (w 0xc00d83c50ab2 0xc9c43f403d8032 0x10fc00b857f0b02 0xf436284190b52)) (q (w 0xc0a7801b078a 0xce35780330032 0x229a01ec3c5114d 0xc00d83c50832) (w 0xf400d40618032 0x262a001c0190006 0x1d5c37882730f12 0x156415385230b26))) (q (q (w 0x18424e80330032 0x1a1a001c0030802 0x196200cc6550176 0x106c104401b869e) (w 0xb342b64033891a 0x1042d9403d9262 0x8a416985e906da 0x2ec4f98823044e)) (q (w 0x1fe02581e880c3 0x84c2da86b30481 0x20a40b98345042a 0x12c07685c912a2) (w 0x474145408f832a 0x121c16886990b22 0x8042ee85e90a56 0x67410a805881b7))))))) (q (q (q (q (q (q (w 0x80406d82550172 0x6544c181730b66 0x2ec168405982da 0x16441a824f090e) (w 0x5cc0b685b30bd2 0x36a02cc1951306 0x141c1a28255121e 0x6fc03e88ed0082)) (q (w 0xc1dc808f00b2 0x15640ca84a11306 0x1f602288c280b3 0x1b12047c86d08e9) (w 0x36e35580b9857a 0x442076c62d052d 0x1e9421780bf1312 0x2fe1f88575080e))) (q (q (w 0x279205bc0b713c1 0x194402c411186b2 0x12cc07e41138e22 0x23ec3a683fb07f2) (w 0x1c44328872300c2 0x12340a481130772 0x5dc3a240fd8de2 0x1fbc07e86da8233)) (q (w 0xaf4355848d08ce 0x1ea401582da823b 0x44c01c803f047e 0x119c35584ef0db6) (w 0x1bc424682bd0aa2 0x110420983ce8227 0x44c362416d888a 0x1b12089c68f05be)))) (q (q (q (w 0x1bc43478113023a 0x20541c441138e8a 0x12c1fa85f511ca 0x3f416f82b3057e) (w 0x119c3f786db0e8a 0x1d5c25387110ca2 0x2e435586f1091a 0x8207ec68f0226)) (q (w 0x3f43624113891a 0x194426e811881fb 0x3f425383bf0e22 0x12d43a640db81b6) (w 0x257c3d5872300c2 0x1b6c02c87ef09a6 0x252c32887110d56 0x1d141f880590072))) (q (q (w 0x1b6c1df87110ca2 0x36c3ab84ef04ca 0x2e435586c50d1e 0x1c2a05cc0fd0de2) (w 0x15d43ba40db8a72 0x1514172828081fb 0x4661c9838f0a9a 0x1a0a08ec2610ced)) (q (w 0x71421384e3082a 0x316223829b018a 0x31417a841d01fd 0x12843ca868b0aa2) (w 0x231c0c580630cea 0x19dc13281a10ad6 0xab433a4063888e 0x1954031867900b2))))) (q (q (q (q (w 0x19dc33e861b023a 0x19e402c865480c7 0x9c413282730cea 0x19dc33e80c58c36) (w 0x19f430d805881ff 0x1eac03881b2823b 0x12ec4c6808b02a6 0x1a2c2d583d30306)) (q (w 0x19d44a584d309ba 0xfc433b8245023a 0x3fc34780630762 0x7fc463406381b2) (w 0x3fc33c822b0f3a 0x18e347867700c6 0x1a3c3e2813d1291 0x18e031865501fe))) (q (q (w 0x1e2404f80a70c29 0x3fe26e868a8117 0x11d208ec6770116 0xa401582430a96) (w 0x1fec3e740298aa2 0x1fdc33a80590cf2 0xa40558231012e 0x19dc32a867d0c36)) (q (w 0x134c08e84dd0d16 0x15d443381d68053 0xdaa014c02900c6 0x31433b402b891a) (w 0xa633d867d0052 0xc6c34780310d0d 0xfc408140638656 0x1f8c32a4097894e)))) (q (q (q (w 0x75c14c8273025e 0x5d404240ab891a 0x1a041178298810b 0x2ae24680290156) (w 0x3bc22d80190125 0x1a04139867904d2 0x75c468801d0baa 0x70c17d887508d6)) (q (w 0x544086852b0a52 0x24240ba88f309ba 0x2ac108821b05ea 0x1184014867d0c36) (w 0xfbc1fa848d094e 0x19ec33b809702ce 0x13fc2c086828033 0x61c4da4093895e))) (q (q (w 0x99412e876f0116 0xa42a8828f0456 0x5ac10286548117 0x124425883530d02) (w 0xf942c2868309c6 0x62c148827d04fe 0x8b401c8551036a 0x814126834c812f)) (q (w 0xaac0b585950caa 0x2b434087a109ce 0xc434380970766 0x154c045867900c6) (w 0xe42a8803f0aea 0x63404940318052 0xc434780690b56 0x64345803f0aa2)))))) (q (q (q (q (q (w 0x6633b80290cf6 0x19d40eb82710ced 0x264407f40318032 0x219c33b80190cea) (w 0x1a3a00cc5750062 0x19ec01480190c4a 0x54414c40198d0a 0x9dc3be86908053)) (q (w 0x2e405286728063 0x22e0a4801880c7 0x18e36280630031 0x18a049c0010d45) (w 0xd6c0ac409787ee 0x2e622c860a8157 0x1a82062c25f0d29 0x1a8207fc23f0f7a))) (q (q (w 0x1a8c32b83bf11fe 0x2e2062c0c50ad2 0x6407f80a90142 0xcd435040b98aa2) (w 0x18c05c86a70aea 0x7c34a40b9818a 0x3162468206803f 0x3fe15189d50e01)) (q (w 0x15d4081c8670d75 0x86c0f18492821b 0xfe41a0411d818a 0x1af400086ac827b) (w 0x112c26b84648293 0x126425086a682a7 0x21e43f6869a82b3 0x5de20985f282e7)))) (q (q (q (w 0x8ac08483650e81 0xe9400086d7051e 0x32c0e741098aa6 0xf1c11681190c06) (w 0xc04028831b0936 0x1c7c25081090e92 0x95c33782730956 0x18c25386ed036a)) (q (w 0x1d240ab87dc80a3 0x12ac38f84a112ee 0x6d44288257094e 0x14cc09883748197) (w 0x1d417e41098a6a 0xa44190834909b2 0x13c41ba84e7072a 0xcc43ee4075862e))) (q (q (w 0xa1c4bd873700ea 0x8b425980190dae 0x93c482859680eb 0x15d44338075048e) (w 0x1d2418d8115077e 0x1d62a986d70002 0x1b5c01b80010602 0x95c02888510196)) (q (w 0x1c7c2508497036a 0x14603184a70956 0x6423380610201 0x154c4dc866f0197) (w 0x1234384864900c6 0x116c12b8749073e 0x1bb4028848d10a2 0x128425581b50e3e))))) (q (q (q (q (w 0x2c05e4051894e 0x154441083c90352 0x12341ad800f007e 0x184010867e817b) (w 0x4c39d829f0bc2 0xe7c0318553002a 0xe7c24680ca8043 0x5fc475847280c3)) (q (w 0x32e2a880070cc2 0x119c08082491261 0x64151860f054a 0x3ec2a980cb00c2) (w 0x9c1cf8551007e 0x843dd80bd091a 0x154c1bf839f017a 0x208407d802700c6))) (q (q (w 0xd6c007803f0aa2 0x17dc36f4021891a 0x15417b844500b6 0x8bc24682d70786) (w 0xfe400c405586b6 0xda4116837280b7 0x2084010872700b6 0x154246835b001e)) (q (w 0x6d42a8803f01f6 0x14425084ab092e 0x15605280188043 0x154c03080a58cc6) (w 0x123401386f30c6a 0xb2427086ce817b 0xf7c19681888197 0x4441ac84fd05ea)))) (q (q (q (w 0x1102080c48d09c6 0x161c13f411980b6 0x140c05687c1045a 0x104c18d848d0232) (w 0xb2406584e10116 0x8405e871b0202 0xfc2a884ab00c6 0x8602884970942)) (q (w 0xfc2a8886d0591 0x6205ec5750e32 0xb601680a18142 0x154427e87ab00f2) (w 0x1e603180bd09c6 0x82c28a82ef01c9 0xd7c1bb40bd8436 0x134405e80f88197))) (q (q (w 0x4c2c283670196 0x3ec3d584fd0552 0x2f601f85511042 0x1384364886b00c5) (w 0x154441080bd09a6 0x121400c40bd807e 0x48439e80010da2 0xfc43581b90a02)) (q (w 0x28418740f989a6 0x1442a8803f01f6 0x2f407c87ab0942 0x18c24b802100f2) (w 0x8625080510956 0x123a03cc6ff0031 0x219c35e84d30212 0x6bc0b286ad0002)))))))) (q (q (q (q (q (q (q (w 0x6d4036806f072a 0x274a05ec575007e 0x2f207cc6ad0002 0x435e831b0a16) (w 0xfc0da86ad01f2 0x3e62ba80e6817b 0x159c299881f02bd 0x134c4ae84011282)) (q (w 0x139c07c86bd10ce 0xfc2a9833900da 0x274a07cc28f0aea 0x2f407c82cd0fa6) (w 0x18c24b86b50762 0x1aec02884a10956 0x31400c40bd8042 0x21fc02d8441082e))) (q (q (w 0xd6c007822f09c6 0x12dc13c40c5891a 0xdac095811d000a 0xd6c11781b50882) (w 0x6409e82f5091a 0x123400780c5009e 0x8405e86b506b6 0x14425084ab092e)) (q (w 0x19ec116897a800b 0xfc2a8882110fa 0x2f64ad863e8043 0x3ec01084e10f56) (w 0x1b84357803f0aa2 0x12842558497000a 0x123422d400580a2 0x14613980ec8043)))) (q (q (q (w 0x162a062c48d0755 0x202a07cc3f509be 0x106403141018a8e 0x145447e8062823b) (w 0x18a055c35b0156 0x138c2584121892a 0x4f61ac89608257 0x994115808d1189)) (q (w 0x55e20a8062811b 0x19a0b2c31d0031 0x262033c3ad0176 0x6144d2418982ba) (w 0x6761368610831b 0xad20d0c4b91395 0x12ec1be41af876e 0x3e01c800e837f))) (q (q (w 0x72a002c06b0009 0xfc07d406b843e 0x70e250830081f7 0x31a082c0230209) (w 0xa8415d40c78792 0x3062b080c0838b 0x6a2068c3f501a1 0x12340db41a9891a)) (q (w 0x19e2b28066836f 0x120a057c449015d 0x225c03d41cb8ac2 0x2fe2ae80be80f7) (w 0xb0a055c2530155 0x160c03141cf8b62 0x7ae2b5806283d3 0x18a0fcc56900c5))))) (q (q (q (q (w 0x160403141ff8afe 0x82e1958062840f 0x18a114c5ab00c5 0x13cc031406980d2) (w 0x8f627c8062845f 0x18a120c44700c5 0x16940314247883a 0x92e2d080628493)) (q (w 0x18a126c5a300c5 0x163421040638b3e 0x3d607a8018849f 0x62078c0f10031) (w 0x3dc00c40f381e6 0x50e0a1801881ef 0x620a2c1450031 0x4e400c40a98152))) (q (q (w 0x9561fd80188273 0x620a3c1470031 0x42c00c413b8276 0x42e11e80728033) (w 0x139c03484490181 0x95e11e824a8183 0x3a212cc22113a1 0x3a611084bf027a)) (q (w 0x3a402b813d03bd 0x12fc1ad80730442 0x3a60a3811880af 0x4b208cc25510f9) (w 0xe74374412d81e2 0x1ba209ec401023a 0x254c16682d7109a 0x2a405e41df85ae)))) (q (q (q (w 0x97e273824884bb 0xcfc2f480b70dd1 0xfbc37082e704d2 0x217c3ca80d110ea) (w 0x23940a9890909ba 0x1b7431584a702ea 0x188205bc3b90aa6 0x50c14e415380d2)) (q (w 0x213a130c21f04ee 0x9417b428b8662 0x78c01a402585e2 0x92a01ac31300e2) (w 0x1a411481e38416 0x2c036429183d2 0x150c10381ff053b 0x1504098429f8416))) (q (q (w 0x932098c28f0a76 0x123406a42a583d6 0xaae0f58062854f 0xab610381ff0e6d) (w 0xaaa15ac23d0491 0x82c14e42ab8242 0x25e090829f012e 0x132414ec05b10f9)) (q (w 0xee44a542bb8666 0x217c11e8028857b 0x141428084d307d2 0xed433142bb8576) (w 0xad40a842bf8bea 0x92a161c48d086e 0x7e403142c783d6 0x241c0dc4063823a)))))) (q (q (q (q (q (w 0x6e2168c4d307d2 0xace09082d10566 0x47400b85030491 0x19a439e86e7029e) (w 0xe642fa83a9076a 0x1b3a159c1210566 0x1c62168c20703fe 0xaec031871b013a)) (q (w 0xacc090833305a2 0x1a414f81e2813b 0xccc04e84971386 0x21ec3a4409d8242) (w 0x1d0409083e900c6 0xaec199809d055a 0xab61eb8248813b 0x25a159c2bb0242))) (q (q (w 0xacc36442d18072 0xb4e199809d09c2 0xb6e2af84010491 0xb4c15d812106ca) (w 0x138419982b30d9e 0x47412442d3813a 0x1c9c16982d085bb 0x5400982af05ba)) (q (w 0x138415d82b3112a 0x2760908333013a 0xaa417884350491 0x225400580150026) (w 0x48419984e10972 0xa62005c09d06b6 0xccc27240138586 0x48400942b38016)))) (q (q (q (w 0x94c25f84790a12 0x4e005809d09a6 0x964161c2470491 0x2741ad81210d2a) (w 0x132c09081e285a3 0x78c3ca86ec83c7 0xb0c17a41e385a2 0x4c28c81e30587)) (q (w 0x2741ad81210566 0xaec09082ad0016 0x2cc419400b8d72 0xa6a009c2330346) (w 0x8a412540b38482 0x8a414d41e380d2 0x18c16c42ad8446 0x8e431d42b380da))) (q (q (w 0x474126423b8476 0xb4612385e28577 0x82c034829f03c5 0xd2c21589a885a7) (w 0x8362d8820c85bf 0xb8e0a7848d002d 0xe2a096c0c90259 0xb9635686590176)) (q (w 0x232177c14500e5 0x4e417a408d83d6 0xbe63768295052e 0xb4a12fc40104bd) (w 0xc0603482d38652 0x1bb2182c55910dd 0x1ca18bc2f9091a 0x42218ec28101e2))))) (q (q (q (q (w 0x13ac101410984a6 0x13d417e83190332 0x38c38f80b10266 0x6bc08a840101be) (w 0xd5411481cf003a 0x13640f3874905ce 0x252c3fc831f03da 0x1da400688071102)) (q (w 0x1dbc29b874107e2 0x1bb42ac87090c92 0x55417c8317077e 0x17f41aa401d8fba) (w 0x252c18f81ed09b2 0xfc43b4800d1102 0x1406fc741001b 0x5840bd815b0d4e))) (q (q (w 0x1f740aa801d000b 0x1c243248317077e 0x1f740aa8004803b 0x161df87090c92) (w 0x1f744b6816302bd 0x1445a85310a66 0x123400e86d70dda 0x372002c6ed05f2)) (q (w 0x47a00ec07b0bae 0x7a4124824b03f2 0x38e2c2873681bb 0x86c1ac831d0b0e) (w 0x22c06282990882 0x15d44338740823f 0xeb405d801c82ab 0x100401989890e92)))) (q (q (q (w 0x22c1168559023e 0x554246801d8dda 0x1b5c2ba885f07d2 0x47e376800504ca) (w 0x3c40aac08b0411 0x82c02c874082b7 0x19240a8823d0496 0x1bb40f482290e12)) (q (w 0x139c001806882c3 0x91c0b0820882c7 0xa040b1824901ba 0x1bb4116822903d2) (w 0x1140f8808682c3 0x10c4445807d042a 0x139c001839480fb 0x7dc03e834b0a2e))) (q (q (w 0x4bc0a2813900e6 0x1f61df84d30532 0x1f410888cd01bd 0x137c3848649077e) (w 0x1a9c0b0811f09b2 0x1bb413286d704e2 0x954071407d800a 0x8b400e831d00b6)) (q (w 0x5842ba86ed018a 0x99436b82710d4e 0x7603e80050dda 0x86c06fc08b0531) (w 0x7603e86ed003a 0x15d41f684050419 0x38e1df864080fb 0x84c0c88983119d))))))) (q (q (q (q (q (q (w 0x38e2ac828301c6 0x454071895f00f9 0x136400e848d077e 0x19240b0811f09be) (w 0x156413886a70e12 0x1bb400282650dae 0x1d240308740803b 0x156438486490042)) (q (w 0x1b5c35384ab0e1e 0x9c400e815904ca 0x1d02010c6ed000a 0x125c00081c300ea) (w 0x56435380370e1e 0x1b5c0108271003a 0x584376800504ca 0x99436b82710d4e))) (q (q (w 0x142000c6ed000a 0x15433740058452 0x3dc14040018002 0x600086c0803b) (w 0x31a010c2410601 0x91c2204051848e 0xa9408e80d680c3 0x1e4c12d8101046e)) (q (w 0x7ac0a081510346 0x1d6120826b0046 0x31e114825305a5 0x117206bc1e904ad) (w 0xd6c12985190422 0x82c03480850dc2 0x129c0ba86e710f2 0x1a54000812109ba)))) (q (q (q (w 0x14603880508203 0x47e0ff822f00c5 0x1882097c2530159 0x12940e580c1034e) (w 0x431586e105b2 0x932060c39f06fe 0x50608e81f903d2 0x4ec02d82211049)) (q (w 0x12fc1ad80170876 0x144200bc11d0786 0x954005887d045e 0x42c12c415980b6) (w 0x56403b813b028e 0x1ba425f835b11c2 0x1b9c0b786e1002e 0x4044d0865d0d8e))) (q (q (w 0x15e41aa40178002 0x13542c582b902e2 0x13744408907124e 0x5a085c3b901a2) (w 0x91c03b40178242 0x15c272413b8276 0x16e4117823d00d2 0x56409d822104b2)) (q (w 0x1ba406084bf06b6 0x1b9c00b89a10202 0x15e0b786e6802f 0xd6c1e181590875) (w 0x47402b86e1097e 0x4840808001002e 0x8b40ad8280802f 0x216202bc24103d2))))) (q (q (q (q (w 0x17ea060c241029e 0x58c161410183d2 0x5c04582410532 0x53c17686908277) (w 0x5c120813b0cae 0x6c411a89108277 0x1ab2064c0c9033a 0x4ec120885900aa)) (q (w 0x1a20a3c017029e 0xbd412382490f2a 0x6b20acc2410536 0x23140ac81510f2a) (w 0x196c0f5865904ca 0x5c00081470cae 0xc1438d413b8276 0x150c0c0818b040a))) (q (q (w 0x82c063824b05b2 0x9040b1887910c2 0x51e0ba84a709ba 0x150c0c0818b0409) (w 0x31c12582d90d96 0x51c43c820b00d2 0x904123811d05ea 0x400b817509ba)) (q (w 0x92443c8068818f 0x137412080c7028f 0xa2063c001002e 0x150c16c8181035a) (w 0x8403481e304a6 0x91c08e82f510f2 0x400b84dd0482 0x51c09d80c703d6)))) (q (q (q (w 0x426e80170482 0x5c02b86908043 0x90406f40218042 0x5e0108017043e) (w 0x2ca010c1f90575 0xa612082a505a2 0x812059c01f002d 0x402063c04b1136)) (q (w 0x77c0a9856f0f82 0x42c25f84990416 0x18ac2ac816f0dc2 0x97209dc3f10dba) (w 0x7ac1338127824e 0x1974357813b0d8e 0x5c00089a10dce 0x32403940b38166))) (q (q (w 0x9b40f5814b055a 0xa6a09dc23d0193 0x8a413041478436 0x2cc00087950d22) (w 0x228a0a5c0b3000a 0x49417740118022 0x7a406b8299049a 0x4942f740d78452)) (q (w 0x92c1268297052a 0x77440f412583d2 0x51413f80dd063a 0x35c14c85410dea) (w 0x87c06bc22903d2 0x26640ba869102a3 0x54e05980170002 0x56605080a90621)))))) (q (q (q (q (q (w 0xa542f18139052d 0xfc4085416184e2 0x1a5c30f86570d42 0x5c114849902c2) (w 0x40a9814b0166 0x108a00bc0010f2a 0x42e2a38207068e 0xf82076c22901d9)) (q (w 0x7a4125414b8a8e 0x58609c82ee82a7 0x2cc0bdc1e903c5 0x16da00bc0170416) (w 0xfcc071408d811a 0x147c31382688167 0x54a0c0c86108ca 0x42c12441538a82))) (q (q (w 0x32409d8071058e 0x2e613880b880e3 0xa04078c0f105e9 0x584170410b8532) (w 0x137408140138026 0x40e00b85750002 0xcea09dc4e9098d 0x2d40778199077a)) (q (w 0x7141aa85d51306 0x79409d82fb05ce 0x2664057846302e2 0x154c2ba88670892) (w 0x5c42f83f307da 0x21a057c00109ba 0x11e099804706a2 0x7d2009c26b0025)))) (q (q (q (w 0x1a4402e81db02ea 0x134108801904fa 0x22c24680df02b6 0x137442f83e90d5e) (w 0x17608180170002 0x21e12285390211 0xd542ea80ef1105 0x224c4f340b585f6)) (q (w 0xcd400040ef82d6 0x1b9c081c0170aea 0x17408189cc8213 0x16dc08a80ae8267) (w 0x1e2c24c8533020a 0x1bf431e863307aa 0x5c00080a10152 0x42413881330206))) (q (q (w 0x6ac01740af80ba 0x23cc07185b704ca 0xfb41f98999020e 0x1a84319885f02ea) (w 0x2a442886fd0c7a 0x426e85530142 0xefc02e80170aea 0x40c0848133015e)) (q (w 0x2be02a805c805f 0x9c42e541038cba 0x40c017805d020b 0x2bc3ca8656820f) (w 0x1e9a084c001020e 0xfd40db840111e6 0x15d40b383e907de 0x129c32f80170aa6))))) (q (q (q (q (w 0x408380af0cae 0x40c084825306b6 0x40c24681b9005e 0x218c4e64103805e) (w 0x5d425381030cc6 0x137408380af0cae 0x49a057c05d0002 0x1b1c13380ef0a62)) (q (w 0xfd409d835504de 0x7940b8817907de 0x17422487b910be 0x1b742a9857509ba) (w 0xbc05b86950c56 0x3be05780170002 0xe5420081650879 0xcbc0e685150156))) (q (q (w 0x77c01282f105ee 0x99c42f86c707d2 0x12fc00b835b0aa6 0x1ba40a6825c804b) (w 0x144a055c6c70d32 0x10f420080ab0456 0x1a54077802506b6 0x5c2ba80af016e)) (q (w 0x174017800109ba 0x7444ad89808207 0x12fc0b28219034a 0x2dc34a80ef004a) (w 0x137400b8575015e 0x40c02e802f0002 0x5c00084dd1286 0x1ee143807a804b)))) (q (q (q (w 0x2ec20781df0ada 0x154c02e86c70156 0x1a5407784bf0772 0x1ba400b8001016e) (w 0x2bc01780250786 0x2ae1338598804b 0x2dc34a805d004a 0x2bc00b8001005e)) (q (w 0x1b82012c6e701de 0x1b9c012800102de 0x21e44798410804b 0x206c3518289094e) (w 0xf0c20080ff0d32 0xfa41f784450882 0x9c1dc885f01a2 0x44c04581050b6e))) (q (q (w 0x15d400084dd00ba 0xd6c012848d015e 0x2de00b8553005e 0x2d2068c16f0d35) (w 0x18d43d38883022e 0x239423488f30302 0x5d42538085116e 0x5cc1f783f501a2)) (q (w 0x44c2db85530aea 0x41400084dd10be 0x5c017805d004a 0x6e405780b70bea) (w 0x60178025091a 0x4ba00bc3b90079 0x9614781ad072a 0x1ca017c78d0d79))))))))) (q (q (q (q (q (q (q (w 0xa3c09c81450806 0x1762308000807b 0x21610381ff10fd 0x2057c4bd0001) (w 0x154400040b78582 0x3be0c1800081a3 0x207fc4bb0001 0x1164000410388ae)) (q (w 0x4262388000820f 0x208bc46f0001 0x138c000412788da 0x4ce1628000825f) (w 0x209cc4b90001 0x61c000413b82fe 0x5860c28000828b 0x20b3c17d0001))) (q (q (w 0x1384000416f88e6 0x17602e877e82e3 0x20b9c7f70001 0x236400041759042) (w 0x5f60ea800082f3 0x20bfc7890001 0x1eac00041818f52 0x6164ca80008307)) (q (w 0x20c3c38d0001 0xb24000419992fa 0x68e2218000833b 0x20c6c18d0001) (w 0x12c400041a5912a 0xe601c8000834f 0x20d6c3b30001 0xf4400041b1891e)))) (q (q (q (w 0xfe01f8000836f 0x2004c0090001 0x6fc00041238246 0x3e00780008373) (w 0x209fc13f0001 0x13c00040fb81f6 0x4460888000809f 0x2047c08f0001)) (q (w 0x4ac00041bf9322 0x70e0e480008257 0x20d0c1a10001 0xb7c21640018c6e) (w 0x72625582e8838b 0x7220e5c30d0cb5 0xa8415186f30bea 0x1bc107806c839b))) (q (q (w 0x24c34941cf807e 0x1bc14581ce8127 0x142c0d841cf807e 0xc6c01f825305ae) (w 0x74401c819c83a3 0x139c07e83e683a3 0x58415484f10136 0x240db8127033a)) (q (w 0xdbc2a783070612 0xfc0e8831b007e 0x26e2c38553060e 0x26c29985390039) (w 0x134c086409b8292 0x7ea04dc09b01fb 0x6720c6c18d029a 0x6de01f819d81b6))))) (q (q (q (q (w 0xb5c0c68087039d 0xc6c3568039036e 0xf6418380070292 0x67c04d83dd07b6) (w 0x21a04dc09b07d2 0xd5c0d082f3038e 0x12cc43f80b702ea 0xe401f82d7035a)) (q (w 0x89c0cb8250810f 0xb9c18580b50632 0x10140e283ea816b 0x1a4410f818d816a) (w 0x1ad44af8047035e 0x1ab43118039010e 0x7b426c81f30cb2 0x3e443387d50b62))) (q (q (w 0x210c2ba86bb07e2 0x20c20cbc09b0aa6 0x644021419f8286 0x67c34884ab037a) (w 0xa0c35a85cd05aa 0x4d4043835d0f4e 0x7b426c84df03de 0x188c1d883f110ce)) (q (w 0x154c35d86ad0d62 0x26c2ba80d906fe 0x10e0a480fd032e 0x69c0c1802d024d) (w 0x10c068803f0072 0x3440778008805b 0x161c116854e8013 0x4bc0b886c906de)))) (q (q (q (w 0x34401f857510ce 0xb4269831b0086 0x11402080b4805b 0x1f407180370376) (w 0x7b426c895f0da6 0x72c4bb80f903de 0x15d42d887bb122a 0x134c00480930aa6)) (q (w 0xc0c1d883f110be 0xb6021802d00aa 0x5fc04f80a70c15 0x134c004801e806f) (w 0x1abc373857510ce 0x62016c02d0013 0x10602f807301e6 0xaa2016c02d0521))) (q (q (w 0x5cc0bf823102fa 0x219a021c27101a2 0x134c1d883f108ee 0x1160b781170562) (w 0x112039c02d0d5d 0xc2407786e7007e 0x1ce03980d1005a 0xb6039802d003d)) (q (w 0x1a6400b840f00f5 0x13200bc39f0176 0x1abc016804d8116 0x1a409082b280e7) (w 0xa7a03dc20b007e 0xfc0348121027e 0x75a03dc07b0a66 0x1f6039802d04f2)))))) (q (q (q (q (q (w 0x3c043c25510fd 0x1234015835b0352 0x24e016807d04a6 0x1aba043c05b010d) (w 0x2c0ce40938126 0xcc21f860902b6 0xe4045803f078a 0x4c4072409b891a)) (q (w 0x1b601c803f00da 0x36c282850b022d 0x1b40ad80df0dea 0xe4246809b05b2) (w 0x1cc016807d007e 0x25a036c6af0126 0x1ec1ad81a3001e 0xfc03480390242))) (q (q (w 0x5c0a686e880d3 0x34413a865d04ba 0xfc0c386e70612 0x10c36380ef0612) (w 0xfc184816f005a 0x5e03680d101de 0x56c062805f0031 0x1234045818701f6)) (q (w 0xfc08b800b0256 0x62413e404381a2 0xd6c007815b01be 0x8fc0eb400f891a) (w 0x972021c0390086 0x10c02a827b02fe 0x1a4016806d002e 0x16c21f4017805a)))) (q (q (q (w 0x133c0af402d82ae 0x18ec09981270a66 0x139c2c984011282 0x274c27881ad0672) (w 0x134c129803f0d7a 0xfc2ba886701ce 0x1aec1298553051e 0x257c35a4043802e)) (q (w 0x15d443386590d22 0x10c00b86390d76 0x78443f40438d5e 0x2dc099815f01ea) (w 0x6c4084853301b6 0x3e007807904a6 0x3c2f8812f10fd 0x10c00b80790466))) (q (q (w 0x16540fe8136801f 0x2b416684e705d6 0x175c0c5803f00de 0x28c05880e10072) (w 0x12ac025807f0316 0x196434886b50aea 0x8cc2a9828f0c46 0x12e31c86bb057e)) (q (w 0x31c04085d7026d 0x12a036c5531362 0x1abc0218017001e 0x3c147817a801f) (w 0xba007c6af002e 0xa3c01f803901ce 0x3c00b85750d76 0xbe0078017054e))))) (q (q (q (q (w 0xa3c0f182ad0295 0x3c0a1802f04da 0x9f2007c6af002e 0x25b414987c101e2) (w 0x99401e817f02b2 0x3c004802f851e 0x33c0744009802e 0x5400585010082)) (q (w 0x6ac245818308be 0x5d40b280bd0276 0xa3c01f835b004a 0x3ec129802f0456) (w 0x5ac036402581a2 0x1f9c15881fd02de 0x2b416684e70392 0xe403f818b00de))) (q (q (w 0x8ac068828f007e 0x1b8425585750aa6 0x240558695004a 0x1b9c32e862b0772) (w 0x1540078017005e 0x6240804009801e 0x22d40bf829302b2 0x7c0688265007a)) (q (w 0x5c00780ab0012 0x252a004c00900d2 0x84c0cd400f82f2 0x152c0818314802f) (w 0x80419e40258a86 0x19c4c383450812 0x1af40ca80030176 0x1ab431186590d22)))) (q (q (q (w 0x74012402f8012 0x14cc0ba40258a96 0x161c00e40398a86 0x684364401d845a) (w 0x744f7813b05fe 0x150c012403d8d76 0x9605780450a7a 0x8742ab87c10509)) (q (w 0x41c0b48239063a 0x3dc2c38313015e 0x74c3e0827c807f 0xd418785e300a6) (w 0x1c18980af007e 0x584187403581ee 0x1e003803502ce 0x25fc0d985570639))) (q (q (w 0x21fc01285850a72 0xc72012c009015e 0x85c10e80450a72 0x21fc01281030b0a) (w 0x4400381a1015e 0x9640f80ca8023 0x25fc266831d050a 0x21b409140358b0a)) (q (w 0xa042a185330ae6 0x8ec07a803510fe 0x59c00380af0c76 0x1a42008c01102c2) (w 0x1ac4311865900b2 0x4401ac0090d5a 0x4cc0844011807a 0xbfc2f880f50c76))))))) (q (q (q (q (q (q (w 0x8cc0d0887f101e 0x9418e403f80f2 0x16144bf85f102be 0x1452012c23305fe) (w 0x57c0ae881f0132 0x3ac09783570072 0x1e402e803f004a 0xaba008c0110026)) (q (w 0xfe05081070152 0x3bc0b9854b0089 0x112020c0d1015e 0x16201fc0d1007e) (w 0x51409d81850bc2 0x16dc01f80a10012 0xfc41d887d50272 0x35c0f6885e8087))) (q (q (w 0xfc0b581bd0422 0x2425083f10272 0x10c32d8657032a 0x32020c0090082) (w 0x128415e81ed133e 0x26ac0c286610bc2 0x2840bf816b028a 0xfc40208265116a)) (q (w 0x3600483b101a2 0x7a4020c28d0215 0x42021c0d70452 0xbd2006c03d001a) (w 0x1e41278293025a 0x9b407681430f1a 0x50c41886908023 0x128415b885e807b)))) (q (q (q (w 0x54c02140458012 0x114021c0ed0452 0x1ccc0ca800309ce 0xf600483f1007a) (w 0x3341e382cb1221 0x8a40a3404b8ae2 0x2413680230192 0x12c31186bd017e)) (q (w 0xec40a180d9007a 0x3402a800d0d76 0x4bc003887e801b 0x34348806b02e2) (w 0x42c01c887e800f 0xd403c8233004a 0x22c02e848d0d76 0x1e0068007036a))) (q (q (w 0x2292012c0b7066d 0x42c2c385850072 0x1234082808b045a 0x22d40508184806b) (w 0x69402f403981a2 0x110409484170032 0x146400582f50446 0xc27381a30a22)) (q (w 0xd6c24681390b6e 0x44c01a80090116 0x20aa003c00d000e 0x123409c82e30016) (w 0x15d41e4802b06b6 0x4e402886668033 0x9041e4802b06b6 0x22c1e48241005a))))) (q (q (q (q (w 0x1e00680070032 0x9fc140881f01b9 0xa2006c22d03d2 0x1fa00cc07504d6) (w 0x1ab435a8659032a 0x2400384330d22 0xae4af885e8053 0x13640f980470319)) (q (w 0x3fc10f80f903da 0x4540d784d30052 0x1964086857507e2 0x1ac431186ad0d6a) (w 0x156c35d83b1000e 0x4c34840298012 0x19641f8885f12be 0xa435d80070d6a))) (q (q (w 0x1a440ca80448027 0xfc40088733033e 0x4600986bb0012 0x9e401781f90249) (w 0x1c0c008822902a2 0x1040924013800e 0x7ac0f480d70466 0x4e00880130452)) (q (w 0xa6114827707a5 0xa434881630085 0x4400981430d5a 0x8c11480708053) (w 0x4c014800904da 0x13434840118022 0x87c30040138022 0x34c0aa40238062)))) (q (q (q (w 0x15c4246823304c6 0x1fc0c581950d5a 0x1c35a86bd0cb2 0x2400984a10022) (w 0xb60e6865e8053 0x123404583cf0889 0x7641a5802b07d2 0x1ad416786590022)) (q (w 0x1c014837f0026 0xfa402240298012 0x53c1e28033087e 0x243568195091a) (w 0x1fa429589848057 0x1ab40ca802b0d7a 0x35400480070d6a 0x1240e0402b891a))) (q (q (w 0x240ca8319042a 0x4c008802a805f 0x90401040138052 0x9040a04021810a) (w 0xb9412f891a8053 0xa435e82cf0176 0x44404280190d5a 0x196424f80ff043e)) (q (w 0x1c35a86910036 0x4400982410aaa 0x21c03240198012 0x90408e811f0042) (w 0xf3c04a401b8116 0xb3c0ec834b0d76 0x904045801b0d7a 0x1c35a80110026)))))) (q (q (q (q (q (w 0x6600c80090cb2 0xb6a00dc1b50045 0x8600489850a52 0x58c01082dd0d79) (w 0x90400d8691032a 0x2435680070d6a 0x30400880190026 0x4600880130032)) (q (w 0x240a009c2550881 0x1c138878b0142 0x2ca00cc01101a2 0x13a408a804507da) (w 0x18d437984330006 0x1c00c869b032a 0x4400380a50012 0x1c0df869a8033))) (q (q (w 0x64365401b8022 0xaa40474019800e 0x90c054854b13de 0x344050817f030a) (w 0x15d400880b90022 0x29c00081808043 0x3bc068800701fe 0x441398037013e)) (q (w 0x1fc33440218042 0x64251804507e2 0x2401085b7032a 0x2a4000800e8033) (w 0x62000c0d10142 0x4a007c01100aa 0x6240c388a50a1e 0x9f42a185870b0a)))) (q (q (q (w 0x8b406f815b0216 0x1a842d386a30066 0x1c082848d0cae 0x3c04580110e66) (w 0x4402a80090036 0x18d402c86628027 0x166c08d40198012 0x185c01783450f2e)) (q (w 0x3e4173801900fe 0x1234022802707de 0xb425085750022 0xc2748195000e) (w 0x4c00785b70012 0x4e02a8010801f 0x5fc006400f801e 0x3c11480110172))) (q (q (w 0x6602b8010801b 0xa02006c00f001a 0x8a411681e901ba 0xc273800f0022) (w 0x3c00c8009001a 0x36114808c8007 0x42001c0030e65 0xe001800f000a)) (q (w 0x1984302895f10cd 0x22d40bf814513de 0x34400380390142 0x15d4008800304ca) (w 0x91400640058026 0x160088003000a 0x1400181130021 0x2002c6af0007))))) (q (q (q (q (w 0x197407783f10772 0x7c00186e7000a 0x60c12e40018006 0x7443e812f000f) (w 0x1407f80d10372 0x161c0e1400d8006 0xdec3c383630dd2 0x5d40cc82b1002a)) (q (w 0x974083813b02de 0x1b1c1dc80d10272 0x18ac32e800500b2 0x1b74373800d0d2a) (w 0x30a007c0090006 0xb3c23f852f0122 0x4dc2fe80830ba2 0x1f8c08787db002e))) (q (q (w 0x1b8403f8193031e 0x15d41dc855b001e 0x197400080590942 0x1b9c00686950c56) (w 0x600180090dba 0x864110816500c1 0x14077803e801b 0x1b9c001801f01fe)) (q (w 0x484006400f8006 0x5dc0b28076801b 0x5c443e823d02ae 0x3428d81110a32) (w 0xc000812106b6 0x340d0829c801b 0xc003400d8006 0x140c0b2816c800f)))) (q (q (q (w 0x404e8121047a 0x1b1c2d386e88023 0x81c00882ab00c6 0x4f4003812f10fa) (w 0x6e4077800d0dc2 0x197407f800501a2 0x400781210dce 0x3a2003c0030012)) (q (w 0x954012400d82ae 0x894044800d10fa 0x13c288822f047a 0xc1ad81390242) (w 0x110411e8164801b 0x21f410381570556 0x34005812f02e2 0xc000812106b6))) (q (q (w 0x8bc0ff82aa8017 0xc02d8118801b 0x26fc3b2887c8023 0x110403b836106b2) (w 0xad40b2800d0022 0x2c370803b027a 0x1a5402c86c703d6 0x197431586dd000e)) (q (w 0x400781210dce 0x1402a80090006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h22 h28 h30 h56 h58 h60 h62 h64 h74 h93 h95 h106 h120 h126 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u62 (R u30 (R u22 Z1515 22) 30) 62)
  have u26 := (R u62 (R u30 (R u22 Z1518 22) 30) 62)
  have u14 := (R u62 (R u30 (R u22 Z1520 22) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1149 7),Z2382,Z3754⟩,⟨(R u7 Z342 7),(R (R (R u93 Z1496 93) u94 94) u95 95),Z2613,(R Z3968 u14 14)⟩,⟨(R u74 Z679 74),(R u37 (R Z1888 u5 5) 37),(R u120 Z2887 120),Z4087⟩,⟨Z904,Z2185,(R u121 Z3143 121),Z904⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u120 Z1227 120),Z2429,Z3900⟩,⟨(R u74 Z472 74),(R u37 (R u1 Z1666 1) 37),(R u60 Z2656 60),(R Z3990 u106 106)⟩,⟨(R u71 Z733 71),(R u37 Z1913 37),(R u57 Z2922 57),Z4109⟩,⟨Z947,Z2227,(R Z3259 u95 95),Z947⟩⟩,⟨⟨Z155,(R u74 Z1330 74),Z2485,Z3923⟩,⟨Z515,Z1750,(R u37 Z2703 37),(R Z4028 u26 26)⟩,⟨Z794,(R u37 (R u7 Z1974 7) 37),(R u121 Z2938 121),(R Z4134 u106 106)⟩,⟨(R (R Z995 u28 28) u148 148),(R u60 Z2243 60),Z3351,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1392 u95 95),Z2541,Z3947⟩,⟨(R (R Z571 u28 28) u140 140),Z1819,(R u120 Z2780 120),(R Z4067 u32 32)⟩,⟨(R u65 Z847 65),(R u120 Z2057 120),(R u57 Z3013 57),(R u65 Z847 65)⟩,⟨(R u93 Z1067 93),(R u101 Z2316 101),Z3613,(R u93 Z1067 93)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1165 71),Z2389,Z3821⟩,⟨(R u71 Z363 71),Z1572,(R Z2619 u179 179),(R Z3973 u14 14)⟩,⟨(R u74 Z691 74),(R u101 Z1892 101),(R u120 Z2898 120),Z4091⟩,⟨(R Z911 u86 86),(R Z2194 u171 171),(R u62 (R u30 Z3178 30) 62),(R Z911 u86 86)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u57 Z1251 57),Z2437,Z3906⟩,⟨(R u74 Z483 74),(R u101 (R u65 Z1692 65) 101),Z2663,Z3994⟩,⟨(R u71 Z746 71),(R u101 Z1934 101),(R u57 Z2926 57),Z4116⟩,⟨Z956,(R u60 Z2231 60),(R u120 Z3298 120),Z956⟩⟩,⟨⟨Z160,Z1353,(R u57 Z2490 57),Z3927⟩,⟨Z525,(R Z1760 u106 106),(R u101 Z2729 101),Z4037⟩,⟨Z800,(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121),Z4141⟩,⟨Z1000,Z2267,Z3385,Z1000⟩⟩,⟨⟨(R u71 Z319 71),Z1423,(R (R Z2566 u58 58) u178 178),(R Z3951 u106 106)⟩,⟨(R u74 Z588 74),(R Z1842 u164 164),Z2817,(R Z4071 u32 32)⟩,⟨Z859,(R u57 Z2074 57),(R u121 Z3037 121),Z859⟩,⟨(R u30 (R u22 Z1087 22) 30),Z2329,Z3644,(R u30 (R u22 Z1087 22) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2404,Z3854⟩,⟨(R u1 Z401 1),Z1652,Z2644,(R Z3981 u26 26)⟩,⟨(R u7 Z713 7),(R u101 Z1899 101),(R u120 Z2906 120),Z4101⟩,⟨Z922,Z2219,Z3231,Z922⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1271 121),(R (R Z2460 u64 64) u176 176),Z3913⟩,⟨Z493,Z1712,Z2677,(R Z4020 u26 26)⟩,⟨Z765,(R u101 Z1938 101),(R u121 Z2930 121),Z4120⟩,⟨Z966,(R u60 Z2235 60),Z3318,Z966⟩⟩,⟨⟨Z182,(R (R Z1363 u28 28) u155 155),(R u57 Z2503 57),Z3937⟩,⟨Z535,Z1787,Z2748,(R Z4041 u106 106)⟩,⟨Z804,Z2029,(R u121 Z2981 121),Z4148⟩,⟨Z1018,(R (R Z2275 u106 106) u124 124),Z3424,Z1018⟩⟩,⟨⟨(R u71 Z330 71),Z1431,Z2590,Z3955⟩,⟨(R u93 Z628 93),Z1865,(R u120 Z2833 120),(R Z4078 u32 32)⟩,⟨(R u22 Z871 22),(R u121 Z2106 121),(R u121 Z3041 121),(R u22 Z871 22)⟩,⟨(R u22 Z1095 22),(R u62 Z2341 62),Z3663,(R u22 Z1095 22)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1215 120),Z2414,Z3896⟩,⟨(R u65 Z424 65),(R (R Z1656 u94 94) u95 95),(R u60 Z2649 60),Z3986⟩,⟨(R u7 Z722 7),(R u37 Z1907 37),(R u120 Z2910 120),(R Z4105 u106 106)⟩,⟨Z935,Z2223,(R (R Z3235 u64 64) u191 191),Z935⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 (R u93 Z1279 93) 121),Z2470,Z3919⟩,⟨Z499,Z1732,(R u120 Z2685 120),(R Z4024 u26 26)⟩,⟨Z787,Z1958,(R u121 Z2934 121),Z4130⟩,⟨Z980,(R u60 Z2239 60),Z3323,Z980⟩⟩,⟨⟨Z187,(R Z1388 u95 95),(R u121 Z2523 121),(R Z3942 u26 26)⟩,⟨Z546,Z1813,(R u62 (R u22 Z2762 22) 62),Z4045⟩,⟨(R Z833 u145 145),(R u120 Z2051 120),(R u60 (R u57 Z3003 57) 60),Z4161⟩,⟨Z1022,(R u101 Z2307 101),Z3505,Z1022⟩⟩,⟨⟨(R u7 Z338 7),(R Z1444 u124 124),Z2594,(R Z3963 u14 14)⟩,⟨(R u93 Z637 93),Z1870,(R u120 Z2841 120),Z4083⟩,⟨(R u22 Z883 22),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u62 (R u57 Z3111 57) 62),(R u22 Z883 22)⟩,⟨(R u7 Z1137 7),Z2359,Z3689,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1151 u151 151),Z2383,Z3756⟩,⟨(R u7 Z343 7),(R (R (R u93 Z1497 93) u94 94) u95 95),(R Z2615 u179 179),(R Z3970 u14 14)⟩,⟨Z680,(R u101 Z1889 101),(R u120 Z2888 120),Z4088⟩,⟨Z905,Z2188,(R u121 (R u93 Z3144 93) 121),Z905⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1228 120),Z2430,(R Z3903 u26 26)⟩,⟨(R u74 Z477 74),(R u37 (R u1 Z1672 1) 37),Z2657,Z3991⟩,⟨(R u71 Z736 71),(R Z1931 u166 166),(R u57 Z2923 57),Z4113⟩,⟨Z948,Z2228,(R Z3260 u95 95),Z948⟩⟩,⟨⟨Z157,(R Z1336 u94 94),Z2486,Z3924⟩,⟨Z519,Z1751,(R u37 Z2712 37),(R Z4029 u26 26)⟩,⟨Z796,(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121),(R Z4135 u106 106)⟩,⟨(R (R Z996 u28 28) u148 148),Z2254,Z3352,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1393 u95 95),(R (R Z2562 u58 58) u178 178),Z3948⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1822,(R u120 Z2791 120),(R Z4068 u32 32)⟩,⟨(R u65 Z849 65),Z2064,(R u57 Z3014 57),(R u65 Z849 65)⟩,⟨(R (R Z1072 u69 69) u86 86),(R u101 Z2317 101),Z3632,(R (R Z1072 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1167 71),Z2392,Z3823⟩,⟨(R u71 Z367 71),(R (R Z1577 u29 29) u32 32),Z2641,(R Z3974 u14 14)⟩,⟨(R Z702 u94 94),(R u101 Z1895 101),(R u120 Z2902 120),Z4092⟩,⟨Z917,(R Z2195 u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z917⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u121 Z1265 121),Z2444,(R Z3909 u32 32)⟩,⟨(R (R u74 Z488 74) u106 106),(R u101 (R u65 Z1698 65) 101),(R u60 Z2667 60),Z3998⟩,⟨(R u71 Z749 71),(R u101 Z1935 101),(R u57 Z2927 57),Z4117⟩,⟨Z958,Z2232,(R u120 Z3299 120),Z958⟩⟩,⟨⟨Z161,Z1355,(R u57 Z2493 57),Z3928⟩,⟨Z526,(R Z1763 u106 106),(R u101 Z2734 101),Z4038⟩,⟨Z801,Z2011,(R u121 Z2943 121),Z4142⟩,⟨Z1008,(R (R Z2270 u106 106) u124 124),Z3386,Z1008⟩⟩,⟨⟨(R u71 Z322 71),Z1425,(R (R Z2567 u58 58) u178 178),Z3952⟩,⟨Z597,(R Z1843 u164 164),Z2824,(R Z4072 u32 32)⟩,⟨Z864,(R u57 Z2076 57),(R u121 Z3038 121),Z864⟩,⟨(R u30 (R u22 Z1090 22) 30),Z2330,Z3645,(R u30 (R u22 Z1090 22) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u22 Z1183 22),Z2409,Z3866⟩,⟨(R (R Z410 u10 10) u137 137),(R (R Z1653 u94 94) u95 95),Z2645,Z3982⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),(R u120 Z2907 120),Z4102⟩,⟨Z924,Z2220,(R (R Z3232 u64 64) u191 191),Z924⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 (R u93 Z1274 93) 121),(R (R Z2461 u64 64) u176 176),Z3914⟩,⟨Z494,Z1726,(R u120 Z2679 120),(R Z4021 u26 26)⟩,⟨Z776,(R u101 Z1939 101),(R u121 Z2931 121),Z4121⟩,⟨Z969,Z2236,Z3319,Z969⟩⟩,⟨⟨Z183,(R (R Z1364 u28 28) u155 155),Z2511,Z3938⟩,⟨Z538,Z1788,Z2753,Z4042⟩,⟨Z806,(R Z2034 u56 56),(R u60 (R u57 Z3000 57) 60),Z4152⟩,⟨Z1019,(R u37 Z2278 37),Z3427,Z1019⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1432,Z2591,Z3959⟩,⟨Z629,Z1867,(R u120 Z2834 120),Z4079⟩,⟨(R u22 Z876 22),(R u121 Z2109 121),Z3105,(R u22 Z876 22)⟩,⟨(R u30 (R u22 Z1096 22) 30),(R u62 Z2343 62),Z3665,(R u30 (R u22 Z1096 22) 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1217 120),Z2415,(R Z3897 u14 14)⟩,⟨(R u65 Z430 65),(R Z1657 u95 95),Z2650,Z3987⟩,⟨(R u7 Z723 7),(R u37 Z1908 37),(R u120 Z2911 120),Z4106⟩,⟨Z940,Z2224,(R (R Z3236 u64 64) u191 191),Z940⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 (R u93 Z1280 93) 121),Z2482,Z3920⟩,⟨Z503,Z1734,(R u120 Z2686 120),(R (R Z4025 u26 26) u106 106)⟩,⟨Z788,(R u37 (R u7 Z1962 7) 37),(R u121 Z2935 121),Z4131⟩,⟨(R (R Z991 u28 28) u148 148),(R u60 Z2240 60),Z3324,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨Z188,(R Z1389 u95 95),(R u121 Z2525 121),Z3943⟩,⟨Z551,Z1814,(R u62 Z2770 62),Z4049⟩,⟨(R u65 Z840 65),(R u120 Z2054 120),(R u57 Z3010 57),(R u65 Z840 65)⟩,⟨Z1023,(R u101 Z2310 101),Z3506,Z1023⟩⟩,⟨⟨(R u7 Z339 7),(R Z1445 u124 124),Z2600,(R (R Z3965 u14 14) u32 32)⟩,⟨(R u93 Z641 93),(R u37 Z1873 37),Z2843,Z4084⟩,⟨Z892,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z3116 57),Z892⟩,⟨(R u7 Z1139 7),Z2370,Z3696,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u71 Z1158 71),Z2385,Z3767⟩,⟨(R u7 Z344 7),(R (R u93 Z1498 93) u94 94),(R Z2616 u179 179),(R (R Z3971 u14 14) u106 106)⟩,⟨(R u74 Z683 74),(R u101 Z1890 101),(R u120 Z2889 120),Z4089⟩,⟨Z906,(R Z2191 u171 171),(R u121 (R u93 Z3149 93) 121),Z906⟩⟩,⟨⟨(R u65 Z65 65),(R Z1229 u86 86),Z2432,(R Z3904 u26 26)⟩,⟨(R u74 Z478 74),(R u37 (R u1 Z1677 1) 37),(R u60 Z2661 60),Z3992⟩,⟨(R u71 Z740 71),(R u101 Z1932 101),(R u57 Z2924 57),(R Z4114 u106 106)⟩,⟨Z950,(R u60 Z2229 60),(R Z3261 u95 95),Z950⟩⟩,⟨⟨Z158,Z1341,Z2487,Z3925⟩,⟨Z522,Z1754,(R u37 Z2716 37),(R Z4033 u26 26)⟩,⟨Z798,(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121),(R Z4139 u106 106)⟩,⟨Z997,Z2256,Z3382,Z997⟩⟩,⟨⟨(R u7 Z316 7),Z1421,(R (R Z2563 u58 58) u178 178),Z3949⟩,⟨(R u74 Z575 74),Z1825,(R (R Z2804 u86 86) u126 126),(R Z4069 u32 32)⟩,⟨(R u65 Z851 65),(R u57 Z2067 57),(R u57 Z3015 57),(R u65 Z851 65)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R u101 Z2322 101),Z3635,(R u30 (R u22 Z1081 22) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1171 71),Z2394,Z3824⟩,⟨(R u71 Z368 71),Z1649,Z2642,(R Z3975 u14 14)⟩,⟨Z705,(R u101 Z1896 101),(R u120 Z2903 120),Z4093⟩,⟨Z919,Z2217,Z3211,Z919⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u93 Z1268 93) 121),(R (R Z2456 u64 64) u176 176),(R Z3910 u32 32)⟩,⟨(R (R u74 Z490 74) u106 106),(R u101 (R u65 Z1703 65) 101),(R u120 Z2674 120),(R Z4017 u26 26)⟩,⟨(R Z754 u95 95),(R u101 Z1936 101),(R u57 Z2928 57),Z4118⟩,⟨Z961,(R u60 Z2233 60),Z3300,Z961⟩⟩,⟨⟨Z162,Z1358,(R u57 Z2497 57),Z3929⟩,⟨Z529,Z1765,(R u101 Z2736 101),Z4039⟩,⟨Z802,Z2022,(R u121 Z2944 121),Z4146⟩,⟨Z1013,(R (R Z2272 u106 106) u124 124),Z3388,Z1013⟩⟩,⟨⟨(R u71 Z327 71),Z1426,Z2588,Z3953⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R Z1844 u164 164),(R Z2829 u56 56),(R Z4073 u32 32)⟩,⟨(R u22 Z865 22),(R u57 Z2080 57),(R u121 Z3039 121),(R u22 Z865 22)⟩,⟨(R u30 (R u22 Z1091 22) 30),(R u62 Z2332 62),Z3651,(R u30 (R u22 Z1091 22) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u22 Z1194 22),Z2411,Z3868⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R Z1654 u94 94) u95 95),Z2646,(R Z3984 u32 32)⟩,⟨(R u7 Z716 7),(R u101 (R Z1904 u69 69) 101),(R u120 Z2908 120),Z4103⟩,⟨Z926,Z2221,(R (R Z3233 u64 64) u191 191),Z926⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1276 121),Z2462,Z3915⟩,⟨Z496,Z1727,(R u120 Z2680 120),(R Z4022 u26 26)⟩,⟨(R (R Z779 u14 14) u32 32),(R u101 Z1941 101),(R u121 Z2932 121),Z4122⟩,⟨Z970,(R u60 Z2237 60),Z3321,Z970⟩⟩,⟨⟨Z185,(R (R Z1365 u28 28) u155 155),(R u121 Z2516 121),(R Z3939 u14 14)⟩,⟨Z540,Z1791,(R u62 Z2758 62),Z4043⟩,⟨Z811,Z2048,(R u60 (R u57 Z3001 57) 60),Z4153⟩,⟨Z1020,(R Z2299 u173 173),Z3446,Z1020⟩⟩,⟨⟨Z334,Z1434,Z2592,(R Z3960 u14 14)⟩,⟨(R u93 Z631 93),Z1868,(R u120 Z2837 120),Z4080⟩,⟨(R u22 Z877 22),Z2122,(R u62 (R u57 Z3106 57) 62),(R u22 Z877 22)⟩,⟨(R (R u22 Z1099 22) u150 150),(R u62 Z2346 62),Z3666,(R (R u22 Z1099 22) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1225,Z2418,(R Z3898 u14 14)⟩,⟨(R u74 Z467 74),(R Z1658 u94 94),Z2651,Z3988⟩,⟨(R u7 Z725 7),(R u37 Z1910 37),(R u57 Z2919 57),Z4107⟩,⟨Z944,Z2225,Z3251,Z944⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u74 Z1317 74),Z2483,(R Z3921 u106 106)⟩,⟨Z509,Z1735,Z2689,(R Z4026 u26 26)⟩,⟨Z790,(R u37 (R u7 Z1971 7) 37),(R u121 Z2936 121),(R Z4132 u106 106)⟩,⟨(R (R Z992 u28 28) u148 148),Z2241,Z3327,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z247,(R Z1390 u95 95),(R u121 Z2529 121),(R Z3945 u32 32)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1817,(R u62 (R u22 Z2771 22) 62),(R Z4065 u32 32)⟩,⟨(R u65 Z843 65),Z2055,(R u57 Z3011 57),(R u65 Z843 65)⟩,⟨(R u93 Z1060 93),(R u101 Z2311 101),Z3608,(R u93 Z1060 93)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R u93 Z1494 93) u94 94) u95 95),Z2606,(R Z3966 u14 14)⟩,⟨(R u93 Z644 93),(R u37 Z1879 37),Z2850,(R Z4085 u106 106)⟩,⟨Z894,(R (R (R Z2143 u10 10) u58 58) u170 170),(R u57 Z3117 57),Z894⟩,⟨(R u7 Z1146 7),(R (R Z2376 u106 106) u126 126),Z3746,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1161 71),Z2388,Z3820⟩,⟨(R Z360 u136 136),Z1571,(R Z2618 u179 179),(R Z3972 u14 14)⟩,⟨(R u74 Z685 74),(R u101 Z1891 101),(R u120 Z2892 120),Z4090⟩,⟨Z910,(R Z2193 u171 171),(R u121 (R u93 Z3150 93) 121),Z910⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u57 Z1250 57),Z2435,Z3905⟩,⟨(R u74 Z480 74),(R u37 (R u1 Z1678 1) 37),(R u60 Z2662 60),Z3993⟩,⟨(R u71 Z742 71),(R u101 Z1933 101),(R u57 Z2925 57),(R Z4115 u106 106)⟩,⟨Z952,Z2230,(R Z3262 u95 95),Z952⟩⟩,⟨⟨Z159,Z1352,Z2488,Z3926⟩,⟨Z523,(R Z1759 u106 106),(R Z2722 u181 181),(R Z4035 u32 32)⟩,⟨Z799,(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121),Z4140⟩,⟨Z999,Z2258,Z3384,Z999⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1422,(R (R Z2565 u58 58) u178 178),Z3950⟩,⟨Z577,(R Z1839 u164 164),Z2806,(R (R Z4070 u32 32) u106 106)⟩,⟨(R u65 Z856 65),(R u57 Z2070 57),(R u121 Z3036 121),(R u65 Z856 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),Z2325,Z3641,(R u30 (R u22 Z1085 22) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1174 71),Z2401,Z3825⟩,⟨Z387,Z1650,Z2643,(R Z3979 u14 14)⟩,⟨(R u7 Z710 7),(R u101 Z1898 101),(R u120 Z2904 120),Z4094⟩,⟨Z921,Z2218,Z3226,Z921⟩⟩,⟨⟨Z88,(R u121 Z1270 121),(R (R Z2458 u64 64) u176 176),Z3912⟩,⟨(R (R u74 Z491 74) u106 106),(R u101 (R u65 Z1704 65) 101),Z2676,(R (R Z4019 u26 26) u32 32)⟩,⟨Z758,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4119⟩,⟨Z964,Z2234,(R u120 Z3310 120),Z964⟩⟩,⟨⟨Z163,(R (R Z1362 u28 28) u155 155),(R u57 Z2499 57),Z3930⟩,⟨Z532,Z1773,(R u101 Z2742 101),Z4040⟩,⟨Z803,Z2026,(R u121 Z2945 121),Z4147⟩,⟨Z1017,(R (R Z2273 u106 106) u124 124),Z3390,Z1017⟩⟩,⟨⟨(R u71 Z328 71),Z1428,Z2589,Z3954⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1845,(R Z2830 u56 56),(R Z4074 u32 32)⟩,⟨Z868,(R u121 Z2102 121),(R u121 Z3040 121),Z868⟩,⟨(R u30 (R u22 Z1094 22) 30),(R u62 Z2335 62),Z3661,(R u30 (R u22 Z1094 22) 30)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1213,Z2412,Z3895⟩,⟨(R u74 (R u65 Z418 65) 74),(R (R Z1655 u94 94) u95 95),Z2647,Z3985⟩,⟨(R u7 Z720 7),Z1905,(R u120 Z2909 120),Z4104⟩,⟨Z928,Z2222,(R (R Z3234 u64 64) u191 191),Z928⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1277 121),Z2465,Z3916⟩,⟨Z497,Z1729,Z2683,(R Z4023 u26 26)⟩,⟨(R (R Z782 u14 14) u32 32),Z1957,(R u121 Z2933 121),Z4123⟩,⟨Z973,Z2238,Z3322,Z973⟩⟩,⟨⟨Z186,(R (R Z1366 u28 28) u155 155),(R u121 Z2519 121),Z3940⟩,⟨Z541,Z1799,(R u22 Z2760 22),Z4044⟩,⟨(R u1 Z814 1),(R u120 Z2049 120),(R u60 (R u57 Z3002 57) 60),Z4157⟩,⟨Z1021,(R u101 Z2304 101),Z3469,Z1021⟩⟩,⟨⟨(R u7 Z336 7),Z1437,Z2593,(R (R Z3962 u14 14) u26 26)⟩,⟨(R u93 Z635 93),Z1869,(R u120 Z2839 120),Z4082⟩,⟨Z880,(R (R Z2138 u58 58) u170 170),(R u62 (R u57 Z3110 57) 62),Z880⟩,⟨Z1129,(R Z2351 u14 14),Z3670,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1226 120),Z2420,Z3899⟩,⟨(R u74 Z469 74),Z1659,(R u60 Z2655 60),Z3989⟩,⟨(R Z728 u143 143),(R u37 Z1911 37),(R u57 Z2920 57),Z4108⟩,⟨Z945,(R u60 Z2226 60),Z3258,Z945⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u74 Z1328 74),Z2484,(R Z3922 u106 106)⟩,⟨Z512,Z1737,(R u120 Z2692 120),(R Z4027 u26 26)⟩,⟨Z791,(R u37 (R u7 Z1973 7) 37),(R u121 Z2937 121),(R Z4133 u106 106)⟩,⟨(R (R Z994 u28 28) u148 148),(R u60 Z2242 60),Z3328,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z1391,(R u121 Z2532 121),Z3946⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1818,(R u62 (R u22 Z2773 22) 62),(R Z4066 u32 32)⟩,⟨(R u65 Z845 65),(R u120 Z2056 120),(R u57 Z3012 57),(R u65 Z845 65)⟩,⟨(R u93 Z1064 93),(R u101 Z2313 101),Z3610,(R u93 Z1064 93)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R u93 Z1495 93) u94 94) u95 95),Z2610,(R Z3967 u14 14)⟩,⟨(R Z647 u69 69),(R u37 Z1880 37),Z2858,(R Z4086 u106 106)⟩,⟨Z899,Z2170,(R u121 Z3142 121),Z899⟩,⟨(R u7 Z1148 7),(R (R Z2380 u106 106) u126 126),Z3752,(R u7 Z1148 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
