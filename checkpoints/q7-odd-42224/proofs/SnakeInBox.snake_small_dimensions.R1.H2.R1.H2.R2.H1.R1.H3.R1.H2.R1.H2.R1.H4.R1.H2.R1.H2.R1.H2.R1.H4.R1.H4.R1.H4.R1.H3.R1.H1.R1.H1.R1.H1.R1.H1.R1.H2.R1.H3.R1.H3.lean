import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2460968 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10470015004) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879637129) (lf 1958095) (lf 8523833435)) (node (node (lf 927837191354318982) (lf 109964048269376) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672337) (lf 51133398294557) (lf 3211559)) (node (node (lf 83573018345606) (lf 15301640278) (lf 83573018345606) (lf 83573018345606)) (lf 106115557073053) (lf 106993846205060452603936802) (lf 3342687)) (node (lf 53330676293663) (lf 125907571875973) (lf 139104127639725) (lf 12080701492))) (node (node (node (lf 10000375941) (lf 11543756844) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 8265082710607389065360) (lf 140754468700348)) (node (node (lf 14027202705) (lf 704579) (lf 14027202705) (lf 14027202705)) (lf 3959857203) (lf 139103322218709) (lf 3408183)) (node (node (lf 972865490711134356) (lf 1032294) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823350956063) (lf 57731273482311) (lf 3408231)) (node (lf 106113677893785) (lf 12101532526851584983048) (lf 69826572574827) (lf 15033171975))) (node (node (node (lf 10268778629) (lf 12080627764) (lf 10268778629) (lf 10268778629)) (lf 130303739076749) (lf 121510599237829) (lf 17248821441)) (node (node (lf 46731190542357) (lf 116561655005256) (lf 46731190542357) (lf 46731190542357)) (lf 4228309031) (lf 53332690001951) (lf 3227973)) (node (lf 1286173) (lf 4362592289) (lf 15638241481) (lf 3506545)) (node (lf 93469629776035) (lf 1695949) (lf 111225344864161882050265136) (lf 102264782405656))) (node (node (node (lf 918820095555379332) (lf 105565599039546) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702699) (lf 14564368537) (lf 3547567)) (node (node (lf 117108257235077) (lf 835663) (lf 117108257235077) (lf 117108257235077)) (lf 104466222637210) (lf 123710025212065) (lf 3244369)) (node (lf 6375612447) (lf 1630403) (lf 62129722712109) (lf 3473789)) (node (lf 15369347237) (lf 14027432133) (lf 1007715) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 105564659515436) (lf 1597573) (lf 1597573)) (lf 96768164659336) (lf 62128917192781) (lf 2072701)) (node (node (lf 5435957261) (lf 12885606464) (lf 5435957261) (lf 5435957261)) (lf 106114751783085) (lf 53332555702301) (lf 3326251)) (node (node (lf 13745439023113) (lf 1032278) (lf 13745439023113) (lf 13745439023113)) (lf 139100905971885) (lf 13134568226422340206628) (lf 3473761)) (node (lf 53330676293661) (lf 7822338331541218279556) (lf 139104396091597) (lf 12483354682))) (node (node (node (lf 7231862348606289805445) (lf 12080144436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053937981860438178) (lf 6107603027) (lf 1720444884832075838)) (node (node (lf 3422773267) (lf 15301640259) (lf 3422773267) (lf 3422773267)) (lf 3959840787) (lf 139103053717709) (lf 3277113)) (node (lf 1269787) (lf 69823216672815) (lf 13208337187768711561254) (lf 3539303)) (node (lf 106113677861009) (lf 128106595131529) (lf 69826438324327) (lf 835591))) (node (node (node (lf 110511187435657) (lf 1597494) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 120960776315028) (lf 3195139)) (node (node (lf 46732801187861) (lf 13422608456) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579116744491030) (lf 105784551419033653416149022) (lf 3342663)) (node (lf 103914386186389) (lf 141300197728417) (lf 1908937) (lf 3424627)) (node (lf 29140078338053) (lf 1925327) (lf 141303419363537) (lf 109961363914776))) (node (node (node (lf 647199) (lf 12482895930) (lf 647199) (lf 647199)) (lf 11745452199) (lf 14564270233) (lf 3260687)) (node (node (lf 117110136348821) (lf 16912449615) (lf 117110136348821) (lf 117110136348821)) (lf 106115557187757) (lf 123709622460577) (lf 3473749)) (node (lf 6375858207) (lf 55531042054213) (lf 62129722662957) (lf 3383707)) (node (lf 99517413499013) (lf 15906480325) (lf 811059) (lf 10469531676)))) (node (node (node (node (lf 1597587) (lf 13892943916) (lf 1597587) (lf 1597587)) (lf 127555161325704) (lf 62128917192721) (lf 1711436586065690716)) (node (node (lf 5436088337) (lf 131954281152576) (lf 5436088337) (lf 5436088337)) (lf 11879686289) (lf 68725718556701) (lf 3178801)) (node (node (lf 2214797333) (lf 138553498501216) (lf 2214797333) (lf 2214797333)) (lf 9298023808194401632412) (lf 13134568226422339960868) (lf 3309923)) (node (lf 87046200935750735069642768) (lf 56630687899719) (lf 139104127590573) (lf 13422362631))) (node (node (node (lf 581639) (lf 13893009460) (lf 581639) (lf 581639)) (lf 26941055131661) (lf 1744981) (lf 17249050865)) (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 3522875)) (node (lf 50031738724379) (lf 106115691405487) (lf 62129454243941) (lf 3457387)) (node (lf 8264866511433774596240) (lf 8560226109437932765320) (lf 131407344681134) (lf 16912449543))) (node (node (node (lf 1155085) (lf 14227767350) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 1540282755446358086) (lf 3326211)) (node (node (lf 117108257235091) (lf 14227767375) (lf 117108257235091) (lf 117108257235091)) (lf 4362510361) (lf 53332690051153) (lf 3457353)) (node (lf 121508719763613) (lf 1153027620231151776) (lf 7449960547) (lf 3252619)) (node (lf 10773348923200854310916) (lf 1679437) (lf 141303419347121) (lf 10201251864))) (node (node (node (lf 1302673) (lf 123157785346106) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 104576584825608357357961242) (lf 3490073)) (node (node (lf 7822230220957683957892) (lf 14227783764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916399665309) (lf 9445746397716005191840) (lf 3408215)) (node (lf 10671579287) (lf 55530505150469) (lf 68726792429613) (lf 3506559)) (node (lf 56628540137507) (lf 15906480269) (lf 2105561) (lf 13892812828)))) (node (node (node (node (lf 78582687194285503361908741) (lf 125355869110316) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 58826892337187) (lf 132506252353741) (lf 141304224522429)) (node (node (lf 10805715081) (lf 13423370312) (lf 10805715081) (lf 10805715081)) (lf 16174817457) (lf 139103053766869) (lf 3473717)) (node (node (lf 88520954912905) (lf 138553766936676) (lf 88520954912905) (lf 88520954912905)) (lf 35738356244535) (lf 130307497435301) (lf 3457381)) (node (lf 106113677910169) (lf 1646665) (lf 9298240007368015970476) (lf 14227767303))) (node (node (node (lf 1630343) (lf 125356405981236) (lf 1630343) (lf 1630343)) (lf 130304007577771) (lf 1531274456545771540) (lf 141304224686273)) (node (node (lf 46730922074131) (lf 1032259) (lf 46730922074131) (lf 46730922074131)) (lf 12148048020) (lf 1826911) (lf 3375425)) (node (lf 102814874558611) (lf 105565935485086) (lf 16175145189) (lf 3408241)) (node (lf 3422904355) (lf 647245) (lf 62129856716849) (lf 85772107743256))) (node (node (node (lf 42334217805837) (lf 835638) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 15101272277) (lf 3457285)) (node (node (lf 86321931657349) (lf 15033172047) (lf 86321931657349) (lf 86321931657349)) (lf 11585104751532957909034) (lf 1585320401457348640) (lf 3342667)) (node (lf 8117414157133615939732) (lf 581699) (lf 15906726059) (lf 3375485)) (node (lf 99517413499043) (lf 5436448781) (lf 9445818464107210014896) (lf 131951596797976))) (node (node (node (lf 1433735) (lf 138550948364346) (lf 1433735) (lf 1433735)) (lf 62125695688749) (lf 1810525) (lf 3473693)) (node (node (lf 47832447000599) (lf 131955623329876) (lf 47832447000599) (lf 47832447000599)) (lf 139100906021021) (lf 7181475939) (lf 3539287)) (node (lf 14966841503) (lf 125907840344261) (lf 139104396091627) (lf 10469212167)) (node (lf 11745419427) (lf 909391) (lf 8389615723) (lf 125354795368476))))) (node (node (node (node (node (lf 1106053) (lf 98967589650476) (lf 1106053) (lf 1106053)) (lf 15637733513) (lf 1712209) (lf 8523833403)) (node (node (lf 1187857) (lf 12885549120) (lf 1187857) (lf 1187857)) (lf 62126769446929) (lf 53332555767885) (lf 3227943)) (node (node (lf 86871553228934) (lf 835670) (lf 86871553228934) (lf 86871553228934)) (lf 139101174472877) (lf 1876069) (lf 3375457)) (node (lf 35736342732825) (lf 125908377247941) (lf 139104396091621) (lf 442375))) (node (node (node (lf 11074183301) (lf 12080037940) (lf 11074183301) (lf 11074183301)) (lf 129205167038635) (lf 8855378520966094717072) (lf 139104060407996)) (node (node (lf 7674638256168252833928) (lf 1597526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 123709890928797) (lf 3424567)) (node (node (lf 972861642219094152) (lf 138554572243056) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216705591) (lf 57731273252903) (lf 3424615)) (node (lf 123705863938201) (lf 12101532530700077023240) (lf 69826572574823) (lf 15033491552))) (node (node (node (lf 110511187370117) (lf 12482723894) (lf 110511187370117) (lf 110511187370117)) (lf 6936768500368374268044) (lf 121510599237781) (lf 141303419248833)) (node (node (lf 46730922074117) (lf 13422477384) (lf 46730922074117) (lf 46730922074117)) (lf 4228309015) (lf 69825498701855) (lf 3211591)) (node (lf 51129505521685) (lf 4362477601) (lf 16175145161) (lf 3539313)) (node (lf 1351717) (lf 1794253) (lf 13577312605488242360368) (lf 105563317338136))) (node (node (node (lf 918828891648401540) (lf 12482797626) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 15101272265) (lf 3162383)) (node (node (lf 117110136316053) (lf 1695846) (lf 117110136316053) (lf 117110136316053)) (lf 103366643761306) (lf 141302345490641) (lf 3375445)) (node (lf 6375596059) (lf 1613893) (lf 68726792478821) (lf 3506557)) (node (lf 12148056197) (lf 14832771277) (lf 1007699) (lf 10469425180)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (lf 127555161342116) (lf 62128917192777) (lf 1711436586065690716)) (node (node (lf 2214731785) (lf 123158187999296) (lf 2214731785) (lf 2214731785)) (lf 12953460911) (lf 68725987057693) (lf 3440941)) (node (node (lf 1677910037) (lf 125359358771296) (lf 1677910037) (lf 1677910037)) (lf 139100905971869) (lf 107598382910851810972958756) (lf 3490145)) (node (lf 53328528744465) (lf 8412634141899923931268) (lf 139104396091565) (lf 12885426183))) (node (node (node (lf 1105927) (lf 13087703092) (lf 1105927) (lf 1105927)) (lf 1053944579064430763) (lf 5704933395) (lf 1720444884831944766)) (node (node (lf 82814444134824463330082835) (lf 15302418532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 121510330736797) (lf 3359035)) (node (lf 32437673631771) (lf 69823216672799) (lf 13208364209916567142438) (lf 3359083)) (node (lf 123705863905425) (lf 119311039013001) (lf 69826438291503) (lf 1106022))) (node (node (node (lf 13490069641) (lf 13422362678) (lf 13490069641) (lf 13490069641)) (lf 8707709974640019669132) (lf 118761551593620) (lf 3227907)) (node (node (lf 46732801122309) (lf 131954818023496) (lf 46732801122309) (lf 46732801122309)) (lf 4362526773) (lf 105785658228184424664121374) (lf 3375433)) (node (lf 121506572230805) (lf 141300197630113) (lf 1925227) (lf 3473779)) (node (lf 55528894341157) (lf 1794243) (lf 141303419347177) (lf 10201194520))) (node (node (node (lf 647215) (lf 13893058618) (lf 647215) (lf 647215)) (lf 12819226795) (lf 1008925627771322520) (lf 3293455)) (node (node (lf 117110136283269) (lf 16913129596) (lf 117110136283269) (lf 117110136283269)) (lf 106115557187741) (lf 141302345375905) (lf 3490133)) (node (lf 10805829787) (lf 46734143692805) (lf 68727060930637) (lf 3408255)) (node (lf 125906229502117) (lf 13758931085) (lf 679987) (lf 13087506460)))) (node (node (node (node (lf 1597603) (lf 116559775957036) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 101553310987325458780586000) (lf 1711436586065690716)) (node (node (lf 5436219409) (lf 138551351017536) (lf 5436219409) (lf 5436219409)) (lf 16174686381) (lf 68725718491165) (lf 3211569)) (node (node (lf 10330320810210796666888) (lf 15033417824) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9298010295745849426076) (lf 130307766132933) (lf 3375461)) (node (lf 88521357631641) (lf 98530627489893313900199942) (lf 130307497500845) (lf 13422878792))) (node (node (node (lf 1122439) (lf 116560312827956) (lf 1122439) (lf 1122439)) (lf 11068532859376786292772) (lf 51132995624981) (lf 17249050849)) (node (node (lf 84672462880915) (lf 16107724912) (lf 84672462880915) (lf 84672462880915)) (lf 103915996881045) (lf 9298167940976811344028) (lf 3277119)) (node (lf 10404368998033204142098) (lf 106115691405471) (lf 57731273498697) (lf 3539307)) (node (lf 8265006124671624773776) (lf 8560262138234951729288) (lf 1974385) (lf 16912539772))) (node (node (node (lf 24740957921293) (lf 704566) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 1540282755446358038) (lf 3350935)) (node (node (lf 99516339626131) (lf 14228774996) (lf 99516339626131) (lf 99516339626131)) (lf 171528109326360) (lf 53332689952801) (lf 3490121)) (node (lf 121508719730837) (lf 1153027620231053472) (lf 7181459499) (lf 3449251)) (node (lf 11611185315) (lf 5436448837) (lf 132506789224625) (lf 123155503644696))) (node (node (node (lf 1433745) (lf 125356808634426) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 14967087323) (lf 3522841)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 139100906021045) (lf 9445746397715736690848) (lf 3424599)) (node (lf 12819095707) (lf 55531042021381) (lf 59930162339885) (lf 3539327)) (node (lf 56628540203047) (lf 663631) (lf 1908953) (lf 116558702215196)))) (node (node (node (node (lf 10000343173) (lf 11543560236) (lf 10000343173) (lf 10000343173)) (lf 58827831877675) (lf 123709085524113) (lf 139104127525053)) (node (node (lf 11879456905) (lf 1695939) (lf 11879456905) (lf 11879456905)) (lf 16174686353) (lf 121510733455517) (lf 3506485)) (node (node (lf 119307280490633) (lf 15301853284) (lf 119307280490633) (lf 119307280490633)) (lf 69823350956091) (lf 129757943210180) (lf 3506533)) (node (lf 123705863954585) (lf 44535120453701) (lf 9298226494919463764140) (lf 14228185172))) (node (node (node (lf 1122313) (lf 12080431156) (lf 1122313) (lf 1122313)) (lf 130303739125925) (lf 1531270608053633044) (lf 141304224555201)) (node (node (lf 46732801122323) (lf 1597566) (lf 46732801122323) (lf 46732801122323)) (lf 103366241058964) (lf 53332690034775) (lf 3473729)) (node (lf 120409073885339) (lf 105015844126878) (lf 16175145189) (lf 3441009)) (node (lf 11208532131) (lf 745551) (lf 62129722499121) (lf 94568200896536))) (node (node (node (lf 95118293082253) (lf 16107044918) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 123709622493337) (lf 3482023)) (node (node (lf 99516339658901) (lf 15034081376) (lf 99516339658901) (lf 99516339658901)) (lf 11585104751532957909018) (lf 12986944728738600452128) (lf 3457357)) (node (lf 8117414157133615890572) (lf 680003) (lf 130857723322538) (lf 3391869)) (node (lf 125906229436579) (lf 6241755205) (lf 8892402629997261095088) (lf 138548666662936))) (node (node (node (lf 1433759) (lf 12483280954) (lf 1433759) (lf 1433759)) (lf 62126769446959) (lf 53332555817045) (lf 3522845)) (node (node (lf 47832446984211) (lf 138552693194836) (lf 47832446984211) (lf 47832446984211)) (lf 106115557138605) (lf 6778806307) (lf 3359067)) (node (lf 8191210140627843104918) (lf 112713432342661) (lf 132507057873069) (lf 10470088732)) (node (lf 95668720124038) (lf 1712335) (lf 8389615707) (lf 10469818396))))) (node (node (node (node (node (lf 1204357) (lf 11543167020) (lf 1204357) (lf 1204357)) (lf 11879620745) (lf 53331750395977) (lf 8255266875)) (node (node (lf 1140957193) (lf 13893107776) (lf 1140957193) (lf 1140957193)) (lf 11215908654132681342992) (lf 68725987057749) (lf 3309863)) (node (node (lf 1253401) (lf 16107044950) (lf 1253401) (lf 1253401)) (lf 139101174472861) (lf 59930162274341) (lf 3408225)) (node (lf 53328528777241) (lf 125908377182341) (lf 132507057823949) (lf 1105974))) (node (node (node (lf 13221666949) (lf 102266661453876) (lf 13221666949) (lf 13221666949)) (lf 102816082649251) (lf 8855446076609906966672) (lf 1153060608667254972)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 139103322218701) (lf 3473719)) (node (node (lf 972865490711134344) (lf 16107159664) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216705583) (lf 13208364209916567371846) (lf 3457383)) (node (lf 106113677893777) (lf 128107132035269) (lf 62129856897071) (lf 15301640199))) (node (node (node (lf 13490004101) (lf 12885426230) (lf 13490004101) (lf 13490004101)) (lf 8707709976289488486564) (lf 119311307415701) (lf 1157563658807279808)) (node (node (lf 46732801155093) (lf 123158724870216) (lf 46732801155093) (lf 46732801155093)) (lf 3691307031) (lf 69825364451415) (lf 3227975)) (node (lf 10478164982626875818004) (lf 1441187619047604256) (lf 1974505) (lf 3359091)) (node (lf 55528357404707) (lf 1925325) (lf 13577312604388730732592) (lf 10201096216))) (node (node (node (lf 647185) (lf 13087752250) (lf 647185) (lf 647185)) (lf 12819243183) (lf 123709622395033) (lf 3211535)) (node (node (lf 99516339626117) (lf 16107044943) (lf 99516339626117) (lf 99516339626117)) (lf 104466155389082) (lf 123709890961617) (lf 3391829)) (node (lf 4228112407) (lf 46734412161093) (lf 59930565189677) (lf 3539325)) (node (lf 15369412773) (lf 15906513101) (lf 1007667) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 109962706092076) (lf 1335431) (lf 1335431)) (lf 127554490237064) (lf 53331750363153) (lf 208915598884972)) (node (node (lf 5435957257) (lf 125357211287616) (lf 5435957257) (lf 5435957257)) (lf 16174686383) (lf 68725718556749) (lf 3457325)) (node (node (lf 2214797335) (lf 15033221216) (lf 2214797335) (lf 2214797335)) (lf 139100905906333) (lf 13134550210374361710628) (lf 3514795)) (node (lf 53330676293657) (lf 8412670170696942895236) (lf 132507057627309) (lf 12886007872))) (node (node (node (lf 188423) (lf 109963242962996) (lf 188423) (lf 188423)) (lf 1417261) (lf 6107619411) (lf 1720444884026638398)) (node (node (lf 10134659219) (lf 835651) (lf 10134659219) (lf 10134659219)) (lf 29140480991253) (lf 139103053717661) (lf 3391803)) (node (lf 32437539397651) (lf 96111964126363120197550110) (lf 13208364209366475784230) (lf 3391851)) (node (lf 123708011454617) (lf 128107132035209) (lf 131957436268750) (lf 16107044871))) (node (node (node (lf 13490135177) (lf 647222) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488437388) (lf 120960574849172) (lf 3252619)) (node (node (lf 86321931657363) (lf 138551887888456) (lf 86321931657363) (lf 86321931657363)) (lf 3691421721) (lf 122610177917086) (lf 3408201)) (node (lf 121506840682645) (lf 869299194305052832) (lf 7449976939) (lf 3506547)) (node (lf 55528357404677) (lf 1925339) (lf 132507057856721) (lf 13892780056))) (node (node (node (lf 9961593105864873607174) (lf 116560715481146) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 1794139) (lf 3326223)) (node (node (lf 6641530511650192507012) (lf 1032271) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139101174472891) (lf 9445746397716005191888) (lf 3539285)) (node (lf 10805829783) (lf 55530236715013) (lf 68727060930605) (lf 3441023)) (node (lf 8412526040113556504708) (lf 15906611405) (lf 1666398938913718322) (lf 109961632350236)))) (node (node (node (node (lf 873787397950718084) (lf 11543429164) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438747504683) (lf 101553901283135817486237712) (lf 208915598770268)) (node (node (lf 9731940489) (lf 12885934144) (lf 9731940489) (lf 9731940489)) (lf 106114751766673) (lf 123709890978005) (lf 3375413)) (node (node (lf 88520954929289) (lf 15301656676) (lf 88520954929289) (lf 88520954929289)) (lf 9298023808193998979228) (lf 130307766132901) (lf 3391845)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 139104127393965) (lf 1105999))) (node (node (node (lf 1237127) (lf 12080300084) (lf 1237127) (lf 1237127)) (lf 11068532859376786243596) (lf 46734814781461) (lf 17249050817)) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (lf 12617949348) (lf 9298154428528259072156) (lf 3326271)) (node (lf 87421711769747) (lf 105565935583406) (lf 62129454243913) (lf 3285391)) (node (lf 1335331) (lf 8560262142083443769480) (lf 62129856946257) (lf 1032199))) (node (node (node (lf 42334217707533) (lf 15033172022) (lf 42334217707533) (lf 42334217707533)) (lf 7449485359) (lf 1540278906820018198) (lf 3416479)) (node (node (lf 117108525670547) (lf 704591) (lf 117108525670547) (lf 117108525670547)) (lf 1531963) (lf 1585320401457348688) (lf 3195211)) (node (lf 6936696433977169445004) (lf 1153027620096835744) (lf 109412288176133265261609002) (lf 3187075)) (node (lf 12148056227) (lf 6241787981) (lf 141303419117745) (lf 125354526933016))) (node (node (node (lf 1695889) (lf 12483084346) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 14832853147) (lf 3277083)) (node (node (lf 47830433718291) (lf 125358553464916) (lf 47830433718291) (lf 47830433718291)) (lf 103916399599773) (lf 9445746396616225063072) (lf 3473751)) (node (lf 12819095703) (lf 97926090784102505085681668) (lf 68726792233005) (lf 10200743943)) (node (lf 10846928735012479320070) (lf 647239) (lf 17181769944) (lf 10469687324)))) (node (node (node (node (lf 11074084997) (lf 131952938975276) (lf 11074084997) (lf 11074084997)) (lf 10994736874783114616866) (lf 132505178546321) (lf 140754468831452)) (node (node (lf 14026940553) (lf 14227767363) (lf 14026940553) (lf 14026940553)) (lf 8855301943827497320592) (lf 139103053766813) (lf 3522869)) (node (node (lf 119307817394313) (lf 16107044966) (lf 119307817394313) (lf 119307817394313)) (lf 69823350956087) (lf 129757943210148) (lf 3539301)) (node (lf 123708011454623) (lf 12101532530700077023300) (lf 1957999) (lf 704519))) (node (node (node (lf 40133315338245) (lf 131953475846196) (lf 40133315338245) (lf 40133315338245)) (lf 130304812884139) (lf 12544200348022960848916) (lf 17248952545)) (node (node (lf 15944596496389) (lf 13422420040) (lf 15944596496389) (lf 15944596496389)) (lf 3691405351) (lf 69825498701915) (lf 3522881)) (node (lf 120409073868947) (lf 1581121) (lf 15638241481) (lf 3457393)) (node (lf 11476967587) (lf 876623) (lf 13577312605488510992464) (lf 98966247473176))) (node (node (node (lf 95118293049477) (lf 16912449590) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 14564368585) (lf 3514795)) (node (node (lf 117108525703317) (lf 15301640271) (lf 117108525703317) (lf 117108525703317)) (lf 105015911211163) (lf 1585320401457250336) (lf 3178833)) (node (lf 1302559) (lf 811075) (lf 1941613) (lf 3416479)) (node (lf 12148121765) (lf 5167947789) (lf 9445818464106941382832) (lf 10201579544))) (node (node (node (lf 1695903) (lf 12885450816) (lf 1695903) (lf 1695903)) (lf 35737416605713) (lf 53332555816989) (lf 3211553)) (node (node (lf 47832447049751) (lf 14228111444) (lf 47832447049751) (lf 47832447049751)) (lf 106115557138589) (lf 7181492323) (lf 3211615)) (node (lf 1318945) (lf 125908377215173) (lf 139104127639781) (lf 11543830572)) (node (lf 11879637157) (lf 1695943) (lf 8389615675) (lf 131951865233436))))) (node (node (node (node (node (lf 1335429) (lf 102266124582956) (lf 1335429) (lf 1335429)) (lf 15637815433) (lf 62127843418185) (lf 8255135803)) (node (node (lf 3288473613) (lf 116561118134336) (lf 3288473613) (lf 3288473613)) (lf 11879702701) (lf 53332555767837) (lf 3309867)) (node (node (lf 18143619768341) (lf 16912449622) (lf 18143619768341) (lf 18143619768341)) (lf 103915996946589) (lf 13134568226422340206660) (lf 3440993)) (node (lf 35736342732817) (lf 8412670172896167502018) (lf 132507057823917) (lf 12482723847))) (node (node (node (lf 13221798021) (lf 105565196386356) (lf 13221798021) (lf 13221798021)) (lf 129205167022243) (lf 5839167571) (lf 1720444884832075870)) (node (node (lf 1812111379) (lf 15033983072) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 139103322218653) (lf 3522871)) (node (node (lf 972865490711117960) (lf 16912466044) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216705567) (lf 13208364209916567371814) (lf 3506535)) (node (lf 123708011454621) (lf 119310502109321) (lf 69826572574767) (lf 15301927012))) (node (node (node (lf 10268844169) (lf 548918) (lf 10268844169) (lf 10268844169)) (lf 8707655931444491223180) (lf 120960776315076) (lf 3162371)) (node (node (lf 46731190509573) (lf 125357748158536) (lf 46731190509573) (lf 46731190509573)) (lf 30239992635415) (lf 69825364418591) (lf 3260743)) (node (lf 10478164982626875768844) (lf 141300197728433) (lf 16175145161) (lf 3391859)) (node (lf 55528894275619) (lf 1794255) (lf 132507192107217) (lf 13087473688))) (node (node (node (lf 385031) (lf 109963645616186) (lf 385031) (lf 385031)) (lf 16040468655) (lf 15101272217) (lf 3244303)) (node (node (lf 117108525670533) (lf 16107823216) (lf 117108525670533) (lf 117108525670533)) (lf 106115557187765) (lf 141302345474257) (lf 3424597)) (node (lf 6375596055) (lf 55530505183301) (lf 68727060930661) (lf 3359103)) (node (lf 15369281669) (lf 14832738501) (lf 811091) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 11543371820) (lf 1335443) (lf 1335443)) (lf 127555161342088) (lf 62127843385361) (lf 208915598884956)) (node (node (lf 3288604689) (lf 12885737536) (lf 3288604689) (lf 3288604689)) (lf 12953460909) (lf 51132995575837) (lf 3522861)) (node (node (lf 1677910025) (lf 131956428636256) (lf 1677910025) (lf 1677910025)) (lf 7084401006900703232156) (lf 13134568224772871192612) (lf 3539297)) (node (lf 53330676293649) (lf 8412670172895966150788) (lf 139104127590605) (lf 1105987))) (node (node (node (lf 319495) (lf 12080242740) (lf 319495) (lf 319495)) (lf 26941055131685) (lf 5839151123) (lf 14093884496544365527102)) (node (node (lf 10403094675) (lf 1597542) (lf 10403094675) (lf 10403094675)) (lf 3557072917) (lf 139103053652125) (lf 3440955)) (node (lf 50029725442067) (lf 96114251527134608856825886) (lf 1908841) (lf 3441003)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 131957436039342) (lf 16107233392))) (node (node (node (lf 7379382255801213173892) (lf 1695798) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 990910679573102740) (lf 3293443)) (node (node (lf 99516071190675) (lf 13422805064) (lf 99516071190675) (lf 99516071190675)) (lf 4362526745) (lf 1843297) (lf 3424585)) (node (lf 121506840682637) (lf 1153027620231151792) (lf 7315742763) (lf 3539315)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 141303419347153) (lf 116558433779736))) (node (node (node (lf 1187975) (lf 12482953274) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 6376104027) (lf 3522835)) (node (node (lf 7822122132367603810436) (lf 1695870) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916399665325) (lf 8302034753247350751392) (lf 3359063)) (node (lf 12819112095) (lf 55531042086981) (lf 68726792429645) (lf 3473791)) (node (lf 1368103) (lf 14832738445) (lf 2105577) (lf 10469629980)))) (node (node (node (node (lf 1409392645) (lf 123156845821996) (lf 1409392645) (lf 1409392645)) (lf 32438613270563) (lf 101553901350691461298487312) (lf 141304224653501)) (node (node (lf 10805715085) (lf 13422362691) (lf 10805715085) (lf 10805715085)) (lf 12953460881) (lf 139103322218715) (lf 3424565)) (node (node (lf 119307280507017) (lf 131956697071716) (lf 119307280507017) (lf 119307280507017)) (lf 1564735) (lf 128108474179749) (lf 3424613)) (node (lf 123705863954589) (lf 113263053914246) (lf 8855504637150434525356) (lf 1695879))) (node (node (node (lf 1368199) (lf 123157382692916) (lf 1368199) (lf 1368199)) (lf 103915728511147) (lf 1531274456545771588) (lf 141304224686305)) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (lf 12617949332) (lf 9298167940976408625308) (lf 3350935)) (node (lf 102815008792731) (lf 105565935583390) (lf 62129454227529) (lf 3375473)) (node (lf 2886000675) (lf 8560262142083443753096) (lf 62129856946225) (lf 1106046))) (node (node (node (lf 24740957888517) (lf 15301640246) (lf 24740957888517) (lf 24740957888517)) (lf 3154468903) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 117110136283283) (lf 1695830) (lf 117110136283283) (lf 117110136283283)) (lf 11584834533905444192282) (lf 12986944728738600452128) (lf 3244363)) (node (lf 8117288054694580748428) (lf 565315) (lf 16040960235) (lf 3219847)) (node (lf 15369281699) (lf 7315529805) (lf 9445818464107210014928) (lf 10201382936))) (node (node (node (lf 1302663) (lf 131953878499386) (lf 1302663) (lf 1302663)) (lf 35737416622125) (lf 122060556427418) (lf 3326235)) (node (node (lf 47830836387863) (lf 14227914836) (lf 47830836387863) (lf 47830836387863)) (lf 139100906021037) (lf 6913040483) (lf 3490135)) (node (lf 14966579351) (lf 117111747322053) (lf 132507057873125) (lf 10201653272)) (node (lf 10847144907794593103878) (lf 778319) (lf 8523849851) (lf 123155772080156)))) (node (node (node (node (lf 13221568645) (lf 138550008840236) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 132506252353681) (lf 140754468831420)) (node (node (lf 14027071633) (lf 14228676692) (lf 14027071633) (lf 14027071633)) (lf 3691421747) (lf 123709890928845) (lf 3359031)) (node (node (lf 720660063086346376) (lf 16912449638) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823350956079) (lf 127558718357668) (lf 3359079)) (node (lf 88521223381137) (lf 99135754491495030974873608) (lf 62129856929895) (lf 1106006))) (node (node (node (lf 40133852209157) (lf 138550545711156) (lf 40133852209157) (lf 40133852209157)) (lf 130304812916909) (lf 1531274456545656852) (lf 17248952513)) (node (node (lf 29139004497941) (lf 13893173320) (lf 29139004497941) (lf 29139004497941)) (lf 3691405335) (lf 69825498701911) (lf 3547567)) (node (lf 981871590655615122) (lf 4362592305) (lf 1908965) (lf 3482023)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 10200989720))) (node (node (node (lf 112711552966797) (lf 1032246) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 119311307448473) (lf 3522821)) (node (node (lf 99516071190661) (lf 15302516836) (lf 99516071190661) (lf 99516071190661)) (lf 104466222637226) (lf 1585320401323032608) (lf 3211601)) (node (lf 4228128799) (lf 1614019) (lf 68727060930667) (lf 3441021)) (node (lf 11611185285) (lf 100344827939109294114897932) (lf 9445818463007429755056) (lf 94568469331996))) (node (node (node (lf 1695919) (lf 13087801408) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 68725718605909) (lf 3178789)) (node (node (lf 87421443301523) (lf 15033172054) (lf 87421443301523) (lf 87421443301523)) (lf 139101174472885) (lf 6913024035) (lf 3318163)) (node (lf 53328528793625) (lf 117111478853765) (lf 130307900350637) (lf 12080021511)) (node (lf 11208532105) (lf 1827023) (lf 8523833451) (lf 138548935098396))))))
set_option maxRecDepth 524288 in
private def p2460968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba604c801b0232013a573c9470eb125c64b8843895cb0b2c42049c78a8a271a571c5fd15c3122c30746d98db20efa56fc2cf0fb92b763ee8adb859e217a56cc2cf11292ae655c8ac695af0bf415d4ad58e321422569c42706d210ec4f6850695a30bc415a4acf88d21524566c04d07652b2e29a836b159214a429281f10b3e2502564c4fd09fe2502563c48508712b162a18ac388c617d2560c5e308712afe48d81e50a3d25561b48954957b109c55dc43915731bac38687630c1d2ade3098ab594be10e2557c5450a7e2abc4924ab38c1a2ac64c785c4955f159c48d4aad8a7e147a555c3910a510a2614a828901011a46142869100d92aa638c85069407182c38cca030e3119c64f586708ce7159c30646618cc219ca332c66500d92a9e1c88aa589ee1492551c31706a52a8635e8344926b0c2449a4a9f83ca0ad254ec63312252a6e20584de9533070c15c46d78dae0efa4aac4f70a0d1d1627b84270876255437187690e892a5e1b485370a212a560648a9095270da44eb4a91890e2a3e1b4843e8c4b078428e43f1860618d4312415b860a068431283f102b52a362ca86249517147448d424b85ee088c12541ab870a079c106851d0a3e0fa400f83888337066c0d54a898bfa0c8c51b860c950f01cc14a833b06a52a162fb84bf090a2a0e3158a81946a183a53fc5090bc2183253ec5a3097e170c22887370ddf1da43774a7b815e11d409f4a7983520a5c1a94a7785ce0ad2359c6690e6a1aca53ac53f14e7079c1064a7185fe18821c2c1e7070a147a4b9c9730d550dfe14680808087010c1bf83b294df0d8c4eb4a6d8b4612fc3164a6b8bee1832534c42708a502361d0808d0739299e27b852694cb180c16c4a638342068c4454a6184de099c1074a5f8ebe1b9e3a986e6836705b40d94a4b851e292a52ec5e50c1d296e14c821094b30df428d4a57885211fc21e4a558b4616f2529c1e50fa91b5636a83be94a30a841584a4f911a160c4484a4d83de0702525c1d30411292611082e2948f037425684488ca7194c36c4a45844a0b7a4f7c33113dd28a625f862a82d705ac17082e302de28a2521c2870101290616f814905c928fe2a48a2c93fb27f44454a3d81a60ada51dc4ad14730c143104a378c5628d64c1875894670a64518c20f037608424d1c48509bd1c7e4d1871e945f24a43df4a2d88d217d2515c971056128a61358080944f00e41cb45918b221472512c1d91431288e2c1851c9443157450fc4790c392876109855a94370fa41f3861c94330c2415a4a1785961efa50ac4671385284e4f483b3076a0de42124a1185962142363c7350d8d283e06782b8941b17dc2b8860c941703442254a09892217f43074a07929214324ffc9ff13b128162e8851c836713ac0d9468d846a1a343064a038e7e1d82500c1f9041127fe1da83b306ee10924fec9c3112527ee0d68467024927e6286865b8cb61c624fbc01513eb0d7c1b083b293e70bec15a49f1848609141f8806093df0ccc04049ed8e321cfc37449eb8e1a1d8a32dc2b10cb61a624f4c3fb07fa0ed24f3c469137d19ee330867a8d1b1d8439f868c93cb0df428f49e3851602024f0c7390e2b1d7438a41ed8422083c0dd81ec93bf075415a46558e2a195439c85c48cf315c424886790469277617f82b493b7195438284de93b30ed41d983e1071d195e32b870693af109c21d4679828e1a3439f867893ab124430949d385fe0ada4c8c0cf056d1b964c886e493a3274414782931121274640482991039273e14781dd041127362c8861e939713dc28749c988ba15244e3c6310be9227e44f8014938b118c4e1c6330be9270629f89bf8c6a17d24dec79b11a6020238bc7530e2d21964328789002926ee0f282ba937322340d6890a936f18ec27a49b58cae1b9c21f49b38532083a4d8c8270c6a20fa4d7c54103ca08324d6c2990bb926ae29f85f48ecf1d9c1a249a98c4e269e4c18702934b038c15b49a38ed21cda4d0c3230c5516962d2859f133f01b41df86650eae1b524cec4591337128c224499788b2265a4ccc4ad0c41265e25084488e171c34385499589b2264e3ad89918eba1c124c7c9510e7126364c187369317035c15b49778c2e0ad23b3c9770ecd1c8e3a987228d4f198435349898a7e14724c3c487031213624c2c71313071da43b349818e461d4c3b6497f897e13624bec76d0d471d4c351497b8eda25e63a986f292ef1da435c469d8cc21a724bac5ed0c1e1d144b9c7690eb125c632e869a92df0344224496d8922183a4b5c1ef041506ae0d5808092d31d142f64967884e124421c4965853206641a9496388f2182a336c06d0ca619b24b0c48b09b1257e0df81fa92bb06740d7808092b70a64105495986c610ea4abc1eb0a39255621385ec8cbb197437549538a8a177a4a8c75d0eb5253e0f282b8929b0bfc1a7494b83de070c10549498e26251e3b4871e8d3f1da434f464d800201b432487570cc9192e000864d0c95251639f87188d7b198435e49438eba1b924a0c001077e192c3a886d6927f02d415c493d8942187234bc6570d2d24ee20f829b0bb9194600086530ca124e62fe860c8d23198c3aa8690926f0bec49ac1dd056924ce433887310da0da421b493181f21152497c1f30b4a149a244c4090912137a496c47d09761362495c37d088d24a616582cf0f79) (q (ReplayFast.packedGroup 6 0x2e2617e82fb0fbd2e1e3fb80d301ca1d3a5c2c3f307ee1352454c35b06ae10da3d2c8dd11521e944cf4b838b3e14925c0c6ef08a92dfe2f186050c0e154436c4b7d91d6004c00480110e99191e469864696f7160c30e48af96f622ba2c5c58b0b2a2de25bdc5830b1e2de647380130012004400a48af922e237c2c48013001222ba5bbc32b065219925bac0d301ca1d2a5b9c2ff06161f9a5b8c3f307f2170a5b7c30906161f7a5b6c3f307ee13722a8c43907b610ea238c5510c4d11be2148131090211bc2384b6b862e27d25b4c35b06ae10ea237c42908de10e20b0c15f02c218aa5b3c3f907ee189a5b2c603064a2d8e2d3862896c31dbc392852496bf1bec3b64b5d83d20aea5adc31b16692d662d1862696af13742dc862c96ab10a423d843896a7168c59a8b51931a16fa323c0090c8d2d3e1858620969b24345a68902914722144514b4d884e2ce23f5c0090fd52d2e18f83210cb12d2638a86cc968f1c742864b458b1e15f44524b438c060c6c51448a5906222925a0c84f002600240088748967f250c59c4b3d93c216fa3a0c70b0e812cee0698746967303042438438966f180c5144b358c0627d2599ca2910a52cc63138b2f92f61142596c3050f712c461b4850c959711ec24186d8944f103420288ba93eb168c314495f89ee14a2405c009101522ee25e84c3133d22de18186209167204440e858910ff002443f48af80221cba455c42b0871229e31a8894914b004c00880090e7d228e009801100121d1a44fc569152d226e0ec82b4913310244cf468780021a1c10e487f8022004c37f484983860ad2415c9830c51202e009801110c91fae00980110e61191e00986468f8f18d4319888a8c9b085432647a390c221e4412879b8c6a29c23cbc51f0a3a1dee1f4838882e305c405881028ed3229446c87a10c991d7613d855f133d1d5e147834c8cff04e417043cb87960b8223ac47505c50f2e09e83ca8c8f00443a841d18c8e192c33f86d70ade07423aaca1313e905ae03b816a8ea70ff451340158f5e00523a7c7a30e9d1d363d9874c8e971ddc3a547498f0a1d223a3c78d0e8d1cfe3c0873e8ea31e6c44f473d8f3e1cf2399c7ab0e651cc63bd87308e5f1e9c397470d8f6e1c3237fc77d0dfd1b563c986d486c300e41b046b7806e257a1cbc3fd072d0f3e3cb86b6872b0fd41ca439387ea0e4a1cac35907290e4e1ac83928027004c1e7400980120f3a008c011079d005645980148e9f229c00a474d916e00523a5c7c700291d2642480148e8f21fc00a473f9056005239ec8a300291cce45780148e631fac00a472f91560052386c8bb00291bfe40580148dab226400a46b7913600521e5c3cb00290d861b0801486bf0d7c00a46b58d6e1ad233bc6b70ced01b637f806c80031bfc00046838ea21a0a362c7510d891afe3ab86d48c931d5c324465f8eaa197a055c6bf0155006635f80188d1f1afc34746fb8ea61bea367c7530d9d1b6e3ae86da8cc71d7433146ad8eba1ab237bc70d0ded1b4e38686d28ccf1cfc33343df8e7e0f7a327c73f0c9d1cb639f873c8e4b1cfc39246d18e7e1b42337c7690cdd11c63b484708bdb1d2c2f6472b8e9a17b2388c74f0bd91bee3a485ec8db71d1c2f645558e5e1552337c72b0aa919ae39985548ccf1cc42aa46638e5a1552280c7110a0111c637d847087bf1b6c1ef40ab8cde02aa036c66b00d9197e331806c8cb3199c03640198cbe0062327c65900310006327800093ff0d9456549f593ea27fa4f1c03513c506ae00481aa950f01c45434afb852a2c42564c35d159105ae03e816a93b327d44ec415b895e056a513c361144d2ba62a38afa8087117c021424b8b02092a0d9c09f036526be02689ae83eb00bc0fa41f7805e07da280c35d0a0110561f9841489930fdc26444cb87ee132a1bac35706e90e560188394872700c41c9441387e6104a20bc3f3082d2b1631e8ac487130d7c1c4404f8066013a211c3fb084510861fd8420884b0fec2124103806a040a4afc26912bd07ee01b81fa870f0d7c1c3438b86be0e2a1c6c35f071916b620085ac8b5f10042d744cd87fe13321cbc361072d16c620085b0820300d40804a7b80662ba20a5c14b14f52cae2d18a6696532b043074a43884e03e422946698cd201b2359c6b306591926324800092d3011c52546b185b61aae35f86b08d131da435542918522290a329c76912d10cde11082de866b0cdc03d8334877f0efc3298688964f01040924b25827e0b82591c4c7098a267a590c4d50736114258fc59d0bb12c76039807106752c6e1ff83fb09e51cd61918924865f0cbc359c6b300d919a639a866896330c8c4384b17897e2bd258ac871162721ec25f886e962301c40d78a8705d20d52587c1df04210e3e1af838e961b17dc3074b0b884e10e2584c59d0bb912ce0d081ad0965278e1a8835502ea278a583c5fd05b12c1606487b896070a5c4f149eb88020fec2ee46eb8dd627ac30a4b01884e115225bc5710ada245a259c4b7078612ca539c04514e52bfe0f3851c95fb074c110824295f70a6c025820e95f310b425d845095ef1d7c3054af58bee18aa323c7550c8e0002360c7510d810ede2348549009a0eda579c39d15e3114437786ca95df03e40c284530de7136432bc6570de5276e2c4861c8eb7276c3ad4aed859a217a575c28f069d) (ReplayFast.packedGroup 6 0x1e2628f851d0b1e0e2226dc9f50bc21492187c4db10f618c443b8bf310c20c3c3c483970bde17c4607884310ea2c5449e82cf063a0b2c2d1862d10ce1f04412876f009a219439683b5100e100c13f85c2927b24f41a08a2494fb0e442954a258a6a21c4205887b0b4621bc49e839117ae0cfc2f38a7c8dcb121c59c86e509b1219650c81e9144a0c244c888649827049409380ad0205304620584dc981f14bc26d863110ee2fcc430884310ea0b2c298882510e625de0f289770a3930363728436980717fc6014c0b884e1142533c87514ce21ca604c39d0a4a251c3654c0781e60492602c5a313ea18b42ff88ba980718044cf4bff81b60ada510c9a709b924f643d85a310e221bc58a8a6d07221dc43b786f70e4a1144499c5e70a492266070844b003e048a431c6010c4d1536208889889b72fcc43084db1279099e29c851b07c2177c2eb82670b61136e26d8a3f10cd136e43a84db10ee15344368461138d15361cc84db10ee10c42a688730f0f14e42c1851b0a3a286c01383888a9b0da42998503061e21c421883990f0e218c434887b162a21bc1c8842715e6114420286f10a9a1c544998a2112a9136e5f98861061e21c443d884310ea21bc58a831d14da1dc437b84db17fe219a26dc875061e21c4205853509b52ffe2a48a3f0bea1f0422e8a4310d9136e187887110de21d443d8bf310c2210c18e8a6d0ede1cb43b8870b162a2ffc13f880714aa157430f861d061a11e43f2818909b52ffe187887117e621845ff8867081621d429a887b108621bc2d1831d0b8630064c68a6c8e1f2a843874bff97e6218451f893c97fb15a42df4bfb893218825fcc94308712fde2d18a550e3f1c7c2924bf58b4626a25f9c86f0c3614bc187887110f62c5443a853f0a8a1524439887710ce13dc2d1839117db149439387230dee1db42288be18bc62eea50fc1a5052e0d5230dc8751086186c4128be113ce287a5f0c8670c6a210c30d8825061e21c44df886f162a0e445f083050fca2fb406480bf10da11843e04bed859a1f04230886d17cb121c3d14be18c42187c23c8be517da21b406484270fca114424e86f117c2250c5f74bed88c212b43e080bf0fc92f9623c87a310da118450f47a3884e10e41d284508c3718d4421830f05fe26fc3108479056e21d44378b15016a110c436842708721b8c3778a4308a21f041c8846910cd0e964a186f0861f0c3c3d188730c3626fc2318867074a14cc43a461b8a5e15241d2c87510f61e8c43983a510da18cc4378427061e1e1c431886910ce186c1b4855d0c3e18741818479100e24cc2b9854c8f4714fc319830f17ca0bfc41289bf1086119c50f43a5861e210c304833d09421e8c1d28a1f859a1f021d2c4a108b218cc0d684f5137e1874223899707ca144c1d28bc8861f21841878467127b1f0416788428c3714cc50f430f93860c3c2ae86330a5e21bc49e886d0c362f94439887517da287e27b8427143e0da423c8bf18a0e2e064f684368c3721d4187861b127a21b4319886f0a5e15742a48867143e14fc4394a1f8722109c27b836915a6141c389871b0dde1b4c22a8451073a0e8425c8403021213b423387c0927b0c3c22c84a1088e265c28983e9004a202e2a4838a861f18cc187893d10d90c3e187880a8a9b1ba44a286d10dc6251c37784f70722141c2288525011a15342d58b22901718cc4378427143e14bc439886b0f0e218c434861d10f621d423c84a5092e13dc2a48bef1016219c37186e90a960da41c886ef128e1b444a2850708a214941ce808d098a131c2d583d787ae267a50fc4310c6621bc2138a1f17012fbe213843112652fb62a48866970321bc4e1846708c6210c43a87c110ce24cc07c839117021b8a187c63317ca14fc28e81e503c20c3c253861c8e83121c20581890e812fae17f8a9e97d3160c30f4be78dee1c9a5f2c6210c3e125c5f04be396a22eea3a0c4df0e82171230cc5490bea186415b4be190d615f42c7880a97bf251c2944bdd90e22c5426c4bdb908617f442e46bb868a171439686ba956b03042488ab514112f6613481bf04510dfe14d837e97af0e4425f852509ba1c2c3934bd586d213dc1c88ad313ae1b8c37489470da214942da839c97a72cf42834bd183ba0bbc15a4bcf8c922dda36bc3930d8a1b5a5e6c53f1231128e25180dd08912f2e39286a4979300941c54bc7885a10bc4a04bc5844e07025e1c2fd0fc92f06313898d0b792efe535898f0b7d2ef64a287610c192eee25f8626977318344c785bc976f10fc5aa8365133d2ed623585f497671d8c385875f0dce1d643778485084e041c5858b39100202d45d8c2fd056d2ebe28385e7086d2eb6214847f173e183a561c53d158526a64d484d49757109c242860b0eb21d7c3b186ef0dce1c2c21c8107018a21025d4c81706021fda5d3c7e10602200a5cec7fb01ca2e725d2c7e301ca1d225d1c7ed01ca1b524dac485136a182a0c5c4110316268a2d2c5c50b7e104420485a4820f121421384bf158e114c08384d897431b3c3af49b5936a1d7a5cfc75f0dce10da5cec7fb01a61cca5cdc0e501a61d425ccc2a908561b6a5cbc4f90a0d2e5636b84fb0c951fa63bc87e9133d2d8e35f8b7716c6267a5c9c6d70d8a267c263839293e707ac4f94b91864618a25c7c429086d2e363fe830710392e2e3fb8307102d))) (q (q (ReplayFast.packedGroup 6 0x179c1b48b81152d31be60684d498d317dc2b3853716a216842d3860d18521d64203840f13062c8c3154c678e461db439386f708a2178c3134bed872212fc5f685e10bce2cc24d6c6391359318e2438a430fc504d606680b3023e04d40cf8080988709ac13681c0985b076c15a4c159582182a5f7c43b0bce141a23ec47d097a13625eec40b09a92e5627c8b9495ab2b54506416d824e05b40914bb184a6137c26c809302d2196258ac6830cb12c4e12a82510a4d299e1b4843a94b701341084589895e16243114195834a065404043ef82b205541f7806290df06841aa430f861e21ea3adc75b0c290c3e18788790bee210c5f782cd104a0b3c430886f051e0a6458a880710ee15b430687591306310a437c84316260b0460a872110de14bc29f8c6314cd21be5898317182a1c1418788790bee296c306875f0dce21bc3b5884317de0b3c430863f188621da437c84317de0b3441282cf10c20c3c43c85f5069e0d4c17e817d10de1f945d8886d08b22f74245887094b7210c5f782cd104a0b3c430855d185a31a46378c6714b53056589831710862fbc1668825059e2184187887912a231f460a8a6b0aba30b46348c6f18cf21dc31f85df06a60eac53d82b896270c3c43c85f718ce32045894c67861e21e42fb884317de0b3441282cf10c20a3c14c8b15100e21dc2b6860d12a21dac4218bef059e21842f88c6696270c3c43c8b1318fe296c5354c8198c6305451a862898ff210c5f782cd104a0b3c4308105061e21e45898a6b0aba30b46348c6f10ee18fc2ef809d075631ee15c801b009d2c4e421830f10f22fbc1668825059e21843ac875f13061b9c57a8c67162631ec4384c7d861e21e42fb8951182a296c3064c7b88b221bc5d8886c94b7210c5f782cd104a0b3c4308c2d18de296c43b4c6f861e21e40f281dd18dd305618788790bee30543064b1590ea0c3c43c85f704ea0a6443b8c2d0b4629ac5df87590a5e14d44c185f510ce189c2318b149887310c43a4c798a622fd263bc01d009d31d632081a706a931ce2b38a6a98df201c2b888728e331c645354bb19762109c187887916162b1c24888710fca19040d38c6e97632fbc05a80c117621f92638c75914d51d762b5875c98df0bf41aa46fd8c8217d2265c6fd099531b6377845698d70f841c54c6186c6111a621c30f10f219046214bcb979614a262cc3a51615313e4bc85f70eda18aa625c62b134e136260ec0f907222c025a8cb510c51305e3b587150a0d2f4e2b38bd297ef02e4061864897eb27d42d18b5097df1f045f7886708d20c3c43c8549147e2fd44388bf7182e21ec43a886f0bee3074634863f0c1621dc3ac85a3186b260c5dd4c1d90de21ec4388843061e21e44308645063a313c542886c982f21ec60e882517ee210c18788790bee182c3ac8983182e2fbc43387c1147e18fc43b830f10f217dc5fa887110ea168c5dd886e983b2fdc187887910f617dc30787c117de219c234882510861d644c18c61182f0b2c4304bf797ea21c45f788670f8211a41878c5910f12fd65f788670f8215242348bf497df1f044378bef10e2119c5fa853f10e6151443b88750a5e0c3c43c8c2310f52fd6421830f10f217d4320863d10f6218443b85f705960c744128c6b10ea183451a89f497df21d45f7853f099e0c3c43c8bf710da118462788770816305c43d8b150bee2fd25fbc4cf061e307443c4bef90860e64187887910e614cc61a8bf70ace21dc4378391189e21b42428bef18961b8c16286ef1601313e2678843061e31b443c4bf790e6210c267830f10f22fdc43b886f189e21b4636c4610bea18fc60b887b162a21842fb831d1505313e4398533073212144aa89ed17dd2fde437840b0a6613dc1c88bf710f530d62a2887710de30d443d4b498a0e2d241ce45fb8bf62be4627860e955318542f38aa898d715742b68567100e255c4394c15861e305443c4c69985a21dc632c5450c7e17d2630c87b061e21e42fb8c610c4e31942fa8c158a8a14fc60a887698c3318c2fa863f18c1319e187887910f617dc57a862918c617d4632c6411629318e2a28c6190ea168c43b4c5f834203740904c5d8e42316e4a18436931f17dc305898f14a931662428c1710d9315e1b58c5586ca2b22629c63d18a314e42fa4c258b463092627c9510de1306660c84d4989b130425d899e9897140c27b8bef0a52312639286e895632ac430a4c478ada1852622c5450be90a8e15186488bf310b426285a307222cc213dc27b0eba267c2fc860c988721ec58a85f716b131062d38c3f8b42267a55cc427090a2ae261ec427018a2b1a4cac9950c1d30ee00d8023041930e600f8027041930de01d820e986b0c3c43c85670a5e152443a886709ee102c1c88bf6986714fc0f0820a9863102c29a8a54985f06144b04c2d861e21e42b68567100e27cc4394c2b8b462ee25fccbf90e0930a62b385371565309e51a8a6a984b27d44c0852a9847159c5538c2195ce29aa60fc53507220e8a60ec86f084e21c4242887b162a17dc30787590ebe1d8c37786e718371c2c59084369327182c4c984d49833195c2284c1788f2122c22480dd0fc92a9629885a315492cae2988b2a83d7038c0f582b8954f168c5534c158ace21ca607c7190c292fce074844897af14e428f4a258a5224f65f3845690cb0e242c783e70c45) (ReplayFast.packedGroup 6 0x10d266ec9f50fad2dde5bb8665098618aa21ac60b0ebe1c5c287843512e9336e27b85310a1133662a481e519af1f5c64d82c113e9335631a863119a71f0c3ec8cd1925209fc0ee87ba9997118c3e987d1090a16dc3ec863f0f860cfc542475d869e0d5458e816f010209b4138820f0756177230dc5490f7e17d422e87cf08c61f4c3e8875d0fb6186c3eb84bf084e1f343bb80f704ea332c301830f00961f0c1a1892905e6188415b8479016a2fe65fc84d880970bb41a789ef0662012c667c20f199b28c40fd4ccb897e109c0e18a170d2a1c0c514876b0ee21bdc53482bf0db613dc3ea81e50f7a24a43e18b05197718841aa8bf388f205f426c4b05860a2c14158461b84ea0c5c19f83230f86186c176834e942f12fc50b475d897e09d424285f70b6e1f643ae8a178dde260c53482c314511d76381875909aa182c201855d0bbd03de13a8549041608440f780f717e61f643ae85f5074e118c3e987d10fba1efc3eb851f0b461f5464b8be10e460b0c3b68a6c8b6f17dc25f85b68b7317dc25f84850b6f285c5dd85b90b6e264a50bc76b0ee22544385860b0b7613523aec5f101ee1f445f987d90f8a1dd43e582750a92082c0f78cbb0f860d0c13f8a170f761ef45e887bf061e286415a82b90fba1f5c3ed8307016a17dc5ad85a30f721dcc3b5876f0d4e19ec4a887251942325c07e87d50eba279424887ce99770cf431a86410fb61f4c3e887dd0bee15243eb8c9b0b462eec3b589e50a3e250c3e78caf86c632ba61ac5670bee30d25f9c0f70a9209d4108820b158a1f4c65d863f0c621f743e187db067e0d0c64685f7097e2a1462587cf08f2122c22e87b9142e2fcc3de4cbb8a9232ea168c89105a220f2664c63f1249331e05a8ab8998b222c31f890e998717dc25f84851452312c3b5811112862c2a660c8870c7e23e265fc8f311f61fcc25f848b189532f63018c4a996f15b44024cad81f20c8c650897d145132a616688511756215261ec853059a20d2573cae70c1530d6654860a975717dc61e8bab0dc616dc61a4c9190620b344274b5585fa0b9c4008ab5061d0cbe07c82c91486094c0b4832e8ce3184464a88448c230b4464840f78a9209d410880450076082c64380f710be242416782cd01f2225442082b505720bfc17d82fd05ce02d4493882110020c3c2fe8b550ada18442fa845d08c632c2308c6411226122c0c286110ce2044a5aac85f059e2254492863f196d03de2a48275042200ec10581ef16aa0cfc1a182d1059e323464882b5057202d407b885b195a32ee2fa83ab194d03de42c88470f0621342a4827f0b4620145e88309060e0c3c5ed885d0fc62d6c3b9876b0ede198433d89510e4a044c64b80f710ae1d744f2849110a132b6562863110aa217425f85f7150a312c428848b01d21f8a5aac54904ea0844022820b190e2d546568cb70c8218d431f892310b6241448785f7059a12fc41e82b505fa0b9c3fe830f0916061465cc323189532de2fa845d08c60eac6588ca7196b216c659c2cd107932b62a482110416211464a8891193e0eac2f88ca78bbe177413785570b61327e4448ac5111612fc15c80b5138e224c2fb8ab9110e03a43f38c2f89162d5e0c2899496ab09d42a4820b03de08445aa8845192a222415a82b901f202d45ab84cf08c627f44e18c9f111a147c28e89e506c615744438427194d2d5e444888f0b66222c5f0888d0a3e14741d385f50c2e19125aac54904ea0844022820b03de321c61783a708ba118c2f8851f196232b4411884d0f06211c42c885310aa215c42880c50b4612fc5f08c97021a03dc39087270e46250c385876d16aa2d5c26e8bbb04a617fc2a64cad859a32b441a883b107203e45f04cb1856a0ae417e80ef001e07ec03d826d03620d4a656c90d121620dc2d182b5192e0bfc17d87211222205c652c951141930be2a486fd137e326428f851d13ca0d8c2ae8ca5059a30bc48888ff106e23cc15c8427016a329e5358a5f087530be6178835120e23c415c85f7016a26d2617c4bf185e20fc47d82b5084e0bf43ff8aef890e2bba617c4bf0bee329c3718703185e32b4657c427090a10da656c8330fe632ae17e82b4994f12fc377898314862eec2d188f6994b214c42a885d10a217dc2428bab193b2ecc3054c99937e327442c885310aa217464c8856993b26fc1668ca5193a329c4888c21121932764818c9d1953168c3ac8947192d329e07c84bf17c220ec48f82b50ace0b9c544830e97c312fc2d18c970e4e1c8c37b876d17c2114a652c9191202245441c890b0bee168c15a8bbb05f60bf4651c9610ff1328615283230591327e449888f1843159c2d18c21192d32766398906993717d43e187dd0fa21f5c3ea86fd0c7e26fc3e987d90fb632662d185f71776260464bc4f70a62149a64ac827059a1f0a649c6fd0c7e10923aec283028a1844098875c992324a44114c8f900a09fc42d4c8d90a60b3c3e84a1785a2285a645c54914b532261ad83570879321e2a48c858096084233ac54d0b7219ba334c6690cea267c099860505b520ae2fb85a314d62efc3ac833f10552ca634d86970cba1d7c594409b8416026c1064c83819202fc3e74c818bee31fe245899495c317dc57049618bee1dac3b889510e162584506860f0916205a4b0c7d5121624040c284bf12c11fae3f887ea98fb)) (q (ReplayFast.packedGroup 6 0x3dc0ee81e503c60754042854904ea021c21a81c302fe2cfc22e86e50e8e18d43a64b3f910e18d447d46e58a46035c4c584790c32241c42e8893124e190417e82e70c361ffc18784bf030a180c65c417f82fe18f43208463111a202444388910ae2148c4478479167d05fe0bf845d0ea2221c37288f282ff05340bf88f110a6240c480873d11122424291898b0c7e11e417e82e7120a30d43fa830f0582258459a417f82fe1d4444386e58dca0cba0bfc52308f205fc330891b104224846648571167f303c66b417f82fe1cbc42b8915111a262c31f82fd05ce245c3fc830f12c22cee1918b3482ff12fc2fb85b71406035c22583630c1e26543ac875f02fe023c08686ef13061c5c229845714522d9c1ad85e7085a00c4129850f0cda158c2b786d894071d1c31f80148a47112422380d706bd053640b890b198a244c4868cd70e2e1d7c506410781ee07740f28085086a070c2a484311676148c56d8b87176618fc5018107029a2152501c90311fe240440a8909120a121466b84b70bee280a0a6c1e503ba2ecc0e18427020e3314486890b167e244a083c1dd03ca041c0a64bb391162224422888d1012198424285710bee182c50b8758970f1bf431e8889108a2234330888f1122109c59fc5f709ee335c2d18713128e194c15e8c9695b72b6c26786fd13f9148e1678a5d158a18c4291885c967717c40424b298c62217256dc4310c36334431a8889084e18d44538845097e334c57787e68c371f1c4884107890a186c56d860f0eb21d7c3b186ef0dce1c2c083866095b717dc3304a5d859e323a330cadb1129186e242842717662c345aa423184d608a20a6c63f056e2ecc05a8485157218542fb84b7104102162a48275010e10d407b81c30bea1174231814d010a0504118830f0cc229741a783170c3607540f182b701a62e6c5c3873d150a1c3252ec2fd0c3730f436f861b0fbf214416688328dbf20dc353c2cd10a9186e242861b104603145948a508c370b3430d88408cc309d40438231061e148c42288891116221c44a861b86462a12291c33f059e32344288855150a217a118c2310ce2148c0ea81e305e20adc1678cbc84630bac1188a1f069e234c4f745238ce207540f182f1167508c61758a1f069e0c5c4f788ef11ae330c46d4087806600dc1074085829a15242fa846308ba10d407b808510a2214c42a87e3090a109c060808703ca077442f88570c362012043c5490bea118c42a814d08ba214421a8853084e2ce4373875f0dda1a74060848501ee070c4118a5d056102160a685490bea118c22e843501ee0b3c16686a7010a20cc41a88370fc2109c59c86e30dde290c25f8840810b15242fa846308ba070c1cc81e503ba021448988ff11e61fdc48588170bee109c06084910ae22ada042c275065e121404285e306b6179c213842911aa240c48487f51202205459f80c1030a15c4305843f0eca1d7c3b0876306de19ec38b870b028e335c26f80870462241420184150bba1b7c2ce86670d7d0cbe47e88f10fe6044e2fb84bf185d0216242808510021fe43fa87df0bee15c464e4085890a0b3c060818516721b8c37686e90dce1a7c37786610cf625143af8b3f11da1ed448489211236208407c893109ee15c40898509028e184c04285230bca17f41974b3f8dce1d7c4a6c48516191a9e33888891116221c3f381e503ba109c24280c1111a202444a861b8ae217dc55b414d8a9217d4231845d086a053430d82cf0d4e22244458887112a1f9c21380f9097e114c59f86f08d4f186c0a680f7086a15242fa845d08c609d466886a703aa078c0ee894d05fe274c66a80ef0c3e02bc19882e30ab208a2353c2cd0a9217d4231845d0f0220cc41a8c91106e21043f0842701f212fc02580c1030a114c18786f906460a9433086a70592044c0f78c368c37053421a85490bea1174231885f10a2214c42a87e3084e12fc30d4cd5929a0bfc58e835502de06c20a6c0f7086a15242fa845d08c609d4668814d10be195c33881d503c60c2c15b8cbd81a61d2232bc5490bea118c42a8853097e213c3c28305009618841a78355061e11e418b817d1979053607b84350a9217d422e846304ea334416782cd19a60c143108355029a274c41a80f9108215242fa845d060a18841aa814d13a620cc41a842708c620dc25f84530cae32ea669c67103aa078c1858b3b96760ada65dc30519753346493890711f6244442e8427097e0b3c1668a43112620fc37881d503c6250c3a68b390ffe1b9617e8a3c8c37061437244358fba03dc2a4861b0f7e33543ed85f7086a1f3c22e87d70fa233443b58cd90fa61bf431e8cd299b328a45dd833f0b461f0c31f87d899a310d43e787d708ba15243bb839701ee186c3df8cd50fb6070c38a895119a21f0c31f87d919ae1f54649c37d14b20ebc1d983e5013a324a66bc56719b5334649481e503ba1f54665ca0d0f7510d607b861b0f7e33543ed84350fb22b1431f87d30f860cfc5428c8c886b152430d80f70f7e33543ed8ccb0bee33443e186410fa6121421a87bb03c21f542b3860b0eb2260c66b443581ee186c3df8cd50fb633443e186410fa6121466585f70f8a1dd43e581c30ada09e4140860b0eb21d944c1869d19b21ef414f82b10192032c05d87b916ee19240da8cdd062e0c8c18782eb0cfe1d2c0f387d509f6) (ReplayFast.packedGroup 6 0x247c07c845d072e168c2fa86fd02fe186c48c853117c20b04536876f0e5a16fc2b48937103d255e0c1810d0a92255c4498aa112222b6e23186fc9543241c21884cf097e33445218a7712f20c3c3b68a6f86462cda4abc549030601140868a6f0bea26fc56d87c711120ad44ab848716e529be21885b308c617c45508ae91116243453882ff13a611e415a861f016a157453789ed16152a864448a7105fe274c5f582b50c3e008c0ea81dd07da1cf42cb8a3d12b70f34258495781f2109c25f84530de2250c4ad410d8a922114429885d0c6a26fc2dc845d08c6214442a81850219060e02280850a920b3c4ab8c8d10be214442c85a308ba17d455089e5056a0ae442b80e90a621f8c0c18b5f10ba18cc529885496bf159c5df4aa188ba1e140e181d503c60794291874910ae035c30c8aa092af255c6464b57898212ec39685a495770bc415b46eb81821244375843894df070c0f28cdb1215288e06084911575255e16780451446217c167854910aa216423189c310ba29bc2ae856d0ace20144ab885694df17dc167860d10561d7c29886e710ae079415c851f016a29ba550c71910b9288e1678a2310bd294e179830f16860c6c3b34a23897e339c0c682cf10ba33bc2dcc7e3061616e23aec1e3057516e63f18a3d056a0adc0ea8ba4821b12fc2dc40458a9204342fa845d08c6011419e8c8d0eba288c167866110aa338c4284a238eba15240868045191a17d422e8ced0fba1f3c6638ccb14a51d762a4810d008a32342fa846308ba021451187d919da1f6c3ee87bf0fae1f3c18e84270eba1f5427b8b4f061e0bcc31082b5056e11e40ea80b516ea10e43dc86ed03122a825a7c60316862ca61528b5e94470cf4167866110aa214442e84bf031a16e62dc8cd88ebb079451145b988f2121c5a787e2808b152408685f508c6117420e875d0b720114444888b1126221c4228ae9884e12fc52186f112862ce44ad8b7312d711e4310495b884e2c2c59c80b516e60ada022c5490bea118c22e8045120a248c487885b11f212fc53889d3148611e405a8c588ebb1f6402287c28b7304342a485f508c611743ae80451112222c2dc8886808b15242fa846300891d762a485f508c61174482890f0b7223e220ec5490bea118c44a8925008b0a6402281d5083a083c57483ab0bba177c2ab85b100f609c43ae441d994e07ec20e807b04da1d761a9834f05fa06c2022c2990a9217d4231845d12b6321c1088045196116e62a485f5084e041c25f8895124a23bc3db8b5505320ad41a7875d03aa27bc19881fb15d1043666e8b2917562ecc4c28cc5097e25ac31f87c3020e330422e8c9f086a070c0ea81e303ca077450185b91012035c27b8571089629ac1b1875f0e2e143a083c42719be04440868107158d25ae5948985198a2eac5d985f70c1233743ec864516ae29dc187854910b60ad4656834712d52d5e4c28bab176618243228cc5097e17dc0ea81e303ca077400a8917103a15c464e8cc108ba035c4c5844905fa11e45ab87fc993b121464e4b2995ba338459487d90c621f6a594cce1059e2ca442d4cef890e3362670ccdd19c2332c67682cf10aa18f442d4ced8fb22b143e94ccb8bee12fc6658485150a33ae1a0899499cf063466f4ccb897e17dc66582cf031a339c42882b901d2265424587e299cf063425f85f703aa078c0ee8ce70ea2204c197857101a629ac15b875905e2260c674cb43061d339e0f181d508ba1e1429184791329332e2fb87cf0f7e0c74514876b12a233940ee8cca99cb0ae4074860f09161ee2670ccdd0a9233843ec87d5158a07943e98cc713ca1f3a663c5f7198e0ae2670c2cf19c2079442b4ce3831a12fc66f4ce1859e33742a4885b10ae2b1442a818d097e337c4f2885099bf121466c4cdd991a03da66cc4d90e061c14377894314d2042c5854cd587d20e3a669cca50ed5330e444827f102932f6443827f102532e6447827f103532a62b38cd70e361c5c64bc65d0ebe3052613c56d184d1c662b3871919ad324e17581950699323e0e186e90dce25143af8cd7123607846238820986f17941584bb3976618fc31a89229767224431888929757332444a49858c7a190444845b9911a18fc48b4435923a0d7e31f888e820f0e9453440f7911218fc4824085810a10d407b81c3020e1844338863f0c821b7c65a86e5130a0d7c0f385b901ee26141af81df03ce10d408380850ce21b9431f8cb50c6a070c5d54985886a041c04286710dca18fc65a863501ee070c0eb81d3130a2eae166885d10ae2014506875f0e2e335c42c498581ee075c21a8107010a19c4372863f196a190436f8611038616e64d88c3d1072159c2fb883b0b46336c4c28bba86bf10d408380850ce21b9431f8cb50c821b7c3088bab13620d7c22e87df0b7230f25d5c435020e021433886e50c7e32d43208635059a21741af845d195230f21afc435020e0214338863f196a190436f835f0fbe12145d588410b6e30f25d5c2cd10be2eac429435f886a041c04286710c7e32d432086df0a9209d40438c3d0dca16dc23c848b0892111c1af80d50fc60b343f046e590be0b34420434392a2182a0bfc5491925041e042854904ea021c21a80f703aa078c0ee810702fe0cf419f8343059e29744288ac50c62117442a885d0cc2323429184bf0bee11e4625417f820e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f86213849101822ada5efc889059e214a5e7c855059e222a5e5c851059e221a4adc3c512b52ebe0878456974b1bdc38d46bb831a102c35d4b9b97960b225c3c5690396196c66d493d872203e449e852496af184c3af86e70e2e2eba5aac1cb05611c7e38f85bc81170e442058ab10c2a1d643af8763128e1b3c385852516260e8c26f84d50b3e022c6264b2d889611241b18479181e141a582c44b08920f9c1c5475b88160614245875a95df2174167889295332204167884a929b082c04d829c8f6714cc27b83690dce1c5c54786a98a1a02d454c46578c1a178c22a46118a6a2acc30682750ebe0844367803b183d0b4e2b38bbd19ad05fe5ef86ca810b17f455b404b80960b4c02286e480970b4c0228549010a17dc301830f02fe1e04418883f0c2219c44d8804a82ff0b4c16680850c060c3c2fb82d3008a15243388c910f0a217431a804b85da012c14b828b129902161698045010a1aa433887b3059a214c16684bf02fe1f7c08380c510ba18d4577810710ba216431a84bf14522eec18b85a3196a0a6432b83530fc605f46774aef884e1dac3b889430dee10e423c8a3918c505fe3c2854908ba0e5c2fa89bf0c7e21740bf8859196a2ba442b47b385a6011433886110d5202142a48781187a1ecc419845d072e17d431f89b102fe20ec65a883915d3159c55a47b3820e26c4083883b107e208c25f8a4312f21db437787030f662eec3f085a319760a6465a4adb8ee61af4517c31b031a0d12494c56d14d51aa616980450a921b7c56d867085a701142a482d30fa6118c37e8521945e1f0a169c0450f7e24a464a87bd053e1aa43ec85210faa1f7404287d105a618d43ed85f70ace1f5c55ac5310b462f8a169c7d10a9217d422e87d70f9e13dc2d1842705a61b6c3b58bba85a71f343bb85f70c060b4c3ed830f052e0a2c176894d93de2ad404046a98fba01143de85490f7e24a464a82990c7e17d422e87cf0fa20b4c35446c7863e16ac31445218f7e1b1c3e887dd008a1ef43e68777010a15244948c9505320a3c14b828b0fb21eec040894d0fb618d44df845d0fae1f3c2908603061e0bb44f78ab582d60d42290c4270b460a7c25f8a1717762cc434a87370ed61b6c29085bf0aba147430f81c3160925363ee87d1097e17dc2b68a6b0eb2260c31385a30fad1b1e3e887dd008a1ef43bb8549072e1efc4948c9505a61aa43e7845d02fe17d2354c29f097e109c50b86950dc61c0c3ac894d0fb618d43548479090e2cb431046a988721364157817d160a0d52169c7cd0eee15242fb86030fb60c3c31a804a83070f942124045821a1f4402280850a920e643ee81830fb627143e984bf0b6a0adc54f87d513be2dd43dc80b50fa61f441558935056a1eec0e181e30ad21d2c06b87cf084e121c54284390f460b4c37486a9128a1b1c66d8394950b06242438bf88b6b0bfc3e1830b14a606243dc4183821a1f7402280850a9217dc0c187d308c61bf43e187bf063a1f5c4fa876b12a216d43ea81e50a3a157453545b58bee159c63c4183821a1f742fb86090fa21ddc02285b3010a152426781830f9e11742fa83970c8a1efc0bf87d7067a1f542d185311936159c1608b50830712fc0a6897914d22a1416187be829b121425f85f70ebe1c1c3b6860b09aa16d45dd410d830601142d98549021a053444a8ad1124e229c53882ff137e187c1f68a9f08ba24d415a859703aa078c1e6870d147a12c20a6c10d03060114042814d112a2b4448488fd1226109c2428b55056a0adc54f8921038602d4654891a829b152422e85f51212248433087b7072e2b440bf89131236159c298814d056a262c0ea81e30e1905363da88b911da0bf41738801061e06142458ae30bfa26545ab8760821b060c02280850a9204340a6884510a61e145688855020e214422e85f5072e05fc4fec8590cdf215c197c5a313f9053608685f70c12060c02280850a9219bc55a814d14ee0c3c1918ad1065e11742fa89e5056a0d1c10581ef19310cbe4788cab065d2b462a48ada865f1fcc4798185197d05360f281e303aa070c0a682b7065e035c47b871911e90cbe39787190e6505362a482fd05ce0c3c191814d08ba118c19788f2829b07740f281c30bee17d437e814d15a2240c3fd896114512b4638c8ca316692ad62a48887111e2ad40e181e50e32223255ac5a313ca22344fec53116bd19be08685f7030601142a4866f1112109c083888b08c62ad44fe8a230fcd2ad62fa81c303ca2e1a4fec88f15a20ad4187830706462cd461388088cdf1524022808515b617dc33788ff084e288c3fb895785fa19e651e875d13be1d3a337c5f7090a041c450879d11aa255c3fa80c1030a27f418782e717a229dc54f8815038607540f189010ada19e439e8a6b156e26544b0805900a6015c05287590bce10a42618c4116c618a43378219179d27f60c284850bee0c8c5048ab518961d643b184290986260c3858b650c52062c2448c3e92af0bf451e875d13be1cf23aec0e50eb9041e25f81068f67109c577410d808a060c08685b3010a15244ab87b313fa26fc2318ae893fb1ecc49a85491112221c447880901f211742d185f513fa25dc446853117c215a41608c010b7d2ba62a4863514e20bfc4df89d317d60ad430f845d03aa07741f68b9b1543256c2cb47b38a92241c47d88930f66) (ReplayFast.packedGroup 6 0x28845144671856e0ad451e898b016a070c2858bcb152219a64f68a96881b012c54c8083022214840c687c708161984422840d0e8e16d45a485370ad2171439b87391306250c2e3830f05e628f415b898b0a1602d45488bca8b8f21141918b35166e240a2dac5210a7e25da206c9df03aa185c179830f0c060c8c206841993122d22206c5370ad22fd4613418d8222198454c818d081a191420c8bce8b570bcc4ef441982220ad418482f314ba0c3c6138adb16b5103654c863315de10345a4853f0a3a309c2ae85351055103616785370ace20ac42c418d859e044433081c303aa07940ee87491692297440285370ad206345e7863315de1c6442c418d859e044433084cf0d76191418d85b9061e1d04179898b1795044642d82cf1121020e02585b3189a03bc318863d0106148454c866115de2f3c2d58bcb031a04445a4418d8a8a07940cb818d0a8a2f5c28e85850711044624285f70c1e1d8c3858b850ebe1b9c45487650d7a1d643448369151e2eb421b8111018202e42f5899509be142c2618405081a16d44ef875d147a10622dac50b060e0bc418785b50f162114404832314ca085433445b5859e0c6c5178783100a09dc33445ab8bee2f7c25f8c2f0a1603a415c81d503c607940ee84191692262c178830f0b560b3c5a18cd3100916ae2fb884510120c8c5068a351451142e3f182cf0fcd10663a482cf14050f5e299895e87a31bbc22842bd8a6613dc588429b881a063c26f428d8a6613dc555415d81d60ae2041c7d70fba1efc62687c3063a03bc31887db0a4217dc31e87d3009615140ae87d503ca065c04187d114521dac4a88ce481071efc18e85f70f9e1214307875913062bd431486c7097a130c2d48082832f2814108408383ca020c0c6c01b0571020e3e287750f96013c041899f07a20e245eb415d80961f743df8c4d0f8603bc31887db0bee18f43e987c90fa213dc299831d097e28a41c887710ede1bdc392845702030b1429440ef989a151402585f5083209d414d82930a4205240cb837f02ba03bc01781ef0202070c0ea81e303ca06343e487dd0fa21f5c3e187bf0f761d2c3ea8391063a07cc16281f10a6613dc15e83d708b21f3c1468b0087af1f4423587d3131612fc22b85b50de232943ed42bd814a1f143e5836306d20db43e7864908b2035c33287d3089a103425f818f08f230642f18c4a831b15142fa8a9917be19846138b49057a2114402874907ae0d8c1b48bcb08b2035c4c58bcf089a12fc0c6896108f2294c1788aef17b626521ebcc27169213dc2998bdf0722281c29285a907ae15cc285871d0e361a3c369823507b20e721ebc545108a211c4268c27169214cc5ef8391005e17d42ce85ab07ae07d42e381b70d1608cc2ae85710bae21742dc861f0c3a05042728961179d171e3678979011a0e845918bae87af1a0434286bf00da13142168af101190af627b8533072200bc16780f903e607c415e82c110fa220c3a380a5066a2f2c22c898b179e12fc22b893d0df21bc437a89790b521aac38a86d10eda2bd444982f316e60c3c30182db02621594285808d07ae0e722b2c36706da250219ac4f70a660da460e828d974a14320cbc78d0f0a0b3c3bb4149910a1f34167884e81df1514626852108320a4c14d85f5009605740778101038607940a487d50f921f743e887d70f861efc29984f707220c7429487210e4e1c8c38a86f70eda05ec3e9845916221f3a0bdc4bf1452178c228414995322f7c3308c2707222d2429984f7029214a45e587210e4e1c8c22c87150da61bdc3b68bcf15f212fc22884570bc60d6c016810f01f2143428483a3109a211440283670aca1034363899e82930e441b4853309ee171a080cc7b041903be2a28c4d0a421064146829304ea17d402581fb03fa003c00389df0572040405a867115322f7c3308c27072228945da80ef17960bc40cb8149084e0cd40bd84b908a21bc44a189d706c60da428f8b48944b0e4422c844501d22f3c28f84bf12c22234422853309ee03e45124961897e0b3c0c687e314a632045774671820217d43e487dd0fa21f5c3e187bf07220c743388459088a03a43e9851f0f7212fc2da87db12c22bd2338c7c30fba1efc18e8bb501de1f3c18582f1032e052421387db066a05ec25c8c4f08a1171e294810b8e421c9c4a186f713ae042c58044198a8a17d4626804b18c611642e3840308322c7c63b85218ce2148263bc1e5129e147c01283888b8f177c2e385dc963f15142fa8c6308b231340258c7715322f7c5e58c27163e2d2644682cf10ad2c7e1b483910a6613dc5a48c090aba2c7a63bc7c90f9e1f543e887d718ee0da41c8853309ee16745a4855d0bb131de3e487cf0faa1f443eb8369072214cc27b8c0898c71514025826e989b1514025863f053217d400e826f84de17642ee83e5084230fe0398c4c84df171c2ef8c6300e609bc61f4c638b620f142108c4d813a333a20fc41f0fb5171e2ab85c70b62329c0398c3f94c231dc105493b8bee189a274c5d90bba0f9404f8420883f0b3442e401d853213a4105820f003a013c039893b083e16c42ab85de89d30a6465384e9083e0d4c13681fb000e013c5184b5786d22d5a613c88f059e216260fc84b059a20b2600c83b17f30b3442c4bef8e2e1b9c1b480c117dd2f8e22a86f70e5515562cf821b0aa9)) (q (ReplayFast.packedGroup 6 0x1a644a386d3128a0f5c1d1844503de00ec52588208c331a5c3af8699128a24842458cd70c2a246c557897c8c231844137c925199209ba0bfc18d1082011442f82cb112a05fc4928bab04df0a64137417f831a1b943ee846110be21041658895038620040228913121224840bf88210396246c29f851d0a3e27944df855d06c6233c49383910916141624a8ba10c2905fe0c686e50fba0344386846110be2104165889503860a7c022891312420a3c64588cf081614d430c8505123614fc0bf89bf124d14164908535008a244c205890907220a3c0e184f70a521c8439389510da60e8c24a803b06c6141410884470bde11e430a8927093212a4181839f0d97160430f4619924224241478c8b119e0e4442f81ef0582082410581c1007604642f7821304420e8c1aa887b0d960c0c3448b07124d09be2a285f508ba11841374495881614d41ce418d831a217c24a892705fe225432b82cf0fba038c15c81e50c31195e42f846115bd18662248619160912560c68801008a244c24a88210cae0ae45028801008a244c0c684951042195c15c81c30916202c287c9091242217c28783630896117423088cf0fba0e441e58713177a1bbc2f189308a1f13dc607850e940b15c4405c1e51235195e07187dd0106043449288cf0ada1d6a24ac85f05f622540ee82b901c62b7a0c6c9df13161c32022c18d092a210402281db0572038c50287dc808b116448d8045124e18cc250861d1386111c1f4880a808b116450e892510be24240ea82b901c61f7407c892111de23b43da88b9008a195c4674a1d8a8a18f42fa4657872206d422c85670cae0d8c1b3836d088e11e4511854b178e115437886f512a21c9430983d70bfa07bc5e2830e8caf159c299839109ee141c38987170dde1d7c32b4495892a11644d5885f0c82184224aca1d055606340078459160a03b4007845910be0b2c44a86410dfa06b42a28a25092a127c517842309e613340bb817913f629761038352945f01c40238103024928962238c6b09e9288e24a849f0025148e1b681cf0a19063622c870d031a148c4208a1d160a0344510c6e50fb9287642f8ad10c210e0e2b383828a47248448d84f70e1a11643db852301ae0ae42508b0503ba249c5628821124a15a41c1c5311659063638684590a7e1bf444a892111de217c4e185f5124e18f40c68925104228144be827f0fba0344225844906fa0e0c23c8495119e185400885350eca1d84347872d0b7e167450e82b915c928760e18519143a08ca502c53f08b21bf40f5c1050215063629f890903c2147c28e855d0b0e28144208bd113e60ad415c887b112a0c1c05a80250bfa2004510845913ca07ac2fa818d0fb9288647e842709222ada502c53f03c214742c3892510be05fc308c2cb11290e7e477801300221c320bfc53f03c2147c28e83e912fa2424490828f186608440f7801f02fe244c37e8ad108b20e220bfc53f042200ec1b1839f119e102c29a817e873f322c025417f872218441cf85e102fd25f62ae856d0a3a07844104977905a103441a4675918e103448045bb8b7619d24b0ca3d13be1d74386495f87c2108a1e5c4f70a661422118c33105c606f4114413d827a003c00283cd079608c4171495985c20b8c1988228926714d41c888a98dde251c49984548ef70a5c64247778d5629923a0c0c514cd1b5e25f84bd0dad1aee2a08a728d1715f430f46718e461db459a46618bce256428f45c7916e204a2dac569088a278452a409b8136013c1064445839615a466d423d86062baa087c1050096043c60f4111869e0d441458194821f30042068c3c8217020c025852115321984088823d184e0c445a4810b179e10345ef410b8a6a168c5ef8aa707221c84393871512a21b4c37b810b1796111422c8c61021d111623c84a115de17dc2b3860a821f0e4427b853518120e84201810f08ae12e427685070942159c577410b86d2042a206c5350b462fb2188c53f135607944a7840d0a3e1474222877a847b148411e81e306222d2429f850b85721036012851e8623148411e8083022219840258a99081a0c44187441981822a42206c53703c60ad415c82f305e203ac577850b179617dc2b3867317de1d7a188cc2700962a6404181110a6e1984206884506222d6a206c6610c06309c041811100962a6429b832313ea0c463b78725154e2f7a11ec0830a42012c0c6840d047a2d243308aef010604440258a990a6e2f7c6118c26847b198457785f701060444290804b153214fc0f284190a1608f45e882b90622035c5e58a23084e2f7a188c11115de20242b6850b0bee2114441878b10fa1d1c28e851f17be0fa41b18c270b32168c29a85f90722152c5e281ef0a561c84393872318ce2544369876d098e1854046849316c508f629084190a162bbc422830f064616d415c80d7056a1d1c11e83108b6b2f2c6138a09091328d459a423d854a0c8c28e823d03822f7c61381ef01f22cd44be82c888330ae428f851d01d21dea206c04b010614840c681110cc22a643e389351012103413c82810b6a1d1c4ef81d50c2e0bcc5b9830f083221141918603030a220c3c5887d0ad2171c2448c111176168410d84f90c52199c3b745c78e06260c2e345b580962a6404181110f8e102c33088450a4216d45a485690ce20bcc5b9830f030a180c1918bdf097e) (ReplayFast.packedGroup 6 0x2eda00ec643003916965b885a48f6b0d5c4ff478987ee2e4a0cbc53b032d1d565b68bb0883b28fc20e456586ae1592393c3f7144d0e36432838c8e230fe4620454d87e61532303c3f7164511be303846e8dcb0fdc45d46d793d21d52367c3f70dad1b363018cac8d77001c3c445f98c0217e21adc35b178d1aa629a8bd48caf1fbc3f441ab8d7606aa328c531154d186629989548c2b042c459416b80e205aa251c45b0945162e4c28cc4826b2e245d3410d81b62dd2085c5810b15022e408887e810b10a421586510d921b641c98b82808b011447e808b010a031430a8840810b04d444a810b008a23f4484808b020a109c490885f0dca043404188cf124a0cd40428a9f1235021617f82fb05fa0b9c4938821100221ec2b684910109185609a88950116011447e80b501820adc17e8800872f0bfc5f4413590be0b3c045410b8116041408589090116011447e86151082070c15a82b9016a18644938135084e29dc17d82fd10f620841cb88008c33041417f810a826b185442081c3008a23f448489210bde17cc09a461595da022a287c0ad02490e8e1b4861f0c42157423c8b8112a904d615c80b502690dee27b842707220da429482d7989210ea09ac52f135615242a2891b119e249427b8ad30ad2159c4108a19124d045e02689d881ff05f4090403b8722109c27b853306d21434389871b0dde1b4c32e8455074210ec079803b016a048a045c7dd011617c423480ff06f6210207fc5f30be211a428781c312422424467839108ce244c02288fd084e1edc47788ed0f6a22e442f829f05960e8c44a891b03ce075c0f0870d1042029430c80ff008e046c102811d022e02cc1aa835302520c5c4f7887b026a03240658801060a249c24285fd05b61aac37686f90e2210dc57c8c54826b0ac434a869b0d12197416d82d708762dfc10b836b0ca103fe02288fd10be0a7c48484270f6e23bc107828b052e02040cc80ff026a047c40080b50c2918660e181fd03f609b41a981a11002032430ac4870c2325c4158450f919e011447e89091242217c1bd88410746246c282c51f0a3a0fa41c480070977010453a83d78422098c0fd43a3884e13dc29983a286f7233c02288fd0622246c1b4837a872f17f42488ab70aba15c4545408b81161f720aec6530e25022e02287b7072e022c420815d119e152402683b507ae12564ec844d81be078c15c43d7809a28fc2a481e5135e14740cb8c8b056a08fc1a3826301420a720aec08b1082011447e815d06f60d8c1b48abe86f70574484804511fa0e64213892110be0dec15c80b501be10ec37183d70f2e246a1bdc1c303ca246c27b853307ae1c4c286415d9212011447e84271242217c297853f123613dc1b483d70dc61c4c354843a8117242402288fd084e1edc1cb892110be0b2c44a839f02ba0dec4678535011614fc48d84f707470da4226408b924214d4484804511fa0e4421388ed0f6a22e437e89bf0746244c493836306d20dac1b2840b090a246c60c851f12fa12ec6478ac701762b24045437b8b66109c4778549159e01344f38ad10eaa0d8c49389130ef61214647843682bb217c165839f0b6622543db8397008205744678549159e2b441da837b004e1dec212415d90be0b2c1cf8895008a23f4484842712420e440ae8535074614fc48d84f7089b0f5c371871308760f9e157850c87af0e44377894708aa0b141eb43a38dfa26fc4898927092a121462d86cc873f24945d58c4482bb011447e836306d2246c0f38aac808b01140ae86e50fba09be230826e87070e44389871b0dde24cc36984550b3e0e742038bc684df00140708041113205b4081415d84de0574022426f808a078c02280270046112c2308a20836714f44f2418d914e1882022c045031a06cc1cc826f0fba0e0c1cf80e90dc90e7e022818d03660e6413783e6870701140c681b3073209bc3ee83830e1a035458286e512c20bf432b8894870701140c681b3073209bc3ee81d50dc909be23080dd160906ce02288cf0366037402541b3919e1174022899b073e0ae442081b304de0e0c44a439f831a246c02288cf08ba11242568927133611e40e181b304de22541c1884103ba20842b8850e87070b2c42f41b3831a246c022845d089212b4493892109ee0e0a0c6c1b3031a233c22e837d089506360d9818d008a0e8c0f2844d124e14fc4be892112120e4437287dd08c2112c224899b06c60e7a226c4ad089a112428c85f10c390e8e0d9818d008a0e8c49384ad089211841f3c2b914410e8e29f851f06c614742ae892112120e4415c86e50fba1184224899b073f11e428289128367011407480dd144106360228925031a0374041418d808a267442f818d08c209bc56c87dc831b249429f804510be112c22483e709360e7c2bb851d03ca06cc420404590be06344208045124a15140418461036717d41658baa82ff013409383b50366048a022c18d144216cc0bf8801008a244c3db8397121224844778461089611241b184790c22233c58283910a7e125436686cf12a21c1c1d1892712fa1852308c549009a049c3aa809f07690e8e29f89bf06fa22544678189153505fe42f818d10820a7c40080451226242449080b502fe184416586e5112a1f7423080d10e1a0e8c4df89270c320ac21d1c52f0a9214fc467891b0722102c15886950d36))) (q (q (ReplayFast.packedGroup 6 0xf042cc894d126207ea2e5c5a3177d166e2d1858584fe15b45df457b8722114228cc0ef147e22fc471840d11ad10061838bfe87fb15b4306423184620b821d8c5e316b10ebe20688be859f11e458642938ece2cd2115c0df0575089e1b48567086e297c305420586162ffa0cbc467032d03be473840107f603bc10288850c7e15142eb420591ce1514473840107f603bc2eb88ef0c7a236c31888eb0bb6081446f8293102228343ac89830b0a235a102c8e708020fec07785390bae18fc442838f0403079428e41fd85e60ada0cbc1ad1635060e38a861881df157447383c701de042c2bd88ef14d61d644c18197030620c20cbc2930a8a27ac31f888511de18f446d8bd110d62d0c46b4183852615144f5863f0ca904ee02689e881df04ec47383fb0802151407788eb0c6226b44f5888503fa089c41882cf056903be1e483c10c12166c0c180ef1109060e31f85ca81df0f241e086090b3623bc03f8227106207940fd80070572060c0cb80ef0621060e46b81e50a8a01d41fd84010402177431e88db0706234c0d980e3009d04ee47383c9078204ec475859b0306174429d83fd00ea0fec022863d0be2235c46d81ab041e082c1c181d70a32234c1e783af0896034402741838a76172c442884f059620c40f286750a3d04ee47388e302760f1c1e488af030621ac11588850c2e213c15286310c4223bc2a2860313d6235c1c785450b060ff41fd89c7056a0adc10281e3016a110c4698cd50e8a0ec41b488be8c2f08ac4428617044e20c4167c3c1078e0f2418587eb008a15144f5884f04ea235c16787cd0d9e236c0c48a5284570fec2008698830701f4115899910620b8c0c1863914e2052c15b418383060b7a4ccc3fb0802089c44286998a8a26b2077ca3f01dd08ae17682f3071e22120c1c07f00fa0ce209dc8e7078e01fc1e48183021608ac114854507f610044d68885109e16ac09d45af85e60ad20c1c8e707920f040c1859b079201fc1148bd9037a16bc5eb8655106219d629c820b041a174418883a71355195611388848b5f16bc2e545ef85ce30b22e5c53b053227aa2d7c5d10b96082a0c1c8e70472060c4f5863f047223ac2ae888513d618f446d88ef11ae29ac3ac89830b0b2c5c18e884e83071514473413b859620c209bc699026e0be451089ff0b66003402283b700b61614445888f1012209c444813b062e29b43b58715088a22340eb89311886163c2be83390306228a2c2c63512f90ede02282f914420f041e483c71062221447188db109e235c31a84bf081a266431088bf0c8e11e42a489e70f9a031462c8a42826f1a644ff8045026e0e3e41882278596213a09bc33d0b6604ec09b81d71262310c2c7857d0672004c0c1c179093a161209dc05b05f20b8416f813b037a06fc1138225002625842f7894c826f016c3a9833d05f228844ff85b3000e0c5c1c786230c4215742f785f10306111c22483e901ba165c11382e3026e0ce462181c3144a28720c1c55d067a16cc0c186550ce9060e66a83af13b202740c1438f8b6616bc18b805b067a0be451089ff000e12b4257849d071e004c11382e30ab604dc2ae833900e6310c0c181c3143a28141db8a25944a289e41d8bf90fad289619e85a319b614c4389871713061cec31685bf04fe330c25f88169447075c0e98596944318cc25386208b5f09c42d74a1d90720b2c42b4a05867a195632a85310b46281413f8cbd101a186438b873b102e102c52a4a058a6216fc39c8715140a1dec40986191019281641986191059195640d883b197223dc48688c903962a5c29b840b0ca919d648a86751215262616588588d3327fc41f869905d62814449477b8ad2262234cc9ff107e217434c82cb11251a66475800d0d3224640eb853f0a3a016c2d9851f07d216644328c43044e0b8c09b8081123e1dec5818045119a31d4483840d12211a664ff883f11d6016c40f891f088a13dc2b485310e261c5c4a389830e762874449804510ba168c4c4892f0d3128764ff8a19907e2816165885c93ff0bc44ef4989888a14c459e497d85d6287c4f781109263075c4c4469985d623ac02d881f001a09d41408c7512221a645228c928d3322d447487b1062e249c52a840918090cde54b85370e2e1cec20585bc85eb24c466d42918d321a5c4a2875f14fd016e17a822100b60a4409b82e280b70bd402d833692ab168c5af4291801a0a4457e42498492090c2ae81c30a1109062bf897c80b70884006895505ea017c02d801313de0b8c0b98339188609c4120855a933b222c4488881112a1034447499b8b2a1604009497d8b26004a4b8cb3310a9258630f83ed0c41255617a813b149124c62d18b3c919f12fc42948bb90f6068462645d98bba0f942ec48b985422d52459c1e30e91229e23385f4913315c45ab487b8c7e21ea43fc94312a2305243dc29906a912ae255849b168121962ac82de90bf246c18e88569017122c0c484bf18951e262488abc8b1b036c55d457b8b1a15ec5be46cf88ce28722c2c13b08ed10761ac878884cf16141334415975610721cac3590d9d04f6005813c870712142fb860f0eb2260c5dd86ef084e12fc228875f0dce10dc3b1870b164228a412f8a6902ca0fe401684d909aa024432c86c5072a0f4c32f86dd0b461052141c535070509ee141827a8b770fcc2dd47e99912) (ReplayFast.packedGroup 6 0x16260eb8748867312fc5ee413f85be04fc17142238386336a0dec4870312312c2f18a4a82b302ec455413f82e604fa0aac1fd05be0ad406780df037a1d2209cc6310b12188430f849d0af2229202fc2f9019a04e433f82e30446087c19c815502b2017c24e801094eb17dc67585f71505261e25f898694e7180c18743ff89320ffa52fc3170646218452f83831125297e17981fd056a0b7c06780df037a1d1a525c603150a0c3c05a81fc9493212c42c840d10b6160e2c186310c3d0ce60b783388013160400880090da904ee37485e10275291640c8369101928a618e831b1085286e2a28a1a87630ec42294a2595c21f9a511c04d14430df42a083b294370b74107438995fe0e2428d4a0794d2115c1c888c0940b263c41d49ff881a1b524f9c1c3007525363f9894d11cd27be17b880293d71fec3fe840d0fd927a620688f093c72054406840d10390ebe24c83ae93c3084c0e049cd82ca114a4d6c825168620d2496c2ef103d0b3e1678448816702cc496899e9337070c0f2890b09ee14cc1b48a0705190b5e213836905ae19424ccc53f0a8a242c328890e8bdb194439285ec932b03245f2418f906a20b441987e1097e063a4c7c977107925f60ea81e30e9d25ee0ea81e30e8d25760ea81e30ea124fe0ea81e30e791bce15b89df019e037c39e45d18ffe246454281e5127d05ee4c186ef15ea23340bd89068327037c15c411f8082036408f417b872205ea08fc11f032617422fdc6290d8e16a4372440589ee0da45c0850c831f0e440c484870de6239a0c0c5f7097e2c344ca85fb0ec606040c7870b133e101426a495988c223c24aac39118d925363fd83910fd923be0c48c7e91d718a431685f7097e241a34cc4870d31239e25f8c0a805b00b40188b010f39238e3fa8b430fc9237e4838b4310f1236e25f842707061ffc46689190312121c1b48c0d09b1202e2fb880a91af12fc59b897b14d122fe25f88be91a7109c3b5877112861bdc60d48bf884e213a457c13902a9221615c81e3160921ae2018bb8909f032454245f3903e0c043ff40138012004c2f947f188060e723f5c56d15611f36020804d16091d9e0d4819901011d0625783888b2307842c845f380221d2a2e8c19f0101146617b861e809301240cf81268a272e7c58644dd838609d410544d7893a12bc5a0449b890e135a1ffc4a9079d0fee24d801087ab002400880130e790f3e008800900261d3a1e4c0110026002439943c78c3227b43a043c1912a190448943b7953a249a1d7c4a911450e9e2508148871b144c30e404f809e25f21bfc04f16050c66027899a8483013c120405b809e016a088c04f02210656027819485bb013c1bf4009809e0022008c04f00210a2602782888027013c0094239809e278a0cdc04f033508a6027895c832f013c4f74081809e02020a4c4470892286c5e4413b928a141a08ac09d0142083a077c5430be902ce26c83d509b901fe256849909521faa03ec5451239013e46b807f11b601f4027814880fb0c644758633008a03bc1fd83ff08ce01f450a84ed117e14fc471847909420e4446f88d3154a0da42138c5c80ff238c46b804501de103445f804b00fb1524234813a80c318644f085bc809f013c46b831911d618d4471804501de01f451f819700c101f63e6831911d618d430f82ff192101d638a8444809f0c64475863501de16cc1e483c1009e08f42cb8beb0ba20c64475863511ae14fc471804501de285451f8061875e236a027c04f00fe01f419d404f863223ac31a88310ece01141148713009e14fc64887cd142a146446d404f80ea03bc18c88eb0c6a0f044188767067a0edc11c800500c20bb4427855d11c616cc1e488df0b2e14c427b8cdb051e08f40e1820b06aa0824124854914f6013c16e8115016508e6077831911d618d44188767067a0edc1c682ed109e157447183c700fa0f241e7813f05c6256411d8239139a082c1aa820911be15242f98a7b003e22fc225861911a508a61c68983128e0c6447588310ece0bb4471804501de08a416f8317074e235c53688db142a17421d3c8e3008a03bc29f87f084530c64475863505da213c41888e3008a03bc03f83c9045208ec11c89cd0fe2082a1c6c31911d618d4176884f0782188441880ef0b660f1c03e83c9001e001c09b8a23027e0b8c11085970a7e147c4df820d08820e9c1c6484f863203bc1e3807f00fa07ec35b800f026e04fc17148318c6a2046176861e8fe3237c2a48aa5117e0e4446b4767863223ac17980ef0b660f241e08bd1056a07942cb46678b42199a34cc427019210e233aca9f126a165a32ac1a10ead18f60f1822a8c2f254458645db8ca2252430c45d7881614d4242898e86330c64442860901de16cc1e483c10bae176c46f853f03ca14744f985988bb703bc47180450bee175c18c88850ace1c6453581c30eb229dc4c1886b13ea0c8c42745d7808a238c2e88319110a175c46d8641032d175e46b80ef0706103446988bf08c2152409d45d199221f321c7c5f700890c660778319102209fc2e888df11c614c44aa804486330e3c42785d111be03bc2b38bd110d60c642fe860d0eb2260c077804513ea238a2e8c38f03ca213c077833d0c120ae402288e30bee0c744fa85d1056a1dac5e8830712a221ac3f88a0911a6038c0a445d18a7e03bc2d9807f0792)) (q (ReplayFast.packedGroup 6 0x180c26e881684ab005c42a846911fe060441b815110e207b448588c511e6109c30182a5121a04061c8853309ee1b6c5f18721020107b629f81e50d7605fc507874e837b242c27b86528303005c42a82cb111505fe29f84ba82a30bcc059c9df132211343a7404382a203f200bc0b3002e11843a98181147e01342a48029159e0ed402185b306ee17242ea85cf1462083c50186b701a2156c22483fb02fd060605980170302211444484bf111e11844498881072206f458b82c308ae1bc44a881ed059d06f625f88930ed61dc44a886f70e16115c07981bd03db037451241bd88922fcc09041818166005c4448461138e1d4c014899c8167005c059817b81c611843a982b701fa11240a8ca3f009a15240bf8151024d02ce059801702f620fc411831d106a2c5c3b5895108c2202c3f080dd059d05ee16580170166118442c8181147e05ea0c0c01710b202cc3a984610c8a1514137817b009a0ed451085c90baa173c645820f03da092c35b80d10ab61124255817e82f7214c25f885d0bee2134423878310960e4447787e301ba112423c84ab161a152c3ac8181063e05ea059c017016611844e387530052281409cc0e301f904ce4f587f481fb0ae40f288848167005c23089c70ea600a416588590143216c429840d109500a6230804d0a922b3c1da83770141005e00b888710a20c7401488fb016620cc4788b170ed62544115880b0fe6036c1838813141a253c47a40b3802e28444434017805206f40148017147e11a402685490c8a09dc07e8383016620d207ec549009a11a451f883f01671d4c22683b513b2173c10040a78596214a00bc139005202cc18e827701fa17dc2428383161a1e7445088d5118620d453a87590ebe1d843b184c30d12260c373870b0c520a6c09987f5060e0bc440a830f12060a9416d86c70b5217ec5328b770e4e1fa42ba836507be085c05380170c9104ce2fb8485161a1d644c186290ec61c2c3b286bd070622843ce8189068a137c12a87270b52240a07ec0b3107e241c21384bf119a23a445a831d05260c3c46f8603054a235c5a7877311a603ec07e86ab090e11ec53282db0aa604cc33b8aca8527109c25f858d11b6140c2e84139805204e40dec8930706222209cc02904ee06f409c427780520b2c05941bd8706063e3798834827320fc4ef863d13221d32059c85d0706214a014c0290272221c0c7831d11a222743cc88f1097e0b2c419830b05e60c243f9830f1026062430182a51686294c3b9877104fa09dc355870b14ca0b6c10d812b0165063e0148139110e08ac1658832827306f40c78139005211a44448881097e0a4c41382f316e621842438a5f11a62cda149c4bf11020a4c3f389950722223a149c29f05f22184301899d084e22042d985450c62223c1c888e70de21b6c27b888d149e2bfc5bd87410a35063e0c781bd8272271c4448753133a067e0268549159e0ed41f080a1884a01cc0508ccd0229063e09c846911122204213899d0c62160c447888d0a660e8a09cc13900520c740cf81890596063c4e38387037a0bcc18484bf061e2054482890304fe0a4a26ec27f0ad22fd20c7c31d03120b2c2438469031e06f41798309097e0c3c40a879d1142230c30182a509ae24143188903062224043d986af0e0e1db453284df0d8e13720cfc13900520c742c489c70ea60b2c0cf87f50fc21ff43fd82f316de09fc206830f14a61fb446b817d009a301a0cfc9c706160be42868835061e01342a48acf11ae0ed407983e1084a067c092458988d20b2c286830b05e61fd447187710dee2532286c7e1106a20b417c89ad0ee21bdc4738391107504e6014831d0272277c4c8863d17fe1cc40de84bf0e7904e6014831d02720b2c0c789c7070f20f441d883514da269c4c3418f828211a40c7883a827300a418e8139138e0e1c41d87e1107a1d4c41a8a05097e29b40268549159e1dc41da86f707c21094534819f180d04e623482cb0fc204e4502422b93be26443a8895d0455137610d872689af09fc3878a9a890724fc15d4387859600a202fc3f907ee18b2024c1ef09b900a642288510052208c45285b91452233c0de4029908a2144014880500be271c42d827f10a622fc3f1804910ae216409bc5a30ef5012642989c70a7e1d4c09b804d1426067c02480cd145d017e428846910a6212c45f87e3026e215c0e5805e826f212c4288859081a0e4442d88e70b0625e417c876d19d1017e1b4885909ee0e44299850d174a239a02ec1e70b1100a6428884500521f8c45f8852805300a402e8857138e216c42888450c12017c1c38749026e0c3c51486030542214c4b884270ed61b6c27b8858870f010406c816d82da040c091424b83be074c3a4405f938e216c422805f019a0c3c514860310a625c425f88d70ee203cc3858123024201340be8c111095017629f859080532144422884d108e1e0c2348853109612fc213884f0fc60c344558a4910ae00a4187860305422d0c3b588d312861b6c241847b1526032c05d8b94805311a4429830d1492016c02f87490082036402e824b0052135c1c385950c4522ae4228853084e12fc42787e308d2212c42688470f06070c0f081df03a6215c3a480a500be0c3c30182a116861dcc3b588d30d3a1b6c241847b0562032c5ca48a585e6277c0fe844d019e1d2233fc1d51165) (ReplayFast.packedGroup 6 0x168c29a8391046e067c30186e30e261cdc18784270a6a02440ff89ef0745029e0538834822f0a6c367846708620cf40a1814502a2232408b88ca82a31524026875309290516367846703ca14fc0dc8c8b0a3a1d4c02689af04c62a7c1da823f08360a7208bc14305360514233844d08621d4c0a88427022e212c46688c702fe13dc3018b291669045e2a4811682a3230c48385491429050e14d86cf08620cf41cc818f084e06e40c387a9115a247448a853706d2064448f8205126a1fec40d8cb90ad2050c2838511172e17840e18b510572169c05a8a930dc61bb437489830d7a1cb431581510b8a101c303419186d222b447087a9084e0cf42fb819b03761fec6348cb9060e0ada0c3c43105360e640dc86cf030e064442d41b983ca14fc285826883230a6c3678467122e0da401d81c30322248c2d782b9061e02d430182a50e89064648b8369084e17dc0cd819103722e345ff418787220e6414d8467086214d42d1819f0e6e11341348145046e180c187826112320bcc4c8818684c314d401d81ff03860fec15a42378a6a0e444fa82370ede215c3928650828b17dc0a24191941a15c43af87170c3105164fa876b12a203344b689290289063e1cc82ab0d9e10c40c78905120614d4226826904c21cdc0c8898305e62cd4187426983ca14fc3cb4261920a168c48081ff032224d440a424b80360a6c19e87bf0a421f5c041804b0fb21f2429a87d10722067c38982370bee180c3ed87c10c662f442d783110f76070c23d423793ea30943b882c50dee2c0210cc047024d07fe13f8bfc8323241c48080cd1209024627b836907ce2a4a028c391084e17dc00d829b099e168c29a882b0bf201440cf8b310ad619f435c87370eb2131c4b6827b068a170c048819082871c7438d86bd0cba0d1421d8143086d06ee05a80db0f121fea0dcc9170ffa0da40cdc491173e25b20c3c72f0b5621ca0bfc86705e626444ef86d482a3061c0a841558ad22d4a0a8c27d0689033629880cc828b1fe4200881882470d641ae852481b3109c2bd40cd8ace20aa058c08104e21772028c5f70a6a27d4415876b0ad6157c4a886bf08fe183a00dc29b067a0c74028801b0a42208c42e86cf08ce285442d85490a7e212c42b885910a600ec15782d6815f14cc1bd401b86360144187833f06820c7418b829b08620cf430485210f0a1b3c233885b0036051405880af019a01344258859067e0c74197853510be20ac0f08cb6819b083c093819b03460984143831505bd02be21880b10c1227f402e81e1015e033418a82e081630514106804102a9006e18e84670f0a182418b833d003607fc06c81270246066c0d1826905ca0b7c058824b062903660dd80230e921adc05782e480370c74218801b0d9e216c06c815104060556026879713f90546367885b08ce1e14093819b04c608440a2c8590a7e19ba06cc6cf10b6001c42c817f0cdd006e18e86cf10b6211c3c185f706420c5c218833d016a006c06c8203009a212c3cb88570ace30a429b836914d6103c2038b5f0ebe1c443738a5681b30c74367885b0c120c5c19e88590d6e0cbc42f853f0a3a084452082df047e0c5200dc0b50c12036400d87e30922183c3b2875f0cf61c5c0a2812902a2152429f884b10ae21642b3861882a3084417082e5046e0c520a3c83b1006166c41e412f879a2c92028c31d062e014451487bf10ba0bcc0aa40a987222c045f3852a80a30bbc19f831d053617dc0a88a290f06213442380a90386079433f8857014a033c50685710eca1a343478051046604bc3f182f1034622ba097c5f706420c7c248805700b2014c5a5864b09f608640dc899f085225d2054c34105720c74423884d0f0617dc190831f0536133c05a80db01be033c3f18749092206d430787590eca1d7c4c1867b0dce051c0a28b0b00ae01640298b4b0cda192c380842b025e02a44cf84c908e225d2255c1e30e6111ee44f87d487f70bcc49642ef863a0fec51482ef10090fee1fd82b5132207740ea81e30dfd0fee18d87c117a21eea14dc29b07bf0cf400b87d3067a2f3a1c3c9a718210a6e19e829b070e005c3ed833d15dd0e1e19e801705f20d961c187d085f30cf40f542d18c2e1c1214dc1eb05350b3e0f181d500290afe06980e500290a6e02180170f7a1f4c14d80b50106043402587d90f721f240c4848715361c144a1843f15220d8c3ea81e515590a6e0a887d30106043402582b70fb21ee43e483090312121c26b87ba852707540f1874a821b0c2c15b830b13be043213bc25b0a4d09562ca88a284031f0c155810f01060b420dec0830fb1060631484c30e21054618e87be8087005c1558520802f011400b8151030220dc0718461016611243a9804282a3005c0a889110bee222c42a831d11e6060441b88ff084e08043ac875f13061b9c13b890d0ea627d44878545037a1fdc24888f3084e10dc12a8363159906f606d858d057221c40f282a5037909de2fb88f304021d642348255121908060598b0d14d612442ae8b8b0ada2834487890b0a8a080212ac8c5072223cc21388550dde251c5808999057e0b14080899b0a0a242a0f6c00702fd054600b8151030220dc23089c70ea600a409c419f8b46251c4c184da82a3005c4458855063a09544e38753121e24340cf88c50a6a060441b8151016607b443883091216))))) (q (q (q (ReplayFast.packedGroup 6 0x26fc4e3839f04de2414297853f00fa216c46588e50f5a04e41498b05122e052427b8391107a243c05a80d10952126414f84bf002a2de40da854b06ce207408583030c3d0d9e0e589f905620d9c1b6869506b60f421c2c0d701f90d860d9854114460e140eb836084ab095440443af8ae608d41ee851084831bbc4c183b0831b14fc0c684db04822854290418d86fa29644f2857d031a0ebc22744db91022254445832509b6223a286c6031721142e2c9857f1145010e319804289bf17f432942558b02095226ec70712fd135e51f888085e3051426b41db85e21f9a0dcc2b5147a25ea0a2c1b9110e038c230801703b6051444841db89ba076c44644dd8372137c44341db802e076c44981b9110e159c26e401f803e05b20edc1b9110e038c4cb80168373005c0dc81da863b0e0c02241db88620544446888103b6005c2338889057227cc44741db802e02d444688950d9e222444782d7112106e621881b9112a222421384cf158614f43e38893129e02d406d80cf01be1f9c3a3849103b62c3428f875f06c60c7226ec88f08ce13743af871701c60ae422581c306c6137c4e5888c89bf038c4a744dd94d6225225dc6c10dc1016e02d87ba88ff12fc22b4163864e0b6c0b1862a82ab167c0aa43e7832e219218ac53f071108060288adc831b070c1f381d7111a0634100854508b2223c448889503fe1c6444942019116005c23f8827040222520c6c47f031a0f9c0e9852101ba118418a82910be90f9e23f80230e8e0344290418d831a0c9644880830d9e005a12cc32505b2096431442918c66005a0c6c47f104e008c0e184bb03c2074c3a380d101aa1f9c02588810f86223405a82910886116444583e7112608040c64291911a14dc44784dd1126159c1698291186d13760ff888b112a136e20688888977008c25d81d70e8e034426bc1eb0f8512ee404847f104e070c25d44c9888a252432844bb816a223444784450e3a1a74158829f108912561e183cd0b2d11fe06b897a88f727b454944718942111a226c7c70c3d1076313862d04a6300a20bc0510c6a2022016c01f00591016071845b024d0ffe4a88ae287f7159c47a43e78ace1d6a1ebc54910190e9e2b883a583960f2a1d1c1cb05a50e5e0f78236870f09b40fd410b821618542bc881c870303044b34009901a1654004437b853e0a84421435d879e15e44874359894a276a1a2ca9306830e9406c433f91aa0cfa16ec2dd12a50cfe450879d133d0c865b385f711d10a9e153821714c90c7e02d8732863b1b9c21e431b88fe2e3a184c00b00061d2a130c53104c10bd60f281b28483090417a43078eba28f44ef875085c7156417142f588b207fa149c633074d092e0e580a6847f197c36e8416833703ac06b874e82ab13f42924147931603ac3a6405185f201420a1c0eb01ae0052066c1050105029e2b88ad48123168c29a852480a3029c19e815502f6066c066853f0ea6005c3678a151446024429f81470596014450c81430b4614d42c2882b049620120a3c53f106a208c41e883f105a0c7429a8391033e1d642fb883d0a6a18341258146819b0334053815503360cf400b817b03fe2862066c0a7143a029c0aa819b047e262419e80170d9e0334028423f867a05ec41c8017047e20fc0ffc633094207fc0a4423f8d9e20ec066883c8337066c00d8a108337029c00d883282f7119c00b4155814e0cf4290410d81aa039c3a540a7814e043419e817a828b05fc5628884821b006c053833d10a20c7400b822b0d9e051447c88f511ee14c406688fb05e60c241878813197a0552053c2ab00361f3c3df831d021a1f5c05387db138e0a4c3ec87c10c06066c3e987d100960bd20cdc23f03fe1f543e4819b0fa1029e3df831d037a17dc3eb80cd0faa079429f82b903661f4405387c903de0e4429a8c24821b1efc18e845908ba1f4c3e887c9097e0c1c3ed810d0f72062414987c116860e1c0de42938b5e07f406b8292860f11643e987d1162e202c3b587b912a203a415b83070f7628344a787d485eb10343e442ef806200bc29440bd8ade141a042c4270109006605e801885cb14cc20241ed83ce07b213fc56104fd0b8631c839680330db400c42df8a6a308a15fc53105e9018629a8060853700c420e415188d20542143c35d172909fe302855484fb14c42da411f8006047a13dc4a107fd09a617f89de84cf19044534263808e0822130c9f509ee305a125c55d0c49090631981ff062108fe319853f03fe0c4450a87bc846f14fc0f281ab013508163198a3f119107fe2a489c483770b3442541b793be0afc15b419b93ea2604328408b8b1e022a004c80d063200220c8c4a51519063e1e28266830f235421383f507f20fdc598417f88ce314a08bc1b703ed015e1ab835d0a0d00fe2ee85df0af216c200cc057039a00fc00c8b4680370cf40f5801a814f30ec04d402d87ae30e200dc24b00360a6c367811700a200b4048c9891075014641e82cb10b500b600d824b022e0a6c3678467067a024429f89c30bea1d4c0168143009a2b3c1da8381083613ac27384e3024a049c01a8171015a040c4fb847700f624c45188241053900b600d8a190bee27d43b787250ee21bdc05385a30a6a0364091802d07ee0142048c29b143a033450c8a15012215240a1c84b059620b2048ca1d019a286414d8633014e) (q (ReplayFast.packedGroup 6 0x20ec3fd806d123a1eac076837f052e06641a88635123e04e43b2869d16aa0ac448a81c30a7e24c428f83e707d21662076c34d0ece06640fc8225025e16b413940d588c20cc40cb8767145d025600e883b01aa1fec0ca818b0e6603b411081d9123e118442c82cb053e223c174828f03a62bf449089f1012e025457089690eae04943ac81ef062e03cc34f82c883b30bdc1488620832b03840c2418b81a206163eb80e780da247400e810f1241035607380d5063d02c62a38299069e0d540588a31070e083a058c16f01320eac05840c7853215142fa887b069e031c0b78197010209b41388a1b0bba0eac1d8406d80da16cc03e85f502fe28fc0fd417f803a289a063c07300e202646668a1a80db0e7c1af405988c217d200ec01d092500f630189a0803f17f41fe881a803b2484481801f123a007417d881b05fe247c17e87fb05ce21d442c8323007a243409c8a35162d00f642c801d05ce21d401e890305f6206c17f891f003e247417e87fb11c222b43d4806d11ee116c02c406d864615b42fe82a50922109c50489750a262a241e88ab70eb2131409680c70d122994153821b000225041b7850080b306b420280e304ce009e15c844b004e145c1d48b04807b007417f891f0fae248442c82e710ea0c8c48185fd05fa1fec01e890d091612fc0c28c4a807b007417e87fb05fe247c17388750bfa0bec40d801f123a15b448187d717c223dc490864108b217d442c83230bfa15b43eb80f9054a238445687a914d62a241e887590ec21314263812d0d3e1a244c18ca114ca0a9c12c81f704361a04342853f009603f435f864900da245446480b500b207341b8803d0c9d007e00f890d0c8603343eb85b3003a0b9c43a82ff123e17f417d881b05fa1fec42c817f01ee099c48a88c9124214bc19180870922226200fc0cd0fae0074173887505fe247c17d881b10b218fc481801f08c20c7447b401f8bea011429c8323003e24520c0c497079100762a5801d123a062c481890d0302206c15a82b7038602d429188f715a2232408cc47b113d00761a5818b121a2b1446489030302206c1b48119123e15c415a82b7038602d454986e9128a1444297801c8233062c486811906b229c430f849703b1062e0ca81050316136a0ecc5790791062e0c0881b0ad20654082852311ee07a43fd82b50386062c02588c8831719a420c41198302206c08c83170c6a1904490891f121a007c4814181832a046418b833d115a1ea41ee81d911ee03040fe891f0452124410e84350c82159c490890d10fe26d40c287050ed60dbc625818b08fa060210ec1d911ee0f740fe891f09220464114822d032a0c5c42c88e1115a1eac26e890312422bec07c84270702065c37186e710ea1a7c34486ef0ebe0a946508a430ca60b6430984c509f613e412b821d0ade0efa0fec19503b223dc1ee863509ba0644538861f092e16041e4414b83fa16bc199814b05c608c21a5c52311ed07664c581d91136149c15d42298bee24820cac47f0fad046629188f70a861eac08c87d7032a0d2c1bf8111033a13a20cac1190fae148c47b85430f5610b40ca822909d31fec26ec4dd124110b61a782b50232148c47b854303c607543998a3d00f601cc27481b08233150c3d58767051610b415d80df019e0464500873287bb0f743fd45438a46150a2aac1e30aa703ac15d454b953e24522a1c8f706a218d448f84e9121a14b64908383120507a651e875d03d11376481890d169a061424386e709b9149e07587328a470ad415b8023131607a2274c6411242006c44744db81062472249c92100a2223a23fc2b5085b0adc4c8802303d3277c39941d983d2076439943dd947a226c5ce8b5d0e650f4616d89730c19007600e86fc852318d4148439f80a201121b3c11d14c213a20fdc5b30f5617c4022890300a20c9414c801d121a07ec0418461008e047447b8353032e0e0c1d8891f04e200fc2d883c5084107ee14c8a31041e07ec530826d09d20d4a00ec26700390a4e2b385370a0d080e301821b0ccd074615086030ca504e62458c4682570d541a781a9032d04561b3862f0bce2cba085c60305b62994095812d0c9903de2a18a2c803f334c58b4005960a112c002801e817b2c5c3b5895115c1021e19e8087021602f421a863f176626142c580f7067a11841cf8b170ea61dac3b889510dee00a4465839108fe03cc62f8ae10ff902f619e8461073e28fc2fa826f0a5e151429f807d02722c143d7885b1246232c45888e50f5a241448b839109ee20f405a80dd01a217dc14f87fd002a06d408a81d10e521c8434e87150db60ac429181c3017a07042d485630426198a0e8c29f0bee13dc1c885f50a5e14942d48203085e10b42b289f90396073c0e880bd06b61c5c2498af6840717dc08040bd885e10b41ad85650179045629781ef03f2080c5cd8767180d042e19e8cc111f228fc14c85450d9e042c2ec85dd084201cc08a80471999042e51f86cf11e6167447888fb11fa23ac3b5895111fa151446088f717da14cc47a8a6b031e15741c440878c6a28fc085885111f2230447b82990a8a1b3c47e808711e623c425f839105260bb443686030762167431787710ede1bdc3928451140e179c162852c8763176427485dd06a62c74210436796c218ba149c34f06aa1d9c13884e8821718d451f833d08c2) (ReplayFast.packedGroup 6 0x1d3c01b870d00021cf4206804b0da9007e006800b0006007c233874b00de01e403b8459137a0be43a3864108c61cf43c2803700460b3439f401f801a000c005801f006e00ac006800300162b4437e86d50a7e000439e872f071600840ff870d0e9a111c32885670bee11e45734037803a1eba01ac369090a089c09d84368057000c015801d00de00e401980350f26152436b8469009500d6015879f001a000c005874f003a1ebc3db840d0f5500ae00e87af001a000c005879f005600d400fc01f0e8d00d622c849f078601dc32084cd088e0f84276402b8f0a0034001800b0ea20084231846706120be43c6864100460b343c0402385f21e343c280f90f2600dc019878f0f2a00ac18889cf00021e9c3be833506d215a40e681c505061862010c00d0016000c3a88785006600d4010878d13f62b4437e83090f2614fc00087a70d520cd405a80c50182070c3c08ad70e610086006800b0006007e028870c803b1edc028878d0a8a00dc01989b280030e7c4478001012a206c036817f120624341338021016a007c47b801d1076081403e8191122a072c08c4021803a20ec00f88f7000201b44868021094e1fec0648479073e223c0bf8267012a14bc42c881b053e081403e8191122a072c1b4856918fa27e2010c06d121a0e7c44780010c7607e40bf81ad136e099c09383ad013a18741f285cd0845007e036890d000207e4250844900da24340fc839f111e000431d817f035a128427884b9012a206c00e883b016a007c02281810c42245417681cb10ea0a841588695130600f442c401f82fe0384036890d03f20e7c4478001035a12844db8021003e099a010c00100da24340fc8470803f01b4486839f111e18ec1f0838d071500060fc839f111e05fc036890d003a20ec45687a9123e000447b826703f6216449084a3053e17dc3fd8191030a01f41378915000a19cc05a80d10eb21d94399868913061a740da82b116aa073c40d82e910ea0c8c5b2850d05b60b642d0812d0d0d000648f839f111e05fc036890d04ce14bc0108403004621d42fe801f000209d42e9891d1566159c051401f8bfa07ec0bf806d121a0e7c44782670c1a28243fd801f0602247440d85390ae22452000c39f111e01b4486817f035a02f41a9801d107607ec1cf888f03f2008c43a87590d3e1d9434e85fd05420c5c34482d90002206c18087fb01921e244814001862e007441d82a102fe0e7c447806d121a06b445687a9042a085c07880b5019602ec090800101e61a1442c8117059103c600e883b1172028e0c88914804707ec0bf806d121a0e7c4478267017a10c400e883b03f206b43d582eb05d21fec40d84910192008c1a98229032e183c42c809d0eca0a7c4fd81270d3a2d54056891503da03c2011c4030a5e09d42e987eb1239008648f817f00da24341cf888f04ce02f421881f9035a13d427984790972008452e83170452183c51b8920804302f4036890d02fe0e7c44781ad03f213d4279847303f600743d589fb024e05dc056815301e212d4011802107da07f4189828906a6028c123826b010107f6036890d02fe0e7c44781ad03f202f427989fb02ee1eac0fe83530146065a0fec39f111e1eac1bf41fb82fe0e7c44780bd00da24340d687ab06aa0dfc0d6835106aa099c0ba820713f507e6036890d08ce05fa0fbc2ed02560d4414b8196832305fc036890d017a119c4d54185817a28fc0bf418180da2434250817f08b624aa00fc2eb0602007c43a413f8bfa0ff2073c2710b610256036890d0c7601b4486830303d2064404a40bd80da24343208492812b0604310406d830a025403684cf003a20ec42c82cb111e04fc0268469147e00a405e88f7123e12cc49081270bee02d4073413f90b2025423c806d123a232409f88f703ee247c4818921067217dc50b870283ef232409f88f710b2133c05e8903008a007441d82cb111e025423c806d123a1eac25f833911a61c1401e894310ea1a6402787fa827f232400e883b10b20b2c447809508f201b448e84611242240c25f833903ee1c0c48f8983137e12b42548499007a14fc1e48875000a20c417680d10ab204fa0fbc01d10762164165888f124217dc036891d0816025423c84bf0672264c381855d0ace15b44c18915103600f40f081f710e900a63a9802883ef0a3c17487ab048a087c3b387570d6e098c0cb41e986061b2a04ac095030906562a485f4812b065447b809508c211220cac4cf003a20ec249852d123e02f406a890310ea28e43fd86990dc6260c0228a6f10b1062e4f38016825f117c5114095812a0612076c35506a20a540cb40959206025447b831d123e03b451f88c9012a23dc267801701aa1884490885910ea0c1425f87fb007a121c46940ed812a23dc0c284cf017a247c05a838f01cf2ae448140bd8c6a005a04ac903030a0254464875300da133c0144095812a21d4036891d017a2454073891f0bfa19cc3b1870b030a03743fd848b06722482073c0bd09260e6431a80e70fae11840a440bd830a025443a80dd0ff611841cf853f111e26fc0228859123e0c8c05e4095812a061206ac2ed0c6a188204ac0e101a2037404a80b510b21ccc3fd881b00da247400e883b0f560b2c14f888f08c2248406a80ed05da247c24581390eca1d8c34e870b16aa24541b0890306722322076c81b003a))) (q (q (ReplayFast.packedGroup 6 0x1f409d8a3f118a006c2fb800f106e056c487854500b223cc47f80c90f11056e00d82df11fd01f600d85f700f904ee3e9800f0dbd04ae1b4843d0bce0a4a08dc28f05f60d3a08ac00d03c2161c29d851c801b0034007883682170f4c1ba84bb0825036e0d4821880f30b9c03c40cb853201e2059c4f702ba0f2a02ac7190001003642a800d0166015205dc37d009a06cc0eb81e7141600e2059c0b30b6602c418b8545147e17d4165888b0532259453c835306ce00d202ac0b3102e003406d890b008a23fc00d85f7121e15b45358759130600045ac84c50b461d94347869d128e1d7c194832b053e0b0408582b1022a006c2b688d90f42109c06580bb0df62b2427f87690502015411a410b83860abc00088ff003601142fb853f121e0a7c2d1810b022b23cc01488c50a6a29f2085c6e7084e198437d400d8036205c006890f0ada013a06dc1cb0036243c00087191225013e02285f714d61d644c189f50001003616687d30596222c00d85b30a8a18fc14c808701ee016406d810b1216063c1c4855d0aee00343fb81a1009e0d4c07383b082170b2c44582cd0fa618fc07b854500b2036c47f8427118a0a7c00d8571001a1fdc02788710bfa040400040db839604ac48540b3859a1f4a03ec01b001e20dc05886730eb2251c4c182cb078227d41608b2a802f0da43a2400f80fa1f4c05980010216003c03e87d312fa0ae406d890f016215142fa811b1466005a06dc07d0fa6042c007897d0572038c479801b01b61fdc24880070c1216cc08a853f0f2e322c51f83470c890456479807d0fa6006c48581510ace23146078618821701f43e9810b141e064c3a7410b80020794485801b0216070c38c804482170794485801b021615c40ee8816821701f43e980b111fe243c00080f7118a0e4429984f70386142438989470a4a167403e87d3121e02c407b8545002e0b9c14c83b081630f7c2c5407d800201f448580b105f2222c4ab87f703ca006c479853f122617dc28e855d17c223fa03ec01b122617dc05888f305f2222c4ab87f711fe0e04374894500fa0bec5f08571102d01f6445801b056a070c66b890f0b1601f2058c0b11216000408289130216020c487410b8b46006c2b38051111617dc3d088d902160b9c17d832f14d60b4c1878817050209e43ac81c5128e260c59589f50a1a2d640fa81691629042e4ef810a8163000405888ff08ba23141c8810500360c440f2823710aa07bc1ef888b0782162c53b85f70a6a0c3c1918c2481630bd4058819b129d02c647f891300a2222c00088c50722006c2fb81050bde0c3c29f85f510aa18fc05883230a6a0e5c612401b803604461cf888a8037244400d883705fe02cc09d8115003620dc48882ff0c6a04442fa82b50c3e258428a89c704d224d40858aa0822304ec08a801b106e2444088895b02b60bfc31a80810c3e258433a415b822211aa0a9c17906a1044609d8443022104ee00d88370f36244208ac01b106e244417f86788223006c41b89d31221042e4c5874f12fa154a078c2a7021503b617680788037244407688f301e21f1c00d83b681e303b447980f100360112078c0ed122201144798111111603c448588ff022a035418782a1147e23143108303060a205c3fb81cb019228ac5494115822a28fc4624115921611e408a8817060600f418788ff084e0da421b86e303a213dc000411591fe109c0e58a3f118a0b940004111911623cc08a847902220c3c41882ed12c215f41e7849d0fee032442a829f0d4e1f4c47f813b118a14f44f3413b91e6109c1cc812b0c2104464798115111603c4479815311fe000415084790f42236408888c5027604ac1584153816a03243fb830502b6127434583ce8277109c30182a10d2a1a6c37786530cba036421b8159098a315a095c1c30a7e141208ac88b01aa0c3c08888c50c3a15f42c783cf16f6243c30182a110aa0c8c00088ff0722168c29a8115097211dc09482db0d5e25e43918b01022f0b1429541118a7a279c07840ed9222244c028861b01da09ec08880f108c201641c68446822303b413d80f108c228fc0a440f185561b7c3e940ed81e203b430e857d12160f141e6835d118a014444581e9102e000426488fe81e30144445845d0a9226fa076c051111607a440b88c5000223fc35387d308c20164028888b01e2271c4cc80ed121503c62be853f0a3611044df40ed921e01d603a872081c30e445808ba50c31031e218890510b603e416180a2816302c405ec39f112102c642d8431067a33242c580b1020a028c4d2832305ce21da058c85b120a1f640f2823714ee07bc3668876807b025403c81990079005606f89910029028e04387d88007000c0fb4095800603b2040c003016101f600180c680f3000c095407780060b72037c0030ecd013e001804e80db000c088403d80060a2201cc00313ed00de0018196806b000c040403380060dfa015c3fb11f1008e42287e31176216a010c4c302c2136200fc2f30c41007625c862e801b1244064800d05621a6c34b8c96801b17942f58ab68017121429b83690ace2aa401a4003801a000c005870d001a000c005801d0a921b540008037003e00843a7401d800200dc00680030016007c3a7870d003a1b54010c40d0e790076010802b003e01bc00e8425007200cc23483b480430034001800b003e) (ReplayFast.packedGroup 6 0x100c102402984e600a2029c1fd034e191a014c26b04ce221c08588fb05fe00a4436828702d500a647e8267110e042c13188fb05fe23e447a81cd05aa0c1c0298275069e0d540b78029163a06c2014c05304ea0d3c18b826d10260a0418387f3000214c42b48799113a23c442882a5042a1c4c288820311820db432880290d561ca210ac9470ca2012c460408994aa263459a40538c0600042d1826d10260c1c3f985310ad21e6444e80890b821cdc3a1873913061a3c38a8233046a0ebc10d821500a60a22044c0010b4614c413688130ad202243a185be840715240b085f48113180c00085a304da204c2b48799113a1a3c1198235043608541ec80890406260c144c2890dca2d62144c799113a067447883170c0e18ba101c5690e26336a0e6c267110e042c47d82ff1091042e47a826d102623e42b488fd0bee0a24436813f0eb21d7c3b0894713061c5c00084f70a62168c38c85cb154a2d64283820317720734140839b07a60e54085428991f223f4133888711ea29dc0e18054850f09b447d8811029629c20b5c34f06a205ac0194131825a04c4118419d869e0d440ce80328507165c1e6821c84f70d54126c24d048a025c12cc16f04b109ce29f8311145a012a136c267126e221a135c257048d099e02888fc84c723ec17f822a84af020c2d98087062e088431f82990a8a29e44b283530bea095c01a811d14c2176410c85dc84b309ac01a4257832617d40c5824791fa014444341af85d202541a781af006d03c617f82ba805300a4078423f80521072118c029128108a6014823e840300a414341bf80521aca042c029010906260148690830f00a4602415d80520d6a0adc0290d7d04ee01486d8817700a4336408180521992035c0290cb101a601487b480cb2da421385510c0d010e31a804280bf12fc5ac403d8bd20b1c2944029877a0eec1dc806b00d2019419f802911a2109c02f88e907ee0fe41fa80450bee2cc2014c15d105e00a41de83bb077201ac034806507ee0fe41fa8081117a0114000805111aa220c633840d007a23943d2863f0621020602f88e902ba20bc04087cb01c611741fb83f9008a11242fb893b08f22a02040c8d500be0fdc1fa884d01f202ec22b40298052062c09d4029830a00a4628808080530614040800101de00a4417884d11ba13dc1fb83f9117a14cc46a893d0f96038c0024081816223940ad88dd010200020adc0b111ba04562988000816306144d5408180be23a41fc83f507e6056a02fc00111aa020402f80b10e0600a441783f707e623b4028888309aa18d423c8a708103017c00088d5005220bc1fb83f5022a234421384510de2250c0c388e50c62062446e8533117a28fc4e387cb04022ce44418b73010106260c388e5000223541fb83f500be0454468842708a21bbc3818029105e0ef41dd83b900d601a403283f30b060b8418588830cae062424d4187822a23440008029105e0ef41dd83b900d601a403285310f4a07942d788ed10d2180c0c34115800200a441783bd07760ee4035806900ca045447285350a6222f417a87a4822b000408a88dd0a66272445e4115800200a4417804505c2045202fc8d500be0004014882f110605dc17f83f707ea0adc53880b508f2065c3d188d082a718840fe81bf02a61332058c3f707ea02c2113c55d0c3d08960cb862082c7180c0b142218c7e03da10fc4cf0c8906c626781b0843b133c2584219899e1082108c4cf08490036279800c841f13bc006420789e20032102c4ed001907fe27a800c835f06bc006419d833a00320fec497001906b60d6800c83f7119400641f989ce00320fbc4e50019079e275800c83bb106c00641bf89c200320dac4e30019069e252800c8347068c006419b894e00320ccc45b0019065e250800c8327119c00641918c6e00320c5c6410019061622c800c8303069c006417f8c6600320bbc63b0019032e176863901950586231800c82bb00a400040bb92f21db419088ec805300a409d405f80a223b2014c8ed02ba00a446e83f50176239455287210e461c543b68445101e0fdc1fc893b11d2017c31a8317047900a6014815d8f960b34426402982760fdc1fa853f11aa099c00688ed005223a44df811108c222f4468840d132a23943f783050b0500a647683f707f200a449d863f0ee203dc02c86f7117a0364468402991ca0fdc1fc83f504ce0034476893b081a1dc445e86f70052239c46840bb8a8a18fc07b8059117a02ec468415b8ace13dc38f413b91da045602888828223152450a818a81770fe41fa83f309ee14cc1b48c08807b13dc299803c81631bbc4a384510bce00f203ec545137d013e22f80ba807b0fd41fc8524803718a431383290c0d003e174803c801b04ec00787f7001a08b4200883702222154165888b14c62ea41a6801b070e003c3fb800d080220dc08888550596298c116888b17520d5402783c08037003c3fb800d080220dc08888550596298c116888b17520d541e0801b009f30cc000807d1215006e00681d30036003c3fb8401106e044442a82cb14c608b44458ba9069a0d5418b80b1037e09142ae804e822300341478110801f00040068855001e20dc165888b051e04ec0a0801b02b6242c0f081150a7e011461981ed1916243c10888ff0bee07bc35b88c50a6a011c1c889f1184a0ba458c415b9226)) (q (ReplayFast.packedGroup 6 0x6bc0454195890a182a061c84100a2209c0c58049102203540fe819b168a1f8441c80c115250126416804b105a11a402440b986d2109c4a18715152610dc18d8293018602e4246820081df0654077424b8326092a0cac83f04ca064c0c287bd106a20cc0ca819b0fc2030416d419584ca0614419883503261ef40ca883f05960b6e35480008597030451c87e084cb140c097884083070ba4045410b8bee1d7c39d876d0c1616f43138479021504be02488390b66060c09782ca8497092c13282cb831603ba132c24b025f04bc12dc63f01dd092e6228839009220f4022818380a2209c41a800103060b7c41f4183906a20e41cc883d131e0bdc32881490e42060c4194195873e26c2097c841000201241cc898e80930124077c39f104d027e2ae8569010314640454025876a27641d9809f00490126632804880cb131c0328bf7010101ae362806a8093000441a883d01de21042d1833d136217dc0c5882d17761d4c3b5876f12861c543928549025e159c66b8b2b00922ad2097c18b067a26c4416804b105a04145678caf025d03be0ca882c81bf18fc07740a786a20d5458e817504ca00d2049c5670bfa0cf427b8531012619cc3ac8761128e260c39680450b4618a45b282ef064e088a049c53109ee159c2fe80df0b46092c14a80a7065e30845dc877f04b60c8c19381c5012607d616581f481bf17f41d1884080ff1fe403f80df0ffe0b6c0c587f504061fb400082df00890b6e03f80df0ffe1fe440085fd0ce61d644c182db06461f8a16dcb170fe903864ef82da81bf0cf431a826916e60b6c014861f01be1ee431a80010ff2157418382030fda1fd43f180f901c10c1e31a85b314e209a419e8b7305b60fb410e8935092901fe3fc807f00890bde2ae85690c3e06e6181808a80ff1f8417b87ff0372000415086030fea13dc31a86510e421c5436d8445084e022c3f9830300fd06e60dc87ec85ef0bdc3f0408589ee0da41b7808485ef04542b389390ebe1c5c17b808b088a000217bc33d100208b42b389390ec21cb43ac89830d120a843bc82f582c62d9411185a300010bce191829485b7262c25585530e6101fe31081e900fd0a9e174830310f109de25e886284bf097c13b41318c060b6c153813085c710a424084368373044402541778372221c18282e3033605dc0c0802906aa0d4401987df02f21f3c0c9820685c7221c12b800111f227a447e41b985c60bcc413830b03710bce155852108c2291a171c63514750a5e12e890084170a5c01b40038416000a170c4d10b790b76173816a85971a0c03542238b7e088c2de428386d608c2113c5bf0b7a094c111c093031108160bb82248117022c11140cb8bee16dc55a408b8116203406581050095022e1cc85b301160bcc000413585fe10643748945044e1862045c0010596062c0658805102a03e4102855d0116206409a881301c2080c4064135826a207c165818b019604140cb8a7105c2200a045c2cb026a207c0c58805040a032c04581fd14e20a0a102c135103e0b2c19e80cb089a0bfc141408b8afa022a09ac2cb031604d42fa83d70596062c09a85f50a5e088c065853f000220642b384f7008a201440a85f70b4619441c8871f127a1c8420184b912a2258c102413582c20b2c0c5813501960c444028283859a200a09ac2231032159c40a81851026109c0b0880d0596032c00086a9078e02d40608803026a0ada111c81d019a032a07bc0f70f0d083606a883107da0a0a065c7bb10420004065853f103213dc2a4880d0a8a207429780510b4620244f181ad031608344098a450446207c2b385f717a6098413a8aa28447201427b8003100e20541528603084e17b2106c18b03262064406881505be207c0a4c1970291032e00082e3041a208420b8051147e17d44028809101a118440a89e301960e4440984270f0e201c4738819054a180c37b84f70e5508361718001103e0bdc16e8809104217dc106881300b211843a9863f102a0bd440e84bf009a159c2d185311782100c1da420d9042140c242820d103a08844068a45102a109c25f8341086d083624285f70016159c61a880d0c1607bc026875f041a1c5c11142f79032000440a881f05c60114028880905ee01641c1881285ef205402284bf0ea60bd42f8804f009a2b3c40983b506c61214213840318dd0bd631f82f393c62082171c1930bea062c16542e18f760b3440242dd80a22082165c82100a22022164c6af0d121c5c3ac850707b6184a163c5a904361ddc33542c58a66092a15cc1cb13f10abe1c885a30c5e1dc43b786f70e4a11442f38090852b122409f42918bba177c2ab80e685130d4c1a781810625009601281268023163c2be8010850f065c224427382b6132a136c56901c109ae0208b0e84c70a845c34199835a0664093425d9236103448b424582662002121c469118502be46588f9015e245a0fdc04d03f6049211ac9ff0e19037e17f899104d21cc425580df01e1043621780fb08a5016e3e087b900b60432119c2e7153d08a617389a483b708a417381da84532f0c430420b851601ba104c209056903fe07f84d884130bcc17f8860825f20cc3de882d025e20e20d7c28f0a7e078412286b70415025e0c581ae812b0ba404a828f047a00dc04b809904861adc104421582ce097411441cd876a0f841d9410b8972) (ReplayFast.packedGroup 6 0x1ff40b0800101461b8c37780ab026a012c46540ab81f620f4036810502ce1ff40b08001040624144658c1d10b5028e07d883d00da04140b387fd02c203040518203120a2a4c46540a38182121c08c406d839a01b418780a3196a02ac66481cd120a062c25f833d018e1f6401980010ffa1d4c0c880f70eb2255446540ab90b60734036830f014620f414f800101561f642308a3f001e000c4d588cb0116248c48b8005074e072c05a865a815701b418781cd196a028e53b82e713160b3a036c06d10b5021e154812d016e10bc05586f908a901b6022806d0ffa0a940e68905018e1eb419186030146021c09082cd107a05cc650804b03de232c11b8917022606140008385020207c427b853301fa0b3c0a182b503820bec109808b05b215c400c82c7059205720b9c323120a1a8435286a30d5a1c943b68065162e084c0c58185040600041c289ab119603f41678917051a29340a14121924632d413482ff1316050c08fc2cf01e101b60b38cb30067216c01982eb061e01b439a80a280db00cc182892300da02ce0db8cc880db00cc175830f060a248c0b3883d0602022c3ec885b053e28fc465806d0326069c022406d8bfa26ac2fa8917096e14bc00081cb06d213dc059820108662262019c7d903420cf409081f302e62ecc50f806d10de08e4019828b023d07ce0d081930316287c0368239164e00ca0b9c925034e0482019c9250342287c4378a3f051e00cc465817302f20fbc05a81c9034e248c0008905072212fc4b587a28393064c006820707c6108a090c7d90342073405180dd08c20c5c06d8121024e1d5c0b8804107dd06de0c581a7870624120b3c2fd036d05863ec82f9176622440c58cc902c21b9c3af8ae082c31f6417c81611765049644880c902ce216c14f81a703221d943af869d0dce0ac409281c3122e2a545aa88cb13a2322a0d3c167008a069c34c8904834f1b8c3778905097e241451f800101b2232a0c8cbb315c233220b3c18b0326059c4d5891682cf062c0c985f50a5e06b40648001147e232c1b4890515260d141c886e909721b443f8800c824b0e7c0928bb301f61f64482869904c905861c08904824b124406481199616241207dc2ab196901d603a8b2a81db19c459540df9212014444486350007000c076404f8a82013a056c125015a049a05cc029106501de0378352807f18d401f406982b208c200bc017007f02e43e1401782fe00fc0b0818501be1f5400b861d034e0c5200bc17f01be1f5403b82ed0f820bfc3de803f030a1f3c18287b919060c0c04587d102c21f2400b87d90b1e15f4009846d0f7e109c03486950dc6294421d81c306c62ab2034c001072214d415084270eea1bbc4a3845501f601a421d86ed0dd21b9c34e86d114a20e740e484070dde1a2421387750f8a00041c880d9015211540b3827302620c8c3df40df82fe037c08c88b70115046606f803f030a1f440b087c902fe005c3ec87cf14e218843de830503961ee4641811881bf00fc0c287cf02c21f241b487d1084e05fc00b87d908f210dc17b86e9128a01f630c8000807f00040bf803f0c4205fc01f80770faa1efc00b87d90336065c0f987b90f9e07a4045807d0f7a1f443ee89d3016a0b5c10187c880fb0a7c6418b8680ef188434581f2807f05fc00b87d9060a0bfc17683030f721ef43e0808b000200fc13189ab0fa900fe05a82871905005e0c887dd00a21f0c01f807701be1f2453887bd05da1f041508603060a1ee4000807d030a1f443e78c830f0e005c3ea40df82c2037a03bc1910c4200fe0fb81f30af21f7402887c3032201dc2a2829900f600fa0fbc7dd00a21f0c0fb807c83e707f40f9420185420ae20f9c1a7002507862a081e114b5075e0ed82b6839b095c47c41ab9236014444641a9862e0c8c1a782e9061d063e0228051111104ee0008545081a248a012c753067a18fc0c58bb3124e10344668025009604be2a48469159e01341bc83b5042206a4517850f01b500964668549025e012c234804d004a0ed40e68210825f233402580f788ba1524567804d06ee0ed410881a9145e034406d40ef8bea090c2308a3f063a2302066c1e10115032e2b380ca818717742ec8c3f043102e602887dc816305143e140a989fa09fa052c4c11399024625f8983128e168c27b8a6d04822d6413b825f02ca180c09d86b506590196152832314c901260008065107a1514048883909ee0124299884100ca20f412d8051104e02943de824b00b220d441984bf07220da421388e715e61bd420187250a4a0a6458440a580ca033441e409180ca20f404180911082019441e8835097e096c000818f0a7201241cc8059106603dc1c480d9107e157437885f7013712141a1409180ca20f412d8c4500ca20f40c9808280cb0004100804910821dfc16587bd00ca20e4077812f030a20d4419865101721c82032c84100a2209c100818b00ca02c4419406585961ef402485351082168c032883f0bee20d44118c1d01f225e4054876d058218a2032c049040220d41c882cb0f7a14d442085a3073220a43bf853f1046307407c86f10dea25e405489430da21c943b681ef03e207cc061809102aa06ac04d88250bc2075c191873f0c5e0294262806500d20232165c84100a2209c100818b049609960c989aa84032104024839912ee00020d7c55d0ada)))) (q (q (q (ReplayFast.packedGroup 6 0x2f3446680050276194406881ad0e4628bc3b6801d039102e6000801b0041022600080210002011c00a8059147e241c5e684c91199009e2308047002a01440828049011602c44d280e30452009c17f830f0002253c42e89190f9a0c8c2b48531024e02241a4840b004b28fc4664021804a241a00dc045008e006c23484610326230447c8959081a000200dc04500a201040108887008a01442fb801b111a159c63987590ebe1d844a389830e2e1cb40288145104e1e2c00085a309ee14c45ac89f5088a097c027c1690445006e02280510f1621f42fb80010a7e013c42285a3031e220429a839100fe29ac5dc8759081e101c4a3898302aa006a03fc55d0ada033428e4021808a008402085f7008e062c0d6807f000209bc51f89ab160a034451781c909722d643b589510c1e11e4223895f03fd01fe01080270556062c0228041147e26ac00088c111ea024c27b830f058a0402013c18b0bea012405c80e3004e0662020c04700290086023804100fe008400a403380a22204206818e804301140288001006617d4010853f111901fe0208047008a014401488f9110e01fc18789ab0002024c47a407f80a2221c02388f9001e15b4535875f0e2e018e02388f9017226ac000844511e90106304804500a2011c10f80411982018c187807f00021d4c478812f081a230203fc051198201fc4288799008e17dc47a802b18e61d643af8761128e260c38b872d0002168c29884f716b2111449784c3044501fe02482e70455018e0228051008233043048047043e018c024808b0456000417e88510b4600b4286848b146a311a031c04500a201046608063118227a4000406380821824023821f055601140288cc100020114428832301260a5403f88f480831824023821f0067011c02285f7002a00042d18021006601042b68b0d0eb2260c02f81d312020c3c0c181ae808317dc3058001008e00543ac876113061cb402f8c31008e1d4c07b88c2806711e424580e112de00b406e81a118be036c0b6810302e201040ba815700660fac03140218b4617dc2b384f70a62008428387130e2e260c3af873b0c4e0b843054021823a14c427b85670b4617dc1b1835701c2182c61a87590ec21d8c017894713061cb438580cb0042149431389f504ee16f42d2839309a61b143aa411d89ee159c2fb8c310e721c544a882930c160d8c070c4790916113c06e802c80db01b401640d9830200b202fc5f700bd01fe0578172805b04d4000802d0ff2011c3fe807f0fca03640808569008a062c10187ed067a1fd432887210e2a0e9430c804901c21fca080c0af012d036602280d9008e04ca070c1db01c1036600080470ffa00b43fc81010ace15243fa88010bee168c06c8bbb04ea1dac3b787150e4a336c4a58b2a820300b402387fd00fe1f943ff86350006012a016c0470a7e040409a800703661ffc08e8244800f14fc0c58203135606145568797000e00b20d9c1b303b21fca0d9c101008e06cc12241d990020e0c3fa4101820204d61cf87e682030794024853f100204043ff89bf0fc604d40c982cd0f7104d60238133023b279c0254101900204743f1401190620bb40808010823b079402480cd00a21f9c02387fd0bee15b453582cd0eb21ee44c1800116b21fd425f819301cf062c4d540d98bee2ba2061c919120223d41c1891a81070b343e440778386072c4ee804880df186415e855d0386072c09a4047810615142d9804500a20c9431f8221188a0a640c980c300ee01bc14c8ccf03b2011c10c83c501ce1762061c63f188a064c14c82210a8a03641a9811d14c2030a06cc63f188a064c14c82210a8a09c4061403b857a1c6c36987130dde0da41c8803b084e03640c9839d09a20b920efc9070bee24220ecc29106a5074e5dd850d10a5070666d82bf0e2609d44c18b6b069d06de05783548353220431a88cc834f140c0a8419186e60212045c1670115042e2b385f50a5e000415a85a30386042c38b8cd681170e7c17840338066022a0b9c1e1011505ae0d4808a82cf24dc045416184d6022a0aec22d0929052e116820c828708b4144413d854e022a04bc0970115025604a808a826b0934045400f801e022a096c22d029504960f4808a82430764045411f8a16022a08dc22d07dd046618c808a820f09240454101845a04f207dc23d0115031e543808a817b0fc404540b78476022a059c30d011502be147808a80c708b403140ab845a0a72051c595011502360ef808a80f3074c045406d8602022a01ec2e700f2082c0b540338602195200ac0bd067a01b404687d900661ff4092883d007a248c17f82691322005408f403d807a02cc036403d80da023401987fd09221f6419e8125107a216c0008a3f11960c444828917084e0e4427b83690a660b9421b81c30dc629dc3778947061e115401e84de811b01b408280fb107a059c3fe8161011a245c1888beb040602ac491408d81f620f4036810502ce1ff40b08001018210c43d6850309ee028c4918491016e080c48288cb084e2c2c057834507220da429986e30dd22b4c37789470da215bc22a8525011a08541ce40b78146248c28180fb107a01b408281670ffa0584000833d0156232c20c86e9128a0af430c81c30aba12dc04589d102360bec13d40ab80da03ec41e833d082a041c48240a381f620f4036810502ce) (ReplayFast.packedGroup 6 0x2222001c021004e05fc022800d00a20b5404f803500721c4c38e89470d3a000c06a88890ca2135a001c00d007601240e5817f000a0114028819b005a0324158829f0006211201dc17f008a0144082803d016100e666d81c303960824024403582fe048404081fd001e0952013c0450b46003429884f700420014281843100a200942ff86030c020c3c01380490086027c01a812108f200e40e781c700761c844a389430e2a1cdc02b850714aa16fc1b7841102b61a4c142806700d100ee006804500a20014218850300420094301830f004e01242ff86010086027c01a812108f2178c06f85310b46048c27b82ef0072071c0e784bf17e20dbc11881590dc61bbc08680908073168c29884f719b60afc389871b0e2e251c4c1870b0e760bbc0918b1314aa153420884090986061c0af84d8806b168c29881cb088a01d43bd827d066e1c4c017827905021024377894713062a94091829b02b615340c386c302ca29a41c94027808e041404580b10b1a052a012c051020a0094024808b01620bfc2b4863500ee0702012c4f700a2010c012876b0eda250c38a8445004e109c34c86fb005a0a84059830f0c42027c23c8cdb055a10e2013c043111206e408880fb015e230c0378354804b168c5dd879d0b4618a418b80510086009404f8569061e0c8c07d8844804b168c31384c30c522eec012853109ee1c4c38b89470e762a9412f8c3114aa0e4c208806a804b168c29884f70c32111466d80570a0e073c0e380250e6e089a012c53109ee251c55280850726194c15186c280430034002804500a2009c0248025004217dc2b381950eb21d7c3b0894713061c5c396800109ee14c42d1844505de2d644fa8a550b7e130c12f8411031100860228025000200d40108549003500d6234801a8043014444980210be900960228005001a009c02480510072224c012818b001e0c3c1508603032617d429781ad116a1ec402380af0406000442e80c706aa0d4c0b588cd09ee168c0e485f306d212e40bc80c90c5e00d44fc87730ed6093c0e781c70d561c545cc80650c32153c3434039804a0114002800d004e00e40c5800f061e024c0004039808a00140068025004e01240288845001a011463987650d3a064c002829f00aa1524026807b038601e404682b10072032401d80ac80f7322c13a832f00010156022800d18e61d7c2b3800d000a1c5c022805100fa2202012c00d008a009400280270092072c02a403b834600b2012c001008a01444498193031617d4297800d000a009c02481cb120e00ec012402780a2041404580b10ad2009c0c981ad0316000403d8907147e176c466407b8b46062c2fa852f0116042c1738b5f061e09d45518294804f140c2188151004d01c611784c30b75009e03880270016230a038c08b0ad210c40d388cd08160004019c5a300c1009e281843107060544013400d800a011c022800d08d2064c019808b002a01ec00085a300fe006c0388bbb0ada026c3b5407b801a064c023846900f600340bd80330c6a11a4188407f808a17dc0ef840d119900ce024800d032611a4023803300f7231c480825d000100ce0c98045008e0054002817b08d210c400085a30a7e07b4050829f0be21e5c0e180cd00f6000c187860303a600cc3b981290d3a0ac405a80c9005a06841828a1f023501ee0c9846900e2103407788cc80e3090c483856d0bad00ce14f860303a60c8c3588772801b01140288047001a00cc0d5853d00e228fc10f875303da01341da81f903ce06d40ee81fb015a040c0b8874700f611dc4988a310156047a038c53d028a209c0218a2c8067003401980598316080a019c00d006600142188111018500ce0238753025d003602380150002011401980590bee00142d1807100a22234023818b1372231c480842707222cc425c800c80e301c4022805101ce2202038c0e7000a01c4248802d034611e402285350b4617dc0c7842707222cc425c853f00fe21ac10740718a6a01142d185f700a2039c0c78845072214fc03f860b0eb222a4161819e80bf062c0d68047001b07240068071013a304a02cc001000a00cc0228047002a011c02c84850bee01442d185d70816103429a856d13521e7426182d113462c343ac876113061cb44fa85c304a6023c0c44059890a232c461814d084e12fc02f86e712f22b1c3b88a69016a1c2c07980fe8067011c04480b9006600044e08058806702e40228051064a00cc00040b9811205fc05c89ab035502e6044817f008e01140d68001002a000c4d5830f118e215c480860306460abc25c81c9163a29e2044c04500a2224c48c80e7008a018e0238923004f000400dc8cd081a241a002c01b008a01440238015000a23ec59f88870002044447888c1081a064c0d689ab11ea1944390871500c6007605781b906a900160238015003601140288461000a224c0c68001022200cc230817f02910016022801b004e011c00a801d000a022400080b9147e02bc4668355120e10340d6400588c2011c00a8635000208144b086210c3e126408889ab04de000c002830f01a2032c0928119046a0f5200ec0450036009c0238015003a06e4176830f019711840008635008e04444d58005029202d41318059852e231a00ec0450036009c2308047002a000442e85a3011204f430183230172016451f89ab120e)) (q (ReplayFast.packedGroup 6 0x5bc006806708f2003c043800915361c2439682f71861002602280510011003e037803a801b0114028808d000a18d407d801d02de168c029800d010e01cc19d8009013e102c0304009800a18d400e809900e603ec0b780af199e0cec2a48831012601ac004400d800a18d400e80fb062e06e4029853109ee0114057803700fa0c3c12c8b350ed61c5408380810c41002e000800d00a601042b3804500a200142fb84f70a62002c3cc8851009e29aa005c0530a6213dc2b3808d000a02bc02285f7090a002c0ca8c350ebe00bc38b804f00fe335a006c001001a011400789e90081003e006839900a60114028808d0082102c2d180610aba006c00281b90c6a187a006c00f001a0002007c8fb02222302006c005008a0144046804100a6003446681a9004a003c539400d88d201340228051011a0014057854902c21d4c4ec4005808a0144046804100a6021400c85f7000a062c00084f70a6202b44a3898305de2cac4fa8b59062e097c0b482dd061e0b4c19782f3038a0a040fa40058082011400c8053010a01440478569003e02443b0872d000a0034425400580a600640208045010a014400f80910ec21cb40478569000a00366188000800b014400187c911860014089800c803f00640208053003e14dc2058001008201142fb80530ad230aa00fc08f1182212c02980410ad2011400c85f7032a023c44b879100e2000200cc085008a0144046808f0082014c019818b0006000400b84f70a6200640c28095070a03f40a4809b01d60274159890710ba1d341878651072203e415283230e522e6c35581ef13c2019200cc053008202140228051011a00cc0c580010a6213dc00180170ad200a401c83690c320224389871b120e1e7445086890cba01e417180ab0182006400f8a67087e214c187842b091e00d201cc0850052014c0228051011a00cc0c5800109ee000c00b808f008223343c88897118601e421380ab01820c5c00f884b061e180c152803d0e8a1abc05480b2806700040228051011a023c042803300820254206801b05fe09a44c580390905025646682ff04d2262c2aa86d48067021404780290066025442540338082102c0008053008215a40198044812b02140228051011a023c46688970352230400080b1061e007c16e408580a6011404a85f70092072c04280408173043c3e740b7821e0d9204ac049012a023c425800100a6072c02280410ad2336c38989470ca2214a04ac049012a02d61668003002d01e60228051011a00b60c5802d00f2188204ac041008a01240298095081609f40004095808202d404a8000816b0454029402980be00a2058c0530082011419180ed005e02c2059c37306de04c2058c053008214c427b82a5008a180c2b48b3501da09843b5876f03e21b6c3928190815b014c02080450ad231c2038c0450ec21cb43af87170eb2260c4a380410bee014c2b485a309ee14c466b8b59125e16fc2de827700e1029e0878044812b014c02481cb008a01042b4827d0b4613dc66d81370822102438982790dde251c4c18aa505de048c13b8187014e0e4c25f8bbb012a08fa053c6c30d92056c05d85ff09862d6201ac03500c901d603a82b6806f0d541a7807d006d012e082804b109500ee01d8646814b06ec3e440958bc60292042c2d3000101fe0e18c8b109501a6023885a802f005c3ed4027872201a421386950d361a5c0e8865d015213fc01389d70aa20a0a035c1b9012a02dc23a405390ae014c41c82cd00fd007e00f806b1021014e023808b010a246448b839f111a014c1738873008a001442b407f80061f52029c0470116021448c84b700a6277c3ea80b1014e1cbc15d80eb00fe02b447a40b1808e014c3ea808b010a246425b898b056e23d403a80ad8dd6109c4804085873e223417f8269010a262c053872f01d603c2042c39f111a02c4056863505fe022c0238a710c3e25840ae808481630e7c44682ff13a60ad403a80a6815b0e7c446863505fe02b40168620815b0e7c44689010c6a0bfc112802900061f5406080ab062e000410188c710ae3074378897912861db43108047122e11e456089f5008902ae17f86350339029e0f181d50e5d0276173809b93be051a049c0d50119013e2d187590ec2251c4c1872d125e2d6402789f4812304fc09c800d801a075a03dc07b0c41023e001804a811b07ac00187c2811315a430c871b0da60da429a83910d5209b408483a0810f05040d8408582820872016c19b005902060a7802c80ff0394016407d834a00b203dc4ad005901e6182802c80ef0bf4016407581a600b2037c4af005901ae176812c80d303d404340678b8e091a02fc267167d015e0e6824680ab011c46540538c7a014c15d81d513221cba029c63d019e277c3974043817e03140bb802c807b0a9437d403b893a00b201cc0d701d61cf201ac217043608c2013c0c108dd00860cb8052801b03a4016400586460a540004003808e00540008021008a01440828027032605fc0018005009202c417f81ad02a6029c0fd805e800b000c1878021004e05fc0068005008a00d401c819b005a032401d81ad003900e60228005001a00840138003061e00d40bf80390c4202cc01680c90077014444482d709ad00e60bf8193035a06e40a98206806b05fc27b8051088a098c38980c903a200b4213819b1472) (ReplayFast.packedGroup 4 0x1405184a90179003e02980410a62011400584f700a2003c00282cd003a00842fb8ae10ace013a00cc0050115003e022800d000a003c045804500da0cf40058019021e008a00cc005001e022c1668048801f003c000833d0032000c3ed87bf001601142fb80530eea13dc00281bd0ace14c4027860b127211e402d87d1081a1f2422e8448801f0014036800f000600fc03d400f8c12006c002805f00ce0494007402180061dd200fc0030f7d007600187da803710c400cc00900170014022800b00a2023400c818b003623ec03381250041006e00c800b000a022c024804500a2023402b80470f32014c0158059020223044368537054224e43ac87610d12260c39682f480330014029808b00060064024801700820314166804b00021aa461e4019800600140458049008a014404680530bee01042b38019019212444ea875f0dce1c5c0958059014900660c5806d01b206da006c0510119002e001804500a20014005808d0116012420f81b90409002e0208005008a014c2b3808d015e022c0248097061e0dec00089390a62168c610832f0eb21d8401782510d12260c396816304450026004800b008a001404580410172001404580b700890026000804100160024002808b014e1f6a004c04500a2023400280530c6a03ec00e812502fa))) (q (q (ReplayFast.packedGroup 3 0xcf430485f70ada24a401085cb0eb2103c13a8279128e260c5ac89f5062e05a4166814305aa06fc018802f0a55007600a801d0009006e00a801a8053012404780a48037062c0c2801a802b00040478047002a02840248083081a043c3e840258ec21cb46184023928e00041c88535022e24ca010c56d1771002e59d8000800f01dc0054005800e001200fc233000900460088004803b0334002401b9356001200cc05d0009004e4dd8004801f2fac002400b953e0012004c1e5000b002c004804500160064002801f021e01a2002c00100320124022800d00060014007863503722fec092801b059a004a00dc045001a) (ReplayFast.packedGroup 2 0xffc3b54011800601dc047801313be01d45d14003808a000c0008015005201042d1801d0022005c49487590f7e008c3e84011800200740148049067a005402080210056010c016801b016a1f7c3c1884710a600140e1801900220c3c0138a508057107c02440218002007401480410a6a168c00a818b0092)) (q (ReplayFast.packedGroup 1 0x6000800300120012000c0010016001c24580410022311c2b680248023059c0014007800e000a005c08f1096023c02a8011011e000c00f88670016) (ReplayFast.packedGroup 0 0x22800d008a000c00480050006003c000808f00c5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460968 : (runProg 6 (evenMask 217) (s2460968,get4 s2460968 0) p2460968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h60 h64 h84 h92 h122 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460968 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3979 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1002 84),(R u101 (R u71 Z2000 71) 101),(R u57 Z3117 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4067,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1198,Z2336,Z3500⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4141 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,Z1540,Z2511,Z3757⟩,⟨Z768,Z1754,Z2788,Z3904⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4016 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,Z2059,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z370 71),(R Z4087 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1242 57),Z2367,Z3574⟩,⟨⟨(R Z595 u92 92),(R (R Z4161 u115 115) u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1563,Z2597,Z3786⟩,⟨Z796,(R Z1842 u44 44),Z2808,Z3925⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4033 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1121,Z2154,(R u124 Z3309 124)⟩,⟨⟨Z453,Z4105,Z453,Z453⟩,(R u28 Z1346 28),Z2389,Z3635⟩,⟨Z652,(R u28 Z1612 28),(R u84 Z2689 84),Z3831⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1889 101),Z2882,Z3944⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4050,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1158 71),(R u124 Z2265 124),Z3339⟩,⟨⟨Z481,(R Z4122 u115 115),Z481,Z481⟩,(R (R Z1496 u89 89) u125 125),Z2465,Z3691⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1698 65) 101),Z2757,Z3877⟩,⟨(R u84 Z903 84),(R u101 Z1932 101),(R u57 Z2923 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 Z1017 84) u92 92),Z2025,Z3158⟩,⟨⟨(R u7 Z338 7),(R Z4071 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1210,Z2344,Z3525⟩,⟨⟨Z548,(R (R Z4146 u107 107) u127 127),Z548,Z548⟩,Z1544,(R Z2563 u58 58),Z3761⟩,⟨Z774,Z1760,Z2793,Z3908⟩⟩,⟨⟨⟨Z87,Z4020,Z87,Z87⟩,(R Z1072 u69 69),(R u57 Z2070 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z404 1),Z4091,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u57 Z1254 57),Z2372,Z3585⟩,⟨Z599,Z1571,(R Z2618 u59 59),Z3792⟩,⟨Z801,Z1860,Z2817,(R Z3929 u115 115)⟩⟩,⟨⟨⟨Z185,(R Z4037 u91 91),Z185,Z185⟩,Z1126,(R (R Z2166 u105 105) u122 122),Z3319⟩,⟨⟨Z459,(R Z4109 u115 115),Z459,Z459⟩,(R Z1367 u59 59),Z2404,Z3651⟩,⟨Z684,Z1648,(R u124 (R u84 Z2693 84) 124),Z3837⟩,⟨Z881,(R u101 Z1896 101),Z2893,Z3948⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4054,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1167 71),(R u124 Z2269 124),Z3386⟩,⟨⟨Z485,Z4128,Z485,Z485⟩,Z1528,Z2479,Z3712⟩,⟨(R u7 Z725 7),Z1726,Z2766,Z3881⟩,⟨Z907,(R u101 Z1937 101),(R u57 Z2927 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u84 Z1022 84) u92 92),Z2031,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4075,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1220 84),Z2348,Z3545⟩,⟨⟨(R u28 Z558 28),Z4151,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1550,(R Z2567 u58 58),Z3773⟩,⟨Z780,Z1773,Z2797,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4024,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1079,Z2117,(R u124 Z3301 124)⟩,⟨⟨(R u65 Z424 65),Z4095,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1313 u30 30) u58 58),Z2377,Z3596⟩,⟨Z609,Z1581,Z2648,Z3806⟩,⟨Z806,Z1867,(R (R Z2858 u115 115) u127 127),Z3935⟩⟩,⟨⟨⟨Z247,(R Z4041 u91 91),Z247,Z247⟩,(R u7 Z1135 7),(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨⟨Z470,Z4114,Z470,Z470⟩,(R u28 Z1406 28),Z2437,Z3656⟩,⟨Z694,(R Z1655 u92 92),(R u37 Z2712 37),Z3854⟩,⟨(R Z887 u20 20),Z1905,Z2900,(R Z3952 u107 107)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4058,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),Z2299,Z3437⟩,⟨⟨Z491,(R Z4132 u107 107),Z491,Z491⟩,Z1532,Z2484,Z3718⟩,⟨(R u71 Z742 71),Z1731,Z2771,Z3885⟩,⟨Z932,(R u101 Z1941 101),(R u124 (R u123 Z3084 123) 124),Z3970⟩⟩⟩,⟨⟨⟨⟨Z61,Z4011,Z61,Z61⟩,Z1030,Z2051,Z3200⟩,⟨⟨(R u71 Z365 71),Z4080,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1226 84),Z2361,Z3568⟩,⟨⟨Z583,Z4156,Z583,Z583⟩,Z1554,Z2586,Z3780⟩,⟨Z790,Z1818,Z2803,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4028,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1106,(R (R Z2140 u44 44) u58 58),Z3305⟩,⟨⟨Z444,(R Z4101 u127 127),Z444,Z444⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2382,Z3614⟩,⟨Z631,(R (R Z1604 u91 91) u127 127),(R u124 Z2684 124),Z3827⟩,⟨(R u1 Z828 1),(R u37 Z1873 37),Z2869,Z3939⟩⟩,⟨⟨⟨Z267,(R (R Z4045 u91 91) u115 115),Z267,Z267⟩,(R u7 Z1145 7),(R u124 Z2261 124),Z3334⟩,⟨⟨Z477,Z4118,Z477,Z477⟩,(R Z1469 u30 30),(R (R Z2458 u44 44) u64 64),Z3670⟩,⟨Z701,(R u37 (R u1 Z1672 1) 37),(R u101 Z2736 101),Z3873⟩,⟨Z895,(R u37 Z1909 37),Z2907,Z3956⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4063,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1186,Z2329,Z3455⟩,⟨⟨Z503,Z4136,Z503,Z503⟩,Z1536,(R u57 Z2493 57),Z3724⟩,⟨(R u71 Z751 71),Z1750,Z2781,Z3897⟩,⟨(R u84 Z944 84),(R u37 (R u7 Z1974 7) 37),(R u57 Z3110 57),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3999,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1006 84),Z2011,(R u57 Z3118 57)⟩,⟨⟨Z334,Z4068,Z334,Z334⟩,Z1202,Z2340,Z3501⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4142 u107 107) u115 115),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1541,Z2541,Z3758⟩,⟨Z770,Z1755,Z2790,(R Z3905 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4017 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1058,Z2060,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z386,(R Z4088 u107 107),Z386,Z386⟩,(R u57 Z1245 57),Z2368,Z3575⟩,⟨⟨(R Z596 u92 92),Z4163,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1566,Z2604,Z3787⟩,⟨Z797,(R Z1843 u44 44),Z2811,Z3926⟩⟩,⟨⟨⟨Z182,(R Z4034 u91 91),Z182,Z182⟩,Z1123,Z2156,Z3310⟩,⟨⟨Z455,(R Z4106 u107 107),Z455,Z455⟩,(R u28 Z1347 28),Z2392,Z3644⟩,⟨Z665,(R u28 Z1623 28),(R u124 Z2690 124),Z3832⟩,⟨Z864,(R u101 Z1891 101),(R Z2884 u64 64),Z3945⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4051,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1161 71),(R u124 Z2266 124),Z3382⟩,⟨⟨Z482,(R Z4123 u115 115),Z482,Z482⟩,(R (R Z1498 u89 89) u125 125),Z2469,Z3707⟩,⟨(R u7 Z720 7),Z1712,Z2758,Z3878⟩,⟨(R u84 Z904 84),(R u101 Z1933 101),(R u57 Z2924 57),(R Z3963 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u84 Z1018 84) u92 92),Z2028,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4072,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1213 84),Z2345,Z3530⟩,⟨⟨(R u28 Z549 28),Z4147,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1545,Z2564,Z3762⟩,⟨Z776,Z1761,Z2794,Z3909⟩⟩,⟨⟨⟨Z88,Z4021,Z88,Z88⟩,(R Z1073 u69 69),(R u57 Z2074 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z410,Z4092,Z410,Z410⟩,Z1288,Z2373,Z3589⟩,⟨Z602,Z1572,(R Z2619 u59 59),Z3801⟩,⟨Z802,Z1862,Z2824,(R Z3930 u115 115)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4038 u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1127,(R (R Z2167 u105 105) u122 122),Z3321⟩,⟨⟨Z460,Z4110,Z460,Z460⟩,(R u28 Z1395 28),Z2406,Z3652⟩,⟨Z685,Z1652,Z2700,Z3839⟩,⟨Z882,(R u101 Z1898 101),Z2896,Z3949⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4055,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1169 71),(R Z2271 u107 107),Z3388⟩,⟨⟨Z486,Z4129,Z486,Z486⟩,Z1529,Z2481,Z3713⟩,⟨(R u71 Z733 71),Z1727,Z2767,Z3882⟩,⟨Z908,(R u101 Z1938 101),(R u57 Z2928 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4008,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1023,Z2033,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u7 Z344 7),Z4077,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1221 84),Z2349,Z3546⟩,⟨⟨(R Z568 u44 44),(R Z4152 u127 127),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1551,Z2579,Z3775⟩,⟨Z785,Z1787,Z2798,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4025,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1098 u30 30),Z2124,(R u124 Z3302 124)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4096,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1331,Z2378,Z3610⟩,⟨(R Z621 u5 5),Z1582,Z2650,Z3809⟩,⟨Z808,Z1868,Z2859,Z3936⟩⟩,⟨⟨⟨Z261,(R (R Z4042 u91 91) u107 107),Z261,Z261⟩,(R u7 Z1137 7),(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,(R (R u28 (R Z1420 u20 20) 28) u60 60),Z2444,Z3658⟩,⟨Z697,(R Z1657 u92 92),(R u37 Z2719 37),Z3861⟩,⟨(R u84 Z891 84),(R u37 Z1906 37),Z2904,Z3953⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4059,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,(R u101 Z2304 101),Z3439⟩,⟨⟨Z493,Z4133,Z493,Z493⟩,Z1533,Z2486,Z3719⟩,⟨(R u71 Z745 71),Z1732,Z2772,Z3886⟩,⟨Z935,(R u37 (R u7 Z1962 7) 37),(R u124 (R u123 Z3086 123) 124),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4012 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1032,Z2055,Z3204⟩,⟨⟨(R u71 Z366 71),Z4084,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1227 84),Z2362,Z3569⟩,⟨⟨Z587,(R Z4157 u127 127),Z587,Z587⟩,Z1557,(R (R Z2588 u113 113) u122 122),Z3782⟩,⟨Z791,Z1819,Z2804,Z3922⟩⟩,⟨⟨⟨Z141,(R Z4029 u115 115),Z141,Z141⟩,Z1109,(R (R Z2141 u44 44) u58 58),Z3306⟩,⟨⟨Z450,(R Z4102 u127 127),Z450,Z450⟩,(R (R Z1340 u92 92) u122 122),Z2383,Z3617⟩,⟨Z635,(R (R Z1605 u91 91) u127 127),(R u84 Z2686 84),Z3828⟩,⟨(R u65 Z840 65),(R u37 Z1879 37),Z2875,Z3941⟩⟩,⟨⟨⟨Z287,(R Z4046 u91 91),Z287,Z287⟩,(R u7 Z1146 7),Z2262,Z3335⟩,⟨⟨Z478,Z4119,Z478,Z478⟩,(R Z1470 u30 30),(R Z2459 u64 64),Z3675⟩,⟨Z704,(R u37 (R u1 Z1677 1) 37),(R (R Z2748 u113 113) u125 125),Z3874⟩,⟨Z899,(R u37 Z1910 37),Z2908,Z3958⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4064 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1191,Z2330,Z3458⟩,⟨⟨Z509,Z4138,Z509,Z509⟩,Z1537,(R u57 Z2497 57),Z3733⟩,⟨Z754,Z1751,Z2783,Z3898⟩,⟨(R (R Z969 u91 91) u115 115),(R u101 (R u71 Z1988 71) 101),(R u57 Z3111 57),(R Z3975 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4000 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z1008 84),Z2022,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z335 7),Z4069,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1203 u20 20),Z2341,Z3505⟩,⟨⟨Z546,(R Z4143 u107 107),Z546,Z546⟩,Z1542,Z2560,Z3759⟩,⟨Z771,Z1758,Z2791,(R Z3906 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4018,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1060,Z2061,(R Z3210 u122 122)⟩,⟨⟨Z387,Z4089,Z387,Z387⟩,(R u57 Z1248 57),Z2369,Z3577⟩,⟨⟨(R Z597 u92 92),(R Z4164 u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1568,(R Z2615 u59 59),Z3789⟩,⟨Z798,Z1856,Z2813,Z3927⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4035 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1124,Z2158,(R Z3314 u127 127)⟩,⟨⟨Z456,Z4107,Z456,Z456⟩,(R u28 Z1349 28),Z2394,Z3645⟩,⟨(R Z675 u30 30),(R (R Z1630 u30 30) u64 64),(R u124 (R u84 Z2691 84) 124),Z3833⟩,⟨Z871,(R u101 Z1892 101),(R Z2885 u64 64),Z3946⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4052,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),Z2267,Z3384⟩,⟨⟨Z483,Z4124,Z483,Z483⟩,(R (R Z1499 u89 89) u125 125),Z2472,Z3708⟩,⟨(R u7 Z722 7),Z1723,Z2760,Z3879⟩,⟨(R u84 Z905 84),(R u101 Z1934 101),(R u57 Z2925 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u84 Z1020 84) u92 92),Z2029,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4073,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1215 84),Z2346,Z3531⟩,⟨⟨(R u28 Z552 28),(R Z4148 u115 115),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1546,(R Z2565 u58 58),Z3763⟩,⟨Z777,Z1762,Z2795,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4022,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4093 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1296,Z2374,Z3591⟩,⟨Z605,Z1574,(R Z2620 u59 59),Z3803⟩,⟨Z803,Z1863,(R (R Z2853 u115 115) u127 127),Z3931⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4039 u91 91),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1128,(R (R Z2168 u105 105) u122 122),Z3322⟩,⟨⟨Z467,Z4112,Z467,Z467⟩,(R u28 Z1397 28),(R (R Z2434 u107 107) u127 127),Z3653⟩,⟨Z691,(R Z1653 u92 92),(R u37 Z2703 37),Z3840⟩,⟨Z883,(R u101 Z1901 101),Z2897,Z3950⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4056,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),Z2276,Z3390⟩,⟨⟨Z487,(R Z4130 u127 127),Z487,Z487⟩,Z1530,Z2482,Z3715⟩,⟨(R u71 Z736 71),Z1728,Z2768,Z3883⟩,⟨Z915,(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4009 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1025,Z2034,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z4078 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1222,Z2356,Z3563⟩,⟨⟨Z577,(R Z4153 u115 115),Z577,Z577⟩,Z1552,Z2580,Z3776⟩,⟨Z787,Z1788,Z2799,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1102 u30 30),Z2126,(R u124 Z3303 124)⟩,⟨⟨Z440,Z4099,Z440,Z440⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2380,Z3612⟩,⟨Z626,(R (R Z1601 u91 91) u127 127),Z2653,Z3823⟩,⟨Z811,Z1869,Z2862,(R Z3937 u127 127)⟩⟩,⟨⟨⟨Z263,(R Z4043 u91 91),Z263,Z263⟩,(R u7 Z1139 7),(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨⟨Z473,(R Z4116 u107 107),Z473,Z473⟩,Z1447,(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨Z699,(R Z1658 u92 92),Z2722,Z3866⟩,⟨(R u84 Z892 84),(R u37 Z1907 37),Z2905,Z3954⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4060 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1182,(R u101 Z2311 101),Z3446⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,Z1534,Z2487,Z3721⟩,⟨(R u71 Z748 71),Z1734,Z2773,Z3895⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1971 7) 37),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R Z3972 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4013,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1046 u5 5),Z2056,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z367 71),Z4085,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1232,Z2365,Z3570⟩,⟨⟨Z590,(R Z4158 u115 115),Z590,Z590⟩,Z1560,(R (R Z2589 u113 113) u122 122),Z3783⟩,⟨Z794,(R Z1839 u44 44),Z2806,(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z154,Z4030,Z154,Z154⟩,Z1111,(R Z2142 u58 58),(R u124 Z3307 124)⟩,⟨⟨Z451,Z4103,Z451,Z451⟩,(R u28 Z1343 28),Z2385,Z3619⟩,⟨Z644,Z1606,(R u124 Z2687 124),Z3829⟩,⟨(R u65 Z843 65),(R u37 Z1880 37),(R Z2880 u64 64),Z3942⟩⟩,⟨⟨⟨Z290,(R Z4048 u91 91),Z290,Z290⟩,(R u7 Z1148 7),(R u124 Z2263 124),Z3337⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,Z1487,(R (R Z2460 u44 44) u64 64),Z3689⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),Z2753,Z3875⟩,⟨(R u84 Z901 84),(R u37 Z1912 37),Z2910,(R Z3959 u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4065,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1196,Z2333,Z3470⟩,⟨⟨Z512,(R Z4139 u127 127),Z512,Z512⟩,Z1538,(R u57 Z2499 57),Z3752⟩,⟨Z758,Z1752,Z2784,Z3902⟩,⟨(R u84 Z997 84),(R u101 (R u71 Z1997 71) 101),(R u57 Z3112 57),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1015 84),Z2023,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z337 7),Z4070,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1209 84),Z2342,Z3524⟩,⟨⟨Z547,(R Z4145 u107 107),Z547,Z547⟩,Z1543,(R Z2562 u58 58),Z3760⟩,⟨Z772,Z1759,Z2792,Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4019,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1067,(R u57 Z2067 57),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4090,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1253 57),Z2371,Z3579⟩,⟨⟨(R Z598 u92 92),(R Z4167 u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1569,(R Z2616 u59 59),Z3791⟩,⟨Z800,Z1859,Z2815,Z3928⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4036 u91 91),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1125,(R (R Z2164 u105 105) u122 122),Z3317⟩,⟨⟨Z458,Z4108,Z458,Z458⟩,Z1355,Z2401,Z3647⟩,⟨(R Z678 u30 30),Z1647,(R u84 Z2692 84),Z3835⟩,⟨Z873,(R u101 Z1895 101),Z2888,Z3947⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4053,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1165 71),(R u124 Z2268 124),Z3385⟩,⟨⟨Z484,Z4125,Z484,Z484⟩,Z1527,Z2475,Z3710⟩,⟨(R u7 Z723 7),Z1724,Z2764,Z3880⟩,⟨(R u84 Z906 84),(R u101 Z1936 101),(R u57 Z2926 57),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u84 Z1021 84) u92 92),Z2030,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z4074 u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1219 84),Z2347,Z3534⟩,⟨⟨(R u28 Z554 28),Z4149,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1547,(R Z2566 u58 58),Z3764⟩,⟨Z778,Z1763,Z2796,Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4023,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1077,(R u57 Z2080 57),(R Z3237 u59 59)⟩,⟨⟨(R u65 Z418 65),(R Z4094 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 Z1302 28),Z2375,Z3593⟩,⟨Z606,Z1577,Z2647,Z3805⟩,⟨Z804,Z1865,(R (R Z2857 u115 115) u127 127),Z3932⟩⟩,⟨⟨⟨Z189,(R Z4040 u91 91),Z189,Z189⟩,Z1129,(R Z2169 u122 122),Z3325⟩,⟨⟨Z469,(R Z4113 u127 127),Z469,Z469⟩,(R u28 Z1400 28),Z2435,Z3654⟩,⟨Z693,(R Z1654 u92 92),(R u37 Z2710 37),Z3841⟩,⟨Z884,(R u101 (R Z1904 u69 69) 101),Z2899,Z3951⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4057 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),(R u37 Z2278 37),Z3410⟩,⟨⟨Z488,(R Z4131 u127 127),Z488,Z488⟩,Z1531,Z2483,Z3716⟩,⟨(R u71 Z739 71),Z1729,Z2770,Z3884⟩,⟨Z917,(R u101 Z1940 101),(R u124 (R u123 Z3083 123) 124),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4010,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1028,Z2035,Z3199⟩,⟨⟨(R u71 Z362 71),Z4079,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1225 84),Z2358,Z3566⟩,⟨⟨Z581,Z4154,Z581,Z581⟩,Z1553,Z2583,Z3778⟩,⟨Z788,(R (R Z1817 u107 107) u115 115),Z2802,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4027,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1104,(R (R Z2138 u44 44) u58 58),Z3304⟩,⟨⟨Z441,Z4100,Z441,Z441⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2381,Z3613⟩,⟨Z628,(R (R Z1602 u91 91) u127 127),Z2659,Z3826⟩,⟨(R u1 Z823 1),Z1870,Z2863,(R Z3938 u127 127)⟩⟩,⟨⟨⟨Z264,(R Z4044 u91 91),Z264,Z264⟩,(R u7 Z1141 7),(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨Z476,(R Z4117 u107 107),Z476,Z476⟩,(R Z1468 u30 30),(R Z2457 u44 44),Z3665⟩,⟨Z700,(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3868⟩,⟨(R u84 Z894 84),(R u37 Z1908 37),Z2906,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4061,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1184,(R (R Z2325 u105 105) u125 125),Z3449⟩,⟨⟨Z500,(R Z4135 u115 115),Z500,Z500⟩,Z1535,(R u57 Z2490 57),Z3722⟩,⟨(R u71 Z749 71),Z1749,Z2780,Z3896⟩,⟨(R Z940 u20 20),(R u37 (R u7 Z1973 7) 37),(R u57 Z3106 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,Z2057,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z369 71),Z4086,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1239 57),Z2366,Z3572⟩,⟨⟨(R Z593 u92 92),(R Z4160 u115 115),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1562,(R (R Z2591 u113 113) u122 122),Z3784⟩,⟨Z795,Z1841,Z2807,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z156,Z4032,Z156,Z156⟩,Z1117,(R (R Z2143 u44 44) u58 58),(R u124 Z3308 124)⟩,⟨⟨Z452,Z4104,Z452,Z452⟩,(R u28 Z1344 28),Z2388,Z3620⟩,⟨(R Z647 u69 69),(R u28 Z1611 28),(R u124 (R u84 Z2688 84) 124),Z3830⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),(R Z3943 u91 91)⟩⟩,⟨⟨⟨Z293,(R (R Z4049 u91 91) u127 127),Z293,Z293⟩,(R u7 Z1149 7),Z2264,Z3338⟩,⟨⟨Z480,Z4121,Z480,Z480⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2461 u44 44) u64 64),Z3690⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1692 65) 101),Z2755,Z3876⟩,⟨(R u84 Z902 84),Z1931,Z2911,Z3961⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4066,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1197,Z2335,Z3488⟩,⟨⟨Z520,(R Z4140 u107 107),Z520,Z520⟩,Z1539,(R u57 Z2503 57),Z3756⟩,⟨Z765,Z1753,Z2786,Z3903⟩,⟨(R u84 Z999 84),(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57),Z3978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460968 ok2460968)
