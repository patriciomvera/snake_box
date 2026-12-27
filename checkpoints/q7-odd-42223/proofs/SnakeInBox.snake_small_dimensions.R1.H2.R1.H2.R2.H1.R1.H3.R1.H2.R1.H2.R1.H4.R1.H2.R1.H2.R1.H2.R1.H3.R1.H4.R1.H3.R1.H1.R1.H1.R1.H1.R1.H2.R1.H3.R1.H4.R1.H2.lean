import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2463453 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 99517749035156) (lf 9445818464107210014896) (lf 9518817198302440767492)) (node (lf 12013707411) (lf 7084410014100092207262) (lf 1157564758318907584) (lf 12013707411)) (node (lf 1318945) (lf 15101206673) (lf 105563317338136) (lf 1318945)) (node (lf 1044936280432214152) (lf 1062977070778040484) (lf 12482895930) (lf 1044936280432214152))) (node (node (lf 10000375941) (lf 106115288703129) (lf 1126035161941164210) (lf 10000375941)) (node (lf 10537312389) (lf 1630403) (lf 3195211) (lf 10537312389)) (node (lf 8265006124671624773776) (lf 794711) (lf 10469531676) (lf 8265006124671624773776)) (node (lf 792728653582860428) (lf 7047274597) (lf 16107700288) (lf 792728653582860428))) (node (node (lf 10268844169) (lf 8389091373) (lf 16980598971) (lf 10268844169)) (node (lf 6715326495144419672198) (lf 127557309087880) (lf 3219847) (lf 6715326495144419672198)) (node (lf 125905692565667) (lf 2072781) (lf 11543371820) (lf 125905692565667)) (node (lf 12953460911) (lf 68726792429645) (lf 15302516836) (lf 12953460911))) (node (node (lf 1695889) (lf 106115691405495) (lf 9445881521099734106302) (lf 1695889)) (node (lf 981871590655615122) (lf 1712333) (lf 1597575) (lf 981871590655615122)) (node (lf 15503515811) (lf 17248821409) (lf 123157382692916) (lf 15503515811)) (node (lf 3691405331) (lf 1957999) (lf 138553498501216) (lf 3691405331)))) (node (node (node (lf 1597573) (lf 1396149973036711958) (lf 9445818463007429755056) (lf 1597573)) (node (lf 86321931657363) (lf 4362592305) (lf 3416479) (lf 86321931657363)) (node (lf 88521357631641) (lf 1728659) (lf 117657945423896) (lf 88521357631641)) (node (lf 129205167038635) (lf 1892455) (lf 125356808634426) (lf 129205167038635))) (node (node (lf 13221666949) (lf 855786745484361882) (lf 16577781975) (lf 13221666949)) (node (lf 1237015) (lf 1679557) (lf 3391845) (lf 1237015)) (node (lf 12013838499) (lf 1794259) (lf 117658213859356) (lf 12013838499)) (node (lf 7449468967) (lf 1908967) (lf 14362001475) (lf 7449468967))) (node (node (lf 95117487743109) (lf 8389140533) (lf 16846250171) (lf 95117487743109)) (node (lf 88520954929301) (lf 876623) (lf 3441021) (lf 88520954929301)) (node (lf 15369347237) (lf 69825498701915) (lf 125355869110316) (lf 15369347237)) (node (lf 11879686289) (lf 139104127639781) (lf 16912449615) (lf 11879686289))) (node (node (lf 1695903) (lf 106115691372719) (lf 9408965512754617893054) (lf 1695903)) (node (lf 720662262378037388) (lf 1941709) (lf 14362402902) (lf 720662262378037388)) (node (lf 127005875298467) (lf 15504023779) (lf 138550545711156) (lf 127005875298467)) (node (lf 12148170899) (lf 140203907735783) (lf 16108011622) (lf 12148170899)))) (node (node (node (lf 1597587) (lf 9076653869361651925142) (lf 2023635) (lf 1597587)) (node (lf 10537312403) (lf 869299194036617376) (lf 3326223) (lf 10537312403)) (node (lf 123708011454623) (lf 14094467220) (lf 16107372568) (lf 123708011454623)) (node (lf 1053944579064430763) (lf 135805189808295) (lf 139650460008506) (lf 1053944579064430763))) (node (node (lf 581639) (lf 1126002723126591642) (lf 2056315) (lf 581639)) (node (lf 87421443301523) (lf 15369543813) (lf 3424615) (lf 87421443301523)) (node (lf 8338730055520019054755) (lf 14967070875) (lf 16107405340) (lf 8338730055520019054755)) (node (lf 12819226795) (lf 1974505) (lf 15436636262) (lf 12819226795))) (node (node (lf 918820095555379332) (lf 3557138461) (lf 16980599021) (lf 918820095555379332)) (node (lf 828750302635278484) (lf 1925325) (lf 10201653272) (lf 828750302635278484)) (node (lf 99517413499013) (lf 140202833862815) (lf 139649520484396) (lf 99517413499013)) (node (lf 132503030833297) (lf 132507057823917) (lf 123159664394326) (lf 132503030833297))) (node (node (lf 9731940489) (lf 140200686117023) (lf 141304358904001) (lf 9731940489)) (node (lf 12819112095) (lf 778319) (lf 1966215) (lf 12819112095)) (node (lf 12416589991) (lf 15504007331) (lf 13087719478) (lf 12416589991)) (node (lf 12550824099) (lf 9372026984762097385646) (lf 139654889193596) (lf 12550824099)))) (node (node (node (lf 9463472261) (lf 12953526455) (lf 2056371) (lf 9463472261)) (node (lf 99516071190661) (lf 9445602264933327044768) (lf 3424567) (lf 99516071190661)) (node (lf 106113677861009) (lf 1108007568553951382) (lf 98966515908636) (lf 106113677861009)) (node (lf 7315267629) (lf 9076843046387410583718) (lf 117660629778496) (lf 7315267629))) (node (node (lf 1630343) (lf 8389140539) (lf 8523833403) (lf 1630343)) (node (lf 118208171548823) (lf 8486466157489704943750) (lf 3424633) (lf 118208171548823)) (node (lf 11611185315) (lf 16980336797) (lf 100067101294636) (lf 11611185315)) (node (lf 16040583343) (lf 15772442795) (lf 14362001487) (lf 16040583343))) (node (node (lf 647215) (lf 1564735) (lf 1720444884832075838) (lf 647215)) (node (lf 102815008792731) (lf 1925315) (lf 12080701492) (lf 102815008792731)) (node (lf 1368103) (lf 9371954918371161129118) (lf 13087703092) (lf 1368103)) (node (lf 132504104607889) (lf 139104127590605) (lf 138552827412566) (lf 132504104607889))) (node (node (lf 11879587985) (lf 140200551866543) (lf 141304224555201) (lf 11879587985)) (node (lf 14966579355) (lf 1827023) (lf 94568200896536) (lf 14966579355)) (node (lf 828759099600830600) (lf 13134568226422340206660) (lf 16107618358) (lf 828759099600830600)) (node (lf 101716973740181) (lf 132507192107217) (lf 101716973740181) (lf 101716973740181))))) (node (node (node (node (lf 1106053) (lf 101167217803412) (lf 8892402629997261095088) (lf 1106053)) (node (lf 10403111059) (lf 9371810785588751483038) (lf 3195139) (lf 10403111059)) (node (lf 35736342732825) (lf 16174948497) (lf 13087473688) (lf 35736342732825)) (node (lf 102816082665643) (lf 1044961022799544484) (lf 13893058618) (lf 102816082665643))) (node (node (lf 11074117765) (lf 12416622745) (lf 17114783975) (lf 11074117765)) (node (lf 12147990677) (lf 1728707) (lf 3244363) (lf 12147990677)) (node (lf 1335331) (lf 712729) (lf 13087506460) (lf 1335331)) (node (lf 1062946280693907620) (lf 15638257893) (lf 138551351017536) (lf 1062946280693907620))) (node (node (lf 10268844169) (lf 8389091357) (lf 17114816747) (lf 10268844169)) (node (lf 7896026205551489900678) (lf 127557309071496) (lf 3375485) (lf 7896026205551489900678)) (node (lf 125906229436579) (lf 1679517) (lf 13892943916) (lf 125906229436579)) (node (lf 16174686383) (lf 132507057873125) (lf 15436734566) (lf 16174686383))) (node (node (lf 1302663) (lf 106115691405487) (lf 9445881521099733975230) (lf 1302663)) (node (lf 981886983952621714) (lf 15906513101) (lf 1105999) (lf 981886983952621714)) (node (lf 12282355879) (lf 1153045214564843680) (lf 125356405981236) (lf 12282355879)) (node (lf 12282405043) (lf 132507192090855) (lf 139653010145376) (lf 12282405043)))) (node (node (node (lf 1204359) (lf 1396146124410372118) (lf 1007715) (lf 1204359)) (node (lf 99516071190675) (lf 1441187619047604256) (lf 3482023) (lf 99516071190675)) (node (lf 106113677910173) (lf 14698602707) (lf 123155503644696) (lf 106113677910173)) (node (lf 129205167055019) (lf 13208364209916567371846) (lf 126456320278586) (lf 129205167055019))) (node (node (lf 13221798021) (lf 1126004372998078634) (lf 16577781943) (lf 13221798021)) (node (lf 30238247673875) (lf 1876165) (lf 3424613) (lf 30238247673875)) (node (lf 11476983971) (lf 1794203) (lf 123155772080156) (lf 11476983971)) (node (lf 7449600047) (lf 16175145189) (lf 14362894422) (lf 7449600047))) (node (node (lf 95118293082253) (lf 4362444829) (lf 16846119099) (lf 95118293082253)) (node (lf 101715631349911) (lf 12175328519692063703106) (lf 3359103) (lf 101715631349911)) (node (lf 12148056197) (lf 69825498701911) (lf 126455380754476) (lf 12148056197)) (node (lf 16174686381) (lf 130307900350637) (lf 16913129596) (lf 16174686381))) (node (node (lf 1695919) (lf 106115691372703) (lf 141304359002353) (lf 1695919)) (node (lf 6375596055) (lf 1679501) (lf 15033491552) (lf 6375596055)) (node (lf 8486322024707295297670) (lf 15772459235) (lf 139650057355316) (lf 8486322024707295297670)) (node (lf 12550856883) (lf 140203907735727) (lf 138553901154406) (lf 12550856883)))) (node (node (node (lf 1597603) (lf 9076626847213796245654) (lf 2023603) (lf 1597603)) (node (lf 12147925139) (lf 1153027620231119024) (lf 3309861) (lf 12147925139)) (node (lf 88521223381137) (lf 1761367) (lf 138548666662936) (lf 88521223381137)) (node (lf 1053944579064422562) (lf 9076870068535266394310) (lf 13087801408) (lf 1053944579064422562))) (node (node (lf 1122439) (lf 4362559541) (lf 8523849851) (lf 1122439)) (node (lf 100615582834835) (lf 1630279) (lf 3252619) (lf 100615582834835)) (node (lf 1351717) (lf 1843419) (lf 138548935098396) (lf 1351717)) (node (lf 16040452267) (lf 16040960235) (lf 1966275) (lf 16040452267))) (node (node (lf 918828891648401540) (lf 8389042221) (lf 140754468946156) (lf 918828891648401540)) (node (lf 828746454143238280) (lf 1794255) (lf 10469212167) (lf 828746454143238280)) (node (lf 125905692565637) (lf 140202699612375) (lf 100067638165556) (lf 125905692565637)) (node (lf 12953460881) (lf 139104396091597) (lf 125358687682646) (lf 12953460881))) (node (node (lf 10805715085) (lf 105015911309487) (lf 141304358772929) (lf 10805715085)) (node (lf 14966595743) (lf 909391) (lf 16912539772) (lf 14966595743)) (node (lf 11879637129) (lf 15772442787) (lf 12214460470) (lf 11879637129)) (node (lf 12550824083) (lf 9372022478413690945710) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 10000343173) (lf 106115288719513) (lf 1859795) (lf 10000343173)) (node (lf 10268876933) (lf 1153027619828400288) (lf 3440961) (lf 10268876933)) (node (lf 123705863905425) (lf 1108003719927611542) (lf 100066027552796) (lf 123705863905425)) (node (lf 130304007577771) (lf 9076870068535266164902) (lf 123158187999296) (lf 130304007577771))) (node (node (lf 9731907717) (lf 3959857181) (lf 17114833147) (lf 9731907717)) (node (lf 118209782161559) (lf 127557309087940) (lf 3449251) (lf 118209782161559)) (node (lf 12148056227) (lf 1843405) (lf 102266124582956) (lf 12148056227)) (node (lf 1450033) (lf 9224444023324234498218) (lf 14362992726) (lf 1450033))) (node (node (lf 9961593105864873607174) (lf 69823350956091) (lf 1720444884831944766) (lf 9961593105864873607174)) (node (lf 102814874558611) (lf 1925339) (lf 12214919222) (lf 102814874558611)) (node (lf 56628540137507) (lf 1843297) (lf 12080242740) (lf 56628540137507)) (node (lf 1466419) (lf 130307497500845) (lf 125359358771296) (lf 1466419))) (node (node (lf 14027202705) (lf 140200551866527) (lf 141303419248833) (lf 14027202705)) (node (lf 12819095703) (lf 1958095) (lf 98966247473176) (lf 12819095703)) (node (lf 1044936280432230564) (lf 13134568226422340206628) (lf 138550679928886) (lf 1044936280432230564)) (node (lf 101167217918116) (lf 132507192107185) (lf 101167217918116) (lf 101167217918116))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 9445818464107209818288) (lf 1204357)) (node (lf 7748434236364146507923) (lf 9371810785588483047582) (lf 3293443) (lf 7748434236364146507923)) (node (lf 53330676293661) (lf 132506252353681) (lf 10201194520) (lf 53330676293661)) (node (lf 102815948431523) (lf 1062975421309026468) (lf 117660227125306) (lf 102815948431523))) (node (node (lf 13221601413) (lf 12953526425) (lf 17114783959) (lf 13221601413)) (node (lf 12147925125) (lf 1859779) (lf 3342667) (lf 12147925125)) (node (lf 11208532131) (lf 794649) (lf 10469629980) (lf 11208532131)) (node (lf 1062946280693907596) (lf 16175145191) (lf 139650862661696) (lf 1062946280693907596))) (node (node (lf 1187977) (lf 4362510381) (lf 17114816731) (lf 1187977)) (node (lf 7896026205551422750854) (lf 647245) (lf 3391869) (lf 7896026205551422750854)) (node (lf 12148121765) (lf 2072733) (lf 117659287601196) (lf 12148121765)) (node (lf 132504104607919) (lf 139104396091627) (lf 1966159) (lf 132504104607919))) (node (node (lf 1433735) (lf 106115691405471) (lf 9445881521099197104318) (lf 1433735)) (node (lf 1286173) (lf 1679557) (lf 1695879) (lf 1286173)) (node (lf 15503581351) (lf 1859683) (lf 126455917625396) (lf 15503581351)) (node (lf 12550840499) (lf 140203907735787) (lf 16107995236) (lf 12550840499)))) (node (node (node (lf 1335431) (lf 7010591510958326464662) (lf 2056439) (lf 1335431)) (node (lf 10268876947) (lf 106115691389105) (lf 3547567) (lf 10268876947)) (node (lf 106113677910169) (lf 14430134419) (lf 125354526933016) (lf 106113677910169)) (node (lf 129205167022243) (lf 13208337187768711561254) (lf 16107651130) (lf 129205167022243))) (node (node (lf 7231862348606289805445) (lf 1126004372998078618) (lf 16577650871) (lf 7231862348606289805445)) (node (lf 30238650343447) (lf 1613957) (lf 3457381) (lf 30238650343447)) (node (lf 12013887651) (lf 14967070931) (lf 125354795368476) (lf 12013887651)) (node (lf 12819243183) (lf 16175145189) (lf 15033983072) (lf 12819243183))) (node (node (lf 95118293049477) (lf 8389140525) (lf 2072701) (lf 95118293049477)) (node (lf 6789122479188201341064) (lf 1695949) (lf 3383707) (lf 6789122479188201341064)) (node (lf 15369412773) (lf 123710025195735) (lf 16107536428) (lf 15369412773)) (node (lf 106114751766673) (lf 139104127639725) (lf 17046683727) (lf 106114751766673))) (node (node (lf 927837191354318982) (lf 140200686117047) (lf 141304359002305) (lf 927837191354318982)) (node (lf 6375858207) (lf 15906480269) (lf 15301927012) (lf 6375858207)) (node (lf 11879637157) (lf 15369789603) (lf 102266795671606) (lf 11879637157)) (node (lf 12282388643) (lf 140203773485287) (lf 16913399932) (lf 12282388643)))) (node (node (node (lf 873787397950718084) (lf 9076653869361651826838) (lf 2056419) (lf 873787397950718084)) (node (lf 99516339658901) (lf 1153027620231119008) (lf 3522869) (lf 99516339658901)) (node (lf 106113677893785) (lf 1108007568553951430) (lf 139648178307096) (lf 106113677893785)) (node (lf 1417261) (lf 9076870068535266394278) (lf 12885549120) (lf 1417261))) (node (node (lf 1237127) (lf 4362559533) (lf 8389615723) (lf 1237127)) (node (lf 118207768879251) (lf 12027664488512300269574) (lf 3375481) (lf 118207768879251)) (node (lf 55528894341157) (lf 2072795) (lf 139648446742556) (lf 55528894341157)) (node (lf 12819226791) (lf 15906726059) (lf 16913031292) (lf 12819226791))) (node (node (lf 647185) (lf 8389042205) (lf 2089087) (lf 647185)) (node (lf 828750302635278472) (lf 1925327) (lf 10470088732) (lf 828750302635278472)) (node (lf 125906229436549) (lf 140202699579551) (lf 102266661453876) (lf 125906229436549)) (node (lf 16174817457) (lf 139104396091565) (lf 126458199326806) (lf 16174817457))) (node (node (lf 14026940557) (lf 105015911309471) (lf 141304224686305) (lf 14026940557)) (node (lf 10671579287) (lf 1712335) (lf 17046757502) (lf 10671579287)) (node (lf 12416508041) (lf 8634112179769926238370) (lf 13893025846) (lf 12416508041)) (node (lf 1482805) (lf 132507192107241) (lf 1482805) (lf 1482805)))) (node (node (node (lf 11074084997) (lf 12416639129) (lf 1859763) (lf 11074084997)) (node (lf 12147957909) (lf 581699) (lf 3522881) (lf 12147957909)) (node (lf 123708011454617) (lf 1108007568553853078) (lf 102265050841116) (lf 123708011454617)) (node (lf 130303739125925) (lf 9076870067985174806694) (lf 125357211287616) (lf 130303739125925))) (node (node (lf 10268778629) (lf 8389091381) (lf 16980599019) (lf 10268778629)) (node (lf 118209782145171) (lf 114362498449544) (lf 3473785) (lf 118209782145171)) (node (lf 15369281699) (lf 2072801) (lf 105564659515436) (lf 15369281699)) (node (lf 11879702701) (lf 1941613) (lf 15034081376) (lf 11879702701))) (node (node (lf 1302673) (lf 69823350956087) (lf 140203773386943) (lf 1302673)) (node (lf 120409073885339) (lf 1053962173398220994) (lf 12483354682) (lf 120409073885339)) (node (lf 56628540203047) (lf 15101321377) (lf 13893009460) (lf 56628540203047)) (node (lf 3691421747) (lf 139104127393965) (lf 126458870415456) (lf 3691421747))) (node (node (lf 10134659219) (lf 140200551833775) (lf 1157564759124345056) (lf 10134659219)) (node (lf 14966579351) (lf 16174948557) (lf 100065759117336) (lf 14966579351)) (node (lf 1044931881714614408) (lf 13134550210374361710628) (lf 105565599039546) (lf 1044931881714614408)) (node (lf 101167217918100) (lf 141303419347177) (lf 101167217918100) (lf 101167217918100))))) (node (node (node (node (lf 1335429) (lf 1396149973036711974) (lf 9445818464106941382832) (lf 1335429)) (node (lf 1220629) (lf 1581121) (lf 3350935) (lf 1220629)) (node (lf 53330676293657) (lf 1761491) (lf 13892780056) (lf 53330676293657)) (node (lf 129204227498147) (lf 1062977070777794724) (lf 123157785346106) (lf 129204227498147))) (node (node (lf 11074183301) (lf 1531963) (lf 17114783927) (lf 11074183301)) (node (lf 6641530511650192507012) (lf 1613893) (lf 3318163) (lf 6641530511650192507012)) (node (lf 11476967587) (lf 1827035) (lf 13892812828) (lf 11476967587)) (node (lf 1062946280693858444) (lf 16175145191) (lf 1597519) (lf 1062946280693858444))) (node (node (lf 1253513) (lf 4362510365) (lf 17114816699) (lf 1253513)) (node (lf 1253401) (lf 745551) (lf 3416479) (lf 1253401)) (node (lf 11611185285) (lf 1826911) (lf 123156845821996) (lf 11611185285)) (node (lf 12953460909) (lf 132507057873069) (lf 1966287) (lf 12953460909))) (node (node (lf 1433759) (lf 140200686117051) (lf 9445881518900173848766) (lf 1433759)) (node (lf 10537361557) (lf 13758931085) (lf 14362001415) (lf 10537361557)) (node (lf 15503646887) (lf 6913040483) (lf 16107601972) (lf 15503646887)) (node (lf 12148170915) (lf 132507192090799) (lf 138553766936676) (lf 12148170915)))) (node (node (node (lf 1335443) (lf 9076653869361651925158) (lf 2023651) (lf 1335443)) (node (lf 99516339626131) (lf 141300197695649) (lf 3211535) (lf 99516339626131)) (node (lf 123705863954585) (lf 1613973) (lf 126454038577176) (lf 123705863954585)) (node (lf 1053937981860438178) (lf 131407143297191) (lf 138550948364346) (lf 1053937981860438178))) (node (node (lf 188423) (lf 1126004372998013082) (lf 3080296) (lf 188423)) (node (lf 47832447000599) (lf 15369609413) (lf 3359079) (lf 47832447000599)) (node (lf 15235113123) (lf 16846151899) (lf 126454307012636) (lf 15235113123)) (node (lf 11745452199) (lf 1908965) (lf 15302418532) (lf 11745452199))) (node (node (lf 112711552966797) (lf 8389140509) (lf 208915598884972) (lf 112711552966797)) (node (lf 720660063086346376) (lf 1679555) (lf 3441023) (lf 720660063086346376)) (node (lf 15369281669) (lf 140202833862871) (lf 138550008840236) (lf 15369281669)) (node (lf 132504104607917) (lf 139104396091621) (lf 17047347326) (lf 132504104607917))) (node (node (lf 1187857) (lf 140200686117039) (lf 141304358904033) (lf 1187857)) (node (lf 10805829783) (lf 647239) (lf 15436144742) (lf 10805829783)) (node (lf 12416508069) (lf 15772475619) (lf 105565330604086) (lf 12416508069)) (node (lf 12282388627) (lf 140203773485231) (lf 17047617662) (lf 12282388627)))) (node (node (node (lf 4630814725) (lf 12416639157) (lf 2056403) (lf 4630814725)) (node (lf 10537345173) (lf 1153027620231053472) (lf 3359031) (lf 10537345173)) (node (lf 106113677893777) (lf 999917328870719638) (lf 94568469331996) (lf 106113677893777)) (node (lf 3288703013) (lf 8781695141208057757862) (lf 13893107776) (lf 3288703013))) (node (node (lf 1368199) (lf 4362559517) (lf 8523833435) (lf 1368199)) (node (lf 100615985504407) (lf 15503909063) (lf 3408249) (lf 100615985504407)) (node (lf 10773132750418740527108) (lf 1794205) (lf 98967589650476) (lf 10773132750418740527108)) (node (lf 16040452263) (lf 16040943787) (lf 17047249022) (lf 16040452263))) (node (node (lf 647199) (lf 8388976669) (lf 1720444884832075870) (lf 647199)) (node (lf 828750302635262088) (lf 1794243) (lf 11543830572) (lf 828750302635262088)) (node (lf 8412526040113556504708) (lf 8265145767599913156766) (lf 105565196386356) (lf 8412526040113556504708)) (node (lf 16174686353) (lf 132507057627309) (lf 16107880534) (lf 16174686353))) (node (node (lf 10805715081) (lf 140200551866551) (lf 141304224686273) (lf 10805715081)) (node (lf 12819095707) (lf 1695943) (lf 85772107743256) (lf 12819095707)) (node (lf 15637880999) (lf 1876069) (lf 123157516910646) (lf 15637880999)) (node (lf 1387137825643986964) (lf 141303419363565) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 13221568645) (lf 12953526453) (lf 1728691) (lf 13221568645)) (node (lf 99516339626117) (lf 1614019) (lf 3227975) (lf 99516339626117)) (node (lf 123708011454609) (lf 9076798001593970114710) (lf 105563585773596) (lf 123708011454609)) (node (lf 130303739076749) (lf 1908841) (lf 126456722931776) (lf 130303739076749))) (node (node (lf 10268778629) (lf 3959791645) (lf 16980599003) (lf 10268778629)) (node (lf 118209782210711) (lf 127556637982856) (lf 3539321) (lf 118209782210711)) (node (lf 99517413499043) (lf 1843357) (lf 13087637548) (lf 99517413499043)) (node (lf 106114751783085) (lf 68726792478821) (lf 15301640271) (lf 106114751783085))) (node (node (lf 1433745) (lf 69823216705591) (lf 9445881521099734106334) (lf 1433745)) (node (lf 102815008776339) (lf 14027432133) (lf 12886007872) (lf 102815008776339)) (node (lf 12282290339) (lf 17248821457) (lf 117659824472116) (lf 12282290339)) (node (lf 3959873587) (lf 9298226494919463764140) (lf 16107962464) (lf 3959873587))) (node (node (lf 10403094675) (lf 140200551833759) (lf 1157564759124213952) (lf 10403094675)) (node (lf 14966841503) (lf 16175079633) (lf 102264782405656) (lf 14966841503)) (node (lf 1044936280432230536) (lf 1062977070778040516) (lf 13087752250) (lf 1044936280432230536)) (node (lf 828761849185206420) (lf 9445818464107210014928) (lf 828761849185206420) (lf 828761849185206420))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17ce19083250a11 0x5fa16cc2d90029 0x522fac3a702ce 0x12da2fbc13b0296) (w 0xb722fcc4c5098e 0x12722fdc3350682 0x1304247449d891a 0x120e000805b0906)) (q (w 0x126e25c84bb0935 0x12ba24bc4cd092d 0x87c14944af899a 0x131626384c48bfb) (w 0x17fe199833b05b9 0x69c0d281270325 0x180e25a842e8c03 0x121e02d84870921))) (q (q (w 0xc52248c0a30401 0x123424a4605860e 0x69c03a8408891b 0x12620e8c3d103a2) (w 0xc6224ac4cf0976 0x20c0604499860e 0x12ec25c408381ea 0x132e26684ca8973)) (q (w 0x7f2258c4bb0961 0xc6a266c1e90126 0xa9c1884607860e 0x1282305c3070c13) (w 0x16c165848f0982 0x27420981fc80b7 0x12860ea8406891f 0x52260c09d01a5)))) (q (q (q (w 0x12aa26ec57f09ba 0xc2404244ab8976 0x15fe04680148977 0xdf61b383a106f9) (w 0x10ba306c2ff0581 0x7940fd460f8742 0x88c11285568c23 0x185604680d28c27)) (q (w 0x185e29e81d50a99 0x185c0e381cb0b41 0x51410f81788c2f 0x22c0fe4619838e) (w 0x159a30ec1e90c37 0x109418c461f8762 0x122425b860e8c43 0x15fc18844898952))) (q (q (w 0xafa2bfc41b06da 0x7ea311c29f0542 0x4940ab46258276 0x12a2313c18102fe) (w 0x70403644a9898e 0xaac2bf8382898f 0xbd417b82c08c53 0x7040b1817e8c57)) (q (w 0x18be134820c8c5b 0x6b4318c0f100d9 0x57c0f6820c8c67 0x18de20982148c6b) (w 0x18be0b1862f04d2 0x14231cc26500d9 0xbb60d081a305da 0x5231dc1dd040d))))) (q (q (q (q (w 0x7740fb46238c46 0x57c0f6821283ef 0x18fe15583828c7b 0x19060e381450301) (w 0xc421bec48906f9 0x190e04684898612 0xaac314813d002a 0xadc214831a8c53)) (q (w 0x10bc24584bc8c8b 0xfa4230448b895a 0x5140e58180895b 0x191e1e78380897b) (w 0x153a324c13f0401 0x5fa325c2450492 0x6140d1464d8386 0x5fc09281808c9f))) (q (q (w 0x9bc138806c824b 0x130e26584c28ca3 0x832314c3af0c51 0x1b2329c16304e6) (w 0x98c31c4655837a 0x195e0c282308c73 0x1b232cc3b10b8d 0x151a32dc27904f6)) (q (w 0x8aa32ec5e1049a 0xaac1bf465f84e6 0x190610f86408cc3 0x197a331c1b502fd) (w 0x9d4116465f8306 0x197c036866581b2 0xfac0e184068cbf 0x19a61d482b88ccf)))) (q (q (q (w 0x1b2335c36706f5 0x714036466d8606 0xec420441c583b2 0x12b621d84ac8cdf) (w 0xfe01f82ad057d 0x541b881610731 0x10a432280b5007e 0xe7c29184d5056e)) (q (w 0x26c1884671860e 0x14b431482ab0ce7 0xc1c338852f0742 0xc9419084f70a52) (w 0x18a6217852309aa 0xf0c338c36b06fd 0x19de15585ff0ceb 0x19da33cc1c300d9))) (q (q (w 0x14b41cf85270a46 0x19de29585310742 0x14ba33dc2ab0575 0xf0c2ff46778cee) (w 0x19f61b482ab06fe 0x17dc33fc2530a31 0xf1c09885330a2e 0x148c26a83b5078a)) (q (w 0x1a0612685168bef 0x11ec0e585330a3e 0x17dc1ff840308ea 0x540b083950826) (w 0x17de1f1852309aa 0x70c06780b100d9 0xffc201836103ae 0x5f411181568387)))))) (q (q (q (q (q (w 0x93428f415782fe 0xf1c28b815703aa 0xe4419e85330386 0x3c1f1852709aa) (w 0x43c06b4157811a 0x70e0eb817100da 0x11d41e386810a65 0x101c23d851f0806)) (q (w 0x55c1ca81650386 0x13541f185f7011a 0xb0433e85ff0a4e 0x13dc02382c3055a) (w 0x149c29582ff0646 0xdbc2ff41578a46 0xe7c293852302ae 0x55e29886770a56))) (q (q (w 0x70e1a6830b0629 0xb741f1836f0725 0xbfc15d81c30552 0x14a415b84290a62) (w 0x149c291867702ae 0x10bc314852b073e 0x53c158838282af 0x17de19580e08723)) (q (w 0x4ac0c945ff80fe 0x57c1074629835e 0x173c21e85fa8cef 0xb2a2fdc43b0b6e) (w 0x2f410944a38946 0x53410f81fa817b 0x1a0623b85ee8cfb 0x7f2341c167041d)))) (q (q (q (w 0x2740fe46858146 0x1a261b3838a8d0f 0x1a2e0e681bf00d9 0x120a346c0af0411) (w 0xafa055c0ad0156 0x107c18840ad808e 0xff423e448383fe 0xc4420f82008d1f)) (q (w 0x8440da86308d23 0x77410546318426 0x1a4e0f282008417 0xb2a34ac3070621) (w 0x9242d242cb894a 0x1a5e10f8202894b 0xa4a34cc2eb00a1 0xc2c1ac469b838e))) (q (q (w 0x18ba34ec31b063a 0x11c0bf462f8432 0x1a86219845a8d3f 0x1a8e0eb804502fd) (w 0x682352c1850261 0x63a353c139030a 0xdac1f943b7876e 0x2a418c436986d2)) (q (w 0xbec17a840687e7 0x1aae02080d68d53 0x1196233840d08c9 0x352233c5b305b9) (w 0x9fc03646ad8176 0x74c263427f84fa 0xa7c15082ba898f 0x105e20b845e8d5f))))) (q (q (q (q (w 0x9ae135826900d9 0xb9617282e10575 0xca619483270629 0x102417483b305b9) (w 0x2d418c46b1880e 0xe941f484068d67 0x1abe35786b08d6b 0x113a358c04b01d1)) (q (w 0x106411446b7877a 0x8941484229845e 0xc5c208831c845f 0xf440a48386862f) (w 0x11c41f48400863b 0x1aee0ac817e8d73 0x1af612a823d0a39 0xe1a35fc0410199))) (q (q (w 0xba420246c187a2 0x17e422742e185c2 0x17e61f28460880b 0x1b0e22481890455) (w 0x692362c04701ad 0x842363c2e905d6 0x7da05fc42d017e 0x1b2108c0870266)) (q (w 0x112411546c98392 0x1b360c2822a8d97 0x18ca32ac1c90ca9 0x61c0d1407980f2) (w 0x2b615b80ac830f 0x18ce21482b70725 0x17fa041c0350105 0x6cc1db40e781ce)))) (q (q (q (w 0xae615082b8876f 0xdd21abc2f906ad 0xbec1f84375854a 0xd6617c835887e3) (w 0x30a0b5c03702d5 0xd406040c3806a 0x31601a80c48183 0xad21b4c2fb06d1)) (q (w 0x86431640318062 0x17fe0f38648856b 0x19a2316c1eb0ca5 0xe8433546498542) (w 0x19a61d886a28ca7 0x197a2bfc2a50afd 0xbc055465f83d6 0x2ae35486ae805f))) (q (q (w 0x127a000c4850001 0x129c00044858966 0xa9615280148003 0x5214fc29f0029) (w 0xa8c00a42cf859e 0xa8615080148547 0x5216bc2d70029 0x14fc00a449f8b4e)) (q (w 0x12ce2db8014894f 0x5229fc5af0029 0x16c400a45238a46 0x16ae2d580148b4f) (w 0x522acc5590029 0x15c400a45938b26 0x140e28180148ae3 0x522d7c5b50029))))))) (q (q (q (q (q (q (w 0x16cc00a45ad8b5a 0x4600882dc802b 0xb72004c00905b9 0x138416e40138026) (w 0xbbc14e803085bb 0xae617b82b88063 0x127a150c0390541 0x139416e449f89c6)) (q (w 0x138617b864885bb 0x12ca253c4d7094d 0x13b429f44b389ea 0x135626a852289af) (w 0x16aa271c4ef0b4d 0x13642ac44e589d2 0x137e26f859289db 0x140a27ac4db0ae1))) (q (q (w 0x13cc2d744d189a2 0x140e27585ac89e7 0x137a00ac4f10029 0x165c0c281890022) (w 0x148e2cb81890012 0xe6a012c02500a1 0x8221cbc397081e 0x7c411841dd83ba)) (q (w 0x1b406c82288737 0x37c042453f8c72 0x2c60f983090162 0x14fa06fc1f30975) (w 0x8aa0dfc1bf039a 0x7ac13b84bb888e 0x7cc0f882d68ab3 0x1744191850a8ae3)))) (q (q (q (w 0xc9426845938be6 0xc9427e45a78a06 0x141a2d6c5770b57 0x422d7c5bd064a) (w 0x4a2d8c1f30d86 0x8ba2d9c1850d96 0x16d6130822f838e 0x33e067817501a1)) (q (w 0x5d621183ed0725 0xfb611b824b0a75 0xfb428b82350a39 0x4c00884d487db) (w 0x4c00884dc8b6f 0x4c00884d08b7b 0x4400984a68ba3 0x19ae0f384f28c93))) (q (q (w 0x1a8e0f3813f03f5 0x4c008800909bd 0x4400484ec8d5f 0x4426b46c38026) (w 0x192600486488d97 0x1b3e2a1854d07a6 0x13d22dec0090b79 0x15d400980090022)) (q (w 0x41c081852a8da3 0x1b0e2ae86c28da7 0x1aba2dbc0090b6d 0x96c22d46af8b2e) (w 0x1b560a8820284b7 0x115a36bc3e10729 0x1a0236cc2f305e2 0x11ac2d0446d88da))))) (q (q (q (q (w 0x177a340c46d0b4a 0x108223cc47908ee 0x174236dc2a3054a 0x1746283843d087e) (w 0x23c04fc09f09b9 0x10f421f86c2811f 0x4c00486ca8dbb 0x1b2e2f285c107a6)) (q (w 0xf64233c5c708cd 0xf7423343d9879e 0xf6436543dd87aa 0x141c00485d08d97) (w 0x13ca2e8c43f087a 0x172c00980090022 0x1b860ef82088dbf 0x1b8e11c823d0aad))) (q (q (w 0x80c0f481e7013d 0x148402d409f83f6 0x73c14d46e589a6 0x23c0f481fc8dcf) (w 0x27c0a8813f09ba 0x93c2aa853b0a3a 0xc42047c249049a 0x27e15583830836)) (q (w 0xa7a374c09d0d25 0x181a375c1ed03de 0x302376c42d0176 0x121425146ef81de) (w 0x51430840318062 0x128e0eb8678890b 0x8b2308c12b031d 0x1b3233cc1f301b6)))) (q (q (q (w 0x6bc30846cd83e2 0x23e11c808e835f 0x184612482390aa9 0x16f2323c3ad0c8d) (w 0x12bc1c646f18682 0x5040a982d8871b 0x160c19a86f08283 0x1bc6229843d02a7)) (q (w 0x54e37883c502a5 0x34a339c2ad0ce5 0x7e04d8311003e 0x7ea378c36f0841) (w 0x3fc05f46f3828a 0xc5c18d869d083e 0x1a7604e8482817f 0x102e1bc840b089d))) (q (q (w 0x1372208c4110621 0x101a26ec1e703d2 0x3fc23046f58762 0x1bde1f4842308be) (w 0x1b2336c6b50cda 0xdbc1ca410b8216 0x87c0bd46f987c6 0xdbc31946fb83aa)) (q (w 0x45c08546fd87c6 0x11ac21184ac8217 0x1c0625c842e8dff 0x35c06980ef0945) (w 0x1c0e10e816702fe 0x1c1606b80ef01a5 0x352383c4290c09 0x19b2384c21d016e)))))) (q (q (q (q (q (w 0x108c25681c504de 0x852256c43b0dee 0x704135806d016e 0x61a10ac22503a6) (w 0x240534187878e 0x88430d40a78022 0x105c18f461b83d2 0xbdc17c82fb084a)) (q (w 0x6c40da8130863f 0x110422586de8263 0x105e23b84a0836b 0x16da106c6370419) (w 0x7bc05e45278a4e 0x95412385a2817b 0x18de0d686c88b6f 0x352336c1ed0541))) (q (q (w 0x84a364c0d10036 0x6020b4c1ed02d2 0x7a426f4181808e 0x9bc1f584608def) (w 0x18960f386248e17 0x1c3609d814b0965 0x5fa0f6c1ed0ced 0x83a33bc17b003a)) (q (w 0x84a13ec16304fa 0x37a387c035006e 0x52c15140df81b6 0x107c0ff47118276) (w 0x115a389c3090e22 0x5841ca44578866 0x9cc107471586e2 0x19c2107c1eb02c6)))) (q (q (q (w 0xc2139c2ab075e 0x12ca018c34b0692 0xd2e2e780130022 0x19c6199833b0025) (w 0x114a38bc1cb0805 0xaac1884719879a 0x1c760c482308e37 0x7fa38fc7050189)) (q (w 0xd2a390c0990296 0xeea1a5c5cf0012 0x103420781b10372 0xae601c82b88e47) (w 0x92270c03909c1 0x79426e402585ce 0x6d622481b485cf 0x16f2058c08d0161))) (q (q (w 0x150c32444dd8b06 0x5d61b781748b7b 0xf721ecc3c907b1 0xe9437e43dd879a) (w 0x2f621680bc8c93 0x9f2367c3dd0d9d 0x11c4385427d884e 0x18c638786308dfb)) (q (w 0x1b922d9c1f10b65 0x11ac25646e58a4a 0xc61788030895b 0xe5a381c3a70e05) (w 0xc21cbc2f705f6 0x89435f4031853a 0xf1c1f183ba853b 0xf1c36f46bf8312))))) (q (q (q (q (w 0x56436b470b87ae 0xdc409c86a48daf 0xc3435946a583e2 0xb640f381fc8d67) (w 0xcc10184cd003a 0x1c3e1e28452803b 0x1b42392c14b0405 0xe02368c343066e)) (q (w 0x11241cd43c38786 0xcfc04b85ac8737 0x1ca61a2857a8e4f 0x16ae2bb81150b55) (w 0x8ac1e3841d0775 0x14e422486390316 0x15d411e82530ada 0x1b441f3805f09b6))) (q (q (w 0x12c29f418b8e52 0x73c1e38189034a 0x8f4129856d0a72 0x136c2ba86d10316) (w 0x110c2fc418b8e52 0x14e610f829a87cf 0x80c074802300a5 0x73c0ec828d01ee)) (q (w 0x136c2ba8539038a 0xd0c0c585530e4e 0x136e11085ac80a7 0x62c2a98053052a) (w 0x52c27a4053867e 0x80c0fe84cd03ce 0xcfc2d580528a73 0x1c9c147853880a7)))) (q (q (q (w 0x14e029818b0aa6 0x38c27a802301d1 0x80c0fe84cd03ce 0x79426d81fc81c7) (w 0x154c10f81fc851f 0x3a226dc7270316 0x38c01180cd01ea 0x13f41108203003a)) (q (w 0x79c0f484f5064a 0x15dc029828f09b6 0x1c9c19f83370da2 0x69a00ec18b0aa6) (w 0x7541484053809a 0x101c171840081c7 0x62e20c86fc81eb 0x12ea147c2630451))) (q (q (w 0x742bc429184ce 0x112c2b88656803b 0x7940fe42e381ba 0x136e12f82068977) (w 0xeea27ac2e908a5 0xa1409881b9033e 0xe6c22480f70cbe 0x4c31c865b06e6)) (q (w 0xb8c0f8804f0096 0x4c60c2800d000e 0xb8c1cd83430025 0x67e0c2800d000e) (w 0x67c07b86370d4d 0x1a9a098c131001a 0x13c06c800d0caa 0xb8c09885b30452)))))))) (q (q (q (q (q (q (q (w 0x13e0c2800d000e 0xfc2098c1610d49 0x87c312419f8372 0xe6e11c858285c7) (w 0x1bea29cc23d0b95 0x14e629c855d0762 0x170c1cbc3a7072d 0xe6c29c85968a7f)) (q (w 0x160c0c981270256 0x4ae2e5806b05aa 0x93c2ae84910a4d 0xb4c16a82cd0492) (w 0x64e124855d03ca 0x141c19187070b75 0xbe41d3862b008e 0xbe62e185c705ee))) (q (q (w 0x67409581930b2d 0xa9c15d412b8b96 0xbdc17a84ab06f2 0x64c264844e8327) (w 0x11c42e784330742 0xd9c32c86a90256 0xef40cd83d10b82 0x4ae17c85c70b96)) (q (w 0x49c09783ad0c7d 0xb34095818f07be 0x4ae2e3806b05aa 0xb4c03480a301c1) (w 0xc7c19185ba8327 0x64c116828508d6 0x85c11185070182 0x4d42ae81fb0402)))) (q (q (q (w 0x10bc25b84a90ca6 0xef403580690742 0xbec20b800f0882 0x122c329419385ea) (w 0x14fc1d881928337 0x63c0d7812d024e 0xf7436786cb0322 0xb4c03582d50256)) (q (w 0x1154142412b8b8e 0x63e245837a825b 0x39c1004191826a 0x4cc0c740e780d2) (w 0x15740f2823101ce 0x11041b383a10322 0x63e1d0819a81cf 0xef40734191826a))) (q (q (w 0xbec1d8841681cf 0x8d42cb419385ea 0x39c0c9819b8b06 0x4ac16982d50d96) (w 0x64e2e383970b86 0x67617b82f50cf5 0xb5416683df075a 0x64e2a185c70326)) (q (w 0xe9c2e180e70335 0x79426e40e7850e 0x1aa40b6823503f6 0xb4c16a82cd01ce) (w 0x5dc0b886a881cf 0x39c122855c82db 0xb54166837707be 0x18aa073c16d0a86))))) (q (q (q (q (w 0x17041d686a902e6 0x171c0c9812b01ce 0x165c0ea86f481cf 0x171c17a82fb01ce) (w 0x11340ce83de81cf 0x5b61fe82d5059a 0x16bc0b8c0470c55 0x172c0bbc47502e7)) (q (w 0x171c07383fd02da 0x5b6124859681cf 0x12120c9c433089d 0x8a42238285042e) (w 0x79403580690462 0x7940a2849080d7 0x384320806a8337 0x66c17680050032))) (q (q (w 0xb4c03480610342 0x28c34b4005828a 0x90c11c85270b2e 0xb340a280050b06) (w 0xff40e582d305aa 0x5cc23d816c800b 0x39c16983dd0e16 0x157200cc5c707fa)) (q (w 0x1c2c0958019000a 0x171c07382d307ba 0xbec17a86f4800b 0x171c07380050396) (w 0x660ef84da800b 0x69a030c1450d2d 0x14a034c1470042 0x5143494053828e)))) (q (q (q (w 0x140bb83fe80d7 0x19642e382fb05ea 0xbd417d871681cf 0x4ae2e38659000a) (w 0x150a0b6c65902e1 0x11ec2cb812b049a 0x142e3865907fe 0x39c2e582fb05ea)) (q (w 0x191a002c16d0b5e 0x25410140e7829a 0x5b604c82028257 0x50c0aa83090545) (w 0xc1c04e831082e3 0x5de110868682e7 0x60008493026d 0x84a09bc14b02d9))) (q (q (w 0xd04293419b83d6 0x1b7a0cec345066a 0x6be2998343066e 0x8d61b784490d7d) (w 0x145a166c32f0841 0xb4e1a2819d0312 0x147a16ac4a50be1 0xbd62db85330492)) (q (w 0x192c2d182530a79 0x154412985f085ef 0x17ac124859e85f3 0x1b6002806c85f7) (w 0x71218fc0050c71 0x1431841c5800a 0xdde0028650865f 0x9fa1cbc0050cb5)))))) (q (q (q (q (q (w 0x1403c427f800a 0x9ae002826a80f3 0x6fa009c0050025 0x1434541bf800a) (w 0xff600285b08737 0x22008c0050021 0x142514009800a 0x122e00284ac882f)) (q (w 0x1c0a085c0050215 0x1405f4493800a 0x29e00280a6817f 0x13a10ac0050429) (w 0x14338404f800a 0x1600284c68947 0xe52252c3410d5d 0xdc10644ab87d2))) (q (q (w 0xe418d44ad806a 0x2427144c7806a 0xa7a26dc0110026 0xb7426ec0110026) (w 0x140a157c2b1055e 0xac600880090026 0x24008801309c9 0x29e05383108a0f)) (q (w 0xd2a29cc1ef0cd9 0xabc1c1453f866a 0x15760ce81ae8a87 0x14e22b6c3410561) (w 0x10740b383990cee 0xe161e483848a73 0x15d62be823b0a3d 0x146a2bcc2330b1d)))) (q (q (q (w 0x8cc28e401d803a 0x15d62ba8583848e 0x15f22bcc5790b45 0x7d42bc86e30492) (w 0xe7427083948af3 0xe761a98462872b 0x34c03c802702f1 0x35a013c03d0d92)) (q (w 0x10c03644e18226 0x10e02184e08b2f 0x1002270c05f0241 0x17d203dc3ff00f6) (w 0x4c26b45ab882e 0x13422d6c0090022 0x43403645af8022 0x8540bf45b18232))) (q (q (w 0x11141ce421582ce 0x16ce18186b4873b 0x16de10e81670419 0x16be00480130b5d) (w 0x7c15045bb8682 0x21200fc0bb0dda 0x29436d408581b6 0x10f437845c18126)) (q (w 0x171e22084528b87 0x192c2b4824d0a6d 0x5a621581688b97 0xe522e7c1510a05) (w 0x91c28b41b98372 0x17d62ba8554872b 0x1b21e9c3d30d85 0x17e600580db0d62))))) (q (q (q (q (w 0xe322cbc0330b2d 0x10e412d438d82b2 0x10408980cc84b7 0x18c61cf86ba8c57) (w 0x9d403686690bbd 0x18b4275815f0c6a 0x52c2814275843a 0x91c294462d8276)) (q (w 0x138414146358abe 0xab401644e181e2 0x18e622084208c6f 0x191e15583ab0575) (w 0x12922fac2370be9 0x2ec05f44a5866a 0x2cc04480d2817f 0x12b40cd82828c97))) (q (q (w 0xd401b806300ca 0xc1c30a801e806f 0x83200fc63d0176 0x7a032c19b09c2) (w 0x188a00fc0bb008e 0xc8431a419b824a 0x12b6190855e8507 0x11c15583af057d)) (q (w 0x105c01f819a89c3 0xa820cdc0470762 0x2f42db863d004e 0x10ac10e80bb017e) (w 0xdc40dc402782ce 0x874216801e817b 0x2fe1908598803f 0x1bac18841b9803e)))) (q (q (q (w 0x18ac01e832f083e 0x25c10e80d301a2 0xd40cd85d6865f 0x11c32580d30e0a) (w 0xae410e8321012e 0x16de00f8283003e 0x1b410782330b09 0x2dc190855f0086)) (q (w 0x10ac10e8097065e 0x10ac01b80270506 0xde0dc821d0b6e 0x140c11982750b0d) (w 0x87406986150136 0x66c2ef4043808e 0xae402180b3016e 0x166c275821d003e))) (q (q (w 0x140a021c0370ac2 0x10ac0b4821303de 0x1b405e81ec82d3 0x5a405980b70a06) (w 0x13ac10e803d0082 0x177a05ec1670856 0x3520b4c0b70b56 0x124c2ef406580ca)) (q (w 0x1920cdc4eb012e 0x9c05e819b02d2 0x13ac021842b02ce 0x34a013c21d006e) (w 0xc4201bc08b0166 0xd409d8711053e 0x27406981ff0e42 0x87401bc0370087))))))) (q (q (q (q (q (q (w 0x9e023802703c6 0x78c10e8047006d 0x1961868084806f 0xa12042c43108b1) (w 0x2d403240bd81e2 0xcd42b6406583e6 0x226044806482d3 0x76c20f83f30411)) (q (w 0x4fc327419b8826 0x36c38e8010827f 0x125422d41b983e6 0x1b520edc4390032) (w 0x3dc07041ed8132 0x7be02f828481ef 0x3de11580f70461 0x226044804f09bd))) (q (q (w 0x17fc10184cd0b9d 0x2d402380d2841f 0x9d611182138116 0x137a141c617034d) (w 0xcbe312861d026e 0x80a1f9c3a10d11 0x51c1414431828a 0xa141fe4283809a)) (q (w 0x1354142c05f00ba 0x69409c81470d32 0x171c24081cb0346 0xd04169819d079a) (w 0xd1428b8575066a 0xb4e0138247048a 0x14405881ef07f9 0x68c09c814705b2)))) (q (q (q (w 0x171c24081cb034a 0xd0436183cd0312 0x17d41258537066a 0x7be26c83450a32) (w 0x5140f2834507d9 0x274111820303fa 0x7be01382d303de 0xb4e111809d0d89)) (q (w 0x10e11180470085 0x79c2638673053d 0xc4413a80430826 0x18da13ac09d060e) (w 0xf601e8147009a 0x25c027806509e6 0x92417a82f70af2 0xf4276449383de))) (q (q (w 0x18442e58065009e 0x15a41278519012e 0x176201ec1ef0926 0xf425682490642) (w 0x12ec047403d83de 0x18940a584f280cb 0x1960328203099a 0x7bc01e809d0446)) (q (w 0x14414284de807b 0x68c0d28139028e 0xf3422984810396 0x9442ba853d0a46) (w 0xd04357843d0a3e 0x9c01e8345066a 0xbd40448578804f 0x1664183867305ee))))) (q (q (q (q (w 0xf42ab80270642 0xf413a80be804f 0x1c842814027804e 0xf60f286250c3a) (w 0x140a044c36b0709 0x22c0ff40bf8c3a 0x88c01e408b83d2 0x7be3168202807b)) (q (w 0x9d611180950c3a 0xa1612383450a55 0xfb21c2c0270b36 0x166c111809d041e) (w 0xe142b0803d04ea 0x10c432e403d804e 0x83c04a852a841f 0x83e11185e1049e))) (q (q (w 0xf42f082490b35 0x83c2b04275804e 0x9c2cd803d04ea 0xf604d857e804f) (w 0xaac34881710621 0x1c340b684b282e3 0x5b611186250c3a 0x83e21b834908b5)) (q (w 0xe0213ac3c50b5d 0x6240d1434986d6 0x52c2684385879a 0x85c37944318276) (w 0x85c0fe443783c6 0x7a425341fd83c6 0x52c09d801488b7 0xb840d986008927)))) (q (q (q (w 0x113a170c6c705d6 0x85c2bd42eb8986 0x6436b8458892b 0x14aa261c4970996) (w 0x52c25344c78496 0x1a0a26cc1450276 0x52c26a44eb8856 0x15240a2812a8adb)) (q (w 0xec4306412b8a5a 0x16de09d84f28b57 0x6e60dc84490021 0x1b0a2e7c3d50b8d) (w 0x133a1edc3db0796 0xf5438545ff8e02 0x5a619e81688c03 0x1c8214ec1190539))) (q (q (w 0x3942fa460d8446 0x7ae0f586648beb 0xcba29cc4130a71 0x88c095432f8446) (w 0x76e12f81da8257 0x17d210ac2190429 0xea405645f5850e 0x8562158214815b)) (q (w 0x1bcc101809905cd 0x13fc29d8223028a 0x10ae11b824b0bea 0x13522bac5750a31) (w 0x136410146118c4a 0x2400986da8c2b 0xee409783748c57 0xdd60a585b6825f)))))) (q (q (q (q (q (w 0xee6052809309a1 0x16de1a183370371 0x18d604880a109a1 0xa7a31bc09b0029) (w 0x105c092402b8056 0xf404f463d8762 0xf615583af0c7e 0x80a1e1c36b0785)) (q (w 0x24c00a464b8146 0x794342464f814a 0x29404985028ca3 0x195e0f284908cab) (w 0x5a232cc1df0d19 0xd1c0cd465b887a 0x10541b685c08337 0x5341c1809f081e))) (q (q (w 0xba04fc2ab075e 0x81c104815d02b6 0x56e02384bc805f 0x56a0aec2470ad1) (w 0x5720adc2230762 0x112438e415d849e 0xe0e09d8200840f 0x170636c84330b91)) (q (w 0x16e2d484e700b5 0x16a273c1450401 0x44315405b8b72 0x13640fd42dd85ba) (w 0x1b2c1e285e483f7 0x51c01643d987b2 0xf142a6402d8076 0x201dc3dd0d9e)))) (q (q (q (w 0x8e428e400183c2 0x14622d4c24f03c3 0x14da32ec24b048a 0x145a1cac65d072a) (w 0xcdc158465f886e 0xaac36042b18686 0xd22332c3b10292 0xcd41ee43498796)) (q (w 0xc8c29443cb8b8e 0x19b6191854487bb 0x9a338c3230bb1 0x77233bc11b0b62) (w 0x110c37840eb81d6 0x7f605181fc8cf7 0xa8a341c3250a1d 0x34a0a1c1550286))) (q (q (w 0x24c34941558e3e 0x1fc04082068d0b 0x206191859880ff 0x81e1d384230955) (w 0xa3a255c3250a01 0x13da085c10b0306 0xcd42dd428f8cae 0x142619085088b77)) (q (w 0x3f4344c32706b1 0xc1c15b86450c0a 0x1a2e22a85930852 0xcfc27b468d867a) (w 0x1a2c3468513049e 0x1a3602784f88d17 0x113a181c303080d 0xa0a21ac435077e))))) (q (q (q (q (w 0xdf42a54283832a 0x90c28c45498a92 0x4f415046918ad2 0xf41d784e10722) (w 0xab415484dc8723 0x32403e86ee89bb 0x1a2e345850e8193 0xc7a34cc1190535)) (q (w 0x1a9614d82930232 0xc3618680b50635 0xe9e1d3853909d5 0xc540e18353004d) (w 0x401741c38616 0x125c2548379002e 0x63c21784b5096e 0x29a000c3a106ce))) (q (q (w 0x112426d40178666 0x14bc2c583430896 0x17aa017c255047a 0xcfc19e852f04aa) (w 0xc2e1848042814f 0x13ae306813b09c5 0x52c29cc0a50405 0x1836266862509c6)) (q (w 0x191a33ec1e50cf9 0x87c30646a985fe 0xd1411b852e8c1b 0x167c2c582390bd6) (w 0xeac33046b18c1a 0x1aee05a84c08cc3 0x13ac19082130ba9 0xc94287809d03fe)))) (q (q (q (w 0x1a0a109c6b103ca 0x88c10944eb8446 0x9342cf42138d06 0x61c251450f8c1a) (w 0x17a40e582130bba 0x1a1434980a509c6 0x1ac4287854b028a 0xcf427585dc830f)) (q (w 0x1ac40c385eb0976 0x3dc0c684e28427 0x136c10980a50126 0x79419a8341068a) (w 0x1ac40c385eb0882 0x91c1a2852e830f 0xa1c0c3856505f6 0x99404885f88427))) (q (q (w 0x36c33c810b04c6 0x162c017859f09de 0x152c12a852f047a 0xbe0c3856504a6) (w 0xf5c1e3833709b5 0x13c01784e30506 0x94c2c5852f0a96 0x61c2b2823d04aa)) (q (w 0x84c2cf84770bd6 0x36e19a803a805f 0x17aa085c2250d49 0x8ec11e852f068a) (w 0x1a0a132c1870aca 0x754132858b0216 0x13bc109859f005e 0xa6c0ec831e805f))))))))) (q (q (q (q (q (q (q (q (w 0x73418f4213852a 0x17a20e6c29b052a 0x19c2fb402f805e 0xeec0cf83f10452) (w 0x67e16d80f7083a 0x16c2132c30f01ad 0x11c05d86ad0c5e 0xbc05385dc8177)) (q (w 0xc7a017c1870aca 0x894352829503a6 0xcc2d584f0814f 0x109434440338072) (w 0xc842748607062e 0xd400580330a06 0x18c01c800d0006 0x2e0e382968007))) (q (q (w 0xba006c3890571 0xfa4017403386de 0xe61c9802e806b 0x5aa031c399005d) (w 0xe94017416b8712 0x74e1d1802e830f 0xba141c3a9005d 0x108c01742b98852)) (q (w 0x59e0b3802e85f7 0xba187c371005d 0xadc017431787c6 0x5860b0802e856f) (w 0xba1b7c38f005d 0x1914017416582ca 0xe3e35a802e86e3 0xba0bac175005d)))) (q (q (q (w 0x122c01743938d72 0xe8e37f802e8733 0xba1d2c6f9005d 0x18cc01743a98c92) (w 0x4c6098802e87c7 0xba11ac235005d 0x2b40174215842a 0xfa62d9802e815b)) (q (w 0xba1f8c5c3005d 0x130c01744238e2a 0x122e1c485488853 0xba251c67b005d) (w 0xe9c0174207840e 0x4be1c4812e805f 0x11920cfc389033d 0x169a1c4c3eb04de))) (q (q (w 0xd6c0b443a7867a 0xcfc12784d482d3 0x13ca261c0c70b4e 0x130e06384c3074e) (w 0xb6422a8169004d 0xc26184d1050e 0x7600e856e82d3 0x1b2002c0030009)) (q (w 0xc2bf406d8006 0xc7e001831e89b7 0xdda0e2c0030389 0xc1cb43778006) (w 0x9fe001827e872f 0x9aa03cc00300f1 0xc167426b8006 0x6fe00181be859f))))) (q (q (q (q (w 0xb62151c0030545 0xc31142d98006 0xb5e00182d689c7 0xa7a152c0030549) (w 0xc1cd429f8006 0x13a600185708737 0x50220bc003082d 0xc1cc41418006)) (q (w 0x85600182148733 0x1c4a275c0030b61 0xc0b844ef8006 0x13c6001863c82e3) (w 0x18aa01ec0030079 0xc04f450f8006 0x14be00186a4813f 0xaa1c8c0030721))) (q (q (w 0xc26e402b8006 0x50e001814289bb 0x42a2a4c0030ced 0xc109410b8006) (w 0x73600181cc8427 0x29a05dc0030175 0xcd423340038006 0xae421040a78682)) (q (w 0x13c07b454b860e 0x1a9a2b2c00f030a 0x4341cd4571838e 0x9aa0e6c1cd0a5e) (w 0x86c14a829b03b2 0xa4c13484ea83b3 0x10406a426983b2 0x3ec07782968737)))) (q (q (q (w 0x9fc14040c18182 0x1ec07f8397035a 0x61c230845f0802 0xfa41cb40fb806a) (w 0x6b61d8840081ff 0x114a13fc2850bc1 0x177c23b83d50cb6 0x9fe2f0827f0b36)) (q (w 0x14aa044c13d0111 0x17842a3834504a2 0x18b429c427f84fe 0x682140c4cd0a06) (w 0x2fa142c3cd0c52 0x2fe13f85610132 0x158410f82e30501 0xa042b043e984fe))) (q (q (w 0xdb4073452f84fe 0x1584312852e81cf 0x8dc2cd452f84fe 0x12622bfc52b07d2) (w 0x8c407b80830662 0x103c20a830f025e 0x20e07381e7001e 0x151c0dd83d5027d)) (q (w 0x12fc24e84c70516 0xe842f1825d085e 0x110431c854b084a 0x1b4c2bf85870106) (w 0xc1c29782170aee 0x79c1f4859b0a16 0x15842ef80e70bb6 0x4ec24885e104fe)))))) (q (q (q (q (q (w 0x20e13f856103ce 0x161a073c3450bc1 0xfa42cd81e5046e 0x151a097c27f0ac2) (w 0x20c32a84e70496 0xfa42cd827f0ac2 0x164c073852b025e 0x187405f81ee8107)) (q (w 0x9fc2b082230c4a 0xadc18640838106 0x39e08681c4817f 0x7a4281412f84d2) (w 0x89434f41ef83ce 0x9fe1b682a484d3 0x138c183808d0621 0x138409e814f001a))) (q (q (w 0xf61558047007a 0x754334826b005d 0xf2017c1670432 0x86c05d403d8756) (w 0xa0c02382148177 0x151c1298082829f 0x151c12b808282cf 0x4ec10f81fe842b)) (q (w 0x584103430d83ce 0xc341404207861e 0x85429580a3043e 0x7fa0b3c1670ac2) (w 0x166a0f1c1e3042e 0x20c2a38167049a 0x20c127852a82cf 0x6841da82b0842b)))) (q (q (q (w 0x12440f7804d00a6 0x9242b041ef82ce 0x177c0e5808303de 0x20a0f7c21502ce) (w 0x16dc28142158492 0x51410a8560861b 0x6020f7c16703de 0x8f404141818762)) (q (w 0x15840518060842b 0x59c0f7859b042a 0x68c0d98400842b 0x6ce0a483d1075a) (w 0xac60b383c70561 0x71c15880530619 0x177c0b3804f0b36 0x14e0f782150b0e))) (q (q (w 0x20c02982550a55 0x158410f8280842b 0x8560f7859b042a 0x87c320868f0535) (w 0x1cc03882550ac2 0x7c414881a305da 0x1c2b88139030a 0x71c041844d042a)) (q (w 0x14ac0b381ef0b36 0x90c041400780a6 0x1c2c380530a56 0x14e0e385fc800f) (w 0x1c60e481bd00d9 0xd22041c1bf0341 0x136a0a0c07f0282 0xc9427b41678556))))) (q (q (q (q (w 0x9c2558006837b 0x7261928006837f 0x144a0f7c249037d 0x7be01381ef068a) (w 0x9c0f7824709ed 0x6d61a181b4804f 0x6fc0038325004d 0x6fe12f8428804f)) (q (w 0x7be27a83cd0a7d 0x85617782f30715 0x34183833f002d 0xcec15586a90cea) (w 0x72406383ad03ea 0x5c01e8504802f 0xf60ea8268802f 0x171212fc3250a09))) (q (q (w 0x12bc3014017802e 0x5c2df83a1042a 0x17241298540802f 0x171433083cf07a2) (w 0x5c1b385bf06ca 0xae415b8062802f 0xbe01785c480c7 0x5c13b83a30b89)) (q (w 0x160213bc33d004e 0xbc2ca82770466 0x9a4282402f802e 0x17340ed832502b2) (w 0xbc42e2839903aa 0xcf400380170506 0x42a017c02f0ae6 0x17140edc47703aa)))) (q (q (q (w 0x72619e81c88467 0x160411982778a0a 0x9ec20b402f805e 0x3fa119c5c50746) (w 0x8cc2e283a308d6 0xcf40178017004e 0x8dc1a2852481ff 0xbc2ca80ff0b02)) (q (w 0x44004849e805f 0x11d401340ff8026 0x11cc003402788d6 0xa0623a80068467) (w 0x1a158c33d000d 0xcfc00342ed88f6 0xbc6237800685df 0x1a179c33b000d))) (q (q (w 0xd44003430d869e 0xcf61ae80068677 0x1a17fc2ff000d 0xc1400343018602) (w 0xcfe1af8006860b 0x1a08ec11d000d 0xd8400343338666 0xd361a680068693)) (q (w 0x1a088c111000d 0x47c003410f821e 0x46e08d8006823f 0xd5a003c363000d) (w 0xd6c1ac434f86b6 0xd5e1ad848086a3 0x11fa090c35b0241 0xd6c23e435986b6))))))) (q (q (q (q (q (q (w 0x9e23b802686b7 0x152218ec3ad0639 0x11c41c4435d80be 0xf61d8803c86bf) (w 0xaa097c21b025d 0xc1c10183110252 0x2740bb82210c36 0xc94190850500b6)) (q (w 0xb1402c805700aa 0xac4094c2c9058e 0xc4210dc02f0ab6 0xadc183817509ba) (w 0xd8619082b082eb 0xcd40ba83638b72 0x5d62e68277013a 0xb0415f82df0011))) (q (q (w 0xc3c0b0806284ef 0xcd41a882b085bf 0xc1c18d860501fa 0x5d60ba8455056e) (w 0x16e404e83230a09 0x107c185431b82ea 0x8dc17383f08617 0xc4433986e509ba)) (q (w 0x15c02a830b068a 0xb2416382c500b2 0x16541918505066a 0x5d42dc831b0436) (w 0x86e15c836282eb 0x5d610d828302e9 0xbe0ba802f0ab5 0x16e20bac2ff0811)))) (q (q (q (w 0x8dc2c0421b8642 0x27411186e50976 0x1541928505068a 0xb1c162805900ae) (w 0xbc00b855b0592 0x52c04c869685cf 0xb9c09485948133 0xac401780170ab6)) (q (w 0x4a615b8314805f 0xb9e18380170572 0x173421982eb0b81 0x1e41ff8465077a) (w 0xccc07f80ab062e 0xbcc0c382ff000e 0xbae01785c90b8a 0xf9423280790de9))) (q (q (w 0xbfc003833301fe 0x17042e685c505e6 0xd9c10a84b1099e 0xbc17585bf0742) (w 0x19d419980fe85d7 0x171417982ab0756 0x17fc2e042eb85d6 0xbcc07f430b805e)) (q (w 0xeac33a80ff864e 0xc6e2e282eb0556 0xe3a10ac3670429 0x12bc19d8215082e) (w 0x10bc18584b50b9a 0xbac18d85bf05fe 0x137415d42158b8a 0xbfc1a682b70752))))) (q (q (q (q (w 0x3fe07f82ea8617 0x72c2ca824d0a81 0x3fc18b840703aa 0xe7c1d085c505fe) (w 0x16fc01785c9042a 0x93c37240ff8636 0x16402b805505de 0x172416482c7058a)) (q (w 0x1712017c595005e 0xbe07f802f05da 0x3fe0f481e7093d 0xc9402d81730a09) (w 0x16402b80550642 0xbc16482c7058a 0xafc05c859682e7 0xf8c15b8371036e))) (q (q (w 0xba05cc18700c6 0x5cc2ad4215864a 0xc1c05c801702e7 0x15c02a832100b6) (w 0xb2416382c500b2 0x171410a8505005e 0x85619484dc8173 0x3fc11186bb0085)) (q (w 0x58424f4043808e 0x5c15c8063017e 0xab41d880430ab6 0xc84192805b0a0a) (w 0xb1402c805700aa 0x2e401782c9058e 0xab402140558b8a 0x852021c02f04be)))) (q (q (q (w 0x156c00b8033056e 0x10e02a840f0086 0xc9c172807d0a1d 0xcc15b8371030e) (w 0x1054207801705ce 0x5cc20d8311083a 0x86c02a80430b8a 0xbfc15d4017805e)) (q (w 0x32c06481fe805f 0xc0408f80068067 0x15619682cc8087 0x29a02bc12f03b1) (w 0xdfa02cc3ad087a 0xabc20a805908a2 0x5a202cc43d087e 0x1abc00880130012))) (q (q (w 0x18e00b848680b7 0x203ec0170595 0xc1c0944001802e 0x61c18540178572) (w 0xc1c15c82b7062a 0x2e61e18542814f 0x118a064c33106a1 0x5d2065c425061a)) (q (w 0x6c403640ff8762 0x4be18280068253 0x1b20b0c2ff0581 0x4a2088c111023e) (w 0x68c03980f181e2 0x72c3374129834e 0xec40ea80aa82e7 0x6c618f822a82eb)))))) (q (q (q (q (q (w 0x1932017c3b1005d 0xbfc16141d982ca 0xbb437342158762 0x97e17685ee8437) (w 0x121429a824b0aa1 0xbbc29a42af8ca2 0x23e157808e8577 0xabe0b681c90a29)) (q (w 0x169404782bf8be2 0x1594224834a811f 0xc942a882f30666 0x130c11b85910496) (w 0x28c04980a50a6a 0x7e60b6851503f2 0x1454192824b0575 0xb06035855102da))) (q (q (w 0x164415782390be1 0x23c2d281f90582 0xbfc1998174811f 0x17bc28a832503f3) (w 0x14d2047c16d011e 0xbba157c2bf049e 0xa1c15f844d06b2 0x97a157c2af011e)) (q (w 0xabc2d28515064a 0x18fa047c16d011e 0xd0c1a5416d875e 0x9542f8425f866e) (w 0x9c1ab42af889a 0x17ec0f78452857f 0x1340a3808283df 0xb6c0c481b90966)))) (q (q (q (w 0x20e027825f05a2 0x56414e821102f1 0x12340ee863b0152 0x10bc25a84bf092e) (w 0x14d20bcc2250082 0x95417c85910106 0x14e2041c44d047a 0x54626684d502a2)) (q (w 0x5420dcc0270b9d 0x76c2b341518d46 0x87c111850083bb 0x13ec0ee85568423) (w 0x97e0e084ea83bb 0x18d214ec1e50d0d 0xb0627f84f70d1a 0x145a071c22501c5))) (q (q (w 0x14c401382450796 0xb160fa851f0aea 0x47411281d50535 0xc842988027058a) (w 0x5e40208630858b 0x8bc12c831f0c76 0x8941298517038e 0x12d435e8497023a)) (q (w 0xb1429982f502ae 0x84c28e41798642 0x90428b42138a3e 0xa1c17686e70426) (w 0xc84110811d0a62 0xa72109c1790a32 0x84c28f85a90446 0xac429981790a32))))) (q (q (q (q (w 0xc8c27b41798642 0xc84177417982f2 0xa7604686368427 0x17b2162c3070c41) (w 0x14c2163c249068a 0xa8a163c2c7048e 0x43c03642c98612 0x2ec2eb410f8236)) (q (w 0xc9c1a742cb8642 0xb961908478859b 0x87414c87090009 0x18bc27580cc85cf) (w 0x2ce059808d043a 0x992066c11d01ad 0xec4165821d023a 0x9ac19f82e685d7))) (q (q (w 0x3415e811d0602 0xbac165814f0176 0x1409240bb8762 0x87401f870909c6) (w 0x3405982b509d6 0x11c05d814f003e 0x141238598800b 0x2cc01b855e8167)) (q (w 0x9241a285d88167 0x2cc29480050b32 0x7e00f80370abe 0x75c2b340b38642) (w 0x105c2b340bb82fe 0x53e0b1821d02fe 0x53a0b0c04702c1 0x46c0a7c06d0c3e)))) (q (q (q (w 0x2cc10e870501ae 0x187c0bf40b3808e 0x87406a820d00f2 0x26c04684ed02be) (w 0x53a06ac0470166 0x2de02380d5016e 0x234276815f0175 0x11c10e80b30136)) (q (w 0x482059c61f016e 0xec40b040b786ba 0xbb408882988177 0x30c06f84d881ab) (w 0x1944051827b0446 0xb3417740c383fa 0x36409383b708d2 0x794061822d0456))) (q (q (w 0x128c2de40c3888e 0xcdc06183070686 0xd4417740c383ca 0xadc1b8860501fa) (w 0x30c1098545060e 0x182c24540c3866e 0x4cc0b882130a8a 0x1512061c0c30146)) (q (w 0xa9c24582b90426 0x4cc06181710822 0xc9427c40c38146 0x46e19282ee81bf) (w 0xb7a093c36d02d9 0x36c229414f8506 0x30e061865682bf 0x5861ca834505ed)))))))) (q (q (q (q (q (q (q (w 0x58e28b824f0a9d 0x15120b0c1f502c1 0x101421741718642 0xbb407f41d78866) (w 0x836176854c83fb 0x14f210ec2ff000d 0x84c28b420d841a 0x116a109c54f04aa)) (q (w 0xf0403e426b83ce 0x32203ec435089e 0x25c36240c981f2 0x14da07cc225022a) (w 0xd1428b40c38186 0x8e42a742b5846e 0xbbc28b42b5856a 0xb2e03c8006857b))) (q (q (w 0x36c15a85c70a75 0x153406f828081b7 0x122c1d442cd81b6 0xd042de82a70556) (w 0x80418883350266 0x151418382cd013a 0x9c29b832103ca 0x14ec06d854d0502)) (q (w 0x58e0b180db856a 0x58c15a80c30a75 0x30e06d828705ee 0x6b206dc2db0075) (w 0x29418841638c2e 0x107c1358281855a 0x87c26684a684d7 0xad6061853d05c6)))) (q (q (q (w 0x9ac0fdc4cd03f5 0xbb40fc426b843e 0xc2418380c483f3 0x32c0218376818b) (w 0x5941344043861a 0x596061820c8197 0x14f412a826b0a6d 0x3e406f420d8186)) (q (w 0x11dc2a7820d0a2e 0x594061853d0a9a 0x30c135853c81bf 0x9540af854e82cb) (w 0x59429b40df81be 0x153a06fc51701be 0x145c06f8441041a 0x14dc14082b481bf))) (q (q (w 0xc1c06f853b0476 0x46c27c40df8a2e 0x37c061853d01f2 0xe12f800281bf) (w 0x15120b2c2430579 0x1512106c0df06c2 0x84e10680df0426 0x7940bb866d09f1)) (q (w 0x30c29e82130a6e 0x153c0b2853b01be 0x37c0b840c3841a 0x10e40df40c38186) (w 0x49e09e812681bf 0xe8c07d828d0725 0x3ee23582fb0876 0x4f60cc81970ca5))))) (q (q (q (q (w 0x5962b481dd0aa9 0x13342b6853909a9 0xf141e941718c4a 0x65e0e780c282ef) (w 0x6661d080a70acd 0xc940ae82ef0a31 0x131435b817282bb 0x95c061842f096e)) (q (w 0xbb417f82ef0a32 0xc942b381990866 0x5742ab83230abe 0x67c0e941738ad2) (w 0xf6c0c4807f0756 0x95c22480c30282 0xbbc17985190d86 0x158c15583330622))) (q (q (w 0x157c183832502e6 0x1fe22a85690646 0x1fc2aa82ef0d21 0xbcc361407f864a) (w 0x8cc0218443088a 0x5742ab807f0ad6 0xac4191855f064a 0xa9c2054043864a)) (q (w 0x9342ab407f8622 0x47411982988283 0x4940b5415d844a 0x5260a480c2824b) (w 0xa820b5c30f0549 0x5ce00980090022 0x30a059c0b30aa5 0xf44061419983a2)))) (q (q (q (w 0xb0403584fe833f 0x6fe11c824f0186 0x17cc01741cf849a 0x73c27d400d801a) (w 0x92427d402f8492 0xbe0178512839f 0x13fc06181bb027d 0x97411b824b0516)) (q (w 0xdcc210842d09fa 0x746183810503ce 0xee41d381e90401 0x4cc25f849d03a2) (w 0xd042e8837d085e 0xc1c140834509ee 0x9cc28683a10be6 0xbc2dd83c50562))) (q (q (w 0x7420e9c68b0a22 0x14341d0842f0936 0xee42e883c50112 0xc441a082b10b76) (w 0x341a2830709ee 0x144434581d3054e 0x9c387400d805e 0x3427d802f0a22)) (q (w 0x10f42dd400d8b76 0x36017800d0113 0x1442017c18d01ed 0x3428040f788ee) (w 0x74638c85ba831b 0x13341dc84310d2d 0x13da0e9c21f05c6 0x7420eec345047e)))))) (q (q (q (q (q (w 0x2240ee80c301ee 0x120c0a1831081ef 0x59a0a1c221013a 0x30a0b3c41b0ce6) (w 0x2bc29441dd8436 0xc3418c40af89ee 0x13ea106c307084a 0x20c16a42138086)) (q (w 0x7c2b74083889a 0x8ce14f83108437 0xa0c0a7803f09c5 0xae405f82b7008e) (w 0x6860d080c2807f 0x18ea075c0ed01d5 0x42a076c1a90356 0x60c06140038006))) (q (q (w 0x34c05a829e8307 0xa7418880470ce6 0x4a0d4c225060e 0x6a400781f1005e) (w 0xcd41a0844103b6 0x2d4068400f868a 0x3462668492805f 0x520d4c4930405)) (q (w 0x1b120d5c6250c3a 0x97e16385a1022a 0x97c2b380d10c95 0xb1c2d040d1812e) (w 0x88c112825f8ace 0x46c28840d181a2 0x4dc0d540d181a2 0x193c0d4411b8446)))) (q (q (q (w 0x163209bc625099a 0x16840688531046e 0x30c37985668353 0x344298823f0476) (w 0x1a414286188357 0x51400a801b0042 0x17b40f481e700c2 0x90c0d580c30c2e)) (q (w 0x16340688531047e 0x560d4821f050e 0x1634068823b0a61 0x6c00a85668037) (w 0x6e10f8136802b 0x159a010c13f0185 0x344298806984aa 0x6c12785a0826f))) (q (q (w 0x17b400dc0d10a62 0x7242f680690392 0x4da034c0d10a62 0x3c2eb401b8036) (w 0x168400a800305ca 0x17b40348511058e 0x46c2b340038036 0xe03485110006)) (q (w 0x30a007c1450185 0x4e406140158396 0x1a60a380c28037 0x30a068c3d50185) (w 0xf1c061411b87ae 0x4e60d380c2826f 0x30a09fc1a30185 0x71c0614145834a))))) (q (q (q (q (w 0x6160c280c2828f 0xf7a026c04d0185 0x62406141a3832a 0x12602480c28313) (w 0x189a025c04b0185 0x186406141a5832a 0x6a625e80c2834f 0xfb20d5c6a70185)) (q (w 0x16d406141c7832a 0x72e11780c28393 0x30a117c3fd0185 0x1a6c061423f8a46) (w 0x9ae36680c284d3 0x30a139c6010185 0x13c061406180c2 0xa160ca82f6809f))) (q (q (w 0x30a146c1950b95 0x56c0614299870a 0xa7633280c282b7 0x30a150c31d0185) (w 0x10dc06142a58796 0xaf62db80c2856b 0x30a016c02d0185 0x2c06142c189ce)) (q (w 0x8d611a80c28017 0x30a163c7190185 0x14c06141318262 0x6ce0d980c280a7) (w 0x30a038c0710185 0x7b406142cd8aca 0x7360e680c283db 0x30a094c1290185)))) (q (q (q (w 0x6e406142d58b9e 0x7be0f780c28373 0x30a0a8c1510185 0xb84061406b80d6) (w 0x5860ca816085bf 0xb1a061c1d10185 0x2741dc4195887a 0xb1e26184d083a3)) (q (w 0x119a170c0110012 0xb3c16b82d902b6 0xb5e00982e0859f 0x100a092c12502fd) (w 0xabc15d42d986d2 0x7ee10f81fa855f 0x7ec02d801505bd 0x10f421f85fb0832))) (q (q (w 0x8a20fdc0d108a6 0x60c13182bb8656 0xb8635e825309d6 0x103419086b30a51) (w 0x7cc148822b0192 0x98c11482e101c2 0x474275810d0306 0x32612a86bd04a6)) (q (w 0x56401e40e181c6 0x125c12c863b01c7 0x72400e8157096a 0xa1c35e82530192) (w 0xbb200ec0e104aa 0xa5c00e84f7064a 0x32612a8253032e 0x38612a801d0379))))))) (q (q (q (q (q (q (w 0x38408881830575 0x94c09b811b0a4e 0x32612a80c90d7a 0x1842070c01501fd) (w 0x3c111808b03da 0xae40bc8528821b 0x53c05f84e2823b 0xdc20a7c283008e)) (q (w 0x130c1dc41c9860e 0x7b604e8093014a 0x14ca098c06b0262 0xe940ce8263849a) (w 0x61c0f6820102de 0x5be10b851b023a 0x5c40b781e5038d 0x7820b7c51f0a62))) (q (q (w 0x5bc28f85330262 0x107406f8534838f 0x61c160851d01f6 0x5c40ab84b50262) (w 0x71c068851f03da 0x146c08e853102de 0x152a06fc16f0cbe 0x108c29483e1010a)) (q (w 0x14d408e825d02f2 0x85c0c382070a36 0x14c406f830f03ce 0x5c40ab84b50996) (w 0x58428f40858a3e 0xbd40dc858281bf 0x21428c853101f7 0x197428f411d8a3e)))) (q (q (q (w 0x14a2042c085023a 0xac4131411d8642 0x2740de41618a3e 0x5be06f851902c2) (w 0x80a0bcc32502c1 0x5e427b814d0446 0x37e06f851902de 0x37e06f829d0a61)) (q (w 0x147a0b7c19f0a61 0x3ee28c853101f6 0x5e604e800f03c5 0x3ec28f86e903c1) (w 0x13dc08680fa838f 0x64a086c2b1064a 0x14cc0ab84b7098a 0x1bc0004193821a))) (q (q (w 0x9ac28d8259072e 0x64c29a84470ab2 0x13dc0f68123030a 0x4cc28e81c70d26) (w 0x1484269818f0472 0x7d406f852d010a 0x3ec28f810d0a66 0x1a4c01081ec8003)) (q (w 0x8e428e800f002a 0x14c41de80fb0a3e 0x608685330002 0x207dc2230d39) (w 0x3ec0de410d82c2 0xde428c8133054e 0xd9c1d0819106f6 0x55c25b84a9010a))))) (q (q (q (q (w 0x37c2968001021a 0x1ec3828120810b 0xec411182d3008e 0x13dc1228519013a) (w 0x157423583e5064a 0x14cc04283bd0a62 0x428f810d049a 0x11c38280b680f7)) (q (w 0x1ec04e822305a6 0x147c00082450a32 0x93429982b1037a 0x50a000c51f0002) (w 0x1ee155809d0912 0x1464120867d0a39 0x19fa042c00104a6 0x419284f700f6))) (q (q (w 0xaac1d7838680f7 0x1ec0a4807b02de 0x2de10f815080f7 0xe0403a847105b1) (w 0xa841d680250332 0x2da012c1470272 0x1a8429a40758482 0x132c000825904ce)) (q (w 0x9205bc157096a 0x65c0cf81490366 0x1ec042853105da 0x11dc22940258002) (w 0x14cc1e480590002 0x14cc0ce8531004a 0x7540004025804a 0x3540c5827c80b3)))) (q (q (q (w 0x164213826d0432 0x44410e40598002 0x1ee000847106be 0x13dc03d830d07b9) (w 0x1ee00081d502ba 0x2ba042c2250735 0x8240548085041a 0xddc28e811103be)) (q (w 0x1ec12c826704de 0x125c00080590a36 0x5c202cc157096a 0xec4181407b843e) (w 0x11c41bb82c508ba 0x1b2042c00103aa 0xbf433382c3008a 0xd5429383b109ba))) (q (q (w 0x2a404283e706a6 0xc640008471084a 0x11621283070152 0x9b428e86e10a35) (w 0x125c000825904ce 0xe72042c157096a 0xbf40ba40af884a 0x2141f380af0a4e)) (q (w 0x10940008471008a 0x2022c059023a 0x16611e851900ea 0x157203ac07b0001) (w 0x157203dc533087a 0x11dc03d8453078a 0x16403dc0010a66 0x94c03a851880b3)))))) (q (q (q (q (q (w 0x83c03e408580f6 0x14b425b84c50a42 0x11640768063004a 0x134c21984cb04b2) (w 0x14d403d80b701d6 0x125c130851b008a 0xc7c0378157096a 0x9602c851d0002)) (q (w 0x94176811f025d 0x418f80b7068e 0x9603d80590a3a 0x1ec17680c901fd) (w 0x940008085032e 0x2012c0750a32 0x1d428c807b003a 0x62988025037a))) (q (q (w 0x144c2ec86590b1d 0x9616a81fa803b 0x15aa022c2ef0001 0x7ba02cc08f0106) (w 0x9140f7406388da 0x23c2b585a5057e 0x18e02c85f100c6 0x944037c3450001)) (q (w 0x23c2b5806300eb 0xac402cc0590be2 0x1ee15c814e80c7 0x1f615586430721) (w 0x15ac03182af0be1 0x202cc059011e 0xbbc17a4063812e 0x2160a3829a8107)))) (q (q (q (w 0xadc03d81c304ed 0x11c1d883a90572 0x25e183871a811f 0x15a2051c0a30001) (w 0x1a40d040af8282 0xdbc0bf407180e2 0xbfc05d8047080e 0x18a40d040b7830e)) (q (w 0x2064c1a7028e 0xce400040d5866e 0x3ae0a381a081bf 0x11c0a586bb09ad) (w 0x412a856281db 0xc3402c40f981f2 0x19d4179817281f7 0xaac17f83ab0c8e))) (q (q (w 0xbc402c410d8666 0x36192800c823b 0x47e050809109e5 0xaf4279804d00e1) (w 0x6bc0c48001009e 0xa1c2bc8249048e 0xe5c05e4071848a 0x3640f5822901d2)) (q (w 0x624038806700ba 0x13cc02681b5035e 0x13c124811f057a 0x412282870af2) (w 0x91c037404f848e 0x1f2027c04f00cf 0xac42d1407182ce 0x2f615c80be80fb))))) (q (q (q (q (w 0x4a2016c0490059 0x61c0ec404980f2 0x2fe0ea81fc80f3 0x3aa074c1f10599) (w 0x10cc22c40eb801e 0x48616882de823f 0x162091c44700b1 0x110c02c4129884a)) (q (w 0x50e2228058825f 0x1620a4c2fb00b1 0x11c402c414f88d6 0xd601a805882a3) (w 0x1620abc3e500b1 0x99c02c415d87d6 0x59e137805882c3 0x1620b7c27100b1))) (q (q (w 0x9e402c417184f6 0x5fe1f7805882eb 0x1620c5c33b00b1 0x118402c418f88ca) (w 0x64e23180588323 0xd4202cc45f00b1 0x11541ac419988aa 0x67e22a835a833b)) (q (w 0x20d0c45506ad 0x37400040d981b2 0x69e1a1800081bb 0x204ac0950001) (w 0x45400040918122 0x44e0898000822b 0x208bc1170001 0x13400040a18142)))) (q (q (q (w 0x12e0258000809b 0x142000c1090001 0x5740c8405181ca 0x42620b86f481cb) (w 0x16620aec0fd0331 0x37411841af8d2a 0xc0a06ec18501d2 0x45414d4185830e)) (q (w 0x6d60ea81b3844a 0xcd436e817708a5 0xc8428341778682 0x15c19280f6837b) (w 0x30202bc4770562 0x75427281c9007e 0x2400980570642 0x110421e81530022))) (q (q (w 0x11dc1a083350562 0x7240ae801680af 0x114c1e281bd0183 0x11dc19a834100ae) (w 0x61403640578562 0x6440b781c502ce 0x52423b85fb006a 0x5cc01c405780ae)) (q (w 0x52420a8143025e 0x3de16b86ae8073 0xec417f82ed0941 0x5bc0b3806c8287) (w 0x5340d1800e82a7 0x44608881dc82bb 0x1e1fc83f7000d 0x27400380fd019d)))))))))) (q (q (q (q (q (w 0xfd40d4804100da 0x5740bd4007821e 0xba415880070083 0x1e1fd83b307ea) (w 0xac400381b70081 0xfec1d983f505d2 0x33e19980f6800f 0x1c02081b70222)) (q (w 0xecc1fa82e90562 0xba4067400787f6 0x53405c40418766 0xccc004801104fe) (w 0xba400381a307ea 0x8ca003c3b30562 0x4c00880b98546 0x26199809d0012))) (q (q (w 0x87c00382230081 0x162003c143000e 0x63a009c0fb0252 0x474084818b0596) (w 0xbfc08e840705fe 0x47405540418762 0x1041fd83f505fe 0x1e408740418666)) (q (w 0x2ae023822305a6 0xc8c0c682530282 0x93c3578599026e 0x93c2ce40f7814e) (w 0x4340fc80f70742 0x12e4217833305d2 0xef4219844f0992 0x11207bc0450082)))) (q (q (q (w 0x9cc0fc85a30496 0x3ee07b82b10666 0x2ac05386710a25 0x176401f8512814f) (w 0x29e0538321064a 0x40408182d30a25 0xe8405380028157 0x41c02240fd8bce)) (q (w 0x19431281ec8203 0x740cd825a80cb 0x15ec03582c10b1e 0x4b4135401d856a) (w 0x144225805f00ba 0x840d582730236 0x7b405182370b1e 0x56c15a801d014a))) (q (q (w 0x76143813d0512 0x17628980ab0201 0xc0dd801d014d 0x125412e805d0516) (w 0x125c2f380650446 0x12fc24e84b50996 0x3f421784b70952 0x2f411a8584803b)) (q (w 0x664391849880bb 0x2d4058822f025a 0x1741be85d30b12 0x5a2008c011050e) (w 0x189426681ed0e4a 0x17e0f3838280bb 0xc940c6822300b9 0x7600e82b1050e))))) (q (q (q (w 0x171c19a80db00b5 0x10ac037405d8682 0x13c2b14065818e 0x42055c01d014f) (w 0x2340998311054e 0x3a402d81690532 0xa2c06881bb066a 0x92c24e834104be)) (q (w 0x1104113860f097e 0xc4c143806f020a 0x154c12e83070ce6 0x5ac02a401180ce) (w 0x5c05e82b909d2 0x5e18386730182 0xc4c00b801f0021 0x1940558067095a))) (q (q (w 0x46158800d003a 0x4400bc04f0ad1 0xf40cf4011803a 0x82c2c78159039a) (w 0x454054823b04a2 0x11c06680d701a6 0x15ec0fb8087044a 0x125c25f848d000a)) (w 0xec42f096a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,88521357598748),(1,240),(2,12953510041),(3,1085497815277674592),(4,1053954475138687072),(5,1153027620230922284),(6,83571407331393),(7,12148056108),(8,125352849408065),(9,9445858996502446194784),(10,16174686252),(11,138550545711169),(12,1396185707433091110),(13,11074297900),(14,623980116115903776291337707556),(16,8707705475438841454636),(18,1153060609002479660),(19,141304224686133),(21,108312969625746),(22,882786900556947500),(23,7932928701997742456979),(24,4685950429615417294919),(25,55012803315551214738022551),(26,132507191197798),(27,12282405017),(28,9261337509270549151846),(29,139104127500332),(31,14429659238),(32,132507056980064),(33,12080021529),(34,786460),(36,1062954526427062316),(37,79724055724060),(38,77524495597596),(39,532533),(40,918813498284212253),(41,1153027620231094316),(43,139104395731046),(44,9445859000902036996222),(46,9445872482010681827372),(47,12148039828),(48,106115019997228),(49,10268876828),(52,11074052140),(53,102816485113900),(54,11678236816),(55,2072604),(56,1876121),(58,16978976813),(60,1085468677011210342),(61,118207768723558),(62,105561438552128),(63,940942032003133823349471117413),(64,117660629598233),(65,138551350788149),(66,1153027619828269100),(68,139105066483736),(69,828761848245592211),(71,1085485720582430822),(72,10000424988),(74,99516071190556),(75,15369691284),(76,106115020038277),(79,15369412786),(80,10000310300),(81,12147925020),(83,125356405981249),(86,118210654576742),(87,1135012671293653037),(89,98966314598452),(91,77380144614738893912981600),(92,89070375157892),(93,132504439955552),(95,132506990420064),(97,9445872513894169542680),(98,116010691838103),(100,579414275919358411632326803500),(101,8560158541698083004518),(103,1053954475876876384),(104,139104396091436),(106,1794076),(108,102815008776220),(110,9224214307852568068124),(111,16980336668),(112,1153054011596472364),(113,132504104411175),(114,77380476935391134193410174),(115,1085473624947957913),(116,1126019766160744492),(117,869294245294473260),(118,564565644466154753050392338532),(120,105014837387408),(122,9445818464106941358256),(123,132507056971872),(124,8412584591305953222756),(125,16175177824),(127,1153054011597127776),(133,1153027620029726873),(134,16175112288),(135,95668317397088),(137,88520954880028),(138,106113677860892),(139,106113677795356),(142,141303418437728),(143,1720444885033402430),(144,77380144848942019670048812),(145,16845856894),(146,70124486759219518130684007),(147,1876131),(149,8412530533263460368412),(151,16846250110),(152,842272642966233132),(155,132507057872940),(156,1062946280089681964),(159,1062946280492531756),(160,864790092890669101),(162,1062946280492335148),(163,12953460780),(164,16576921702),(167,141304224686206),(168,141303418986622),(169,106115691053182),(170,64684320570941040716038280),(171,132507192090750),(173,132503299104812),(175,140754468945964),(176,106115691405438),(177,9445818464107208638508),(178,6641386348077497352216),(182,15369781412),(183,106115691176062),(184,105015911112830),(185,128657491853511),(186,105015911243902),(187,1153060609002471476),(188,100617461899308),(191,131407411535998),(192,1085468677078548633),(193,102816082649132),(194,9445818464103182770278),(195,16175145062),(196,129205167022124),(198,105563317854232),(200,9445859000902036734078),(201,9445859000900962992254),(202,140754468823084),(203,132504104607788),(206,1157563655585259617),(207,1157563658806485089),(208,1157557058515492961),(210,574473093789347045240344707117),(211,1679388),(214,1153054011731837104),(215,882811090013700160),(216,9224241334399142281360),(217,1153027619291340828),(218,1153054008711258140),(220,1139543209425674284),(223,6678405970550057173016),(226,132504104607902),(229,869299192425816108),(230,9445602263284059414572),(231,810731504199540760),(232,99516675170328),(233,106115020029976),(235,69827377856616),(237,1139543209829425305),(241,100617461989524),(246,99516675170369),(252,16174817376),(264,101716972797976),(265,12080840756),(266,132504305598560),(269,864775246866546742),(282,1085496715362746412),(287,65893984305373307787018284),(306,887310292400414856),(308,1153027620231118892),(314,76473450488741795449733144),(319,125909316288644),(320,14094344325),(321,1908838),(322,138551350435885),(326,138550545227821),(327,6899897525270080618520),(335,108312768168068),(338,140754468429868),(344,2072672),(355,729666712316706881),(356,14161297540),(359,6678451021944930205740),(361,12148015257),(366,9224480051020600803506),(369,12953493667),(374,141303418986592),(377,1679456),(407,105565264224320),(409,1794144),(414,14966595680),(420,17248297056),(432,2072663),(442,1135006622973837436),(446,56631627382820),(454,15237762763203378167878),(468,132506923491430),(492,139104127500388),(505,1612349146651205702),(555,1720444885033402462),(566,141304224292990),(583,135802035544217),(587,3383607),(594,139103925960768),(596,3416421),(597,105563317608512),(599,3383655),(608,828761847507370120),(610,3416445),(613,3383679),(614,12349513875),(616,729666712316706840),(619,1026909785281298532),(623,864780198695960640),(629,106114550341785),(630,810737003167514676),(631,116010826244244),(632,1085468676206084232),(634,140754468946125),(644,117657945514008),(700,138551351525429),(726,1053967671761666148),(727,1053962173263577112),(761,14362542177),(762,102266661511197),(765,16980598910),(772,14094073925),(775,25233776741),(777,101715093749812),(778,828761847171792940),(779,11878793260),(781,106115020038291),(786,12349513891),(817,8560149538896942063752),(821,9297974263098257735804),(824,138552827412505),(825,14094114949),(832,141304223744064),(834,102816485245075),(843,106115020128404),(844,9445602261634255102097),(846,882806694182420633),(853,828750302635262097),(855,1053962173263904832),(865,1053962173263806516),(866,101165808427156),(884,102816485245081),(891,7084364974254185283648),(898,828749752879448200),(914,101167217672325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2463453,get4 s2463453 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2463453 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x13aa00fc3250a25 0x60c115403d8196 0xd40a8819080ab 0x10e027804280b7) (w 0x7a40f38281058d 0x10e20f80c70086 0xca032c1e90cd5 0xa9c032837d0266)) (q (w 0x179c06283110502 0x1c4260809d01de 0x88c023803705a6 0x19604a82028067) (w 0xd40a9803900b5 0x8c02840398292 0x15f2011c145027e 0x14611e8253046a))) (q (q (w 0x1442cc83610b45 0x8b2028c04f0752 0x53c012405b81b2 0x179c00885e5004b) (w 0x48c0ba805480cf 0x48c0b8805a80ab 0x19e127806680b7 0x4ac10080430a19)) (q (w 0x19e00780670146 0x7a426b82230e49 0x28c021850d03ce 0x52c09d84d6810f) (w 0xc8407685d28153 0x88c0ff80450276 0x112043c0870146 0x21e043850d064a)))) (q (q (q (w 0x21a055c3250a19 0x1a5a033c0670496 0x189405484d7014a 0x21e033859d099a) (w 0x21a052c11700d9 0x19e033859d043e 0x21e229833507b1 0x16b2054c1c50d31)) (q (w 0x692058c3350682 0xc1c1d88673008e 0x17940ea83210ba6 0x2c40ca82b1044a) (w 0x2c615880ab00ce 0x179205ec1f101b9 0x1792058c0b108ee 0x17ec04340c1804e))) (q (q (w 0x2c42ce844d0022 0x21e03385630182 0x179c03380f90b39 0x2ae02280ab010e) (w 0x29e0558067014d 0x1b12055c6ab02a5 0x2c608a822500c6 0x29a060c0f701c1)) (q (w 0x179c033856304aa 0x3d401c4067810e 0xe60a88187030a 0x21e091817501c9) (w 0x4a053c1230179 0x33c009c12f02ae 0xbcc00440bd85e6 0x31608e80028013))))) (q (q (q (q (w 0x155c065c2550089 0x16841a48012819b 0x11c004826502aa 0x27401b869d0116) (w 0x2f404040138446 0x14042d0811d006f 0x1f4066800f0026 0xac412985a28027)) (q (w 0x3341978556819b 0xdc2d040138026 0x4e06280130a02 0xde007822300c9) (w 0x15602d805500d9 0x10600a804101fd 0xa02dc0f701fd 0x102032c0c50182))) (q (q (w 0x4c1468003023a 0x5fc24780588083 0x43c1a4833d025e 0x27402380d70012) (w 0x144a004c0410446 0x13fa020c0090196 0xccc07440598472 0x13fc091806b03da)) (q (w 0x144c02084fb0472 0x4c12680130012 0x192004c0090a26 0x19c2009c013049a) (w 0x4c001811d017a 0x7e41588009018e 0xc840d740098006 0x114c06f803a8027)))) (q (q (q (w 0x154156802c8077 0x18c03f841f0592 0x107402a402d814e 0x1060a283bb0096) (w 0x1abc11f813702ae 0xc09181a701aa 0x23c2cc40658c2e 0x155c032857880d7)) (q (w 0x1962d1855704aa 0x13bc0f3867309bd 0x88c04e81ff0116 0x1962808065001e) (w 0x17e02f86f70401 0x19403fc3250011 0x12a4262802c80cb 0x8e42178555096e))) (q (q (w 0xa3c02c402d806e 0x55c0c48040811f 0x48c0d380d50d86 0x10600a82390aaa) (w 0x23e27d800f011d 0xb6027824f0059 0x13c01681bf09f5 0xdc0278040805b)) (q (w 0xc127802d077a 0x93c027808e805b 0x8d4361402d805a 0x8e42aa81a701aa) (w 0xe840018037009e 0x4c402c4041849e 0xb41d08041039e 0x1ba2016c06500ce)))))) (q (q (q (q (q (w 0xdc00b4041801e 0x1042b440178a26 0x5c11b858f009e 0x1fc032802d0a26) (w 0x44c000806c802f 0x12940ab81628003 0x5c340800301a2 0x53c2fd803a805b)) (q (w 0xa942fa403b8006 0xc012814f0076 0x1aa00bc017005a 0xa142ab402d8642) (w 0x24255832f002e 0x10612280ae8077 0x16600b824d0075 0xcc16980790001))) (q (q (w 0x10402c8223008e 0x601d8003002e 0xec000824d003d 0x603780170012) (w 0x492019c04f0425 0x92c000403b8cc6 0x9442ab4041802e 0x60208001002e)) (q (w 0x2d433984f1053d 0x130418387050026 0x11c1908599013a 0x400480410446) (w 0x10400484ab0006 0xec401d82928003 0x89400281d502a2 0x4e0018001008e)))) (q (q (q (w 0x5e0b780a902a5 0x5c14980e70529 0x64c07980a4802f 0x48c0b08087052e) (w 0x1d4109403b82a2 0x94c00f40418026 0x4c00480410426 0x16608b81528083)) (q (w 0x24009832503a5 0xa6a009c0010082 0xe2020c29300b2 0x4c000803503aa) (w 0x70401e40138006 0xd614186c509d6 0x17b201cc1470365 0x17ec0af403d82a2))) (q (q (w 0x166009800108da 0x45411280ab0395 0x18e009800100c6 0x164031801f0011) (w 0x73411d858e80c7 0x18c009803d044a 0x144c02c85690002 0x166004832500b2)) (q (w 0x9600980250005 0x1dc07583b50191 0x5840a9804900e6 0x51c10f80530536) (w 0x401e8049801e 0x960098059004a 0xa01ec1470081 0x201ec03d02a2))))) (q (q (q (q (w 0x45c02a4041844a 0x54401d800b0826 0x8f427f800302c2 0x4c02084fb028e) (w 0x401e80250002 0x95427d400b8026 0x2c00082250077 0x54400b403d804a)) (q (w 0xf401d80010006 0x13b2005c0250016 0x2a00bc08d0136 0x182004c009064a) (w 0x544024400b8146 0x4c00480010006 0x4403785a28003 0x1d400e40098002))) (q (q (w 0x19c1d08001026a 0x4401640098012 0x2400180b10002 0x75411280b68027) (w 0x4c15885a305da 0xc00080110012 0x4e192818c8013 0x1d400f40258002)) (q (w 0x2612980450012 0x159c2b4847702ed 0x2400080110aae 0xb40588140805b) (w 0x2600482130012 0x38c00c402d84a2 0x10bc25a849702ca 0x159c2b480570742)))) (q (q (q (w 0x31c03380110aae 0x154a00cc02d0002 0x442ab8019000a 0xb4109802d0002) (w 0xa002c00904ae 0x4403e800983f2 0xcbc0c640198002 0xb60008011000a)) (q (w 0xdd201dc4770369 0x45419085d9005e 0xec04a82210406 0x9d2017c005005a) (w 0x22427a845301be 0xb4017851308ee 0xac188402f864a 0x94126832e8057))) (q (q (w 0xaa012c02f000a 0x1a5c09d84ef099a 0x1401280a3043e 0x13340e880b8804b) (w 0xb417181d30132 0x1400080110422 0xc0128257064a 0x1400380be804b)) (q (w 0x4008807d004a 0x112002c003004a 0x160028257004a 0x2b403d80290069) (w 0xfc2af40078c26 0x4640788022804b 0x48401c8269010a 0x894068847703b6))))))) (q (q (q (q (q (w 0x16c00c4023832e 0xc1768005002a 0x137c07d80208053 0x114121857d0d0a) (w 0x20c2ab800f0502 0xc1c00280150562 0xae12780448043 0xac04040218042)) (q (w 0xa4001818d0042 0x155a010c0190002 0x140ad82b10106 0x12d41c6817c8057) (w 0xe841be842f0266 0xccc361402d86ce 0xaa411c8555046a 0xa9c015815b005a))) (q (q (w 0x6401480bb0566 0x1400a83b100ce 0x840018047042a 0x14419981728033) (w 0xa9c154802d0032 0x11c05d82150566 0x5401480210762 0x66001800500ce)) (q (w 0x1852010c44901d1 0xa604e82210c36 0x16ba003c0070abd 0x1342015c1a701aa) (w 0x6c2016c0a10122 0x1a402584d103e6 0x624010813f028a 0x51c16d81370892)))) (q (q (q (w 0x8f428884ff0056 0x2c4289800b09f6 0x62005c06f000a 0x2e0058021864a) (w 0xae00080110b45 0x1401b83210049 0x13c03540258032 0x63401280190642)) (q (w 0x1684000800b0042 0x840c68025009e 0x4e2012c00b0002 0x28c007805f009a) (w 0xef400285570c2e 0xf840d6402f8016 0x12d412e84cb023e 0xdc00a860f0aa6))) (q (q (w 0x640ce8005005e 0x19c00183bd004a 0x2c010818d0056 0xc422b40158002) (w 0x140b183e107e6 0xefc1de80010032 0x132c02780670782 0x5421784b5095e)) (q (w 0x400c819d0006 0xac03380250742 0x75c01540158016 0x941d080010016) (w 0x56037801500ce 0x4a012c1790165 0x81400083210436 0x13c00a800b0032))))) (q (q (q (q (w 0x3c05181e28057 0x3400580050aae 0x2e0008019002a 0x1400582050049) (w 0x13ea005c02b002a 0x64009802103a6 0x954289400d8002 0x1442009c00b0042)) (q (w 0x8404480c3004e 0x3600680050026 0x4e0dc81a100b9 0x6c1be80170c11) (w 0x89400381810266 0x65c2af830700ce 0xc8400280290ace 0xb3a003c00d0032))) (q (q (w 0x22c0ff81e70ce6 0x2740028223001e 0xc842cc83070aae 0x1e0068019000e) (w 0x2c01f82550bb1 0x67a007c0190642 0x163c099810b0302 0x51c112823b003a)) (q (w 0x1400783a104aa 0x6400080670016 0x5611d800a801f 0x1400780230005) (w 0x2a006c007001a 0x4c000400f84aa 0x15f2002c019000a 0x3c2d18005002a)))) (q (q (q (w 0x2a002c007001a 0x140008011049e 0x2002c0710003 0xaac0004007875e) (w 0x360a680008017 0x2007c3cf0001 0xdfc000401186d6 0x5604f80008027)) (q (w 0x200bc16d0001 0x25c0004019824e 0x7608680008037 0xa000c27f0001) (w 0xb400d4021803a 0x6600c83250be6 0x105420e801105b9 0x1400c4011881e))) (q (q (w 0x95410940098012 0x3400b40098012 0xa0400d80930002 0x7c0048001860e) (w 0x2601080050be6 0xd0400983350021 0x240038003001e 0x7425580038016)) (q (w 0xcc001c0030b42 0xc940008508800f 0x540034001800e 0x1442001c0030086) (w 0x140008003003a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h100 h106 h110 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463453 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1339 u94 94) u122 122),Z2907,(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z421 65),Z1600,(R Z3315 u124 124),(R u65 Z421 65)⟩,⟨Z758,(R u100 Z2055 100),Z3945,Z758⟩,⟨(R u84 Z1022 84),(R Z2589 u122 122),Z4054,(R u84 Z1022 84)⟩⟩,⟨⟨(R u65 Z66 65),Z1432,(R (R u121 Z2945 121) u122 122),(R u65 Z66 65)⟩,⟨(R u106 Z484 106),(R u101 (R u65 Z1698 65) 101),Z3663,(R u106 Z484 106)⟩,⟨Z808,(R u60 (R u44 Z2229 44) 60),Z3966,Z808⟩,⟨(R Z1123 u94 94),(R u60 Z2649 60),(R Z4075 u56 56),(R Z1123 u94 94)⟩⟩,⟨⟨(R u84 Z184 84),(R u30 Z1509 30),(R u121 Z3138 121),(R u84 Z184 84)⟩,⟨Z540,(R (R u100 Z1869 100) u108 108),Z3868,Z540⟩,⟨Z897,(R u110 (R u106 Z2372 106) 110),Z4006,Z897⟩,⟨(R u84 Z1213 84),Z2770,Z4121,(R u84 Z1213 84)⟩⟩,⟨⟨(R u71 Z322 71),Z1580,Z3259,(R u71 Z322 71)⟩,⟨(R Z647 u69 69),(R u110 (R u101 Z1933 101) 110),Z3914,(R Z647 u69 69)⟩,⟨(R u84 Z947 84),(R u110 Z2477 110),Z4027,(R u84 Z947 84)⟩,⟨(R u57 Z1251 57),Z2806,Z4151,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1364 u28 28) u59 59),Z2911,(R u65 Z23 65)⟩,⟨Z467,(R u30 Z1608 30),Z3331,Z467⟩,⟨Z785,(R u121 (R u106 Z2100 106) 121),Z3952,Z785⟩,⟨Z1058,Z2594,Z4059,Z1058⟩⟩,⟨⟨(R u65 Z70 65),(R Z1494 u94 94),(R u121 Z3039 121),(R u65 Z70 65)⟩,⟨Z493,(R u106 (R u100 Z1749 100) 106),Z3776,Z493⟩,⟨(R u65 Z845 65),(R u110 (R u101 Z2307 101) 110),Z3972,(R u65 Z845 65)⟩,⟨(R u7 Z1148 7),(R u100 (R u84 Z2683 84) 100),Z4087,(R u7 Z1148 7)⟩⟩,⟨⟨Z285,(R u30 Z1513 30),(R u121 Z3149 121),Z285⟩,⟨Z573,(R u37 Z1880 37),Z3876,Z573⟩,⟨(R u84 Z903 84),Z2385,Z4011,(R u84 Z903 84)⟩,⟨(R u84 Z1220 84),Z2784,Z4128,(R u84 Z1220 84)⟩⟩,⟨⟨(R u71 Z331 71),Z1584,Z3263,(R u71 Z331 71)⟩,⟨(R Z699 u94 94),(R u110 (R u101 Z1939 101) 110),Z3924,(R Z699 u94 94)⟩,⟨Z958,(R u121 Z2516 121),Z4032,Z958⟩,⟨(R u121 Z1271 121),Z2837,(R Z4158 u56 56),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1390,(R u121 Z2937 121),(R u65 Z32 65)⟩,⟨(R u106 Z473 106),(R Z1653 u94 94),Z3390,(R u106 Z473 106)⟩,⟨Z794,(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3956 u56 56),Z794⟩,⟨(R Z1073 u69 69),Z2640,Z4064,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1498 u94 94),Z3105,(R u7 (R u1 Z101 1) 7)⟩,⟨Z520,(R u106 Z1758 106),Z3787,Z520⟩,⟨Z859,(R u101 Z2317 101),(R Z3976 u56 56),Z859⟩,⟨(R u71 Z1169 71),(R u100 (R u84 Z2692 84) 100),Z4094,(R u71 Z1169 71)⟩⟩,⟨⟨(R Z295 u69 69),(R u30 Z1517 30),(R u110 Z3192 110),(R Z295 u69 69)⟩,⟨(R Z595 u108 108),(R u101 Z1892 101),Z3896,(R Z595 u108 108)⟩,⟨Z907,Z2418,Z4016,Z907⟩,⟨Z1224,Z2792,Z4140,Z1224⟩⟩,⟨⟨(R u71 Z361 71),Z1589,Z3299,(R u71 Z361 71)⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),(R Z3932 u56 56),(R u71 Z739 71)⟩,⟨(R u84 Z1001 84),(R u121 Z2529 121),Z4037,(R u84 Z1001 84)⟩,⟨(R u121 Z1279 121),Z2857,Z4167,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u84 Z1425 84),(R u121 Z2941 121),(R u65 Z62 65)⟩,⟨Z480,Z1657,Z3575,Z480⟩,⟨Z801,(R Z2219 u108 108),Z3962,Z801⟩,⟨(R u30 Z1091 30),Z2644,Z4071,(R u30 Z1091 30)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u30 Z1504 30),(R u57 Z3118 57),(R u71 (R u65 Z127 65) 71)⟩,⟨Z526,Z1817,Z3860,Z526⟩,⟨(R u84 Z891 84),(R u110 Z2365 110),Z4000,(R u84 Z891 84)⟩,⟨(R u71 Z1175 71),(R u101 Z2745 101),Z4116,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z316 7),Z1553,(R (R Z3233 u59 59) u64 64),(R u7 Z316 7)⟩,⟨Z628,(R u101 Z1899 101),Z3904,Z628⟩,⟨Z917,Z2432,Z4021,Z917⟩,⟨Z1228,Z2796,Z4145,Z1228⟩⟩,⟨⟨(R u71 Z368 71),Z1594,Z3306,(R u71 Z368 71)⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1999 71) 101),Z3941,(R u71 Z746 71)⟩,⟨(R u84 Z1017 84),(R Z2562 u58 58),(R Z4046 u56 56),(R u84 Z1017 84)⟩,⟨Z1317,Z2888,Z1317,Z1317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1340 u94 94) u122 122),Z2908,(R u65 Z19 65)⟩,⟨(R u65 Z424 65),Z1603,Z3319,(R u65 Z424 65)⟩,⟨Z770,(R u100 Z2056 100),Z3947,Z770⟩,⟨Z1051,(R Z2591 u122 122),Z4055,Z1051⟩⟩,⟨⟨(R u65 Z67 65),(R u84 Z1434 84),(R u121 Z3036 121),(R u65 Z67 65)⟩,⟨(R u106 Z485 106),(R u101 (R u65 Z1703 65) 101),Z3665,(R u106 Z485 106)⟩,⟨Z811,(R u60 (R u44 Z2233 44) 60),Z3967,Z811⟩,⟨(R Z1124 u94 94),(R u100 Z2676 100),Z4077,(R Z1124 u94 94)⟩⟩,⟨⟨(R u100 Z185 100),(R u30 Z1510 30),(R u121 Z3142 121),(R u100 Z185 100)⟩,⟨Z544,(R (R u100 Z1870 100) u108 108),Z3873,Z544⟩,⟨Z899,(R u110 (R u106 Z2373 106) 110),Z4007,Z899⟩,⟨(R u84 Z1215 84),Z2780,Z4123,(R u84 Z1215 84)⟩⟩,⟨⟨(R u71 Z327 71),Z1581,Z3260,(R u71 Z327 71)⟩,⟨(R Z651 u69 69),(R u101 Z1934 101),Z3919,(R Z651 u69 69)⟩,⟨(R u84 Z948 84),(R Z2486 u108 108),Z4028,(R u84 Z948 84)⟩,⟨(R u121 Z1265 121),Z2833,Z4152,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1365 u28 28) u59 59),(R u57 Z2923 57),(R u65 Z25 65)⟩,⟨Z469,(R (R Z1631 u28 28) u64 64),Z3335,Z469⟩,⟨Z787,(R u121 Z2102 121),Z3953,Z787⟩,⟨Z1064,(R Z2615 u59 59),Z4060,Z1064⟩⟩,⟨⟨(R u65 Z71 65),(R Z1495 u94 94),(R u121 Z3040 121),(R u65 Z71 65)⟩,⟨Z496,(R u106 (R u100 Z1752 100) 106),Z3778,Z496⟩,⟨(R u65 Z849 65),(R u110 (R u101 Z2311 101) 110),Z3973,(R u65 Z849 65)⟩,⟨(R u7 Z1149 7),(R u100 Z2685 100),Z4088,(R u7 Z1149 7)⟩⟩,⟨⟨Z287,(R u30 Z1514 30),(R u121 Z3150 121),Z287⟩,⟨Z578,(R u37 (R Z1888 u5 5) 37),Z3880,Z578⟩,⟨(R u84 Z904 84),Z2388,Z4012,(R u84 Z904 84)⟩,⟨(R u84 Z1221 84),Z2786,Z4129,(R u84 Z1221 84)⟩⟩,⟨⟨(R u71 Z332 71),Z1585,Z3292,(R u71 Z332 71)⟩,⟨(R u7 Z723 7),(R u110 (R u101 Z1940 101) 110),Z3926,(R u7 Z723 7)⟩,⟨Z969,(R u121 Z2519 121),Z4033,Z969⟩,⟨(R u121 Z1274 121),Z2841,Z4160,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1391,(R u121 Z2938 121),(R u65 Z33 65)⟩,⟨(R u106 Z476 106),(R Z1654 u94 94),Z3495,(R u106 Z476 106)⟩,⟨Z795,Z2170,Z3958,Z795⟩,⟨(R Z1075 u69 69),Z2641,Z4066,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u30 Z1501 30),(R u57 Z3106 57),(R u71 (R u65 Z115 65) 71)⟩,⟨Z522,Z1765,Z3854,Z522⟩,⟨Z864,(R u110 (R u106 Z2356 106) 110),Z3978,Z864⟩,⟨(R u71 Z1171 71),(R u101 Z2729 101),(R Z4096 u56 56),(R u71 Z1171 71)⟩⟩,⟨⟨(R Z296 u69 69),(R u30 Z1518 30),(R (R Z3206 u94 94) u122 122),(R Z296 u69 69)⟩,⟨(R Z596 u108 108),(R u101 Z1895 101),Z3897,(R Z596 u108 108)⟩,⟨Z909,Z2420,Z4017,Z909⟩,⟨(R u84 Z1225 84),Z2793,Z4141,(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z362 71),Z1590,Z3300,(R u71 Z362 71)⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1974 7) 37),Z3936,(R u71 Z740 71)⟩,⟨(R u84 Z1002 84),(R u121 Z2532 121),Z4039,(R u84 Z1002 84)⟩,⟨(R u121 Z1280 121),Z2858,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1426,(R u121 Z2942 121),(R u65 Z63 65)⟩,⟨(R u106 Z481 106),(R Z1658 u94 94),Z3616,(R u106 Z481 106)⟩,⟨Z802,(R Z2220 u108 108),Z3963,Z802⟩,⟨Z1106,Z2645,Z4072,Z1106⟩⟩,⟨⟨(R u84 Z179 84),(R u30 Z1506 30),(R u121 Z3132 121),(R u84 Z179 84)⟩,⟨Z529,(R (R u100 Z1865 100) u108 108),Z3861,Z529⟩,⟨(R u84 Z892 84),(R u110 (R u106 Z2366 106) 110),Z4001,(R u84 Z892 84)⟩,⟨Z1182,Z2748,Z4117,Z1182⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1557,(R (R Z3234 u59 59) u64 64),(R u7 (R Z317 u5 5) 7)⟩,⟨Z631,(R u101 Z1901 101),Z3906,Z631⟩,⟨Z932,Z2435,Z4023,Z932⟩,⟨Z1235,Z2798,Z4147,Z1235⟩⟩,⟨⟨(R u71 Z370 71),Z1595,Z3310,(R u71 Z370 71)⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z2000 71) 101),Z3942,(R u71 Z748 71)⟩,⟨(R u84 Z1018 84),(R Z2563 u58 58),Z4048,(R u84 Z1018 84)⟩,⟨(R (R Z1336 u94 94) u122 122),Z2889,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,Z2909,(R u65 Z21 65)⟩,⟨Z436,Z1604,Z3325,Z436⟩,⟨Z774,Z2057,Z3949,Z774⟩,⟨Z1054,(R Z2592 u122 122),Z4057,Z1054⟩⟩,⟨⟨(R u65 Z68 65),(R u84 Z1437 84),(R u121 Z3037 121),(R u65 Z68 65)⟩,⟨(R u106 Z486 106),(R u101 (R u65 Z1704 65) 101),Z3670,(R u106 Z486 106)⟩,⟨(R u65 Z840 65),(R u60 (R u44 Z2242 44) 60),Z3969,(R u65 Z840 65)⟩,⟨(R Z1126 u94 94),(R u100 Z2679 100),Z4078,(R Z1126 u94 94)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u30 Z1511 30),(R u121 Z3143 121),(R u100 (R u84 Z186 84) 100)⟩,⟨Z545,(R u37 Z1873 37),Z3874,Z545⟩,⟨(R u84 Z901 84),(R u110 (R u106 Z2374 106) 110),Z4009,(R u84 Z901 84)⟩,⟨Z1217,Z2781,(R Z4124 u56 56),Z1217⟩⟩,⟨⟨(R u71 Z328 71),Z1582,Z3261,(R u71 Z328 71)⟩,⟨Z652,(R u110 (R u101 Z1936 101) 110),Z3920,Z652⟩,⟨(R u84 Z950 84),Z2488,Z4029,(R u84 Z950 84)⟩,⟨(R u121 Z1268 121),Z2834,(R Z4154 u56 56),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1388,(R u121 Z2935 121),(R u65 Z26 65)⟩,⟨(R u106 Z470 106),Z1637,Z3339,(R u106 Z470 106)⟩,⟨Z790,(R u121 Z2106 121),Z3954,Z790⟩,⟨Z1067,(R Z2618 u59 59),(R Z4061 u56 56),Z1067⟩⟩,⟨⟨Z87,(R Z1496 u94 94),(R u121 Z3041 121),Z87⟩,⟨Z499,(R u106 (R u100 Z1753 100) 106),Z3780,Z499⟩,⟨(R u65 Z854 65),(R u101 Z2313 101),Z3974,(R u65 Z854 65)⟩,⟨(R u71 Z1163 71),(R u84 Z2686 84),Z4090,(R u71 Z1163 71)⟩⟩,⟨⟨Z290,(R u30 Z1515 30),Z3158,Z290⟩,⟨Z593,(R u101 Z1889 101),Z3881,Z593⟩,⟨(R u84 Z905 84),Z2409,(R Z4013 u56 56),(R u84 Z905 84)⟩,⟨Z1222,Z2788,Z4130,Z1222⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1586,Z3294,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z725 7),(R u101 Z1941 101),Z3928,(R u7 Z725 7)⟩,⟨(R u84 Z997 84),(R u121 Z2523 121),Z4034,(R u84 Z997 84)⟩,⟨(R u121 Z1276 121),Z2843,(R Z4163 u56 56),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1392,(R u121 Z2939 121),(R (R u65 Z34 65) u69 69)⟩,⟨Z478,(R Z1655 u94 94),Z3570,Z478⟩,⟨Z796,(R Z2217 u108 108),Z3959,Z796⟩,⟨Z1076,Z2642,Z4068,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u30 Z1502 30),(R u57 Z3110 57),(R u71 (R u65 Z125 65) 71)⟩,⟨Z523,(R Z1787 u36 36),Z3858,Z523⟩,⟨Z882,(R u110 (R u106 Z2361 106) 110),Z3979,Z882⟩,⟨(R u71 Z1172 71),(R u101 Z2736 101),Z4100,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z306 7),(R u30 Z1519 30),Z3211,(R u7 Z306 7)⟩,⟨(R Z597 u108 108),(R u101 Z1896 101),Z3898,(R Z597 u108 108)⟩,⟨Z910,Z2427,Z4018,Z910⟩,⟨(R u84 Z1226 84),Z2794,Z4142,(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 Z364 71),Z1591,Z3304,(R u71 Z364 71)⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1988 71) 101),Z3938,(R u71 Z742 71)⟩,⟨(R u84 Z1004 84),Z2537,Z4040,(R u84 Z1004 84)⟩,⟨Z1288,Z2886,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u84 Z1428 84),(R u121 Z2943 121),(R u65 Z64 65)⟩,⟨(R u106 Z482 106),(R u37 (R u1 Z1672 1) 37),Z3619,(R u106 Z482 106)⟩,⟨Z803,(R Z2221 u108 108),Z3964,Z803⟩,⟨Z1109,Z2646,Z4073,Z1109⟩⟩,⟨⟨(R u84 Z181 84),(R u30 Z1507 30),(R u121 Z3136 121),(R u84 Z181 84)⟩,⟨Z535,(R (R u100 Z1866 100) u108 108),Z3862,Z535⟩,⟨(R u84 Z894 84),(R u110 (R u106 Z2367 106) 110),Z4002,(R u84 Z894 84)⟩,⟨(R u84 Z1209 84),Z2753,Z4119,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1560,Z3257,(R u71 Z320 71)⟩,⟨Z635,(R u101 (R Z1904 u69 69) 101),Z3908,Z635⟩,⟨Z935,(R u110 Z2465 110),Z4024,Z935⟩,⟨(R u57 Z1239 57),Z2799,Z4148,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z415 65),Z1597,(R Z3311 u124 124),(R u65 Z415 65)⟩,⟨(R u71 Z749 71),(R u100 Z2049 100),Z3943,(R u71 Z749 71)⟩,⟨(R u84 Z1019 84),(R Z2565 u58 58),Z4050,(R u84 Z1019 84)⟩,⟨(R (R Z1337 u94 94) u122 122),Z2896,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1363 u28 28) u59 59),Z2910,(R u65 Z22 65)⟩,⟨Z440,Z1606,Z3328,Z440⟩,⟨Z777,(R u121 (R u106 Z2093 106) 121),Z3950,Z777⟩,⟨Z1056,(R Z2593 u122 122),Z4058,Z1056⟩⟩,⟨⟨(R u65 Z69 65),Z1447,(R u121 Z3038 121),(R u65 Z69 65)⟩,⟨Z487,Z1712,Z3756,Z487⟩,⟨(R u65 Z843 65),(R u110 (R u101 Z2304 101) 110),Z3970,(R u65 Z843 65)⟩,⟨(R Z1128 u94 94),(R u84 Z2680 84),Z4083,(R Z1128 u94 94)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u30 Z1512 30),(R u121 Z3144 121),(R u100 (R u84 Z187 84) 100)⟩,⟨Z546,(R u37 Z1879 37),Z3875,Z546⟩,⟨(R u84 Z902 84),Z2382,Z4010,(R u84 Z902 84)⟩,⟨(R u84 Z1219 84),Z2783,(R Z4125 u56 56),(R u84 Z1219 84)⟩⟩,⟨⟨(R u71 Z330 71),Z1583,Z3262,(R u71 Z330 71)⟩,⟨(R u110 Z685 110),(R u101 Z1938 101),Z3923,(R u110 Z685 110)⟩,⟨(R u84 Z952 84),(R u57 Z2490 57),(R Z4030 u56 56),(R u84 Z952 84)⟩,⟨(R u121 Z1270 121),Z2836,Z4156,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1389,(R u121 Z2936 121),(R u65 Z31 65)⟩,⟨Z472,Z1651,Z3384,Z472⟩,⟨Z791,(R u110 (R u106 Z2161 106) 110),Z3955,Z791⟩,⟨(R Z1072 u69 69),Z2639,Z4063,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1497 u94 94),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),(R u7 (R u1 Z99 1) 7)⟩,⟨Z503,(R u106 Z1755 106),Z3784,Z503⟩,⟨(R u65 Z856 65),(R u101 Z2316 101),Z3975,(R u65 Z856 65)⟩,⟨(R u71 Z1167 71),(R u100 (R u84 Z2689 84) 100),Z4092,(R u71 Z1167 71)⟩⟩,⟨⟨Z293,(R u30 Z1516 30),(R (R (R Z3179 u46 46) u58 58) u64 64),Z293⟩,⟨(R Z594 u108 108),(R u101 Z1890 101),Z3883,(R Z594 u108 108)⟩,⟨(R u84 Z906 84),Z2414,Z4015,(R u84 Z906 84)⟩,⟨Z1223,Z2790,Z4131,Z1223⟩⟩,⟨⟨Z334,Z1588,Z3298,Z334⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1971 7) 37),Z3930,(R u71 Z736 71)⟩,⟨(R u84 Z998 84),(R u121 Z2525 121),Z4035,(R u84 Z998 84)⟩,⟨(R u121 Z1277 121),Z2847,(R Z4164 u56 56),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u84 Z1422 84),(R u121 Z2940 121),(R u1 Z45 1)⟩,⟨(R u106 Z479 106),(R Z1656 u94 94),Z3572,(R u106 Z479 106)⟩,⟨Z798,(R Z2218 u108 108),Z3961,Z798⟩,⟨(R u30 Z1087 30),Z2643,Z4069,(R u30 Z1087 30)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u30 Z1503 30),(R u57 Z3117 57),(R u71 (R u65 Z126 65) 71)⟩,⟨Z525,(R u100 Z1799 100),Z3859,Z525⟩,⟨(R Z885 u20 20),(R u110 (R u106 Z2362 106) 110),Z3999,(R Z885 u20 20)⟩,⟨(R u71 Z1174 71),(R u101 Z2742 101),Z4102,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z315 7),(R u30 Z1520 30),(R (R Z3232 u59 59) u64 64),(R u7 Z315 7)⟩,⟨(R Z598 u108 108),(R u101 Z1898 101),Z3902,(R Z598 u108 108)⟩,⟨Z915,Z2430,Z4019,Z915⟩,⟨(R u84 Z1227 84),Z2795,(R Z4143 u56 56),(R u84 Z1227 84)⟩⟩,⟨⟨(R u71 Z365 71),Z1592,Z3305,(R u71 Z365 71)⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1997 71) 101),Z3939,(R u71 Z745 71)⟩,⟨(R u84 Z1005 84),Z2541,Z4043,(R u84 Z1005 84)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2887,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u84 Z1431 84),(R u121 Z2944 121),(R u65 Z65 65)⟩,⟨Z483,(R u101 (R u65 Z1692 65) 101),Z3645,Z483⟩,⟨Z804,Z2222,Z3965,Z804⟩,⟨Z1121,Z2647,Z4074,Z1121⟩⟩,⟨⟨(R u100 Z182 100),(R u30 Z1508 30),(R u121 Z3137 121),(R u100 Z182 100)⟩,⟨Z538,(R (R u100 Z1868 100) u108 108),Z3864,Z538⟩,⟨Z895,(R u110 (R u106 Z2368 106) 110),Z4004,Z895⟩,⟨Z1210,Z2758,Z4120,Z1210⟩⟩,⟨⟨(R u71 Z321 71),Z1566,Z3258,(R u71 Z321 71)⟩,⟨Z637,(R u101 Z1932 101),Z3910,Z637⟩,⟨(R u84 Z945 84),(R u110 Z2475 110),Z4026,(R u84 Z945 84)⟩,⟨(R u57 Z1248 57),Z2804,(R Z4149 u56 56),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z418 65),Z1598,(R Z3313 u124 124),(R u65 Z418 65)⟩,⟨(R u71 Z751 71),(R u100 Z2054 100),Z3944,(R u71 Z751 71)⟩,⟨(R u84 Z1021 84),(R Z2588 u122 122),Z4052,(R u84 Z1021 84)⟩,⟨(R Z1338 u122 122),Z2906,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
