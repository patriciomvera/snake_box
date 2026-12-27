import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2425680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362402902) (lf 57349) (lf 57349)) (lf 2751766533) (lf 1925315) (lf 139104127590573)) (node (node (lf 95117487743109) (lf 11543273516) (lf 95117487743109) (lf 95117487743109)) (lf 10994736881380318601250) (lf 121510330671253) (lf 16577650871)) (node (node (lf 954846693886673028) (lf 138551887888456) (lf 954846693886673028) (lf 954846693886673028)) (lf 12282388643) (lf 51133398294557) (lf 3326223)) (node (lf 51131384569883) (lf 581699) (lf 1876069) (lf 3391829))) (node (node (node (lf 872488965) (lf 102264782405656) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 8707854109071898083468) (lf 1144045712696983758)) (node (node (lf 1433759) (lf 12214460470) (lf 1433759) (lf 1433759)) (lf 130303739125925) (lf 9076798002144061571222) (lf 139104597410012)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579116744491030) (lf 123709890928797) (lf 3178785)) (node (lf 6375858207) (lf 125908377215173) (lf 1892455) (lf 3539301))) (node (node (node (lf 73735) (lf 100066027552796) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 1008921229322190992) (lf 811059)) (node (node (lf 7674638256168252833928) (lf 117660227125306) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702699) (lf 5973385289) (lf 8523751521)) (node (node (lf 88520954929301) (lf 126459138850916) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 140202833862871) (lf 3391797)) (node (lf 10805829785) (lf 8486466157489704943750) (lf 128108541542568) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 100066832859176) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289447) (lf 51132995625029) (lf 16443547861)) (node (node (lf 46731190542357) (lf 15302418532) (lf 46731190542357) (lf 46731190542357)) (lf 11879702697) (lf 123709622395033) (lf 3350935)) (node (lf 10404224882845128286226) (lf 33539064438813) (lf 1013431976714764448) (lf 3547567)) (node (lf 87650737709102135901454371) (lf 7969930299079227113608) (lf 62129722712165) (lf 10469212167)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301927012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6778363941) (lf 7315497029) (lf 1067481769849749676)) (node (node (lf 918820095555379332) (lf 13892943916) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167038635) (lf 9002984002601856041108) (lf 8523833451)) (node (node (lf 30238247673875) (lf 14362001487) (lf 30238247673875) (lf 30238247673875)) (lf 837769598262853778) (lf 68725987057693) (lf 3277079)) (node (lf 85837127663781805736230924) (lf 1630403) (lf 1603340847750594596) (lf 3539285))) (node (node (node (lf 2483200005) (lf 10201194520) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 909391) (lf 62129856946225)) (node (node (lf 3288473609) (lf 123157516910646) (lf 3288473609) (lf 3288473609)) (lf 792728653582860428) (lf 1777753) (lf 139104597410012)) (node (node (lf 6715326495144419672198) (lf 139652204838996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437512784544503480342) (lf 139103053717709) (lf 3309863)) (node (lf 10671579287) (lf 117111747289221) (lf 13208400242012120989734) (lf 3539303))) (node (node (node (lf 1122439) (lf 109961632350236) (lf 1122439) (lf 1122439)) (lf 8486322024707295297670) (lf 5704933395) (lf 2007267)) (node (node (lf 10403094675) (lf 12483166266) (lf 10403094675) (lf 10403094675)) (lf 16040452267) (lf 53332287234073) (lf 925793)) (node (node (lf 101715631349909) (lf 15435956326) (lf 101715631349909) (lf 101715631349909)) (lf 94905178124558541550665754) (lf 140202699612319) (lf 3522869)) (node (lf 10805813401) (lf 12101460473106039095364) (lf 7449976939) (lf 3506553))) (node (node (node (lf 84122371432581) (lf 11274936360) (lf 84122371432581) (lf 84122371432581)) (lf 6789194545579406164104) (lf 51132995510293) (lf 974935)) (node (node (lf 46731190509573) (lf 16912449603) (lf 46731190509573) (lf 46731190509573)) (lf 797232803100295312) (lf 6241869851) (lf 3490053)) (node (lf 102815008792731) (lf 11658900734477227884572) (lf 1859683) (lf 3211591)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 62129722662989) (lf 11543830572)))) (node (node (node (node (lf 1597573) (lf 16912449543) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 15906513101) (lf 62129856929895)) (node (node (lf 647185) (lf 125355869110316) (lf 647185) (lf 647185)) (lf 1417261) (lf 48934106587159) (lf 8255135803)) (node (node (lf 47832446984211) (lf 917583) (lf 47832446984211) (lf 47832446984211)) (lf 169328817618964) (lf 123709890978005) (lf 3408153)) (node (lf 121506572181645) (lf 55531042054213) (lf 130307766132933) (lf 3277149))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 1958095) (lf 13577312605488510795824)) (node (node (lf 5436219409) (lf 138550679928886) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 48934106603545) (lf 69826438225983)) (node (node (lf 7896026205551422750854) (lf 14362214486) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076626847213796245654) (lf 8265136760400524181660) (lf 3522857)) (node (lf 1318945) (lf 8412670172895966150788) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (lf 1333088032240467976) (lf 14295916691) (lf 2023635)) (node (node (lf 14161240211) (lf 647235) (lf 14161240211) (lf 14161240211)) (lf 26941189365801) (lf 119311441764553) (lf 3195139)) (node (node (lf 7969822190145161576596) (lf 17046683760) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550815914) (lf 9371950412022486253726) (lf 3506487)) (node (lf 15100813469) (lf 119310502125765) (lf 7181459499) (lf 3391869))) (node (node (node (lf 110512261111941) (lf 123156577386536) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123400) (lf 12544200348022960848916) (lf 7986798679)) (node (node (lf 117108257235091) (lf 13422420040) (lf 117108257235091) (lf 117108257235091)) (lf 417827) (lf 14832853147) (lf 3178761)) (node (lf 120409073885339) (lf 11732696719070832476190) (lf 7181492323) (lf 3490121)) (node (lf 24741763391523) (lf 876635) (lf 59930162339885) (lf 12483354682)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (lf 774711505958748292) (lf 13758931085) (lf 140203773485287)) (node (node (lf 1302673) (lf 139649520484396) (lf 1302673) (lf 1302673)) (lf 97318390292645) (lf 103367511405016791359471638) (lf 8389500989)) (node (node (lf 87421443301523) (lf 17046683727) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 121510733455517) (lf 3244315)) (node (lf 990879889489035404) (lf 97926681079912863791333380) (lf 8707908163813707907236) (lf 3391845))) (node (node (node (lf 11074183301) (lf 138548666662936) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 114912724066449) (lf 1007715)) (node (node (lf 10805715081) (lf 109963645616186) (lf 10805715081) (lf 10805715081)) (lf 4228243499) (lf 5973401625) (lf 17114710238)) (node (node (lf 10330573015638421454868) (lf 126458870415456) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12416639129) (lf 1826911) (lf 3440941)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 128108608659625) (lf 3482023))) (node (node (node (lf 22541666164741) (lf 10469900316) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335525) (lf 8043744303020015894674) (lf 1728691)) (node (node (lf 46731190509587) (lf 14362894422) (lf 46731190509587) (lf 46731190509587)) (lf 62125695639569) (lf 119311441666201) (lf 3285391)) (node (lf 1269787) (lf 102816283967642) (lf 123710025212113) (lf 3309885)) (node (lf 15100813457) (lf 114912455598217) (lf 16040943843) (lf 3383707))) (node (node (node (lf 7379382255801213173892) (lf 138549740404776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438613270563) (lf 121510330785989) (lf 17114783959)) (node (node (lf 117108257235077) (lf 123158724870216) (lf 117108257235077) (lf 117108257235077)) (lf 3691405331) (lf 999920078253867162) (lf 3211535)) (node (lf 837756402579759250) (lf 1441952) (lf 15369789603) (lf 3260747)) (node (lf 6778298403) (lf 1794253) (lf 139104127639781) (lf 1105999))))) (node (node (node (node (node (lf 155653) (lf 15033171975) (lf 155653) (lf 155653)) (lf 6778331173) (lf 1925339) (lf 130307497500845)) (node (node (lf 95118293082253) (lf 13087637548) (lf 95118293082253) (lf 95118293082253)) (lf 102816082665643) (lf 9003002018649834406084) (lf 25233899608)) (node (node (lf 954848892909928580) (lf 139651399532616) (lf 954848892909928580) (lf 954848892909928580)) (lf 12282388627) (lf 53332555767885) (lf 3358995)) (node (lf 51131384602653) (lf 680003) (lf 59930162520133) (lf 3424597))) (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (lf 30239321546787) (lf 663631) (lf 1076488969238724782)) (node (node (lf 927837191354318982) (lf 13893025846) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125901) (lf 9076770979996205891734) (lf 16980541676)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 11437512784544503578662) (lf 139103322218701) (lf 3359011)) (node (lf 10805829787) (lf 117111478853765) (lf 13208400242012121219142) (lf 3359079))) (node (node (node (lf 188423) (lf 102265050841116) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 1728595) (lf 679987)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 48933972287513) (lf 1024113)) (node (node (lf 101715094462613) (lf 15301738596) (lf 101715094462613) (lf 101715094462613)) (lf 67624059232299) (lf 123710025162911) (lf 3424565)) (node (lf 123705863954585) (lf 1646665) (lf 128108541313192) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 102265856147496) (lf 40134926082057) (lf 40134926082057)) (lf 97318121808009) (lf 46734814781461) (lf 2023543)) (node (node (lf 1677893637) (lf 15436636262) (lf 1677893637) (lf 1677893637)) (lf 11879686313) (lf 1008925627905540248) (lf 3416479)) (node (lf 10404368998033204142098) (lf 4094009373) (lf 1013431976714698912) (lf 3178821)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 59930565189677) (lf 10470088732)))) (node (node (node (node (lf 1106053) (lf 15436144742) (lf 1106053) (lf 1106053)) (lf 6778298373) (lf 7315628109) (lf 1135037413930401964)) (node (node (lf 918828891648401540) (lf 116559775957036) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082649251) (lf 9003002017000365523092) (lf 8523833435)) (node (node (lf 47830433718291) (lf 15033172047) (lf 47830433718291) (lf 47830433718291)) (lf 4093943829) (lf 68725718556701) (lf 3293463)) (node (lf 88521223397525) (lf 1728707) (lf 1603336999258325028) (lf 3359063))) (node (node (node (lf 4630683653) (lf 13892780056) (lf 4630683653) (lf 4630683653)) (lf 56628540137507) (lf 1712335) (lf 7584211025)) (node (node (lf 5435957257) (lf 125356540198966) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907620) (lf 53332287348821) (lf 139104597410012)) (node (node (lf 7895918115861830975622) (lf 123159664394326) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 828762948696850582) (lf 121510330736797) (lf 3375401)) (node (lf 14966579355) (lf 125908377182341) (lf 131407277777063) (lf 3178861))) (node (node (node (lf 1237127) (lf 10469629980) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 5839151123) (lf 2007251)) (node (node (lf 14161191059) (lf 138550948364346) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 6510288921) (lf 1729451534465237088)) (node (node (lf 119309428007061) (lf 138553901154406) (lf 119309428007061) (lf 119309428007061)) (lf 94905178115550791936065562) (lf 140202699579551) (lf 3359031)) (node (lf 123705863938201) (lf 12101460473106039095304) (lf 7315742763) (lf 3539321))) (node (node (node (lf 110510650499205) (lf 13892911144) (lf 110510650499205) (lf 110510650499205)) (lf 8560118009301034123428) (lf 12544200349672429731908) (lf 974903)) (node (node (lf 5704491029) (lf 16913031292) (lf 5704491029) (lf 5704491029)) (lf 1466419) (lf 6107586587) (lf 3514795)) (node (lf 120407194837147) (lf 34638576148527) (lf 6913040483) (lf 3227975)) (node (lf 12013854883) (lf 647245) (lf 62129722662957) (lf 12214255623)))) (node (node (node (node (lf 1204359) (lf 16912539772) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 14027432077) (lf 69826572574823)) (node (node (lf 647215) (lf 126455380754476) (lf 647215) (lf 647215)) (lf 59927477755949) (lf 48934106488855) (lf 2072701)) (node (node (lf 47832447049751) (lf 1695856) (lf 47832447049751) (lf 47832447049751)) (lf 169328146415636) (lf 139103322218715) (lf 3490073)) (node (lf 720662262378037388) (lf 55531042086981) (lf 128108474179749) (lf 3318163))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 96218610196643) (lf 1712209) (lf 974947)) (node (node (lf 9731940489) (lf 139650191573046) (lf 9731940489) (lf 9731940489)) (lf 4228259887) (lf 6510288983) (lf 140204243271902)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 1107986675685179542) (lf 9298167940976811344028) (lf 3195179)) (node (lf 18144022470681) (lf 1630279) (lf 9076843046387410583718) (lf 3309935))) (node (node (node (lf 13745036271621) (lf 123155772080156) (lf 13745036271621) (lf 13745036271621)) (lf 1333091880732508168) (lf 14698602707) (lf 2023603)) (node (node (lf 1220629) (lf 1597519) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 119311441764505) (lf 3219847)) (node (node (lf 7969822186296669536392) (lf 139654889193596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550815898) (lf 1843297) (lf 3522871)) (node (lf 10805780625) (lf 119311039013063) (lf 16040960235) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 125355600674856) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 12544200349672429617172) (lf 7986798647)) (node (node (lf 117108525670547) (lf 13893173320) (lf 117108525670547) (lf 117108525670547)) (lf 417811) (lf 14967070931) (lf 3211529)) (node (lf 102815008776339) (lf 12349472928) (lf 6913024035) (lf 3162443)) (node (lf 2751766563) (lf 12175328519692063703106) (lf 68726792233005) (lf 1597575)))) (node (node (node (node (lf 1597603) (lf 92369177608216) (lf 1597603) (lf 1597603)) (lf 1026915284316102818) (lf 15906611405) (lf 131407411994799)) (node (node (lf 1433745) (lf 102266795671606) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 103367511432038939215052822) (lf 8389369917)) (node (node (lf 100615582834835) (lf 17047347326) (lf 100615582834835) (lf 100615582834835)) (lf 30239992635415) (lf 139103053766813) (lf 3277083)) (node (lf 4228128799) (lf 97926681115943859833552900) (lf 9003056068993060733092) (lf 3424613))) (node (node (node (lf 13221666949) (lf 139648178307096) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 123709085556881) (lf 1007699)) (node (node (lf 11879456905) (lf 12482895930) (lf 11879456905) (lf 11879456905)) (lf 4228243495) (lf 53332287332425) (lf 1040509)) (node (node (lf 10330573011789929414664) (lf 15033303136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 101717107875993) (lf 123710025195735) (lf 3457325)) (node (lf 10625756950164884652048) (lf 127008023060679) (lf 128108608430249) (lf 3359091))) (node (node (node (lf 40134925950981) (lf 138548935098396) (lf 40134925950981) (lf 40134925950981)) (lf 92919941079177) (lf 1744981) (lf 1108019663920054450)) (node (node (lf 5704425491) (lf 15033172035) (lf 5704425491) (lf 5704425491)) (lf 11216124826914795126800) (lf 123709622493385) (lf 3293443)) (node (lf 32437673631771) (lf 4094124077) (lf 123710025212065) (lf 3211583)) (node (lf 8264866511433774596240) (lf 128107668971721) (lf 16040943787) (lf 3342721))) (node (node (node (lf 7379454313395251101828) (lf 139649252048936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 58827831877675) (lf 121510330785941) (lf 17114783927)) (node (node (lf 117108525670533) (lf 125357748158536) (lf 117108525670533) (lf 117108525670533)) (lf 3959840803) (lf 1810525) (lf 3244303)) (node (lf 981871590655615122) (lf 12349472928) (lf 15772475619) (lf 3293515)) (node (lf 3020234789) (lf 1925325) (lf 130307900350637) (lf 1695879))))) (node (node (node (node (node (lf 286725) (lf 15033491552) (lf 286725) (lf 286725)) (lf 55528088969221) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 95118293049477) (lf 109962706092076) (lf 95118293049477) (lf 95118293049477)) (lf 102815948431523) (lf 8117540287063797563540) (lf 8523849851)) (node (node (lf 954848893111279748) (lf 14227767375) (lf 954848893111279748) (lf 954848893111279748)) (lf 12550824099) (lf 68725987057749) (lf 3211543)) (node (lf 85835946946058649289785356) (lf 811075) (lf 59930162274341) (lf 3473749))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 647239) (lf 1144045712696787118)) (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (lf 130304007577741) (lf 9076798002144061472918) (lf 16980541660)) (node (node (lf 118209782145171) (lf 14227996756) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503578646) (lf 123709890863261) (lf 3211559)) (node (lf 10805829783) (lf 125907571875973) (lf 13208400242012121219110) (lf 3408231))) (node (node (node (lf 319495) (lf 10469531676) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 5839167571) (lf 13651140118577370775602)) (node (node (lf 82814444134824463330082835) (lf 125356808634426) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040468655) (lf 5973385241) (lf 1024097)) (node (node (lf 88520954929289) (lf 138553766936676) (lf 88520954929289) (lf 88520954929289)) (lf 34638576050203) (lf 140202833862815) (lf 3473717)) (node (lf 15100813471) (lf 40136939708425) (lf 128108407095464) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 13087604776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104984289445) (lf 51133264076869) (lf 1040503)) (node (node (lf 46730922074117) (lf 917571) (lf 46730922074117) (lf 46730922074117)) (lf 11879686289) (lf 1008925627771322520) (lf 3449251)) (node (lf 10404369013426501148690) (lf 8389107757) (lf 1013431976446263456) (lf 3195205)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 68726792478765) (lf 11275395112)))) (node (node (node (node (lf 1204357) (lf 917511) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 14027432133) (lf 1135037413527748780)) (node (node (lf 253969) (lf 117659287601196) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 9003002018649834291348) (lf 8523833403)) (node (node (lf 30238650343447) (lf 15034081376) (lf 30238650343447) (lf 30238650343447)) (lf 1387141673934684180) (lf 105181121531399715726983244) (lf 3326231)) (node (lf 88521223397517) (lf 1859779) (lf 13134568224772871192612) (lf 3408215))) (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 1695943) (lf 7584210993)) (node (node (lf 3288604689) (lf 126456051843126) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907596) (lf 48934106603593) (lf 2089087)) (node (node (lf 7896026202252887867526) (lf 125358687682646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1107986675685277862) (lf 139103053717661) (lf 3408169)) (node (lf 14966579351) (lf 7822338331541218279556) (lf 128108608413863) (lf 3195245))) (node (node (node (lf 1368199) (lf 13892812828) (lf 1368199) (lf 1368199)) (lf 22542605918217) (lf 14430150867) (lf 2007219)) (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (lf 1071953480082866342) (lf 5973286937) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 139653412798566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94905178124557991190806554) (lf 8265145767599913156766) (lf 3408183)) (node (lf 10805813393) (lf 12101460473106039078920) (lf 7449960547) (lf 3187075))) (node (node (node (lf 92919001325701) (lf 116559507521576) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 12544200349672429731860) (lf 8523800679)) (node (node (lf 5704425477) (lf 17046683715) (lf 5704425477) (lf 5704425477)) (lf 450611) (lf 14967087323) (lf 3547567)) (node (lf 102814874558611) (lf 34638576148511) (lf 7181475939) (lf 3342663)) (node (lf 8338730055520019054755) (lf 745549) (lf 68727060930605) (lf 12214919222)))) (node (node (node (node (lf 1335431) (lf 17046683655) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 14832738501) (lf 110621361578709332567638062)) (node (node (lf 9961593105864873607174) (lf 11543642156) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90671650296583557193433100) (lf 103367511432038939215151174) (lf 68727732019261)) (node (node (lf 84022336846697872777953286) (lf 16912449615) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1387141673934684180) (lf 123709890977949) (lf 3522841)) (node (lf 990879889489084564) (lf 55531042021381) (lf 9003074085041039229124) (lf 3514795))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 100616656707747) (lf 53331750363153) (lf 974931)) (node (node (lf 11879456909) (lf 12482797626) (lf 11879456909) (lf 11879456909)) (lf 7449485359) (lf 5973401673) (lf 17114775790)) (node (node (lf 48929945346069) (lf 139652339056726) (lf 48929945346069) (lf 48929945346069)) (lf 1107986125593821334) (lf 9298154428528259072156) (lf 3260715)) (node (lf 18143888220177) (lf 56630687899719) (lf 9076870067985174806694) (lf 3375473))) (node (node (node (lf 22541129293829) (lf 125354795368476) (lf 22541129293829) (lf 22541129293829)) (lf 1333091880732491784) (lf 14430134419) (lf 1859795)) (node (node (lf 1677893651) (lf 14227767363) (lf 1677893651) (lf 1677893651)) (lf 26941055115281) (lf 123709622509769) (lf 3227907)) (node (lf 7969822190145161576584) (lf 12550750362) (lf 53332690051105) (lf 3359035)) (node (lf 123705863905425) (lf 128107668906183) (lf 15906726115) (lf 3441021))) (node (node (node (lf 110511187435657) (lf 126455112319016) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 121510599237843) (lf 7986667575)) (node (node (lf 86321931657349) (lf 116561655005256) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 14967070875) (lf 3227913)) (node (lf 120409073901723) (lf 1507504) (lf 15504023779) (lf 3195211)) (node (lf 55528088969251) (lf 1695949) (lf 110016824881924623630630988) (lf 13422878792)))) (node (node (node (node (lf 873787397950718084) (lf 94568200896536) (lf 873787397950718084) (lf 873787397950718084)) (lf 1026915284114751620) (lf 14832738445) (lf 140203773485231)) (node (node (lf 1302663) (lf 13087719478) (lf 1302663) (lf 1302663)) (lf 130304007577771) (lf 9076798002144061571270) (lf 14020088513050138345532)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 34638307581975) (lf 123709890928845) (lf 3440925)) (node (lf 2080595991) (lf 117111747322053) (lf 9003074083391570215076) (lf 3457381))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 123709085524113) (lf 1007667)) (node (node (lf 11879587985) (lf 13893058618) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 6510288981) (lf 1040497)) (node (node (lf 10330573015638421454856) (lf 138553498501216) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12416524441) (lf 140202833862875) (lf 3309873)) (node (lf 10805829789) (lf 7896134315035445444742) (lf 128108474212521) (lf 3391859))) (node (node (node (lf 22541666230281) (lf 139648446742556) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402149) (lf 48933972369477) (lf 16980549861)) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (lf 97318524526761) (lf 123709622493337) (lf 3318163)) (node (lf 32437539397651) (lf 4094124061) (lf 123710025179297) (lf 3277119)) (node (lf 2617548835) (lf 128107132035209) (lf 1071986469458690218) (lf 10200743943))) (node (node (node (lf 24740957921293) (lf 100067101294636) (lf 24740957921293) (lf 24740957921293)) (lf 10994736874783114616866) (lf 121510599237829) (lf 16577781975)) (node (node (lf 702645114753925252) (lf 126457259802696) (lf 702645114753925252) (lf 702645114753925252)) (lf 3959840787) (lf 53332555817045) (lf 3260687)) (node (lf 981886983952621714) (lf 12349472928) (lf 15504007331) (lf 3342667)) (node (lf 24741763391493) (lf 1794255) (lf 139104127639725) (lf 14227767303))))) (node (node (node (node (node (lf 548869) (lf 15301640199) (lf 548869) (lf 548869)) (lf 3020201989) (lf 6241755205) (lf 1135037413930598572)) (node (node (lf 112711552966797) (lf 11543371820) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 9003002018649834406036) (lf 8389615675)) (node (node (lf 1237015) (lf 14228774996) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 53332555767837) (lf 3227927)) (node (lf 85837127537679366701088780) (lf 1614019) (lf 1603340847750594628) (lf 3490133))) (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 778319) (lf 1144045712428351662)) (node (node (lf 2214731785) (lf 117659958689846) (lf 2214731785) (lf 2214731785)) (lf 130303739076749) (lf 9076798001593970114710) (lf 16980476124)) (node (node (lf 118209782210711) (lf 138552693194836) (lf 118209782210711) (lf 118209782210711)) (lf 11437512780695877238806) (lf 139103322218653) (lf 3260711)) (node (lf 14966595743) (lf 125908377247941) (lf 13208400238163494748198) (lf 3457383))) (node (node (node (lf 581639) (lf 13087506460) (lf 581639) (lf 581639)) (lf 8486322024707362447494) (lf 6107603027) (lf 2023669)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 6510288969) (lf 8389533793)) (node (node (lf 119307817394327) (lf 139653278580836) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124558541550665770) (lf 140202699612375) (lf 3506485)) (node (lf 88521223381137) (lf 44535120437257) (lf 1925227) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 109962437656616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104984289417) (lf 48933972254741) (lf 974951)) (node (node (lf 5704458261) (lf 1597552) (lf 5704458261) (lf 5704458261)) (lf 11879653521) (lf 1794139) (lf 3482023)) (node (lf 87421711769747) (lf 8389107741) (lf 1013430876934635680) (lf 3342661)) (node (lf 12013838499) (lf 8560262142083443769480) (lf 68727060930661) (lf 11543085063)))) (node (node (node (node (lf 1335429) (lf 1106032) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 14832771277) (lf 1957999)) (node (node (lf 385041) (lf 123156845821996) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 1761367) (lf 8255266875)) (node (node (lf 47832447000599) (lf 15301640271) (lf 47832447000599) (lf 47832447000599)) (lf 169328817618980) (lf 105181121531399715726917660) (lf 3375385)) (node (lf 121506840682651) (lf 1613893) (lf 1603340847750348836) (lf 3178845))) (node (node (node (lf 78582687194285503361908741) (lf 117657945423896) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88858040197222780681601030) (lf 1827023) (lf 7584194609)) (node (node (lf 5436088337) (lf 12214730806) (lf 5436088337) (lf 5436088337)) (lf 1062946280693858444) (lf 5973401685) (lf 8523735103)) (node (node (lf 7896026205551489900678) (lf 126458199326806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1107986675685277846) (lf 139103053652125) (lf 3457321)) (node (lf 999887088878043286) (lf 8412634141899923931268) (lf 9076870068535266394310) (lf 3211631))) (node (node (node (lf 1630343) (lf 116558702215196) (lf 1630343) (lf 1630343)) (lf 1333091880732508196) (lf 14698586323) (lf 2023651)) (node (node (lf 12013756563) (lf 13423370312) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 123709622509781) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 16912449648) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 102816351084699) (lf 9371954918371161129118) (lf 3473719)) (node (lf 123705863938193) (lf 114912455614661) (lf 8255299691) (lf 3219847))) (node (node (node (lf 110511187370117) (lf 117659019165736) (lf 110511187370117) (lf 110511187370117)) (lf 8560118005452542083208) (lf 12544182333624451366932) (lf 8523800631)) (node (node (lf 86321931657363) (lf 17047249022) (lf 86321931657363) (lf 86321931657363)) (lf 483379) (lf 14832853203) (lf 3383707)) (node (lf 120407060603027) (lf 69823216705591) (lf 6778806307) (lf 3457353)) (node (lf 1351717) (lf 876621) (lf 68726792429613) (lf 12482723847)))) (node (node (node (node (lf 1335443) (lf 17046757502) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 15906480325) (lf 110621361574202983892762670)) (node (node (lf 1187975) (lf 138550008840236) (lf 1187975) (lf 1187975)) (lf 90673421238059478307602444) (lf 103367511432038939215151126) (lf 8389501021)) (node (node (lf 84023517438318590189256710) (lf 16913129596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 169328817504276) (lf 139103053766869) (lf 3195163)) (node (lf 990879889489084556) (lf 97926090784102505085681668) (lf 9003074085041039229092) (lf 3375461))) (node (node (node (lf 13221601413) (lf 10201464856) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 123709085556937) (lf 974899)) (node (node (lf 14026940557) (lf 13087752250) (lf 14026940557) (lf 14026940557)) (lf 3154468903) (lf 48934106505241) (lf 17114775774)) (node (node (lf 48929945346057) (lf 125359358771296) (lf 48929945346057) (lf 48929945346057)) (lf 12416639145) (lf 9298167940976408625308) (lf 3309867)) (node (lf 53328528777241) (lf 98530627489893313900199942) (lf 128108608659657) (lf 3457393))) (node (node (node (lf 40133315338245) (lf 126454307012636) (lf 40133315338245) (lf 40133315338245)) (lf 97318121824421) (lf 14698569875) (lf 1859763)) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672361) (lf 123709622509721) (lf 3252619)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 123710025212121) (lf 3244349)) (node (lf 15100813465) (lf 128107132035269) (lf 15906726059) (lf 3473789))) (node (node (node (lf 110512261243017) (lf 11275206696) (lf 110512261243017) (lf 110512261243017)) (lf 32438747504683) (lf 119311307530437) (lf 17114783975)) (node (node (lf 117108525703317) (lf 117661166649416) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 14698569883) (lf 3162383)) (node (lf 120409073868947) (lf 1507488) (lf 15772459235) (lf 3244363)) (node (lf 3020202019) (lf 1679555) (lf 110016824881924623630434348) (lf 647175)))) (node (node (node (node (lf 1089541) (lf 100065759117336) (lf 1089541) (lf 1089541)) (lf 1026915284316102788) (lf 15906480269) (lf 140203773452463)) (node (node (lf 1433735) (lf 109963377180726) (lf 1433735) (lf 1433735)) (lf 95119232770189) (lf 8191327264458147414166) (lf 139104664527069)) (node (node (lf 100615985504407) (lf 123159530176596) (lf 100615985504407) (lf 100615985504407)) (lf 65424633159703) (lf 139103322218709) (lf 3473693)) (node (lf 4228112407) (lf 125907840344261) (lf 9003074085041038983332) (lf 3506533))) (node (node (node (lf 7231862348606289805445) (lf 94568469331996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 941365585509941392) (lf 811091)) (node (node (lf 14027202705) (lf 116560715481146) (lf 14027202705) (lf 14027202705)) (lf 7449600047) (lf 53332287332377) (lf 1040481)) (node (node (lf 10330573015638421438472) (lf 139653010145376) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 101717040758936) (lf 123710025195679) (lf 3375413)) (node (lf 123705863954589) (lf 8486430125394151096454) (lf 128108541542600) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 94569274638376) (lf 40133852274697) (lf 40133852274697)) (lf 97318121824393) (lf 48933972369429) (lf 16980549845)) (node (node (lf 1946361877) (lf 15301640259) (lf 1946361877) (lf 1946361877)) (lf 11879702701) (lf 119311307448473) (lf 3326211)) (node (lf 50031738724379) (lf 8389107771) (lf 8302034753247350751392) (lf 3350935)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 1941613) (lf 10201653272))) (node (node (node (lf 24740957888517) (lf 102266124582956) (lf 24740957888517) (lf 24740957888517)) (lf 10994736881380318609451) (lf 121510599237781) (lf 16577781943)) (node (node (lf 954848893111279762) (lf 13422690376) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550856883) (lf 68725718605909) (lf 3293455)) (node (lf 1286173) (lf 565315) (lf 15772442787) (lf 3375445)) (node (lf 55528357437477) (lf 1794243) (lf 139104127590605) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p2425680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45408b81650cea0c6a1a2c2970f36163a18dc2f5068a0c8a10ec3ed043a0c6a36ec44f090d142636e870a863f0f9c1f2840d07610c6e02a80531036015c433808d011e1c9c18d831f020e02a405380250046009c0108051003e279442f89e306261d043a187450e8e1b8c37286e70dd61f0c38e879d0f0e21cc0bf850910e22744270814f13da21b443b858f0d86177c4f4887893db116c08180cb13be21da284c7ab0a1221b443c865f13d914261b38509031127b62c786c50bbe1a8c43c49e380aa21dc36189e293d7075c0a749db8cc219542bc89db0911277e34186bd095e21ec43785410cf2128210ec0510042009c011802500a6015c02a80a904420234047872706360fb44f2821d104e207417189df10660c4c3a287470dce1bac3ce878713af275c41688370bcf163c2ef85e7107227a632f86a293af20dc2c7858b0bbe179c31f883908e2274e27d86a68ee716ec2c5856b106908760288021004e008c01280a500a6015c02a8107044202340478727063e007c054831b07da27943b983130e821d143a386e30dce1bac3e1879d0f0e087419e88ff0d0612a4364815503ae23e210ec33d043925ce32f897291af0eec2d9421d843a16ec2c5856b12921a0c25486c902aa075c49c421d84e20b8c17087e911120874051888b0382137c0aa477380a20084011802500a6015c02a8221011a023c39380a906360fb44f283130e8e1bac3c389d7003e01440528057020e1dcc011802711ae0cf44e949e7822e059438287cf0e2d274e2de826f04e2084c3f4888913a527961b1830d052a1d0c3e28738939f1a5c341497192f20c4a3c7c2e311290fb6047805507da1e3c04680530e4e0c6c01280230626023c02a8971004a009c4bcc7450dce1e742c54971800a00042b5856d046209f43bd8724843b116c2c0817f12e2087400b8103029a054c0eb84a9139d25c644487e904de09a42dd82e11126028c2b581c10b1605543cc84a912e11e3e1f68275011a023c02980550e4e0c6c11080a700ae00940118021003e1e3c43287e510ce217c439881b13ca21b433084df07420c4c3a186e50e3a25e40c484fb0906195432c8451003a08440f6497990d621941b3897910f1279618987430dca1c744f284fb0a1621e4355c65d0c021aaa4f2c18906ce278e43c89e18cba1804351478f80a60fb4110805700a21e3c413881d10660b8c4efc2130b7a09b23c7c3ed0442041c02b8051003e1e3c3b9c9d70ee6277c109820f1116220c3f4801d067a277626f89dc93bf224440488e112420cf410684df003a277607881528f1f0fb4046808f00a60154393831b0442015c012802300a20c4c3a386eb0f0e1e3c4ebc8fb110a0cf4171821304d11e3e08380a50046009c028878f11ae16f410987e911120cf413889d385c2028c0e08155095213844e7c4730a0e223a46bc33d13ae1eae28384bd08e51e3e02887738ee616f419e826e8ef71f3c399477391220cf417182688d9f11bc34bc9770f850fc637787a30b450fb61b183ec84f7023c002873307e209ea286c8d700390fb6046808f00a60154393831b0002000c4e9811707da02a40538091004a008c0138021000e001418689cf0e861d143a387730eea1dec37286e70dd61b3c36986dd0e3a1ce43ce87870f1e1eac392873703120a5c11883f10b9614342fac56b0b1514364ec85f50bda1b2428645f58d2e17d24edc0f10039276622284af08dd1e6e39c87c50f3522de45b87f100391cd643889d10e69275e49b83ef0e6b13840aa43ef83ae24da1f6c0a9014e023c046802500460084002800307da0fbc4eb836102ca0a0438d87b10e69275e18687430dca1c7439c818908160a5a4eac4e103ae05524e9c08d011e014c02a8727063602a40538091004a008c01080070e0a1b4c3ba89ce93a3075c43843f187e2057c140427b8eea1c5c048808d000e000c0b2827b07e5273e1b1830d0e861b9438e873903120a5c20584e90b960fca393c0050006000408a822f0e121ec439349cd835605ea4e5c74b0fb21c3a4e4c09507e61be43e7877488ef195423b859a92f31a8c35285fd12f1271e29686a4938b147c24349c3889a128a3a9c6ed0ea527062ba85b90b6126fe4c287c0937b06a4066812893770c0c00e49b9889a12824dbc52d0d5110ce2198630936b08a42d249b38a4a145420249b1897223da4d7c6ed0e9126b6226849c935704ec4d4c741134f1f4c38849a5931e1d1a4d1c7bb0c891bc604a80670dee1f3437849a18ce6169432083268e031db4370c0950dc21c024cfc159035d26760fd830e93370824187417382e600724ccc1a30145265e0e281d9014526563a486830dda1f2a4c9c203061d26464b587d4931f1bac3c3498d85de0c423e8c7d30fa1262e4c187c09313115c32d49878f2e26163ec87a293071f643a549818012025436887cf0df11b5600486d70da925fe3a2897d8f721e724bdc2ed062125e628b8529080925de3e9878092eb00241f986d50f7e1dda4b9c51f0d4125c6371896f8f861a0a4b6c4030a6925ae37287428dbf002437086de92d31f4c3e149678f8625963e9874092c707441bc4401880200724b0c2290b4a1904191495f8a3614bc202495d92ba12cc26388f692bb24ac25a88f892b712cc265882e92b32474259891e92af12a425984c711ee24744aac3a10905) (q (ReplayFast.packedGroup 6 0x22404680030002116c4ec8117105e1c143698775145a0c7c2c689f910391636109871e863f014c013802313b220bc22d8057104e02440128051003e001c419831f09521354239846f106213f4281863b0c7e0fcc1a585cb0b1928b632e8a0994120c7a515c81d052e177c354434580a200840138023004a029402980a9022a007c053808902c220641a288250fbe20ac145882111e628ac40e428b86a20d4c0b68169003a0a2c0514a2b8042008c01280a905de0c543a186e50e7227e614b89998bbe1a8a479c2e304e6084c4798832868b197441988f305c620741a2883691e720ac3ef827113f2028c0de8372894f0eec253417382e6028a424c77507e50c7e4128833063e17d41dd8834830b151435b41598f56141c0ac41158112041c0538057014a009401180270042014400f8115030a1c5c424471d82d206ba38bc1c904670cf41bb4185867a1fd447988cf061a22e40658233095206141b1888505c60d441a98373050626620c2c7f511e60cf446781850e3a1b943a18783140e0c5444f864313de27a423780a3003a23d40e080f1029908ce18688b9067a1fd447988cf02aa070405189ef113e0bb40b183630466221208ac115020e014438b4a278d921e3a38bc33d0e2d288e3628a018d8624ea38bc17f0e2d27d611081ec93ab15044ddc6790d6d102e31d869108e2102c1f9495f860226ea486c0cb144e0d4c39dc16901451c7e30085970aee257c35446d781ee14b432f844d090d061e0e5814e822b04540288107067a1b5a08ac33d022905660ac818689d3032c0aa815303820d4c05180c91446007208ac051020e04544ea8a00861b0bbc1ae8162822b01440528107022a0d8c18689d5121a1b24489430d861a055427084e9111e1b243c7837c89d30b8c1b9430d8382028c170837485030a0c1a8411580a200840138023004a029405380a9020e0224029808f011a00140018001030a1c7438f86e50dce1d0c3c1873b140e0c5408a82eb0c860bbc38286d30e6628ac14084e902aa0c34501888889d312a426f846f13ea222a186c9f5061a21f40d184e8861b28b418681c1014528b643e829504ea0d62515c8bd113627bc4ea80a3118607043d5815509be22fa119c0cb02aa054c1a981a30192028c00e82dd041a08ca0b0c18502c20c5a514c6470d49289e077801d060a288e145835089d3028c186c2390655058e0c2830d02c325ac38e408980aa014c274881b011220f402b8867020e01440e48a2110da058c3c386eb0e8e0582510c4df01ee053a140c295052e172c14044e989d2014c044881902c21d1c375878702c620b45108a231439289621b8566944714844e84a2190621b1441c8a1f8cbe271a50ec8390e331b0c41b44e98112041c02b805102c21d1c375878702c613a419e87178dae1c1e0e483768daf2754275c8530d922162274c84911ea0cf40e480f7029905860448053011a009401180030002281c189811505de1c1c0b086d70e31058e0448053011a008c01380030002276408b87050da61c5c0b184eb09d211c250dc27103c609ca50cc2390145285e4d2846e942b269418a40cb860e0c1400e40898112015400f805100460094083805710ce014c40d887701961b24361887110f2277e28f89d18cbe1a92065c17f10da1b2443889d10e6a13840a7833902062184065866b140e1d0437187c313bd28462ef84fb0d41275e33d832e8e37105c20a86a0843b08f413741898dce1f1a0b2c3bb0cfa128a0acc7830f8a1c72044c21d020e015c02980250046009c00f871b104e20943ef80890b7616f441b88351066199c2b585f50f2e1e7437786e70f461d142d28a070c26207c41d83370cf60ccc197823513750226029871b02ca009c011802514220cdc40f8a070e8a1d1c37386eb0f3a1e1c044821313ae20ca044c0530e36284419b881f00a2009c0118025014a281c3a286e70f3a0594171882b0fbe09b404488330bea20d411d80a3106e1b241bc81c51061022602880530e360594171826d1422007c0528057066e1f7c413817f02b220b433083a10b3615e42ba80890491056602880530e360594171826d14220cdc40f801f00460094052810702b2281c3a386eb0f0e20ac3ef817f031220c441b8089014607140d7854514271af441d408985c60b1c0444a11940605924fcc9e30476207c4fc883482cb014c38d816510391f5e3dc87d6941f19841d0859a941b08d41808330941726bc1894233846609a2504c4a90d05281e17683128e3727d438d4a058cf61ad2501c2e306e9280640289ff8d92203a4fec6c9119127ee00e838707120f924fcc2ed13ef15ac4b849f585c6279a4f9c66b05da0c8a4f3c33d06e9022615482ab083e02220c4c0a700a602340128023004e008400180010312141c238835d09d611144f349f18f3a1ee43c249ef847227b61958653066527a611a830106550d162f5834493c70b8411c827092d31b9c3a241898a0e062438e86e50e861e0c18a864308e11e6e3dc873a8e37015c38d816511091c6e083805102ca1c6a393c9690f311c6e19e89d5111e1c2e364889487db0b84051431b8fa61e6213dc4bd139e1eaa0b2c21d0152029c0298091011a00940118021000e000c0008363062e1cfc3a186ef0dca1d2c38e873903120a5c14a84e90816172c1f9827b0ef21b4c36c87050e36) (ReplayFast.packedGroup 6 0xc42542c51709f12a0e29084db09092a0632c8488891b039c09f4485890a192c246479d8c7a190434e879d0b1129fe03b83e48a0b14142364a7d8c7611b253dc2ed0ee929e60868109130129de1018a06931b0d7c4c64a558722295253ac31312d3190c236472f92d21cba029c69d00a611b2539c10f0cea0c92522c3b50b4d1f5e17282df01451e763eb879c8e2b132452246ed8dda1c5237cc6f9012929c64d4813e94df15ac2d14a6d92fe0c52535c2090f8b1f143414a69819205f2533c99506212996174837894c706ac0be418983121cba373c6e70e5d28be3028a2e94c3262c3414a5f847a0cb252ec63f0b111a5e33484450d061a5c236479981c22912371c7990dc61f0c34186330c6a162c4f8846e94b704941984a598cd622ca3bbc77707e51e663c087991495269e4d3878094af0c6c3964a558ad6161a529c123094515562aa813894a30e442c74a4f8a0e2922526c56b0bd61622525c58b0c7e11ba524c4bb072211ca523c123065d29160db8a4380c604fa520c667129928fe2dc8596947b039c2374a3b8cce28e62608682946f07243538a35883e0662519c14504d128962708a24846b08d41964a31874e16723bcc1fd04a91b661f986d90ef128be04382ae945b089c1b5832294571f24389c7950e251d0e1d2859a8dcb1d0c3a286e50dce1f543ce869d0c721622504c35b05de26724fcc6eb042a09bc2cb859b082e00d41d649f7927e1b244a849e58aea19f41dd85b70b65257e3398229064524360218045064d23ce114824e905708a412847c592ce0c3a3ddc0e7062d1e0e3ec878a843f0bfc1a9421b8436003c10f477586ca0c3a3b9c41b0bae10123aec4f102f51ce60e982e70e6b0cf41bd47338ca619dc1a88353051206ac31186b88e3f1bf43d8875c8e0b085413740bd817a028a377c575074216dc2cd46eb8cc208541d5859a8da7048425045f38c321ad22f3c6bd10b9179629d85d188a612722e5c11f01451636227848289d715dc2ca429581f2122213ac4eb04ea0a5442c427584ea13fe42e84e98d7a2162205c85b063f1b0c42c42758d060c7c42884b310a612bc42788590d8609d442d834b8a3e1a921a2c6e70f3a058a18fc9d509d50a5635e885d0cc619a4428828b8a821ada13ac6690d061b0c257885b0cbe213a0c3c0bd058a028a0b9c1230776128a0b1c56b0b1105661e085bb077904562e9862505920d42048c3bb02ca19542d9408d888a125a044c64308dd015e346834680ab25fc18740538faa1f143c140218cde0dbc192400783ae0df2002c4e1030d000602a8053022a206c02b88670fca21940448107014e0094011802100a2007c0ac887902e6058c41e81c90d8a21c4270814f01de0074000836506be217c43180cb00070a141a84001804e008c08a805502b221e4028810700ae219c0108025014e0224029881b02e6058c41e80a903922884436833910c2281c3a386eb0f0e0c7c0008003011a276408b87050da61dd4399886f0d8a21c4270814f0e861b9439c873f0dde1eec3aa82ed014a0244047800704ea001442f4275852e17942f983f2800b1f9400f88650cd621ac002829104ea243443142758d0e0d2c1a4827d06de174443d86450cf2150422184a082c70d9c0b1833905da21820b9c6c50e69056608a805500a6206c02b88670fca21ac4328089020e02a405380a5004a008c013802100a2007c0ac8173107a072414583391442218c430886d05de281c39f87430e8e1bbc37286eb0eaa1ce43c389d910de136414a835b04ea217a14ac0530002000c04680270046015408a8051020e015c433881b0392288443689d9022e1c14369877510de136400f80a510ca1f94435828b10c602240548091004a0084003827510be0a5c14a85df0b96102c1a4836f10f61a8c33c86b506f2192c25082c50a96028a13ac7e510d609d4186c8710d9221da13ac52712c6158416f8543014505ce3f2886b10ca0c344318339019621841a8835305da09d44f2817310bd05660ac8707107905663f2886b10ca0c3439a886302b221b426f84e882c30e842ca411580a604540b08a1c863f111c27f847082c3014c08a801f00a2009c0118025014a015c41587df104a209c0b0831f10320a2c41082ef068a16ec2de883513ee20ca1a2c8250fbe20ac18f8819051620841ad881d05de0d1441683130e8a1b9c3ce85e68517032c145434588b60c7c40c882b104a0bbc1ad881d11e60cdc189881f0e821d143a3866b0dc61b9c37587c30f3a1e1c4ec882f145a1634504431f90561f7c412835d06c6208440e80cb06a20d4c0b9c283050a05ca0b0c053022a007c0108027004600940528057014e20ac3ef8825104e02240b08819063e16f441987730f3a1b9c3a2831505d60bbc1458820863f0454029801f0042008c01280a70112009c054816110321f7c412834505d61934065895f062a208440f873f0e821d0c3a287470dde1b8c37286e70dd61d543e187390f3a1e1c18f871f10590d1608a8053003e00840118025014a029c04480270152058440c882b0fbe2094145882105de0c5439f87410e861d143a386ef0dc61b9437386eb0eaa1f0c39c879d0f0e0d1419b881f063e20b432f871f8a5a28ac2f3c65f105620942c688370bce20ca18fc053022a007c0288021004e008c0128057015219ac4158825104e))) (q (q (ReplayFast.packedGroup 6 0x110621584408257012c0954131809604c2094c04b025104be025812e848f01341234245809a0912311c4310c45090e026824284930134124454f8f0e2562217c42f0a9d11661c58458875f0e1c1d7462188621882312c4310c49189e21886268aa310bc2a8454d885e15321e0c38907810ef61c483bc877f0e241df412d809604b254fc2c9153d26f602589bc95fb10f40514afb8ad6169257cc5410ac12bde33e83bb0b5d29fe222810f092d1c261dd8a7e8dfb1c2437e809495eb193c323859c8da31b440044a238c1e16924d1c7c712fa163a3aac7d90ea91c0612f814c8a6b19042c445338b12190418943f58fb2268a0f6c10704420c9a0c2c28703d9014e380874100a6116c3498a230a660fd429a82df05ca0612578c4af098a20ba576c681024e0cba29ac69308b614cc29a855b156e2ae2553c32d0472265a29ac69308b62a9c35d8aed15a61b0c29984fb157219ec3c08535081e2bc441b80e715492bce222893095e312a425784c50aca15044174aa5954a2bbe3a486828f0313b435b47498f961f0c3b087d30e921e044b4c96906212bb61fa853305fe0de43a58ac7132e14d41418aeb883610741564ac78096013440b867b06692a9e349845b158e0ce41bd4a2380a6288c4b182df05ca2a9c0c2c6c3101e028c35d818512a12ba619c8376830b19ec0c24aa1917a2a82573c4c111fd2b9603b815695c70bfc570c28906a12b7e362893a9367080c4a147418d862252029c6c300a51cce2e985d713661ad2029c701112a288c02986c30d761d0439988ae95bb07ac32d47338cd60bb43998ad311fe21642608adb81d6299a569c36706be210a399c69308b60fd456982df05ca203c4a889970e652b4e349845b07ea203c4a883790ab6265c35b82831367194c1a84741922622bc47f84c115a6074433582ed12c60b8c17288c9101e239c4a8887715ae0d7c4d985450e820f7435b86b903de250c32786470cee174c2e1859695b30d7c1ee4ad395a610c421786b912352b4e0e8896305be0b9440789510e671ccc56b47cd88c611aa37bc6f701291c8626084bd11f11bde37b87cd0e411cce39981848f6310bc2158564894b2754460449f893e194425243fd8cfa0eec25243f587ea0ff429a471f86e21c7c04a46fd8f621bf252cc66514b12b4625e84c510612b3e10188908f170bb44af4787897a12bc49540cb89e21d2c0c9808501951d2e27883528e7719a433588a687630e1c1d840538d8622bc361870100a622521acc17f0a69014e02986bb0d861b1427d89511276250c56783590d2e2b4449843598d86203c47389130d8a24ec38080eb01ce216441b85250a2a0744202835911920d7c1ee88770f1e1cd21eec2ed0cd6080c3e243598512258c041c35505be0b9439d40538d761b0c36284fb12a224ec48988e7159e020c2ac840f07ba27542ef85fb12621adc35c8405088a194c33b84f10a2a188c42c82c906ce03ac1ac80530d0e2322041c6c30d8a1aec4a8893b159e203448882ed0cd60f0c27d8ad11262111404184e1106e039c087846d0efe1e043c387d90fa61e543a5878b0e221d1c5398327011a04e409d831305760684012824d014e1bc2041c69308b61b1435d86c315a224c44a8893b159e203c48984fb15a620dc56385650a8a1a5c075885915ae01d404182e501812b5e0518ad585be0de2569c0e70d2d2b4636186c512761aec4ea8950959f12bc4ea893087bb0bb433584fb0ab2275449886b7088a12bc32786470cee252456785bd07ba1a5c341887701a603ac07387c10452216441b87d9000a1d2c0838326959f16541c789cf939e11aa566c31315971cbc12744638c7e118c2c54ac9888a11b250cc32f065a047c50c4ac78392075c29947018e022ae63618ab18d762542551c4ef09da1272520c66514811e8e20a840f07bd1c065518a2315622ae456287010d8621da380c2ed0cd60d940fd86c3106e075c3a0870111fd1d0626087c48e030bb44ce87410fa61f0c396873f0fb21e8c3a581fb0cd60f0c2708ac70ab21ae435b860f0cee1c044a44ac78aca150449884af0f892b1636188ae8e0319ac34184af121a08a44af85a9064e093c1288381084a0edc0cf80a905a21c02561c20903f621ca560c2ed13392ae65118abd15712afe218842f0d712af619c8abb83ae0dda55ccaa30e310fb617383ec956f19ec35b4ab582460552559c6c312612ac6551871914462abe0eb8232955b1e0c3e04aab8d86203a554c1d70e692a9e361891292db01cc060459f87f625b22ccc59f0c9216622f6c445093114de2f785ed128514ce29b83f90a651c16038870495472a8c5114aa58c6e18d45464aa381ce131427d8aa30e821d1c3e987950f861e1c23686350d052a8e1b284fb06220c5c17586370c7a190c17681fb00a611b42f6877f0fb21e2c35d88af10ee254433d83370d6e0cbc29c8541020e02344984aa18fe2028a54fc5db051d1b8e1c884c10dc52a7614281ec95370bbc1af8314838f020c0e381988d9b1f3436680089533042409d46f58f7e1bd254bc6770afa196a3b9c38b0c961a9435184ef0ee527be19b89ee952b26143954a8d8622269423644e38916121422684e28efb037c54643f38efa0fca549c20304a92a461108334951f15ac4798a570b112a3609f89a906212a2e1768326951319442414a8786ba) (ReplayFast.packedGroup 6 0x2cb25c5c1a502512e262438b8780760eba0f5c6530cae16bc2da85bb03d6090a57ec5610ace151457e4b858a3a289206ec05901ba04fa543c0df150d172e19c832d065e09042e54b6b8bc62daa5c1c6810246270a5c0c30106060e1a5bfc1ff05ae17ac54742f785ee0be43684b7b8cc20e845bd859a96fb19e426e854113592dee324865509112de630e86b496ef17bc5924b758596090a092c12508aa05925b9cb6f0d6d2dc62588ac88b9b17341fa4b6f8a8a2b5a1edc56307b615821b6c36d06d61b6a5b6c8f9077624aa5b5c56d16492da63b3839885fb0bf42248644857b0af415a824e96cf0b3c1bc4a2d85ea28b259cc2f5021a2ce25b2c7770ade1b525b0c54116c11cf618d8977072a081452542db8e7a0b6a486c0ad027d0d3626688f4833b067c0ce834c8f231e441cc47eb921a1faa5a3c56f168d2d8e2ba85b70b2d2c8e5958b2313912d8626a8560894f19f42534b5f8c22168a5aecb5d0daa1de602c877896bb07c4111824e96b715e42ce4b59810a00fa59cc36d06491d9659b8b390bd21d9248bc5e90bc216141f986df0892035c2374907922e006c00880190f7d1f6648387d88a671a9c35285df0cba23140738b49159e14ca5abcb5112852d5602e81b5027d2d4e3028b4e96a317fc5a7c9130036004400c801c969b08842d2408d8cd202325a5c2ef16212d262ef8601118a080c2994b4783ea1622287c6d90a1d2d16127802504a52d0e0318250968315cc2d34b3f8c02250a3acc38b071a196a004c0090eb11e4602c802d04a91b66236840708dd143e36c87910a1d2c8e1c1837f08dd1bde33e85b7164506ee37b81ba967b0bec0fa856f08c60fd259ccb370b1e0e4c3b2486b90d62ce259dc5e90eed2ce6008801b00321dc259bc5e10ada162259ac44709fa11b2599c39f0b6e1652598c589049e15a411085b0965f17e435447d980221f62596c58b0f421e7c4d7898f0626190c51e4b0b80222c2a567c1fb159d2cae0218041027510be21784a29653269425f4b278df61d12592c1ff0b11228e2e986228f73228c00d801100321ee2217c127085e127225fc4bf01c2141c23646258b5e16cc165862496470eec2ba89e50b5e0b2c31282430ba6078c2cb4b21858a188a58fc6db0ed60ee258ec67304522c722aac10f088a12fc39f87470f061c4c4c78554963b15ac2d345558fa615542364b0d80222c3258dc8e306252c662ef86a6837301740dc813e962f018c12a4b1580b20942062c4490212031214bc2d500fa0a5a587c011161d2c4e224846c9623039c18847378bd6294213ec0090e6e09f2587c01900361dba586c01b003222da585c01b00321e9a3ecc01b0fb12c263e985390d6d2c1e13b8980960b088c0f88250960707fc5264b018b36165c20b83ac95ff02641744ae183fe0952337c66f06452a1633b86190b5d29fe0d480cd026129e630c857b0bb90cae19c8a7906e60b7c3eb811f065529e6171873486570bfc195832f0cfe0d441428244946f0c1c570801893630c1c24280c906a525563de84b90f6d23be41d84cb127d23ae4ad892b097220c2473c2ed0fbe0c44471c9650e99238641d84cd1205237646e89b1104d237625a84cd105d23664698831099a23e2469c4cb098e209a250c49f094219f41df48cf8aee196a44ec307060a0ffa441c66112a9219617882f30da905d60ba821e9093106c20b848a908f1994520823f0f25209617f83508fff15b41fa47fb8ca60d4a3fcc6610b391fce0b483548fcb193432c848a8fc720f410188548fbf0bb419247d9803214323e9c675146d0076407801c8f9f20143e947bf90261f3a3dec7df0f7d1ee63f687bc8a1b1ffc28647b790021ee23d6c80b0f6d1e9e3f187ac8f2b20243d34793902e1e523b8c7e50f251dbe3f48770885b1fd43b74159885a0562202c7fb08091d7e3fc875e8713013c1c443c1885a0f021dec42d07790efe21683be877310941dc43b7884a0eda1dcc38107710ede1c083b6880b1fcc202401b80361012008c0110809006600c8404803b239c00e47d391ba00723e7c8eb00391efe412801c8f7b227400e47b991b200723dbc8e300391eb6423801c8f4f238400e479591de00723c9c86500391dc6441801c8edf233c00e475f91a600721ffc3ff00390e261c4801c87170e2c00e43f787ee00721c3c38700390e361c6801c8e1b1d7c38640958f260252004c79300111dae3df876a8ecb1f3c42446d18f9e1b423b0c7cf0f591cc63e787648e471d8439846458fa61912017c795005d1c0e3ca87708dff1ee43db46fb8f721e9a374c7b90edd07863ec81e0818b1f6406246458f7a19120f0c72303c1031638180c4812b1bfc04a46db8df60252017c6e9005d002636d800881970ffc0654a19867628624fcc04314f11e6600889f88be719dc2f9469781ce1b8a25dc4bb0f3110c62578696822b10c408a49db871a276a378c0410de1255e25e8956946f12c453f448d898a1232048c67d0121278e2978a3692b3113c5424159871205623c3c2ff0501008617a80208ddf0cdc4f1422f808a08ba118c04504611856214861487330dfc1cc46178852185a1cdc37f07350e5e1bf839680cf01040334065808201921dcc04707710ede02383b6822f010c08b41878862061a21fc6610ddd0eb61c383ac80f7012403d4079809201e2215c42b087d)) (q (ReplayFast.packedGroup 6 0x19ac176836314d515b62b68b6486670cf417382e10146047c19945a582362772252c1230d02134c4e141838b4a22f43f8818317ee2714341869705ce0b8446480a30d7a233425285e50a8a148c28986b90ba62c3234bc5a50d2e2aa4410469797ee27140c186970d0512964668973117e12bc25245e58fe222f44cb84a915fa2be42f2470f8cee301a2f2c8b9096a23020c1cbf70bca20840c18697898a277c45f45e58f860c6c3e589af0b4a001c43f836304120c3c18b864101d6162445f85df12e5001e19e82e3000d060e3e189770f9626bc2d288bd0fe2037c3b1820903f2082c43f82e3175622fc34b86a50c9a191c0c1831105da226c19b8aa683072eac45f80df0f8625dc0c185e511811a5e45e87ef116a22ec27d85230a2611b42398b0d0892111c1c98bcc8bcb2eac45f87c3063625dc3e08985117a1fbc45a88bb0d4a1a9c32386050bfa232458686970a7622e426a870f0bca23341d983bb1792231a3b1c7c3063625dc3e589af062e0c4c3b186410c8622fc2c4846d13fb177c4e945a590c6080c2d2882101be2fac46589fd118627145a686830f961f0c4d7897706360c5c18983630ec6190c43f88bf1692274c2364b4d90c6080c2d2882113fa230c5f588cb02fe12a426684c5097222e445f88c10cbe147c3b1844d17f2121c241856b0746231c07e80c702c92716334866517fd16964318b6f11722d3445f82030b4a231c60188cd138a226c5f588cb0ec60f7425484b5098e230446181d71749271633b8c050c9a19641808303116e03e446486c90d86230c46584dd1389301619c88bd0fe2172c196832f03a60884091837b11820b3c33484b51803093c5bec1890d05172e33f85ca8b4b218c2d28c04969b080c07586e28b4b2dbc3f885a1077e15ac33388b904062d3446185a50f821f2c3e189850e4625dc18d8b7d0bea23045ea83b51136168c33d860f0d692d362b5866716de22e410184c70d8a1a0c46587c10f961f0c4c28723063617d41c88bd5117e226c3b183390cf62d3417587c496df2dbc5f9476386c62eac43f46cd8d9a1d8c1cb4b858e4e16225b7c4e103ae22f43f88b8506c60d9c43f88cb175622fc0758c010ace158421e88c916de1af44664c01975622fc27d8431180130164668c038d7a23225c2c8c9170a231c5f588cb09c2075c10188bd0fe21af4466867718061d144be8c050b12190431987c5094a12bc45f851f15fa301e30f86b4980b177c4b988bf01d61a9c27d84310949300e33b81d7040622f43f88317020a0c3c069889b05d60ce42e5837b0176055a5c2cbeb119613840eb8203117a15ac60188bf170a2fe4328844f119225cc58686bd0ba61ad44664c038cce080c075831712ca1f0c34184af1803232435e8bff894a233210ec33b04392ff619d811f02a92fee0ab81a502a52fe632f851f090e120c069838f12f20c5a5fbcbeb11952df626b8bf70a8219e424e45a58cce1a0c51d84b5117e2df446042b1856a0ac42d24bf78886113445f80eb072213042374bf5861e19042c54bf183f21b524ecc39113b12fbe2ba865d0b292e86101858e96e707340de80a28e2315d44f28b7515ed14ce32e86a48307111433484c5117a1fc45b884bf09f6060c46186830f961f0c4d786ed063614cc09c8863020e043c171889b066e27bc4cb837c8e1f22f43f883630e1e1a9443f85630c8e10f45b9470f8362075c5f788211136275446084b9021e037c09c870f0e221e0c4bb8ba10d4a191c32f8b09117d2e8627d8ba116e222fa39ac1c90e692fbe33d86b50d6e2fbc4658bf117e727f44614bf1917a1fc429e855b03a2265c35388430c3a0d8c586860510fd2eae32f8baa97df2b4c0e886c511852f4633d837706ea2f440c34bed8cba1a8a5c1c3bb17050586330816097d71b0c4644be982d613e25f3c1ff17c72f8c0b14be5937e16a25f1c31b12dd26ae258810f05da039c4d58b109303089c111898097c3093409d4129835a04a25efc38f09052f760f7859a97b7260c4c283270b4e041c1d984a297b304ec06b80e50da12f5e328848897ab19cc114882b078a169a3c2c6fb0f0929c6538831697a704ac19a45358a6a0c3a5e8c1a70d6d2cb61c88b2c969b1ad4196860f16992f3e101824e979b171c4ba4bcb806200e41374bc98cda184c5374bc7871e161a5c7c3010cfe08fc19a4697899a0e4434b81f9147a18fc2238b8e974b113432f851f0ac2120c243853b00761a8438d8ba5075d2f16251849d035a031c09443ad875a16525e0c68917812cee22284948bc3178459d4bc3889a120a5e0c68b13912efe083849e977b18fc2d14bbb81f2122401a815297730e8c14a4bb781be1c525dac20302c5288e51186b4875b00f41d64bb385da039c2aa8b1093271b7c3b3410585da264a07fc0ff001a04124e5c327139604ea3c6c507088a11b424a89770f192ec616b8b16975f238c1934bad8e5e2c5a596c0e716592eae35186a50bfa2e825d4c7cb0dda1c525d0c8bd0a2e2e825d3c211042e10025d2c8bd0bf217fc5864ba38aea16ca5d0c52916192e7e26f8488973b0b2c35a4b9b8c6a111422485a717331b443b483b697270b1c5c94b9784160c4a001c30500052e56183816d06a52e4e0f4828e954f2a9c1bd4b9185fe0cba5c7c9170b0d2cb61018b2d0c8218fc50b8312971b043c09c4b2d8406) (ReplayFast.packedGroup 6 0x14b454289c297a32f445024c9182d21532647c04b191d1df631b877c991f01344f649a983f626a2646c85d16be0d8c2fe8898991724fc293885c9913146c3ec4c87833e04f2642c5750426166a641c6a3127931ce5618acf10bd04a6094849c98a7113464049139226314a1f6c91307d930e64898c38817b244c05e433392260cca602c9131809270e48989c28613244c1844aed92262bb2366c9130d992dce4898b728b97244c2e540119226004200cc913003128de4898a368faf244c3eb40839226020a00dc91300350cae489832a95af244c56b4a19922628623b9c9130ee5265e48989968147244c05141938c6618dc35189e10bbe251c1018c5882fb064c0cc84f102f92bae04382a915d600e40cc474b92261d2c00c8011080a1d62261c4c318e62c42607c5b9181d31ce4d28c72970f120c01d84868e37120c243871b170d303e2ba8aa90e0a303a63fc9af162126a631b80e718fe18d42618c308e2b26a438a49718c6618dc241848701a60e3c4b84c8189a2220a63fc9a506252fbe1d28bee94af295c2c547858c6e1e1412a4c7d890e00ec5c04c7b961a253a63cc3a1090931de4968601111926a64d4831298eb14b428b8529109918362be8655077613440b289ad085e012c276860c97bb1f0c4bb87cb135e18d431b80e7147a0c4c1c78bdc98e70e4451e4c71898a1a0a55fc31b1499246e1b1897a9227244c55f891a98df1b7c3b64c6d81aa038c36f4c6b876a12524c0c981064d30561968c1513d931a61018c3298cf15bc0f0424383d2090a3bec1b70ef931960fd8316948f1a045234c6380ca1bd436d4c6184520c8262fc1fb14f519be17a866e934713041c889a30d053176101825098b7265454340c381860c9a62cc0550b110d161a2874498af0be4084832698ab080c02a8bb498a714bc28d801a92371af448d4c518442305a52aca551109313e526820900a931360cf81389897248407388328653003c00b81430201091e161824686430ca431b832098931b0c4a84c47935204e2622c31b1769310e32086330645310635e894e841b08dc10649b3936621da61fc93d187b1b244a74a318422180c5184c398bf630e261dc2ed14e530e6301801a986f1a8c20d86a48cdf0dbc3374c358a2e14a43dc4c338d2e0c4a3b1c0e7172e1d8c1894c3181ce11b2617c0e50e792c4e06b8b12985b062458b4c2b8a4e1a923f2c3ab0fc930a61c884c10fdd282e50587ca984f05c40cb4c2580ba04f23d9c0950f650a36146835095371f2c3e189af14eb25dc53a499186ca17bc10486871536264434e4c2382e20d4a60ec5d706a1302e10081f30da92a762a084d70ac10836182857d041a2a725eac2030ad60bb43398229064e1d343a7831b0dce1bec5ea858a97e715ac339822914ee2c9c2d34b9b8a0e03ac22284ab15192bf60b884f88f33197c28b86a087070e0c57e460d8c921e620b9c68102e5031606b80c48c0f181c1fd860c95fb18fc5cd4981808a26024b0c67312c11ec63d88afc977b19c45de48d7866e235a3ccc65518151b3619b8c0486ff0dfc366442f8d0210ba382c7050f3105ce26c8172955316e4554426b866e09aa388c5b70e212a1e1778a86818b0be406244eb8cc213aa5a9c67b17e5294e3408a52966715d4599408d895e02325a8cb3f1129211e4238a5894b71a0452d4b2f8cba2cba59fc5fd16a52c3e2fc8b50961b2cfc44a4a858af62a12444c889161d22f645e8b0c8b5b01342d64159809e05621e0c04f07810efe02783be97f706640ca808502da1e4a5afc91b002230721f9c44708921b7c3b683f3076e2d7a58dc2ed01ce2c6c19347858e5e0c3a256c56b088a0ed425683910b4e1e1423741318c8e193c58040b997f604c203dc0b900f50d5e144835698430e842444c1f8bfa1a8a60ec91b003600643c940818bfa1a9a019c081001a00f4019829905420d4c0608421031e05ea5dec783130a2ef424c4c1b8c9e191c2cb4c19847a19fc5d14c1785fe0cb25e3c5df178d305634081a891af19fc11e85bb182a235a382c5bd0e09305632b864f14bd13ae1d085bd09d52e8e2dc8ba2982717e4351476383f21d8a608c4bf10b509ae377823905c23044019826a877b013c1de4c11813601e43774aed95da028a607c0bb00f209ba606c2ff17e5302e24184870076031c1c64c098a5e1a9a603c659093929361048a4c980b0dd41bb82e116e5300e2be82370b612ffe2b58a44886b10d41e64987930e168a5d5c3fb175529b62f5820914da058a5fcc30302552fde2448487082a0eba198c04b009a0cc25f9c239065917662ec865a846b0c0411a4be188a2031c2454bcd86be0d6c44b41a9819a06a25e4c21504e52eae2018530974b175c14741a9835204aa1eac5b107aa16d25c2c0f709be12125b7c53d0d6d08fe180823f06612d960a8803102a916b62d683be969b00d41d84b4986020e22596c4c3165902ee13580bb04dd2c2e07580df1059296e1818a5a955315d410a820f071216ca426c84d16152a9e3648a6b8d7a24fa05ec1a3017927161b083488613006c18440c988ae032427c49c38032004407e491783f62182460c2ed0cd61f12184c019002210141848758917703ac21848b597c20c9a3f8c20305e6035418947ef88de18fc2c347638b0a245c223846e8d2f18dc3208b850d05060e0c18bf28bcb)))) (q (q (ReplayFast.packedGroup 6 0x22ea650c52f16bd07a60f48ca0994b010c023849a8517012414541e9866a07a41a84ca38a360652650c33506a20b1c1224ac98a0e03ac5644bf98306231258fc425163d290607b8a40847f19fc11f47cd87220c6c4bb87cd1491290607780f50a1902ee33380bb182229045fc89d512712fe605d8ca292e31ce43dccbf90d6d17462a385d08cc7082444743ab8246134c2528bbb0711064e3268657047a064c4b840bb875619a465080bb13aa1c6a05dc3ab194219ac05d8663194a1cec40f854109ae075c35985650ac2186420785130f71329665083ab0cd202ec4ea8bd1105d328633580bb194232945e883aa994f00ec2cd4ca597de22a2650c831193f1b2441b4bd1867229666478bd08f7b004400d87bc852b198414a43ab8cca296405d883b102e19a449a81230756325e19c8afd048227b24fbc4d713ed0eae33280bb10762ba452c429587560a52607c23d06652fe62a580a296b30eac10b87f895fb074c0e080a295db153435c4ab382462e4252dc0f516b11b5e26986d68f7b00643de4a1982a2055c090807301451eb6008801900361e52065c0cb15f91c1644785fd134d056630f81588c6f18042ce433186622862261c60f0a721ae2034c06902ad0a2e03a80a284d70cec11e89ec832716e438240bb8cc61eb405d8193051630420c9c13303261eb405d89d50cc62acc39d40bb8cca02ec092cc4912a502ee33280bb125229640928a40817719940c98a59066e198c520823d182e23340998669126a205c46b826b0176251c48186350c6e130a135c81706ba1b3442e40bb866e08f452d88d70b72303c554826b017619345764ab3847a0cdc35b89ed065a15145fc48ad899e07442908af8869b13141a6471b956624ca0acc5b502b216c21eac6190af60f52306c6190af616d2092c6650cd224d440b87ad0326198c28f865f099e11343068bc3170e2d5c2be8387024a1c6a3d6c1930cc6327c333866b192e22b419b823517a2004c00587ac992f19ac64f81931942325c4544ca18326327c64b866b17dd325e11e833713da012c5e84c7d8bf21672608c6670cd224ba5f7c6c9115d2f762a386b687a3121c1e8848a96af16e42ba86eb12e2196a5a4c529134d2ca617f833492e308f41868ba2908f146c35247b78a521e1628b8b5e861b0c0c5a441938cca064c43d866910de27540c9830c8c671b0c4a144bb8d8624920c9c193097618cc4ea86c3192d18ce55c81938976064c3db86690f0a275433486330c6e24b442382030a46274448e80e706261d144be8b190b111ede25d81930cca18d4319863712a6251c3348203126a1edc49480e7098a2d5a3dbc51f0cbe1134267897083271edc0c949a986ba216a3dbc6690f0a1edc4ea88478cd2199c331873b125e28145b786190c491ede32e852319351e164ea89328c4b004400c801b0f6d064e33289530cba30ac42e86251206018c4238193113207ec3c282d712a1211e1b189e11131189652085750cd224d452c866309aa16dc4f283bb024a189442385f917dd183628f844d099e196c63e8bc2897718d431b860d01ce13144d484bb0d8a214c2858367151912ee30684c501ce18d431986370976329425d89a90c1a039c31a86370d9226cc42c8b29062512ee64f866b0cd2199c33184bb127224ac454893d0cba281435b86190a8e30dc4d3c0190022006c3e744bb935218345ee86c90c6a216447f84bf134e12ea5eecca30b0226a430684c501ce18d431b85750b6e2f7413a8507097e2a343c48363135e0c4c0f786c918f62d8c32e894e97bb18d43e18bdd12ee197460849a99352280436289a9994226a430684c501ce18d43198637194b24f449b820316ad328661e89a90c1a131407386350c6618dc364894313662d5e18987470e8a263c4be8c3113fa16224d4c60d0cce2d5c49c893d0aea197465089e10d4a16dc44784fb135223e25abcc3d0b02197435186a50bf2146c3648b569947199c64c4ca18cba278435186a5186e17e428d84050032004400d8219070e166a64fc66513ed320e00882188c1b183448f87158d922492306c60d0e2a280261fc3ab074e271e202877d8032006c1c347158d8a18363068c3f0c6618dc32f89c70e2a214c49b80df04060c4c3a2897d0b12177c64147158cbe271c3be86c910b2037c31b88ff13661c523bec6670efa326636489489387006400d80110f591df6265865f138e18dc3be844d09a2059408386c91366216406f81b7188e0c4a3bec6690d9224c2306c60d193230fc33586690cce198c64f84cb13861df264fcc9d0cc224e449588a90aea1134502865b0d6e186418183010a8e00443e7477d8cc219ac33486670d9224c422689490cc615d432d88ff115e216417f806311920d743be4c9d8cc214a464dc5ff0d41320630c8a04938719a4333813313861b244a485750b6e05844988b0f089a145c64049c3927224ac2268c810a2e270a64cc661138e30fa306c6650c1a24a2646c7270b151836332893f0c1a23be36289528c1b19943348935026623bc49f8a4114b2198c32f860d1206018c646877d138e2172646c65f138e1a9461b86a30a2e3232306c65f089a183426883bb0cb6049421783010a2e2e1c3c94599874e180c2cc4c978cd224c264ac3a3090910b600d842c99270bfc32d49c387761344226865f074232042db84890a52) (q (ReplayFast.packedGroup 6 0xec2077c0ef01ea034c28687710e4a12f45de41dd821e039c17680bb0efe1e244c18783135e1bb461d83270bda0c4c09d8139189a0aec45a8025014e1bc404a83b50e5207725fbc0bb05de1a341fa411d88aa04742514b078d1a0d2402b815b02ba2c1a05ccbf70912003405c4c918d4a193432383531846324435b4117864e0c8c0cf81169a5f265c3d845d98bb21ad2696c6b716f215643d84a898c8e2a225c5c141018e2e2a695cd05061d1df632c8cf6873b0e8c1ce877c95a7331c2de8c590dd6083c1c449a995a626a2672c10f19c925fe526897f1a452f662e9824d880a006c0088019070e0e2c24141dd849a077258fc2d904a5295e0fd824e893315ac1c88a5710550ee608784b90cd6080c5de868301aa038c3e087c313061e0c18d8327044608a436887690772126431f85891962162a113c10f088a1f043c184990fa61f2c3768983064e29cc1118229044e068458f83b900ba2f643b44bbd8cd6265453b498185ea2ce44c04987817615ac4c38bb48987043c3c18bbd0986126a1e2ca770e8a25f437382030ad62fcc41583c50b1525e64bc8314817300d405c4d2986a233f435a463b85fe18ea693c67b06592b2e0fd82ed04522b2c3ba42818c9a0a02692c1fb0f89348e177820906b60c3a690c28901060ab268fcb7305060d5268ec9650f86346268dc4cd0d05346626586829a2f12e43414d158c0617ec00c46298c5223ca689c72311e534461fc84030c1127c625a868293b327c44ec4d0f895e11140468495022231ba686c4cd0f89342e5568682817302e40a9415984760562643c229180129160f181e706591ece3348a448337066c643461588521ecc30a4c478d461a9428b8b3e97e317ec6644be9988e25ea57cc4cf15f1152620d860a8a07082c5f844fd8a922fa2234c23116de1adc51b89cc85f7140c27e846905f5284634187c312ee0c6c50849bf937e1a0a684c4fb0861341e4b287c3017631c2528c20914a1332e2818cca9a0b0bb4177889a98532c3c4a14a11872230a450884729a07029403347278d061c9c6144d01841233fe34b87c499f333e43524cfd8bb60b243114cf7880a33da67dc44708d933e64ea8679186e1e042984cf780321d6267ac85b0a4a24f23a5c3510d6e1ad461b86a50a8e176c00d874a99e706ac27a854c99e3109c6764c4d83363132677c0e719a612c40878c4699db109459d8908939b13d44e64ceb8bb62e4a13fc27f18cd0bee1c2858a84f30bec13c8056875b0eb42cb4c8d872213043f7c9a306161fba5c3c64119190fc61f887c0845b0c8c192822d045627e24e3cb8709060e744e34a7181be29c2674c3070711339e5c9833499cb037c4734cc7874216f45078cc716f5325607c8c9499c700f41c34685889e30fc24280f907161a1400d4ce1820a238c3c54cdf81f20072034c0f900d13376295851906ad336e03b806d17ed330e18d8b24808b011c02285a697cf24cc091883888b3034422c47598022006c3ac428b85160f82284c7290a12045a1f9c44507e500ce1fc8032977f19cc5df4b578cce2f9a3c6c0bb0f192b263308b56956719cc66144ab89562b22518c67b06611c262dd870892e31a0455946858cc228c231ac40f08221a9a1f9c63507e500ce04c80328a1f1a14287456d8cf225c21c2c3850ad91e36255878c96af19fc5ab43ab889a0eaa5fdc00317f5239e05d88e68f8b02ec3e24bff8cea2ffa198c33b0661303e33f8c0e8e1313643844a8f84062a3a256c67109592c6e05d8b1a998b15d46624b1f808e2c7a5dcc4df17712e0e2688b8288ef198423b41938ca6064a559c33915650f5633b83d4990b16e46424a318af228c23efc0bb0fbd2b462a98ad09693147c5a44c7d8cba31f266cc67b1651183633b860c98f7160463d43af88320eba121c2c7048511c631f847099af13ec2384a7d8cba29f2345c2f3062118ee33f832c8a1f1a24345863b0a1d33564b289770ec5334e1768b1099a317fc444442d8032004421642318a46181435341df83be08c254ac06304a501060238041008a2a541294ccf80e6055a1c0c381070a168a64dc445095e11b252fc67f14bd29f62978c9a8a1f143c53e4ccd8eae0da2155c5fd05120aaa613c51b184d332e1c98472999315dc2cb46a98c0a1aa253ac96514e91cc6398839895a3132c568882c998f03e44ed4c7d8aee31f2662c5b9195d2e265c48bc28f9b12f43e641dd83ba08c250bc0ed072a285c5cb49a581da0e545cb89a508e52e5e0768b9698430c146104989860e26221abc30702da0d5c00c4bbf845216a44d083b3177d330e1148afa9973081465c4cc18f1615ac3a68965063629dc233858a8def197437b4a5b80de296a603c653180d2d2628b8b4897ff08a45ff4cbf81d625ea1d7c037075d31be63783b8994705c46514cbd8b6616bc0f18b749977107c0454cb9872a162a65bc8910722221265ac209062d296e1d2821714b51ba637487c693bb277407c8388843b08f433f85b91552087262cc07707cb0e842de83e48c7b18f431c8c58952b2a542d44cb38aee177222cc4f708b132c6204837e9843197c32d4a538cc230820f4c2ff03d10c3632c830d14a532be32e859a995b254452688988f1b03ac3c64269847209a2392c0f5195908be3688725045d32b607787ce9957146c4d3496992ca25dc4b44ca98a0e) (ReplayFast.packedGroup 6 0x6020bec5b30301027e2d78180813b168431040978af60602027c575030101362d083c0809716842e040498b4216fa00ac5a1077d004e2d085c2800b001439b400b85da266c1048344800b002c0098015000a1e9c230804f009a0124176880f0d7a1e4c3068181009617f42fc87e910120d8c627404b8d4e0054009800b13fe201428f850d09f600143d3880f0d7a1e4c45d89d51001012600a800b0026012443a85130a461012024c8170016004c00a80050f4e1184335809f013a025c40786c9100a1a9432686470cbe143402486830f9626bc65f835d06c62a843b7846906a5012625484af0fda2002002c0150016004c43a80050016149c409801500261484029850c800b025c00a800b00260744002804907f2215c3c9853d0ac2158c21584db09c20402024c04b00921014118873680970124040873680931cdc40786a70bbe00540058013009222dc3f481d1000a1af43c98a1f0d4a1434080865d153a0d6c4048801095e3402024c7e903a20014230866b002a002c0098aab10261a9c50f86a50bbe1434080864d0cba202410489a30fea289460e8608800b025c005800507f62aac409808101160662002c7371272065404e801311fa1bc42b1817d08c20c6404b804d0092012c3538413054a0a9c00283db06fa09b419f49399272027404b800b00262aac40986a7197605f249cc09f002a0a3c1a8864d18561cda497c37906ee0b8c19f47ed809e012c3f64413882610aa491cc010152094247ec199032a021c0b88404918f0d4c50f89cc9057018c41547ed8c8e192c25144618fda118433d8816901712cc3e24461802a002c0098875101e1af43f6804d00961184326833488c3005400580130f26202c286873708c21fb46158c8f13aa1e9c05d82ef06722554449c35d15b5202e00a800b0026202c43ac9ff0f9d202e3f6804d0096202c4f6481790ae205a405c7370fda0ce440588578d7a203a405c51f0cbe005400580130f261a8450f8a05158e2dbc2e980fd0cb2212420247379556204a230c7ed013e027404b8aa108c2012c0268b2888c31fb4323804b009a027404b809f1542336440b801308c21aec40986a50eba1fea230c7ed013a025c04f8aa108c2191c025804d19b2205c61586bb102511863f6804b009a027404b809f1542336440b80150016004c35f87ce8303326449c8461112634e44a589d90462191c39b86a7129217f40c04737993224e423088931a72252c4ec865f124613ec2938857117621d2230cd3b08c21cdc69f892301d6215c64c89390f3b149c29944619a7e248c4a08973128234ec10487371a7e248c075885701a6326449c846103ae02ec29389e30d4e06540cc86a50bbe191c3ce84e1118d1e7664c893908c2075c40585670ac202dc27a81ab0146270c5bc85508e6f34ec541892f0f3a34fc49189410412252439b88fd1a12326449c846109c2252435e894d03ae202c5128a291a5e2dbc5bc89c295072a0c4918d3b08c2326449c81d70a3e2a746a0894c95071e744b98940947f1304460497388c2326449c84d7041202ec4a485eb0d7a253451f88c7934623f23cec79d10eb24bc4a486bd193224e44ea894c8f3b1e744918d3b08c2326449c84dd03ae147c4b985610bfe17e44a489c30d7a14f44a6479d8f3a21d40fd8c991272231c18b836506c630ec4a5852710ad231e2578d46916b07ec460483584be27b23cec461067a326455d89388dcb17bc372879d13391a2635a86b70a1e2a7c1a8862786aa0c1c4e6450f802e0c144e6835288c3252423086c3129511862308d431245118669d86270a66189c46389411a0e326449c8835098a039c4a486a70bbe30cc104889313b208c4323818193862dbc45a40c592ee118432286890a1e25d40c080c4918f25043138d07106a131407386a70bbe17f466e4627906a341c64c89390a4e215c54388c70a46144c4e18a830c9a0a3434f864909f6131407380bb1a621a0c31387490bba0d8c1448892950720d46838a831282131407389d90d46224c2ef8c6e9507326449c865d1505341e68388349a8f02ec4ca4d458d061f2c3e189af14ea27f4619496986ce142c4b44d439932277c49c4d418d7a252269fcc99127234e44ef894a9a7b13ec2994d3b9a72252a4eccc991272307c11889d89a731b0c4a449d993b21a9252eca5d092d2ad603b8123156a27bc57e4d3786561e1c57e4d3595fa0caa699c47d0902055a698c7330d4619343238d289a5b209419f4cdd912631be1048c3298b30e6c015802d062918de1098636828f2bf40a389ee989b137c62c427380ee0cf41394c3b86ca14cc4a54ab589b22ad2612c18b1a3d2f2620b860a96b70bbc1af830e8f7319e43dc4a7199ba06524dbc6971a190ab617782091a1901b60368bc8831b2dcc68f8283031a0ab2264c4c900c629c23bcc65f136d076e16b87788137026c05081da9507148c2898c131385298e4de849e836b06d461241b3821a06cc09c4a3f8a8219e440581d7153a15943c0840f1a5a270a506c64f0d6d276628989c28e6f276439b49dd8cf21ad245ac6bd12991e2668f81968eff30e45ad410b892e12540858c6e8987199c1da84c28d170e8454140d581aa1a2a3b8c0770b7609ba394c575147d1a0603b84d306761a0409184a5141a27740a947258296050c25146f189ea298a01bc0370832))) (q (q (ReplayFast.packedGroup 6 0x269c28d8195038e05ac163469586f216bc16788f28bef2f444548a0701a603ac42981c913c6328c4d385a10b5d172616b8a568933047c4f642b1823e028a054cabf0f4901862c089b310ee24444068061165a0ac2030c8770ad616044d98911101a018450383c50e7e1d144c186e712fa32e450c406190ee16044d98911101a036c03080a9020a1cfc4ff874480c308a42b582ed01762f541c884990b1601843cb87a113062614391878b17fe23cc0cf82b30dfa045a054c0ed10ee08a42b582ed0b0226cc05d8911101a2894373897d0df623cc62e8a19176a162c2318ab3052602a43a685c90812191403286950de61d842fb4a2581da21dc2b58581136602ec488880d0e9e1f1c50c872d0636162c2338682943308a417680bb064e1e2c0cf88f318ba0acc0548c6293ff21dc4c1878b130a2acc15f822905da02ec193819f0ad616044d98911101a2394373897d11e631745da858b08c602a42e4840907ea2f0430a42b1845215ac17680bb01ce2c6c5038bf3159a043c086873f0e8a0edc4c286e70eda0ac462e805d0dc127f61bb8375038212824fdc2e712d927961b28003112926c606689b093b70efc0d48ce693b30efc19a49c3889a101432d49c1860a0c1c00e49b192a225cc35f834b8cbe0d2c49d49978a52145c5a749739572253a066c0cd119100160028ab492c7001469b4147800a051a4aac00518491ee600287b8831b00140c64789800a1e224a6c0051a4125260028d1e873b00141ce4939800a338a463c00515a51d660028758913b00146634685800a1a1239bc0050e6d032e00280ca9093001457e47d7800a2862384c0050e1115b6002856c87db00141f640bd800a02f2199c00506651ec60028c048d9b00143664781800a2dca392c0051701181e0028ba68b8700143d845b3800a170a2aec0051139128600287d6870f00141c3438d800a0e321ffc00507fd100600289fa87ef0014200438b800a0e2a041c00501050d3e00283f68657001425042c9800a0caa163c00515ad061e0028186853b00144cb41ab800a276a051c005014503360808733019a0d441aa864d0ca6196418283070d6e00744e684f501f621245a740cd819a1ae435b818b8c761182066c005019a040414e873309ea06ac5a7841b082e0b1c4d88485139a062c07b82c8858f00140668101053a06ac16384dd0aba0b261bb894906f10b1e080829d09ea0d3c49d8cf30cf211344ee880f058e1a2454f8a1f0b66198430342c7967e0ca214ec7330ff60d4c35a82c70c9a0c143528a9f129e0a7456f42c788361e045a7429d853a0a0c1634101800a249406688c710b22e54080894f00a60b24001801d010a1e240b487d712c62b7a164c005129e1b1449d81d10e660ddc1bc860b083e10440cb81990ace158c0d5814b129104060028b95115e19ac49285df0e6624e444a89550a661a944a689430c121934323864b13ba082420f8351101e2a7c4d182c9001e23fc5b983bb06ee0664392810092ab106c28d8b4e929b00143998533192218240e8841f0c6a0ddc1bc81990ace158c0a5854512930fb419f4939800a000c59f801d02e2146c0428788918f0334457817f01d6231c1b38363129e22545868949126212bc5de88770f1e280c49c84fb0a0e1a9449d8281058d231e0bf82ed0cd632fc4b287c3118e253c4a4894b926212bc34149498cf226ec3448547167d231e3a5893113aa2b7a3a5c0eb0a1612bc2228a8c819b087c06682910e96253c55b84f516a11d2e41280cd053a1e1c56f82c7800a265c1bc40cd858e087c41282ff183a2e4c66c81a913aa24ec06683298d8a253a066c005043e209417f8c1d1726336406682c7035219ec60b89bb101e1d2c35a8689118e151c30d869f153e2dcc5a7832914690b1e00282ff0672349c60e882517260b1c69a494186c22c1a49cc911101a0cf441b80e103ba2dc247ec1ff1345235e186812306722d9245bc3b71681228e1b18c64855b0d6c156487586b60bbc0fd8d0c80670014207841b010a05a40c787d715d60abc141834f0066028a42bc0df06ce25ea094c1290945205e4fe84728b43168469848138b422c8231dc5a119f9060631d818082b305640c047298e520602407c5a11a511dc63b8818090131684451480598060602400ca5f03011fd660c81808fdb33140c0421d843a06020f4c5a103d11fa665e81808def1bdc0c047a79706060211fc23f03011cde60781808e231684608470f938206020c9c19303011c2664b81808de332040c043d587aa0602306c60d030119fe56481808cfb32140c046778e120602135c26b0301091e2d0824687fb0ff40c0462391ae0602253c4a703010836106818082e705cc0c046219746060230fcaa90301186e38781808c332bdc0c045f3971e06022e5c711030107ae0f581808b87172c0c045c196da06022dfcb33030116ee5b181808b732cc40c045b794f206022daca85030116ce54b8180887f10fc0c04091812206022d8c9e5030116be2f9818082cb05940c042418482060211dc23b030108de11b818087770eec0c045ab8b5606022bec61f030115ee30c81808aeb186c0c044698afa060211ec23d0301118633b8180880b19f40c043db8b7206021e0c5bb03010efe33f8180868b16dc0c042458b420912153c5a10c4509262d08248854b16d40c042318b62) (ReplayFast.packedGroup 6 0x99c1c783a90a5a214c1b18ac1118234343a284b9154e1b9c4be85b6873b089443881fb1152197c05d8b49134e0e7449b83a9071e11e21d4c2ed1062116c40188db07520f0c1dc892b09a22f0a1d4c8d909c6034c5de439d9062197c2ff85bf127623e446c82d706ff30b43414225915224ec55388310176287c429836301be25ec3a2896512fa1f0c34188310952236447584cd097211341ce8225149a194437e4225878217042da40b9911e02e41128870817b0cdc1ba821f06ee0b8405e422592760cdc52c8aa6817320c405d80b905d6196417f83010606230c3e78a0910ea25943e1868311d6287c42988f9074628243a2897d0dce1cfc4c28755003e07ec32f845b0176123c268839d091200e463e8937044a16dc49d4225891e200c49f842f0d1a0ecc2e0856b0bea058c2d385a30be20894357837f02ba271205cc0b912750e7632f839c817307ec418865f01760b5c05c874512ca1b9c3e18b170d7a1a0c47c893f095223ac33d844d0bb20e765a489c680e7091449e809b075224ec19c807310e2223c05d80b90e8a25941ce86e712fa1f0c52685c90d0624dc1108aa7095219ec196865906020c0c14a87ce8173197c50480b911860bac35186a5183a2d221d4c8a9127a026c122807310e203bc1cec65f0d4a11ec5a440ef85da091444781fb127a026c32f80bb1006242c11480ef0b92093c16a82d101721cfc4c1898512be0c9c0cf86e10fb61b2c3578ab3035b30a435140ef8e5a259405cc0ef133901ce44780bb00e60e3c05c89a7187e0e741d48419081a24dc10481ad115211e6133893a835b23e41c7872508f215ac2fa81ad0f2e1e7c495895d130a1c0c1da85a3079218ac49d44798e6e16cc0e9896c817302e423d426785da08242f5858f0f4226bc4cd80ef86c603ba05cc073111e099c45480b906c6214c29680f70dae07240cc8195165e0ebc53f80771441099e133865f08fe11e423e8577052a1c9432d867b0a9d11fe23c847d09020cf466d8d3310921c842a742679276099c2e98a0514d5099e32f86a08173223c32f86510d42223c328847f00e611e423e8481111e194418c833d0cbe24ec5538721109215b4699837b0172098c1338cc88e43028430e89dd15d901ce447807313a11bf6275893680e72d24039847b927616bc5534073969214b4429836300e622a423d86fd0cbe194423f895d089a122406980f101f225ec3e7874512fa1c8449b8a4d12751c861078c7c8ca3177c2fc800b126d11fe296885306c62d242758937001617ac49d447b89521bf2039c33d00e611fc0a3837b07da047c41a814c80e701cc32f848901e203e43e7833d13d2047c0a0847587da0dea039c33d0cb2194423a847b0e42055c03983308e43194432c81d306611c1626f88c68dfb02ec34187cb135e0bb4460899b03de31f449b468190920552331c469077e0c0432d4245813624f41228b4913a1091632f8c1e835b1a0400a84a481df287c429409b813621c4077891f098a039c05d893d18e21f2c4d782450626123417581ac848b026c4388245127912363e189d314e906b62ef8c69126e18042fc85ff111e269c50488a31186308c429409b81de247c49e893b035a22a404d8aa683bb1834669409b898a039c05d88031216026c49581dd16e213ec35286470d6e14e43e98aad18e1026e07380bb0c1a25ec50381ef049604cc33c89dd0d6e152c2a383ed091a0de430e809b134e1d845178663126d123617684c501ce02ec40188db12160de40d8878110a60d8c44789e1126e31c43e587c3135e1bb44bb831b19aa281c5cb848d027232340fc810f021224ac36887b90de6340a0d6c93d0dfa0b840d646fd866e0dd2306c9650f8631c20d6c6cd066e24ec1f68aa7156e06b44f6860d047903be41880ef0bee21c2306ca0513ae0a9c404864d17561a822fbc9e707da070411945b1932a32fa2a7caa7127510e61b18cb481df24ec49e80ef048b080c0fd893713c2223a077c24b1062247c05d893d0d7a24fc37e87cb0d06153c390867901de0ce40918a4713da19641808b9d048a05ca077c91f017620c437e87cb0d061c842a788a901de214c0758a070e8a1b9c21c893713c2223c2e48221045216c221cc91f0dfa1e8405d87cb0d061304257885301d6281c3a286e70bee153c33c872109521ea4382861b0f721adc2a389a70872183420b84150d4d1c16479862d1565183630d85c10f7201d41f045f787f6100c5d58b2f126e16dc38286a68b6f172452682210b821832077c8a90176247c41886fd0f961a0c2a78679039203bc2db89370ba3197460945b7915216dc3a286e70d2916de20183fb11520bb425784c10dfa1e8412585f7140e0c3c461846706b617d438280970af617042db8243054903be05d891f10621bf43e586830a9e1e843b089370ba2281c3a286e70ec224dc07788308ec3197453e8cab0d4903be0e4891f01761bf43e586830e42153c25784c109521e8407782d7149a17ac12a861b0b82163c02887b9071e0f8405f837881df02ec48f86fd0f961a0c2a78679095e130425487a10496223c3b080ef12261a9c35285df0c0a1c1432581630a8e170424e47618cf2278c5ee89a68ba319e425784c10952034c23389e30bea269c2e085d08dfb26bc39185f711860bbc5048313111e034c075885317a207244f188a90d2a)) (q (ReplayFast.packedGroup 6 0xfc2454c4b50f89073e0e780a29143144c26d87d8913b1504039c40f00e5223e26d86a0910f05740af878490e3147424e486987761712429c40507762a8a0c5c6b706a2062c35c484b838a076405148358452018c4158a95160a07f416882d50e9520c60e88378905319e428e86b6900712e448e47f78742126c5c247db8672075c3e7c8d7148d1b5e2278511110506be06f86d682cf19e446740a182f60d440508ba4823304640b381ae8f6b197464e822f0aab2cbc67b447981760bbc188873f13062ce42aa8a7319de26ac1b581bb814e06ea003c00708f11e7e0038a18818b001c06245e1800e17823cec00713011e2e003894085f7001c17d4785800e25d2116c00704590e16003838487e7001c1f94763800e1d8a38fc0070e3d0db6003836c8377001c0dd4777800e27223b2c0070ec91d860038b228dc3001c37046f9800e1be204ac00701291d7e00387768db7001c36d474b800e27e23a1c0e7141631c2397c00d002e0862396c84f16222062390c0a115fd1bf60bf80fc8dd31af441b46e58d7a23fa36bc2d703f62eb445146cf8036320a365c0e1175231c2357c4f30cb513de27b865a8d170714051465189aa01dc0eb815506f604841f64637877613541ef45f5889a2e22003c911000e19420b0c345009e05822ecc4db0d4d170e28e86b28b8308bc35245bf89c2075c29f45a38cea343a116c6730459130e0fd86e4896f12dc26140938ce2024a2b3c3670e9515962f58d008ac7080c6604481867a12021d4c4df0751158633889f08abf17ac528442f867a10ba08ec4d90239156e0e989fa800b0ce40024559866e0dda2abc3411351154e26f8c9489cb154c27245318aa614c2220c553088115362a9854c80e7159403945458abe01ca2a1c56300e515062b080728a7f159c03941d583aa01ca0ecc1d900e506fe0df80728387070c03941c5838a01ca29dc53b00e5145628a80728a27144c03945118a2201ca0ebc1d700e5133e267807289af135c03944d589aa01ca270c4e100e510ee21d8072887b10f4039453d8ab601ca293c55900e514962a180728a47151403945218a7e01ca28fc53d00e514762a0807289c7147403944dd8a4a01ca26dc52300e510de21b80728937148403941cb839601ca0e7c1cf00e5125629380728847155c039429d89ba01ca117c51f00e507460e8807280b7136c0394007892a016c4788007017608bc03989110d7a2464230861b053a126c27d85230a26149c211884b0af622ec35985411211126e2e18b610952342c6784495920a08bc214c9df00e5109e2fc8160884b19742ff85be8847006c00c80110ebd0f2620283bb02f9016e117807300b621a41e48aaf10510f262148905098208bc0398427017631c43e0878319da12540038429120a13042118425017631c43e4870307920e44487804f071e1f2c4d780e7045e01cc02d88690cba18dc3f6888703de1b5c18b4429922208bc03986c30b810fae05d868280b7109421180bb0d1620a436785f507961a0c1e4805100b61f043c183eb120a33c43658428892b168c35743eb81761a0c3e0878311a20fac3fb8427084a116c117807309ba138c24a849b0c86112c08386e9040607cc2ec46e981761a0c3e589af0626034c4f545f58176108c212868b1052131c25a84c100e62414271c4e31232242448886c3122a075c2fa46cf81761c0c3e48683098e12d403989090d97138c357c9d512311a2e266806307961ba434145d993260e6a2a7c105164e2aca003c007085301cc117c6c91221001e00389108127153c55689f0800f001c2b5890f0ae61904214842501761b2c41485d90f821f2c4c289af0b521a2c35788d101261fdc36b899d061e0354103822e8d17109436588290bb21f2438187cb135e138c48c80070ad6243c2b9864111a20fac3fb84230d9e221c36b897b1622034c06f8c6d120a212c3b388ad0d16316447888dd07911b5e1b28363122a1e7442546cf921e278432846cb800e15ac4878429084a02ec55e88a115760cf443482290b521ea439185c90d5f1b0c44389e11229194636189148c5708a42dbc99d0e5e1722271c6bd1221001e48880bb0b6e243c27189850f821e9418d87a90e4610a42128a4d0bb2221c41486bd0d922464039800717a221a44508203130e18bc47945b78176244427189850f6a10a421185b710d21b0c48a865d13c2221c16b89990c6116de48880bb09c626143e085d90b6e20a22fac51f15f1176605d8d1918e21b0c03989050b83277c48a45b792221b242dacaaf00e5168e35d89148a9f12d463544e3884a10a42d143d3986e1a942fe8784879f0f4c1e7848883570e8426f81aa8553191c5eb408381060aa214cc299010512064248239146627ba039ca0100e511fe20283bb178911f60b68a7088f70bfc33d880e88f32d74129805d0db511de2de8742885f074c667441983a616ca1d4c3a10cc201dc44e8c4d041e08540268401089a0e76078848886ff0d942f7800a84cf19841d08b7b08ee122a122c04f0cb5089604184a1053605a43c4411d8776047204dc6cf0d0501ce49e809b017201ca077ccff0b1e12a45ef40b98a2e2742039c245111e026c05d893d00e602e4454822510e207ec077839d012e24ec16b8267126e17e41bf834502c10dfe41888f911b20dfa133c88f10e207ec17688310cbe) (ReplayFast.packedGroup 6 0xdea002c33b006e001409189ec800b00dc19d849907da02a40a38261023605340028049007200f2024c005029a051c130811b006e0cec24c83ed0152012410a803c8093051c217833b0152098408d8005127205340ac804d006e12641f6827100920f8422083f911de2412002c14d028e05640268037067612641f6800508b602a400781e503ce083c0f18235056210bc5a982cd013a0fec1d8844107c108d601b833b09320fb40a3826102820dea0f1c037067612641f683f504e1053619d81d7006e05320a3c147006e0cec0a6c49908e900de0548239109208d2002c33b000a078c01b814d1222143211ac2570469053600286ef029a02a201bc1e30dde02a401b814d80721ce40a641e381520cec0f1876f143500de01b829d090205641fb825d10260074502864484bb1bbc424823586760dea01ec3ff0d7e23bc3c940378dde21245fe866c800b0564054833b04ca09743278005007a00dc2d28333046a2412207c94707af1af44a1433389be075c19942618676098211ac33b0cf627b411a811f07fe23ba01bc33b02b202a432780050b7a00f449286c903ae2424270840f023e1c941eb80370762156c1fc8415146215442a2440f86760564054864f000a00f402681d71212138408d83e10a1a10f40f38a3111ad00f6026803d0072103c49286c903ae100a207c4df0aa612b421783e1081e1102327c0a902b21a04489864f015205643c5850c92270cec488c3030236275c46bc32f12511a060ac801501520974132833b094a120434088d707ea0ffc3c989ed023e23be19d8ab706f615340eb48d78d0212041fa86bd00391e2e10780488d030564054864f842a0122256c1d7053a055a1fac0a9041e0fd2240c11b01e205321fac04902b10aee35f88c284c327bc340414d867627bc424814c84bf02a419d825b13d902a613080a904be1af4498425f84c20aec477833b04be055435f84d6865f1af4492426181520aec477833b04be05541fa89f7126904c613c878a81530cec15d88ef0902242412f815901520fd446b814d02aa0a74069822106f60cbc13081310c9e09ac32784ad121f1af449444ad895a242e35e89028c9f23fc49284ad128504c6323864f0261097e46b82bb0676097c1bd490980ee13840aa48ef91ae08e439c48d7867623bc3b7c49907d91ce608f866d8e72028a322c6c10f2512061fa890485770aec240433386760ccc1bd43f581521ce4518433397fa0fb2158c849067610bc15881508263329c098431589da1532054c33b11ae242417f86530c9a0bac32b815906760fb419981c1023e0884130814d01520cc42cd866706290cc601d8724862b034c1f6833111921e3c4a1835b041215ac18a873f130a288a198c6b705fb1b2429140a987da0704484833b023e05340698bfd0ca60ccc13082e305fe1934175865702b202a407c80f50076166c198866d05f90cc64a888cd128e22641ad8a6c85fb194c199822105c60bfc175815905fa23243c7892510b2250c346835b041215ac18a873f0e8e0fd44c784451262001426b8a4f11fd0bf613581590c260bfc1758afb0ad61ea43d289af063629343f3888110fe20fc445868d06ba0bf43228315088a111c281888d0bc2001452a40a98ca60ccc130822105ce0b8c18083030c9a195c0ac8725003a1dbc198859b0176184c3ca80a915f5242632988ef04be0cca39bc6bd024909ae35e894682b31ce41df85b30cae09ac08f81230146056439b833b06f6075c482c6c90d7e2542477c33b11af12041bd4871899e113433c887084cf16f413341c383aa070c05148d188a20e2a45bcb0d0d451e2631a843d0c12028c2e985230d651b1e21e80a28c2f13bc498455989b6144c5a744ef895e1f1223bc469046e0f22238c44b09110ff61e483fd0442041c47c444b81e2337a201c4e115c90f8e361885a844b216444a822511910d5e2258111092d0aee17088488143006400d80a0853f085423b429b809e165a14cc3370ab207141f68374837704e40dd813a836708242f789b683230cdc11e8180831b0c7415d80df12f61d1c38981b302762fa4053871e81c708040718a0681d3185c31840cb821e043436d874b0ed622da059c0b701660f8a060c0e9072a11c465c408587261e12019c3670065020e4248156806712a41ee4003800600cc1fd840306ae1e4c042894d0bfa254c4a8808311a21b1c24d4083800600cc1fd840306ae1e4c1448085010625344a885fd12a600e45fd86c703a100ce0198225019625540608b5f02e21e24042855d06a503060018087032e05b40b4879300722bac01882af0506104406080a2819700cc1128bfb129207440c6817116be181447740338066252414c841b16be13bc27680cb006625240c888d6853300cc4a48299120a0d5414d88d6853300cc1aa829f053100ce0b8803316bd0a6614c818d11ad00ce001816d00661e4a482c003055e02145ca879287a70f4c3514205840a2c5247cc0bb1515017602e8b1e91e3072c270853e91d712f43e248db8a36328246cc0df06ce02ec28584c50e931d2463848d78f1223645af852b0a5e235a46ccc270a32235e4a988d180a624a2467c5bd141d231e2898b5e84930b0c12448ad87da05a41a94331915a0cc2016c02d00560c5a461c65f045e1a82456c30106061e4a10ec26b023608721f8c561076a))))) (q (q (q (ReplayFast.packedGroup 6 0x24427d8495117620fa048c7830122031444c849f1116079c43e808b111a1a943238b09103a13840eb853f095610dc5bc8888812303142898090818b031432e81290d4e34442864129893e222c0f3887d0116223444c80c50cba2244654883f0cd612bc34187c11306191c1768783161220743e58723088a285c1e184b70fce13ec297851b0862222418585af0f3e217c5138734818b226424f86a30d4a30dc062851b0a19031625b883f0a620d7427884ed10fe1fec35b408b8116135425b80c5107e0d7443f86bf113219e434440c58116134444584d9103a135406286bf13762262062c4a90e82225c06283f90a1a3022062c741112e057c44881e710fa0bb433588810fce031427d851b1112171c067c9a501ce31c43a187c303f225dc67d8b1319961e12062c741112e1a9c062854707e903163a0850d112d022e19d80cf103a079c43e866b04ca222c045883f03d631c43e1897701c2131409486a709f611cc0628585091904a62ef80c584ca222c045883f019e20740f581290ad6079c43e866b18e21f0c18d85890b0e0e541c989770f82038426284b711021f9c17681f904be12fc23688290a02031444c425f83ce21f43358c710f8226141e188810fce0fcc44a4129811620fc06784b703ce10141dd835d10fe097c0b28129137a0c1c1a9425f8cb21dcc1a841eb912219743858158819f033c2fb8895011609940f5865d0d9205620f5c85f107e224444580eb085d033e0f5808b107e099425b8895063a097c0f3887d0d4630dc67c88890a6222642eb81d706de0ddc1bc887f067a30741aa8721019e1d7218ec6a5112a12dc045883f04bf191c1ae887f0d12097a0f5c89502860246299809082871b24289408b82be022c28d80919a221a9a045c1e710fa0994176888b0cd6022c40e81430122041c19289830f8231c20a1c1e710fa057c44882651116039c2628bbd10be050c24a81d10a820de429283ec82870fd40f3887d02be2244132888b01ce13145de885f0cd619e435b89dd1a32152c30787c10f960fb44c286ed06f206c43c081390c360c7457d409181221c2c0e84091811620740488829092a22642a886a68123079c43e815f1122099444580e7098a2ef442f82ed0cd6220435f88991a321d0c3e0820b13060c8c1108091045a02943dc82e106f102461e0809081170994445814303d61c5c0e481e710fa057c335885f18e611044f1814f111201d4037808b0332125425e86bf0d0622643e587230d2907ae0a181c903ce21f4132815f1122222c1bb8379067a0b3c42f8c7308ce177c0f58a8f111205943258c3688cf19ac35386a3092a192c25e8c8702c9050e0e4826502be22440838707067a050c42f89e31112119c1bc889503d61a9c161c6c9092907ae16781e710fa177c2ea85d3151e277420283bb11320a941b782c310fe07ac60e446782be22440f3887d05da222c3358325085e1d344c1831b0f821a0c25e8467092a2c645d045518d7a2d4229ac83f0a6a12dc32f8367112d14d641f84b706ce225c35286a30b82145c286c6c916a104fe4c18bcf0186008c16c813e896f0b740f3887d04ca222c33584b7111a12bc2868265111612dc44684af0e82225c0f3887d02be22441ee885f0a6a1cd440e8bb3106114d6132888b096e223425781e710fa1d0444b815f11220f7442f82ed0cd60b843c083770d060cf43e58c7f103912de25b88988a1b16c441f44b78e1620a213dc58103ce21f43358cb704f505660ac86a2895b13840eb81568957212c2a0853f0a461b1a24fc9d10e1608ba24cc44d099e121a1cbc05b0dad09fe2e785cc82b305642898532827f260c17688f913e6067c37c86db0ef61b44281827e80570e5c0158027027d120624a86a488ef287c19d447591222ef442f444181ee034c42f842f11222254361815f112d10be0f3887d111629dc5de873f095212f425784c10ac6260c44688850fbe0eec083849f112a147412f415f8cba057a20ac579060a196a206c4b70f810be6027860b0b39024e5a886a6805314e40494023804600a412840c385f2030a1fdc379172a20a4199c3ed025a09be291871c83db16f403b890903da09ba166c66b137e097633589b483cf097444c86bd0d76225c0f38c7b17d9079e12e88990d76225c16683330672207407380bb066e217c0f38891159e35121fbc5df09190976166833306722074073833710be079c1fb87cb0f8626bc12e8891159e30cc18b8a750bbe1a6c246889684bb225436486c3112e2adc32e825d0d450fde19980bb0672207463882cc87eb1afc44c43b183ae0dda0f3c2cd0952131425e81e686771d0444b433394b2226416ec6bd11290b36132888a8563197c61b427185fe2814414821f1062204c52c88250672276a134c3ed028d099644a86c90d8610a444b42638176122c24180d30952299a130c4cf1785097e35e8898805b0c3c5fa853505e20bcc0168cb084bb147c0ac4257878211da122c579119d08d6281875e83cf12bc40e87db1119078e32e824483b308a447c415f8d461a9428d81598bf23342098cbc30bea103429f407f8a2e163203ec07f00fa0bd4098414d880e1a720a3c1470d160dea0a3c1d906f5051660a87fa815312ac0758a14813b17fc2fc80188093057c0ad8776807b1b24270403785ba09a2002c0a9000a098c19d825f028a) (q (ReplayFast.packedGroup 6 0x1f043e587c3059a260c4c286ed12ee18fc2b9857118ae25844d085a9021a112416782b3093e216c0e884b1867e0dea24fc0e116aa11b436c85010ec111ee2178135088e197423d8477026a10bc114824b0cd6249447f88e5002631c441587c1059a07bc4c189850ad226842cb883518f511ee09a865d0b0210bc3358925126231c426a87c1130626145df853b035911de3358b7c888f13342628925088307d44a7420589c6241a0fac22f1262314c47f4135885e08a43358447040a11dc39587c118e211d426684b912862acc3d48753088223540fa88f9026a2fca220c4770f82111c2178205088211d425c89430e7e24c44a7822f0cbe12640698a7688ef10bc2238985040a10c223ac66b0d0511063358d19040a11043e041b98ed21db436886e1004606e2102c6c9040a15ac55982cd05b21af4233893310521cda233c4c5085224744148928840b19ac4a2820504ba26143e08c7108bb10a449042d9930a1f043358d16840b08a43358641040a1af42d489470f521d4c4148327021e24b2102c66b076608144c187c118e21a0c490826b097221c44964205876615cc320880711be08a43358c57064e043c496820508921b9c3e38c71124221c413542058cd608a43208327021a043c2b9880711be0b3c16982d90db61d2c3b5883106f20edc42a81b1099a346c51580dc83eb081462b8047076e1da417b86d1064e07d409b825088932a545a28b98888f111c2a78632888f1b0c34c84410f2e2ed44a14441930a10c65598942885f287419acc9f05550b0e355808a855720dc161881f0556284a165c53b0a810aae217865f105a02ec155868310522bc2155c42f0c8e1adc176842f0cbe20b432e88330f9626bc5cb87c306361f043c188370fba208c29c851f0a46147441782cb0556022a165c5eb041229342af85890ade168a155c2ed085e197c41684a1066a206458588bb197e0c4c27d835d03de1a9c41082ab05950cd624a80810d4e0b2e30287bc858710bc323864d0dd220ec165833716a60b0a165c42f0cbe20b4374883b08622bc44178ab70a72281432e88330c8e193405d881b0d061f043e587830e460234083833504420b2c5e7884b16cd10ee21d853e885f1a9441b8495045e10bc40c882d183e022c1b186a30bf2174c41985650d7a2bc44ee883a8863147455b42358c7e11742248447046a25e203fc65f00fd10be28984db0f790ac602d8882848b113422888d1077a187c12240a18cbe1a8c32f82b10d121ccc35286530ff6145c05042738cce29ba109c5bd042609ca20dc097080a174c152886904610fe62e985db0d4619341a843f58a261eb21f9c515064504ee08784b102750f8e108808a87ab294c63c865908a2113c20d8758871b11a41c643cb8ce62f6a1e3c2ef06ba2e6a1dcc9af11450cee109808a86470c8c26d8cf48647241c24a884c8587051c16186b68327064c400405785ea0dbc02b431d8aea0a92134c52304d10b761148673130626144da89a10ae61d2a161c52307d90ab63b586da84f715ac1c8839307e509961f1885504ca210413a87cb135e1af442e827b1032348c04582e3055a213c16181b106f10b0e07382750f9613143768139021e21443648828855b197c3528c1f18e909ee19e8d2304f3280c0454265866e0992138ca8717f1099652c8905053104f606f8438815f32b44a3405f8f921c0c3e586ed00be0f2c057813c839f133c4d641bf86c21a344e28279110d054e0df81ce82a302ec51c407b82a201ec0a9425f8d7e10a20fcc20f048907ae50f892502b223d404581f904be1b3445286bd03d6248404585eb1252118430d86c90f0207ac490808b041202ec24a882909561a9c48e84a909c21e24341882d0a861f043e1810f0a721e0c18d8a5c84bf022c0f589210bd6082405d88f50ffa235443682d70d7a24a430d878114ca1b2424a8829095610f4478891d095220b434b8c010aca0ee4110835b114a0f5413888be83f307ac4908a4d0f4226bc69188bf03f221b45bf88a508f6243a0fcc1eb1242293418d87c301761ec419e86bd0d921a0c4168929097220a448e415f8f8e1bfc3e1831b0f961c8c0ff83c305ae17ac52685c5152604a40fc85b882b3287c045815902bd07ae2998a7d0ba232220afc86d03f602ec1e1815f0c92191c32e8921124a171416b85eb03d61a0c5ab8c010f961f0c3e382210e460c6c37f8231152604a40fcc60f078e18c20f5c4a9098e12d424a81d10d7a24742a0851d1251057e0af892483cf0bbc692415f85861a920acc1590e2a12520acc7b1067a20b42998921055a22fc352864d115a24943648830825308242c74091899a1d8c062408b81160cec04884771116221426084b703ce21f4335815f112232dc34187c312ee04a42ef86a709f61254524830b0f9904a626086830f860c6c4bb87ee818b346c3e18977099a039c3934091811614d44458741112e20fc07580c5103a024413d88910cba04a2048c08b110a1d0444b84c103ce21f404881d7046611d2062c0eb011622143a088970982079c43e866b018a19744488cb71a36026c3e1863f12ee0c6c40b8586818b022c3a0889701d6031413d81298d9222da062c08b110a1d0444b84c103ce21f4335809114222242045c33b05ba022a048c65d02b1022e062808b111a127c44584af03ce21f433586830f82) (ReplayFast.packedGroup 6 0x16c2558c790c36250c29b800a836724c425c808b129e23fc1de81b31286198412e804f08c216bc1ed862104b21ca45e4859a84bb10342b04253899e14742a0424f85c61b1441842478506022a0a6c5bd075104de309801e826b254c494865f07a5046616b82d50c29030e40c810f10a1010661b88c6803f010400f80c2808712841bc401f8d76010c00f824b026a253a020c04310520102061c951003f007c11480c315662f3c3d2862f1889030e36186bd0452007c2e4808b0082010c061882912a5030e4f08829128d007e00f80430082135c3958983130a1af45df8ab30a3a14ec39b89470cba174461b8b5e8083010c1148137029a0ab408c804101861cac4c28ab3125a197429985d1186e144c31240c38b922f3c0b340418232010c214801f048e010c0eb81190cd60ab402081370d7a04cc11480c304a6093c045802311f6251c49080b115aa12aa129c137023227841294247848e046433582ad008204dc021801f026608a427080c30b92008c04589e111f5031e0aa80c702ad091e114866b048d046609b814d12660464129c08b049f08a433585c9048f1cac12784768233007c0218137029a075c35e8953126619ac1568041026608a412580c304ba008c480894506f2075c2708319048e0b7c25084ab0a46283435c863b054e1adc32983511196094c2cf8a5b02321efc303818484a7138417687f70aae094a156c2cf0086007c0eb837884bb08a4335873f12ca093c4b7425387421984187897b03de034c3fc82a90bf60f520b3c933125a31dc5f6414d8d8604de09b89310cd608a40618043003e23fc27081d7029a059c492414d803e04cc3358229018620340118943008623fc27082ed07420e5c3fb885906ce05340d582110116267439f824f9306261447c84930b5108460dc82108357198432a8bb90355084633087f916b208444688470829b0b340a688c10ad2022c0f787f9037317ec3018b4e82cf12bc029814d01160de416f84ab156105361b288b4826f04dc4a7402384522acc10187a9135e1d4c391802314ed04de021824b026b0d2c49280611286045e29985d10ab1038e1a9864d0d45030e1da8be50ac102c627d849511762152021c04309661b2449880b10d92010c36284bd124a253c33085d1132e1a92058c6c9008612f449286c90162041c0ec874f0df610c2058c6bf0d92010c25984c70952007c114866b016216a43d487530e46250c099866b06320bb43f5822917e6080c011c0230f3d02c6226813304520ecc1db84a30eda19e4386894715661ea44d7875305da29dc0618116815b1dfc045409592662404629892680871afc23a87c1130626144b0822908ee02b412782b30cd6248c04a89a1033e010c3e589af14121c7a056c1fb012b11d43e089851306258411489a1033e010c3358477015a07bc3648094815b038c05684750f82261412e863f0ad2260c4b082291342067c02187c312ee11dc00f86c9011608a4125866b012a04d4464835f016104d61a0830b026a253c4f283670a0a216449281c9148211f44d88b59003904d632e86010d56165c2ce84fb002611b41d08924812b093c49182b30129038e05684750f82261412e86410f9626bc4ce808b0d8a1b24058c9e1129d02b623a87c1130a2acc02ec6c91285007e335842f0162007c68c842f0162007c2658477026a08a433587c10f961f244c189850dda1c0c62b89a1070209742d489610086041c08685690ae60ecc22482b303720edc1e18063105620d40f780ad00ba31ec0718435071e2bd43fc859d09ca192c32e84a31265038e159810d00860252056c7c1130a08a44c189a1085e19ac1c080b1003e132c2d487cb18ae09742b989610c721f2438187c30fa204d42c086c9015902c6114866b021e12e416c8a611341007e217866b003e1b0c0588ab918e2249407188290099038e4388930816310bc00f86c3026a1604114866b0f821f2c3e187c9130626144d787d10e06315c4d0838104ba16a44b080430c7215cc05684cd076e1da407186d0815b08a4391804308920acc08686ed015a0edc3b4876d0da21b8402c8023121902b6159810d00861c8c3768229105620d404a8063015a02c452183cd00461b7c3b380e706160e6c204814c812b025416d401f885e007c2628441026a04dc0b3891d1052243a0b3c65d095208bc0b388dd07420e5c1588a890cb232742aa4167845e314c00a88710d7a238209bc42f003e13142668441026a08a433589331202249c1d0839718a6198422684e3120e059c09b87a90b521cdc1d98870826f15dc3a98723064e04dc129825105ae07bc04585fb0b39059e17581670e6d007e220866b003e23a4408868300bb10bc114847700ba19ac3e08983130a0ab462b89a1152a20ac08682d318161b6a00fc42f045211dc02e8135049619ac32e84470d061f044c282ad070209741e18a95105615a400982d303de2c0400f82dc855b08a402e866b1306261462b838104ba16a44d08573008e11241db810d05a60ab2223c22f088e11ec1d0839700b6220c54486590f6911ee00a88f710e2242a223c229152a0b5c1614441826a1604217824b0632111c23b847b0cc211041e1882b002a07bc4a7822f1262004c22684cf09322f1460d8c290a76298c4ac447b845210bc09a844708ee092c335831908f623a4408892718e2))) (q (q (ReplayFast.packedGroup 6 0xbe2057c291015d000e001808a85b30a445e642d38d52022a168cb5901150b36148872085930a4436742c785221cba15fc67d01150836106808a857b307c04542b792c6022a159c92f01150abe1488688855b0a442a442818502022a153cd15011505a60b4808a85472fc404542a1852233aa147c68501150a262cc808a850f278404542859872022a040c08101150a0e1488b9284df181c0454269946e022a129c4a101150946164808a849f0b1c045421b85222a7a10ccae30115071e0e3808a842f1e1c04541fd8546022a0fac2df011507c6144808a83bf0a1c04541b38522182a0d0c5fd0115066e2fd808a831b0a840454185852218220aec2850115051e171808a821b0a4410c40fd85220ba2071c291051d021e043808a81af180c04540cf8c0a022a066c2910435032e300808a818b085c045405985ca022a02bc6790b85001e335822918e21f044c18c570f961c8c37689850f06007c2628057000e094449182bd00b2032c630832705ee0312003c22918ae07f40f886d10ed2001c62183210b4e043c1db400783e208a462b81fd0da20afc0628327021a1d2c16a8006818b0afc3ad87690c820bd42d383b70fa61ac40d0837080af08a4031882b106a2a5458281fd18c20b5416886d503361b6a01bc0d71531002e2fb8837006e002c0c888af0cd6051c4a78341019e0bb406289050d7e0334230805701c61a9c344865f09e20b8c4928531083a0abc0f78742818b05740a3894f006e0d2c49285f7106e002c0c888af0cd606142ef818d0d4a14cc324864d0c8e250c1a88115183a031447f83c1046208ec07e8b92831b06142fb8837028e253c01b834b124a13140058191115e0bb4067885901be19ac27d85590a261a7c2eb8c1d18522d441aa8659060e28441b189bd139a23fc54684a715e506162fb8837028e253c01b834b124a13140058191115e033c42c86a30d4e193432e855906a2250c14485e50115057601b8147129e002c1a080cd0d4e16bc2ac41478bee051c41b400b801606120adc9fd0115002e005894f028f00dc06788590d8a2ae435d882912620d9c0a382ff0365051e25c80cf10b2037c01b8341101a22bc4bd8ce5021e063439f80a1930623e2005c0370016051c02bc951006e033c02b8c470141051e4a8864d0c8e203a005c1330cce00dc06788590016197c32e89251286038463880bd0f9626bc35f84390203022c14080fd909624ba005c6bf006e02f445780cf10b21a8c35285df0a2630a45a883630015015e08086a2806f061446480cf10b202ec01b84cb18b500de02b815d115e00dc07e864d0cb20c041818147003a23fc1d1805b091103f60ae88af036603f40ad88fe81fb057445781b3078603f201bc15d115e00dc0a388fe81fb254433288c911fe001441b80cf01fa21620a3c005106e23240678859017603f654389650f86346a01bc0d302ba22bc002833700ae2324067805b03be195c326865906060cc407e848300720a7c01884fb045e250c4a7899101161e3c01b814683bf057445781b302b705744578005106e033c42c88c9150e25943e1874512fa254433283c300ae1a0c25c893102b6188a0aec15d019e216406f85b5106d05760ae81858bee20da0aec8c905ea033c42c835d062219ac0ae8951132a12e4129415d91920bd4067885906ba0c443a2897d0e7e260c33580570d5a0dbc0108ce5020e24c4267844d14ce133447f816502b724c422684cf12e607d432f822f12861a84241856b178d015e46480cf10b224940c789251192033c42c8185106e015c35f83c712a224c430d856c80af2494464824f05ea033c42c80eb06ba0c444b287c30cd6252c49288c9049e0bd4067885901d60d74188873f0eaa260c0c2824b091e20a44a8868d06de19bc010805706920adc0ef815b02ba142212ec4d70a8106160c289510d7e249446480cf10b209740c7883684bb2324127818512a20dbc17a8925019e21640eb833d06ba03ac4738311020e259448487c3147623fa0c2c925030a12f406788590a0e2324127866b06ba09660758aee84a720a44984185924a093c33588c9019e21640c28cbf12ca1f0c414894a849f24944578005106e23240678859031f02ec0c741b3866e2d4c1348ab6831f18345434185819e0d7442c41698afe0612067c7b10e2e20dc19b88af01760bb40d98925098a063c4a7816903a2241406786a70a661a944a186470d061d0c35b87c104122d4429c87830a8e1f4c498416982d2232438b8837036624940738337115e0bb40bf880d06f20fb417382e10f1e0d6c66984790e7e24c44c187550f722544482868d06de00842928349020e267a067c4c50176239440684fb092a14bc28d8b4f0b8e17440678942831f05a44648717106e06cc49280e7017618344c64169866e1c5c127894f02d20d044188379120a0334353818f01c505a617183ed05c222b40b487f3060a2e94071424f8d8a2ae40e883fa83670cdc38b81b3068226c43bc894f0d8a2ae424d81d1172a094c1998830837709bc1f641b388b606cc0f5865f0522211c5a886a28367232419b88af05da02ec38b883702fe20344a7835f0366034c188873f0e8e260c3898b390d8a2ae424d81d104a624c408784b914e60dac0dd41b3929e1b14464894f049e0d7c38b8837093607444b9808b129e0cdc45782530366) (ReplayFast.packedGroup 6 0x1d144b286e712fa1f0c2e485890d061b241108569095e322c09f89350d4e193432383bb022a0a92028c0af00a2251a057c0cd125217dc43d81fb00060bb418789650f86054448187450dce31244a983190f8a12bc49a82130ded014606689290bee21ec0fd800305da0c3c4b287c302a2240c3a2897d0dce160447583dd09c212bc49a81d700a2150429f8951015e149429d8437087a17ac2e48589080a0eec0518b5f044215a418e4051819a24a42fb887b12ca1f0c0a8890309c21d1437f897d0dce1d1c4c7873f130607ec62489530266000c40a84fb1916144c26d80c116be1e7c20283bb012e25442f5812905ae17241c78a930442014415283e10c1e10ca066c905000617dc43d8127128e31244a9845b011606dc082874512fa1b9c1ee84a9019a080c32f822f1186075c2ef853f01de04a420886550cb2113c1c78b5f090a175c07c895111a227d42e441279892254c32f8126842708a42e489508117312422d808a84170e9433b41e18cc20e8438280f108a22e7a0e8c363197d029626c8405014906de1b181eb001100ae2e888da800700ac00181af8d92077a0cec7f507b608f402783bf0cfe1bac122413f99161a9202bc49b001100ae001887b053222ca001c8b3027e241401588cd00ae000c41d84b908ce0492015c905027e0bbc09280bb02b60a1c214883b128e24a410187428007241409f80bb0006015c004883b0432037c4a88737050e10a4341894712521f2c3e189af0dda25dc18d873d005504fe482813f001207ec05d8143107625440ce89290e6e322c3a18c710d4e14cc32087c30bbe330c4a3419d92a2287c39b414386720ec209fc951027e20ec39b8905033a050c0d78928828702ec0758143132a228a0d7c22f0a6506761b189470aca050c2148928828712a425787db126904fe4a8873701be228c4b287c30e8a25f44a881af12060d8c0fd80bb120a1a0c63884b9125224d4117865f1186314c22685df01de251a093c6a50ba21eda015c0df11da205410187f10626190417888650b12162c36f85df0bc217a43b384e716be17640938bb7099606dc0154127897a03ac59a410983a20022072c4db05a5002642c831f10b61b240048429109d03460a382128123212c35b809106f102961e0807704ae047420040098012102a048c52304a5023634d8c3080af075c12840098012216201bc5df18d1002601b884100ae00240c8883d043e209417f83bf04ea1f0c4bb87cb0e46116c0428819098a0234027865d03c613dc221845901a230c40bd84fb024e0b0c597828313b1023602b82750f961c8c01b884100120efc0c8883d010a206407384c5017626bc3e183410d2621143f088550fc630bc3a187bb18d221942f58ccc810b0adc19c8c510b9100de0048085006e2162042c46109fd00de13a87cb135e00dc0428a770f860c6c1018b3701b604141768b970cd61c8c3e0805706821a4c42287e109d22174157808d0daa3332046c20305da260c2b7822313e6078415c813e810b21642f38855050e002423082af00ad00de41e85f710b2015c17682750f9626bc40c80e70626131422d872d107a19ac3e189770dda0d0434988450fc2021442a8209172e02441b487570dea140c08480370272029c033408583de09d43e1897700121fb41c78d3d08e5015e42180570cba21543238085107a099442c408585de09d43e589af172e348c3e08983017621143f082030e860c3c189881901b6029436a8085011a217401080e4811b2f440468840814b1f0c18d87c1167a050c346884117a22172042c0bb05de09d43e082030f860c6c3e589af0626118c05280db0e862e5c69184e9010903960ad8840810b206413a87c306361f043aa898310ba02145e88a2d1081029634787fe810b21143f0808501c90236004861b04ea1f043c189830fc20c941b686b7014a14e43dc808c81cb21143f0827d033a0392042c6390d2202142c541438f860c6c3e08b3d04460d0c63340e59032002442e861b109221143f086d50db6029412786b705fa216202bc8591086179c35186a510b2015c36486930a260c8c1ad81a080af002434986c90a260c8c2e885d30de2068442a826500ae210441e885105ea07fc27740c3886e14fa046c08d10a102f6361800a8013102c00488590cba14cc2e88c3702862132004c85910aa199c17c883d04ca210c2fb80bd1032210413a87c10f8626144bb831b01862bec11580e504120022072c4c50ad621143f0858b02c6039413d85df0d4e13ec6184009907a210c05e88410bee09d43e089850cce030c57d822b028e210c05e88410bee206413a87cb0dda26bc2628693108a1f841bc81b101ce334c105813906d2042400440c384ea1f043c1860f0c2621744ee86b910a2030c29c808c85f3215417c884104ea1f2c3e187230636080c00f862902c50be642a82f91032056c581831b0f8609d20adc33902b50be612588550cce131434187c306361f8c07383f717690bde313880e85d319341a942e784a20bfc20c42e5808e2c7440340ad87c602b2171c9af063600b2170c2ed115d0b7e0fd81b706c613220a4c1490a7d077e0058876826b15fc0ef85dc81cb0e540728a4a811704d404540438086022a108c211011506e60dc808a8427084c04542918522299216ec2911a2107ae14881ea82b30a440ac42db8522)) (q (ReplayFast.packedGroup 6 0xebe1d7839c86bf197c1af86a4875f0ebc13e42738c1e09ca204cc01095e24ca1e9c7a307a501261b7804887f719a422289ce87ef056418f8002839f056418f81ce87eb0c741a343f3869a130441343f186420d1a17bc879128a0bdc48043ef90f2007c45843e7863a0d221eacac3140e06dc4b284bd12dd0f4e1ef8b4d07cd0f362348adc865705c410f4313867a07241be430f889a133c18f8159061e0caa044c96512ee022418943c781aa039c3dd8b110402190c36f846f0db22da21e0c50b117505a614e802b00ae121a09ac1350b5605a21dbc0fb11a101561018055174107c60f883508753144436e43a384ba1b721cec02b00ae12121cac3950cb50e6e0b88194872b11641a9415780de03d40ab4381812e0ccc00182a502b20ef20cbc647069105fe05b827c820705fc081417b82fe05ea0bcc17f02f103fe0bf80fe8013065c0044195832a00221b8c49500110dae26e800886d3145400441bd837a002207ac0f5001103ee07d8008839b073400441c9839200221afc52d001103ce0798008810f021c00443578a5600221a5c52f001105c60b8800882d705ac004416f82de00220b6c16d0011000e359800286931adc00143478d6a000a1a1c6b900050d062918002866715ec00143318c3a000a192c54700050c8e2be800286431184001431f8cf2000a18ec67b00050c3e26889b882bf092c0af404986c2012211ac45f0469089e101879e8217329408541278cea089a03ec36100f901ee2628126801b003403d430b8bf2106a08cc2b502310c1633883f085fb0cf432842f986ca130a17bc66b11f90a3e228828e85c71334521406180160182169c6671a350b2e0758968811719840454193866e064a161c67506ad0b0627087da857315dc21342778aee09da13ac58104e90476202811c856f002c4d9418b899a062a05bc0b7082504861178120852302ec13884b9132909ae2fc8cb2849f1a9421486a3034204820f0c1ab03c101ee078807a8223044460541c791a20e720a9c1530011066628f800282b31474001412d898e3492071c0df01ce056400440b181be228a048c633128a092c18c840f08c2186c07188310122212c148812d092a0ddc05a80bf0a7e052c0cc4081881e248405882ed0cd609ac0048829125a12bc3418d250f9602044d784810d4e0c4432580cf01a6312c3d681c707de13f4127426b8cd632fc4b287c3056e1a0a058c943045e2484058892d105209aa15bc4af105224b2157c6a7092a0d8c0044283889e0a74288848683ab13840ea427d833200220eac07503aa055a13dc35b020a238c337427783360b42121c2430bb909d6614894e84cb146c004411b8236002212ec519001104fe177889280d3230c2ff85f9027d00d607c833900d2055c2d980350c9a2a020c5c18b0dca000a123c7cb05c61f0a0ddc2410461062e26584b9105208ac41484290e350456123811481c7038c425861b03161ad435b863b05ed062e3298647031614f435240e384ba0de4157865308c2062c1a885a10a1e038a096c82910622e541bb812d03760cfa12ec37904a607d429180910ca6062a12bc017025617ca128c53b04b909161a680df0d061f2c4d78245114621b2122c36315861eea115c4c51005088e30687ba82532484094891c834b131410486970e8504be0d28b8b093204ba0e1c1c309ae1f5a10cc0eb12f6259c51d4213914a229c682891709dd07ae26b864b0c8e14943694049868e271413b804883971f64260842c827f08bc14e865f049904a61048669097233fc34b8743036d049e07083630e91048634984fb0a260c8c45088bb024104963338be28243144c26d862481c70b04071411b82fe0fca080c94f00a6249207bc6c5187903be36181de80f7046c03d40e5889a1344529408b87420e5c056405183960022020c2bd01ca0fd4352402b81ee0022001c00305da0c6405d802b107624140288581011631c43a187cb041226bc02080ef020209c208ac84b056503be00182ed005620ec02880bb01161d0c07384c504122ef443d8147120a033641880088083014400182ed005620ec05d808b0e8608240928905057a0104352408b819a022c49440cd92a21cdc015883b12a201442f582091252241400182ed0cbe08bc0db8565133612e43a2893512fa02be22680ee80a32414015883b12a2000c05d89470e6e0a1c0288929036e07ac46180090bf217fc06f8b5f12f60e5c4b288e112dd01464a88737128e14cc015883b098a039c4a88737128e0a1c48284fb19160d8c552402b805603344948c4912a617dc43d8003102a02bc4a3805103420af4353864b09f6241464581d701d622ec5de89350982240c53b80eb177a1304254820302661cfc3a387451306263c373897d01821e7c0b28121008502be0158c49050e254a028c0cd1252014400480eb005631244a985f710f6000c5de84a9097a12bc49a81d7015e2d7c06785d8815f144c1654051805631244a980cd125217dc43d80bb050e236c4a386a70406177c06789a316be240c48284e103ae15042908042805731244a9805106c600240578947005614ca057c05106b623341b18009039231244a985f710f6000c0578a7701a6328c4f18b5f120a322c09f86a70c9a3072057c5f710f607ec00180bb019a24a4624895300a20d8c4a885eb1346240c5bf835b119a) (ReplayFast.packedGroup 6 0x1b0c1bc8253068204042a0822509522b620cbc321014104be267812e828b0d041f3412f82b20c3c097854081ff212c1bc40e986460d1a06cc1090566015c084829d005603fc1ce853f032a0f640a240ab86720552047c321069101961a08196804f17ac0ff8669095e1a0c4d18b570f961f0c3e3872312ee0c6c37f825516d6163c5a3802700ca1d94368850101b233ea032c6f30f5e019404780ab01d10646262803784060fac3e5848d135e00da0c6c33107e905de1558838821719a40928b47021505d61018391098205445c387c4829f0c841c041458a82053c0ac8a7e826f0cdc0028137028a212a095c337000a0c740e2884b047227bc196830307ce056409541718176215c0c5899482d70c74084833706f605761f683410691052608483768277034c0ca4137828e0cdc1b940ff80ae0a7401583ae807f00fc3198944816f0d241bc834104a5021632f80b9035901461b886a50c9a1a9c02884e10a7e18d460e818480bb105c2088149090901060b882e8807f0174020803f0bee0a644558833017610a40ee892081031354035c15907f90106020803f12860d6c1b188c502120dc4352864d0d7a05b407a8378808302140d080cf0f5a010432383d702e500fe05d887300d600fc56180811066024449080b71a321f2c4d780b106bd02de035803f15860204419845d012302ec111408190e600fc561806b010a0204455894315d21b240eb40819182020425e86c9124202e461440818852020201fc06b10e6021405d8b0d0342033c3d680b9124202444198c4b18e21f2c3e189af12ee25ec5a588ab118a00fc0e94091810a068406787ad01722c34035887302b622ac364808080d721cc04280bb11be201c03581b715860d8c1ad88c50122039c2628c710e861f2c3e1864305da0bc4179872312ee022436c88ab065630a416b8b1703b6264c3c8409180d60d6c462836310e6021405d883303922ba445580b701220f5406986c9185209941cd409186e2135c04889430a8204dc0ac40b7817621cc03581b7125a12bc34187cb0e460d6c4628ac3010a02dc35f8379059e3004114832105ba0b342a68348816f02440c8894280d7021458680b711561b2409d403f9242039c09980bb043e209410b8175065605dc0c681fd02ba028c07f86cb0f561e5447d838f00d600fa09dc0850342033c3d681d3161902de04280b7027604cc5868319067e1b240a0413b810a068406787ad161a20cc36481278a26075c12840b7810a068406787ad0172248458688730176237c403892d095e1a0c05b806311561b240e9406381ce1f2c37682ed024e018c09d40b7810a2c3441986c902b622ac43980850342033c3d68b0d0a2601040eb864b03ea23141ae86bd033213e42a0854302d6138405b825304fa052c1be41f58c8e0a0404888090479064611485c8810b021402e88c2810b08142fb892100ba082c075805d10e6082c4a182050d46191c35384fb03220abc451808103ea1d1445582ef0dce02144624191840a1a8c02e8873041619340c8815b11560874040423d826e0d1a102c9430d920814105c3710d4d081635388330d4619340c884fb040a082c10ec35d03e22312105c83309f624842628c4b15490816490807b817601ea0fac92101760c443a38965131e1f0c64d892d147223ec16088ab01020bf4439419183221eb402e85d88323017428989430d42191c0c841d38d7a07060cc83e683231af40b9c199069105b61a18351069218ec190408786ae021c13e41658cd612e4087868313160c9a0aac377037a094c1ba414186ea0ddc0fa884a82731af400540f586820fb2053c15906910296288820480cf0c841998243054901660278321053606cc199809f07ee0ef201ec0631a3606245704035867200d40e9805906f500d603685b306020c0c3df8067007a00d461e829c807b16cc49380eb007a1964175831112ca1f0c0a8890102e624cc25783ea81430d1c1bd832301f901b60e48ae880cf16cc32c864d0cae0efc099884903820724384814103ae09045f38123129e1b041918003054a14e418a83b3077a0f443c68926807b0d8c1ae82e71195003e0078bcb049201b2012c879120225142de8025007a1b2407a403d809e21e448085bd079224cc3348839097200f449381931162043c34187c10f060d4c2f6403d8972013c2de8661087e0e840fc86eb057e07bc3df81910f8a0d8c1ad816d119500964a2804f10f224042de8221046e08f445880a5126600f40538839021e02844938661087e0e84375806704b60fa446883cf01a60092053c03d047a22c433582210b7a078403b8927095e1a0c3e0898311f2041c07a89271952072419e8154807b00f411e88b1044220e408780a1124e1b2402d40a1907219ac05040a5928a029436484d4814b08f445880a51072013c11b80a7077619ac110806702ca249c08380a198e202843e040a78c96115414f838a80cf10fc12d83e4804b19ac25c810f11f21d44389874d12ee25941768901128a272c503813903de00940538a0f00ce249c3798445147a1b6439840a58416029207ac077043a22c4270833d01a2075c2568909018e034c083840b044208dc47c87bf0e9a03d44b2891a88171dc45e5820f0f7d0d4e1d9817d0d7a0c820a2c2ff04720514606416d860e05b41a9419185de0bb446581911161)))) (q (q (ReplayFast.packedGroup 6 0x1b240118836808b06bc004402d8f821f2c3e181b7130a26bc18d8317008a038c0164061868e0d241bb8375034e061a011c00901ee002436481df007e07fc05f8015026615ac00480610086008c1fa860f11fe249418284a51261008e004803f03fe010c0118925098e197c4cc8b5680c3092c004803f0392018205fc0090d9200fc00480bf0266077c06c81ff06c6010c194833907862034492824709be197c1f584b31262291c091844d17760c3206cc3c3004700241b18bef007e0414011873f130a0b92011c20905da04140118ce10e7e1d1462a89830dce178c0ec88f3033e046205fc0090d92072405f8009007e018657488af01b201841af892481b315ac10482e101b212a425e84b317de0dfc43c8927126608a418f844d07961cac39f879711e604141498b2481b3082433381250d061f142f787cb052621e468988b0819f072411940bf80ba002a047c0e7032101763648008809701844574043897a03ac2838a9b07d500ce3628008804f0c8c1f8401782c600fa004c009004e0ddc0478343068e14f45144009802e009c004833d0556002c01f8429014e010c025818306c200ca025c37102121a941bc864702b9010e01380a7001210a400b833d055600fc01e80df017608ac34187cb135e10e201ec03d01ea0332019c22b0ac9005e0138009007e029c214833d05560cdc15980dd109600cc0c180170d4a1a9c32380cf03420d240cc818f0fb1005e021834306620482004c0170672009c155842903820fd405383e706820174004804b0d4e177c01f80bb034a04a2025c027014e012c0fe812080970f9c293842300ba029c0258711009a0f4c122405180a21a8a004c3710212082c35283790ba61934409818504ae107c10d827d00120d44534405d804e029c1fa81c107ce04ac021810910961a9c10b8331019e0a443124051986e036200bc0a7002e0cfa021c3410a7a010a00bc02703ae04ac01f8051002e0d22028c6530c8e0c8421486a50d46048460e810b0229005e0cc83410176009c0eb812b007e0d1c02e80bf10c2045445788a50406005c2f589a300a2227a02ec29d118608bc02e80d98ba6061205fc34703320d0405d802703ae04ac01f842906f20b1407e80bf016a051400b818302160bd40fe8121035a14fc06c84a9027d005e1fc815f0c9a0ba41a8817b002e086a0afc6a3186e06120a2c37104fa052c29f412b804e0de412983410692191c18f824e822b084c1ad889a8217042c08a897f12490456085897f00c1042e4648b7f10c50366436891d11ea080c1ae88a8804f009c06c80ff866e04ac1bd814507d9036601f802701b222c4085811502920ec441c82ed01fd04560858279004d042e06c88b1007e009c19e883905da042c08a80ff84120d8c686890101fe131425c89271266073c0058c4f077503fe1b180fe822b00fc01380d911620cf441c810b0cd600cc138873f12ca26143e18d1b12021a0c63884b9124e24cc0e7815907660eec13983428217042c25c81f48217037406683ed00160d042b2803d05b2232a07fc565001503760a380cc806704541598351038a194c0b9803281b302f401340c98a22113c1d480c902f213e2047c37706ea07140c3403d8692194c0b64033822a0d441aa830702f5009e06c802707ce023a013c0d9007e00cc013887911d214e40ac8933129e19a425c86830f860c6c3e587230f821e0c0ff82d70bd6076c01e85890c7e042a019c0dd07ce036406e80bb004e0d040ac82531266033425c86830f9626bc019827081bb009c06c80dd011f0d0c30783ef011d0376458866b10f223a409985390682056412989330972043c34187c10f96260c3c186ed05860334258815f036a06c446580dd0f39036607780ff004e03641f3802701fe00fc361815903fe17bc49884b90cd21a5c34187cb135e1dd206cc6c301b200fc361853902b21cec45789310972043c34187c10f861e0c18d84970c7e2dda07fc0ef004e1b0c07f83e7007e009c361834104a603340ac820306ce037c039c31712ca1f0c03983ea81ff00fc07f80d981b222ba07fc8af0682094c0ac80fe82bf0dd408a8d2c81ff0334101836701870bb43e28073897224c2019c21701fd009e013803302ee050c45840338e32009c3618143115d009e061894f0066030c0bb815f03ae00fc43c8b7f03fa009c14e80a50bc9009e0618879007e00cc5bf81fd0bd60b5c0bb815f03ae23a4408892705ee009c27081d31266214c1ac815900e5057e4a7803f10f2075c3358b7f0bd60c840fe811b03a60bdc480892702be1a0c14e80a483a7075c27085bf0a8210dc0cc8906818703bc01981d30e3200fc06186c3053a075c1bf82f90bca07f427d853f0a8205640cc871b169e12d421b88fe83a700cc38c803f03fe17bc061829d073a0e3c2c787a1135e317a061c03f0bde0bb417c83650d860f7402a8465124900ce01981d302ed029606180a50a81030e0ac8199126612d4480890709c6030a0fec32106660d1a0fac933014f0c7c05341d390f2075c1bc8253068203661a1860f003e023a019c0ef0066036401f86c306ce0f7425481d304a607141a081dc83a71b0c0e9837883bb0d0c2a0860f09c6144400f8333169d00ce07780d9007e1b0c0e9837904a60d0408080330a81074e0eb8836835b10f42df40d98632036401f80ef0212) (q (ReplayFast.packedGroup 6 0x2344094814703d604d2049c179009e01140b680e30ba6024c0d94147808a038c098811c81e707ec5d840798d763102012c8af02e220da007c0f3008a06bc0bc8131023a051c02780fb04ba05bc0ca81bd039a01e4051823b04d900060078000801b0034012420f801a0f1a042c00d010901a60348000841709dc0004117822e0002104c27500010816135800084071f94000419d833a00020f0c1e10001039607280008117022c00040c5818a00020ffc33b00010346068800082cf00340b341ab835600020fcc26f0001032e065800083eb0a1c00041f185a200020f6c289000106e60dc800083d70a1400041e3842200020e2c3e30001025604a8000837f0ac400041b594a600020d7c2bf0001027604e8000834b105400041a185b600020cfc1f90001066e0f680008327078c000416182c200020c8c5d10001061e1cb8000830b099c0004183857200020a6c14d000105ee212800082f30f6c00041758e1e00020b6c7290001013e027800082c716ec000415f8c4200020aec3450001051621f8000827f172c000413d98f20002056c0ad000104ee299800082670a9c000413185460002095c3ad000104a61478000824f0f940004125995e0002091c2950001047661f8000823313ac0004115961e0002085caf5000104163fc800081f71bac00040f583360002076c5f90001038e2cd800081c3164400040db841e000206bc2150001033e1d28000818300341cc40af81ae000204bc5ff0001024e1d38000811f164c000407d8b2a0002033c59d000101762bb800080b3255c00040558cba0002028c39f0001012e1d08000808f16f400040458cc2000201fc0010cc2113c649403783260002017c001009e19842ce829b187e019c2d6814e8043000402786610b360e9c02c400d8b020002004c0050672134c3d38123001a08fc1d54001808a015401b80090d7601444a7804700a20084084800100960024332803f06e21a9c15b802f0bbe2d444d1812711fe24c427084af0a822ef427a813a808f00fc0258177011e012c0bb84c50012199434187c30f961bb401088e9007e080c00486650002131461780e70e86024459580da804301540108037865e0022010c0cf00420024332803f02ee1314070804b18e21f0c01b820314e900de010817700121994025803f18e21f2c4d780e1098a13ec0288c690bbe1a9c4a74021819e00fc025800100121af40758203006e1b8c27d88ff11760084017c15b115d008627d80eb026600fc53b80470e7e260c4a784e10002002401f85130ab224c45a882bd080a0eec017864d094607c40838021030500de01f800101d6253c01b86a7095e2d44093893080ab002435d80510002253c11780b90125014635e800880970024024c6bd03bd010607980fb0f7d00be32586a2802f0d2c020400180121af400486bb000203041b1803f04120114004866502ee04f43a2896512fa1f0c4a781df0d06014446184b90cbe08bc2ef80af1261000600486bb008a002c4a78143008a077c0eb80c106c600fc45783dd0952000447f8175096a2494498865f045e04c2000c1df007e03041b188af15821d144be80450412005c04b81df007e03041b18ac10e8a25f45b58747131e1cfc1ee84a905da0114472880d01d612bc4988405077601542ef85f1046a00040c1804b0d4e0e3c66b4001807e17c43aa898305da0824004868d00420dbc5fb804900fa06fc2c18001005d015601f81df01820d8c1ee84af12620eec20280eb15821d144be8b6b0f361cfc3aa84a905da0114472880d03ae0824004863d00aa0a5c1c783930092060c025805d0ab20c2c1108b671599012e35186a70c9a192c0f58559051a1274293828a802f00fc00b804b0bbe230a067c6bb0011030600486bb007e077c02280c1129e10a402840c183be01144a783710416017404bc429124901762ef824b007e0824004866508b6268c47f81430b7e22bc0258437030a1a943268c1d11920d6c13d83dd044212bc1858930808b1afc0044033863e0c941a4400980660022011c321012e0ccc1184009808a008c61e80088047197c01180b90d4601745a84045819e00fc02280090406010c38a404781d629dc1e28bf30e7e1d1c3a280471306263c373897d0182089a067c009019e30f206dc2ef10ca333206cc1470625033e00480cf008a1c5401f808f0669033e00486c9019e00fc02280230012249440682b7097a0fac01b87c301da036c4bb831b05f6118c235839301b209941a581fd169d036640680930d4e139c2ef83850b11033e011815b007e0024364804b80962492020c2650fb1008e01180f70011008e01f820901760024020836300461b240ef880d106e010c68c82df048d008e0208363004600fc1048009008a010c36489250cbe033c2ef86a103fa265a067c65f064233fc25484b3098e24c447f87a7089a04741dd88af17720bb400e838d00aa0f341c782a517860ccc4cb40bf90da00144524041807e00241af8041008a1b24028c837011e2492020c0090392033c364835f124a00fc0048023064206bc25e803707d6034c3e589af141223241a380bf03fa009c1bc8051043603f4020801b016a0d2c13e40bf80460c841a383510c9a0142001c54d0542000a016c2f506da08b2011c00901ee0114004803f004607fc333856b011e00b468c40238012) (ReplayFast.packedGroup 6 0x3c00180bb0066042401f8069013e249c458890110f2253c260815103f60b5c60087cb044226bc0118a07019a046c069802704fa02d407e409f86ca12ec07786c303f622bc51f88fe80d3000c027815d00d2249c4588879129e0bb40fd82d70e8620e4052809f0666008c30c8221081102960fe81d280d30574001804f06ca12ec07786c303f60b84457808f0e7e260c0408616807f00cc084800302aa0cfc01f809f008601f42a184e100d1027e1b4836b0236014c3ec403f809e0ccc07a803e80fb0424021854080d3052c0bf40438682094c066403f8486008a007c033027200240a98321007e000c05d803d0016010c19e80d91a0a1b0c49388b1001e232c51c835b0f821f2c4c189af0622034c0e183bd02be088419381070e020dd2021c0330272002c01e80030176010c361892702ee003c4658a3906b6259c5a54043806600240a982b2807f0f0c125800b0d860032019c0f703ea000c01086c9124a077c017c1fb0085008602a86930d4a1a8c1328020801f092c006800a80130c84191807c8007000c0078033007e01a401986bf000600fc0ce802f001e011419c800907ce15340d38099032d00fe1df800f008a113c28b866303260c0c1ff80f9040500ce001800f007e00cc14e81d7012703c40344033800600bc01f83210066027c052804508b6013c0db8d0501720ef4049809701da0c24227851704c603840be83cd018902e60178003001e012c26f815d028a05ec0c1807f05910296022845b068e27441fc80b9186e30d4312886b05da06dc2598d248067000c01f8321008a0294049809701da00cc18440938642000c02286a10f3214a404940a5807e027c017845b000606dc027804513860bac226800f09a60c840718c21068e0fe461b813f10d604b4216409f8bee003a049c1fd061100fe12f8002805f07d4001c02f001e050c03c802f008a003c004819d026a000c3628879119624cc0fd82ef06b6202a001c045001e002419c8321009e0bfc01f81811722047c001835080fb08ec0ba402f80f203dc03e802f0126003c0eb829d013e22c44a78879119607ec1ad8a0911821d1405286e70b920884011c14f02ba008a04fc00f03ae341414e8365013e1b0c45781df11fe349425a893102b2077204fc161028a177c0f78d2b12d61f5404f84fb0d3a1a1c5f5409f801e075c14e81ad0a820d0401380a2812716d4007407d81ee00bc03c807d009e003c190829d01c601140eb81fd0692009c08e834102da028c271843a80fb0c84022804f02f203ec04f80930666036c468865b0aba0c1c08e834f036601f204fc04f013e003c02281e101f6201406583bc818702ec5d78a7a811f22bc56081de805f01e40078045009e048c09a829d0192030c0eb80f1015e07c40178133038a023c0e387be815f02bc07a8906826b30f4091c0790269038e022844f1312069409183fe8193003c14e8321008a013c0f0817901f607fc0b481ed028e038c22781990a22032427c8099034610ac2a24169808a013c0bc80fb03fe06bc106814713120e1a09ac321001e1b140eb80b681e306642888540819733a44e140c5809e05f45ba809e81870c84007804f09be05740a281330fd20714062844f0712021607881b4801f003c214800f0d920212056c6c90195003e50e80ad0176030c0078045006e03dc0e081fd023a05b409a84e310f2098449984b902e205a4104816f120105c601b887901760584480894f02df1a0c0c480f2826b003c01b80c3038207f41b2813502d203bc36188ff10ea26c20b6c2c9034105a60a2805b058e0b24156813d082200e437e81090a7d04d600780c3038207f408e8045006e0efc027816100fa019c0c581ef058e0b243e284e305d609841f383f5068216ac5e940ad8186003c01b80f7038207f405680af03721b0c48340ad808a047405680bb077e013c0b081f100ce062c0f786830f9626bc391813510f2240448387bf1686138c1818be1152104d608e804500ce07bc05681f111a22d6c36181688187097c03c40218d920822007c00f08521b240fa813508b604bc457400f8186003c41c88b10cd60bb40b781711202062c0b6894f0d061f2c39180f310f200840f78d0d06b60d8c01e88ca82db003c41c8171031622c433586830f9626bc0b681ef03fe281c19f80df02a905b60b68141867e05020b8c00f107222c41768321009e0f0c0b0815d028a061c0b88209001a092c19f87e9032a0eec1b18933097234920b7c00f1879030e03c86bf01860aac0de816f045e01140b0818700b605ec076824c837b1af4457416f8316116c35e812f83be06dc45a40cb91fe0b7c0ef40c381960aea007c69300f205bc362800f158a04bc1b281ef14f61cfc4c1804f02ba020436180c3106d065602d8057021214fc21e819682df003c362807903fe05c419f816f02a905c60ae81870265003e562800f028a1b1403c812f82de0d940228057025e237446081fb01dd00860a281790041003e3628079028a003c0b7c6c3004905b6190804f02f205cc0a3400f828a0c84027804500ae0554097833f077a05e407d81af001e05f411b8386826703140e281ff0642013c02287e9071204cc03e811d0666090c01141699192270432d41358952256c469844d08fe0392094c045020a122407a877c81c70a740278045005605a402b82830cb2))) (q (q (ReplayFast.packedGroup 6 0x7c446880850f7d000600280008023000c00488390cce23a440880f7000e003c0088927098a31c40c787cb119626bc37680a71266006c43c8063016222c418e82170045006e41c80df0032074407f88b08033232c0538933107204dc15988b103622e32008c0030012003c41c866701ee001c0c380a7009a24cc00c84b909c60044341890710f21f2c4d78a870162232c045820b04d21efa007cc410013002435d800f0d86006a000c00301ee075c2708007008e0cf4000402b81ee075c270800702b20c7c2a0889d02e60d6200dc007003624941e08930801f001c07b84e10096061c0d580a70d86000c33381df101a078c4988367028607ec457808f003e0bb456588b504521cfc06182d5056a044c248827f0c29000603b84030002003a004c6c30012001c49288d9106d006e07b80a68013000c004804d01ee061c025800701de1aec00c84e306ce1b0c0018711106e24c45a784b901be017434187cb135e02c418b81b903de041200cc0f700b6061c0258045000e06fc544813d0caa114437e803100720f84082843717b20d1a008c0f709c6016c0c3804b000e011c0cf812707be01c429388d1068606d437e80190ba60462004c0f70d76029a003c0f7000e00440048927003600ac4a7802f0286000c43c82d703f6199c45883ef0452183c60084af07ee24ca017c003005603dc00380090036199c2708109000a011c19e8077080600f44588157018e034c4658d0508020b6406d897b11c6066a015c0091881006e00180f7000e0044493866709c204240688879129e3104055803311620fbc05782290c1e18b403e84fb07ee059c25783fb18020e3c0f7810b068d002607b800709c20424077800900361aec01983650d86014c2df81ad0a8210dc0ac8341169e24c405184af031a22d4457401b89760046270802b00ae04f2004c0f7000e006c27086bb0d86040403e4007800603dc1e18667005e20444748839001221e44a7803b03f6001c26280e718e21d0c3e587c30c860bc4179872312ee02240ed86d90021001e1e18839001221e400388b1124e0114025805b00ae0984544809509720fac3e589af1412002c4654007800623a4408800705da08a4493816500ae025201dc02f01ee253c00480370d7a00fa01bc33f02a9002641c80dd129e0024493803511621af40b540358006199c63887cb135e334c1ad88cb0d7a00f2004c0570012067c020402f81ee03bc01786c306ca07ec41b809109760114025805b00ae04f413080d300e500be1e1802f0d761b0c01f80030cce2034457883711ca0b8411484c518e21d0c3e087cb0f8608040f98985135e25dc1c1808d041d00be25d80450096016c02b808b090a0edc241401b8392011402584df005606ac0da82a9010e0e8c32c845119ee07e4094401193260302005c003043e06a40f44009833e012c02281850916035c46840038012004400280030016006c01b802f02b600d4035836300760fd419981c110d622f40e581e680770d8c197803b05de01240fd86bd15ce1f1201dc0eb1172218c0a883b90f9500d618c8363006a12f428380eb154900d605f88f5117e0bbc096402f86720014001815d03ea00d401781d709c2010c03a843d03aa0fa401d810280870efc027837b01fa09041628230805f00140fa803502ba0ce402a83bf0632000c02783630d7e02041f388490086028404c854d062a1abc279805905d60c0401780cf024a07bc03680a91a4a21ba036cd25017d00de02a83bf0006013c17f89710729006e004806d0021005e0ef8a09119100460058335002e004400d8037015a01a201bc003069a199434187cb135e02c4024401b83ea002a008c00b001200dc027815d02f607d401a801b03fa01e40e0801080f3002c00b81f5066a01e4283807a80f3000c38a401b80161afc0134017801601540048037066a000c0068ad103ea064409d8c37017613ec13280170d0621ac07387c303f629d2008c01b002200ba01ac055077e0c0c163819302c6115c04e402f821a0e1c092400b8016000c004800500f2025c4938879006a00bc0a140978d8a050a03cc00900da002a028ca091195010e26c87ce801701e40018009077e002c4938839017613140218051006e240443c86830d961f2c4d783f501620c8c01140518006249c26283bf02ba00dc040894f10f20fac3e589af01621b2401140438006002c4938839098a002403c8c3d038205ac084894f03fa21e408d890707d61f043e587830e46014448080f3008501464a780bb0006249c1df804f02ba014421b80810c6e150c499853906822cec05183b3016605f421082210b9202ba040c3bf009e0c8c0dd400b8102002c46c8718810301e400186c500860d9425d86c303be20dc0fd80908087002401fc04307cd00ce0cc83690a8100260198009007e01a2035c055012e223a034c0550d4a06440538120807f00cc00480278d7a045a007c0c70205003602a83710d4900260198003009e003c03c8009001a249c458887905da009c1b18ac11a4a1cfc25484c1095e260c480893302ba01aa013c32101d2008a006cac500160d9c17686c3197e159c39f896513061f0c027893102a223fc0ae80808017000c25d400980f2003c00180bb0066092c05e8927116203ac004891b12ca1f0c0058a390019002600483210047212c05b400f80f2) (ReplayFast.packedGroup 5 0x341b18017001e086447b8867095e3492004c00312020fbc43c89330c1e08a4004401b800e16d40024017853a024a008c00700421b0c005c00103be22bc0018229003e183c1a1815911fe24c4004c0030ac21f044c287b30c7e00a41a14005800600843338007000200240058177000a004434187cb0dda1c8c07f801700d2007443c4017863a00040fa803f1202009443c40058006001c0058177000200840048667000a005c06f86830f9626bc48d801980d222c200bc003000a001c00581770002008400481f512020b4c06f87cb135e1bb4543801902810046005801103bd00160018007001605dc0008021001200540068017102223a448088b111960b4c3e087cb130626bc00d8023000a0d6c01a8d2b01aa249c10381f7039e1b54499802d076a043c02f4023800e037401b401b800e006c005c6c30015005e003803d067e0522005c0030002001c01080090cce077c34187cb0f861bb4011831d00160d9c165801711fe20dc012c0df05c606c405b40178006002433386830f9626bc00a80b1133a209c416864107ea073c3078305105d002e00180210046000400380090cce077c12586830f961c8c4d788ff106e004c0128017014e002a012c003019a0b3c1298b17068201940f783430262204a011c0030002001c01080090cce077c12586830f9626bc19f802306ca0b844ce4023800200940aa400b863a002a004c003002a23740e780088043001c35d86bd022e253a00ec0f312010046000800702ee062c008801d1a8e02c200ec007003700344a7401183ea253a004c18b07e620b2003c6c900060ca435f801103ea0004003800906720fd40ef88ff0c1e0d8c09682eb0c82291c182893080130ca400881f50002077c47f88af06c6131c45a40078652004400381f4800b014443c4001800a00040048068801f000c45282ed0c5621b2004c001004e001636480030012003c000801b0672001400080550096137c0d5807f03c6045403382c70d7e0c743508a45132e112c00e818d00de020a007c00f0d92000c000801b83ea199c0088363124a12f428382588023015435286a304ca0452007c009000207d436480030096137c03f845b0356015445781df022a007c3508067025e183c4cb84b3040a24c40f2844b01c90026000800900d2002401380008013000401081f50d92001e001866703be20dc68e80b08003000c00780110012199c474881101ee001c0a188b10036249c015800101d624cc4a7887907de12bc222861107d6026c45d87c10f96101c2808983135e1d7c0ec8111140d006e00182ed029a21e44a7822900360d8c2db401b8356061c270808b015e)) (q (ReplayFast.packedGroup 1 0x44005801b0026003400481cf02b20c7c26b849d180e227432a864b08a633dc09585d307ed0036003802100220062004c00303ae0004176800903ea) (ReplayFast.packedGroup 0 0x21000a000419c831d00c100060018007000a075c0108001002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425680 : (runProg 6 (evenMask 217) (s2425680,get4 s2425680 0) p2425680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h26 h28 h52 h58 h60 h64 h90 h94 h95 h96 h120 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2425680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3924,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u26 Z878 26),(R u101 Z1899 101),Z2797⟩,⟨⟨Z285,Z4003,Z285,Z285⟩,(R Z1049 u5 5),Z2161,(R u121 Z3041 121)⟩,⟨⟨(R Z490 u90 90),Z4112,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u121 Z1276 121),Z2336,Z3390⟩,⟨Z662,(R u37 (R u1 Z1672 1) 37),Z2541,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3944,(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,Z1957,(R Z2853 u120 120)⟩,⟨⟨(R u71 Z330 71),Z4039,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1109,Z2219,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z526,Z4134,Z526,Z526⟩,(R Z1362 u28 28),Z2368,Z3469⟩,⟨(R u7 Z725 7),Z1752,Z2594,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3963,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R Z2061 u120 120),(R u57 Z2927 57)⟩,⟨⟨Z386,Z4057,Z386,Z386⟩,(R u71 Z1158 71),(R u60 Z2237 60),(R u64 Z3272 64)⟩,⟨⟨Z573,Z4153,Z573,Z573⟩,Z1447,Z2414,Z3564⟩,⟨(R u96 Z790 96),Z1817,(R (R Z2695 u120 120) u124 124),Z3858⟩⟩,⟨⟨⟨Z160,Z3982,Z160,Z160⟩,Z1003,Z2122,(R u121 Z2980 121)⟩,⟨⟨Z453,Z4092,Z453,Z453⟩,(R u96 Z1213 96),Z2267,Z3328⟩,⟨(R Z620 u5 5),Z1508,(R Z2484 u128 128),Z3620⟩,⟨Z833,Z1866,Z2754,Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z882 26),(R u37 Z1911 37),(R Z2802 u120 120)⟩,⟨⟨(R Z295 u69 69),Z4007,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1058,Z2167,(R u57 Z3116 57)⟩,⟨⟨Z496,Z4116,Z496,Z496⟩,(R Z1282 u90 90),Z2345,Z3427⟩,⟨Z678,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u52 52) u58 58),Z3715⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3949,(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,(R u37 (R u7 Z1974 7) 37),Z2863⟩,⟨⟨(R u7 Z340 7),Z4043,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1123 u94 94),Z2223,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z540,Z4139,Z540,Z540⟩,(R Z1366 u28 28),Z2372,Z3505⟩,⟨(R u71 Z742 71),Z1756,(R Z2619 u52 52),Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3968,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z969,(R u57 Z2074 57),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z418 65),(R Z4061 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1171 71),Z2241,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z584,(R Z4158 u120 120),Z584,Z584⟩,Z1470,Z2424,Z3570⟩,⟨(R u96 Z796 96),(R Z1839 u52 52),(R u37 Z2703 37),Z3863⟩⟩,⟨⟨⟨Z178,Z3988,Z178,Z178⟩,Z1017,Z2135,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z458,Z4099,Z458,Z458⟩,(R Z1231 u120 120),(R u37 Z2285 37),Z3336⟩,⟨Z628,(R Z1524 u32 32),Z2488,Z3644⟩,⟨(R u65 Z849 65),Z1870,Z2765,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,(R u101 Z1934 101),Z2807⟩,⟨⟨(R u7 Z306 7),Z4011,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,Z2174,(R u57 Z3124 57)⟩,⟨⟨Z509,(R Z4124 u120 120),Z509,Z509⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),Z2356,Z3433⟩,⟨Z696,Z1726,Z2579,Z3746⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,Z940,(R u101 (R u71 Z2000 71) 101),(R Z2882 u52 52)⟩,⟨⟨(R u7 Z344 7),Z4048,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2227,Z3231⟩,⟨⟨Z545,(R Z4143 u120 120),Z545,Z545⟩,Z1391,Z2377,Z3515⟩,⟨Z758,Z1763,Z2642,Z3823⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,(R (R Z994 u28 28) u52 52),(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z431 65),Z4081,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1183,Z2251,Z3319⟩,⟨⟨Z595,(R Z4164 u120 120),Z595,Z595⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2434,Z3578⟩,⟨(R u96 Z800 96),Z1846,(R u37 Z2719 37),Z3874⟩⟩,⟨⟨⟨Z183,Z3992,Z183,Z183⟩,Z1021,(R Z2142 u58 58),(R u57 Z3013 57)⟩,⟨⟨Z470,Z4103,Z470,Z470⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2311 101),Z3351⟩,⟨Z635,(R Z1577 u32 32),(R u57 Z2499 57),Z3658⟩,⟨Z865,(R u37 Z1885 37),Z2772,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z911 u90 90),(R u101 Z1938 101),Z2843⟩,⟨⟨(R u71 Z320 71),Z4016,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1103,Z2194,(R u64 Z3173 64)⟩,⟨⟨Z520,Z4130,Z520,Z520⟩,Z1341,Z2362,Z3445⟩,⟨(R Z704 u94 94),Z1735,Z2590,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3958,(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,Z2050,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z365 71),Z4053,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1143 7),(R u60 Z2233 60),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨(R Z569 u28 28),Z4148,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u96 Z1426 96),Z2382,Z3530⟩,⟨Z776,Z1788,Z2677,Z3830⟩⟩,⟨⟨⟨Z155,(R Z3976 u120 120),Z155,Z155⟩,Z998,Z2112,(R u121 Z2944 121)⟩,⟨⟨Z447,Z4088,Z447,Z447⟩,Z1201,Z2258,Z3324⟩,⟨Z599,(R (R Z1499 u95 95) u125 125),Z2463,Z3603⟩,⟨(R u96 Z804 96),Z1857,(R u101 Z2738 101),Z3881⟩⟩,⟨⟨⟨Z189,Z3997,Z189,Z189⟩,Z1028,Z2148,(R u121 Z3037 121)⟩,⟨⟨Z481,Z4107,Z481,Z481⟩,(R u57 Z1251 57),(R Z2325 u125 125),Z3384⟩,⟨(R Z646 u69 69),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R u121 Z2523 121),Z3666⟩,⟨(R u26 Z873 26),(R u101 Z1891 101),Z2784,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3925,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z879 26),(R u101 Z1901 101),Z2798⟩,⟨⟨Z287,Z4004,Z287,Z287⟩,Z1051,Z2164,(R u60 (R (R (R Z3076 u28 28) u52 52) u58 58) 60)⟩,⟨⟨(R Z491 u90 90),Z4113,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u121 Z1277 121),Z2340,Z3401⟩,⟨Z668,(R u37 (R u1 Z1677 1) 37),Z2547,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3946,(R u1 Z37 1),(R u1 Z37 1)⟩,Z919,(R u37 (R u7 Z1962 7) 37),(R Z2855 u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4040,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1112,Z2220,(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,(R Z1363 u28 28),Z2369,Z3477⟩,⟨(R u71 Z733 71),Z1753,(R Z2615 u52 52),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3964,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,Z2064,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z389 1),Z4058,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1161 71),Z2238,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z575,(R Z4154 u120 120),Z575,Z575⟩,Z1456,Z2415,Z3566⟩,⟨Z791,Z1818,(R (R Z2698 u120 120) u124 124),Z3859⟩⟩,⟨⟨⟨Z161,Z3983,Z161,Z161⟩,Z1008,Z2126,Z2999⟩,⟨⟨(R u26 Z454 26),Z4094,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u96 Z1219 96),(R Z2274 u124 124),Z3331⟩,⟨(R Z621 u5 5),(R u26 Z1517 26),(R Z2485 u128 128),Z3632⟩,⟨(R u65 Z840 65),Z1867,Z2760,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z884 26),(R u37 Z1913 37),(R Z2803 u120 120)⟩,⟨⟨(R Z296 u69 69),Z4008,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1060,Z2168,(R u57 Z3117 57)⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,(R u26 Z1305 26),Z2348,Z3428⟩,⟨Z679,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u52 52) u58 58),Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3950,(R u1 Z44 1),(R u1 Z44 1)⟩,Z932,(R u101 (R u71 Z1988 71) 101),(R u64 Z2867 64)⟩,⟨⟨(R u7 Z341 7),Z4044,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1124 u94 94),Z2224,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z541,Z4140,Z541,Z541⟩,(R Z1388 u95 95),Z2373,Z3508⟩,⟨(R u71 Z746 71),Z1758,Z2627,Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3969,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,(R u57 Z2080 57),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z422 65),Z4063,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1174 71),(R u60 Z2242 60),(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z588,Z4160,Z588,Z588⟩,Z1472,Z2427,Z3572⟩,⟨Z797,(R Z1843 u52 52),(R u37 Z2710 37),Z3864⟩⟩,⟨⟨⟨Z180,Z3989,Z180,Z180⟩,Z1018,(R Z2138 u58 58),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u26 Z459 26),Z4100,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1235,(R u37 Z2294 37),Z3337⟩,⟨Z629,Z1564,(R u57 Z2490 57),Z3645⟩,⟨(R u65 Z851 65),(R u37 Z1873 37),Z2766,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,(R u101 Z1935 101),Z2811⟩,⟨⟨(R u7 Z316 7),Z4012,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1091,Z2179,Z3158⟩,⟨⟨Z512,(R Z4125 u120 120),Z512,Z512⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2358,Z3437⟩,⟨(R Z699 u94 94),Z1729,Z2583,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,Z2011,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z361 71),Z4049,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1137 7),(R u60 Z2229 60),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z546,Z4145,Z546,Z546⟩,(R Z1392 u95 95),Z2378,Z3519⟩,⟨Z759,Z1765,Z2644,Z3824⟩⟩,⟨⟨⟨Z152,Z3973,Z152,Z152⟩,(R (R Z995 u28 28) u52 52),(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨Z440,Z4083,Z440,Z440⟩,Z1189,Z2253,Z3320⟩,⟨⟨Z596,Z4167,Z596,Z596⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2435,Z3579⟩,⟨(R u96 Z801 96),Z1849,(R u101 Z2729 101),Z3875⟩⟩,⟨⟨⟨Z184,Z3993,Z184,Z184⟩,Z1022,(R Z2143 u58 58),(R u57 Z3014 57)⟩,⟨⟨Z473,Z4104,Z473,Z473⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2313 101),Z3352⟩,⟨Z637,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u57 Z2503 57),Z3661⟩,⟨(R u26 Z866 26),(R u37 (R Z1888 u5 5) 37),Z2773,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3940,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z912 u90 90),(R u101 Z1939 101),Z2845⟩,⟨⟨(R u71 Z321 71),Z4034,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,Z2195,(R u64 Z3174 64)⟩,⟨⟨Z522,Z4131,Z522,Z522⟩,Z1355,Z2365,Z3446⟩,⟨(R u7 Z713 7),Z1737,Z2591,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3959,(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,Z2052,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z366 71),Z4054,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1146 7),Z2234,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R Z570 u28 28),(R Z4149 u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1428,Z2409,Z3531⟩,⟨(R Z782 u32 32),Z1799,Z2683,Z3833⟩⟩,⟨⟨⟨Z157,Z3978,Z157,Z157⟩,Z999,Z2117,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u26 Z450 26),Z4089,(R u26 Z450 26),(R u26 Z450 26)⟩,(R Z1206 u32 32),Z2260,Z3325⟩,⟨Z602,(R u26 Z1505 26),Z2465,Z3608⟩,⟨Z806,Z1861,(R u101 Z2742 101),Z3892⟩⟩,⟨⟨⟨Z190,Z3998,Z190,Z190⟩,Z1032,Z2150,(R u121 Z3038 121)⟩,⟨⟨Z484,Z4108,Z484,Z484⟩,(R u57 Z1253 57),Z2329,Z3385⟩,⟨(R Z647 u69 69),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u121 Z2525 121),Z3668⟩,⟨(R u26 Z875 26),(R u101 Z1892 101),Z2786,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3926,(R u1 Z6 1),(R u1 Z6 1)⟩,Z880,(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨Z290,Z4005,Z290,Z290⟩,Z1054,Z2165,(R u57 Z3106 57)⟩,⟨⟨(R Z492 u90 90),Z4114,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u121 Z1279 121),Z2341,Z3424⟩,⟨Z673,(R u37 (R u1 Z1678 1) 37),Z2560,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3947,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,(R u37 (R u7 Z1971 7) 37),(R Z2856 u120 120)⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,Z1118,Z2221,(R (R (R Z3207 u94 94) u125 125) u128 128)⟩,⟨⟨Z535,(R Z4136 u120 120),Z535,Z535⟩,(R Z1364 u28 28),Z2370,Z3500⟩,⟨(R u71 Z736 71),Z1754,(R Z2616 u52 52),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3966,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,(R u57 Z2067 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z410,Z4059,Z410,Z410⟩,(R u71 Z1165 71),(R u60 Z2239 60),(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z577,Z4156,Z577,Z577⟩,Z1461,Z2418,Z3568⟩,⟨(R u96 Z794 96),Z1822,(R (R Z2699 u120 120) u124 124),Z3861⟩⟩,⟨⟨⟨Z163,Z3986,Z163,Z163⟩,Z1009,Z2128,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z455,(R Z4095 u120 120),Z455,Z455⟩,(R u96 Z1222 96),(R Z2275 u124 124),Z3333⟩,⟨(R Z625 u5 5),(R u26 Z1518 26),(R Z2486 u128 128),Z3633⟩,⟨(R u65 Z843 65),Z1868,Z2762,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3931 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,(R u101 Z1932 101),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z304 7),Z4009,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1064,Z2169,(R u57 Z3118 57)⟩,⟨⟨Z499,Z4119,Z499,Z499⟩,(R (R u26 Z1309 26) u28 28),Z2350,Z3430⟩,⟨Z680,(R u101 (R u65 Z1704 65) 101),(R Z2566 u58 58),Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,Z935,(R u101 (R u71 Z1997 71) 101),(R u64 Z2868 64)⟩,⟨⟨(R u7 Z342 7),Z4045,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1126 u94 94),Z2225,Z3211⟩,⟨⟨Z543,Z4141,Z543,Z543⟩,(R Z1389 u95 95),Z2374,Z3509⟩,⟨(R u71 Z749 71),Z1760,Z2630,Z3811⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z973,(R u121 Z2093 121),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z424 65),Z4064,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1177 u95 95),(R u60 Z2243 60),Z3317⟩,⟨⟨Z593,Z4161,Z593,Z593⟩,Z1473,Z2430,Z3574⟩,⟨(R u96 Z798 96),(R Z1844 u52 52),(R u37 Z2712 37),Z3866⟩⟩,⟨⟨⟨Z181,Z3990,Z181,Z181⟩,Z1019,(R Z2140 u58 58),(R u57 Z3010 57)⟩,⟨⟨(R u26 Z460 26),Z4101,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2304 101),Z3339⟩,⟨Z631,Z1565,(R u57 Z2493 57),Z3651⟩,⟨Z859,(R u37 Z1875 37),Z2768,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,Z906,(R u101 Z1936 101),Z2830⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4013 u120 120),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1097,Z2191,Z3167⟩,⟨⟨Z514,Z4128,Z514,Z514⟩,(R (R u26 Z1313 26) u58 58),Z2359,Z3439⟩,⟨(R Z701 u94 94),Z1732,Z2588,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,Z2029,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z363 71),Z4051,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1139 7),(R u60 Z2231 60),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨Z550,Z4146,Z550,Z550⟩,(R Z1393 u95 95),Z2380,Z3522⟩,⟨Z769,Z1773,Z2646,Z3826⟩⟩,⟨⟨⟨Z153,Z3974,Z153,Z153⟩,(R (R Z996 u28 28) u52 52),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨(R u26 Z443 26),Z4085,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1194,Z2254,Z3321⟩,⟨Z597,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2439,Z3589⟩,⟨Z802,Z1852,(R u101 Z2732 101),Z3876⟩⟩,⟨⟨⟨Z185,Z3994,Z185,Z185⟩,Z1023,Z2144,(R u57 Z3015 57)⟩,⟨⟨Z477,Z4105,Z477,Z477⟩,(R u57 Z1248 57),(R u101 Z2317 101),Z3353⟩,⟨Z641,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R u121 Z2516 121),Z3663⟩,⟨Z868,(R u101 Z1889 101),Z2774,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z915 u90 90),(R u101 Z1940 101),Z2847⟩,⟨⟨(R u71 Z327 71),Z4037,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1106,Z2217,(R Z3183 u58 58)⟩,⟨⟨Z523,Z4132,Z523,Z523⟩,Z1358,Z2366,Z3454⟩,⟨(R u7 Z716 7),Z1749,Z2592,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3960,(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,Z2055,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),(R u60 Z2235 60),(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨(R Z571 u28 28),Z4151,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u96 Z1437 96),Z2411,Z3550⟩,⟨(R u96 Z787 96),Z1813,Z2689,Z3835⟩⟩,⟨⟨⟨Z158,Z3979,Z158,Z158⟩,Z1000,Z2119,(R u121 Z2977 121)⟩,⟨⟨Z451,Z4090,Z451,Z451⟩,Z1209,Z2262,Z3326⟩,⟨Z605,(R u26 Z1506 26),Z2468,Z3610⟩,⟨(R u1 Z814 1),Z1863,(R Z2748 u125 125),Z3895⟩⟩,⟨⟨⟨Z261,Z4000,Z261,Z261⟩,(R Z1046 u5 5),Z2154,(R u121 Z3039 121)⟩,⟨⟨(R Z487 u90 90),Z4109,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u57 Z1254 57),Z2330,Z3386⟩,⟨(R Z651 u69 69),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u121 Z2529 121),Z3670⟩,⟨Z876,(R u101 Z1895 101),Z2788,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3927,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u26 Z881 26),(R u37 Z1910 37),(R Z2801 u120 120)⟩,⟨⟨Z293,Z4006,Z293,Z293⟩,Z1056,Z2166,(R u57 Z3112 57)⟩,⟨⟨Z493,Z4115,Z493,Z493⟩,(R u121 Z1280 121),Z2342,Z3425⟩,⟨Z674,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u52 52) u58 58),Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3948,(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R u37 (R u7 Z1973 7) 37),(R Z2857 u120 120)⟩,⟨⟨(R u7 Z339 7),Z4042,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1121,Z2222,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z538,Z4138,Z538,Z538⟩,(R Z1365 u28 28),Z2371,Z3503⟩,⟨(R u71 Z740 71),Z1755,(R Z2618 u52 52),Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z968,(R u57 Z2070 57),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z415 65),Z4060,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1167 71),(R u60 Z2240 60),(R u64 Z3278 64)⟩,⟨⟨Z579,Z4157,Z579,Z579⟩,Z1469,Z2420,Z3569⟩,⟨Z795,Z1831,Z2700,Z3862⟩⟩,⟨⟨⟨Z164,Z3987,Z164,Z164⟩,Z1015,Z2132,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u26 Z456 26),(R Z4096 u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u96 Z1225 96),Z2276,Z3335⟩,⟨Z626,(R u26 Z1519 26),(R Z2487 u128 128),Z3641⟩,⟨(R u65 Z845 65),Z1869,Z2764,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3932 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,(R u101 Z1933 101),Z2806⟩,⟨⟨(R u7 Z305 7),Z4010,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1072 u69 69),Z2170,(R u57 Z3123 57)⟩,⟨⟨Z503,Z4120,Z503,Z503⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),Z2353,Z3432⟩,⟨Z682,Z1712,(R (R Z2567 u52 52) u58 58),Z3742⟩⟩,⟨⟨⟨Z61,Z3952,Z61,Z61⟩,Z938,(R u101 (R u71 Z1999 71) 101),(R u64 Z2874 64)⟩,⟨⟨(R u7 Z343 7),(R Z4046 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1128 u94 94),(R u60 Z2226 60),(R u64 Z3220 64)⟩,⟨⟨Z544,Z4142,Z544,Z544⟩,(R Z1390 u95 95),Z2375,Z3512⟩,⟨(R Z754 u95 95),Z1761,Z2641,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3971,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z992 u28 28) u52 52),(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z430 65),Z4080,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1182,Z2250,Z3318⟩,⟨⟨Z594,(R Z4163 u120 120),Z594,Z594⟩,Z1490,Z2432,Z3577⟩,⟨Z799,Z1845,(R u37 Z2714 37),Z3868⟩⟩,⟨⟨⟨Z182,Z3991,Z182,Z182⟩,Z1020,(R Z2141 u58 58),(R u57 Z3012 57)⟩,⟨⟨Z467,Z4102,Z467,Z467⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2307 101),Z3341⟩,⟨Z632,Z1566,(R u57 Z2497 57),Z3656⟩,⟨Z864,(R u37 Z1876 37),Z2771,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R u101 Z1937 101),Z2832⟩,⟨⟨(R u71 Z319 71),Z4015,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1102,Z2193,(R u64 Z3172 64)⟩,⟨⟨Z515,Z4129,Z515,Z515⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2361,Z3443⟩,⟨(R Z702 u94 94),Z1734,Z2589,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3956 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,Z2048,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z364 71),Z4052,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1141 7),Z2232,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨Z555,Z4147,Z555,Z555⟩,(R u96 Z1425 96),Z2381,Z3524⟩,⟨Z771,Z1787,Z2676,Z3829⟩⟩,⟨⟨⟨Z154,Z3975,Z154,Z154⟩,Z997,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨Z444,Z4086,Z444,Z444⟩,Z1195,Z2256,Z3322⟩,⟨Z598,(R (R Z1498 u94 94) u125 125),Z2462,Z3601⟩,⟨(R u96 Z803 96),Z1856,(R u101 Z2736 101),Z3877⟩⟩,⟨⟨⟨Z187,(R Z3995 u120 120),Z187,Z187⟩,Z1025,Z2145,(R u121 Z3036 121)⟩,⟨⟨Z479,Z4106,Z479,Z479⟩,(R u57 Z1250 57),(R u101 Z2320 101),Z3382⟩,⟨Z644,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R u121 Z2519 121),Z3665⟩,⟨(R u26 Z869 26),(R u101 Z1890 101),Z2777,Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,(R Z916 u90 90),(R u101 Z1941 101),Z2850⟩,⟨⟨(R u71 Z328 71),Z4038,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1108,Z2218,Z3201⟩,⟨⟨Z525,Z4133,Z525,Z525⟩,Z1361,Z2367,Z3455⟩,⟨(R u7 Z722 7),Z1750,Z2593,Z3782⟩⟩,⟨⟨⟨Z87,Z3961,Z87,Z87⟩,Z958,(R Z2060 u120 120),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z370 71),Z4056,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1149 7),Z2236,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R Z572 u28 28),Z4152,(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1444 u90 90) u124 124),Z2412,Z3563⟩,⟨Z788,Z1814,(R (R Z2694 u120 120) u124 124),Z3854⟩⟩,⟨⟨⟨Z159,Z3980,Z159,Z159⟩,Z1002,Z2121,(R u121 Z2978 121)⟩,⟨⟨(R u26 Z452 26),Z4091,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u96 Z1210 96),Z2264,Z3327⟩,⟨Z609,(R u26 Z1507 26),Z2483,Z3613⟩,⟨(R u1 Z823 1),Z1865,Z2753,Z3896⟩⟩,⟨⟨⟨Z264,Z4001,Z264,Z264⟩,(R Z1047 u5 5),Z2156,(R u121 Z3040 121)⟩,⟨⟨(R Z489 u90 90),(R Z4110 u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,(R u121 Z1274 121),Z2335,Z3388⟩,⟨Z652,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121),Z3707⟩,⟨Z877,(R u101 Z1898 101),Z2796,Z3922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425680 ok2425680)
