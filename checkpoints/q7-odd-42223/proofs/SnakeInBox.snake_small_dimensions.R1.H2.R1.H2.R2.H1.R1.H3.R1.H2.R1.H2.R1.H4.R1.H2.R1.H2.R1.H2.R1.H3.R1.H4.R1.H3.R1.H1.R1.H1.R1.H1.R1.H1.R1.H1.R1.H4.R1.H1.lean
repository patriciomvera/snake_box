import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1662327 : Store4 := (node (node (node (node (node (lf 155653) (lf 97318390292645) (lf 9076798001593970114710) (lf 3293455)) (node (lf 1543675923) (lf 105015642742935) (lf 122610245099679) (lf 1245208)) (node (lf 6241394717) (lf 35738289045536) (lf 15638241481) (lf 123159664394326)) (node (lf 29140078338083) (lf 1925339) (lf 16577781943) (lf 29140078338083))) (node (node (lf 13221568645) (lf 12819243183) (lf 14967087323) (lf 3178801)) (node (lf 83417800140907063963435012) (lf 106115288703129) (lf 1859683) (lf 100067101294636)) (node (lf 12819112095) (lf 46734143692805) (lf 68726792429645) (lf 139654889193596)) (node (lf 12148056197) (lf 53331750395977) (lf 141304224653533) (lf 12148056197))) (node (node (lf 1155085) (lf 106114751766673) (lf 105181121531399715726917660) (lf 3195211)) (node (lf 118209782161559) (lf 8389140509) (lf 486445941139456036) (lf 123157382692916)) (node (lf 53328528744465) (lf 1026937276964839556) (lf 1957999) (lf 53328528744465)) (node (lf 15503646887) (lf 14698602707) (lf 141304358756543) (lf 15503646887))) (node (node (lf 1140957193) (lf 1466515) (lf 9298167940976811344028) (lf 3211631)) (node (lf 828750302635278472) (lf 12953575583) (lf 468430992672604198) (lf 125357211287616)) (node (lf 123708011454617) (lf 468414498119122952) (lf 67076786634802) (lf 123708011454617)) (node (lf 1044936280432230536) (lf 120960574963908) (lf 3195139) (lf 1044936280432230536)))) (node (node (node (lf 1204357) (lf 130303739125901) (lf 123709622509769) (lf 3211543)) (node (lf 14161240211) (lf 9076653869361651925158) (lf 53332622934096) (lf 100066027552796)) (node (lf 121506572230797) (lf 141300197744801) (lf 7449960547) (lf 138552827412566)) (node (lf 55528357404677) (lf 7315529805) (lf 8523849851) (lf 55528357404677))) (node (node (lf 1122313) (lf 12819226791) (lf 14967070931) (lf 3195197)) (node (lf 47832447000599) (lf 12819194011) (lf 7181492323) (lf 117659287601196)) (node (lf 14966579355) (lf 11953940561512800755716) (lf 139104127639781) (lf 14966579355)) (node (lf 125906229502117) (lf 123709085556881) (lf 139105000063196) (lf 125906229502117))) (node (node (lf 112710479126669) (lf 3557187619) (lf 121510733455517) (lf 3342667)) (node (lf 963857191877664914) (lf 8388976669) (lf 130307766132933) (lf 138550545711156)) (node (lf 88521357631641) (lf 179227241021511) (lf 1648378493627318318) (lf 88521357631641)) (node (lf 12416508069) (lf 1744981) (lf 9445881521099197104318) (lf 12416508069))) (node (node (lf 5435957257) (lf 29140413874196) (lf 53332690034775) (lf 3342703)) (node (lf 7969822190145161576584) (lf 140200686117039) (lf 8781695141208057757862) (lf 139650862661696)) (node (lf 1335331) (lf 128106595147913) (lf 2023603) (lf 1335331)) (node (lf 11745468587) (lf 51682885648454) (lf 3285391) (lf 11745468587)))) (node (node (node (lf 1089541) (lf 1062946280693907596) (lf 119311307448473) (lf 3326235)) (node (lf 46732801122323) (lf 9076653868811560468630) (lf 123710025212121) (lf 117658213859356)) (node (lf 120956816408716) (lf 1153027620231119024) (lf 15906726059) (lf 126459138850916)) (node (lf 11611185315) (lf 14832738501) (lf 16980599019) (lf 11611185315))) (node (node (lf 84122371432581) (lf 35737416622125) (lf 9224371956933029675162) (lf 3326269)) (node (lf 10256632915856673923090) (lf 137451705614490) (lf 15369789603) (lf 1409068)) (node (lf 1318945) (lf 117111478853765) (lf 139104127590573) (lf 1318945)) (node (lf 30239724199971) (lf 1728595) (lf 69827243663423) (lf 30239724199971))) (node (node (lf 918828891648401540) (lf 12282405043) (lf 123709890863261) (lf 3178845)) (node (lf 17593863946260) (lf 35738356211743) (lf 1044961022799544484) (lf 117659958689846)) (node (lf 123708011454623) (lf 15436677319) (lf 139654017663150) (lf 123708011454623)) (node (lf 15637880999) (lf 50583239802948) (lf 141304359002305) (lf 15637880999))) (node (node (lf 9731940489) (lf 12148162724) (lf 69825498701855) (lf 85772107743256)) (node (lf 10671595675) (lf 17114325175) (lf 1908841) (lf 126457259802696)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 1859795) (lf 11476967587)) (node (lf 15772016811) (lf 119311441748167) (lf 3178761) (lf 15772016811)))) (node (node (node (lf 4630618117) (lf 7449485359) (lf 1008925627905540248) (lf 3309861)) (node (lf 46730922074117) (lf 12953526455) (lf 141302345441441) (lf 1277980)) (node (lf 4228128799) (lf 1153027619828400288) (lf 9224444023324234498218) (lf 1884262)) (node (lf 125906229436579) (lf 14832738445) (lf 2056427) (lf 125906229436579))) (node (node (lf 10268844169) (lf 106114751783085) (lf 53332555767885) (lf 3227975)) (node (lf 100615582834835) (lf 4362510365) (lf 1053968771944571042) (lf 105565196386356)) (node (lf 53328528777241) (lf 125908377182341) (lf 1135037413930598572) (lf 53328528777241)) (node (lf 1324114369164197927) (lf 6107619411) (lf 69827176546366) (lf 1324114369164197927))) (node (node (lf 1302673) (lf 1499315) (lf 139103053717661) (lf 3277151)) (node (lf 119307817394327) (lf 69823216672815) (lf 61029808365639) (lf 109964048269376)) (node (lf 106113677893777) (lf 40136939708425) (lf 1007667) (lf 106113677893777)) (node (lf 15637880997) (lf 121510599237843) (lf 141304291655872) (lf 15637880997))) (node (node (lf 11879587985) (lf 34088551858214) (lf 140202833862875) (lf 105563317338136)) (node (lf 14698143899) (lf 9371810785588483047582) (lf 7047258185) (lf 125358553464916)) (node (lf 15235080355) (lf 876621) (lf 17114783975) (lf 15235080355)) (node (lf 3288703019) (lf 8191327264458147414166) (lf 3162383) (lf 3288703019))))) (node (node (node (node (lf 286725) (lf 97318390292621) (lf 123709622509781) (lf 3326223)) (node (lf 1812127763) (lf 135802505322647) (lf 1008928926708973726) (lf 138548666662936)) (node (lf 3394345040695296950284) (lf 106115691389089) (lf 128108541542600) (lf 125358687682646)) (node (lf 55528357404707) (lf 15705260236) (lf 16577650871) (lf 55528357404707))) (node (node (lf 13221601413) (lf 11745452199) (lf 14832853203) (lf 3211569)) (node (lf 1237015) (lf 12416622745) (lf 6913040483) (lf 105564659515436)) (node (lf 14966595743) (lf 55530236715013) (lf 68726792429613) (lf 14966595743)) (node (lf 15369412773) (lf 53331750395921) (lf 1153060609606910172) (lf 15369412773))) (node (node (lf 9887797112474236461060) (lf 12953460881) (lf 139103322218715) (lf 3244363)) (node (lf 118209782145171) (lf 3557138461) (lf 468429893160960036) (lf 125356405981236)) (node (lf 53330676293657) (lf 1630279) (lf 69826438324327) (lf 53330676293657)) (node (lf 127005875298467) (lf 14430134419) (lf 9445881521099734106334) (lf 127005875298467))) (node (node (lf 5435957261) (lf 1482805) (lf 9298154428528259072156) (lf 3244399)) (node (lf 972865490711134344) (lf 17114341567) (lf 495453140528185382) (lf 126456722931776)) (node (lf 123708011454609) (lf 468418346611163144) (lf 2056439) (lf 123708011454609)) (node (lf 1044936280432214152) (lf 120960776315076) (lf 3227907) (lf 1044936280432214152)))) (node (node (node (lf 1335429) (lf 130303739076749) (lf 119311441666201) (lf 3227927)) (node (lf 945853788618670227) (lf 9076653869361651925142) (lf 53332622934048) (lf 105563585773596)) (node (lf 87971467575436) (lf 141300197695649) (lf 16040960235) (lf 1835104)) (node (lf 55528894275589) (lf 6241755205) (lf 8523833451) (lf 55528894275589))) (node (node (lf 40133852274697) (lf 16040583343) (lf 14967070875) (lf 3244349)) (node (lf 30238650327059) (lf 12013887643) (lf 7181459491) (lf 123156845821996)) (node (lf 12819095703) (lf 125907840344261) (lf 130307900350637) (lf 12819095703)) (node (lf 125905692565637) (lf 123709085524113) (lf 140754468831452) (lf 125905692565637))) (node (node (lf 95118293049477) (lf 3557187603) (lf 139103053766813) (lf 3178833)) (node (lf 963870386419859607) (lf 1423205655460020252) (lf 128108474179749) (lf 139650057355316)) (node (lf 106113677910173) (lf 179227241136199) (lf 140203773485287) (lf 106113677910173)) (node (lf 11208532105) (lf 51132995624981) (lf 9445881518900173848766) (lf 11208532105))) (node (node (lf 3288604689) (lf 101167217918116) (lf 69825498701915) (lf 3252619)) (node (lf 972878685320454280) (lf 140200686117023) (lf 9076843046387410583718) (lf 116561655005256)) (node (lf 2617548835) (lf 128107668906181) (lf 2056419) (lf 2617548835)) (node (lf 11611234467) (lf 51682885648406) (lf 3293443) (lf 11611234467)))) (node (node (node (lf 872488965) (lf 1062944631225090188) (lf 1008925627905638600) (lf 3178785)) (node (lf 29139004497941) (lf 106115288719541) (lf 123710025179297) (lf 123155772080156)) (node (lf 120957017759884) (lf 1153027620231119008) (lf 16040943843) (lf 1867876)) (node (lf 12148056227) (lf 15906480325) (lf 16980599003) (lf 12148056227))) (node (node (lf 9731907717) (lf 35737416605713) (lf 1810525) (lf 3350935)) (node (lf 10256777031044749778962) (lf 137451705548954) (lf 15772475619) (lf 138550008840236)) (node (lf 35736342749209) (lf 125907571875973) (lf 130307497500845) (lf 35736342749209)) (node (lf 56628540137507) (lf 5839167571) (lf 69827243532351) (lf 56628540137507))) (node (node (lf 253969) (lf 1482931) (lf 139103322218653) (lf 3244381)) (node (lf 17593863946248) (lf 69823350956087) (lf 1062975421309026468) (lf 125356540198966)) (node (lf 88521223381137) (lf 15436792007) (lf 139654017630382) (lf 88521223381137)) (node (lf 11879620745) (lf 50583239802900) (lf 141304358772929) (lf 11879620745))) (node (node (lf 10805715085) (lf 12349513892) (lf 12913153249393756520478) (lf 94568200896536)) (node (lf 10537361555) (lf 17114325167) (lf 7047274597) (lf 1638472)) (node (lf 12013838499) (lf 8560262138234951729288) (lf 1859763) (lf 12013838499)) (node (lf 15771984035) (lf 122610110881991) (lf 3211529) (lf 15771984035)))) (node (node (node (lf 4630683653) (lf 7449468967) (lf 1008925627771322520) (lf 3326245)) (node (lf 46732801155093) (lf 106115288719513) (lf 8302034753247350751392) (lf 138548935098396)) (node (lf 6375612447) (lf 1613893) (lf 1941613) (lf 138553901154406)) (node (lf 12148121765) (lf 15906480269) (lf 2056411) (lf 12148121765))) (node (node (lf 110511187435657) (lf 12953460911) (lf 68725987057749) (lf 3260743)) (node (lf 118207768879251) (lf 8389140533) (lf 1876069) (lf 109963242962996)) (node (lf 53328528777233) (lf 1026937276964864197) (lf 1067481769849749676) (lf 53328528777233)) (node (lf 12282290339) (lf 14430150867) (lf 69827176415294) (lf 12282290339))) (node (node (lf 1433759) (lf 12282388643) (lf 139103053652125) (lf 3318163)) (node (lf 119307280507017) (lf 69823216672799) (lf 61029808136231) (lf 116561118134336)) (node (lf 123705863938193) (lf 44535120453641) (lf 811091) (lf 123705863938193)) (node (lf 828759099600830600) (lf 990910679573217476) (lf 141304157438144) (lf 828759099600830600))) (node (node (lf 14027071633) (lf 34088551858198) (lf 140202833862871) (lf 109961363914776)) (node (lf 14698111123) (lf 1581121) (lf 128108608659657) (lf 126458065109076)) (node (lf 15235113123) (lf 181426532859980) (lf 17114783959) (lf 15235113123)) (node (lf 7315267629) (lf 9076798002144061571222) (lf 3211535) (lf 7315267629))))) (node (node (node (node (lf 286739) (lf 130304007577771) (lf 119311441764553) (lf 3195157)) (node (lf 3025491222364862709779) (lf 135801968320663) (lf 1144037465621479582) (lf 94568469331996)) (node (lf 88521223397517) (lf 141300197744825) (lf 1925227) (lf 126458199326806)) (node (lf 55528894275619) (lf 5436448837) (lf 1144050110474928310) (lf 55528894275619))) (node (node (lf 13221798021) (lf 12819226795) (lf 16846135515) (lf 3326257)) (node (lf 30238247673875) (lf 12953526425) (lf 7181475939) (lf 109962706092076)) (node (lf 10671579287) (lf 55531042086981) (lf 59930162339885) (lf 10671579287)) (node (lf 15369281669) (lf 53331750363153) (lf 140754468946156) (lf 15369281669))) (node (node (lf 86321394720901) (lf 1466419) (lf 123709890977949) (lf 3260747)) (node (lf 118209782210711) (lf 8389042221) (lf 486444291670442020) (lf 126455917625396)) (node (lf 53330676293649) (lf 56630687899719) (lf 69826438324271) (lf 53330676293649)) (node (lf 1035927981531652258) (lf 14698569875) (lf 9445881521099734106302) (lf 1035927981531652258))) (node (node (lf 2214731785) (lf 3557187621) (lf 9298167940976408625308) (lf 3285391)) (node (lf 972878685320454294) (lf 106115691372719) (lf 9076870068535266394310) (lf 1572928)) (node (lf 8265006124671624773776) (lf 468418346611146760) (lf 2023651) (lf 8265006124671624773776)) (node (lf 1400875) (lf 1761367) (lf 3252619) (lf 1400875)))) (node (node (node (lf 1335443) (lf 792728653582860428) (lf 123709622493385) (lf 3277079)) (node (lf 29138736029715) (lf 9076626847213796245654) (lf 53332622835744) (lf 109961632350236)) (node (lf 120957017759898) (lf 141300197630113) (lf 15906726115) (lf 138553498501216)) (node (lf 10773132750418740527108) (lf 7315628109) (lf 8523833435) (lf 10773132750418740527108))) (node (node (lf 1188963496839159812) (lf 8781505959783715651750) (lf 14698569883) (lf 3277117)) (node (lf 47832446984211) (lf 104465551409306) (lf 15504023779) (lf 125355869110316)) (node (lf 14966841503) (lf 112713432342661) (lf 139104127639725) (lf 14966841503)) (node (lf 125906229436549) (lf 123159329734856) (lf 2089087) (lf 125906229436549))) (node (node (lf 112710479093893) (lf 3691405347) (lf 139103322218709) (lf 3211601)) (node (lf 963870386419851410) (lf 1564735) (lf 1062977070778040516) (lf 105565330604086)) (node (lf 123705863954589) (lf 127008023060679) (lf 139654017663206) (lf 123705863954589)) (node (lf 12416589991) (lf 46734814781461) (lf 9408965512754617893054) (lf 12416589991))) (node (node (lf 5436088337) (lf 12349513906) (lf 69825498701911) (lf 3187075)) (node (lf 1269787) (lf 12819292335) (lf 9076870068535266164902) (lf 117661166649416)) (node (lf 6644080675) (lf 128107668971721) (lf 2056403) (lf 6644080675)) (node (lf 15772000427) (lf 47834259308566) (lf 3326211) (lf 15772000427)))) (node (node (node (lf 2483101701) (lf 1062946280693858444) (lf 1008925627905638552) (lf 3178789)) (node (lf 46731190542357) (lf 12416639157) (lf 141302345474265) (lf 125354795368476)) (node (lf 2214846491) (lf 1153027620231053472) (lf 16040943787) (lf 138553766936676)) (node (lf 15369281699) (lf 13758931085) (lf 2072827) (lf 15369281699))) (node (node (lf 10268778629) (lf 1369121227842879504) (lf 53332555817045) (lf 3178821)) (node (lf 10256777044239291965458) (lf 137450900242586) (lf 15504007331) (lf 139649520484396)) (node (lf 53330676293663) (lf 125908377247941) (lf 139104127393965) (lf 53330676293663)) (node (lf 56628540203047) (lf 6107603027) (lf 69826438225983) (lf 56628540203047))) (node (node (lf 385055) (lf 12148170915) (lf 139103053717709) (lf 3277149)) (node (lf 17593863929864) (lf 69823350956079) (lf 1892455) (lf 1490998)) (node (lf 106113677893785) (lf 1646665) (lf 1007715) (lf 106113677893785)) (node (lf 15637815461) (lf 46734747664404) (lf 141304224555201) (lf 15637815461))) (node (node (lf 14026940557) (lf 1499191) (lf 12913288357382577635358) (lf 98966247473176)) (node (lf 14698127515) (lf 17114325151) (lf 57731273498697) (lf 138551887888456)) (node (lf 15235063971) (lf 8560262142083443769480) (lf 1728691) (lf 15235063971)) (node (lf 1053937981860438178) (lf 122609976631495) (lf 3326217) (lf 1053937981860438178)))) (node (node (node (lf 4630814725) (lf 7449600047) (lf 1794139) (lf 3227943)) (node (lf 46732801187861) (lf 12416639129) (lf 9445746397716005126304) (lf 139648446742556)) (node (lf 6375596055) (lf 55530505183301) (lf 68726792478821) (lf 2064508)) (node (lf 11611185285) (lf 8707854109071898083468) (lf 2072701) (lf 11611185285))) (node (node (lf 13490069641) (lf 12953460909) (lf 53332555767837) (lf 3342663)) (node (lf 100615985504407) (lf 4362444829) (lf 55531981545509) (lf 116560312827956)) (node (lf 53330676293661) (lf 1026932878649892996) (lf 1135037413930401964) (lf 53330676293661)) (node (lf 12282355879) (lf 14698586323) (lf 69826371108926) (lf 12282355879))) (node (node (lf 11678236816) (lf 12282388627) (lf 9298167940976811344076) (lf 3342687)) (node (lf 119309428072601) (lf 12953575607) (lf 495453140528414790) (lf 117660629778496)) (node (lf 123708011454621) (lf 44535120437257) (lf 811059) (lf 123708011454621)) (node (lf 1044936280432230564) (lf 120960776315090) (lf 3162371) (lf 1044936280432230564))) (node (node (lf 7674638256168252833928) (lf 30239925518358) (lf 140202833862815) (lf 116558433779736)) (node (lf 981871590655615122) (lf 4362592305) (lf 15638257893) (lf 1736788)) (node (lf 8338730055520019054755) (lf 1794253) (lf 17114783927) (lf 8338730055520019054755)) (node (lf 7315234853) (lf 9076770979996205891734) (lf 3244303) (lf 7315234853))))) (node (node (node (node (lf 141839281831940) (lf 130303739125925) (lf 119311441764505) (lf 3277077)) (node (lf 10403111059) (lf 7010591510958326464662) (lf 1843297) (lf 98966515908636)) (node (lf 121506840682651) (lf 141300197744817) (lf 7449976939) (lf 1753174)) (node (lf 55528894341157) (lf 6241787981) (lf 2056315) (lf 55528894341157))) (node (node (lf 882795696314450053) (lf 16040452267) (lf 14832853147) (lf 3178813)) (node (lf 30238650343447) (lf 864792845495992472) (lf 6778806307) (lf 116559775957036)) (node (lf 12819095707) (lf 55531042021381) (lf 13429788191944845393964) (lf 12819095707)) (node (lf 99517413499013) (lf 1513254010118275088) (lf 140754468946140) (lf 99517413499013))) (node (node (lf 95118293082253) (lf 3691421747) (lf 139103053766869) (lf 3293515)) (node (lf 819742003801809042) (lf 8389042205) (lf 486445941139210276) (lf 1474612)) (node (lf 87045020344130017658339344) (lf 179226167279687) (lf 69826438291503) (lf 87045020344130017658339344)) (node (lf 11879637157) (lf 981902380739747986) (lf 9445881521099733975230) (lf 11879637157))) (node (node (lf 3288473609) (lf 3557072917) (lf 1826911) (lf 3309935)) (node (lf 972878684850667656) (lf 106115691372703) (lf 9076870068535266394278) (lf 138551351017536)) (node (lf 8265006124671624741008) (lf 128107668906183) (lf 2023635) (lf 8265006124671624741008)) (node (lf 58826892337187) (lf 47834326425623) (lf 3260675) (lf 58826892337187)))) (node (node (node (lf 10872832132) (lf 1062946280693907620) (lf 123709622493337) (lf 3326231)) (node (lf 46730922074131) (lf 9076653869361651826838) (lf 53332488618016) (lf 116558702215196)) (node (lf 990879889489084556) (lf 869299194036617376) (lf 16846266603) (lf 139653010145376)) (node (lf 10773348923200854310916) (lf 14832771277) (lf 17114833147) (lf 10773348923200854310916))) (node (node (lf 1188989885118226436) (lf 1450033) (lf 16846119067) (lf 3309885)) (node (lf 47832447049751) (lf 137451705614506) (lf 15772459235) (lf 126455380754476)) (node (lf 8191210140627843104918) (lf 125908377215173) (lf 139104127590605) (lf 8191210140627843104918)) (node (lf 1368103) (lf 123159329734800) (lf 69827243663455) (lf 1368103))) (node (node (lf 112711552966797) (lf 3691405331) (lf 139103322218701) (lf 3342673)) (node (lf 1253401) (lf 35738356211759) (lf 1062977070778040484) (lf 116560447045686)) (node (lf 106113677910169) (lf 14362935495) (lf 131407344877742) (lf 106113677910169)) (node (lf 11879637129) (lf 51132995510293) (lf 141304359002337) (lf 11879637129))) (node (node (lf 5436219409) (lf 101167217918116) (lf 53332690001951) (lf 3219847)) (node (lf 1270064574955225115) (lf 12819292319) (lf 9076870067985174806694) (lf 125357748158536)) (node (lf 3615787041520735256611) (lf 8560262142083443769540) (lf 2056371) (lf 3615787041520735256611)) (node (lf 11745452195) (lf 51682885550102) (lf 3350935) (lf 11745452195)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 977398781112287384) (lf 3227941)) (node (lf 29138736029701) (lf 101717107974297) (lf 141302345474257) (lf 126454307012636)) (node (lf 2214846487) (lf 9445602264933327044768) (lf 15772442795) (lf 139653278580836)) (node (lf 99517413499043) (lf 15906611405) (lf 2089211) (lf 99517413499043))) (node (node (lf 110511187370117) (lf 11879702701) (lf 53332555816989) (lf 3211591)) (node (lf 87421443301523) (lf 4362510381) (lf 15772442787) (lf 100067638165556)) (node (lf 35736342732825) (lf 117111747289221) (lf 1135037413930598604) (lf 35736342732825)) (node (lf 1324114368627269666) (lf 5704933395) (lf 69827176546398) (lf 1324114368627269666))) (node (node (lf 148437157003280) (lf 12148170899) (lf 121510330736797) (lf 3162463)) (node (lf 88520954929289) (lf 69823350956063) (lf 61029942616135) (lf 138550679928886)) (node (lf 123705863938201) (lf 44535120453701) (lf 1007699) (lf 123705863938201)) (node (lf 12416491657) (lf 50583239688212) (lf 141304291885280) (lf 12416491657))) (node (node (lf 10805715081) (lf 34638307680279) (lf 123710025195735) (lf 100065759117336)) (node (lf 10671579283) (lf 140200551833775) (lf 7047274569) (lf 117661971955796)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 1126035161941164210) (lf 11476983971)) (node (lf 1417261) (lf 9076798002144061571270) (lf 3178765) (lf 1417261)))) (node (node (node (lf 11074084997) (lf 11879702699) (lf 6376104027) (lf 3309863)) (node (lf 46732801122309) (lf 12953526453) (lf 9445746396616225063072) (lf 98967589650476)) (node (lf 10805829787) (lf 55531042054213) (lf 59930565189677) (lf 2080894)) (node (lf 15369347237) (lf 1712209) (lf 68727664902236) (lf 15369347237))) (node (node (lf 13490135177) (lf 11879686289) (lf 68725987057693) (lf 3162443)) (node (lf 118208171548823) (lf 8389140525) (lf 486445941139456068) (lf 117659824472116)) (node (lf 35736342700049) (lf 1026937276696404100) (lf 1135037413527748780) (lf 35736342700049)) (node (lf 15503581351) (lf 14295916691) (lf 141304358887615) (lf 15503581351))) (node (node (lf 1187857) (lf 1466531) (lf 8265136760400524181660) (lf 3309933)) (node (lf 119309428007049) (lf 12953575599) (lf 495453140528414758) (lf 123158187999296)) (node (lf 106113677861009) (lf 57729796874249) (lf 679987) (lf 106113677861009)) (node (lf 1044936279761125512) (lf 118761551708356) (lf 3187075) (lf 1044936279761125512))) (node (node (lf 1204243) (lf 34088551759894) (lf 140202699612375) (lf 125354526933016)) (node (lf 1286173) (lf 4362592289) (lf 15638257865) (lf 138552693194836)) (node (lf 1351717) (lf 1925325) (lf 16577781975) (lf 1351717)) (node (lf 3984712917445207425036) (lf 9076798002144061472918) (lf 3260687) (lf 3984712917445207425036))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8e38984f30e31 0x1c961f5855f04f5 0x11be057846f05a2 0x172393c15d0629) (w 0x8420a6c15b029a 0x19b431047298552 0x1cae02b82350bf2 0x17b2396c2f500b9)) (q (w 0x190a2f6c0070bde 0x1c1bd85e30cd6 0x1cc612382688e5f 0x178a399c0a304f5) (w 0x17ea2f1c0070bca 0x1c02b85e10cde 0xf161e285768bcb 0x9ba39ac0470429))) (q (q (w 0x58c02e47378346 0x5dc0e2473982a2 0x10fe21f848a838b 0x17be02b85ef0c05) (w 0x42a301c4330b3d 0x3c415842a98552 0x17e433685f08e77 0x9aa39ec057005e)) (q (w 0x1d060d1873f84a6 0x1d0e22884450705 0x3a3a2c4590b51 0x16542bb474784ba) (w 0x10f409e848a8e93 0x1d3619c83e08e97 0x16923a7c25704d9 0x11642d347518b1e)))) (q (q (q (w 0x17ec33786408ea7 0x3f23aac05706f6 0x104407347578252 0x128c27984c28eb3) (w 0x1d7600b83d68eb7 0x1d7e15182a50d71 0x16923b0c43d07ad 0x8f437247638a62)) (q (w 0xecc1ea47658d62 0x1da617185c68ecf 0x9aa3b5c2e30561 0xa8c136476d8326) (w 0x1dc611d805c8edf 0x7823b9c76f0d75 0xa1a3bac23b037a 0x48402e477785ca))) (q (q (w 0xa1a110c2210ef3 0xa3a3bdc1bb04b6 0x1ddc172828f8ad2 0xb8402e4777837a) (w 0x1dfe12382788efb 0xa323c0c5950561 0xac23c1c1bb04b6 0x1e1e14587858ac6)) (q (w 0x1e261a6857f07f9 0x77a31dc6650c75 0x14c4267478b8382 0x1e3e0ca81de8f1b) (w 0x3a3c8c22500b9 0x1aca3c9c26104be 0x1a0a3cac2b70576 0x6f402e47978576))))) (q (q (q (q (w 0xba4175805c8f33 0x1e760aa80e08f37 0x1e7e0de82ed050d 0x1723d0c2f10515) (w 0x4843c847a3846e 0x47c3c8c2b1056a 0x1e9e23685ba8f4b 0x1e1a3bec2df0ef9)) (q (w 0x1e1e12c80f105de 0x1ea62ca85970e41 0x1eae22c83bb07b9 0xb3416987a90561) (w 0x1eb60f582b48f53 0x1d1a3d7c0f100b9 0x15ec2e347b184b6 0x1ed62e787b388f6))) (q (q (w 0x1cfa396c2f30e59 0xafc35547b78336 0x13fc37147b98e1a 0x1ef617682ae8f77) (w 0xdea3dfc1a304e1 0x66c13847c18c82 0x1f161a684008f87 0x16a23a8c5d10ea1)) (q (w 0x7a43d747c78ad6 0x1ef60f487bc8f93 0x1f2e07882ef0561 0xfea3e6c7bd00ba) (w 0x8dc0ed47cf8762 0x1f4e2ac85ba8fa3 0x12123eac3b307d5 0x12fa3ebc1290856)))) (q (q (q (w 0xc023ecc5070a12 0xaba3edc06700ca 0x142c2a8822b044e 0xd4c27f834e8aa3) (w 0x1f7633785e0869f 0x2b40da81b30bc9 0x13023efc27b04f2 0x18fc1bd47e18946)) (q (w 0x12bc26645df8bbe 0x18fe1de83da899b 0x1723f1c3bd07c1 0x109c07e47e580f2) (w 0xe5c28883828fcf 0x96416e82b08fd3 0x1f8e22387e28fd7 0x13aa3f6c4fd03b9))) (q (q (w 0x12b42bf834d09f6 0x1fbe0f6821289f7 0x8523f8c0a301a1 0x17a432247f3809e) (w 0x6ec14445e986f6 0x1fd606b81da8c8b 0x1fde060829d0515 0x133a3fcc09b07a9)) (q (w 0x55408947fb89fa 0x1ffe18d83d68ffb 0xf52400c31f07ad 0x2002401c4c30ab6) (w 0x201e04e8805887a 0x12fa404c14301a1 0xecc1e8480b8946 0x190e321837a901b)))))) (q (q (q (q (q (w 0x9aa407c0c30519 0x204e0d18811853e 0x1fca40ac3b307a5 0x2ec04548178a6a) (w 0x206e0c3875a9033 0x123a2fdc5fb00ad 0x8e402e481d8272 0x2a413d481f8482)) (q (w 0x16642cd83829043 0x9a42af83d29047 0x202e18f880a904b 0x179605380a50bc9) (w 0xf4a413c55707a5 0xfc1b948298876 0x20b604d80d49057 0x1de2417c25304e1))) (q (q (w 0x1de6146828b0452 0x10c21b1c3a506c5 0x11641ee4831888e 0x20d62b383da9067) (w 0x1ba241bc24704f9 0x19241bd48398576 0xf8c1dd84188c93 0xc4241dc45907c2)) (q (w 0xf04242483d847a 0x1dda41fc3fd07fe 0x108c3f447778532 0x108e2b685a70b4a) (w 0x1fa62bc84b50aed 0x177633685dd000d 0x210602381530225 0xfa2421c5890b75)))) (q (q (q (w 0x432234c3b908d2 0x674007884581e6 0x7ac0be48478322 0x6440f5820c9093) (w 0x133e0d284ce9097 0xfea426c51503e9 0xfea427c0a308ce 0xdf423048518146)) (q (w 0xe0422e446188ca 0x214e0c3871288cb 0xc6242ac55707a1 0x27440a4857854a) (w 0x172c2b185c890b3 0x172e01c807c8b93 0x216e1d9834507d9 0x3a242ec2430631))) (q (q (w 0x90c3b8485f8182 0xb9c172805c90c3 0xc64095877090c7 0x28c1f547718626) (w 0x5540b0846090cb 0xa2405e879890cf 0xb7418747998516 0x156c1e684c290d3)) (q (w 0x4243c982b4879b 0x674109486b8096 0x16641c1486d8096 0x8e412087ae90df) (w 0xb8c0f687270566 0x1ebe17183148e4f 0x1f41cc804708c5 0x21c6023810a88c7))))) (q (q (q (q (w 0x21ce21284270561 0x42c43ac04b0f25 0x84243bc42710e6 0x11741cc810b0f92) (w 0x11723e4c46110ee 0x21dc3e48879872e 0x146c2cf47c988c2 0xacc2b782ac90f7)) (q (w 0x52c02e81e9055b 0xace23087c9020e 0x20923e4c59d0792 0x19942ff487d82fe) (w 0x21fe152830e8bff 0x3c415682030215 0x11741cb87289103 0x904023810b084e))) (q (q (w 0x16741e4846102b2 0xe3c22e48838efa 0xf4085807d084e 0x11840ac8241008e) (w 0x220c3e4859d0792 0xb1437286b1047a 0x15fc1a683fe8f93 0x146c0848210910b)) (q (w 0x16240f6859f055a 0x221e219871f0e86 0xfe61fc856707fd 0x118a1ffc5d30f5d) (w 0x832231c3ab007a 0xabc0848793033a 0x1d0c0f68599055a 0x11140ae84630efa)))) (q (q (q (w 0x2202231c3c90b3a 0x8e40ae805d0efa 0x8f423147af8482 0x2206163869888c7) (w 0x1b943e486b108c6 0x1ca40854463858a 0x19b43094729808e 0x51e02b81470bf2)) (q (w 0x1fcc309c19d001d 0x1174079884b072e 0x56402388770216 0xf2423088830566) (w 0x1b9411e86e50b3a 0x12241ab83e88567 0x1f2616286b088c3 0xace16282b30d61))) (q (q (w 0x1c5a1e6c3cd07a1 0xf4418f87430a56 0x146c2cf85570b12 0x1ca43be47178866) (w 0x166443582108e53 0x221a43bc74303da 0xf2443387170e52 0xf2443383ff0b3a)) (q (w 0xb1c34c823d0b3a 0x118c37986e50566 0x155c43d82128e53 0x16641e9817f10d6) (w 0x1a2c3a1882503da 0x10cc33c809b058e 0x1c9a433c7290566 0x21dc2cc87170ba6))))))) (q (q (q (q (q (q (w 0x83238bc23d0e86 0x7b42cc886b10fa 0x19ec04d87af0e86 0x219c44084330e2e) (w 0xace39484630566 0x382231c569055d 0xacc358467b8072 0x118c2e242b3858a)) (q (w 0x118e2cc850b0a22 0x83a38bc09b1049 0x7b4157472782fe 0x171a394c2590b32) (w 0xa2a210c4250842 0x172062c583018a 0x8ec189814b8296 0xa6c18744258486))) (q (q (w 0x190433786608e87 0x126a320c37b0a92 0x166415746618756 0xabc07a886e8f5f) (w 0x12c1048793055a 0x21ae0f582ae90cf 0x1e4c079859b0561 0x7b4025800f0706)) (q (w 0x83c3f9821503d6 0x219e027886690ef 0x44a43dc0470225 0xa2a433c87710ce) (w 0x16242cf48778186 0x220e2ae84c090fb 0x8823d1c23f0f45 0x10ec412422180f2)))) (q (q (q (w 0x222621d859e910f 0x219a43dc87b0ef9 0x76a423c87b108e 0xacc42348678066) (w 0x178400348478dca 0x15f42cb85cc8bc3 0x211e423888090f7 0x1f7600387dd0c11)) (q (w 0x18342ffc5ff00ad 0x20ae1a6882a9117 0x22361d980a907d5 0x712426c2271099) (w 0xbc443d41c58446 0x1dd614c877490f7 0x1ef23cfc2590f3d 0x13cc3f047bd84b2))) (q (q (w 0x1fbe29687ee8fc3 0x1f32418c3bd1061 0xa743cc47cd84b2 0x179e2f380068f33) (w 0x15a003c5eb000d 0x17e402b45eb8bfa 0x15e30080568bf3 0x195a1bdc64706f5)) (q (w 0x19b42fc45fd8cda 0x180633786048bf3 0x1782302c66f0c51 0x19bc3e045e18cde) (w 0x18e633586388c53 0x185a305c66b0c15 0x19ac30e46178cd6 0x179e33285e68c3b))))) (q (q (q (q (w 0x15a003c65b000d 0x196c1bd40578cb6 0x17d631985f486f7 0x1842307c6330c1d) (w 0x18cc30d46118c66 0x189631986248c37 0x20c2318c6330c61 0x7b41c146338b26)) (q (w 0x190c290818e8c8f 0x18562ee85e30c2a 0x13b232bc0fb001d 0x9ea274c4e90aca) (w 0x15d41f044ed848e 0x199612f82b48cb7 0x1df402e80f10559 0x2dc07b808a8cd7))) (q (q (w 0x1e1207bc261077e 0x904335466d8ad2 0x165c3b542398472 0x19be019807c8483) (w 0xbc43c2c597055d 0x195c15847c184b2 0xe4c1f048318b36 0x3e43f5488f872e)) (q (w 0x92c2f148918b36 0x166c3f548938492 0x12bc2bb489581ea 0xfec2bf8350912f) (w 0x166c218489987f2 0x7ac3d783829137 0x9429b8214913b 0x8f443f489f8672)))) (q (q (q (w 0x172450c2dd10ff 0x3843cf88a38072 0x76a452c0b901ee 0xbb402e8039047e) (w 0x15941468289017a 0x7ac0c881bb02fa 0x170424d48a784b2 0x17bc32e449f893e)) (q (w 0x1976023820c8b83 0x33609280870199 0x13962bc854b09c9 0xfda3e7c4670f9d) (w 0x14d41c143f78ae2 0x15c33385489153 0x14d429683829157 0x22be1db83d2915b))) (q (q (w 0x2161db80a50109 0x22c623584710ea9 0x22ce2f586390691 0x22d61d283a11161) (w 0x22de21a84390c91 0x10f41e948b98bda 0x142c2a748bb812a 0x14bc2948382917b)) (q (w 0xb5416b85ea917f 0x230e23880b49183 0x23162c885290b51 0x231e1da843507a5) (w 0x168a464c2cd061d 0x1f1c26945a38a36 0x46408d85ba8f8f 0xedc3ee80b48233)))))) (q (q (q (q (q (w 0x11b405a411b8766 0xed420f83d28fbb 0x4cc08e80d0876b 0x232e29885a8883f) (w 0x1b94466c5d10e3d 0x23462ea870a919f 0x1d9c1e9838b0881 0x194432c84730766)) (q (w 0x11ce1da85f90bfe 0x19462f486550881 0x19561e9838b07a9 0x1c4a317c0070c5d) (w 0xe141eb46598a62 0x173c3854767870e 0xa4e149826c91a7 0x16e246ac4350915))) (q (q (w 0x195432848d78432 0xed61da83d30ca3 0x236616d82d90bf5 0xe0a46dc0a30515) (w 0x16ea46ec7130a5e 0x12c00748df88ce 0x238e025802691c3 0x16e23e2c57f0f89)) (q (w 0xdec32f45458a8a 0x190c25385e286f7 0x239625284be8cbf 0x45e08b811d0915) (w 0x16da08ec3b707a9 0xb4c2dd48e788da 0x93412785e091d3 0x23b60f9817c91d7)))) (q (q (q (w 0x23be12882970519 0x190a478c5590b71 0x23d61a388f38c72 0x23de12382d304f5) (w 0xac247cc17703e9 0x21aa47dc26101e6 0x23ec007886b84be 0x23fe0c5826891fb)) (q (w 0xd1a47cc22311f1 0xedc27085e10c6e 0x119c44c43478766 0x12b427549018146) (w 0x240e0d0800e89d7 0x2172482c13901a1 0x157c1f5485d82b2 0xf7a483c0a91042))) (q (q (w 0x12cc2bb49098662 0xa411781da9217 0x243e2c68754921b 0xfa2488c7d304f1) (w 0x162c48749138766 0x17e42fb8042921f 0x15d409680c4922b 0xfe61fc83fd107e)) (q (w 0x167a41fc31b097d 0x20405849178aaa 0x246e16b87549233 0xf72449c8930ac1) (w 0x554072491d8866 0x23c04c85e0923f 0x216e054885a9243 0x122a491c55f07d9))))) (q (q (q (q (w 0x249e0a189258876 0x1232494c34507dd 0x215a032c06900ca 0xe64028485782aa) (w 0x139a495c10d0216 0x5640a5492d8966 0xa7405e80e88297 0x1e2e14e878a925f)) (q (w 0x197a3acc0b90eb1 0x11ac245465f894a 0x156c25f4437886e 0xa84136493187aa) (w 0x894114817c9267 0x155c46f843082fb 0x47c3f244318762 0x13742aa85b68fcb))) (q (q (w 0xa1a49ac34508da 0x94c1584287851e 0x203e12e880e851f 0x24de16382b90dcd) (w 0x70e12d81c30519 0x24e6273836709dd 0x16ea064c1250191 0x23642fd893b88e2)) (q (w 0x24fe28881f4927b 0x7d24a0c2dd0621 0x52c1874943844a 0x251e2a084e8928b) (w 0x1db2147c595051d 0x64c481425584aa 0xb542a385b88edb 0x32604380c89207)))) (q (q (q (w 0x78a12dc25b0c89 0x191611f8033033a 0x7e0ee801f03c1 0xbde0de82f70511) (w 0xf7c1ee83910679 0x252e22483829293 0x16242db494d88ae 0xa340958288929f)) (q (w 0x1e9c2ab83e88257 0xc8c397495188da 0x3cc088431d863a 0x254e1d2848c8647) (w 0xe961d28145091d 0x25561e180c30801 0xc424abc33d07c1 0xbb41444425884a))) (q (q (w 0x13aa4acc259037a 0x11541c144eb89fa 0x1f1c257895b888e 0x13323e3c33909a6) (w 0x11ac47a44cd8a02 0x160c06448f588da 0x219e0ce886692bb 0x257e16e82590511)) (q (w 0x7d24b0c5310429 0x250c15a496385be 0x3400483811062 0x121207dc0fb04c2) (w 0x2412096c12d0852 0x7b415a44298152 0x24160d0826e9063 0x3a4a1c13101c9)))))))) (q (q (q (q (q (q (q (w 0x434025896581e6 0x12cc27249678226 0x25a632c86b089cb 0x203a4aac58312a9) (w 0x1643d2480f8b06 0x25ae45686b08f4b 0x9c240cc3c31031 0x97c476425784ae)) (q (w 0xbde2be82f691db 0x219a27ac4f51015 0x166c07d480b847e 0x216127808481f7) (w 0x229a433c25f1139 0xa74452489d853a 0x227e011889e914b 0x14fa1a3c55b068d))) (q (q (w 0x23b229cc53906fe 0x23c042453f896e 0x227e19b889e810b 0x44244dc0f51135) (w 0x64442448a781ea 0x1ada424c25f096a 0x95400748ed8576 0x564022811292db)) (q (w 0x1ebe28887ae92df 0x25c614f81a104e5 0x25ce2cd80f50561 0x19924bac1e90419) (w 0x8742db46658b32 0x12c10a421d8b76 0x25e607a810e92ef 0x24c627c831f1261)))) (q (q (q (w 0x22224bdc25304d9 0x148e36986a10a46 0x169a47ac8f509b9 0x25fe229897d8b2a) (w 0x1e1216fc2df0559 0x23c457478585c6 0x260e04d83d29303 0x3d42cd87930f59)) (q (w 0x11961bf84648f5b 0x434088807300a1 0x16941cb85a680a3 0x8ac1058518930b) (w 0x49c3e682f902fa 0x1cb425b86650b32 0x13c02383830efa 0x7ac00587ad04be))) (q (q (w 0x50c3cb867482fb 0x12de12388208417 0x1d4a105c20b0601 0x5fc26046758b2a) (w 0x261e108820d0a36 0x3c44c4c7a31095 0x13c0be88669317 0x1b320bec00b0f5a)) (q (w 0x64410948678576 0x1c724c6c1eb02fa 0x2c3d6898d115a 0x263e04885e0931b) (w 0x9e2427c84f0b75 0xe5c08749918aba 0x124424a85c29327 0x26562ac82788923))))) (q (q (q (q (w 0x5f41c1898b0cc9 0x199600587ad03d6 0x7ac0be898b0559 0x84c07889928f5b) (w 0x212c11081911312 0x19940f5817d0f5a 0x64615d86c682fb 0x172109c0f11255)) (q (w 0x1996095822192b2 0x1eb642e877d0849 0xe0a115c22b0aa5 0x217622d884b8896) (w 0x9b24c4c1870fc1 0x9e24c5c29504a2 0x1eda4c9c24705a6 0x94c3e14997852a))) (q (q (w 0x26661d883e08f87 0x1d3a4cdc31f098d 0x13824cec2b1060a 0x6744bb43e787ce) (w 0x941b5833c92ef 0x132e1f083dd0996 0x9b24cfc1450bdd 0x188411a49a1852e)) (q (w 0xfdc27746218bbe 0x6a60d4882e87ef 0x20224d1c17104e1 0x16542d249a58136) (w 0x268612889a0934f 0xa5e128829704dd 0x1d2a4d4c0a307dd 0xefc00749ab88da)))) (q (q (q (w 0x26be2ca85a8935b 0x7fa4d8c46d0fa9 0x55418749b38a36 0xa1a4dbc29b136b) (w 0xf824aec28912ba 0x12c08849b98046 0x26f61a283e89377 0x21fa4dfc23d108d)) (q (w 0x2741e949c182aa 0x160c12c87f69387 0x271618f87f88fef 0x1a6a4e3c2590519) (w 0x2d24a6c6ff129a 0xe1c24649c98c16 0x116434443878916 0x16aa4e5c6d70d9e))) (q (q (w 0x25a438e49cd8bb2 0xe04223894c939f 0x274e1e0889a93a3 0xc2414549d5888a) (w 0x20e439043098616 0x1a6c15d868a8e43 0xcdc1f14839926e 0x1b9c16286a2866f)) (q (w 0x97c3f449378f2a 0x219c36b49d78b2e 0x1c6c15d86e290cf 0x6bc166828693b3) (w 0x277619883e293b7 0x1e824efc5cf0e39 0x115c19b47a184b2 0x27862e88752866f)))))) (q (q (q (q (q (w 0xa4219ac3350705 0x1bca4f1c2f104b2 0x44a4f2c71309f2 0x14a426949e78296) (w 0x1b6c15d86fe93d3 0x152c25984ee93d7 0x13bc1a784e68967 0x152e3cb8678869f)) (q (w 0x1e5e0d78343128d 0x3aa4a3c03501cd 0xee01d89ed82a6 0x1723c7c1bb0f1d) (w 0x2fc45149ef82a6 0x1342451c0e501d6 0x67c3c6432b8656 0x1e3601a88e289a3))) (q (q (w 0x27c60af814f00b9 0x23ea1c8c39108b9 0xce41ef445d8b2e 0xc40a980e293e7) (w 0x27de079808a93eb 0x242a4fcc1850bc1 0x1f5c4aa490b8b22 0x30e1e180c30116)) (q (w 0x3744aac1530ef1 0x9c22d833a93f7 0x3644aa49fd8226 0x1c0c4d5869492ab) (w 0x27fe447853a9357 0xf42500c1350915 0xf3440043218642 0x13408943cd863e)))) (q (q (q (w 0xafc34f404d88b6 0x70a400c7950d92 0xaec38e41c38b02 0x28162ec85a69407) (w 0x11541ec890b0705 0x190a503ca05088e 0x1e9c46386550b16 0xecc09a82ff1232)) (q (w 0x158412580b09413 0x239c3d3850905ae 0xe1c21a86290b16 0x18e43078a090916) (w 0xfa41a486370c7a 0x1aa423683b30faa 0xe144794509856e 0x12242c5858d0692))) (q (q (w 0x11b43d38951101a 0x282629a89cc8c7b 0x18a2505c46d1225 0x28362458387086a) (w 0x1c342ca8259140d 0x254a503c5810576 0x3044e3413b8276 0x254e14e81c10b02)) (q (w 0x8fc3d8812b00b9 0x1e2c0f0819d046e 0xd5401f84ff0a12 0x9d406783c90826) (w 0xa740e0858109aa 0x2e4309878a8257 0x21244e3803f09fe 0x7042c084130d4e))))) (q (q (q (q (w 0x176433a4509853a 0x254c2848a030c27 0x4ae4a9812b056e 0x142605c880b001d) (w 0x16544e388490f9a 0xadc09587210d6a 0x4ae14e81c10b02 0x15041448573069d)) (q (w 0x16043d385b7059a 0x271a1a7c46d0382 0x11b41a7855710ca 0x4ae09586c68f17) (w 0x271c42485090cc9 0xae415b868504b2 0x142614e81c10b02 0x3a095c12b0d8e))) (q (q (w 0x1f3427f80b90c8a 0x104c2ca89c71092 0x281c38689530d56 0x7042c082bb056e) (w 0x142409586c1053a 0x4ae372812b0d82 0x3a284c43d10b1 0x1db414b4665920a)) (q (w 0x4ac0e088ef0172 0x112c086412b8b02 0x212615e8686852f 0x23023b1c5d90ec5) (w 0x21c402e48598c16 0x88c157486581e6 0x2462438c2ed050e 0x243c2ff86550c1a)))) (q (q (q (w 0x24162b18a0491df 0x1afc48cc2b90d21 0x1a5c1a2868c92a7 0x239c26c8560938f) (w 0x210c17f848a940f 0x28460368146941f 0x87424584890232 0x87621d8a0e8233)) (q (w 0x282a507c43d0d35 0x1e1c02e4a13868a 0x255411480e10072 0x160c14e828b051a) (w 0x3a114c2590182 0x30c0dd80e1006a 0x160c14e828d12aa 0x8a42094a158182))) (q (q (w 0x151c3aa42298792 0xd5c27084e30952 0xe8420083b107a2 0x123c233846b08e2) (w 0x10cc50243578916 0xd5e27b83570953 0x1b14271c2b90d2d 0x1aec15c868c8d2f)) (q (w 0x17c2ca869706ae 0xd407081310ef2 0xd440618229001e 0xa340dd81af0256) (w 0xf2420980c10b06 0x150c45840c3853a 0x30a0ddc5b91206 0x237c20040c384b2))))))) (q (q (q (q (q (q (w 0x2812114c3b10aae 0x255407043578b2a 0x16342a3862091bf 0xc041c382b70b16) (w 0x11b434385bb0b7a 0x122c02f843d0c43 0xb3423681310ef2 0x254c34b80e10516)) (q (w 0x102c01f829d11be 0x237e061812b04b2 0x5244aac79f00b9 0x285e070829d02a6) (w 0x286614e80c3007e 0xc0250dc15301c1 0x10f43108a1d80de 0x287e236848b091a))) (q (q (w 0x16ec2de854711dd 0x287c09a814507d6 0x2412477c3b308da 0x254c236848b0866) (w 0x1a5c47782ff143f 0x9d40678a1912a6 0x237c061840b0256 0x23be3ea870691bf)) (q (w 0x23be477846d0e0d 0x3a4d8c9b10e09 0x7bc0f88383009a 0x13615882af01ea) (w 0x16944c287af0705 0x102c05188ee9433 0x172061c0c311be 0x1e7c3fb82ef0cf6)))) (q (q (q (w 0x122a33dc0c1053a 0x4c44fd8843141e 0x9643fb867b059a 0x104c06180c10b06) (w 0xb04364467b8792 0x23be41c868711bf 0x119c2008575142a 0x104c2c180c10cf6)) (q (w 0x30c1e4812b06a2 0x3840a489ee8cf7 0xfc14e8a1693df 0x1a1c15d869a93f7) (w 0x283c15c88de941f 0x285e15d870891bf 0x28c3ea4a218d7e 0x237c510846d13f6))) (q (q (w 0x30e061867b0816 0x286a33dc2591429 0x17643a948df8072 0xd861a283608ea7) (w 0xd4433d86130825 0xae434749fb8256 0x288e20386bd1437 0x174177877b001d)) (q (w 0xa743cf80350072 0xadc3128234944b 0x12341c3806f0c92 0x289407081310602) (w 0x16f42c5858d0a8e 0xe9a512c29d0b76 0x192c278802d06c2 0x1e42fc81e30be2))))) (q (q (q (q (w 0x1e940b2407980be 0xc6c012891900f2 0x12341c3843307c2 0xd407081310916) (w 0xa2c2b3800f0022 0xb3416b82d50ef6 0x96414e80cf144a 0xe1c48d40798b2a)) (q (w 0x151c4a884690276 0x13dc09e89350a86 0x1aec34386bf068a 0xae431086908277) (w 0x16dc2a1864882cb 0x1a4448785ef086e 0x2c44944361870e 0x2304327860b074e))) (q (q (w 0xb5c16a83610bde 0x17c246838702ca 0x229407b813100ba 0x2c613a80cf00fe) (w 0x1e207bc2b90d31 0x4ec14e879f0162 0x30c4fd8a230826 0x1bec30984e280f3)) (q (w 0x30c09580790d8a 0x11b4511895280f3 0x1e6061807913f6 0x1e1c058c8df00b9) (w 0x286c0b2c29d0f3e 0x30c03c84110d7a 0xd8615c89c680f3 0x1a5c09d891907de)))) (q (q (q (w 0x10dc2368952886f 0x1bf2234c4130c26 0x28c06084690822 0x1e6061812b00f2) (w 0x4ea234c67b1445 0xaec38d45479072 0x151e0b285470d8a 0x151c2dbc46d1441)) (q (w 0x30c095835108d2 0x27ac35e446980f2 0xaec37a45478822 0x285c1f783450c43) (w 0x24a435f467b93b2 0x16dc33d86c50d76 0x11a405180c10b6f 0x30c09580790a8e))) (q (q (w 0x1fdc17780b080f3 0x270a058c29d0f3e 0x2c4061c68b087a 0x102c1a885830452) (w 0x52402e40b18256 0xbbe01a89ee8453 0x1b6c05882cd0fed 0x142436e40b1880e)) (q (w 0x16ec4ed84e088d3 0x13861f485570ab6 0x104436c84f7068a 0x2c436e84690db6) (w 0x1b8c14e81650d16 0x2c603c86b90256 0x1b62234c7d50db9 0x11a436d84111252)))))) (q (q (q (q (q (w 0x2c405180c10dba 0x2c603c812b0dc6 0x15d41d88a150185 0x102c36d83510802) (w 0x1b742c180c1080e 0x1ae4058846708da 0x1e64d0812b00f2 0x594058c2b90d25)) (q (w 0x4ae46f82288187 0xaec34986130e19 0x1b7c36084130572 0x1f41b686448453) (w 0x1f34023823f001e 0x1c343558595113a 0x1b7c14e82bb056e 0x36406d82290162))) (q (q (w 0x1b0406180c10172 0x1e64d080790dbe 0x1af2061c9ab0df1 0x8a635f86bb1426) (w 0x9ba10ec46d0439 0x1e438f436d8eda 0x11a6411879080f3 0x12322a3c46b11a9)) (q (w 0x1bc246467b943a 0x39403b87788deb 0x1dee2c180c101ce 0x1f344c68031001d) (w 0x21c403b805c8063 0x1de12c80e701ca 0x39c1a880370f61 0x160c06083f90ef6)))) (q (q (q (w 0x1f3401889ec806f 0x4b609682b08063 0x1dee1d984611019 0x13821fcc0c107f1) (w 0x271c50544e19352 0x112c45f47f78d1e 0x21c62ca85a70b4a 0xd14270489d8bb2)) (q (w 0x1c44377846d09ee 0xd441fc889d0e06 0x39a377c29d00f2 0xec02e47118172) (w 0x9644ac85950f96 0xa7403c86ef0077 0x8a415c87f68ddf 0x2542114c9530d2e))) (q (q (w 0x28c14582cd06c2 0xa7412c846d086e 0x11b409d86c486c3 0xfe44a983610277) (w 0x10de14e807906a2 0x1a5634a82b90d85 0xde14e8079006d 0x2e4074807b0ef1)) (q (w 0xdcc199800f0f62 0xa74280878f06ea 0xdc1a98695007e 0x1ee03c86ef086e) (w 0x1f2c02e803913d9 0xa7412c89590b2a 0xd1423684e086eb 0x1b1435d86bf09e6))))) (q (q (q (q (w 0x1c1440d86a8886f 0xdd603c83748ddf 0x10dc1ba836112a5 0xa7403c835107f2) (w 0xa7401d407b80f6 0x1b1c07b807b00f2 0x14a42ec85a48077 0x2814225845b0706)) (q (w 0xd14375407b8e06 0x25521b0c7d507de 0x54c2b185690f96 0xdd614e807901d2) (w 0x1ec23683610146 0x1321fcc5830ac6 0x1e7c17680b901ae 0x15a414e87cb00ba))) (q (q (w 0xfe4026c0390ac6 0x11b4254877a85db 0xbb437d87050de2 0x20cc01d85830ac6) (w 0xbb603c803b0ace 0x22fc267878f001d 0x19b437c80f50a02 0xdd405182830faa)) (q (w 0xa7401f87110aca 0x158c03d846d00f2 0x1e42b388330b06 0x1bba03dc03b05da) (w 0x13418f87110062 0x167403c86ed0dee 0x160c14e84370ac6 0x28c02683748063)))) (q (q (q (w 0xc6018846d06c2 0x26c4051878700ed 0x158c03c80310df6 0x1c1a018c583053a) (w 0x1f5437e404d8b06 0x11b401f83750146 0x20cc03d8031009a 0xc601d856700f2)) (q (w 0x2e40748131143d 0xdcc3c78333001e 0x30c114803f0a02 0x160c1a9829d00f2) (w 0x254a026c0310076 0x13dc27040778b06 0x11b415c868d138e 0x1ee271829d00ee))) (q (q (w 0x160c03d813b0d7d 0xcbc280837280f7 0x1ec01f86950187 0x160c1a98079009a) (w 0x30a026c0310076 0x1dc01d407b807e 0x168c25f40778062 0x10cc1b8831b0bb2)) (q (w 0xfc246848b073e 0x4ec25184f3027a 0x11b407b86c50d0e 0xd4c2b1807900ee) (w 0x134018803b0b06 0x1e0c4a3800e8063 0x160414e80c1101e 0x1e2c383403b8382))))))))) (q (q (q (q (q (q (q (q (w 0xec0e08581053a 0xd3a018c0790062 0x13623683eb0aae 0x1de2018c0310dc9) (w 0x39446f80350f62 0x88203bc29d01ce 0x2f414e80eb02a6 0xe411040c380ee)) (q (w 0x1e403b80bd0186 0x1e40734077853a 0x1f544f540c3853a 0x1f5435e413b88da) (w 0x11b406180a30276 0x30e01880371442 0x1e7c02e814901c9 0xe401f85b70146))) (q (q (w 0xdc14e80790186 0x41c33640378062 0xa7407380eb0506 0x14fa061c56707ba) (w 0x2e4142800f032a 0xfc4a4833502ca 0xf7c22480c3006a 0x1dc2b3803707ba)) (q (w 0xde01888ef00f2 0x70c14689470e8d 0x1de0e08581053a 0x288403b80a30099) (w 0x1e401b803b053a 0x1aaa018c6e50062 0xc43854037856e 0x26b44a440319342)))) (q (q (q (w 0xd413781930346 0x1c441b6403b807e 0xee128829d0076 0x1c7a026c1ab11c5) (w 0xda41a840318062 0x1e61e189f680ef 0x30e2b085b109bd 0x4ee356831f0d49)) (q (w 0xedc13d808107a5 0xe420b2c5e111d6 0x44c0858027084e 0x162c45541c38096) (w 0x27f2110c8e90b7a 0x10e431442298096 0x162c2c6863d0c6e 0x94650587a70692))) (q (q (w 0x16e410d861d036d 0x129425389910c86 0x130c1c684350aaa 0x9be18f84c7079a) (w 0x1d22035c06b0de9 0x3d414b428384a6 0x182c00080b2850b 0x45c2fd85eb02ca)) (q (w 0xe141e8428d874a 0x179c30380a0852f 0x48609082f885db 0x1e217cc26100f1) (w 0x122203cc2610176 0x1b9a199c48b1422 0x1d6c137433586ae 0x129c25288b884df))))) (q (q (q (q (w 0xd4642a85b8869f 0x149a1b0c135133d 0x1d6c192836986f6 0x15d4096436d8fc2) (w 0x4b644287890fae 0x16e4233854107ed 0x9ec0d785590fa6 0xc821b9c57f04fe)) (q (w 0x17ec13d88eb0abe 0x9c2146c3a5051a 0x28c1b94321834e 0xdd61a6888506e7) (w 0x9142ba885104f5 0x130c283831c86f7 0x93412788830b72 0x19221c6c5590aba))) (q (q (w 0x122c1e8838506c2 0x281410d84330912 0x155c2c5858d04f2 0x16ec3e985bd0b0e) (w 0x15a41bd439185a6 0x162c2d788f486f7 0x514119830087ef 0x6ec2a1836d07f3)) (q (w 0xc7c19283f70b72 0x128c279846b0eb6 0xc96037872a8377 0x85c10c88f104f1) (w 0xcd21b6c471064a 0xe0a19ac4330876 0x116c02581ab0fde 0x6ae2ca88cb0896)))) (q (q (q (w 0x98407988310705 0x434027884a886f 0x7b40f481210216 0x98407988fb056a) (w 0x1e5c2de41218b2a 0x3f2254c77f1416 0x6d448744cf824e 0x137e12385611326)) (q (w 0x2ca270c091115d 0xda2271c3b3076e 0x69c00743698712 0x1e241a683728713) (w 0x9ec480884286e7 0x19a41d185ee8a4f 0x136c294c5490c82 0xfa42de848d0436))) (q (q (w 0x162c2c6827908de 0xb4c47485590aae 0x11b4474453f88da 0x150e36486bf0b12) (w 0x133e15784cf0569 0x1b322b2c84f09d9 0xa8c4bd45a3856e 0x16c611b89748b5f)) (q (w 0x16de06c80dd0256 0x21040a485b100b9 0x12c3f7885d0226 0x2634090800f033a) (w 0xae42d186890d42 0x168e01886cd0b3a 0xc42d185af0d6d 0x9be27c826e8b47)))))) (q (q (q (q (q (w 0x1a8c15c889d0d09 0xb0c44e868a8c0f 0x149421a865e8c6f 0x130c1e6809f0122) (w 0x13e418f87311336 0x1b6431b86e1030e 0x136c37145258816 0x11b43bf85bd0952)) (q (w 0xb6419a83328953 0x142450585010952 0xcd623687d5015e 0x16f425484db0f75) (w 0x23ca254c46d0efe 0x1d6c26283490a3e 0x10e421a83cf0cbe 0x27c25482d90666))) (q (q (w 0xcd4370818704d2 0x282c3ea80af015a 0x1b741aa846d0a12 0x1ac415b85250826) (w 0x2b62d18247019e 0x1b6c19ac2b70d4d 0xc9424740ad815a 0x6c42ff81450602)) (q (w 0x2cc304860d131e 0x2444e68433022e 0xb4c1238269013e 0x182228fc99311ee) (w 0xf5c059801d02ca 0x273421984e1022e 0x14c428f816b04ce 0x264c47b82d303ee)))) (q (q (q (w 0x17ac3ed836282cb 0x18ec0d881b30696 0x1824306860b0bc2 0x189445b42678166) (w 0x23a4180858b046a 0x14c2388135022e 0x4d6169826700aa 0x99e0fb80cf13ca)) (q (w 0x8a406e87d10255 0x4840078035033a 0xd2e2ce868d131a 0x9a404f809104ce) (w 0xae420583e5048e 0x264c0d788f70146 0x13e430c818e84cf 0xd8e0b58135000e))) (q (q (w 0x147e4c68121001d 0x1674008818b0d2a 0x1e34007452584c6 0xc6c18f8695131a) (w 0x1fc04883b707aa 0x7dc13180cf06c6 0xd2c0bf899311ee 0x6bc0b282670a4a)) (q (w 0xae447b89930146 0x2b42ce8031019e 0x99e20583e50b46 0x4ac19d8237102d) (w 0x11b41c8412b81ba 0x374142423782ca 0xdac19681df0706 0x67402580270fde))))) (q (q (q (q (w 0x254c4c68121001e 0x77e01f82630b3a 0x94423781450fbd 0x27c1a5c1df0a7e) (w 0x6bc1698355048e 0x14941a543639326 0x6bc11b83630e62 0x2b401880cf1326)) (q (w 0xd542d182d3048e 0x1d8a11bc2670826 0x112c22d83830b22 0x130a133c531139a) (w 0x13e418f83cd069e 0x24434582670dc2 0xd2e134809d013e 0x14c41a7c5d9134d))) (q (q (w 0x24f42c588b686c7 0x2cc02a8053022e 0x17b42f385e10c1a 0x476048811c86d7) (w 0x12c10ac7650429 0x48427a800f0a36 0x9f416c81b7131a 0x1c1b5861f09da)) (q (w 0x6140c5868b023a 0xd8c370831f100e 0x102c36c834b02fe 0x167401880cf07ca) (w 0xe0a003c1f7048e 0x9c3f780f5065a 0x3c0ce804b1376 0xccc219898d0242)))) (q (q (q (w 0x1a2c25480af05b2 0x11b42848a0b0faa 0x1c20986dd007e 0x167401880cf046e) (w 0x8a2003c0ad0b46 0xd402580270256 0x4c4142412b833a 0x77c196853f0706)) (q (w 0x9c3f7812b0816 0xd40ce804b0356 0x1a3c4c68121001e 0x264c15c80a3035e) (w 0x2b400386db11ee 0x1e2d1859d0062 0x1dca056c079001d 0x16545028433051a))) (q (q (w 0x16e4238821b019e 0x9142ac824d0fa6 0xb4c1f2827f04f6 0x86c00d835083bf) (w 0x183430085ff0142 0x28604080b30c12 0x16e4306821b0bfd 0x2841e9855709c6)) (q (w 0xc0411986a48143 0xdaa11bc145074a 0x93c1e883d30036 0x28413c855f049a) (w 0x6e1698117046e 0x28144e68593117d 0x3fc0ef801b0866 0x1cda00dc3e5019e))))))) (q (q (q (q (q (q (w 0x212434f41df8546 0x8dc12981de846f 0x13e41c6401b8036 0x12fa142c6bb0d86) (w 0xa1427c831f03fa 0x157434f86bb0d86 0xb4c13d87d308d6 0xb4c13d82450ede)) (q (w 0xedc04083d483fb 0x9bc0c1818906d6 0x1a7c35d86c3063e 0xb4c06781fd0b5e) (w 0x1c205801b07ca 0x136c13c401b8b46 0x94450585bd0fa6 0x1afa0fec2d308da))) (q (q (w 0x104c1aa81fd0b5e 0x6e2d180070036 0x4aa128c59d0a3d 0x94401a822901b2) (w 0x1b0c18f826f02fe 0xb4c00d803104ce 0x102c00386bb0b46 0xc041b6848e8257)) (q (w 0x1a1c09e843d0e96 0x6c0fb80070256 0x1eda095c5a305a6 0x6c09582298546) (w 0x7f411486be8257 0x1c095841306aa 0x1ae200dc01b0b46 0x6c095c75f12f6)))) (q (q (q (w 0x16bc35e401b800e 0x181a003c0070036 0x62c09a401b856e 0x1a9427c811d04de) (w 0x6c15b86ad0276 0x6e169899311ee 0xdac266809f0ffd 0x112c22d84e10706)) (q (w 0x6cc50285a10866 0x1a14357859510e2 0x6bc47b84fb056e 0x23fa08ec3e51326) (w 0xfdc33d4135813e 0x195426f8561028a 0xdac04883b70156 0x13cc25181b3026a))) (q (q (w 0x1ab42ca812d0d5e 0x6c1aa811d056e 0xae41238007019e 0x23dc05182d31326) (w 0x1cc200dc3e50b46 0x123a055c09f0a4a 0x1be0a2830100de 0xdac30681b10bfe)) (q (w 0x23dc27081170166 0x159208bc2d31326 0x2414502856d0b0e 0x59405581170866) (w 0x1c01880cf0036 0x6e1f285a305a6 0x47621c86410b79 0xd84180806b0469))))) (q (q (q (q (w 0x882035c8b70c4a 0x5141a2812d8436 0x7f42378a0b0b7a 0x62e169846d0a7e) (w 0xc041c1822f102d 0x1fbc088813101ea 0x674025843301c6 0x2ac0078117006a)) (q (w 0x254c4c6812102ca 0x6c15b818b0d52 0x33c47b89930146 0xb4c003859d0062) (w 0x6c4445401b8b46 0xc92055c36b0166 0x8641924117842e 0x28020b2c301091e))) (q (q (w 0x227411b41b188e2 0xf4419382ec8443 0x8de2af824d07a6 0x28613c80a104f5) (w 0x93c11b82210d85 0xaf406781b10142 0xf94169869f07f2 0x9be21983568443)) (q (w 0x882146c3750d89 0x62c488422184de 0x26520c5c2d308da 0x59424785b9022e) (w 0x99c343813d0602 0xbb60d881f705a6 0x45e1808117091d 0x6c413c80a1027a)))) (q (q (q (w 0x592192c2d300de 0x93c2dc8237027a 0xbb436183250ab2 0x4f60fb82d30362) (w 0x129447487cf0ac1 0x11c403542ed8b16 0x86c035405580aa 0x6ec146406b8b7a)) (q (w 0xc7c35d806b08ce 0x4040818d07aa 0x15405984e3000a 0xbb445b860f0c36) (w 0xb4c13c827b0146 0x18bc16540018d7e 0x93412782510022 0x1a1c13386c30002))) (q (q (w 0x4f4219843d120a 0x62c35f822103ee 0x167401880cf0036 0xc92000c5a3000e) (w 0x6c403780a1057a 0x200dc2d30316 0x13e41e640018b5e 0x600086e480ab)) (q (w 0xc0402e822f12e9 0x38c035c1310292 0xd40ce804b13ea 0x1e419a898d001e) (w 0x23dc15c80a30d1e 0x1bdc169859d0d7a 0x136c09640818b5e 0x5144c989510b7a)))))) (q (q (q (q (q (w 0x286276853f015e 0x20423682d30d7a 0x168c00380010db6 0x112c4dd40018b5e) (w 0xa8c476400781ea 0x66c0d185228103 0x20415d86b704e6 0x2ce36686d70b12)) (q (w 0x3a096c19d0385 0x4b409ec07902fa 0x98c5078795025b 0xd540fe8a20828b) (w 0x5120a4c2630826 0xd4025819d0b6e 0x283c3ca8149027a 0xa8c400414584c6))) (q (q (w 0x6840c980ac8293 0x20040a482731002 0x1a6c15f8684815b 0x4b434340ad815a) (w 0x37615180dd01be 0xc6c01a804d0d85 0x5f41e8800f046e 0x6c2af824f00f2)) (q (w 0x33c36486870876 0x374026c7b70037 0xafc35440dd815a 0x4b60fe80df8e12) (w 0xd5409682290a85 0x2cc0a280dd0826 0x12c0ce82148167 0x1b7403c800f01bb)))) (q (q (q (w 0x146c0be811908da 0x33c4448937058a 0x1b9c21d85890d16 0x2ce05981198256) (w 0x4b616082bd0d65 0xae416082290d91 0xb1c095412d825a 0x2cc09686e70257)) (q (w 0x66c15f86a08167 0xaec35b808104e6 0x3a040c6cd0dae 0x1ac0e141458176) (w 0xd4025819d13ea 0x20e447b813d0146 0xa8c026406b85a6 0x204056806b0036))) (q (q (w 0xafc0cd86a88037 0x288438482a304e6 0x4b4040801b0316 0x4ac08c401b8166) (w 0x4018801b0dce 0x1af411486a68037 0x1bfc15d82bf009b 0x400d86db00d7)) (q (w 0xae44e58a048003 0x41e485950b3a 0x184c4a9401b8062 0x11b416980a08103) (w 0x20613180810143 0x2b600d8001080e 0x28144ad852d069d 0x46634285950167))))) (q (q (q (q (w 0xadc08c87ab0101 0x2b400d80010572 0x20644783828037 0xaf42ca80b30d3d) (w 0x6c2d786130d0e 0x48c242401b8002 0xaec0508708815b 0x2ce20380a190ce)) (q (w 0x2cc08cc5430d6d 0x274408840b3880e 0x38c44c87d7015a 0x9c19888f70146) (w 0x3c01a819d0096 0x20e449b817d00f2 0xeec1e482bb0572 0xc400d80b310ce))) (q (q (w 0x185425f40ad8002 0x93412782850fb2 0x11ac29385b90aba 0xcc435d84f911d2) (w 0x27cc01386c30636 0x4401a819d0096 0x200403c817d001e 0x1a1c2c483bb057e)) (q (w 0x1adc36482d30582 0x400d80b3015a 0x28408c40018062 0x16bc00d80310002) (w 0x1d3c33240018dca 0x12bc4f4401b84aa 0xe4c22d89cc80f3 0x6ac02580270676)))) (q (q (q (w 0x5f40078035033a 0xadc34986ab0242 0xc400086df0572 0x3d422581108143) (w 0x1fbc013832d0706 0x5f4007819d0096 0xc401b803f0242 0x1b7c05880010dbe)) (q (w 0x1b0201bc0010142 0x401b80a18b5e 0xae43a98692806f 0x401b85950dbe) (w 0x1ee201bc0010142 0xaec36082a30f6e 0x401b86df0e1a 0xe0c22d8a088003))) (q (q (w 0x67402587ef000e 0x1ad44c68121001e 0x1a742ce86e9056e 0x437480310572) (w 0xde2d786ca8063 0xda018c0010062 0x600080310e42 0x260c00a81850235)) (q (w 0x50c41689a50e2e 0x21b2018c6730d5a 0xe0c007852d03da 0x165422d844b086e) (w 0x1654502859d131a 0xadc000889d0062 0x14b410840318362 0x116c22583830c8e)))))))) (q (q (q (q (q (q (q (w 0x17411f8047140a 0x1f2c01886a70f7a 0xc62ca82b704b2 0x5408d81850da5) (w 0x269438b8983113a 0x19dc3678143105a 0xc600081b10062 0x91c33f81350155)) (q (w 0x2860d88116806f 0x13840c5889d006d 0x1bc05081430cfa 0xc4169899311ee) (w 0xc615b80010362 0xbc02987dd00c9 0xc9c2f085f30c12 0x92412589c50ff2))) (q (q (w 0x162c31440378abe 0xbc25e85f30ac2 0x46a029c9c50ff2 0x1f6c02985571276) (w 0x4d40a189a5105a 0x28604d8269030a 0x12f403285b30ac1 0xb5c08d87f900a6)) (q (w 0x4d413481850142 0x26c4d2882d006e 0x282c46140538286 0xca41ae8359091a) (w 0x17842ee86090c6a 0x92412587f9002e 0x14c44e640a18abe 0xc613780308157)))) (q (q (q (w 0x1cf43e289030d2d 0xd7423389530d1a 0x541d8855700d2 0x123c245881507ae) (w 0x20b40d887171306 0x2694051809b0286 0x1792056c2630d1e 0x4d4058c16b042e)) (q (w 0x264c39883010fb6 0x1a5402982d3048e 0x2b421984390156 0x20b44d2809b0a8e) (w 0x19c434786850286 0x98c15c82b70062 0xdc05040318002 0x3544868300806f))) (q (q (w 0xc6018870a8143 0xda055c1650b71 0x1cc438b82690872 0x26c0a180d51012) (w 0x6c42ab80aa806f 0x1cd2056c1431306 0x1fca059c7cd139e 0x1c5405988230a66)) (q (w 0x8bc056843900a6 0x231c15b82630416 0xaec36b817f0136 0xd74034873c815b) (w 0x5404d83d7091e 0x2d41d985608167 0x185c0c7800502da 0xb5c460890f0c16))))) (q (q (q (q (w 0x1404195400585aa 0x1f34310856b1046 0x1c54002805f0056 0xb54059843900a6) (w 0xadc36b80ad05ae 0x9940bf88c71012 0x35415d8037002a 0x2c2002c1430136)) (q (w 0xb4c13c820b0fb6 0xdc1328015000a 0x1c340a1880901aa 0xaec41c89370136) (w 0xc413180010a96 0x16a2002c03113d6 0xde22d80318a6a 0x117a029c1231135))) (q (q (w 0x112c4bc40ad90e6 0x14b40f6820e8163 0x169c4c280ac8167 0x38e03280d2815b) (w 0xe9c01785f50c9d 0x354034876706ba 0x16a208bc3d7091e 0x1437241198a5e)) (q (w 0x46e0008680800b 0xda2090c44b13a5 0x7ec24685bd0a0e 0x48e2a387e10376) (w 0x354095c017022d 0x4b604a843d0ec2 0x45a09ec0050d8d 0x151200cc3d70032)))) (q (q (q (w 0x192c31485f90b16 0x19220a4c3a70c9a 0x162c2c682cb0c62 0x5b446b872a82db) (w 0x5bc0d980b48317 0x7e430585e301a6 0x5942f585290e7a 0x155c2ad85b90432)) (q (w 0x1d9c1e880990abe 0x26040a48379070a 0x11b424781b10a8e 0x1bc0a183010916) (w 0x934255856082cb 0x182c2f185e9016a 0x3520c6c62b0c5a 0x13141e783270e7a))) (q (q (w 0x155c14b816c831f 0x50c24781b10156 0x141446e85a48377 0x22d402a85950242) (w 0x6ec118870702ca 0x122c247846708da 0x50c18080ff0b3a 0x7e6219897c8387)) (q (w 0x46c00285d90386 0x3541ae81488387 0x1bc04a87610ece 0x151c0dd81b1091e) (w 0x22c408e406f8286 0x13e40c7411d8872 0x12942dd84c108e2 0x1a6208ec11d0b16)))))) (q (q (q (q (q (w 0xaf434c4149887a 0x140a4806f031f 0x5260e1811b0b3a 0xb5c2ff862d0595) (w 0x181430441bb85aa 0x1a406980b50596 0x260416b82d30376 0x50c245846d091e)) (q (w 0x2d403488588377 0x6ec04a80d101aa 0x2604245848f08da 0x1416b82d30286) (w 0x9bc08d81490b3a 0x157c0dc816e8377 0xd6c1af83d109ba 0x79c25583a706ba))) (q (q (w 0xe8439e416f9162 0x18742da848f02de 0x26406985ef0c9e 0x182c05a88091242) (w 0x122c23682d31182 0xb5c16a85fb1302 0x146c1a7416f8286 0x18a449081e703fe)) (q (w 0x35406980b50c12 0xe8c119806900c6 0x122c247846d02de 0xb5c16989810a8e) (w 0x6ec08d81490286 0x16a40f289b2816b 0x5be2ca8253055e 0x10cc16680990086)))) (q (q (q (w 0xb5c16a85f90bee 0x4e00989148087 0xb3402180d502de 0x10f421982d505ae) (w 0xa42021c1430872 0x44c34486910b06 0x11b4051805b02ce 0x123406988f903ea)) (q (w 0x18c03087af02e2 0xabc2d482710082 0x7dc2ca825302de 0xb4c166814300be) (w 0xbf421e84330086 0x4f400081bb016a 0x352020c1490236 0x85c39540438eba))) (q (q (w 0x35409583d680c7 0x34414a88da816b 0x1944413411b8b06 0x106020870a8257) (w 0x2aa08cc45b0231 0x10e40b640ab8362 0x167a0a4c58900de 0x14742cf416d8a42)) (q (w 0x16242a3816d0eaa 0x2724069416d8876 0x148428e80690c86 0x5b62a3848f02da) (w 0x23c1e5818d0595 0x19c06a80d30132 0x16ec18084710316 0x10e421a81490f4e))))) (q (q (q (q (w 0x19e0a1806f087a 0x19c2c4843b0155 0x1a0a033c6810286 0x1efc38a406f857e) (w 0x47202ac16500aa 0x1543df87150246 0x151c129823103f6 0x50c15f83f90602)) (q (w 0x19da02ac06700de 0x1b5a033c673132e 0x1be16986b3132e 0x23e35881a90e25) (w 0x2604047843b02d9 0xb5c1698889043a 0x10ec2c4814305aa 0x19e169806700de))) (q (q (w 0x19c15f898b0dad 0x104363805505a6 0xbec1e48001000a 0x5fc41740558b5a) (w 0x1b5a02ac05500cf 0x741eb406f852a 0xbec1e4813c811f 0x17ea02ac0550b5a)) (q (w 0x1f0c35540ab827e 0xbec1e480050d82 0x1caa08ec0550b5a 0xafc08e41238432) (w 0x1c340338040823b 0xf2400286c1023a 0x1602a82fb0b5a 0x3a020c3b31379)))) (q (q (q (w 0xdc202ac199035a 0xe40754067873e 0x4f64378436823b 0x4f209fc44508a2) (w 0x13c02387910b36 0x3cc09f8323021a 0x52641781a7001e 0x596079813f0219)) (q (w 0x43a0b6c17d12cd 0x5f40a4416f829a 0x13c09e414984a6 0x69c007813f0646) (w 0x1a24350817d105e 0x4340ad87908317 0x62c2cd80f5088a 0x4cc055415b84a6))) (q (q (w 0x3c3c983c48157 0x11441c141338b36 0xafc0a486b08317 0x62e0c5816c831b) (w 0x636160818d0d31 0x162c2c685570255 0x6a62c082888257 0x1c740c8818d0009)) (q (w 0x4dc04a80d0831b 0x6e6475827a8363 0x9ca0ddc4ad09a1 0x12ec4e741c38542) (w 0x7f62bc84b283cf 0x278a10ac57d0f41 0x104448442198afa 0x88612c87ca843b))))))) (q (q (q (q (q (q (w 0x4a118c40b1055 0x1624095401380c2 0x8ce2c789e08257 0x263a118c4ff0461) (w 0x56c3444237813e 0x6ee27e81ba82b7 0x2082124c74f12d9 0x5ec25c424b91e2)) (q (w 0x704148424d8a2e 0x112409e424f8b02 0x94007425188ae 0x99e1dc83ea84cb) (w 0x9be05489231041 0xa1602382a90cb9 0x225a144c04f02dd 0x23e4148428d8b32))) (q (q (w 0xa5e28882b48523 0x20e046808301a1 0x23600781970d61 0x2ca0cbc46d120d) (w 0x6cc2f242a982fe 0x6ce13c827b036a 0x5f4089816511c1 0x4002867c82cb)) (q (w 0x1b1a000c5ad05f6 0x16bc36342d58572 0xbb634082b905af 0x5b2191c2b705ad) (w 0x1a64358815708a6 0x1a040c682ed0646 0xaf402642ed8002 0x136176867d0572)))) (q (q (q (w 0x1ae176806b0cf9 0x1af415b81650d4d 0x55c03584530b5e 0xbb433e804d0d1e) (w 0x114c4d740018002 0xadc34c8969009b 0x68c417406b8572 0x1425d806b0d8e)) (q (w 0x16ec10d847280d7 0x1ac0c641658b72 0x12c112816e80d7 0x159c0998973056a) (w 0x3d40be85710aea 0x224c32941338b36 0xed41938441094a 0x10c43fc89830caa))) (q (q (w 0xbb620e809b0b76 0x3cc00787a312ed 0x1a62191c17d01e2 0x96436a404d809a) (w 0xbb416682d30f02 0x114c02688ad01ea 0x1c4c34c86b10256 0x1654363809b056e)) (q (w 0x14243818d0b3a 0x11a2026c2d500d6 0x444086804f008e 0xb563b6882e809f) (w 0x9c2091c41f0245 0x166414b42ed8342 0xc9610d85b8852f 0x89429d839b02dd))))) (q (q (q (q (w 0x94c14782b5052e 0x5be22989af0b2a 0x3cc195c76d04e1 0x1ac002814902de) (w 0x1a64026818d04a6 0x16e409185ba800b 0x1ac10b899480d7 0x29c18087db0e56)) (q (w 0x3544cb86d505a6 0xaf404a81b10d62 0x160268005026e 0x130a026c29512b9) (w 0x145447c406b8cbe 0x21340bd85768247 0x23ec2e282af078e 0x1a720b7c59712e6))) (q (q (w 0x166c38786b50316 0x9c20c5c5970b32 0x23ec16a418d835a 0x6b61608699059a) (w 0xab4079838904e1 0x1a740a6817d03d2 0x165c0c5870f0d6a 0x94c1668005035a)) (q (w 0x249a0c5c2bf0582 0xbb400741ad88ce 0x23ec15781ef05ab 0x10c2f041ef84a6) (w 0x17c2fd8921010a 0xb5421d816900ba 0xbfc16782d103de 0x3c447d80ed0316)))) (q (q (q (w 0x10e12982cd0562 0xabc42681ad10f5 0x5dc026416984a6 0x33c02186a102d2) (w 0xac4157818b057e 0x10e3e18253059a 0x249423385db0b8d 0xbfc2ce82fb009b)) (q (w 0x5a60c582cd090e 0x123c4e3802900cd 0x203418d83ed01a6 0x10541a983b30152) (w 0x5a42bd85790d22 0xb0417f83c9019e 0x10c0c5843b090e 0x1a242be804c8053))) (q (q (w 0x167417d80430052 0x62c24382c105fe 0xa6002871f059a 0xc84007819b04ad) (w 0x165c35a869d02fa 0x1416082bf0052 0x10ac3ab402984a6 0xa601481908087)) (q (w 0x136094842b0905 0x1c1a033c4430705 0x5a62cb89df0f66 0x19a0bbc45d0655) (w 0x16942d382af0a22 0x94c38485cf130a 0x62e23f812080cf 0x25fa0c8c7b50e15)))))) (q (q (q (q (w 0x1bc14541ad8b9e 0x95e219881483df 0x15a42ca82cd1431 0x1454113854e85db) (w 0x16943d7885c8643 0xf24056432d8b4e 0x94c0bb40ad8b2a 0x234c45d869902ef)) (q (w 0xe0a19ac3b3059a 0x1694225833b8a16 0xd162e285a7130a 0x10844c2833b0b49) (w 0x1a6219dc5c50b4e 0xd2e1d988d31176 0x1b240bbc2cd02ed 0x1a42e0434f8052))) (q (q (w 0x231c3a5848f08ea 0xa4166816886a3 0xb441a880d482d3 0x10f404a8005059e) (w 0xd4408d86d686a3 0x25412981690e1a 0xbfc166834f0d36 0x46e01487090d92)) (q (w 0x94c36b857d03dd 0x1a6c0d880a30152 0x1b2401482cd02ee 0x19a08dc11b0052) (w 0x7fa033c5950f6a 0x34400985e50312 0x13041e7818301aa 0x1c4c50684a511ca)))) (q (q (w 0xa0c1fa84ef0e46 0x17ec233848b070e 0x5a60bd82d48027 0x17e400986270595) (w 0x17c0b381128027 0xe6c47c81690026 0x1ebc1c18119006e 0x122c21985a90a36)) (w 0x3fc06785cd08ce 0xa3c078897308ba 0x4e12982af03ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,116556755902488),(2,69824693149721),(3,1139531113859096709),(9,472488948566171323595648558961578994825939229097537754723992832889273900108857369),(12,29319845709387882234544141),(13,12349513906),(15,1044936280432230533),(20,562996687028084761),(24,1139548159443837101),(27,1139548158436941981),(29,972894629782790297),(32,463922444504834121),(33,122606016749714),(38,123160269340827),(39,990889786167500954),(40,8117486221324723634308),(41,8117553796210123595933),(42,125906229436562),(43,222654191878160),(49,220700573614456848),(50,53332622319625),(51,77078356066348288831357014),(53,257522056869060610790890029060),(55,1135008823070654518),(59,128108541304969),(60,1139539913710534820),(61,8449581680389965529241),(64,1067481769178734802),(65,238708374248824851),(66,382836206641291283),(70,815242252062326828),(71,414377897445457925),(80,455612110929358772513148182548),(85,1765446791144415257),(86,77380587516748346296598613),(88,1139531112986681484),(89,1139539910153576612),(90,3579082728196762968084),(97,314468205850267247214774861862),(98,7932955736791659724959),(100,117658147291287),(102,117659959255191),(110,8707642411847032242220),(111,1135024765384966209),(113,3579091706258489786385),(123,10469515317),(125,14698250387),(139,29319845709387882234544132),(140,1139548160047816861),(141,77078318542287466184212505),(142,972878685320454289),(144,1139532766214021277),(145,131403183644839),(149,4686026990258655297556),(150,436895895246839833),(153,8302025745498004365469),(154,454910295165779973),(157,8412616112100734443564),(158,981896880563921043),(159,1013431423804350611),(162,968362990595399812),(163,19344510362924130330935312),(164,123707206246557),(165,106114550341789),(166,123706736386205),(173,8301854587810906210332),(178,172884047904463087460432133052007853490192),(180,1022416633162195090),(182,120957890199709),(183,5192928282311697240101523369066653),(190,11611168925),(197,1148557007898992797),(198,125906229543045),(199,10469515309),(200,9408979025750979493984),(203,4685909891718998056985),(212,8523251547150365376678),(213,1139536611417235589),(214,140204712927389),(217,31132127499067310207008772),(220,1769948742108233732),(221,139103724937389),(225,106115020128409),(226,126456052408487),(239,125906229543065),(243,130307496837164),(252,17181941853),(254,1148547113099509926),(261,76168968148188647481917488),(265,6346400624718176714884),(266,140200082071702),(268,140200014823574),(270,959382182840967301),(272,137451235696797),(276,12148121753),(277,139654017630399),(280,1040449724913057945),(281,1148557007496159389),(283,1769961386357833749),(284,869292046472790173),(288,140200686010522),(292,12349513860),(293,4685968438514153873433),(294,126459139874987),(295,1040435979809603734),(296,995412627248357523),(298,12349513891),(299,121501874036756),(301,1107989974287311011),(306,108312969625746),(307,51683154124822),(311,391851654649405465),(322,57732701919725395081666705),(323,855785096552431766),(324,68010194844048916013621402),(326,1108014716319056050),(327,139100973080730),(328,609137228499441555666606842006),(329,106115154485426),(331,130307899932826),(340,1139539910153576485),(342,12752076954),(345,995364242830393397),(363,1253428),(367,106114617524378),(374,1153060609405435967),(375,6789185531782209126533),(379,1148519072331612335),(380,118208037306515),(388,77682560577619534917410966),(398,32040260867454665727688722),(400,16040902827),(401,129753983197339),(402,572024227046481959),(405,12148162706),(406,9445872513896720777373),(409,240188780772613882345525837848),(410,636378258548553594572085125145),(411,972894631258988677),(413,9445881522749270048958),(418,77380661434362020241064093),(419,257522661147534504764931063812),(421,77682892889213989817065497),(441,571993588077150695105126449207),(445,8191327264456065925175),(486,3837377681477190885412),(499,31435871780660140518457367),(511,1148541612991053984),(528,9445881518899032973502),(529,140754468626603),(530,1153027620231119005),(532,3579060193705750372372),(543,563003286043754525),(558,140200484511891),(560,29319919527919614859747397),(561,1153061708246114494),(562,1135036313747824852),(584,77078245480485829981479129),(591,77077323026176458423263392),(603,391847256133115929),(613,8597173647378755453093),(615,9224353919441487233170),(624,50583239565331),(626,1148547113166889158),(628,1071984270166769830),(629,1108012517295702182),(630,34088551882774),(644,436896998315434013),(660,274854729019146898384798203934),(668,138554371768492),(674,572024230066503727),(680,1144051760346538162),(728,96218878607500),(736,192967377928208),(740,1153061708313116862),(741,7674638256168789745804),(751,213862125879372),(752,216056316706820),(754,16624427273292065200537604),(764,213858098855952),(766,3187039),(769,121504424476780),(776,3350811),(793,1139532766214004890),(796,3252551),(799,990912329042010308),(800,4095654622005155168302),(802,1044936280230731909),(804,224307486343244),(810,46734747738132),(811,120407396147332),(812,139104127131748),(813,120960574849203),(814,6494033130150792765585),(816,68010268698602296885641361),(821,869290397003915408),(822,16577446042),(823,7674638256168252833925),(826,140754468642973),(913,15436906601),(914,423386197889835030),(915,1062946280693907493),(916,129205368447149),(918,17114325136),(919,3911115109376611991556),(920,30240126828564),(921,83017289097266),(922,8707655931444088512657),(924,123708011561121),(925,1126004372393943197),(927,12349513892),(928,15369437365),(929,7121298996998213730457),(930,1139548160517644445),(933,436900846606229533),(934,1031445275242807429),(935,12349513875),(936,140204713017537),(938,3911115109377417396240),(940,64382716314359581811826824),(944,436895897662758932),(946,11878793260),(948,9445881521099733975233),(949,1148555356886417562),(950,12148056210),(952,9445602261633181343888),(954,1044941228704391304),(955,106115154436246),(957,3579091739247999885385),(958,12953575568),(959,34088551882790),(962,140200686010538),(968,1125997774183284880),(969,1466500),(972,9076653868811560362128),(973,140200686117008),(974,7121271961105254760584),(978,137450900168863),(979,572024229395619902),(980,6567734512757298946103),(982,140750441873565),(983,130307900031154),(984,12282388612),(985,9445881521098324631742),(990,137451235827885),(991,15369412786),(992,17114259626),(993,1482925),(994,8523395679382683590806),(995,9335115476717469466757),(996,11543748661),(998,1126000523767685264),(1001,69825297104947),(1002,51682885672982),(1005,35738288791561),(1008,59380540940324),(1009,139102919499972),(1010,97318457319579),(1011,995382389537726610),(1012,9408965504506401276067),(1013,137451906982042),(1014,8523427187535362965668),(1015,1139539909952176268),(1016,83015275585556),(1018,55617081703874596701413527),(1021,1062976521022226596),(1022,990898031430934668),(1024,138550546104385),(1025,3837377677627759034388),(1026,3726679198787327729684),(1027,3726679198787327926301),(1029,828757450333233285),(1030,50583374045252),(1032,106115020243108),(1033,125907034874034),(1034,50583374045204),(1035,9334975835989278490781),(1036,968371786755547283),(1038,436899746758762521),(1039,106114751766686),(1040,391847256133091353),(1042,414377898519330836),(1043,67626139820052),(1044,563003285440184340),(1046,382835107532316680),(1047,1482916),(1050,1112510068736827588),(1051,30240126844950),(1052,138551351279669),(1053,76472823191347002126606488),(1054,1153027620231119021),(1055,887268507200036962),(1058,120957017759891),(1059,53199119357137852752724021),(1061,1139539363417915549),(1062,131403183644834),(1065,125347882704933),(1067,1153027619291373721),(1069,3800421139085892444185),(1071,65289927187904618030112904),(1072,12953460894),(1073,106115691372688),(1074,6420246148357993767059),(1075,1135012671427887157),(1076,869295895434625184),(1077,137451705573539),(1081,121510733267122),(1082,98417901805709),(1083,74356870862036485904154771),(1084,9298226489421435977940),(1086,69827377856604),(1087,869299193298288793),(1088,10470006837),(1091,4612122914324044087316),(1092,563017030879158357),(1094,423386199433338905),(1095,130306423800013),(1096,120409476751519),(1098,120409476751517),(1100,8191327264458147430550),(1101,999920078253867165),(1103,76170960671323168414474373),(1104,869295345007591577),(1105,7969961814929158963353),(1107,120960977182860),(1108,1139541013557887149),(1110,139104127500461),(1113,3763460089245669244944),(1117,436895898602283033),(1118,131407546204334),(1119,139104127590618),(1122,139103993372892),(1123,53332421550100),(1124,869295894964731967),(1125,1139548160047939757),(1126,141304224292990),(1127,141304223744064),(1128,141304224292960),(1129,141304359002208),(1132,1765480877145907216),(1139,572024230268117079),(1148,128654404575399),(1149,137451705442451),(1150,1126004372058382468),(1151,454892702778163205),(1157,9335160516013486391474),(1159,4686026979260921790480),(1161,51682885673030),(1163,68726725304412),(1166,118761551708253),(1167,7969862735736215904406),(1171,4612122919273994133529),(1173,6346400623618463760516),(1174,9076870070184600985766),(1175,7969817686545936883848),(1176,486444290798067732),(1177,106115020243097),(1179,138551351410741),(1180,74357719596934553291792550),(1182,118479416344720865891827728),(1183,1067448780742549666),(1184,1153027619828457648),(1185,972878684850667553),(1186,7121298997547969659037),(1189,1053963823135424669),(1190,9298212976966775767068),(1191,69827377872990),(1193,963869286773473345),(1195,68916889244808478203641988),(1197,139103926198485),(1198,57430765657770610398552216),(1199,1107991623554752678),(1200,9335083922380335382668),(1201,8633945526239057240226),(1202,89070979211396),(1204,139104126533676),(1205,139104127500332),(1207,990898031430869125),(1208,12953493637),(1209,120409275383965),(1211,1062946280693801093),(1213,1507509),(1214,17181941980),(1217,414377900465627161),(1218,140754468946125),(1219,53199119402182096639008866),(1220,486445391383273517),(1221,1499317),(1227,12282405037),(1228,120960574849107),(1230,77682708151571025082138771),(1233,99517749092515),(1234,3579051192005664382998),(1235,17181941996),(1239,16980476124),(1242,7121298997547969519769),(1243,7121298996998213705881),(1244,990909030103883909),(1246,463922444504809545),(1247,58337054090500026745225269),(1248,869299193298264217),(1258,1013431976647647389),(1259,140203236409507),(1262,990910679573143685),(1266,15302459497),(1267,990898032571818124),(1272,106114550341785),(1276,14499595734637613301764),(1279,8744810658609753637036),(1281,16911966261),(1283,314473646016451012196487979058),(1285,572010484829167686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1662327,get4 s1662327 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1662327 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c01b89a31099 0x25cc00981678a2a 0xd144698253055e 0xb440b385cd0906) (w 0xbf401482fb059e 0x3c44b982af05fe 0xb342ca8253051e 0x46c03386d50236)) (q (w 0x1c1a009c2cd0052 0x4e4c580130af6 0x25421e80190205 0xbfc2ca81910d32) (w 0x66166828f01da 0x18623a80610b81 0x6608d80130031 0x40c46380610e95))) (q (q (w 0xb4404a843d01aa 0x1c043688691059e 0xbfc14780ed0032 0x1401480670026) (w 0x1aa2030c2cd0236 0x6434882bd132e 0x4e363801300c2 0x165416683350659)) (q (w 0xbb200cc11b0026 0x169c19d80ad0886 0x1862ca82cd11a6 0x184243834b0159) (w 0x46c0098019059a 0x19ba009c6c704a6 0x1c7200cc3a9047e 0x126408940618052)))) (q (q (q (w 0x1ecc23d83fb092a 0x1842ca819080cf 0x61413440ad859a 0x7a402e805f0bca) (w 0xb343d482af01e2 0x26ba076c247059e 0x1ac408b88ad0866 0x20b400a86990316)) (q (w 0xae4030809b0e62 0x2b60568013056e 0xa2c10c81cd12ed 0xc8c158410384b2) (w 0x1b543588259115a 0x17445487348237 0x85410c81c9039a 0xabc0f682b101e2))) (q (q (w 0x62c166811a82cf 0xae415b80ad0d32 0x2b603085950026 0x17422580530161) (w 0x16c401b805f0706 0x6142ba87ef0bca 0xb3c39880ed02fe 0x6ac381804b0022)) (q (w 0xb3447d817d001e 0x40c4b988a880a7 0x1b442be82590e52 0x3c06880a300a6) (w 0x254c354817d11f6 0xa416680ad056e 0x1654009809b04c6 0x120a014c2ff00c2))))) (q (q (q (q (w 0x48c2e685c50b9e 0x15f4110897302ce 0x1f0410c81bd04b2 0x1b541f285950d32) (w 0xae406880a30152 0x26c0148061059a 0x1c7a009c2ff0026 0x4e0098005800a)) (q (w 0x2052014c2570b4d 0x1bc00d4053812a 0xbe02f802e8037 0x1982030c8bf0e25) (w 0xbc069406f8812 0x6d42f980ab0e5a 0x4c13f81b910b6 0x674013402f8152))) (q (q (w 0x4cc44d40338066 0xa22055c479088a 0x4fc47d813d05e6 0x32a056c59701e6) (w 0x3cc47d808b05ea 0x25dc1c980328117 0x3c4025805d047e 0x3c0f481ed0706)) (q (w 0x23ec15789730562 0x1d408940b182fa 0x534396849d0197 0x34e3d982f308f6) (w 0xbcc0a680cb093d 0xafc36b40cb8e5a 0x37c446815b01db 0x105c1d5849d08ce)))) (q (q (q (w 0xbc40a6872d0196 0xf24067816f05e6 0x34c0a4825301fe 0x15dc1e1832a8197) (w 0xe0c23d85c30a26 0x34e222825308a2 0xddc44680ed0275 0x14542e1849108ce)) (q (w 0x3cc08582b500ea 0x64c0ec81d7001e 0x9c413681a30342 0x534396880d0636) (w 0x5bc06f82f305e2 0x11441c184330792 0x32c069844504a6 0xcfc1ce40758f86))) (q (q (w 0x126c1f884eb0a72 0x2c1d4804913ae 0x53402e83830a9e 0x48c0788515109a) (w 0xabc15885cd044e 0x2592024c47b13aa 0x9c408681a10326 0x124065c2f3029a)) (q (w 0x89c2e6404984a6 0x172069c2f3055e 0x1bc39680ed8e76 0x11ec02480d3029a) (w 0x5a42bb404984a6 0x23ec1578973078e 0xc9c017406f84a6 0x6e00d87150e36)))))) (q (q (q (q (q (w 0xf2402480cb00dd 0xafc00d402f84a6 0xf0c1e880df0276 0x145c27385770762) (w 0x3cc47d82b50b7e 0x75c1a0800f06ee 0x6840c981c903b2 0xe0c138826d0346)) (q (w 0x11442228495092e 0x1d43e1802f0866 0x1db200dc2530792 0x15ec2be82710116) (w 0x94c067801b0ace 0x444039810c8037 0xbc23281f4805f 0x23ec15a82f30e5a))) (q (q (w 0x9c40c9876d01e6 0x6c3e182530792 0x14441d483828037 0x8fc39a866f0cba) (w 0x4ba024c19d0096 0x11f407882450e66 0x1f3402e80b10d6e 0x16c40a680490e5a)) (q (w 0x2b4007804b033a 0x200400980ab02fa 0x10ec05a40498036 0x85c311823480df) (w 0x14da039c27f0372 0x197426483930a22 0x674019864512ee 0x2a435f82f9001e)))) (q (q (q (w 0x1bc04c80730146 0x17c11f80470416 0xbc439682a70d6e 0x7dc00982fb019e) (w 0x1b240a1880102fa 0x7c1b3841a8067 0x8bc233837b0802 0x249c35f81af0146)) (q (w 0x208413c827b0416 0x15d412c82a70d6e 0x2c400782450ad2 0xbec067803311f6) (w 0x20040be80130792 0x6c02486c10d92 0x53411f82848037 0x15d4076401f80ba))) (q (q (w 0x6bc2bd80671016 0x12dc3bf80a30e12 0x67402585b109da 0x24dc15d801311fa) (w 0xbec06782a710ce 0x7a019c01b04c6 0xbd4179873102fe 0x24dc04d88670066)) (q (w 0x6200fc01b05f6 0x23f40a68383008e 0x1ef439487cd12e6 0x24dc00f825905e2) (w 0x28200cc01b05f6 0x1dfc39881af02fe 0xbec0678867054e 0x7e04d82630026))))) (q (q (q (q (w 0x25dc45e85db0b89 0xbc43de824f11fa 0x28c00f857d04b2 0x50c10589a5045e) (w 0x4c06780190e1a 0xaec17d893704c6 0xf3c03540198036 0x1a1200dc439086a)) (q (w 0xb0434382bf0f86 0x6417d88390e3a 0x15e449640198b2e 0xbcc38c884d03ea) (w 0x3cc47d87e1056a 0x1ac43b6871303f6 0x68c0c981c903b2 0x16544bd827102fe))) (q (q (w 0x4c18082530032 0xadc358401f8f86 0x11e00f80338d8e 0x1dfc05387db00c5) (w 0x1b5436384ed105a 0x45a009c0130602 0x7dc0094049826a 0x1c2a009c01f008e)) (q (w 0x640098143035a 0x110c0c7896a8027 0x16542e785a70b4a 0x1a1200fc0190026) (w 0x1f0c0c786ab025a 0x1b1a00fc01f0026 0x4c00f804781ee 0x7c09b8698803f)))) (q (q (q (w 0x7e4c580138026 0x9d408d81f70065 0x25cc00f80190b2a 0x11c009825905e2) (w 0x13b2002c005003e 0x97443b40138146 0x227c0f6820c8033 0x229a00fc04b004e)) (q (w 0x3d408640278892 0x169c22388ac8067 0xbc3c84047934e 0x18e1c584be805f) (w 0x19e1dd840506e5 0x24404f801b0799 0x6e18f84f91006 0xfac1f480af1165))) (q (q (w 0x1be05b80e080d7 0x1a8a039c599099d 0x7a416f40758586 0x1df43d7408b8296) (w 0x26612c81a88123 0x165c15783210b89 0x2860fb80dc813f 0x25f2055c0930851)) (q (w 0x21d402740ad889a 0x1df2027c0f50222 0x2c618c831102be 0x2d601183950681) (w 0x24da05bc4ad0ff5 0x3cc01740cb82da 0x1f8c1c1402f84c2 0x43a06ec8c50672))))))) (q (q (q (q (q (q (w 0xb9c43040df8116 0x7d2076c3190626 0x207207bc201043e 0x15ec2e24103887a) (w 0x43e11d83108217 0x177c23a82d90a89 0xca431a85fd0bf2 0x1a40538017070a)) (q (w 0x209c245810306ba 0x3540688761118e 0x1daa00bc43d012a 0x1e12034c25301ea) (w 0x120c069410384a6 0x20bc02a85388223 0x48e14f897a8237 0x1e2096c3bf0ed9))) (q (q (w 0x414108412f8636 0x4ce0a5808b03d2 0x217a09ac2a50161 0x27e446c41378816) (w 0xa940f1413b8e62 0x494430413d807e 0x14607a8050824b 0x1dda03dc41100f5)) (q (w 0xaba06cc9f101b2 0x118a09fc2dd04b2 0x16c3f3414385c6 0x14641158553055a) (w 0x5261c084cf0ae6 0x165445087bd13e1 0x4dc3bb89f0829b 0xac209bc03f0182)))) (q (q (q (w 0x56e006825f0086 0xabc15682610085 0x17142e3815b109a 0x90c3be415b8b2e) (w 0x2c615280b10626 0x23fa0b3c5d10b4d 0x5040714097812e 0x15ec2e8876881c7)) (q (w 0x132c13841418b2a 0x5be11e831482d3 0x42a0bbc2530481 0x1612085c2e30b2e) (w 0x1354281418389aa 0x63e26a83528317 0x1c8a0c8c4d50971 0x13542a6419389aa))) (q (q (w 0x6ae27487188353 0x1c620d6c4d50389 0x13fc38c41b18b02 0x6e627e8718836b) (w 0x1c620e2c57f0e31 0x70438c41c98af2 0x73625a87188383 0x1c620ebc34d0e31)) (q (w 0x1fb438c41bf837e 0x78e3f4871883b3 0x1c620f2c4e50e31 0x1f1438c41ef9272) (w 0x7fe118871883f7 0x1c620fec1fd0e31 0x135403b42019216 0x6ee0dd871880ef))))) (q (q (q (q (w 0x1c6204fc4d5013d 0x19c38c40b7816e 0x26604c871880cf 0x932105c4d50641) (w 0x13540a4421189aa 0x85615b896a8293 0x1a6210bc8610629 0xdf400580510586)) (q (w 0xa94029868080a3 0x86639c83fe80a7 0x5040ad847f1159 0x5062e882e30af6) (w 0x1c1c41e81f900a5 0x1c7435885d10282 0xb8c07f82c70586 0xe5c42540538dca))) (q (q (w 0xb8c2e8846312fa 0x56e3e4871c8283 0x1a02110c15d07fd 0x211c2ab81551306) (w 0x884385843b1112 0x12c06f80f1103e 0xacc0ad886b001e 0x1a6422e81410e3a)) (q (w 0xb8c2cb851b00a6 0x279a029c6fd0dca 0x154138414183d2 0xe0c1cd81410a72) (w 0x165c034845d10f2 0xb8c12987af0206 0x506409853880d3 0x155c45d81c30d01)))) (q (q (q (w 0x1a640a082071112 0x1bf428d870b00d2 0x1a638e810304a6 0x50410281e90431) (w 0x1a6129810300d2 0xe5c0a0c8730705 0x94c3d7806902ce 0xb8c2cb80530d8e)) (q (w 0x10841c140538dca 0x37c4404069872e 0x213438e820902b7 0x1a412f86c712fa) (w 0x19b415881770b8a 0x1a617184630b2e 0x4c40a5843f0d31 0x22b4102871d062a))) (q (q (w 0x59c0f1884c82cf 0xeec085809f044e 0x165c385804d0af6 0x1a421584670556) (w 0x27e37282e300a6 0x4a404f8493042d 0xf8c37282e300d2 0x10ac1c183970726)) (q (w 0xb8c029806908c6 0x82c0e440698dca 0x165c03485c90b8e 0x202034c6e505c6) (w 0x15a42ba85c70856 0x118c0348785055a 0x14c37282e30b2e 0x7440df894480d3)))))) (q (q (q (q (q (w 0xfcc0fe81e510c2 0x984021812905c6 0x14e440f801e813f 0x7e19c80250042) (w 0x207c29589870e25 0x13dc48b82c50d62 0x424202809f0de6 0x7c32d83df0866)) (q (w 0x134021888f0706 0x1c7428d842b0252 0x1b1c2ba82e3055a 0x98412f800f0206) (w 0x3d4040401f8f0a 0x7c2e6850b1102 0xab436385690aea 0xb8c2cb81030f0a))) (q (q (w 0x7e2e8871d0ba6 0xe0c29b88730e99 0xb1c363404d911e 0x7d41038271013f) (w 0x165c026856701a6 0xaac288871d05c6 0x10e00580430d32 0x7ac069c2c90d61)) (q (w 0x22404041038e3a 0x10a084c00f0cae 0x1a6408181090012 0xeec08840438a22) (w 0x25bc02e83e10ace 0x40e17189730b2e 0x46c084c2c50d8d 0x40c007817d0d62)))) (q (q (q (w 0x3c41c183970726 0xaac021845d12e6 0x10e288871d05c6 0xe0c29e8209004d) (w 0x1b1c4408511111e 0x10c15881770aea 0x17442e9871d003e 0x165c171805300d2)) (q (w 0xb1c38e401f8dca 0x15410385388087 0x10c363825304e2 0x1e9418740698012) (w 0x1a62081c77d00ba 0xe4c29b406980d2 0x634084410b8672 0x52c0f486b10a72))) (q (q (w 0x25cc1c1839b0226 0x1c744b7865b0efa 0x252a088c5110216 0x1b940348111072e) (w 0xc943bf40698a22 0x294015813b0bca 0xae09c80d101aa 0x27c42e5877d10fd)) (q (w 0x1a04049802a814b 0x12fc2aa84a7014a 0x1bcc4f283ad0d8e 0xcc40f48205105e) (w 0x14ec18d80250046 0x146c06e83e10e26 0x25f42ea88d10022 0x256c1c183bd0daa))))) (q (q (q (q (w 0x26e401340118a22 0xe0c1de80110d32 0x1b1a008c51112b6 0x20ec4bd81ef1312) (w 0x55418585710ace 0x175419b811307c2 0xb0c363402b92fa 0x1a6407e828f014b)) (q (w 0x7d402d82250056 0x1844b588f9109a 0xdf41cd83930a6a 0x2c004851b0022) (w 0x2572008c51112b6 0x3f44db81130616 0x23e40fa805b043e 0x241be839b0a6a))) (q (q (w 0xc22015c5110016 0x160c09c80930fe2 0x106402e868100fa 0x7a4102814d075a) (w 0x14ec01180210662 0xf7434c80dd07c2 0xe0c44883bd112a 0x1fac14986c70056)) (q (w 0x1754008825905ba 0x16544ad897d11a2 0x1c7c372851100d2 0x3e440f820c8023) (w 0x9401183830a76 0x256c1f0888f0672 0x16541578575055a 0xae16186b08043)))) (q (q (q (w 0x1dfc35881af1015 0x25ec34c86c70586 0xb34182877d12de 0x25f409f86d50042) (w 0x14e2010c59512b6 0x94c1388055034e 0xe5c1c140698012 0x1a64022896f004e)) (q (w 0x1a4363877d0086 0xabc2b6804c804f 0x223c2138382808b 0x42c02285750cb6) (w 0x10c34c4045855a 0x8401380448087 0x242010c0110dca 0x180c013c65b12de))) (q (q (w 0x1b1c38f85890086 0x10e28d871d00d2 0x8c29c823d0419 0x8e0218339004a) (w 0x61c37984f9098d 0x94198882f0d8e 0x25ac030851b0636 0x9a021c3810046)) (q (w 0x2344056402788b2 0x94c05240458e16 0x10c013869900e6 0xe04004802312d6) (w 0x2637280110042 0x9c2008c43310f9 0x14e416286c70332 0x3c267817d0d62)))))))) (q (q (q (q (q (q (q (w 0x1d3a010c71d0f26 0x3cc34c809f053e 0x144428783810042 0x8638e8793052e) (w 0x8e3f0817f1021 0x1c1c1dd8577038a 0x9e09f86d5032e 0x10e1dd81c50aed)) (q (w 0x61c0cb87070fc2 0x4fc36a80270d8e 0x13e40354027808a 0x15542ab821b0982) (w 0x11b43bf87a70b7a 0x61c3f080430e0e 0x13449986c6809b 0x25ac02280270d02))) (q (q (w 0xb3402f802100c2 0x4fc36a87af0122 0xe04287850d0a22 0x863c9871f0a36) (w 0x20d40c984a3107d 0x9e25d8407038a 0x190427880630911 0xd0c26d81ab0a52)) (q (w 0x16342c5821b07d2 0x16f40d785550aae 0x13b4057877f0f4e 0x9c2bb404d88da) (w 0x21ac32b40278776 0x165415886b112d6 0x1ff434c40638f26 0x7dc29d82c30736)))) (q (q (q (w 0x146c02682cd00c6 0x1f8404c40698976 0x53403188f9030e 0x1b5416e813f0536) (w 0x1b1c013870700d2 0x16543c9851b1266 0xfaa013c95b008a 0xa42034c0a91332)) (q (w 0x1fac09f81b10192 0x11b403486d505ba 0xe4c3f080430e0e 0x146c358853b030e) (w 0x11434084bb0b2a 0x6cc021406992b6 0x91c25b80970e0e 0x1df416e805f0daa))) (q (q (w 0x1a40fb8063059a 0x18e34085950f26 0x8e3c9851b0045 0xec41aa841907b5) (w 0xfbc1f580e31166 0x65c05482d905b6 0x22ca034c46d090e 0x38c1c9833d06aa)) (q (w 0x1a416c82db07de 0xa4c36a81970152 0x8c021870708da 0x9c34080630d8e) (w 0x1142ca87930976 0x1e4c409402792b6 0x10c02886c68087 0x196403080fb001e))))) (q (q (q (q (w 0x1544013871312d2 0x844ad87930b2a 0x7c38f86e50012 0x12c407d800e804f) (w 0x10e389865900c2 0x7740ed803d0315 0xabc3be8307060a 0x5d40bc817b039a)) (q (w 0x195c04040518976 0x5ac2c5831c80c7 0x1a6404985bb0e62 0x107431980df08ce) (w 0x12fc4b188ad0412 0x19c3bf86f313ca 0x13438388190d02 0x1fac15886d5059a))) (q (q (w 0x64403f8063056a 0x146c3638051001e 0x25f402285950f26 0x12ec2b884a112b6) (w 0x18c4ce404d8086 0x13401181cd001e 0x1c7c01385710086 0x25f43c985950aa2)) (q (w 0x7c004802112b6 0x7dc29c40238dca 0x9ac3a78055011a 0x1c74008871e804f) (w 0x166c15a820902b6 0x1c7428d83830a7a 0xefc03183bf111e 0x9c3638021001a)))) (q (q (q (w 0x5f435840118f26 0x10e16382c50d32 0x1b1c3728011001e 0x1c740048793004e) (w 0x9e04f86988023 0x1a62026c3bf111d 0x20bc36382c710ca 0x7a410382e10606)) (q (w 0x14f42cd82b50562 0xefc031804d0706 0x1c740108793001e 0x1b1a010c71d0086) (w 0x240088021053e 0x2600f80230dca 0x172008c13302d9 0x3c4430401f817a))) (q (q (w 0xa1a010c30f0562 0xc1c4308043817a 0x1df4158404d854a 0x1562ca874480a3) (w 0x1e62031c9f101d1 0x8ec3f2406790c6 0x250416e87eb0626 0x37a034c2990b2a)) (q (w 0x8e440f820301e2 0x63c1dd83de80e7 0x4da03fc32f00f6 0x57c08e40818536) (w 0x2460d8895e811b 0x27c40de87f50eed 0x26611c820c812f 0x19aa03fc41100fd)))))) (q (q (q (q (q (w 0x1c2a02cc05b00b2 0x57438540ad881a 0x356226870a8193 0x1c2a06ec40f0e15) (w 0x114c38540df892a 0x42e0ab870a81f3 0x1c2a088c44f0e15 0x125c38541138756)) (q (w 0x476204870a8237 0x1c2a094c4030e15 0x110c385413782c2 0x53623b870a8277) (w 0x1c2a0a8c1510e15 0x121c242415782c6 0x57624383ae82b7 0x10620b0c4870bb1))) (q (q (w 0x121c20d4163890e 0x5d624385d682cf 0x3b20bbc41113b9 0xa9404640ed8532) (w 0x25e1528096811b 0x5a0bcc2fb137d 0x4dc07240178272 0x75c08e836e82f7)) (q (w 0x10b42178576823b 0x158c2b78066831b 0x1c603881da80cf 0xc520c8c6630a91) (w 0xbac43041998192 0x218c0ab80ec834f 0x1cfc12a80f682af 0x1e9408f8599055a)))) (q (q (q (w 0x94c188831310c2 0x1df415740f7853e 0x90c0788050823f 0x26dc4ae41b190c2) (w 0x22a0d9c2dd0fd6 0x1c40814107820e 0x134c05b8573035a 0xa640e0809080e3)) (q (w 0x54443083108123 0xa6446880ed02ae 0xd2431c8190816f 0x16f42ab858b07d2) (w 0x1222081c46d0f4e 0xe2c320406d80da 0x13c4081806506ca 0x6bc2a083430356))) (q (q (w 0xfa426d85290912 0x1f4c13c821b0aae 0x16f42c58725015e 0x19623687a70b1a) (w 0xd940168003036d 0x243c2f8861f0716 0x1942fc805700d6 0x6ac29484f10912)) (q (w 0x6bc10d834309b6 0x162c2a0827907d2 0x1f4c05785570b1a 0x11b439287a70b7a) (w 0x25c40074003832e 0x3aa016c2550e9e 0x19e2032c03f0822 0x1b1c4bd829f0546))))) (q (q (q (q (w 0x15dc044832a815f 0x94c14782af0422 0xb4c05740898b2a 0x250c24540af8006) (w 0x16a42bb843307b2 0x1bf40048211019a 0x165415282af0562 0x11c03a868a819b)) (q (w 0x16540b086db0cea 0x336066868080eb 0x1a640a481ed0055 0x242d4874512b6) (w 0x9842ca85ad0dfa 0x16b40c18075019a 0x1e4c0d287c68057 0xa3203ac6fd0012))) (q (q (w 0x1bcc4ad89bd0762 0x1bf4004807b0b52 0x11b401580750d02 0x16b41f28183031e) (w 0xb4c16680af0b2a 0x239a015c2750006 0x1e7203ac55509b2 0x1bcc34c82a5007e)) (q (w 0x1ee28486e50d02 0x2240ef88130cf1 0x28c03d86c704a6 0xb3423687d50082) (w 0xf940c1800305a6 0xae01585ad04ea 0xfa2020c3e70185 0x1d6236855b00ea)))) (q (q (q (w 0xfaa020c04104f9 0x239a03dc55f04ee 0xfbc13e855709b6 0xac054807b07d6) (w 0x1c4a015c00308da 0x152428384c10372 0x2260db816b09e2 0x15c333861f0ab6)) (q (w 0x6ac16c82db01c6 0xfac2ab88e70a82 0x1ec13e81af0056 0x2a41f783430006) (w 0x1b424540af88da 0x2184078810c80db 0x30e1528155061e 0x10f437e80090b51))) (q (q (w 0x165421980c30d32 0xf44230806a8187 0x1aa066c06d0766 0x239c2ab890f0742) (w 0x16a44ad85050a92 0x199c06686fd0012 0x30c244806d00ae 0xb6416d846d0b2a)) (q (w 0xb4c01580af0d02 0xb4c3728003059a 0x1b4459402b8006 0x1ec5058a071226) (w 0xb6c23683b30876 0x1ae2c4800305b2 0x1d52057c23b13e1 0x51c1d080a904ce))))))) (q (q (q (q (q (q (w 0x122c03684890a0e 0xb6c169846d10fa 0x3da036c00305b2 0xc16986e5059a) (w 0x30e2d6802b02ea 0x1a0a066c2a11369 0x102078c88d0876 0x22cc03a84d709b6)) (q (w 0x11b403d82d905b6 0x11b405480e307de 0x1d606186c68083 0xf744a685050a91) (w 0x10426d835502c6 0xec42ab866711ce 0xfac1f786ff00ae 0x223405580e3106e))) (q (q (w 0x11b41f286830152 0xac00182d905b6 0x58c48e407b80ea 0xfac1aa806d0762) (w 0xc1f280a90082 0x11b403d894f058e 0x1aa020c68100ea 0xac23680f10ef6)) (q (w 0x2240d5406b80f6 0xd0c26d861f0cce 0xfbc02b81af0ab6 0x2a4071883707d6) (w 0x1504020806b0cfa 0xb6c236807b129e 0x10603a800305b2 0xc4a02bc02b0e39)))) (q (q (q (w 0xb342d682a502ea 0x1ae00180410056 0x10cc03580cb0d15 0xb4c16d82d90666) (w 0x33c02b82c70006 0x11b403a802b0082 0xc16986e480d7 0xc0aa86988007)) (q (w 0x15c163804100d6 0x5a40d5400380ea 0x9fc1a181af09b6 0xb4c129826f0496) (w 0x1061de837d0152 0x219202bc07f0325 0x1cb417982f502a6 0x1fba035c59711f6))) (q (q (w 0x13c10a406d833a 0x13e2ca874508b2 0x12c03680370705 0x1c7c035800f000e) (w 0x1bf400286810002 0xae434c817d009e 0x650186b10b2a 0x1e088813b0705)) (q (w 0x16a2000c2b70001 0x2014379403781aa 0x1a6428486c68097 0x382027c7070dfa) (w 0x218c01c81db0502 0x1ae06c829d061e 0x13405e81cf01c1 0x36414e806b10c2))))) (q (q (q (q (w 0x1b6431830e80d7 0x25c0ed80758072 0x392026c29d009a 0x27c414e808d003e) (w 0xe40e7806c803f 0x27c414e806b01d2 0xc3a035c04d037a 0x21844f8806d8502)) (q (w 0x6f4035829d017a 0x24bc430404d809a 0x25a035c29d062e 0x13602680ed015e) (w 0x72c01c8863050d 0x38203dc04d053a 0x1fe14e877713e2 0x1fa031c77700c5))) (q (q (w 0x37407540898172 0x6940c54097826e 0x62a054c091009a 0x244026800f032a) (w 0x572044c0a90112 0x25c0468371071e 0x9437e841102ee 0xa740324025831e)) (q (w 0x19c43182ae80cb 0x1ec40b8806502be 0xa743ac804d04ca 0x18e14e806280cb) (w 0x46c41a825b001d 0x4dc089886300d6 0x10441b8829d0eb2 0x1ae0488081031e)))) (q (q (q (w 0x3c1c7883504b5 0x1d0a04bc86302ba 0x1ac04b82dd02be 0x10443ac806506e2) (w 0x2040c780250dfa 0x13414e81d50112 0xb9c02140258122 0x218403681e08087)) (q (w 0x27c414e807f017a 0x1d0a012c0250eea 0x1340de89f1038e 0x2184434406585ba) (w 0x364032829d0086 0xa7409b80ea80d7 0x62c048406d80d6 0xa74021886103c2))) (q (q (w 0x206026819500ca 0xdfc1a0815d06e1 0xb9417b822d0352 0x654040801f011a) (w 0x134005817102e6 0x10c43080250792 0x2440c78065053a 0x142005c06d00d6)) (q (w 0x5741be80fd04b2 0x21840f0818b06e2 0x2440c780650086 0x2e4005826500da) (w 0x3ac0aa804d00c6 0x1ac0468067053a 0x7c0d2800e803f 0x1ac03180b9009a)))))) (q (q (q (q (q (w 0x30403f400b8016 0x35c03a400b8016 0x2c0e9829d00f6 0x3740bd400b809a) (w 0x96223863e803f 0xc340a582230365 0x1ba021c13f04b2 0x382026c86103a6)) (q (w 0x23c39840138026 0x14627085e1046e 0x23e43bf82cd0559 0x2bc0584063835e) (w 0x108c2674065826a 0x16542ba83c10786 0x20c08a80ee80cf 0x1cbc32480850c22))) (q (q (w 0x91c024801680d7 0x5e09c843d0136 0x261422381430705 0x17442c787510b4e) (w 0x1b604d89308093 0xcaa037c8d10331 0x8c3a24075877e 0x964010407b8b2a)) (q (w 0x8614c804305ba 0x502021c07b0df9 0xe6412c82dd0166 0x232c11e819f12c2) (w 0x640c680fc80ff 0x1a40108583018a 0xb7412c85950fd6 0x8c4d740198532)))) (q (q (q (w 0xbec394804f12b6 0x4fc10880190042 0x1654048898b016e 0x1a6200cc06905ba) (w 0x64027c6b1014a 0x165403480211316 0x6403f804e8033 0x1a42ca898b0042)) (q (w 0xc4c0d383188033 0x27c4174810e8043 0x2342010c2a50042 0x211a027c8cd0006) (w 0x2224039851b0266 0x15b408f40698566 0x264132865b07c2 0x22c0f480f3020a))) (q (q (w 0x5f408381590296 0x14040cf813c80e7 0x2b406a895680ff 0x12fc18d80248103) (w 0xc428d852d0706 0x133a012c0d5006e 0x1842d4403183e6 0x174401040838b2a)) (q (w 0xab40f883828043 0xeec44c80bb0fce 0x101c0ad805d00b6 0x16c0a788a280bb) (w 0x514073405b854a 0x1df402e803f043a 0xeec203808d00b6 0xc41c1405b854a))))) (q (q (q (q (w 0x165402d800d04be 0x1164223845501aa 0x1d94039830e801b 0x1b1a018c2fb0d62) (w 0x176000805b92f6 0x1b1a039c1550dca 0x232427640858492 0x1b9400d81870eca)) (q (w 0x21200dc0850002 0x1b5400586e50002 0xd401f86f30036 0x1cc07280eb0146) (w 0x1b9400086c68037 0xee005803b00e7 0x1ac402182c50e39 0x28c27682cd1382))) (q (q (w 0x1b5400086e5123e 0x16c00d86fd0076 0x24ac043876c8037 0x394363822904e6) (w 0x42c0758039006a 0xb344e0403b8036 0x1c7416286b109da 0x2c36a877111a2)) (q (w 0xe401d80010dca 0x42c07280eb0146 0x494495401b8036 0x13b416689c1061e) (w 0x2c36a80a302aa 0xd601a80010dca 0xee16281790d61 0x234072803501d5)))) (q (q (q (w 0xd600086e502aa 0x1c4c01a87410d8d 0xb8c0ba401b8036 0x37c42240358b3a) (w 0x1340668857006a 0x55400d81c30eda 0x42401ac05d0dca 0x1e6c0ba801e809b)) (q (w 0x5e406d80390dfa 0x270442b82cd0026 0x1b1c02686b10eca 0x55400d859d006a) (w 0x174372800b0daa 0x4c01c877c8037 0x1ac44e08013859a 0x2c36a805b02aa))) (q (q (w 0x1b5200fc05d0dca 0x84a009c00b0026 0x90c11d80bf05de 0x7dc009830f10c2) (w 0x5540158707003e 0x1c7c00586d500b6 0x1c7402e86e50042 0x49c43040138036)) (q (w 0x3e442b8313021a 0x6c38e801311a2 0x4e02e86e502aa 0x4c15182a500e5) (w 0x1db401788448027 0x1b1c22c8595105e 0x1a0400286fd0002 0x7e372801b8026))))))))) (q (q (q (q (q (q (w 0x1c7415f87c30d61 0x1b9400086c7003e 0x5f4050800e803f 0xbec05087c8801f) (w 0x3c1288010805f 0x1f2401ac2fb0012 0x1c7401787930362 0x1b1c17d800900aa)) (q (w 0x42017c01f053e 0x115c16286b10eca 0xbc2cd85990706 0x15438e829f0d8e) (w 0x2600f82fb0012 0x16412f893f134d 0x8f4430823b0362 0x4ac0b240118b2a))) (q (q (w 0x25ac0c48060805f 0x119c10d81210bca 0xe60b585bb0b72 0xf5432a801d00d5) (w 0x13604d85570b16 0x16ac49e843300a1 0x1342dc80390436 0x29c0b5802f118e)) (q (w 0x9e438f805f0e0e 0xb8c3be84b709da 0x91c13480ff059a 0x45a017c71d0136) (w 0x4c4416801503f2 0x9a4017806f062a 0x26c14c86d5048e 0x4c34080090dfa)))) (q (q (q (w 0x1c7400f829f0d8e 0x4640198382805f 0x1ac40c38713118a 0x1b54123826902da) (w 0x2437e809b0532 0xa7c36380130d02 0xce00f85950616 0xc6c358807910a5)) (q (w 0x112c1eb800f0706 0xcc21985a108b6 0x5fc17d830511f6 0xa6436a824704d2) (w 0x1a0400486fd0136 0x7c14f86c70026 0x44017400f8b2a 0x3e00f871d001e))) (q (q (w 0x32403485571051 0x3c162803b0d62 0x2437e809b05f6 0xa7c36380130d02) (w 0xba42124009803e 0x2437288cf0296 0x25ea007c01b0b5a 0x2401840118012)) (q (w 0x45a00dc0010dca 0x221c21d882d002a 0xb1400d40158136 0x32417480150dfa) (w 0x1b1c00086e50296 0x4c4007871d0022 0xc2007c0130d02 0x25ec17186c7058a))))) (q (q (q (q (w 0x5600482330e3a 0x7a00dc0110d8d 0xec38e4015802a 0x1b1c3d685ad119a) (w 0x1bf400286e50022 0x4c340800f002a 0x32401d400f8012 0x167400487ad02ea)) (q (w 0x1d9401a4011801e 0x1bf417d82c50d62 0x22c0b640118022 0x2cc1c180f50896) (w 0x4438e823d102e 0x19b41fe401582fe 0x140403b82cd02ce 0x7740ec85bb018e))) (q (q (w 0x18c233848103b6 0x3ec07a81210782 0xe0a017c8c50106 0x10cc22583d7025e) (w 0x48424088608063 0x4640188083005e 0xf24463804d0e26 0x1ac402181870302)) (q (w 0xbec00480ff002a 0x1c1c2ca80130d02 0x1c7c00c86d50056 0x5fc008871d001e) (w 0x1ec37e809b04d2 0xbec00c86d5048e 0x4438e80130d02 0x3c46887ac801f)))) (q (q (q (w 0x6c00480110e3a 0x13dc3794009803e 0x16ac2c88006801f 0x208438340118b4a) (w 0x3e02b800e8027 0x1d9413481ed0e4d 0x91c04982c30d62 0xb42d486c712b6)) (q (w 0x165400486990046 0x17437280190daa 0xe0018016802b 0x6e37280530ea1) (w 0x25f409d82c312d5 0xc008c8d10022 0x2434c801b0e3e 0x17437280190daa))) (q (q (w 0x5602d80150dfa 0x4600480110d31 0x16a413482a912b5 0xb0c01186b10eca) (w 0x24c00880030dfa 0xa7c36a86c7048e 0x2434c86e50032 0x1ac2001c0150b2a)) (q (w 0x1a640238011857a 0x9200fc5950012 0x128c02087070252 0x79c4b4896b0326) (w 0xdc2a882bd0d62 0x1b5400f816101aa 0x1b1c37e829504a6 0xc17d8001000a)))))) (q (q (q (q (q (w 0x16542ce80090d32 0x6a001c5ad002a 0x5638f86e50092 0x2434c87c30021) (w 0xc00a80010d8e 0x4600480268007 0x2434c819b01a5 0x1c7414f80158e7e)) (q (w 0xb04372401b8006 0x2434c801b004b 0x1c7404f80030e3a 0xe00486990006) (w 0x5200dc0091101 0x4400186810546 0x5fc3b2813c8023 0x27421e88250586))) (q (q (w 0x13dc00786f30dfa 0x2344004869909e2 0x1c74001868100ca 0x3e00086e50022) (w 0x1c4c0d78185068d 0xd5401f807f03b6 0xc34086e5054a 0x5fc00087650d62)) (q (w 0x83c0f48070802b 0x201c389896912c2 0xc6c00e80150de6 0x1cc43b083d302fe) (w 0x2434c809d087a 0x6436a82a50b2a 0x1b94032800f11a2 0x4438e80030d02)))) (q (q (q (w 0x3e00087650d62 0x1654011800d0b51 0x19402787070042 0x3637280190daa) (w 0x3437e82c3001d 0x1a0400486990002 0xb5c008871d0006 0x1c4a001c0030d02)) (q (w 0xc6c0dd81ff0096 0x1c1c16187610d62 0x1bf4468804f013a 0x2434c800d00ca) (w 0x1b9400586d50006 0x6c38e400b8002 0x4a005c2d70016 0x44c03e80b5023a))) (q (q (w 0x1a0400181b5007a 0x7c37e400d8016 0x3e0058681000a 0x26ba008c25300e9) (w 0x44100895b13fe 0x5840e487c30f7e 0x1437e82fb0006 0x1b1c005868104a6)) (q (w 0x202007c00f0002 0xf7444781a30342 0x9c409680d504e2 0x1bf4129800f006e) (w 0x1a0400080050d8e 0xa2000c5950016 0x1a6404a88d10b2a 0x1b9402286fd0012))))) (q (q (q (q (w 0x1600586810002 0x1df418f800d0de5 0x6ec0b78713059a 0xb0c1eb86b10eca) (w 0x234436382470202 0x1bf40048699012a 0x1b9404886d5008a 0x2c34080030002)) (q (w 0x7ec379400d8262 0x146c4b5806d029a 0x2cc38980070b56 0x28c35887650376) (w 0x1cc406882c302fe 0x1a6404a86c7001a 0x24436a80450dfa 0x19c00586810006))) (q (q (w 0x1b9446880050e0e 0x1a006c0090002 0x3412985a70402 0x1438381c500ce) (w 0x1654001800911a2 0x1b92002c0010dca 0x16a2003c0010246 0x5c37e802312b6)) (q (w 0x5fc05984290b2a 0xb0c35887650e62 0x1a0436a80050126 0x437280910016) (w 0x1a6400386c70006 0x48c36340018012 0x1a64000871d058e 0x2434c80250012)))) (w 0x10e3a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1662327 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1103,Z2222,Z3388⟩,⟨(R u1 Z389 1),Z1384,Z2421,(R (R Z3956 u56 56) u120 120)⟩,⟨(R u30 Z668 30),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u84 Z2689 84),Z4140⟩,⟨Z869,(R u101 Z1901 101),(R u121 Z3040 121),Z869⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1163 71),(R u101 Z2304 101),Z3545⟩,⟨Z461,Z1432,Z2488,Z4000⟩,⟨(R u71 Z739 71),Z1727,Z2770,Z4167⟩,⟨(R u84 Z904 84),Z2022,Z3198,(R u84 Z904 84)⟩⟩,⟨⟨Z247,Z1222,Z2353,Z3663⟩,⟨Z529,(R u30 Z1516 30),(R (R Z2563 u58 58) u178 178),Z4027⟩,⟨Z776,(R Z1763 u97 97),Z2806,Z776⟩,⟨(R u84 Z952 84),(R u121 Z2102 121),Z3247,(R u84 Z952 84)⟩⟩,⟨⟨(R u7 Z335 7),(R u121 (R u93 Z1280 93) 121),Z2378,Z3820⟩,⟨(R Z593 u74 74),(R u93 Z1582 93),(R (R Z2618 u59 59) u179 179),Z4073⟩,⟨Z803,(R (R Z1842 u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z803⟩,⟨(R u84 Z1021 84),(R (R Z2168 u74 74) u122 122),Z3319,(R u84 Z1021 84)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1112,Z2254,Z3424⟩,⟨(R u65 Z431 65),Z1389,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3963⟩,⟨Z687,Z1642,(R u37 Z2712 37),Z4145⟩,⟨Z883,(R u37 Z1908 37),(R u57 Z3106 57),Z883⟩⟩,⟨⟨Z141,(R u71 Z1172 71),(R u101 Z2313 101),Z3599⟩,⟨Z503,(R u93 Z1487 93),(R u57 Z2499 57),Z4009⟩,⟨(R u71 Z746 71),(R Z1735 u33 33),Z2784,(R u71 Z746 71)⟩,⟨Z908,Z2052,(R (R Z3209 u94 94) u122 122),Z908⟩⟩,⟨⟨Z288,(R u57 Z1244 57),Z2362,Z3670⟩,⟨(R Z541 u67 67),(R u30 Z1520 30),Z2579,Z4032⟩,⟨Z785,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2829 u39 39) u56 56),Z785⟩,⟨(R u84 Z998 84),Z2117,Z3261,(R u84 Z998 84)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3825⟩,⟨Z597,Z1588,Z2643,Z4078⟩,⟨Z811,Z1854,(R u121 Z2938 121),Z811⟩,⟨(R u93 Z1051 93),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3324,(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨Z35,(R Z1126 u94 94),Z2264,Z3449⟩,⟨Z450,Z1393,Z2462,Z3972⟩,⟨(R (R Z703 u74 74) u94 94),(R Z1654 u94 94),(R u101 Z2736 101),Z4153⟩,⟨(R u84 Z891 84),(R u101 Z1936 101),(R u121 Z3136 121),(R u84 Z891 84)⟩⟩,⟨⟨Z178,Z1184,Z2325,Z3604⟩,⟨(R Z514 u3 3),(R (R u93 Z1496 93) u94 94),(R u121 Z2523 121),(R (R Z4013 u56 56) u120 120)⟩,⟨Z758,Z1753,Z2797,Z758⟩,⟨Z928,Z2064,Z3226,Z928⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1265 121),Z2370,Z3742⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1559,(R Z2591 u122 122),Z4042⟩,⟨Z794,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2856 u103 103) u120 120),Z794⟩,⟨(R u84 Z1005 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3294,(R u84 Z1005 84)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2392,Z3939⟩,⟨(R u93 Z628 93),(R u93 Z1592 93),Z2647,Z4109⟩,⟨(R u65 Z843 65),Z1866,(R u121 Z2942 121),(R u65 Z843 65)⟩,⟨(R u93 Z1064 93),Z2198,Z3351,(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1139 7),(R Z2274 u124 124),Z3495⟩,⟨Z455,(R u84 Z1425 84),Z2480,(R (R Z3976 u56 56) u120 120)⟩,⟨(R u7 Z713 7),(R Z1658 u94 94),Z2748,(R (R Z4158 u56 56) u120 120)⟩,⟨Z899,(R u101 Z1940 101),(R u121 (R u93 Z3149 93) 121),Z899⟩⟩,⟨⟨(R u84 Z184 84),Z1210,Z2340,Z3645⟩,⟨Z522,(R u30 Z1512 30),(R Z2537 u97 97),Z4019⟩,⟨Z771,Z1758,(R Z2801 u120 120),Z771⟩,⟨(R (R Z942 u3 3) u20 20),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z942 u3 3) u20 20)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u93 Z1274 93) 121),Z2374,Z3754⟩,⟨Z579,Z1571,Z2606,Z4067⟩,⟨Z798,Z1822,(R u57 Z2925 57),Z798⟩,⟨(R u84 Z1011 84),Z2144,(R (R Z3315 u120 120) u124 124),(R u84 Z1011 84)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2411,Z3945⟩,⟨(R u93 Z641 93),Z1604,(R u60 Z2661 60),Z4134⟩,⟨(R u65 Z853 65),(R u37 Z1876 37),(R u121 Z3036 121),(R u65 Z853 65)⟩,⟨(R u30 Z1078 30),Z2218,Z3382,(R u30 Z1078 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1105,Z2250,Z3390⟩,⟨(R u1 Z398 1),Z1386,(R Z2430 u103 103),Z3958⟩,⟨(R Z674 u142 142),Z1638,(R (R Z2694 u120 120) u124 124),Z4141⟩,⟨Z871,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3041 121),Z871⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1167 71),(R u101 Z2307 101),Z3546⟩,⟨Z493,(R u84 Z1434 84),(R u57 Z2490 57),Z4002⟩,⟨(R u71 Z740 71),Z1728,Z2771,(R u71 Z740 71)⟩,⟨(R u84 Z905 84),Z2026,(R Z3205 u122 122),(R u84 Z905 84)⟩⟩,⟨⟨(R Z269 u5 5),(R u84 Z1225 84),Z2358,Z3665⟩,⟨Z535,(R u30 Z1517 30),(R (R Z2565 u58 58) u178 178),Z4028⟩,⟨Z777,Z1765,Z2817,Z777⟩,⟨Z958,(R u121 Z2106 121),Z3258,Z958⟩⟩,⟨⟨(R u7 Z338 7),Z1288,Z2380,Z3821⟩,⟨(R Z594 u74 74),(R u93 Z1583 93),(R (R Z2619 u59 59) u179 179),Z4074⟩,⟨Z804,(R (R Z1843 u44 44) u164 164),(R u121 Z2935 121),Z804⟩,⟨(R u84 Z1022 84),(R (R Z2169 u74 74) u122 122),Z3321,(R u84 Z1022 84)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1121,Z2258,Z3425⟩,⟨(R Z436 u74 74),Z1390,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3965⟩,⟨(R (R Z699 u74 74) u94 94),Z1651,(R u101 Z2729 101),(R (R Z4149 u56 56) u120 120)⟩,⟨Z884,(R u37 Z1910 37),(R u57 Z3116 57),Z884⟩⟩,⟨⟨Z159,(R u71 Z1175 71),(R u101 Z2317 101),Z3601⟩,⟨Z505,(R u93 Z1490 93),(R u57 Z2506 57),Z4010⟩,⟨(R u71 Z748 71),Z1750,Z2786,(R u71 Z748 71)⟩,⟨Z909,Z2055,(R (R Z3210 u94 94) u122 122),Z909⟩⟩,⟨⟨Z290,(R u57 Z1245 57),Z2365,Z3689⟩,⟨(R Z544 u67 67),(R u30 (R Z1525 u29 29) 30),Z2583,Z4033⟩,⟨Z787,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2843,Z787⟩,⟨(R u84 Z999 84),Z2124,Z3262,(R u84 Z999 84)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1336 u94 94) u122 122),Z2385,Z3854⟩,⟨(R Z598 u74 74),Z1589,Z2644,Z4105⟩,⟨(R u1 Z814 1),Z1858,(R u121 Z2939 121),(R u1 Z814 1)⟩,⟨(R u93 Z1054 93),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325,(R u93 Z1054 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1127 u94 94),(R Z2270 u124 124),Z3469⟩,⟨Z452,Z1421,Z2468,Z3973⟩,⟨(R (R Z704 u74 74) u94 94),(R Z1655 u94 94),(R u101 Z2738 101),(R (R Z4154 u56 56) u120 120)⟩,⟨(R u84 Z892 84),(R u101 Z1937 101),(R u121 Z3137 121),(R u84 Z892 84)⟩⟩,⟨⟨(R u84 Z179 84),Z1196,Z2329,Z3613⟩,⟨(R Z515 u3 3),(R (R u93 Z1497 93) u94 94),(R u121 Z2525 121),Z4015⟩,⟨Z764,Z1754,Z2798,Z764⟩,⟨Z932,(R u57 Z2067 57),Z3227,Z932⟩⟩,⟨⟨(R u7 Z304 7),(R u121 (R u93 Z1268 93) 121),Z2371,Z3745⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1560,(R Z2592 u122 122),Z4044⟩,⟨Z795,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2857 u103 103) u120 120),Z795⟩,⟨(R u84 Z1008 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3300,(R u84 Z1008 84)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z2404 u39 39),Z3941⟩,⟨(R u93 Z631 93),(R u93 Z1594 93),(R u60 Z2649 60),(R (R Z4110 u56 56) u120 120)⟩,⟨(R u65 Z845 65),Z1868,(R u121 Z2943 121),(R u65 Z845 65)⟩,⟨(R u93 Z1067 93),Z2201,Z3352,(R u93 Z1067 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1148 7),(R Z2275 u124 124),Z3496⟩,⟨Z456,Z1426,Z2483,Z3978⟩,⟨(R u7 Z714 7),Z1712,Z2753,Z4160⟩,⟨(R u84 Z901 84),(R u101 Z1941 101),(R u121 (R u93 Z3150 93) 121),(R u84 Z901 84)⟩⟩,⟨⟨Z185,(R u84 Z1213 84),Z2341,Z3647⟩,⟨Z523,(R u30 Z1513 30),Z2541,Z4022⟩,⟨Z773,(R Z1759 u97 97),(R Z2802 u120 120),Z773⟩,⟨(R u84 Z945 84),(R u121 Z2093 121),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z945 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1276 121),Z2375,Z3756⟩,⟨Z581,Z1572,Z2613,Z4070⟩,⟨Z799,Z1825,(R u57 Z2926 57),Z799⟩,⟨(R u84 Z1017 84),(R Z2164 u122 122),(R (R Z3316 u120 120) u124 124),(R u84 Z1017 84)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2414,Z3948⟩,⟨(R u93 Z644 93),Z1606,Z2676,Z4135⟩,⟨(R u65 Z856 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3037 121),(R u65 Z856 65)⟩,⟨(R u30 Z1091 30),Z2219,Z3384,(R u30 Z1091 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1106,Z2251,Z3413⟩,⟨(R Z410 u137 137),Z1387,(R Z2432 u103 103),Z3961⟩,⟨Z680,Z1639,Z2700,Z4142⟩,⟨Z873,(R u37 Z1906 37),(R Z3050 u124 124),Z873⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1169 71),(R u101 Z2310 101),Z3551⟩,⟨Z496,(R u84 Z1437 84),(R u57 Z2493 57),Z4005⟩,⟨(R u71 Z742 71),Z1729,Z2772,(R u71 Z742 71)⟩,⟨(R u84 Z906 84),Z2029,(R (R Z3206 u94 94) u122 122),(R u84 Z906 84)⟩⟩,⟨⟨Z284,Z1235,Z2359,Z3666⟩,⟨Z538,(R u30 Z1518 30),(R (R Z2566 u58 58) u178 178),Z4029⟩,⟨Z778,Z1773,Z2821,Z778⟩,⟨(R Z969 u67 67),(R u121 Z2109 121),Z3259,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z339 7),(R u30 Z1293 30),Z2381,Z3823⟩,⟨(R Z595 u74 74),Z1584,Z2641,(R (R Z4075 u56 56) u120 120)⟩,⟨Z808,(R (R Z1844 u44 44) u164 164),(R u121 Z2936 121),Z808⟩,⟨Z1023,Z2170,Z3322,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1123 u94 94),Z2260,Z3427⟩,⟨Z443,Z1391,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3968⟩,⟨(R (R Z701 u74 74) u94 94),Z1652,(R u101 Z2732 101),Z4151⟩,⟨(R Z885 u20 20),(R u37 Z1913 37),(R u57 Z3117 57),(R Z885 u20 20)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1177,(R u101 Z2320 101),Z3602⟩,⟨Z509,(R (R u93 Z1494 93) u94 94),(R u121 Z2516 121),Z4011⟩,⟨(R u71 Z751 71),Z1751,Z2788,(R u71 Z751 71)⟩,⟨Z910,(R (R Z2058 u103 103) u120 120),Z3211,Z910⟩⟩,⟨⟨Z291,(R u57 Z1250 57),Z2367,Z3690⟩,⟨(R Z545 u67 67),Z1553,(R Z2588 u122 122),Z4035⟩,⟨Z788,Z1799,(R (R Z2853 u103 103) u120 120),Z788⟩,⟨(R u84 Z1001 84),Z2126,Z3263,(R u84 Z1001 84)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2388,Z3866⟩,⟨Z599,(R u93 Z1590 93),Z2645,Z4106⟩,⟨(R u1 Z821 1),Z1861,(R u121 Z2940 121),(R u1 Z821 1)⟩,⟨(R u93 Z1058 93),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327,(R u93 Z1058 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1128 u94 94),(R Z2272 u124 124),Z3488⟩,⟨Z453,(R u84 Z1422 84),Z2473,Z3974⟩,⟨(R u7 Z707 7),(R Z1656 u94 94),(R u101 Z2742 101),Z4156⟩,⟨(R u84 Z894 84),(R u101 Z1938 101),(R u121 (R u93 Z3138 93) 121),(R u84 Z894 84)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1205 u20 20) u56 56),Z2330,Z3632⟩,⟨(R Z519 u3 3),(R (R u93 Z1498 93) u94 94),(R u121 Z2529 121),Z4016⟩,⟨Z768,Z1755,Z2799,Z768⟩,⟨Z935,(R u57 Z2070 57),Z3231,Z935⟩⟩,⟨⟨(R u7 Z314 7),(R u121 Z1270 121),Z2372,Z3746⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1562,Z2594,(R (R Z4046 u56 56) u120 120)⟩,⟨Z796,Z1818,(R u57 Z2923 57),Z796⟩,⟨(R u84 Z1009 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3306,(R u84 Z1009 84)⟩⟩,⟨⟨(R u71 Z364 71),Z1341,(R Z2408 u39 39),Z3942⟩,⟨(R u93 Z635 93),(R u93 Z1595 93),Z2650,Z4112⟩,⟨(R u65 Z847 65),Z1869,(R u121 Z2944 121),(R u65 Z847 65)⟩,⟨(R Z1072 u69 69),Z2207,Z3359,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1149 7),Z2276,Z3501⟩,⟨Z459,(R u84 Z1428 84),Z2485,Z3979⟩,⟨(R u7 Z723 7),Z1724,Z2758,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u84 Z902 84),Z1957,Z3158,(R u84 Z902 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1219 84),Z2342,Z3651⟩,⟨Z525,(R u30 Z1514 30),Z2551,Z4025⟩,⟨Z774,(R Z1761 u97 97),(R Z2803 u120 120),Z774⟩,⟨(R u84 Z948 84),(R u121 Z2096 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z948 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1277 121),Z2376,Z3757⟩,⟨Z591,(R u93 Z1580 93),(R (R Z2615 u59 59) u179 179),Z4071⟩,⟨Z800,Z1831,(R u57 Z2927 57),Z800⟩,⟨(R u84 Z1018 84),(R (R Z2166 u74 74) u122 122),Z3317,(R u84 Z1018 84)⟩⟩,⟨⟨Z386,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2418,Z3951⟩,⟨(R Z647 u69 69),(R u30 Z1608 30),(R u84 Z2677 84),(R (R Z4136 u56 56) u120 120)⟩,⟨Z859,(R u101 Z1891 101),(R u121 Z3038 121),Z859⟩,⟨(R u30 Z1094 30),Z2220,Z3385,(R u30 Z1094 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1109,Z2253,Z3417⟩,⟨(R u65 Z424 65),Z1388,Z2435,Z3962⟩,⟨Z682,Z1641,(R u37 Z2703 37),(R (R Z4143 u56 56) u120 120)⟩,⟨Z882,(R u37 Z1907 37),Z3105,Z882⟩⟩,⟨⟨(R Z87 u74 74),(R u71 Z1171 71),(R u101 Z2311 101),Z3598⟩,⟨Z499,(R Z1443 u124 124),(R u57 Z2497 57),Z4008⟩,⟨(R u71 Z745 71),Z1732,(R Z2777 u56 56),(R u71 Z745 71)⟩,⟨Z907,(R (R Z2034 u39 39) u56 56),(R (R Z3207 u94 94) u122 122),Z907⟩⟩,⟨⟨Z287,(R u57 Z1239 57),Z2361,Z3668⟩,⟨(R Z540 u67 67),(R u30 Z1519 30),(R (R Z2567 u58 58) u178 178),(R (R Z4030 u56 56) u120 120)⟩,⟨Z779,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2824,Z779⟩,⟨(R u84 Z997 84),(R Z2112 u97 97),Z3260,(R u84 Z997 84)⟩⟩,⟨⟨(R u7 Z340 7),(R u30 Z1305 30),Z2382,Z3824⟩,⟨(R Z596 u74 74),Z1585,Z2642,Z4077⟩,⟨Z809,Z1852,(R u121 Z2937 121),Z809⟩,⟨Z1030,Z2185,Z3323,Z1030⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1124 u94 94),Z2262,Z3430⟩,⟨Z444,Z1392,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3971⟩,⟨(R Z702 u94 94),(R Z1653 u94 94),(R u101 Z2734 101),Z4152⟩,⟨(R Z887 u20 20),(R u101 Z1933 101),(R u121 Z3132 121),(R Z887 u20 20)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1182,(R u101 Z2322 101),Z3603⟩,⟨Z512,(R (R u93 Z1495 93) u94 94),(R u121 Z2519 121),Z4012⟩,⟨Z754,Z1752,Z2796,Z754⟩,⟨Z917,(R (R Z2061 u103 103) u120 120),Z3225,Z917⟩⟩,⟨⟨Z293,(R u57 Z1251 57),Z2369,Z3696⟩,⟨Z546,Z1558,(R Z2589 u122 122),Z4041⟩,⟨Z790,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2855 u103 103) u120 120),Z790⟩,⟨(R u84 Z1002 84),Z2135,Z3293,(R u84 Z1002 84)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1338 u74 74) u122 122),Z2389,Z3868⟩,⟨(R (R Z623 u5 5) u29 29),(R u93 Z1591 93),Z2646,Z4108⟩,⟨(R Z833 u145 145),Z1865,(R u121 Z2941 121),(R Z833 u145 145)⟩,⟨(R u93 Z1060 93),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328,(R u93 Z1060 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1135 7),(R Z2273 u124 124),Z3491⟩,⟨Z454,Z1423,Z2475,Z3975⟩,⟨(R u7 Z710 7),Z1657,(R u101 Z2745 101),Z4157⟩,⟨Z895,(R u101 Z1939 101),(R u121 (R u93 Z3144 93) 121),Z895⟩⟩,⟨⟨Z182,(R u84 Z1209 84),Z2333,Z3644⟩,⟨Z520,(R u30 Z1511 30),(R u121 Z2532 121),Z4017⟩,⟨Z770,Z1756,(R Z2800 u120 120),Z770⟩,⟨(R (R Z940 u3 3) u20 20),(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1271 121),Z2373,Z3750⟩,⟨Z577,Z1563,Z2600,Z4048⟩,⟨Z797,Z1819,(R u57 Z2924 57),Z797⟩,⟨(R u84 Z1010 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3311 u120 120) u124 124),(R u84 Z1010 84)⟩⟩,⟨⟨(R u71 Z365 71),Z1353,Z2409,Z3943⟩,⟨(R u93 Z637 93),Z1597,(R u60 Z2655 60),Z4132⟩,⟨(R u65 Z849 65),Z1870,(R (R u121 Z2945 121) u122 122),(R u65 Z849 65)⟩,⟨Z1076,Z2217,Z3372,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1158 71),(R u37 Z2278 37),Z3505⟩,⟨Z460,(R u84 Z1431 84),Z2487,Z3999⟩,⟨(R u71 Z733 71),Z1726,Z2760,(R (R Z4164 u56 56) u120 120)⟩,⟨(R u84 Z903 84),Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u84 Z903 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1220 84),Z2345,Z3661⟩,⟨Z526,(R u30 Z1515 30),(R (R Z2562 u58 58) u178 178),Z4026⟩,⟨Z775,(R Z1762 u97 97),(R Z2805 u120 120),Z775⟩,⟨(R u84 Z950 84),(R u121 Z2100 121),Z3246,(R u84 Z950 84)⟩⟩,⟨⟨Z334,(R u121 (R u93 Z1279 93) 121),Z2377,Z3816⟩,⟨Z592,(R u93 Z1581 93),(R (R Z2616 u59 59) u179 179),Z4072⟩,⟨Z801,Z1837,(R u57 Z2928 57),Z801⟩,⟨(R u84 Z1020 84),(R (R Z2167 u74 74) u122 122),Z3318,(R u84 Z1020 84)⟩⟩,⟨⟨Z387,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2420,Z3954⟩,⟨Z652,(R u30 Z1609 30),(R u84 Z2683 84),Z4138⟩,⟨Z864,(R u101 Z1892 101),(R u121 Z3039 121),Z864⟩,⟨(R Z1099 u150 150),Z2221,Z3386,(R Z1099 u150 150)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
