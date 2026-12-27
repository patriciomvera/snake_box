import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2480439 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (lf 11208532131) (lf 1630403) (lf 486445941139456068)) (node (node (lf 112159850864772) (lf 10201096216) (lf 112159850864772) (lf 112159850864772)) (lf 10994736874783114616866) (lf 1925339) (lf 1941613)) (node (node (lf 99516071190661) (lf 125356808634426) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 5503483924) (lf 811059)) (node (node (lf 2214764557) (lf 138552827412566) (lf 2214764557) (lf 2214764557)) (lf 12953493677) (lf 139103322218701) (lf 69826438225983))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (lf 55528894275589) (lf 125907840311429) (lf 61029808136231)) (node (node (lf 927837191354318982) (lf 11543273516) (lf 927837191354318982) (lf 927837191354318982)) (lf 11611234469) (lf 13758931085) (lf 132507057823949)) (node (node (lf 100615582834835) (lf 139650862661696) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 122609976533143) (lf 1859763)) (node (node (lf 6375858207) (lf 139654889193596) (lf 6375858207) (lf 6375858207)) (lf 69823350956063) (lf 123710025195735) (lf 9408965512754617893054))) (node (node (node (lf 7231862348606289805445) (lf 12482723847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 40136939708425) (lf 1908841)) (node (node (lf 14027202705) (lf 109963242962996) (lf 14027202705) (lf 14027202705)) (lf 11879702699) (lf 53331750395921) (lf 13503584176538449985582)) (node (node (lf 17593863946260) (lf 1966275) (lf 17593863946260) (lf 17593863946260)) (lf 34088551858214) (lf 1794139) (lf 8389615723)) (node (lf 35736342749209) (lf 140200686117039) (lf 53332622835744) (lf 3162383))) (node (node (node (lf 10268778629) (lf 15033491552) (lf 10268778629) (lf 10268778629)) (lf 15637733541) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 29138736029715) (lf 13893025846) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849709) (lf 8855446076609906966672) (lf 132507192107185)) (node (node (lf 972861642219094152) (lf 15033172047) (lf 972861642219094152) (lf 972861642219094152)) (lf 1531963) (lf 68725987057755) (lf 16846119099)) (node (lf 123708011454623) (lf 35738289045536) (lf 1859683) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (lf 11476983971) (lf 5167980613) (lf 125909316706469)) (node (node (lf 385031) (lf 13892780056) (lf 385031) (lf 385031)) (lf 1053937981860438178) (lf 6241787981) (lf 68726792429645)) (node (node (lf 98966248267908) (lf 139650460008506) (lf 98966248267908) (lf 98966248267908)) (lf 3691405347) (lf 52232641470535) (lf 2056437)) (node (node (lf 50579682574348) (lf 16107962464) (lf 50579682574348) (lf 50579682574348)) (lf 105565599989932) (lf 53332690034775) (lf 69826371108926))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 12148056227) (lf 1026932878448541828) (lf 495453140528185382)) (node (node (lf 2214731785) (lf 117659287601196) (lf 2214731785) (lf 2214731785)) (lf 15906218149) (lf 8707854109071898083468) (lf 132507057627309)) (node (node (lf 118209782161559) (lf 1695811) (lf 118209782161559) (lf 118209782161559)) (lf 3557179428) (lf 9076798002144061571222) (lf 16980549813)) (node (lf 14966595743) (lf 69823216705583) (lf 123710025162911) (lf 3219847))) (node (node (node (lf 319495) (lf 1597447) (lf 319495) (lf 319495)) (lf 10847144907794593103878) (lf 468414498119122952) (lf 7047258185)) (node (node (lf 1812111379) (lf 123157382692916) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 12396644407632502259728) (lf 140203907735783)) (node (node (lf 88520954929301) (lf 17047249022) (lf 88520954929301) (lf 88520954929301)) (lf 279253416822489110) (lf 6107586587) (lf 8523833435)) (node (lf 4362346521) (lf 140200551866551) (lf 123710025212065) (lf 3293455))) (node (node (node (lf 110511187435657) (lf 15436144742) (lf 110511187435657) (lf 110511187435657)) (lf 11879620745) (lf 745551) (lf 7315742763)) (node (node (lf 3556941843) (lf 126456051843126) (lf 3556941843) (lf 3556941843)) (lf 12953460909) (lf 679955) (lf 132507057856721)) (node (node (lf 3959676955) (lf 15435874383) (lf 3959676955) (lf 3959676955)) (lf 549473243359428634) (lf 8389369947) (lf 8389607516)) (node (lf 123708011454609) (lf 35738289045536) (lf 7181492323) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (lf 8338730055520019054755) (lf 55530236715013) (lf 9003074085041039229092)) (node (node (lf 1187975) (lf 126454038577176) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 7315497029) (lf 13429720636300764741676)) (node (node (lf 30238650343447) (lf 12885549120) (lf 30238650343447) (lf 30238650343447)) (lf 12282405043) (lf 51682885648454) (lf 2056439)) (node (node (lf 2214846487) (lf 16107995236) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 53332690001951) (lf 140204310388959))) (node (node (node (lf 11074084997) (lf 10200743943) (lf 11074084997) (lf 11074084997)) (lf 11611185285) (lf 98531217785703672605851654) (lf 131407143297191)) (node (node (lf 5436088337) (lf 16107536428) (lf 5436088337) (lf 5436088337)) (lf 3288719403) (lf 778319) (lf 9298240007368015970476)) (node (node (lf 118209782210711) (lf 14362894422) (lf 118209782210711) (lf 118209782210711)) (lf 3557064724) (lf 123709622509769) (lf 17114783959)) (node (lf 12819095703) (lf 96114251522628260181950494) (lf 140202699579551) (lf 3293443))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (lf 12282355879) (lf 114912455614601) (lf 132506789404873)) (node (node (lf 5570256915) (lf 138550545711156) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 123709085556881) (lf 140203773485231)) (node (node (lf 119307817394327) (lf 123158724870216) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 16846135515) (lf 17114833147)) (node (lf 6510092321) (lf 140200551833759) (lf 123709890961617) (lf 3277079))) (node (node (node (lf 3020038157) (lf 16912539772) (lf 3020038157) (lf 3020038157)) (lf 127554490237064) (lf 12175328519692063703106) (lf 4501501009324950700074)) (node (node (lf 29138736029701) (lf 105565599039546) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833297) (lf 14430134419) (lf 8892402629997261095088)) (node (node (lf 102815008776339) (lf 16912449615) (lf 102815008776339) (lf 102815008776339)) (lf 12550758555) (lf 68725987057741) (lf 16980599005)) (node (lf 1008911880453030032) (lf 12953460897) (lf 15772459235) (lf 3211583)))) (node (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (lf 55528894275619) (lf 97926681079912863791333380) (lf 9003074085041038983332)) (node (node (lf 1433735) (lf 98967589650476) (lf 1433735) (lf 1433735)) (lf 26941055082509) (lf 14832771277) (lf 132507057873069)) (node (node (lf 84022336846697872777953286) (lf 125357211287616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550856883) (lf 122610110881943) (lf 2056419)) (node (node (lf 4228112411) (lf 138553901154406) (lf 4228112411) (lf 4228112411)) (lf 35738356211759) (lf 69825364418591) (lf 1148555360443678910))) (node (node (node (lf 13221601413) (lf 12080021511) (lf 13221601413) (lf 13221601413)) (lf 15369281669) (lf 8486430125394151096454) (lf 8781695141208057757862)) (node (node (lf 11879456905) (lf 102266661453876) (lf 11879456905) (lf 11879456905)) (lf 7449468971) (lf 1827023) (lf 61030076833839)) (node (node (lf 1253401) (lf 15302418532) (lf 1253401) (lf 1253401)) (lf 1098977826827436180) (lf 123159866687688) (lf 16577650871)) (node (lf 1318945) (lf 140200686117051) (lf 1843297) (lf 3211529))) (node (node (node (lf 40133852274697) (lf 1695879) (lf 40133852274697) (lf 40133852274697)) (lf 127005875364007) (lf 128107668971721) (lf 16175145189)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 132505178546321) (lf 9372026984762365821102)) (node (node (lf 119307280490633) (lf 138551887888456) (lf 119307280490633) (lf 119307280490633)) (lf 1107989974220161174) (lf 14967070875) (lf 17114816747)) (node (lf 53330676293649) (lf 9371810785588751483038) (lf 1013431976714764448) (lf 3178785))) (node (node (node (lf 95117487743109) (lf 98966247473176) (lf 95117487743109) (lf 95117487743109)) (lf 32438747504683) (lf 1794255) (lf 16846282987)) (node (node (lf 172037) (lf 12482895930) (lf 172037) (lf 172037)) (lf 132504104607889) (lf 5570600981) (lf 1007715)) (node (node (lf 119857371898002) (lf 123159664394326) (lf 119857371898002) (lf 119857371898002)) (lf 16980123835) (lf 761933) (lf 1139548161054703836)) (node (lf 2886000675) (lf 581699) (lf 15772442787) (lf 3227973))))) (node (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (lf 11476967587) (lf 1728707) (lf 486445941139456036)) (node (node (lf 112161729912964) (lf 13087473688) (lf 112161729912964) (lf 112161729912964)) (lf 102815948431523) (lf 1053962173398220994) (lf 68726792478821)) (node (node (lf 83572884127876) (lf 126456320278586) (lf 83572884127876) (lf 83572884127876)) (lf 3557187619) (lf 50583038361620) (lf 679987)) (node (node (lf 6241394709) (lf 139652339056726) (lf 6241394709) (lf 6241394709)) (lf 16980123829) (lf 123160135155916) (lf 69827176546398))) (node (node (node (lf 4630585349) (lf 3260783) (lf 4630585349) (lf 4630585349)) (lf 10773132750418740527108) (lf 1026932878649893058) (lf 495453140528414790)) (node (node (lf 1187857) (lf 13087637548) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 15906611405) (lf 132507057823917)) (node (node (lf 118207768879251) (lf 13422362691) (lf 118207768879251) (lf 118207768879251)) (lf 6863008549520194945170) (lf 135804116066455) (lf 1728691)) (node (lf 10805829787) (lf 34638576148527) (lf 140202833862875) (lf 3162371))) (node (node (node (lf 1105927) (lf 12483354682) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 44535120437257) (lf 7047274597)) (node (node (lf 7674638256168252833928) (lf 12080242740) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 53331750363153) (lf 132507192090855)) (node (node (lf 13745371906056) (lf 16912449603) (lf 13745371906056) (lf 13745371906056)) (lf 34088551858198) (lf 6376104027) (lf 8389615707)) (node (lf 53328528793625) (lf 140200686117023) (lf 53332488618016) (lf 3211535))) (node (node (node (lf 110511187370117) (lf 15301640199) (lf 110511187370117) (lf 110511187370117)) (lf 11879637129) (lf 8560262142083443769480) (lf 7449976939)) (node (node (lf 1677893651) (lf 117659958689846) (lf 1677893651) (lf 1677893651)) (lf 12953460911) (lf 1728595) (lf 132507192074449)) (node (node (lf 972865490711134344) (lf 15034081376) (lf 972865490711134344) (lf 972865490711134344)) (lf 279255615845777434) (lf 6510321755) (lf 2072701)) (node (lf 106113677861009) (lf 4362584112) (lf 6913040483) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (lf 12013854883) (lf 55530505183301) (lf 130307497435301)) (node (node (lf 647199) (lf 117657945423896) (lf 647199) (lf 647199)) (lf 1053944579064430763) (lf 7315529805) (lf 68726792429613)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 52232641470487) (lf 2007267)) (node (node (lf 50579682525196) (lf 138553498501216) (lf 50579682525196) (lf 50579682525196)) (lf 138551351525548) (lf 69825498701915) (lf 572024230268092478))) (node (node (node (lf 2508919334607006007301) (lf 3252619) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15369281699) (lf 1630279) (lf 495452590436827174)) (node (node (lf 3288473609) (lf 123156845821996) (lf 3288473609) (lf 3288473609)) (lf 15906218125) (lf 1695823) (lf 139104127590605)) (node (node (lf 100615985488019) (lf 1597519) (lf 100615985488019) (lf 100615985488019)) (lf 3557179412) (lf 9076770979996205891734) (lf 16443547829)) (node (lf 10671579287) (lf 69823216705567) (lf 140202833862815) (lf 3227907))) (node (node (node (lf 581639) (lf 1105987) (lf 581639) (lf 581639)) (lf 11745419427) (lf 468418346611163144) (lf 132506789404901)) (node (node (lf 3422724115) (lf 125356405981236) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 123709085556937) (lf 132507192058031)) (node (node (lf 84122774184073) (lf 13422420040) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841255) (lf 4501428942933745877018) (lf 8523833403)) (node (lf 6509830169) (lf 140200551866543) (lf 123710025179345) (lf 3326223))) (node (node (node (lf 13490069641) (lf 1966087) (lf 13490069641) (lf 13490069641)) (lf 96768164659336) (lf 876623) (lf 7449960547)) (node (node (lf 1677893637) (lf 16107618358) (lf 1677893637) (lf 1677893637)) (lf 11879686289) (lf 6107619411) (lf 132507057660081)) (node (node (lf 3959644179) (lf 15436734566) (lf 3959644179) (lf 3959644179)) (lf 549471593488007194) (lf 6510321741) (lf 68727664902236)) (node (lf 864779649745617040) (lf 4362469408) (lf 6913024035) (lf 3178801)))) (node (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 6778626117) (lf 8707908163813707907236)) (node (node (lf 1302673) (lf 16107372568) (lf 1302673) (lf 1302673)) (lf 26941055131685) (lf 7315628109) (lf 13429788191944845393964)) (node (node (lf 47832447000599) (lf 13893107776) (lf 47832447000599) (lf 47832447000599)) (lf 12550840499) (lf 51682885648406) (lf 2023651)) (node (node (lf 4228128799) (lf 138553766936676) (lf 4228128799) (lf 4228128799)) (lf 35738356244527) (lf 69825498701855) (lf 140204310388927))) (node (node (node (lf 13221568645) (lf 10201653272) (lf 13221568645) (lf 13221568645)) (lf 15369347237) (lf 98531217821735768159698950) (lf 135805189808295)) (node (node (lf 5436219409) (lf 138550008840236) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 909391) (lf 9298226494919463764140)) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170917) (lf 123709622509721) (lf 17114783927)) (node (lf 14966579351) (lf 106115691405495) (lf 8265145767599913156766) (lf 3326211))) (node (node (node (lf 1630343) (lf 647175) (lf 1630343) (lf 1630343)) (lf 15503581351) (lf 128107668906183) (lf 16175145191)) (node (node (lf 3025491222364862709779) (lf 139650057355316) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040583343) (lf 132505178579089) (lf 140203773452463)) (node (node (lf 119307280507017) (lf 125357748158536) (lf 119307280507017) (lf 119307280507017)) (lf 135802505322663) (lf 14832853147) (lf 16980599019)) (node (lf 35736342700049) (lf 7084410014100092207262) (lf 123709890961569) (lf 3195163))) (node (node (node (lf 3020005381) (lf 17046683655) (lf 3020005381) (lf 3020005381)) (lf 127555161342088) (lf 1695949) (lf 16040960235)) (node (node (lf 1677893637) (lf 12482797626) (lf 1677893637) (lf 1677893637)) (lf 12953460881) (lf 14698569875) (lf 1085498367919390896)) (node (node (lf 120407194820755) (lf 16913129596) (lf 120407194820755) (lf 120407194820755)) (lf 9224227823600260169882) (lf 6510321741) (lf 16980549869)) (node (lf 1335331) (lf 106115624206496) (lf 15369789603) (lf 3277119)))) (node (node (node (node (lf 873787397950718084) (lf 3195235) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078338053) (lf 125907840344261) (lf 1892455)) (node (node (lf 1433759) (lf 100067101294636) (lf 1433759) (lf 1433759)) (lf 59926672416805) (lf 15906513101) (lf 139104127639781)) (node (node (lf 84023517438318590189256710) (lf 126456722931776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388643) (lf 122609976631495) (lf 2056403)) (node (node (lf 6375596059) (lf 139653412798566) (lf 6375596059) (lf 6375596059)) (lf 35738356211743) (lf 105784551419033653416149022) (lf 1148555360443547838))) (node (node (node (lf 11074183301) (lf 12080701492) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 8486466157489704943750) (lf 9076843046387410583718)) (node (node (lf 14026940553) (lf 105565196386356) (lf 14026940553) (lf 14026940553)) (lf 4228243495) (lf 1958095) (lf 69826438324271)) (node (node (lf 18143619768341) (lf 15435874371) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 123159866687640) (lf 1144050110474928310)) (node (lf 2214846489) (lf 106115691372719) (lf 53332622934096) (lf 3227913))) (node (node (node (lf 9739988966106397196292) (lf 14362001415) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8486322024707295297670) (lf 8560262142083443769540) (lf 15638241481)) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605713) (lf 132506252353681) (lf 9372022478413690945710)) (node (node (lf 720660063086346376) (lf 139651399532616) (lf 720660063086346376) (lf 720660063086346376)) (lf 1107986125593821334) (lf 9224371956933029675162) (lf 17114816731)) (node (lf 87046201075363972919787536) (lf 9371806279240076607646) (lf 1013431976714698912) (lf 3178789))) (node (node (node (lf 112709673787525) (lf 100065759117336) (lf 112709673787525) (lf 112709673787525)) (lf 58827026571307) (lf 1925327) (lf 16040943787)) (node (node (lf 434197) (lf 13893058618) (lf 434197) (lf 434197)) (lf 8855301943827497320592) (lf 6241689621) (lf 1007699)) (node (node (lf 119859250970779) (lf 125358687682646) (lf 119859250970779) (lf 119859250970779)) (lf 12550840493) (lf 1024093) (lf 2089087)) (node (lf 3422871587) (lf 680003) (lf 8634112179769926238370) (lf 3342661))))) (node (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (lf 12013838499) (lf 1859779) (lf 468429893160960036)) (node (node (lf 647185) (lf 109961363914776) (lf 647185) (lf 647185)) (lf 102816082649251) (lf 1679437) (lf 59930565189677)) (node (node (lf 98966248267922) (lf 16107651130) (lf 98966248267922) (lf 98966248267922)) (lf 3557187603) (lf 6174572564) (lf 67076786634802)) (node (node (lf 17593931038732) (lf 125359358771296) (lf 17593931038732) (lf 17593931038732)) (lf 16980123821) (lf 138553297944780) (lf 69827176546366))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 10773348923200854310916) (lf 918844288368394372) (lf 495453140528414758)) (node (node (lf 1140957193) (lf 109962706092076) (lf 1140957193) (lf 1140957193)) (lf 15906250925) (lf 14832738445) (lf 139104396091597)) (node (node (lf 100615985504407) (lf 13423370312) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 9076798002144061571270) (lf 9224480056518695862450)) (node (lf 10805829783) (lf 34638576148511) (lf 123710025195679) (lf 3187075))) (node (node (node (lf 73735) (lf 12885426183) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 57729796874249) (lf 57731273498697)) (node (node (lf 1204243) (lf 13893009460) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 12396576851988690042896) (lf 140203907735787)) (node (node (lf 17593863946248) (lf 16913031292) (lf 17593863946248) (lf 17593863946248)) (lf 30239925518358) (lf 6241869907) (lf 8389615675)) (node (lf 53330676293663) (lf 105015911309487) (lf 123710025212121) (lf 3244303))) (node (node (node (lf 13490004101) (lf 15301927012) (lf 13490004101) (lf 13490004101)) (lf 15637815463) (lf 8560262142083443753096) (lf 7315742819)) (node (node (lf 3556941843) (lf 123157516910646) (lf 3556941843) (lf 3556941843)) (lf 16174686383) (lf 712787) (lf 132507192074417)) (node (node (lf 972865490711117960) (lf 15301640271) (lf 972865490711117960) (lf 972865490711117960)) (lf 549473243359494186) (lf 8389369947) (lf 68727664902236)) (node (lf 123705863905425) (lf 4362584096) (lf 7181475939) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (lf 15235080355) (lf 6778593349) (lf 134705543946405)) (node (node (lf 647215) (lf 123155503644696) (lf 647215) (lf 647215)) (lf 1053944578930204834) (lf 5436448781) (lf 59930162339885)) (node (node (lf 30238247673875) (lf 13087801408) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 47834326425623) (lf 2007251)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (lf 138550948823212) (lf 53332690034719) (lf 140204578824383))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (lf 125906229436579) (lf 56630687899719) (lf 128108608413863)) (node (node (lf 5435957257) (lf 125355869110316) (lf 5435957257) (lf 5435957257)) (lf 8707655931444491223180) (lf 663631) (lf 139104127590573)) (node (node (lf 118208171532435) (lf 1695939) (lf 118208171532435) (lf 118208171532435)) (lf 29140413874196) (lf 9076798002144061472918) (lf 138554908639412)) (node (lf 12819095707) (lf 69823216672815) (lf 140202699612375) (lf 3252619))) (node (node (node (lf 1122439) (lf 1597575) (lf 1122439) (lf 1122439)) (lf 12282290339) (lf 468418346611146760) (lf 128108608659657)) (node (node (lf 5570207763) (lf 126455917625396) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 132505178579145) (lf 140203907735727)) (node (node (lf 119307280507029) (lf 13893173320) (lf 119307280507029) (lf 119307280507029)) (lf 105015642841239) (lf 14967087323) (lf 8255266875)) (node (lf 4362346513) (lf 140200551866527) (lf 123710025179297) (lf 3211543))) (node (node (node (lf 13490135177) (lf 1966215) (lf 13490135177) (lf 13490135177)) (lf 127555161342116) (lf 876611) (lf 8255299691)) (node (node (lf 3556974613) (lf 138550679928886) (lf 3556974613) (lf 3556974613)) (lf 16174686381) (lf 5839151123) (lf 1085498367919587536)) (node (node (lf 6107389979) (lf 1966159) (lf 6107389979) (lf 6107389979)) (lf 12819325099) (lf 8389402717) (lf 8389492828)) (node (lf 1008911880453079192) (lf 12953575601) (lf 106993846205060452603936802) (lf 3244337)))) (node (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (lf 29140078338083) (lf 55530505150469) (lf 9003056068993060733092)) (node (node (lf 1433745) (lf 138548666662936) (lf 1433745) (lf 1433745)) (lf 59926672416811) (lf 3984911095072614285324) (lf 132507057873125)) (node (node (lf 47832446984211) (lf 117660629778496) (lf 47832446984211) (lf 47832446984211)) (lf 12148170915) (lf 47834259308566) (lf 2023635)) (node (node (lf 6375612447) (lf 139653278580836) (lf 6375612447) (lf 6375612447)) (lf 35738356244511) (lf 69825364451415) (lf 140203773386943))) (node (node (node (lf 10000375941) (lf 11543085063) (lf 10000375941) (lf 10000375941)) (lf 12148056197) (lf 127008023060679) (lf 9076870068535266394310)) (node (node (lf 10805715085) (lf 139649520484396) (lf 10805715085) (lf 10805715085)) (lf 4228259887) (lf 1712335) (lf 1957999)) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12148056213) (lf 119311441666201) (lf 16577781975)) (node (lf 14966841503) (lf 106115691405487) (lf 9371954918371161129118) (lf 3350935))) (node (node (node (lf 1122313) (lf 1695751) (lf 1122313) (lf 1122313)) (lf 15503646887) (lf 119311039013061) (lf 15638257865)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 132506252353737) (lf 9372026984762366017742)) (node (node (lf 88520954912905) (lf 126457259802696) (lf 88520954912905) (lf 88520954912905)) (lf 855784546461073558) (lf 14967070931) (lf 16980599003)) (node (lf 53328528744465) (lf 9371810785588751548590) (lf 123709622460577) (lf 3244315))) (node (node (node (lf 5167751181) (lf 17046757502) (lf 5167751181) (lf 5167751181)) (lf 127555161325704) (lf 1794253) (lf 15906726115)) (node (node (lf 3556974613) (lf 13087752250) (lf 3556974613) (lf 3556974613)) (lf 16174817457) (lf 981902380672499858) (lf 1085498367650955440)) (node (node (lf 120409073901723) (lf 17046683727) (lf 120409073901723) (lf 120409073901723)) (lf 12953542837) (lf 8389402717) (lf 16980549853)) (node (lf 2617548835) (lf 1597507) (lf 15772475619) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (lf 55528894341157) (lf 112713432342661) (lf 57731273482279)) (node (node (lf 1695903) (lf 102266124582956) (lf 1695903) (lf 1695903)) (lf 59926672416781) (lf 14832738501) (lf 139104127639725)) (node (node (lf 84023517546408279781031942) (lf 16107700288) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282388627) (lf 122609976631447) (lf 2056371)) (node (node (lf 4228112407) (lf 16913399932) (lf 4228112407) (lf 4228112407)) (lf 69823350956087) (lf 105785658228184424664121374) (lf 1148555359906676926))) (node (node (node (lf 13221666949) (lf 12214255623) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 1646665) (lf 9076870068535266164902)) (node (node (lf 11879587985) (lf 12080144436) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 1712209) (lf 69826438291503)) (node (node (lf 18143619751945) (lf 15436636262) (lf 18143619751945) (lf 18143619751945)) (lf 30239992635415) (lf 119311374549144) (lf 2056315)) (node (lf 4362346527) (lf 106115691372703) (lf 436900847076114464) (lf 3326217))) (node (node (node (lf 9740205138888510980100) (lf 14362402902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879637157) (lf 7969930299079227113608) (lf 16175145161)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 1369121227842879504) (lf 8265082710607389065360) (lf 132507192107241)) (node (node (lf 7969714099905612644488) (lf 14362001487) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1107989974220062870) (lf 1810525) (lf 17114816699)) (node (lf 106113677910169) (lf 1581121) (lf 1013431976446263456) (lf 3211559))) (node (node (node (lf 112711552868493) (lf 102264782405656) (lf 112711552868493) (lf 112711552868493)) (lf 32438613270563) (lf 1794243) (lf 16846250155)) (node (node (lf 3556941829) (lf 117660227125306) (lf 3556941829) (lf 3556941829)) (lf 1466419) (lf 6174687300) (lf 1007667)) (node (node (lf 2214813717) (lf 126458199326806) (lf 2214813717) (lf 2214813717)) (lf 16980074677) (lf 8389369933) (lf 69827243663455)) (node (lf 6644097059) (lf 811075) (lf 1876069) (lf 3211591))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235063971) (lf 1613893) (lf 486445941139210276)) (node (node (lf 253959) (lf 10201194520) (lf 253959) (lf 253959)) (lf 837765199746654370) (lf 5436448837) (lf 68726792478765)) (node (node (lf 98966046916740) (lf 138550948364346) (lf 98966046916740) (lf 98966046916740)) (lf 3959873587) (lf 1761367) (lf 2023669)) (node (node (lf 50579682574356) (lf 126458870415456) (lf 50579682574356) (lf 50579682574356)) (lf 16980025517) (lf 1826911) (lf 69827176415294))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 11611185315) (lf 1026930679425286276) (lf 468430992672604198)) (node (node (lf 3288473613) (lf 13892943916) (lf 3288473613) (lf 3288473613)) (lf 11611185293) (lf 15906480269) (lf 139104396091565)) (node (node (lf 118208171548823) (lf 647235) (lf 118208171548823) (lf 118208171548823)) (lf 29140480991253) (lf 8191327264458147414166) (lf 16980549861)) (node (lf 12819112095) (lf 69823216705591) (lf 140202833862871) (lf 3195139))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (lf 10846928735012479320070) (lf 468418346611163204) (lf 7047274569)) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 12396644407632502292496) (lf 132507192090799)) (node (node (lf 17593863929864) (lf 17046683715) (lf 17593863929864) (lf 17593863929864)) (lf 34088551759894) (lf 8255152219) (lf 8523833451)) (node (lf 2214797329) (lf 105015911309471) (lf 123710025212113) (lf 3260687))) (node (node (node (lf 10268844169) (lf 15435874311) (lf 10268844169) (lf 10268844169)) (lf 15637733513) (lf 647245) (lf 8255283307)) (node (node (lf 172051) (lf 125356540198966) (lf 172051) (lf 172051)) (lf 132504104607919) (lf 745555) (lf 132507191877809)) (node (node (lf 1269787) (lf 15302516836) (lf 1269787) (lf 1269787)) (lf 549473243359494170) (lf 761947) (lf 8389607532)) (node (lf 123708011454617) (lf 35738289045536) (lf 6778806307) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (lf 12013887651) (lf 4899512325) (lf 9003074085041039229124)) (node (node (lf 9961593105864873607174) (lf 125354526933016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 6241755205) (lf 68726792233005)) (node (node (lf 47830433718291) (lf 109964048269376) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 52232641372183) (lf 2007219)) (node (node (lf 2214846491) (lf 126459138850916) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 69825498701911) (lf 140204578693311))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (lf 12148121765) (lf 98530627489893313900199942) (lf 135805726941383)) (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 647239) (lf 139104127393965)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 29140413874196) (lf 9076798001593970114710) (lf 17114783975)) (node (lf 14966579355) (lf 96111964126363120197550110) (lf 122610245099679) (lf 3285391))) (node (node (node (lf 1237127) (lf 13422362631) (lf 1237127) (lf 1237127)) (lf 15503515811) (lf 114912455614661) (lf 15638257893)) (node (node (lf 1812127763) (lf 16107601972) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 132506252353741) (lf 140203773485287)) (node (node (lf 88520954929289) (lf 117661166649416) (lf 88520954929289) (lf 88520954929289)) (lf 100617327796375) (lf 14832853203) (lf 8255135803)) (node (lf 6509830161) (lf 140200551833775) (lf 123710025113761) (lf 3227927))) (node (node (node (lf 7379382255801213173892) (lf 16912449543) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1044931881714614408) (lf 876635) (lf 7449960491)) (node (node (lf 204821) (lf 139650191573046) (lf 204821) (lf 204821)) (lf 132504104607917) (lf 14698602707) (lf 1085498367919587504)) (node (node (lf 10404369013426501148690) (lf 1966287) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819325083) (lf 794717) (lf 16980599021)) (node (lf 1008911880453079184) (lf 12953575585) (lf 15504023779) (lf 3309873)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 55528357404707) (lf 6778560517) (lf 9003074083391570215076)) (node (node (lf 1302663) (lf 139648178307096) (lf 1302663) (lf 1302663)) (lf 59926403964965) (lf 14027432133) (lf 139104396091627)) (node (node (lf 47832447049751) (lf 123158187999296) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 51682885550102) (lf 2023603)) (node (node (lf 2080595991) (lf 16108011622) (lf 2080595991) (lf 2080595991)) (lf 69823350956091) (lf 52232909938719) (lf 1148555360443678942))) (node (node (node (lf 11074117765) (lf 11543830572) (lf 11074117765) (lf 11074117765)) (lf 15369412773) (lf 7896134315035445444742) (lf 9076870068535266394278)) (node (node (lf 10805715081) (lf 100067638165556) (lf 10805715081) (lf 10805715081)) (lf 7449485359) (lf 1695943) (lf 69826438324327)) (node (node (lf 7896026205551422750854) (lf 15301640259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16443154597) (lf 123709622395033) (lf 16577781943)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 9371950412022486253726) (lf 3178761))) (node (node (node (lf 40133852209157) (lf 1105999) (lf 40133852209157) (lf 40133852209157)) (lf 127005875298467) (lf 114912455598217) (lf 132506789388489)) (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 123709085524113) (lf 8855513644349823500462)) (node (node (lf 119307817394325) (lf 16107765832) (lf 119307817394325) (lf 119307817394325)) (lf 1107989974220161190) (lf 16846151899) (lf 16980598971)) (node (lf 53330676293657) (lf 9371810785588751548574) (lf 1013431976714764496) (lf 3277083))) (node (node (node (lf 9887797121270329483268) (lf 94568200896536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1400875) (lf 1925325) (lf 16846266603)) (node (node (lf 3556941829) (lf 109963645616186) (lf 3556941829) (lf 3556941829)) (lf 16174686353) (lf 6241804357) (lf 1085497268139327664)) (node (node (lf 102265185853586) (lf 17047347326) (lf 102265185853586) (lf 102265185853586)) (lf 12953542829) (lf 8389369933) (lf 16980484317)) (node (lf 2885984291) (lf 565315) (lf 15504007331) (lf 3178821)))) (node (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (lf 55528357404677) (lf 125907571875973) (lf 61029808365607)) (node (node (lf 1695919) (lf 105564659515436) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 15906480325) (lf 139104396091621)) (node (node (lf 87421443301523) (lf 138551351017536) (lf 87421443301523) (lf 87421443301523)) (lf 12550824099) (lf 135804653068487) (lf 1859795)) (node (node (lf 6375596055) (lf 17047617662) (lf 6375596055) (lf 6375596055)) (lf 69823350956079) (lf 105785658223678075989245982) (lf 1148553160883421374))) (node (node (node (lf 13221798021) (lf 12214919222) (lf 13221798021) (lf 13221798021)) (lf 8412526040113556504708) (lf 44535120453701) (lf 9076870067985174806694)) (node (node (lf 14027071633) (lf 13087703092) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 53331750395977) (lf 13503516619794991923246)) (node (node (lf 144128933447761928) (lf 1966147) (lf 144128933447761928) (lf 144128933447761928)) (lf 34638307581975) (lf 123159866572952) (lf 8523849851)) (node (lf 6509830175) (lf 140200686117047) (lf 53332622934048) (lf 3178765))) (node (node (node (lf 9731907717) (lf 15033171975) (lf 9731907717) (lf 9731907717)) (lf 11208532105) (lf 8560226109437932765320) (lf 1080992019110461640)) (node (node (lf 1677893651) (lf 12214460470) (lf 1677893651) (lf 1677893651)) (lf 11879702701) (lf 8855378520966094717072) (lf 132507192107217)) (node (node (lf 972865490711134356) (lf 14362992726) (lf 972865490711134356) (lf 972865490711134356)) (lf 9076653868811560468630) (lf 6510321755) (lf 16846250171)) (node (lf 123705863954585) (lf 35738356162593) (lf 1013430876934635680) (lf 3227943))) (node (node (node (lf 94567664820356) (lf 105563317338136) (lf 94567664820356) (lf 94567664820356)) (lf 58827831877675) (lf 1925315) (lf 9224444023324234498218)) (node (node (lf 99516071190675) (lf 123157785346106) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 6174687252) (lf 811091)) (node (node (lf 6241394715) (lf 16107880534) (lf 6241394715) (lf 6241394715)) (lf 16980074669) (lf 139103322218715) (lf 69827243663423)) (node (lf 3615787041520735256611) (lf 1614019) (lf 59930162274341) (lf 3227975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x268e4c88643132d 0x26962b185890b7d 0x269e28987030685 0x26a608b85910736) (w 0x6a4d5c1130a29 0x103427e447f88fe 0x26be47b8901135b 0x26c6329825504e5)) (q (w 0x26ce11482350035 0x1b1433f87130f2d 0x23dc1bd88c0936b 0x16ea4dbc30705fe) (w 0x1c1428589b98aea 0xd0c32c89530bc6 0xe141bf83d28a17 0x1a2420a86009377))) (q (q (w 0x1e9c402800708e2 0x19643e189530f52 0x9141218115011e 0x243c1a083431352) (w 0x1d043a188f70772 0x256428586f90e8a 0x136c32089511376 0xbc437986ef097a)) (q (w 0x248c42780930146 0x23744a7838f1296 0x1f0441687ea882b 0x2bc285c08f05ba) (w 0xf8c1f282450fd7 0xbb437749bb8682 0x252c42789ba937b 0x6341e1890f137f)))) (q (q (q (w 0x25344db84150142 0x1e741c7873110a2 0x255439988dd0522 0xd0a20ac7970e5e) (w 0xc1c4dbc9bb022e 0xf2c1e088f7121e 0xe3c4a5884f082a 0x2554398894f0f3a)) (q (w 0x1ccc46e82910e5e 0x1d143b344158f2e 0xf2c4e1c8f71383 0x1d9c37e89b6938b) (w 0x270a4dbc94b109e 0x9ba4e1c90f0772 0xe3c4db49c78176 0x253c4e186810522))) (q (q (w 0x1a0439789550e62 0x1a9c4ac873311ba 0x10563ce8797082a 0x1ece00387b50f65) (w 0xd0c23881151016 0x1bf43a08743091e 0x1d9c3b6821f042e 0x178c32186030c02)) (q (w 0x15d44a849b78d16 0x156c0d680a109b6 0x27143b684830aba 0x1bd434086a10d2a) (w 0xf8c16b86590dde 0x1c54428894d124a 0x105445289b712a6 0x1ccc46e872f12aa))))) (q (q (q (q (w 0x1e741c78731129e 0x213c491894b0f2e 0x136c17b86f49387 0x272616b83e2938b) (w 0x9cc13a820104b5 0x273634087669397 0x26d42ad84d30905 0x59c340855d0de6)) (q (w 0xd9c3b3876904ee 0xbe4183874506ca 0xf041dc80a111ee 0x24944e1890f0786) (w 0xe3c38a8851129a 0x1e5c39988dd0f3a 0x273e24085849387 0x3741c1832b1181))) (q (q (w 0x22140f1806702b6 0xc1c1a1810b0226 0xf041dc80a111ee 0xe3c428894d0786) (w 0x2374398894f0f3a 0x270c4ac87970e66 0x13fc06e833893a3 0xdb41c482870406)) (q (w 0x120c27289b50596 0x1de42ae857f0b02 0x1e7438b894d124a 0x274420a8731129e) (w 0x1e5c38389c312b2 0x1eac4158806936b 0x104c4e9c00708e2 0x90c08a874d043e)))) (q (q (q (w 0xd0c1b386030c02 0x23dc18385e30682 0x15fc2ad816706de 0x1a944a984830a82) (w 0x26d4340869f0d2e 0x24944a58923109e 0x1e741c78715129a 0x1cbc4aa8731129e)) (q (w 0x270c4ac8415114a 0x10563cb873311ba 0x26d6049809507a5 0xe3c4eac1d107c9) (w 0x10544a8890f13af 0x109220ac79d13a2 0x183c3768239092e 0x190c4a9869f0c22))) (q (q (w 0x270c4ac84150c82 0x1c1c389872f12aa 0x120a20ac9250f2e 0x10924e1c57f0b02) (w 0x2746308860f0472 0xf0c16b83e3121d 0x253426e80a10dee 0x9d24ecc38f10a2)) (q (w 0x109401989d905ee 0xe224ecc9250c12 0xcb24edc3bf0792 0x276c46e89dd85fe) (w 0x8cc11b88c101f6 0x1e6c4ec86190426 0x270c36689d10e26 0x1054362869f0ef2)))))) (q (q (q (q (q (w 0xe224e8c925129a 0xbd43cd80a1079a 0x1c4c119823705ee 0x126430786190dee) (w 0x1a7c3bc89d1093a 0x21444a6864312a6 0x105436489550d9a 0x42c1a149d18c82)) (q (w 0x277e17f832a93b3 0x254a4f0c3010651 0x3ec19549e3843a 0x23dc4f3c30113cb) (w 0x27924f5c3c913d3 0x27ac46e89ed85fe 0x1c3d687aa93df 0x23dc1e488dc93e3))) (q (q (w 0x23024f9c30105fe 0x1f0a4fac79b13de 0x1c04787a7105e 0x1cc0b5816913ef) (w 0x17ea4fcc18b030e 0x27544874207840e 0x25344e189510706 0x2ec37b49fb924a)) (q (w 0x27f632c82f704ea 0xe3c4fd49ff846e 0x84c13649fb8d8a 0x178c31286030482) (w 0x1a7c4a989551403 0x1de434086dd0dc2 0x1ad43cd89f513f6 0x27d64e884150d92)))) (q (q (q (w 0x25444fdc39113a9 0xdf44e1890f11ee 0x253449287790706 0x1b8436e8a009407) (w 0x280c340869f12a6 0x27b44604a018d6a 0x1ccc46e8a011407 0x255436289d113ea)) (q (w 0x11c24e8c4150d92 0xf3447b874d0e9e 0x201c04780a30142 0x1eac3d487ad0f86) (w 0x88420980070f4e 0x248c42786030c02 0x27d6428894d1296 0x124c3d2881d0d25))) (q (q (w 0x17fc00384fd0f46 0x199c194821d0442 0x45c122824313ea 0xd0c1a08705022a) (w 0x1d8c491884f09ca 0xbfc32185e3071e 0x253c4ec852e8ccf 0x10e436682ff0cce)) (q (w 0x1c34428894d124a 0x10543648955071e 0x1ca4460872712a6 0x199e4e887070f36) (w 0x230433389eb11b9 0x274438387290f36 0x1a4e0e483e48ccf 0xce24e8c4db0bb5))))) (q (q (q (q (w 0x7444a849d9846e 0x15741f281b913a2 0xf924f5c38f0ed2 0x27d61b3876902fe) (w 0x21441e889eb0141 0xf2447b8745129a 0xf924f5c3bf121e 0xc041954a0183ae)) (q (w 0x281e3458602940b 0x1b3439989eb0f35 0x27ae3338959082a 0x282617b806704e5) (w 0x8ee351823b0c21 0x272a505c4070a01 0xf0c17a80a100ce 0x283614a83e29397))) (q (q (w 0x6344dd83650ece 0x252c427890f07a6 0x1d141b088dd05fe 0x3d41954a0f871e) (w 0xbfc4e588851423 0x283c4a6885111ba 0x1b244aa86cd0f36 0x199c4ac89eb082a)) (q (w 0x285607688849427 0x90450bc2f504d9 0x18444a985e30c4a 0x286610987670d02) (w 0x28250dc6810ed5 0xca250ec1e103d2 0x26fa50cc6b51432 0xca43b38197052e)))) (q (q (q (w 0xe441a1836506ce 0x1c1c3898a19121e 0x1b244aa87451426 0xbfc3338959082a) (w 0x9b24dfc9eb11ba 0x22941208a1385da 0x254c2f1821d0c4a 0x1ad43b386810c22)) (q (w 0x230417f83290426 0x18444f14a1991ba 0x1c1c17686e1114a 0x9b44f1c2130e26) (w 0x286437c86250482 0x84c38987070d6a 0x237446082ff0652 0x287e104825a9433))) (q (q (w 0x10543648a1912a9 0x28664f5866712b2 0x4ec13780671109 0xf9412082f70426) (w 0xd041a183290656 0xf341dc80a1121e 0xbfc428894d071e 0x288450c879a9443)) (q (w 0x105436689bf11ee 0x26fe46089eb11ba 0x36a50cc0671429 0xdc4141801b023e) (w 0x6a1b8c7170e2a 0xdc41b9821102e2 0x28640508a1500c2 0x21444a6892501ba))))))) (q (q (q (q (q (q (w 0x87445287170e26 0x254c13383290656 0x87419443718cb2 0x2866120826a942b) (w 0x254c2f1862506e2 0x237446082ff0cb2 0x84c194437192aa 0x230417f83711443)) (q (w 0x15d42df437191ba 0x2840f089511447 0x1ea43e1808f0146 0x1c1a187a7074a) (w 0x914276850d0a12 0x86431186250e0a 0x252c491884f0bc6 0x1d1417f8851129a))) (q (q (w 0x78c05045098372 0x289632c89528a1b 0x944a783f30a12 0x142617f83290656) (w 0xf940c882971375 0xe443b3834306ca 0x1d141948509121e 0x1e6c398837111ee)) (q (w 0x1b3435a894b109e 0x199c4ac86c912aa 0x27ac46e88c105fe 0xdc620a89bf0dca) (w 0x23c3118117085d 0x254c3e187fd0bc6 0x1c3d386590f52 0xd0406382450486)))) (q (q (q (w 0x252c491884f0686 0x9405080a30a13 0x2534507832b0786 0xe3c46e82ff10a2) (w 0xcac01285088ffb 0x23dc1e680a10146 0xbfc428894d0ffa 0xbfc194838f11ba)) (q (w 0x23044df837111ba 0x25544f586cd0d6a 0x199c4ac84150d92 0xf940c889ba86e3) (w 0x252c42785098686 0x1ed43e547fd871e 0x1f2e40087b5811e 0xf8c2178191015e))) (q (q (w 0xd0c3fe89b707ca 0xe3c4a58923109e 0x1a2c1bd88a48ffb 0xc1c47b88018ece) (w 0x189412287fd0dfa 0x19644a985e30c46 0x1ff635a86c912aa 0x254c37b8237138d)) (q (w 0xbdc3b388010d02 0x23dc12083cd0142 0x1bf438083070c4a 0x1db2400c851129a) (w 0x26ee34089b78aba 0x8dc4a985e3140d 0xb5c13689bf8426 0x252c42783e30a12))))) (q (q (q (q (w 0x1ff440083410482 0x1b244aa838f0d6a 0x26fc45247fd8d9a 0x20064aa826b045e) (w 0x1c8c27882110035 0x229429789bf0e3e 0x22140898381129e 0x1c00e880100ce)) (q (w 0x23c3e187a90f4e 0xd9c13b80cf032e 0x904122824306ca 0xc1c1a183410216) (w 0x23dc05182f90e8a 0x243c1e183b90142 0x213c1c787930ffa 0x10e4366894b1246))) (q (q (w 0x2554428894d124a 0xc1c1a247fd8d92 0x221447b82410226 0x2dc0f183751002) (w 0x289413a49c787e6 0x96c31282290bc6 0x255442888010482 0x18943808344940f)) (q (w 0xbdc05b8a06941f 0x1c06f8142944b 0x37e491884f00ba 0x254426d853d0bb9) (w 0x37c079814103ae 0x1e943d487b70f4e 0xe6c04787c10f86 0x213c09c81130686)))) (q (q (q (w 0x37e051894f1296 0x281e17b8067140d 0x17404781950289 0x1e943d487b70f86) (w 0x1ea600387a30f4e 0x3cc0a180230a01 0x1c0c18585130f52 0x213c122824301be)) (q (w 0x44c051894b1246 0x22140898a0f129e 0x271c4878a25140e 0x255446e894f05ee) (w 0x3ce0e4814081bf 0x1743e0882d0f6d 0x7241f547a9811e 0xb6c3d48144938f))) (q (q (w 0xdec45281c901d6 0x281e0c6894b109e 0x23dc18383910685 0x3ce07989c7140e) (w 0x20040dc80550289 0x3cc48782f507e6 0x44c5078241048a 0x7741f940f392aa)) (q (w 0x15ec27f480185ea 0x374507c4e5140f 0xdec45289bf0672 0x1d9c5068508937f) (w 0x1d14183839106ca 0x200448789bf11ee 0x37c05080f3110a 0x21444a6894b109e)))))) (q (q (q (q (q (w 0x23744a787170e0e 0x1ff43cd873112aa 0x27ac46e86cd0d6a 0x199c4ac84150d92) (w 0xefc4e540df86e2 0x200428683f281e7 0x21444a682f501e6 0xb6c4fb43718c82)) (q (w 0x6441228243004a 0xcac1f183e5018e 0x14241a183410652 0x794050450985fe) (w 0x2840ba83728a1b 0x127c0338a1f0906 0x1854308827504da 0x2494194821313c6))) (q (q (w 0x1c4c3838851129a 0x127c21241758e2e 0xce430a86110202 0x1c5c3898707046e) (w 0xbfc0ba88f68ffb 0x1ff446085090722 0x213c399879311ba 0x1b34492894b1246)) (q (w 0x5d636489550d8a 0x19c194821304e9 0xf4447b80a10602 0xf8c46e82d70792) (w 0x252c491884f0a12 0x14261c78851129a 0x9b23fec74513e9 0x2841a082f70482)))) (q (q (q (w 0x23dc1e483cd11ba 0xe3c428894d0ffa 0x26fe2bd87688ffb 0x230411b87fd0dfa) (w 0x19040ba879b0a12 0x25643668371121e 0x255432189530cce 0x37e06f84150d92)) (q (w 0x18f42fa82d30db1 0xc4412a83570c76 0x6ac06c813282eb 0xc5c18a801a86e3) (w 0x17bc3278636882b 0x199e32c89568a13 0x1ff62b781d10b7d 0x20124e5c39d07c5))) (q (q (w 0x23c23887c3105e 0x27ae1d3878693c7 0x18520bcc1af02f1 0x20943f049f58e42) (w 0x283617a86f48fc3 0x289632d823704e1 0x233a333c66712a5 0x1bba513c8cb0cae)) (q (w 0x79c0b14a2985ea 0x210c00d4a2b8a6e 0x21444d948f591ea 0x190c30249b3924a) (w 0x13542314a2d8bc6 0x28c611788ac945f 0x14123f3c82f0fcd 0xbd44584a338ade))))) (q (q (q (q (w 0xbb448e4a35913e 0xce251aca3505d2 0x8bc1354a37882a 0x3fc0b04a3985d2) (w 0x1f4e41787d29477 0x140251ec4d50ded 0x125c2144a3f89ca 0x8fa520c46308c2)) (q (w 0x290e13a82730402 0x9ca522c2e30141 0xd52523c2e304a2 0x69c0504a498776) (w 0xd52526c2c51497 0xd72527c24d0636 0x29241dd8a518e2e 0x282529c2511493))) (q (q (w 0xbfc1a043b7876e 0x295e51f897894ab 0x29661ff840108c1 0x1ccc3cc4a5b8036) (w 0x9341354a5d877e 0x93418d835a94bf 0x298e516891894c3 0x1da2532c6fb0ed1)) (q (w 0x1a2c3b34a678e8a 0x14aa535c73f14d3 0xdca536c4350e6a 0xe441f04a6f8eba) (w 0x1d44393877894e3 0x14dc29a8a5694e7 0x29d6364879894af 0x1de253bc37f11fd)))) (q (q (q (w 0x1b340504a798ea2 0x29f612a827094f7 0x29fe24f849d0ef1 0x2a0639983d106b1) (w 0x2a0e11782ed04e9 0x2a1617686a70ded 0x1a04543c55d0ef1 0x2a2e34f86109513)) (q (w 0x183a546c6ad0c21 0x8ac1384a8f8bde 0xbb411982749523 0x2a5617282729527) (w 0xd6254bc2510141 0x80413a4a998766 0xf0c050420184e6 0x14dc2ef4a9b8782))) (q (q (w 0x1d542414a9d89aa 0x132c2ef4a9f8ea6 0x9441e283549543 0x2a961e483589547) (w 0xeda553c58f0f0d 0xe9c49043b5876a 0x169c398879a876f 0x7e00f83309553)) (q (w 0x282555c301065d 0xd62556c3cb079a 0x20142384aaf8e66 0x2ace2f986109563) (w 0xd6255ac4350a5d 0xb3c1394ab78e72 0x2aee37e87689573 0xd0a55ec6b70f05)))))))) (q (q (q (q (q (q (q (w 0xb1c1394abf874e 0xb9437a4ac185a2 0x1bf43c34ac38d9a 0x2b1e3a58364958b) (w 0x2b2619587030a01 0x2b2e22480ad088d 0x16d2566c4e50a25 0x1802567c1af0ab2)) (q (w 0x7c2568c6630cd6 0x1d9a0f6c1ed0126 0x195421b41f18e7e 0x20bc3d34ad38876) (w 0x2b5e2f1860295ab 0x13de38284f70c01 0x1e963d2880308e1 0x28256cc4d90141))) (q (q (w 0x117256dc2f905ce 0xd401c815d0a42 0x2b7e32e86f695bb 0x1e6253ac75114e9) (w 0x95431b4ae18e32 0x95431d4ae38d92 0x2b9e17280a095cb 0xf92574c22b0c21)) (q (w 0x4940504aeb8372 0x1684277852495db 0x1b0c2fa863495df 0x2bce34b86ec95e3) (w 0x29ee0f081e914f5 0x14a257ac6c515e5 0x2f40504af7824e 0x8e41384af98352)))) (q (q (q (w 0x1f1c41287f295f7 0x2bf604783b10fe7 0x2bfe0f182f307e5 0x1d9a580c0f50661) (w 0xd12581c6030df2 0x18ea582c0470092 0x17bc39a84350c9a 0x2c26094835a960f)) (q (w 0x1092286c1df0a19 0x184430a849f0066 0x2ba2585c23904e2 0x502574c5ef0c9e) (w 0x107c30a4b0d8216 0x17c44e18778961f 0xa3a4e1c7270e32 0x2022147c2c90412))) (q (q (w 0xd5a3d7c4710f5e 0x14dc5504809849a 0x2c460a7826a9543 0x267a589c2f50ded) (w 0x6e41f54b158d4a 0x2c6607a832c962f 0x242258dc12906b1 0x1d5c3a88b1d93ce)) (q (w 0x140258fc75111a6 0xb5c58b4b2181ea 0x2c961c783569647 0x28fa593c40d0a09) (w 0x1bfc2804b29881a 0x15bc5934b2b8c0a 0x502597c0fb165b 0x4a42954b3183ae))))) (q (q (q (q (w 0x2cd62f186009667 0x274a59bc4e509f9 0x194c4cf4b398d0a 0x201e40384709677) (w 0x13f43d585670f5a 0x1bfc2f285e7000e 0x2cac30280f901ce 0x13a459c84f68f57)) (q (w 0x85c37f870309ce 0x1eac2808505043e 0xce41c380dd116a 0x25d439e871d0e12) (w 0x2a7c242894710e6 0x2c7c3a8894912ee 0x4bc1ad44f7881a 0x13dc10987aa8f5b))) (q (q (w 0x12144a3887312ea 0x1d444a48977153e 0x267a27bc649081a 0x8dc30887ab8cb2) (w 0x184259cc7190e12 0x2ce458f4b3d8c96 0x2a7c27b89950d56 0x13de3a8894912ee)) (q (w 0x2c7a59cc4e509fd 0x19744cf4b1f8706 0x2d060e883ea967f 0x6e40e48aa1112d) (w 0x23bc12a83569687 0x2d0c1f08a71071e 0xb5c36d8b41131a 0x1dc437686f7058e)))) (q (q (q (w 0x1a943a9871d0e22 0x25244bb8a9f099a 0x2c7c49087571212 0x1d4427b895b0cba) (w 0xd0227bc751133e 0x48c06d47718482 0x2a7e1808a1094e3 0x278258fc1c91241)) (q (w 0x178c3114b43843a 0x2d1e54f8908968b 0x23a5a4c4970ded 0xe4434947c38f86) (w 0x2d360e585c29697 0xd0a5a7c42d0c4d 0x1c0c27f4b518226 0x2cd25aac32d16a7))) (q (q (w 0x4344fb4b35881a 0xbfc1944b578222 0x2d6e37d84fe96b3 0x274a5aec56d09fd) (w 0x14025afc5e90bd6 0x1bf43b54b61881a 0x2d96388835696c7 0x26525b3c0f5028d)) (q (w 0x3bc0a34b698cb2 0x2dae02a81b9112e 0xd6412f87070671 0x26c0f54b6d86aa) (w 0x2dc61c883e496df 0x292a5b9c74514d1 0x292e1ad8359059e 0xd125bac06d16d5)))))) (q (q (q (q (q (w 0x1a043b64b7785fe 0x202e405847096f3 0x1da25bdc1df16d5 0x2dfe3a28b7d8aea) (w 0x7b45b5c1dd16d5 0x2d4c19541ed96f6 0x28da5c0c0fb16a7 0x2e044694a378e52)) (q (w 0x252451b8b838ade 0xd544774a3790ea 0x2e1619482fd05fe 0xd544848b7111dd) (w 0x2e14469841506fa 0x252451b821304be 0x10564d0892110ea 0x1d0425f84c313c5))) (q (q (w 0x1da42e182b50e86 0x10542ba83eb07ca 0x24840f6815500c2 0x25d45bd898d16d6) (w 0x6340dc8873128e 0x2dd44ad81a7034a 0xbc0aa806e831b 0x13bc2da4155816e)) (q (w 0x1de20f6c52b0a5a 0x105638887070d4a 0x28de39785f70e49 0x2dae39786c90c69) (w 0x14523ddc82b0f75 0x1b41394b758216 0x2e161c7834096f7 0x1a3fcc82b0ff1)))) (q (q (q (w 0x1e1a5c3c82d0f46 0x16242884b898e7e 0x1c2c5724b8b89d6 0xd441394ae58e0e) (w 0x2e3e0358272971b 0x1b2c31b4b9185ee 0x2e4e383870b04a6 0x2e5639382390c21)) (q (w 0x1b6a5cbc67b0511 0xcaa5ccc5ef0be2 0x3d45a94b9b9576 0x2e7e42180a0973b) (w 0x2daa5d0c2f507e5 0x1cfc3b44ba38bde 0x2e9e24c86f6974b 0x183a57dc06515f5))) (q (q (w 0x1b4c31b4ba98cae 0x1a2c4c846d384a6 0x2eb627285149757 0x184e30c870b0c25) (w 0x1da430cc6fb09f9 0x1bd25d8c407175f 0x235a5d9c4bb096a 0x3ec59c4bb593da)) (q (w 0x1e7c388879c976f 0x1e7e03380c28f3b 0x14525dcc9410905 0x58a5ddc4e5085a) (w 0x2ce448a4bbd8252 0xf3c1e880a0977f 0xd5c12a86d69783 0x1e6c25d871d0cf2))))) (q (q (q (q (w 0x291233cc7330f3a 0x100422d4a4585e6 0x2b6c3794bc387fe 0xca25e2c5c70b56) (w 0xeec0504bc796c6 0x126422d4bc9877a 0x15342924bcb893a 0xec0834bcd8a9e)) (q (w 0x128c3398482979f 0xd5a5e8c6f50dee 0x4840ad4bd384a2 0xd5c0928a9697ab) (w 0x299c4844a9786b2 0x2f6607d84fe97af 0x2e125edc0330c29 0x48c2944b858482))) (q (q (w 0x1bfc27c860497bb 0x2f7e37d876489f3 0x287454d86cd0f39 0x30a5f0c5c903d2) (w 0x1b2437a4be380d6 0xffc2144be58ca2 0x2f0e5e18bd08853 0x23f25e8c6a90de5)) (q (w 0x2f9e47f89090b1e 0x2fa6120821304dd 0x2b863648ae116d5 0x1f1a5f5c33f0a29) (w 0x1fcc04747c7904a 0x2fb653389048fe7 0x14b25f7c10b02bd 0x1772293c5270e2a)))) (q (q (q (w 0x149a296c4b9096a 0x1e625f8c1270b52 0x8cc3094bf38d9e 0x1cd42844bf58d46) (w 0x2fe632c88b097ef 0x2e025fdc4f909f9 0x16544f14bfd8aba 0x196437b4bff8b32)) (q (w 0x300e033815a9803 0x82e106820b0e49 0x83617c84db0de5 0x23c2602c6a30c25) (w 0x1b143cc4c0794ce 0x1c7c38d867e9813 0x303603681649817 0x149a5cfc8fb173d))) (q (q (w 0x744f84c0f8252 0x304e36686f29823 0xd5a60ac121020d 0x19e43cd82510e3a) (w 0x21d4399835e982f 0x1e6a60cc04f00a2 0x1e6a60dc5510a9a 0x4c41ac4c1d8e3a)) (q (w 0x15745a94c1f8e72 0x129401a808296a7 0x3086033879f02ca 0x1afc402882f103d) (w 0x26c1ea480588e2 0x13cc06d43d587ae 0xb84050411f823e 0x1b9c3ce42e185e2))))))) (q (q (q (q (q (q (w 0x135429885d687af 0x2e02612c5a71847 0x20743484c278af6 0x11c62388803105a) (w 0x8943d1882d0fb5 0x4bc1ac4691800e 0x200e39f87648f47 0x18da40ec7010c05)) (q (w 0x17cc1084c298e32 0x293605e8a4c9857 0x1d92616c40d088d 0x161c3d04c2f8ada) (w 0x30ce35a86249863 0x1a61ac05f04d5 0x1fcc1d747a78f4e 0x1ccc3ae87a0875f))) (q (q (w 0x1c56a87cc8fe7 0x1f1e3e3808e95ab 0x30de27281130a25 0x30e639a84350c69) (w 0x189261dcb5b0ed1 0xefc1f94c3d8bc6 0x310626b80a0987f 0x2b3a1b8c04f06e1)) (q (w 0x1340aa4acf8972 0x2e5e1668b9682ab 0x1b6a21cc4010871 0x100421b46db8976) (w 0x10ee200843a886f 0x16da2d9c4b90b65 0x10142fd45b78972 0x81e20282068bf7)))) (q (q (q (w 0x1b5236cc4bb0db1 0xffc21346d58976 0x108e1ff8422884f 0x16d227ac40309e9) (w 0x14412d45b58972 0x1b5e25d86d684b7 0x4ca50fc2c9143d 0x13c09b4133809e)) (q (w 0x4d60278134826f 0x1372270c4b509c1 0x12d426f44dd896a 0x1be026806e89bf) (w 0x2be2212c3ff0849 0xf243f94af98972 0x2e6625d8b988fe7 0x8ea5c9c6531725))) (q (q (w 0x11c08d423b8e56 0x476023811c8237 0x131a264c4ad0991 0x12c21744c7895a) (w 0x10c60258430885f 0x16a219c04b0865 0x11402e405b808a 0x1676258859c80bb)) (q (w 0x167a2cdc4b10b35 0x12cc35f459f8962 0x10661fb84188d7f 0x1b02262c4ad0989) (w 0xff42f646c18966 0x92602482488bdb 0x91a08cc0470231 0x1b451242478092))))) (q (q (q (q (w 0x2a4e32c8a92944b 0x2a8a55fc307157d 0x10045694aa38632 0x310e3218ad695a7) (w 0x2e42369c72f0da5 0x10144e14b918cba 0x1ea602287a89387 0x2d7a520ca591481)) (q (w 0x12cc4024a5987fa 0x2c2e0078b0a900b 0x2d5a016c02d15b9 0x2ecc5e14add808e) (w 0x2d7e25c8bc496af 0x23a003c7b1000d 0x1f0404747b18f8a 0x23e3e4808e8f83))) (q (q (w 0x20422f6c81b0bd9 0x20b43e047c5905a 0x1e9e41787a68f83 0x17b23e4c82f1561) (w 0x20ac3ff45ed905e 0x1f3e41587ce8fff 0x208a3efc82b0fbd 0x205c0034811904a)) (q (w 0x23e40b808e800f 0x1f923dec7f50f79 0x101400d47e58fea 0xffe1ff801a880b) (w 0x6a201c4030035 0x100400d43f587ea 0x11f623e801a8803 0x6a3fac8490035)))) (q (q (q (w 0x24b400d48179256 0x208e492801a9037 0x6a412c8a30035 0x24e400d482b9292) (w 0x20be49e801a905b 0x6a424c9310035 0x243400d48a3917e 0x236e46d801a917f)) (q (w 0x6a441c8830035 0x24d400d490d928a 0x6e4a0801a924b 0x120a00bc0170905) (w 0x64241400f801e 0x120e42684828033 0x10c2217c3f9085d 0xfe4219443187f2))) (q (q (w 0x10be257842e8867 0x10ca218c4af0861 0x216440d4433895e 0x10e625b84389037) (w 0x10ea21bc4b7086d 0x14450f443b896e 0xfd642583f4909b 0x1fd2200c0530801)) (q (w 0x215c40b47f58086 0x120e42c8482902f 0x109242cc4b715a5 0x2144411492b807a) (w 0x209641b88249047 0x20b2415c8751055 0x21a4417482d90ca 0x212642e8848905f)))))) (q (q (q (q (q (w 0x22fa451c83b1145 0x20fc46d48bf908e 0x220e419888291b7 0x2492486c8711219) (w 0x21b400d492590c2 0xb629a802c8037 0x3ca0bac73702e9 0x1a2411240f38782)) (q (w 0x2e1c4f887db100e 0x24c601c8080925b 0x18e631c87130c79 0x201a49ac2ff0685) (w 0x1d9c2b4857d0e82 0x179c38249398eda 0x250602f80c2927b 0x2516181830513e1))) (q (q (w 0x252603484d90185 0xc86190831f08f9 0x287e18c83c914dd 0x149c29487350871) (w 0xfd440b89f694df 0x1b3c2fa867e9563 0x2bc3da881895a7 0x1da40ca85430b36)) (q (w 0x1cfc5c483e507c6 0x258442f89f69787 0x1b3c31a4bc59266 0x127c2124c458e5e) (w 0x10ca623c6150c22 0x27da219c4af0f96 0x161c2df47cb84f2 0x6400b88f49893)))) (q (q (q (w 0x5c00c88249897 0x1c3f48280989b 0x313e0858abe8fd3 0x22fa628c3151219) (w 0x314e00c8017001e 0x6400b800f1145 0x315e27484fe98ab 0x313262cc0171059)) (q (w 0x22c43528c4d801e 0x4340694c5b914e 0x17ac0ff40d389d2 0x164c4f14c5d84fa) (w 0x6d42ad4c5f8b16 0x3c6254c61835a 0x318e2068b2a9897 0x10c2632c5e30c4d))) (q (q (w 0x317a633c7b10ffe 0x2c3a62fc4c3097e 0x1d2c5534c69847a 0x31b62b784fe98d7) (w 0x5c46d4c6f81de 0x31c64708019001e 0x6c4639c0d50269 0x1b5a63ac35706b6)) (q (w 0x231462a4c778ce6 0x1d2c1cb8aa698ab 0x1aac34d8c5498f3 0x13143d2880c98f7) (w 0xe7c1d087b098fb 0x320626786f698ff 0x314a641c4e518dd 0x5ac1b54c539226))))) (q (q (q (q (w 0x32161cb869286d7 0x2ea2643c055028d 0xeac3c34ba98836 0x139c2af84fe9913) (w 0x32362f9890c9917 0x18da647c3970f0d 0x105c3d34c918d6a 0x1d2c2c98c889927)) (q (w 0x12cc2588782992b 0x64c0ca8786992f 0x1d2c0cf8c889933 0x2b5656a811c9913) (w 0x139c2af858b0a95 0x139c2a184fe9937 0x327e409859a993b 0x32861fd83f70a01))) (q (q (w 0x5b42b38c9d0a95 0x123c280454b89ce 0x12c42e04ca389fe 0x24f420c4ca5895a) (w 0x1e943d987f7061a 0x10143924ca79016 0x121c2824ca98806 0x1140a24cab8912)) (q (w 0x73c2e14cad808e 0x32c60ce8140995f 0xd62659c1d707d5 0x13542ed4cb58216) (w 0x233c34f88ca996f 0x640078c589973 0x31664c889670d4a 0x1aac5dcc96f1771)))) (q (q (q (w 0x1abc5dc4cbb8d3e 0x1a9448e46af8d4e 0x32ec62c4cbd98a6 0x1c9c34f877898b3) (w 0x33062c38786997f 0x6400780171219 0xe941a14cc392e6 0x331e3958992998b)) (q (w 0x185a664c6570849 0x17cc2024ccb8be6 0x333e0e987b0999b 0x2ad2668c3070685) (w 0x1640a34ab58e6a 0x334e277872480b3 0x259449b886313c5 0x282e06e8a0a99ab))) (q (q (w 0x13f266bcb051079 0x236a66cc3fb07ee 0x12c42dd4cdb862e 0xefc5574cdd895a) (w 0x21ac49f89e2955f 0x1aee35d878499bf 0x1e12670c4e709f9 0x95c31b4ce3874e)) (q (w 0x339632887370bee 0x339e40385e713e1 0x33a636287590f2d 0x3312675c6ff0c4d) (w 0x1802662c3070222 0xadc4024ced8bca 0x63e0c7836699df 0x1c12678c745137d))))))))) (q (q (q (q (q (q (q (q (w 0x33d61878cf389d2 0x205249ec30d1279 0x20462cd86bf1022 0x63e1ca818f07c9) (w 0x1bb267bc4e90a01 0x15ec5d24cf9889e 0x326e0b68c9a99f7 0x33f627983170e49)) (q (w 0xe8e1d283a30f61 0x29b21d2c66b0e09 0x8ea536c12f09e2 0x1bfc27e423b8be6) (w 0x10244f14cff8c02 0x188a680c5051916 0xe743c34d038d6a 0x1b4636887989a0b))) (q (q (w 0x1d7c1e487331811 0xbc42698bd08ebf 0xc2418587a685e3 0x201c2cb87b08613) (w 0xc6c18e83fe8b2f 0x13ac27689d297a3 0x341e188835a9813 0xd5c1ac825915d9)) (q (w 0x1bf43c24aed9792 0x177c2d58c409a13 0x13542324c418bb2 0x34360d281329a17) (w 0x10be21787ff100d 0x117254cc3191531 0xe741a14d0f880e 0xbdc5734d1185fe)))) (q (q (q (w 0xa26104828895cf 0xa22689c2210659 0xb443cc42898592 0x7141f24d15859e) (w 0x23b268cc39b1a2f 0x2a2a68dc8d50e8a 0x13dc65f4a8b8cb2 0x347e2f7863a9a3b)) (q (w 0x11fa681cd030f2d 0x72c0a04d21846a 0x26be27289ae9a47 0x416082800b0211) (w 0x188a084c58f0b75 0xbfc5084d25885a 0x34a601f84249a4f 0x1bdc37682c70db5))) (q (q (w 0x2d4438185129a57 0x17d43924d2d8226 0x34c637f86229a5f 0x278a699c0550895) (w 0x13942884d358e92 0x34d63a38d349a6f 0x307a694cd290c1d 0x14ac0f68723036a)) (q (w 0x127421441ed8a4e 0x184435584249a73 0xd6269dc5f30c2a 0x1be43b24c1d983a) (w 0x34fe06381189a7b 0x288a6a0c2410c51 0x1541394a238396 0xcc01f82709a87))))) (q (q (q (q (w 0xbc01d82709a8b 0x35262728b5c9a8f 0x201a6a5c2410c55 0x34f43004d4d8d06) (w 0x6940d48c1c9a7b 0x207640e8328983b 0x1e9c4a280e10655 0x18026a7c7c30f62)) (q (w 0x161c6814d518df2 0x16442c489e29a07 0x16460dc815a8b13 0xfaa6a9c1b3026d) (w 0x7644f14d5583b2 0xf8c1f58d190732 0x124c2b088069aaf 0x1da26acc7690ece))) (q (q (w 0x35762b08d5b8e86 0x357e2f785f304b5 0x23d26b0c7030a29 0x10926b1c315062e) (w 0x204c2ce4d65892e 0x15b45328b5c9acf 0x1d04343876694cb 0x35a60fa832896bb)) (q (w 0x1e726b5c2d704e5 0x13f253dc3f314f6 0x1ac22f4bdf97be 0x35be32e8b569adb) (w 0x304a6b8c65d0de9 0x29ee53d8a1d0b9e 0x2a42e04d7387e6 0x6d43cc4d75815a)))) (q (q (q (w 0x1b243978d778f2e 0x35ee2d387969af3 0x2b625d1c64b1745 0x1bd256ccbe51af2) (w 0x17d431b4d7d89aa 0x1c9c3074d7f8d86 0x2ca26c1c5ef1b03 0x192c6c14d8581f6)) (q (w 0x361e10c89f09b07 0x27926c4c0e50655 0x1cbc53a4d8b8e02 0x363e03682749b1b) (w 0x2d826c8c65316d5 0x10345644b6181f6 0xd5a6cac0fb1b27 0x23546cbc2550e6e))) (q (q (w 0x23da6ccc2fd05fe 0xacc3124d9b9b2a 0x25146c44d9d856e 0x7346ce87b113e2) (w 0x27c26cfc3e5037a 0x1f7c3d84da181ca 0x369607d83309b47 0x16fc05981a10f61)) (q (w 0x5926d3c2b50b86 0x235412a8273149a 0x23ec42182ff1b32 0x5940d281609b33) (w 0x36ae09281629b53 0x9d26d6c0ab15f9 0xfac16b89050cba 0x367c1f14daf839a)))))) (q (q (q (q (q (w 0x42c02a813e9b3f 0x36c62b78b80827f 0x1cdc1ad8d471829 0xbfc6cc88d504aa) (w 0x23fc29b832b05fa 0x195407d83251b62 0xd7a60acd9b00da 0xe3c12a8737161a)) (q (w 0xbf417f83e511aa 0x305443e81c90656 0x7946204c1581f6 0x24243998a97012a) (w 0x1b429b8daf18fe 0x23ec421884111f2 0x2ac02e4843871e 0x21f40e4814707d6))) (q (q (w 0x1ee45c0855d1086 0x25146cf88d50f4e 0x88417e82ff060a 0xcc419582130432) (w 0x362c42088f311f2 0x190c07d8d9b087a 0x30544818db111fe 0x2b6c1e08ad89087)) (q (w 0x1d446bc872f14ea 0x30563628a5c94eb 0x3692576c73715d9 0xe1444e8d8b843a) (w 0x3532421c84311e2 0x35363b385690afa 0x1bf41818abb13e2 0xcc419480e501ee)))) (q (q (q (w 0x2aec4a28d4c9b33 0x15a46ad4d4d8dfa 0x1a0c6cdc8071ab7 0x3944f889390d12) (w 0x8641108d4d0656 0x23e442189071b32 0x2eba421c84111e6 0x353620689398af6)) (q (w 0x367e2ba80ed1735 0x86411080e51259 0x4941ae4daf9736 0xbcc1718bc90142) (w 0x339e2f28ce686bb 0x36ce2b1858b0b7d 0x18026dac2ff1429 0x36e62808db78dfe))) (q (q (w 0x1a2c6ddc21d1039 0x1d0434187669b7b 0x37065ad87649b7f 0x3c24183231951) (w 0x4ca191c019002e 0x1cc429785250a66 0x100c20088490b4e 0x370e24180170032)) (q (w 0x334e3ad873119a5 0x1cd432a84350c79 0xd5652883548c7b 0x18ea528c3c90715) (w 0x17bc11c822b0802 0x1eb618e87ac9b8b 0x9c26e3c73f16f9 0x10026e4c26d0172))))) (q (q (q (q (w 0xcc2144dcb8636 0x18b631684389b9b 0x373e0af802f02c5 0x374618d825706b5) (w 0x168c6e9c75b0f35 0x375e0d581349bab 0xd940fb82b113ed 0x9d20fbc1d907be)) (q (w 0xfdc28143df80d6 0x4ac1ac450387f6 0xc1c1d383488257 0x376e33986da9bb3) (w 0x377625d84b90f2d 0xc745e4812b0141 0x164e2c987868257 0x377e1e086cd0f31))) (q (q (w 0x11826f0c4bd0b75 0x105c3d44de3886a 0x379624f84288f53 0x8d44154de788be) (w 0x15bc2df4de98452 0x37b624f86f69bd7 0x1946f7c23904e9 0xe7c35e87849be3)) (q (w 0x37d617e87049be7 0x27c206cc0d91bad 0x9541ad4dd7842a 0x19420f845e9bef) (w 0x33ae67585149bf3 0x9d2404c31b1011 0xbac02f8dfb8462 0x9b401882729bfb)))) (q (q (q (w 0x9441e783569bff 0x13c028835a9c03 0x8a411a84029c07 0x1d741e487989c0b) (w 0x38263ca83f29c0f 0x382e1ad81b106ad 0x3836205841113a5 0xbc01989f50671)) (q (w 0x2d3e2f18b4e93eb 0x130c2e04e0f8c8a 0x130c0ec85c29c23 0x13c4097852e9c27) (w 0x31963228c649c2b 0x385e2fb824f0c6d 0x149270cc0ef1659 0xf141ab4e1b8e46))) (q (q (w 0x9c270ec31904a2 0x28270fcdc900de 0x291a710cbc9183e 0x10da711c09500de) (w 0xc4136443780a6 0x291c12882e31c46 0x1c8c1a7852e9c47 0x347e3278d1e869f)) (q (w 0x2bea712c65b0c1d 0x162c2174afb8cb6 0x114c294442f8b1e 0x8c461a44538a5e) (w 0xecc18c8356986b 0x38a617983de9c4f 0x38ae12a87371a3d 0x38b638987070c21))))))) (q (q (q (q (q (q (w 0x180a698cd310a29 0x20aa717c5e30c8a 0x38c64bb8019002e 0x38ce20882210c09) (w 0x24c033813702c5 0x38de0898d229c6b 0xce20c6c18d03dd 0x38ee0808e39846a)) (q (w 0x38f613a82c304b5 0x38fe3838713188d 0x1812720c0dd02c1 0x390e2f18645081a) (w 0x16da722c0d502c5 0x14dc6854e478a9a 0x25dc0078e309c93 0xb2c169867e9c63))) (q (q (w 0x10e2725c7110e26 0x14c21d443980a6 0x216602988588877 0x358a498c4a11261) (w 0x1443164d638626 0x312e47d8c4a8c5b 0x3112626c8a71899 0x1d645694c458bea)) (q (w 0x393634d8cba95a7 0x360a34ec69d0d5d 0x1ce470a46af8d3e 0x1eb639c87ac9b07) (w 0x10ca62dc69d18b5 0x1a845d444338096 0x2a2e3938a8a9753 0x2cca59ec5ef1679)))) (q (q (q (w 0x1cc46bd4b338e72 0x38063998e009af7 0x37e26f8c65b1be1 0x191459a4df98cb6) (w 0xd3e38b834e966b 0x34a61ac2eb1869 0xc3462e40d38616 0x326e3a78c9a98bb)) (q (w 0x3072570c72f15c1 0x193c6e24c1d87a2 0x63605b818c9b8b 0x292a57dcafb1615) (w 0x25b466f4a4b9c06 0x30261fd8c089617 0x4aa66fc00d1a75 0x12c4217412b8022))) (q (q (w 0x2ac63fa8ab0885f 0x31022a5c74f0a95 0x12c45ff452d8a5a 0x165e258859697ff) (w 0x317a2c4c4b10b11 0xfdc7064c418962 0x34ee6528da698bf 0x329a281c5031a01)) (q (w 0x12ec31c4ca787ee 0x38c0694d01896e 0x38e3998c1c81a7 0x10ba60ec72719bd) (w 0x3bc503442f87f2 0x337e10e88b4940f 0x369e35486991985 0x330a648c2411921))))) (q (q (q (q (w 0xf62706c6a10d2a 0x382c1ab82110596 0x26541ce88e69c2b 0x1f1c3e8811c9c9f) (w 0x2f762788bdc823b 0x1842728c69718e1 0x12746644e538d2a 0x1daa664c6170c22)) (q (w 0x1c643cd4e558d16 0x396611a88da9caf 0x1e0a72dc08f104d 0x336a72ec787057e) (w 0x8741984cdb862a 0xcb610e832c9cbf 0x10346dc4e618602 0x1bca732c6491cc7))) (q (q (w 0x2512733c6950d8a 0x126c3774e698436 0x1c746ef449b8dea 0x39b627184fe9cd7) (w 0x2512737c0f509fd 0xe9c1a04e7181ee 0x39d617f8b509ce7 0x1e9a73bc5950f0d)) (q (w 0xd0273cccd901d2 0x169c21b4e7b8e02 0x39fe07a888e9cfb 0x3a067058e1d0141) (w 0x3402739c3071ce5 0x40440d4d018ca6 0xbd45d94e8381fe 0x12ec3ce4e858cb2)))) (q (q (q (w 0xe3c1f14e878972 0x3a1e4e589771d0e 0x12ec74382d70de9 0x2312744c659096a) (w 0x1a04621821d06fa 0x3a3610e8c429d17 0xe0c462821d0c05 0x12d425d8a0d0c82)) (q (w 0x34044b585e30d02 0xf8c1498c429d1f 0x1e744bb874b06ca 0xcec183839107a6) (w 0x27c04e84b90976 0x317a748c8fb1226 0x180427584ed03ea 0x145463286b71886))) (q (q (w 0x42c4af842d1a62 0xf641ab83550e72 0x12ac04f809d0ef6 0x3a4e32185e310aa) (w 0x31ca74ac7331bb9 0x3a5e138833900da 0x3a5c74cc2131885 0xd544a687390cba)) (q (w 0x25dc1ec8e9306ae 0x3a4447083111d2a 0x1dcc3b78e8d118a 0x25ac340809f013a) (w 0x3772747ce8f1a02 0x3a2c7474ddd8ea2 0x25ac23c847b18b2 0x25da747c96f1a02)))))) (q (q (q (q (q (w 0x3a4e0f8838f0f3a 0x1f2416c82db0f85 0x196411b8a169d2f 0x1fcc74488e09d37) (w 0x1d9c4bb87451896 0x12e423984bb03e2 0x1a04744c47908f6 0x1acc4b98e851226)) (q (w 0x25bc747847b08e6 0x3a0c4444e8f914e 0xf8a741c24d138e 0x3a0c4708e9d8722) (w 0x1c5c19c837d11f6 0x3a0e12e82d70e52 0x23ec74fc39707c5 0x3a0c6ee897706fa))) (q (q (w 0x2222741cbb305ae 0x257a444c101190a 0x222440d8d83169e 0xce43b78e9512ee) (w 0x23ec4708311049a 0x25ac4a68e8b1d22 0x1904329865d04c2 0x90434084b70972)) (q (w 0x12de741872907ba 0x2ecc47082d71395 0x310c4b5865304aa 0x3a2c4b5481b843a) (w 0x1e7474a872f07a6 0x12ec4bb84f71bba 0x27604f809d0972 0x27425b881b1189)))) (q (q (q (w 0x11ec23985fd0d66 0x2761ee88a70d02 0x259c62c8e891c19 0x1a0423c847b013a) (w 0x231204ec96f1d1e 0x3a2c47d83831686 0x259c359865312d6 0x244c17a8e850dea)) (q (w 0x12d423984bb013a 0x276453896f08f6 0x278a04fc68103e1 0x270447d44b785b6) (w 0x3a4c52a481b86f6 0x12ec12084b911c2 0x1cfc74a89769113 0x2224453c7670e7a))) (q (q (w 0x369c340881b118a 0x25bc04e84790d3a 0x229e34088a69113 0x1db42478da1100d) (w 0x1d0c3a089df0c02 0x310c3b382190442 0x2154255881b118a 0x238432185e31252)) (q (w 0x2224680896b114e 0x11e434e8da70d02 0x25bc04e86a312ce 0x12ae2068606813b) (w 0x12ec48982f50de5 0x206e04e896f096a 0x15b442ac40d175d 0x229e0ec87b49113))))) (q (q (q (q (w 0xb5c1f581b90bb5 0x253225cc4b50972 0x196432e89671a9a 0xb6c6aa48fb92de) (w 0xfac16b86f29227 0x2744b784b50976 0x24a64b1881b03a2 0x7da4a6c7331bb9)) (q (w 0x941f183e50192 0x28141cb874b06ce 0x3261808c9513c2 0x27520fbc0b313c5) (w 0x3a1c470495f873a 0x12ec4b786f305ae 0x1bca470c4b5013a 0x27425d896f0972))) (q (q (w 0x2e0446244b9896a 0x312c25c855d06fa 0x23844a689771d3e 0xb5c23c847b08e6) (w 0x27425d896f0de6 0x23ec4b98929096a 0x1ce458d44739036 0x11ee16b8b4088f3)) (q (w 0x25bc25a84bb0dd9 0xd6a04ec473013a 0xc4419c44738242 0x12e611b8a8a896b) (w 0x1ff225dc10b0a2d 0x39c4198481b8b1e 0x23862c78acc918b 0x27da47dc57d0ed9)))) (q (q (q (w 0x10b4288492983ea 0x9040858354929b 0x1ce418c8b1a92c7 0x25ae203845e92cf) (w 0x42c4b7c31906b5 0x25de1cb83e492e7 0x12262df84890b81 0x1c924fbc10b1531)) (q (w 0x30413945578aae 0x2bec70f4b1b8176 0x2d3e32785ef1b8a 0x2b9632a843515c9) (w 0x196032841d1bc5 0x5d2050c09d0141 0x2740794175813a 0xed604e83b481e7))) (q (q (w 0x143250ec09d1439 0x2744e1450d813a 0x2b6e04e8ada9387 0xb82525c09d1495) (w 0x27454b42e1813a 0x2ece04e8be0952f 0x2ab254dc09d1535 0x2745e04aad813a)) (q (w 0x293604e8a4c9783 0x625e4c09d1791 0x27400b4019813a 0x3e04e800e802f) (w 0x2bb2573c09d15cd 0x27453a4aed813a 0x7b604e81ec94eb 0x29ea56cc09d15b1)))))))) (q (q (q (q (q (q (q (w 0x2746b94a7b813a 0x340604e8e2097c3 0xc8a095c09d0255 0x2746e14323813a) (w 0xd7604e835c9aab 0x3a02522c09d1489 0x19f4108409d813a 0x26ae4d5859e8cfb)) (q (w 0x29e26b9c6c90c6d 0xe3c1aa4da18d02 0xad46a74dc38482 0x378e06e81409bbb) (w 0x387e027805106a9 0x16c4710c6cd0141 0x16c65e0879b0f32 0x39c635284cd0dd9))) (q (q (w 0x32f648e86971979 0x2daa740c0191045 0x19443764e838ca2 0x3a1e26a8e858d92) (w 0x35ea552c3191549 0x1aac53c4e898d92 0x64007882e9d17 0x644244e8f802e)) (q (w 0x3a2a748c00f002e 0x1772745c7270b02 0xc746e54e938a62 0x3a5627887249b97) (w 0x347a74fc2510141 0xd7a750c2551b96 0x255a751c3c90632 0x372a752c9910c92)))) (q (q (q (w 0x1c8412a863b1bfe 0x3aa634d86169d4f 0x3aae36785f50c7d 0x18e2614cc291af5) (w 0x18da6bdc6530d92 0x30a231fc63f10b2 0x1e5a42cc6c90ca6 0x19746be4c298ea2)) (q (w 0x3ab62d08e309afb 0x33ba757c0330849 0xec1354cef8cc6 0x1846e78161149a) (w 0x3ace3278afa9d63 0x3a9c6a38a4d02b5 0x18412a835506b6 0x3ade2d987a09d6b))) (q (q (w 0x1e7275cc0690141 0xe3c35a8ebb8b0e 0x3afe04a81ee9d7b 0x2a5a548c24d1521) (w 0x18ea760ce031782 0x1ab430b425784ae 0x10dc2278e849d87 0x3b165d1869f0d5e)) (q (w 0x1bb4763c0c10ddd 0x3b2e57389b09d93 0x1c6c1ac878f0a51 0x3c6aa478f8e3a) (w 0x3b3609383d29aab 0x3c00b80191059 0x254c6c387b09d9f 0x3b4642789231296))))) (q (q (q (q (w 0x59409380670141 0x5c4414ed382be 0x3b5e20d86149dab 0x2a3639382331519) (w 0xf4a76cc38f07c9 0xdb41434edb836a 0x1d6c2d687969dbb 0x26f632989bc9dbf)) (q (w 0x3b860f181dd0141 0x3b8e3ad85ad0f41 0x3b9612a835d04e5 0xd725f9c75917e5) (w 0x4945404ee784aa 0x3bae26c8be49dd3 0xd6a776c25506a9 0x95475a8d1f1b96))) (q (q (w 0x3b8412c8a489ddf 0x3c00c8ed49493 0x3bc601e86149dab 0x1c8412a8eb31d41) (w 0x8744554ea18e1e 0x3bce765891c9d67 0x247400486531d69 0x2b2c02d4ef5917e)) (q (w 0x52c2954ef78892 0x2bdc0504ef984d6 0x27143ce871b059e 0x1b243298e8910b2) (w 0x117a42cc5330b4e 0x95a57bc031007e 0x8a470a42578bee 0x3bee12a83110bee)))) (q (q (q (w 0x4bc06d8acf1b05 0x20143c14acf89e2 0x206c4bd4efd9cba 0x382c0a98eca9dff) (w 0x194c31d872106b6 0x14e2780c2550e6e 0x2cf2781ca7d0caa 0x1abc34f8425007e)) (q (w 0x10345fd8b269e0b 0x374639b8dd097f7 0x2752782c49d1e09 0x23141944f07872e) (w 0x3c261828118918b 0x11c0258bad10b5 0x319e2578c669e17 0x345a786c58f1a6d))) (q (q (w 0xc146c44d178742 0x6f40e687b09b13 0x38460e78e109e1f 0x194c788c0610035) (w 0x6e406e8ea702b6 0xf8c1f2832b05ae 0xd6c6e8838f05fa 0x1cdc09487ad1dda)) (q (w 0xbf45924f1384aa 0x84c16b832907c6 0x1b432a8a7d04e6 0x18fa78ac2550e6e) (w 0xe3c35a83570e42 0x95439b8aa70f06 0x3c044cf4f178b1e 0x3ad432988ce9e33)))))) (q (q (q (q (q (w 0x1eb46e888a30012 0x3c6e12a87370252 0xc6478ec8431201 0x25dc1f2838f06ae) (w 0x3c5421b8d1f03a2 0x3c7e39b82551e26 0x10dc78f88751e31 0x233a789cf131e2a)) (q (w 0x382c0a98f199d96 0x1cdc18c896f1c06 0x31e44634f1f84aa 0x234c78f88b91e36) (w 0x3c044c44f139e26 0x279c47f4f1b886e 0x3c5478d812912de 0x1cdc78988c910c2))) (q (q (w 0x374477a4f1384aa 0x95439b81290f5a 0x382c0a98ef29deb 0x1cdc18c896f1c06) (w 0x3c5a779cf1304aa 0x245477988f10e96 0x3c4c48b89211dea 0x144c4b988f09de7)) (q (w 0x1cdc78b86fb0e96 0x25ce48a858f04aa 0x22fa77ac56f176d 0x18fa789c0ff0202) (w 0x3c7e2028f1b85a6 0xdf4114823507b2 0xd5c70187290672 0x48409483111c16)))) (q (q (q (w 0x3c8639b82551a0e 0x1c2c2fb8e390809 0x54c0948f029e47 0x3c0e39b82551a0e) (w 0x1b6478182291a41 0x3b2c791863f05a6 0x4a4090814d02a6 0x95468383571c16)) (q (w 0x1cdc77983111c06 0x34866d888a28db3 0x3bce34f86570c21 0x3ae2781c6a518a9) (w 0x36c44634eb9809a 0x11c02585169e47 0x12fc35e8d349e4b 0x16ec3c38789038a))) (q (q (w 0x144235ece130b7e 0xfe41fd892f0b1e 0x3c362168f0c87f7 0x3c9e11e822d1249) (w 0x1fd447a83970d79 0x33740dc815b00c2 0x323a66eccd90b7e 0x3ca64818c8f8e96)) (q (w 0x3ca466e8c8f11ed 0x3ca614a860299bb 0x56a795cdb11199 0x34840308f2d95d6) (w 0xe3c36c8439159e 0x1ce41ac835b049a 0x3372797c5390252 0xc6429785870ade))))) (q (q (q (q (w 0x3cbc391831d0636 0x14e409487390872 0x33042974cdd8db2 0x31b4797c4e30df6) (w 0xe3c799c4391e63 0x14e4094873906b2 0x3cd636c8cdd01ba 0x3ccc1cb8db11171)) (q (w 0x337406e8f350632 0x14e409487390db2 0x1e1c3a5890499bb 0x3a7c1aa4f338cba) (w 0x163c4bf4e9f9c3e 0x233a799c65d1e66 0x3742c84f359722 0x3c8c2c78dea8b23))) (q (q (w 0x337429a81d11e6f 0x2b3e18e8ace99bb 0x36c479ccdc711a1 0x3cf60858acc9e77) (w 0x36cc3c186b71015 0x329442d8d350f6a 0x2af44f14f3f8912 0x345c1cf80b31a6a)) (q (w 0xfac1f285c10912 0x2af62c781d11b66 0x345c1f2839f1e7d 0x36ce4a781d11c22) (w 0xfac2e0848903ed 0x37cc0e883a10d6e 0x13ac25787870f06 0x3c9428985170df6)))) (q (q (q (w 0xb720fbc3fb1b66 0xca43f780f71bae 0xe7c63f808f0656 0x345c1f28e110e06) (w 0x7446c483eb0a26 0x24ec4b4895512fa 0x7de0fb88cd10ce 0x189442485eb1821)) (q (w 0x84c1358241049a 0x1226497885b118a 0x27c23f7cdc71301 0x15bc5ec4c118436) (w 0x10e439c8f2f17b3 0x140a6ebc6d90a6a 0x1adc2b780fb1c22 0x1d2c64a83a90f06))) (q (q (w 0x375c1c7896711e2 0x21144888535121e 0x24526ebc6d91236 0x370c3134e119dea) (w 0x144437d86ff0f0e 0x22ec6eb8e109b87 0x2b3448a4dd799ba 0x375c08581291e7f)) (q (w 0x138c5ec4dd799ba 0x4a429a84390a5e 0x161c2c789150e72 0x1b6466e88bb1bae) (w 0x1af62b786bc97b3 0x2e244a1886f12b2 0x1af266ec7890966 0xdf447b884111e6))))))) (q (q (q (q (q (q (w 0x1e243a584b319ba 0xdf448146bd8f0e 0x1e1c39f874b1332 0xce235ec38f0d7a) (w 0x38142018cdd8202 0x161c2978d830e1a 0x380c1ac84390d7a 0x1b6439c853514c2)) (q (w 0x90470746bd8622 0x3d061be89989baf 0x3d0e5ec86bd0a71 0xdf47a2cba51301) (w 0x8dc6f24f478ade 0x9d4378845f046a 0x25fc35a82d7097a 0x1d2c3c283e70b86))) (q (q (w 0x3ccc0e8856f072e 0x163c7a38be7072e 0x1b6435e843b0ffa 0x1af65ec8f4300da) (w 0x2f9e11482351091 0xce42b787291e89 0xc444708f3397ce 0x42c0948121029a)) (q (w 0xce235ecbd90d7a 0x24647a1c2370e56 0x13fc27e80dd081a 0x243c1c7856f1e5e) (w 0x1ce429a83590872 0x37aa7a2c6d90622 0x1b42c7815b0372 0x31b606e8c6c9e8f)))) (q (q (q (w 0x245429c84e51e8e 0x2f6635e8bd91e8a 0x3d161148235117d 0x4a448a858f1e7d) (w 0x1af635e8bd90216 0x25dc47f8ed912cd 0x2494030815b0372 0x25de39c8a61159e)) (q (w 0x6f46ce83031789 0xf941f1832b14b2 0x328c2078d890ace 0x28c79784ff0a02) (w 0x259c1e380a1071e 0x37450288ff1546 0x10e44a8864712ee 0x25844c387390a6a))) (q (q (w 0x91a4bbc86110be 0x189c5ecc7a70fba 0x1bf438083031be6 0x3624198832901ee) (w 0x1e046a083549e5f 0x7d45e24d41871e 0xa452c86271b3a 0x1542258449090e)) (q (w 0xf8c0dc81cd02b6 0x16647978d4107ca 0x10b46c48dc30b2a 0x258419d89510c8e) (w 0x35064bc885f1266 0x90432086b70c49 0x84c1aa8275100e 0xb5c0148701128a))))) (q (q (q (q (w 0xcc46518567071e 0xf941f58a570656 0x13940dc80fb1702 0x25846a0806d02b6) (w 0x35064bc885f1266 0x106412386430c49 0x201c3fd87dd0d6e 0x37cc4f887b30f4e)) (q (w 0x1bf438083030052 0x36242b3832b0662 0x295c27284ff1946 0x350406e8539087a) (w 0x261c19d897712f2 0x1fee42f893312c2 0x9045738a2104d5 0x1c0c37f86271312))) (q (q (w 0x2544323842d0a2a 0x25de4bc88c910c2 0x5bc1f580a70309 0x27c45e287d51e1e) (w 0x1bf418180291be6 0x2814195833114ae 0x16542cc80fb1b12 0x54c4bc8977159a)) (q (w 0x1fec0858129024a 0x258436c89871192 0x1af448b885f1266 0x262c6a68984814f) (w 0x8d419c87290e56 0x1fee1888acf124a 0x3fc4bbc1011249 0x14e439c8a610ff6)))) (q (q (q (w 0x26223fdc43912a2 0x8d44924a578cba 0x295c13a4acf8452 0xce43838359149a) (w 0x329a6a0c31110c2 0x23fc3a583971cee 0x1a1420b898b06fa 0x310c5168a6b0922)) (q (w 0x2b3c4558985018a 0x3504109822f046e 0x217c4b0898702b6 0x25e4272806d087a) (w 0x245c05387fb0a6a 0x9c2653c6bd0db2 0x2b3c492824d14ae 0x1b465380ff0202))) (q (q (w 0x29c35e86d90ff6 0x197457382748ff7 0x54c56785391312 0x1fec0948121024a) (w 0x29e35e8861014e 0x1af60d38ebf07b1 0x1fee4638f0d1181 0x3372653cb831319)) (q (w 0x14bc4158de90e1a 0xc443fe85871b06 0x14d45308439194e 0x329e4c687390252) (w 0x2826a0cae7133d 0x89c13582df05d6 0x39de6d8898c9b3b 0x31c28a4ebf814e)))))) (q (q (q (q (q (w 0x207c3604f0d89da 0x2cfc5d8845e9e5f 0x2fc35e837d1342 0x15bc21d8a4b06b2) (w 0x234c188853900da 0x1b644908ca71d7e 0x31f279fc0a7131a 0x170c4d2848d0d0a)) (q (w 0x7bc05181891886 0x265406d81670346 0x8bc11b8de9116a 0x1c1c38a83390426) (w 0x56c0dc856f1e7e 0x10f44c18975128e 0x2634188853900da 0x1b644cd8921194e))) (q (q (w 0x3cfe0538ebf11a6 0x37a459f8d4104e9 0x21d479f8121024a 0x2484653853900da) (w 0x29c75f88d30db2 0x260c4c684e518da 0x29c36c8921194e 0x1b663938614814f)) (q (w 0x31b63918dcb1665 0x292a653c4bd0b85 0x4a40b0815f016e 0x18c6e54d418e72) (w 0x7b46a081610872 0x2ce26e5c7390252 0x22ca75fc0dd0ade 0x6742894f3f86f6)))) (q (q (q (w 0x3d2608084009e8f 0x7b46e88f4b81fe 0xc4439b81291a82 0x7b609481ec9ba3) (w 0x22627a6c4d908c5 0x12ec6e14f4f86fe 0x370e323842d0977 0x3d4e4a98f518b1e)) (q (w 0xf627aac97b131e 0x25c04c8e1f12de 0xd627abc04f00a2 0x163c0fb810b13ae) (w 0x3cac6d887fa9eb3 0x4842448c7e8ff7 0x2a5c1ac80a300ce 0x36cc18c838f0f02))) (q (q (w 0xb5c06488fd07ca 0x191c5a081d11b12 0x25f44ae885b125e 0x3d62244c8c7129e) (w 0x7b43fd4db38632 0x1c923fdc0a70872 0x1194083860901ae 0x293405f8df104ea)) (q (w 0xc643ab89671496 0x196c036812902c6 0x14a457c8df081af 0xd543918c6d04a2) (w 0x1b4094816306b2 0x3d6406b86bc9eb3 0x1b409481631eae 0x3d666d888ca81af))))) (q (q (q (q (w 0x3d6e0538dcb01ae 0x4840b180bf1495 0x118420f8a5b17a2 0x1b432d8a9108c6) (w 0x24dc55e897a9ebb 0x3d744c7896510c6 0x29c3fd8f5b0876 0x87459547fb9eae)) (q (w 0x163c25d4f5b881a 0x231c7afc643085a 0x210a7b0c8cd1182 0x12246d989d5072e) (w 0x29c21c81ed1ec2 0xd52244c7fb1eae 0x25be4b786bd8d7a 0x36ce2f186430c4d))) (q (q (w 0x7b42158f619e56 0x58c4b782410ff6 0x4a4053848900da 0xfec2578abc8913) (w 0x3cac32184bb1e4a 0x3d32792cf230b1e 0x12247924f4d8cba 0x19744bf44898ff6)) (q (w 0x3d8e06e8b388ff7 0xfec0e88ca51579 0x163c79581f7008e 0x6e479b41f79e46) (w 0x107c690812102c6 0x1b432d84611522 0x10ec0538eff03ee 0x3c920fbc4890e72)))) (q (q (q (w 0x7de0fb84890e72 0xd6c21582411ec1 0x3d64792812903da 0x1c9c383870f014e) (w 0x3ac420041f783ee 0x7b43d68eed14c2 0x122612a87370252 0x374085896f02bd)) (q (w 0x1bf437d832b0a26 0x3d5c24482551e2e 0x2af62c780a70e6e 0x23f41f283191649) (w 0x24bc42d895d0192 0x95439b88c703a2 0x9547058f188193 0x17dc78d4b258e6e))) (q (q (w 0x18403388a30142 0x382c1ab8121164a 0x2c9612a873706b6 0x2c9418c8c8f1171) (w 0x1224064858f157a 0x32605387371eae 0x1cdc3278dc514f9 0x1bec78b4abd84aa)) (q (w 0x7da592c58f0a26 0x36cc48c40c98192 0x7b421580d703ef 0x1b40b1896f0482) (w 0x35e39c8129014e 0x14a44b7c5871bd5 0x58c0dc80d70e1a 0x372c0f6843900da)))))))))) (q (q (q (w 0x246c05387390252 0x25ca06bc8bb1c22 0x32442380d70912 0x892064cf3b014e) (w 0x189463f864305b6 0x1adc12383eb07ca 0x1f6c40587e31e1e 0x2e1c3d98007128a)) (q (w 0xc0c6f985010052 0x159c37e87010e06 0x2e0419583310af2 0x258419d8d8901f6) (w 0x261c48b885f1266 0x262a06bc0c91192 0x36144c2422599f6 0x3c544a884371a3e))) (w 0x25e412a8737122e 0x232406b88610912 0x25ea064c0a70192 0xd79ea6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,131952268165252),(15,29139474128901),(22,552186244958834735082623836293),(44,328780366661976081),(45,1188963496839159812),(46,1188989885118226436),(50,70126220906306276716781701),(55,900803498022609028),(71,14942214005766452543494),(78,74355837812839861101658246),(79,15905841277),(80,95668115996806),(83,9371954915070881226905),(100,76775054551665720322891903),(105,30238314799123),(107,564565342825004646056378269793),(108,117658147291287),(111,77078245457959034073325640),(113,140200014782623),(121,631422266376500905837547692166),(130,12080840853),(132,572010485164728400),(140,10256632915856673923090),(141,10256777031044749778962),(142,1744480360882367976155257424183302),(143,66195256380948201331654803),(149,9076667379610173989008),(153,819742003801809042),(154,963857191877664914),(155,963870386419851410),(159,680118862427136020),(170,109961968525449),(186,76775645027646453610635445),(188,122610177499282),(198,9371954901324905128062),(199,549474892626935839),(246,628947897159993720095179727001),(248,8523849836),(251,8412580045369557647398),(256,127555161317512),(259,1053968771944571045),(261,9224480056517621768355),(262,8892402629996791210129),(274,138553498525792),(285,8892375604547783336099),(291,1324087980348203042),(292,1324114368627269666),(299,9076843046385531412643),(301,1035927981531652258),(324,128654404575399),(327,128655344099495),(368,1085464828586475654),(376,1085498365838729361),(388,14499438109751106387972),(400,986391134744920196),(401,5071211541165355067697820354396340),(406,454892702778368020),(423,8191322751510859112615),(426,104465886920854),(430,74356059173768195860537478),(437,549471593488007187),(440,100065961246871),(465,119686534117683002794442758),(466,549500184615862322),(471,1582186424452580546205703156662278),(474,869299743993495686),(475,9371810715761507786807),(490,1144019871287689398),(491,9408924967161885606065),(495,1044945626281050257),(506,89070240825411),(509,117656267792451),(511,887298196832829572),(512,109412279795844),(513,950348591616016516),(514,1022406185653944452),(522,1139546511585804493),(524,11953940561512800755716),(529,125358017413317),(530,112163609419908),(531,125357748953220),(532,125358017388676),(535,38387305919409498479984711),(536,179227241021511),(537,3763523139640452431888),(539,14362935495),(540,15436677319),(541,15436792007),(553,74357535088955371766227094),(568,269902968788186869195566759980),(569,9076622340864584392851),(572,968378385771675801),(573,11879063617),(574,986377388634980484),(575,1058434982672908420),(577,128657491853447),(589,1085498367650930864),(597,486445941139251236),(602,1098978926540390548),(603,144294678971646624732516993322805295824902),(604,1139543212245663925),(605,55313042188794999373226054),(610,1513254010118275088),(611,1513262256791060496),(612,1513262256791027728),(622,1008921229187940496),(623,1080978823225868432),(624,1080987069898653840),(634,119861130453138),(635,16980598910),(636,468429892154064917),(641,17614238565686233503430839120905240582),(644,1108016365720871078),(645,23575861470594266571079686),(646,1013405584475758726),(659,999917878962077846),(662,631417430230437543553942159494),(677,6107389972),(683,74357940935343790536409266),(708,2150175607069896720337866078683142),(712,689133215486844949),(713,572024229395415071),(715,8032096675049588280127517135863814),(717,12913153249393756520478),(718,12913288357932669026334),(719,12913288357382577635358),(728,631424986976153424507050262662),(729,1008928926708973726),(730,1144037465621479582),(731,1144036915530088606),(758,14499618279578013556770),(765,1053968771944571042),(777,1062977070777794724),(780,8255144004),(790,128106528039079),(796,1071984270166769830),(798,1071983719337238694),(799,9076870067985174937766),(819,128106527227976),(828,9408920463560983109806),(830,75868766168444007664091299),(840,247607956756579826726766428164),(841,4362584089),(846,139104127500461),(855,1139543212379906244),(861,572024230066503727),(862,628941246887259093334152716438),(863,1648378493627318318),(864,1648386740300103726),(872,9408965512754416304303),(873,1148545463832297647),(874,1144046262788374758),(875,1080995317913796782),(876,9335097462319832662180),(877,1144045712696983726),(943,1148550411902738615),(952,91813382119474),(967,77078282373961882101276822),(974,140203706269886),(975,7674638256168789745804),(977,9076766462650871070867),(978,14352044320389790793794),(979,14499438098204019703812),(980,250087464645771221077774696457),(981,139653614968958),(982,118209782268051),(983,14794766178158820032578),(984,14610172612439680614406),(985,15089733908562725355524),(986,15089787958356128956422),(989,3252489),(990,3350793),(992,14351918195407746891782),(993,14462598659850004201478),(994,3187039),(995,14794640053176776130566),(996,14499618272979467206722),(997,106179065807071620372715647736749119029252),(999,3252503),(1001,3219739),(1007,3252519),(1008,3285287),(1010,3350823),(1011,3219755),(1012,2150098839976533167854894152990724),(1013,23575861470594266772520966),(1015,1135024762365157462),(1017,1148548761762881719),(1018,89070240825351),(1020,3252549),(1021,128107467579478),(1022,6510329921),(1023,3252551),(1024,1085473625820356761),(1025,69827377856604),(1026,33551602663466231138893870),(1027,14610298737421724516418),(1028,135252682399907),(1029,15053020595190753755202),(1032,2251609940124814520603068091187230),(1035,89070240825423),(1037,69825498636353),(1038,486445941139087396),(1041,900808995714924616),(1042,774708206148550700),(1045,1144003375592931454),(1046,1026909785281298532),(1047,1035916984536039526),(1057,102261359853621),(1060,963859390498111574),(1062,126456052408487),(1066,68726255485001),(1068,631423777865821338644212031622),(1089,729666712316706840),(1092,68726255525961),(1105,810737003167514676),(1107,1012664271464551554390421651462),(1119,864780198695960640),(1122,1787965339506868230),(1133,819744202422255670),(1136,69825498636310),(1146,837758600931737658),(1149,8389492813),(1158,1134996176338190460),(1161,53330676391953),(1170,1008895386771816544),(1172,12961311711839042777250506621497425924),(1173,112163609419925),(1174,1393944955634238029669111417706056277599240196),(1176,13221625997),(1178,34088551882774),(1180,1024068),(1182,549494685379813411),(1184,7674638256168252833925),(1186,14647012061241271173124),(1188,72845197015620544632070284),(1190,463922444504809545),(1199,69825498456119),(1201,104465885880343),(1203,968378386040152217),(1205,8560226109437932273733),(1207,14966071328),(1209,69823362154000124820070464),(1211,67706524349441178915192928),(1233,131956832239721),(1234,53332421566496),(1235,423386197889835030),(1236,436896996973273119),(1237,7099155350883293563325179190558745),(1238,55531511889993),(1239,8412616119797785747514),(1240,1085494516071661704),(1241,900819442350571592),(1242,864796144299327633),(1243,14832083052),(1244,68725987065936),(1245,15906611325),(1246,1085498367919579309),(1247,1024122),(1248,8389492795),(1249,1139540463466602721),(1250,1085498367651094673),(1251,4362469401),(1252,11878801470),(1253,69823350890544),(1254,15905824890),(1255,138554237493452),(1256,8892344075504718184593),(1257,2150158270771006118228631549427716),(1258,6510092350),(1259,12818587713),(1260,1099004215307944084),(1261,1148522920622325932),(1262,30240126828564),(1263,3691421716),(1264,3959857188),(1265,2150158270771006118235229424582662),(1266,434226),(1267,483381),(1268,109963645616181),(1269,572024229194063927),(1270,450613),(1271,1148527868960636981),(1272,14647012050793696116740),(1273,9408740302525538148403),(1274,73753035317166412366160005),(1275,1107991623756079127),(1276,125236872338649382154235876181535344427014),(1277,53330676506679),(1278,1085497267937640593),(1279,1085497267937779857),(1280,53330676531225),(1281,109963242962999),(1282,3959857172),(1283,8389279769),(1284,1085495064686436497),(1285,13221666898),(1286,1085498367650955457),(1287,8389320724),(1288,3557179417),(1289,1085495065156305060),(1290,55528894382125),(1291,1085495066498482340),(1292,96768030212135),(1293,130300517498972),(1294,1013416030708703366),(1295,1148520721598988442),(1296,11073396786),(1297,68725987065881),(1298,1031434827734499481),(1299,1049449226176331828),(1300,1085498367919587521),(1301,8301940162807540662408),(1302,56631627382820),(1303,72846340934460285912662152),(1304,1026920231916568620),(1305,6510116884),(1306,11878793260),(1307,77078245471474781429055651),(1308,869294245496012936),(1309,7969808675497787416712),(1310,8892393620598513279152),(1311,5839028244),(1312,70126110225834137407783044),(1313,70126110063690805182267524),(1314,106114751643782),(1315,1044941228704391304),(1316,69822587350204539489927302),(1317,9076622340864248823952),(1318,105015240040582),(1319,104465886896278),(1320,9408974490263904247980),(1321,106115154436246),(1322,34088551882790),(1323,128108138668128),(1324,255045572327589054522597621764),(1325,574469467638996418572978274436),(1326,1148555359906439351),(1327,824255499839234184),(1328,135252212474006),(1329,8412580045369423429668),(1330,8389402644),(1331,8389361723),(1332,68727664844845),(1333,69827377799213),(1334,8523368657784315240595),(1335,67103352950441143751065734),(1336,64987511238522682488291475),(1337,1148557009039958236),(1338,77078356138428424200396934),(1339,1139533862637666362),(1340,1148557009576886492),(1341,5172611207365036772794534561325190),(1342,1044962119425228936),(1343,1139548161054449861),(1344,1148518522240098454),(1345,1085495065693233288),(1346,1139543212446843053),(1347,1139548161054703709),(1348,1139548161053663325),(1349,1139543212245663908),(1350,1139538264443338925),(1351,9003074085041173471428),(1352,1044961019913592968),(1353,132506520494216),(1354,1085495065290522760),(1355,74355948493304302486552710),(1356,1107991623756079254),(1357,1148524020670529670),(1358,8892344074403931488409),(1359,3959857177),(1360,8302025737800751775897),(1361,102816619552918),(1362,1148553157460549782),(1363,572024229395619902),(1364,1148555359034204350),(1365,32439150084116),(1366,1148522920890466438),(1367,1148524020133937302),(1368,3286111874179291240596150509764612),(1369,9003074085041038721187),(1370,8523395679382683590806),(1371,968378385771675798),(1372,1044940128723001480),(1373,8389361715),(1374,1040457420286083208),(1375,69822948237334),(1376,131407210209416),(1377,1148550411701584047),(1378,69825297104947),(1379,571991241496346666),(1380,4563836948),(1381,468414498119122961),(1382,6308945942),(1383,1008905833407463520),(1384,499958389490360388),(1385,1148547663124029610),(1386,1744450650320982405170890815881220),(1387,486445941273698340),(1388,631424986791640940076630130822),(1389,1085473624947933318),(1390,1582191373794443236556237485244420),(1391,1085497266528657584),(1392,9408924972660920205502),(1393,77078097884011944036024503),(1394,1103508916728832183),(1395,132503030710406),(1396,1099008066954502307),(1397,10805059646),(1398,69822587350213885338714246),(1399,9076811514592278274246),(1400,9076883580983483097286),(1401,9335137999664885596368),(1402,9408979020804519690448),(1403,8560226109437932511365),(1404,1004400035360940166),(1405,9003056068993060487301),(1406,2555776747748960717202868393869318),(1407,106115624018065),(1408,3557064729),(1409,563009334029361188),(1410,3691397127),(1411,1040457422434017446),(1412,9076766458802244731033),(1413,72539460291987127899766800),(1414,83015275585556),(1415,73753035317191153861034117),(1416,6494001601654664929431),(1417,1085497268139327681),(1418,1144053409479499902),(1419,10805059632),(1420,29140413874201),(1421,127557375934609),(1422,139650460008501),(1423,1144019866924359705),(1424,45084540575769),(1425,11879587905),(1426,69823362113436939834810390),(1427,55531511816212),(1428,55531176271892),(1429,468429891147431956),(1430,55531847360532),(1431,55531847360565),(1432,436884899660742676),(1433,7969961829224420925593),(1434,59380540940361),(1435,6174728260),(1436,6174728212),(1437,139653614985342),(1438,9003096605238333579428),(1439,139653614739582),(1440,6510092336),(1441,55529297059885),(1442,495453140528439366),(1443,1144016568389640217),(1444,8892393620597171069104),(1445,35738087776281),(1446,53332488618009),(1447,609140252326830783960810979474),(1448,391847256133091353),(1449,14831493140),(1450,50581091942420),(1451,596757224787533725053115506864),(1452,3691421732),(1453,8255143956),(1454,8389484589),(1455,5172611207969905655104803796689030),(1456,55530840727605),(1457,68726725247027),(1458,1130507972357013670),(1459,29139205824520),(1460,1144046812140650596),(1461,9408924972660920434886),(1462,57430728755275262650908809),(1463,864787346528338064),(1464,35738087776288),(1465,68726255214637),(1466,83018967040070),(1467,30240126844950),(1468,15905824860),(1469,1044945626281066649),(1470,8389607521),(1471,8389402683),(1472,753717),(1473,139650057355361),(1474,105014568083506),(1475,14351864145614343290884),(1476,69827377741886),(1477,53332421566534),(1478,8560149538347186053256),(1479,1044945626281066641),(1480,132504641388689),(1481,134706349531311),(1482,9335115478367811158149),(1483,131403183644834),(1484,1144045712361414830),(1485,68725651185684),(1486,6174449689),(1487,837765198806908986),(1488,132504104714400),(1489,1148550411634647238),(1490,8523849820),(1491,8892393620598244876464),(1492,9003096601389707141321),(1493,1080989263283986477),(1494,5839044630),(1495,8389361732),(1496,13221470300),(1497,77077913344507563037958278),(1498,105565330604085),(1499,6174728245),(1500,131957100593356),(1501,56630687899670),(1502,7969961814378463568008),(1503,963875879548092436),(1504,1148522920622030982),(1505,2576175533690976350958313154134022),(1506,554626153516774707917492453380),(1507,563009333223661604),(1508,869299743725060230),(1509,8560284664479895593158),(1510,9076793500193768792262),(1511,98967120683154),(1512,887309743919513732),(1513,1107989974220161199),(1514,6752228991040648011912),(1515,1144016568390230108),(1516,163424407381511107640194809860),(1517,73753035317191151377784965),(1518,9076798002144061104275),(1519,68726725247044),(1520,631422266524052340429020332166),(1521,7674750854956036792460),(1522,9408924972109620912304),(1523,963869837133758550),(1524,1044931879700324389),(1525,3210102802482041643047),(1526,131953878605916),(1527,972865490711117847),(1528,8302007728899599098009),(1529,1148553160682168510),(1530,1085495068914647213),(1531,1071983720276877478),(1532,128108473974828),(1533,468429892758347812),(1534,1810485),(1535,2576128491667288936085706539925510),(1536,1085497267938001072),(1537,720660063086346385),(1538,8892375604548789969060),(1539,864793391425880128),(1540,262469585527588075253608267780),(1541,1071986469458567338),(1542,972888031169290388),(1543,8191327264457341984921),(1544,982944340424173133790978392070),(1545,9408924974858399776943),(1546,9408965510005637259447),(1547,9408947495056499523767),(1548,855784546460819582),(1549,1148553159742546110),(1550,9335097462318087569571),(1551,968378385771675807),(1552,547234787033035534247176380561),(1553,8892344075504718635209),(1554,9408924968811891450057),(1555,1024053),(1556,1148557009711120606),(1557,8449410519962276364451),(1558,468429891953041478),(1559,68727664902241),(1560,9408965512754617630815),(1561,1076417492459208742),(1562,95118897062021),(1563,51682885427225),(1564,8781695141208057897161),(1565,8389361684),(1566,495453140528439334),(1567,1148524020133920928),(1568,2576128492272047016320048250077190),(1569,59380540940324),(1570,1148547113166889158),(1571,73753035317191153793925252),(1572,122602056810528),(1573,1053962173263855674),(1574,1053962173263740972),(1575,83021651206199),(1576,9297974263098257735804),(1577,1053962173263904832),(1578,1053962173263806516),(1579,6174179347),(1580,1139541013557887076),(1581,1139541013557887020),(1582,3800295016303744548899),(1583,2150185509078721673959301611405318),(1584,9224362949183414984863),(1585,468429891482976276),(1586,463926291855884326),(1587,30830265051100522454581254),(1588,73753035317191153861173381),(1589,572010484828979259),(1590,7969961814379738636420),(1591,6510231577),(1592,1053962173263822902),(1593,963857191877664917),(1594,74356833937019841417511061),(1595,1080995318115123374),(1596,572010484829003835),(1597,9335119980317432512564),(1598,262470492148165809933201719312),(1599,119688341966159519812812806),(1600,8892393620598513311920),(1601,6510272537),(1602,69823350923289),(1603,75318694191124),(1604,69822948040727),(1605,6510305300),(1606,9298190462268650586236),(1608,9076843046387409870887),(1609,118780688330224866198437894),(1610,69825498406943),(1611,8523825231),(1612,69827175915551),(1613,69825498669115),(1614,6376087572),(1615,14462679751585358856222),(1616,548884),(1617,5503557652),(1618,6510207008),(1619,114905475416096),(1620,619044377583409274917980520580),(1621,5436448788),(1622,2147688455),(1623,53332488618001),(1624,283744370790965268),(1625,53330676416537),(1626,1107989974220161047),(1627,8892344075504718520480),(1628,1139541009933041716),(1629,1139541013557977306),(1630,1139541012483932224),(1631,1139548160853319900),(1632,122604070322238),(1633,1135035763589218428),(1634,32439284260889),(1635,1135041808419487844),(1636,604187585659792006923771216004),(1637,9003074083389556687011),(1638,1031449119036588164),(1639,980472087565787576298069237766),(1640,34088820334614),(1641,9408938480160462266546),(1642,564532698138107373520033136656),(1643,12214222855),(1644,753731),(1645,819754649997312054),(1646,9002826357370357227653),(1647,9371720677856370925605),(1648,6174761028),(1649,572024230267805751),(1650,8892402627246401446051),(1651,2048768509300306193827614299308036),(1652,1148553161084854494),(1653,3837386685926659637270),(1654,486447590608248900),(1655,33551713343930673396203569),(1656,1024059),(1657,67076786372627),(1658,67076786446355),(1659,4563566611),(1660,72846562344937562421387461),(1661,1040509),(1662,75566940623001157109194899),(1663,486445941139406916),(1664,64986884071755370049175686),(1665,631424986975536369779744694342),(1666,572024229194113079),(1667,1107986125795147926),(1668,69826370846771),(1669,72846340934460285912645768),(1670,819743653069250706),(1671,7969930299079226622021),(1672,571992890495377430),(1673,454892702778163205),(1674,1148555360443162791),(1675,69825498456095),(1676,53330676473887),(1677,1135009372893569078),(1678,1139543212245614718),(1681,53327991848980),(1682,4058752127208774099017),(1683,3691421721),(1684,604186074354943536046485864613),(1685,76775681939150651088748752),(1686,423386197889835033),(1687,75566940623006105717063858),(1688,4058752127208035762198),(1689,617050328923709510),(1690,2576170576490284032236265043787782),(1691,6308945990),(1692,125359158239364),(1693,119687235224564391571881990),(1694,4612172464368527310916),(1695,10256632915856673923093),(1696,7969961814379671527572),(1697,127555161341961),(1698,127556570628229),(1699,127554490114181),(1700,68725987008532),(1701,752161617823416390),(1702,8389435465),(1703,12961311729172318836749695477174288388),(1704,554002134774620228),(1705,1004420376862843026),(1706,631420150498008126055739801686),(1707,17614238560734473457059873699916021766),(1708,119688268377364150849486914),(1709,1024091),(1710,8389402715),(1711,1031449121452834983),(1712,47833453846550),(1713,99517815881786),(1714,114912388489348),(1715,14462814860124271362078),(1716,29140413898787),(1717,127554490007601),(1718,8560226109437932765329),(1719,72845935074565467380719792),(1720,1085498366040285360),(1721,77078097884011944036024486),(1722,53332622319625),(1723,1148555360443678879),(1724,1148555360108077215),(1725,1148550411634393254),(1726,1085498367181136048),(1727,9076883580983483097254),(1728,9335115478367811158212),(1729,999917328065290387),(1730,55531176271925),(1731,982954919004746136508650536964),(1732,434195),(1733,6778429485),(1734,1148557009375518910),(1735,1044945626281050265),(1736,1148550411634622662),(1737,55530236583956),(1738,6778593333),(1739,127006345191602),(1740,37782658456577109414674438),(1741,14610384314610737578050),(1742,6383321136662450339974),(1743,68725986730009),(1744,1148557009576755309),(1745,10883930309550351187974),(1746,434212),(1747,9298244510966569345148),(1748,972864940955304072),(1749,7969817686545936883848),(1750,20936923117559486195339417478492135430),(1751,1393944955634461170844327495498267018135904262),(1752,794677),(1754,55529028624429),(1755,486445941139333188),(1756,486445941139210260),(1757,486445941139087405),(1758,563007134804385837),(1759,8389484645),(1760,68726725246996),(1761,6752080344761529720905),(1762,9076838541684244783250),(1763,8523849825),(1764,127554490237073),(1765,628943061456715261577474023572),(1766,125358017388681),(1767,972865490711134341),(1768,628943363688170165234767929497),(1769,1148553159809654974),(1770,1148553160010981566),(1771,752157769398411337),(1772,571989591960371222),(1773,1144045712898310318),(1774,106179065888221067641339624942728562917380),(1775,9408965512754818982063),(1776,114905475432540),(1777,81915763957782),(1778,130307430326404),(1779,586853704731460055642573701252),(1780,1144013822228578430),(1782,8892375593004522053808),(1783,1044961019443609733),(1784,125907571703941),(1785,572024229798092847),(1786,98414478770258),(1787,1108012514208530582),(1788,1031438677367636101),(1789,1044931882184147077),(1790,127554959843461),(1791,127555161342085),(1792,140200014921903),(1793,135252212596871),(1794,950359038251647110),(1795,1148553160883134647),(1796,9408915960511312822432),(1797,1107986125593821343),(1798,9298244510967307911292),(1799,463926292795432998),(1801,436899746289295377),(1802,42207978898540510334966603661945634979),(1803,1108016365787996323),(1804,55531847360537),(1805,9076798002144061472947),(1806,135252481073327),(1807,12752183431),(1808,9408924976504311513222),(1809,8560190076241860485272),(1810,9003074083391570256068),(1811,1107991623756079270),(1812,1044945627421900945),(1813,127008962560183),(1814,1112518865903722660),(1815,486445391383437348),(1816,1144042962843959422),(1817,3837377684774920298501),(1818,65289890285396626502729873),(1819,436896996301938708),(1820,1098977826827305093),(1821,1098977826827346053),(1822,70126183859669350936232072),(1823,9113736533433572950148),(1824,972861642218995733),(1825,56631627423780),(1826,7969714099905545527432),(1827,1144036915731415198),(1828,72846340934452039239540872),(1829,1112518866104737967),(1830,139104127590618),(1831,9371972910221762240575),(1832,76473450488741795449978934),(1833,73753367385609378811625636),(1834,563017030409355309),(1835,1148553160145223870),(1836,6715430085083412971574),(1837,13540261456164526620678),(1838,69827176415279),(1839,55528894341140),(1840,454896001514577940),(1841,486445941139251220),(1842,59380406493204),(1843,9408924974310053511344),(1844,119988322805688496067747846),(1845,9408947495604309090479),(1846,14160723988),(1847,50583038238745),(1848,9335137999664684048585),(1849,69822948237350),(1850,391847256133115929),(1851,139653010145333),(1852,118780356216756352330022916),(1853,54429986775078),(1854,1148541615004516551),(1855,1026904284635504661),(1856,70730204146716229030150216),(1857,9408924972110828871878),(1858,9408924974859943542985),(1859,9408924974859943682249),(1860,9408965510005369086167),(1861,1148557008570163405),(1862,486445391383273517),(1863,1053968771273293926),(1864,1053962173935091798),(1865,8302034750498034753696),(1866,75566940623001156840734867),(1867,17614096554156082120668578286408024070),(1868,90716957892709),(1869,1085493417231163558),(1870,35738087776304),(1871,855784545118765200),(1872,1108012517295579315),(1873,9408947465916823945366),(1874,131956697792617),(1875,9076843046384524746928),(1876,76473561160205087243010212),(1877,9408947492308324499622),(1878,76775423635187974798934142),(1879,112163609419913),(1880,65289041663107793333305477),(1881,8264916019689566937125),(1882,609136625549164748650830676101),(1883,5172633493308538213648956292317342),(1884,905319193217540233),(1885,140203706007647),(1886,140195182403647),(1887,10000015447),(1888,9408947463717465038992),(1889,76473561133181838197891236),(1890,9408979020804251230422),(1891,8892402629997261103249),(1892,1085498367919587473),(1893,8892371075657844719750),(1894,532372252379549026161985265815),(1895,1053967671761666148),(1896,37887054540070218333315048551659732996),(1897,65289927142855976902885510),(1898,1053962173263577112),(1899,73753035317191154129772708),(1900,12818325536),(1901,8228112653018759348398),(1902,860283197883506850),(1903,1148553160883396823),(1904,869290396399902854),(1905,9408947493956786774206),(1906,609136625549209801139980140678),(1907,74357461171357093333246086),(1908,1148518522240098457),(1909,9408924972109150945425),(1910,127006345191574),(1911,609136625549371930726565593222),(1912,73753035317191151377883269),(1913,76473561187226685007274148),(1914,6510272565),(1915,79792941346134117385961476),(1916,40878142403238244656550303942065725589),(1917,628947897418140034792131305635),(1918,314473646127153998485709750338),(1920,72846304004933444661616774),(1921,76473450488750592482508852),(1922,626471413245770012429454475461),(1923,69825498456123),(1924,84022336950295508084260887),(1925,1753095),(1926,47833453600787),(1927,14610172622886114959366),(1928,1080952981279621257),(1929,7084364964907732607040),(1930,8523301086194496446517),(1934,125356808290357),(1935,40878446636900676106797467525312462980),(1936,628950013038324358743785152660),(1937,117659824562262),(1939,8449617691592382103648),(1940,31435797993662952409227300),(1941,126455917625441),(1942,5645379307872216162366),(1943,1765480330611736622),(1944,609131486396797644527096021012),(1945,529893047275187822885304279126),(1946,905322492289228852),(1948,1135006070667485236),(1949,138550545735777),(1950,10134208599),(1951,1135009922582282284),(1952,1035930730780131430),(1953,125906229543060),(1954,864790645331607616),(1955,423386199232077855),(1956,7342619381939666329746),(1957,896315842521931925),(1958,8892303531561723240584),(1959,1139513522141954092),(1960,6752080344761731047497),(1962,569521334739100244403555172449),(1963,1144049558168723591),(1964,125356405981281),(1965,3837377671029682708500),(1966,609135718301478805002182140038),(1967,55313042184290300435554377),(1969,9999974487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480439,get4 s2480439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc06e87290671 0x10343028213165a 0x206c244c311129e 0x196432080d70bc6) (w 0x28fc0858e4081af 0x25542c7840d159a 0x196406b898f12fa 0x4945258daa81af)) (q (w 0x5823f7cae705ee 0x208a430c0ff0242 0x2f9c417882d1ebe 0x9d41008235046e) (w 0x218418880d70fde 0x38541b6821081af 0x323e12688090be6 0x1cac19c81010036))) (q (q (w 0x122268fc311046e 0x12264be86430bc6 0x12244cb8f5f12ad 0x218406b8d1f1322) (w 0x10e40f68f570192 0x29844bb40d7814e 0x10b45d6810b02c2 0x35c4c3895112f2)) (q (w 0x29c064886103da 0x196471f40d78872 0x122419c897b0202 0x1c1c430831117ce) (w 0x40462344898e72 0x25de11b86590672 0x255a244c81b0911 0x12244bf89971ea2)))) (q (q (q (w 0x1af40b144898e72 0x14544c5810b06fa 0x4044928cfb049a 0x2b3c272842d0672) (w 0x12244c3895112f2 0xc4406b87070e72 0x35e05380c910c2 0x372c0f68a611e91)) (q (w 0x1fec52044898252 0x21841888f330202 0x8d413a46bd8876 0xc4432e87ef1482) (w 0xdf44ce47fb9eba 0x1af463c8dc7120a 0x3d743fd89890d7b 0x21847ab84890876))) (q (q (w 0x31e606b80a70192 0x2a4420f805107fd 0x21842308a41144a 0x196c32e86bc9a3f) (w 0x10ec1888e3b1a3e 0x38ec68f865d1312 0x31e438387390876 0x29c064831101ae)) (q (w 0x1af606e8b2c81af 0x25ec1358a4d02ca 0x2af4592894f17ce 0x341c085835710c2) (w 0xc4439b82551ba2 0x9547058ecb1312 0x1002592c3110e6e 0x5d453e8229046a))))) (q (q (q (q (w 0x382c7658b250caa 0x35c39b82551eae 0x32418880a710c2 0x10141338c4681af) (w 0xce40a58c8f1a0e 0x13418882370e56 0x3cca0bac06d00c2 0xc444248a610296)) (q (w 0x1122133c81b00c2 0x2614321842d081a 0x2c964c3895112f2 0x154064817504ce) (w 0x35c036843903da 0x292c0af4175814e 0x29c0ba80ff0242 0x35c03380c90622))) (q (q (w 0x262440d897e82eb 0x1c4c036831112ee 0xce2133c7390e0e 0x206c4a78be70d7a) (w 0x99c5928f550622 0x1ce4383806d00aa 0x57c0d181ee84cf 0x99c07f812101b6)) (q (w 0xc4405381750e2a 0x5d606b80670192 0x4840508efb1e3d 0x2a5c6838e0b013a) (w 0x5d439b8dd104aa 0x35c026806100ce 0x35e0648311014e 0x370c48787fb1239)))) (q (q (q (w 0x122421d89150b1e 0x35c48d8917108e 0x5d605380c910c2 0x8a4133cebf0671) (w 0x1ce471d8915117e 0x29c43081750e0e 0x35c48b80c90622 0x245439c81ec82eb)) (q (w 0x1b448784391ea2 0x245c053891b02ea 0x37444b9417581ae 0x245c06480a702ea) (w 0x48441540c981ae 0x14a406e8e6c81af 0x5d639c81291a82 0x39da0f6c21313c1))) (q (q (w 0x3bec06b46bd8192 0x1cdc12a809d1a0e 0x1ce424440d79336 0x353459f895a8913) (w 0x2f44d0899504ea 0xce40f787290e56 0x37a418881651b52 0x1af446980a710c2)) (q (w 0x37427f47fb8192 0x12244c184e50ff6 0x29c430898d0ade 0x122606486bd11a6) (w 0x37a42448b3b14f9 0x29c35e88d310c2 0x3745f744898192 0x139421684ff175a)))))) (q (q (q (q (q (w 0x16fc2c381751306 0x1b40c6895b01ae 0x15bc244806100ce 0x1af4469831103a2) (w 0x24844c68875014e 0x390c4ca40a78192 0xe741cb88d48193 0x22b420688a481af)) (q (w 0x636620844682eb 0x181a244c2130c09 0x1af62098b370926 0x1fee0238049068d) (w 0x386a453c1c5114d 0xb6c1f449738e2e 0xadc684834087d3 0x1a5c62d4b258566))) (q (q (w 0x2fbe09385269677 0x46a62bc0e918ad 0x184a63cc4e509d2 0x13043da4c8f883e) (w 0x348635f88051052 0x46a6d9c0dd13bd 0x8541944dcb8f9e 0x244c3e14dd1928a)) (q (w 0x8a472c49138f4e 0x1c840ac83389bd7 0x23ac32c8a8b04ea 0xf9c11b872905ae) (w 0xb646204e1183a2 0x1e141f38ad10b86 0x38444738649081a 0x163c471853511ba)))) (q (q (q (w 0x35c46a874b0f0e 0x22dc0e8856f06fa 0x235c46c883d1b62 0xe1c45b4e11814e) (w 0x384444d8db11c2b 0x1b45374e11814e 0x3fc278812302c2 0x25cc32e862c9c37)) (q (w 0x18471d827504d6 0x7cc06e89f88c5b 0x18b466d88db0672 0xb5c16c82db11d6) (w 0x74446f88d9107a 0x20fc70d8deb0ade 0x238c2c3872907ce 0x23543a587870b1e))) (q (q (w 0x18b61be80d703a2 0x22dc31683871135 0x29c46b8e111b62 0x12cc25887888c5b) (w 0x33de0748cf69bd7 0x2472708c95f0c59 0xce43908e419516 0x390272cc2370e52)) (q (w 0x3fc08088bf0be6 0x36da72cc2371cb2 0x2fec56384fd052e 0x396448c840d0c92) (w 0x15bc47883a7060e 0x36de29a890f06fa 0x13fc2df810b0b21 0x1b42c784e5159a))))) (q (q (q (q (w 0x227a2c8c539122a 0x15bc2c883871b6e 0x36c43168e111176 0x344e07e8d128b23) (w 0x28b26dbc0b30b85 0x19245fd4e59843e 0x2d163218b4497f7 0x170c0e7817d0a05)) (q (w 0x36a2281c56f1882 0x9cc1388ae7066a 0x243c036891d0cba 0x242c48882410a06) (w 0x140e3c38847108a 0x1f243e384c1195d 0x376408d87cd0fa2 0x242c48881390a06))) (q (q (w 0xe9c3a5856f108a 0x9e413f816b192a 0x1d2c64d8367158e 0x1252260c307074e) (w 0x227a281c4130d1a 0xdf447883870982 0xdf447883a718d6 0x18b47088db11176)) (q (w 0x48c48644c18b22 0x16460b08229046a 0x18b66e3895f11d9 0x29c3168dc7123d) (w 0xa6403b44c18982 0x61c0c480f7091a 0x1f043eb87bf02de 0x34ec05988c50f8e)))) (q (q (q (w 0x4470d40778b86 0x123611a890c8313 0x2b42316c64f0db1 0x5ac6e546d98c92) (w 0xaf41f283671e1e 0x39cc55f87851912 0x258409c874b060e 0x1efe472839d10be)) (q (w 0x1a6e2f8869b1729 0x10924afc5f11d51 0x272413a4b95972a 0xc5c07f83389883) (w 0x239264ac9251913 0x32be05384c113da 0x17b465180250d79 0x1f7432087c90f4e))) (q (q (w 0x19ac4c382490c72 0x10dc382861f03fa 0x9042ca86b5057a 0x1e1428384e5022a) (w 0x1efc7398abf1a0a 0xe7442f893312c2 0xdf447f83070e96 0x9046b541fd91ca)) (q (w 0x295c0368e7307c6 0x23241be88ff03fa 0x29c472839d195e 0x2d620fec4c1122e) (w 0x7f411245ed8426 0xacc49441fd8982 0xf8c1f28a55015e 0x19ae10a89128983))))))) (q (q (q (q (q (q (w 0x22d235ec9d51319 0x2d6433587bf86fe 0x21cc1958d8901ee 0x263417f8975128e) (w 0xe4448483990736 0x248405388ef0d7a 0x404415466b83fa 0x27ec48446bd81fe)) (q (w 0x24844c6837d1227 0x19ac46980a711de 0x31c260466b83fa 0xfaa063c025126a) (w 0x1de0e88d8900ee 0x34645ae84b71aad 0x1d0c1cc80768983 0x2d645338769018e))) (q (q (w 0x251c439832b1a32 0x15d44c682ff12ea 0x23bc4c6866b1342 0x1de0fe8921014e) (w 0x1a3c6ab82d90981 0x1d0c484837b116a 0x1da43b687450e82 0x26344ba894710e6)) (q (w 0x1dc46980a711de 0x7f4490866b1342 0x263433589a10aea 0x3a5c6ab407783fa) (w 0x162c3c340a79a32 0x2ac63f41fd8e92 0x7241f283eb028e 0x1c0c5908029128a)))) (q (q (q (w 0x217c07a832b0662 0x36c444689611266 0x1394382458b80ee 0x24a66e388948cd7) (w 0x2c0252bc4130a09 0x1aba590ca111cd2 0x12da657ccbf1e0a 0x1ef440744b796ba)) (q (w 0x32ac22184c500ba 0x14142e18147015a 0x1dc5ce887e9a77 0x2e762c589170ade) (w 0x35ae11482351105 0x376603b89d51119 0x37641cb837d10f9 0x37665ce807710f2))) (q (q (w 0x28cc0a380231a75 0x75c0778e118ade 0x386e6ec8b9d1192 0x502643cc8704dd) (w 0x23f473bc739196a 0xe5c06b83111036 0x3bc0eb89d5071e 0x2b9c1354e9786fa)) (q (w 0x3a5c6ec4ea99c16 0x8a400d4e979c36 0x1bec2804ebf846a 0xdf464288fe9dff) (w 0x376674b8e1b1bb2 0x24a270dc6830ec9 0xdec43e4a019402 0x3bc5984e9790ee))))) (q (q (q (q (w 0xc4439c83590216 0x3c1440d89809e0b 0xe744948dc711da 0x376479c8a01071e) (w 0x14a240dc077173a 0x1bda494c4f1025e 0x11c08e4a018d46 0x1dec1ee881a823b)) (q (w 0x376601485049037 0x1e12559c22d1565 0x1f0a648ce731922 0xadc28541d383a6) (w 0x23fc1be82249e0b 0xb6425b4225872e 0x223411286929e2f 0xf745ce88c900ee))) (q (q (w 0x2092112c81b0ef6 0x206e1178229046a 0x227278cc37d1e7d 0x3c6e78c8907070e) (w 0x15262a484e902dd 0x3c7e017803d1a15 0x2a5c03381e502c9 0x14340ad4f259c3e)) (q (w 0x4841aa8aa304be 0x177472385de9e67 0xa1457382fb0182 0x5240a5821104d6) (w 0x293c389814d024a 0x3fc486824d1012 0x259c70f83110202 0x266470789589c8f)))) (q (q (q (w 0x264c12082550a6e 0x1c1c39583571e4a 0x259c4c08e470672 0x2432723c31106fa) (w 0xdf411482351e66 0x236a792c3351c3e 0x94c127850d1c8a 0x1e043144e45907e)) (q (w 0x18a66e18647085a 0x191c21687811a61 0x25ac3004f339b86 0x28416986f49e6f) (w 0x3d5c1ab8e0b15ce 0x1a7c4e18a8a9e7f 0x1bc26a8f3e9e93 0x37fc1be83d9012a))) (q (q (w 0x3d5c3298ecb15ce 0xc4412a8e0b06ae 0x7345ff4f3f8e6e 0x3d56272894c9ea7) (w 0x3d7e1fc83fd0c45 0x25fc517c65d145d 0x10245654f618876 0x1f343e887c90f8e)) (q (w 0x27c478783e69ecb 0x87c10b829b1be6 0x2cd4454874b19ea 0x23f42f1840d145a) (w 0xdf44bd892f070e 0x3d9e7858deb1302 0xe1c0e683e91159 0x2ca4651899319aa)))))) (q (q (q (q (q (w 0x4627b4c4e501ba 0x24dc41680c51eca 0x191c10982291c86 0x4647b483388233) (w 0x264a08cc42d1c76 0x1c1c3948d071bae 0x37cc35b81189baf 0x139428a8deb0f0a)) (q (w 0x4662cc8595085a 0x1be43bec77d0c45 0x14540858dd70232 0x3d9c2728dc3085a) (w 0x191c188833b1e16 0x40407f84028233 0x35045998f5714c2 0xc4429987390252))) (q (q (w 0x375e389867e9b87 0x14dc0368a2f1339 0x3d5e30d843b12b2 0x13f21f4c1cd07d1) (w 0x2ffc7b2c5790826 0x37cc3c386b707d2 0x253c45284e50f0a 0x3d9e491884f12a6)) (q (w 0x278a7b0c61b1ec1 0xce406e8ca307d2 0x166449f8ebf1162 0x37cc3c386b70b2a) (w 0x13947858deb0f0a 0x1b44308a2f1ec2 0x1ca41c38f670a6e 0xc44112843b1eae)))) (q (q (q (w 0x29847a54f618c36 0x1ce40948d411b86 0x24326e1c3110a66 0xdf447b4f4b8452) (w 0x3dae1be88fc9ed3 0x347a7b6c6811885 0x3dbe29b806d0cb6 0x159c19c8ce70911)) (q (w 0x37407c80e70af2 0x3dc62728a3f09fa 0x1c642fb8e3b1951 0x49475c4f738e16) (w 0x14dc286815f02ca 0x1b451789969eeb 0x370c4aa843b0a6e 0x3dde1ee877b044a))) (q (q (w 0x1c145d685991e11 0x3c26272833b0976 0x196434f89c30c1d 0x1df425d4f798e4e) (w 0x1f8412344bb8df2 0x31946f983030fa2 0x139419d87051e12 0x5923bec5e3085a)) (q (w 0x37d47b847d180ce 0x49c0b147e189ca 0x3c26573850d1beb 0x14dc13882750586) (w 0x34aa7b8c65d00da 0x8d46f2842908ee 0x28bc724843b1ee2 0x1b429b865d09aa))))) (q (q (q (q (w 0x351671e8d449ef7 0x339a71ec43b145d 0x13f407c80e70af2 0x139451f87e10b2a) (w 0x36a40808e449efb 0x194c13a827115ce 0x10ea722c06d0a6e 0x1b451781610252)) (q (w 0x10dc7804f7f8a6e 0x16043bc4f018a66 0x3e0e11b8f489f03 0x2827c2c24d04d9) (w 0xf7e32e8ae707be 0x2b9c1ef825104d9 0x15c0154f878cba 0x1b6a015c073043e))) (q (q (w 0x3e2637a86f70d2e 0x31a53fca7f0851 0xa44a240c78322 0xfdc1fe86009f17) (w 0x3e3e0fc82489f1b 0x7046674f9186ca 0x3e4e1c388a4999f 0x3a0600b800f1d01)) (q (w 0x2cd20e0c1c103a5 0x19d42fd41d38d02 0x1ab44e18a8c8ceb 0x2a3639c8b088d5b) (w 0x2eb2584ce9710f1 0x12dc3f54e978216 0xf8c1f28599056e 0x15dc39f8b890f0a)))) (q (q (q (w 0x2f0a25bcba50aca 0x16e425b83e3056e 0x12de39f8785044a 0xe74482896711d5) (w 0x18a22ccc38f072e 0x24323f5cf3312c6 0x2d624b1c10101fe 0x34441f289df018e)) (q (w 0x2f0e67d899c818f 0x724688c0ef0281 0x1bec6518d349e67 0x23147c5832a9f2b) (w 0x13c09880a09f2f 0x86c1bf889a9f33 0x237c63f88c5128a 0xe5c46a883d11b2))) (q (q (w 0x251607d832b073a 0x3d3a7cdc3050655 0x19c1354f4f86fa 0x336e1888cda9f3b) (w 0x369a706c69f1c19 0x1cdc12b4da78d4e 0x3aae3978eaa84af 0x2a925f9c72f17e5)) (q (w 0x1ccc7514aa58e66 0x3b7e3988ede9d47 0x257a771c7311dc5 0x1cac559495f8e4e) (w 0x24a639c89289567 0x300a5f8c53317e1 0x1c5c7504c0383c6 0x3bce3938ef29d43)))))))) (q (q (q (q (q (q (q (w 0x319a7a6c06b1e99 0x17bc3164c678096 0x19632a80648c5b 0x3a9a3c7c7330f1d) (w 0x1cdc7734ea78e2e 0x36760098d9c9dcf 0x3bba04ece030139 0x2475a4eef8c9e)) (q (w 0x216639888589d6b 0x3ac22d8c7330b61 0x1cdc77d4eb18012 0x339e1fe8ce69df7) (w 0x3aa2780c5371e01 0x1c4c7b94ea99c06 0x34862598d209ee7 0x3e5a015c4110055))) (q (q (w 0x1ccc7604f9787ee 0x27618c809c9d83 0x3ad2777c7371ddd 0x19242554eb58e6e) (w 0x3b9639b8ee49f3f 0x347a73cc0fd1cf1 0x3ac0154d1f80da 0x3ae1be88b68057)) (q (w 0xc1c3a58f911ce5 0x1c9c39488ca9f23 0x3e8e75c845c9f43 0x3e9600780191951) (w 0x10e27d3c37d01ad 0x34245a84fa98a62 0x37de39b8df69a13 0x62c0b7c56702dd)))) (q (q (q (w 0x1f5463f8071030a 0x362407781c91642 0x1bf464b47d58742 0x65c067811c9643) (w 0x1cdc12a835e823b 0x26040948894832f 0x3eb634486009f57 0x3ebe0368537145d)) (q (w 0x3e4435f87e51051 0x2b1c3c282bd0cde 0x2b1a3f2c3071ce6 0x3e463c286bf0cde) (w 0x225263ccc790e09 0x1243134fb199f6 0x3c947234fb38096 0x370c08c8f609c8f))) (q (q (w 0x3c96112877b07ba 0x391a7a5c2351e95 0x3c641488f25071e 0x8943bd83dd137e) (w 0x3fc64689769c8f 0x38ec21d83391ede 0x1cac67d8dc3046e 0x8943bd83dd1c8e)) (q (w 0x323630d8bc30622 0xe2c07f823b1219 0x196411b8e3b0672 0x241c1cb8f250e56) (w 0xc441ee8c8d137e 0x3c7c68f4c8d9786 0x347e7bf85370cba 0x2564323842d0975))))) (q (q (q (q (w 0x370c21d89811a3e 0x391e30d877b0e7e 0x3c7e323864312a5 0xf747d88e471919) (w 0xce2646cbc3044a 0x216a723c101047a 0x1a947284f619b86 0x10b425d877c9ca3)) (q (w 0x3d543c086228977 0x352c1aa477d885a 0x2eb47aa810b0f02 0x38f26a5c38f085a) (w 0x14dc03689671b2e 0x29f47b8843a9c7b 0x3dbe29b806d145e 0x58a7bfc03f07fd))) (q (q (w 0x14340508067171a 0xf161e383c515ce 0x8025c6c1df1b55 0x394a7dac65d15ce) (w 0x13ac2884e538be2 0x35845a84fb78a86 0x20342634d618226 0x1a1c40544c78f82)) (q (w 0x37cc2854fb98d1e 0x124c2a18cee9f77 0x184a249c1f1174a 0xdc42ad4cef8d42) (w 0xc1c5a84fbd8a5e 0x34b62c78d2c9f7f 0x11c27e0cabb0685 0x90c56e4fc38aee)))) (q (q (q (w 0x3f161a08343048a 0x23f47e3c31108f1 0x365c4cc4fc990fa 0xc446468a6b1f97) (w 0x29ac4764fcd871e 0x3c627e6c39d1f9a 0x365c4814f1999f6 0xe5c1c78c8d1e32)) (q (w 0x226a78ccfcd0622 0x3c6406b8fcf86f6 0x3f2a78cc39d1f9a 0xe3c4768311191a) (w 0x365c4aa4fcb873a 0xc647e6c6430c92 0x1f2464f8efc9fa3 0xc9c3024c9f992e))) (q (q (w 0x2ca407e8ce70e0a 0x2662193c4e5081a 0x259c6cb89810976 0xc6467d895911a2) (w 0x3a7a25dc38f1fa2 0x23f4215812917e2 0x278c19380a31596 0x356c3b385770d06)) (q (w 0x103439f8ba519ee 0x23dc48388b90c92 0x12ec47c88f31082 0xe841cb838f1f62) (w 0x23b2193cf19073e 0xe7419384bb99f6 0x2fc667d8992864f 0x365c7bb4327864e)))))) (q (q (q (q (q (w 0x3bf61c78311191a 0x3f3a78cc06d1505 0xe7477e80d714d6 0x3f2c1938fb1087a) (w 0x3f2e18c8e3c9dfb 0x210c45c4fcf871e 0x2f0c1cb8fcf1fa7 0xc9c7d8839d0976)) (q (w 0x3f2c5e144bb9dfa 0x12ec44788e71202 0xe741cb838f064e 0x33ec4834327844a) (w 0x2a1443b44bb872e 0x1354198821d0cba 0x3ec4498d93110a 0x21f41be88791dfb))) (q (q (w 0xc9c1cb8225111e 0x122624483389f9f 0x37407380f919ce 0x103459485790ace) (w 0xc447e688f7135e 0x347a4d7c84111f2 0x161c69b842b1b2e 0x241426a83110bae)) (q (w 0x177268fc53706fa 0x1b1c2db86f31646 0x37434b8f750136 0x16042bf8b391896) (w 0x135429b8d1f0aba 0x241470f8fc70ef6 0x26bc4804b2386fa 0x1ca41be8fc91646)))) (q (q (q (w 0x255c6ca88ce935f 0x23342f1877c9647 0xe3c4b38d97118e 0xe3c7e888c10632) (w 0x8741bf88a48efb 0x1df407d8d930662 0x26bc71e88ce8efb 0x347e18c838f072e)) (q (w 0x8746cac37f1161 0x347c07d8e3d0662 0x26bc3be8319071e 0xe3c1cb83271f9e) (w 0x352c4c7477d844a 0x1c044b38d9712f6 0xc641c780fb0656 0x347c71e89529a3f))) (q (q (w 0xc643be89911196 0xe5c1938fcf135e 0x24023bec225071e 0x3f3c4d7877d1fa6) (w 0xc9c1cb838f044a 0x1974542889a8efb 0x237426a8331043a 0x26be47580fb1b26)) (q (w 0x1df47278fa7116e 0xc9c1ce82250ef6 0x440048882864f 0x20c419384b68efb) (w 0x347e44a88871102 0x194c78083c51b2d 0x323467d88711332 0x23426a5c3191786))))) (q (q (q (q (w 0x3c066a58e4f99f6 0x14dc71e865d0789 0x364c67d895910e2 0x2f0c18c8f0101f6) (w 0x24345c98e3a878b 0x3bec092812107b2 0x33ec4cc8df71b2e 0x1dec1ee8311191a)) (q (w 0x210a646ce4f1786 0xf146468e3d93ce 0xf1668f822517e2 0x323659a829b1c85) (w 0x22446468d7d1109 0xf8c35a82d71e7e 0x21f443b874b0f0a 0x1dec1ee837d070e))) (q (q (w 0x3bf41124d1f9126 0x223c68f8d7d90f2 0x347e1e28327044a 0x140a77dc3871161) (w 0x3e5469a81810306 0x24fc08c8f250992 0x6f443587c1101a 0x52c75f826a8303)) (q (w 0x9547908df701fe 0xb5c16c8181132e 0xfa41f183e51b86 0x1dec1ee83111df6) (w 0x265a0c0c7630b72 0x3c5410e86fd1f76 0xcc419581cd037a 0x3ec1f183e51646)))) (q (q (q (w 0x604467886b1bd6 0x8941e28d1f1bd6 0x30cc3774181864e 0x1ad459d86f28993) (w 0x17742bf85870f12 0xf9416b81b9153a 0x140e26a853707c6 0x22a43a58f7d0f0d)) (q (w 0x10346f5889d1142 0x2ca40c18b369647 0x3e46554b3b881a 0x1eec2238ef7098e) (w 0x323416c8f0f0866 0x6f40e6840d0c92 0xe1c6e18b228867 0x2cec7b0843306fa))) (q (q (w 0x37ac2dc877b07ba 0x37da591c6490e52 0x10c47bb8bad0216 0x3c3c3a587ff1e4a) (w 0x370c16c894f1ed2 0x1dec1ee884f1f26 0x35ba619c3110ec6 0x2a7429b84d50afe)) (q (w 0x6e45918c331957 0x37ac1f183e505ae 0x37477f87849647 0x4a4285815f056e) (w 0x2cec46384330a66 0x16e40dc81cd037a 0xf9420688391bd6 0xfc11f4c3387c6))))))) (q (q (q (q (q (q (w 0x2a145c68e491f6a 0x135432e806d1ede 0x20ec61988c10a6e 0xadc7684b239646) (w 0x7340de85030f0a 0x364c110821d0dfa 0xcac1f183e51b12 0x2c8c281c0fb1b4a)) (q (w 0xf1419382250302 0x52c4d841819a3e 0x2c8e1888f211bee 0x263c7bd811912a5) (w 0x370c1f182d71646 0x264419388650ec6 0x8941e28d1f0302 0x142a08cc3dd0ef6))) (q (q (w 0x1e1415b8f0f1cd2 0xf9437e81cd037a 0x3ec6d2832b07c6 0x24dc43181191196) (w 0x4660c0832712ca 0x20c44408887096d 0xa4c7944181912a 0x2b1c2f1864307c6)) (q (w 0x21dc3a583070fca 0x6041be838710fa 0x60643d81811afa 0x226a149c56519c1) (w 0x23721e2c9af1c2a 0x20fc30d8c8d1ef6 0xc3c1868c92896f 0x12dc35f8f9115a2)))) (q (q (q (w 0x6f404787c3104e 0xfa41f183e5056e 0x236441e88df0ef6 0x1d2c1e288b711d6) (w 0x23b44d780eb11aa 0x8d46f242b799f6 0x1b472286ed1c92 0x192447488dd09aa)) (q (w 0x1ad415b86410c86 0x26bc45b88eb107e 0x1d2c3c28cfb11da 0x23b44d780eb11aa) (w 0x4640c0822519f6 0x80424642b7864e 0x19740368f710312 0x32344ac8f570a6e))) (q (q (w 0x1c121e2c2d710e2 0x166c20b84e50612 0x1afc23785e515a2 0x16e43c38587078a) (w 0x1a3430043c59286 0x123637c8d350826 0x209c24683c50f09 0x1f1c04787c3102a)) (q (w 0xf9446882d9037a 0x1fec1f480c707c6 0xf1667d89431bd6 0x7340de8b250a15) (w 0x37ac3fd83e307ca 0x28fa1e2c3c5096f 0x101c4c08b370306 0x1b45178e49086a))))) (q (q (q (q (w 0x33ec4cc89590a6e 0x1904321864907ca 0x6041128bc3078a 0xf1615b83270232) (w 0x2afc2cdc37d1209 0x14dc03681630216 0xf9464681b912ae 0x24fc06388cf07c6)) (q (w 0x10ca413c96d10d6 0xf8c219c3e51676 0x3afa4d7c96d10d6 0x6e413a816501fe) (w 0x14dc1f183e505ae 0x233a517c06d0caa 0x255c5178b2393da 0x16e44138997135e))) (q (q (w 0xf1415b8181044a 0x2c8a413c3270232 0xadc41388b1070e 0x15fc5ab4827878a) (w 0xb5c0dc8a9d135f 0x10ca517c3e307ca 0x10ce1f187fb1bd6 0x14cc2938c4f1ed1)) (q (w 0x12343c38f670b0e 0xa4446089230872 0x190c6f587fb0c36 0xb640dc81bd1956) (w 0xf8c1f283e905ae 0x1d2c3f2448d8a06 0x140c7b48a028a07 0x135429b8a2e8fcb)))) (q (q (q (w 0x10cc24687e50cba 0x4640c082250b72 0x209c1e282b7064e 0x60615b8327096e) (w 0x39cc3c2861f18f1 0x6f478787cf157e 0x1d2c1f183e505b2 0x240428182b7860e)) (q (w 0x264c4b2886306fa 0xc9c08c88e719f6 0x31c46543c58302 0x24dc4318327078a) (w 0x60408c88e712ca 0xe1c4f688ca864f 0xc9c4568cfb1326 0x4660c0811911ce))) (q (q (w 0x33ba0c0c65d1e31 0x37444f843278836 0x3f410d8330878b 0x84c6d24433878a) (w 0x8947c18f4910f2 0x12367d881191126 0x12de3aa857f197d 0x26044ac87eb1331)) (q (w 0xc644b38fcb1b2e 0x33ec1c788ed120e 0x12345e18397073a 0x3e5c5644503844a) (w 0x352c468461f81f6 0xf9416c8f0f0c3e 0x140c246822507c6 0x1f3e67d886f12e2)))))) (q (q (q (q (q (w 0x234416b823704e9 0x25c428180c707c6 0x1b467d886f1286 0x12345e181190cb2) (w 0x1f9667d87cf11da 0x25dc71d80ff1999 0x1cac11b83130672 0x23b43f280c711a2)) (q (w 0x2f0c24681190f9e 0x21bc4a189710a06 0xa441c58cfb10e2 0x3ec56440c787ba) (w 0x8cc60287cf880e 0xdec46847e58cb2 0x326478247e58fca 0x1f94483874b0f0a))) (q (q (w 0x22cc1f183e5015e 0x31c67d897110de 0x31e5e181190a06 0x16047bc86591729) (w 0x1a7c4e18757197e 0x22c41bf89048a07 0x20ec0368f088fcb 0x157459b8da5118e)) (q (w 0x14dc3ab837d0ef2 0x3e0c1c447eb8426 0xb1c15184070fd6 0x1bb437b86110c1e) (w 0x1a7c26a86571386 0x28fa151c72707ba 0x10ec07d8461080e 0xc641be8d97119e)))) (q (q (q (w 0xe742cc88eb12fe 0x1ec2163c06d071e 0x7340de82d90c3e 0x25b443583e507c6) (w 0xdf44678d950b33 0xa8c32d8537058e 0x12341128119018e 0x233c11b8c40858f)) (q (w 0xe5c036865b0b32 0xe1c4f388ce8b33 0xb1c48285991162 0x123408c82250546) (w 0x1ab41c442a3818e 0xf742818f830cb2 0xa8c0638119044a 0x1adc1238624858f))) (q (q (w 0x265c3f186471be6 0x1c04181862d000e 0x201c203840f0dfa 0xcac2bc85670426) (w 0x27b46d2861f1592 0x24fc07d8b811b12 0x9d2003c96d10d6 0x328a281cc1d1e22)) (q (w 0xce42728bff01ba 0x23ac6e1831112fe 0x193c4cb82b70d6e 0xb5c16c8c890a06) (w 0xf8c3c3878507d2 0x22c448283970e96 0x233c11b838706fa 0x21ac4b68957000e))))) (q (q (q (q (w 0xf7415182c7127e 0x1c9c24682250ef6 0x1842003c119018e 0xa8e64080c79a52) (w 0x230a125c24b0421 0xb7428587ed0c3e 0x51c1d0839f0156 0x3bc1f283eb195a)) (q (w 0x1f5446742b78392 0x72465683e512da 0x22da163c0ef1942 0x233216ec39d128a) (w 0x2c0465f88cb1886 0x61c14e82990aba 0x1f5214ec0ef030a 0x32b41f28a111642))) (q (q (w 0xfa60778ca10392 0x140e0558c8d0f51 0x4743e9816f1671 0x33c1f488c30f86) (w 0xb7418c8197053a 0xe841cf80ab058e 0x51c085838f073a 0xadc1f283eb195a)) (q (w 0xd840e480ef1e66 0x1f82067c37d0eae 0x23f428185e30c86 0x2adc28589011206) (w 0x3e0c7ca83111bee 0xe841cf80d70156 0x241447c810b071e 0xfac65681471942)))) (q (q (q (w 0x3bc6428f3307ca 0x1ca406782250392 0xc3413e8ac681af 0xadc1f488b882df) (w 0x33e06b80cf190a 0x15e46518549030d 0x8c281841881af 0x26041208a3f0c52)) (q (w 0x365c55b83551332 0x1fe43eb80d70a16 0x2ac4768c7f0f8e 0xe3c1ce83a1073e) (w 0x32b40a389710216 0x33ec79983e507d6 0x35e06781c901de 0x25c20cbcce70c09))) (q (q (w 0x35a14ecc970e7e 0x2c0206bc3610626 0x2ac5b342b79f16 0xadc6a78ccf07d6) (w 0x284456483030052 0x23444a180f51602 0x33ec067829d10de 0x1a4c1d0839f01ae)) (q (w 0x33e34980cf0976 0x35e2bb8413175d 0x278a15bc587186d 0xb1e6ad8dbf01ae) (w 0xb764df86fb140d 0xa22186c68f0ed9 0x2e5c3cc439f8cf6 0xfa62bb830c8743))))))))) (q (q (q (q (q (q (q (q (w 0x12ee497885b13c5 0x5e2281c72b188d 0x75c65241798ab2 0x2ada30fc9610b33) (w 0x2b9c5f14629825e 0x1e642d58e208c5b 0x34dc4ae46938f36 0x12ea35bc4af0d5b)) (q (w 0x64c65844bb92ba 0x1ea60d08f468327 0x1ada3e9c5071e15 0x64c57e46b78962) (w 0x6bc2ac85b28fab 0x1d443ae89068fc3 0x26047b588c68fd7 0x209e3f58aa90fdb))) (q (q (w 0x14aa4a2c37d1315 0x106c29f8439161a 0x2cf430886130e3e 0x1cac11b86591c1a) (w 0x264a4bbc4750272 0x1cc44bb8a0786fa 0x17cc12d8c8692ef 0x334c16b86cd0d92)) (q (w 0xe3c66183eb1dc6 0xdf432c8e5305ba 0x281c189872b046e 0xb744a281d712ee) (w 0x13142228e6292ef 0x2034342859f0b82 0x1f044f1850b102a 0x51c64580ab0f8e)))) (q (q (q (w 0x11160eb80cf07d6 0x1116222856b14ad 0xe6416e894512ee 0x2e9c62a49778736) (w 0x1b1432c8d1d05ae 0x32e446583eb0b5a 0x11140eb879b0f32 0x33c4bb88d11192)) (q (w 0xe6439882dd071e 0x3ac47644458736 0x3ac650844481d7 0x2a1c2df40eb85ba) (w 0x16b43628c4b0d4a 0x1ca43cd87990b0e 0x23fc48388b903ae 0x209c3f5873101d6))) (q (q (w 0x32b2075c38f05ba 0x3aa222c85f03ae 0x209c222861f01de 0x3ae1c782dd0fda) (w 0x11164ce859b119d 0x39da075c2dd01d6 0x25140eb838f0632 0xad43ea459b85ba)) (q (w 0x75c2d880a307d6 0x166c46188391192 0x306416e87eb0676 0x3bc1c780cf0632) (w 0x16c62c387fc8b37 0x1fac47f861f8f36 0xb741c787ed0b36 0x15bc0c3459b8e66))))) (q (q (q (q (w 0x3ac2cd84448fab 0x3ae1c782dd104e 0x26041c78aa91315 0x32344c9444585ba) (w 0x9d44ac850b0cb2 0x28c02f8f8707d6 0x26644868ae71e96 0x3804098812f1f32)) (q (w 0x21bc55b8d971012 0xc44398897110e2 0x26041c7859b933a 0x11140eb82dd11da) (w 0x3ac1c983950722 0x30a222c2dd11a2 0x2b9c03d805f09a6 0x4bc4868f990372))) (q (q (w 0x2024700859b0262 0xc443988871156e 0xe541c9838f133a 0x23b43ad87591986) (w 0x260422282dd0722 0x1ee07582dd11a2 0x23940eb896f0f35 0x33c27b8aa90e62)) (q (w 0x8d46f18338888b 0x2024085812f1952 0x1ca427b8731156e 0x134e18880cf1832) (w 0x11122cdc0171f49 0x7241c7839109a6 0x134e27384fe888b 0x2aa446487310c3d)))) (q (q (q (w 0x11141c780cf09ee 0x29e2222c07b01d6 0x3a443f6c6a50b02 0x1ff44bc48279baa) (w 0x1e642c386c5104e 0x1ccc39484f70f36 0x231c471897f019e 0xe441c7807b088a)) (q (w 0x44c799407b81d6 0x111616e88ed01d7 0x3ccc188838f1969 0xb7446884450e66) (w 0x120c2cd444580f6 0x1b143f68c708907 0x37542c38c3711d6 0x13dc1c7879b0f32))) (q (q (w 0x10522cdc0cf0e52 0x157459c48278b02 0x23ac638869714f2 0x1ac0058de6928b) (w 0x68c29e81770142 0x1b7436685db0bae 0x156c3bc879d0dbe 0x25142bf84b70b46)) (q (w 0x23ac077837d104e 0x1c543948139107e 0x3ac283872f0876 0x166c06784f7071e) (w 0x19ec16686d68b37 0x139463788e48cf7 0xdf463788fe904f 0x166c413839109ca)))))) (q (q (q (q (q (w 0x3cf418883588b37 0x13dc1c7879b0b0e 0x166e2cd8733019e 0x3152075c0eb00f5) (w 0xd623f6c6c50fda 0x42c46787ed0e1e 0x1e6c3cc85870a26 0x13dc272838f1baa)) (q (w 0x3ac45b8733019e 0x3ae03d84450b36 0x166c0758c6f1191 0x1ee03d84e5088a) (w 0x2ada075c39111d9 0x1ad461844458216 0x23fc1c888e48b37 0x209e693807a8fdb))) (q (q (w 0x23b24a2c2dd11da 0xe3c554496f93be 0x2d9a4bbc2dd1302 0xad40c98a079b5a) (w 0x28be19583eb0602 0x33c4bb898b03ae 0x25c4437807b01ea 0x281a4bbc33b05ba)) (q (w 0xcac4e38301056a 0xb744b8886f019e 0x3d427287a90392 0x1ec4a2833b12ee) (w 0x251669388ec8f53 0xb743d48a050fd5 0x23923d4c07b01ea 0x13dc554807b1a4e)))) (q (q (q (w 0x1fae1c780cf0f52 0x25de07a80cf145d 0x2aa44b0885f00f6 0xe3c06787a909ee) (w 0x25da3d4c7eb0676 0x209c03d8cad194a 0x349c4bb47a98f52 0x1ea44ae885b00f6)) (q (w 0x12c469b47a98392 0x1f4c4bb87eb895e 0x1ea403d87d39a4e 0x349c469407b8392) (w 0x242416e89a106fa 0x1ec06788ef0722 0x62c052811c8f53 0x3bc0e48f33030e))) (q (q (w 0xcec03d80cf12ea 0x1ea43bc855d028e 0xdf448481c90726 0xb744d080ef09ee) (w 0x175a052c07b019e 0x39944ad411d89aa 0x1a0434f89951846 0x2c544cf86971d5a)) (q (w 0x33c16e807b1342 0x260c05287770727 0x33c16e89a101de 0x111459840a580f6) (w 0x1ec0678983071e 0x26343d480ef0622 0x296067807b014a 0x268427b8b530ef1))))) (q (q (q (q (w 0x29446980f505ba 0xe4a222c0cf00f6 0x1a5c3528e310afe 0x26844c68445133e) (w 0x234c07a898305ba 0xe4e03d80cf014a 0x21cc1c981d712ed 0x234c3d4833b12ea)) (q (w 0x29603d80cf014a 0x2a7c10e87bf1211 0x234c16e89a11602 0x1c9c4ca807b019e) (w 0x33c16e89a10e52 0x2ce2052c0a500f6 0x1116052839381de 0x51c51f805512d5))) (q (q (w 0x2ca44ad84d50cba 0xc442838d970876 0x15bc4c68d1d132a 0x23bc4cf84450aba) (w 0x3bc1be89090722 0xb744d0838f0392 0x1116052807b019e 0x1f4a3d4c21d1601)) (q (w 0x1ec22288d30392 0x1bb203dc0a5019e 0xd5a052c6a10cae 0x74c4bd40cf8792) (w 0x11160cf859c83a7 0x364a03dc07b07c9 0x20542ce47bf81ea 0x1da47e187668b3b)))) (q (q (q (w 0x356c37c85e30bd2 0x13542d38e928fa7 0x189433781fe904f 0x2a2428241ff94b2) (w 0x25de324840d1cc6 0x26424e3c1a707a5 0x281e7268c590d2e 0x28be27785ad1f79)) (q (w 0x235252bc9df11d5 0x2392544c2ff0602 0x3ea42944a9d93be 0x1ee0e4807a962b) (w 0x156a0e4c6a51f01 0x35542bf84ef06de 0x33a45548507079a 0xdbe0e487310b4e))) (q (q (w 0x14bc39184ef0905 0xf4c41381b10872 0x3a240e4836f138e 0x1cc461482d319d2) (w 0x2bd21b7caa90b4e 0x114c21c4aa98cba 0x360c0bb44538a5e 0x2c5658a852e9643)) (q (w 0x2c8e08584e30a5d 0x1a4e3998bc10d25 0x283a592c4d915bd 0x1c1c58a4b3181de) (w 0x1ca44c04b158e1a 0x331c4684b3b918e 0xacc1f14b579f42 0x263c39588cc96cf))))))) (q (q (q (q (q (q (w 0x266439488cc971b 0x17c1188040972b 0x316c34b88b080bf 0x169c58a469d8d3a) (w 0x157c27d8196962b 0x8846c341978ad6 0x157e3a88cbe89f7 0x9b25d3c79513a1)) (q (w 0x9546bd4bc38456 0x1e8e18e87a297c7 0x1bda241c41b0905 0xe8450f4bff8d42) (w 0xf8a1d0c7330eba 0x1b0260cc39905b2 0xd5a60ec4b31cb6 0x191c3134c238622))) (q (q (w 0x3b8403b4c33885a 0x1c747004c4183ca 0x30fc0f48a1d0d26 0x196413a4c4f85ea) (w 0x142a637c23718b7 0x63c1f182b1052a 0xac63a2876706ca 0x156a285c6090e49)) (q (w 0x1d6469746098eb6 0x3206516890098f3 0x1db2642c1a50269 0x22744808c878d16) (w 0x38e2649c7690e8a 0xcc6a24ca18622 0xb9468a826a9957 0x18a618886289963)))) (q (q (q (w 0x2bf41fc88151355 0x68405989e30f8e 0x329424586fb0e82 0x1db43b48a230b86) (w 0xad46568b7f1ab6 0x75c2ba8ba51966 0xd409b8c02856b 0x194c57149ab8016)) (q (w 0x19645004ae38e66 0x2bf61268d9c9403 0x32ce2d1857f13a1 0x144c288811718cd) (w 0x11d424086b298cf 0x331e32c891c996b 0x1e12666c72f1ae5 0xae61d483650572))) (q (q (w 0xea61b682cb050d 0x2e72667c0ef1c6d 0x2f025cec4f70ea2 0x338639983571722) (w 0x1cac4ecc31113b1 0x30a62d18c2899df 0x2d743b68571100d 0xd9c0cd87869a2b)) (q (w 0x1ccc067419b8756 0x1e1424983e2819f 0x1bd21d5c73f1712 0x15ec61d449389b2) (w 0x34a63a08e1a9a3f 0x35846988ebd0a2d 0xe9c49a4d2f8226 0x35163648e06926b))))) (q (q (q (q (w 0x19fa6a5c7450e09 0x35563cc8d4f8596 0x2772671c74b19c5 0x1d643684d6f843a) (w 0x52406a8d0c8da3 0x341168cc89a1b 0x2a6c5d3820c9ae7 0xd040ce811a841b)) (q (w 0x317c7d6411b868a 0x13ae27684eb1812 0x1f2a5d3cadb07e5 0xd9c563816902d6) (w 0x48c29547cb8e96 0x3a9c6cb4d7b89e2 0x12842144d7d8ca6 0x196c64744a18072))) (q (q (w 0x2d741f48d9a991f 0x1d046ad8dae9b0f 0x36563b6868b0ed2 0x366e036865504e1) (w 0x34ba6cec0e11f35 0x3a697c647085a 0x3e3a6d6c6950d42 0x63c15980af1b46)) (q (w 0x3a741f2834106ca 0x1d140c7c391060e 0x3b026d1c96910ce 0x36be18d824d1f3a) (w 0x370e71d8229105d 0x15b41bd8a671205 0x321e64388ae9ba3 0x224415ac2b513a9)))) (q (q (q (w 0xe3c16b83e69bab 0xf9e39988091b5e 0xf241d081790f35 0x1c246e887330716) (w 0xc441f3882f19ba 0x5e648d899903a2 0x4845528dd10715 0x263a0bcc99902f2)) (q (w 0x5e411b822f190e 0x26646ea89990aea 0x1ec44841799236 0x93475489968743) (w 0x38ec3998dc3105e 0xc4476080670e52 0x10ec22f853887cf 0x5ec2ac852e990f))) (q (q (w 0x13c429a80db0872 0x29fc13080bf190e 0xdf44ec8d0702b6 0x3fc644812110c2) (w 0x38ec049806707ce 0x1ca427b83a11d82 0xc444cd873302f2 0x240a0bcc91b0b72)) (q (w 0x246c0bc837d1e0e 0xe8415a89988743 0x5e43bd80771122 0x1a0bcc91b0b72) (w 0xf9e48d83a180f6 0x2bf44174c879336 0x8bc04980671912 0x321c1888ec11c76)))))) (q (q (q (q (q (w 0xe2c48d807b1122 0x3746e18338905f 0x3f1c090897d1672 0x15ec41783c9154a) (w 0x1ec4488c870622 0x2f52417c91b1332 0x2b9c3794bd581fe 0x32cc74786970d8a)) (q (w 0x1a4c26d809303ca 0x20bc3a889970392 0x321c0bc898710d2 0x20be48d807b1122) (w 0x370e21d8f4d132d 0x3b046e18d4d12a9 0x1ec4488c870622 0xc944178b95171a))) (q (q (w 0x15ec27e4dc39236 0x370c29b8955081a 0x5e44c3897d09ca 0x2e545c6807b1122) (w 0x370e48d8325105e 0x20bc6e181291629 0x261c643807b1122 0x26620bcc91b02f2)) (q (w 0x15ec649482f8706 0x321e1ba8902962b 0x263c6e1c68b115d 0x20bc0bc4dd1845e) (w 0x5e60bc8c8719e2 0x1aea417c56f1699 0x1f043d2859f075a 0x121c20c87f70f8a)))) (q (q (q (w 0x110c05681110046 0x322c5ad85bf105e 0x3bc0a381411466 0x2ecc61240238ade) (w 0x29a445743ad904e 0xe0c4cc87450702 0x3a3a243c3751206 0x274435086950b46)) (q (w 0x21a41f78a9b041a 0x17342d58ba6841b 0xfcc37385da8d77 0x1aec3ce86cd143a) (w 0x1b7c53d46bb841a 0x17642eb879d07e2 0x1a8434a8e8e87e3 0x168c2d58adb17c2))) (q (q (w 0x836434820d07e2 0x136c54d83d707e5 0x2b6c70443d78bba 0x27341eb85ab16be) (w 0x836434820d1766 0x2e821f8c7131cad 0x121c4c7820d0ba6 0x26641ba89030e8a)) (q (w 0x286c4ff47c58706 0x15ec43487c51536 0x1d144c38487131e 0xe0c4cc83751206) (w 0x1d14434820d0d76 0xdd448183831332 0x8364c38487131e 0x2d446628b5d193d))))) (q (q (q (q (w 0xc1c5d2857d0ad2 0x8344cd83a70e8a 0x240c0bc88e91276 0x22bc1c1899906ea) (w 0x26643a28b7d0702 0x8361ba89030706 0x26641ba8b7f1205 0x39544c744878706)) (q (w 0x20142be8ba48ad3 0x1e1456382b904fe 0x24ec5c485950e8a 0xe0445783a7060e) (w 0xdd448183831332 0x3ca2cac17911d2 0x19642b446bb90d2 0x79c3a283f30d76))) (q (q (w 0x16544cd82f50af6 0xe0c4cc8381115e 0x83444883751206 0xf5a2b4c487130e) (w 0x5b440843d78b4e 0xd9c5c4878504fe 0x1d14563819b0572 0x14cc1eb899b074e)) (q (w 0x261c0f3856912fa 0x21a41068891090e 0x23a41838381115e 0x240c1c1899902f2) (w 0x5020cdc99706ea 0x200a088c1110376 0x5ac069420d8d02 0xf5e3a589ea81a7)))) (q (q (q (w 0x5e447489fb1205 0x23a2243c19b1236 0x66c48d81791696 0xf9e0cd83e68ad3) (w 0xf9c4cd855f132d 0x23a44818da31332 0x16560cd891b02f2 0x1e7416085c71ccd)) (q (w 0x35cc33f83a9050e 0x265c35dc5f10d8a 0x15fc74783870eee 0x266c27b8e8b0b2a) (w 0x368c5ca899907ce 0x66c48d817911d2 0x240c2438987064a 0x255426a8aa88b2b))) (q (q (w 0x15fc74784fd081a 0x3ebc4aa47c58aba 0x14dc08e47f78c92 0x33b42bc89d2823b) (w 0x103407c81f509fa 0x4744aa89771f3e 0x1fdc1a18341022a 0x1a5c74785410b46)) (q (w 0x25f427287c514f2 0x265c1b781c90876 0x263c08c899b09ee 0x261c03d88910b2a) (w 0x25a449d8867090e 0x2e544cc8391060e 0x5e447489031b46 0x476192819b1236)))))))) (q (q (q (q (q (q (w 0x7243e284e512f9 0x266c27b8a7906de 0x5e40cd891b0232 0x1aec74741c98bfa) (w 0x266c27b83870b02 0x263c1f38d1d096e 0x1a041928b950392 0x240c6d18999023a)) (q (w 0x66c48d817911d2 0x4764cb89030ad2 0x261a0e4c5f10971 0x240c1c8811d13aa) (w 0x66c48d817911d2 0x5e62b6876c823b 0xce41bd8dc31719 0x66e08e8313064a))) (q (q (w 0x3740cd82371ba1 0x66e2bd8c3b0eda 0x3d021b7c7bd1051 0x377208ec11d0336) (w 0xfac0ce80ab0042 0x75c0a0814707ca 0x2ae19583030662 0x2aa0cdc11d1e55)) (q (w 0x13944d640ab81da 0x11dc59280c6833b 0xfcc36d8b991792 0x4845298ee1187e) (w 0x1a7c32c86ef0e4e 0x9345e143e785ea 0x12de0308dee890f 0x2bfc7708e6b1d81)))) (q (q (q (w 0x15a617a8c3f0e66 0x197437a8ddb1649 0x2ef22cac4d9012a 0x13ec40346bb8a6a) (w 0x1f161e28d868f7b 0x3f456480290661 0x3b840a88a528053 0x1fde1198ec282a3)) (q (w 0x1e6a054c0a90895 0x20463998751077e 0x4a435d8a531dc1 0x1ea44c7482980da) (w 0x219e08e88cd1122 0x224408e8b011199 0x28742d28cb69277 0x1aa416880a11d1e))) (q (q (w 0x28f41368e290ce6 0x21a426a865d0dea 0x265c174819b130e 0x219c457893b0426) (w 0x263c3df895517fa 0x1ec48d811d119a 0x349c47448679122 0x66c4c38869189e)) (q (w 0x1ec48d811d119a 0x33ec4cd48919122 0x265c7a489991122 0x219e433819b130e) (w 0x1a7c4e18a3d0545 0x84c49d42a38e4e 0xb4c36d486790ce 0x4744f388cc9123))))) (q (q (q (q (w 0x1b7c28685da9277 0x15fc2d18c290d9a 0x24ee49d890292d3 0x25f608e89ed1199) (w 0x263c4aa8fcd1eb5 0x3a3c2c08e8b1542 0xf243af81e51966 0x219c43486930632)) (q (w 0x66c4c380fb0eae 0x23a20cdc11d119a 0x266c49d819b12fa 0x265c4338139000e) (w 0x3c3c60888c4800f 0xdfc457419b9b12 0x2332003c93b000e 0x2664349c11d184e))) (q (q (w 0x15f44e94007800e 0x3dc0728d950432 0x36fc6ad89df16b2 0x3f407487c48ebf) (w 0x36243e240e98656 0xde44f389028f8b 0x246c46686931332 0x20fa003c11d000e)) (q (w 0xe8445f411d9c3e 0x21d400980110012 0x2e7c751811d0766 0x14404b80910132) (w 0x380a08ec83f009e 0x1a4e41f800919b6 0x1a4c41d89e70239 0x7e433489d28d27)))) (q (q (q (w 0x383c71780f70816 0x2194428832f145a 0x9ac32c865d0426 0x215c02182f504e6) (w 0x2174436804d1096 0x2b1c39b80070e72 0xc041b3816d02d6 0x1a4c39988750e96)) (q (w 0x13c0288355071e 0x2192021c11d107e 0x21c44368e9b14d6 0x20ec51c88370706) (w 0x1ccc43a804d0086 0x10e41f80510d26 0x25c02183d91c3d 0x4741b086930e66))) (q (q (w 0x21c2021c83f0132 0x2dfc438411d86fa 0x441ba838311ea 0x24940fcc0130012) (w 0x19a600980090022 0x24940eb81f9108d 0x24008801303f3 0x3846b48ab08d27)) (q (w 0x70c0ea814301e2 0xd1415d86931076 0x24943be80430686 0x38600980090022) (w 0x20ec070813d13bd 0x4c3be80430d26 0x38409d89de81c3 0x38602180130efa)))))) (q (q (q (q (q (w 0x1df4004801103f1 0x386070883b0026 0x21c2078c731145d 0xe445cf837d056a) (w 0x26404b809107ca 0x3843be89250086 0x4c0088009117e 0x1cc429740e18cd2)) (q (w 0x384508883a8277 0x472070c0130efa 0xbfc41d86fd16fa 0x10c0708307173e) (w 0x4c0048011124a 0x2660488099012e 0x138c272813b10b9 0x56a070c053009e))) (q (q (w 0x161c07084ff01ba 0x22fc03b81ef0ffa 0x25c048804d009e 0x24492856f0132) (w 0x24633480130022 0x24404bc9ed1075 0x135468740918086 0x14dc2bd886d175e)) (q (w 0x1ec4198053009a 0x9ac19a815a8133 0x3a741f282d70372 0x441be88f50722) (w 0x1340098009009e 0x2192026c04300a2 0x37459b840d1e86 0x33c4507857b1ac6)))) (q (q (q (w 0x21c404c88510012 0x24403d8833009a 0x23d46788870809b 0x14642383750706) (w 0x4c0048011009a 0x240088050809b 0xe8443a40098026 0x20cc29985270b4e)) (q (w 0x13442e800900f6 0x25c0488053009e 0x159426940098086 0x4e17a8c008023) (w 0x35ba021c6950dd9 0x186c39d404d81ea 0x1463258006809f 0x10e2029c9b1000d))) (q (q (w 0x186c32f40918c36 0x26630d86da812f 0x1a070c61b0875 0x17d4003411d8bde) (w 0x4f630d85fa8277 0x1a0e1c61b040d 0x1b2400341d58c5e 0x81e30d89a283f3)) (q (w 0x1a15dc61b0da9 0x18ec00344398c6a 0x159631b80068877 0x96a2f7c639000d) (w 0x186c36b425b8c36 0x17ee30d884c8beb 0x1a317c651000d 0x1cdc00346358c9a))))) (q (q (q (w 0x18e632a80068c6f 0x1a31dc64f000d 0x186c079464b8ca6 0x193639a800681e7) (w 0x1a327c72f000d 0x95400346338c66 0x17de2fb800684ab 0x1a328c6c3000d)) (q (w 0x1b2c00346538d9e 0x10d621a80068cab 0x1a127c24f000d 0x94c00346318c62) (w 0x96612c800684a7 0x1a32fcb07000d 0x2dac003466995d2 0x1b0e51b80068d27))) (q (w 0x1a364cbe5000d 0x2e4c00346cb8da6 0x1b4e62280068d9f 0x1a36acad3000d) (w 0x29b400346d799ca 0x1cbe57680068db7 0x39acba3000d 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1884262),(4,135),(7,128657491853445),(8,8389353492),(9,1085497267938001089),(11,128657491853459),(12,128657491853475),(13,131952268165252),(15,29139474128901),(17,2028481146727571517225895628840966),(20,434181),(21,454903697558937605),(22,552186244958834735082623836293),(33,8892402629447505453264),(38,454893802491322393),(39,1144050109400924263),(40,132506789388390),(41,1085468127322505318),(44,328780366661976081),(45,1188963496839159812),(46,1188989885118226436),(47,7231902881003271716997),(50,8523368657784583823493),(55,900803498022609028),(59,139653010686105),(61,532505),(71,14942214005766452543494),(72,13423403111),(75,1080992018976014439),(76,1144045712696524903),(78,1107988324952621200),(79,15905841277),(80,95668115996806),(82,8892402626147359760585),(83,17614238560734473457059873699915997190),(84,3837283095438648680465),(85,29319329115003569268006918),(99,73753182904656193365049544),(100,9371972879435638054948),(103,1148520721599053990),(105,32439284211731),(107,8389435469),(108,117658147291287),(111,77078245457959034073325640),(112,14362927207),(113,140200014782623),(116,37781809852299376220020742),(117,9297978736455878959163),(120,631424986016823653483358371992),(121,631422266376334271549273063527),(130,12080840853),(132,572010485164728400),(136,30238650343444),(140,125352848924696),(141,84023517550922875531362322),(142,15369789542),(143,66195256380948201331654803),(149,9076667379610173989008),(153,819742003801809042),(154,963857191877664914),(155,963870386419851410),(157,15772442726),(158,1053967672365301863),(159,680118862427136020),(168,8006756223334147629190),(170,109961968525449),(183,571991241496305699),(186,1026930677746540588),(188,8389492833),(192,1085478023263002777),(196,8191327264456200888467),(198,172881056776391677436787119654297764478982),(199,36876000985353735599742982),(201,34636696854548),(203,17282012708762353190986340546121875460),(205,1582191376817016094064033738792966),(206,55531511930953),(224,118477608307068424572575750),(225,1053967672365326439),(228,1139543212648341685),(233,8744783629308025028681),(234,135805726679142),(246,11073445941),(248,8523849836),(251,8412580045369557647398),(252,140203907735654),(254,69825498669118),(255,9774951978612027426485860510397357251030140633092),(256,127555161317512),(259,131956697014375),(261,9224480056517621768355),(262,130300651741276),(274,15033425985),(285,8892375604547783336099),(291,1324087980348203042),(292,1324114368627269666),(293,8338730058269066559651),(295,11208515686),(297,11745419366),(298,12282290278),(299,1044962120432017571),(300,100617059360870),(301,819750800901554279),(307,9002826357370356768855),(324,128654404575399),(327,128655344099495),(329,8389353540),(334,16912474191),(337,9335137996365948002480),(344,309508586273183539191775100934),(346,68725986828313),(347,122601385418777),(348,572024226845179951),(349,1144046262788374631),(355,309515538076279676476319727622),(366,1024025),(368,1085464828586475654),(376,1085498365838729361),(388,14499438109751106387972),(390,68725651382317),(400,986391134744920196),(401,5071211541165355067697820354396340),(403,8892375604549394178212),(406,454892702778368020),(423,8191322751510859112615),(426,104465886920854),(430,74356059173768195860537478),(437,549471593488007187),(439,3006729),(440,100065961246871),(457,6174728217),(463,131403183644839),(464,1040449),(465,119686534117683002794442758),(466,549500184615862322),(468,105014904578210),(469,4686036000755170156606),(470,77077913344504265040208006),(471,1582186424452580546205703156662278),(474,869299743993495686),(475,9371810715761507786807),(482,119988322805685195720671236),(490,1144019871287689398),(491,69825297080375),(495,8892235962721624113286),(499,5132046386344492276473436138791046),(500,8389238829),(504,140202968072382),(506,89070240825411),(509,117656267792451),(511,887298196832829572),(512,109412279795844),(513,950348591616016516),(514,1022406185653944452),(522,1139546511585804493),(524,11953940561512800755716),(529,125358017413317),(530,112163609419908),(531,125357748953220),(532,125358017388676),(535,38387305919409498479984711),(536,179227241021511),(537,14647012061240868618246),(538,118210990497894),(539,14362935495),(540,9076870068534930620518),(541,9076843043636752203878),(546,12913288357932669026327),(553,74357535124988017411506326),(568,269902968788186869195566759980),(569,9076622340864584392851),(572,968378385771675801),(573,11879063617),(574,986377388634980484),(575,1058434982672908420),(577,5071211541165355117245113843622066),(579,1044961019913699491),(580,604169449632310616287762726980),(582,83571407069208),(585,8892402627796157202577),(589,1085498367650930864),(592,15302434957),(597,486445941139251236),(602,1098978926540390548),(603,1044961019443748997),(604,1139543212245663925),(605,529870376669163829950157144080),(608,170157302175528129783450955514526300479494),(610,1513254010118275088),(611,237708971168674583382570696710),(612,596758434118992496539852357670),(617,6174760980),(622,1008921229187940496),(623,1080978823225868432),(624,1080987069898653840),(629,1393940871913751135490910928358373325824638980),(634,119861130453138),(635,16980598910),(636,468429892154064917),(637,119989614136321549866778630),(641,70126147164357730204156036),(644,1108016365720871078),(645,619044377583638984890678395045),(646,1013405584475758726),(659,999917878962077846),(662,631417430230437543553942159494),(676,1270060728543592475),(677,6107389972),(683,74357940935343790536409266),(687,1148557009375502556),(690,9076870068534930358374),(692,77077913200375331860717702),(708,2150175607069896720337866078683142),(709,9371954901322622836789),(712,5111702075203633499932525832765564),(713,572024229395415071),(714,9372031483411976028305),(715,8032096675049588280127517135863814),(716,53331616079897),(717,9408965512751395758175),(718,14757962765303624187934),(719,12913288357382577635358),(728,14966071361),(729,1008928926708973726),(730,1144037465621479582),(731,1144036915530088606),(758,11073413173),(759,1071984267951915110),(762,1080995317913337959),(763,15235047526),(765,100067035111527),(772,9408839397670125191322),(777,1062977070777794724),(780,8255144004),(783,9408965512751395643457),(788,968378385771700371),(790,596749970494485033661232152710),(791,132506789159014),(792,131404995551334),(793,135803042062438),(794,128108474212454),(795,16577388646),(796,15638012006),(797,15638241382),(798,1071983719337238694),(799,9076870067985174937766),(805,16175145062),(806,16577650790),(807,17114783846),(808,132507192090726),(809,140203773485158),(810,132507191599206),(815,1031442525658071142),(819,128106527227976),(820,1099008066819743846),(821,67076786675762),(826,1067479570826682530),(828,9408920463560983109806),(829,131957436235947),(830,75868766168444007664091299),(840,247607956756579826726766428164),(841,9408924972660584661094),(845,1139539913912131717),(846,139104127500332),(854,117654053052486),(855,1139543212379906244),(859,1753167),(861,7933005275836261277832),(862,9371761230047717007486),(863,1648378493627318318),(864,1648386740300103726),(865,77078245471463234409357414),(868,9408924959464767225958),(869,1148545463496335462),(871,134706349072486),(872,1148553160681832623),(873,1148547113166618726),(874,1148547663123529830),(875,8892402610752518905958),(876,499958389288804420),(877,7969961824275611672678),(919,58337423106461691351711846),(922,1148550411500175462),(943,37782658456577109549031430),(952,91813382119474),(967,9408969999860027023510),(974,140203706269886),(975,7674638256168789745804),(977,1108003718585311379),(978,14352044320389790793794),(979,14499438098204019703812),(980,55528894341145),(981,139653614968958),(982,118209782268051),(983,14794766178158820032578),(984,14610172612439680614406),(985,15089733908562725355524),(986,15089787958356128956422),(989,3252489),(990,17614319690372888063741562890643193862),(991,55530236583961),(992,14351918195407746891782),(993,14462598659850004201478),(994,37781809852299375884156932),(995,14794640053176776130566),(996,14499618272979467206722),(997,172876403707588198608537464232609346273284),(999,1613877),(1000,972865490711117969),(1001,4612149943620067672108),(1002,53328461643796),(1007,3252519),(1008,123160269340827),(1010,139104327516204),(1011,3219755),(1012,2150098839976533167854894152990724),(1013,712783),(1014,8264979114614571147327),(1015,4990069514885993046842529044037766),(1017,1148548761762881719),(1018,89070240825351),(1019,9335151505515361108141),(1020,3252549),(1021,4161200135),(1022,6510329921),(1023,3252551),(1024,1085473625820356761),(1025,69827377856604),(1026,33551602663466231138893870),(1027,14610298737421724516418),(1028,135252682399907),(1029,15053020595190753755202),(1032,1148557008100139191),(1035,89070240825423),(1037,99516876472364),(1038,486445941139087396),(1041,900808995714924616),(1042,774708206148550700),(1043,9408924968811555791008),(1044,7933005281335362920582),(1045,1144003375592931454),(1046,1026909785281298532),(1047,6510215193),(1057,102261359853621),(1060,963859390498111574),(1066,68726255485001),(1068,77077913371531361301766278),(1072,7969817698090406273160),(1089,729666712316706840),(1092,68726255525961),(1096,1144045712696983743),(1105,810737003167514676),(1107,123616244075262640916799494),(1119,864780198695960640),(1133,819744202422255670),(1136,69825498636310),(1146,837758600931737658),(1149,8389492813),(1158,1134996176338190460),(1161,9371783728250885775415),(1170,1008895386771816544),(1172,999917878961954963),(1173,112163609419925),(1174,1393944955634238029669111417706056277599240196),(1176,13221625997),(1178,571989591960494102),(1180,1024068),(1182,549494685379813411),(1184,7674638256168252833925),(1186,1135007169977425945),(1188,72845197015620544632070284),(1190,463922444504809545),(1199,1139539913710534820),(1201,9297974253752878801020),(1203,968378386040152217),(1204,5172640920948884664945691726127238),(1205,8560226109437932273733),(1207,1135007169977425940),(1209,999917878962077875),(1211,9335178535351072923668),(1234,53332421566496),(1235,423386197889835030),(1236,436896996973273119),(1237,529896674200265659208277532805),(1239,5132046386948807738447096249393328),(1241,900819442350571592),(1242,864796144299327633),(1243,14832083052),(1244,68725987065936),(1245,15906611325),(1246,1085498367919579309),(1247,1024122),(1248,8389492795),(1250,1085498367651094673),(1251,7084410014100092207265),(1252,11878801470),(1253,69823350890544),(1254,15905824890),(1255,138554237493452),(1257,2150158270771006118228631549427716),(1258,6510092350),(1259,12818587713),(1260,1099004215442186388),(1261,1148522920622325932),(1262,30240126828564),(1263,3691421716),(1264,3959857188),(1265,2150158270771006118235229424582662),(1266,434226),(1267,483381),(1268,109963645616181),(1270,450613),(1271,1148527868960636981),(1272,14647012050793696116740),(1273,9408740302525538148403),(1274,73753035317166412366160005),(1275,1107991623756079127),(1276,125236872338649382154235876181535344427014),(1277,53330676506679),(1278,1085497267937640593),(1279,1085497267937779857),(1280,1085493418237755565),(1281,109963242962999),(1282,3959857172),(1283,139104127500388),(1284,1085495064686436497),(1285,13221666898),(1286,1085498367650955457),(1287,8389320724),(1288,3557179417),(1289,1085495065156305060),(1290,55528894382125),(1291,1085495066498482340),(1292,96768030212135),(1294,1013416030708703366),(1295,1148520721598988442),(1296,11073396786),(1297,68725987065881),(1298,1031434827734499481),(1299,1049449226176331828),(1300,1085498367919587521),(1301,8301940162807540662408),(1302,56631627382820),(1304,1026920231916568620),(1305,6510116884),(1306,11878793260),(1309,7969808675497787416712),(1310,8892393620598513279152),(1311,5839028244),(1312,70126110225834137407783044),(1313,70126110063690805182267524),(1314,106114751643782),(1315,1044941228704391304),(1316,69822587350204539489927302),(1317,9076622340864248823952),(1318,105015240040582),(1319,104465886896278),(1320,9408974490263904247980),(1321,106115154436246),(1322,34088551882790),(1323,131953609580564),(1324,255045572327589054522597621764),(1325,574469467638996418572978274436),(1326,1148555359906439351),(1327,824255499839234184),(1328,135252212474006),(1329,8412580045369423429668),(1330,8389402644),(1331,8389361723),(1332,68727664844845),(1333,69827377799213),(1335,67103352950441143751065734),(1336,64987511238522682488291475),(1337,1148557009039958236),(1338,77078356138428424200396934),(1339,1139533862637666362),(1340,1148557009576886492),(1342,1044962119425228936),(1343,9335178535359596765316),(1344,1148518522240098454),(1345,1085495065693233288),(1346,1139543212446843053),(1347,1139548161054703709),(1348,102266795630643),(1349,1139543212245663908),(1350,968374537145335961),(1351,9003074085041173471428),(1352,1044961019913592968),(1353,132506520494216),(1354,1085495065290522760),(1355,74355948493304302486552710),(1356,1107991623756079254),(1357,1148524020670529670),(1358,1008906378532003860),(1359,3959857177),(1361,102816619552918),(1362,140200283398294),(1363,572024229395619902),(1364,9408979020804519493833),(1365,32439150084116),(1366,1148522920890466438),(1367,1148524020133937302),(1369,1062977070777671843),(1370,8523395679382683590806),(1371,968378385771675798),(1372,1044940128723001480),(1373,8389361715),(1374,1040457420286083208),(1375,69822948237334),(1376,131407210209416),(1377,1148550411701584047),(1378,69825297104947),(1379,571991241496346666),(1381,468414498119122961),(1382,6308945942),(1383,1008905833407463520),(1384,499958389490360388),(1386,1744450650320982405170890815881220),(1387,486445941273698340),(1388,631424986791640940076630130822),(1389,1085473624947933318),(1390,1582191373794443236556237485244420),(1391,1085497266528657584),(1392,9408924972660920205502),(1393,1148550411634622647),(1394,1103508916728832183),(1395,132503030710406),(1397,10805059646),(1399,9076811514592278274246),(1400,9076883580983483097286),(1401,9335137999664885596368),(1402,9408979020804519690448),(1403,8560226109437932511365),(1404,1004400035360940166),(1405,9003056068993060487301),(1406,824253850504642696),(1407,106115624018065),(1408,3557064729),(1409,563009334029361188),(1410,3691397127),(1412,684579032687542296),(1413,72539460291987127899766800),(1414,83015275585556),(1415,73753035317191153861034117),(1416,6494001601654664929431),(1417,1085497268139327681),(1418,125356809224317),(1419,10805059632),(1420,29140413874201),(1421,127557375934609),(1422,139650460008501),(1423,1144019866924359705),(1424,67103315980378607386345627),(1425,9076798001593163866135),(1426,1085497266058690705),(1427,55531511816212),(1428,55531176271892),(1429,468429891147431956),(1430,55531847360532),(1431,55531847360565),(1432,8389320729),(1433,7969961829224420925593),(1434,59380540940361),(1435,6174728260),(1436,6174728212),(1437,1103499564772147252),(1438,9003096605238333579428),(1439,139653614739582),(1440,6510092336),(1441,55529297059885),(1442,60480052568134),(1443,1144016568389640217),(1444,8892393620597171069104),(1447,609140252326830783960810979474),(1448,391847256133091353),(1449,14831493140),(1450,50581091942420),(1451,134698496720948),(1452,3691421732),(1453,8255143956),(1454,8389484589),(1456,55530840727605),(1457,68726725247027),(1458,1130507972357013670),(1459,35738289037351),(1460,1144046812140650596),(1462,57430728755275262650908809),(1463,864787346528338064),(1464,35738087776288),(1465,68726255214637),(1466,83018967040070),(1467,30240126844950),(1468,15905824860),(1469,1044945626281066649),(1470,8389607521),(1471,8389402683),(1472,753717),(1473,139650057355361),(1474,105014568083506),(1475,14351864145614343290884),(1476,69827377741886),(1477,53332421566534),(1479,1044945626281066641),(1480,132504641388689),(1483,131403183644834),(1484,1144045712361414830),(1485,68725651185684),(1486,1139548709467979829),(1490,8523849820),(1492,9003096601389707141321),(1493,1080989263283986477),(1494,5839044630),(1495,8389361732),(1496,13221470300),(1498,105565330604085),(1499,6174728245),(1500,131957100593356),(1501,56630687899670),(1503,963875879548092436),(1504,1148522920622030982),(1506,554626153516774707917492453380),(1507,563009333223661604),(1508,869299743725060230),(1509,8560284664479895593158),(1510,9076793500193768792262),(1511,98967120683154),(1512,887309743919513732),(1513,1107989974220161199),(1514,6752323570481449033864),(1515,1144016568390230108),(1516,163424407381511107640194809860),(1517,73753035317191151377784965),(1518,9076798002144061104275),(1519,68726725247044),(1521,1148550411634393271),(1523,963869837133758550),(1524,1044931879700324389),(1525,3210102802482041643047),(1526,131953878605916),(1527,8191327264457341788313),(1528,138553766961252),(1529,140203505017022),(1530,1085495068914647213),(1531,1071983720276877478),(1532,128108473974828),(1533,55531511816228),(1534,1810485),(1535,8892375604549595537584),(1537,869278850789572753),(1538,8892375604548789969060),(1539,864793391425880128),(1540,262469585527588075253608267780),(1541,1071986469458567338),(1542,972888031169290388),(1543,8191327264457341984921),(1545,9408924974858399776943),(1546,9408965510005637259447),(1547,9408947495056499523767),(1548,35737819275309),(1549,1148553159742546110),(1550,38085258972452033805811718),(1551,968378385771675807),(1552,547234787033035534247176380561),(1553,1107989974220185766),(1555,1024053),(1557,8449410519962276364451),(1558,468429891953041478),(1559,68727664902241),(1560,9408965512754617630815),(1561,463924643527991334),(1562,95118897062021),(1563,51682885427225),(1564,8781695141208057897161),(1565,8389361684),(1566,495453140528439334),(1567,1148524020133920928),(1568,9371729704300569567366),(1569,59380540940324),(1571,73753035317191153793925252),(1572,122602056810528),(1573,1053962173263855674),(1574,1053962173263740972),(1576,9297974263098257735804),(1577,1053962173263904832),(1578,1053962173263806516),(1579,6174449683),(1580,1139541013557887076),(1581,1085493416090173576),(1582,3800295016303744548899),(1583,2150185509078721673959301611405318),(1584,9224362949183414984863),(1585,468429891482976276),(1586,463926291855884326),(1587,252568180981081323446043262992),(1588,73753035317191153861173381),(1589,572010484828979259),(1590,7969961814379738636420),(1591,1085493416425816200),(1592,1053962173263822902),(1593,963857191877664917),(1594,74356833937019841417511061),(1595,1080995318115123374),(1596,77078097897524392185446578),(1597,9335119980317432512564),(1598,262470492148165809933201719312),(1599,119688341966159519812812806),(1600,8412553023771659157540),(1601,6510272537),(1602,963858841145106578),(1604,1098977825887821971),(1605,6510305300),(1606,463926291855712301),(1607,1062975419631042693),(1608,4990047236500343923828955613192247),(1609,1026922981165604956),(1610,604182445695624027477013200992),(1611,8523825231),(1612,69827175915551),(1613,69825498669115),(1614,6376087572),(1616,1098978926540259461),(1617,5503557652),(1618,6510207008),(1619,114905475416096),(1620,619044377583409274917980520580),(1621,70126183927231591683997829),(1622,2147688455),(1623,76473782561672965809545416),(1624,77078245480487475893010568),(1626,1135037413527871660),(1628,1139541009933041716),(1629,1139541013557977306),(1630,1139541012483932224),(1631,1139548160853319900),(1632,122604070322238),(1633,1135035763589218428),(1634,32439284260889),(1635,128108474138688),(1636,604187585659792006923771216004),(1637,9003074083389556687011),(1638,9408924972660920434854),(1639,53332152868889),(1640,34088820334614),(1641,9408938480160462266546),(1642,564532698138107373520033136656),(1643,12214222855),(1644,753731),(1645,99517815881782),(1646,9002826357370357227653),(1647,9371720677856370925605),(1648,77077913236400280253546630),(1649,69826370822199),(1651,250093812170447533423001124868),(1652,1148553161084854494),(1653,3837386685926659637270),(1654,486447590608248900),(1655,125906363785364),(1656,1024059),(1657,67076786372627),(1658,67076786446355),(1659,4563836947),(1660,72846562344937562421387461),(1661,1040509),(1662,75566940623001157109194899),(1663,486445941139406916),(1664,64986884071755370049175686),(1665,631424986975536369779744694342),(1666,572024229194113079),(1667,1107986125795147926),(1668,4685968438514153873433),(1669,72846340934460285912645768),(1670,100066363891861),(1672,2147688470),(1673,55528894382085),(1674,980486294030817753450192322605),(1675,69825498456095),(1676,53330676473887),(1677,1135009372893569078),(1678,1139543212245614718),(1679,1024020),(1680,18445188629502782599727253331441336326),(1681,53327991848980),(1682,4058752127208774099017),(1683,3691421721),(1684,68726658211932),(1685,76775681939150651088748752),(1686,4685909891718998056985),(1687,9408303396187145691161),(1688,4058752127208035762198),(1689,617050328923709510),(1690,2576170576490284032236265043787782),(1691,6308945990),(1692,125359158239364),(1693,3579082699059235028996),(1694,4612172464368527310916),(1695,10256632915856673923093),(1696,7969961814379671527572),(1697,127555161341961),(1698,9408947495606859292855),(1699,127554490114181),(1700,68725987008532),(1701,563003834994483250),(1702,8389435465),(1703,75566645439072129009574063),(1704,554002134774620228),(1705,1004420376862843026),(1706,631424986976139925256530575535),(1707,17614238560734473457059873699916021766),(1708,119688268377364150849486914),(1709,1024091),(1710,8389402715),(1711,1031449121452834983),(1712,391851654649405465),(1714,114912388489348),(1715,14462814860124271362078),(1717,815242252465094680),(1718,8560226109437932765329),(1720,1085498366040285360),(1721,604187585659792006923771355299),(1722,53332622319625),(1723,1148555360443678879),(1724,1148555360108077215),(1725,9076770979995400216723),(1726,1085494516541481136),(1727,9076883580983483097254),(1728,9335115478367811158212),(1729,999917328065290387),(1730,55531176271925),(1731,1783494177150484525),(1732,434195),(1733,6778429485),(1734,1148557009375518910),(1735,1044945626281050265),(1736,1148550411634622662),(1737,55530236583956),(1739,127006345191602),(1740,37782658456577109414674438),(1741,1040442025982591129),(1742,3556974611),(1743,68725986730009),(1744,1148557009576755309),(1746,434212),(1747,1085497816955330684),(1748,972864940955304072),(1749,7969817686545936883848),(1750,1085497817693896837),(1751,9408663733091710558361),(1752,794677),(1753,9999671349),(1754,55529028624429),(1755,436899744678412305),(1756,486445941139210260),(1757,486445941139087405),(1758,563007134804385837),(1759,8389484645),(1760,68726725246996),(1762,9076838541684244783250),(1763,8523849825),(1764,127554490237073),(1765,14647102120587623063570),(1766,125358017388681),(1767,972865490711134341),(1769,1148553159809654974),(1771,9224484556820459643050),(1772,50580018069509),(1775,9408965512754818982063),(1776,114905475432540),(1778,130307430326404),(1780,1144013822228578430),(1781,8523472958),(1782,8892375593004522053808),(1784,125907571703941),(1785,572024229798092847),(1786,7969961801734012739720),(1787,127005875388566),(1788,1031438677367636101),(1789,1044931882184147077),(1790,127554959843461),(1791,127555161342085),(1792,140200014921903),(1794,950359038251647110),(1795,1148553160883134647),(1797,1107986125593821343),(1798,1085497817693896828),(1799,463926292795432998),(1800,53328461635604),(1801,436899746289295377),(1803,1108016365787996323),(1804,55531847360537),(1806,135252481073327),(1809,8560190076241860485272),(1810,9003074083391570256068),(1811,1107991623756079270),(1812,1044945627421900945),(1813,127008962560183),(1814,1112518865903722660),(1817,3837377684774920298501),(1818,65289890285396626502729873),(1821,1098977826827346053),(1822,12483076149),(1823,9113736533433572950148),(1824,9335083949869401145408),(1825,56631627423780),(1827,9003042531802677977221),(1829,1112518866104737967),(1830,139104127590618),(1831,138550545735732),(1832,9335137999113988522038),(1833,9003096604688644874404),(1836,463926291520135173),(1838,69827176415279),(1839,55528894341140),(1840,454896001514577940),(1841,486445941139251220),(1842,59380406493204),(1843,9408924974310053511344),(1846,14160723988),(1847,50583038238745),(1848,9335137999664684048585),(1849,69822948237350),(1850,391847256133115929),(1852,14499555202240765665286),(1853,54429986775078),(1854,1148541615004516551),(1855,1026904284635504661),(1856,1053962173263970376),(1857,9408924972110828871878),(1858,9408924974859943542985),(1859,9408924974859943682249),(1862,486445391383273517),(1864,1053962173935091798),(1866,75566940623001156840734867),(1867,10134151238),(1868,90716957892709),(1869,1085493417231163558),(1870,35738087776304),(1871,855784545118765200),(1872,127008962437299),(1873,1148520721598955670),(1874,131956697792617),(1876,74357830061199821733396616),(1877,1148547113099509926),(1879,112163609419913),(1880,7969853718641088053381),(1881,8264916019689566937125),(1882,8560329682330737361029),(1883,5172633493308538213648956292317342),(1884,905319193217540233),(1885,140203706007647),(1887,131953543389330),(1888,1148518522240049296),(1890,9408979020804251230422),(1891,8892402629997261103249),(1892,1085498367919587473),(1893,8892371075657844719750),(1894,532372252379549026161985265815),(1895,1053967671761666148),(1897,65289927142855976902885510),(1898,1053962173263577112),(1899,73753035317191154129772708),(1900,12818325536),(1901,8228112653018759348398),(1902,860283197883506850),(1903,140203706245335),(1904,869290396399902854),(1906,70126220802705889611022470),(1907,8523265057399088816262),(1908,1148518522240098457),(1909,9408924972109150945425),(1910,127006345191574),(1911,8523427186984063516806),(1912,73753035317191151377883269),(1913,9335137994716479037604),(1914,6510272565),(1915,79792941346134117385961476),(1916,40878142403238244656550303942065725589),(1921,76473450488750592482508852),(1926,47833453600787),(1929,7084364964907732607040),(1931,20771013044145257318815120054573842438),(1933,99514124288044),(1934,125356808290357),(1935,125357748199527),(1937,117659824562262),(1939,8449617691592382103648),(1942,5645379307872216162366),(1943,1765480330611736622),(1944,609131486396797644527096021012),(1946,905322492289228852),(1947,4706034071859358215387355275894882),(1948,1135006070667485236),(1949,138550545735777),(1953,125906229543060),(1954,864790645331607616),(1957,1135006622973837436),(1958,1085486270942593169),(1959,139100770697260),(1960,6752080344761731047497),(1961,21103644603738430964414118422443728902),(1962,56631157776457),(1964,125356405981281),(1966,609135718301478805002182140038),(1967,60480119693379),(1969,9999974487),(1970,6778667085),(1972,1139520669034807354),(1973,1139528365616316474),(1974,130299040931876),(1977,69823841719803698333499526),(1983,887299847174111366),(1986,1044935730676400291),(1987,8892235967669426438278),(1988,628950013407439410043406385326),(1990,59380608049219),(1996,968374536876777616),(1997,3556933651),(1998,792724804889419921),(1999,59380406493220),(2001,534852968530387177594783252633),(2002,5071211541165355067697819817230470),(2005,9297983254902872915992),(2009,57181517660167),(2010,8892235956673907327110),(2011,51133398310982),(2012,123315045777652445849600045),(2014,41543364890752995782598201984075350168),(2015,391847256401567769),(2016,563000535117389846),(2018,2089281327771814240621441486815236),(2019,968378385771700377),(2025,102266661806138)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480439 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a39bca75000d 0x29f4003473b9af2 0x1abe35780068efb 0x1a419cd8d000d) (w 0x35fc0034837967a 0x20fe57080069077 0x1a423cc39000d 0x186c695484b95b2)) (q (w 0x21466e28006909b 0x1a31ec63d000d 0x2d3c0034857956a 0x2196572800690bb) (w 0x1a032c065000d 0x3bbc003463f8c7e 0x21a6772800690cf 0x1a436ceb5000d))) (q (q (w 0x2164003425784ae 0x21c6762800690b3 0x1a43ace83000d 0x3a1c00348af9d56) (w 0x23367428006918b 0x1a474ca8f000d 0x2924003490397e6 0x24ee77680069237)) (q (w 0x1a4aacecb000d 0x3bac003497d937a 0x263e7508006930f 0x1a284c509000d) (w 0x2af400349979dce 0x266e65780069333 0x1a4d1ce2b000d 0x37dc00349ad9b2e)))) (q (q (q (w 0x26f67b980069363 0x1a33ac61b0ce9 0x186c7c449c39c2e 0x27ae578800693a3) (w 0x1a50dcc91000d 0x2f8c0034a2f97ee 0x114e30d8452946f 0x32aa51cc61b18ed)) (q (w 0x33340034a498c36 0x29d663c800694db 0x1a53dcae3000d 0x366c0034a7d9afa) (w 0x2a866c88006951f 0x19ea003cd45000d 0x186c1f3467b8c36 0x165630d859487cf))) (q (q (w 0x1e7230dc61b1121 0x1e2a448c6cd0782 0x95421d478b8b0e 0x35b2558c64b0c6e) (w 0x220a55ac65d09b2 0x1ccc6544abd80f6 0x2b2600488db19b6 0x2b52569c0ed1a45)) (q (w 0x93c2f74ad5808e 0x31b40948dce95b3 0x2b8e2bd876c95c3 0x282522c0091489) (w 0x2407940a18012 0xed600483b481e7 0x143250ec0091439 0x2457c450d8012))))) (q (q (q (q (w 0x2b6e0048ada95cb 0x2a5a170c00905c1 0x2454d4a978012 0x2ab60048aac9537) (w 0x2932574c0091781 0x245e44a4d8012 0x29be0048a6e95db 0x11fa201c0090805)) (q (w 0x2452d447f8012 0x11f6004847c94b7 0xffa202c0090809 0x2419043ff8012) (w 0x2bc60048ca88643 0x1cba573c00915cd 0x24296472f8012 0x2be60048bd08a5b))) (q (q (w 0x212a39bc0090e6d 0x24680484b8012 0x2cf60048e04960f 0x219a1aec00906b9) (w 0x2443448678012 0x2166004885890d3 0x255248dc0091235 0x2476949558012)) (q (w 0x2d360048ee09697 0x3d724cbc009132d 0x243f74b4f8012 0x26f600489bc8fdf) (w 0xf7a5afc0091f0d 0x247da43df8012 0x18b6004862c96d7 0x3dfa5c6c0091f49)))) (q (q (q (w 0x246704b938012 0x2e7e0048c40972b 0xf9a1d6c0090759 0x242b443e78012) (w 0x54600481508ad3 0x25a2414c0091051 0xbcc3cf40098012 0xc7c142824a92d3)) (q (w 0x33dc07e8ce68497 0xa160898abe81fb 0xc7e1c28eb3065d 0xd5255fc1250141) (w 0xefc2b44ba1824a 0x2e9e57683f29747 0x2ece53e806715d9 0xec52183e71249))) (q (q (w 0x9cc10083511806 0x2bb4033805304ea 0xc7c4c24bbd85ea 0x3ec1928bbd0cb2) (w 0xe141bc88ff0602 0x26147218950863f 0x9ac32c865d0426 0x2840a78251148e)) (q (w 0x20041f98a7d1d3e 0x27b4472831f15fe 0x262c446898905ea 0xde454f88fe863f) (w 0xf4a18fc31f1316 0x6d455682c515d2 0x1e643cb86ef1d92 0x2ef60fc864b1003)))))) (q (q (q (q (q (w 0x8944c68b5314f1 0x29dc4554b53922e 0x2614198821d140a 0x261a53bcb530e4e) (w 0x20cc39d8aad15ce 0x20747cf864312a2 0x26145a1821d11fe 0x2634353869f1156)) (q (w 0x9525a9c681044a 0x33c70e8e071472 0xbf4180873311fe 0x29dc5a9832b153a) (w 0x2e74112898d01f6 0xc7e4c5831f122e 0xe561ca81bd07c9 0x29de3a8864f1779))) (q (q (w 0x381a54ecb5911c9 0x2d340b14b538e66 0x1f2e0b787ca973b 0xbd434b86510ddd) (w 0x194433f4bc18c96 0x23225e1c7530276 0x2f264c5831f0706 0x20cc39d86cb07a5)) (q (w 0x1ec4464bd18c96 0x12e25f0cbc9122e 0x192c2f74be38be6 0x1ad4120862117cb) (w 0x358468483470856 0x35da5f9c113073a 0x9ac1388ae70dca 0x26246588bd104b6)))) (q (q (q (w 0xc54492806100ee 0x1c8438b871d0622 0x1ca4644837d1792 0xc7c4648be11316) (w 0x1ca44bb895097a3 0x2fde4c5831f1192 0x1974036877104e1 0x26245f1898517ee)) (q (w 0x23fc47287ed060e 0x38ec49280dd06fa 0x245c11284f71912 0x1ca45e883391792) (w 0x2f8418f88c91316 0x5343f789888ee3 0x3b045308daf00ce 0x8944c687710e66))) (q (q (w 0x2f4419c8e3b124a 0x2f2448b87291912 0xc7c464898b17c2 0x1c942798016844b) (w 0x2bd437b81c30d4a 0x9840ad80bf1312 0x3b04683806704ba 0x26c403b87510e66)) (q (w 0x262c5e487290242 0x2f841998acf066a 0xc7c4648225046e 0x105c0b48bc48667) (w 0xf8416d829506c6 0x28b42f18603018a 0x190c1a08243048a 0x10444a84295860e))))) (q (q (q (q (w 0x7340ad8bc500da 0x42c14a81b9037a 0xd0c51682450486 0xa5618380c50682) (w 0x9cc2f7845109b9 0xf4c57382cf1586 0x7e439d86a5136a 0x1d4453b864b1066)) (q (w 0x22ac47f82951312 0x2b3c19a8213070e 0x1fb41128237130a 0xc7c464898b06fa) (w 0xccc4728077122e 0x1e5a112cbc917c2 0xc44723429583f2 0xcce21a8d7a863f))) (q (q (w 0x114618a83171249 0x1dc632781f90f31 0x1fb617a8ddf1095 0x1012425cddf0141) (w 0xafc360498b8be6 0x2e445768a7c857f 0x1f125c8c25505ea 0x2584499885f0052)) (q (w 0x190c58147c5844a 0x22aa581c68b043a 0x1b421b47c58f8a 0x21a25e2ca3712aa) (w 0x2f2631c886980da 0x26364c68cfb0449 0x56a5e8c3111361 0x300c5a68aed16da)))) (q (q (q (w 0x26125b6c31114a6 0x26fc1124be194d2 0x1d141ba88fe97ef 0x1f14464822517ee) (w 0xe7c2408eb697ef 0x1f843cd42898512 0x3f1c0928289143e 0x1ccc1e48aa5019e)) (q (w 0x1cf43a2807711fe 0x1f144648311044a 0x8dc64a428997ee 0x9345f0872b063e) (w 0x1f1446482251156 0x3aa44c442898512 0x2ba40908067159e 0xc44144835b06ae))) (q (q (w 0x1dc3e288c90e66 0x15ec112428997ee 0x1f8632c8988873f 0x89250fcedf086d) (w 0x1f421cfc39f0eda 0xc1c6a547d183c6 0x2c3e32d8b0e959f 0x29244c4873b15cd)) (q (w 0x1843f0861504ea 0x1c8438e831508a2 0xa2439582370672 0xa263e288c9131a) (w 0x26141cfc68b073d 0xa2645582250512 0xe7e112839f1155 0x646698a0f12f1))))))) (q (q (q (q (q (q (w 0x263432b8ba91ca6 0x1cac112845101ba 0xe7c4c285f31e4e 0xa2408080ff124a) (w 0x311a228c7c51192 0x1cac22887e18cb2 0xe7c4c285f31e4e 0xa2408080ff124a)) (q (w 0xa264c487c51192 0xe7e18a82290671 0x8a4127864b142d 0x1f162bd8dc088a3) (w 0x22ae47f8cf10449 0x1f1247fc6371c4d 0xe741d5498d8d02 0x2fdc03d89168757))) (q (q (w 0x11ca144c289111a 0xa3c1564473863a 0x283e32e8d8e851f 0x2a9250bc2d104b5) (w 0x249454e8be18242 0xa2410982270462 0x1ec44680771156 0x217c3af423187ba)) (q (w 0x89611289611266 0x26b41208e0f12f1 0xc641e480cf08f2 0x283c4a8822511ca) (w 0xa2417688ab0462 0xf7403d888d00ee 0x19645094225930a 0x8c614482250466)))) (q (q (q (w 0x249414189310559 0x2a4c144806100ce 0x1ec44682ed1156 0x8cc32c8c050d46) (w 0x1bc2141c289044a 0x301417681f91aca 0x1d7e35186590466 0x96c15680951261)) (q (w 0x543af8be10bf6 0xbb445582830016 0xf7403d888d00ee 0x1a8c32c8233180a) (w 0x283c1188289044a 0x8cc03d888d05da 0x2322112c289044a 0x22ac144822506f6))) (q (q (w 0x9dc16a42259312 0xc1c1a083650482 0x8941bb89168463 0x261a112c8ab0512) (w 0x14a13bcb251eda 0x2c4452942839766 0x282144cb4d04a2 0x11c216fc2eb05be)) (q (w 0x123444b475f8f7a 0x251c05547bd80ee 0x75c6568ca50b16 0x164a055c2250f7a) (w 0x39741d741938326 0x2b542c78aa71aea 0x1bf418180210326 0xcac0a3833113be))))) (q (q (q (q (w 0x2b4c54f80ed0396 0x211448881939b3a 0x2ac43f89211216 0x286a055c077044a) (w 0x2cc2c441d7874e 0x188a1d7c5c30b7e 0x23e22c4c4af0966 0x37aa2c5c379153e)) (q (w 0x14344134593873a 0x363a3dec4d51586 0x244417a8a3d0c16 0x3843de89750742) (w 0x1b426a8d0b08c6 0x2dea3dec6590a6e 0x11ec5bd482785ea 0x217e32c88271222))) (q (q (w 0x12c425681cb0b81 0x89442f8887044a 0x1adc1d6891090bf 0x217c3de888700f6) (w 0x1ec48843ad92ea 0x1da2c5c8870b16 0xa742c587bd104e 0x9044a583ad0ef6)) (q (w 0x12bc2c4862b0c8e 0x1de4b686590966 0x1dc4b286430b11 0x17845108a8a80ef) (w 0x1dc2f189650e02 0x1e9c3dc805a875b 0x28446c4844b004a 0x252c32383290656)))) (q (q (q (w 0x21442984af095a 0x1dc2f58701124e 0x28443de88868897 0x25944b6844b0e02) (w 0x25b203bc0770bc6 0x26e44b843ad875a 0x89425884ad075a 0x12b44dc407780ee)) (q (w 0x60c19543ad8962 0x12b43228c2c8307 0x1924616444b895e 0x12b40c185ba8b17) (w 0x3a8a0c1cca50962 0x95451b87f30a42 0x144447c88df12ba 0x12bc381830105fe))) (q (q (w 0x60c03b81f90962 0x23e20c1c96d12ea 0xa7464b874b06f2 0x60c3bd80ab0a43) (w 0xbd415141838b72 0xa8c2c589648547 0xa7432584af095a 0xa8e03b8183044a)) (q (w 0x259c315c07b110d 0xe3c28888f912ba 0x325c6f586fb0e96 0xa8c488859311be) (w 0xa8e4b684b1095e 0x7e441f8e7d0f39 0x1fce42c862a8f7b 0x1c64129873b0141)))))) (q (q (q (q (q (w 0x1fcc21b86930bde 0x27143de8a9b1222 0x192c151897503f2 0x89421e807712da) (w 0x1cdc4b642a38306 0xa8c4a5897500ee 0x1a940078de48d27 0x231468586970012)) (q (w 0x221c29b806d12da 0x18e4349891100f6 0x252c4ba80770c9e 0x10d421d40098546) (w 0x24d447c46938c9a 0x237c51583790216 0x252c31c806d10d2 0x51a3dec0770546))) (q (q (w 0x94c07681b91a86 0x18e40f08a1d148a 0x1fce03b82a31296 0x135417a89af0bbd) (w 0x252c31c87f312da 0x1ef444380770546 0x2e444b647f38012 0xa8c4a5807710a7)) (q (w 0x14c461b895c90b3 0x221c42c88df0fe6 0xa8c4a584b10f7a 0x1945c647bd8012) (w 0x2bbc12b813b102e 0x14c434988650db6 0x23e44ae8319086a 0x1d2c31b82550a22)))) (q (q (q (w 0x325c46f873d0df6 0x243de89110b26 0x252c31c84b1095e 0x25b2004c0770546) (w 0x2ac03b83c91066 0x1b43be42578012 0x27842cc8213110e 0x1dc151894b0c72)) (q (w 0x894488825711f2 0xa8c4a588530012 0x14844ba425780ee 0x252c03b896d0e6e) (w 0xf3457345218546 0x2ab236dc96d1066 0x1b6c4b68833130e 0x2429080770156))) (q (q (w 0x2782055c2a31296 0x3a7416b8a5517d2 0x1b405588f90722 0x14844888599110e) (w 0x252c31c825711be 0x2411280770546 0x12bc29886ac8013 0x2ae151894b0962)) (q (w 0x6400b800f102d 0x14345fe852c84af 0x18e4365807b110e 0x2ac08e82a31296) (w 0x25d2004c00900ee 0x2600480ab8742 0x244400481830449 0x60e2b785ba8013))))) (q (q (q (q (w 0x2bca004c5210011 0x1714112450d8ca2 0x132e26582248a43 0x892296c5810449) (w 0x169c11244cf899e 0x16662d182248b03 0x8922d1c5a50449 0x16a411245a58b56)) (q (w 0x16a62e382248b4f 0x8922d5c5c90449 0x135c11244d589aa 0x17162e7822489af) (w 0x89226dc4db0449 0x175411244d189a2 0x17262e882248b8f 0x8922e5c5cb0449))) (q (q (w 0x14c411245378a6e 0x14ce29982248a63 0x8922e6c5cd0449 0x174c11241e783ce) (w 0x15fe2bf82248b9f 0x8922d0c5a10449 0x77c11241e183c2 0x7a60f4822483bf)) (q (w 0x8920f2c1e50449 0x175c11245d18bbe 0x17562ec82248ba7 0x8922ebc5db0449) (w 0x16e42d942258bba 0x16d62dc85b48b67 0x1372270c5b909c1 0x16e42c144dd8b72)))) (q (q (q (w 0x7be2dc81ee8b07 0x14fa29dc5b90a75 0x16e429c453f8b72 0x16e632c8bf48a73) (w 0x2922ecc095173d 0x78c4b440a5899a 0xcce29a833283c7 0x18b22edc65d104d)) (q (w 0x1245ec45dd8126 0xae63a582b88bbf 0x7fa011c1cb0045 0x79c2e84005800a) (w 0x195437a41ff8a6e 0x1e5a316c0a115b6 0x15fc12b46cb8b02 0x241c188c28db7))) (q (q (w 0x10d443a896c8e6f 0x21438f87eb0976 0x11a4233808d0116 0x60c2cc471f88d6) (w 0x2004352879704ae 0x12c4256896d03f2 0x29d44ba87510e6e 0x60e4ba871f0e52)) (q (w 0x11842d6841d04ad 0x12ec21a85250da6 0xc5440b80630fd6 0x21438f8183062e) (w 0x11a4233808d0116 0x1ec443897508d6 0x1a4a031c7371222 0x1ada0c1c5f7049e)))))))) (q (q (q (q (q (q (q (w 0x1ec44380630a6a 0x2e4a031c7371222 0x1abc25d822d0666 0x1fac443811d1de6) (w 0x21403d811912da 0x11a4233808d0116 0x18c39b891108d6 0x25d42c988de80c7)) (q (w 0x1cdc488864f0c6e 0x1a4e2c08c0e8b27 0x18e2c9863900c5 0x2603180091185) (w 0x244447c83970f11 0x12c4259838306fa 0x244a582a31186 0x12bc2568c2c80c7))) (q (q (w 0x21c41cbc9650c92 0x252c031897512da 0x74465244b38012 0x244425985810b27) (w 0x193c0fc87970706 0x18c4ba896d0ea2 0x244a582a31186 0x18e26a86f68013)) (q (w 0x230c2c983831221 0x1b6a259c00900ee 0x18aa2c9c4b30a5a 0x244425986b70a66) (w 0xe8468e462b8e6e 0x22c042844b19aa 0x11ac2348467011a 0x252c00487371222)))) (q (q (q (w 0x25b431585d309aa 0x160405540098966 0x1cdc48886b70012 0x160467440098966) (w 0xe844ba80ab8e62 0x1adc4b680090b26 0x2639b89110966 0x112e2ea80bf0ba5)) (q (w 0x2a6a259c29d12e9 0x178c2c4459389b6 0x2414e462b8c86 0x1b6e11b8e528d6f) (w 0xeb600483ad12e1 0x322238fc101102d 0x19412b4737846e 0x149427784f10806))) (q (q (w 0x1adc4ba86d30b02 0x197c12783ad0a62 0x1fac25d864d086a 0x119c046808b010a) (w 0x19631a846b08d2 0x7e439a8a1f1b59 0x184435b897512da 0x47431d8237188e)) (q (w 0x252c15188c30e56 0x16943ce406580ca 0x12ee57285d28547 0x1d9a1cbc065072d) (w 0x2b9c340873b0e7a 0x244b886c9119a 0x241cb894b0966 0xe5c1d684d4872f))))) (q (q (q (q (w 0xe5c2c5894a872f 0x1944b284af095a 0xe5e686833880cb 0x25b2032c06512d9) (w 0xbc22e84ad89aa 0x1c3425a8103007a 0x1ce44948c0f0a4a 0x14c403280771186)) (q (w 0xe5c25682248b17 0x19403b88c30e1a 0x162c29889730a4e 0x149439884b2895b) (w 0x12b62988009095a 0x1cc429284f11679 0x230c004829d12ea 0x14c4256806500ee))) (q (q (w 0x3504530871e853b 0x230c39c83110252 0x892256c06500ee 0x308a2c5c4d703d2) (w 0x162c5838aed04a2 0x12b4443807b1222 0x230c18887391252 0x12b6298806500ee)) (q (w 0x4cc26581e10449 0x1d643ad852904ae 0x1adc4ba879b0e36 0x291212bc4ad0a62) (w 0x79c0b183f3024e 0x25b2265c53100da 0x14a409680a10d9a 0x1e6c3ce82570e36)))) (q (q (q (w 0x132c35b89750e62 0x12ca096c5310b16 0x242c5812d1536 0x16142e9412d8a62) (w 0x334c30a841b089e 0xb0c12d83150be6 0x8dc32d8a2504ea 0xa7429880090e56)) (q (w 0x1ec443806d095a 0x25d403280771186 0x1de09689110742 0x3352096c62b00c9) (w 0x22c042812d00ee 0x11ac2348467011a 0x162437c89be80ef 0x252c323800912e2))) (q (q (w 0x12ca032c06500ee 0x1ab400480650b02 0x282004c4af0962 0xeb4004406583c2) (w 0x1de58a89808013 0x2562042c56d1925 0x264c1ef808b9c32 0x18a40428fab1e96)) (q (w 0x28405b8c6f00ee 0xe041c1837501c6 0x380455782f5187e 0x2144ce40778622) (w 0x1dc1c0838306ea 0x374532899c811b 0x2341c1872b13b2 0xdd446a407780ee)))))) (q (q (q (q (q (w 0xe0c476408d99e2 0x1de03b808d01c7 0x2df2046c2371461 0x4b61ba87631a36) (w 0x38042b4812b1909 0x4b41888733155e 0x2141f98c6f016e 0xe0403b850705ea)) (q (w 0x15b41ba8bed06ea 0xee468d876880ef 0x15b43b18077077e 0x21dc03d889e80ef) (w 0x4b632c823a810b 0xa8a11dc5550aad 0x135c22e42578dc2 0x15bc2038537053b))) (q (q (w 0x30ca161cb39147e 0x32ea1d6c701067a 0x314a20dc7550ea6 0xe84720444f8742) (w 0x119e1c1871909ee 0x185a234c3a109ed 0x1c6439386ab0f9e 0xffc62c861688d7)) (q (w 0x11ac00b8019001e 0x1d4c38c87270bfa 0x1964467446b8eaa 0x1c9c38c8c7b0c22) (w 0x119e233846b0eaa 0x19645dc446b846e 0x5c00c8b930c1e 0x1d543a987190e4e)))) (q (q (q (w 0x1422256c41b08ce 0x1eb421b44af84aa 0x2412258c9a304aa 0x119c109875713c2) (w 0xbd45a48d808967 0x106e20d87190cb2 0x12b420d84b3119d 0x133c2e8441b88d6)) (q (w 0x12b62d385d688d7 0x175c2e885330b6d 0x27e2259c09309a2 0x2456e44cb8012) (w 0x14260048a5889a3 0x1ec22abc0091259 0x2440345698012 0x18a600487c08b13))) (q (q (w 0x1f0a047c009011d 0x243e3462b8012 0x1ab600487b48c6b 0x1f2235bc0091015) (w 0x243d746d38012 0x1df600487a48e3f 0x278a238c00908e1 0x2463f47a58012)) (q (w 0xe8e00483a28f5f 0x355a3d8c0091811 0x246ac47b58012 0x1f060048d988f7b) (w 0x229a3e1c00918bd 0x2469a47c78012 0x130600484c08f93 0x3c5a053c009014d))))) (q (q (q (q (w 0x240e047cf8012 0x1fae0048fc48383 0xb1a263c009098d 0x244e942c78012) (w 0x201e0048fb88fe7 0x1f4a0cbc009032d 0x2400247d38012 0xac600482b0800b)) (q (w 0x361a405c00918f9 0x2468a48178012 0x13ae00484ea904f 0x66a011c0090045) (w 0x240c7419b8012 0x3f600480fc831f 0x3a23e5c0090f95 0x243af40e98012))) (q (q (w 0x2600481928ebf 0x64e04a80990de5 0x84c11b89e11175 0x11a43ab88f108ce) (w 0x1fe42c4441b8836 0xa56327829488cf 0x1c92021c6510085 0x18b23abc3110c6e)) (q (w 0x16d2316c1e903c2 0x1c9c4cd47f98ab2 0x14b422748538836 0x208435f48598afe) (w 0x12be31b84ae8d7f 0x1e5442fcae70de9 0x1ac13748658b4a 0x1cc42c0879a80d7)))) (q (q (q (w 0x18e32e806290d3 0x3a741f280af0561 0x1daa057c3070722 0x136c37942b18e8a) (w 0x136c2e38ba690e3 0x221e26d822490eb 0x1bba446c4d508c5 0x2bec62348a78cba)) (q (w 0x8dc395863b144a 0x106c65f48ab823a 0x7840f480a09187 0x232617086f2918b) (w 0x1d5a466c5310ba5 0x237e3018c430bc2 0xf62472c2ed15bd 0x1fca1ecc65503f2))) (q (q (w 0x132a47cc16b02da 0x28641a441db83b6 0x58c0b2810b066a 0xd261c783ef07da) (w 0x132e10f84110c09 0x2f3429781290a7d 0x1ce42bf854d09de 0xb046eb86d08a7f)) (q (w 0xc4477446d1858a 0x245e17b85949223 0x162c44880650449 0x892032c4d50b02) (w 0xa8a492c1e10b4e 0x23a2151cadb07da 0x7e439a805119f2 0x23a62cc82948e6b))))))) (q (q (q (q (q (q (w 0x184437782d11731 0x24b626d86f4924f 0x157426d8cc10bad 0x24c639f876916fa) (w 0x1302032c53100c9 0x1bb22b0c5710ac2 0x56a499c60f092e 0x16944644935824a)) (q (w 0x34924a5c6c519d2 0x136c57449518c8e 0x2b9c379495d8f32 0x219c090899892c3) (w 0x25a607d850492cb 0x1d7a4b6cbfd1a39 0x1d04248832901d2 0x1da45d7876d1576))) (q (q (w 0x15ec4b8cd891ab6 0x251c439896d1342 0x25d6573899e92db 0x10ce40b8d890865) (w 0x48c4b68a3b11a5 0x77a40bc06d0a6a 0x49c340816302f2 0x31bc4158ae71566)) (q (w 0x14d432b806d102e 0x1cde3958736902f 0x25e607f812116d9 0x93457682f31f39) (w 0x2db4080882b149e 0x20aa4c2c9791bd2 0x37a4080814b14be 0x26545b98908930f)))) (q (q (q (w 0x12d445a872b06ea 0x49452289870702 0x26164bc8de9130a 0x4741278b0f1055) (w 0x3a7417a8920930f 0xb5c12a88ef133e 0x33741898909096e 0x1cdc4558987188e)) (q (w 0x8dc395863b023a 0x184c524882a8c77 0x261e11b869f17c6 0x2f8c4c3831f1055) (w 0x18ec39b872b133e 0xb9412d49878f56 0x18425b831f04e2 0xc7e11b872b001a))) (q (q (w 0x15ec40b8b371305 0x17cc30a8c47080e 0x8dc395831f1056 0x26843d5863b0e6e) (w 0x3cba2f9c99f130e 0xc5419c463b8da6 0x205e1bd8bd68f57 0x22d4534868b1aa1)) (q (w 0x1924206857b102e 0x1fca40bc5f3132a 0x3e427c8987842e 0x13f428284e709d2) (w 0x192c12a883a9313 0x26141c189a09333 0x159c2bc86b6930b 0x9407384fd0f66))))) (q (q (q (q (w 0x181c67686ff0bce 0x10343008e63135f 0x2a1c4c449b98c92 0x26e4340868d0d0a) (w 0x1ca427b8387116a 0x103432488171342 0x26544a38873102f 0x13dc3bc49c58be6)) (q (w 0x15742bd89a10e52 0x1a144c349d38d02 0x6044cf49878d1a 0x3e44c389e3916a) (w 0x141427384e909f2 0x251c43989d309fa 0x36e24e9c5f3132a 0x251c4398601135e))) (q (q (w 0x256c4e985f3132a 0x382c4aa49af938a 0x2a524e9c31104aa 0x3fc6d449f984a6) (w 0x2a3c1398de915ce 0x267c321864100da 0x282508c5f3132a 0x1af46d481650bb2)) (q (w 0x267c4fc8a11049e 0x19042f989950c86 0x15bc27e4a1180da 0x14dc29a898309ca) (w 0x27144ad89af1422 0xdf44898920935f 0x1a2c4f149138706 0x15bc2f989950eda)))) (q (q (q (w 0x28462ec8a4a93c7 0x12d46f4812102b6 0x1ca448988ef0622 0x2ce406e89e31342) (w 0x14dc29a89830ade 0x278e4e2895b00da 0x170c25e8b3f08c9 0x1b41c1892103a2)) (q (w 0x278c2b789af080e 0x2842509c9c512b6 0x1fca508c6bb0252 0x134c27f81f309d2) (w 0x251c43980dd0d7a 0x7bc1c088b483e7 0x5943b685d90d16 0x268469481f31b52))) (q (q (w 0x104c036856f1426 0x17cc4ca89af082e 0x7ce4e2895b13c6 0x134e32e84d508c9) (w 0x101c4f181f3133e 0x27144ad806d135e 0xbd41f5892083e7 0x37a40dc8a0f05ae)) (q (w 0x147c291818902c6 0x38ec2f9865d1482 0x7cc03687070e2e 0xb0c17d451f933e) (w 0x9ac108829f0582 0x20ac19c824d01ba 0x2614430865d1bd2 0x17cc070804f1482)))))) (q (q (q (q (q (w 0x1c5c3838e3b0e26 0x147c4c1806d03e6 0xcd46d489748587 0x29043198a8f04e6) (w 0x38ec2f982c30c72 0x1b40f987070e2e 0xbee34581788587 0x17cc4ca89131342)) (q (w 0x60445a82c30a6e 0x7cc31b88ef133e 0x12f459f845e8a3f 0x74427e85c3080e) (w 0x13c4c289210ade 0x260c272851f01c2 0x1b416185370a6a 0x2b4460e404f83e6))) (q (q (w 0x188c565819f057a 0x10347aa8bad1c1e 0x256a0f9c42d0bc6 0x17cc4ca804f102e) (w 0x2482027c94710e6 0x196449342c38706 0x265439582371d36 0x270417a86810d16)) (q (w 0x147e484899f116a 0x1ce45768bd3160d 0x24841c0851e8a47 0x248416189a106ea) (w 0x13e027889700f6 0x1d9c332866312a1 0x36243af42c38e82 0x1a24341851f9ab6)))) (q (q (q (w 0x251c43987c08be7 0x21cc34186890a3e 0x147e5718d8b128e 0x234a319c659018d) (w 0xc5c74a4663809e 0x1af6351897c8ccb 0x23fa40bc4cf0849 0x79c1f948ff84aa)) (q (w 0x10c43ff86be9227 0x1e2437d87470a22 0x2012218c58f154e 0x10c46ba844d091e) (w 0x1ad421585ef0c82 0x188469085bb0482 0xd0415e86fb0a22 0x1d1c4d38117158a))) (q (q (w 0x1fec28383fb0f12 0x10c62c78aa70e92 0x113402d80010491 0x1f243db87e3091e) (w 0x10c4314808f18ce 0x17bc69086410b76 0x90415e842b0c42 0x1d1c35a83410a22)) (q (w 0x2b1408b86fb0e92 0xfec4d38aa70f12 0x34b42c785070ff6 0x9261008a168003) (w 0x23c21fdc3791201 0x22ea218c37d0706 0x1446218848f86f2 0x3bd428884311171))))) (q (q (q (q (w 0x144600083a7073a 0x2c3a35fc11d0c21 0x93c23e47478472 0x8362ae820c8e93) (w 0x3ce2171c2e31699 0x10fc2dd47898a22 0x1fee1ba89068f93 0x41d3839d123e)) (q (w 0x63c48dc70a22 0x135437645119dea 0x1ffe29b8c0c8f13 0x16da402c2411ce5) (w 0x11d426785d7036a 0x249e26a85d088eb 0x175c2ea84d50a79 0x17ce2f98ae292eb))) (q (q (w 0x1c842f8848312ad 0x18443098e2d0c8e 0x1c9c20d8e4d0d7e 0xb642b444838c82) (w 0x15fc5dc46bf85b6 0xb4c4e349858a5a 0x1e6c4d7cae9155a 0x278e38389c58f2e)) (q (w 0x1f965028e5f0fc9 0x1752509c2910711 0x21a43cb844b135e 0x24124d7c7310a66) (w 0x27b447583c913ce 0x28664f688ea942f 0x267c50b879b0e66 0x26445038a72942f)))) (q (q (q (w 0x286c07d87e49437 0x267c5fe8a170b32 0x1f9623483a11b62 0x1f963f28c271339) (w 0x1f024b8c56d12e1 0x77c05045f38be6 0x86c3f94a1783ca 0x124424584469437)) (q (w 0x19c1698f988917 0x219c4c789ad086e 0x219e4d18965095e 0x26445708b2f0a65) (w 0xc444c7891b119e 0x246e12a8a8d0252 0x25fc1888d85119d 0x246c21b89a31322))) (q (q (w 0x17843354a1d92ae 0x233c35a83010c7e 0x9ac3a58ebf0f0a 0xefc0338121133e) (w 0x26b4397835b071e 0x241448d897f143a 0x18dc12a88ff132e 0x19c5d3435b92ae)) (q (w 0x9ac397c2890c7f 0xa0c5e4835a8f0b 0x98c1ae4283932e 0x6a1adc7170e5e) (w 0x1cbe17a831b063a 0xf7451a832d1321 0xbd446782f505fa 0x1cbc01e86150622))))))))) (q (q (q (q (q (q (q (q (w 0xd74132870f0e42 0x4940ad80dd0e2e 0xd7652281dd06b6 0x1cbe4c08ef511a1) (w 0x9ac144834b07e5 0x14521adc35b06ba 0xd762168c330dfe 0x20aa48dc54d0b65)) (q (w 0x265e42488231ea2 0x38fa50ecef5119d 0x15bc4b44a1f9de2 0x1f4455f815e92d3) (w 0x10b46754a21969a 0x3b041df8afe944b 0xb8c1444a2b86b6 0xd4457f80a08513))) (q (q (w 0xfb45d042e3824a 0xb8a3c2c785148a 0x36aa171c78504a2 0xfcc74f82630a72) (w 0xb8c3c2828915fe 0x19c29c81629463 0xb8c1448a3115da 0x31ac4824a318a0e)) (q (w 0xfb42ca8a3b933e 0x28f61c78aed0766 0x371c4ce83831439 0x28f41f982f5133e) (w 0xa0c1448a2b1462 0x1b429b8162943b 0x19c1318ba69463 0x287a131c7850512)))) (q (q (q (w 0x264250fc7070e26 0x99450f89571c1e 0x9041f9835905ea 0x28f637c862484cb) (w 0x290646786591195 0x20c524c4a508e9 0x264c01a838514ab 0x21d432c89310f3e)) (q (w 0x9d4576838f0a0e 0x2874518826507da 0x1e14171815b02c6 0xa24141835b1456) (w 0x76c1404a5984c6 0x2c2c3f387d90af2 0xae4435862b0c52 0x2b1c1b3816d02d2))) (q (q (w 0xff42f585e914b2 0xf7409c8c330e02 0x383c57680a3071e 0x2874518826501ba) (w 0xa24131835b02b6 0xa0c3c2824105c6 0x24c44ac41db8e96 0x29247078083070a)) (q (w 0x21d43cf803514b2 0x2bb41c785070482 0x2874518826507da 0x1e14171815b02c6) (w 0xa24141835b1456 0x76c4ab428184c6 0x9941d98281120a 0x98c0ad8a1d1462))))) (q (q (q (q (w 0xd6c144878505c6 0x383c5b441db8506 0x9d40ed895b133e 0x2874518826507da) (w 0x904515835b0506 0xb8c131815b0f0a 0x3cc429c41db8512 0xa0604880dd04cb)) (q (w 0x24c404183851301 0x21d43cf80351492 0xfcc576838f0a66 0x58c0ad81db05ea) (w 0x28ac14482e304c6 0xd4c1c780dd04ca 0xbd450783f30122 0xb8c131816302b6))) (q (q (w 0x99614182890f0a 0x2684197838519bd 0x2654299830114ca 0x260c02788d31212) (w 0x9d41d9865904ca 0x58c51582f507e6 0xb8c131815b01ba 0x267a132c1db0512)) (q (w 0x3cc21fec2651456 0x11e41c7843d0122 0x58c1ad87390a66 0xb8c131815b01ba) (w 0x25fc14183fd0512 0x25fa131c26503b6 0x255a0edc26503b6 0x99413181db1052)))) (q (q (q (w 0x19c576835483b7 0x295212fc1db04be 0xec43a879f054e 0x294c5a6825f02b6) (w 0x98e57682f303b6 0x9965298b4d02b5 0x208a144ca531739 0x30842e842e38076)) (q (w 0xfcc2d981e685e7 0x1ccc1df8ba3182e 0x320455588ca86b7 0x24121fec379145a) (w 0x84c46785eb9556 0xef45d0478583b6 0x1f9e29982628fb3 0x2e94498cef51301))) (q (q (w 0x9741f94a1d8ade 0x28ae0ed8251169a 0x290c1c683e70bd5 0x97413082830426) (w 0x2f3c1d9803b01ba 0x9940ed83351456 0xe14555890687cf 0x76c1098c2707ce)) (q (w 0x28ac1d9826501ba 0x1f9c2ca828087cf 0xcd41f388d3119e 0x76c132825d0506) (w 0xe3c1288b4d02c6 0x28ac1a983bf15da 0xde01b89408503 0x2d34140835107e5)))))) (q (q (q (q (q (w 0xa060ed825d04a2 0x23d463582630035 0xe3c1df83b31056 0x6a1a9c84906aa) (w 0x10b41f3c8230cba 0xa0c1a9810b175a 0xa043ec8a4504e6 0x136c04b43539092)) (q (w 0xdc22c85390b2b 0x76c1a98ba70472 0x1f6452282730506 0x25fa01bc1510502) (w 0xe3c1df83b31476 0xa0c04b853707e6 0xa043ec8a4504e6 0xd4e0ed822b02a2))) (q (q (w 0x21d45768a550f3d 0x176c5d185391226 0x76c006822706a6 0x54414087d9148a) (w 0x176c29c826282a3 0x484557828106aa 0x98e0a88037063a 0x99406e89790f09)) (q (w 0xdc09083550766 0xde131828102a2 0xa0c32d8bbb1045 0xa043ec8a4504e6) (w 0x76c01d81210216 0x20b472183e682a3 0x9cc109884902a2 0xa0c14087d9148a)))) (q (q (q (w 0x59401d82890242 0x5460ed803703ce 0x4840a88229179d 0xdc0f381650512) (w 0x23844ad415183b6 0x98c7a880c884c7 0x287420683fc8193 0x260c4bd894f01f6)) (q (w 0x84c064c0c9118e 0x54401b82890216 0xa0c04b8ba30452 0x291413981db0456) (w 0x25fa131c2810fb2 0xfcc1df899f11c2 0xdc144810b0292 0x9cc131865d02a2))) (q (q (w 0x52614087d9148a 0x11dc21484e108b9 0xeec70082d50576 0x19740a48a210fa2) (w 0x80c102822b04c6 0x291413981db001a 0xa0c07082810fb2 0x170a0a4c151006e)) (q (w 0x25c22e84bd0ade 0xa043ec8a4504e6 0x2e4c0a8828301c2 0x76c14481210292) (w 0x25e01b81650372 0x2e8c4cb82350191 0x76c10980970bb6 0x48408582810506))))) (q (q (q (q (w 0xdc0a481510512 0x228c77a8848812f 0x76c04b82370472 0x54401b82890242) (w 0xd6c41540978292 0xec23e884911c2 0x4840a88149012e 0x76c01b82890216)) (q (w 0xde14087d9148a 0x14cc1df847d0b69 0x2984391852f0076 0x244132828906aa) (w 0x4a439c8a8d0f5a 0xa043ec80371052 0x18fa01bc1db0506 0x97c0ed8269029e))) (q (q (w 0x394c1454037806e 0x382c1aa8707078e 0xb0457382ed024a 0x9341158c2b090e) (w 0x94405040978636 0xdc1d0890e8193 0x208c18e8ec112b6 0x5260338061012e)) (q (w 0x23dc57381ed04e9 0xe844ad8be11502 0x1cdc18e81211182 0x19040a48037121e) (w 0x191c4ab864312a6 0x168c5748dd2829f 0x184c6d8895b1b5a 0x54650f803d0742)))) (q (q (q (w 0x4940a88b1702b5 0xb5c17b8ae71182 0x208c11c84b7063e 0x254c04b8149029e) (w 0x191c3218957121e 0x12da0a7c0370c82 0x243c04b882308f6 0xe844ad4151806e)) (q (w 0x76e5a188f7154a 0x9b20f6c0611bf5 0x208c1268205844e 0x11ec0ed88a503da) (w 0x243c0a88953024a 0x4644ad425f806e 0xc6c132cec104c7 0x9446ff82819046))) (q (q (w 0x54412f8ae70142 0x54601b890f0272 0x37fc12fc1490501 0x2b9c050825104e6) (w 0xa0601b890f0272 0x77c0ad806104bd 0x4e40a88281024a 0x13220a8c037121e)) (q (w 0x254c2f18c430d02 0x84c41182410472 0xbdc13a820104e6 0xbb4102425f80ce) (w 0x254c12681db114a 0x1840a4814b1046 0xdc487825f02a2 0x804171414b829e))))))) (q (q (q (q (q (q (w 0xbf4195420584ea 0xe844ad8a810503 0x52c1028ae7024a 0x53c12f815101ba) (w 0x9c20a5c037121e 0x13a0a8c24d0452 0x9d417b81191d82 0x544411831f046a)) (q (w 0xc4401b890f0272 0x19c0a48264840b 0x52c4608311040a 0x52e01b890f0272) (w 0x243c09c806704c9 0x23da102c311006e 0x56c55281e516fe 0x2b342cd862484bf))) (q (q (w 0x42c0948351129e 0x9040278ec104be 0x1ca4754811912b2 0x4e419c87070e12) (w 0xc4401b890f029e 0x9343998ea884cb 0x40408c8823009e 0xdc487813904ca)) (q (w 0x81418886670bc6 0x8164d9814b0cb2 0x1ccc1ab89f30651 0x243c09c811884cb) (w 0xbf41944283806e 0x984141895b04ca 0x23040a586590426 0x161c06f4265840a)))) (q (q (q (w 0x1d744a7810b159a 0x27cc47b847906b2 0x1ccc50a82fd0602 0xa2655289e88507) (w 0x3aec566428b8252 0x1ad4144810b06a2 0x253c12085e30c4a 0xbb4135814f0516)) (q (w 0x98c0308283114a 0x52c33386590272 0xdc48782051182 0xbdc760420584ca) (w 0x98c141c31b1b5e 0x196413282051046 0xdc48781390296 0x3b02102c9570297))) (q (q (w 0x1cac65042638636 0x27bc1ac42658202 0xc741d0895b0e66 0x243c39b88c10242) (w 0x31246c14289806e 0x6e40f285390ade 0x230443080ff02b6 0x254c090809103b6)) (q (w 0x4e408c895b1d82 0xc7401b890f0512 0x199c0a44289840a 0x4840ed895312ae) (w 0xdc48782050512 0x230439b811883b7 0x19c760895b03b6 0xdc48781390512))))) (q (q (q (q (w 0x97a0edc205063a 0x6b44ad80a100ce 0xd6406d811904a2 0x2564383870d08e6) (w 0x3fc11783871912 0xdc48781390e6e 0x27a212fc121063a 0x524549428997c2)) (q (w 0x4642fe89570cce 0x243c09c828912b6 0x2a8c0504149806e 0xe3c796417182e2) (w 0x97c0a488c08513 0x52610281db114a 0x76e06e8a051e39 0xc74399828906b1))) (q (q (w 0xa434842058242 0x23cc198832b0606 0x76c50285fd1082 0x3145f0820501ba) (w 0x1a420edc29100ce 0xcac0148d930606 0x56c014c0dd1b4a 0x76c43989470bb2)) (q (w 0x19c09080c50522 0x26544b6899e83b7 0xa2606e8e5f04bf 0xa2e45a85d902b6) (w 0xf941f182d90335 0xc047d988f3113a 0x66e19587010606 0x66a15dc65910c9)))) (q (q (q (w 0xd64102838f01ba 0x76c145873317c2 0xc740a4814f00ce 0x2d0c12f419b8242) (w 0x76e18e819b1d82 0xf1c102c71506b1 0x2a8c0b880a101b6 0x4840ed890902e3)) (q (w 0xa2418e819b1d82 0x76e18e819b1d82 0x251c43980c50051 0x2c7418e81708053) (w 0x66c76081db0052 0xa60a4831d0242 0x177a0b8c3c70141 0x98c424419b857a))) (q (q (w 0x2d4a0edc06100ce 0x33c12086250d6a 0xbf4380830111fa 0x1a4a12fc14f13ca) (w 0x24412f8db10a66 0x98e03380a084bf 0xdc48a83a11305 0x231c145c25f0513)) (q (w 0x37c40608df885c7 0x10dc14589a286a7 0x231a1adc265118e 0x212439b80298052) (w 0x1dec01b891506b6 0xd6e21b89a30512 0x8ac0ed8ea912fd 0xd6c00a831b049a)))))) (q (q (q (q (q (w 0x231a1adc2890e66 0x182c37b43c793c2 0x380404982f707be 0x107c57c84551d82) (w 0x25940708b4f0cb6 0xf9e144873300da 0x1c3c18e87471091 0xf9c55a8ec10e42)) (q (w 0x259454880e112fe 0xa241ad806d0cb6 0x11846d8853686b7 0xc4453d88c701c2) (w 0xf9e03682890e42 0x2e5455a80e104a9 0x25fc14483e71d82 0x231c17e8a1487cf))) (q (q (w 0xd6c4bd83fd8622 0x7b4176897e88b3 0xc6c42484591152 0x2f144bf4459863a) (w 0x11861448ec10126 0x3740808e5f118d 0x9d45f382e288f7 0x19c049897f15ce)) (q (w 0x80417b897e85c7 0x13261448ec100ce 0x3fc0ad853903c9 0x2124521812110c2) (w 0x24c4bf8ae700ce 0xb8a270c2891d82 0xd6c26484e10016 0xb8e23082891d82)))) (q (q (q (w 0x9d4424822f0051 0xb8c57e82eb1bfa 0x3b04049806708c2 0xdc48a83e708b2) (w 0x17a014c2890ef6 0x11ec564405f80f2 0x231c3a88c89096a 0x1a2c10e89811676)) (q (w 0xa2419d8b351c86 0x253c126826105c7 0x2f9c1e388fc87cf 0xc6c14180cf0426) (w 0x1166144873308e6 0x1164721821305c5 0x192c1ad897b07ce 0xa44bf865d129e))) (q (q (w 0xf9e113828285c7 0x79202fc10100bd 0x3fc0ad88fd16fe 0x17c424812117c2) (w 0xe1c760898100ce 0xf9c14588c70622 0x197417188a90512 0xa6014897f0c96)) (q (w 0xdec4c08cf111f9 0x283c12f88c7070e 0x25fc14482ed00a6 0x2e4c454828903b6) (w 0x1f4147405f8052 0x10a212fc477093e 0x8bc1e3428f8016 0xbac147825f0426))))) (q (q (q (q (w 0x2f842398ec111fa 0x1ccc454805f063a 0x17e014835b0512 0x98412e86f712fd) (w 0xd6c1478497093e 0x2d7c4bf425d8052 0x2a0412e8427051f 0xa24005831d0242)) (q (w 0x38ea12ec02906b6 0x2e4c14742e38e52 0x3b04049802904ba 0x24e44c0428f8512) (w 0xa420383611ed6 0xbac171838a85d7 0xdc147828b118e 0xffc12a805f0522))) (q (q (w 0x25ec1fe802904ba 0x1e6202fc05f06b6 0x3aa43728ae90e3a 0x9c4135873305ee) (w 0x76c5c9897f04bb 0xa24399805f08e6 0x2f9c1e340298052 0x23f44bf8ea90426)) (q (w 0xc6c12681db019e 0xa243998029002a 0x1fe4552817a8053 0x36c6c181ad0ab2) (w 0x3504299812909e2 0x2464444891e80bf 0x17c45f826505c6 0x14cc29a8091121e)))) (q (q (q (w 0x26c455b8f131a82 0x4a453080370622 0x97c21140cf8e72 0x84c10e8041113e) (w 0x23c41808919065e 0x10466384b68083 0x176405a8aa50083 0x2a3423c8a4b149a)) (q (w 0x3ec29a815b0e72 0x1840b080cf1176 0x276a0edc0370252 0x9962ec834b186a) (w 0x2d4132804106a9 0x14bc0d48ae50142 0x14d40ad87390122 0x58406788bb01f6))) (q (q (w 0x76c18c872300c2 0x2472020c0370252 0x10405ac86d0c96 0x65a020c0370252) (w 0x10345fd832f19ee 0x84c11c86411232 0xbf4162826b04e6 0x26c1288a4b1d3e)) (q (w 0x14d44878041012a 0x1840ad81610a66 0x211439c8129003a 0x7601b80cf1176) (w 0x95429a809100bd 0xc743d687a31a82 0x298401b801d117e 0x28ca00ec7390252)))))))) (q (q (q (q (q (q (w 0x1c942f086270f92 0x2cbc48c87270836 0x15bc0a78a65123e 0x2ccc29785330b0e) (w 0x374094890f0122 0x90439c84f1063a 0x22ec00e87ad04aa 0x10601b8029019e)) (q (w 0x9d4232860d0a15 0x2fc21581f70cb6 0x292c5268d7b0f1e 0x1b435d85351422) (w 0x1e8c12082550082 0x4a418e87ad09e2 0x10601480370e72 0xdc5268a0f1239))) (q (q (w 0x6a45af891c80bf 0x17c23c87230a52 0xdc01d87390252 0x18435d801d0a6a) (w 0x1c8c0488b3280bf 0x65e09484791276 0x2ccc0edc56f1cd9 0x954050809103ca)) (q (w 0x65c75881a704a2 0x7403080dd02c6 0x298402088bf00be 0xdc01487390252) (w 0x7406e81da832f 0xbdc06141db8a66 0x248425e8ae9123a 0x161c5ad87870b76)))) (q (q (q (w 0x37404881db0a5e 0x55c02f803500c2 0x22fc0cb85330ade 0x1ce40948a610082) (w 0xe3c01b8029003a 0x2d601b80b482af 0x2cbc48c87f70711 0x259c48f87210e1e)) (q (w 0x2d40ab8a6508f2 0x17c48781970a66 0x37402088bf007a 0xdc06788bb003a) (w 0xa439c812914c2 0x1062d8834e803b 0x24ec1aa84790122 0x17e00e80290252))) (q (q (w 0x14d463687471eb1 0x11e438787211f8e 0x10202fc05f0052 0x178c32186270856) (w 0x90423c801d00be 0xa4094893b06aa 0x169c0f28e9e8083 0x14cc63685291b9e)) (q (w 0x4a423c87230082 0x292a020c0290e72 0x373c75881e50696 0x14cc02087390252) (w 0x7940b1405f8052 0x24460740b580ce 0x292c0508a31036a 0x2a341288255016a))))) (q (q (q (q (w 0x4a4299805f18da 0xa602080290e72 0x1041c789d50039 0xe8446940418052) (w 0x141c79a853880bf 0x10402f8ae91d62 0x55e399805e819f 0x55c239419794c2)) (q (w 0x33e06781971146 0x55e1b186fd06d1 0x13f42038ab5119d 0x141c0708c330292) (w 0x90402084e515d2 0x33c02f856f04aa 0x3e40738508832f 0x15bc27284ff134a))) (q (q (w 0x32e471241db83a2 0x101c0ed84091182 0x178c46585e116ae 0x13f441c8b7f11a2) (w 0x22e4272856f032e 0x954020805f154a 0x1b429c40cf819e 0x56a0cbc15f02b6)) (q (w 0x65a0edc0670bb2 0x30f20cbc0410a0e 0x1d1c46581f78c86 0x1ad403081610a72) (w 0x1c7418e87a11146 0x1ccc76087210e1e 0x141c0cb81a900be 0x24ec1aa8241149e)))) (q (q (q (w 0x9960678e9f0082 0x3742b78b390081 0x1e82132c2650513 0x178c31286b50b62) (w 0x14e46f888cb0c86 0xd6438e831d1146 0x76c0b080bd0e66 0x9940338289032e)) (q (w 0x141c1aa8241149e 0x33e02080cf1276 0x1c7456685870f35 0x46446987331c02) (w 0x104067810b0272 0x1ccc47088d282c3 0x23045dd89a2832f 0x9c20edc507086e))) (q (q (w 0x228c11c83530192 0x196c4b28a9101c2 0x10428381db00da 0x32609281210216) (w 0x4940508ae902c1 0x33c064811911a6 0x19140f941618272 0x2e545e2814b03b7)) (q (w 0x20e4283834d119e 0x32446581250242 0x52e46980cf0082 0xfe55a803f07bd) (w 0x38432181f31182 0x49441c8507178a 0x32408c88d31196 0x25409c80cf0082)))))) (q (q (q (q (q (w 0x202445188cf02c2 0x10408581970242 0xd440a54161819e 0x4e4064811902c2) (w 0x2bf445140c9819e 0x4940908067186a 0x25c25b88a2819f 0x121c451414b95ce)) (q (w 0x37247604161896e 0x228c520831b0456 0x234c39985fd08e6 0x29045738bfe832f) (w 0x30a132c5fd119e 0x2b9c54982650106 0x19c0f288cf09b6 0xc740908a811d82))) (q (q (w 0x234c0cb824d1146 0x14dc44641978192 0xe840cb426580da 0x184c1e88256832f) (w 0x77c0ad803d00be 0x29040b0814b024a 0x2c2fe80c9119e 0x52e0cb823900c2)) (q (w 0x32740b0c6d31acd 0x29ac46841979946 0x844754867a84af 0x1652145c24d0636) (w 0x1b34467428f89ae 0x1e643cd85a50142 0x3247608ae90e3a 0x4e408c88d30e66)))) (q (q (q (w 0x79417942eb8296 0x228c120847285e7 0x53401a8e0f14c2 0x2dd40ad40358082) (w 0x230421682f3006a 0x38406184a1156a 0x233c5e28ae709b6 0x10427288cb0a0e)) (q (w 0x4e408c88d30e66 0x79403380930296 0x30a197c0c905d6 0x9546fe8079051e) (w 0x79409080cf1146 0x19c0498afd05be 0x136c01a80c280f3 0x1e40ad88cf178a))) (q (q (w 0x232c28385371182 0x46446987330082 0x794033814b0272 0x24c19782df0192) (w 0x1e405a403585d6 0x52c175832f006a 0x10ac74b40358192 0x3ae40f2829d02c6)) (q (w 0x101c51640798142 0x16642bf85d6816b 0x32639489d88187 0x2bda067c9fb1209) (w 0x1974132414b89b2 0x2840a58a4284cb 0x52e32e8ae707be 0xef45768a45171d))))) (q (q (q (q (w 0x6ae0d5855a851f 0xa762fc867d0e49 0x8fc1358b5f00dd 0x7a40d2800b002a) (w 0xb7e1aa83f3190a 0x1772175c1e907e5 0x245c576432f89b2 0xd3646283f28697)) (q (w 0x1f2a1a7c65b04e9 0xd4e0398071060e 0x824457851b09e9 0xea410780150d86) (w 0x240c32986d50f2e 0x1ddc3a984810c9e 0x83e01b88768413 0x22ba1adc1b51235))) (q (q (w 0x37468f436384aa 0x22b4046872b096a 0x141c5e288b0811b 0x20d404681db0082) (w 0x22d448888b30082 0x285c0ad408d810a 0xcd443081210a72 0xa0c45841db9036)) (q (w 0x19c0ed8c89104a 0x3804760872905c6 0x141c1d088b5011a 0x214188889f0082) (w 0x22c2046c899114a 0x22d448881db96be 0x206c44f80850742 0x22d439983590242)))) (q (w 0x227c04283110742 0xe8445a8a510507 0x206c0ed4369913e 0x1ccc04284731222) (w 0x76e44f83a1116a 0x1dec31105c5 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,572010484828921908),(2,145658135095417907623300921830533836619780),(3,9408947495603906469990),(4,38386973738387539285450758),(7,128657491853445),(8,8389353492),(9,1085497267938001089),(11,128657491853459),(12,128657491853475),(13,131952268165252),(14,100615582302272),(15,29139474128901),(17,30226724546061884549439494),(20,100615582384214),(21,454903697558937605),(22,552186244958834735082623836293),(26,824257698123489332),(27,12953510041),(31,72845197114707433351159941),(32,12282175574),(33,8892389116999154401382),(38,454893802491322393),(39,17047134334),(40,132506789388390),(41,1085468127322505318),(44,328780366661976081),(45,1188963496839159812),(46,1188989885118226436),(47,139650056855604),(49,1085497266058690656),(50,9408924963313058062432),(53,8560194570494498078865),(55,900803498022609028),(59,9408708771834145546294),(60,534850852725627303973444386903),(61,532505),(66,105564660236332),(69,9298059801251587825689),(70,7379562421229132873772),(71,1823983139865886726),(72,13423403111),(75,8892375604547917471897),(76,1144045712696524903),(78,1107988324952621200),(79,15905841277),(80,11678236816),(82,1085498367449604297),(83,2150175605558333572413412574863366),(84,3837283095438648680465),(85,1148550411902967904),(87,562985691509088262),(90,108308808376356),(97,9408979008708079255648),(99,73753182904656193365049544),(100,1139536612088520852),(103,1080966171660394551),(105,32439284211731),(107,8389435469),(108,117658147291287),(111,77078245457959034073325640),(112,14362927207),(113,869294795788353590),(116,4611983285143208304646),(117,9297978736455878959163),(120,631424986016823653483358371992),(121,77077913376017367132479591),(126,250093812170438521828048805894),(130,12080840853),(132,572010485164728400),(136,30238650343444),(140,125352848924696),(141,84023517550922875531362322),(142,15369789542),(143,66195256380948201331654803),(149,9076667379610173989008),(150,1085493416425791651),(153,819742003801809042),(154,963857191877664914),(155,963870386419851410),(157,15772442726),(158,1053967672365301863),(159,680118862427136020),(164,900820541056540744),(165,4888625275893794862608548554326152),(167,900820541056557159),(168,1044935731011936392),(170,109961968525449),(171,34088820228122),(176,311992929976338370547667189790),(183,571991241496305699),(184,860290345447309456),(186,1026930677746540588),(188,8389492833),(192,1085478023263002777),(193,1044953324540158054),(196,8191327264456200888467),(198,172881056776391677436787119654297764478982),(199,4501464956885210161158),(201,628946386445522120521265848423),(203,311992929976338366148949295124),(205,33550126707739511895506948),(206,55531511930953),(213,75566055071195379098968215),(224,14462540113055049785350),(225,1053967672365326439),(228,1139543212648341685),(233,8744783629308025028681),(234,135805726679142),(235,609136625364445089288950341687),(237,60755606809617669652004908),(239,88521357598816),(240,106113677910112),(241,936854835633987724),(242,88520954880096),(243,106113677860960),(244,106113677795424),(246,1044931882184286341),(247,864779649745551457),(248,8523849836),(249,38085000704554443385413638),(251,60480052568102),(252,140203907735654),(254,69825498669118),(255,8117504251668567629920),(256,127555161317512),(258,950363987262193814),(259,131956697014375),(260,77078356151941423447769190),(261,9224480056517621768355),(262,130306959990909),(263,869295344939532312),(274,999917878492004448),(280,589316889170314816692704206903),(285,9076897086833958805682),(291,1324087980348203042),(292,72241877830976194833612903),(293,1017916331868324003),(295,11208515686),(297,11745419366),(298,12282290278),(299,9297969730908307488813),(300,100617059360870),(301,819750800901554279),(302,9408924945718522970248),(303,507614962566603457268829946001),(305,95668116070537),(306,1085478024403689568),(307,9002826357370356768855),(315,77077913236396429747724324),(320,12012920852),(321,60755606841143967159255084),(322,572004985391734809),(324,100615582818401),(325,609138740984881639562977280103),(327,8560194579842024792230),(329,8389353540),(330,1148555360108003430),(334,609140252474319156062939545763),(337,9408924975956904779872),(344,68726725247035),(346,68725986828313),(347,122601385418777),(348,69822948196399),(349,77077913362523062065946720),(351,1648386740300103743),(353,563008784206323785),(355,37782658402522917226283014),(366,1024025),(367,2687550169502335847206266948377234401484013664),(368,132503030833310),(369,1139510223473680517),(373,869299193499492448),(376,1085498365838729361),(377,65289668897452741293645920),(381,68726255525933),(388,14499438109751106387972),(390,68725651382317),(399,72846340952455439746900071),(400,120409074065540),(401,5071211541165355067697820354396340),(403,8892375604549394178212),(406,454892702778368020),(407,1085478021853487244),(409,9076766468696171503718),(420,534848434689552156425470795826),(421,76775681781502121390563431),(422,869299193499730016),(423,1031434827398938760),(425,314456719542172238963349233670),(426,104465886920854),(429,1004424227301351521),(430,463918595274227734),(433,1148547110884794470),(436,76169743091631015163428908),(437,549471593488007187),(439,3006729),(440,100065961246871),(457,6174728217),(458,4362559519),(459,73751190426584610029969559),(463,134152566628500),(464,1040449),(465,14610105065593773359110),(466,549500184615862322),(468,105014904578210),(469,4686036000755170156599),(470,3800421132487614685207),(471,17614238565688953697295518918458474502),(474,106115691405456),(475,9371810715761507786807),(478,1139511323186634885),(482,119988322805685195720671236),(490,1144019871287689398),(491,69825297080375),(492,72846599040244785240850534),(495,1085478022793167006),(500,8389238829),(504,140202968072382),(506,89070240825411),(509,1139536063003131962),(511,108312768168068),(512,109412279795844),(513,116009349562500),(514,124805442584708),(522,1139546511585804493),(524,11953940561512800755716),(525,16980599013),(530,112163609419908),(531,125357748953220),(535,38387305919409498479984711),(536,139100368142394),(537,562986240862167046),(538,118210990497894),(539,14362935495),(540,9076870068534930620518),(541,9076843043636752203878),(546,12913288357932669026327),(549,999920078052008032),(551,1053962173263904895),(552,1085473625216409702),(553,74357535088955371765809255),(563,1463728159052103746),(564,16980598849),(565,8892321554207039815776),(568,32947139744651717296799788),(569,1107986124788408467),(570,628946385855136236521752100960),(574,120407396073604),(575,129203489095812),(577,9335133491116314493033),(579,1044961019913699491),(580,604169449632310616287762726980),(581,490949539156009030),(582,83571407069208),(583,1139513522142052404),(585,8892402627796157202577),(589,1085498367650930864),(597,486445941139251236),(598,8117535780712035377248),(599,130857253134438),(600,1031434278112747622),(601,628940038920755726285538467936),(602,1098978926540390548),(603,1044961019443748997),(604,1139543212245663925),(605,66498890009090488085520480),(608,20771155050723043823357217581513940998),(610,1513254010118275088),(611,29017208385589903601303558),(613,3837377684774920232965),(615,132505178579040),(616,163424709612943488351884935172),(617,8892303531561588949088),(618,132505178546272),(621,132505178087520),(622,941364485729419361),(623,1080978823225868432),(629,170158797841034074156605337931620347330564),(634,119861130453138),(635,16980598910),(636,468429892154064917),(637,119989614136321549866778630),(641,70126147164357730204156036),(644,31133492715769044853112836),(646,9335137998015416631398),(648,69825498636343),(655,1143983582974091317),(656,122610379333728),(657,968380035039117456),(659,999917878962077846),(662,139103053652064),(664,119311441666144),(665,119311441272928),(667,119310501748832),(668,119311374549089),(669,119311374155873),(671,76472712537912404239499447),(676,1270060728543592475),(677,6107389972),(683,170159296342070068353503555246717845684228),(687,1148557009375502556),(688,2535541388934040735788810249805830),(690,9076870068534930358374),(692,1783450743219552262),(703,139103053766752),(704,140202699579488),(705,121510666272865),(708,1783483732595408962),(709,8191327256760424734816),(712,5111702075203633499932525832765564),(713,9408924960013986291808),(715,8032096675049588280127517135863814),(716,140202699612256),(718,14757962765303624187934),(719,12913288357382577635358),(720,122610245099616),(721,122610244640864),(722,140202699120736),(723,122609976205408),(724,122610379268192),(725,122610378874976),(729,1004422578033639521),(731,1144036915530088606),(732,132506520682669),(738,122609573568608),(739,119311038685280),(740,121510599204960),(741,122610110832736),(742,122610110439520),(743,121510598811744),(744,990910679237263456),(745,999920078052524128),(746,999920078052130912),(747,999920077515260000),(748,139648782508177),(749,1085478024068251801),(751,19949268479188367631859716),(758,11073413173),(759,1071984267951915110),(761,4612140918277193170950),(762,1080995317913337959),(763,15235047526),(765,100067035111527),(772,9408839397670125191322),(777,1062977070777794724),(780,8255144004),(781,1144045712696664167),(783,9408965512751395643457),(788,1751925545827958790),(789,1765436344710070278),(790,72846340857886445178503264),(791,132506789159014),(792,131404995551334),(793,73753367390111328970047688),(794,1805968741356404742),(795,16577388646),(796,15638012006),(797,38085258972476226149040174),(798,1071974922304405606),(805,16175145062),(806,16577650790),(807,17114783846),(808,132507192090726),(810,132507191599206),(815,1031442525658071142),(817,17046683700),(818,75566940623001156840759443),(820,1099008066819743846),(821,67076786675762),(826,1067478471247413351),(828,9408920463560983109806),(845,1139539913912131717),(846,139104127500332),(854,1841997538375368710),(855,1139543212245418086),(859,1837526928123854914),(862,1085498367449342054),(863,14610114067294798987270),(864,1648386740300103726),(868,9408924959464767225958),(869,9408965512754617835616),(871,134706349072486),(872,77078245444455934121615535),(873,1769972933713297474),(875,8892402610752518905958),(876,499958389288804420),(877,9003096604688644874421),(911,1806001730732261442),(919,1135024765922148449),(922,77078024097037848086650982),(923,125906229338259),(925,1148555360107487334),(931,1099004218328031365),(932,986380137414033510),(939,75566866754951270469378150),(943,18112881600839644942529369742768226310),(952,1148555360107741286),(958,1751958535203815490),(964,8892402629997261037664),(965,1004372544080166974),(974,140203706269886),(975,7674638256168789745804),(977,1108003718585311379),(978,262470491963644309505084358662),(979,14499438098204019703812),(980,55528894341145),(981,1098977825887903892),(983,14610393299268996825094),(984,32039744327097051387052036),(985,15089733908562725355524),(986,2150175605558333572413412574887942),(989,3252489),(990,14610384323408709820482),(991,55530236583961),(992,4612140918277193105414),(993,262473817026188621641226010630),(994,8389492756),(995,15089873537195483340806),(999,2535524052635556007099489067450374),(1001,563006584914460716),(1002,53328461643796),(1007,3252519),(1008,73753367358584480565854340),(1010,16106659893),(1012,2150098839976533167854894152990724),(1013,255035597656455968619560566788),(1014,77078245480487477638078566),(1015,609139345078856573100894658696),(1017,262470491963644302907209203716),(1018,89070240825351),(1021,1135013221117165626),(1022,6510329921),(1023,905311496300560480),(1024,631424986976153437154991472832),(1025,69827377856604),(1026,91817744228407),(1027,15053106174029839482925),(1028,135252682399907),(1029,32039854998554296940249104),(1032,1148557008100139191),(1035,8892272005814508617824),(1038,486445941139087396),(1041,900808995714924616),(1042,774708206148550700),(1043,119688268314308807794114605),(1046,1026909785281298532),(1047,6510215193),(1049,1148557009375182950),(1051,9003096605238198829158),(1053,9076883580983482564710),(1055,9408924972658705547366),(1057,102261359853621),(1059,8781695138458540515430),(1060,963859390498111574),(1061,77078245480487477100920976),(1062,76775681939150651088568423),(1064,9076829499850306502758),(1065,1139543212245450854),(1066,68726255485001),(1067,8191322758109136601190),(1068,9335106465118758625376),(1070,609140252252913184584141783142),(1071,1085498367650955422),(1072,7969817698090406273160),(1075,1031434278112796774),(1076,1148555358362910816),(1080,8892402629993502482528),(1082,72845787460067834996326496),(1089,729666712316706840),(1091,8892330561403274535008),(1092,68726255525961),(1096,1148550411030372527),(1105,810737003167514676),(1107,1085498367919333552),(1109,1031423831611482214),(1119,864780198695960640),(1121,139104396026076),(1122,106114550341728),(1124,8892402629995650195614),(1126,8191345278856522702944),(1133,819744202422255670),(1135,5071206579127446724870886124199972),(1138,1085497266528657581),(1140,9408965510004562772064),(1148,262466260354309245034119086084),(1149,8389492813),(1151,106115422937190),(1158,1134996176338190460),(1160,1148518522441425049),(1161,869299193499557984),(1163,1144046809993322599),(1170,7969961828124573556832),(1171,8892321554206771380320),(1172,999917878961954963),(1173,112163609419925),(1174,8892402627794479226976),(1176,1135024762163830837),(1177,604187585733610511715073278157),(1178,6752228994339518447752),(1182,549494685379813411),(1186,1135007169977425945),(1188,72845197015620544632070284),(1189,631423777865843862139437424736),(1190,463922444504809545),(1192,495452590436966473),(1194,1085468126114545766),(1198,631424986976153437153179132000),(1199,1139539913710534820),(1200,1085498367919390878),(1201,9297974253752878801020),(1202,1031424930250555494),(1204,6510116917),(1205,8560226109437932273733),(1206,1144046811872215093),(1207,1135007169977425940),(1208,563003284164878342),(1209,999917878962077875),(1210,72845971977059711321309280),(1211,9335178535351072923668),(1214,1085498367919104102),(1218,1139542662825353312),(1219,2211032737889233837254991509766148),(1220,2150192940044019912525496378040326),(1221,125909316288644),(1222,15905824788),(1223,125906363768934),(1228,1108018015256371302),(1229,76473782561672965675090022),(1233,125907370434662),(1235,423386197889835030),(1236,436896996973273119),(1237,529896674200265659208277532805),(1238,104465887019110),(1239,631424986090615133377421058144),(1240,100617260548198),(1242,864796144299327633),(1243,14832083052),(1244,486444289992704006),(1245,15906611325),(1246,8375637058863494217830),(1247,1024122),(1248,8389492795),(1249,1108016365787439206),(1250,77078245480477031673372816),(1251,7084410014100092207265),(1252,11878801470),(1253,69823350890544),(1254,15905824890),(1255,138554237493452),(1256,628950013407439397946630979687),(1257,9076883552392757444710),(1258,6510092350),(1259,12818587713),(1260,1099004215442186388),(1262,30240126828564),(1263,3691421716),(1264,3959857188),(1265,77078245475973432046002320),(1266,434226),(1267,483381),(1269,9076883580983482826854),(1270,450613),(1272,14647012050793696116740),(1274,73753035317166412366160005),(1275,1107991623756079127),(1276,1085495065290276966),(1277,53330676506679),(1278,1085497267937640593),(1279,1085497267937779857),(1280,1085493418237755565),(1281,109963242962999),(1282,3959857172),(1283,139104127500388),(1284,1085495064686436497),(1285,13221666898),(1286,1085498367650955457),(1287,1085478022927384729),(1289,105565599989805),(1291,95668317397088),(1292,16107618357),(1293,17614096549201299169272596107070947334),(1297,68725987065881),(1298,3837386685926860963862),(1299,1049449226176331828),(1300,1085498367919587521),(1302,56631627382820),(1303,1071982619825324134),(1304,905311496300576864),(1305,6510116884),(1306,11878793260),(1307,1148550409419677798),(1308,1080995318114664551),(1310,554003234286264358),(1311,5839028244),(1312,128105185050676),(1313,70126110063690805182267524),(1314,12953460894),(1315,1044941228704391304),(1317,9076622340864248823952),(1318,12819243169),(1321,106115154436246),(1323,131953609580564),(1325,70125667436400930001584260),(1326,1148555359906439351),(1328,135252212474006),(1329,8412580045369423429668),(1330,8389402644),(1331,8389361723),(1333,69827377799213),(1334,9408924972660584398950),(1335,8191327264458147430550),(1336,64987511238522682488291475),(1339,9408979020804586471526),(1340,1148557009576886492),(1341,1148550411298725990),(1342,1085471976083292262),(1343,9335178535359596765316),(1345,1085495065693233288),(1346,1139543212446843053),(1348,102266795630643),(1352,1044961019913592968),(1353,132506520494216),(1355,9076653868811560362128),(1356,1107991623756079254),(1357,140200686117008),(1359,3959857177),(1360,1148550411298848870),(1361,102816619552918),(1364,9408979020804519493833),(1366,140200551866512),(1368,1085491768299282534),(1370,1085478024404041873),(1372,1044940128723001480),(1373,8389361715),(1374,729666712316706881),(1376,131407210209416),(1379,571991241496346666),(1380,631424986902096203095028564022),(1381,468414498119122961),(1382,6308945942),(1383,563003834994483255),(1385,53329870921750),(1387,486445941273698340),(1388,1071984267951890534),(1389,132504104607902),(1393,1024108),(1394,122607426191521),(1395,16174686366),(1396,140200551833744),(1397,10805059646),(1398,106115691372688),(1400,75566940622974765004636292),(1402,9408979020804519690448),(1403,8560226109437932511365),(1405,9003056068993060487301),(1407,106115624018065),(1408,3557064729),(1409,563006585048571949),(1410,3691397127),(1411,7932969247040450445456),(1412,684579032687542296),(1413,72539460291987127899766800),(1414,83015275585556),(1417,1085497268139327681),(1420,29140413874201),(1421,127557375934609),(1422,139650460008501),(1423,1144019866924359705),(1424,67103315980378607386345627),(1425,9076798001593163866135),(1426,1085497266058690705),(1427,55531511816212),(1428,55531176271892),(1429,468429891147431956),(1430,55531847360532),(1431,55531847360565),(1432,8389320729),(1434,59380540940361),(1435,6174728260),(1436,6174728212),(1440,6510092336),(1441,55529297059885),(1442,60480052568134),(1443,1144016568389640217),(1445,7969961809430661243028),(1446,106114550341785),(1448,391847256133091353),(1450,50581091942420),(1451,134698496720948),(1452,3691421732),(1453,8255143956),(1454,8389484589),(1455,1085478023397146782),(1456,55530840727605),(1457,68726725247027),(1458,1130507972357013670),(1459,35738289037351),(1461,1085478022054920328),(1463,864787346528338064),(1464,35738087776288),(1465,68726255214637),(1467,30240126844950),(1468,15905824860),(1470,8389607521),(1471,8389402683),(1472,753717),(1473,139650057355361),(1474,105014568083506),(1475,14351864145614343290884),(1476,69827377741886),(1477,53332421566534),(1480,1085478024068391014),(1483,131403183644834),(1485,68725651185684),(1490,8523849820),(1492,9003096601389707141321),(1493,1080989263283986477),(1494,5839044630),(1495,8389361732),(1496,13221470300),(1498,105565330604085),(1499,6174728245),(1502,77078245480487479986880614),(1503,963875879548092436),(1504,1139543212648046694),(1505,9335137998565373460582),(1507,563009333223661604),(1509,8560284664479895593158),(1510,9076793500193768792262),(1511,98967120683154),(1512,100617461874790),(1514,6752323570481449033864),(1517,73753035317191151377784965),(1518,9076798002144061104275),(1519,68726725247044),(1520,1148520721598849171),(1522,1085498365368909926),(1525,3210102802482041643047),(1527,8191327264457341788313),(1528,138553766961252),(1529,8891902648513798266905),(1532,128108473974828),(1533,55531511816228),(1534,1810485),(1535,8892375604549595537584),(1537,869278850789572753),(1539,864793391425880128),(1541,1071986469458567338),(1545,9408924974858399776943),(1546,9408965510005637259447),(1548,35737819275309),(1549,1148553159742546110),(1550,38085258972452033805811718),(1551,968378385771675807),(1555,1024053),(1558,468429891953041478),(1559,68727664902241),(1560,9408965512754617630815),(1561,463924643527991334),(1563,51682885427225),(1565,8389361684),(1566,495453140528439334),(1569,59380540940324),(1571,73753035317191153793925252),(1573,1053962173263855674),(1574,1053962173263740972),(1576,9297974263098257735804),(1577,1053962173263904832),(1578,1053962173263806516),(1579,6174449683),(1580,1139541013557887076),(1581,1085493416090173576),(1582,3800295016303744548899),(1584,9224362949183414984863),(1585,468429891482976276),(1586,463926291855884326),(1588,73753035317191153861173381),(1591,1085493416425816200),(1592,1053962173263822902),(1593,963857191877664917),(1594,74356833937019841417511061),(1601,6510272537),(1602,963858841145106578),(1604,1098977825887821971),(1605,6510305300),(1606,463926291855712301),(1607,1062975419631042693),(1609,1026922981165604956),(1612,69827175915551),(1613,69825498669115),(1619,114905475416096),(1626,1135037413527871660),(1628,1139541009933041716),(1630,1139541012483932224),(1631,1139548160853319900),(1633,1135035763589218428),(1634,32439284260889),(1636,604187585659792006923771216004),(1637,9003074083389556687011),(1639,53332152868889),(1640,34088820334614),(1643,12214222855),(1644,753731),(1649,69826370822199),(1652,1148553161084854494),(1654,486447590608248900),(1655,125906363785364),(1656,1024059),(1657,67076786372627),(1658,67076786446355),(1659,4563836947),(1661,1040509),(1662,75566940623001157109194899),(1663,486445941139406916),(1665,631424986975536369779744694342),(1666,572024229194113079),(1672,2147688470),(1673,55528894382085),(1675,69825498456095),(1676,53330676473887),(1679,1024020),(1683,3691421721),(1687,9408303396187145691161),(1688,4058752127208035762198),(1689,617050328923709510),(1691,6308945990),(1692,125359158239364),(1693,3579082699059235028996),(1694,4612172464368527310916),(1695,10256632915856673923093),(1699,127554490114181),(1700,68725987008532),(1702,8389435465),(1703,75566645439072129009574063),(1705,1004420376862843026),(1706,631424986976139925256530575535),(1709,1024091),(1710,8389402715),(1711,1031449121452834983),(1712,391851654649405465),(1717,815242252465094680),(1720,1085498366040285360),(1721,604187585659792006923771355299),(1725,9076770979995400216723),(1728,9335115478367811158212),(1729,999917328065290387),(1732,434195),(1733,6778429485),(1735,1044945626281050265),(1743,68725986730009),(1744,1148557009576755309),(1747,1085497816955330684),(1748,972864940955304072),(1749,7969817686545936883848),(1750,1085497817693896837),(1751,9408663733091710558361),(1752,794677),(1753,9999671349),(1754,55529028624429),(1755,436899744678412305),(1757,486445941139087405),(1758,563007134804385837),(1759,8389484645),(1763,8523849825),(1764,127554490237073),(1765,14647102120587623063570),(1766,125358017388681),(1767,972865490711134341),(1772,50580018069509),(1776,114905475432540),(1778,130307430326404),(1782,8892375593004522053808),(1784,125907571703941),(1785,572024229798092847),(1786,7969961801734012739720),(1788,1031438677367636101),(1792,140200014921903),(1795,1148553160883134647),(1797,1107986125593821343),(1798,1085497817693896828),(1799,463926292795432998),(1800,53328461635604),(1801,436899746289295377),(1804,55531847360537),(1806,135252481073327),(1809,8560190076241860485272),(1812,1044945627421900945),(1814,1112518865903722660),(1817,3837377684774920298501),(1818,65289890285396626502729873),(1821,1098977826827346053),(1822,12483076149),(1825,56631627423780),(1829,1112518866104737967),(1831,138550545735732),(1832,9335137999113988522038),(1833,9003096604688644874404),(1836,463926291520135173),(1839,55528894341140),(1840,454896001514577940),(1841,486445941139251220),(1842,59380406493204),(1843,9408924974310053511344),(1847,50583038238745),(1848,9335137999664684048585),(1849,69822948237350),(1850,391847256133115929),(1852,14499555202240765665286),(1853,54429986775078),(1855,1026904284635504661),(1856,1053962173263970376),(1862,486445391383273517),(1864,1053962173935091798),(1868,90716957892709),(1869,1085493417231163558),(1870,35738087776304),(1871,855784545118765200),(1874,131956697792617),(1879,112163609419913),(1884,905319193217540233),(1887,131953543389330),(1888,1148518522240049296),(1891,8892402629997261103249),(1894,532372252379549026161985265815),(1895,1053967671761666148),(1898,1053962173263577112),(1899,73753035317191154129772708),(1900,12818325536),(1901,8228112653018759348398),(1902,860283197883506850),(1903,140203706245335),(1913,9335137994716479037604),(1914,6510272565),(1915,79792941346134117385961476),(1916,40878142403238244656550303942065725589),(1921,76473450488750592482508852),(1926,47833453600787),(1929,7084364964907732607040),(1933,99514124288044),(1934,125356808290357),(1935,125357748199527),(1937,117659824562262),(1947,4706034071859358215387355275894882),(1949,138550545735777),(1953,125906229543060),(1954,864790645331607616),(1957,1135006622973837436),(1958,1085486270942593169),(1959,139100770697260),(1960,6752080344761731047497),(1961,21103644603738430964414118422443728902),(1962,56631157776457),(1967,60480119693379),(1969,9999974487),(1970,6778667085),(1972,1139520669034807354),(1974,130299040931876),(1986,1044935730676400291),(1990,59380608049219),(1996,968374536876777616),(1997,3556933651),(1999,59380406493220),(2001,534852968530387177594783252633),(2009,57181517660167),(2011,51133398310982),(2014,41543364890752995782598201984075350168),(2015,391847256401567769),(2016,563000535117389846),(2025,102266661806138)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480439 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98407080b508bd 0x14d445680bf04aa 0x2184064815b0426 0xef441280ff1912) (w 0x1ca40ed8351049a 0xf3c5748eb906d2 0xe8445a89110506 0x226444f8085011a)) (q (w 0x2d631c8182811b 0xe22064cf4f1139 0x2d7a0c1c08d064a 0x272413541db8426) (w 0x26b404e838f00ce 0xc6444f863704aa 0x3c340cd42838306 0x178c707842d12a2))) (q (q (w 0x9410982190506 0xcec450832b0652 0x2542141c08d0082 0x22c20cdce0f0336) (w 0x274705806712aa 0x38cc0cd863704aa 0xa0c3808303060a 0x60c18c833b1142)) (q (w 0x66e04680410c92 0x3804049814b1161 0xc6404683251d82 0x229403685fd0306) (w 0x10428380e10336 0x52c08c88b48297 0x52e2fe8139113e 0x274141ca091161)))) (q (q (q (w 0x52c31b82550c72 0x52e0c1819b114a 0x372454882391049 0x276239809d00ce) (w 0x5c6551817106a9 0x284412822b0495 0xa0c0b881250242 0x274389870715f6)) (q (w 0x2fe40a588ad0306 0x1f9204ec14b115a 0x22b444f808d0cb2 0xe8444f408d8296) (w 0x209417b84b682e3 0x5c445a8be11d82 0x274126808d1162 0x60c18c814b115a))) (q (q (w 0xaf4123408d810a 0x95204ec6230c4e 0x30520a5c241187a 0x1c6453d41718eb2) (w 0x224446285d68307 0x92e522834c8337 0xa0e12a8639051d 0xd32147c64b0de9)) (q (w 0x33ec45943519c02 0xd421b4c08d0706 0x22d4188833b00ee 0x2341c188b306d2) (w 0x1de04688b105ea 0x83e04680f5041d 0x22741bc8c271165 0x234107832b0602))))) (q (q (q (q (w 0x1de03b8899041f 0x22641c18cf11165 0x1dc1d9889d041e 0x282c0b24077811a) (w 0x14dc04a806900f2 0xc2c679407989ca 0x135429b8224811b 0x22c451a8c6e841f)) (q (w 0x2094077887700c2 0x1cac19c839f062e 0xf7468f80dd046e 0xd441ba8c9286a3) (w 0xebc2cf43518af6 0x2d0468c81d10732 0x20541d089d50ffa 0x14dc26943698e3e))) (q (q (w 0x17f40ba806d06d2 0x1d04248840708e2 0x22c46ad876d175e 0x227c042857b137e) (w 0x226c450883506a2 0x1d0c2c4435180ee 0x3ec44c43698e82 0x10621a8cd1f06a2)) (q (w 0x160421b43af88ce 0x7e4325879d107e 0xf1e2c3894c877b 0x185430b80510d61) (w 0xe0c44f43e7823a 0x1dc74e889a87fb 0x1de439483888833 0x108e3a8836107ba)))) (q (q (q (w 0x3840f982651149 0x20d404289af1152 0xa54321877b07ba 0x22b4211869d0b32) (w 0x2163a888b10abe 0x230c211c07b0231 0x21604288b51162 0x13e41b281f50fd1)) (q (w 0xacc37d84e901f2 0x19241a084fd0a0a 0x228441a88ad02ea 0x229403b889b060e) (w 0x257c757826a82eb 0xe241a08241046e 0x226c1c8830702ea 0xf7433082d700ee))) (q (q (w 0x1354379417586c2 0x5d4458869d0d8a 0x14b462683a1116a 0xb5c042855d0afe) (w 0x1dc44d89fb0832 0x5d6036834e810b 0x2ba1a7c3511165 0x22cc03b889b106a)) (q (w 0x226c4f680c9010a 0xe6c1a1408580ee 0x39e46ec89dc8193 0xe921a8cc570f4e) (w 0x2141a743618cda 0x2ce059880a810b 0x16ca1d2ca35114d 0xff20d7c559035e)))))) (q (q (q (q (q (w 0x2262042c34f010a 0x1dc44d808513da 0x2163a581d680ef 0x645b8001118d) (w 0x13721a7ca05119d 0x1f3408d43fd9d8e 0x10a626a88168833 0xf1437e821b0651)) (q (w 0x13f222cc8270ece 0x23e2230c4e70ace 0x119e3a5836702de 0x192c5de8a450ddd) (w 0x11c639d864f03f2 0x7e43778adb1001 0x238a23cc73b0c9e 0x262223dc7330e62))) (q (q (w 0x1a14324840d19b2 0xa6c1f544978d1a 0x178c32486010c0a 0x67c4a6429b83a2) (w 0x13b404784a18a2a 0x3ecc04e85df0fc6 0x23e2168623057a 0x1e9c18484ed06c1)) (q (w 0x23c4d480a70c56 0x188c15e8b8b1f66 0x764315408f885a 0x10fc04e41d9838a) (w 0x13260d0839b0b82 0x130c26bc5430b81 0x1ebc36044c39c26 0x7ec63244e19042)))) (q (q (q (w 0x151c2a2843f0e0a 0x163426485bf0b82 0x272264c6490bc6 0x10fc3828c6503f6) (w 0xe742df85c10a8a 0x132460e87810efe 0x178c7d984e10fbe 0x27632484c308de)) (q (w 0x91a237c29b07ca 0x170a0fdc1fb0612 0x10fc311430989ae 0x132601a88788987) (w 0x11bc2e087810b3d 0x31947078625087e 0x1ab440c81d10536 0x3ecc5a082db05b2))) (q (q (w 0x612237c5e30c92 0x188c1b080cd01a2 0xe742cf85c1087e 0xa6412389f1011e) (w 0x1e943428c43042e 0x7ec35688190816 0x1f7c31581d108de 0x2d0416c82db0ad2)) (q (w 0x3ecc14d83f70822 0x130a047c5e30c92 0x19242f18309013a 0x3341b086d2813b) (w 0x177c0c287dd0196 0x32e10b8299048e 0x1a14369881f057d 0x319431180cb1886))))) (q (q (q (q (w 0x6840cc85c1087e 0x2740478d171a32 0x104420583f70bc6 0xb640e886490536) (w 0x132a047c9d51682 0x1a34369409d8c92 0xdf446740cb8d0a 0x34664683ea819b)) (q (w 0x178c7d983a103e5 0x16c0878514830b 0x11602287bb13e2 0x13b44f881170ad1) (w 0x16e216894d0a2e 0x1a343d884a1098d 0x188c30084470db2 0x10b42f186491f66))) (q (q (w 0x188c15e8217011e 0x383c21686490bc6 0x28b421686491596 0x123c45c410f9cb2) (w 0xe14483419991a2 0x2a7c78e41fb86ee 0xa661c28076848f 0x2e5c14382c90ac9)) (q (w 0xafe16287988537 0x252a162c37f00ed 0x285c44342c98d32 0x1c1c3cd83cb155a) (w 0xddc03b437f8e12 0x11be34b8f02887f 0xb26362895d0591 0x1da250cae90f35)))) (q (q (q (w 0x1ec43c42ef85de 0xd0c18388b88987 0x92a263c38f0772 0x340c7aa424b8b4a) (w 0x95442e44cb885a 0x106c4cd44d78962 0xc1c1d38ac689c3 0x142e3b488d089db)) (q (w 0x23044a886ff1299 0x1ad403d887904ca 0x231c3b8879901c2 0x1c2438385870b02) (w 0x15c4186451b919e 0x357460c830d8982 0x151e45e88390a8b 0x1b34294837f1d99))) (q (q (w 0x21e443487970a66 0xcec02f807b0b02 0x151c38687090e0e 0x6544a6437f9176) (w 0xf9413287cf1182 0x1e6c070838f07c6 0x1c1c45e8839052a 0x356c46384e50e12)) (q (w 0x151c467805f07d2 0xf8a2acc07b10f2 0x2b341c781170f9e 0xfa42ac85870a36) (w 0x22f441c805f1ab6 0x22ec1bf88c70a8e 0x1924460437f919e 0x285c112451b9196))))))) (q (q (q (q (q (q (w 0xc2c6e586be8a8f 0x9041a383410322 0xf9452088cf14da 0x4742fe883907c6) (w 0x20e42a283bc8617 0xe3c46788bb117a 0x22ec1d588d30616 0x1802185c139117a)) (q (w 0x19243b386f9081a 0xc2c26143478d16 0x23041a388cb1176 0x1a3c2a187ce8617) (w 0x272c5d283e51932 0xe7439f81f11712 0xe3c2ae8fc08a87 0x149c3cd89af0216))) (q (q (w 0x160403d88790a66 0x1d7446387310122 0x2bc45c854311a6 0x20e445d88bd0616) (w 0xc2c6ae830c8617 0x22ec60c88bd1072 0x89452686f68617 0x135429885810f36)) (q (w 0x1cc451388cf0982 0x1a2c347873d0e86 0x1db428588d30d02 0x1d8c45e8839174a) (w 0x16042e9430d9832 0x14c446784d500be 0x150e26a85d28983 0x1584186855d0981)))) (q (q (q (w 0x231c60c830b061a 0xc2e45d88bd1072 0x1f3a186c5370985 0x13061f283eb0736) (w 0x13040de81cd0f49 0x30645ae8839117a 0x15666ad857d1176 0x21e42b0c0e104c9)) (q (w 0x1b4c26081c10e6a 0x1a3c3a188cb119e 0x142c46986810d16 0x30642ac8ba50eda) (w 0x1514283837f0ec6 0x2d7441c88bd0616 0x2fac61941c19176 0xdfe21686f90df6))) (q (q (w 0x1e9426080b10151 0x1da43b38fb70d1e 0x1dc4323842d06fe 0xe6c45c88d30eba) (w 0x30641c78391073a 0x70446088cf16ba 0x20e445e88bb0616 0x201c47d86b68153)) (q (w 0xb6c5ae86ad1ab6 0x6444d340b187c6 0x2a41f280b1032a 0x20e445d830b1832) (w 0x263c4d640a9917a 0x6562d282248323 0x2ec0e0c20104b5 0x80626e8b1b012a))))) (q (q (q (q (w 0x1da185c6f50936 0x1ec44544c18466 0x15162fb84048a17 0x10022acc07b111d) (w 0x159600c800f002e 0x1fb20ffc4d503fd 0x8cc6c745718c9e 0x7e402f42338cb6)) (q (w 0x99407086f51176 0x233c176865d09aa 0x15f646880a900ee 0xef40fc892d1559) (w 0x22f432583ab11a6 0x18ec4a843ab91a2 0x383c2f1840b048a 0x22f420385b91196))) (q (q (w 0x1142cb43bd919e 0x1804275805b0916 0x178c12182450042 0x28044658e0f145a) (w 0x11245658447097a 0x22f441c877b077a 0x191c46888cf05da 0x122c7a94021885a)) (q (w 0x7c468283e51be6 0x84469839d0e7e 0x20e4323842d0586 0x864688d5b117a) (w 0x2a403b82ed0755 0x234a022c8d107ba 0x15f443c8bf30d92 0x233c176804509aa)))) (q (q (q (w 0x23441ee80a900ee 0x8403b4045918e 0x8646883dd0152 0x84460857d0985) (w 0x8646383dd008a 0x20e401080af1171 0x9ec338402191a2 0xd445b40458d72)) (q (w 0x231c0f988c080b7 0x175c2e88581061a 0x9ee32188d31072 0xa542cc846f08e1) (w 0x11bc37942c38ea2 0x1e5c3cc8599149a 0xf2c3ce439d8ea2 0x1a9c23783890b32))) (q (q (w 0x1b341ce870714f2 0x1dec1ee827b142e 0x21e446188cb0586 0x16044d7427b80f6) (w 0x23040f988c7073b 0x1ec43c827b09aa 0x1d443bd83dd1072 0xb0c46188cb0c86)) (q (w 0xb0e03d84c884f7 0x1b440508a170329 0x135422e86f300d2 0x1a63628751061a) (w 0x392c15082031db9 0x257c3cb879d0cfe 0x3d5446585870be2 0x101c03488c103e6)))))) (q (q (q (q (q (w 0x231c07084e509fa 0x11bc62a80ab0d8a 0x9ec2ae857f0a5a 0x1dec03d88791072) (w 0x13542a340698ea2 0x14bc08584c6832b 0x904035427b8122 0x197413b83410426)) (q (w 0xbe43b18b57071e 0x204445b83071536 0x1c1c3cd83b91172 0x9ec463406b8e12) (w 0x190c3bd883903e6 0x261a13bc8c1116e 0x1ac13b42a181ce 0x1c1c3cd870d1022))) (q (q (w 0x1c2414a876316ae 0x22ec4eb806880d7 0x1d8c5ab864300d6 0x1c2438382950f36) (w 0x124401383ae80d3 0x1db45d78c3b0e82 0x150a035cd5b0ed2 0x1ac2ae856d061a)) (q (w 0x234445e872d0bfa 0x21e2035c43d00d2 0x162c46385371f7e 0x1bdc3408c2f00ca) (w 0xbe41c7872d0cae 0xefc45b8a9b09b2 0x22ec1dc88b90e8a 0x1c24383879b00d6)))) (q (q (q (w 0x22da032c06911a2 0x42c094856d1f82 0x23441c7852f0a66 0x8402d406b8122) (w 0x22ec6018a9a8043 0x67c0cb80dd0042 0x10b42f48bad0216 0x14e427284cb1eaa)) (q (w 0x1dec45e806b118e 0x1a4323879b0e1a 0xa5403288c10e0e 0x290407940218e12) (w 0x22f405487d280d7 0x1ac45d805b11a2 0x8429288c70996 0x1e6c386872d0bfa))) (q (q (w 0x191c04880690e0e 0x1c2414a80651182 0x9ec69788c68043 0x1ec45d83bf116e) (w 0x194460802110f2 0x1c24386879b052a 0x1a8c03b40218e0e 0xf940de80b080cb)) (q (w 0x1a94227406b9832 0x18bc42340b18d2e 0x65e178807681e7 0x11c213bc6a51da9) (w 0x1a5c13b427b8ea2 0x9de0fc8edf04f6 0x28da13dc52d1da9 0x9de21e8277086e))))) (q (q (q (q (w 0x22543a289cd08e1 0x1ccc003887d04ee 0x9de3508932800f 0x60c00342f180a2) (w 0x1964196888e800f 0x1dc18082f50dee 0x1a941bc838510fa 0xe0c43c80fb0932)) (q (w 0xde4730887c8307 0x157c1c2888f00ee 0xe0c43c80fb0306 0x10b45a2888e8307) (w 0x16b460d888b0abe 0x297435a81831daa 0x1ccc1df881102e2 0x222a0b8c751000e))) (q (q (w 0x14b40878ed50156 0xe1c53c80770afe 0x10b45a241838e52 0x175c0dc80d0861b) (w 0x16642bf87970dbe 0x1a5c35280771daa 0x1d4400387330d4e 0x177a068c17110fe)) (q (w 0x86435a862516ce 0x18147198797071e 0x21e42c0886919ee 0x10340f981831116) (w 0x1d440b8887f01a2 0x1dec19d88311102 0x1c2f186470e66 0x220458185f281a3)))) (q (q (q (w 0x34444a80071062 0x1ad4186888a8307 0x972196c79910d2 0x8bc0a585d7016e) (w 0x1dc46486b50f2a 0x1da43b3855d0d16 0x21e457484db07a2 0x1d143b386810306)) (q (w 0x1c32383c910fa 0x22520c1c0d1112a 0xcb439e80d1137e 0x34639980070306) (w 0x1ad4312824106ad 0x191c2f183191c0e 0x21f2003c733000e 0x344003818396fe))) (q (q (w 0x60e1e48182800f 0x21fa003c0d1000e 0x2254068817113ae 0x1ccc30f425d800e) (w 0x3440b8887f0ea2 0x1e12e8007112a 0x1da42ae82bb0bad 0x60c26d8aeb0e8a)) (q (w 0x2ba41c78007111e 0xefc43f83c910fa 0x1a7c4ff838881a3 0x1c44780d1112a) (w 0x3461df83c915d2 0x223c03180071109 0x9762bf827a8307 0x9ee39582371dad)))))))) (q (q (q (q (q (q (q (w 0xdf443e8b7110fd 0x1a9c03b8db510f2 0x30a15dc69f111e 0x221415d84d50372) (w 0xf7441888811372 0x3b54340848d112e 0x1a7c44786970d4a 0xdf44fd887c8577)) (q (w 0xaec6da8879065b 0x1a7c44786a700ee 0x196444742bb9126 0x1ca41c3820903e6) (w 0x1dec41889ed10f2 0x2ac445865d110a 0x1e621c4c64104ba 0x21ec39982c901a2))) (q (q (w 0x97436287510712 0x2582068c65d110a 0x253444242c9899e 0xb240fc86e500c6) (w 0x222c76a86a509ca 0x161c2c085990b4a 0xeae4f6887a8713 0x29e439480690306)) (q (w 0xe243cb86e50dba 0x1a63a880d1197e 0xaec2cc819b10fd 0x29e443d8ed50dd2) (w 0x1a43838733082a 0x2b9c438406981a2 0xb2c2d281838142 0x1c1c33f8ce90f32)))) (q (q (q (w 0x1a5c3628a790e16 0x1a63a880d100d2 0x16943cd8a4d0bad 0x29e438386f715ce) (w 0xeaa068c75100d2 0x34426a8885000e 0x223c53c872910f2 0x21fa068c751197e)) (q (w 0x1ccc54d887b0576 0x136c36f87970f3a 0x1a5c76a85990ea2 0x2bdc5af43898d4a) (w 0x2dc070845f1bca 0x221457483d10a62 0x21ec39980070f36 0x32fc44780690576))) (q (q (w 0x174c0618751052a 0x16641c4819b10fe 0x34435286971daa 0x191c0f9888e800f) (w 0x33a43898707018e 0x222c26a85a9110a 0x1a5c0558af508f2 0x1a4003852d04ba)) (q (w 0x1e418877b0ea2 0x22145938633111d 0x1a61c1887901f6 0x2c9c03485f1111d) (w 0x21fc1c1887901f6 0x15740038897091a 0x221412e86970a5a 0x223c07d8b2680d3))))) (q (q (q (q (w 0x1a4394872710f2 0x1a626a88850aba 0x19644428b27111d 0x21fc17a86f700c6) (w 0x15740038897091a 0x3ec034825d0d2e 0x1a41c1887880d3 0x1c44b848d10fe)) (q (w 0x2ae1a5828280d3 0x223c1bc8b4310f9 0x21e41c280771186 0x123443f80690706) (w 0x18b2034c007112e 0x5da068c4d50c5e 0x24a42ad85d503c2 0x64212ec5a109de))) (q (q (w 0x16842ea41918506 0x1a603488928507 0x11dc24085830ef1 0x1d443cc85f51472) (w 0x1a944fe813c8577 0x147476a8d6b0e4a 0x28440485ad0f46 0x1e6c0d982bb0d8a)) (q (w 0xc4470089ad06b2 0x1d443cc80690e52 0x27640e1823a827b 0x4f463985b30672) (w 0x1e6c0d982bb0d8a 0x1ca43a880690f32 0xc444d683591c02 0x225c03481d11db2)))) (q (q (q (w 0x36c4034413d891a 0x148a09ec13d10f2 0x3bd444582f5164a 0x1a7c0348d810e42) (w 0x70e32b838310f2 0x70c11dc4071465 0xe0c43c80fb00d2 0x160a0e1c13d10fe)) (q (w 0x1bdc44584990a7e 0xbd432c88971ea2 0x221427081710122 0x1c9c34f88c30386) (w 0x5c609e887f00d2 0xe1443c8b4300ed 0x21f40b8888f0706 0x224c09e887f06f2))) (q (q (w 0x5c61c38076827b 0x203a0e1c48d10fd 0x107453f42bb8d5a 0x1e742d48e668697) (w 0x35cc14383a90582 0x19fc393837d070e 0xe162f884f70d8a 0xe262bf85990a85)) (q (w 0xea626a86570ded 0x5921c0c38100ed 0xeda06ac16301aa 0x10446b43ab8722) (w 0xede1888e00875f 0x24141deccf11339 0x1cdc29b8ea4883b 0x19c0a8801b10c2)))))) (q (q (q (q (q (w 0x190418882e31d82 0x63c30e834088bb 0xe4418384e50e0a 0x3afc2418206831f) (w 0x2f742bf89850412 0x14cc3988581073a 0x1174475818f12fe 0x1ec449838710d6)) (q (w 0x11a43f288cf0e52 0x2ce46e5418f923a 0x5fc0b5817d0d7e 0x6f41a183671d3a) (w 0x1ec183839107ca 0x8dc1458ac882fb 0x26442f087970e6e 0x3d540f984cb0b0e))) (q (q (w 0x19c020873310d6 0x23ac4cf83111d82 0x26146d089b882ff 0x5fc4d183631322) (w 0x285c03c8957086e 0x141c0bfc2e31d82 0x1041888911076e 0x21ac0c7817d11d6)) (q (w 0x11a4394899f127e 0x1f94467838700ee 0x5f648e807b1126 0x24441db845d02fd) (w 0x24fc435833b0622 0x5fe2838729133e 0x15e44ab8409166d 0x42c58581b91462)))) (q (q (q (w 0xb6c1a1839507ca 0x23ac1c883e305b2 0xe1c03b846902fe 0x1ec44987e5119e) (w 0x6c451884de82ff 0xb4c4e280a1044a 0xe743cb89b50a5a 0x14cc398858110d2)) (q (w 0x5fa0c7c97f0082 0x24740be874f0e9a 0x5fe39089bc82fb 0x63c475830702f9) (w 0xe844cf841d08d2 0x247403d8893120a 0x261427a829c82fb 0x53406085d10186))) (q (q (w 0x12d46d7824d14c2 0xcec3948ebf1592 0xc4476082e30e66 0x19c5ea83b7142e) (w 0xc441db8ec1142e 0x11a40c7850702fa 0xe84449899f083a 0x24743f288cf00f6)) (q (w 0x5367b180408183 0x7445b888eb13b2 0x233c03d88930ade 0x247406089050fca) (w 0x1ec0a6889282fb 0x2fc4b58604829b 0x98407082070bc6 0x11cc4ab89b102b6))))) (q (q (q (q (w 0x84c75f8bfb0242 0x141c033814d096a 0xc4439980411d82 0x224c4cf80cf11d6) (w 0x233c03d856f0742 0x264448e80c10fca 0x2dfc4ce40bf82fa 0x233c06080bf0e52)) (q (w 0x2fe482891d0fca 0xefc700824b0cf1 0x24141c1834e8183 0x224c07783bd017e) (w 0x23ac48280bf006e 0x5361c183bc819f 0x233a0becf630671 0x534482418f93ca))) (q (q (w 0x14cc2ea40bf817e 0xc1c05f818e829b 0x33205fc905019e 0x2472066c0bf0fca) (w 0x2fc066c0cd06f2 0x63e1bd8076819f 0x2fc03d83751239 0xcc46ad8a1a840f)) (q (w 0xc14181868f0d0e 0x295a104c32b03e2 0x1f9448e80ed0182 0x304104899e8183) (w 0x21ac49f80ed1b3e 0xa04067899d119e 0x2472060c8cf01da 0x2fc46787e506ee)))) (q (q (q (w 0x30610380c100ee 0x2862067ce5f087d 0x224c3f2891d006e 0xf141b442078182) (w 0xdec05f42098d1e 0x332c2bd8bb08497 0x1cac11b8e3b0036 0x92c03b8bab0e6e)) (q (w 0x1a0410388cf0626 0x2b8c0608893017e 0x6c066899c8037 0x155c571401b817e) (w 0x30639886ca817f 0x1da066c22f00ed 0xa9c03b420785da 0x89e1138076845f))) (q (q (w 0x1da125c2a900ed 0x1aa403b42618d4e 0xa2e34c80768503 0xe2a14ec2910719) (w 0xa4414642a78522 0x8fe148823e851b 0x1da03ec07d00ed 0xa4414342a9855a)) (q (w 0x1fe148807e850f 0x1aca156c2e900ed 0xa9403b42e98522 0xaae1558076854b) (w 0x1da041c2910105 0xa44521429f853e 0xc0e541807685db 0x1da182ca8500ed))))))) (q (q (q (q (q (q (w 0xb8403b434f9526 0xd8e6d3807685c3 0x1da0c0c18100ed 0x280403b43778b72) (w 0xe1e1488c9286f7 0x1da1c5c2911969 0x4b403b438d92fa 0xe564728076825b)) (q (w 0x1da1cec8c900ed 0x97c03b43b78d7a 0xb7e14882de84bf 0x1da1dec29107cd) (w 0xa4417941fb83f6 0xa46148829a85e7 0x1da0f6c1ed00ed 0x156448c40778466))) (q (q (w 0xa6e2f184ca8467 0xf9e00b800f1579 0x21ea20ec0810551 0x13fa22ec8d700f6) (w 0x314a23cc4e901ce 0x14b453c44838afe 0x34e2245c7270d56 0x196472944b5807a)) (q (w 0xf9e00c83e6898f 0x2c9455a803f1bc9 0x70413944cb8126 0x137e03d88848383) (w 0x322270c07b1129 0x1ab440340c9822e 0x26540678246822f 0x13ae31b8998819f)))) (q (q (q (w 0x84c0a3805518b5 0x388c1a644f58662 0xdca28ec2f50cb2 0x133c5ff43218642) (w 0xbd407a84f48a7f 0x33a27ac07b1242 0x13d403d892101ea 0xf1410487bc819f)) (q (w 0x198a104c45916ba 0x168429e40cf819e 0x2d1a1e2c5d10bae 0x33c0dc83f30766) (w 0xece17a804f11a6 0x234c1d98d2711dd 0x33e0678b1f009e 0x18a03cc0790141))) (q (q (w 0x133c1ce43b3840e 0x13d62a2843888b3 0x151e080806102c9 0x1b405a833314b5) (w 0xab403b40b58c72 0x1566398872480ef 0x221a2afc65d0925 0x3ec645457d83d2)) (q (w 0x13c4b688d28b13 0x33c00d458d933e 0x147c4ca40cf912e 0x13c46989a10b1a) (w 0x13c6c588d28a3f 0x1b46d580788b1b 0xb1428f40798a6e 0x234c4ca8b1d0b1a))))) (q (q (q (q (w 0x15745db458d809e 0x13c469801b1186 0x23bc014858d0a3e 0x10426b4029819e) (w 0x33e4d184370a0e 0xa6014804f1705 0x35220ec5fb0839 0x27b401444d7969a)) (q (w 0x2d2014c04f11a6 0xa0a027c5350c9a 0x35471a40b58afe 0x347c498428380ce) (w 0x29ac48f451f81f6 0x165647480288b1b 0x15bc2cbc4971371 0x5b40b481168b37))) (q (q (w 0xd941b3876b04f2 0x2b6c48941178e8a 0x118c1a58dcc82d3 0xa84302416d88b6) (w 0x10344dc8977013a 0x356c1f487ce813b 0x1ae035839b07d6 0x2a645b80a911a1)) (q (w 0x1c843078421018d 0xc45ed42798e1e 0x354a018c70f0e42 0xa860b2815b0a32) (w 0xcaa1a5cbfd1175 0x2b921b2c0f516c6 0x1bcc2358415057e 0x2cd2210c6a50a5a)))) (q (q (q (w 0xe142ae897b092e 0x216c3bd869714f2 0x1c1c0b882950182 0x3a421c2c7510f2e) (w 0x29e224bc57f0a5a 0x74e3a88cbf03a6 0xe142d8c9ed118d 0x1c1c23d81d3092e)) (q (w 0x1d4406082950f2e 0x16942d4896083a7 0xb2c0c143858d2e 0x1c2c383867f0f32) (w 0x169434b838514f2 0x1a9416441838ea2 0x1d4406081831d22 0x24520c1c5990b4a))) (q (q (w 0x14dc56d82c98a16 0x3a4435284210de6 0x1d4406085a50b32 0x14dc285438589aa) (w 0xe140cd8543122a 0x13543a880c1092e 0x74a1c2c4d51552 0x3041c2894f0306)) (q (w 0x2c9c48c41838ea2 0x80c0be8a1283a7 0xdb414f82870aba 0x1c1c151867f14f2) (w 0x1e5c3ce87130e2e 0x1a5c37986d10306 0x1c1c6aa417d8ea2 0x136c53c80a10e16)))))) (q (q (q (q (q (w 0x169434b87510b52 0x1a5c36285a512c2 0x1ec697890e8407 0x1ccc14a800708ba) (w 0x1d4410187970306 0x34cc0ae42a38d8a 0x15743238b3901ba 0xf4c0d8870714f2)) (q (w 0xa8c06f842d097a 0x1ccc4e3822509aa 0x19fc1b681831c96 0x1a5c3ce87970e26) (w 0x1d4410182950d8a 0xa8e206810e82bb 0x1e740ae857d1535 0x243a0aec6c50406))) (q (q (w 0x17240be436d89be 0x1e5c3838a7902ba 0x1d4436286970406 0x32fc245848282bb) (w 0x314a0bec15d0ea2 0x243a101c57f0a5a 0x15040348537013a 0x2454629826116a2)) (q (w 0x1cc43c984150de6 0x175c4e28a4d0e0e 0x24642f186430406 0x23c446b830702fa) (w 0xa540ae890b108a 0x2ba4556838f0ea2 0x18d42a0859c870b 0x3241f082db1d9e)))) (q (q (q (w 0x218c4808307129a 0x98427282a311ce 0x105437982af0306 0x271452689c70f26) (w 0x1dec65f85d70372 0x2ba4556838f02ba 0x1ec034853701be 0x3263a88295070a)) (q (w 0x3b3c50382371991 0x10144518729030a 0x3c00b8647176e 0x15fc29684970032) (w 0x14cc06f80c90aba 0xe1403d80690a6e 0x3263a8829502ba 0x31c44f6837d18a9))) (q (q (w 0x1c9c31942af8792 0xa6c7678a07070b 0x101415789b50e66 0x6400780170c8e) (w 0x175c061852d092e 0x14dc29981e501be 0xa540ae807b00d2 0x14f2157c0c90ea2)) (q (w 0xf8604a80e10996 0x13bc0488b210c11 0x29e465e83e10a62 0x23c454f88bb0e52) (w 0x5741018093136a 0x1c3a8829502fa 0xcf402b87ea87c3 0x1ad42988625121e))))) (q (q (q (q (w 0x51c0898183122a 0xf841e4845d0282 0x242c051838f01de 0x5f448c86430bc6) (w 0x29340038751052a 0x80c2eb81b903ca 0x15e0ae80c9055e 0x28448780b71e6d)) (q (w 0x1b7430481a312a2 0x178c3218c530d02 0x24542eb841514f2 0x5740be82031232) (w 0x1c1c3a8829501c2 0x32636686b50e2a 0x2dc53c86dd0381 0x1c1c14a85cf017a))) (q (q (w 0x1e6c3ce86cd0e66 0x5c205bc75100ae 0xbdc3cf8c550106 0x3c63883e713da) (w 0x2dc2eb80c30a5a 0x1e74064873302ba 0x1d4402b88690f36 0x12e42f18ece816f)) (q (w 0x27b406f8c5512a2 0x125c63883e70a6e 0x5742eb80c30a5a 0xf9a0bec751052a) (w 0x285c0d184150ab6 0x2dc050817d0b9e 0x1ccc35a86cd0192 0x1e6c3ce83f10e2a)))) (q (q (q (w 0x5743a8805710d2 0x17242e3897480af 0x5741f380f100ae 0x135404885c9099e) (w 0x2de3a8829500ae 0x178c4a880f11229 0x2dc48c8c53121e 0x135404884cf02ba)) (q (w 0x15c2e48cbf052a 0x3044ba40b78ea2 0x17242e380b70d6a 0x128205bc75100ae) (w 0x1b7c53c40c18e66 0x1d443cd879d0e0e 0x3c61518ece8193 0x9fc20784090fe5))) (q (q (w 0x55c22381150486 0x18240b383430682 0x191c21680f10a82 0x24dc4808919060e) (w 0x98459a88e710c6 0x1e4c53c81830d02 0xa540ae87070e2a 0x4561c78751197e)) (q (w 0x156c748830d1d9d 0x29e4050870d035a 0x1e5c35a86df0d9a 0x37c0648aad022a) (w 0x32fc06080b70a66 0x133c26d84d50b92 0x1d4414a8057097a 0x279c460405782ba))))))))) (q (q (q (q (q (q (q (q (w 0x1ca42c38f5511ee 0x15c29b852114f2 0x1f4170879e816f 0xc0419480a1043a) (w 0x60c47e88c70d9a 0x57405b897b1d22 0x17342cc85a50b02 0x1ca43a88cbf0b96)) (q (w 0x2de02b852114f2 0x253c463821d1c85 0x362c460416792f6 0xb140b385871eaa) (w 0x29e43948537016e 0x16043a88521197e 0x3d544a9417d80ae 0x2dc162816702fa))) (q (q (w 0x1d4465f85810b0e 0x15c2908a790e52 0xe5205bca770a6e 0x22ec07a8331043a) (w 0x1c29e823300f6 0x160453c8729016e 0x15c2908cbf0b96 0x3c455040b78ea2)) (q (w 0x101420085371d02 0x3c00b8e9107ce 0x1a941308cbd0032 0x16642908cbf016e) (w 0x5743a880570b02 0x10142008aa080af 0x166400c800f002e 0x1a940ae8751052a)))) (q (q (q (w 0x2ab408a89c4816f 0x254c25e80c18182 0x174c2ea844b0192 0x3b3c2cc857f0a86) (w 0x1a7c02b815d0ea2 0x100413240f58d4a 0x64007801707ce 0x59e0ae8389022b)) (q (w 0x1ec59a80df00d1 0x3a0206fc7510b32 0x5740b380df166a 0x3d4352868100ae) (w 0x30406440b7816e 0x1754225890f097a 0x314c2cc85430ba6 0x1d4435280b70406))) (q (q (w 0x29e205bc05702ba 0x3062ea844b13c6 0x15c3a885990afe 0x1d4406040df816e) (w 0x3b3a060c0b700ae 0x191c14d86e31b02 0x65450b8e81044a 0x1e5c29286cd092e)) (q (w 0x100c62983e700ae 0x5c200840507fe 0x37c05b800f0032 0x3043a8829502ba) (w 0x101425c80f081eb 0x5c400c800f002e 0x3a02078c9ed18aa 0x31c424b80f1022a))))) (q (q (q (q (w 0x30407a87330e62 0x37c3a88c53052a 0x1e444b040f182ba 0x3c42d480b70b4a) (w 0x1b3415f86f281eb 0x3a4427283c6822b 0x4547d18e810b02 0x16a43a880b701ea)) (q (w 0xffc20080f10b4a 0xf9c00b8019001e 0x57406f805718a6 0x29da07ac0b714ee) (w 0x4547d14167816e 0x3d540b3417d89aa 0x29e4383817d1d02 0x16042d28e9101ea))) (q (q (w 0xffc20080f10b0e 0x64007801707ce 0x2dc02b815d18a6 0x142a06fc0df0ea2) (w 0x7cc48a40f192a2 0x178c3bd80f1108a 0x3d34320823306da 0x285c05086f701c2)) (q (w 0x2b942c086b503f2 0x30421081150352 0x122c267841508d6 0x15c05b80df0a5a) (w 0xb9c60940578ea2 0x17442c0853c816f 0x169442540c18336 0x1d4453c80c90e0e)))) (q (q (q (w 0x37e02b84db1536 0x20447408d2f18e1 0x37c2d4857f092e 0x135454d883310d2) (w 0x15c0ae84cf09b6 0x10fc42140f18ea2 0x3a047218a9f043a 0xbd403184711d9e)) (q (w 0x5742968c550026 0x231406183830ea2 0x1c0788057016e 0x45656d806281eb) (w 0x3d40cd80c10b4a 0x1c07880b7118a 0x1e5457f400780ae 0x169456d80a10de6))) (q (q (w 0x15c05b80070336 0xa646da8ece816f 0x315401b801318e2 0x30c05b852d0706) (w 0x15c00381e702ba 0x31545db8496800f 0x2a6c2ae857f10d2 0x1c26784db01be)) (q (w 0x15c0ae87510706 0x315205bc777000f 0x15c474040c18706 0x1d4462c86490c86) (w 0x164c06440c38d4a 0x2de05b80570336 0x316423780c31b75 0x9841c180b70b32)))))) (q (q (q (q (q (w 0x57402b80070d02 0x2b5c10e80c0800f 0x1a9462c82610d02 0x10042028ab080af) (w 0x1a940078019002e 0xe0c6da846e816f 0x316402b80b71ca2 0x27b4638405784c2)) (q (w 0x2a7c62540b7806e 0x315405b806906f2 0x3061238068816f 0x1bcc325861b1226) (w 0x230c00382f50dee 0x14b402b8379099e 0x1c743bc40c3816e 0x9fc23340c98e1e))) (q (q (w 0x22dc1d3830709da 0xd5c06fc839117a 0x244c034802b0192 0x192c30d809905a2) (w 0x18c37b86f31182 0x30c46588b905ea 0x1054461829906f2 0x2dc242852d099e)) (q (w 0xe0c02b80070052 0x2de077854a80af 0x30e2f286850c05 0x1432078c2f500c5) (w 0xe1207ac4d50c5e 0x57634b84770be2 0xcaa0b3c6c71a9d 0x1c120bec0fb1512)))) (q (q (q (w 0x13940ae88cb0bc6 0x231c078874b060e 0xf743b1817d0332 0xa434b838306f2) (w 0x5f445b4183800e 0xde41c1818302fb 0x41a0c1c057006e 0x4a46bd815f1b9e)) (q (w 0x261c4dc419b8e72 0x87c382808d09ce 0x13b2046c5e31c86 0x390c59a8203852e) (w 0x6640ae88cb052b 0xf7450189ed0ec6 0xcac45b429b8706 0x22dc07d8a890706))) (q (q (w 0xe0c048819b0536 0x252401680828337 0x2b6c37986c70142 0x66c26a8925044a) (w 0x1c01481830a66 0xa641bc869708ee 0x15c5e081e700ae 0xe3c35a878a805b)) (q (w 0x7a417586f30bae 0x2ca4463852309b6 0x15742bc80c901be 0x3bc3a58b270056) (w 0xe0c45c88c11196 0x3c417a80070052 0x1a4078815d048e 0x1a5c1bc8299005a))))) (q (q (q (q (w 0x574740402d80ae 0x3c437b8953099e 0x19043238643140e 0x3a0202bc2f5005a) (w 0x214c2678ecf0c92 0xb432080f10dee 0x37e02b8bc105ea 0x1a402683831145)) (q (w 0x208c55882651ca2 0x151420082610c92 0x316400c800f002e 0x15c5e080df0d4a) (w 0x108c48c402d805a 0x285c2998b4a809b 0x1a451f83ae80af 0xb144f688f1153e))) (q (q (w 0x37e6c580fb081a 0x1a40ce8295075d 0x157421881d301de 0x22ec39481710ef2) (w 0x134211890f01be 0x1c01486970ea6 0x14ac7a283968307 0x742998d7b08d6)) (q (w 0x64c0f5401d922a 0x174c0d4819395ce 0x1c014885908d6 0x64a0cdc4cf0d4a) (w 0x21342e68453034a 0x216439487790e36 0x2320c9c0070052 0xb441af88d7060e)))) (q (q (q (w 0x2b9c37980990c36 0x64c2eb85a70a32 0x133c48a801d0336 0x211448580c9082a) (w 0x1c6c218874b02e2 0xa442c87290ef2 0x66a00ec6a5000e 0x1764259408d8a7a)) (q (w 0x38ec21384a900fe 0x5c400e8507011a 0x243c06f88bb0e52 0x3240488423009a) (w 0x113c35284cf10b2 0xb400380290306 0x108c6c588ba803b 0x2132046c029009a))) (q (q (w 0x113c35280df8cba 0x13540038029005a 0x1c0464183803a 0x1a5c0cdc3b30327) (w 0x60e00e802d0306 0x18040e9c21f130d 0x242c2f1864314c6 0x169c0ca4295908a)) (q (w 0x14dc03182e515ce 0x188a14dc0690ac2 0x1bb435a816d0856 0x245429884d50cba) (w 0x1de42ae829b0726 0x178c32187290ea6 0x1c0148423009a 0xb42118cbd01be))))))) (q (q (q (q (q (q (w 0x7426a80070052 0x72442c401d8306 0xb400380291186 0xd2c46140df803a) (w 0x14dc50b80d482db 0x11fc1728b0100d2 0xea4109822b04d2 0x19640ae84c70d36)) (q (w 0x216406f816d00be 0x7446187270d3e 0x760038029005a 0x14b442c80f5018d) (w 0x1c9c34f811d00a2 0xb400380291186 0x193421b40d5803a 0xdf414389c315b2))) (q (q (w 0x1bbc160829f011a 0x7407a86511786 0x192c01680d5000e 0x362c182408d803a) (w 0x133c026801d0c96 0x108c45d808d089e 0xb406a80070052 0x133c25d846a81bf)) (q (w 0x44c1d58cd081eb 0x5b64d688d702bb 0x11d40b64183949a 0x2454003801d0306) (w 0x75c46b416d805a 0x7ac0d289b10c96 0xa409c801d017a 0x5b20c1c02d000e)))) (q (q (q (w 0x1bdc0c18ae7095a 0x1054267801d0c96 0xb41be88f10192 0x1ca43bc873d0e32) (w 0x12a429b842682db 0xbdc172807f01ea 0x5c406484cf1c76 0x108c0b680690e52)) (q (w 0x234227885901be 0x1c014802d01aa 0x1fc32586f680ff 0x74046844f099e) (w 0x2c40038029005a 0x760038029005a 0xfac016cbb51175 0x81203fc1b905ae))) (q (q (w 0x68c0d2855b0e46 0x173403f8ae7149a 0x1fe00e857f0eaa 0x156c375870d0ef1) (w 0x2b9c0d181a90ba6 0x742bf875500fe 0x15fc461819280ff 0xb9450b408d803a)) (q (w 0x5741ac88d68163 0x13bc2118431122a 0x6a42ad87230e2a 0x1a40f581a3034a) (w 0x230c3aa807f0162 0x1c014801d0afe 0x81a03fc0bd149a 0x13408c88bb1b16))))) (q (q (q (q (w 0xa400e857f1186 0x168c57340b1800e 0x35637580bd8bae 0x2f206fc7a900bd) (w 0x22ec3df890f09aa 0x134058807f01be 0xa400e857f1186 0x1de2058c207000e)) (q (w 0x1fc058872901aa 0x1fe00e857f0eaa 0x2c613e827f0fe5 0x1b437a863104e5) (w 0x38432584d504ca 0x1fc7cf890f04ca 0x1d5439487790d02 0x5da05ec01d0afe))) (q (q (w 0x6242ad85d50346 0x3562d084ef0a66 0x1d2204ec5e30139 0x192c13a826d00c2) (w 0x283c4878649013a 0x35405e82131912 0x13408c890b108a 0x1c01488c30a82)) (q (w 0x1ca41be817100fe 0x1a400e87550afe 0x237c0ed890e813b 0x15542d180ef1652) (w 0x2740268423122a 0xa439487790d02 0x743aa857f1186 0x135437a40bd800e)))) (q (q (q (w 0x192453e890f07b2 0x1fc05e86410c86 0x13421185a306fa 0x742bf88c30052) (w 0x245c5b740bd800e 0xc4432e89b113a2 0x243c08580d589aa 0x13403f89770a26)) (q (w 0x2f44ba84e501de 0x10c448a815d11ae 0xa421187550e52 0x742bf88c3000e) (w 0x156a05ec09d0272 0x37e64280d909e6 0x1fc59480d5121d 0x108c48a80ef009a))) (q (q (w 0x37c46180070052 0x4e405e858712ea 0x743aa857f013a 0x1fc0ae845c80ff) (w 0x230c2118431122a 0x742bf80070052 0x243a03fc09d0272 0x3bc29880bd92ee)) (q (w 0x7ac026844b0846 0x35609c87290346 0x13421180ef0179 0x1ca406a80b50a62) (w 0x16843aa84ef0ab6 0x4c40bb40bd8afe 0x35639c852f1b06 0x230c04e80bd00fd)))))) (q (q (q (q (q (w 0x1c014801d0afe 0x17e02f88ba80ff 0x2762ea844b03d5 0x17c21187bf121d) (w 0x230c026807f0a62 0x1c014801d0afe 0x17540d1809c80bf 0x1d54277855b00be)) (q (w 0x4e400e857f0b42 0x4a4299852880bf 0x13bc39c805f00d2 0x66a02fc01d0b42) (w 0x1fc00e857f1186 0x23603f808c813b 0x98404e8b61121d 0x22ec48a84e5011a))) (q (q (w 0x230c026805f00fe 0x1c014801d0afe 0x230c00380290846 0xb202fc01d0afe) (w 0x1c014807f0846 0x17c00e857f1186 0x17e1bc8246805b 0x3d944dc86850d6d)) (q (w 0x3e4073893d0f66 0x1d2c272840d0a02 0x232c45c88c71182 0x2f9203fc8bd1072) (w 0x13944a6865504a6 0x1fc6c5895312f6 0x1c2a0802906f2 0x136c0508587086e)))) (q (q (q (w 0x2d42ea85a30ba2 0xa641c181e703fe 0x742bf88c3005a 0x230c4f383fa811b) (w 0x27600e857f005a 0x8741bc89e11085 0x2760168299013a 0xa404e848f00fd)) (q (w 0xa641ee88c30a82 0x1c046853303fe 0x742bf802d0706 0x22dc6c588e6811b) (w 0x238c6da897a813b 0xe0c14c88c3118e 0x2d6016801d0afe 0x5040dc82b70bad))) (q (q (w 0x230c05a809d0226 0x23403480ef0532 0x135400e857f0706 0x94416f409d805a) (w 0x19745c880ab13a2 0xa64461800705ea 0x742bf802d0706 0x27604e84d5011a)) (q (w 0x27405ac5a11199 0x27600e857f09aa 0x2f64658e631181 0x230c3208f1f0c59) (w 0x15fc04683c5005a 0x2f206fc09d003a 0x1bdc34083790182 0x1a41c180ef1186))))) (q (q (q (q (w 0x2341e281e115b6 0xb404e801d0afe 0x17c05e40f581be 0x1a4461838301de) (w 0x27400e857f011a 0x114a02fc0df005a 0x1c1c367852306e2 0x17c34087790192)) (q (w 0xf1446281e901ea 0x156c04e808d005a 0x15fc27787550b42 0x3541b8405f803a) (w 0x30b446040bd8a5e 0x146a06ac2471196 0x230c06ac0d5048e 0x17c25e80690706))) (q (q (w 0xb41bc80bd0856 0x1d542ad87790e0e 0x742d084ef0afe 0x97205ec09d011a) (w 0x742bf875510ea 0x17c01680bd0dd6 0x230206fc02d06f2 0x30606088cb166a)) (q (w 0x1934297842b01a9 0x37c1b883790182 0x17c25e80bd0d02 0x230c2d084ef0ab6) (w 0x1d542bf802d0706 0x2740468069003a 0x1504123807e80bf 0xb41c182991186)))) (q (q (q (w 0x1a404e801d0afe 0x17c0038029011a 0x7614682d4800f 0x1e0168379000d) (w 0x247a016c5a10299 0x1c4ac405f89c2 0x236090882c80ff 0x2764c0851111d9)) (q (w 0x2f65038e0d1339 0x30629885a10449 0x2bb41f684db0ded 0x37e15d84c481ab) (w 0x3d632a82cf0bdd 0xdaa094c3fd0dd9 0x1e944f8827f061e 0x309c46541318ad2))) (q (q (w 0x57673f832a829b 0x1344f6803711cd 0x1a0aec30102ba 0xde45f8416d9b62) (w 0x576026815d1202 0xa20bbc71d16c9 0x1c00d41838b02 0x64e325801a8313)) (q (w 0x66e199817f01e5 0x7620d1c5fb0551 0x6a658283410566 0x1ec4b884c9116d) (w 0x335c5d680408393 0x34fc0e4804b1062 0x1b4c0e287cd0352 0xfdc24883e507c6)))))))) (q (q (q (q (q (q (w 0x2ebc37e87411876 0x1ec3b48d5d02f2 0x36dc356404b8ada 0x34641cc87b50f8e) (w 0x12c41c82c3116e 0x5e45d784910d6e 0x1da43a08cd91aba 0x33644b841a98ada)) (q (w 0x2c141d841c58ada 0x6a40e280870112 0x124402586d30fe2 0x5e45d78abb0e82) (w 0x2dfc1d087691aba 0x1562025c56d19b2 0x2cdc27e88c709c6 0x32e452086f6810f))) (q (q (w 0x17f41f582d70036 0x170c25e804b11a2 0x2342044c56f03a2 0x21a0d4c04b058a) (w 0xfc426287170826 0x18a440680210f36 0xb641c781a10036 0x2d044ea859705b6)) (q (w 0x46446580290352 0x1ff42e185870112 0x22f403d856f03a2 0x12c46884691072) (w 0x21e45b8805a8043 0x8445c81d100f6 0x2ddc41e40219b62 0x37d2025c0470092)))) (q (q (q (w 0x62a02dca4503ba 0x37b2043c0ef0396 0x1cc47c4089899e 0x1fca08cc1870316) (w 0x1a2072c0f701ca 0xa20c3c07b0042 0x30c401441a98b32 0x72632d827a838b)) (q (w 0x26b20ebc189123d 0x1ce43d141d98622 0x77611c8c8e83b7 0xc9a0f5c6971785) (w 0x17f405e42058cae 0x8e601b8e22817b 0xdea123c2f71649 0x192c4fc425d840e))) (q (q (w 0x9ee32c86da84d3 0x5d2021c0510085 0x196404b4051846e 0x5d617b855e812f) (w 0x2aa13ec659063d 0x14dc0ca40ab877e 0x9fe08e82f0832b 0x21a022c5e90089)) (q (w 0xdc4d540878ade 0xfe049803e850f 0x66a049c0370a39 0x1ec004419b8c9a) (w 0xa3617b84ca8013 0xa2001c0030009 0x1ccc01440058eba 0xa7e39880288537))))) (q (q (q (q (w 0xa2151c7590051 0x193c01442af8eb6 0xade1e480288567 0xa215dc78d0051) (w 0x1e4c01442bf8f2a 0x7e60fc80288583 0xa2161c6c50051 0xefc01442c58d9a)) (q (w 0xb7e1dc802885ab 0xa2170c5ad0051 0xf3c01442e787a2 0xbc61e0802885d7) (w 0xa2182c3c30051 0xf2c014430f879a 0xc9e2d28028863f 0xa2195c79d0051))) (q (q (w 0x1e6c01443318f32 0xcf63cb80288667 0x16da014c7a10051 0x1dec1ea436b8ef6) (w 0x2663bd809886e3 0x7e21bdc77b07b5 0xcc2186c6b5061a 0xa2c1ce4385858a)) (q (w 0xe565738d708713 0x14c41cbcb511229 0x235c4788225060e 0xe3c173830f034e) (w 0x362410c80be873b 0x2fe6df8dbd0f82 0xcaa1d4c3270141 0x15ec5db43ab8d6a)))) (q (q (q (w 0xee631787888763 0x2f921dfc53501c1 0x18bc24943c183f2 0x1e940658cec8787) (w 0x192c58943c58c56 0xe0c07d88c0878f 0xde450288428793 0xf261e4885312a6)) (q (w 0xf261e483831181 0x20e446585970531 0x1c2b78cd90706 0x1c6d883c910a6) (w 0x1d420584948793 0xf1a03ac68d0ae6 0x1c1c21d43cb994e 0x3e6442b43cd8e16))) (q (q (w 0x116c6e68462879f 0xf562d888e287a3 0x5f61ea851102f9 0x57446543d5800e) (w 0xde45c883d482bb 0xf2a1eac3830792 0x1c0e587770aba 0x2f345e585828797)) (q (w 0xe0c1e5887887b3 0x193421a83d90a6a 0xf241ea80070c5e 0xe0c0ae83791c7a) (w 0x228c32a84d682bb 0x1bbc22a845710f2 0xbd41e383cb0cd2 0x18bc3bb877512d2)))))) (q (q (w 0x5743578407083e 0x57600383c90706 0x13bc2d783cf1f79 0xf2e050853b0c9a) (w 0x14ec1e5864d0645 0x1b457b82ec8797 0xf4414683cb1b1e 0xa641bc862f000e)) (q (w 0x19440ae88c30706 0x1dcc3b786a50caa 0xf245c883c70dc2 0xf1c21a817c878f) (w 0xde41e480071722 0x3c78706 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7896026217644439642164),(1,17780534069264881301672475809391337476),(2,16845856894),(3,16980516960),(4,4685909880173521739782),(7,128657491853445),(8,8389353492),(9,1085497267938001089),(11,128657491853459),(12,128657491853475),(13,240),(14,4827792899038322532088157173989421),(15,29139474128901),(16,12080390209),(17,30226724546061884549439494),(20,9224480053219892379774),(21,454903697558937605),(22,8117553798958835507296),(24,1044961019644944517),(26,824257698123489332),(27,12953510041),(31,8892235975916434628741),(32,12282175574),(33,1085496718182187110),(34,4501492001575671291949),(37,12214247431),(38,125357211508836),(39,968384431071985766),(40,1031434827734581401),(41,1085468127322505318),(43,968369587665141856),(44,328780366661976081),(45,7969961819877162557576),(46,1188989885118226436),(47,138551351246972),(49,1085497266058690656),(50,132507057823788),(52,139098422247448),(53,37781367125939106739388422),(55,900803498022609028),(58,3726679196038817456173),(59,1031434828539699244),(60,60755274727680400086007895),(61,532505),(62,112709673787436),(63,1085477469681352776),(65,112159649464365),(66,74357498213433237096063031),(67,6509764620),(68,8892375591354717569120),(69,9298059801251587825689),(70,68915523956032103062208612),(71,3800484196077745479725),(72,13423403111),(73,72846230141393207849050208),(75,1085493416559927449),(76,1076488965479981159),(78,9298122883533953269857),(79,15905841277),(80,11678236816),(82,1085498367449604297),(83,2150175605558333572413412574863366),(84,9298023804345707298861),(85,1085478024068456631),(87,562985691509088262),(88,1825605051164074658084740332044292),(89,32039854998554296940249137),(90,8117553798962057125984),(91,6107389977),(94,130307497607292),(95,309516445619302712226556723204),(96,8080642292567367745632),(97,481942341511651364),(99,73753182904656193365049544),(100,139104060407987),(101,14499631789826468495405),(102,12148056108),(103,9076897088481682448486),(104,8892235973166782791776),(105,32439284211731),(106,72846488539925427925737568),(107,8389435469),(108,117658147291287),(111,24483552076579908591157254),(112,14362927207),(113,869294795788353590),(114,262470491963644313353643532294),(116,4611983285143208304646),(117,9297978736455878959163),(120,1085497266058829920),(121,8892402624498562048102),(122,8892375587506024210534),(126,250093812170438521828048805894),(130,12080840853),(132,572010485164728400),(135,31133566489232894897692717),(136,30238650343444),(138,8892393603553935212640),(139,2535529001373250998610378042245126),(140,17614137114020506693974371236686495750),(141,84023517550922875531362322),(142,15369789542),(143,66195256380948201331654803),(148,72846562344937562622722145),(149,9076667379610173989008),(150,1085493416425709612),(152,1360467971391464294561896375284919268213309444),(153,819742003801809042),(154,963857191877664914),(155,963870386419851410),(157,15772442726),(158,1139545957937119256),(159,680118862427136020),(164,900820541056540744),(165,824250548412547173),(166,125356406186084),(167,900820541056557159),(168,1044935731011936392),(170,109961968525449),(171,34088820228122),(174,9335137990316217327718),(176,311992929976338370547667189790),(179,75566756119536571266883759),(180,8892199942720295477344),(182,16980516917),(183,571991241496305699),(184,16980025388),(186,132507124703377),(187,138001461469350),(188,8389492833),(190,7896044233146017767521),(191,1022416631484268646),(192,1085478023262838828),(193,122609975935072),(194,3837386693624382169153),(195,139100301754433),(196,2072672),(198,172881056776391677436787119654297764478982),(199,12550840364),(200,1031434828539945062),(201,1908838),(202,8892330553157876916320),(203,1085498365838499884),(204,810716106943053876),(205,72846562250344926473822310),(206,55531511930953),(209,584362711161498060632718368812),(212,122610244370528),(213,75566055071195379098968215),(215,122609909063777),(224,8560109002102114680935),(225,105563317854232),(226,9224480053217744371807),(228,1031448573240746165),(233,269901457261869364899290955782),(234,135805726679142),(235,105561438552128),(236,104465887043686),(237,118210252169363),(238,129757741654149),(239,88521357598816),(240,106113677910112),(241,936854835633987724),(242,88520954880096),(243,106113677860960),(244,106113677795424),(245,1139543212647858278),(246,1044931880841945132),(247,864779649745551457),(248,8523849836),(249,38085000704554443385413638),(251,60480052568102),(252,132507191197798),(253,106111194054700),(254,69825498669118),(255,8892321545959897243744),(256,574467352129663713993913327713),(257,4685963919520893870117),(258,1085493418036633764),(259,16174686252),(260,2535541388027346317029143402823684),(261,9224480056517621768355),(262,130306959990909),(263,8892330553156937392224),(274,999917878492004448),(275,11074297900),(279,11074117676),(280,589316889170314816692704206903),(281,125357211713636),(284,1044945077666242735),(285,13221240852),(287,8412526036265064235053),(291,132506990485649),(292,72241877830976194833612903),(293,15906152492),(295,11208515686),(297,11745419366),(298,12282290278),(299,9297969730908307488813),(300,100617059360870),(301,819750800901554279),(302,132506520780844),(303,507614962566603453970093580332),(304,139104396091436),(305,95668116070537),(306,1085478024403689568),(307,9002826357370356768855),(308,132502896312422),(315,73753367399120177693737165),(316,8707908163811962937477),(317,1099010816002007221),(318,8892362067358742782055),(319,9003096606337710792806),(320,132507057627180),(321,7969957310229080383633),(322,572004985391734809),(323,64684652504247976229707909),(324,100615582818401),(325,132507057872940),(326,8892357574757251924113),(327,1085498366040080486),(328,609136625364710828609026965549),(329,8389353540),(330,4624864789741232945426479289049106),(332,16980123692),(333,16577388670),(334,138550948823085),(335,16577650814),(336,67404329779018469718769800),(337,16846250110),(338,15906250796),(339,138551351525421),(340,8707655929794820931628),(341,15905955884),(342,12953460780),(343,16846119038),(344,68726725247035),(345,16576921702),(346,68725986828313),(347,105015911309438),(348,69822948196399),(349,138004749869182),(351,131406606360702),(352,135805726613630),(353,132507192090750),(354,132507191599230),(355,37782658402522917226283014),(356,117660630319190),(362,106115691372670),(366,1024025),(367,106115691405438),(368,122610245099646),(369,1139510223473680517),(371,105015642677374),(372,9298226494919463764013),(373,105015642808446),(374,70126110063690802766315565),(375,132504104607788),(376,106115691307134),(377,65289668897442295395909677),(381,68726255525933),(385,1085495065692930092),(386,106115691176062),(388,53332421509152),(389,596759038582010433131349074017),(390,8892407073114956685385),(391,105015911112830),(399,105015911243902),(400,75565944255605353150103684),(401,5071211541165355067697820354396340),(403,122606217838688),(405,130856783429758),(406,76471236496580452194639896),(407,1085478021853487244),(408,1126035162746306686),(409,1126035161672564862),(414,1126035162746568830),(419,68726255329325),(420,534848434689552156425470795826),(421,121508921245760),(422,869299193499730016),(423,132506520191020),(424,118780356275314694505644038),(425,314456719542172238963349233670),(426,104465886920854),(429,1004424227301351521),(430,463918595274227734),(432,61030076661810),(433,1085497816954929196),(434,563009333223661593),(436,1783494180170465346),(437,1004422578033639551),(438,109964048924744),(439,3006729),(440,864796144299327615),(443,132506520682540),(445,7047494005754975993983),(447,4538362960727824130103),(448,12953493548),(450,9224480054867012214910),(451,1026922978011217965),(452,8892402629445894258732),(453,1135037413527871533),(454,1085498367918522412),(457,6174728217),(458,1085498366040285342),(459,64684615187371430018170905),(462,36890296121938906299965577434357039129),(463,134152566628500),(464,1040449),(465,14610105065593773359110),(466,8892402629995179540524),(468,1004398384079945824),(469,122058542399599),(470,3800421132487614685207),(471,864775246866546742),(472,8389320757),(473,1085497266058035244),(474,106115691405456),(475,1085498367448760364),(476,8892402629995179851872),(478,5111771405590002187492510921441325),(479,977391633413906535),(480,1085476372988543078),(481,8892402610752048996454),(482,141574247968162237132455074069538412822534),(483,76473450497743496407933030),(484,1139543210299236454),(486,1103509465343508582),(488,70126110225837986101665990),(490,9335137986467926630502),(491,69825297080375),(495,1085478022793167006),(499,1053962173263577153),(500,8389238829),(506,89070240825411),(511,108312768168068),(524,118477903409939807010488338),(525,16980599013),(526,39216363937877536389321447396076216364),(529,15301861441),(530,112163609419908),(532,1085482422382919776),(535,38387305919409498479984711),(536,139100368142394),(537,562986240862167046),(538,118210990497894),(539,14362935495),(540,9076870068534930620518),(543,12953542700),(546,12913288357932669026327),(552,1085473625216409702),(556,72846562344922716127887404),(558,105565331324982),(560,745540),(565,8892321554207039815776),(569,1107986124788408467),(572,753683),(574,120407396073604),(575,129203489095812),(579,1044961019913699491),(580,604169449632310616287762726980),(582,83571407069208),(589,1085498367650930864),(597,486445941139251236),(599,130857253134438),(600,1031434278112747622),(602,125359158239381),(603,1044961019443748997),(604,1139543212245663925),(608,15369281580),(609,98966247579700),(611,1099010816002007204),(615,132505178579040),(616,163424709612943488351884935172),(617,8892303531561588949088),(618,132505178546272),(621,132505178087520),(622,941364485729419361),(623,109961363914817),(624,138548666662977),(629,132506923229286),(630,69822948237354),(634,74357719601422754991079526),(635,16980598910),(636,468429892154064917),(637,119989614136321549866778630),(641,70126147164357730204156036),(644,31133492715769044853112836),(645,117657945423937),(648,69825498636343),(653,1026930678283706420),(655,138552827191349),(656,122610379333728),(657,968380035039117456),(659,999917878962077846),(664,119311441666144),(665,119311441272928),(667,119310501748832),(668,119311374549089),(671,8892375604549393973344),(675,972877036053012613),(676,1270060728543592475),(683,170159296342070068353503555246717845684228),(690,128657491853511),(705,121510666272865),(708,6510305333),(709,8191327256760424734816),(710,9298023774103836033069),(712,5111702075203633499932525832765564),(714,9224457524769951891552),(715,3726656674191651479558),(717,3726679192189788332038),(719,12913288357382577635358),(721,122610244640864),(723,122609976205408),(724,122610379268192),(725,122610378874976),(738,122609573568608),(741,122610110832736),(744,990910679237263456),(745,999920078052524128),(746,999920078052130912),(747,999920077515260000),(749,1085478024068251801),(758,11073413173),(765,100067035111527),(777,1062977070777794724),(780,8255144004),(789,1765436344710070278),(791,132506789159014),(792,131404995551334),(794,1805968741356404742),(795,16577388646),(798,1071974922304405606),(805,16175145062),(806,16577650790),(808,132507192090726),(810,132507191599206),(815,1031442525658071142),(818,75566940623001156840759443),(821,67076786675762),(826,1067478471247413351),(864,1648386740300103726),(873,1769972933713297474),(875,8892402610752518905958),(919,1135024765922148449),(923,125906229338259),(931,1099004218328031365),(939,75566866754951270469378150),(943,18112881600839644942529369742768226310),(958,1751958535203815490),(965,1004372544080166974),(975,7674638256168789745804),(978,262470491963644309505084358662),(979,14499438098204019703812),(980,55528894341145),(981,1098977825887903892),(991,55530236583961),(992,4612140918277193105414),(993,262473817026188621641226010630),(994,8389492756),(1002,53328461643796),(1008,73753367358584480565854340),(1015,609139345078856573100894658696),(1017,262470491963644302907209203716),(1018,89070240825351),(1021,1135013221117165626),(1022,6510329921),(1023,905311496300560480),(1025,69827377856604),(1026,91817744228407),(1028,135252682399907),(1038,486445941139087396),(1046,1026909785281298532),(1047,6510215193),(1051,9003096605238198829158),(1053,9076883580983482564710),(1060,963859390498111574),(1064,9076829499850306502758),(1065,1139543212245450854),(1066,68726255485001),(1067,8191322758109136601190),(1071,1085498367650955422),(1075,1031434278112796774),(1089,729666712316706840),(1091,8892330561403274535008),(1092,68726255525961),(1109,1031423831611482214),(1119,864780198695960640),(1121,139104396026076),(1122,106114550341728),(1133,819744202422255670),(1148,262466260354309245034119086084),(1151,106115422937190),(1158,1134996176338190460),(1161,869299193499557984),(1170,7969961828124573556832),(1171,8892321554206771380320),(1173,112163609419925),(1178,6752228994339518447752),(1186,1135007169977425945),(1190,463922444504809545),(1192,495452590436966473),(1194,1085468126114545766),(1201,9297974253752878801020),(1202,1031424930250555494),(1207,1135007169977425940),(1209,999917878962077875),(1220,2150192940044019912525496378040326),(1221,125909316288644),(1222,15905824788),(1233,125907370434662),(1238,104465887019110),(1242,864796144299327633),(1243,14832083052),(1245,15906611325),(1248,8389492795),(1249,1108016365787439206),(1255,138554237493452),(1257,9076883552392757444710),(1258,6510092350),(1263,3691421716),(1266,434226),(1269,9076883580983482826854),(1270,450613),(1272,14647012050793696116740),(1274,73753035317166412366160005),(1275,1107991623756079127),(1277,53330676506679),(1282,3959857172),(1286,1085498367650955457),(1287,1085478022927384729),(1291,95668317397088),(1297,68725987065881),(1298,3837386685926860963862),(1300,1085498367919587521),(1302,56631627382820),(1303,1071982619825324134),(1305,6510116884),(1306,11878793260),(1310,554003234286264358),(1314,12953460894),(1315,1044941228704391304),(1317,9076622340864248823952),(1321,106115154436246),(1330,8389402644),(1331,8389361723),(1333,69827377799213),(1335,8191327264458147430550),(1336,64987511238522682488291475),(1355,9076653868811560362128),(1356,1107991623756079254),(1359,3959857177),(1368,1085491768299282534),(1372,1044940128723001480),(1376,131407210209416),(1382,6308945942),(1383,563003834994483255),(1385,53329870921750),(1389,132504104607902),(1393,1024108),(1395,16174686366),(1398,106115691372688),(1400,75566940622974765004636292),(1409,563006585048571949),(1411,7932969247040450445456),(1412,684579032687542296),(1414,83015275585556),(1420,29140413874201),(1425,9076798001593163866135),(1428,55531176271892),(1429,468429891147431956),(1430,55531847360532),(1431,55531847360565),(1432,8389320729),(1434,59380540940361),(1435,6174728260),(1436,6174728212),(1440,6510092336),(1442,60480052568134),(1446,106114550341785),(1448,391847256133091353),(1450,50581091942420),(1451,134698496720948),(1452,3691421732),(1453,8255143956),(1455,1085478023397146782),(1461,1085478022054920328),(1464,35738087776288),(1465,68726255214637),(1468,15905824860),(1470,8389607521),(1471,8389402683),(1472,753717),(1474,105014568083506),(1475,14351864145614343290884),(1480,1085478024068391014),(1485,68725651185684),(1490,8523849820),(1492,9003096601389707141321),(1494,5839044630),(1495,8389361732),(1499,6174728245),(1503,963875879548092436),(1507,563009333223661604),(1509,8560284664479895593158),(1511,98967120683154),(1512,100617461874790),(1514,6752323570481449033864),(1519,68726725247044),(1522,1085498365368909926),(1527,8191327264457341788313),(1534,1810485),(1539,864793391425880128),(1541,1071986469458567338),(1548,35737819275309),(1551,968378385771675807),(1555,1024053),(1559,68727664902241),(1563,51682885427225),(1569,59380540940324),(1571,73753035317191153793925252),(1576,9297974263098257735804),(1577,1053962173263904832),(1578,1053962173263806516),(1582,3800295016303744548899),(1584,9224362949183414984863),(1585,468429891482976276),(1588,73753035317191153861173381),(1591,1085493416425816200),(1592,1053962173263822902),(1594,74356833937019841417511061),(1601,6510272537),(1604,1098977825887821971),(1605,6510305300),(1613,69825498669115),(1628,1139541009933041716),(1633,1135035763589218428),(1634,32439284260889),(1639,53332152868889),(1644,753731),(1649,69826370822199),(1654,486447590608248900),(1655,125906363785364),(1656,1024059),(1658,67076786446355),(1661,1040509),(1662,75566940623001157109194899),(1663,486445941139406916),(1672,2147688470),(1673,55528894382085),(1683,3691421721),(1688,4058752127208035762198),(1691,6308945990),(1693,3579082699059235028996),(1694,4612172464368527310916),(1699,127554490114181),(1700,68725987008532),(1702,8389435465),(1709,1024091),(1710,8389402715),(1711,1031449121452834983),(1712,391851654649405465),(1725,9076770979995400216723),(1728,9335115478367811158212),(1732,434195),(1735,1044945626281050265),(1743,68725986730009),(1748,972864940955304072),(1750,1085497817693896837),(1752,794677),(1753,9999671349),(1754,55529028624429),(1759,8389484645),(1763,8523849825),(1764,127554490237073),(1776,114905475432540),(1784,125907571703941),(1788,1031438677367636101),(1797,1107986125593821343),(1798,1085497817693896828),(1799,463926292795432998),(1800,53328461635604),(1804,55531847360537),(1806,135252481073327),(1812,1044945627421900945),(1814,1112518865903722660),(1821,1098977826827346053),(1825,56631627423780),(1829,1112518866104737967),(1831,138550545735732),(1832,9335137999113988522038),(1842,59380406493204),(1847,50583038238745),(1848,9335137999664684048585),(1849,69822948237350),(1850,391847256133115929),(1853,54429986775078),(1856,1053962173263970376),(1862,486445391383273517),(1864,1053962173935091798),(1868,90716957892709),(1869,1085493417231163558),(1871,855784545118765200),(1895,1053967671761666148),(1898,1053962173263577112),(1901,8228112653018759348398),(1913,9335137994716479037604),(1914,6510272565),(1915,79792941346134117385961476),(1916,40878142403238244656550303942065725589),(1926,47833453600787),(1929,7084364964907732607040),(1933,99514124288044),(1935,125357748199527),(1937,117659824562262),(1949,138550545735777),(1953,125906229543060),(1954,864790645331607616),(1957,1135006622973837436),(1962,56631157776457),(1967,60480119693379),(1972,1139520669034807354),(1974,130299040931876),(1986,1044935730676400291),(1990,59380608049219),(1997,3556933651),(2009,57181517660167),(2025,102266661806138)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480439 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c00a823f1b1d 0x5cc08f4105820a 0x93c1e6411f802e 0x8fe3aa847d0ef2) (w 0x645c889ed11b5 0x133436f823f18aa 0xe0c0ae8651078e 0x36a11fc3c90c5e)) (q (w 0x1d54279855b0366 0x41411f801702e6 0x230c1c182990c5e 0x28437384cd0ca2) (w 0x32432a83c909b2 0x4160ae83c70dbe 0x5f20b9c1b30355 0x1c29781ab9722))) (q (q (w 0x5cc383838306f2 0x1d5436f87790e1a 0x13343288105001e 0xf241e384d90142) (w 0x6aa11fc15d0caa 0x414007823f0b5e 0x19441c18379000e 0xf2426c80a1099a)) (q (w 0x5f2082c3c70caa 0x1c34630817306be 0x75431887550ef2 0x32408284350aca) (w 0x136426686df0142 0x1c3288655078e 0x5741c183790792 0xf542d788568193)))) (q (q (q (w 0x13bc1ea41058792 0x5ca082c1050357 0x1d540ae81050356 0x1b5c1dd801c820b) (w 0x18f40be401d84b2 0x28400e800704a6 0x12040828adb0786 0xe0c14c83790792)) (q (w 0x1934424401d8192 0x3c00b80190a22 0x1a5c3b98e510646 0x7aa082c0070ede) (w 0x13d20aec13b0522 0x5740078565002e 0x57631786370dae 0x740ae81051451))) (q (q (w 0xa641c180c91ce2 0x761e4862f06f2 0x22dc47387bf10f5 0x146c25540c991ba) (w 0x3244f688c11196 0x2c109803b0542 0x1a0405d82ed04ea 0xb5419e86ef0dea)) (q (w 0xbc405083c310a6 0xe0c14c830515b6 0x13dc0fc833107de 0x76325801d0566) (w 0xa8c082c5650871 0x5761598719055e 0x23b448382851301 0x11920b9c803112a))))) (q (q (q (q (w 0xcca0bec4d50c5e 0x1bd20d5c29b05aa 0xeec1f684db0132 0x154c2c241d595da) (w 0x4743ab41b7836e 0x15342c241eb8e56 0x136c129c225047f 0x9660f3800715da)) (q (w 0x3b3a142c29b0679 0x314a148c2af0546 0xb1419542a187ce 0xfcc1a685ab05db) (w 0x954136435f85aa 0x136c03743bb8c96 0x4121e3c6f504ea 0x4160ae85950566))) (q (q (w 0xcc42d481b510bd 0xf2632582b3067a 0x5940ad8533026d 0x2c030826b0076) (w 0x1ffc25a84d28077 0x283209bc53700da 0x2821e5c65d09aa 0x16121e6c30505e2)) (q (w 0xba406643cf800e 0x262c28143d5846e 0x136c15581e287b3 0x1c16f83cd053a) (w 0x70403383cc8557 0xf621edc2d30132 0x9d45078c8900c2 0x56412943d98e56)))) (q (q (q (w 0x178c73d88e682b3 0xdc40fc8f1f0c4a 0x8940a981b7071e 0x1c36f86b50946) (w 0x14840d9815e82a7 0x2840ac818f02a6 0x1c181818100ce 0x19436f86dd0946)) (q (w 0x54e1208a170702 0x9b20acc803123d 0x1c0a981b387aa 0x1b8433986dd0946) (w 0x54c16881b282a7 0x19cc36e84a3000e 0x7dc0fc41538dc2 0x6de35a891f1006))) (q (q (w 0x1ec41880af1611 0x117411981b709c2 0x54c0d982410702 0x128c340855d000e) (w 0x1b8433986dd064a 0x1db4270415380ca 0xadc15888f0836f 0x247c401829b0666)) (q (w 0xa842a68551036e 0x19cc25186810aba 0x1db448f41b7800e 0x7de340855d000e) (w 0x654129cb3512b1 0x26dc4c983630a9a 0x1a0421182c503f2 0x1940a981b7000e)))))) (q (q (q (q (q (w 0xf620a9c38103ee 0x19cc36e800707aa 0x1c0a982e90dc2 0x1eaa0dbc4a30ce6) (w 0x1cac081847d045a 0x7e412d8e9a83ef 0xba4370835f058a 0x19cc00384a302a6)) (q (w 0xac61688e9a845b 0x19340b943038132 0xc0c08e81eb19fa 0x1a042ae822d0e56) (w 0x153c2a8815305d2 0x128c33981b70b0a 0x5600a8375000e 0x540fb800d0459))) (q (q (w 0x54c17481b70b0a 0x3633980070946 0x2641de803318dd 0x540fb823d0e56) (w 0xba40db86e10b0a 0x19cc00384a302a6 0x54c17482b1001a 0x3633980070946)) (q (w 0x560e1807b02b1 0x6dc00689bb00bd 0xcc1e3400d800e 0xf6413a872b077a) (w 0x12041c083d505d2 0x1c17a83cb0b0a 0xf2a0a9c00d0946 0x3bc7324159801a)))) (q (q (q (w 0x5ce44a899312b2 0x264a0a9c64b02a5 0x1574003880304a6 0xf1a0a9c1530d02) (w 0x196411b8c6f13ea 0x340a9872b05ea 0x6de32c83d882a7 0x1c240838b07aa)) (q (w 0x128c00382f50b0a 0x23120a9c1530702 0xcf20f5c5ab05da 0x33fa0fbc183053e) (w 0x25644c98649081a 0x1a042ae8d3c845b 0x1574340822d081a 0xa8c740423d800e))) (q (q (w 0x88405f4253855e 0x3a044608c430a82 0x128c339800d03f2 0x1c2ae8681045a) (w 0x2fe11e884f1246 0x2b3c158c18f11ed 0xec42f188dd1182 0x3a042a68595050a)) (q (w 0x1394340822d05d2 0x2fc0fb894f0aba 0x1c11e84a304a6 0x2fe00384a3139e) (w 0x3c7c0fc815d0791 0x2fe25180bf0c82 0x90c4f883690ec9 0xe3c47383ad0682))))) (q (q (q (q (w 0x1454786832b050a 0xf247aa842d0b0e 0x139459b80270812 0x15740fb897b1672) (w 0x8b449b88630d02 0x254c003855d0d02 0x8f625180bf0522 0x2fc11e800d0299)) (q (w 0x1a042ae8007045a 0x8f65fe88d0817f 0x94e003800d1376 0x67c1d6836102c1) (w 0x10242848bad12a2 0x10b401380e7129a 0x260459c84e5166e 0x21bc4a1895911da))) (q (q (w 0x165414281f70eda 0x1c2a0854d0aa2 0x9e12986810aba 0x9c00389bb1985) (w 0x9e05f86950946 0x6c415082d50265 0x149429785330656 0x5c2b28183053e)) (q (w 0xcac1e682a0817f 0x117c29085370172 0x5c37a83ff08b6 0x195c6d685650032) (w 0x9c26a84a30d2a 0xbbc29b82a08173 0x159426a86f508b6 0x6400b800f07fe)))) (q (q (q (w 0x9c25182e90cba 0x7aa007c0070172 0x9a00bc8c505e2 0x1db402f40b98cba) (w 0x384132800701cf 0xf2401386810aba 0xc9c19541338cee 0x4cc17c8adb079a)) (q (w 0x135400780b90dea 0xf2c013400f804e 0x384132850a8173 0x2ff40ac88c68267) (w 0x2342099c133122a 0x15740038bb70eda 0x15442ca81330d02 0x92a0b0c027001e))) (q (q (w 0x116c32b83390716 0x39c26a80070a6e 0x2cdc59c840701ba 0x1c1c09980b902c2) (w 0x165419e80e10e2e 0x1c007854d0aa2 0x3e01386810aba 0x1c6c15782a3017d)) (q (w 0x3e251800f03ee 0x19cc2518bfd18a9 0x21e205cc00f001a 0x15745fe88c70726) (w 0x4ce2728e6e81cf 0xd2c00b80c101cd 0x15340ca800d09aa 0x3c16280270172))))))) (q (q (q (q (q (q (w 0x5c4dd84e0802f 0xb1405c854d032a 0x3e0038027001e 0x260200bc07b0919) (w 0x231406080b99672 0x200c00380ef09aa 0x39e00786810aba 0x14a205cc0ef0171)) (q (w 0x241c08583730e2e 0x3040dc8a9f0282 0xb4c16680b90a62 0x1c00688d101ce) (w 0x153c2a985510a9a 0x157440180ef09aa 0x3061e5800f0d02 0x3045fe815910f1))) (q (q (w 0x1a042ae8007002a 0x2e0446840c1801e 0x30400a880302a6 0x3c340855d000e) (w 0xed426d81e2802b 0x8f2060c29d0106 0x1c1d0891f02a6 0x1a042ae8803001e)) (q (w 0x79c10740e7801e 0x1534003891f01ce 0x200c00a800f0742 0x5600786810aba) (w 0xf2a0a9c20d001d 0x540a98cc30ce6 0x39e07380070946 0x2f40738423123d)))) (q (q (q (w 0x54c003800f002a 0x13a40e984f8802b 0x103427e850509ce 0xee44ac822d0c92) (w 0x250c43780150aba 0x2562073c0070bfa 0x108c48f859701e2 0x542ae80e703f2)) (q (w 0x1c2fe894310de 0x135432e86ec81cf 0x2f2c1e84159802a 0x14c405c889482c3) (w 0x19740b040b98a6e 0x1ad45a2842b0172 0x1c2fe855d02b2 0x260205cc4d501ce))) (q (q (w 0x153c53780e79652 0x57c26780dd079e 0x25640da81b1044a 0xfcc003801501e2) (w 0x165a0acc1e705ea 0x264c4ac894310de 0x23442f682a882bf 0xec0af83810102)) (q (w 0x133c19d855d0cb2 0x1bbc00382cb059e 0xfcc26d80a105a6 0x20656d801503ce) (w 0x1bcc2a6836b057d 0x23b20afc015044a 0x57c267808104b2 0x79c56d83f3000e))))) (q (q (q (q (w 0xdec179843e8103 0x1bcc0c182d30142 0x2b6c0f38015044a 0xa74113416182d2) (w 0x243438982110452 0x25cc27181230a4a 0x178c04887050a4e 0xec183874b0c96)) (q (w 0xb3c16589070dde 0x2841e683b505a6 0x3c40b085a909b6 0x79c17a83f3002a) (w 0x1c4c9803711da 0xee003899302b2 0x3c401d81590101 0xee0038993002a))) (q (q (w 0xec299819d1301 0x5407889590aba 0xa7201dc0071326 0x10a43098377046e) (w 0x196426d84b7076a 0xbd41f9803b0026 0xee0f38015000e 0x622040c2291f09)) (q (w 0x23fc476412393aa 0x56618082ff120e 0x2a7c56989f7120d 0xfca0b0c037112a) (w 0x7e4198416985aa 0x10e40fb8436833b 0x3ae0758906833f 0xcca0f5c9fb11d9)))) (q (q (q (w 0xc9c522420d8306 0x1d625f8074841f 0x1522108c31718a1 0x18d43ea84ff0fae) (w 0xfac1cd839905b6 0x7442b783e516e2 0x23b2113c86f01ba 0x3992113c2270512)) (q (w 0x2cac28084e903a6 0x165c20686490ace 0x283c0db89591326 0x3d2c06e894310de) (w 0x14cc4c041b781fe 0x157428085d509ca 0x250c4378597081a 0x2d5c4c587e0847b))) (q (q (w 0x6544ac823d1326 0x2b9c172832703be 0x40406e8325036e 0x2fba080c0ff1e96) (w 0x6a0efc533064e 0x4061d082270202 0x40448f82f5036d 0x31a41084101933a)) (q (w 0x1420dbc72b0e42 0x5740ce422785ea 0x8f615981f9079a 0x92e16a829b0661) (w 0x145a129c1e70449 0x96645b88790226 0x2402142c1711325 0x63c144c57b14ce)))))) (q (q (q (q (q (w 0xbac1ab4285850a 0x8d4114882c8523 0xa6c15b83588453 0xd64404808c8553) (w 0x1ca471d8123071e 0x8cc026829b0622 0xe44091408d87ba 0x2402046c08d11ce)) (q (w 0x2642046c08d06fa 0x8a41ae895307be 0x42c09081250482 0xaa402089ad06ae) (w 0x13414d8e1d056e 0x1361ee82330626 0x7340de83e90f49 0x1ac60c87430e82))) (q (q (w 0x239c035c57b0ed2 0xa1449b8863009a 0x15ec1c3808d1326 0x136142808d1326) (w 0x8f2046c5870755 0x7e437a849b09b6 0xcc414f81ae824b 0x1bca0d7c0050656)) (q (w 0x175a0e6c5d702a6 0x57c2e84229857e 0x24641ba828882bf 0xe0c48c4233809a) (w 0x1361198993009a 0x232a119c0071321 0xa162b7804d1702 0x8ca124c2490ddd)))) (q (q (q (w 0xb7c1994233850a 0xa261218c5c850b 0xbb617a864b0249 0xd5c08582411449) (w 0xa6c18c82b70552 0xade19381948553 0x175a179c1530ba5 0x1340a642f9864e)) (q (w 0x4d2026c2331326 0x5dc18e81ab0306 0x23141288a5306ae 0xb5401b829b03c2) (w 0xf0c24d823c826b 0xc7c1c2414d8c5e 0xc3c0504233800a 0x1652181c2d30603))) (q (q (w 0x1f6c111430f855e 0x942f380fd0efa 0x3994303860119da 0xcaa012c40d0c92) (w 0x1a444a40fd85d6 0x88e29b892680d3 0x7da04dc09b056d 0x3f215bc2a30586)) (q (w 0x127c17440fd858a 0x18bc0be883b0772 0xee20bec2b303f2 0x174a18bc1f916f2) (w 0x3e00783630352 0xd8c05f812708b1 0x7dc38d82af0a52 0xadc2998183053e))))) (q (q (q (q (w 0x1fcc0728f9a817f 0x8641108d5b1b7e 0x2f7a06bc0d70f82 0x103414980250aee) (w 0x3960fc838c804b 0x155c36981f50831 0x1a2438180f909f2 0x141423084790d06)) (q (w 0x4e41d7802509fa 0x103459b890b108a 0x1412012c6490af6 0x1034012887f01de) (w 0x14c448a40258af6 0x3bc0d48b390ba6 0xa2c140887f18a6 0x13541d9818102a6))) (q (q (w 0x13448e8025121e 0x9661388bb0af6 0xa4207cc2550781 0x35c45d415384a2) (w 0x75a0fac8451216 0xba40314025804a 0xe5457380890586 0x197426a809b09a6)) (q (w 0x243c29b806d123a 0x1343b1857b0b2e 0x75c012890b108a 0x88612a8be48113) (w 0x140fb83030665 0x22ea140c183053e 0x26c1ca428b9b6a 0x1f12148c4d503f2)))) (q (q (q (w 0x21fc48f868b01de 0x62402680250112 0x22614d8152804b 0x6a0a9c2e7183d) (w 0x15dc1b44293858a 0x20743b6876709f6 0x2d6215bcd891f1a 0x238c49783038ebe)) (q (w 0x237449183028633 0xecc072831903e6 0x356c15b86810d12 0x6c0258d891b7e) (w 0x2304340806283e7 0x81c42a81f30eda 0x309c46041f38036 0x6c0f98643062e))) (q (q (w 0xac20f9c57b10aa 0x60442788dd015e 0x15ec42a81f30036 0xe34187836283e7) (w 0x2564324830d030a 0x13540078062830b 0x614007c2070a6e 0x7cc4c081858036)) (q (w 0xecc0a480e483e7 0x15ec42a801b16f2 0x285c03c804081cb 0x104072818480f3) (w 0x1a041d940e583e6 0x21543b6801b09be 0x61603d80690af6 0x20c444080d710f1)))))))) (q (q (q (q (q (q (q (w 0x3940c240d780f6 0x1354179806281cb 0x7960f28886830b 0x237442780af11ed) (w 0x794140857b10aa 0x60c00d8207030a 0x39428380410a66 0x28404881de83e7)) (q (w 0x2fc0f282c503f2 0x14cc0c1801b001e 0x13401280e503e6 0xf940de82c6801f) (w 0x190c2f18625048a 0x28c35a81f9071e 0x1414081f70666 0x21ec00d80af10fa))) (q (q (w 0x20c44408183053e 0x137a051c07b00d2 0x54c04483df1a9a 0x6c06b80cd0622) (w 0x39400780690146 0x3e012807b009a 0x7e2051c1f9051d 0x26c132839501c2)) (q (w 0x248c21940af89aa 0x248c03540bf909e 0x2bc1a388dd109e 0x1b40be406b8036) (w 0x2fc00d82550a6e 0x1ac1a3868b1d1a 0x3e2057c04d004a 0x88a05fc4370292)))) (q (q (q (w 0x285c00d80bf026e 0x2bc01a83110112 0x94026806b068e 0x23b46da80a880d7) (w 0x1c2c3908488815f 0xc3432584390bc2 0x10dc08782b30036 0x260421e8649081a)) (q (w 0x13541628394819b 0x1ffc6d48a170036 0x3344ac853700da 0x882066c0af0202) (w 0x10f4721830d086e 0x26c070895481af 0x35c4ac806d04ca 0x260401a821d0036))) (q (q (w 0x5fc558801a81af 0x10dc087825508e6 0x2562072c43d081a 0xc4404480e500f2) (w 0x2604066829b01ae 0x1ae026802500d6 0x65203ccb7311ed 0xa0403c818505ca)) (q (w 0x1341a3801b03ca 0x1e603585330306 0x15c00d8233054d 0x10414f80af0202) (w 0x13403580790a0e 0x1a2c5714057801e 0x134007807b00d2 0x3e0c4802500ae))))) (q (q (q (q (w 0x31c2012c0050509 0x6a415f81970712 0x14c42c5405789b6 0x1904321812480d7) (w 0x2be16283ca80f3 0x3b52066cdb510f5 0x1bcc0cb83890556 0xc1452283cd09b6)) (q (w 0x35e00783810036 0x6c29e84db02bd 0x3152072c1e9148a 0x65c1c48e911cea) (w 0x35c00d84db00ae 0xc1416a838f0702 0xf3415f81a90306 0x129c0414057801e))) (q (q (w 0x35e522879f050e 0xf2c379815f0a7a 0xafc02b801b09b6 0x7a41828a450306) (w 0x96a02bc00f079a 0xc8c135854f0416 0x1e7c396807d045e 0x291407281e900ce)) (q (w 0x2b3c591834280fb 0x14cc0648fd3060e 0x3c4048838100fa 0xaec16082c3002a) (w 0x7342f182250bae 0x13400d82ed09b6 0xbc416a82df071e 0xf340f48305148a)))) (q (q (q (w 0x175a03ec057001e 0x1a2c00d84db136e 0xf340f4805700fa 0x231a02bc04d001e) (w 0x22dc2c38183186e 0x1a2c621821d10f2 0xd3448982c50656 0xbd41768375087e)) (q (w 0x383c19f851680fb 0x21ec4428231085a 0x27b443c40c99116 0x21f43a280c881cb) (w 0x2cc44e088fc8193 0xcac2c3804d0192 0x60c2e286f30d02 0xfcc16280af0656))) (q (q (w 0xbb403e834d1226 0x3c026801b05ea 0xbd400d405780ae 0x32609a816900fb) (w 0x6a02bc00f00ae 0xa7c106407980f2 0x43e176801a81f3 0x23b2092cd271129)) (q (w 0x57e468813793da 0x1bcc00d417d80ae 0x7a415f85cb01ae 0xe041828a45079a) (w 0xa1c252808281af 0x5fe0f481e30bae 0x35c0bf84db0035 0x26045a880690506)))))) (q (q (q (q (q (w 0x241c18381e9071e 0xe0418288ed05be 0x14cc1a440d7879a 0x318a0bfc8ed00ce) (w 0x1344ac817303a6 0x2254077894310de 0x43405b806b030b 0x60c0bf88950686)) (q (w 0x1e40be838101ae 0xf344838a45060e 0x23b41c782df060a 0x1ae026800f00ae) (w 0x79c03cc07d07e5 0x35e2c38acc80fb 0xcac03c82931189 0x35e08980d700f3))) (q (q (w 0x35c4c0818300f1 0x23b4035807d112a 0x3c064800f00ae 0x83c0b4400f8312) (w 0x7e407940578356 0x1e614d813c80d7 0xcf203ec2b30339 0x35e0fc807d06b6)) (q (w 0x37a079cedb0679 0x104c3fe85c30342 0xb6c2cb8cff0246 0x4360e88b4105b2) (w 0x301a0b4c1f5123d 0x247c0b4818f0aea 0x2ca0b4c00f009a 0x7445a085c31aba)))) (q (q (q (w 0x1a24444856d19b2 0x3c02681790d06 0x1040f540b382d2 0x25642068b371e36) (w 0x842b7801b0302 0x22540b4800f009a 0x2ce0b4807b0166 0x22ea0b4c41319fd)) (q (w 0x2cc0b8817d9b62 0x5c4010417f801e 0x2ce00780b302fe 0x10201ac0350151) (w 0x2fe46e80bf0a0e 0x93418d8e0b16d5 0x1f4173895482ff 0x63e010800e8303))) (q (q (w 0x117a0cbcab90381 0x56a0dec465077e 0xc020d3c1b1034e 0x7e403e826902ea) (w 0x13440a241cd800a 0x3ca0a2c2170886 0x9540e6807d04d2 0x84c62182b303f2)) (q (w 0x13dc32e8273141e 0x12f40de40f380da 0x190c67f84070b86 0x1f40da833c839b) (w 0x2b9c0e682b303f2 0x1b427b865d01e6 0x12f420381bc81e7 0x3ecc66c85c31312))))) (q (q (q (q (w 0x74e2b785e30c86 0xacc0fc819b01ad 0x1a34342877903a6 0x19742b780f30d02) (w 0x3ce036872909ee 0x1bdc32186810219 0xe3c16b84bd00fa 0x20c41f283eb0b86)) (q (w 0x74403d856f1102 0x19740e880f309ee 0x140e240f38036 0x27541c780eb0ffa) (w 0xb6c06f410d82f2 0x274c08640df85b2 0x15bc0e682b303f2 0x3cc00d865d03a2))) (q (q (w 0xe6c06f410d80da 0x23b42e183eb07ca 0x21bc0e982b313a6 0x434346868b0d0a) (w 0x10f40e8806d0ade 0x63c079801b0cba 0x37e026800f0166 0x1382086c17900bd)) (q (w 0x3cc06f810d0d16 0x3c026818f0166 0x3da45b880be81bf 0x6044da40f3811e) (w 0x28c24d84dd00ce 0xcf41be81b515ce 0xacc32581f900fa 0x2562033c4f701e6)))) (q (q (q (w 0x3ce04780a385f6 0x37c03381790459 0x13405981d1031e 0x98a086c00f0ade) (w 0x274c4d6808905ce 0xc220c0c2b30622 0xb5c37880a7097a 0x21bc4a188ed07d6)) (q (w 0x1a04346868b0d0a 0x192c0fc8181021a 0x2cc0e8806701e6 0x37c007804d031e) (w 0x3ce04784de80cf 0x13dc03e838f0245 0x13405980f30036 0x6c03380df001e))) (q (q (w 0x256415a888481e7 0x30c2088144821b 0x17042b180a7078a 0xe6c01485870b7e) (w 0x76407588ed000a 0x5e41c7886f112a 0xb6c03a89d51f1a 0x19240e88b4105b2)) (q (w 0x1e92014c08f0566 0x12f42e083090342 0xb6416d86f113aa 0x21bc4a18b4105ae) (w 0x1a04346868b0d0a 0x23c32581f90052 0x6c03380f3021a 0x63c05981d1009a))))))) (q (q (q (q (q (q (w 0xa2c014c0df001e 0xeba033c04d0166 0x22ec00780671dea 0x91462e40678052) (w 0x160c2a087a50fe6 0x17fc20b81bd099a 0x1a143bc8989080e 0x6fc2b786810d1a)) (q (w 0xe8c1a04075839e 0x87c13889f10482 0x1d46218213042e 0x11e4036865d039e) (w 0x1d618386430ade 0xd1408d850f0b79 0x9043e684bd0c4e 0x101c13887a7037a))) (q (q (w 0x18041098217043e 0x178c03681391886 0xa243f9408f8c86 0x6f426685830a82) (w 0x262420385ff082e 0x1a0434686850ef2 0x19741838075011e 0x190c2b7847900da)) (q (w 0x4845258bd480eb 0x2240708af1051a 0xc440bf850705c6 0x1d446b83af0536) (w 0x242c42280b3009a 0x1ca421884f700da 0x2daa03ac00f0052 0x5940b18f13024e)))) (q (q (q (w 0x19a047c06d0a6a 0x247a03ac01b00ea 0x13403a80a785f6 0x1d601480b3001e) (w 0xdf403e81a707a5 0x270c78980a709ee 0xacc0fc818104d2 0x3c036806700ea)) (q (w 0x197402680290166 0x2b42de40678036 0x1ee4409805d0b3e 0x85c121800280bb) (w 0x1c0c02e87a70da6 0x44423c84ff1916 0x235c2098417028e 0x242c4228c831466))) (q (q (w 0x3bc2b786430396 0x19d4332400390fe 0x2840408f45048e 0xa40a98ae716be) (w 0xa6c39484f70cba 0xc5df83110112 0x1ea445d856f01de 0x10f4033887f001e)) (q (w 0x6c014804d0166 0x3c02680b3014e 0xc1c1cb40038052 0xb3c46b88f10c7a) (w 0x6d405082eb063e 0x1f40ba833d071e 0x6c0fc82b309ee 0x19c43f8003014e))))) (q (q (q (q (w 0x13401480b3001e 0x19e18a83fe8007 0x2cc007859b0099 0xc487890b108a) (w 0x3db437740038052 0x283c0e08213058a 0x1b401b82f50cba 0xa600d804d0006)) (q (w 0x1d64608db5017d 0x3c014801b165e 0x22f42cd4081809a 0x6c03a80811072) (w 0x1d60268029001e 0xa040c2fb11a1 0x166a03ac0750706 0x28c17d886f1286))) (q (q (w 0x13403a8029001e 0x1ea403c80cc8053 0x1c4022813080eb 0x104c05b811916b6) (w 0x72c2b7808701de 0x87c45b8cc5008b 0x178c3008c43042e 0x20e445e88790c86)) (q (w 0x134007802900ea 0x28e1bc88b880e3 0xc014807500e2 0x32c02e4071809a) (w 0x28cc05b8147082e 0x15bc70c8ccf01de 0x22f466280a78396 0x21e445b80710146)))) (q (q (q (w 0xa4026800300ea 0x42c6884071801e 0x92c35a814b06aa 0x13dc321807105aa) (w 0xa403a88790396 0x1c6001804d001e 0x20458187a91129 0xa4007804d00e2)) (q (w 0x1d6001838300e3 0x112051c2fb1129 0x14140398c43042e 0x15bc0778087014e) (w 0xbec4a1886f198a 0x3a645af40458146 0x28404582470d02 0xd6404483f3034a))) (q (q (w 0xbec14d82d50622 0x1143fd407385ea 0x28c17d807311da 0xa4001800f0036) (w 0xa6026807500e2 0xc022c01d0035 0xbd40a640718052 0x1d60ac832880e7)) (q (w 0x1ce0fc807312b1 0x8743458575178d 0x3c026821d00ea 0x1d603880290006) (w 0xa4001801d119d 0x3c026808100ea 0x199423f407580ea 0x9d421b8235066e)))))) (q (q (q (q (q (w 0x57405d89eb0276 0x126c37a82e9047a 0x192c17a814d0dde 0xa4159845103f2) (w 0x1c400d80750006 0xa414c80028053 0x84c507801a80e3 0x28cc2068b5512b2)) (q (w 0x6a03ac56f01f6 0xab403a407380e6 0x162402e407591a2 0x8641a881470222) (w 0x3ec5198b19081a 0xbfc68981330396 0x1764a1886f0ade 0x582040cb910035))) (q (q (w 0x17447680878536 0x22540078003009a 0x13403888d100ea 0x1760148003001e) (w 0x174038c3810005 0x2dfc7e9405d8052 0x3c0018029087e 0xa4038805d009a)) (q (w 0xabc17083328007 0x10bc5a2400f853e 0x1bbc25e86b50b76 0x23042b7865d0dee) (w 0x390c06186810d1a 0x7432180071886 0xa617a8003009a 0x1762b5868d02d1)))) (q (q (q (w 0x1c634581f10005 0x63203acdc70005 0x5ac2ed88c10f86 0x5bc33782410c42) (w 0xf5c67181fd06ce 0xc1c27682b91ce6 0x20e40cc874b074e 0x234400e8643117a)) (q (w 0x13421188bb119e 0x22da00ecdb10006 0x108c45d801d006e 0x234200ecdb10006) (w 0xc21188bb0052 0x15bc0778d3a8053 0x7443c821f0396 0x233c014804d1b62))) (q (q (w 0xc0268a6b1b62 0xdc0038136803b 0xc21181d70036 0xc535801d0053) (w 0x1ea40264089809a 0x29ac044801d00d2 0x95a044c04d0006 0x7404488cf000e)) (q (w 0x62a00ec003009a 0x245404781b906a6 0x54446b8511074e 0x2cb4487865d00da) (w 0x15bc02680dd1e26 0xc21188451216 0x36a401f81ee8113 0x14d4047843504d2))))) (q (q (q (q (w 0xeba01fc06d009e 0x2c425e84ed0212 0xa542038417037a 0x190c64d805d19ea) (w 0x166c487856f0bc6 0x108c026890b108a 0x274a027c0030e96 0x245428888d70c6e)) (q (w 0x1974036804f007e 0x21142cd890f0112 0xc211804d1216 0xc211801d0862) (w 0x384201fc0030386 0xfc027c0ef0396 0xc211804d0b1a 0x14d419a8590807f))) (q (q (w 0x25644c0806d141e 0x250c476859b0a22 0xc026838310de 0xfc00e803705ea) (w 0x1741c1889480bb 0xc6e3803f003a 0xce201fc01b009e 0x84c7258c0b1df2)) (q (w 0x103459a8a2d0d02 0x17616782cb05a6 0x1a04385870902cd 0x8440508b3500ba) (w 0x151c26d8cc30b4e 0xb42e8846b0baa 0xbd448981e70a66 0x7fc048800712b2)))) (q (q (q (w 0x19ac4c0405d8076 0x23b418385e300ba 0x1c1ba8907006e 0x3fc2788a7080bb) (w 0x169c108890d02f6 0x14cc01685d50a8e 0x36c38a89ea805b 0x184108890d023e)) (q (w 0x175c2678963034e 0xdec0da81b1035a 0x1144016843701ea 0x7fc489805d0c96) (w 0x13401d82f5006e 0xdd4483874b03ce 0x740348003000e 0xc01f842303ae))) (q (q (w 0x1ad43c585d2805b 0x13541e580b90a62 0x34c38284e7030a 0xc1c1d38b511302) (w 0xc3a58139000e 0xee02686430bc6 0x294c52381b9027d 0x1974055834d07e6)) (q (w 0x55a02ec2f501de 0x1a1410b829711f2 0x178c3008a2d0d1a 0xd341c7804d0c86) (w 0x226026840d012a 0xac044852301cd 0x23b4188805d12b2 0x250c437804d0076))))))))) (q (q (q (q (q (q (q (q (w 0x3bc0038375120e 0x75c00e82f5005a 0xae01f80030846 0x19542eb81b506f5) (w 0x3c45c883f3001a 0xbd426a80d10796 0x80c0b9400d86ea 0x3bc09c80031656)) (q (w 0x1344ac840d0c92 0x11ac097853c8077 0x3540d98f4b002a 0x13ac5e883bb07de) (w 0x23b418889ad04aa 0xac325800d0076 0xbd4483802d0272 0x108c0eb8375000e))) (q (q (w 0x6c01f801d0006 0x22ea00ec04d00e2 0x38a4291402b806a 0x7414c8894805b) (w 0x90451e87828077 0x14c13986b50c86 0x1b432e858f074a 0x243c46b83af04c2)) (q (w 0xc026801d123e 0xdc14c88ec807f 0x70a01fc01d007e 0x1760018053809e) (w 0xfc02e804f0075 0xc2118a350036 0x13459789ed003a 0x247c0b888ba8077)))) (q (q (q (w 0x7414c403f803a 0x1741c088d080bb 0x108c01d801d007e 0x255a01dc0750006) (w 0x33ec001403f80fe 0xc21181d700bb 0xa414c88d08007 0x3f4a014c003003a)) (q (w 0x13400e843f19e2 0x2342014c0290006 0xe04014404d8312 0x7ea014c003003a) (w 0xa4034804d153e 0xe0402e801d0006 0xe01d8003003a 0xa00ecb0d1531))) (q (q (w 0xa8c62a40298bfa 0x644067403b855e 0xa02ec0030c6e 0x1c9c00140718cb6) (w 0x1fe395800280eb 0xa044c2370005 0x1964001408b8d3e 0x1960328002811f)) (q (w 0xa050c6130005 0x1a8400140a38c22 0x2ae32b8002814f 0xa056c22b0005) (w 0x1a5400140b18c2a 0x2de1a780028167 0xa05cc0291971 0x12e400140bf9752))))) (q (q (q (q (w 0x32e6f880028187 0xa066c8510005 0x38b400140d19bf2 0x36e706800281a7) (w 0xa06fce9b0005 0x3bcc00140e7988e 0x31e063800281d7 0xa079c3770005)) (q (w 0x97400140a5814a 0x3fe637800281eb 0xa084ccef0005 0x20dc001410d83ba) (w 0x4666c080028223 0xa08dc4870005 0xa4011411f8cbe 0xa608e80028047))) (q (q (w 0xa08ec9a30005 0x12c40014121945e 0x49e25b80028247 0xa096c12d0005) (w 0x22ac001412f8e8e 0x4ce4b280028263 0xa09dc7370005 0x10c001413f84f6)) (q (w 0x51625780028087 0xa0a3c3b70005 0x9dc001414b84fa 0x54620d8002829b) (w 0xa028c0510005 0x230c0014097812e 0x33e067800282a7 0xa0abc1c90005)))) (q (q (q (w 0x1dc001416384fe 0x596260800280ef 0xa049c0930005 0x3d0c00141678a7e) (w 0x5ae263800282d3 0xa009c0130005 0x2f4001416f90ce 0x5c613c8002817b)) (q (w 0xa018c0310005 0x140c0014173840a 0x5ee0db800282eb 0xa0bfc98b0005) (w 0x89c001418190a6 0xe6af8002830b 0x23b2067c637019d 0x23c00d4125824a))) (q (q (w 0x2f417084368317 0x574094833d0872 0x26740fc864b02c6 0x442094c2b30052) (w 0x7e400d41118112 0x67400d4145828a 0x6a002c00505be 0x3cec088c07f0222)) (q (w 0x1d84189872482c7 0x1a0439f8c2e831b 0x634483418f82c6 0x192c06d808509de) (w 0x6c326807f0052 0x3cec0b1818f11da 0x200c3408110810b 0x3cec042809d0ada)))))) (q (q (q (q (q (w 0x2761d0891e810b 0x5f20b1c0450109 0x6a0b1c1630042 0x58c0c6c0290186) (w 0x1c3c0974085810a 0x2dfc00288b8825f 0x1f2002c2b311a2 0x126c0ae8121170a)) (q (w 0x6c0c981f905ea 0x1203ec00505fe 0x16042807d0a3e 0x144768c27116d) (w 0x1f66678022800b 0x4a2002c0450009 0x1a040bc8073087a 0x14042807f0222))) (q (q (w 0x15b430c8c2e808b 0x2c405184070d02 0x141c1804480e7 0x22ec613891e800b) (w 0x14090c021008b 0x54c03580d68253 0x54415980290036 0x1ac0c0801a80d7)) (q (w 0x17a035c0850252 0xa92039c02900e6 0x49c71d8313054e 0x4c409d824f07fe) (w 0xa404480b10222 0x224039807f0326 0x1ac03f80050326 0x140c6806a800b)))) (q (q (q (w 0x1ae17f80e8800b 0x51a039c4c31175 0x67a042c01b03f2 0x35e159802903f2) (w 0x235c485884500d5 0x7e40a6815c80d7 0x35e06b87090052 0x212074c005021d)) (q (w 0x21672780e90152 0x59c48981270181 0x5644f240c185ea 0x2141d08cfb123e) (w 0x35c148805e81d3 0x309c00d819305da 0x2160748085000a 0x135405280430209))) (q (q (w 0xa40fc864b01ae 0x21404f81108087 0x5d401980fe813f 0x64c058800d05ea) (w 0x6c03f80890052 0x214002809f013a 0x34021801a801b 0x160028189000a)) (q (w 0x3346e4400d8102 0x10dc3878b070246 0x64c08e805d0472 0x14006863704aa) (w 0x3467d891e801b 0x5140024029802e 0x1b409940298052 0x11145d6404382de))))) (q (q (q (q (w 0x14021802880bb 0x42408f8c748053 0x1fc31b8255019e 0x36c40eb40818622) (w 0xa40c388bb0ec6 0x360028043001a 0x1400680430101 0x1c6438480be800b)) (q (w 0x2cc0ea83f2801b 0x1403880f105ea 0x10e03280f08053 0x175c0d480291289) (w 0x1354078801501b6 0x21e401188b68053 0x141c6d888bd1072 0x2dfc00e88b88103))) (q (q (w 0x1ce443c81cb01de 0x76c5d282d4803b 0xbd408d80cb1106 0x1c400e8d9f0036) (w 0x1f200ec0810aea 0x2dfc46a88f31082 0x206678887c80fb 0x21600e837500fa)) (q (w 0xc4403880890059 0x7600e8085005b 0x141c011c02311d9 0x21644a894310de) (w 0x2344042873902c1 0x141c0168022810b 0x2254042894310de 0x1a04050401d803a)))) (q (q (q (w 0x3bc59c88c68047 0x3522016c5751b3e 0x21e4445808581f6 0x21a016c01d005a) (w 0x21bc69388ed0012 0xb444a88d11286 0x4ac5d2829a8013 0xbd412880cb0206)) (q (w 0x1f4084801b01be 0x22471483750aea 0x241ba808100e2 0x2240bd8266805b) (w 0x2604004807f00e2 0x702004c02d003a 0xdc17a829d0466 0xa7c00d801d800a))) (q (q (w 0x1c403680771b8e 0x1b402d8050805b 0x24016805b8a6a 0x16c01b815e805b) (w 0x2016c009005a 0x6bc1b9400193da 0x1c5c388829d1582 0x742fd81970382)) (q (w 0x400d85db05ea 0x1dc0368071005a 0x238a000c0050012 0xb400088b7010a) (w 0x6a000c009006e 0x24000801d830a 0x4016872e8003 0x6a000c009003a))))))) (q (q (q (q (q (q (w 0xa8c2928565001a 0xf3400780f90e36 0x14c40c1829f0b16 0xcbc1d440098002) (w 0x231405380830bae 0x10c05780f101a2 0x262006c00109aa 0x37c1e5800f85a2)) (q (w 0x76002807f027e 0xb649280150229 0x407880150019 0x2600d800901c2) (w 0xb2006ccfb000a 0x14dc00d81ff09aa 0x8fc129402d8002 0x7fc26a80ab1796))) (q (q (w 0xb407080010a6e 0xa7406c8320805b 0x277c4768e9f02ee 0xb4c05a80e101a2) (w 0x5406d82cd05a2 0xf2c0f088c503d2 0x2254076802901e2 0x2344000804309aa)) (q (w 0x344ce800d000a 0x10e09a80568053 0xa4000801d0035 0x1401680050012) (w 0x21ea000c00d133a 0x4f2004c04f01ca 0x240008739009e 0x320c6d888788013)))) (q (q (q (w 0x2004c0091e46 0x40c480090706 0xbd412485da8013 0x2ac000808b00da) (w 0xdc004801b000a 0x126410040018012 0x22c0a982f50dee 0x14000801b0316)) (q (w 0x1bc12f84248013 0x2dc1368033087e 0x62c17a816501e6 0x4a006c0010036) (w 0x2200ec82f097a 0x2e400e8879006e 0x3cec004cdb10036 0x31c24e8118803b))) (q (q (w 0x161c012402980ea 0x21e45bf8a231172 0xdfc5a8402d91a2 0xa7c5be88c70dfa) (w 0x230443c88b7005a 0xce002800111a2 0x2e6c44080f70411 0x367c2ba8d5d1b12)) (q (w 0x74019804b024a 0x161c6f0400d801a 0x1cf434081ab0026 0x5842ba8b7d0eda) (w 0x3414d801b005a 0xb0c1ed400d803a 0x62c17a83f30616 0x2d32016c0050002))))) (q (q (q (q (w 0xbd4016830b058a 0x6c00280010316 0x3401b800d003a 0x1c72740098012) (w 0x2da006c0090036 0x101c25e844d00aa 0x35200ec0f301ea 0x24c00281d50166)) (q (w 0x33ec092402d8002 0x62c0168009000e 0x3600d800d0012 0x6c003818b0181) (w 0xce0e38058805b 0x59c26d841d04d9 0x3d401b816503da 0x1417780650316))) (q (q (w 0x34016c02d0036 0x2894427400d8012 0xde00280470092 0xcc45c8307022d) (w 0x3bc012838f0af6 0x22f40c1829f01f2 0x9600088c11072 0x964698838f0119)) (q (w 0x231c21681131ac2 0x10c45b801d004a 0x62c17a81670076 0x446088790c8e) (w 0x1400d8009001a 0x1bd40138228803b 0x41e684db0026 0x309c00e401385ea)))) (q (q (q (w 0x6c003896e803b 0x74034804d01da 0x24064401d8012 0x24016801d001a) (w 0x3602e8d368013 0x62c0a5817f01cd 0x22403f80010036 0x7600280090276)) (q (w 0x241a007c00f0009 0xe0c1ba80df100a 0x9667d80090036 0x33ec01280e30011) (w 0x4e1f78012804b 0x55403780310671 0x4c1a683f3012a 0x2240c582f501fe))) (q (q (w 0x4e004807f0002 0x2c41cf80a71255 0xb14001825b0146 0x62c06f82f50616) (w 0x1fc000801b0112 0xe00280250012 0x9400180130035 0x2ec0374003803a)) (q (w 0x424007802f0dea 0x37c17a808f01fe 0x1fc000808902d6 0x7400d80090006) (w 0x4240aa83f2801f 0xc00082f501fe 0x3c16a801b0012 0xe02980018006)))))) (q (q (q (q (q (w 0x5c0018cfb03ad 0x15ec0eb40038002 0x101c0778a330a0a 0x448e887f01e6) (w 0x3e000817c8013 0x3c044823b0141 0x247c04580ef0316 0x448e887f05ba)) (q (w 0xbf414d8358801f 0x69469389e511ae 0x2b9c193839d0bae 0x22ec26a800310fe) (w 0xd92009c0010696 0x22ec00986f70d02 0x1354055857b10fe 0xe7419940138002))) (q (q (w 0x2ac03180d315ce 0x6a44c6800109aa 0x2240b982a1055e 0xc009807f027e) (w 0x4e000887f01de 0x188c31382bd0c55 0x50c0a084410376 0x1bfc369852f0216)) (q (w 0x13fc347868709c6 0x60c01985050022 0x2ce416487c5053e 0x4c1b680910c8e) (w 0x3c0eb80ef0af6 0x211448580030012 0x4002891d10fe 0x1cc61380688013)))) (q (q (q (w 0x4004807b0042 0x62c2038022801f 0x2242bd8baf0eda 0xcb422e4011801e) (w 0x44034805f00f2 0x2403d800f0006 0x2609c80038002 0x112477b821b003d)) (q (w 0xac00140098012 0x19c058400f8002 0x2240c5817f02d2 0xc00d813b0296) (w 0x40904011800a 0xe40d1826e8027 0xc002816500c2 0x7621480f4802f))) (q (q (w 0x81c0798013002e 0x5e00d80650316 0x1c010816d1175 0x400d8017003f) (w 0x25c0f683fe802f 0xc0c5820701e6 0x5e00d80170047 0x9942e9818301c1)) (q (w 0xc00284d50a6e 0x40358016804b 0x400b80a9123e 0x1fd41fa8432804f) (w 0x241b786c08057 0x23643238f5f1832 0xfe41fb846d1246 0x1402583a10866))))) (q (q (q (q (w 0x18a017c137005b 0x26c0128ae7002a 0x6c01780158006 0x2a401380210742) (w 0x4ba012c001002e 0x36a454b85390e42 0x49c57382f705ce 0x371c45f829b00c2)) (q (w 0x62c02080970a0e 0xc48f80250036 0x285c49a40278002 0x18409382e515ce) (w 0xc0c58097117e 0x9400d80270002 0x184015890c804f 0x2eb450b810b02b6))) (q (q (w 0x2534216858701fa 0x25c00a84e50292 0x841d080350082 0x9c00080050006) (w 0x5e00b801b004a 0x5fc45f80ad01d5 0x9e000808b021a 0x49c0b887130fdd)) (q (w 0x22fc014853900c2 0x10404b80270a0e 0xc04580070316 0x54c4f688d70002) (w 0x5c00380211176 0x36cc003c0010036 0x5e00088bb11ae 0x2b9c3758a1705f1)))) (q (q (q (w 0x49c5d280a104a2 0x15ec5e7803d1a8e 0x6c0c58097117e 0x4c48f834b000e) (w 0x4e0008003002e 0x5e01280230035 0xdc2198a05120d 0x52428083f70552)) (q (w 0x10400a84e5029e 0xe84011c003000a 0x840128017001e 0x1c06e801b0026) (w 0xf40c580a08027 0x4c0458107179e 0x112003c01b000e 0x7407940138002))) (q (q (w 0x14cc14f8d7a802f 0x5c00d401d8006 0x4c01080070016 0x150405e80a08017) (w 0x204c004800d080e 0x86c5c387a70f6e 0x10b41948213042a 0xfc4c082ff0c8e)) (q (w 0x12c00e894311da 0x62c00a8091005a 0x141d080c50036 0x84003800b0152) (w 0x8a003c0010026 0x2c00783a101f6 0x6c0098021000e 0x1c00f801a800f)))))))) (q (q (w 0x4ec00140018002 0xc0a58004800f 0x260288002800b 0xa005c1950005) (w 0x141ff40038202 0x6c003812d01e6 0x168c005400d8002 0x29941728ae70032)) (q (w 0xc004815707fe 0x37406180e70162 0x5ac002801102fe 0x1fc00380890316) (w 0xd800d0002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h28 h42 h44 h56 h58 h59 h60 h64 h84 h92 h94 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2480439 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3946,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R Z1046 u5 5),(R u101 Z1901 101),Z2753⟩,⟨⟨Z480,Z4059,Z480,Z480⟩,(R u57 Z1242 57),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨(R u14 Z663 14),Z4145,(R u14 Z663 14),(R u14 Z663 14)⟩,(R u94 Z1537 94),Z2369,Z3231⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,Z884,Z1757,Z2613⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4003,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 Z1107 94),(R u101 Z1938 101),Z2791⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,(R u121 Z1280 121),Z2214,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z725 7),Z4167,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1563,Z2409,Z3263⟩⟩,⟨⟨⟨Z87,Z3907,Z87,Z87⟩,Z917,Z1822,Z2647⟩,⟨⟨(R u71 Z370 71),Z4022,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1158 71),Z2026,(R Z2830 u56 56)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4096 u56 56),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,(R u57 Z3110 57)⟩,⟨Z764,Z1588,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3926,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1000 84),Z1868,Z2700⟩,⟨⟨Z443,Z4040,Z443,Z443⟩,Z1212,Z2061,Z2889⟩,⟨⟨(R Z596 u92 92),Z4118,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1447,Z2332,(R u121 Z3150 121)⟩,⟨Z794,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2488,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z849 65),(R u42 Z1723 42),Z2577⟩,⟨⟨(R u7 Z312 7),Z3950,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1072 u69 69),(R u37 Z1907 37),Z2770⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4064,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u57 Z1250 57),Z2181,(R u121 Z2931 121)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R Z4149 u56 56),(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,(R u94 (R Z1547 u78 78) 94),Z2383,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z892 84),(R Z1763 u106 106),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z339 7),Z4009,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 Z1120 94),Z1957,Z2795⟩,⟨⟨Z529,Z4082,Z529,Z529⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2219,(R u121 Z2979 121)⟩,⟨(R u71 Z740 71),Z1568,Z2415,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3912,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z940 u20 20),(R (R Z1842 u44 44) u164 164),(R u60 Z2661 60)⟩,⟨⟨(R u1 Z392 1),Z4027,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1167 71),(R Z2036 u56 56),Z2837⟩,⟨⟨Z573,Z4102,Z573,Z573⟩,(R (R Z1367 u59 59) u155 155),(R u37 Z2294 37),(R u57 Z3117 57)⟩,⟨(R u14 Z770 14),Z1592,Z2465,Z3388⟩⟩,⟨⟨⟨Z185,Z3930,Z185,Z185⟩,(R u84 Z1008 84),(R u37 Z1879 37),(R u37 Z2710 37)⟩,⟨⟨(R u42 Z450 42),Z4045,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u84 Z1219 84),(R u57 (R u42 Z2074 42) 57),Z2897⟩,⟨⟨(R u14 Z602 14),Z4122,(R u14 Z602 14),(R u14 Z602 14)⟩,(R (R Z1471 u30 30) u157 157),(R u14 Z2339 14),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z804,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2499 57),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,Z859,Z1728,Z2589⟩,⟨⟨(R u71 Z319 71),Z3955,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,(R u37 Z1911 37),(R Z2776 u56 56)⟩,⟨⟨Z499,Z4068,Z499,Z499⟩,(R u121 Z1265 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z710 7),(R Z4154 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1554,Z2389,Z3254⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3895,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z902 84),Z1788,Z2639⟩,⟨⟨(R u7 Z343 7),(R Z4013 u56 56),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1973 7) 37),Z2803⟩,⟨⟨Z538,Z4088,Z538,Z538⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2254,(R u121 Z3037 121)⟩,⟨(R u71 Z748 71),Z1579,Z2427,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3916,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z948 84),Z1851,Z2679⟩,⟨⟨(R u1 Z405 1),Z4032,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1174 71),Z2052,Z2847⟩,⟨⟨Z579,Z4107,Z579,Z579⟩,Z1384,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨(R u14 Z774 14),Z1598,Z2472,Z3427⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3936,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R u84 Z1020 84) u92 92),(R u37 (R Z1888 u5 5) 37),(R Z2722 u181 181)⟩,⟨⟨Z454,Z4050,Z454,Z454⟩,Z1224,(R u121 Z2106 121),Z2908⟩,⟨⟨Z637,Z4128,Z637,Z637⟩,(R u94 Z1481 94),Z2343,(R u94 Z3194 94)⟩,⟨(R Z810 u78 78),(R u94 Z1646 94),(R u121 Z2519 121),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,Z873,Z1735,Z2593⟩,⟨⟨(R u71 Z328 71),Z3999,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1088,(R u101 Z1933 101),Z2783⟩,⟨⟨Z514,Z4073,Z514,Z514⟩,(R u121 Z1274 121),Z2203,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z719 7),Z4160,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1558,Z2401,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3903,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z906 84),Z1814,Z2643⟩,⟨⟨(R u71 Z366 71),Z4018,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),Z2819⟩,⟨⟨Z546,Z4092,Z546,Z546⟩,(R Z1338 u92 92),(R (R Z2270 u106 106) u124 124),(R u121 Z3041 121)⟩,⟨Z758,Z1583,Z2435,Z3352⟩⟩,⟨⟨⟨Z159,Z3920,Z159,Z159⟩,Z961,Z1861,(R u84 Z2686 84)⟩,⟨⟨(R u65 Z424 65),Z4036,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1184,Z2056,Z2856⟩,⟨⟨Z587,Z4112,Z587,Z587⟩,(R Z1390 u92 92),(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨Z778,Z1603,(R Z2484 u128 128),Z3469⟩⟩,⟨⟨⟨Z285,Z3942,Z285,Z285⟩,Z1025,(R u101 Z1895 101),(R u101 Z2740 101)⟩,⟨⟨(R u42 (R u14 Z458 14) 42),Z4054,(R u42 (R u14 Z458 14) 42),(R u42 (R u14 Z458 14) 42)⟩,Z1228,(R u42 Z2126 42),(R u57 Z2923 57)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4140,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,(R u94 Z1530 94),(R u42 (R u14 Z2347 14) 42),(R Z3205 u128 128)⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3947,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1054,(R u101 (R Z1904 u69 69) 101),Z2758⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4060,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u57 Z1244 57),(R (R (R u42 Z2142 42) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R u14 Z665 14),Z4146,(R u14 Z665 14),(R u14 Z665 14)⟩,(R u94 Z1539 94),(R (R Z2377 u78 78) u106 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3822,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z885 u20 20),(R Z1759 u106 106),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z334,Z4004,Z334,Z334⟩,(R u94 Z1113 94),(R u101 Z1939 101),Z2792⟩,⟨⟨Z523,Z4079,Z523,Z523⟩,Z1282,Z2216,(R u121 Z2944 121)⟩,⟨(R u71 Z733 71),Z1564,Z2411,Z3317⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,Z932,Z1831,(R u60 Z2649 60)⟩,⟨⟨Z386,Z4023,Z386,Z386⟩,(R u71 Z1161 71),Z2029,Z2833⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4099,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨Z765,Z1589,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3384⟩⟩,⟨⟨⟨Z182,Z3927,Z182,Z182⟩,(R u84 Z1002 84),Z1869,(R u37 Z2703 37)⟩,⟨⟨(R u42 Z444 42),Z4042,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u84 Z1213 84),Z2064,Z2891⟩,⟨⟨(R Z597 u92 92),Z4119,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1468 u30 30) u157 157),(R u14 Z2333 14),Z3158⟩,⟨Z801,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z851 65),Z1724,Z2586⟩,⟨⟨(R u7 Z315 7),Z3952,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1073 u69 69),(R u37 Z1908 37),Z2771⟩,⟨⟨Z493,Z4065,Z493,Z493⟩,(R u57 Z1251 57),Z2183,(R u121 Z2932 121)⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z4151,(R (R (R u14 Z678 14) u30 30) u142 142),(R (R (R u14 Z678 14) u30 30) u142 142)⟩,(R u94 (R Z1550 u78 78) 94),Z2385,(R (R Z3237 u59 59) u191 191)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3854,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u84 Z894 84),Z1765,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z340 7),Z4010,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 Z1122 94),Z1958,Z2796⟩,⟨⟨Z531,Z4083,Z531,Z531⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2220,(R u121 Z2981 121)⟩,⟨(R u71 Z742 71),Z1569,Z2418,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3913,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z944 84),(R (R Z1843 u44 44) u164 164),Z2674⟩,⟨⟨(R u1 Z395 1),Z4028,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1169 71),Z2048,Z2839⟩,⟨⟨Z574,Z4103,Z574,Z574⟩,Z1378,(R Z2299 u173 173),(R u57 Z3118 57)⟩,⟨(R u14 Z771 14),Z1594,Z2466,Z3390⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3931 u56 56),(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1880 37),(R u37 Z2712 37)⟩,⟨⟨(R u14 Z451 14),(R Z4046 u56 56),(R u14 Z451 14),(R u14 Z451 14)⟩,(R u84 Z1220 84),(R u57 Z2076 57),Z2901⟩,⟨⟨(R u14 Z605 14),Z4123,(R u14 Z605 14),(R u14 Z605 14)⟩,(R (R Z1472 u30 30) u157 157),(R u42 Z2340 42),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z805 u78 78),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,Z864,(R u42 Z1729 42),Z2590⟩,⟨⟨(R u71 Z320 71),(R Z3956 u56 56),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1077,(R u37 Z1913 37),(R Z2777 u56 56)⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,(R u121 Z1268 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z713 7),Z4156,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1555,Z2392,Z3255⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3896,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z903 84),Z1791,Z2640⟩,⟨⟨(R u7 Z344 7),Z4015,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),Z2804⟩,⟨⟨Z540,Z4089,Z540,Z540⟩,(R u94 Z1319 94),Z2256,(R u121 Z3038 121)⟩,⟨(R u71 Z749 71),Z1580,Z2430,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3917,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z950 84),Z1852,(R u84 Z2680 84)⟩,⟨⟨(R Z410 u137 137),Z4033,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1175 71),Z2053,Z2850⟩,⟨⟨Z581,Z4108,Z581,Z581⟩,Z1385,(R u101 Z2311 101),(R u121 Z3136 121)⟩,⟨Z775,Z1600,Z2474,Z3443⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3937,(R u14 Z264 14),(R u14 Z264 14)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1889 101),(R u101 Z2729 101)⟩,⟨⟨(R u42 Z455 42),Z4051,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u84 Z1225 84),(R u121 Z2109 121),(R Z2909 u128 128)⟩,⟨⟨Z638,Z4129,Z638,Z638⟩,Z1499,(R u14 Z2344 14),(R u94 Z3202 94)⟩,⟨Z811,(R (R Z1657 u92 92) u128 128),(R u121 Z2523 121),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3767,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z881,Z1750,Z2594⟩,⟨⟨(R u71 Z330 71),Z4000,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1089,(R u101 Z1934 101),Z2784⟩,⟨⟨Z515,Z4074,Z515,Z515⟩,(R u121 Z1276 121),Z2207,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z720 7),Z4161,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1559,Z2404,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3904,(R u65 Z69 65),(R u65 Z69 65)⟩,Z908,Z1817,Z2644⟩,⟨⟨(R u71 Z367 71),Z4019,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),Z2821⟩,⟨⟨Z547,Z4093,Z547,Z547⟩,Z1341,(R (R Z2272 u106 106) u124 124),(R Z3050 u124 124)⟩,⟨(R u14 Z759 14),Z1584,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3353⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3923,(R Z162 u20 20),(R Z162 u20 20)⟩,Z969,Z1865,(R u84 Z2689 84)⟩,⟨⟨Z436,Z4037,Z436,Z436⟩,Z1196,Z2057,Z2858⟩,⟨⟨(R Z593 u92 92),Z4113,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1391 u92 92),Z2325,(R u121 Z3143 121)⟩,⟨Z783,Z1605,(R Z2485 u128 128),Z3488⟩⟩,⟨⟨⟨Z286,Z3943,Z286,Z286⟩,Z1027,(R u101 Z1896 101),(R u101 Z2742 101)⟩,⟨⟨(R u42 (R u14 Z459 14) 42),Z4055,(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,Z1232,(R u42 Z2135 42),(R u57 Z2924 57)⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4141,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,(R u94 Z1531 94),(R u42 (R u14 Z2348 14) 42),Z3211⟩,⟨(R u1 Z825 1),(R u37 (R u1 Z1677 1) 37),Z2537,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z845 65),(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z306 7),Z3948,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1060,Z1905,Z2760⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4061 u56 56),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,(R u57 Z1245 57),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z4147,(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R u14 Z673 14) u30 30) u142 142)⟩,(R u94 Z1541 94),(R (R Z2380 u78 78) u106 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z887 u20 20),(R Z1760 u106 106),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z335 7),Z4005,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u94 Z1117 94),(R u101 Z1940 101),Z2793⟩,⟨⟨Z525,Z4080,Z525,Z525⟩,Z1288,Z2217,(R u121 Z2945 121)⟩,⟨(R u71 Z736 71),Z1565,Z2412,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,Z1837,Z2650⟩,⟨⟨Z387,Z4024,Z387,Z387⟩,(R u71 Z1163 71),(R Z2034 u56 56),Z2834⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4100,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R u57 Z3112 57)⟩,⟨Z768,Z1590,Z2462,Z3385⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3928,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1003 84),Z1870,(R u37 Z2706 37)⟩,⟨⟨(R u14 Z446 14),Z4043,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u84 Z1215 84),(R u57 (R u42 Z2067 42) 57),Z2892⟩,⟨⟨(R Z598 u92 92),Z4120,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1469 u30 30) u157 157),(R u42 Z2335 42),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z802,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z853 65),(R u42 Z1726 42),Z2587⟩,⟨⟨(R u7 Z316 7),Z3953,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1074 u69 69),(R u37 Z1909 37),Z2772⟩,⟨⟨Z496,Z4066,Z496,Z496⟩,(R u57 Z1253 57),Z2185,(R u121 Z2933 121)⟩,⟨⟨Z705,Z4152,Z705,Z705⟩,(R u94 (R Z1551 u78 78) 94),Z2386,Z3252⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,Z899,Z1773,Z2630⟩,⟨⟨(R u7 Z341 7),Z4011,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1125,(R u37 (R u7 Z1962 7) 37),Z2797⟩,⟨⟨Z532,Z4084,Z532,Z532⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2221,(R (R Z2998 u106 106) u124 124)⟩,⟨(R u71 Z745 71),Z1571,Z2420,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z945 84),(R (R Z1844 u44 44) u164 164),Z2676⟩,⟨⟨(R u1 Z396 1),Z4029,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1171 71),Z2049,Z2841⟩,⟨⟨Z576,Z4104,Z576,Z576⟩,Z1379,(R u101 Z2304 101),(R u57 Z3123 57)⟩,⟨(R u14 Z772 14),Z1595,Z2468,Z3424⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3932 u56 56),(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1883 37),(R u37 Z2714 37)⟩,⟨⟨(R u14 Z452 14),Z4048,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u84 Z1221 84),(R u57 Z2080 57),(R Z2906 u128 128)⟩,⟨⟨(R u14 Z609 14),(R Z4124 u56 56),(R u14 Z609 14),(R u14 Z609 14)⟩,(R u94 Z1475 94),(R u42 Z2341 42),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z807 u78 78),(R u94 Z1634 94),Z2511,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,Z869,Z1731,Z2591⟩,⟨⟨(R u71 Z321 71),Z3958,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1080,(R Z1931 u166 166),Z2780⟩,⟨⟨Z509,Z4071,Z509,Z509⟩,(R u121 Z1270 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z714 7),Z4157,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1556,Z2394,Z3257⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3901,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z904 84),Z1799,Z2641⟩,⟨⟨(R u71 Z362 71),Z4016,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨Z541,Z4090,Z541,Z541⟩,(R u94 Z1331 94),Z2258,(R u121 Z3039 121)⟩,⟨(R u71 Z751 71),Z1581,Z2432,Z3328⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R u84 Z952 84),Z1855,(R u84 Z2683 84)⟩,⟨⟨(R u65 Z415 65),Z4034,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1177,Z2054,Z2853⟩,⟨⟨Z583,Z4109,Z583,Z583⟩,(R Z1388 u92 92),(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨Z776,Z1601,Z2479,Z3445⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3938,(R u14 Z267 14),(R u14 Z267 14)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1891 101),(R u101 Z2732 101)⟩,⟨⟨(R u42 Z456 42),Z4052,(R u42 Z456 42),(R u42 Z456 42)⟩,(R u84 Z1226 84),(R Z2112 u106 106),(R Z2910 u128 128)⟩,⟨⟨Z641,Z4130,Z641,Z641⟩,(R u94 Z1527 94),(R u14 Z2345 14),(R u94 Z3203 94)⟩,⟨(R u1 Z814 1),Z1659,(R u121 Z2525 121),Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,Z882,Z1751,Z2598⟩,⟨⟨(R u71 Z331 71),Z4001,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1092,(R u101 Z1936 101),Z2788⟩,⟨⟨Z519,(R Z4075 u56 56),Z519,Z519⟩,(R u121 Z1277 121),Z2209,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z722 7),(R Z4163 u56 56),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1560,Z2406,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3905,(R u65 Z70 65),(R u65 Z70 65)⟩,Z910,Z1818,Z2645⟩,⟨⟨(R u71 Z368 71),Z4020,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z2011,Z2824⟩,⟨⟨Z557,Z4094,Z557,Z557⟩,Z1355,(R (R Z2273 u106 106) u124 124),Z3105⟩,⟨(R u14 Z761 14),Z1585,(R (R Z2457 u44 44) u176 176),Z3359⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3924,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z997 84),Z1866,(R u84 Z2692 84)⟩,⟨⟨Z440,Z4038,Z440,Z440⟩,(R (R Z1205 u20 20) u56 56),Z2059,Z2886⟩,⟨⟨Z594,Z4116,Z594,Z594⟩,(R Z1392 u92 92),Z2329,(R u121 Z3144 121)⟩,⟨Z790,Z1606,(R Z2486 u128 128),Z3500⟩⟩,⟨⟨⟨Z289,Z3944,Z289,Z289⟩,Z1028,(R u101 Z1898 101),(R u101 Z2746 101)⟩,⟨⟨(R u42 Z460 42),Z4057,(R u42 Z460 42),(R u42 Z460 42)⟩,Z1235,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨(R u14 Z653 14),Z4142,(R u14 Z653 14),(R u14 Z653 14)⟩,(R u94 Z1533 94),(R u14 Z2349 14),Z3225⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1678 1) 37),Z2541,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3665,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z847 65),Z1712,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z311 7),Z3949,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1070 u69 69),(R u37 Z1906 37),Z2762⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4063,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u57 Z1248 57),Z2170,(R u121 Z2930 121)⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z4148,(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R u14 Z675 14) u30 30) u142 142)⟩,(R u94 Z1544 94),Z2382,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z891 84),(R Z1762 u106 106),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z337 7),Z4007,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u94 Z1119 94),(R u101 Z1941 101),Z2794⟩,⟨⟨Z526,Z4081,Z526,Z526⟩,Z1296,Z2218,(R u121 Z2977 121)⟩,⟨(R u71 Z739 71),Z1566,Z2414,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z938 u20 20),(R (R Z1839 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨(R u1 Z389 1),Z4026,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1165 71),(R Z2035 u56 56),Z2836⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4101,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),(R u57 Z3116 57)⟩,⟨(R u14 Z769 14),Z1591,Z2463,Z3386⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3929,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1006 84),(R u37 Z1873 37),(R u37 Z2708 37)⟩,⟨⟨(R u42 (R u14 Z447 14) 42),Z4044,(R u42 (R u14 Z447 14) 42),(R u42 (R u14 Z447 14) 42)⟩,Z1217,(R u57 (R u42 Z2070 42) 57),Z2895⟩,⟨⟨Z599,Z4121,Z599,Z599⟩,(R (R Z1470 u30 30) u157 157),(R u42 (R u14 Z2336 14) 42),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z803,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u57 Z2497 57),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z854 65),(R u42 Z1727 42),Z2588⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3954,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),(R u37 Z1910 37),Z2773⟩,⟨⟨Z497,Z4067,Z497,Z497⟩,(R u57 Z1254 57),Z2188,(R u121 Z2934 121)⟩,⟨⟨(R u7 Z707 7),Z4153,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1553,Z2388,Z3253⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z901 84),Z1787,Z2637⟩,⟨⟨(R u7 Z342 7),Z4012,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,(R u37 (R u7 Z1971 7) 37),Z2799⟩,⟨⟨Z535,Z4087,Z535,Z535⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2222,(R u121 Z3036 121)⟩,⟨(R u71 Z746 71),Z1574,Z2421,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z947 84),Z1845,(R u84 Z2677 84)⟩,⟨⟨(R u1 Z398 1),(R Z4030 u56 56),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1172 71),Z2051,Z2843⟩,⟨⟨Z577,Z4106,Z577,Z577⟩,Z1381,(R u101 Z2307 101),(R u57 Z3124 57)⟩,⟨(R u14 Z773 14),Z1597,Z2470,Z3425⟩⟩,⟨⟨⟨Z189,Z3935,Z189,Z189⟩,(R u84 Z1019 84),(R u37 Z1885 37),(R u37 Z2716 37)⟩,⟨⟨(R u42 (R u14 Z453 14) 42),Z4049,(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,Z1223,(R u121 Z2102 121),(R Z2907 u128 128)⟩,⟨⟨(R Z625 u5 5),(R Z4125 u56 56),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 Z1476 94),(R u42 (R u14 Z2342 14) 42),(R u94 Z3193 94)⟩,⟨(R Z808 u78 78),(R u94 Z1635 94),(R u121 Z2516 121),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,Z871,(R u42 Z1732 42),Z2592⟩,⟨⟨(R u71 Z327 71),Z3959,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1083,(R u101 Z1932 101),Z2781⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z716 7),(R Z4158 u56 56),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1557,Z2395,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z905 84),Z1813,Z2642⟩,⟨⟨(R u71 Z365 71),Z4017,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),Z2817⟩,⟨⟨Z545,Z4091,Z545,Z545⟩,(R u94 Z1332 94),Z2267,(R u121 Z3040 121)⟩,⟨Z754,Z1582,Z2434,Z3351⟩⟩,⟨⟨⟨Z156,Z3919,Z156,Z156⟩,Z958,Z1857,Z2685⟩,⟨⟨(R u65 Z422 65),Z4035,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1182,Z2055,Z2855⟩,⟨⟨Z585,(R Z4110 u56 56),Z585,Z585⟩,(R Z1389 u92 92),(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨Z777,Z1602,(R Z2482 u128 128),Z3446⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3941,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1023,(R u101 Z1892 101),(R u101 Z2734 101)⟩,⟨⟨(R u14 Z457 14),Z4053,(R u14 Z457 14),(R u14 Z457 14)⟩,(R u84 Z1227 84),(R u42 Z2122 42),(R Z2911 u128 128)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4131,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R u94 Z1528 94),(R u42 Z2346 42),(R u94 Z3204 94)⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1666 1) 37),(R u121 Z2529 121),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,Z883,Z1754,Z2607⟩,⟨⟨(R u71 Z332 71),Z4002,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 Z1104 94),(R u101 Z1937 101),Z2790⟩,⟨⟨Z520,Z4077,Z520,Z520⟩,(R u121 Z1279 121),Z2213,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z723 7),(R Z4164 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1562,Z2408,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3906,(R u65 Z71 65),(R u65 Z71 65)⟩,Z915,Z1819,Z2646⟩,⟨⟨(R u71 Z369 71),Z4021,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),Z2022,(R Z2829 u56 56)⟩,⟨⟨(R (R Z567 u28 28) u140 140),(R Z4095 u56 56),(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1358,(R (R Z2275 u106 106) u124 124),(R u57 Z3106 57)⟩,⟨(R u14 Z762 14),Z1586,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3372⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3925,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z999 84),Z1867,(R Z2694 u124 124)⟩,⟨⟨(R u14 Z441 14),Z4039,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u84 Z1209 84),Z2060,Z2888⟩,⟨⟨(R Z595 u92 92),Z4117,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1393,(R u42 Z2330 42),(R u121 Z3149 121)⟩,⟨Z791,Z1614,(R Z2487 u128 128),Z3501⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z3945,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1032,(R u101 Z1899 101),Z2748⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,(R u57 Z1239 57),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨(R u14 Z656 14),(R Z4143 u56 56),(R u14 Z656 14),(R u14 Z656 14)⟩,(R u94 Z1535 94),Z2358,Z3226⟩,⟨(R Z833 u145 145),(R u101 (R u65 Z1692 65) 101),Z2560,Z3645⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
