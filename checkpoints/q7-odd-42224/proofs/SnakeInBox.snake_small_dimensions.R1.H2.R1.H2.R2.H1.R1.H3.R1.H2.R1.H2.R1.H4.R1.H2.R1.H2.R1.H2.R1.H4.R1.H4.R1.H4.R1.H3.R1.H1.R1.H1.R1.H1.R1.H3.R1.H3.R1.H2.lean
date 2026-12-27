import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2483666 : Store4 := (node (node (node (node (node (lf 286739) (lf 1450159) (lf 1008928926708973726) (lf 9445881521099734106302)) (node (lf 12013707411) (lf 55530505183301) (lf 61029808365607) (lf 3424567)) (node (lf 1302683) (lf 53331750395921) (lf 13429734148749317144652) (lf 3457383)) (node (lf 1315106069256880132) (lf 136903762043093) (lf 2056371) (lf 1315106069256880132))) (node (node (lf 13221666949) (lf 466981) (lf 141302345490593) (lf 3227907)) (node (lf 14295441557) (lf 125907840311429) (lf 62129454243941) (lf 3408201)) (node (lf 120957017735308) (lf 1080987069898653840) (lf 69826438291503) (lf 3391859)) (node (lf 15503581351) (lf 136903761928345) (lf 17114800375) (lf 15503581351))) (node (node (lf 9731940485) (lf 1107986125593821334) (lf 15772459235) (lf 3211535)) (node (lf 118209782161559) (lf 40136939708425) (lf 16175145191) (lf 3391829)) (node (lf 12819112095) (lf 51132995625029) (lf 13577312605488510992464) (lf 3473789)) (node (lf 1400995) (lf 1810525) (lf 136905775456473) (lf 1400995))) (node (node (lf 5436219409) (lf 137450900242586) (lf 13134550210374361710628) (lf 3359011)) (node (lf 31337759285257) (lf 6241787981) (lf 7449960547) (lf 3375457)) (node (lf 10805780625) (lf 47834326425623) (lf 974947) (lf 1867876)) (node (lf 4228259887) (lf 1008927827197329612) (lf 2056427) (lf 4228259887)))) (node (node (node (lf 1335443) (lf 16174686353) (lf 1843297) (lf 9408965512754617893054)) (node (lf 7748434236364146507923) (lf 55531042021381) (lf 108203214782563847118798886) (lf 3277119)) (node (lf 10671579283) (lf 62128917192721) (lf 132507057823949) (lf 3211631)) (node (lf 1351813) (lf 136903762043081) (lf 1126035161941164210) (lf 1351813))) (node (node (lf 40133852209157) (lf 1387139474911428628) (lf 9445746397716005191888) (lf 3326211)) (node (lf 1237015) (lf 1026937276964839556) (lf 62129454243913) (lf 3162443)) (node (lf 2214846487) (lf 5704933395) (lf 140203907735787) (lf 3408249)) (node (lf 1035927981531652258) (lf 9150593986187843141784) (lf 17114783975) (lf 1035927981531652258))) (node (node (lf 1679501) (lf 8120639543) (lf 15772442787) (lf 3326223)) (node (lf 118209782210711) (lf 12101532526851584983048) (lf 136905372803301) (lf 3539285)) (node (lf 12819095703) (lf 1531270608053633044) (lf 13577312604388730732592) (lf 3383707)) (node (lf 11879669901) (lf 53332555767885) (lf 140754200477912) (lf 11879669901))) (node (node (lf 11879456905) (lf 1432179319744348190) (lf 130307766132933) (lf 3326247)) (node (lf 10330428900450345598984) (lf 14027432133) (lf 15906726059) (lf 3490145)) (node (lf 1008894837821472912) (lf 12618104419007622332438) (lf 1007699) (lf 2080894)) (node (lf 7449468967) (lf 69825498701911) (lf 893021) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 3691405347) (lf 1585320401457348640) (lf 141303956250849)) (node (lf 1677893637) (lf 117111747322053) (lf 131407143526599) (lf 3178821)) (node (lf 14832378011) (lf 132506252353741) (lf 1957999) (lf 3375473)) (node (lf 1368103) (lf 136904298930389) (lf 8121147479) (lf 1368103))) (node (node (lf 10268778629) (lf 34638307581975) (lf 9445746396616225063072) (lf 3514795)) (node (lf 47830836387863) (lf 179227241021511) (lf 66527500738633) (lf 3293515)) (node (lf 4228112411) (lf 12470404365078758055954) (lf 140203773485287) (lf 3506553)) (node (lf 127555161342116) (lf 14967087323) (lf 16577781943) (lf 127555161342116))) (node (node (lf 11678236816) (lf 16845889707) (lf 59930162520133) (lf 3408153)) (node (lf 1253401) (lf 8560262138234951729288) (lf 16712016101) (lf 3473751)) (node (lf 1318945) (lf 121510599237829) (lf 141303419314385) (lf 100065759117336)) (node (lf 15906152589) (lf 12839366271999406669900) (lf 1040507) (lf 15906152589))) (node (node (lf 14027202705) (lf 17114325175) (lf 8707908163813707907236) (lf 3260721)) (node (lf 119307280507017) (lf 15906480325) (lf 15772442795) (lf 3391845)) (node (lf 11208532131) (lf 9076798002144061571270) (lf 679987) (lf 131956831289446)) (node (lf 12819226795) (lf 69825364418591) (lf 69826438225983) (lf 12819226795)))) (node (node (node (lf 11074084997) (lf 12282388627) (lf 141302345490653) (lf 141303889133792)) (node (lf 10268876947) (lf 117111478853765) (lf 9076843046387410583718) (lf 3342661)) (node (lf 14832377997) (lf 123709085524113) (lf 62129856897071) (lf 3482023)) (node (lf 1324114368627269666) (lf 136903762026649) (lf 8523800631) (lf 1324114368627269666))) (node (node (lf 13490069641) (lf 93696104703966975552176150) (lf 6778806307) (lf 3211529)) (node (lf 100615582834835) (lf 15436677319) (lf 128108608659657) (lf 3227987)) (node (lf 6375858207) (lf 14698602707) (lf 1144046262788374702) (lf 3375485)) (node (lf 127555161325704) (lf 14967070875) (lf 1693419988264484920) (lf 127555161325704))) (node (node (lf 3288473609) (lf 104465551409306) (lf 57731139018789) (lf 3326235)) (node (lf 31338296188951) (lf 1925325) (lf 16175145161) (lf 3211615)) (node (lf 1297089471455674384) (lf 990909030104334484) (lf 9445818464107209818288) (lf 1638472)) (node (lf 129753781928076) (lf 123709890928845) (lf 8523833435) (lf 129753781928076))) (node (node (lf 5570224147) (lf 140200551833759) (lf 1892455) (lf 3506485)) (node (lf 972861642219094152) (lf 8707854109071898083468) (lf 7315742821) (lf 3539301)) (node (lf 8338730055520019054755) (lf 9076798002144061472918) (lf 2023635) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 140202833862871) (lf 141304358887615) (lf 16040583343))))) (node (node (node (node (lf 141839281831940) (lf 16174686383) (lf 1144037465621479582) (lf 9445881521099733975230)) (node (lf 10403111059) (lf 55531042054213) (lf 56631493189671) (lf 3473719)) (node (lf 1269907) (lf 62128917192777) (lf 132507057873125) (lf 3506535)) (node (lf 1351843) (lf 119311441764505) (lf 1859795) (lf 1351843))) (node (node (lf 13221798021) (lf 466965) (lf 141302345474265) (lf 3252619)) (node (lf 117108257235077) (lf 125908377182341) (lf 66527500755045) (lf 3424585)) (node (lf 120956615032972) (lf 1728595) (lf 13503521126143666995246) (lf 3506547)) (node (lf 15503646887) (lf 9150593986187843240136) (lf 16712130791) (lf 15503646887))) (node (node (lf 1187981) (lf 1107989974220062870) (lf 15369789603) (lf 3244303)) (node (lf 100615985488019) (lf 44535120437257) (lf 136904835915977) (lf 3424597)) (node (lf 10671579287) (lf 46734814781461) (lf 13577312605488510992432) (lf 3506557)) (node (lf 1925291) (lf 53332555817045) (lf 141303956185305) (lf 1925291))) (node (node (lf 9731940489) (lf 1564735) (lf 13134568224772871192612) (lf 3178789)) (node (lf 31338296188937) (lf 6241755205) (lf 109412288176133265261609002) (lf 3408225)) (node (lf 15100813465) (lf 52232641372183) (lf 974931) (lf 1884262)) (node (lf 7449485359) (lf 1826911) (lf 2056411) (lf 7449485359)))) (node (node (node (lf 10872832132) (lf 450611) (lf 53332690051105) (lf 141304358969585)) (node (lf 1220629) (lf 11953868503918762827780) (lf 108203214755541699262988326) (lf 3326271)) (node (lf 14698111123) (lf 12396716465226405969936) (lf 16175177957) (lf 3285391)) (node (lf 1876133) (lf 119311441666201) (lf 2023543) (lf 1876133))) (node (node (lf 40133852274697) (lf 1499191) (lf 8302034753247350751392) (lf 3350935)) (node (lf 30238247673875) (lf 1630279) (lf 66527500755017) (lf 3195211)) (node (lf 4228128799) (lf 6107619411) (lf 140203907735783) (lf 3424633)) (node (lf 11879637157) (lf 9150593986187708924056) (lf 17114783959) (lf 11879637157))) (node (node (lf 148437157003280) (lf 66524279136281) (lf 1053968771944571042) (lf 3473683)) (node (lf 819742003801809042) (lf 12101532530700077023240) (lf 132506789388489) (lf 3359063)) (node (lf 14966579351) (lf 1531274456545656852) (lf 141303419363537) (lf 3408255)) (node (lf 15906250923) (lf 6510321749) (lf 136905708339416) (lf 15906250923))) (node (node (lf 14026940553) (lf 1432213954964602910) (lf 130307497435301) (lf 3195179)) (node (lf 10330428900450345582600) (lf 14832771277) (lf 16040943843) (lf 3514795)) (node (lf 2617548835) (lf 12618104422856248573974) (lf 1007667) (lf 126458065109076)) (node (lf 7449600047) (lf 53332690001951) (lf 208915397443676) (lf 7449600047)))) (node (node (node (lf 4630683653) (lf 3691405331) (lf 1585320401457250336) (lf 141304291852528)) (node (lf 46730922074117) (lf 125907840344261) (lf 9076870068535266394310) (lf 3195205)) (node (lf 10403094669) (lf 123709085556881) (lf 62129856929895) (lf 3408241)) (node (lf 56628540137507) (lf 123709622493337) (lf 8121147447) (lf 56628540137507))) (node (node (lf 110511187370117) (lf 65425170161703) (lf 1859683) (lf 3547567)) (node (lf 47832447000599) (lf 179227241136199) (lf 66528037642313) (lf 3342667)) (node (lf 6375596059) (lf 14430150867) (lf 131407411994799) (lf 3539321)) (node (lf 1044931881714614408) (lf 14832853203) (lf 16577650871) (lf 1044931881714614408))) (node (node (lf 1187857) (lf 16845889691) (lf 55531981545509) (lf 3473689)) (node (lf 13745439023113) (lf 8560262142083443769480) (lf 15638241481) (lf 3490135)) (node (lf 53328528793625) (lf 990910679573217476) (lf 141303419117745) (lf 1245208)) (node (lf 96768433094796) (lf 123709890978005) (lf 1007723) (lf 96768433094796))) (node (node (lf 7674638256168252833928) (lf 17114325167) (lf 1044961022799544484) (lf 3309873)) (node (lf 720660063086346376) (lf 13758931085) (lf 9224444023324234498218) (lf 3424613)) (node (lf 15235063971) (lf 8191327264458147414166) (lf 13651140118577370775602) (lf 15235063971)) (node (lf 16040452267) (lf 12913153249393756520478) (lf 14093884496544902529118) (lf 16040452267)))) (node (node (node (lf 13221568645) (lf 1466531) (lf 141302345490649) (lf 3162371)) (node (lf 117108257235091) (lf 125907571875973) (lf 9076870068535266164902) (lf 3211591)) (node (lf 14832279693) (lf 132505178546321) (lf 69826572574767) (lf 3506545)) (node (lf 12282290339) (lf 136904298930377) (lf 7986798679) (lf 12282290339))) (node (node (lf 13490135177) (lf 855784546461073558) (lf 7181492323) (lf 3326217)) (node (lf 118207768879251) (lf 15436792007) (lf 15638257893) (lf 3277139)) (node (lf 86441664369572614550798358) (lf 14430134419) (lf 1144045712696983726) (lf 3391869)) (node (lf 163830319898658) (lf 14698569883) (lf 206716307161144) (lf 163830319898658))) (node (node (lf 5435957257) (lf 137451705614506) (lf 59930162274341) (lf 3522847)) (node (lf 31337759301641) (lf 15705260236) (lf 16712016073) (lf 3244383)) (node (lf 10805829785) (lf 990910679573102740) (lf 9445818464106941382832) (lf 1736788)) (node (lf 129754184581260) (lf 15101305045) (lf 17114816747) (lf 129754184581260))) (node (node (lf 82814444134824463330082835) (lf 1144019320927797406) (lf 61029942616135) (lf 3522869)) (node (lf 972865490711134344) (lf 1712209) (lf 7584194661) (lf 3359079)) (node (lf 1351717) (lf 9076798001593970114710) (lf 2023603) (lf 1351717)) (node (lf 8781505959783715651750) (lf 123710025162911) (lf 141304358756543) (lf 8781505959783715651750))))) (node (node (node (node (lf 1204357) (lf 1450129) (lf 1144037465621446814) (lf 9445881521099197104318)) (node (lf 14161207443) (lf 55530236715013) (lf 61029808136231) (lf 3506487)) (node (lf 14698111123) (lf 53331750363153) (lf 16175177963) (lf 3359083)) (node (lf 15369281699) (lf 136904298930391) (lf 1859763) (lf 15369281699))) (node (node (lf 7231862348606289805445) (lf 3825508373) (lf 141302345441441) (lf 3260675)) (node (lf 14295408773) (lf 954875284611965060) (lf 57731273498697) (lf 3457353)) (node (lf 120957017686156) (lf 5839167571) (lf 13503584176538450182190) (lf 3252619)) (node (lf 127005875298467) (lf 8265118743802991411352) (lf 16712130775) (lf 127005875298467))) (node (node (lf 13758505101) (lf 9076653868811560468630) (lf 15772475619) (lf 3260687)) (node (lf 118208171532435) (lf 12101532530700077023300) (lf 16712016103) (lf 3473749)) (node (lf 12819095707) (lf 1531274456545771588) (lf 13577312605488510795824) (lf 3539325)) (node (lf 15771984035) (lf 6510321755) (lf 1153058410315186392) (lf 15771984035))) (node (node (lf 10805715085) (lf 69823216672815) (lf 13134568226422339960868) (lf 3227943)) (node (lf 10330428900450345598996) (lf 7315497029) (lf 16040960235) (lf 3440993)) (node (lf 15100813457) (lf 12618104422856248672326) (lf 974899) (lf 1966192)) (node (lf 4228243499) (lf 53332690034775) (lf 1007725) (lf 4228243499)))) (node (node (node (lf 1089541) (lf 417827) (lf 53332555735073) (lf 141304358969569)) (node (lf 1677893651) (lf 11953940561512800755716) (lf 108203214782563847118569510) (lf 3350935)) (node (lf 10805797013) (lf 123709085556937) (lf 16175177933) (lf 3309935)) (node (lf 15369281669) (lf 136903762043033) (lf 8523817079) (lf 15369281669))) (node (node (lf 1188989885118226436) (lf 34638441930775) (lf 9445746397716005191840) (lf 3416479)) (node (lf 47830433718291) (lf 56630687899719) (lf 66528037642341) (lf 3244363)) (node (lf 6375612447) (lf 5839151123) (lf 132507192058031) (lf 3449251)) (node (lf 15637733513) (lf 1794139) (lf 17114783927) (lf 15637733513))) (node (node (lf 1302673) (lf 8120639513) (lf 1876069) (lf 3211543)) (node (lf 963857191877664914) (lf 12101532530700077006856) (lf 16175145189) (lf 3408215)) (node (lf 14966841503) (lf 119311307530437) (lf 141303419363505) (lf 3441023)) (node (lf 11476967565) (lf 6510321741) (lf 140754200363224) (lf 11476967565))) (node (node (lf 11879587985) (lf 12819292335) (lf 1062977070778040516) (lf 3178801)) (node (lf 119307280507029) (lf 15906513101) (lf 16846282987) (lf 3539297)) (node (lf 6644097059) (lf 119311441748119) (lf 811091) (lf 126459138850916)) (node (lf 12819243183) (lf 69825498701855) (lf 2089087) (lf 12819243183)))) (node (node (node (lf 4630814725) (lf 1499315) (lf 1585320401323032608) (lf 141304291852512)) (node (lf 5704458261) (lf 112713432342661) (lf 9076870068535266394278) (lf 3227973)) (node (lf 14832328853) (lf 132505178579089) (lf 69826572574827) (lf 3441009)) (node (lf 56628540203047) (lf 136903762026697) (lf 8523800679) (lf 56628540203047))) (node (node (lf 13490004101) (lf 93696104730989123407855654) (lf 6913040483) (lf 3383707)) (node (lf 10256632915856673923090) (lf 127008023060679) (lf 132506789404901) (lf 3490125)) (node (lf 4228112407) (lf 14698586323) (lf 140203773452463) (lf 3187075)) (node (lf 127554490237064) (lf 16846135515) (lf 2039929) (lf 127554490237064))) (node (node (lf 3288473613) (lf 12013887643) (lf 59930430971973) (lf 3490073)) (node (lf 31337759301653) (lf 181426532859980) (lf 136905372803273) (lf 3539287)) (node (lf 53328528744465) (lf 990910679573217428) (lf 9445818464107210014896) (lf 116558433779736)) (node (lf 129754184630436) (lf 15101305051) (lf 1007707) (lf 129754184630436))) (node (node (lf 1204243) (lf 17114325151) (lf 1062975421309026468) (lf 3375413)) (node (lf 7969714099905612644488) (lf 15906611405) (lf 1941613) (lf 3457381)) (node (lf 11476983971) (lf 9076798002144061571222) (lf 2056439) (lf 11476983971)) (node (lf 12819226791) (lf 123710025195735) (lf 14093884496544902529086) (lf 12819226791)))) (node (node (node (lf 13221601413) (lf 1466515) (lf 141302345490641) (lf 3187075)) (node (lf 14295408787) (lf 125908377247941) (lf 9076870067985174806694) (lf 3227975)) (node (lf 87971266199692) (lf 132506252353681) (lf 69826438324327) (lf 3539313)) (node (lf 15503515811) (lf 123709622395033) (lf 7986798647) (lf 15503515811))) (node (node (lf 900803498022609028) (lf 1107989974220161190) (lf 6913024035) (lf 3293453)) (node (lf 100615985504407) (lf 1646665) (lf 136905372803303) (lf 3342675)) (node (lf 10805829787) (lf 14698569875) (lf 1974385) (lf 3416479)) (node (lf 163834346455083) (lf 16846119067) (lf 1693419988264484920) (lf 163834346455083))) (node (node (lf 3288604689) (lf 137451705614490) (lf 13134568226422340206660) (lf 3178785)) (node (lf 18143619751945) (lf 1679437) (lf 9150666052579048063176) (lf 3277151)) (node (lf 15100813471) (lf 1761367) (lf 9445818463007429755056) (lf 1753174)) (node (lf 1433647) (lf 15101305037) (lf 17114816731) (lf 1433647))) (node (node (lf 10134659219) (lf 1613893) (lf 61029942616103) (lf 3359031)) (node (lf 972865490711117960) (lf 53331750395977) (lf 7584194637) (lf 3408231)) (node (lf 6778298403) (lf 123709622509781) (lf 2056419) (lf 6778298403)) (node (lf 1450033) (lf 140202699612375) (lf 140203773386943) (lf 1450033))))) (node (node (node (node (lf 1335429) (lf 1974449) (lf 1144036915530088606) (lf 9445881518900173848766)) (node (lf 12013756563) (lf 55531042086981) (lf 108203214782563847118798918) (lf 3522871)) (node (lf 1794203) (lf 62127843385361) (lf 15906726117) (lf 3309933)) (node (lf 15369281699) (lf 123709622509721) (lf 1728691) (lf 15369281699))) (node (node (lf 1122313) (lf 303125) (lf 141302345375905) (lf 3285391)) (node (lf 954846693886673028) (lf 1026932878649892996) (lf 66528037642343) (lf 3490121)) (node (lf 1302559) (lf 6107603027) (lf 132507192090855) (lf 3375481)) (node (lf 127005875364007) (lf 9150562459341049888920) (lf 16712130743) (lf 127005875364007))) (node (node (lf 1155205) (lf 3825655833) (lf 15504007331) (lf 3293455)) (node (lf 118209782145171) (lf 12101424440460528091144) (lf 15638257865) (lf 3490133)) (node (lf 14966579355) (lf 1531274456545771540) (lf 13577312605488242360368) (lf 3359103)) (node (lf 11879669925) (lf 6241869909) (lf 140754200477928) (lf 11879669925))) (node (node (lf 10805715081) (lf 69823216672799) (lf 130307497681093) (lf 3309863)) (node (lf 10330428896601853558792) (lf 100344827939109294114897932) (lf 15906726115) (lf 3473761)) (node (lf 123705863905425) (lf 12618104422856248672278) (lf 1007715) (lf 2031736)) (node (lf 4228243495) (lf 69825498701915) (lf 1007709) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 417811) (lf 1585320401457348688) (lf 141304358904033)) (node (lf 46730922074131) (lf 11953940565911115702276) (lf 131407277777095) (lf 3547567)) (node (lf 10805797005) (lf 132505178579145) (lf 15906676941) (lf 3342703)) (node (lf 15369281669) (lf 123709622493385) (lf 8121147495) (lf 15369281669))) (node (node (lf 9731907717) (lf 34638307680279) (lf 9445746397716005126304) (lf 3449251)) (node (lf 30238650343447) (lf 179226167279687) (lf 62129454227529) (lf 3260747)) (node (lf 2080595991) (lf 6107586579) (lf 140203907735727) (lf 3473785)) (node (lf 96768164659336) (lf 6376104027) (lf 16577781975) (lf 96768164659336))) (node (node (lf 1433745) (lf 12819194011) (lf 57731139264549) (lf 3375385)) (node (lf 963870386419851410) (lf 8560262142083443769540) (lf 136904835899593) (lf 3424599)) (node (lf 8191210140627843104918) (lf 121510330785989) (lf 141303419347153) (lf 3506559)) (node (lf 15906201741) (lf 6241820749) (lf 2056315) (lf 15906201741))) (node (node (lf 14027071633) (lf 12819292319) (lf 1062977070778040484) (lf 3211569)) (node (lf 119307817394327) (lf 14832738501) (lf 16040943787) (lf 3375461)) (node (lf 87650737709102135901454371) (lf 119311441649815) (lf 811059) (lf 131956697071716)) (node (lf 16040468655) (lf 69825364451415) (lf 69827243663423) (lf 16040468655)))) (node (node (node (lf 10000343173) (lf 12282388643) (lf 123710025212113) (lf 141304291786976)) (node (lf 5704425477) (lf 125908377215173) (lf 8781695141208057757862) (lf 3260741)) (node (lf 14832328845) (lf 132506252353737) (lf 69826572574823) (lf 3457393)) (node (lf 1324087980348203042) (lf 119311307448473) (lf 8523800663) (lf 1324087980348203042))) (node (node (lf 10268844169) (lf 93696104730989123407855638) (lf 7181475939) (lf 3178761)) (node (lf 87421443301523) (lf 14362935495) (lf 136904835916005) (lf 3342673)) (node (lf 6375596055) (lf 14295916691) (lf 1080995317913796782) (lf 3219847)) (node (lf 127555161342088) (lf 14832853147) (lf 206716307161192) (lf 127555161342088))) (node (node (lf 2214731785) (lf 16845725851) (lf 59930430971941) (lf 3522841)) (node (lf 18143619768329) (lf 1794253) (lf 16712081641) (lf 3277149)) (node (lf 1297054836638023696) (lf 972894631594852500) (lf 8892402629997261095088) (lf 1490998)) (node (lf 129754184630412) (lf 14832853205) (lf 8523833451) (lf 129754184630412))) (node (node (lf 1543675923) (lf 140200551833775) (lf 1062977070777794724) (lf 3391797)) (node (lf 972865490711134356) (lf 14832738445) (lf 7584194667) (lf 3506533)) (node (lf 15235113123) (lf 9076770979996205891734) (lf 2023651) (lf 15235113123)) (node (lf 16040452263) (lf 140202833862875) (lf 14093884496544902398014) (lf 16040452263)))) (node (node (node (lf 11074183301) (lf 417829) (lf 123710025113761) (lf 3195139)) (node (lf 10268876933) (lf 117111747289221) (lf 1908841) (lf 3375433)) (node (lf 120957017735316) (lf 1008921229187940496) (lf 61030076833839) (lf 3359091)) (node (lf 12282355879) (lf 136904298930329) (lf 7986667575) (lf 12282355879))) (node (node (lf 147335631970308) (lf 1107989974220161174) (lf 15504023779) (lf 3162383)) (node (lf 118208171548823) (lf 44535120453701) (lf 132506789404873) (lf 3375445)) (node (lf 10805829783) (lf 1744981) (lf 62129856946257) (lf 3441021)) (node (lf 1433771) (lf 9224371956933029675162) (lf 206716307046456) (lf 1433771))) (node (node (lf 5436088337) (lf 137451705548954) (lf 13134568226422340206628) (lf 3277089)) (node (lf 31338296188949) (lf 5436448837) (lf 7449976939) (lf 3318163)) (node (lf 123705863954585) (lf 52232641470487) (lf 1007735) (lf 1835104)) (node (lf 3288719399) (lf 14832804045) (lf 2089211) (lf 3288719399))) (node (node (lf 10403094675) (lf 46734412161093) (lf 61029808365639) (lf 3408183)) (node (lf 155037179559963) (lf 62128917192781) (lf 7315693645) (lf 3424615)) (node (lf 6778298373) (lf 119311441764553) (lf 2056403) (lf 6778298373)) (node (lf 167129056133136) (lf 140202699579551) (lf 9445881521099734106334) (lf 167129056133136))))))
set_option maxRecDepth 524288 in
private def p2483666 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cb438a49218796152418182df0d5122c61e586c10de21cec48185eb044e22c23f7c7ef0689247e365869e8d9f1044317c62f0d9d247608f811d07660bdc1f0491b86ee0de419c8402923319e41a347d98fb2012a359c6b305a913562e585c909aa185a3d7c095079603ac3d78676922f082c11c4915872a172a489c39511e1244618282ca9007090411f81f5100518b6316873a921f0c0c2df87fd8ffa1caa486c0eb0452009c0bd81ae9217027c484c0990015241e19282830692202c22e49058742136c01d82d092070f2c1a3490189aa0e6c2e648ff856a226c249844505b523f62b4834691f702bc055862291f3082c11448d38506234a33bc6770d8223de1148571068d23d61c285c891e70e24478c4db0b9523be2f085e305b523b6059859f046d23ae268847291d30ab424548e783361f5a1b1c363059519b60ff866d00951bd637a845c902b17ac37ac8150de9236637288d88c6718cc32b46418c82012a472c435090d238e1ac827d0591238626185c491bf01240ec46358cfa18d446ec7270b75236e0d1823c91b30c0c20a48d7818e0902356c6ad05a923563d786c091a710d422e48d181820dda467c4db0742172a466c38d0b95232e26d85c491930a0c3fd48c785060d2a462c18b08dd230e13e834a9183133c2e248bf8afa134c23748bd812a0d2245dc4ab0b7922e6060823e90830e7442046d7833608f2357c6d70c4f0b5431386ae916f01240ed48b58b7e039439886558dd61952459c29b08e522c62b3845e915f227c0c681b508de11cc178801b054922b621f85af056a12e424c48878b46130c44348ab897606c2365c7490d951a2617a84e905b51916322870b0d1122a60c681b4914f01b402848a5831e061c00548a3853a0d4a450c43f052e12e4239489f831a0a8c239489d8b1a16ea44dc3f506720dc2276c4ed0b11080e10180509133140c220846c912f028c1ab4895888e067424c489380660a6416848918b1a16e2354c6c10e7617ac2b485d50ba60d1c1a282d5012e0a3435487350d21187630e86a905a9223e06082b506ed223621a845e91171cdc30f48898576131c15b4887856a207c2c1849889c3137c270845c910b051c1dc840291070c941b348818592016c162487f839a06fc092887d82c2056c028487b8aca15ac2fb487982c61d7a43bc5750b9507be0fb81ef036d21d639f88738e5a1b0a07ac39d01e921c64328051020209bc12e4865837e219242ec1bf10b921be14b846c90db145c2a0486b856a0dea434c1bf00a1219e35582d490cb09b412d486384de0142424c82f02b620b40288201037e212240cc24910312186139827500a1217e3b084ad0ec92126081810f1091215e080811310ae014242ec10100a1216e0c181ae90b3070413048499092002a07ac16301e9205e10a810104de205a42bc20103a521562c982490b75214e1f485f690a304f4416c25d04c20504416484f827a21361008050909709c411f48498306074a423c19f04da08ea422c4db1061210e2c1835490830c342184171836e05c40dc483f879610523eec7dd0df520f626d88389077067c02848398b4e172a41bc203036d20d6103818b037120ce131825c90630e842e6482f843a086c005482d83e20142415c185036920a62c985b90f062032413c43f08e5209610381b89047068c0da4821877e0b6a40fc2b50b5e0dda40ec5a30b4a0aea40dc57708dd206640686770c5b18b439485ba902f08fc2ba825c902b1c643a04813852e11ca408c19b042e0902407c7b30451203610582490451202e37a87190d89090e2bd82429013066c10b823a900f1bc431687290b6d20160f68803828201423c2c7850de1200639e86f08fff0cd41aa42a985a60b4417482a88ffb1054317c62f0dc91fae2c184430fd60d5a3fdc32506911fe62d583748fef12b42dc47f5840e1d923d2c7a50de11fce0c584d303651fc61cb809b01f119ae39b866a8fdf1e2c39447ed894e16e23f5c09b00151fa619b80888de71cb437947e78c5e1b0c1a547e589a2171a3f1c5f30fc31f3437047df8b4a0e042e447dd8e921c423edc04b05aa1f6632087370d551f5e11e8241029203323eac583069a11ca374c6eb0dd11f4e1cc85ca8fa31cec39e86e28f9f0ccc1bb46ff8e5a1bfa343c6330d0d1f363a487468f971cb439547c9887e12ec24a47c789121f163ca87268f87050c04180ca8f830ccc1ba47bf8e9a1a0639686808f7b1d343ddc72d0d9d1ee619a85888f6f040c13047b587ba0f5416d47b38c6619ea3d8c33306e11ebe39e86508cf318c433c47ad81360cdc1aa47ab8e3e15ca31bc04b005a18fc39a86368c93010c0ed462b809618ac32447a984ea1e9e02180508f4b18b439485b88f4702dc044417582ea06a2363c4c90d8d1e8613e83488d8f142c23746318c621b1a3cfc73d0e751e761cc85c88f371e4c3934799867a16223cbc6ef0f2b1d2437d47938e9219f23c8c4d70b8d188e001804b0c3e1cdc32046218006188c310478f8e321bd23c6c0a9046d1e2e39e86c08f13000c16a86210e4a1ab2314c0030c5618a23c3c73b0f0b1cf439447838e521e0639e86768eff081c2aa466d8c7e1cd4336477d849e075a3bdc16502ba01423bcc4c1034606da3bbc0b306d11dd60ca851909111dce14b83528ee31dc43b684a70edd1dc625684a30ee1) (ReplayFast.packedGroup 6 0xd1231fc63f009511c620782bf06c90ece05f83c10eae1d643af8593049216ec393872b0e521d24396873d0df61cfc36083b30ea60254463881912060d2c3b0817b064615a42b68325064e09f413f85eb0eba13d423b8471093e164c3fa84bb121e13dc3b1815302aa0b543ba87d888e3255c0ed81d50086045c02381bf038220bc0058051018a02221d9c75f0782164c12485bb0e561cb438a86e50e4e1d2433e820b12a21d942598303121e114420781510ec20ecc0fe84710a8d197602581570c7f18fc39a865c88e31444100820500a2257413a82630ed208d41f4851703221d743b185af0f910ece19f8593049216ec395872d0e7e255c3d183b302f6063c4528103123a047423882f7076a0f823d1c3c109ea0bd42f583e10ba20edc4a78769023a09cc3d443b3916e076c0ea83e10086045c02381bf03820ecc417800b0f4601424a8c53d0fea25424b2c11d03b6040c45249518ebe0cfc12483c10b2616ec395872d0e7e255c394873d0d821c9c3a487470b6a257c4a88569068a09f4141876112c7142c4b0c18b08ed25461e085eb09ea2544434c11902c2056c43481d692a325844a8894f006e0f8417588b092c3098c4b0827504e60144021877d8efa04724b0c7690c2a17d4288855492bf127c26684510ec10de6269847686e70dcc2bc8378801b1b04028810104be09740e381cb03921614417811d001a008404584750cee0d1c1a58569064e17ac22d82e50ede0a3427b861d8c3a1a424aec10104be07040e4895b921604724acc26b0c8b1914025458192ae16ea12fc25f0b0209624abc7290e7a1b04395872d0e7e0f04045811b0cee0d1c0bd856912ab076c4a9c4f50bd525464a7895105ea0f824a8c94f07c20bdc08e885d03ad253e1db892b023a011c417492b876a0edc12e49218a1a1562458c04300e51d46124824d0ea11fce0c481b88fdf009c169478d856a0dc2238c20b0492164c39387330e921a3c33e867b101a022c417825d0112098c3c64455864a1fbc2dd40f58bc220bc12d40bf8eae09242c983c1017e115407a84d9098e134c3b287630ec2114427d85b90ebe1cac394872d0e7a1cfc37885eb111a173c11387f281eb1d5c05f8455078203d4238875f0fe60f741ea88278bc20b6a238c249105205ec2c985b90e521cf4360845106961d8413e847681eb1d5c2c98249078202fc2dc84710e521cf436087270e9219f422a833f011603d43af84510ec2062c23b88bf04fa0bbc14d834507c220bc19183b704c209740df81c104f6002c0a4808881eb02543a9803b07ba0f5416d81c30bc2209c07a44718b2609242dc87270e9219f422a85df08e21fcc04a875307ba0f5401d82db01ea070c413c82f008e06240ec47f3849220a40bd83dd07aa0b6c0e181d90d53011c08b882f04c103d6105808b07aa03d416d80a9038608dc131825a88e3164c12483c10b721ca439e86c108aa1d7c2288761031611dc238827d0ea602541a544518b2609242dc87290e7a1b04395872d0e7e1c9c3a4871f04161144414834b068e116c2f2c5690bd511c619f83c1031611dc13e82ef068a0f8419183b7076211c2228c2270de21b041a188b1068a17942288572868715b41a1846088e3177c0c5847704fa0a6c1a2882f064a09843ae81c1071616ac00580bb06e9115610582490b260af41e085b509ea0bd422a876109a6062c28585070eca0b6c2dc83b10e4e1cac39487490e5a1cf433e873f0e2a1b042f585690ba21da41ea875f0c320d1c3548345012a0b7c49087530a8207f401d8511036618140c8892a88ab13d41e085b90e561ca4396873d0e7e1b0437885eb0ace15a422f8227068d02fe3ab8593093e09241e085bb0e561ccc394872d0d1e1cf439f867b0d8202fc3a98095101a0d1c1a5817b08b215a413e87610bd60c6e27a8476817f1d5c2c982490b761ca439e86c1041600ec22a8769017e1d8c25384a30eca1d8428587f2817f00ec24f83c1067e02fc3ae8325068a09f418d8471095a1d84299c18b104d11c617a85a90bbe1d943fa852b0a0a0b6c1d886090bfe09cc13a854f00a205840218606863716a42ef849f08e21d8425687650fea14ac2ab831705d60c6c1f083b110c21822238c18b087e11c222ac03b0eae164c2dd87290e7a1b04395872d0e7e1c9c3a4871f093e0f0419f85d10bd613d43f980bf0eba0c941a2857304fa11542198761031611c205fc0bf0a651fce3b184a709461fd43b0818b0fe607540bac1bf02e923fe1928346913708fc11e80bd1075156e2ad855d05ea139416d4533871616bc15a894f07c20ecc1d883708633129c2db40bf873a16bc15a889b129e0b4c47f82db082e0c6429980bf06f1253e17782eb059d253613b827900a1252e06080fa817f02fc02849498d961c9a303c03700e5181630385750c091cee26685030d87110423742258e7e1cb4361873b0e7a1ca42df85b7044a158c1a34947864a0da24a2c01b035d250e18185489283068429a8494915300d44544313808624f4005802f031201cc0e98313127f070c16d493d830624ee0e081d2927307040bc493782f6060c0c4880d0016022c49ac103023d24ce19583e506c924c62e885f6925f16442db492d80860584092461b8e6a186c00146958e4a1a52495c263046924a61248756924f164425685b6924b02cc07349238e56)) (q (ReplayFast.packedGroup 6 0x74c083810309d2029c16d801705da01ca0e4c1d5116e058e0ed81c10386011c00582db105e040c2f1825c82af02fc0b182630ea609242c9815702a216ec04a820b0492164c39387330e921a3c33e86570cf608d40c8890c82af1d4c1318095041609242c980bf0b761c9c39587330e521d24396868f0e7a19f43a3873f0cf61b044768235046e2034057817b06c6012402188610ed217442fa893107c607241e58156839317ac1a384f5064607541278251038620820abc1e902d60f1c1e783f30db61b6439287370cca1aac16a851d033100363ab8157001902de3a487aa801b02dc07a800d00da056c42640f58092072402386fa801b02dc4ae82030eca092405f85b5024a04840458735020e177c2f082570ed2184c16d84070ebe0f2c00680f505e20762203c24910821d64259882902f607641768431085e0e1c20342038412080a05bc0b710f205840ad83cb10aa014439581bf0e5a097c39f810f0206075c0e984f5114a17ac3b085cf0ba2114412d8769093e128c2c2857b12821d8a39ac099013e1c7e005882f0ce3070412d40b78492164c05f85bb0e661a3c33d8671126e1a2402480b70d12073e02381cf0df720bc12f825b020e209a344c12110ba074a338c043125a022c04c809f101a002c0bd893a816f076c02180b681eb164c0bd88190116047c092887f020e012402380f505b5120e2f0825a816f076c0ea88b7008e06fc0e081c3105e014400582db0202026405b833d0111055e0ab8481817e058e0f68163073b081402841638282051409080490392011c41788ef04c1055e3ab81570b6a0e740b1816110c218521cec75702ae092405f8481073a183c4308765008624b41b1808b013205ec4528829095a1d821cec2630eae16d430987690ba2082c1248593017e16ec39387490cfa1c7c3a38235046e24c42fa80a90739120605f85b50c2a218442a878309050e761f1839d0901154616a85230d561cdc384439d873a0c5c21544818a220644240838706e610ac15c85510b5e0dd42c18494890314440c8875d056e0c942b9843309021d8c26084968cbf1f343934483808624b41b1808b02f620321b1c121049e074a0abc68904c60d8c10582490b2602fc42a87270e661d24347867d0cf608d411b80a902ae05ec0c18189126e2064005882f02c2022c08180890afe21220abc19110aa1cc437586a70e561cb438a86e50e4e1d2437d80d10492164c0d781b1004e00ec24f895f0eb211443b287610606243c455840f059604b43b184830eea12142a3805d03fe055c338870b0cbd1a261e58363817e21e43af8263041609242c985bb0e4e1ccc39887490d1e1bac33e87470cf61a9c11a8237126e06440d781b1004e00dc01d849f0eb20d8c49888610ed10d8e1f1842d085e0e1c17d83630eb90d0e01880fa86270f8c1b841118b66032411f40bf822202fc3da8677062607b41028863017d0c4e08880bf068609343a987b507aa058c10a85e10386071c3db8312868704443da80bf068619de10a85e10386096a1a1c111017e0d0c3b287b507821cd427a85070ec212b42c0860784e21da22c0c5d11122156e3c385ea86871ed42828734844b13ec25682250bd50c6604a82f78cee1cf439485bb0aca158c48c822885d7163c18c4111867e02fc088824d0ea6071c1028606838f08543a84111867e02fc17587690b1a174410a855b0ebe0f042dd87270e561d2439687470e7e17ac27a84fb09fa13dc3b085810d1224ac1f082ef05ee0034088825904ba071c2be8474801b17442c685bb0e561cb439f85eb09f61d8427a87150e521cf429e83430eb20804102818b117e00321a1c1fd09660c0c1a1854708ee145c354c4bb0ec51a262e8826304da09bc49885f500a20fb41f3851b00a61f6a2c0c55b0ebe0f0419f80bf05d61da42e8858d0b761cac396873f0bd613ec3b084f50dca1c9c3a487470e521cf410a85810d1224ac1f082f7116e25940bd88688d1313d42e8826304da09bc2fa80510a7e010c41f815112c90bae10a85df04e2096c12e8871125607043448111022a045c08183e100160bbc17586a9038e01a401246a98d52076a2adc33f017e08542ad824d0ea61fd4303875190e215d444d826d10c5181e0218161127a181c17583e1076e256a2adc0bf0ea21da42c685d10b6a18543b283c10b761c9c39587490e5a1d1c39f85eb09ea22c43ac87f5042a16342e8833f0b021df449583e105b20bac17b855b0ab2075c25f81f30a7522c63fa83c10ea21da42e8858d0b761cac396873f0bd613d439387490e8e1ca439e80bf042a16d430a8765067e16043be892b07c20bdc45b817b068621a633b8869012a1d4a3bec26304da09bc2fa80510a22010c2ac806f0ef91d463b2833f0ea202fa3ecc50b08ed1d4610a85df04e221c412d825d1256082402181c10d12044408183e103b6002c17586a9803222c21d9c4b10b7902fe05f875107660f043ab87530b2602542dd872b0e521cb439e87b50e7e1b0433b81c30bc20d1c0bd86a90ad2254c0ec47a9896616da3d1c3f107de1f6a39ac7b50386178435481d6817f0ecc05f83c10eae1d642c982490b761cac394872d0e7a1ed40b1873f0de2070c2f086a90686076427a85050a0e17ac3b287610ace12cc141845c86871bc4360817b0cee022c08e8103114a1d8425882830686) (ReplayFast.packedGroup 6 0x11c41a24373818223441b985870bf608fa3e8c5eb0fa2103a4aac62f06c9254625085950a2e23921b1c4a106c5253e26885ca8ab715842b3855b0b6d250613e845c9277081c0d8489391260daa49bc37706e2052c03e80ca91ab1cac2b384868d031a14340867b0e9a235248dc37306ee246c2c3814d022124b615d8389057124ae26285ca92430c0c209491d86de1262486c5d7121924661928364921f0ccc1a9490d8bb21f6a483c56d090d24060518357003603e247ac5d90be523be14c88968e170c2438548e18f2a121a46ac3670ad21cb2461c2ab06d512f62d184bc9183168c45fc4c50b8d1f763ee84868dff121c38186ff0cf61d341b2856910a91c5e2d2871691631e2c36648ab88ba226e4058344912719ec38146e78c9a1b9a448c43f093122362c38354911716941c087b0861f0c3c17c488782fe08a2338c21b0ce121fe10e810304b921c614184350b360ab448387fb0d7e1b143ca864d090e14fc162486b855e1a4c35648698cae1a0a433c35310cb0d5442ec021054d1a2610b8219001508461088213028118e614586890c71082610483151241215e14b84730b060d5a367c6cf04b121562cb83e90be5214e1a583c304fe1f6a427c34911aa039a375c7490dd611ca3f1c7e3081d212619283cb0bd61cfc4398847812a0d1a420c0c70676207a3f3c3cb0fce17aa41ac64d0d8920a61848155107d20861e583030bd60b3433e873e8fcf1f9c39f47078ada122a357c6ad08721882280c5b1088e069424a42d58a020b5438343d18d5e0f421e7c3cf103313f42f5480589ea17a446184748f7f16bc43547b78886002a3dac04700491eae1f185f68f0f1644441478384ce0994320463f85c20b7c1a543f387e60c9c1d78346825b04ac09685f682b318fc0ac477d8b4a23d23bac5170b2a17ca1e1c32707860d1a201c40306ed1d4640086a08807032420183708e9310fc25b846e8e8f124c24c81f70a711cf62f987bd06c91cde18282fd0e411cd615582c48e5b165c429472b8b2a145c2fa42b18c4a1a4c1584725886a122a391c38911811c861f383ed0fb51c663df85f48e2f0e242e246538c9a194a385c2ff0fb51c162d188e0897b12f42e347018d0a19ec1b446fb896e10fc378c47308de1bae17882a48dbf16a429884928db7050c04180ce8db3010c0e946d38afe0d52241c1c109060b6a360c21d12560f7c08182db0bc2097235ec5e3077d1aee1b983750b5e0ae235cc4410b111ad6106820f0c4106b60d6823c8d630bd417883588d57085413885df04b51a9e1f383e90d66189c3218629087202da352c21b04c11a8e2bf83568d3b161c1ac468d841608da331c20b0469125e24b85770935042e085800a8303186c31086630d5a13fc0c042598b3e0962345c68d0d1519a634686688cb31a3432c463b8d1a18ea16ac6df05a9012e36f804a8c7b1b7c31e40038e16000a34bc70b0d2d0cc639283308ccb1c9433246938e4a1a72347c73710cd050639b81408d131cdc349413b8d1e04ea33ec72d0d45192e39e864a85cf1bac173467b8dd61b4a330c6eb0d4d196e38c87168caf1c64380464d8e321a92271c74909c505be3a4816e8ae71c8c2b9464b8e4215ca271c70509c50cc635c83308c8f1af419846438d760cc2173c6b505cd0b5635882d482df19840b7413b8cb604ea03dc64b00f5012e323804a8c4b190c02540038c4a000a322c21510e118b6259890e8c3f16743ba45e58712221a2e7c39711251206251888c88a30854432442f842a211a203c4cd1069073e13881ce86f3184448043638a2e0bde21a848885db16bc15a849284b30c94059836684af000c445864c84a30bfc2a041cf8b5a177c30441cd8c8a09a20e5c57708e9072621f846e838f06840fd41418c3e000a07ac02f035d01ce1e581cc80db0f2c17b400d81ea01cc006806d042a21c44268575027e200a086c06d100903d608680bf00e603d40908101021f0814426410d890201ce0a081c70ea601cc1268095001a085433b810d07961d7c0b2877b10e206fc2f185df04b20b6c3b4810f020616340e981d7114a16ec0bd84f50a1a1d8439987290eca1a3c39e81ca821b00340e38753028219dc10a8073049a0c640bd81c909ea073c0e981c1044a1da42ef825d020e040c08682db00160bc4012806710e108962e8858d039b18b42f5414180e605040e38753049a0034138826d0ed201443bd85d10b1a01943af85bb07961cac18c872d02f61cfc4aa4073838e003405f833f044a01ca053c0c7047d01ce10a867700e6029c02481cd05b6041c12c40738392073c0394225838e003405f833f04da09bc028804306c6029e0928121003e040c05341c7801a02fc0e38043125a24f448541cb8cf61bc4256845f0ade08a20abc9610ec100363ab800d0ea602fc19f815704a203d412b815101ea025412485930b761cac39987290e5a1a3c39e86e50cf61b04406817b040e1d940e581d9037e1dec3af83cb120610541a58569060609f4112875906f21d820e5c06d0396213c12f4257824a048408081070206029c00f802104ae07640df81c300a20b6c03882f884af072c102885684a31d4c04a82490b2602fc19f85bb0e561ccc394872d0d1e1cf439f867b0d8220340bd81c909ea073c0e98073037e1dec3af83cb0bca240a0e7c049039d01ce34481250242))) (q (q (ReplayFast.packedGroup 6 0x110416d840502161fa2202c083018610141df450391621d6c14e83370432169c281846705b6178c2c4435189ae169c308875f11621d6c2e583510fb11aae3a980d50ed220d4308875f01be1d74458875b09ae1aac3a984d701be033415b80d50ed220d43ac86110ebe1d74458875b000a238c3b183e90b2e169c3b08157118f0f0406c88c691c7169c0d187850369231e1f48597055a129421a836b0da2195c2458191127503662e885a7015203643f08263042a08fa0abc75d12ba06440d18763055a129421a848b0e06198433d836506d60c8c06d88e281bf169c26b898f0eb603543b484d70b4e037c13186d7042a08fc4df8263047a04440cf89c300a1037e0668759106a18443af87530ba2135c1e580df0e961e2c3cf85eb09ea02541a588c704fa055a06fc5d10b4e135c06689c10a22201406f833b018e0ae41bd83e30bee1cde2ca876281bf135c4e08511100a1d4c2e885a7131e20d406687630b2a148428e85f701be085c0cd80e10406060c0d840df8c22135c005853d0fea1cdc0c480df0372006c3ec49c18ba220d44e085f4938f0cec063837a938316542d384d70ec6068c402854d042a06c40c48183048226fe063800a900b169c40285ca9363040c09148e98c5e0daa455c4a5086a23a241ac96b09d9038612081490479037e3ac87610ebe1d8c3ad82830796129406f84150dc61b943c5867d118e038416640df8506038c06f8834835b17442f940d581aa25e43b240d58b4206b43f287610b4206b42e485c7093e1d4c06680d5070a0e0427d87590eb61d7c1e588210506159c2b488aa81ab13b42d081ad0b9203541c884fb0b8e127c46080cd0eb21d8c3af875d086a166c15683030fba25ee28885df04e2180206ac0cd0eb21d4c0d6875b0eba13ec2d085c7093e23043b188d30b3621c415686ef01aa25ea2b9c3690cf615ca41ac835118d1f763ee8540835b06b43a946ab913e0a8c4e084410b870f7c0e7c3d705b506b630685ed019a073c26884c509da1d7c3ac87610ec626dc4d8875b0b8602942d085df04e20854355825d035a041c3228189008624fc14f80248b8718343af80cd0eb2073c2688761098a1d8c2f689b713621d6c27685c30b4226fc10c8337138a01f442549c586ae0d5417782a6937f13b42d0800b04e21b5a4d8c4fb0942208446985691361073e27685a1019a1d640e789be89d706c400c81b686db125c24c80850a6a12420e7c5a10b9618343af860b07021d6c0e78763034620142fc85350476229c48e41cf8b42172c2f683cb136e0c0c04a89c50dc6103c1f1860b08f2177c1388215039e08f411f819f06da14dc2758588938b0f2c3c5879f118e0d2c321876104fa13d44b048e7842e239a4e1c205005e1fca36bc2170dad270644f80a50b060d62066c4ed0b4e136c2e580cd0ed20e2427685a7137f09c42ef8215134708fc479c08304b9033627687531346169c489875b0b4e22c44794083810603324d1c4ed0b4e1d7c26d89a284471e2c11149bd806a26ee0c681b893730f2c1f485d10e7e1b943a685eb081e14fc42a48b18b2e0fa419289b901be0364458890293730f2c20886e10dc61b2c3c5888301aa23fa4dbc7690c161d924dac6110ec922c6458888291e723cc3ae49b3856a0b424d8c6f70c62088a4d6c4fb135926be1f685f6935b10d4250845e935705c40d449a98782054420849a78b2e0fa436587cd110608b439649a58dc21ce420785eb05f613d42ae42238446240a1b1c59506c5268e1cd85ca89db13b43ab492b886a128424444ed848e1d4a0a1c03b037103360a180cc834b085c0d2824080d306c403481b4892323040d184c50922229c3c2854d036d021610c823d03f217e41208085114e13b429c48d78432235a453c585088a08f42fc8538900b068c262849b092a0dbc2c282408f0b068c262849b093216142238241047a002c0a481f9005e0142121c5a3125508ee121823a8e7b15a42f946ff855a165c1f486ff0ace15b439e413d827a229a0fac5bb0e521e7c3c583cb100a190a0bcc1f103ea05e2321c8fd0bd515962b2856f0f0a16f22ebc6ad0c86175c05b46af886e1aba348c0c10b660e0c3e7461b8c361a4414547858f0a117a4d0c0fd027e03e24cfc1e303be12224cec28306911fe612085870ff1266e0be86209333149c2228494932f081c45b48c5887e142c462499580b2016c2a4499380220a3a4c8c05b00ae104a3d2c7a50901263e1c085ca931b0ccc1c08354931716942e34989855a0daa4c3c14b019521a62ce80b3055a261c1b485710ada08e4434848a930f167436a86d10d0e195c11c856f091526161e58410930708e44c0c57106d11f862fb87e1082125fe3a5880108b9023e047809302811c662cc84990926064428887190cc525f62d288f292f71b2c4a3475188ba1d4416249798b42182c3c849778f160d1248fc91f06d525564aa840e92eb0fac1f287da92e70f041aa49718b4e1f924b7c45d0ace17aa4b6c4c90b8d25ae2d38790837706ec271496986560fbc2cb8517055a1cf24b3c51b0a2a1f6a4b2c325012a240a4aec00512ba257c34e87d692bf005c00f81b492bb006c01181b492b70c0c254886c8937131424d4835906a0b32410c4fb050612bc3f380e11041255e27d830311a620fc37486f6816b01dc05a48d189520ab416544718dd2) (ReplayFast.packedGroup 6 0xf2c40a886a8e8f16cc3d846d9849a2272352c4a30f49084e10980ab0471130e00c8915056d10ae070835100a10e7626182ec85eb04d407241d18d4a07040e8842b127a04340c1839d03b2040417a442b83820744215825e8d4b001c42c81c103a20b6c21586a48a0702541e585eb0e8a1cfc3d9887311ed0bd617a812089070c943bb42578f2a1f344a8877505560c4a05ac2570169074600388590092074424140cb833a032a129c1c1000e2164129848304be0124215c101073b043c49e417983ae074c27a817b08bd05ce1ed842a82271f342e040638382086c031839102e6160c2bf825b04c207440a28183127a08140bc805080c70704003885904a6120c12f80490202018c101893c80c7094c338857d00c6044c2ef85e1056e1d740c384c50e8d094e0e88253021a07b42818145073917062e8872c82270ccc1c081128a070704003885902421a941ef82da822f141c08b44498eae09ee10588ec83a3070400388590436012402182db10c2112435285e1028a191413d817903f2074427942538382001c42c821b030624f436c804905b611243528179028a01420c3c75f0eca1d64281876880c7086c0e085790aea169c2d0811304b609841cc83950b8205140c3800702e224f4031803c822f143c16d41138382001c42c821b02e625a416d848308921a942f081450b12169c2d08187127a045c0898354830f07b413d41738382001c42c821b12ee05cc0c3844302f2094c14e82db0a0e1a940ec81450f4d094e221818706a611d41ef850705b505ce4bb81c1000e21644e2817306a60f7c08a86a505b505ce0e0821b000e0a9c17882ef05e6237c0eb8173021a07b40908253028a16242d385a104f525de0e0800710b2120c1ef835305e2060c46f4969852225761ef835292af0e341d082b68c1b1da4306875e90b3041c2f1882f10b115962b282288a7f14fc28d8415081e055439049418bb20f9c2f9853f081d24ee1318930838b0714352493987960d2a483c04703b5239e2fb81eb0be5238e3c5879f0c85235e3c588f68d4b178435248d3837e074a463c5e30297041c12e40cb8436111c0c18938800b0ccc3d889370296271400280ca918b041c09145278386141429384f2915f041c35e48a98dfe1712182c02b060911562c88454911f16cc4474805898a2012453c4a912ad1ef62cd87bc810b16c404246ab8b361aaa03ec58300f9224e25a88c4912317644b44871895221c2241c21b090506ae0d588ae911f0e2c447486d8a1a265a07ac20501e921ae25288d290bb134c4de449b8b46126a428c04d10a120d62d988d6904316cc4e347238b4a1c8a36fc4450dbd1fa6054815101ed1ef61568325086a129414184610dde1bdc36586610c620da416483490152009c04580f88ca725dc35040cf8732033a182c30502aa0b2c32980e8819f00142d285a70af2028c01889011342033a3d0c1c304c11e1614b83568edb0c0c25482c48ed725041a94725850a05fc23046ff8b421da2375c4a9055a1aae3658795120e0da2061c0c30c2309343b3446b834616c406f4221812a267207ac18901e907be1f483e710d506ae26988a881bf12ec44840c3818604240d580df0ec212a4181822082af10cc2b687a108e5037e204853d0bda185c4b840c383de11ac0d582bd0212102429e85ed02ae1dac06f876d09a2030a0f7c46b0212169c29e84c50346230440285cb010a184424c878503de229a308c5a706de153610a824088d706ac15e81090a7a03442a682b708d515360d5875d0a0703543b1422189f621b43898221100226b2235c5a7098a068c46084058932125c2c280850fad030e061840383461d8a061c0c30ec50ec6034803d0369030e00c85a7087e20144b888af010a22940614351842a067c136823c858f1ba4490407d86a60d54010807d001506ae06880cd0eb1055e2d3801906660e0426884c50572222c20182d70762263442e83528213034427640df8ba2208206ac4a90a2e1bfa061c43f0dd5002600484ec803316944c740098ea620d430880d50b4e037c3af875d0ed222c43ad80090032030c06cc0a50015030e458809d0eb500662d380df00121d4c06a8769106a03343ac86110ebe1d74458875b07d2165c15b84d7018600643b182ad021206440d580d90016086419b815706d602a408187e882af0ab4458875b0ba20fa42cb86cd0da21b2c3dd879f0c9a195c370874d10aa1444085876102ae0d641e0840f05f6254c2ab415784fa11ac2ab82fb0826038c163410b894a1c9206cc109032203343a9875901be1d7441a82b701aa1da4308875f11621d6c2d380c300321d8c15683e90b2e135c0c6876102ae129421a83c1091603644494109819a1d6406f875d106a0adc06a87690c221d7c2d380c300321d8c15685d1042a0fa42cb8241047a02a4131836b0f7a1cb200cc5a709ae068c24b84990a9a14b43bc8491003200f4031806702060472061c5a701be002406682b7106a135c08480c30ec5002600488e68213068c24b854d0361030e3a986ab001603543b48835019a1d64308875f01be1d74458875b07d2165c26b810b0ec2129437f8511118e0cdc10c8359054e0bc417485570406030c08487e882171d4c06a8769106a18443af80df0eba22c43ad86ab00160cdc26b835106b20a74085850308dd042e19b82190afa)) (q (ReplayFast.packedGroup 6 0x16cc060838b10220ae41bd88210b0e03bc005423b8ece03843b1823b0152030405c80bd01e21d741d1875b072e216c3ac43a38eba1d9c19f878707461b2c39385b705d6127c25187650ec2080c308885d001510be365879506ca15a42b685f7139a122a11dc23b102e1d6a11dc76701c21d8c19f842f074600ec41587270f9a24c413188090476067c3d5482b8b6e0bac24f84a30eca1d8430887ab033e20da3d5c82b001602643d5482b8062027c3d5442f81c20e2c15c85b3042a10bc45c826f00a2204441580ef1211205e050882b085e218c40b485b89560ab42db894906d5205e4158817033520ee15682c8905700dc0b080f28f5721f407940ef813e03ba120c9490b75066e41d823a82e70c8c2b487ab06f503be06085b3048203bc0b9819b01e600c40054461886a0a0c44d84608eff239c208840f025a1dee02f865c880b215423f80b6834b1d741f481a30b621b2c3e6877b0ad226341b340e18ebe1da420281a50eba0fa40d185b1042a153411e80e1085602a405c80f104c60dcc3b2877f072e131c3ad80690f0e229436587610e4e249a0d2c1a3018220d42e381a50016027c01880f3021a06240d747f98eb20adc25880df0ec11dfe3ae875f0eb212cc2db81130e4d1dee1f481a30b621cb42f982630a2208f42c284c28bf70fa448c41a58b620692202c4050ecd162e43988d8880b068c2d88957098a1012238c3250e961d3c3c5867b08e103be07782168a03027c00541a78b62069c1368244842f058440141738676031c0448885104101f603e817300fa164c3ab821713a2162c0d1850107f217ec06083870ff1085e03e8593042e1d5a13cc1030111085e0d1850113a2162c2fd80c10b8e20d412082790b0e085c0d5888f0ef61d7c00587610eb21d6c01889b306e61d92280c50100f91dee06083831202002a0d5c585034606ac344436f83460dbc34482408ef30a8c44b46df806203f21f0c2ef07c11916151818f08e9171e0d1823a892313043bf436d8a1a141416d407d8ece0db44e0836d00fa162c2628753119a26f21b6c36d0ecd0dce101877886db171c1b6858b0bf60e34248837286db0db44e54611833620aa1b6c58b0bf623040d184c50c16090c4ab836c8bf701f43a94373871a0dcc2e445c78b8e1d9a1b7c031034608ec120836f12be043407941ab897606aa1a1c031068603e4086801f035d171e03e87530ed216542cb87630eba0e34121455f8182246c248c839098a136c15c44058932125c2c28241047a02e40fc849080fb1014308807c89871274444849480fb101403e876702e7163c3b1407d880a01f43ab85930ecd01f603e84050986162c3b485df0ece14040b98535801a1d6a0b9c3f906fa1ec419986df03461aec06380c90a6a182413b894d0ef6081407a8173001601ac42d453587b614d424780510ef608140b9801700d6002c0c181b28a0316443ae407d8ebe27442ef807d0eb6025443585930eae158c2af806d0796240c0bd88730e7e19142f582050bf50dbe0d184eb0d1101f64e884050b1621ac2c785910b261d8c3ae87570666068c36f87590b8e1d844bd84c10a56140424b8495133a22fc1b7807c92f71d7c25885bf0e5e196c2c987570b161d9430c84fb060625ec2a045c7887e171a420c02705911b7e0d1833306fe210415a84c706e2126436f83fd088e002c14a82da93af12ec21f889f0d1216224e9c2e3058922fe1388215048921ae202876690970fac490413f823e048c09f806502d11f96185840e8f230a7416d477d8dd2103a150c3df05411dde10a884a8b8f177c10a8588880b10142e387770efa1d7a3bbc8bf1395171e45f84050b8e272c3ef858b0abe1e443f287650ec21d6c3bb87628b8f162c20285c709b61d62405c86b1016088245fc58b117e101626184051382183426189b7080a13144e989d7137a1d6c3b0897d13661d624ebc405098a274c2af87490eb602543f3827d0a652756204861693a700644de488b826a03a2202c4c30ac6157c4e889b70c1a10143ad80950796240c2ef8873042a09c40e8887f04ba1cfc00581010bd619140c4810f0bf713d4324440592f203442af858b1226101415c875913960c0c1c083331116253c3e783e30bf61d8406386d709f6002c3e883c1123927462618768880b090c26281a30809273e05489cd8322098c11d4087810e0efa4e5c75d0b361d8a002c333000a0dda4e4c65b0a891d2627a818b0e91261e4c38370938f10fc285886e9367158c2af83cb08710a5601a8295136527063ab859d0ec526f63ab859f0eb90a86052829f06b5006e0c782a108ed005e0c481b30036005c1ad44c38b1a130c3b3491d86a600841aa44c38b32130c3ab47378f1e1172261c737137a162c26185970eb9130e0d18835100a131410a835109222472202c5c70702130c20249bf80d601c40db49bd8b2a090c3b1499d87ae0f7c16d8527888a178429342c782a20b1a48ec91d0481265e33c8228931f10441708412931b02a42a64977898a168c3e9468187d21a024b4c4a9055a02cc355493d855a1db245cc5b3042a22e248ac24b11d9241e181854691bf023404886288f2f1e5c435477789f61dda43ac03d035d0b3602b82cc90c30ab41b24439850613ec1a288750bd505be21c816e90b302a41b54815817209023d2c189120d0d861b0848a8eef) (q (ReplayFast.packedGroup 6 0x214c0cd875901ce02a43df431b8ea60934061876500121d9a169c3c3068e23fc2b4875d0bee17d42d283ed0a361454169870b0eb210540aa885282e317d40b885f685a70d1c47f83230ad21d742fb872b07120f8c3c68762859b264407442a98d6a0cc405b429b8322009c0d942538b160d2a116c0b307c1088e36487b311f1066e0078095068e0d2c2b483270bea146c4b3827f0c6d061e143834a82e30fb44b341698f02235a08cc85102d1042e2ec83e70bed03b6267847708de0a6c3db40cf84fa05ec18d40998afe178c2f08342803300643b4407181461faa031c4c51129006600c875e8067145c3ca87cd11a900660198757013203b43b3839912ee006415d8063108a00ec26d891300e2241443b82d30b9e15dc2bc82910a96154c2a78171036e002c0ba809b09e6073c1aa406380c60264019875701da1d9c00c875d07d225dc3b183990eb2061c15684d70fa621dc2bd857902161704131822d06d61b2c37080a1019e1b6c12e410b87d21d3c33d86e906d602a405080cf86aa26a407b4063813200cc3ab80ed0ece00644bb82bb0732028403188450076136c489807101fa268416985790216080c2a7835502ea04640eb4063813200cc3ab80a101da1d9c00c875d12ee0e642e8818709ae1f4c2bc80cf06aa0f040cd826300c5066e1f487e10fd20f82076c5d101a2092405080ed04460fa42dd87270e621f3437485c10efe098c1e083cd078a1b4c1ad819b0532094c0d2c87f0015066e12485bb0e4e1f342e0826704c617441f488e710aa1cc437486610e5220043ca86cb06ba1d6415b819b0ec6032c0d2422381da09243ae85d10b761ca43cf842e81db092405085d101a20e0c1cb85bb0eba1d6415b87270e521cc41f486cb0f2a1f3440086610dd21dfc2e081ad11ce0f041e683c504c6099c0cd81d101da0d640d2c7630a2209f411187610962069418087db059a104a111c2a3097610fc00584930aea21fa076c337069a002c01880ec834b12c4270419b89560ab41b5836504621c1a0adc6290c8d006600c815b0fbd01c61cc803b09b62414169829100e104f6432890e81331d6c09e80330eae088c10583cb0ba2034404c819b108a00ec26d8617080e0694154881d09a9066e3ae832507d21d6415b847110aa1dfc2888656813304f4318813d00661d5c11185a5129e1d840cd809904870744005419b8062027c0c4819b034a05443b28243114e1d8a111c20b07961744068838d0742255c3ae875907d20c941118471035a239c1338511031e195e37086cb016e17ec219847f0ec613142d18492827b00cc3ab87670796174406882490b7601cc393873109ea1f3437481d10efe0fa43ae8099001604f402381890ec2076c27d87f48c6325f43ac40718642013c03889ab137d184625188e4851305ac0cc4097812e0a2430886790695184604b88868bdf062c40d455f8402234a031c0630d82002a2a8c6b90a030874005442f866602841aa835707820f7c1eb85eb127e140427a842e8a030264129800a885f011c01181d88543094c2c3857f066a0cdc005825b054224fa180c70b0a46154438783010c550f86340868c876f08743cc4349843a040c3d082da827b174403984f5017e04f40e8850085530aa401182d084f3016c20a4099813209e21a1c79106b10b2600e82a6831f10443bd840e827b074413c800b031e011c0ec81db024a048c0df813c84f3087405d80b484470fa41e584710b81085e36285670e6d066e0238125023a00941db83e081c3192c2f78488816b0cec13c4077938a008c1ab40338ed2038411580330b4e253c12187630ec2066c3ad80b5004e00ec15c8759042e01dc3ae419b8486169c3e9891309ae10ba05ac5a711e2090c0cd875d0eb6169c4a787610ec610bc3ac87bd02f6069203bc2ad094a034419282830f7a0b240be817f0d3e1a84365878b128e0d941a4813700ee02d20d2c4d71049066e2d3855e82b7135c30b410b89ae1b42019c75f01c21d9c01985b103460d0c3ae81a50e4e24bc3fc803b033500ce3b185d101c2034401982bb0eba0fa40ad823b015202e405e87590076042c3ad87870cae1dc43b285b70cbe1dd2085c3e90ba20c941e5888302161b3411185ba806716cc01943738fe2028c005419b8b6218c430880bd0b8e0dcc42f415b87d208ec3ac803b105603ec393816102b61f3449d819a847712ac156823a8c631844408850101f1171e25d88a510450d0e0d185b1018220d42e388110686002a019c033013218c232bc03b09b2080c2e786568f5700ec3c3c29709a60b42368c203036d195e0b8800a847708ec2db4631818200cc40885008c2302e404c80f884771c9c3658859047510be15c8187042e1d721d1c6310e9d085e2d380c11235042e39387310f9a1ba43bf40f1826a0d9a019c5b30182246c07880f9057200cc34440f18b66030407c80f700ce200a070c0e10ed103be0b5848a81db06243da40e18ebe03bc2d380e101da204448540e181de0e641d0838d01c2085c05480b9017a03c43b1875d0eb2061c3ad83e9055a135c101888302e206dc0dc86d1001606440c6865702161d8210bc0ef07320e842d3838d01c220443b1875d0eb21d6c1f482ad0bf61eec3a682170062002c10c893b047d085e0798215042d03be077875e84771f3421740ef81c208ec1f183e90eba) (ReplayFast.packedGroup 6 0x1d9426b81ad023211f428e83c5079a0c143ed40098eca135c2e6837910620e543a980090eb61d7c03e801b12ca1afc04986cb07c6220c12c80a903361d5a116c17b0fea06e208cc0730eca174410389a481b3082c03e8283012a0c9446480b3109e1afc364802b0f2618cc13d823901ca05b40f381588127168403986bf0f26177c301826304e2112200dc01b0ed101ce3b289b5136e182c00d89b50eca182c18d81d100e60364005804708c2024c16d829f07be143417c869d06b2049418a857f0231024e4da87650c160c6c0e88073001614143fa87a4811f0f2c2cc85d107d20c9411680b30d9e0964133826502aa1b5436686410d0e1e2c4818093011d12ee37a85ea896b174c27c85ea880f144c20340d983a201cc06c448989a225821c6c38d0b4a253a040c07d095a09342dc401f803e060c1b7407f80fe02041794073813a01ca02dc4cd00b504de09b81ca8033059c00c44718b220ab4255848a88db04ac44543278b1e0c9c11f42e385c611720d1c4c5034602242c2849880e70874039446187ae2312215c5070d85029e10c80a6879313640c582970fb101a6034884d03610eae3c8842a868f05fc4cd402f8b7a1e6c48a4025805e062401243278f8a16f20c3c3c9030d0bd62cf83aa84230c9c1a3416d82560bd2047c08f042205b432542418b22090448c41bd811214da0b6c56102da08e20b7c1bd02dd116e013892485e717843d0406d85e601b2229c8e10e4d10ee11a8237032a064c47d41638942058a217c62f124110ae284846c880f10ec24343e183161b1a1d5c0b30f261b2c1d5401b80fa006a1d7c07d04590d8e0c8836287430e841aa43ad814a04921d5c98111d90e8e20986e705950e8648e836f813a002a1a5c32b06cd00161c085a500090d261d7832b06c901c614b84d3102601c442b433d8046002a194c39f063701f400c4319813a0362039c07307be0f5c06243138b62068c122417789e205dc2254133825204b42b58236825f1f343c98133025e21ec11b430b894a1182161c5b105850b9610a842a85a7093418c41738ac605ca019c59500650b262d889d6858712ec1b742a58b361baa14ac5970bf50a362638294850f163c3524279872e23ba11fc59b1155088e25d853283cb12d44e341cb80fa1a320e4c07d0cc5018e2d18062834f08540d3419b8b5a1dda0c0c2f3059105c6064805082d312ec0e441638e5610d44bf4149822e11ba09fc4e7089503164138348816b1cac32f82ea811316c446d4073820604fc4d88089009215fc19e834880db0074152405b8a16157200dc0190ea61d7c3ad8095063601b40bd821f016a098c062876500e6006c3b0817d02fe1fd4436805b09ea058c0ea405b879617443f385eb11c6114c14387390e7e194437180b710e6016c1858327065205540a086290c821acc0f581e509c5006e0e884c90a1611bc2be85850882097443f81070016006c16d40738eca05ec3af831b0ea61d6c1e585d1012a1d9c16180730e4e1ca427a87cd0f1625941e1890306961d74191827d08b60b943b082d508ee072c26f84b5099606b41d582b90625031600c87530ebe1d6c18d806d016a098c0bd85d1012a14f430b80c502921d8427d88490fce1d74141875909b61c5a0a4c75b0ebe1d4c2688971029213d43a4846f103615f42c185850b8a097443f892d110a1f0c076837b0749052626883cb0ba221243f388e30eba09f438987230a661d644ad8762818b05ec1e585d10ece0b0c03987270e521cc439784f509ee13f427d87cd0f161ba432d853f0ec225041a5882906161ab413e80150fb61a5423b81e1051a127c48340b5843e05ec0e88095016a1d940b487f510da03143b0817d02fe052427a84f903aa076c49f8047075a002c03a818082930f2c2e888490fce17ac471875d08a60a1c14187390e7e1944371874b0b4a1d6405b887300b617d42fb838906460c9c194815502a60f8c1b8862902820ad435986410a3e1d8a062c86d09ae0744285846f03aa076c32480c50b0616140df893f008e01440a4814d049e22bc005811b011105a61e585d10ece0b0c03987270e521f343c585f507860d2c26f845b05ca0b5205ac17b0796174404a819b058602d427a84fb0ec213443a484770ec609f439583a3069502d61e585d10bd6238c39f86e30e9621cc169406d80321d7c18d8753079607442e8809500da140c0b4876709ea19fc371874b02e21d943fa84d7016a098c18580c50ec213e427f82790446077413281eb0eae215410a85a70eba08fc08880c7069b01444e1800a84f302541e581690dc6055413c87ae84471f6c0e682230785031626b818b08de21b42be85850882052c16d40b589ae13d42e885f50bee1cb428884df07c61d742ab82fb082a055405a876109fe1c8429081e90ec6198c4028756816b135c0e8818b08de21b40ea81db0c92160c2c2844105b606fc0238051115e002c062811b016905c600c8753012a1d7c18d83cb02d21d2c371806d0ece1744281853d09ee13f427d88291282185c0b887610d1e25c43c18756868718ac39086b70fc90c2e1f6812b13090c060f38488858716ec3b3405b86961054075805b0c7e0b0c185802d0c761ada0cdc0950e521e2c1e187310dd21ccc31987270f9a0d1c47f83230ad21d742fb85f50e560f8c1f6851b0a2a1d8c180841502aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c394836109460384118848506d506362e8811304ca099c1f48593064a023c1e586810d961f344d3822f052a10140c6468187961b840c7418d8b76090439882b10dd2189a04dc18d0135189e31384108cf3064411888c3092d198e21f846e88ff259c32e898e86cb127c29184df08be1aa4260876e845f15c4117836681c3038411c43618f9a1b2c1f4856d08fe0d92070c36101c111fe2b3847f10a9044e124859302262372313c05f081d0566072815901cd15ae31386dc8a070f2c04a85030ad6265c47e465780fa245a2b1c4d31025112622480c10032200a229c4c1080614da019c5170f2a1aac01989cf091902e616180b90ac50e2e255838b055a114a326c3e305f610a2324c16d12b1191e0b2805080a7098c029824684770fa411d42038406156231fc65f0be518ee26c85548c7300e40d943bd89ba0ef22d8c5d10b621caa311c33507a61dca223c4e30666111a2cec61d051500b631c802c865b0ab418186610cf623441b4836b00520cb41f586228abb1444249415980ae0562188c31108610ef6201855c87770eec1de8588827b0ccc09e459986220f6421444bb897210fc4374447856a12ea037c42d00de10a221dc3850b910eae223819d0c69091e2ce843a8477165411d408f9162023a007c247001d04ce095813285af0b5c1d5412f8b3204ba252c59b10c10e2e2cd88ba864f129419340bb871602ea13dc24704f5185626689628813102430a43a988120ea230cc4090c310c7e204831e86431024190440188121002216c42d0ebd10a6214875e886310c43af416782ce1d7a0aec15d0ebd057e0af875e87eb0fd43af43d587aa1d7a1e9c3d30ebd0df61be875e884b10943af4387870e1d7a18ec31d0ebd107e20f875e884f109c3af4317862e1d7a20bc4170ebd0fee1fd875e884310843af441d883a1d7a1fbc3f70ebd0fe61fc875e883310643af431186221d7a1ecc3d90ebd0f761ee875e861b0c343af460f8c1e1d7a1edc3db0ebd05960b2875e8837106c3af442388461d7a1c9c3930ebd0e7e1cf875e870b0e143af439187221d7a1c7c38f0ebd18d627182b5093118c60c5816887370e6c3af462f89f610d43ee4071872e01c2150c1d105420e82314c2fd079a1052230c16d135d0d7e1af80b685ab118416a4617849a1d4a305c58505461a7423a83c112a517ee27182b5126d07ce0c5850b099a07540f985548bcb1bfc467414389b2050a10cc219102911f62c788068137134c4594071852e01c423e8185031a0aec005833301360d5a2ecc29710ae1f541ac40bb856a02ea2e6c4c1092d171e1bf851e81f303e415c86908b831bf44a845b18cbe1fb2039c26300e500ee201803a817b02f402845af805624422d4c4dd0489168e21f84b708e516861f6812d082112ee1bf837088f3130426e840309310dde4c38376842f0f2c257828309f6085c2b4856d097505de23c817682d305a43b1403b80761d8a0d1c1a30ec50c4e18987628b171c143b1413f88f204fa044c0890ec511ae235876280c7018c3b145758ff21d8a2b1c5c70ec5069e0d387628ac311e44e5455d8f921d8a0d5c1ab0ec5154e3a48762892312443b142c985921d8a111c2230ec50b0e16187628987130c3b1428d851a1d8a1cec39d0ec507960f287628a9f26743b145278a4e1d8a065c0cb0ec5037e06f87628a971bec3b14085810a1d8a29fc8930ec514ee38c876285db0bb43b1453793321d8a24dc49b0ec514ce4608762838f071c3b1453191421d8a296c5e50ec514ae45687628a3f207c3b141a183421d8a0cec19d0ec50ad615a87628a3714b43b145098a621d8a223c4470ec5123e2478762896f12dc3b144f18b521d8a271c5af0ec513862d18762898313043b144c5898a1d8a263c4c70ec513762d88762897312e43b144bf897e1d8a0bac47902e9135e23c8536835311e40d4449d893a1d8a24bc4970ec5125624a8762893312643b1449389261d8a26ac52b0ec5112e23c844a888b11143b1443f887e1d8a15dc479057510e623c853a878f11e426e42b988f20ae210bc283079610e410b834484230f1c10842cd82aa0b32267c287002a1172264c091110d12f631a88ec88fb0e5c3d54461868e1ab2224c38b12950f860528243813a090a1d2c03113750de6199838306a90aa603e82a886e717541e285ea863709f4232430b808e0eb20fac58503e90a4627d84af08b90a2613181ca84b30744485825884e3156c22f425983a206d6092811f008e040c005403b8076131c0da4119896212bc004876681f300ec1c185b3018220441b980f8801f02cc04a820b00fa1afc36487930d961ecc319827b0472251c11480e701ca05b40f3800f00ae18dc02582ad0cce0a2205dc33b01760dda06cc29105b501ce0c881c8801301cc004409387c6262200dc02b02aa03a2004c76509ae262c3b2875d00121d4c4b5801a801300243ac876509ae17341cc839f065212f43ad875f0b421d8c192896d055a1d841e58283094a0d1418586c5045a1934420401b8eba1d5c105807d00121d643b284d70b9a034408480b300361d6c1d28409012625b406c876081270c943b285770dfe168c2e88763055a15cc21a83e10ec1006e059820b00fa00243ac876509ae17341c8897911821d7c3b4876307d20ab41b586d50d961eec343874d04f608e4132826700fa) (ReplayFast.packedGroup 6 0x14a62f685388a4718243b4451f8bfe1da228ac6030ed11426300876889e318143b444df8a121da2139c2730ed109d613a876884ef09dc3b443fd87fa1da21ffc3ff0ed113562978768899f14a43b444cb89aa1da225fc5f90ed112f62fe8768895f13c43b444698bba1da2209c5db0ed110162d5876887f716b43b443f98bbe1da21fbc37f0f8100ce2cb8032846708cc33c43d1886a133a1dbc58d0a990e7e2cf84bc8717166c1c5415f82be1bfa1c3c4af080900b6008802c86eb17442fa41a38bc60eda02dc4dd03450106103805a804b010401242e188820b821b1c50b09bd029e2d980a68693092400c431b831623aa16bc3f70ed103ce2d980c907f60dd2022c04505f203cc0ed404d809a043c020818903b500c610384c100610b263078768826b04d41c782970996226416d82d70b060b22185c37f066612fc22382b50a3e0f8c054841301d20bec3f7430187f21da2170c5070c890b562e8858d06c616ea164c3d9114503be21e80ee854309342dd4295821e06240e9413386660dfc3c240c580fa04dc0998920813f0e7c43c80c5013e1b7a12cc3db10f209620f6c301027304e4030415f8eb2035424b40fd84fa0f04050835a81ef0f6c0e882a10742063c052804706160d6c1b2802303d902f623586a9087e0b2444f8294806f057c07e80f7006e02f202bc51500ad0b4e2c5854303be07840e4427984fa1cbc32d87310cc21cd418d416b82d61e220a0c34907a20b844e9412f8666171a085c05d0a91028e2b6830080971f3403e85a1049a028c08583e7070e07ac2348627009605040e6870d025e064c29140a38d5a1ad403e824d113a1cc437487270f9a1684347846905aa0b4c353407781461de413c835700ee06040ed445389ba114a311c53d001108861928220805f164c125802e8c2305543c145f389f625ba2f7c433052107b60f881ed03a507e60fc84d68bb306444df45cf84920a1a292c5410d1e1f6c384899511a214922e2c38306661eb448e800a8b1707a40f581c8826f04e409b40bb89c602ec15a84c70562173c005401980321d5a2b5c58d0a2e129c2a642a187b60a822b1c3f508590cde2d983aa852b0ccc19b818f056e229414a41e38a92078c2a0455d8b1e18422a6c63f0b6d137e26685ee87bb0b2c4c982c4818b21e412c81d107aa0f74062800a897b0c94059870111d9127631082f6892f16943ae448589661ea4491894288ff0fac095841281e30fac07843f386ae0d5413e83c112dd09a6359868b04d10ace39886e90e521e7c39387cd078a25041b94059879a206202bc3030d1e1f6c34d82b311020b2c02c801100ae101441f828e842308442b583f288f70ccc2e385fb0f861b4c446825c88d3239c313864088cf16941c285c488ab0f2c2f5444991d22482218c2ad0cc216bc2cd88690166064c0ca832c8823166c1568407133e25d41dc440589f6250a200c5d10e7e1c543a685eb0a8217cc1e0864c8687189c47383428777131c31c428f8c3a0a3a02fc7310cc21ccc319802b0596017c07443b9855a12941b5832b01621f6a1d5c37d0f610e1e1f388f4860307ac180436582ba191a0c2c18505290d8e32f885486c3089c046827108be0f3435740af82a6099c05741478772051c200416f8a7a1fd431d413b86660df41aa4135871e188a097c7930416195c0e481350c8218943358141068e05ba057c0af025e0fb409d40138516004c00880ea869715040f1866c866312d42f584ff0d650ca63328624863713d423484670aba150217ec5e70c950bde2e985d50d5901862a180610a810b362a1854103c20186030866c858702241b1823c857f064417b84028563131c1d542958886158a067c3cb0cea1afc39c88f91272033c3214241801e2592110c00f044108c63ee851312e908be1cd858a83e701e405983308337031c1be87ce832f0fd41df4173804625120a1c3bb077d03ee103814281f30adc24e40f382f60c6a060c1970cd21aca00cc75d0b66030403e82151172066c1a8854d04de098c3b4840300a203e401b80190eb6112407980fb0572022c19483870ece07cc2db87270e521f343c58173120500c601887f283e712ac3ac41ab8b1e129c28b80b50b6e159c3e340b988d602e41de82c30356022415b803703f205c20b3c4d30bb1057e0b3815f00a1063e19b800a831b082c12485930979044e1c7831708610386089826704ca164c12485bb0e4e1f3439886e901c203441f4818f079a0f141178151082606340d6851104c617b42da84090eca21f410381f3037e1d8411881c6845f164c1f482490b760384068811304ce099439886e9031e0f0412c418d87d20c2423f890d10a9038612485930b761c9c3c987310dd21ca440087330c661f34365811304ca099c1f481ad0a2208bc0c6875501660b34070865706ce0dac0258295032215b419582ab090a199c38683cd092e06644b3816b06c90636124859307d20f2c120818c845f1d4c1f08593049216ec39387cd07d206b439886e90e6618cc365872902260d742da80b301c20d9c15e829506460ea44b940e18d960fa405982cd06d60fa4365822f0f2a1e4c132826705620d8423d848501c109062dd824108aa1cc415f877c852b044c132826707d2164c11284110c4e103c26f865d05fa02cc1a587da8463164c1f481130b761c9c365822f0f2a)) (q (ReplayFast.packedGroup 6 0xe043ae83950eb20ab400484a90ac20e441cc8753080e03bc4ba862900b203744078744812f18ac34c809b00661d6c1c883810eba00241ca875901aa0ab4254815f0ac20c0c1cc87530e061d0c38d86f7080e025c1fc82150c0e029c27e85410a2209740a38522814f0f744ba891e813700cc3ad839107021d7400483950eb2035415684a90ac20c0c1cc87530eae0424059886908620c140ca8685039625640e5813711d211fa04bc4a9086a13ec1c3829106e60a0420889750fb61b2c0a986e11241023e3e686cb00fa02cc1f4808f06ce144439e408f8d961e4c05983e9075e08cc32b4089872a232a03fc1c1001501b608182f2806701b43ac80330ec20024044875300da1d6401987610012085c0198761011e10d403f85a500da1d641418009070a10ec27d82910ba2202c377832304ad023e03f85a500661d8403687590012131410b83850b9501fe03f806d0eb200cc3b080090eba0884047407f80da1d64019876100121d5c03f808f8ea6022610b809e80ff169c019876100da1d641418009012a01fc3ae82b7119221c436284c508061e3c2f7849880ff169c036875900661d84004808f0112098c14184fb0ba2058c20182e5106a032c03f4089811e01b43ac85a700661d8400484fb042a02243cb82c2811f01b43ac80330ec2002410b843a80ff03d4005406d89b601b403f86ff011e1d5c2f2821507f20ac430383510ce21d7405381110699023e03f86ff119e082c00480330ec213ec03683cb00fe01f43a980cd012a090447180970eba19fc37e86510dc620a4047809b046a072c0c880a90a59026e04a83cb09f6238c37188290e26194433f850302fa082c04b807d02da25640f081eb05a6079c2a2845904260bfc24e87e6811f128421a82470c3e192203fc06d001200cc3b0807d0c460f2c27d85d10a7217ac42287390e8a1cfc3a087430ea603343e687b310e6196c374809511ee16841e188290fce061c22c8967059a17d2036c06d020601fc042c1830312002a03fc101021e040c26d81d1037200d4005406d873620f43ab820b013e1d4c04a80cd09b600cc3b0807d010a1d74192800f117a211c13e807f086a0aec036407f810a1d74192809f0ea60e6c41e8757001e211c1e088bd04fa082c04a80cd09b601f4270822f019618342e8808f01360b441678035061a109c20e800b023e1af403f82da813702cc155842d073e1b5413282670c660562047c20b0b06161c2bf825d04c614ec155839e810b0e6c41e87570416027c26d80330ec201f400485a50e2e183404280cb011e161c19d833900160bcc14682da811f0ad42fd80cf06e1021627d85d1094210d428b808504ae1bbc388873908ba15042f5827d05f60d04167864b05561702042c587064615fc12e864b04c61d2c395403389a202140c5827f0ea6023c01980ed0736033441e875701361d7408e85830672052208ec42b023a0a4c16d83d50bc6065a08ec47308ee15f408b83d5032d026e105809500fa0d74192800f057622f447f815704fa01b62f380b705a2193c22d4033811e09fc3a9818b010a13440048759095201b44b888390c1a0e1420d84230eba0c9415680330d7e22f413e847308ee160c457811680db0ae43ac87530eae01b421985770b06026c3ae838508ce24dc1bb83710206033e20c8421023d026e105809500fa0c9400780b3055a23fc2f38572811f062c268842b011e0404083810f022e22dc16d408f84fe0ac43ae800901361d64181808505721d4c04783cb012a062c268807d0c46047428b85390ba2030c3f1897100da0f8c3ab857d0b0616141bd80cf04ba02a43c98288823b0fe408e82150c0e097208ec3f904fe0ac43ae808501360ae43a9808f012a062c268875709da033c3c9806d0b061614130825d03e2098c13a80510396043c02180a903b60dec1fe811680db0cfc23986f1029209f403680210239026e13f818b010a134431182b10eba0e2438b883d0a7203b41788585043a086c04d800a85e30fe4130825d03e205d413a8051021e18e2076c103020e045c07642b18ea6023c004835d048225943ab8873042a26e41fc86071345023e37f84970b4e023c3ab427f813e0e343ae83250316021426880090796094c3ac82ad04fe13d423b827d0ca61db213fc09f071a1d7403e83cb010a094c3ac82ad064a0024181895507ca0fac1f180d50952057c0c584d107f209fc3c5879f068a115413e856709120c6c3ee81170b0a1444083852304c209d4303817500d109fe18182ad01aa12a437e86a10e26101c49e827f0a49094e04f8623119e211429c86fe810b062c21f82530136138426886230cc6168c1788085056a0e2429582b1073a068400584e506760b6c29483fd06e1021613e84e104a6233c3a98095087e026c311875d0ff6003c3ab8403077a25c434480850fad094e26884e10aa610fc19f80090eb2094c3a9809f129e0e341e5830312ae1d7424983250a22062c2d1854b04fa0e941a281fd13921b12129c18b09a20cfc33185a30a9609f40368021022e04763ac8009012a041c091811d07820f540a8825283f3147c0fc851488771bfc306843a885b0aac15a84830eb9053e1378101029d01be216806f02ba01422b6c5050405153628884cb086a0e2a292c1e30a4914e62f689d4881317b4204452f8bda184a21cc5ed0871) (ReplayFast.packedGroup 6 0xccc487835707ae046c49f81d28137174c10582bd09f610d4250809b0e22094402d409b857a13ec21a84a100fa1e4c36587950c3e121c155808f05ba0bfc2a087131002117413e809785a20b3c01c8320811f174c2b4807d05ee1acc349868b055e09ec078826a811300a4019875b0012001426d84fb07f20044454860d06e620f43ab820b0942094c0668753057a10d403e80590bd60f040448513005a1c4438980b710020c8c3b540898416002427d807d002200cc3ad86ad00b61e4c05b832303e624741aa81cb013a098c38f405b8cea1bbc264859d08b900b627d85eb00b20dcc25084350a820c24206805b0c9e1bbc4d6845d044e00b4075405b8942150c21a807d0f261e54169892b03fe064c337866b03761a3a014c00909420014008883d0eae13ec21a85d10052145c39c87410f2a1f3432d861f0eea04e439540298ba200cc3ad80110c4617ac07b83c10a7202242bc81d10741001e1b78354800b0ae43ac800909421134019875b00521d5c003805b0ea613b4002875d10d2065405982ad00fa0044019875b001203dc06a8305014e10c44ac86850395016e04f815f0f39001e02d8759089a0044019875b0012188c07b853902be0fe4003806383a20044019875b0016063c04e89c4800f002418184fb086a1284226801100661d6c00380a5008e06242af80630b121ee4199875d055a1d4413e835b004a0f7c02882db02020bca031c177027e076202dc01100661d6c311858701ee14e410d821d0016247402383d707be24fc14a82750202097a014c215002200cc3ad85a70b92113431180f70a720d4430383f90cee1b5c12e844b09ae16240888333028d0046019875b072a0e041cc8391056e1d743a98011005202cc02d87568053004400480330eb60e441ca875906060e643a983810eba0adc031809700521d8427d805b0eae042404786830d0a196c32a86e90a92006c33681531095023e26283030cae09ec0c8849b0a221504388871d0e36023c31986e9003611fc4ac402980661d6c1c08395056e004425b84e1087e12640c884930a22025c00483910eb20c0c1cc87530052016c2a0875702121c443c98656812f00cc3ad8395019e1d62031c01109c200cc3ad83990ea60e043ae8395056e0e44031869f0cfa1c540698761096e10fc24c819100fa016c04b87570212026a069c00900661d6c1c883950eb20c0c08c84fb03c5018e031809781a600cc3ad83990ea60e541c88381056e004402d81090eae025c0c8865681a70044014800900661d6c1c883950eb20c0c341865b019e078a04bc0330eb60e643a9839507220e0415b801100b6042401484c509c200243ac830301be12643b084330232078c38e87130c66200422e845f0582089c073405b8c4614cc201805b0a7212fc24d406380fa0044019875b072a1d641c8800900520e0415b80630eba025c067c1190ec20044019875b07020e5415b8063098a10fc44f800b09c218c40d1811681371e4c3658982812f0c0c162827d03c61c4438986cb0f3e0da419185690bd60f0418c83588053002427d85530ec1004600480330eb60e441ca875906060e043ae856109520ab400880290a3203b435580dc8023004400480330eb60e441ca875906060e643a983810eba036c09b88d080530024019875b07220e543ac83810eba1584156809b01aa057c014869f0d960a941b58511023900a6014800900661d6c1c883950eb20e043ae83990ea6158415680a709520c0c2d7862b012e1a6433d832d07ba0dac21e84fb0461029e05880ce80530044019875b07021d741ca8759055a1584004839106060e643a980a711a200a406d80ce814f026c019875b07220e043ae8009072a1d6406a815f06061a7c09b811f0a220a92014c01100661d6c1c0875d072a1d64156800909520e4418183990ea616bc46880db01c6025c3748628802300cc3ad83810eba0e543ac82ad001212a42b0839106060e643a980a7016202b400880f5026e16bc468862b0c4a00a406b80d30d3218841ee86290dc21bb43ca87b3041a03bc1144137802200cc3ad83810eba026c11583950eb20ab400484a90ac20e44181869f0cfa1b2c3ca87151266101c09b8511090e1504246843d018313f40604137801200cc3ad8391072a1d6418183990ea612a41c085610eba0ab434f8795080e1b2c49980110162026c06a815f023e1f6c0158155023a0e8a08fc67d0dca0f34207811d87c604461fc86070a4503d605682ad09520c0c21a84fb0ea21f7414082850a2603d434f86a10d961e544008933091605ac4d640f5855a12a418185af11a225d406b842f07710046019875b07021d741ca8759055a0024254856107220c0c28c80ed0c5e0042076c5190d3e19f43ca8715091a077c2a340118ec200cc3ad83810eba0e543ac82ad001212a42b0839106060e643a9893d11a209f400880d701da1c4438d86cb0f2a1ba449984070c520a3a076c1e309ea1222053c0330eb60e043ae83950eb20ab400484a90ac20e4418183990ea6033c05385190d561a7c06ec711127a078c13e84f509f612243b040cf82a60fac22440a780661d6c1c883990ea600241ca875909520e043ae82ad060a1584181862b0d32025c330867b0dd20cb4468836906d615c42b480a70dfa1e543cf871100b20f744ba84fb0a261502053c0330eb6))) (q (q (ReplayFast.packedGroup 6 0x185c03e84fb095a045418181e30a82144402a87570416008c1e080f10eba1014284851f029a09cc00f80510206093c02182950015008e18184fb06e612b4019896f096a05540a98022804b00943a9800d0eb601763fa876507f201741ef83d705b624fc28284cf03ae13cc0218585006d017605080cf013e20ba012c00d0eb6001429e861901ea14f4012892907f601541a8860701da08540de402581ea13ec3a9811b0fee1ca43cf872f0cb61cc437488010e4e1e4c05084ad004a1d64242830301d2150402e851101de01543ab40ef84160b4c32e812b025208da012c1d101420e5c1f98587031e00dc14c802481d30fe4181862d124215041e083e30a22033c2bd851e81af181c0a540cf819e03ba04bc373082a12d404b896e802716fc394879f06e62004399863304e2119422f83cd086e187400940d38b060ccc07c40cf82c200da049c3d9062100de067809b00a100a643c80288043045407a83db004224a430b83fb01420e4c01b888d033e034a010c11507b601f43b080f5023a1d4c0108765059204043ac84b107661c9c3c986cb01ae1d7415b854d012604843ab409380fa082c47680d50166098c0c884f10126173206bc2c901ad00863a9807d01ea13ec25687f700421d64033c38f01ed008639387930e5e196c090875705a6082c1fc87330c6603d4010875d11da035405982630322047c0338027005606bc4ac8127021d019e074846d12b20c1c0854021857a04843ab83f90e4e1e4c202830100ce008415582b90152017c0e5865704c625640c8811f0a46049c247806882430fe40e883db08a2181c10a80cf04ba0144081804302ca0eb400540f181ea0af41fc8761095a001447680d504c6064408f80f103fa043c2a48127060e256208fc1d103120692078c2630a7a06c40d783c7004e12bc236801d0a1102960e880f504e225bc2f584b502f605f40bf827d050217543c4807500160294023869d004a157c078411d84b2045208dc0f50b22164c00c41158eb6003600680f4822701f410f82fc8223143417c41098ada082416d410187b60b240898317071e05740b2842900a20b5c26a856d040603fe28682da81eb00143b3405587f20152078c0cf00a103be067809b0f4e0492076c6070ced00a61ed8393014200a2071c4e709ca0bb206fc5d1078a0f9c05340dd87be012409240db82b204b445a40d786fa0c042cc813c81ab092c2c980b30b7a1e6c11c40d384ee08f2067c3f904ea033a04dc3f904e6026a067c10104b903361f883ef0f4618ac27f82e30661029e39387cd0e621ba42d08342813f011c05285870312081c0ed81d30d62141412a82db07ae048a04dc1bf04b5023e2b787248053023c014409785be167203bc0771389023e0c08124801f0c94007884680cf0c0420283aa80ab0fec02a406387aa0db202dc4a308fa120201fc58d00671ff42dd402385021f6a010c33306fa101418083f70d75007e00287670492098c03e85b90e4e1e4c0e4819104ea0144021801102460434033801f035d00460218120800f02841bc4005800a0044019875b000e1a8c1ad8357011207441ef8587031e24fc0104007800a0044019875b000e029404e835300160f7c1eb8115038a0b6a010c26104b6011c0a28294800f0744052818e800b0044019875b000e001406c82990042090c3ff402180661d6c002800707ae0362002c00700661d6c00282ef039d0016003801100661d6c0028021053e1ffc16d4005800a018a00ec51100c10016003801100661d6c1518791000a00fc3ff4005800e00cc3ad8791000a138421f82a3076a20bc3dc4007800a1384019875b011e00741e08006803b0074003c5e105b20044019875b03a2070c0118299031e001a011c2a710ce060405280230b0e04940e9810d04b500763b0827d0bc2001422284e1002200cc3ad8009069e162407b81d1043a070c19e800b053200743ac81d3023207f41c3871310021e7c2f9400580661d6c1f080050ec20044019875b0012016c044808f05b61e441ef835a811f0b842f081d1031e1542044c3d70ffd01ee49e875c80b715e43c2835502be0f6a02ac6070a1100fe01982430eb500a605083db06b5001600880330eb6002431184a1086a13ec00284db005222a4306803f0e7e1d04379865b135a11740bd827d00aa0b7417f80970a920aec0fe8333121e0d5c1eb811b05b605e427481da80ab002427d8435094200fc39f86f308ba09f4008800500661d6c41e87570416094c3a980cd0e8a1ecc2648739057a01f4145869505ee02dc04f832312b900fe014800509b600cc00888a90c1a20f43ab800904a61d4c06682bd09f610d4250807d0c460dcc04485690ba6026c28c805b0f261b2c3ca803f011e122c0c98055135a11740bf859c80ab1acc46f865904161be43c787b309921e24055807b039604c407f403f8012188c0198011000a136c12980cd0ea620f43ab80291152183427d83730112026c28c820b094210d416e83cd05fe027c13e845d0df21bdc37987b305ce1c54264854900aa00fc0ff863d0ce5027e014800509b600cc3ad801111521834311809705760ccc1f0835680b702242e980330eb6002400284db09f600a400888a90c1a0dcc41e87570416128412980cd0ea60af421a86230dde1c4402d89ad08ba0b7417f817b04fa15240fe80970576) (ReplayFast.packedGroup 6 0x186c22e401d8e5e196c39886e90cc21ca43cf87270f9a1e4c00a85d100121d8427d830305660b4c02c80c500ae150200bc76109f6002400a85d106061f441e0835904fa06041488125058e1bda004c0f50a6a019c01480f50c2e00243b084ad002a163427d87f70b021c9c39783c10f26196c3a9801101960c640da836502ca077410081a1037e005c3ab805106fa1d7413d826304ce00740e34051911a0d6c36981730016040c416401781ee0df40df81a704da020c12f40118ec200542c687f70e5e196c39387cd0f2a12b427d85d1086a145c2d881ed0ee90026033802900ce00243b38765002e13b401e8011002a1d4c44e87270ec210d4028403d86fa03da008c2b70ece1d743a980cb0982081c3b087590eae12c410580d507b606442e684eb036e002c28d803d02060d9400840518d9616343ac875d0eae0ab41c580b300d5005e00a875300121d9c2c68765040e014402f8403002e0adc15084790b9a1c9c2be85850a221f341ba826311e616a200bc4030982081c1be805501960f6c00b800b013a24d202fc22b002a1d4c2c685d10ec20cfc21a84a30b6e1c9c39487310d961f34400879f0cc2018c3ae86170eb20e2c39282ad0a4214740a0822509fe01941f780cd0d5a017c35a835e80cb0ab42c68931094a0dac19580b104d1018e0318761094600542c687530b6e1c9c39986330f9a0ae42e8837d0b661f3c3a380a907c60fd449888e704c6185c06d86770116037416d406385721094210874700f209b41b24051802a1d4c00487670b1a1d94028845309ba100c0318065056e0a8423c85cd0e4e15f42c285110f9a0dd413188f3048901961be809305b60f4c2b140638eca00243b380510806081c02ac3650a3609b40394051802a1d4c2c682070ba21d8419f843509460ae42db87270e521cc4365879510021e7c330805100aa1d7430b8759055a08fc1c581e90a2214740a0822509ea13fc2ac82fb059600ac06683b880ab00541be83330b66024c079837107c60fd41db82db0a2215b420b805480a300542c68761094616dc39488010e4e1f3415c8435040e1744036807904c609bc13683750bee014428883e3063a0194101810900c60cd435e824f02f101e63b084350eba185c3ac832707160d940c8851100e706fc0fd406d802a0df419985b301e60dc41f1841f07ea0edc28885590ada03fa035c36b0be20bd2034c0150db21ccc3d98761049a082c264872910021c9c3e6858d086a128c03483c5079a17a402d836108ba05f42ce861b0a3a02ac0d6840b116901a610580150ba21d842c686d90e4e10d405b87290f3e1e543c9824d044a12d427f80df014e1ab40f781f30aba17c411b4055921e0ba409e404585da038c31a81f70a5100ee03c88b48073084c055819900360ca201ac2650c6d008e0a98155081a008a019c24d00fa16ec394879f09f60dcc25687330f6615940488052805b12bc22284df092900962028047031207640ed84ef021e0ffc28f402180160874036401f88060864042803a802b00843b08115002a1fd43b280f5004a034403e86170b761c9c3c9801f093e128c08c85270eb2170c01983f901ea185c01c8757037206dc039811e803f03443fa8765003e1d6426c8033005a0f041e280390bd200d201cc3f901da085406b803705b60364021850d061d00d606880f50c2e01f42dd87330f661d5c105822d0992014a016c75900661d9426c81d107f203d430b807d0b761cc437487270f261fd401a84f5005a03b410a80d7006e0b6c06c804307be0c3a016c0f50c2e01f43ab820b037206dc01681890352002c10e809a806b03d430b807d0b761ca43ac80330eca1364400822d04e100ce0e88039006a140401b401f81ea0fe4068861700fa16ec3948801003e0f042f4803301da085406b803705b6143418a80448067007c2f483c5079a0f0406880f50c2e01f42dd87330f661d5c10584c9057a0fe439488010e4e1b2c3c9805302f600cc017850d0a0a0b6c19a8107077e0f8c1fe875d01662622019c3f90a4e00ca029c07d0b761ca440087330f660d842b2403389961304257820b01a203d430b807d037206c40c881a10392035410982630eba1abc291845d07fe0ff413e805105b6010c0358110803f0af407a81d107f2034430b807d0b761cc437487290f3e200439987b30e4e1e4c00f84f50066181c10a825d006e040c026c04d001500ce0e883f901a203d430b807d0eae082c264802d005e0624005821d020600dc029825c805f076c0ea8043008e05d443a402d87f212bc26084cb0aae0bec20783e30a46098c13a8273046a1764028401f81ea09c4052817b07be0f5c16d893f0a0a075200ac021000a14f430c80f50ec212b4012811500fa0204393879507f2007c3ac80150c0e03b402a821508a2047c288803709ae0afc10283ba802b03d419f80810e5220043cf87310dd21cbc32d8015079a0f043ac84fb06e61ccc3d987270f26034430b84ad0eae082c16984c9005e10d422e859d0ba6144c016402f8eae034425784c7005e1d74199837f088e0ad423d84bd092617ec421402f87f203d401780d504c6064408f850900d214440938060802b13ec1b984ad12de09c425a80150b3a025c17f815502a6008e1a58548803f008407a81d107f21d84040872f0cb61ca43cf88010e6618cc393879301a2)) (q (ReplayFast.packedGroup 6 0x144429782b709ea12cc1be840080b71d4c050800909ba1b643ac800301161d9418184b300da01940344017802e1d92004c08b00b6001c03184af00ca01b402283b100720674234833500120f4c16b80870015016e045800707c2018c032806d008a0ec401c819d001b063c23483d70112002c1d4810507fa0efa003c00d04b21d5c006808b01ea038403280a507ae001c3ae400d81ea24a43ab800d0ea6022c07a85d10eae24a444e87290f3e0f841ed813b00b61d740e8818d036a098c1b281bf04b601cc417400d81ea038444e875d00061d94041807f09c600343ac83030966024a052c06d007300e402a804a80d301a404980388143004c03f409f80960b6c01a802880031edc000409d85c2000204cc1350001025e05c8000812709e400040918e760002047c0bd0001023609980008117062c000408586c60002041c63100010206322800080ff088c0004079830a000203bc3bd000101d60b3800080e301c400040738c160002036c6a9000101ae235800080d305a40004065887e0002031c5310001017e0fa800080b702640004057822e0002020c04100010156215800080a71854000405187920002026c7790001012e3c88000808f1ae40004045913e000201dc507000100e62398000806b143c0004033853a0002018c2a3000100ae2378000805311d4000402788ee000200fc4430001007622080008033142c0004017899a000200ac2930001004e14b80008023134c000400d800210fc25d84b903ca0112004c46905ae0f4c19a8142800714fc000c0f5006200542e88001045600243b0800d00b605ec001801907d208ec2b5875901f61d92001c0150ea6185c0018224801b002400a85d1000208ac006875b09ba100c00880a10032007c1ae83e90eb20adc2ba83b70a22130c2e680d30866005c3b24011800200242018031002a17442c68761001a1d6c3a986170db2089439387330e520f041e283cd0f9a1ecc3198801042a032c18c81b502a20074009801100a60d840bd846101ca03ac054802700560c4c131810d06ea06cc4b384c10ec9004e3b0801500121b6439488010e6618cc11283cd078a00343ad80130eb205f40bf82270052039405480ad025e1d7200ec7610012185c00a87530db2085439886e90e6618cc39387cd080613742e8800d0eb6127c258885f0a6e1d6400e830b0a1a1d7416d872d0bc6041c41940318ec213ec3b284f5002a17442da80090812000400e84a30062185c1a483e904760edc3ac851102dd00c63b0800109ea13ec3b2801d094610d4004820709fe13e400a85d10b6a1024115858d0b721c9c39987290e621e543e687b310021ba401985e90e4a00c43a9823b003100c627a8009002a1d840258075041e0234114817b03b60754023807e803b002410385b5002a102426e840309221304288851b003a185c01881b10432060c005401d801208ac00a858d05aa1d7400c87530db21c9c3e6821501960dd4131831302e2031c0264001806a1d8400e84a3086a002400a858d001a1d6c49480010b7216043a987570e520384400875d08ba0e0c07e40358ec213ec27a801d094600542da800908121634006875b0eca00043a980a1125216e439387950f9a1d5c3fa80e10eba0ccc1c18033057a01da019c76109fe13e427a80150b1a00243ac816f0a2215740f781ac803b002400a858d0ec200343ad80010ea624a401987570eca217c07087f70eba02ec00e8758806700540008753001a1d6c004875701c2032c3ae854f0b890006000875680071d8400a80090db2093421a858d0e4e128c39488010e6618cc3e685d1078a0f342f4828707a20d840be811308c2000c1db893111ce14741344011811e1322001c009002a00341f4840b0076056a000c01500121b6439488010e6618cc3d987270f2609342e8858d0ec2003407080af0416132400084350946004403480b700060f141e685e90b9e0d840be815b0156084c45a801b032a102c3ed851d076d000e10580150ba21d842c680090db21c9c21a80b7001a01a412687330f66132405787290f3e18cc3c98225096a00e427f80ab04260cbc00d81950fb5000600480330002000c1e283cd0bd21d84258824d002a002436c87330f66082c2648727015e038431987930ba21634006805102fa089c22780b702b602ac0e5803501c901463b0824d002a002436c87330f66082c26480e10e522004393858d001a203404686af0552118c2eb86970515000e3b0824d002a1b6439987b304161324112803908ae0234406400180661d84126801500121b6439987b30416132439380af01c218cc3c9858d001a01440008039078a0f342f480530d5e05f41a3800280731d8400a80090db2093439886e90e521e7c39385d1044a12d427f804a8003002400a8001015600e413281ca80a3082c00a8761049a002436c87330f66132439380af0e522004319879300aa0f141e685e906c2014402940558ec2093400a80090db21ccc3d9820b09921cc437487290f3e1c9c3c985d10b1a089425a84ff0096037c04680ab0d1e22d430881ca80671d84126801500121b6439987b30416132439380af01c21ca43cf88010c661e4c2e8858d095a13ec1598059003a00cc113805182fa0142001c0030bad01461258009002a00a405588b5039600d60738155006900a600687610d5e) (q (ReplayFast.packedGroup 5 0x20bc04d4001800600243ad8001000a1d9c2538753000e0254001808b000a1d9c2df87290f3e1e2c2c783cb0c86017c27a8037008608140ed4009800600040048759060600143b3853d0c32022c3a984a70b7e1cbc32d87310dd21984003800b07f6003c00683e3081e17a4011400f87f6104c01d8003003a0854014804704fa0ccc03d400d8006001c0fc857d00b5002e0018759000a1d9c04587530002129c2df87310a7a001c3ab84310eba0fe4202800b03f20ff41ff8057021e00ba005c1d107f200ec01280208013022c00980090022009c1eb8056800300143b385350eca00640028007002e022c029805100aa007c015803100960c642be858300020f5c006810505ae0efa004c07906320022003c0030116006c3ad8753012a03d4126800b0eca0bac397865b0e521e7c3c587330c661c9c3e68793094e145c2da85950ba20dd405f852f076e0f3c131816d07c600d40078757042a19dc463805705b6001c024855f03b60d94037810f074e03240a7400f812a00b42f484f7001e084201ac00301ea0bac3998633012a093439387cd0b2a145c1ba816d0e621ba4394878b0f2a129c41480351206028c0e6401b80061d4c00587650036019c15c87590006165428b80f5094e0bac39387950e62198436585d1076e0f8c05a833f049a00f411583370eba2244156838b080e12340a0843d0ab6079c060403d80061d5c01e89690eb9006e3a9800b0eca000c07a82eb0e5e196c39986330186145c16a875d0666174425383b707da0f8c01a87570b66010415c875906f60c0c0548547003600fa020c0790632023201ac0030ba203d417587290f3e01642ca8517094e1c9c397865b0f260edc1f682b3016a099401684f70e161f6c0aa8034801703d4005853480730c6400a400b808200e400180f5013216543ac84ab0b6e1c9c3ca87310cc2000c29e801701321d6425582b90032014c042808b040e007c13e80310056002c219819b0eba20ec14d8470808303d42da80338812000c29e801700320104029808b040e014401980910aaa0c7c0278438807314f400b82070071008e0018303094e2484011840e807f19b400181df03c206aa00fc01f030600aa01cc0030032022c0ea8175036100d62f4803e805b0b4c03040078116004401a8006802b0d642c18335031e020404e803505b5002603c801300ea0d640c4818e800700143b380030a69001e00a80268007000c257806500da011404580cb0072068c00540038006001c050809680070014001800900ca100c036808f011600b402dc469013d000e3b38753049a016c03e8009014216ec3e5875900ee000c03580830eca) (ReplayFast.packedGroup 2 0x3d429a800104b200143b383e1000e000c004808b05d61cc4330800300161d7449e81d104fa00541ef83d700ae0b6c00e802880170004199838306f2013404483df05b6074401040098002000c0388758800f001c02e8000800f00cc3b24001800a1d9c30b8007000204541ed81d1063200e40da803106ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483666 : (runProg 6 (evenMask 217) (s2483666,get4 s2483666 0) p2483666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h26 h30 h44 h58 h62 h64 h84 h92 h96 h122 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u78 := (R (R (R Z3965 u14 14) u32 32) u96 96)
  have u86 := (R (R (R Z4002 u22 22) u32 32) u96 96)
  have u93 := (R (R (R Z4050 u29 29) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have good : Claims4 f s2483666 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u86 (R u84 Z1209 84) 86),(R Z2430 u103 103),Z3259⟩,⟨(R u65 Z421 65),Z1724,Z2607,Z3575⟩,⟨(R u93 (R u78 Z628 78) 93),Z2026,(R Z2776 u22 22),Z3789⟩,⟨(R (R Z887 u20 20) u22 22),Z2252,(R u121 Z2941 121),(R (R Z887 u20 20) u22 22)⟩⟩,⟨⟨(R u65 Z70 65),(R u30 (R u26 Z1299 26) 30),Z2471,Z3321⟩,⟨(R u78 Z479 78),Z1757,Z2648,Z3653⟩,⟨(R (R u78 Z702 78) u94 94),(R Z2061 u103 103),Z2824,Z3835⟩,⟨(R u84 Z950 84),Z2269,(R u121 Z3026 121),(R u84 Z950 84)⟩⟩,⟨⟨(R u86 Z285 86),(R Z1391 u92 92),(R u121 Z2519 121),Z3384⟩,⟨Z529,Z1822,(R u84 Z2680 84),Z3708⟩,⟨(R u71 Z739 71),Z2122,(R Z2880 u64 64),Z3877⟩,⟨(R u93 (R u86 Z1054 86) 93),Z2329,Z3086,(R u93 (R u86 Z1054 86) 93)⟩⟩,⟨⟨(R u7 Z344 7),(R (R u93 Z1498 93) u94 94),(R Z2565 u58 58),Z3477⟩,⟨Z560,(R u37 Z1907 37),(R u37 Z2712 37),Z3758⟩,⟨(R u78 Z795 78),Z2185,(R u57 Z2920 57),(R (R Z4073 u32 32) u96 96)⟩,⟨(R u7 Z1137 7),(R Z2376 u126 126),(R u121 (R u93 Z3149 93) 121),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u86 Z1224 86),Z2435,Z3263⟩,⟨Z436,Z1732,Z2616,Z3610⟩,⟨(R u93 Z637 93),Z2031,Z2791,Z3820⟩,⟨(R u86 (R u84 Z902 84) 86),Z2257,(R (R u121 Z2945 121) u122 122),(R u86 (R u84 Z902 84) 86)⟩⟩,⟨⟨Z156,(R (R u26 Z1312 26) u58 58),Z2482,Z3327⟩,⟨Z493,(R Z1763 u97 97),Z2653,Z3661⟩,⟨(R u7 Z710 7),(R u57 Z2074 57),Z2834,Z3859⟩,⟨(R Z969 u67 67),Z2274,(R u121 Z3036 121),(R Z969 u67 67)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R u26 Z1398 26),(R u121 Z2532 121),Z3390⟩,⟨Z538,(R Z1842 u44 44),Z2684,Z3715⟩,⟨(R u71 Z748 71),(R (R Z2141 u44 44) u58 58),(R Z2885 u64 64),Z3881⟩,⟨(R u86 Z1105 86),Z2340,(R (R Z3101 u92 92) u122 122),(R u86 Z1105 86)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1574 u29 29) u32 32),Z2579,Z3506⟩,⟨(R Z571 u44 44),(R u101 Z1932 101),(R u101 Z2736 101),Z3762⟩,⟨(R Z809 u96 96),(R Z2194 u44 44),(R u57 Z2924 57),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u7 Z1148 7),Z2388,(R u62 (R u30 Z3178 30) 62),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1250 57),(R (R Z2458 u44 44) u64 64),Z3307⟩,⟨(R u26 Z454 26),Z1749,Z2632,Z3632⟩,⟨(R u78 Z682 78),Z2051,Z2806,Z3826⟩,⟨Z917,Z2261,(R u57 Z3002 57),Z917⟩⟩,⟨⟨(R u84 Z181 84),Z1358,Z2487,Z3337⟩,⟨Z500,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2661,Z3668⟩,⟨(R u7 Z719 7),(R Z2086 u33 33),Z2843,Z3863⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z2304 101),(R u121 Z3040 121),(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u93 Z1488 93),Z2547,Z3433⟩,⟨Z546,Z1868,(R u84 Z2688 84),Z3721⟩,⟨Z758,Z2154,Z2902,Z3943⟩,⟨(R u86 Z1121 86),(R Z2351 u14 14),(R u62 (R u57 Z3106 57) 62),(R u86 Z1121 86)⟩⟩,⟨⟨(R u71 Z370 71),(R u93 Z1592 93),Z2590,Z3548⟩,⟨Z581,(R u101 Z1937 101),(R u101 Z2745 101),Z3776⟩,⟨(R u65 Z840 65),Z2217,(R u57 Z2928 57),Z4158⟩,⟨(R u71 Z1169 71),Z2401,Z3231,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1277 121),Z2464,(R (R Z3316 u96 96) u126 126)⟩,⟨(R u78 Z467 78),Z1753,Z2644,Z3641⟩,⟨(R u78 Z693 78),Z2055,Z2813,Z3830⟩,⟨(R (R Z940 u3 3) u20 20),Z2265,(R u57 Z3012 57),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u84 Z186 84),Z1365,(R u57 Z2497 57),Z3352⟩,⟨Z522,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2676,Z3701⟩,⟨(R u7 Z725 7),(R u121 Z2102 121),(R Z2856 u103 103),Z3873⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z2317 101),(R (R Z3074 u58 58) u64 64),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u7 Z340 7),(R (R u93 Z1494 93) u94 94),Z2557,Z3449⟩,⟨Z552,(R u101 Z1892 101),(R u84 Z2692 84),Z3752⟩,⟨(R (R Z782 u14 14) u32 32),(R Z2168 u122 122),Z2909,(R (R Z4067 u32 32) u96 96)⟩,⟨(R (R u86 Z1127 86) u94 94),Z2366,(R u57 Z3117 57),(R (R u86 Z1127 86) u94 94)⟩⟩,⟨⟨(R u1 Z402 1),Z1598,Z2594,Z3569⟩,⟨(R Z596 u92 92),Z1957,(R u62 Z2758 62),Z3783⟩,⟨Z859,Z2221,(R u121 Z2937 121),Z859⟩,⟨(R u71 Z1175 71),Z2414,Z3246,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u84 Z1215 84),(R Z2432 u103 103),Z3260⟩,⟨(R u65 Z424 65),Z1726,Z2610,Z3577⟩,⟨(R u93 (R u78 Z631 78) 93),Z2028,Z2780,Z3791⟩,⟨(R u86 (R u84 Z891 84) 86),Z2253,(R u121 Z2942 121),(R u86 (R u84 Z891 84) 86)⟩⟩,⟨⟨(R u65 Z71 65),(R u30 (R u26 Z1300 26) 30),Z2473,Z3322⟩,⟨Z481,Z1758,Z2649,Z3654⟩,⟨(R (R u78 Z703 78) u94 94),Z2064,(R Z2829 u39 39),Z3840⟩,⟨(R u84 Z952 84),Z2270,(R u121 Z3027 121),(R u84 Z952 84)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R Z1392 u92 92),(R u121 Z2523 121),Z3385⟩,⟨Z531,Z1831,Z2681,Z3710⟩,⟨(R u71 Z742 71),Z2126,(R Z2881 u64 64),Z3878⟩,⟨(R u93 (R u86 Z1058 86) 93),Z2330,Z3095,(R u93 (R u86 Z1058 86) 93)⟩⟩,⟨⟨(R u71 Z361 71),Z1553,(R Z2566 u58 58),Z3488⟩,⟨Z563,(R u37 Z1910 37),Z2722,Z3759⟩,⟨(R u78 Z797 78),Z2188,(R u57 Z2921 57),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u7 Z1139 7),Z2382,(R u121 (R u93 Z3150 93) 121),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 (R u26 Z1239 26) 57),Z2439,Z3295⟩,⟨Z440,(R Z1734 u33 33),Z2618,Z3612⟩,⟨(R u93 Z644 93),(R Z2034 u39 39),(R u86 Z2792 86),Z3823⟩,⟨(R u86 (R u84 Z903 84) 86),Z2258,Z2999,(R u86 (R u84 Z903 84) 86)⟩⟩,⟨⟨Z159,Z1341,Z2483,Z3328⟩,⟨Z496,Z1765,Z2655,Z3663⟩,⟨(R u7 Z713 7),(R u57 Z2076 57),Z2837,Z3860⟩,⟨(R u84 Z997 84),Z2275,(R u121 Z3037 121),(R u84 Z997 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1404,(R Z2537 u97 97),Z3407⟩,⟨(R Z540 u67 67),(R Z1843 u44 44),Z2685,Z3716⟩,⟨(R u71 Z749 71),(R (R Z2143 u44 44) u58 58),Z2893,Z3882⟩,⟨(R u86 Z1106 86),(R u62 Z2341 62),(R (R Z3102 u92 92) u122 122),(R u86 Z1106 86)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1577 u29 29) u32 32),Z2586,Z3519⟩,⟨(R Z572 u44 44),(R u101 Z1933 101),(R u101 Z2738 101),Z3763⟩,⟨(R u1 Z814 1),(R Z2195 u44 44),(R u57 Z2925 57),Z4135⟩,⟨(R u7 Z1149 7),Z2389,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1251 57),(R (R Z2460 u44 44) u64 64),(R (R Z3312 u96 96) u126 126)⟩,⟨Z455,Z1750,Z2641,Z3633⟩,⟨(R u78 Z683 78),Z2052,Z2807,Z3827⟩,⟨Z932,Z2262,(R u57 Z3003 57),Z932⟩⟩,⟨⟨Z182,Z1359,Z2488,Z3339⟩,⟨Z503,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2664,Z3670⟩,⟨(R u7 Z720 7),(R u121 Z2093 121),Z2845,Z3864⟩,⟨(R u84 Z1019 84),(R u101 Z2307 101),(R u121 Z3041 121),(R u84 Z1019 84)⟩⟩,⟨⟨Z334,(R u93 Z1489 93),Z2551,Z3436⟩,⟨Z548,Z1869,(R u84 Z2689 84),Z3722⟩,⟨Z765,(R Z2164 u122 122),Z2905,(R (R Z3945 u32 32) u96 96)⟩,⟨(R (R u86 Z1123 86) u94 94),Z2356,(R u62 (R u57 Z3110 57) 62),(R (R u86 Z1123 86) u94 94)⟩⟩,⟨⟨Z386,(R u93 Z1594 93),(R Z2591 u122 122),Z3550⟩,⟨(R Z593 u92 92),(R u101 Z1938 101),Z2748,Z3778⟩,⟨(R u65 Z847 65),Z2218,(R (R u57 Z2929 57) u58 58),(R u65 Z847 65)⟩,⟨(R u71 Z1171 71),(R Z2404 u39 39),(R Z3232 u64 64),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 (R u93 Z1279 93) 121),Z2467,Z3317⟩,⟨Z470,Z1754,Z2645,Z3644⟩,⟨(R u78 Z696 78),Z2056,Z2815,Z3831⟩,⟨(R u84 Z945 84),Z2266,(R u57 Z3013 57),(R u84 Z945 84)⟩⟩,⟨⟨(R u84 Z187 84),(R Z1388 u92 92),(R u57 Z2499 57),Z3359⟩,⟨Z523,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u84 Z2677 84),Z3703⟩,⟨Z728,(R u121 Z2106 121),(R Z2858 u103 103),Z3874⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),(R u101 Z2320 101),(R (R (R Z3075 u44 44) u58 58) u64 64),(R (R (R Z1044 u5 5) u22 22) u29 29)⟩⟩,⟨⟨(R u7 Z341 7),(R (R u93 Z1495 93) u94 94),Z2560,Z3467⟩,⟨Z554,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u84 Z2693 84),Z3753⟩,⟨(R u78 Z785 78),(R Z2169 u122 122),Z2910,(R (R Z4070 u32 32) u96 96)⟩,⟨(R (R u86 Z1128 86) u94 94),(R u78 Z2368 78),(R u121 Z3142 121),(R (R u86 Z1128 86) u94 94)⟩⟩,⟨⟨Z410,(R Z1604 u96 96),Z2600,Z3570⟩,⟨(R Z597 u92 92),Z2011,(R u62 Z2764 62),Z3784⟩,⟨Z864,Z2222,(R u121 Z2938 121),Z864⟩,⟨Z1177,Z2415,Z3247,Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u86 (R u84 Z1220 84) 86),(R Z2433 u103 103),Z3261⟩,⟨(R u65 Z428 65),Z1728,Z2613,Z3578⟩,⟨(R u78 Z632 78),Z2029,(R u86 Z2783 86),Z3801⟩,⟨(R u84 Z894 84),Z2255,(R u121 Z2943 121),(R u84 Z894 84)⟩⟩,⟨⟨Z87,(R u26 Z1302 26),Z2480,Z3323⟩,⟨(R u78 Z484 78),(R Z1760 u97 97),Z2650,Z3656⟩,⟨(R (R u78 Z704 78) u94 94),(R u57 Z2067 57),(R Z2832 u39 39),Z3854⟩,⟨Z958,Z2271,(R u121 Z3028 121),Z958⟩⟩,⟨⟨(R u86 Z289 86),Z1393,(R u121 Z2525 121),Z3386⟩,⟨Z532,(R Z1839 u44 44),(R u84 Z2682 84),Z3712⟩,⟨(R u71 Z745 71),(R (R Z2138 u44 44) u58 58),(R Z2883 u64 64),Z3879⟩,⟨(R u93 Z1067 93),(R u62 Z2332 62),(R Z3099 u122 122),(R u93 Z1067 93)⟩⟩,⟨⟨(R u71 Z362 71),Z1571,(R Z2567 u58 58),Z3501⟩,⟨(R Z569 u44 44),(R u37 Z1911 37),(R u101 Z2729 101),Z3760⟩,⟨(R u78 Z799 78),(R Z2191 u44 44),(R u57 Z2922 57),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u7 Z1143 7),Z2383,(R u62 (R u30 Z3167 30) 62),(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u26 Z1244 26) 57),Z2450,Z3296⟩,⟨(R u26 Z443 26),(R Z1735 u33 33),Z2619,Z3613⟩,⟨(R u78 Z679 78),Z2048,(R u86 Z2795 86),Z3824⟩,⟨(R u84 Z906 84),Z2259,(R u57 Z3000 57),(R u84 Z906 84)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1347,Z2484,Z3331⟩,⟨Z497,Z1773,Z2658,Z3665⟩,⟨(R u7 Z714 7),(R u57 Z2080 57),Z2839,Z3861⟩,⟨(R u84 Z1006 84),Z2276,(R u121 Z3038 121),(R u84 Z1006 84)⟩⟩,⟨⟨(R u71 Z320 71),(R u26 Z1410 26),Z2541,Z3424⟩,⟨(R Z541 u67 67),(R Z1844 u44 44),(R u84 Z2686 84),Z3718⟩,⟨(R u71 Z751 71),Z2145,Z2894,Z3883⟩,⟨(R u86 Z1108 86),(R u62 Z2343 62),(R (R Z3104 u92 92) u122 122),(R u86 Z1108 86)⟩⟩,⟨⟨(R u71 Z368 71),(R u93 Z1590 93),(R Z2588 u122 122),Z3545⟩,⟨Z576,(R u101 Z1934 101),(R u101 Z2740 101),Z3764⟩,⟨(R u1 Z827 1),Z2200,(R u57 Z2926 57),Z4153⟩,⟨(R u71 Z1163 71),Z2392,Z3211,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 (R u93 Z1274 93) 121),(R (R Z2461 u44 44) u64 64),(R (R Z3313 u96 96) u126 126)⟩,⟨(R u26 Z456 26),Z1751,Z2642,Z3635⟩,⟨(R u78 Z685 78),Z2053,Z2808,Z3828⟩,⟨Z935,Z2263,(R u57 Z3010 57),Z935⟩⟩,⟨⟨(R u84 Z183 84),Z1363,(R u57 Z2490 57),Z3341⟩,⟨(R Z514 u3 3),Z1799,Z2674,Z3677⟩,⟨(R u7 Z722 7),(R u121 Z2096 121),Z2850,Z3866⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 Z2310 101),Z3052,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u7 Z337 7),(R u93 Z1490 93),Z2553,Z3437⟩,⟨Z549,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2690,Z3724⟩,⟨Z776,(R Z2166 u122 122),Z2907,Z3951⟩,⟨(R (R u86 Z1124 86) u94 94),(R u78 Z2359 78),(R u62 (R u57 Z3111 57) 62),(R (R u86 Z1124 86) u94 94)⟩⟩,⟨⟨Z387,(R u93 Z1595 93),(R Z2592 u122 122),Z3563⟩,⟨Z594,(R u101 Z1939 101),Z2753,Z3780⟩,⟨(R u65 Z849 65),Z2219,(R u121 Z2935 121),(R u65 Z849 65)⟩,⟨(R u71 Z1172 71),Z2409,(R Z3233 u64 64),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 (R u93 Z1280 93) 121),Z2469,Z3318⟩,⟨(R u78 Z473 78),Z1755,Z2646,Z3645⟩,⟨(R (R u78 Z699 78) u94 94),Z2057,Z2817,Z3832⟩,⟨(R u84 Z947 84),Z2267,(R u57 Z3014 57),(R u84 Z947 84)⟩⟩,⟨⟨(R Z189 u67 67),(R Z1389 u92 92),(R u57 Z2503 57),Z3378⟩,⟨Z525,Z1818,Z2678,Z3706⟩,⟨(R u71 Z733 71),(R u121 Z2109 121),Z2859,Z3875⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R u101 Z2322 101),(R (R Z3076 u44 44) u58 58),(R (R (R Z1047 u5 5) u22 22) u29 29)⟩⟩,⟨⟨(R u7 Z342 7),(R (R u93 Z1496 93) u94 94),(R Z2562 u58 58),Z3469⟩,⟨Z557,Z1905,Z2694,Z3754⟩,⟨(R u78 Z788 78),Z2170,Z2911,(R (R Z4071 u32 32) u96 96)⟩,⟨Z1129,(R u78 Z2370 78),(R u121 Z3143 121),Z1129⟩⟩,⟨⟨(R u65 Z415 65),Z1712,Z2601,Z3572⟩,⟨(R Z598 u92 92),Z2022,(R u62 Z2767 62),Z3786⟩,⟨(R u26 Z873 26),Z2250,(R u121 Z2939 121),(R u26 Z873 26)⟩,⟨Z1182,Z2420,Z3257,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u86 (R u84 Z1221 84) 86),(R Z2434 u103 103),Z3262⟩,⟨(R u65 Z430 65),Z1729,Z2615,Z3579⟩,⟨(R u93 (R u78 Z635 78) 93),Z2030,(R u86 Z2786 86),Z3816⟩,⟨(R u86 Z897 86),Z2256,(R u121 Z2944 121),(R u86 Z897 86)⟩⟩,⟨⟨Z141,(R u30 (R u26 Z1305 26) 30),Z2481,Z3324⟩,⟨(R Z490 u90 90),(R Z1761 u97 97),Z2652,Z3658⟩,⟨Z705,(R u57 Z2070 57),Z2833,Z3858⟩,⟨Z961,Z2273,(R u121 Z3029 121),Z961⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R u26 Z1397 26),(R u121 Z2529 121),Z3388⟩,⟨Z535,(R Z1840 u44 44),(R u84 Z2683 84),Z3713⟩,⟨(R u71 Z746 71),(R (R Z2140 u44 44) u58 58),(R Z2884 u64 64),Z3880⟩,⟨(R u86 Z1103 86),(R u62 Z2335 62),(R (R Z3100 u92 92) u122 122),(R u86 Z1103 86)⟩⟩,⟨⟨(R u71 Z365 71),Z1572,Z2573,Z3505⟩,⟨(R Z570 u44 44),Z1931,(R u101 Z2732 101),Z3761⟩,⟨Z802,(R Z2193 u44 44),(R u57 Z2923 57),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u7 Z1146 7),Z2385,(R u62 (R u30 Z3168 30) 62),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 (R u26 Z1245 26) 57),(R (R Z2456 u44 44) u64 64),Z3298⟩,⟨Z444,(R Z1737 u33 33),Z2626,Z3620⟩,⟨(R u78 Z680 78),Z2049,(R u86 Z2798 86),Z3825⟩,⟨(R u86 Z909 86),Z2260,(R u57 Z3001 57),(R u86 Z909 86)⟩⟩,⟨⟨(R u84 Z179 84),Z1353,Z2485,Z3333⟩,⟨Z499,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2659,Z3666⟩,⟨(R u7 Z716 7),(R u57 Z2083 57),Z2841,Z3862⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 Z2278 37),(R u121 Z3039 121),(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R u93 Z1487 93),Z2545,Z3432⟩,⟨(R Z545 u67 67),Z1865,Z2687,Z3719⟩,⟨Z754,Z2148,Z2899,Z3885⟩,⟨(R u86 Z1112 86),(R u62 Z2346 62),Z3105,(R u86 Z1112 86)⟩⟩,⟨⟨(R u71 Z369 71),(R u93 Z1591 93),(R Z2589 u122 122),Z3546⟩,⟨Z579,(R u101 Z1936 101),(R u101 Z2742 101),Z3775⟩,⟨Z833,Z2205,(R u57 Z2927 57),Z4154⟩,⟨(R u71 Z1165 71),Z2394,Z3226,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1276 121),Z2463,(R (R Z3314 u96 96) u126 126)⟩,⟨(R u26 Z460 26),Z1752,Z2643,Z3637⟩,⟨(R u78 Z687 78),Z2054,Z2811,Z3829⟩,⟨(R (R Z938 u3 3) u20 20),Z2264,(R u57 Z3011 57),(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R u84 Z184 84),Z1364,(R u57 Z2493 57),Z3351⟩,⟨Z520,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2675,Z3696⟩,⟨(R u7 Z723 7),(R u121 Z2100 121),(R Z2855 u103 103),Z3868⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z2311 101),(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u7 Z339 7),(R u93 Z1493 93),Z2554,Z3439⟩,⟨Z551,(R u101 Z1891 101),(R u84 Z2691 84),Z3746⟩,⟨(R (R Z779 u14 14) u32 32),(R Z2167 u122 122),Z2908,(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R u86 Z1126 86) u94 94),(R u78 Z2362 78),(R u57 Z3116 57),(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨(R u1 Z389 1),Z1597,(R Z2593 u122 122),Z3564⟩,⟨(R Z595 u92 92),(R u101 Z1940 101),(R u62 Z2755 62),Z3782⟩,⟨(R u65 Z856 65),Z2220,(R u121 Z2936 121),(R u65 Z856 65)⟩,⟨(R u71 Z1174 71),Z2411,(R Z3234 u64 64),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u30 (R u26 Z1293 26) 30),Z2470,Z3319⟩,⟨(R u78 Z477 78),Z1756,Z2647,Z3652⟩,⟨(R (R u78 Z701 78) u94 94),(R Z2059 u103 103),Z2819,Z3833⟩,⟨(R u84 Z948 84),Z2268,(R u57 Z3015 57),(R u84 Z948 84)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),(R Z1390 u92 92),(R u121 Z2516 121),Z3382⟩,⟨Z526,Z1819,Z2679,Z3707⟩,⟨(R u71 Z736 71),Z2117,Z2862,Z3876⟩,⟨(R u93 (R u86 Z1051 86) 93),Z2325,(R (R (R Z3078 u44 44) u58 58) u64 64),(R u93 (R u86 Z1051 86) 93)⟩⟩,⟨⟨(R u7 Z343 7),(R (R u93 Z1497 93) u94 94),(R Z2563 u58 58),Z3472⟩,⟨Z558,(R u37 Z1906 37),(R u37 Z2703 37),Z3756⟩,⟨Z791,Z2183,(R u57 Z2919 57),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u7 Z1135 7),(R u78 Z2373 78),(R u121 (R u93 Z3144 93) 121),(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z418 65),Z1723,Z2606,Z3574⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z2025,(R u62 Z2770 62),Z3787⟩,⟨(R u26 Z884 26),Z2251,(R u121 Z2940 121),(R u26 Z884 26)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),Z2427,Z3258,(R (R (R Z1203 u20 20) u22 22) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483666 ok2483666)
