import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2475727 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17046683655) (lf 155653) (lf 155653)) (lf 106113677861009) (lf 745549) (lf 16175145191)) (node (node (lf 918820095555379332) (lf 13087801408) (lf 918820095555379332) (lf 918820095555379332)) (lf 1342130966160048171) (lf 6107586579) (lf 9372022478413690945710)) (node (node (lf 117108525670533) (lf 138552693194836) (lf 117108525670533) (lf 117108525670533)) (lf 104465954168982) (lf 53332555767837) (lf 1157564759124213952)) (node (lf 6241361941) (lf 1153027620231119008) (lf 123710025212113) (lf 3195211))) (node (node (node (lf 2483101701) (lf 16107372568) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 1679437) (lf 130857723322538)) (node (node (lf 1695903) (lf 1695939) (lf 1695903) (lf 1695903)) (lf 95119232770189) (lf 1761367) (lf 811059)) (node (node (lf 100615582834835) (lf 139653278580836) (lf 100615582834835) (lf 100615582834835)) (lf 532509) (lf 123709890928845) (lf 3326217)) (node (lf 2214846491) (lf 55531042021381) (lf 9445746397715736690848) (lf 3211615))) (node (node (node (lf 73735) (lf 16107405340) (lf 73735) (lf 73735)) (lf 1026915284114751620) (lf 15906480269) (lf 132507057823949)) (node (node (lf 10805715081) (lf 17047249022) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 122060220711062) (lf 68727664902236)) (node (lf 17593863946248) (lf 69823216672815) (lf 53332690034775) (lf 3244321)) (node (lf 14966579355) (lf 1630279) (lf 468429893160960036) (lf 10200743943))) (node (node (node (lf 110511187370117) (lf 138550008840236) (lf 110511187370117) (lf 110511187370117)) (lf 15637733541) (lf 123709085556937) (lf 69826438324327)) (node (node (lf 46730922074131) (lf 15034081376) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 1794139) (lf 140754603065534)) (node (lf 7969822190145161576584) (lf 17114325167) (lf 140202699612319) (lf 3309885)) (node (lf 53330676293657) (lf 360328107062231048) (lf 130857454854342) (lf 1105999)))) (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 8264866511433774596240) (lf 876635) (lf 15638241481)) (node (node (lf 647185) (lf 116561118134336) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 51132995624981) (lf 141303419347177)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 106115288719513) (lf 68725718556749) (lf 3187075)) (node (lf 86322065875085) (lf 581699) (lf 141302345490593) (lf 3342667))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (lf 3020201989) (lf 6241755205) (lf 68726792429645)) (node (node (lf 2214731789) (lf 14362894422) (lf 2214731789) (lf 2214731789)) (lf 95119165653132) (lf 52232641372183) (lf 2072789)) (node (node (lf 118209782161559) (lf 16913399932) (lf 118209782161559) (lf 118209782161559)) (lf 8389140509) (lf 123709890863261) (lf 3260687)) (node (lf 2080595991) (lf 125907840344261) (lf 6778806307) (lf 3228009))) (node (node (node (lf 1122439) (lf 105564659515436) (lf 1122439) (lf 1122439)) (lf 56628540203047) (lf 647239) (lf 132507057627309)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 123709622509769) (lf 140754468831452)) (node (lf 119307280507029) (lf 12953575607) (lf 69825498701855) (lf 3309861)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 130307497435301) (lf 11543085063))) (node (node (node (lf 13490069641) (lf 13087719478) (lf 13490069641) (lf 13490069641)) (lf 12416491657) (lf 132505178579089) (lf 13503584176538449985582)) (node (node (lf 46731190542357) (lf 15436734566) (lf 46731190542357) (lf 46731190542357)) (lf 3355738132) (lf 14967087323) (lf 141304359002353)) (node (lf 87421711769747) (lf 9371810785588483047582) (lf 9371950412022486253726) (lf 3277119)) (node (lf 88521357631641) (lf 119310502125765) (lf 1071984270166769830) (lf 14362001415)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 1794253) (lf 8255283307)) (node (node (lf 9961593105864873607174) (lf 126456722931776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15771984035) (lf 50583239802900) (lf 1085498367919587536)) (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 12819194011) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 121506840682637) (lf 1630403) (lf 123709890896033) (lf 3277139))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (lf 10773348923200854310916) (lf 14027432133) (lf 13429788191944845393964)) (node (node (lf 5435957257) (lf 15302418532) (lf 5435957257) (lf 5435957257)) (lf 1062944631225090188) (lf 51682885550102) (lf 8389615723)) (node (lf 118209782210711) (lf 8388976669) (lf 139103053717661) (lf 3227927)) (node (lf 6375858207) (lf 125907571875973) (lf 59930162520101) (lf 3211631))) (node (node (node (lf 1122313) (lf 11543371820) (lf 1122313) (lf 1122313)) (lf 12282290339) (lf 1695943) (lf 139104127393965)) (node (node (lf 5570224147) (lf 16107765832) (lf 5570224147) (lf 5570224147)) (lf 1071961176664260774) (lf 123709622493337) (lf 69827243532351)) (node (lf 101715094446217) (lf 106115691372719) (lf 105785658223678075989245982) (lf 3326247)) (node (lf 53330676293663) (lf 8486466157489704943750) (lf 61029808365639) (lf 12885426183))) (node (node (node (lf 86321394720901) (lf 116560447045686) (lf 86321394720901) (lf 86321394720901)) (lf 127555698213028) (lf 132506252353681) (lf 140203907735783)) (node (node (lf 5704491029) (lf 16913129596) (lf 5704491029) (lf 5704491029)) (lf 34638307581975) (lf 1810525) (lf 141304358904001)) (node (lf 120407194820755) (lf 106115691389089) (lf 53332689952801) (lf 3195205)) (node (lf 123705863954585) (lf 128107668971721) (lf 57731273498697) (lf 15301640199)))) (node (node (node (node (lf 1597603) (lf 117657945423896) (lf 1597603) (lf 1597603)) (lf 11208532131) (lf 1794243) (lf 4501501009324950700074)) (node (node (lf 1695889) (lf 13422362691) (lf 1695889) (lf 1695889)) (lf 3288703013) (lf 121510599237781) (lf 1007715)) (node (node (lf 84022336846697872777953286) (lf 139653010145376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12752076954) (lf 123709890977949) (lf 3326211)) (node (lf 990879889489084556) (lf 55531042054213) (lf 9445746397716005191888) (lf 3244381))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (lf 11611185285) (lf 15906480325) (lf 139104127639781)) (node (node (lf 2951695242168969035784) (lf 1966275) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719399) (lf 999917878962077846) (lf 2072701)) (node (lf 18143619768341) (lf 35738356211743) (lf 9298167940976811344028) (lf 3195163)) (node (lf 12819112095) (lf 8412670172896167502018) (lf 57731139018789) (lf 3342703))) (node (node (node (lf 9740205138888510980100) (lf 123156845821996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15503646887) (lf 53331750395977) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 14228774996) (lf 10403111059) (lf 10403111059)) (lf 450611) (lf 1008925627905638552) (lf 69827176415294)) (node (lf 6789122479188201341064) (lf 140200686117023) (lf 140202833862871) (lf 3326257)) (node (lf 53328528777233) (lf 40136939708425) (lf 495453140528414758) (lf 1597575))) (node (node (node (lf 112711552868493) (lf 16107618358) (lf 112711552868493) (lf 112711552868493)) (lf 127555698196616) (lf 6107603027) (lf 140203773485231)) (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (lf 34088551759894) (lf 68725718605909) (lf 141304224555201)) (node (lf 1286173) (lf 106115624272032) (lf 53332622934048) (lf 3227975)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 132506789404901) (lf 1966087))))) (node (node (node (node (node (lf 286725) (lf 17046757502) (lf 286725) (lf 286725)) (lf 123705863905425) (lf 876621) (lf 15638257865)) (node (node (lf 918828891648401540) (lf 109964048269376) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745468587) (lf 102157552558725185994768402) (lf 132507192107241)) (node (node (lf 702645114753925252) (lf 139652204838996) (lf 702645114753925252) (lf 702645114753925252)) (lf 101167352037526) (lf 68725987057741) (lf 1157564758318907584)) (node (lf 88521223397525) (lf 140750441873568) (lf 123710025212065) (lf 3244363))) (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 3020202019) (lf 5436448837) (lf 1941613)) (node (node (lf 1695919) (lf 14227767363) (lf 1695919) (lf 1695919)) (lf 130303739125925) (lf 52232641470535) (lf 679987)) (node (node (lf 118207768879251) (lf 16108011622) (lf 118207768879251) (lf 118207768879251)) (lf 1024065) (lf 139103322218709) (lf 3162383)) (node (lf 2214846487) (lf 97926090784102505085681668) (lf 9445746396616225063072) (lf 3244383))) (node (node (node (lf 188423) (lf 138548935098396) (lf 188423) (lf 188423)) (lf 1368103) (lf 8707854109071898083468) (lf 132507057823917)) (node (node (lf 14026940553) (lf 13422420040) (lf 14026940553) (lf 14026940553)) (lf 4058562945784431853606) (lf 123709622509781) (lf 17249050861)) (node (lf 17593863929864) (lf 69823216672799) (lf 69825498701915) (lf 3277089)) (node (lf 12819095703) (lf 56630687899719) (lf 486444291670442020) (lf 10201653272))) (node (node (node (lf 13490004101) (lf 139649520484396) (lf 13490004101) (lf 13490004101)) (lf 12416508041) (lf 132505178579145) (lf 69826438324271)) (node (node (lf 46731190509587) (lf 15301640271) (lf 46731190509587) (lf 46731190509587)) (lf 417829) (lf 6376104027) (lf 140754602934462)) (node (lf 7969822190145161560200) (lf 17114325151) (lf 140202699579551) (lf 3326269)) (node (lf 53330676293649) (lf 468414498119122952) (lf 130857454854310) (lf 1695879)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 8265006124671624773784) (lf 12175328519692063703106) (lf 16175145161)) (node (node (lf 385055) (lf 117660629778496) (lf 385055) (lf 385055)) (lf 15772000427) (lf 46734814781461) (lf 141303419347153)) (node (node (lf 30238247673875) (lf 16107880534) (lf 30238247673875) (lf 30238247673875)) (lf 12416639129) (lf 51132995575837) (lf 3195139)) (node (lf 121506572230805) (lf 680003) (lf 123709890961617) (lf 3178833))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (lf 6778363941) (lf 7315497029) (lf 68726792429613)) (node (node (lf 5435957261) (lf 15033172035) (lf 5435957261) (lf 5435957261)) (lf 129753983303844) (lf 51682885648454) (lf 1876181)) (node (node (lf 100615985488019) (lf 17047617662) (lf 100615985488019) (lf 100615985488019)) (lf 368669) (lf 139103322218653) (lf 3293455)) (node (lf 6375596059) (lf 112713432342661) (lf 1876069) (lf 3178861))) (node (node (node (lf 1237127) (lf 11543273516) (lf 1237127) (lf 1237127)) (lf 10846928735012479320070) (lf 778319) (lf 139104127590605)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 123709622509721) (lf 2089087)) (node (lf 88520954929289) (lf 12953575599) (lf 69825364451415) (lf 3211559)) (node (lf 18144022470681) (lf 127008023060679) (lf 1062977070777794724) (lf 11543830572))) (node (node (node (lf 13490135177) (lf 109963377180726) (lf 13490135177) (lf 13490135177)) (lf 15637880997) (lf 132506252353737) (lf 132507192090855)) (node (node (lf 1677893637) (lf 1966159) (lf 1677893637) (lf 1677893637)) (lf 1499191) (lf 14832853147) (lf 141304359002337)) (node (lf 10671595675) (lf 1581121) (lf 1843297) (lf 3326271)) (node (lf 106113677910173) (lf 114912455614601) (lf 130857387475110) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 10201194520) (lf 1335431) (lf 1335431)) (lf 2617548835) (lf 1925325) (lf 7449960547)) (node (node (lf 1187975) (lf 16107700288) (lf 1187975) (lf 1187975)) (lf 1053937981860438178) (lf 46734747664404) (lf 1153054011731837136)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 12752076954) (lf 105181121517887267174711324) (lf 3260675)) (node (lf 121506572181645) (lf 1613893) (lf 141302345474209) (lf 3342675))) (node (node (node (lf 10000375941) (lf 10469629980) (lf 10000375941) (lf 10000375941)) (lf 11611185315) (lf 14832771277) (lf 132507057873125)) (node (node (lf 3288604689) (lf 15435874371) (lf 3288604689) (lf 3288604689)) (lf 129753983254668) (lf 122610110881943) (lf 8389615707)) (node (lf 6715326495144419672198) (lf 1423205656265326620) (lf 139103053652125) (lf 3277079)) (node (lf 3468267126628559306774) (lf 125908377247941) (lf 55531981545509) (lf 3244399))) (node (node (node (lf 40133852209157) (lf 13892943916) (lf 40133852209157) (lf 40133852209157)) (lf 15503515811) (lf 1827023) (lf 9298240007368016167116)) (node (node (lf 3025491222364862709779) (lf 138551887888456) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416605713) (lf 119311307448473) (lf 69826438225983)) (node (lf 119309428007061) (lf 106115691372703) (lf 123710025195735) (lf 3195179)) (node (lf 18143888220177) (lf 1646665) (lf 61029808365607) (lf 12886007872))) (node (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 127554490237064) (lf 8265082710607389065360) (lf 132507192058031)) (node (node (lf 5704425477) (lf 17046683727) (lf 5704425477) (lf 5704425477)) (lf 34088551858214) (lf 53332555817045) (lf 141304358772929)) (node (lf 14698143899) (lf 141300197744825) (lf 53332555735073) (lf 3227973)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 7047274569) (lf 15301927012)))) (node (node (node (node (lf 873787397950718084) (lf 123155503644696) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476967587) (lf 1925315) (lf 16040960235)) (node (node (lf 1302663) (lf 13423370312) (lf 1302663) (lf 1302663)) (lf 3020201997) (lf 14564368581) (lf 1007699)) (node (node (lf 84023517438318590189256710) (lf 126459138850916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1392794) (lf 139103053766869) (lf 3350935)) (node (lf 990878240020267148) (lf 46734143692805) (lf 8302034753247350751392) (lf 3277149))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 15369347237) (lf 13758931085) (lf 130307900350637)) (node (node (lf 9731940489) (lf 16912449603) (lf 9731940489) (lf 9731940489)) (lf 7449485359) (lf 122060287959190) (lf 8389615725)) (node (lf 18143619751945) (lf 69823350956087) (lf 9298154428528259072156) (lf 3277083)) (node (lf 14966595743) (lf 7822338331541218279556) (lf 59930162274341) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 125355869110316) (lf 84122371432581) (lf 84122371432581)) (lf 8486322024707295297670) (lf 53331750395921) (lf 9298226494919463764140)) (node (node (lf 84672462880915) (lf 14362001487) (lf 84672462880915) (lf 84672462880915)) (lf 417827) (lf 977398781112287384) (lf 69826371108926)) (node (lf 7969714099905612644488) (lf 12819292335) (lf 140202833862815) (lf 3178813)) (node (lf 53330676293661) (lf 57729796874311) (lf 468430992672604198) (lf 13422362631))) (node (node (node (lf 95118293049477) (lf 138550679928886) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 5704933395) (lf 140203773452463)) (node (node (lf 86321931657349) (lf 125358553464916) (lf 86321931657349) (lf 86321931657349)) (lf 105015642742935) (lf 51133398294557) (lf 141303419248833)) (node (lf 6241361947) (lf 140750441922744) (lf 53332622835744) (lf 3260743)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 128108608659657) (lf 1966215))))) (node (node (node (node (node (lf 286739) (lf 85772107743256) (lf 286739) (lf 286739)) (lf 123708011454617) (lf 745551) (lf 132506789388489)) (node (node (lf 918828892453707908) (lf 12885549120) (lf 918828892453707908) (lf 918828892453707908)) (lf 129204361732267) (lf 1744981) (lf 132507192107217)) (node (node (lf 954846693886673028) (lf 123159664394326) (lf 954846693886673028) (lf 954846693886673028)) (lf 104465886920854) (lf 53332555702301) (lf 1157563658807279808)) (node (lf 88521223397517) (lf 1597507) (lf 123710025179297) (lf 3260747))) (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 6241787981) (lf 68726792478821)) (node (node (lf 927837191354318982) (lf 14228676692) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125901) (lf 52232641470487) (lf 67076786634802)) (node (node (lf 100615985504407) (lf 138553901154406) (lf 100615985504407) (lf 100615985504407)) (lf 4362444829) (lf 123709890928797) (lf 3211535)) (node (lf 4228128799) (lf 97926681079912863791333380) (lf 6913040483) (lf 3277151))) (node (node (node (lf 319495) (lf 139648446742556) (lf 319495) (lf 319495)) (lf 30239724199971) (lf 1695823) (lf 139104396091597)) (node (node (lf 14027071633) (lf 13893173320) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 119311441764553) (lf 141304224653533)) (node (lf 84122774184073) (lf 11732417495893667069982) (lf 69825498701911) (lf 3178789)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 486445941139210276) (lf 10469212167))) (node (node (node (lf 10268844169) (lf 105565330604086) (lf 10268844169) (lf 10268844169)) (lf 15637880999) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 5704425491) (lf 15302516836) (lf 5704425491) (lf 5704425491)) (lf 417813) (lf 6241869907) (lf 1153061708313116862)) (node (lf 1269787) (lf 140200551833775) (lf 8265145767599913156766) (lf 3211583)) (node (lf 87045020344130017658339344) (lf 468418346611163144) (lf 1071984270166769830) (lf 14227767303)))) (node (node (node (node (lf 1335429) (lf 10201096216) (lf 1335429) (lf 1335429)) (lf 8265006124671624741008) (lf 1695949) (lf 1925227)) (node (node (lf 647199) (lf 123158187999296) (lf 647199) (lf 647199)) (lf 11745452195) (lf 51132995510293) (lf 9445818464107210014928)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 12953526425) (lf 68725718556701) (lf 3219847)) (node (lf 121506572230797) (lf 811075) (lf 141302345474265) (lf 3342673))) (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (lf 55528357404677) (lf 7315628109) (lf 59930162339885)) (node (node (lf 2214731785) (lf 15033983072) (lf 2214731785) (lf 2214731785)) (lf 1062944631225090188) (lf 51682885648406) (lf 16913301716)) (node (node (lf 118208171532435) (lf 139654889193596) (lf 118208171532435) (lf 118208171532435)) (lf 1024045) (lf 139103053717709) (lf 3326223)) (node (lf 4228112407) (lf 125908377215173) (lf 57731139264549) (lf 3244397))) (node (node (node (lf 1368199) (lf 13087637548) (lf 1368199) (lf 1368199)) (lf 10847144907794593103878) (lf 909391) (lf 139104127590573)) (node (node (lf 5570207763) (lf 125357748158536) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 119311441666201) (lf 69827243663455)) (node (lf 119307817394327) (lf 12953575583) (lf 69825364418591) (lf 3227943)) (node (lf 35736342749209) (lf 7896134315035445444742) (lf 1892455) (lf 12214255623))) (node (node (node (lf 7379382255801213173892) (lf 12214460470) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15637880969) (lf 123709085524113) (lf 140203907735787)) (node (node (lf 5704458261) (lf 1966287) (lf 5704458261) (lf 5704458261)) (lf 34638307680279) (lf 14967070875) (lf 141304359002305)) (node (lf 10537361555) (lf 4362592289) (lf 53332690051153) (lf 3350935)) (node (lf 123705863954589) (lf 128107668906183) (lf 1908841) (lf 15033171975)))) (node (node (node (node (lf 1335443) (lf 13892780056) (lf 1335443) (lf 1335443)) (lf 6644080675) (lf 1794255) (lf 8255299691)) (node (node (lf 1302673) (lf 138551351017536) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 50583239688212) (lf 1153054011731804368)) (node (node (lf 47832446984211) (lf 16107962464) (lf 47832446984211) (lf 47832446984211)) (lf 1556650) (lf 123709890978005) (lf 3285391)) (node (lf 720662262378037388) (lf 46734412161093) (lf 123709622460577) (lf 3178845))) (node (node (node (lf 11074117765) (lf 13892812828) (lf 11074117765) (lf 11074117765)) (lf 15369281699) (lf 15906513101) (lf 139104396091627)) (node (node (lf 5436088337) (lf 15436636262) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 122609976533143) (lf 8523833451)) (node (lf 7896026205551422750854) (lf 1564735) (lf 9298167940976811344076) (lf 3326231)) (node (lf 10805829787) (lf 117111747289221) (lf 59930430971973) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 116559775957036) (lf 40133852274697) (lf 40133852274697)) (lf 12282355879) (lf 1958095) (lf 9298240007368016167084)) (node (node (lf 10134659219) (lf 139651399532616) (lf 10134659219) (lf 10134659219)) (lf 1369121227842879504) (lf 123709622395033) (lf 69827176546398)) (node (lf 119309428072601) (lf 140200686117047) (lf 140202833862875) (lf 3244331)) (node (lf 35736342732825) (lf 44535120453701) (lf 61029808136231) (lf 1597447))) (node (node (node (lf 95118293082253) (lf 125356540198966) (lf 95118293082253) (lf 95118293082253)) (lf 1044936279761125512) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 86321931657363) (lf 17047347326) (lf 86321931657363) (lf 86321931657363)) (lf 34088551858198) (lf 68725987057755) (lf 141304224686305)) (node (lf 14698111123) (lf 141300197744801) (lf 53332622934096) (lf 3260741)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 7047258185) (lf 15435874311)))) (node (node (node (node (lf 1089541) (lf 125354526933016) (lf 1089541) (lf 1089541)) (lf 11476983971) (lf 1925339) (lf 15906726059)) (node (node (lf 1433735) (lf 1695811) (lf 1433735) (lf 1433735)) (lf 7315234853) (lf 14564368533) (lf 1007667)) (node (node (lf 84023517546408279781031942) (lf 16107995236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12752076954) (lf 121510733455517) (lf 3178761)) (node (lf 990879889489035404) (lf 55530236715013) (lf 9445746397716005191840) (lf 3342685))) (node (node (node (lf 7231862348606289805445) (lf 125354795368476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369281669) (lf 15906611405) (lf 139104127639725)) (node (node (lf 10805715085) (lf 16913031292) (lf 10805715085) (lf 10805715085)) (lf 4228243495) (lf 118761685827734) (lf 8389615709)) (node (lf 17593863946260) (lf 69823350956079) (lf 9298167940976408625308) (lf 3326235)) (node (lf 10671579287) (lf 8412634141899923931268) (lf 486445941139456068) (lf 3187075))) (node (node (node (lf 9731907717) (lf 126455380754476) (lf 9731907717) (lf 9731907717)) (lf 12416508069) (lf 53331750363153) (lf 9298240007367613317292)) (node (node (lf 1220629) (lf 14362992726) (lf 1220629) (lf 1220629)) (lf 417811) (lf 1008925627905540248) (lf 572024230268092478)) (node (lf 7969822190145161576596) (lf 12819292319) (lf 140202699612375) (lf 3244349)) (node (lf 35736342700049) (lf 44535120437257) (lf 131407277777095) (lf 13422878792))) (node (node (node (lf 112710479093893) (lf 139650191573046) (lf 112710479093893) (lf 112710479093893)) (lf 58827026554915) (lf 6107619411) (lf 8855513644349823500462)) (node (node (lf 117108525703317) (lf 126458065109076) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552431766) (lf 53332555767885) (lf 1157564759124345056)) (node (lf 2214830101) (lf 1153027620231119008) (lf 53332488618016) (lf 3342663)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 15638257893) (lf 16912449543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94568200896536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454609) (lf 876623) (lf 16175145189)) (node (node (lf 253969) (lf 13893107776) (lf 253969) (lf 253969)) (lf 11611234467) (lf 51132995625029) (lf 141303419363537)) (node (node (lf 954848892909928580) (lf 125358687682646) (lf 954848892909928580) (lf 954848892909928580)) (lf 12953526455) (lf 68725987057693) (lf 3162371)) (node (lf 121506840682651) (lf 565315) (lf 123710025113761) (lf 3293515))) (node (node (node (lf 4630683653) (lf 94568469331996) (lf 4630683653) (lf 4630683653)) (lf 6778298403) (lf 7315529805) (lf 59930565189677)) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 130303739076749) (lf 47834326425623) (lf 2072805)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 8389140525) (lf 139103322218701) (lf 3244303)) (node (lf 6375612447) (lf 117111747322053) (lf 7181475939) (lf 3318163))) (node (node (node (lf 581639) (lf 100067101294636) (lf 581639) (lf 581639)) (lf 56628540137507) (lf 663631) (lf 139104396091565)) (node (node (lf 936836693155217544) (lf 116561655005256) (lf 936836693155217544) (lf 936836693155217544)) (lf 12819226795) (lf 119311441764505) (lf 16980484317)) (node (lf 101715094462613) (lf 11732696719620923834398) (lf 53332690001951) (lf 3227941)) (node (lf 14966841503) (lf 98531217785703672605851654) (lf 15638241445) (lf 10470088732))) (node (node (node (lf 110511187435657) (lf 12214362166) (lf 110511187435657) (lf 110511187435657)) (lf 15637733513) (lf 123709085556881) (lf 13503516619794991923246)) (node (node (lf 1946361877) (lf 15435874383) (lf 1946361877) (lf 1946361877)) (lf 303125) (lf 6376087635) (lf 140203706269886)) (node (lf 1270064574955225115) (lf 140200551833759) (lf 9371954918371161129118) (lf 3244351)) (node (lf 87046201075363972919820304) (lf 468418346611146760) (lf 127558852591782) (lf 14228185172)))) (node (node (node (node (lf 1597573) (lf 13087473688) (lf 1597573) (lf 1597573)) (lf 8265006124671490523280) (lf 1679555) (lf 7449976939)) (node (node (lf 647215) (lf 125357211287616) (lf 647215) (lf 647215)) (lf 15772016811) (lf 50583239802948) (lf 1153054011731837160)) (node (node (lf 30238650343447) (lf 139652339056726) (lf 30238650343447) (lf 30238650343447)) (lf 105565532897432) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 121506840682645) (lf 1614019) (lf 141302345474257) (lf 3227987))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (lf 6778298373) (lf 3984911095072614285324) (lf 13429720636300764741676)) (node (node (lf 3288473609) (lf 15301640259) (lf 3288473609) (lf 3288473609)) (lf 129753983303820) (lf 47834259308566) (lf 8523849851)) (node (lf 118209782145171) (lf 1024029) (lf 121510330736797) (lf 3211543)) (node (lf 6375596055) (lf 117111478853765) (lf 59930162520133) (lf 3309933))) (node (node (node (lf 1630343) (lf 109962706092076) (lf 1630343) (lf 1630343)) (lf 11745419427) (lf 1712335) (lf 130307497500845)) (node (node (lf 1812127763) (lf 126457259802696) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 123709622493385) (lf 69827243663423)) (node (lf 119307280507017) (lf 17114341567) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 53328528793625) (lf 8486430125394151096454) (lf 61029942616135) (lf 12214919222))) (node (node (node (lf 1155085) (lf 13893025846) (lf 1155085) (lf 1155085)) (lf 101166211170440) (lf 132505178546321) (lf 132507192090799)) (node (node (lf 46731190509573) (lf 16912449615) (lf 46731190509573) (lf 46731190509573)) (lf 30239992635415) (lf 122060556427418) (lf 141304358904033)) (node (lf 14698127515) (lf 35738289045536) (lf 53332690051105) (lf 3178821)) (node (lf 106113677910169) (lf 128107668906181) (lf 7047274597) (lf 15033491552)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 3615787041520735256611) (lf 1925327) (lf 7449960491)) (node (node (lf 1433745) (lf 139650862661696) (lf 1433745) (lf 1433745)) (lf 7315234859) (lf 14832836821) (lf 1153054011597586640)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 1556634) (lf 139103322218715) (lf 3293443)) (node (lf 990879889489084564) (lf 55530505183301) (lf 141302345441441) (lf 3195229))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 14832738501) (lf 132507057873069)) (node (node (lf 5436219409) (lf 1966147) (lf 5436219409) (lf 5436219409)) (lf 3288719403) (lf 122060287959238) (lf 8523833435)) (node (lf 1253401) (lf 35738356211759) (lf 8265136760400524181660) (lf 3162395)) (node (lf 10805829783) (lf 125908377182341) (lf 59930430971941) (lf 3309935))) (node (node (node (lf 9739988966106397196292) (lf 117659287601196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15503581351) (lf 1712209) (lf 8855504637150434525356)) (node (node (lf 10403094675) (lf 14227767375) (lf 10403094675) (lf 10403094675)) (lf 1369129474381414416) (lf 1008925627905638600) (lf 69827176546366)) (node (lf 119309428007049) (lf 140200686117039) (lf 123710025195679) (lf 3178801)) (node (lf 53328528777241) (lf 57729259987013) (lf 495453140528414790) (lf 1105987))) (node (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 127555698213000) (lf 5839167571) (lf 131407411994799)) (node (node (lf 117108257235091) (lf 117661971955796) (lf 117108257235091) (lf 117108257235091)) (lf 30239925518358) (lf 53332555816989) (lf 141304224686273)) (node (lf 981871590655615122) (lf 141300197695649) (lf 436900847076114464) (lf 3211591)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 1621353597059760200) (lf 15436144742)))) (node (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (lf 93469629776035) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 1433759) (lf 1597519) (lf 1433759) (lf 1433759)) (lf 3984712917445207425036) (lf 990910679573102740) (lf 811091)) (node (node (lf 87421443301523) (lf 138553766936676) (lf 87421443301523) (lf 87421443301523)) (lf 532525) (lf 139103053766813) (lf 3211529)) (node (lf 1302559) (lf 55531042086981) (lf 9445746397716005126304) (lf 3162463))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 125905692565637) (lf 14832738445) (lf 139104396091621)) (node (node (lf 14026940557) (lf 17046683715) (lf 14026940557) (lf 14026940557)) (lf 7449468967) (lf 999917878962077846) (lf 8389501021)) (node (lf 13745371906056) (lf 69823350956063) (lf 1826911) (lf 3178785)) (node (lf 12819095707) (lf 8412670172895966150788) (lf 486445941139456036) (lf 3219847))) (node (node (node (lf 10268778629) (lf 16107536428) (lf 10268778629) (lf 10268778629)) (lf 11208532105) (lf 12396576851988690042896) (lf 1957999)) (node (node (lf 1677893651) (lf 15033172047) (lf 1677893651) (lf 1677893651)) (lf 3691405347) (lf 1008925627771322520) (lf 140754603065566)) (node (lf 7969822186296669536392) (lf 17114325175) (lf 122610245099679) (lf 3277117)) (node (lf 53328528744465) (lf 468418346611163204) (lf 131407143297191) (lf 1695751))) (node (node (node (lf 112711552966797) (lf 12885450816) (lf 112711552966797) (lf 112711552966797)) (lf 1342097980676988962) (lf 5839151123) (lf 9372026984762365821102)) (node (node (lf 117108257235077) (lf 16107864148) (lf 117108257235077) (lf 117108257235077)) (lf 104465954168998) (lf 68725987057749) (lf 1157564759124345024)) (node (lf 6241394717) (lf 140750441922720) (lf 123710025212121) (lf 3162443)) (node (lf 123708011454621) (lf 647245) (lf 132506789404873) (lf 16912539772))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24be48e85ef1245 0x24c627b85410af1 0x24ce25686a305e9 0x24d608b85470672) (w 0x24de28f8533083d 0x6a49cc113095d 0x96413b493b8836 0x19d4370493d8c02)) (q (w 0x25060ff837e927f 0x250e0fe81ed0149 0x1d5a4a2c311055d 0x24416a87230f7a) (w 0x1c38d8718928f 0x9e410c825a8e33 0x8041c1494984ee 0x1c3c3dd87829297))) (q (q (w 0xe7c4a6c0070816 0x254616c82e8929f 0x1c3a4a9c10905e9 0x1c92387c0070e22) (w 0x1c048870b0f7e 0x9e406186968e23 0xd8c05249558c0e 0x1c9404880a712af)) (q (w 0x8bc003870b0e1a 0x230c44c87db0b7e 0x18c2386c7dd118a 0x1c1c21687090f56) (w 0x8bc2dd8007091e 0x24dc41849598456 0x256417480f10d92 0x91c38686230c22)))) (q (q (q (w 0x1a9408a81170492 0x1f6c23b82f505e6 0x1ae4462889b1132 0xb642f785a5066a) (w 0x23244a984c08c23 0x19b433a82d90c22 0x1f74462889b079e 0x233c19a86a9118e)) (q (w 0x1a9c46686df0ce2 0x1d415946118dc6 0x18441af886a8e1b 0x19413b46118dc6) (w 0x2940328948926f 0x2924a4c30d06b2 0x96a4a9c1f3040e 0xc8c4414959843a))) (q (q (w 0x184446986e3069e 0x256e03a80c68c23 0x1cb24aec5070af1 0x1b0238dc0910e36) (w 0x5ac18b472d89e2 0x1c8c3de871c92bf 0xe024b0c09100b2 0xd544a4496383de)) (q (w 0x259610180a49293 0x259e2948519083d 0x179a4b4c1bf09dd 0x14fc36a496b84b2) (w 0x25be2a2857892db 0x6f60de80d90265 0x15e24b8c5fd0bc5 0x1e020edc50103b6))))) (q (q (q (q (w 0x24420587250f7e 0x25d60e0817692e7 0x5824bbc6f90b45 0x2924bcc4d5040a) (w 0x17024bdc7e711b2 0xfea4bec5a50bde 0x229400d497f88d6 0x2606186826e914b)) (q (w 0x12523a9c7bf0ea5 0x3dc0af49838a02 0x1824139498589a6 0x1efc39c49878476) (w 0x11ac37d86968e73 0x124a4c5c6431313 0x8140ad498d88ee 0xfe421883be931f))) (q (q (w 0xd3c371499187f6 0x26561a783169327 0x9e413b82190481 0x266612a8276932f) (w 0xbf24cdc35105f9 0x9544cd499d84a2 0x267e1a680a49337 0x113c22883bf07ed)) (q (w 0xbca4d0c40d1142 0xe441fc49a385b2 0x269e00d89a5871e 0x224a4d4c3550dc1) (w 0x94418149ab8c16 0x26be4be888e935b 0x26c61c181b906f5 0x1dea4d9c3cb0979)))) (q (q (q (w 0x19c4370477b8f6a 0x26de277841e936b 0x1a5a4dcc25904e9 0xb1c05249bb8c8e) (w 0x26fe19a8316937b 0x21824e0c23b04f1 0x208a4e1c31f0646 0x95405249c58646)) (q (w 0x27261a48300938f 0x86613b821904f1 0x272e1ab83590149 0x273623584d50b45) (w 0xbf24e7c52b03f2 0xc024e8c25506b6 0x6e44de49d386be 0x6d44dec3170636))) (q (q (w 0x275e2a286d893ab 0x267a4ecc9831201 0xd74180499f8696 0x27760b7841e93b7) (w 0xc6a4efc1f902b5 0x13fc24a49e1850e 0x2796119826e93c7 0x1b8a4f3c16b0149)) (q (w 0x27ae37589e98ab2 0x22424abc36112ad 0xa940cc49ed8c06 0x27c61ad831493df) (w 0x36a4f9c7810815 0xa0c05249f582da 0x27e61e584c093ef 0xde44fdc2cb04ed)))))) (q (q (q (q (q (w 0x279e14189e693fb 0xc5a4f8c28313e1 0x2944ffc16b06ba 0x198436a4a0193e2) (w 0x281626a89de9407 0x281e0fb81f91119 0x2802504c6750d29 0x1a7436c4a0b80ea)) (q (w 0xac05d806c941b 0xae13882730616 0x283e1f180b107bd 0x159a508c4770959) (w 0x16f2509c1c109da 0xdba50ac60f0c26 0x83a057c0af015a 0xc52105c20b012a))) (q (q (w 0x186c33f82cf0592 0xf4430183cc841f 0x28663df870a942f 0x45412482470e21) (w 0x16fa50dc2f505e6 0x1dfc2054a1d8b4a 0x11bc05247098e12 0x28861868380943f)) (q (w 0x178a511c60b0d2d 0x289e3388a2584b2 0x18603083af07f1 0x1782514c553096d) (w 0x18d43464a2b8cd6 0x6a517c66d145b 0x1da211bc23f046e 0x28823b4c7290f6a)))) (q (q (q (w 0x187420f4a318402 0xd2418b4a33887a 0x10c02282f6946b 0x28e62fe8270946f) (w 0x17ee1e585fb0bcd 0x259251dc1290605 0xa2c158496583e2 0x28fe34c85be947b)) (q (w 0xaca520c1090279 0x90c2ed4a4380fe 0x102c38a8784948b 0x24aa3c2c79b0e2b) (w 0xbfa523c9190dea 0x52c1374a4984a2 0x293607682e89497 0x293e094830b0601))) (q (q (w 0x1252528c0ed0925 0xcd417f4a538726 0x295e1cc849494ab 0x124a52cc3991319) (w 0x295a52dc5c10d3e 0x297e0788a5d8a02 0x4f2530c1e10279 0x4a425e4a638ade)) (q (w 0x299e2d285bc94cb 0x102a534c477091d 0x4bc18147838f06 0x29b619a830094d7) (w 0x1242537c6f71255 0x182c4954a7188ee 0x29d612c82fe94e7 0x25f253bc6511485))))) (q (q (q (q (w 0x16942eb4a798456 0x1c96392809094f7 0x15f253ec65f0d25 0x12a41f24a7f83ae) (w 0x2a061e185da8953 0x1302541c11305e9 0x1a8c2484a858a7e 0xe645334a8785d2)) (q (w 0x43c085871094cf 0x2a2e34d84909513 0x1242546c3cb0bc1 0x1ac1fc4a8f89fe) (w 0x2a4e1cc84929523 0x9ba520ca411335 0xba40288a958442 0x3b40a14a978286))) (q (q (w 0x2940dc83009533 0x11741f24a9b93a2 0x2a7e16c82f6953b 0x225a3c4c7890815) (w 0xc1c4cd4aa18646 0x2a8e33885e09337 0x2a3c36082e7147d 0x42c09f4aa589fe)) (q (w 0x2aa60358276954f 0x2aae07680f103c9 0x1dca556c33505e5 0x1c1c00347738f76) (w 0x7d40ce4aaf8f7a 0x282e5008a0b1563 0x1b62558c0751561 0x15042554ab38d5e)))) (q (q (q (w 0x17fc2f14ab588fa 0x1a413b4ab78ce2 0x95c33985e29573 0x3740b681969577) (w 0x8cc11c89510036 0xa1c10f4abd8442 0x8cc14382a8957f 0x119c145841e9583)) (q (w 0x17411c80c70552 0x2b0e03a8ac10036 0x12ea562c61f0525 0x14e2563c1090a7e) (w 0x11ca29cc53d0822 0x1a3c34986050866 0x14d229ec0a50cea 0x12ba564c40f0832))) (q (q (w 0xd3c1c04acb88ee 0x11542278694959b 0x2b460248158959f 0x29c2569c30d0705) (w 0x1940634ad581e2 0x2b6645c841e95af 0x2b6e23b83c3095d 0x58256ec1270149)) (q (w 0xd9c0524adf8252 0xe441f94ae186ca 0xd440524ae3871e 0x10cc1f9435186a6) (w 0x2b7425f4ae5886e 0x107c2c0846d0cee 0x28a457283fb151a 0x12b233bc4d50796))))))) (q (q (q (q (q (q (w 0x13a425b4add8212 0xf2c572853515cf 0x81429c4ae9899a 0x186c20f4aeb83ee) (w 0x2bb634a8697087a 0x172a577c25505fd 0x2bce1108af18c0e 0xc0417f8125138d)) (q (w 0x2bd61a48378938f 0x261c155828312b1 0x22442f7888f0476 0x2ba24c3c8490fa6) (w 0x8ec2e546778cee 0xe4c2da888f15d3 0x19dc4458477091e 0x1abc3608623130e))) (q (q (w 0x220427884850d72 0x17b442487d3110e 0x255c37345b580d6 0x10cc237853509d2) (w 0x224c338869108d6 0x2bde2f687d3110e 0x2940fa807515ad 0x1b7c1b083630d16)) (q (w 0x18dc20f84e90dce 0x221c44088930ce2 0x2bdc21e88490fa6 0x11dc24880f11056) (w 0x121435c86771116 0x1f4c443888109e2 0x19de03585ed065a 0x224c4478643130d)))) (q (q (q (w 0x225c33b88910bde 0xcb4424806b0b6a 0x1b0431185ca8b6b 0x16e434d8393111e) (w 0x254424884950442 0x13c42da880b01da 0x12422dac8650bda 0x1a6434d85bf05ce)) (q (w 0x19de31184f10d82 0x224a4c3c2431559 0x212433b888f0c86 0x48c25d4677865a) (w 0x222c14384cd0036 0xec424784770636 0x220411d85cb0726 0x122c2e04aad8fa6))) (q (q (w 0x16bc352448b8d3e 0x2a9424786bb15ef 0x2ab2552c2e70916 0x10dc29a84eb09d2) (w 0x1214278823b0b96 0x2be634d86c0955b 0x254424a84910b76 0x1252552c2d9154a)) (q (w 0x2ab41c9880b01da 0x2a94447823b0b96 0xcb442486b9111a 0xc52556c4f10cee) (w 0xa2c17a8afb866a 0x1464502841f0212 0x220406e80f11056 0xc6a57ec2d9110e))))) (q (q (q (q (w 0xa2c1588aff831a 0x20ac2948519083e 0x22044a8832f0442 0x8e41584b01910e) (w 0x1ac57e4b0380f6 0x3b4415880b0a52 0x21245568b0101e2 0x36a33bc677065a)) (q (w 0x16d433b4aad8386 0x12da2dac9ab10ca 0x7ac1bf46778796 0x1fbc48c89cb0a7a) (w 0x2b3c4c5846f0a72 0x14f632186050d2e 0x25024d5c05107f5 0x19d43724afd869e))) (q (q (w 0x160c10389531396 0x2c163058aec9603 0x2b3a583c069018d 0x7241bf4b098c16) (w 0x214c4268b049617 0x1a52582c46b0a32 0x1f0a586c5ff0ce2 0x12c02487c7140a)) (q (w 0x2c461a7837e961f 0x3c40768b0f1602 0x20f2589c6fb01ba 0x1b041a785bb1282) (w 0x124424a832f0d36 0x14f42788b13150e 0x1ae4242856b0d96 0x14f637d8b090df6)))) (q (q (q (w 0x2c14584c32f104d 0x1eb229ec6fb0a7a 0x3cc31783a50ee6 0x1a94248842b0b5e) (w 0xdfa2d7c47714d2 0x14fc36c8b05866a 0x215c26485a11627 0x259c360860d0b5e)) (q (w 0x13c4197882703fe 0x212c23586fb07a6 0xb643578853109a 0x14f629e8863108e) (w 0x1ab21dfc38f077d 0x1ae4242860b1316 0x10fc03a853a8b5f 0x2b8c576498b818e))) (q (q (w 0x2acc401899e962b 0x19243494b17866a 0x2c6e3e3899e9633 0x65229ec5af0a79) (w 0x36405285af80ea 0x6c07a81590386 0x182c4e082391342 0x26844d188469343)) (q (w 0x1344fe8379066a 0x9dc13c82190486 0x2b2429c860b061a 0x256a4d0c6b915d6) (w 0x105429a495b88de 0x13ac18b49fd881a 0x2c7e4f382ae963b 0x2c7429a843f032a)))))) (q (q (q (q (q (w 0x14d2590c9fd0a72 0x2c8658e8b21087a 0x1ac242853d1341 0x2c8e0fd895a9343) (w 0x3b4592c22112a1 0x1343e787c304e6 0x1b02593c60b133e 0x2cae1598b298c46)) (q (w 0x2a1c24882210d36 0x2cb627880dd0326 0x7ac05282830631 0x14e44fe8b21030e) (w 0x121429c8b2d165f 0x8845434b318d72 0x9cc59ac0ed1667 0x182c598804d0f86))) (q (q (w 0x121429c8b2309e2 0x188c1594b378d72 0x2c9c59b4b398442 0x12144fe85391646) (w 0x2c8e29e89a10d72 0x16ec42d86050b95 0x1a6c1c986c10c46 0x25441108491092a)) (q (w 0x2c9e423880701da 0x268459380691645 0x12144fe899f09e2 0x2c9c59180490d72) (w 0x2cde278853d1342 0x12459b80691661 0x14f44d08b271646 0x1ed4394453d89e2)))) (q (q (q (w 0x1da63b480908e53 0xc341bc49a1868e 0x2512593caeb1647 0x6542758535087a) (w 0x14e40fd8075165a 0x267a59bc6b9090a 0x12144fe8b370ff6 0x10cc29a4b3b8d72)) (q (w 0x2cb40ca80c709d6 0x14e40fd807500d2 0x2cc259ec6b9090a 0x217c59d8b3d0ff6) (w 0x2cc619685b50a7a 0x25e40b180d5020d 0x1cc27485a106e6 0x19c063898b00ea))) (q (q (w 0x25e626a8aeb08da 0xdcc59dc10902b9 0x21bc2d082d905ea 0x267c19a8453089e) (w 0x25e426a8aeb165a 0x14ea59ec6b9090a 0x2c3a29dc40d082a 0xcbc09b8b3d165a)) (q (w 0x2c3c29d8b1a961f 0x1ae42428979065e 0x12fe1e584be8a77 0xc64311818d055d) (w 0x259c357828b0d82 0x25e627888b91256 0x1214575853b1645 0x1214593453b8d72))))) (q (q (q (q (w 0x1bcc5884b0f8d72 0x14f429d885e9637 0x2c9e034898a8a77 0x162c2c6837f133e) (w 0x2c9a59ec1ff0a32 0xa2c18a4b2788da 0xfd25a0c967167f 0xe3c1c88ae304da)) (q (w 0x25041bc858f1682 0x7fc5938b3d133e 0x121435c88ed0a32 0x2b8e07688248b1f) (w 0x884155869b1651 0x3b4543828b0922 0x1f8c593c7c312ce 0x163e278858f0fb2))) (q (q (w 0x163c59ec32f1081 0x14f4598853b10be 0x223a29dc32d0b6a 0x14f62f68607154a) (w 0x1b5c2c7c65f0d1d 0x6522dac8970e02 0x2d0603a8b31928a 0x16d41b18361014a)) (q (w 0x262a2dac7d3066a 0x2c7403285350866 0x27f42da8b219642 0xaba2dac5390fa6) (w 0x6440fa81e913ee 0x1b0431185b513ef 0x14e43e989fd09e2 0x190c57445b58d72)))) (q (q (q (w 0xe4c1cc888f1687 0x14f42da869b091e 0x121429c84f1165a 0x1cfa2dac88d0d72) (w 0x79439fc7230f7a 0x16d44494b458122 0x29409680da8b6b 0x1ec14182870036)) (q (w 0xacc1558075031a 0x14e44fe8ac9165a 0x222c31186b9090a 0x88434d84770d82) (w 0x202c0768951151e 0x2194441888d0b6a 0x4b629d84f10fa6 0xbd4052810915a1))) (q (q (w 0xcd41a6834b166e 0xb6457589fd06f2 0x1ae42428539165a 0x27f459b899e8b6b) (w 0x2c84568c6b9090a 0x121429c8b2d15d6 0xc342da4b218d72 0x16d60968b210f9e)) (q (w 0x10f452182390035 0x65429a816d1582 0x2cbc0fd8075163a 0x14e45968ac915a2) (w 0x1faa568c6b9090a 0x3b45478477097a 0x12c02787ef0f86 0x12142da84df15a2)))))))) (q (q (q (q (q (q (q (w 0x12e2096c53b025a 0x2a922dac7eb0a7e 0xf542554ad18bea 0x1cfc0484b218aea) (w 0x7ec0c78b2e8e7f 0x1941218276965f 0x267c30382f3166f 0xe0c1bc86fd066a)) (q (w 0x1f2c4fe8b47861a 0x213c568885b05b2 0x1ae4242884915d6 0x2d26196885909e2) (w 0xcb4424834f161d 0x181c42f4b0f9692 0x1a6c36086230b96 0x213c568885b151e))) (q (q (w 0x12541c989510442 0x2164423880701da 0x13c40968847161e 0x123a096c53b065a) (w 0x17d41cc8ad18916 0x6540b68237111e 0x22041108a8701ba 0x18dc44942378fa6)) (q (w 0xa2c57f82370562 0xcbc415896703f2 0x13c444088871106 0x2b4a587c12d0a76) (w 0x113c3494b498df6 0x2cc403a899f08aa 0x2bac5a44b4b86fe 0x24825a4c6b9090a)))) (q (q (q (w 0x23041cc89670c76 0x1b0434d86af091e 0x267a5a6c4f10c46 0x2bfc1574b419682) (w 0x25e25a7c9670516 0x12145758b4d1682 0x23b45968b490d72 0x12145758b1b1692)) (q (w 0x152c4b949798d72 0x25e44204b418a9a 0x2d243fd8b49065e 0x2cee59d82f492f3) (w 0x25e658789790259 0x14ec4bc8b4911a1 0xac24bccb0f025a 0x88457f869b1652))) (q (q (w 0x259c543828b0922 0x202c076832f1056 0x4b42788881110e 0xd3c5a64b0f92f2) (w 0x7fc37d8b4b1282 0x2bf63798afc9653 0x2ca445c8b4f169a 0x1f645934b29965a)) (q (w 0x23b2593c4f11652 0x172c1cc88e50c0e 0xe6436088e50c46 0x1254110869b0726) (w 0x20540768a870922 0xaa2593c4f1164e 0x259c1458aff1666 0x2314408889b01da))))) (q (q (q (q (w 0x210257fc4f1164e 0x20f431185cb0c0e 0x1a6c1c983990d82 0x2a1c24884950442) (w 0xcbc402883101da 0x14ec0968b0f15fe 0x1b9229dc4f112f2 0x5dc18b4979869e)) (q (w 0x2c3e032815895ff 0x267c36b847114f9 0x188c37d837f066a 0x2c4443186af0d82) (w 0x214c0ff87cb09e2 0x2124096885f0df6 0x1b82096c32d0a76 0x4b45844a7d8c36))) (q (q (w 0x262a096c32d0a76 0xacc00d8433005e 0x28cc0c3816d0a6a 0xc5c58e8075050e) (w 0x2b241af8a01062a 0x190c2e5453b93fa 0x121429d812c9317 0x2cc229dc7d30d72)) (q (w 0x197c03a8693018a 0xd6c1ae86d7014a 0x3b44054a33866a 0x88411b8a8713ee) (w 0x2c7429a843f1486 0x12144fe8b2d1466 0x1ae438088930fa6 0x1abc3608623025a)))) (q (q (q (w 0x8de278853b112e 0xabc2ff82c90d01 0x10cc21f8aed0d26 0x28cc58e85350826) (w 0x12144fe8ac9165a 0x8dc44186af0d72 0x1f4c27886c10c46 0x1abc35c87011126)) (q (w 0x8de096853b112e 0xde229dc2870035 0xd2459789f7860e 0x2a1a4fec6b9090a) (w 0x2cd43e14a3381da 0x13417e83091486 0x14d421e89fd0096 0x121435c8349163a))) (q (q (w 0x10f434949fd89e2 0x27f40964ac98866 0x22045a74237846e 0x22044b38637110e) (w 0x259e11b8893110e 0x27da4fec66d0dc1 0x2c9e0ff8aed8692 0x2ca6025804d05f9)) (q (w 0x4b411b8b2712cd 0x259e197882a846f 0x19d43494b27846e 0xde42c9837a965b) (w 0x1ae42428539060e 0x13418245938692 0x10fc1574b2f8096 0x4c41804b31887a)))))) (q (q (q (q (q (w 0x8dc2c98b269667 0xc241bc4237825a 0xd2435c848515d6 0x7ac52080a48b27) (w 0xc1c1bc81c903f6 0x2bae29f84b69483 0x164c40380ed1481 0x2c241a488530f96)) (q (w 0xcb409682371092 0x115c254888a825b 0x14fc2ce859f0996 0x2acc4ab8896846f) (w 0x1ac2f68883046e 0x9bc138805100ca 0xbcc17a8abd0486 0xb643e988871102))) (q (q (w 0x4b4503888d066a 0x107c31b8474846f 0x5bc188807f0556 0x54c5588197033a) (w 0x11d62ce859f09aa 0x29456180f51561 0x2acc44b83610aaa 0x2af423a853f038e)) (q (w 0xcd43e988871102 0x8dc23aca07111a 0x224a254c12d09fe 0x164e12182710a7a) (w 0x254400d80dd13e9 0x164c11082330472 0x220417982f50212 0xcd411b82d90fa6)))) (q (q (q (w 0xc4415442378952 0xb3c05245938332 0x65c239816b0d2a 0x14f4139815100d6) (w 0x90c3e98887025a 0xcd416c888d05e6 0x164c03f80751126 0x1f4c440812d157a)) (q (w 0x224a0a8c4a9046e 0x1abc36086230d26 0x29422b8897059e 0x7d40dc857d12ae) (w 0x221c44681510392 0x11d20a8c4a90fa6 0x4b411b81510ad6 0x164c06e8b2482a3))) (q (q (w 0x179211bc0751562 0x1a942e988910c02 0x220444583cd08ee 0x197c12187d3110e) (w 0x11d426584ba88eb 0x1354235859a88eb 0x1e043df87b08953 0x11d229ec40b0cce)) (q (w 0x224a23ac53f0952 0x8dc4ab44a98dde 0x221c09686b90e02 0x42423a42378fa6) (w 0xbcc17a8ab30dae 0x225c35782d9025a 0xcd443286b90dfe 0x21940a882370952))))) (q (q (q (q (w 0x7d44ab8700846f 0x221c35c823703f2 0x54643281510fa6 0x36a11bc06712b5) (w 0x5ac07a811f823e 0xa0c14380a50036 0x1d415982ab00f6 0x27bc18c44758566)) (q (w 0x192431b841f02de 0x12a455e84748953 0x1f4c4438881025a 0x6644f382a88ba7) (w 0x256e15283148dff 0x18822e9c5d31125 0x3ec29d49e78cde 0x1d455882af01ea))) (q (q (w 0x27be58f81988a77 0x14ec4f782a10629 0xa1c18a447588ea 0x281e141831493df) (w 0x174c0fa81e9014a 0x11d22e9c7d3110e 0x5442e944758952 0x1984126415190ca)) (q (w 0x1efc3a687810816 0x153c3d187a10f76 0xafc10984f90a12 0xc4414589b68953) (w 0x174e36086230556 0x14fc2e984ff0951 0x225c35786d71566 0x164c03f807512ae)))) (q (q (q (w 0xbd44a8810f0442 0x1f440968a8305e6 0x221c442887f1102 0xcd407682d90fa6) (w 0x90c54b45d39016 0x3b43c0c2d905e6 0xcd440585d30392 0x26de0b683168ba7)) (q (w 0xacc143807b0036 0x10d40634a418556 0x1874082841f005a 0x664154816f02da) (w 0x2a3a37fc6ff033a 0x2234561c4ff15f2 0xaa437f82831286 0x884520862312b6))) (q (q (w 0x2204096848512a2 0x202c07687d3110e 0x13242cc45d38ba6 0x174a57cc55908d6) (w 0x259c4328151061e 0x192431b89dc82a3 0x29403a853b0332 0x259c23a835b06ba)) (q (w 0x1f4c4438881025a 0x280223ac89302a2 0x259c3e9888703ea 0x18ba23ac47502a2) (w 0x102c3bf87bd0f56 0x1c1c3de87448a77 0x220a2e9c0070462 0x5b4082470780d6))))))) (q (q (q (q (q (q (w 0x1dfe0ce81990072 0x2943d5c0750b26 0x4b4242835b06ba 0x11d40a887d3110e) (w 0x29044ad86fe92cf 0x107c0b783128dff 0x1bfc3bf807f0542 0x4bc1804313967e)) (q (w 0x20ac4b383128eff 0x22040968485065e 0x259e23a87d3110e 0x13fc51982211655) (w 0x250c35780bd111a 0xd7c1ad8897014a 0x20ac0a887d3110e 0x6e423a880b065e))) (q (q (w 0x1abc36049dd92ce 0xf40608a009613 0x60c20f801b0872 0xa1c18b816f02da) (w 0x884520895b0552 0x1f4c44388811466 0x20ac4ee8b3f12ce 0x54423a880b065e)) (q (w 0x256e35085be88eb 0x13fc44681fd1401 0x5443e9888708ea 0x546197882b12ce) (w 0x10d400d841b0ca5 0x2b0411d83830d16 0x2a1a20dc30d15ae 0x106c4a2447589fe)))) (q (q (q (w 0x164c0cc80f501f6 0x1ae44cf80751562 0x164e0a9859c8837 0x106a345c39907bd) (w 0x11d220dc151025a 0x13fc36049678442 0xa2614482aa93bb 0xd0c17a81af1565)) (q (w 0x54420d8b229483 0xc261848af48837 0x17b43038aa511c9 0xcd4179824304e2) (w 0x22841868abd06f2 0x1bf256bc4ff05b2 0xc341c18379069e 0x2b5e35c88e115ae))) (q (q (w 0x2bd62cf86fb11d9 0x2b5e227845315ae 0x106c56b830910dd 0x267a20dc151025a) (w 0x2af437f47ab8f56 0xaac31189dc957b 0x88405282830d36 0x28cc248807502d6)) (q (w 0x13fc076819d032e 0x3c456880f020a 0x2b5e2428abd002e 0x21cc37f80ed12cd) (w 0x2b5c24288691012 0x9ba37fc4850f56 0x4b437f496780ba 0x2af237fc41b02a2))))) (q (q (q (q (w 0x54420d87ab1172 0xc4a55ec485025a 0xdfc37d8abd10d2 0x54409684850f56) (w 0x1a189c6ff0836 0x95c16846ff8e16 0x65c06a84c08e17 0xa1c03d801b02da)) (q (w 0x237431182ab0566 0x2a3c34d847713ba 0x88422888a108a6 0x114c2278af48f57) (w 0x3b44a887ab11c2 0x106c40a8151025a 0x1b5a189c31310de 0x2a0c1798ab30952))) (q (q (w 0x2bb40a8441b866a 0x1da41a243138626 0x1da63788b108953 0x2cf43b4832f1089) (w 0x9da3d5c31302a2 0x20f41218aa50bda 0x2d1c179806509fe 0x1bec19a899f1076)) (q (w 0x1ae4186838306f2 0x28643974aa585b2 0x1ca40484a19800e 0x2a9255ec7330e53) (w 0x20a4420832f0d96 0xf2c5484aa5865e 0x54455287aa9523 0x1eae0a883090626)))) (q (q (q (w 0x20ec37d841b06fd 0x20cc41687c509fe 0x20f220dc6af05b2 0x188c1c985bb15e2) (w 0x290420d8b09092a 0xb641978769108a 0x210407689510442 0x44c256441b900a)) (q (w 0x106a552c4771483 0xcbc18981510f56 0x2bb4189832f1052 0xcbc41a415182a2) (w 0x16720a8c31302a2 0x1762189c6f30ab2 0x12c0de441b8b4a 0x1eae2298a12837b))) (q (q (w 0xf3a509c2c91589 0x115434043cf8722 0xf361c883cc8d03 0x15921e8c39107a1) (w 0x114c2b4456588a6 0x19fe22a867e8ad3 0xee21dec38f0779 0x114c2b343b9871e)) (q (w 0x96e026825a8acf 0x256233ec4550cf9 0x12c0994959858a 0x4d602581348267) (w 0x1b2239c44f08e5 0xe3c1dd406d8092 0x2b161af86e68777 0x46a55dc6011575)))))) (q (q (q (q (q (w 0x10c08e411b8086 0xf1602383c4823b 0xf221e3c047078d 0x10402b43c9808e) (w 0x166020805880af 0x153a1d1c3870745 0x112c2a8454f8896 0x199e22686668aa3)) (q (w 0x117a1d2c3870749 0x1134334445f888e 0x120e1c584828cd3 0x462126c0450499) (w 0x11412541198086 0x266618389988497 0x285a4e0c6071381 0x17bc50e4a178722))) (q (q (w 0x28be3748a2e95af 0x18251ec63d1479 0x17f4574406189a6 0x2ae63058ab895d3) (w 0x25824b1c30d12c5 0x26944c849618082 0x269605089d49323 0x14f2107c455041d)) (q (w 0x1bec580453d889a 0x2a260218a8893ab 0x271a576cacf1629 0x1c4c00349c78616) (w 0x1e38b80068e27 0x24238bc7270121 0x1cac04847238e46 0x102e3c3840a8123)))) (q (q (q (w 0x120a393c7910905 0x1e3c241472b8f26 0x1e1e3de879e8907 0x1c8a39bc7bd0e6d) (w 0x1efc3b847238f7a 0x1e3e3df87968ee3 0x27ca37fc7bf0dfd 0x1eec3bc47918f7e)) (q (w 0x1cc63dd87308ef3 0x1d323a3c7bb0e8d 0x1eec3d4474d8f76 0x120e3dd84828f27) (w 0x1c4a3bac7b50ee9 0x1e9c00347138f6a 0x2463d38090800f 0x1c82205c7a70815))) (q (q (w 0x1db439a47218eda 0x1cf63b6873c8e6b 0x1d623a8c76d0ea1 0x1db43b147598eda) (w 0x1dae3b6876a8ec7 0x6a1c7c38f0035 0xe1400d440f881e 0xe461c8801a870b)) (q (w 0x6a20cc4190035 0x227c00d476d8faa 0x1e7e450801a8f2f 0x6a3d3c89b0035) (w 0x230400d47a9909a 0x1eee458801a8f6b 0x6a3dec82f0035 0x22a400d47bf916a))))) (q (q (q (q (w 0x20be440801a8fab 0x6a426c8690035 0x22f400d480f901e 0x2206456801a90d3) (w 0x107a00dc8b90035 0x3c20f4017802e 0x6600c841e801f 0xf1220fc7d9083d)) (q (w 0xe241e343c58712 0xf261c483c8878f 0xf1a1e2c4490789 0x11241e443c78892) (w 0x1e7e3f1879e8793 0xf321e7c451079d 0x11441e843cd88a2 0x1f66026895887a3))) (q (q (w 0xe421c2c7d70709 0xfc3b64391809e 0x1e5e3f087968edb 0x285a20fc7e3083d) (w 0x1f743d3489b88a2 0x1ea63e587a88f4f 0x1eea3dac8030f69 0x1f1c3de47bb8fe6)) (q (w 0x1efe3fb87be8f7b 0x22923e3c7eb0fa9 0x1f4c41747d58fce 0x20be3e7884c8fcf) (w 0x21a2407c7c3101d 0x1fbc440484d8ffe 0x6e3fd801a90d3 0x2522440c09b1349)))) (q (q (q (w 0x5c3f3489f86ae 0x3c44382870516 0x8c2450c8870516 0x1c3c3a287830c52) (w 0x1e7c05248a5955e 0x1f52454c283050e 0xa2c00788ad802e 0x1062458c8d9050e)) (q (w 0xb6417a48b582ea 0x56426381349173 0x5ac18c413582c6 0x1a9245ec99f014a) (w 0x1c5439387190b52 0x23062a185450f12 0xc524a4c05d018d 0x22d418b495986be))) (q (q (w 0x99c13682fe934b 0x9b60b98a3484cf 0x27ce16d82dd0e1d 0x285e15282a30079) (w 0x2bc6033846f018d 0x2bd60ba855309dd 0x127c580c0d7062d 0x2c7e59f8016962b)) (q (w 0xaca592c6fb06fd 0x2c9e1db803b0ca6 0xa1c1198251043d 0xe143cb87109657) (w 0x56c131815c870b 0x2cd612182f70212 0x22ac46f87ed0e21 0xaa2388c911044e))))))))) (q (q (q (q (q (q (q (q (w 0x14fc3714b4780ea 0x2d265418aa5066a 0x1ef2456c0191159 0x1ea25a5c019002e) (w 0x12ea5a6c0170032 0x1edc3334b4f837a 0x3c3f34b518122 0x12425a9c019002e)) (q (w 0x5c3dd4b5588f6 0x2d360078b4c96af 0x2d66429885f0c8a 0x2d6e23d810b01a5) (w 0x2d762a1854912e5 0x296a5afc6470d91 0x1de41e34b618732 0x2d725b2c71716c7))) (q (q (w 0x1e225b3c45d08b2 0x1c645b4c4f309fa 0x3a4280849096d7 0x3c00b882e96db) (w 0x19f25b7c86f0032 0x42409f4b718c36 0xcf419f871696e7 0x2dde2a4811c96eb)) (q (w 0x2de61e0865f0bc1 0x2dee0218041027d 0x2d4a5a5c00f1695 0x3c4564b53910e) (w 0x2df639a878c915b 0x2dfe23c84f30921 0x117a5c0c4570af5 0x340824b7d96fa)))) (q (q (q (w 0xe2c1c686a49707 0x113422586d4970b 0x79e39f81e6970f 0x1cfe0d281a70db1) (w 0x11ec50cca190239 0x151408e4b8988ee 0x11e427184909717 0x7340d7813c971b)) (q (w 0x1bfc3d0854e839b 0x29be3768a6e971f 0x29bc44b86e91125 0xe2c1c384929723) (w 0x2e565c6854e9727 0x24525cbc17f0921 0x14425ccc6f90dee 0x11dc4c684910852))) (q (q (w 0x1ca43ca87a50a9e 0x14423d2cb8d0e46 0x124a5cdc7150f36 0x12525cec4910852) (w 0x112c2bd4b9f8856 0x1c3b04ba1888e 0x1936326891c8ec3 0x2e8e21284230929)) (q (w 0x2e9637586e91229 0x1040a04a47948e 0x13cc2bc4ba78086 0x2e6e5ce8b9a9753) (w 0x4f25d5cb8d0922 0xd043924bad835a 0x18fc42d4baf8686 0x191c3264bb190be))))) (q (q (q (q (w 0x640078b568c9b 0x2d5e48e88e50c8a 0x192c56cc8ed15b1 0x194456c464b8c7e) (w 0x19144494bb38c8e 0x192c5ab4bb596a6 0x22b646c88ac96af 0x21325dbc53f0db1)) (q (w 0x23c400c800f002e 0x2eee03d884c9773 0x25325dec07b0079 0x28dc3e64bbf973a) (w 0xe2c1c3848e9783 0x111c22585749787 0x143e3c2850e978b 0x123a3c2c6630dad))) (q (q (w 0x102c3d74bc788f2 0x1f1441689729793 0x1e0c2d4870e9797 0x2f3e33686de979b) (w 0x175a5e8c69f0bb5 0x169c2de4bd38cc2 0x2f5e23d86a497ab 0x68e0d181af0af1)) (q (w 0x2aca337c66f0d25 0x11ec2494bd98a7e 0x2f7632f86d497b7 0x1a925efc0dd1319) (w 0x1a7c2474be18c26 0x2de436a4be38b7a 0x151436a4b798956 0x2f9e32f85d697cb)))) (q (q (q (w 0x1b825f4c33b0db1 0x11a458c46798cf2 0xb7c17086fe9633 0x148423285a297d7) (w 0x2fbe23583fc97db 0x2fc609e8ac70af1 0xf145f9c7790f05 0xb6419d82f497eb)) (q (w 0x2fe610e829297ef 0x2fee4db89ef1099 0x2fe25fec22f05d1 0x118c22142c5858a) (w 0x1bfc3bb83c497f3 0x2ffe23b847b0bb6 0x5840af81f5020d 0x2f9e5f386de820f))) (q (q (w 0xcca600c1d70279 0x7ec1c14c038ec2 0x301e2a28574980b 0x12c2604c3c30bad) (w 0x1a8c2564c0b8782 0x1b52606c1131506 0x1a7c2eb4c0f8d6e 0x304e028826e9823)) (q (w 0xbca60ac6b712e5 0x11dc2554c17941a 0x305635a8c149833 0x12dc0e280d50265) (w 0x19c42f540d5897a 0x30761c985bc9837 0x2ad260fc6990d81 0x32c08c4c21878e)))))) (q (q (q (q (q (w 0xb401c82748233 0x11dc0768a8e9847 0x309e4f986a4984b 0xc02614cc1f0b79) (w 0x14fc5f34c2b836e 0xcd40e4837897cf 0x30be12189a2985b 0x1a8c2574c318bce)) (q (w 0x30d60e281329867 0xfda61bc3c30961 0x182c34a4c3980d2 0x2c4056857a9877) (w 0x1b7c0e386e0987b 0x1bbc36f4c3f8ce2 0x7dc5694c418ab2 0x1864305858e9887))) (q (q (w 0x2c3461f8a1e8b1f 0x1aac21d83ba943f 0x8ec57482b3006e 0x131425b4c3f8c86) (w 0x311e0f580a4988b 0x178a512c5ed1449 0x19ac5464c498cd6 0x311e0fd8c469897)) (q (w 0x26ea626c2270e1d 0x1ba44da4c4f8dea 0x314e3008aa298a3 0x315615d82b90bb1) (w 0x26e262bc30b1279 0xd5c37049b98616 0x1dbc1d14c598cf6 0xd5c50f4c5b955e)))) (q (q (q (w 0x19b44d449b5936a 0x317627886c8943f 0x1bc44da4c5f8c46 0x4a426384bc98c3) (w 0x3196090898498c7 0xc0a5e6c5a71799 0x1ad43524c6784b2 0x15e2634c7830e4e)) (q (w 0x13de27b8c6b8a86 0x31b6249869f0b79 0xa22637ca8b0d81 0x35c27742898c6e) (w 0xb1c165821e81af 0x1a6c5db84ee98e3 0x180c1e585e898e7 0x31d637b86948bd3))) (q (q (w 0x179a41ac8351695 0x2d2e11e82350722 0x31de19783211129 0x31e607880e7102d) (w 0x50a63dc031077d 0x127a63ec0eb00a6 0x17aa63fc0fd09a6 0x9e2640c5e307da)) (q (w 0x1ac13c4c8380d2 0x321e30d8680990b 0x322622a84530dbd 0x1c94645c5490db1) (w 0xd5c49f4c8d975e 0x32461a4837a991f 0xde2649c2c70525 0x197c2f24c95988e))))) (q (q (q (q (w 0x326621c83be992f 0x1b6264dc05104f1 0x107429b4c9d866a 0x32862808578993f) (w 0x1b5a651c23d04f1 0x3252652c33d0cca 0x329e1a482ff04aa 0x9e2654c46f07ed)) (q (w 0x32b602e8cab8472 0xd9612a836505fd 0x32be025804d0605 0x1b8436f81c70ac9) (w 0x32ce03881949963 0x311a64fc413193d 0x32d61c1837b06ae 0x1b5265bc35f0dc1))) (q (q (w 0xc8c4054cb98d5e 0x71c2604cbb9046 0xc0c0e182fe997b 0x275c34d84aa997f) (w 0xe744a64cc18a8a 0x11741f34cc3872e 0x17c42d28a80998b 0x331e0b6819a9503)) (q (w 0x332622e81e30af9 0x2972665c12f0981 0x17413c4ccd81d2 0x334629986c8999f) (w 0x334e12a835b05fd 0x33561a88b330149 0x295a1e6c04f0799 0x17f42f34cd789e2)))) (q (q (q (w 0xdec602835099b3 0x15142a18bf499b7 0x13041f684ba97eb 0x30763118c1c87db) (w 0xbfa66ec23912cd 0x96466c4cdf8692 0x304660884ae99c3 0x338e18d834b0525)) (q (w 0x54005841d134a 0x324c18d4ce582ea 0x54005841d134a 0x86c149417582ea) (w 0x5da4d2c34b0636 0xc5c0638443030e 0x2c01d802f0546 0x17c42df4c9380e6))) (q (q (w 0x5c3da4ce78b4a 0x1702674c8f50032 0x3002675c39d045e 0xa2c18d4ced8226) (w 0x17c41cc85c099df 0xc7c4314cf18b4a 0x33d6274856899e7 0x24aa67bc2c706d1)) (q (w 0x13545f74cf98c8e 0x23d40078ce899f7 0x1ec0b687b499d3 0xf3a67ec19d032e) (w 0x13c1e843cf809e 0x226e027889a87a3 0x2d7a5a6c8531699 0x19345d84cff8dee))))))) (q (q (q (q (q (q (w 0x18e631c864a9763 0x312a325c63d1765 0x2544404bb38bfe 0x2d663258b589103) (w 0x299a625c6f1191d 0x4467245f18be2 0x2d6e1708b5a94cf 0x2d2a647c6491485)) (q (w 0x32bc54d4b4b8bfa 0x2f2e4198bca9537 0x26d25c4c0431711 0xe1c62d49b58dd2) (w 0x336e1838cda98b7 0x2fd2653c307194d 0x112c5ae4bf58896 0xe163b6838496bb))) (q (q (w 0x2d9a5a0c44b1681 0xe1c6614b678896 0x2c9e01b8b269987 0x2eaa5ffc69f17fd) (w 0x112c3d24bab8896 0x230622588c08f4b 0x195632a84130cb9 0x197622884550bc9)) (q (w 0x3396026804f0bc9 0x2d6a0bac01102e9 0xe2c5c44b5b81c2 0x2fd61c48bf49713) (w 0x2ffa593c3b5164d 0x2e4c5d54bff8716 0x23065c288c09757 0x13ba587c30d161d)))) (q (q (q (w 0x19ac3104d0182de 0x66a681c28b0c6e 0x18dc5dc4d0582de 0x71c67b4d078c92) (w 0x8cc55f4cf78636 0x19043198bb8957f 0xabc1458b6e9a13 0x33fc03d8cd10a3e)) (q (w 0x2dba685c6f70c8e 0x343e28f8d0d8c6a 0x2dbc0b78ce3062d 0x2022671c6450c6a) (w 0x8ac4388a331886 0x1a9c278884710ea 0x342c67186c90d52 0x672671c6f7001a))) (q (q (w 0xc52685c1fb00e2 0x5bc18b4d118c3a 0x345614182a89a27 0x345e11084f11465) (w 0x2dba687c43d1a1d 0x202268cc52f0a3a 0xa444174d1b9466 0x310a68ec9b7062a)) (q (w 0x14c44388d1b0dee 0x11ca68dc4f110f6 0x187c349868f0c16 0x8ac42382ab0e1a) (w 0x1a9c43a8d1b0442 0x14cc687851f16de 0x343e43d86f70a56 0x267c68dc28f0629))))) (q (q (q (q (w 0x346404b87cf10de 0x343c1b5812d10e2 0xabc03a88bc9a3f 0xcb442386370516) (w 0x4b44388d191a3e 0x343c1b587cf10de 0x343e1a58d1a917b 0x1b5268cc0910f6d)) (q (w 0xaca68fc6d90582 0x18d43644d2180f6 0x34960b78b6e9a47 0x662693c6f706fd) (w 0xcb443d4d2982de 0x21bc4cf8d271a57 0x1a02693c8470f9e 0x310c0824d2d8c02))) (q (q (w 0x2dbc3548ce314ce 0x1bdc69186c90c8a 0xe646364a67917a 0x211a697c5f519c7) (w 0x299c43d8d31865a 0x5bc68e8b6e94cf 0x1bdc6918d249a3b 0x1dc0cb8d3110f6)) (q (w 0x349c45e8a67033a 0x192431b8b6e94cf 0x6644a2816f1a4b 0x1f3c437899f00ea) (w 0x20ba693ca67117a 0x67408080f91582 0x20bc14383189a67 0x34d603d80f90312)))) (q (q (q (w 0x1ec69a8d1d032d 0x5444388d3300fe 0x33fc43d8d270f9e 0x299e45e836b14ce) (w 0x5bc0c28d25055d 0x34aa68ec2830632 0x211c6888b6f0c8a 0x1f3c4378c471a3a)) (q (w 0x34aa692ca6702de 0x3474423837b0dee 0x299c3e7886f188e 0x311c68e8d309a4f) (w 0x1b2443d87cf10de 0x34945338d2706ee 0x10d434748bd917a 0x21bc4de4d1d8d2a))) (q (q (w 0x299c45e81fb0f9e 0x34965fa85d6917b 0x7ec3e7899f1179 0xc6245ec86f14ce) (w 0xd3c18a4a678696 0x34ae45e88789a4f 0x1242698c0e116a9 0x256c1744d3381da)) (q (w 0x27860b789e09a6b 0x65c0cd80bd0105 0x194431e80189a6f 0xb3c15386209a73) (w 0x6fc500836918e2 0x644cf89570636 0x4c4f0807f00ea 0x7844e242a7850e)))))) (q (q (q (q (q (w 0x34ee16c8a8298e3 0x275a638cc7106dd 0xa9c5604d3d8d5e 0x188c11085be9a7f) (w 0x27ba6a0c2af0552 0x330c62d4d3f9a7e 0x350e1298abe9987 0x2192153c2a713dd)) (q (w 0x8cc1584d458646 0x24a2153c287054e 0x27841538d391a0e 0x2f0c07286fe854f) (w 0x278656386d88563 0x2222563c6a105e5 0x19241574d39825a 0x23ec076881c9a8f))) (q (q (w 0x32fc66980a49a93 0x30144cf837a9a97 0x3536300865c980b 0x141c41a4d4f91d2) (w 0x8140fb88e11aa3 0x354e20a8417081a 0xc4447081991aa1 0x114c206837f0b3e)) (q (w 0x13c420a8417089e 0x35562288aa29aa3 0x6740b681010f3d 0x130446e4d578332) (w 0x1440a081090226 0xddc6a98279102a 0x236441a8d570392 0x1bec47089dd0a0e)))) (q (q (q (w 0x13c44d1833b110e 0x105c229840d0d82 0x19741218451082a 0x1a546aa88f50d5e) (w 0xa943008455089e 0x16ac32d82870546 0x23b43118417081a 0x355643788f111d2)) (q (w 0x190c2fc82c50cb9 0x96432e4d59882e 0x35644728d550c02 0x324232ec8ed11d2) (w 0xc8c4438c91860e 0xb8408582f69aab 0x114c22a89789ab3 0x120c3898c6892f3))) (q (q (w 0x205409e810b0226 0x354427281c91aa6 0x1b0411382e7072e 0x2b5c2f885bd19d6) (w 0x182c46282d90d4a 0x11144bc88f50d5e 0x1694152889d0fbe 0x355443785ed11ca)) (q (w 0x25e631186430d12 0x25e46a8c323110d 0x25e647888ed0cba 0x356e443832311e1) (w 0x2b5c1738c9b0285 0x7241bb8d53102a 0xcbc27888351aae 0x1abc4ee88d90d82))))) (q (q (q (q (w 0x1bc437d88f511c2 0x23944bc8acf1ab6 0xa1c15182a50c86 0x188c20a8417081a) (w 0xa8e32e88ed11e2 0x214a152c607159d 0xa8e47882a3065a 0x188c32ec22b15ad)) (q (w 0xb1464dcd4f12f3 0xa8c3258b5916ae 0xa8e4768415082e 0x32226a7c6cb06d1) (w 0x25e44744c898dd2 0x105c64d8b5692f3 0x23c264dc8ed082a 0x326c4298d53865a))) (q (q (w 0xcec1794c9b90a6 0x9945674d5785b2 0x356e18f8852959f 0x1a54472860112f1) (w 0x23b42278455054a 0x1bdc6a942a590a6 0xc9c429497990a6 0xda418a4d53910e)) (q (w 0x23a26aec0a30142 0x357412c822b15ae 0x354c4788b570dd2 0xa8c3118415082e) (w 0x326c152897910a6 0x1bc46a842a591da 0x326e591881492f3 0xaa438c81850216)))) (q (q (q (w 0x1f7c1108227045e 0x744604d51913a 0x32c6a186d50f3e 0x2b5c17488e90a7a) (w 0x1f7c22287891aa2 0x13d41918887113a 0x1abc360850309fe 0xa8c18c816d05b2)) (q (w 0x2394311832f106a 0xa943258d070c86 0x103420a841711da 0xfdc031879e9aa7) (w 0x17d41c98d43118a 0x2b5c2df85c311d2 0x326a6aec451089e 0xaa439581850226))) (q (q (w 0x3446ae82211aa2 0x5b46a985a70d4a 0xbdc19a83410632 0x1a2415182d91346) (w 0x103420b832f106a 0x1bec47084ff09ea 0x1abc3608323110e 0x190c472897911ea)) (q (w 0x1054152864b1a0e 0x35024bcc62311da 0xc642d285ef030a 0xc1c1a488e906f2) (w 0x25e44374c9b84b2 0xcbc44388351936 0xa8c20b840d0646 0x239420a864b1a0e)))))))) (q (q (q (q (q (q (q (w 0x90c47682a50c86 0xc8c1bd888692f3 0x90c43789a3066a 0x341c4bc8d55159e) (w 0x23b415284150c96 0x5b410f879e92f3 0xcbc41a807b0636 0x103456b82210552)) (q (w 0x35344748623082e 0x341c4bc864311ca 0xa8c15284150c96 0xe642e242a391da) (w 0x275c6168578854b 0x111425449798a8a 0x131c25b4acf8fbe 0x326e25385da985b))) (q (q (w 0x353622884530981 0xe6452b82e712f9 0x1bfa6a9c4ff1aa3 0x2b3c5d785db048e) (w 0x15d40d280b507aa 0x23045598d1f0af2 0xb9c352897d019a 0x18a43128ceb05ca)) (q (w 0x22743ef84451612 0x339a066c6af0b4a 0x33606686bf05ce 0x1e7c45482330555) (w 0xb963f180a10132 0x2b3e11c80330565 0xb9407c832f1069 0x105420b840d159e)))) (q (q (q (w 0x332c4bc88dc99cf 0x256c43786bf060e 0x114422982d905c6 0x2d4392486f8d5e) (w 0x347c2bc8575034a 0x18a431288c11566 0x1abc3ef84451612 0x31a42a28c3692f3)) (q (w 0x1c4c4bc84f50a06 0xba411386ff0e1e 0x5b406d810910de 0x22743ef84450192) (w 0x105c19788350b4a 0x3482437c40d082a 0x21bc17289798472 0x214c673832f106a))) (q (q (w 0x2364066832d19d6 0x105420b840d1aa6 0x238447885a5110e 0x1bc437d86f711ea) (w 0x239447488c50d26 0x221c30386010c16 0xa8c476844f08aa 0x78c38d40cd8bda)) (q (w 0x1c243ab82d485cb 0x214e19180cc8eaf 0x22a2437cd5b0199 0x20d415582b300f6) (w 0x114c2068ccb0642 0x10540508099082e 0x26615187e308a2 0xaec21280b712e5))))) (q (q (q (q (w 0x4441b785790af6 0x22743ef844503c2 0x205407a80da888b 0x1adc2568109088a) (w 0x275c36d869b0d6a 0x1e7c0b689b7066a 0xa1c159854500f6 0x20d2222c2a30556)) (q (w 0x103422284518642 0x462222c415082e 0x114e1cc839f16fa 0x23d404c844511b9) (w 0x26647688e11912 0x2364543845314d1 0x8842e386a911ca 0x1b62222c575095a))) (q (q (w 0x744222869b06da 0x23742a2857903c6 0x12342e0444591c2 0x275c506869905d2) (w 0x99418044538a8a 0x114c19a8265860a 0x239446c8a110212 0x8842f685c70d52)) (q (w 0x23b464488f50a8a 0x15e40f084448b8f 0xbac46e85450b8e 0x23b44708c8911ea) (w 0x3b453040998132 0x4a446c8815088b 0x23846a686a90212 0x1e7a04cc8f10132)))) (q (q (q (w 0xda44db89ef12f2 0xa8c05180a10dd2 0x20d4437809906d6 0x23b442988f10642) (w 0x103420a8417019a 0xa8c22784550d26 0x14ac364409991da 0x105c20684510143)) (q (w 0xa8c47686f5082a 0x33442988f10132 0x113c22a86908133 0x26604c82a311da) (w 0x12c2051c1210605 0x16a410b40cd8212 0x10360be8b968547 0xde220ac5451421))) (q (q (w 0x5f42bc441783ee 0x269418b417d8302 0x114603d819a889f 0xf9a22ac3c30955) (w 0x1b413745c7815a 0x1f7e0fb8b228f3f 0xcca3f1c7190ef9 0x3c424848158ec6)) (q (w 0x21be1cc8a5090a7 0x14c428d852d1069 0x14bc28e8bb8910f 0x15ea44ec9011086) (w 0x23ea454c579084a 0x340c49448c58d4e 0x1b2246cc92510c2 0x190c49448dd8e06)))))) (q (q (q (q (q (w 0x2272470cbb110c2 0xf8a28dc41d0a36 0x4244e448e58782 0x23b628c8d0091d3) (w 0x14742978d0316a5 0xcbc196882b1092 0x23d6061827691e3 0x269630183cb12d5)) (q (w 0x9cc018802d093d 0x2d2c51c40318472 0x2a86550892c9473 0x210c5bec3231055) (w 0xed424f4b9798ee 0xcb44244c898202 0x672673c9c3112a 0x1fc1548b310072))) (q (q (w 0x218c196892c9a9b 0x35166a2887a9aa7 0x24946aac3231121 0x250e04c89429ab7) (w 0x227a052c0990149 0x2644cf489f8132 0x280604c8a00933f 0x254a4dec0991379)) (q (w 0x2644b249538132 0x282e04c8a0a92cb 0x271a54dc0991535 0x26458b49c78132) (w 0x275604c89d4962f 0x255a4e5c0991395 0x26457049578132 0xd4604c835095c3)))) (q (q (q (w 0x2c7a00cc0990031 0x26400b4b1f8132 0x3e04c800e802f 0x311a4dac0991369) (w 0x26466d4c478132 0x335604c8cd499b7 0x3182653c099194d 0x26464a4c618132)) (q (w 0x34fe04c8d3e992b 0x32d2153c099054d 0x2646a54cb58132 0x26604c8c049a97) (w 0x1b8a602cc35096d 0x19c42f14c358aca 0x90c19a82fc9abb 0x35860d681409abf))) (q (q (w 0x358e48c852b1089 0x359647c852b106d 0x2926b3c16b0ac9 0x1b8c37085630cea) (w 0x13c25e4d6995c2 0x118c3464d6b8096 0x18d45da4d6d8c8a 0x643d34bb59126)) (q (w 0x19c42ff868c9adf 0x19c46204d7188d6 0x32262978c889883 0xece1d9864f0b95) (w 0x5c00c800f0f7d 0x1bc433889a89ae7 0x5c00c838e9aeb 0x35e622f85749aef))))) (q (q (q (q (w 0x5c007801910d1 0x5c00c87c69af7 0x13242d04d7d801e 0x6dc05e820c9aff) (w 0x2926c0c1970336 0x221c44e4d8384aa 0xd7c1824887890a 0x361e21483de9b0b)) (q (w 0x23426c4c16f1af5 0x337a6c5c91d0bea 0x329e1838ca7009a 0x363628f853316dd) (w 0x22246c7c3231201 0x34ae69588289b23 0x178a6c9c2270e31 0x1b7a44dc5eb1136))) (q (q (w 0x14941894d958dd6 0x1f9a189c4c303fe 0xf0464b4d9781ea 0xe41374c978486) (w 0x319a6ccc05f02be 0x7d40b14c678616 0x367603380a49b37 0x271a033c0671b35)) (q (w 0x8da6cdccaf15c2 0x2c74680423783ea 0x5c00c87ba9b3f 0x7d40524da1801e) (w 0x49c03280a49b47 0x203a6d2c15d02c6 0x3ec5de4da7802e 0x18043474bbd80be)))) (q (q (q (w 0x49e09380a49b53 0x36ae10081ef0149 0x29221bc4370a69 0x11bc5864dad8ac6) (w 0x16c0fa815a9b5f 0x19446be4db181f6 0x3c00c8da69b67 0x36d649e88929b4f)) (q (w 0x15a6d6cdad0dc5 0x1bfa6dbc3e3141e 0xec1fb4db9844e 0x1eac6654dbb805e) (w 0x2a6a665c12f01b6 0x7d454d4dbd82aa 0xee26e0c1551b7f 0x370e0ce803d0a66))) (q (q (w 0x1f526e2c12113e9 0x1f1a6e3c0f501f6 0x21326e4c0f501f6 0x36fa6e5c0f501f6) (w 0x18042f34dcd829a 0x7442bc4dcf84b2 0xe645688a569ba3 0x14cc03e819c95a3)) (q (w 0x375607e8dc69ba7 0x36f26ebc8d91139 0x375c558819d029a 0x3714153884d00f6) (w 0x270c191831f01fa 0x36f60bc85cd1b22 0x2fca6e2c07b0fa9 0x1ad435b83c70846))))))) (q (q (q (q (q (q (w 0x275c6608a690aea 0x33044534dd78a8a 0x194446e4dd98712 0x2d962248b649bb7) (w 0x245a6eec5451831 0x34a6efc3230d52 0x102433340d382ce 0x1e763ce87b90a26)) (q (w 0x378618582591475 0x135c035860304ed 0x378e1858259090a 0x4844dc82390fa9) (w 0x2afc181806b0c06 0xc2c12c84d710aa 0x37943548dbc9bcb 0x37846f1831f1bc2))) (q (q (w 0x96452a89d69b7b 0x1a6c56e830294ab 0x33743de4add94aa 0x2afc6578d4b0242) (w 0xc8418f88270606 0x2afe6de830b04b2 0x964181814f1b69 0x2b7255fcabf0616)) (q (w 0x222c2a28add84b2 0x36f62808ad49b6b 0x378648684151201 0x65a6f1c2cf1135) (w 0xc844134de58a3e 0x37a619087bc9bcf 0x440b685af0149 0x36760248d9c8b5f)))) (q (q (q (w 0x12c26f5c3211071 0x20c26f6c043008e 0x37c641f8def8786 0x6526f9c53319d1) (w 0x17443524df583d2 0x15142554df797ca 0xe261c4838b114e 0x65a6fcc36d0af1)) (q (w 0x2d45a24dfb8f56 0x15e42ba873f1bfb 0x190c1594dff9a3e 0x380e28088429c03) (w 0x38162bc840d1bfd 0x5640328cbd0149 0xc041818dcd0596 0x32f6094830b195e))) (q (q (w 0x381e24284d7079e 0x1064260835d0acd 0x32bc180830304a2 0x381c704c0f501f6) (w 0x135c09483cf0616 0x2a142bc4e07890a 0x17c459c88269c17 0x20f418f839912fa)) (q (w 0x2ce670585010d4e 0x20c2705c321107d 0x382c59c8e0d8642 0x5640e48a9b017a) (w 0x332c7038de900be 0xc0c1288abf079e 0xc2c24284d70252 0x1a6436685d89673))))) (q (q (q (q (w 0x32943308b5c9997 0x2edc2604de98dae 0x1a9c41e4bb78d36 0x124c28083991c1f) (w 0xf3c7068bb70922 0x135c0948301066a 0x381c1858b3901ba 0x1ea259cc485157e)) (q (w 0x114c115801b046e 0x1a9c3dd84910bde 0x1efc23b835d014a 0x37407a80fb0f8e) (w 0x32bc2668dcd02b2 0xc0418182cb066a 0x1adc332875688a7 0xdbc454831f0d6a))) (q (q (w 0x20b441986d90db6 0x29c28087578a8a 0x15140e48a9b0af2 0x32a2703c301066a) (w 0x263442083930c16 0x3740ed835d014a 0x382c2a28e0702b2 0x94416584531bd6)) (q (w 0xc2c65783010606 0xb2e26683d100d6 0x114e5948d8305f9 0xb2e59c8abf0595) (w 0x86413c80350f8d 0x242c035860b15e2 0x292654ca111653 0xc2c6548d8399a6)))) (q (q (q (w 0x334c59480a49953 0x2ca665485450616 0x2ca2654c4151211 0x4942668109029a) (w 0x2ce4165804b0242 0x5646e58b968597 0xcd412880651566 0xc0c1ae8caf014a)) (q (w 0x4a418589d1149e 0x2acc70185789673 0x2ce419a81c91b82 0x135c1658129149e) (w 0x3ec65e4b39890a 0x4a45428b389b83 0x121455f83cf09ae 0x2ce61918dca950b))) (q (q (w 0xc2c4d68dcd02b2 0x368e0f48da29b9b 0x1ac6e64e0382b2 0x381e19188429b9b) (w 0xc8c4864e0d8642 0x37340848a109c23 0x13347068e110a8a 0x32f2165c2cb150a)) (q (w 0xc2c26389ad1b8e 0x1940fa8158950b 0x383635484d69b9b 0x2afc1e782cb150a) (w 0x385619088369c27 0x1d5c41c4e17898e 0x385c70647578642 0x23f2709c2cb1c26)))))) (q (q (q (q (q (w 0x2ae447f4e198d52 0x25ec6e68dc704a2 0x385418589d113b6 0x384e1658e1309a6) (w 0x1f544e3803515e1 0x23fc30582790432 0x12b434d86d9066a 0x383426988f70a8a)) (q (w 0x4a4090814d029e 0xc2c70981090096 0x2a1470b4af18596 0x37344ed8452950b) (w 0x2acc3ff4e0d8616 0x383419a835d014a 0xc2c07e8dcd13a2 0x385619189249c27))) (q (q (w 0x3842709ce13172d 0x135c7098e178a8a 0xb2c55f83cf150a 0x134c6c84a8595e2) (w 0x386e19188d29c27 0x356c70884b10786 0x2a1408481291c2e 0xb2c55f8af11c26)) (q (w 0x38341ae80a48597 0xc2c07e8dcd13a2 0x37346e08d96950b 0x293c1ae80a5135a) (w 0x2bc61858caf13a2 0x2bc4415850110a5 0x2afc26683cf176e 0x2bc60f480a490a7)))) (q (q (q (w 0x384e02f80fb1c05 0x214e1858a6d10a5 0x265c237863f0d21 0x384c4ed80a5046e) (w 0x224c44a89d10c16 0xc2c36d8ab30cbe 0x380a11bc06b0fa6 0x1f4c70987e701ea)) (q (w 0xcd44ce82fd04aa 0x214c26b806b046e 0x265e165830b090a 0x1f4c4cb8a851111) (w 0x214c44449978596 0x36f44454853898e 0x1b646af85da94db 0x357e255869b0d3e))) (q (q (w 0x134c44185f30786 0x214c4458a6d1112 0x224418589971056 0x222a429c2cb157e) (w 0x30dc44149979422 0x222c4cb888909a6 0x224442981090252 0x1302429c2cb157e)) (q (w 0x222c09484cd079e 0xb2c429853f0a8a 0xc8441d42cb957e 0x21a24cbccbd10a7) (w 0x214c6e08a6d81ea 0x13344d683cf132e 0x1fbc54249978616 0x2bc265ec4d710a6))))) (q (q (q (q (w 0x27444298af19b9a 0xc2c65e806b02b2 0x2ae448a4dc18fde 0x9444ce835d014a) (w 0x380e18589d10fde 0x214c536c0fb14d9 0x265c6e08cbd1c06 0x22346ef84d6932f)) (q (w 0x31c1f88cac997b 0x2cac500807510d2 0x1fbc185831f10b2 0x53c65e8853111a) (w 0x265c0948121029a 0xb2e165888d157e 0x38341ae8caf0149 0x4a41858dcd13a2))) (q (q (w 0xc2c19088451c12 0xfc626683cf0252 0xc2c0ac89d115e1 0x11bc4e349979006) (w 0x9dc13c82fb1b76 0x29cc495806b0616 0xc2c4f249c79006 0x271c3da8cf304a2)) (q (w 0x225c03589970242 0x3d44d687b4932f 0x21144cb814901f6 0xc2c242832109ae) (w 0x225c55f83f107a2 0x200c54241498596 0xc8442249979206 0x33ca4cbc997138f)))) (q (q (q (w 0x27944314a738472 0x9bc53987b5063e 0x12bc34f85db0486 0xc2c0848121029e) (w 0x134c46a83c30be6 0x5244cb89271206 0x225c55f83f1121e 0x150c5d441498596)) (q (w 0xb2e05b857a829f 0x57c0ae80c11535 0x30405243f18252 0x265e0af815d13a2) (w 0x24c6454893112e5 0x28024f2c16b1be9 0x2c845344a73814e 0x11bc1fd4a8588ee))) (q (q (w 0x3360668d5e957f 0x2ea641b8df11bb9 0x3362f983c30199 0x3d40af4cbd8a8a) (w 0x3ec1c84d5f8242 0x4a41f88a65135a 0x4245944dbb8616 0x37ac1908ba89653)) (q (w 0x242453c88569753 0x7d4594816094f3 0x23dc66989ff014a 0x2ca6185806b1abe) (w 0x176a6e0c3930b89 0x377e70585a50bde 0x72405383350ead 0x4240b08a9b0602)))))))))) (q (w 0x382c19088371422 0x269a3abcdeb0a8a 0x182c55f4df58432 0x12c41e188c6957f) (w 0x1240af4e039422 0x18241fc4997932e 0x38360358e09875a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,131952268165252),(21,70125077059527978234519686),(24,70125815077935553447248005),(43,1188963496839159812),(44,1188989885118226436),(48,8560248627436069265541),(51,65289410679056260041703569),(54,900803498022609028),(72,14942214005766452543494),(76,1153027619828244614),(80,1153060608667295901),(81,828762947891437715),(82,95668115996806),(87,35738288791561),(102,55617339782617703566205001),(105,5719862362221666539633259202117651),(106,7969961822626277163157),(107,999920078253367443),(131,4381525416581650894388878852030596),(140,10256632915856673923093),(141,10256777031044749778962),(142,10256777044239291965458),(143,716157013416116371),(147,7932883662153043804294),(150,121504424173632),(153,819742003801809042),(154,4320608862524291282464005604655240),(164,9371954915070881226905),(167,572010485097603104),(168,6383294099119552503872),(186,14698250387),(190,53332622417941),(209,53332488216599),(222,100065961246871),(230,427877700808679444),(237,436900846606229533),(243,1947304459941199242945950717706246),(261,1008911880453062808),(263,139654084813037),(268,127555698188424),(283,33400748069873422789677901394502746174),(293,1324087980348203042),(294,1324114368627269666),(301,1035927981531652258),(306,128105856819350),(307,128105856819337),(310,120409476751519),(324,1085496714423730339),(337,3726467505962992566307),(338,3984965149813551734820),(339,95118695833724),(344,118780356360871540405878788),(354,128654404575399),(357,436900844190040081),(370,1012664271464551554390421651462),(388,106115154313369),(393,9408852905719825440925),(424,869299743725060230),(434,140200082071727),(450,3286111874179291240596150509764612),(452,117656267792451),(455,887298196832829572),(456,109412279795844),(465,11953868503918762827780),(466,11953940561512800755716),(473,8560320691627646886052),(476,1026937276964864197),(477,954875284611965060),(478,1026932878649892996),(479,1026937276964839556),(482,179226167279687),(483,179227241021511),(484,179227241136199),(486,14362935495),(487,15436677319),(488,15436792007),(502,1049460773398061206),(504,7969961814929762885780),(517,14942340130748496445506),(518,46734747377693),(519,923326993851793540),(522,572010484829167638),(523,869299194036461721),(524,986377388634980484),(525,495453140528439334),(527,128657491853447),(539,9298167940976811344069),(546,436895897461399574),(551,1053948427220852890),(552,8117346601489736564869),(553,7010591510956984156304),(554,463922444504809545),(559,1513254010118275088),(569,1008921229187940496),(570,563003285439807508),(577,14647120165776485146642),(581,3837377677628765667349),(596,193137991266166129909121024006),(607,8523395679932774949014),(635,572010485097168925),(647,2150173130585465956269840052797468),(653,8154447286004326498332),(668,1135030266232471708),(669,269902968788186869195566759980),(670,33551602663466231138893870),(679,12913153249393756520478),(680,12913288357382577635358),(690,1008928926708973726),(691,1144037465621479582),(692,1144036915530088606),(711,5192893616967802679702285603061802),(713,633893310382813286000055492757),(727,52594656447348684939755667),(730,7969885235041178214486),(739,3837283095438514462737),(745,247607956756579826726766428164),(756,1071983719337238694),(760,486445391383535689),(765,1040457422434017446),(776,9445881516150320857160),(796,139104127590618),(805,139104127500461),(806,139104127131748),(810,1135039063399366828),(814,59380540940333),(819,1648378493627318318),(820,1648386740300103726),(823,9445818463007631081647),(827,1040453574210543817),(828,1153061708111528111),(830,1080995317913796782),(831,1144046262788374702),(832,1144045712696983726),(837,3837377677628564643910),(895,14499438098204019703812),(899,864775250289164352),(900,14352044320389790793794),(901,1071983717659304106),(902,1062944630822379665),(903,14647012050793696116740),(904,4624944015786097644878689667776516),(905,14794586003383372529668),(906,14794766178158820032578),(907,14610172612439680614406),(908,15089733908562725355524),(909,15089787958356128956422),(912,3350793),(913,14351918195407746891782),(914,14462598659850004201478),(915,14757800630218742456338),(916,14794640053176776130566),(917,15052948535398095282194),(918,121504424476780),(920,3252503),(922,3350807),(923,3186971),(924,3219739),(926,3350811),(927,69827175915551),(931,3252517),(934,3252519),(936,3350823),(937,3219755),(939,2564879737357190565808762280662685263996919873),(940,3350833),(944,11695532999000167858180),(945,3350845),(948,140203907358880),(949,3350847),(950,89070240825351),(952,3219781),(953,3252549),(954,3285317),(956,3252551),(957,3285319),(959,968378385838825619),(960,6788681072540729417748),(961,14610298737421724516418),(962,572024230066503727),(963,3187039),(964,15053020595190753755202),(967,3219805),(968,14499618272979467206722),(969,3252585),(971,89070240825423),(974,8275530160971079356256599788601372),(975,60453080130238292149010564),(978,20604981281222445425494349635869868038),(979,900808995714924616),(980,774708206148550700),(981,139653010940059),(986,1144003375592931454),(989,1026909785281298532),(990,729668911339962396),(991,1035916984536039526),(995,963859390498111574),(1002,954852191243370580),(1004,126456052408487),(1007,106115624050841),(1009,12064467880474358890500),(1011,864780198695960640),(1031,729666712316706840),(1034,1842040421610782748),(1047,819744202422255670),(1050,1053962173263609884),(1062,1134996176338190460),(1065,123155772080193),(1076,1008895386771816544),(1079,454910297112125465),(1088,1319071),(1091,1053963823134769180),(1101,130857387606182),(1102,9298212976966775767068),(1103,77077581325616841105809542),(1104,8043699256026075586624),(1106,1393944955634238029669111417706056277599240196),(1108,53332622811168),(1110,1053962173800874068),(1112,8043735291420164317268),(1114,986377389238960260),(1116,4161200150),(1118,1085473625283469366),(1120,1416263395516071695166875080784786096824303620),(1122,139102448812116),(1132,1135036307035963436),(1134,76776124679023917602144448),(1136,1067479014090506284),(1138,896273505350877192),(1140,106115221610519),(1142,123709958086813),(1144,72846304022956090112057408),(1146,1044950024864448657),(1175,131956832239721),(1176,1182071540700682063872091161532213784660279302),(1177,423386197889835030),(1178,436896996973273119),(1179,1044936279761035409),(1180,391858252256043033),(1181,1058434982672908420),(1182,1085494516138827912),(1183,1153061708514181295),(1184,1153045212618539165),(1185,1013405584475791494),(1186,1062954527030993036),(1187,23575861470594266571079686),(1188,936836693155217541),(1189,1153027619828211857),(1190,2150158270771006118228631549427716),(1191,144296506903552030783294527340900364894212),(1192,3691282452),(1193,1013416030708703366),(1194,77380144848955213675266193),(1195,140200551514246),(1196,17114259626),(1197,486445941139071012),(1198,563003286043754525),(1199,12751986845),(1200,23576710020813959689478148),(1201,1153027620230914201),(1202,1013405584475758726),(1203,828753601908318341),(1204,999920078253711519),(1205,127558852591799),(1206,122604070322286),(1207,572010485164728352),(1208,130857387729062),(1209,2150158270771006118235229424582662),(1210,1004422574141300882),(1211,76472860116369143835926688),(1212,129753983197317),(1213,954858789118541908),(1214,56631627382820),(1215,72846340934460285912662152),(1216,869285998554718344),(1217,436895897662758932),(1218,64382716314343088936083592),(1219,105014568083506),(1220,8892393620598513279169),(1221,8892375604548789969060),(1222,47834460618772),(1223,68010047216041584393093256),(1224,574473094970082794893887996036),(1225,140754602934465),(1226,17114341530),(1227,65288783485254704045408404),(1228,1044941228704391304),(1229,106115154436246),(1230,855785096552407190),(1231,106115691053190),(1232,311984466314865308045613858822),(1233,4161200166),(1234,127008023060663),(1235,574469467638996418572978274436),(1236,1153061708312879287),(1237,8560262142083443769353),(1238,101167352012950),(1239,8412580045369423429668),(1240,140750441873567),(1241,1040450275608436886),(1242,77078356138428424200396934),(1243,12751970451),(1244,8560329682331475583112),(1245,9445872508951737270445),(1246,88521021980806),(1247,1261631),(1248,1085493416627118216),(1249,16912842817),(1250,138548666179608),(1251,139648446742593),(1252,106115221610646),(1253,1148524020670529670),(1254,77380144799410671112683673),(1255,77380587593328782958895257),(1256,101167352111254),(1257,140200082071702),(1258,77077913344507563037958278),(1259,572024229395619902),(1260,76170148613708575527903252),(1261,101167351980182),(1262,563017030879158357),(1263,68010047053911997807755400),(1264,7969961783589587107863),(1265,563003285440069652),(1266,716158662683558028),(1267,1085497268340383914),(1268,1153061707440644286),(1269,1148557008301646014),(1270,1049449226981654592),(1271,12752101539),(1272,12282355885),(1273,1787965339372404740),(1274,86321730322579),(1275,106115624263840),(1276,1040453574143320214),(1277,1044940129259872392),(1278,1153061708514549950),(1279,12282224797),(1280,824253850101874822),(1281,572024230066839646),(1282,68009493651589786521206920),(1283,12752117933),(1284,9445881516150992011439),(1285,66497672366344639771476102),(1286,69825297104947),(1287,468414498119122961),(1288,51682885672982),(1289,131403183644834),(1290,499958389490360388),(1291,71636086715060426458071173),(1292,1744450650320982405170890815881220),(1293,140210792108072183817423701499176711929860),(1294,486445941273698340),(1295,9445881516151193215159),(1296,1153027620230922393),(1297,1153054011597390025),(1298,130857387352169),(1299,1148550411701772471),(1300,1013430327178879174),(1301,1085496718383702214),(1302,77380587593335932066791632),(1303,9408979020804519690448),(1304,1153027620230865041),(1305,50583239426073),(1306,12953510042),(1307,3691397127),(1308,1040457420353355922),(1309,968375087236694169),(1310,1139539909952176268),(1311,554002134774620196),(1312,423386199232012313),(1313,1062962223612461213),(1314,752158319288533062),(1315,141304223744096),(1316,104465954168995),(1317,6789149506834017755287),(1318,46732599918617),(1319,118210252169369),(1320,46734747664409),(1321,108308070047764),(1322,69822255308792518939517015),(1323,454914145604149268),(1324,454911396825079828),(1325,3837377677627759034388),(1326,3726679198787327729684),(1327,454916894383218717),(1328,436884899660742676),(1329,3579096243393221804052),(1330,972895730301067417),(1331,106114617524378),(1332,50583374045252),(1333,968375087236694163),(1334,8264871014483444801632),(1335,141304224292990),(1336,50583374045204),(1337,824253850101792785),(1338,127006345199799),(1339,1139523417277759645),(1340,8486466138791429718084),(1341,495453140528439366),(1342,1153061708246114494),(1343,436899746758762521),(1344,463926292795432998),(1345,391847256133091353),(1346,3579091739247999885385),(1347,50583239426068),(1348,1582191373794443236556237485244420),(1349,67626139820052),(1350,1071984270166909129),(1351,563003285440184340),(1352,70126220906306276448305305),(1353,454910297112125460),(1354,101166210940965),(1355,6789149444153196879892),(1356,46731391868936),(1357,828762947555868816),(1358,3837359656632313847816),(1359,3691298838),(1360,139654889734270),(1361,1148550411701772486),(1362,423386199433338905),(1363,247711724743057416),(1364,1044945626817937561),(1365,87045795246994351309627408),(1366,860274950338150547),(1367,14351864145614343290884),(1368,8117346601489669456017),(1369,69827377741886),(1370,53332421566534),(1371,1148550411634417830),(1372,1085478023464272017),(1373,16175128751),(1374,10293634499191645536262),(1375,8892303531561723240584),(1376,11611168908),(1377,563009333559468052),(1378,140203706269879),(1379,54429986775078),(1380,1153054011731714253),(1381,47834460635158),(1382,1153061705292906656),(1383,129753983131781),(1384,3837377681477190885412),(1385,140750441676953),(1386,50583374045213),(1387,59380540940324),(1388,131957100593356),(1389,463918596079820822),(1390,69822255308792517261770839),(1391,65289927187904618030112904),(1392,1148522920622030982),(1393,1143997876692230165),(1394,8560284664479895593158),(1395,995415928669397190),(1396,1062976521021980845),(1397,118761685827679),(1398,633898146455031147736273125577),(1399,104465954169007),(1400,455614528670731918530657288326),(1401,1085497267937902629),(1402,1013430877136019603),(1403,4501496501875354673202),(1404,77380661380305079072645321),(1405,1392703),(1406,140202833617053),(1407,981889182975885458),(1408,12751904915),(1409,1062944631225032837),(1410,140750441676863),(1411,936859234150260876),(1412,69827377856604),(1413,140750441922593),(1414,9445881516150924902601),(1415,7121163872514973270161),(1416,140754602696864),(1417,9445737374569804587130),(1418,8117540287062857990291),(1419,9371815289185559879774),(1420,9445818464105129156753),(1421,140202833617056),(1422,14832853182),(1423,981896881704902803),(1424,29319919527919614859747397),(1425,106115624075417),(1426,1085491218207981728),(1427,76171182126836442606182533),(1428,294039526168946622116051904540085286871126),(1429,12282339491),(1430,9445881516151260446895),(1431,12752183431),(1432,121509793603754),(1433,968378385838825631),(1434,65288156192370657375739954),(1435,1044936278888554535),(1436,9297888682611179692097),(1437,534845713462633787396524007474),(1438,16107405437),(1439,15772139693),(1440,2576128491667288936085706539925510),(1441,1085495068914647213),(1442,1582186419313723367543556622385158),(1443,779216205030596753),(1444,77380660686673759569330201),(1445,1040457419145388178),(1446,1053962173263740972),(1447,8191327264456268013720),(1448,274854729019061305799199555590),(1449,1053962173263904832),(1450,50583239294995),(1451,1139541013557887076),(1452,1139541013557887020),(1453,382836206641291283),(1454,2576128492272046993798200480104454),(1455,1153060609002799277),(1456,3837377677628094578708),(1457,218259903807559),(1458,30830265051100522454581254),(1459,2576128492272047016320048250077190),(1460,123314344747336099095494722),(1461,17614238568164229386743440200291106820),(1462,436895898602283033),(1463,1053962173263822902),(1464,1080995318115123374),(1465,83014805782536),(1466,119688341966159519812812806),(1467,688333048816540436867087261714),(1468,70126220505434775140098130),(1469,1677885447),(1470,105563586273308),(1471,53332421550100),(1472,114905475432480),(1473,954852741401976978),(1474,8187830322),(1475,8523825231),(1476,25692736069540179337207812),(1477,688333048816540419273290604562),(1478,52232909922324),(1479,15952663001186538795149480332208685060),(1480,141304223744064),(1481,5704802324),(1482,105784551419031454325391380),(1483,16913006748),(1484,141304224292960),(1485,168797668211071234014984479319514989953044),(1486,46734747738132),(1487,490942942623146004),(1488,6510207008),(1489,46734680629268),(1490,141304359002208),(1491,2147688455),(1492,569517103424944602063198494785),(1493,307041169819196846699693965332),(1494,283744370790965268),(1495,118479416146543790589607942),(1496,139104126533676),(1497,1085496718316462281),(1498,1139541012483932224),(1499,7932991746893222142014),(1500,1135035763589218428),(1501,76168709938840602607198332),(1502,7231902889800170152069),(1503,144294679113638350865364395617479913684996),(1504,12214222855),(1505,6174711875),(1506,6510313551),(1507,50583642480708),(1508,13466600604851732316226),(1509,386269332112014665571836854288),(1510,2048768509300306193827614299308036),(1511,1153061708514549982),(1512,468430991665971238),(1513,4685954937063872413766),(1514,486447590608248900),(1515,549493036313624595),(1516,122604070346814),(1517,46733807747091),(1518,131400163344478),(1519,81919455436868),(1520,549500184615862322),(1521,3984965149814021595204),(1522,572024230268117079),(1523,77380660763244851725328454),(1524,572024229194113079),(1525,14499438109751106387972),(1526,77380144799408472895103136),(1527,72846340934460285912645768),(1528,65289926796041414078832660),(1529,12064648055249806393410),(1530,38387305919409498479984711),(1531,69823350890518),(1532,72846488485888830138253452),(1533,9298014792197107384444),(1534,55528692809733),(1535,2109625640120602663034315274764292),(1536,436865108451442708),(1537,2515182218282429383216080781099012),(1538,65289927250954462520598674),(1539,572010485164728400),(1540,4058752127208774099017),(1541,109407715909654),(1542,423386197889835033),(1543,69826371108955),(1544,4058752127208035762198),(1545,101166211170313),(1546,2576170576490284032236265043787782),(1547,572008833883758630),(1548,51682885673030),(1549,1148550411634393254),(1550,1067461420562292834),(1551,68726725304412),(1552,12027736556553041010760),(1553,1044936279761002629),(1554,563003285574426649),(1555,119990389043703778608463876),(1556,4612172464368527310916),(1557,855785096552390815),(1558,999917329072046233),(1559,11207688247),(1560,1044962120431026231),(1561,47833453846550),(1562,77380661303740036713791646),(1563,463922444504735766),(1564,8560226109437932765329),(1565,1153054011731607753),(1566,53332622319625),(1567,1085494519158866093),(1568,1148550411634614487),(1569,140750441652377),(1570,999917329072070854),(1571,869290396399935622),(1572,1085496718383702182),(1573,140203907358895),(1574,119989614136312752498589700),(1575,9335137996365679427757),(1576,1148557009375518910),(1577,140203907670214),(1578,468430992672432175),(1579,1085494516071473288),(1580,1153061707843117231),(1581,207996898847158477818741964804),(1582,140754468831325),(1583,140754467790941),(1584,9408924972109151084678),(1585,968391031162069145),(1586,64382716314359581811826824),(1587,127005875183766),(1588,4460688068078809726915169061851819083729092626),(1589,572010485164761120),(1590,3984965149813551693844),(1591,563009333223923732),(1592,9297843613623650861104),(1593,8117553765421515694142),(1594,9335137999664684073153),(1595,16913006621),(1596,116558433329173),(1597,1026937276964839561),(1598,40134322102277),(1599,8117526769666905841817),(1600,1071983719471456422),(1601,1044945626817921169),(1602,1044945626817921177),(1603,1144045712898310318),(1604,972894631258988677),(1605,572024229395415071),(1606,7951019038277249810684646955024390),(1607,1085480221749313693),(1608,17181450423),(1609,36225682133949363550858186775445250181),(1610,7121298997547835302022),(1611,1044962114592628775),(1612,1067478470241067140),(1613,31435871780660140518457367),(1614,105011884277854),(1615,1058469072567173276),(1616,436900846605959197),(1617,1044961019980480645),(1618,572024229798092847),(1619,12953510045),(1620,69521130406317959513022486),(1621,1044936280230658181),(1622,1044936280230731909),(1623,12349530247),(1624,9445881514501187780822),(1625,5903665253400882323589),(1626,9445881489759491301510),(1627,140754603065527),(1628,69827377872990),(1629,138551351246872),(1630,55617339782617703767531593),(1631,101167352037535),(1632,572010484829044798),(1633,144296506903549554903474224508181382479876),(1634,3837359656632179630088),(1635,990878239617605772),(1636,436899746289295377),(1637,4686026994657910317094),(1638,3726679198787327729689),(1639,1044936279626752133),(1640,1153060608667132061),(1641,12349530287),(1642,64986884076261718455615622),(1643,995351048690933780),(1644,127008962560166),(1645,1153027619761135750),(1646,828757450333233285),(1647,106115221610662),(1648,127008962560183),(1649,3984965149813551734804),(1650,130857454854279),(1651,16913006764),(1652,1144042962843959422),(1653,468429893161000965),(1654,3579060193705750372372),(1655,15772000410),(1656,463926292661215268),(1657,139649520484417),(1658,1144036915731415198),(1659,9371950397727291392154),(1660,1144053409479237758),(1661,72846340934452039239540872),(1662,628940037260355104867970351230),(1663,1139543211641413805),(1664,122060556427421),(1665,132506923622573),(1666,990912325082054796),(1667,9298244510966569345148),(1668,9298244510967307911292),(1669,8117436673481881297029),(1670,76473450488741795449978934),(1671,15772164271),(1672,15906726078),(1673,14698397853),(1674,96218878607500),(1675,121507108528153),(1676,13540261456164526620678),(1677,15772139695),(1678,1153054011731804365),(1679,69827176415279),(1680,1062944630822379653),(1681,1153060609002922204),(1682,21103725760616665366375855197088481352),(1683,17114341546),(1684,990912325283455116),(1685,106115086336028),(1686,9372031488361993412782),(1687,486444290798067732),(1688,50583239335955),(1689,50583239802905),(1690,486445941138948116),(1691,66498447125092136012382340),(1692,995412078767349824),(1693,47832917008409),(1694,572025878663061566),(1695,11611168925),(1696,6383339138412951937122),(1697,15503564963),(1698,138551351492662),(1699,1085480221749362828),(1700,1026937273474383893),(1701,828762947891363974),(1702,7563944286425678323845),(1703,7084410011900531949695),(1704,463926293131075657),(1705,139654889570430),(1706,126456723120230),(1707,69823350890534),(1708,30239120105491),(1709,138553901711462),(1710,1148550411701772454),(1711,65288783485254154289569928),(1712,283744370790965256),(1713,9372085521654668328988),(1714,9335047913369357680668),(1715,8265145767599912755355),(1716,77380661380299579030896774),(1717,14497276039),(1718,77380587593335931865243849),(1719,70730204146716229030150216),(1720,77380661380311127124877513),(1721,1053968771273293926),(1722,1148550411634352311),(1723,8634058123378244501636),(1724,101553347939368097936900112),(1725,1053965472738410592),(1726,1053962173935091798),(1727,77379554490086765215948960),(1728,554663635604186041877978603668),(1729,828762947354493062),(1730,140200014823574),(1731,3837341646082565283910),(1732,8634085144973324542048),(1733,131956697792617),(1734,9335106465118087782454),(1735,138552692867137),(1736,138552693751892),(1737,123616391595156640022708228),(1738,1148557009174143198),(1739,58034416793731346417614912),(1740,7969822193443696459909),(1741,1148519072331407504),(1742,905319193217540233),(1743,122060489080989),(1744,1053967671761666148),(1745,783714856385847430),(1746,534855083523274098506038673542),(1747,1053962173263577112),(1748,1153054011731837159),(1749,869290396399902854),(1750,77380661263192244219936902),(1751,9445881516150924845201),(1752,7969700589106730508421),(1753,76473302901278407562469462),(1754,571992982765573556913983725632),(1755,79792941346134117385961476),(1756,118780688316698123323883524),(1757,7969961814378262241426),(1758,53332153114653),(1759,6789226066378147176598),(1760,887268507200036900),(1761,344403642622235656689043412658842315587717),(1762,64079451742694310860136532),(1763,7822149156714415562836),(1764,7895936133009253769302),(1765,9297888682611179692156),(1766,6789108968389319229585),(1767,132506654916791),(1768,436900847075991583),(1769,9334975827192111595653),(1770,729669461565677652),(1771,21103563479053288078062407182604320830),(1772,963840145755758654),(1773,628950013370509887601208983725),(1774,572010484829167686),(1775,8486204890978298896422),(1776,76170222797018134007783446),(1777,1040449174485983398),(1778,9335038877586894831764),(1779,94568469504044),(1780,172883715212100837664991919292865285586950),(1781,117658213859393),(1782,6308945927),(1783,7379400247656378327068),(1784,8486403079599613861916),(1785,76776124651994073097543806),(1786,574469467639095497764780425348),(1787,314473646016451012196487979058),(1788,436900847075991615),(1789,76775054691297648394346644),(1790,1643068315886424186586741948481542),(1791,21103969127245965758816601282386788358),(1792,1085493415888846988),(1793,7822320263809481760790),(1794,172883715090398951496483933214628271816710),(1795,138548934615068),(1796,8449581680389965529224),(1797,126454307012673),(1798,8449581680389965529241),(1799,139098690715676),(1800,138552827101249),(1801,55617007876359857164566661),(1802,138553900974145),(1804,139103656788052),(1805,138551887462465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475727,get4 s2475727 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475727 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac30580611be9 0xfc407a8dba80c3 0x37240b14dbb8616 0x29e403281f51a7e) (w 0x23244ff8399014a 0xc2c6578b2919a6 0x1eea53cc90711ee 0x26b4709899701ea)) (q (w 0x2844669810913fe 0x32bc35386a911f6 0x41a594c5450616 0x384c4cb806501ea) (w 0xc041ae835b014a 0x32bc3548e030212 0x2f7c4cb41078616 0x32a41cc810913fe))) (q (q (w 0xc2c08388fd119e 0x41e59485450d52 0x23fa4cbcdbf02c1 0x2844669897b157e) (w 0x1ac4cb8109024a 0xf44354830b020e 0x5246dd8a790a8a 0x20f2083c6a70d52)) (q (w 0x90c6ef49978642 0x4a453283030782 0x2ea4035875694f3 0x524083899714f2) (w 0x41e35386a90616 0x29ac4d68d990721 0x964185812914ca 0x187c0c5831a8eaf)))) (q (q (q (w 0x58c107867f11ba 0x29403281f5127a 0x226c65f82ff059e 0xc2c657875704b2) (w 0x83e0a481070317 0x37ac2a2830b15b9 0x26e233fc1490eae 0x226e12c85fd1696)) (q (w 0x1514256869b14a9 0x83c33f81069373 0x222429f8ca0820f 0x5840e486a90976) (w 0x36ec1e7882b00d6 0xc2c0a4812914ca 0x57c07d87e6841f 0x19fe1858d5f135a))) (q (q (w 0x284452ac6a91111 0x19fe035867f0212 0x7a42298335046d 0x220c035816103ea) (w 0x8de1858545019a 0x1514066867f1105 0x3fc3f344538616 0x26b40af89850cff)) (q (w 0x224a532c06b0616 0x2994090806180c2 0x220c3e98dbd1112 0x20ac1858545019a) (w 0x83c1e8888b08a6 0x36d2107c1491122 0x41c10784538eae 0xe42083c30b0292))))) (q (q (q (q (w 0x2e5a107c98501fe 0x57a4c2c1491b76 0x299618589ad1672 0x299408483231bc1) (w 0x356c0668e1b00d6 0x299670885450616 0xc2c0ae8dcd1535 0x7d46c14a7981fa)) (q (w 0x49407e830b02c6 0x1946c14add94f2 0x299453c812515ba 0x26141858149195e) (w 0x26160838b97020e 0xc0a532c3231099 0x4244dc4a798616 0x1d5c1858e1118ce))) (q (q (w 0x26160838149130a 0x1abc23b84ff1c09 0x18444449b98a8a 0x33409088831372) (w 0xf444458545046e 0xc2c0a481371b76 0x22443e987d1110a 0x26142298895172e)) (q (w 0x1861858149020e 0x7a44ce835b0149 0x57c0b08a6d03ea 0x2442083c7ef0616) (w 0x1441f183990d4e 0xf0c2578109020e 0x23e423b88cb0be6 0x19a083c14900c2)))) (q (q (q (w 0x216469f8a0114da 0xc2c08387ef063e 0x1844828913111a 0x19e35481491b76) (w 0x19c41d83211119 0xc8c446406780c2 0x1840338107922e 0x2946f18a4880cf)) (q (w 0xc0c090812510d2 0x1fbc185805f00ca 0x24f448a423784b2 0x19c3ab82370616) (w 0x332030c14900c2 0x2802033c5450616 0x58c0fa8cf31006 0x2cac67942378616))) (q (q (w 0x357c11b80fb0f6a 0x225c19088450616 0x1ca211bc0610292 0x5743998af1056a) (w 0x117424880dd0232 0xf942a381090ada 0x17cc1e184ab1596 0x8dc028806b11aa)) (q (w 0x249c6dd890f08ee 0x20040a482eb026e 0x2114185880311e6 0x18444b89190642) (w 0x18462b892a8233 0x62c49642378232 0x24841cc8a6909fe 0x1ac46a83cd19b2)))))) (q (q (q (q (q (w 0x9643ab890f046e 0x52419088450232 0x240c0308919112e 0x1aa4550411980c2) (w 0x83a030c0610232 0x4a463183f1135a 0x175436d41198616 0x1a9436785d88293)) (q (w 0x216c1cc884e8317 0xbd40658490841f 0x2f0c37f8beb08f6 0xf42758436846f) (w 0xf8e03d819d032a 0x1ad45e0844d16a1 0xfc65f48a0d0db6 0x1e4221bc07b1b85))) (q (q (w 0x1adc6eb877709fa 0x275c22483c70d6a 0x114e2508dd91bba 0x1b5c15f874d0499) (w 0x169c2d48ac70f06 0x170421684f30d32 0x15b61cc85c515a2 0x3792059c0b30595)) (q (w 0x10b42e242cb82de 0x1cc4000811a8eaf 0x68c3928717046e 0x6e41b440019992) (w 0xda63f183c6846f 0x365a400c12313e9 0x37f42ba498581f6 0x1a9c44a499d8af2)))) (q (q (q (w 0x2b1e4be856c9373 0x2b762d485a716d5 0xbe21dec0370779 0xb9217cc043008a) (w 0xc8c43d42e583a2 0x2ce607a88009653 0xe7c5a8cbc90c61 0x11425d4cad712fa)) (q (w 0xec1fc445181f6 0x1b346924bc99322 0xb4c1b746cd8d6a 0x37a43308ba903c6) (w 0xe641cf86cd0dae 0x16942f7854312fa 0x1b3605b894685a7 0x2925d4c4ff1371))) (q (q (w 0x33bc00b4bdf8506 0x147c00b4beb82da 0x8dc0ca819700fe 0x26dc18d828b0506) (w 0x1b6a650c0f502da 0x325e4d18ddd192e 0x5da654c6351159 0x3945aa4cbf837e)) (q (w 0x11dc23d811a96ab 0x33661d885ca9993 0x1c6a5a8c42716a1 0x199c29e87b908b6) (w 0x15ec15f85d508b7 0xbcc49a84ab0db6 0x1a7434d86b50d6e 0x34962a2833b17d2))))) (q (q (q (q (w 0x32fe18a8cbf0635 0x2e1645d86af1709 0x19fa4f0c9e11171 0x3f45cb467f81ee) (w 0x360e18f88649abf 0x5340aa8d1515e1 0x7a468a80a495e3 0x36340ce8ab11b2f)) (q (w 0x8e407d807b147a 0x211c1538ca1105e 0x1ae41908d831052 0x360e03088650f9e) (w 0x37ea563c5f5158d 0xf3c00084c109e2 0x128408485cd0492 0x217c30082729b33))) (q (q (w 0x8841138d9910ba 0x1a9c42d820f158e 0xcec09b84cd109e 0x55c6ab824317ee) (w 0x1f24425815302aa 0xc844138d8310a2 0x52422941579092 0x215c1e985451bba)) (q (w 0x1ad45b5414989ae 0x2edc24986a501ca 0x169412483cf0002 0x355c19d82d90b9a) (w 0x62508bf70212 0x9d42f3805111c9 0x2394300885e91cb 0x89c117800110ba)))) (q (q (q (w 0x83c2fa8ac70442 0x55c42786a710b6 0x355c1218149099a 0x212c3e488510676) (w 0x66c181371092 0x8ac0a4c399158d 0x21fc44286a7111e 0x18b42798bcc82af)) (q (w 0x170456880f301ca 0x17d41cc8951054a 0x220c353888f0456 0x1f4443f8885099a) (w 0x325c2ea889091cb 0x2b1e2a289a30db6 0x2b1c1a08ba91339 0x37743e888850c12))) (q (q (w 0x151450881171b7a 0x2b1c2ea89ec96d7 0x27b62a289a30db6 0x170c1e3862717e5) (w 0x13cc2468bcd12fa 0x27b41a0899d09fa 0x223c11582e901e6 0x284408b811516d6)) (q (w 0xf4c2a28dbd1bba 0x1f4447284d71116 0x418f888510fe 0x66c182d9026e) (w 0x2224472c31f10a9 0x2bc54e40018002 0x91412383c90e2e 0x1ccc39886ff0ef6))))))) (q (q (q (q (q (q (w 0x2da25b5c11b0e5e 0xdbc35a82d50eb2 0x15240e881a317d2 0xbe45b5808b010e) (w 0x17044574b6b8676 0x2fce5b58387071a 0x17c64bc23904e5 0xa9c65087bb1b33)) (q (w 0x2fcc2f685f5132e 0x90c14a86b9026e 0x10dc0aa826e97e7 0x32843d3805f0472) (w 0x10de35c8831054e 0x36d6226844b0db5 0x3cc0728bf3086d 0x128416c82e901ba))) (q (q (w 0x90c5fb8321099a 0x2fce19d8db51aae 0x1c2fa87490461 0xcec6da82f916d6) (w 0x32843dd47498426 0x741178997054e 0xb9c5c94b6b8d72 0xa9c5de87ba9727)) (q (w 0x124c1c98399132e 0x1d2406480e508f6 0x2fdc14a81371726 0x1e9a3a4c2211aae) (w 0x10dc1538ca101f6 0x2fcc5b587491062 0xc846ab82430d4e 0x360c00086b900c2)))) (q (q (q (w 0xee221bc4cd0942 0x554165474994ee 0xfbc1d582751afa 0x8e403d803d147a) (w 0x37ac1538ca10f8e 0x286a1f7c06b0d72 0x3494229893503c6 0x37407983ef1727)) (q (w 0x37641e982d9146e 0x355c121833b1b6a 0xfbc1538dc8977b 0x2e4c1f7c6b91bd6) (w 0x1a9c5de895116d6 0x37646ab8db50486 0xb6451b800100c2 0x135c1e98d830676))) (q (q (w 0x2b742e04437886e 0x223c2fa839915a2 0xba407980e50d4e 0x2b763e8887f110a) (w 0x68c64686b516d1 0x1ccc08d808b010e 0x2e4e38c87130dfe 0x34825dec0e517b5)) (q (w 0x32842f887e70c46 0xbdc1a0824d054e 0x1c5c9874f1172 0x89c117882b177a) (w 0x1a9c447839914be 0x13344418add0442 0x1ae403081370942 0x1f4443f888505b2))))) (q (q (q (q (w 0x5bc1d58b52800f 0x1ec228803d147a 0x32843f3823901f6 0xd044ce84f1054e) (w 0x284441589ed022e 0x1ac2a28dbd1bba 0x1f4400384d71116 0x18409b8437110a)) (q (w 0x1e0008d830d72 0x17c03d87490079 0x72416544378472 0xfbc1d58d25115a) (w 0xf451e8437099a 0x17c11c807b0d4e 0xa9c6508dc70faa 0x355c1908243106e))) (q (q (w 0x22243f288a311ae 0x1ae40308001000e 0x175417940019b06 0x114c6ee86db141a) (w 0x2ff2003c33b0a8a 0x2dac4a843ef81e6 0x2dc2be443781e6 0x1ca405bc1e306de)) (q (w 0x46c5c98733048a 0xbe45e18b550346 0xcec6da8d5717ee 0x2dae67b83168e93) (w 0xb941b780b305a9 0xb566da8b690eb2 0x18425d87ab16d5 0x360c5fb81090002)))) (q (q (q (w 0xfc615f83f085cb 0x377436d81e30786 0x15146928007126a 0x2dae19d8db505f2) (w 0x66c0b78a77001d 0x8e403d84f1147a 0x10dc6e487c70e92 0x37ac1538ca10d4e)) (q (w 0x376418f8b6b10ae 0x18409b8d5705ca 0xb966c1833b0d72 0x2e4c08d82451579) (w 0x1d2615c86cc886f 0xdbc2be82bb0d99 0x2fce2a48dd097b7 0x305a690cc8f1bb5))) (q (q (w 0x2dae19d854516d6 0x305e1b787490af9 0x22e045854905a9 0xb5636d82bf05a9) (w 0x2e4c12389b31121 0x8ac1f7895101ca 0x55c3538883111e 0x1f4443f8885026e)) (q (w 0x22e408489a305b2 0x26cc44141579116 0x84c1238add1122 0x1d8c5b44add85b2) (w 0x16cc35286b50666 0x11ec5aa8bbd12a2 0x223c1f78b9301ca 0x21fc44286b90d4e)))))) (q (q (q (q (q (w 0x2e4a6ddc2d90fa2 0x2d544a889830052 0x2b746dd850101e2 0x221409b888b02ae) (w 0x4244d187d110fe 0x84c12641579172 0x223c3a8856d15bb 0x22444ce85fd16d2)) (q (w 0x1ad415f88830bda 0x1b6c4f68ac70baa 0x36f46ee89d7022e 0x268c45c81570a8a) (w 0x1f4443f8885026e 0x15b62fa8ad082af 0x22444f6c5ef14f5 0x12fe25c84bf0782))) (q (q (w 0x19de12386771121 0x1d2c1e289ed0499 0x19dc38c86ff0efa 0xfbc115856d1106) (w 0x222c16c87d110fe 0x42425f467796aa 0x19dc2b682f71106 0x22144ce853f0da6)) (q (w 0xd041a182d90fa2 0x49a25fc22b1116 0x220c44989b31576 0x170460a85f5014e) (w 0x25f45e688910d4a 0x123427e84f30912 0x8ac4a884bf01ca 0x4dc353888f07de)))) (q (q (q (w 0x1f4c3e8887f110a 0x55c1a0834305b2 0x224a093c32b1116 0x1ec01e83b9191e) (w 0x12fe11c805f01f6 0x19de0b7851f09dd 0x14fc25f83ab16a6 0x1f444428137133a)) (q (w 0x3ec03d803d147a 0x12fe11c805f1056 0x2ac40b58bdf0629 0x3ec25f84f108a2) (w 0x20ac4db86a70fce 0x186225fc9ef0fa6 0x1d2c13f824d0cc2 0x1bfc17b87890eaa))) (q (q (w 0x16ec5c987190e1e 0x1a9c4478227073e 0x1244014869b0d3e 0x2d544a8898316fe) (w 0x212425f850101e2 0x21fc4428137024e 0xd0c19a82d90fa2 0x360c00081570682)) (q (w 0x17d45b1412785ca 0x1ad44be85c10f06 0x2f344a886a5091a 0x212444783ef0456) (w 0x12fc27e84f31752 0x28446ee8115133a 0x49c2a284771b7a 0x55c19a83430682))))) (q (q (q (q (w 0x21fc4428001026e 0xb946c182d90fa2 0x36c46cb815a824f 0x2402f823900f6) (w 0x239415387d51b8e 0xc8408488371672 0x55e47b86b917ee 0x1b6c13fc5d507e1)) (q (w 0x45c0f18d571982 0x1f9403088b91a4a 0x151419d88d71146 0x4093888902ae) (w 0x147c22840019b06 0x8e41f1412782de 0x2ce469f8a6482af 0x381c4e1815705cb))) (q (q (w 0xf4c0038e1082af 0x2bc40ab400789ae 0x17c07d807b0472 0x270c00382e50012) (w 0x1f9a003cd451c0e 0x15144458b3912f2 0x339c3118d3f1bfe 0x1f44442813713ba)) (q (w 0x225427f86af1056 0x2252003c00702af 0x31dc00343f1865e 0x36c46cb83e2800f) (w 0x17c07d807b0472 0x2fdc3ff82e50212 0x35144e18b970646 0x37645b58e1085cb)))) (q (q (q (w 0x1c6a282e50676 0x22541978156800f 0x1e0008061000e 0x55e59c8d3f0fcd) (w 0x600080071b21 0x78c13f40078d52 0x349449a8cc10db6 0x28dc6ec8d571b6a)) (q (w 0x9fe2a2833b05b2 0x2432172c1bb0acd 0x9fe6a2832304fe 0x146c0cd43e3898e) (w 0x56c25d87ab05ca 0x17c03d8bf70212 0x3f469f8801109a 0xc8c1908b9719ce))) (q (q (w 0x1c1f18d45090a 0x18413f800100c2 0x1c64395427f800e 0x12ac1788bd085cb) (w 0xf8e2f983c30962 0x1782228c5f51429 0x171c2bd44bf8bfa 0x17d4228845b12e6)) (q (w 0x22141c984bf111e 0x224432f87d110fe 0x224c30085e0897f 0x32e41f1865f1122) (w 0x220c1e685451a7a 0x225426384d31116 0x225435789e08a37 0x5bc45045c79116)))))))) (q (q (q (q (q (q (q (w 0x55c6448317062a 0xcbc415832d1092 0x222c2e38335112a 0xf8c25f41578a36) (w 0x2f942508883079a 0xd0c35785451a3e 0xe3a1f1c8951a7a 0xebc6738d3f136e)) (q (w 0x140c27a849f07c6 0x34f46ff833509e2 0x55c2a2832f1056 0x221409b8d5f0a36) (w 0x225435787d30fa2 0x9fc4328001000e 0x323c46e400180c2 0xf41dc84390a66))) (q (q (w 0x17c11c86a700f6 0x328469f8a6d10d2 0xc8418f883b10b2 0x1e0308001111a) (w 0x35ec0b7851f0335 0x1ec51e803d0756 0x34fc53688690472 0x21620abc06b1942)) (q (w 0x1840ab827f863e 0x22344298001111a 0x1e3548001000e 0x55e119825304e5) (w 0x60008007020d 0x49c67485331a41 0x1ed411c807b147a 0xc7c43182a71942)))) (q (q (q (w 0xc8442286b9112e 0x1e000889700c2 0x2a82030c6a91205 0x1b62000c001000e) (w 0x1e35b85431bf2 0x10c3f284450f81 0xeae2148756820f 0x20321dcc6b50db1)) (q (w 0xe2c1c388a314a2 0x1adc2a186d887c7 0x146e52985ca897f 0x34cc01082271711) (w 0x78454c84451466 0x2c0a2e3c80710b6 0x369c407863d0516 0xa9c299851f17d6))) (q (q (w 0x269440f474b8d72 0xb4e2a282d31032 0x16bc0ce807b101d 0x16a42f785d68eab) (w 0x1de4387881f078a 0x20645ba86d3134a 0x15e4053854505a6 0x20443aa81c9041a)) (q (w 0x2a1c2b680dd01e6 0x1d561538b55178a 0xf144d28bd3103d 0xe7c3be88190f06) (w 0x204434f84770b72 0x124424a87190e1e 0xb9c117822714ae 0x1ae440e874b0eaa))))) (q (q (q (q (w 0x2d544ff8007178a 0x16e64f880010d4e 0x89c39787710749 0x2e245d1811d07ba) (w 0x15f40108a71092a 0x11140768a331a66 0x171c2dc81e11532 0xc7c0008b550d4e)) (q (w 0x18f415745b997e6 0x14cc28f88ad1162 0x170c2118cc28b8f 0x2d4410b80eb01be) (w 0x1a6435a82b705d2 0x1b5c3a486cd0d3a 0x2fcc5e28bdb06de 0x1c3215bc1e10afa))) (q (q (w 0x22b43ea86511926 0xa9c59f89b7062a 0x27fc4f8897b0d72 0x884325870c8d9b) (w 0x34043668335056e 0x1d435388fb0b8e 0x15e44bd84570a7e 0x21540f089f10afa)) (q (w 0x1ae44ff85b9102e 0x1c18f83e3020e 0x89c43a40078002 0x34cc35380211712) (w 0x78454c84451466 0x2fcc003880910e2 0xfbc21b40078002 0xade16c8bc5103a)))) (q (q (q (w 0x10de5f98bc5182d 0x2d545b586a7056d 0x2dc21b81e1102e 0xbac19d8d5717ee) (w 0xf8c0838bf3000e 0x2062003c31f0002 0x114c40f8811134a 0xade2e0897d0bea)) (q (w 0xba440882d31419 0xb4e409848d0732 0x1a841f78bbd1799 0x13cc27e82d3056e) (w 0x8e469042b79026 0x26dc0b7880f1b4e 0x1ae41538b3f062e 0x207c5128c6c85a7))) (q (q (w 0x197c330860f090e 0x1e0c35a86d70d4a 0x10de4098bcd0e1e 0x280438686471041) (w 0x10dc064880f0012 0xb8c173822f044e 0xb4c19a82b70442 0x2024403881d054e)) (q (w 0x13f418f86b90002 0xade27886a709e6 0x1640438b8b1879 0xe8437f871f0e5e) (w 0xb6c16e886f14a2 0x1ad43c842d38d46 0x1642d9871f0d4a 0x2e2221bc86f14a2)))))) (q (q (q (q (q (w 0x2bc21b869b1916 0x7845d084451532 0x3b4174822707de 0x30f436886a488a7) (w 0x2e2452884370b66 0xba41138453067e 0x111454c82d307de 0x10de0f08ba101da)) (q (w 0xf642bd8ddd16ed 0x1cbc3b783a507ba 0x294401186ff155e 0x114e35182db05ba) (w 0xaec39a8b8b0db5 0x13f435a8c1516d2 0x47415d8abc8b73 0xaee2dc89d70dae))) (q (q (w 0x1eec03d864d0565 0x88442d82bb0192 0xee404542bb86de 0x2e8405782bb0a92) (w 0x5bc53b8da08117 0x22c19a8b3f062e 0xa9c22982e90442 0x1114076843710b6)) (q (w 0x1ae415b81e11532 0x1a9c27984fd063e 0x8e403182748117 0x2f342e0880f0bda) (w 0x394246881113ea 0x13f44a8814901ba 0xb641f78db509e6 0x9d429f83ec8293)))) (q (q (q (w 0x204435a806305aa 0x203c2d983990d4a 0x2e4c064847b177a 0xfbc0a48221044e) (w 0x201c40e8819054e 0x2dac16c86a70d72 0x36d400082eb061e 0x4246ab82430676)) (q (w 0x84c544414997ee 0x254415c8021056f 0x2a64076836f015e 0x2fdc6da814903c2) (w 0xc7c045833b1aae 0x152433187288117 0x1c5435a86d90dae 0x231a0a4c5130f36))) (q (q (w 0x17d447e88f7134a 0x22a41d5897d0a8a 0x12fc0a442bb8852 0x22c411c8a768293) (w 0x26dc18a816f0faa 0xb5635c82a7062e 0x8846808a3d1159 0x108445482bb0a7e)) (q (w 0x1d416a83350292 0x27c44ff897b014e 0x52646b84f10d72 0x33740ce88810419) (w 0xaee4fa87d500f6 0x42415d80dd152d 0xb646ab8bf70486 0x23140a4830f10e2))))) (q (q (q (q (w 0x205c42a81e1054e 0x1ae400384f10116 0xc8400083e3020e 0x32947054007863e) (w 0x37ac418896113f2 0x1a6c05883dd0a7e 0x15e453884950042 0x2fcc5198d330afa)) (q (w 0x3b40f08a991066 0x22e41b84450212 0x52610982b91511 0x25441b780af07de) (w 0x10dc19d82d91aae 0x22c27e86a7132e 0x2a6422280ed029e 0x201441b883303c2))) (q (q (w 0xf8c0838321000e 0xb4c22940078002 0x1b640e6854e8117 0x89c38787a316ea) (w 0x280405386a71222 0x22ac46f80011036 0xc8441d87ef0fda 0x2e3a083c31f10b2)) (q (w 0x2fdc0878be90426 0xa408388731aae 0x29c424a869b08f2 0x22ac6988a331a66) (w 0x440d80ed0fda 0x144427186d8820f 0xe844f9879916ea 0x28045ce8a51014e)))) (q (q (q (w 0xba4439869d0d46 0x1fb445588df12a2 0x73641d80ed0fde 0x280438686471229) (w 0x50a153c2210fde 0x1ad45d542bb9826 0xafc36b86db0d36 0x90c15d81dd1512)) (q (w 0x21cc19d8d5717ee 0x8bc11382a7061e 0x1a9c48881cd0442 0xc7c41d8859020e) (w 0x22ac46f86b90642 0x23e4000881b01da 0x2f6c36b4007800e 0x1bfc38f8058820f))) (q (q (w 0xb6c16e886f039b 0x13f404542a78d46 0x29844a88a3305d2 0x22e07681e10286) (w 0x34cc5f9869b020d 0x2384386410783c2 0x10dc48f87ff1402 0x22ec18f810709fa)) (q (w 0x3b45bf88ef0ffa 0x41e191887b0442 0x15f41ee80b112c1 0xaee01080ed092a) (w 0x85408e84770d49 0x1cc43a38231000a 0xcf419f8b75182a 0xaec27e843714e6))))))) (q (q (q (q (q (q (w 0x21ec083833f067a 0x2dfc53087ff063e 0x23bc045802105c6 0x50c19188bb0ffa) (w 0x522083c1e101da 0xcec1798c71015e 0x22c1718021020e 0x23bc0f08a610286)) (q (w 0x3b448b88bb0ffa 0x32ec1918b9719ce 0x1c6c880070002 0x22e1cf8494800f) (w 0xaaa083c51f1a51 0xaee31e81498516 0x2fac51e807b1275 0xb4e69f87ef1af6))) (q (q (w 0xb5638787990a21 0x90c19fc05104e5 0xee63868a008757 0xfb64f984830d49) (w 0x286221bcc3d0281 0x15bc54c813d0046 0x28344eb8a510a92 0x1a7435182db05ba)) (q (w 0x21fc51982e912a2 0x27ca16dc0ed0fa2 0x1a9c3ae888f0742 0x1ae43e8887f0666) (w 0x202c16d888c88a7 0xb6e00388890002 0x16e6299851f16a5 0xcca2e3c227129d)))) (q (q (q (w 0x8ac601464d8eba 0x1f9a366c88f044e 0x1a9c36646d180f6 0x1ae43e8887f02f2) (w 0x1c843c646cd8052 0x2e8c1ee845f00b2 0x12542be81430162 0x75c366882a8e8f)) (q (w 0x125469880290e8e 0x202c366c88d01da 0x42c45c47498002 0xee43ae88650e1e) (w 0x8ac42483330c8e 0x2ea44478227045e 0x1f4443f80011016 0x20ac11086b90fa6))) (q (q (w 0x1d24449888d0a02 0xb6e003888905b6 0x1864231865f0d21 0x182c306862716a6) (w 0x2ed44f988830f06 0x9ec0b783a10732 0x2ea418a8317111e 0x1a843518a5108a6)) (q (w 0x13cc41582e90d3a 0x2214519850109fa 0x202c07687d110fe 0x22244498001111a) (w 0x114e16d8335000e 0x176230cc65116a5 0x1b44159469d857a 0x8ac424864713de))))) (q (q (q (q (w 0x20ac4db8ba9111e 0xcd440586cd0a02 0x224c229822105b6 0x1c44688890002) (w 0x2d743c68d7885b7 0x3b423a44538e36 0x4446880b112a 0x137c1e78aea88eb)) (q (w 0x183c2fc86051972 0x10ac447853b0b96 0x125444583930b76 0x27743118c2516fe) (w 0x1abc076887f110a 0x202c44484ff065a 0x11d44498221111a 0x1c44482db112a))) (q (q (w 0x191436440078002 0x11d6011874685b7 0x1b3628089830286 0xf841f385f30791) (w 0x1d2615c89468da3 0x11d60a184750929 0x1b023a5cb9b1515 0x190c34b47558c4a)) (q (w 0x1dc611f8e008eaf 0x12523c6c0370775 0x121400348018052 0x36a429c6cb06d6) (w 0x33ea437c16d1b02 0x2bfa462c06b0c16 0x11524a7c2c5083a 0x182c4bf499788ee)))) (q (q (q (w 0x26763118ad692ff 0x25fa4d2c06502c5 0x4a41e849f587a2 0x1354035897f02be) (w 0x182c64180a492ff 0x4ac0b480da9433 0x286412a827081b7 0x2b6c486412b8c16)) (q (w 0x2faa0b4c1090252 0x26f2512c5190a52 0x344c5dc4a3780ea 0x5b4512819694a7) (w 0x29ce4a1819894c3 0x6740b6807b0035 0xc440ca4a7b832e 0x331c03f8bea952f))) (q (q (w 0x16e02d80c6955f 0x2dba55ec5171069 0x19443644ac78ca2 0x3c6b74adb8a4e) (w 0x34fc53d4aeb802e 0x3ec07a801a94f7 0x1adc34d874a95e3 0xc8c494474b8d6a)) (q (w 0x12c09880a495ff 0x209c59f88348263 0x2c0e29585270a2e 0x34221dec43b0779) (w 0x191c6834b638c7e 0x23862d588e096d7 0x35c2587c201161d 0x1a455f4b758dde)))))) (q (q (q (q (q (w 0x2d960238b64957f 0x366a548c4cd1521 0x34fc67e4b778616 0x2e2e6578d4a9713) (w 0x2d425c7c38d1799 0xc8c4784b51888e 0x116e226845a91e3 0x286a3a5c6af0e95)) (q (w 0x2546494a1b85f2 0x10602082a69727 0x114a153cba11261 0x10d43644453978a) (w 0x180c54849318866 0xa962fa82a49523 0x2e4a158c0f30561 0x283417a4b938822))) (q (q (w 0xfd20d4c1ab0352 0x26dc3df41ab9b3a 0x2e8e26483ce9737 0x176a5d4c2590609) (w 0x2332023c047008a 0x2e2a5e6c5f30bde 0x2f4612c8c5700ca 0x2f4e297851d17d5)) (q (w 0x404407486f90de 0x344c6d34bdb81f2 0x19146864bdf967e 0x2fce32380a097d3) (w 0x1ac5278a7513e9 0xe3a4fac4d50616 0x182c627403b8076 0x138c23e84aa9827)))) (q (q (q (w 0x309623e84ac982f 0x127a619cc331505 0x4044344c4f877a 0x192434b4c8381f2) (w 0x32be080819c9927 0x2d1a619c1131865 0x29ca54bc075152e 0x19042e54cc180fe)) (q (w 0x13040de84ee9987 0x33ee30e831a998f 0x33e06f80cf0279 0x217469f8beb0f7d) (w 0x30362a28c0c99fb 0xbd412482471511 0x29845dd4d0785e6 0x7e469f8dcb033a))) (q (q (w 0x270c65d8323172e 0xc8c48f4bbb86d6 0x442988169a13 0x201a686c6cb06d6) (w 0x2014193852917be 0x2eec19a88230652 0x293c4864bdf9a1a 0xc8c469839914d2)) (q (w 0x34345dd84f1066a 0x343419a89f517be 0x27d66848aff17be 0x14a44238b3f16dd) (w 0xca441483270a32 0x27d443d833b066a 0x36446868bbb0676 0x14ac69149f586d6))))) (q (q (q (q (w 0x28468986451b4e 0xc844024bbb8dea 0xcd468688211776 0x344c4134bbb93ea) (w 0x348c364864716b2 0x29ec07d801a97bf 0x7e44db89ef1a13 0x2f7a690c84110be)) (q (w 0xc7c5818d210dea 0x2c0e19a8d0d0642 0x2eea4e7c6f5139d 0x203a4fac9f51606) (w 0x562581c0110012 0x2494469805f02d2 0x29845e8897f109a 0xc2c4e18d3f1b96))) (q (q (w 0x3434191884303f2 0x5a619089c515fe 0x14ac5af831f100d 0x25fe37a8321100a) (w 0x2eee0b48d0d1042 0x217c53d8b2b15e1 0x21040fc852b063e 0x34340b48bbb0642)) (q (w 0x20c45f9884e95e3 0x28455e4b2b8dea 0x2af656d82bb0d92 0x17d415282e718d9) (w 0xb9c2454bd18732 0x1b242788495091e 0x17d41cc8bd10c46 0x304c4134bf38dea)))) (q (q (q (w 0xc7c595846b139e 0x3434578832117e6 0x216a578cbbb02d2 0x2eee2958b5f063e) (w 0x247437a8321107a 0x5a6686816915e2 0x3434410897f1389 0x2bc627c8bc692ff)) (q (w 0x2ca44e78bf310d5 0x343443c83211052 0x2132594c16912fe 0x1ec69f8dcb14c2) (w 0x33c431182210566 0x28125e3c1f90be2 0x22e469f81091b96 0x2816430884300d6))) (q (q (w 0x372c5308d991099 0x18046ab8d3f0486 0x28144698bc7124a 0x210c0fc831f10c2) (w 0x343457f83210646 0x27d659489f512fe 0x3422502c51715d9 0x7e42958ca11a7e)) (q (w 0xc7c1b5884110be 0x2cac1df88c49653 0x2b6c55e8bf30472 0x2ca437a88270c8e) (w 0x1b2c0b4897f063e 0x231668689f50642 0x5bc6808cf71a25 0x14ac69186c916b2))))))))) (q (q (q (q (q (q (q (q (w 0xc7c59486f5118a 0xdac4bf89f50642 0x5a60b48d0d0d96 0xc8c48f86f51775) (w 0x5a448e8321107a 0x29846e241699a1a 0x231669f8dd5033a 0x21524fac1691b1d)) (q (w 0x27d4295831f118a 0x205c190883703f2 0x330a0b4cd0d02d2 0x1a9c0b448c58752) (w 0x2ca669f87be93eb 0x1e32595cd3f108d 0xacc4c5878d8876 0x270c30386430476))) (q (q (w 0x1b6415f87a49777 0x13c457a47a58dae 0x12544268beb121a 0xe4c1d883a9131a) (w 0x2e5c69f86051316 0x2eec11d80ed0646 0xdac3538aff1386 0x1e621d8c853090a)) (q (w 0xe8428885a7184e 0x29446998b9d1756 0xf8c07686d918e6 0x14462708137090a) (w 0x5bc28883351a25 0xec424286ac8f33 0x1b2468b8abc8d5b 0x2d6255ec6f50c8e)))) (q (q (q (w 0x2843a58d230f32 0x216c41388510a56 0x1ae42b586f5157a 0x4dc24283e301da) (w 0x2eae4bc801a95eb 0x29ca5ddcd3f02da 0x2faa539c00900f6 0x66419a807f0a22)) (q (w 0x29cc00d80111286 0x2eec18b831b0506 0x3b4475874b0d72 0x15ac09b848507c6) (w 0x14464208d3f0a56 0x14ac28887990c95 0x23ac420885f0e96 0xf8c5bd8af5123a))) (q (q (w 0x1ab435c80ed063e 0x214c2b58485026e 0x1bd45af43b18762 0xec619083b08a23) (w 0x65a356c22112f9 0x12523ccc19b146e 0x17d41cc8ce30d7e 0x29ce0b78798946f)) (q (w 0x144210fc24f043d 0x2e3c2e0424f8a56 0x2e1c35788ee8a23 0x20fc620883895eb) (w 0x2f1e422883b1082 0x2a92140c2810545 0x187c1624bf38a7e 0x229c3f489729827))))) (q (q (q (q (w 0x229e27689748fd3 0x237c4bac1e11741 0x112460c88da984f 0x1fa646d87e898e7) (w 0x2eb2650cd13001d 0x112c6394bad834a 0x330e5c9870c98e7 0x26dc5218b9310d1)) (q (w 0x11a469f8d470c92 0x11a46494cf780ee 0x22e27e808a9927 0x245a684c55d0ced) (w 0x1242686c8430a52 0xb2433e4d1788f2 0x119c4a44d218c3e 0x3b41b6813c9a4b))) (q (q (w 0x8e464789289a53 0x339c5fd8b3f14a6 0x2e5c191833506d6 0x177c6114a5386d6) (w 0x165c1e7819d0bba 0x130425d84c90b1a 0x16364f485590dce 0x344c5b584691985)) (q (w 0x5ac18a8283014a 0x7438845dd862e 0x29420786a7014e 0x5bc0b5816d1af6) (w 0xc5c1458283050e 0x21644a887ef062a 0x42c190831f1076 0x21cc19b83391a52)))) (q (q (q (w 0xcd452989eb01da 0x35ec67b89148e23 0x21645008b3f1a26 0x1c44190831f1076) (w 0xcd452989eb0fde 0x15e45ac8c5c8e23 0x1b8429f855d0cda 0xc5a3f7c6e90dc6)) (q (w 0x27a642f864b1776 0x29437086c30e19 0x3614597867d04ba 0xc5c0b58ba913a6) (w 0x27a212ec3150516 0xcd43f78d09066a 0xc7c19a87ef1082 0x19f652987110642))) (q (q (w 0x2cfc4bc8d131b65 0x215c69f89b70f8e 0xcd433e831f1bd6 0x159233ec36d14a6) (w 0x304c37386e10dd6 0x27fc689825d0e23 0x9764ac8d8504aa 0x21e44f5c6e916bd)) (q (w 0x13c418f8a53108e 0x2f7a5ddc0ed14e2 0x9744204c238dd2 0x13c45dd84a11846) (w 0x4f453881090226 0x294c19a8321063e 0x9761b680ed0cfa 0x237233ec65119d1)))))) (q (q (q (q (q (w 0x2b6c32885330bba 0x26dc4f78ce90f6a 0x21144318b3f1a26 0xcd41b58321063e) (w 0xec4191892d1006 0x119c06348dd84ba 0x1dc2ee87031286 0xa0c674840f014a)) (q (w 0x26dc0b589ef0516 0x211443180511a26 0xdb4190831f1532 0xdac46e8317062a) (w 0xc8c12e8803066a 0x3a453840778762 0x119e1af82fe84bb 0x1bbc23585591afd))) (q (q (w 0x294e3778af891bb 0x24722b0c5610dc5 0x18e631c8b570c6a 0x2be66bd86351229) (w 0x12ea5ddc55d198d 0x182c5174ba39746 0x2e8e5d184c09847 0x24fa661c46f1445)) (q (w 0xf249fc0a512ae 0x3302663c05d0472 0x28944db8beb06c2 0x18d442f4a2582da) (w 0x2925acc64b16b2 0x2f40cb4cc192be 0x13fc23a4cf78336 0x2944a18a9688eb)))) (q (q (q (w 0x14a428c841e952f 0x2e8e2ac8ba29a53 0x351e33886010bc5 0x352e02784c10fd5) (w 0x24326abc55511d9 0x22e469d81090b1a 0xc8c03b8bfb00f6 0x4dc1878d4519ce)) (q (w 0x2894082458d86d6 0x15644768cdd152e 0x254448682430442 0xd8409b8d3b1346) (w 0x16343ff895706c6 0x121409b8d45061e 0xdac67380ed00ee 0x1d4692458d8646))) (q (q (w 0x344c5fd8943001e 0xd7c4f88b3f1402 0x1ffc1b58ce70b1a 0xc3c3c0458d8646) (w 0x1dc1b581371a8a 0x1c1437048ed81da 0x3c4bc85dd16e2 0x2cfc5d48d1317f6)) (q (w 0x424476835f13e2 0x163448b81e1088a 0xc8c3ff836b19ce 0x13cc2468510888b) (w 0x31045d1458d89fa 0x1c1608481131072 0x11161b58445172d 0x2d62476c31f10bd))))) (q (q (q (q (w 0x1ba40508d57063e 0x251c15c89a29287 0x50c08780af063e 0x2e9c03b836f027a) (w 0x211a512cc2701da 0x23b44a18a25063e 0x2bc3a44a25888a 0x22e454c89a3021e)) (q (w 0x1d261f78746815f 0x1eec54bc0ed05b2 0x21ca5b8c97910d2 0x12545b880230e8e) (w 0x147c5f580ed1532 0x191c5af84f10a66 0x1a9c69f86e9049e 0x2ba5b8c445144a))) (q (q (w 0xa545b8887911d6 0x2e9c03b836f144a 0x28960108058815f 0x9fe476894304fd) (w 0x250e145866d0c41 0x2846ab864b04fd 0x2bc22281e10dd6 0xb4c64789148143)) (q (w 0x216448282211a12 0x3b418f8d3b12a2 0x2bc0f080a110e6 0x379a050c44500ee) (w 0x1c1445c40af863e 0x1dc19088291082 0xfbc15b427f8142 0xb6407689a312a2)))) (q (q (q (w 0x20cc414883d1172 0xc8442042b7905a 0x20ec54b883c8e0b 0x1b2427883211052) (w 0x1c1437486470d4e 0x9fc05080af088a 0x268c1248bc684ff 0x20a435382b71a76)) (q (w 0x9fc0ea81dd03c2 0xec422280770142 0x14cc3368b4c8143 0x23b43748bdf0dc2) (w 0xee20eacd1302f2 0x7762788a330442 0x7540ee89eb13d1 0x1114597831f16b2))) (q (q (w 0x756050835f1a26 0x2c7c06c82651925 0x13b40e088a7014a 0xd7c18b86e90dc6) (w 0x754057870513e2 0x1114050835f165e 0x7561178c4c8143 0x21f407680770f01)) (q (w 0x4dc18783b10142 0x2af4495407786d6 0xc8403b81e11232 0xc7c431836b1542) (w 0x19f203bc0a10762 0x1ed411c8979147a 0x7f40cc810702da 0x1d469f89191ac6))))))) (q (q (q (q (q (q (w 0x8c52841dd908a 0xba449086a30082 0x3b445f82210476 0x10467c870c8083) (w 0x1dc50080a71532 0xc7c43188451006 0x2841b58aa10642 0x28040ee81e10762)) (q (w 0xdac550880300ee 0xc7c4318321108a 0x35ea020c3b10142 0x2b6203bc52f0a3a) (w 0x42445c40a18a3a 0x9966f884b083bb 0x262a13fc2591835 0xade305823b075a))) (q (q (w 0xf4593828b0551 0x147468243ad80f6 0xec431b800e8763 0x8e403d8979191e) (w 0x19f60b78196888b 0x674382c8810149 0x241da852f198e 0xed611c807b1a2a)) (q (w 0x20e205cc0550171 0x190434b426584ca 0x113468c86688f03 0x23b621485bc917f) (w 0x176a0d2c1a51ac1 0x24f4c3c30be6 0x22e2500c2031b56 0x17bc3dd4a97835e)))) (q (q (q (w 0x16345684abd8f7e 0x17d452d80e501e6 0x18045134ad18732 0x1d5e3038756944f) (w 0x2d92437c0f910dd 0x2c7e25684ab022e 0x2844255811506d1 0x107432b436988ee)) (q (w 0x8cc6734b278822 0x1f9c07c8b96965f 0x2cbe3548039165e 0x34fc43781010fcd) (w 0x2e8e2aa8d9496e3 0x2f1e623828314cd 0x281a5efc99f1a21 0x1aa465d4bfb8696))) (q (q (w 0x12c24bfc97f06d6 0x34fc4034c1b8a8a 0x31362378694984f 0x32ee18a8d210dc1) (w 0x1f9a3aac6b10ea9 0x34fc4378b71088a 0x2dc60038896888b 0xc5a222c4451091)) (q (w 0x255c49f86e30382 0x33e6076895099bb 0x1862682c22104f1 0x39c67646198c7a) (w 0x111622288929a33 0x348602a81df0281 0x32da692c53f186d 0x18644244d578ce2))))) (q (q (q (q (w 0x1f4c19187fe8c33 0xebc1d38d769abf 0xbcc0d6811a9ac3 0x359c3714d6385ee) (w 0x1bb41a789951a26 0xdec100899e9acf 0x48c25e4d6f8706 0xdc21d83be8247)) (q (w 0xefe3048cd8806f 0x51e0a981470979 0x12dc514855d0001 0x1ac263811882a7) (w 0x1ac30182748233 0x1ec0b687e684eb 0x10ee69f819d032e 0x10ea514cc1f0b7d))) (q (q (w 0x10ee6738d3f130a 0x26162ff866b0d1d 0x66260fc6a91249 0xc1c5244cd9978e) (w 0x20fc19789249493 0x32ba6b8c5250a46 0x3e45304caf80f6 0x149469f8caf0f7e)) (q (w 0x356c42e883f03fe 0x2986492832d065e 0x1c3a67ec16f19f9 0x140453f4d778742) (w 0x244c37d892294ff 0x15441a087849af3 0x1dbc3c387230e12 0x43c0118423074a)))) (q (q (q (w 0x15e453f83dd0162 0x4f44c18b7f1516 0xe9628080e90286 0xf7646e89d514a5) (w 0x72e08781cb0279 0x4f45d681a71265 0x188c58441a7821e 0x25c04f82088edf)) (q (w 0x1e1e01780c68f0b 0x237635984f50d81 0x35ca4eac42d0af9 0x27ac28f85331286) (w 0x1aa447e8853124e 0xc7c41f885d0c8e 0x15ac1b58d5b0642 0x294e35389249287))) (q (q (w 0x2f1c1418185055d 0x54447e4a7f988e 0x1efc0b6819501f2 0x29fc69f82b3047e) (w 0x8fe3fb88910c86 0x1d403d899f1735 0x217469f823f1737 0x1fdc197832d107e)) (q (w 0x8fe52989431122 0x246a529c05f1945 0x321c661423f847e 0x11bc04b860b0d2a) (w 0x16bc07c88fc990f 0x2f1c1a5834d02a2 0x22443fb816d136e 0xcb442e832f107e)))))) (q (q (q (q (q (w 0x23f428e8cae9947 0x34544ee8d73188e 0x1ec31186490c6e 0x328c3df89790472) (w 0xcb441f885d1a7e 0x249435787f7065e 0x224437889270dee 0x14746b949279286)) (q (w 0x25e465786490c6e 0x356e5e981969947 0x328c3df816d01f2 0x5bc6b947bf9a7e) (w 0x29fc5e386490c6e 0x1efe44887f70f7e 0x1c12651c9cb1b59 0x249442e86471986))) (q (q (w 0x311c41f832f0656 0x1fdc4a18891124e 0xb2468e8d728e0b 0x249c68983151a1e) (w 0x1c143c289431122 0xc34305856b06e2 0x35ba382c9431122 0x38644924785861a)) (q (w 0x207c11f832f199a 0x250c44889270f0a 0xcb442e4ccd8fee 0x1efe35487bf124a) (w 0xa740ea84ff0c99 0x2b4452b8ce3177a 0x1efc47e80ed0732 0x1e1440f8ccd107e)))) (q (q (q (w 0x17d447388b30fea 0x250c4488927047e 0x321c4cf423f8fee 0x264382837f0ed2) (w 0x2244493823f119e 0x1a0214ec7f71286 0x330c3478bfb19ba 0x1aa467f8647193e)) (q (w 0xcbc195892510ba 0x233c305829d107e 0x15ac3fb8927047e 0x330211fc9431122) (w 0x2fec660429d933e 0xc1c4e44705933e 0x233e1a48a488f7f 0x2ca2493c6ed1351))) (q (q (w 0x2f1a4a1c0f501f6 0x133456f49a98306 0x2b7e0ea87829493 0x2eba594c1d50eb9) (w 0x9e2643c9511b72 0x383264fc06b061a 0x5344cd44d389a6 0x1fdc5cd414d9b56)) (q (w 0x8fc4914b9b9a7e 0x33061a48314847f 0x33361aa86ed0dc5 0xdec1c1834b12a5) (w 0x224411f89130fee 0x35e26bfc81f0082 0x207c0208891047e 0x29826bcc8fd1afe))))) (q (q (q (q (w 0x35e411f89130d52 0x2d5411785c69af3 0x171e54384951a2e 0x35cc30686a71236) (w 0x1fd427885270a2e 0x207c07688e71166 0x2d6a3fac23f1226 0x1ad43a5894d02f6)) (q (w 0x21da459c4870d4a 0x8ac4a88877860e 0x246c4918cff10ba 0x10444880ed1af2) (w 0x1fd635387f5103e 0x2492473c0ed146d 0x217248dc7f5065a 0x20fc0ff891b02a2))) (q (q (w 0x8fc48987f7065e 0x249440f80411122 0x35c447e47f58fea 0x246e11f89130fea) (w 0xcd440f8d3b10ed 0x298240fc9091af2 0x16742a98d731a46 0x1bec40f84c317da)) (q (w 0x8fc48987f511fa 0x8fc48986fb06fe 0x20fc1978c1e903f 0x244c48d881f03fe) (w 0x248c3fa88fd047e 0x1fd447e8c1f1aaa 0x1a144b2859e8feb 0x145c2aa8ba30cea)))) (q (q (q (w 0x1fc03d8cfc903f 0x14ac4a1819d032e 0x1fd411f891303f2 0x21de18f8e0b10ba) (w 0x242600a88a7062d 0x1b8c4848a130629 0x21dc70a49098dc2 0x250c5cd819c90ef)) (q (w 0x1fd443b8891040a 0xe0a48dc23f1226 0xc3411f8913040a 0x1fd63fa88771122) (w 0xcbc42e891b107d 0x20fe43b812d065a 0x21dc44886f90fe9 0x23f23fac23f1226))) (q (q (w 0x1fd44928a61107e 0x325a11fc23f1226 0x2f6440147f580ba 0x1fac26183130972) (w 0xc4e027804b1506 0x1ce406f810b01a5 0xd1c3b387650e1e 0x36143e787d7007e)) (q (w 0x4c00480110f6a 0x27d2069c04b009a 0x1d963ea87398082 0xc141a486b91abd) (w 0x29e241fc04b009a 0x25ea42ec04b009a 0x217458180410d52 0x13418283490fce)))))))) (q (q (q (q (q (q (w 0x4c00880090096 0x1ffc049809d0136 0x107a3e7c7cf107e 0x33fc3fd483f8cda) (w 0x21de37d87fa90bb 0xcbc448c6a90ffd 0x56c0fb8d5e91fb 0x357a489c0fd0d52)) (q (w 0x12c489491b8d52 0x23f43de49138092 0x4c00480111226 0x29c42da857891fb) (w 0x1fea2dac04f0096 0x2418f87a913d6 0x1f9c00080130022 0x1ef43ff81f71227))) (q (q (w 0x21a4278850109fe 0x4400488fd0faa 0xc7c3e549238026 0x1fec3038b430f97) (w 0xfd43ee83990fe6 0x1fac3f38a690726 0x115c3de84b903ee 0x15e42be80f10a7e)) (q (w 0x12c0e489230b6a 0x1f54434804f0092 0x4c008800911fa 0x29c40a387ea87eb) (w 0x58400987d5009e 0x12c1fa815b01ba 0x2447e80110092 0x1ffc186891282b7)))) (q (q (q (w 0x5840ad84f109fe 0x12c47e87d507ea 0x2400888690092 0x73c09e415b8026) (w 0x44c53143f5821e 0x7544a844b9954a 0x1f5c01f86ab0fe6 0xbdc15e87170f9e)) (q (w 0x12b449986a308fe 0x4f44bd80ad0ade 0x44c0d384b9027e 0x26c04987e1007e) (w 0x1b8a0d3c7cf013a 0x189445244b98de2 0x17d428885bd0426 0xa2c20f83a70fba))) (q (q (w 0x1ef43d48d13062a 0xcb45c782f7066a 0x3ac06f850309ea 0xe4c16c8d3b01ce) (w 0x1aac24f87ff0fe6 0x44076897b0d52 0x1f8401f80130012 0x27404d80930fae)) (q (w 0x69c06e811309e2 0x21a46b587eb0f9e 0x56c58180090022 0x1bc43fd41a78026) (w 0x16d60768a708a23 0x4c0ad8b03034e 0x1fec2fc87f2914b 0x2d9467283d508a2))))) (q (q (q (q (w 0x197c2ea87f708b6 0x77c34d847d17ca 0xd0c4b78575095a 0x1f5c01f85451836) (w 0x44c16c82f7057a 0x17aa47ec7cf1a76 0x1fea489c04f009a 0x1ed448989238ce2)) (q (w 0x56c58181a711fa 0x4c004801110d2 0x24960758bfc9227 0x1f740698e090fe6) (w 0x12b41e185470a82 0xaf402780491272 0xb6417b82471a76 0x1c3a069c7cf0226))) (q (q (w 0x1d9c09e8141003e 0xfc4d0834703be 0x15e22a0c7d70fc2 0x11fc2a081b1039e) (w 0x8fc1238d1901a6 0xbdc15e88fd1226 0x4443482d91a76 0x1f3c08981a70012)) (q (w 0x25ec009815b1606 0x24c04e809b114a 0x34c191889081a7 0x26c04988a512f6) (w 0x13a40cb40d3813a 0x1faa0adc7ab0ace 0x3392069c0d31ad6 0x175432f87f70c06)))) (q (q (q (w 0x1a8c34d82f717ca 0x44c2a28c1b095a 0x13464041a78f9e 0x34c3fb85419246) (w 0x2b5c01485bc8a8f 0x10de0ef8436914b 0x2eb40d2801f0399 0x25420d2c7d7007e)) (q (w 0x7e3e7801f0042 0xe1400f80eb027d 0x151c1238437034a 0x21a40d387b507a6) (w 0x11fc00980090022 0x2a0c08982f7057a 0x34a00fc7cf0d46 0x197c37340eb8a82))) (q (q (w 0x1aac55e41a59822 0x128c075823f034a 0x2a0c19a801f0a7e 0x69c3da81130d46) (w 0x4c004801110d2 0x1a1c373401f8f9e 0x13c02483f70dc6 0xcd43fd860b0936)) (q (w 0x12b429f81a70f6a 0x128426e84d9003e 0x1f3c581811301a6 0x4c004801110d2) (w 0x4c3e78b031a76 0x4fc5128950803f 0x1ca43a187cf1556 0x1f8401f87230e3a)))))) (q (q (q (w 0x34c1e984c50faa 0xaf40f0801f0fd6 0x21a458181df039e 0x3ae00980090022) (w 0x56c0d2c6cb1341 0x12c09f80dd0982 0x26c02787e1007e 0x7840e781df0392)) (q (w 0xaf43f581d70f7a 0x1f3c17a82f7003e 0x2400888691606 0xfc0d241a78026) (w 0x18a421741a58fc2 0x25cc22c8503072e 0xccc1188cb90cc2 0x664149806f052a))) (q (q (w 0x126418c841d09c2 0x14fc0ad87ab0ace 0x2b740d288030982 0x4ec02989510426) (w 0x3ac3ee84df034e 0x2443af87450e9e 0xcd415e87290e46 0xfc02582f505ee)) (q (w 0x26c02787d70fc2 0x1fac3e780d3013a 0x73c0ef81c9003e 0x2c0c0eb87bd03c2) (w 0x24008801310d2 0xdf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139653010686105),(3,1144037464883069055),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,131952268165252),(15,123155503964247),(21,70125077059527978234519686),(24,70125815077935553447248005),(27,125358554259597),(29,887299847174111366),(32,5704785945),(35,57181517660167),(43,1188963496839159812),(44,1188989885118226436),(45,7674566194725924208773),(48,139654956302420),(51,55314001523069623900758089),(54,900803498022609028),(55,8264825966385630027798),(59,8634085154322931490912),(69,454916894383251476),(72,14942214005766452543494),(76,1153027619828244614),(80,8855491119203720200349),(81,828762947891437715),(82,95668115996806),(87,11544002625),(89,53332622581777),(91,436899745752399889),(92,24181209833117721066348556),(102,55617339782617703566205001),(103,17593998188563),(105,15034155143),(106,7969961822626277163157),(107,999920078253367443),(109,824246153520513171),(131,1139531112986681484),(140,968391031363395737),(141,10256777031044749778962),(142,10256777044239291965458),(143,716157013416116371),(145,972895730300821651),(147,9335038884733720404101),(149,72845197051661986773057670),(150,121504424173632),(152,968374536876777616),(153,819742003801809042),(154,4320608862524291282464005604655240),(163,968382783952199829),(164,129758144077988),(166,8006756223334147629190),(167,572010485097603104),(168,6383294099119552503872),(169,8080646800015084748953),(171,1044962118754132104),(180,1026937271796375576),(186,14698250387),(190,53332622417941),(197,314468205850267247214774861862),(209,53332488216599),(210,77074001909597525321695248),(212,571991241227755547),(213,534852968530387177594783252633),(222,100065961246871),(229,247715023881969684),(234,14647169694374115295238),(237,436900846606229533),(238,10133946423),(243,1947304459941199242945950717706246),(261,1008911880453062808),(263,8412616112100734443564),(268,127555698188424),(271,96218677280931),(283,9371810785588483047585),(287,1884262),(293,1324087980348203042),(294,1324114368627269666),(295,1139543211976794269),(301,1035927981531652258),(302,414379000178384921),(306,69521130735110418923225110),(307,128105856819337),(310,120409476751519),(314,8523301086745125486745),(319,1148550411634393271),(320,6044420535703748113821091779346467),(324,1085496714423730339),(334,869290396131393670),(337,3726467505962992566307),(338,486444290798067748),(339,144295842370688724872495736458395047297030),(344,14499555219832951709702),(347,1085493418573504685),(349,139103992914084),(354,128654404575399),(357,1139531112986681492),(361,626465367768000083912851431520),(362,168796006615221842187011064880922290601988),(365,1153060609002799309),(370,1825629815405912092242252031639556),(380,4161200135),(388,106115154313369),(393,37388858012588647214980418584629887001),(415,127554490236937),(424,869299743725060230),(434,140200082071727),(436,16949563708187679802494784191038799876),(452,117656267792451),(455,887298196832829572),(456,109412279795844),(465,11953868503918762827780),(466,136129065402321976787519673158081850843142),(469,127554354995209),(470,5111761495720761135971826446434437),(472,986405426919800972),(473,8560320691627646886052),(474,7859236308442173046917),(476,8707687456641480106118),(477,954875284611965060),(478,125357748953229),(479,1062975419631042693),(482,179226167279687),(483,179227241021511),(484,179227241136199),(486,14362935495),(487,15436677319),(488,15436792007),(494,77077913344504265040208006),(497,14228324419),(502,65965413987461547400737329299561955332),(503,55531041865733),(504,138551350525981),(506,436879402505281556),(517,14942340130748496445506),(518,46734747377693),(519,923326993851793540),(522,572010484829167638),(523,869299194036461721),(524,986377388634980484),(525,495453140528439334),(527,128657491853447),(539,436900842579345425),(541,76170444067893170131902528),(546,67707705076172084371521580),(551,1053948427220852890),(552,499958389288804420),(553,172881056634402425068398018199786461724678),(554,463922444504809545),(557,18445188629502782599727253331441336326),(559,1513254010118275088),(563,140200082071718),(569,1008921229187940496),(570,4612122914322634711060),(577,14647120165776485146642),(581,3837377677628765667349),(596,193137991266166129909121024006),(604,1148550411030372542),(607,69825498669118),(617,1031441426146705561),(635,572010485097168925),(647,2150173130585465956269840052797468),(648,141304358510727),(653,71335183677927803335647252),(668,1135030266232471708),(669,269902968788186869195566759980),(670,33551602663466231138893870),(679,12913153249393756520478),(680,12913288357382577635358),(688,1153061707037786271),(690,1008928926708973726),(691,1144037465621479582),(692,1144036915530088606),(694,454914145604149284),(710,141574248110181199457729880137267545161732),(711,5192893616967802679702285603061802),(713,633893310382813286000055492757),(727,52594656447348684939755667),(730,50583374045209),(732,9335106465118758871104),(739,262473817100029646081542488070),(745,247607956756579826726766428164),(750,596749063394350499312402735228),(756,1071983719337238694),(760,486445391383535689),(765,1040457422434017446),(776,9445881516150320857160),(780,9335119974268372779052),(796,139104127500388),(805,139104127500461),(806,1783493626454966300),(810,1135039063399366828),(814,59380540940333),(819,1648378493627318318),(820,1648386740300103726),(823,9445818463007631081647),(827,139103120875677),(828,1153061708111528111),(830,990912325283455124),(831,7859177755599434850368),(832,1144045712696983726),(837,3837377677628564643910),(846,4058752127208773902383),(854,90716622331972),(870,3579051173862111911956),(872,12027664489611946131464),(895,14499438098204019703812),(898,869289846375579782),(899,864775250289164352),(900,14352044320389790793794),(901,1071983717659304106),(902,1062944630822379665),(903,14647012050793696116740),(904,5172640912485407591764984421736606),(905,14794586003383372529668),(906,14794766178158820032578),(907,14610172612439680614406),(908,15089733908562725355524),(909,15089787958356128956422),(912,3350793),(913,14351918195407746891782),(914,14462598659850004201478),(915,14757800630218742456338),(916,14794640053176776130566),(917,15052948535398095282194),(918,121504424476780),(920,3252503),(922,3350807),(923,3186971),(924,1139527262480801857),(926,3350811),(927,69827175915551),(931,29319845709387882234544132),(932,250093207781356213307932090388),(933,314473947989597450677443067924),(934,3252519),(936,3350823),(937,3219755),(938,68726658211932),(939,1153054011127627949),(940,3350833),(944,11695532999000167858180),(945,3350845),(946,76472380239775960992309313),(948,140203907358880),(949,3350847),(950,89070240825351),(951,130300651741276),(952,1085493415888650373),(953,3252549),(954,3285317),(956,3252551),(957,3285319),(959,968378385838825619),(960,9445818460808205172941),(961,14610298737421724516418),(962,140750441619590),(963,7674588716572351758469),(964,15053020595190753755202),(966,116561655931021),(967,3219805),(968,14499618272979467206722),(969,3252585),(971,89070240825423),(972,8117346601489736564870),(974,8275530160971079356256599788601372),(975,60453080130238292149010564),(978,1416266120433361612475860033962048335791652870),(979,900808995714924616),(980,774708206148550700),(981,139653010940059),(986,1144003375592931454),(989,1026909785281298532),(990,729668911339962396),(991,12953510038),(995,963859390498111574),(997,11543830593),(999,1105974),(1002,954852191243370580),(1004,126456052408487),(1007,106115624050841),(1009,12064467880474358890500),(1011,864780198695960640),(1012,529870376669163829950157144080),(1015,631425893485933587401856614432),(1018,1044930232447017093),(1024,414377897445457925),(1031,729666712316706840),(1034,1842040421610782748),(1039,5192928284428313661216339629645958),(1047,819744202422255670),(1050,1053962173263609884),(1055,9408924976508338536583),(1062,1134996176338190460),(1065,123153825833025),(1070,1139531664957218951),(1076,1008895386771816544),(1079,67707705076180880800809107),(1083,141302345244807),(1088,1319071),(1091,1053963823134769180),(1096,14295294076),(1101,8523427186984063484040),(1102,9298212976966775767068),(1103,77077581325616841105809542),(1104,8043699256026075586624),(1106,3984965150914137309189),(1107,122606016749714),(1108,53332622811168),(1110,1053962173800874068),(1112,8043735291420164317268),(1113,52249691531256721772498186526056129748072548169314300281514672132),(1114,986377389238960260),(1116,4161200150),(1118,1085473625283469366),(1119,38085258972452033805811718),(1120,1416263395516071695166875080784786096824303620),(1122,8892375604549394178212),(1127,12953510051),(1132,1135036307035963436),(1134,68726725288027),(1136,130307496837164),(1138,116559775957057),(1139,563005484463366169),(1140,106115221610519),(1142,3984965149814424313933),(1144,8892371096552257093757),(1146,1044950024864448657),(1156,1153061705091481756),(1165,14295761031),(1170,55528692850693),(1171,1148557009173881015),(1175,131956832239721),(1176,140754468610253),(1177,423386197889835030),(1178,436896996973273119),(1179,1044936279761035409),(1181,1058434982672908420),(1182,1085494516138827912),(1183,9445881516146025431174),(1184,1153045212618539165),(1186,1062954527030993036),(1187,23575861470594266571079686),(1188,936836693155217541),(1189,1153027619828211857),(1190,2150158270771006118228631549427716),(1191,57430322881863597990051986),(1192,3691282452),(1193,1013416030708703366),(1194,77380144848955213675266193),(1195,140200551514246),(1196,17114259626),(1197,486445941139071012),(1198,563003286043754525),(1199,12751986845),(1200,23576710020813959689478148),(1201,1153027620230914201),(1203,828753601908318341),(1204,999920078253711519),(1205,127558852591799),(1206,122604070322286),(1207,572010485164728352),(1208,130857387729062),(1209,2150158270771006118235229424582662),(1210,53331616079897),(1211,76472860116369143835926688),(1212,129753983197317),(1213,954858789118541908),(1214,56631627382820),(1215,83571407069208),(1216,869285998554718344),(1217,436895897662758932),(1218,9445818463007631270089),(1219,105014568083506),(1220,8892393620598513279169),(1221,8892375604548789969060),(1222,47834460618772),(1223,68010047216041584393093256),(1224,574473094970082794893887996036),(1225,140754602934465),(1226,17114341530),(1227,463922444504834121),(1228,1044941228704391304),(1229,106115154436246),(1230,130299040931876),(1231,106115691053190),(1232,311984466314865308045613858822),(1233,4161200166),(1234,7969822190145161560209),(1235,574469467638996418572978274436),(1236,7121222423708645367942),(1237,8560262142083443769353),(1238,101167352012950),(1239,8412580045369423429668),(1240,140750441873567),(1241,1040450275608436886),(1242,77078356138428424200396934),(1243,12751970451),(1244,125906967298112),(1245,9445872508951737270445),(1246,88521021980806),(1247,1261631),(1248,1085493416627118216),(1249,16912842817),(1250,138548666179608),(1251,139648446742593),(1252,106115221610646),(1253,1148524020670529670),(1254,77380144799410671112683673),(1255,9335137992515777699993),(1256,101167352111254),(1257,140200082071702),(1258,490945691066671136),(1259,572024229395619902),(1260,76170148613708575527903252),(1261,101167351980182),(1262,563017030879158357),(1263,68010047053911997807755400),(1264,7969961783589587107895),(1265,563003285440069652),(1266,716158662683558028),(1267,1085497268340383914),(1268,463924643527991334),(1269,1148557009375428781),(1270,60480052568134),(1271,12752101539),(1272,12282355885),(1273,1787965339372404740),(1275,106115624263840),(1276,1040453574143320214),(1277,1044940129259872392),(1278,1153061708514549950),(1279,12282224797),(1280,9371729704300569567366),(1281,572024230066839646),(1282,5192923329041046965412630984523977),(1283,12752117933),(1284,9445881516150992011439),(1285,66497672366344639771476102),(1286,69825297104947),(1287,468414498119122961),(1288,51682885672982),(1289,131403183644834),(1290,499958389490360388),(1291,71636086715060426458071173),(1292,72845197051657038970732678),(1293,17115575208504905251150354186911219716),(1294,486445941273698340),(1295,9445881516151193215159),(1296,1153027620230922393),(1297,1153054011597390025),(1299,140203907670199),(1300,4612172464368527310884),(1301,1085496718383702214),(1302,77380587593335932066791632),(1303,9408979020804519690448),(1304,1153027620230865041),(1305,50583239426073),(1306,12953510042),(1308,1040457420353355922),(1309,968375087236694169),(1310,1139539909952176268),(1311,554002134774620196),(1312,423386199232012313),(1313,1062962223612461213),(1314,752158319288533062),(1315,141304223744096),(1316,64987179224166896868991112),(1317,6789149506834017755287),(1318,46732599918617),(1319,118210252169369),(1320,46734747664409),(1321,1044961019980619909),(1322,139101106503744),(1323,454914145604149268),(1324,454911396825079828),(1325,3837377677627759034388),(1326,3726679198787327729684),(1327,454916894383218717),(1329,3579096243393221804052),(1330,1134996176338190401),(1331,106114617524378),(1332,50583374045252),(1333,968375087236694163),(1334,8264871014483444801632),(1335,141304224292990),(1336,50583374045204),(1337,8117553775868889956486),(1338,127006345199799),(1339,1139523417277759645),(1341,8855428042417100791956),(1342,1153061708246114494),(1343,8707732492637552484486),(1344,463926292795432998),(1345,391847256133091353),(1346,3579091739247999885385),(1347,50583239426068),(1348,1582191373794443236556237485244420),(1349,67626139820052),(1350,1071984270166909129),(1351,563003285440184340),(1352,1040449724913057945),(1353,454910297112125460),(1354,101166210940965),(1355,52230963519519),(1356,46731391868936),(1357,828762947555868816),(1358,3837359656632313847816),(1359,3691298838),(1360,139654889734270),(1361,1148550411701772486),(1362,423386199433338905),(1363,247711724743057416),(1364,1044945626817937561),(1366,860274950338150547),(1367,8117549272269262586003),(1368,8117346601489669456017),(1369,69827377741886),(1370,53332421566534),(1371,1148550411634417830),(1372,1085478023464272017),(1373,16175128751),(1375,1085486270942593169),(1376,11611168908),(1377,563009333559468052),(1378,140203706269879),(1379,76473302901278405414985782),(1380,1153054011731714253),(1381,47834460635158),(1382,1153061705292906656),(1383,129753983131781),(1384,30528955996468540493561862),(1385,140750441676953),(1386,50583374045213),(1387,59380540940324),(1388,131957100593356),(1389,1153060607928934573),(1391,2150185509078721687468451427401734),(1392,1148522920622030982),(1393,1143997876692230165),(1394,8560284664479895593158),(1395,995415928669397190),(1396,1062976521021980845),(1397,1053962173263970376),(1398,633898146455031147736273125577),(1399,104465954169007),(1400,68725584339012),(1401,1085497267937902629),(1402,16912474191),(1403,4501496501875354673202),(1404,9335119977568653639776),(1405,1392703),(1406,140202833617053),(1407,16913399873),(1408,12751904915),(1409,89070643503128),(1410,140750441676863),(1411,936859234150260876),(1412,69827377856604),(1413,140750441922593),(1414,9445881516150924902601),(1415,869278850789572753),(1416,140754602696864),(1417,9445737374569804587130),(1418,8117540287062857990291),(1419,9371815289185559879774),(1420,9445818464105129156753),(1421,140202833617056),(1422,14832853182),(1423,252568180981081323446043262992),(1424,29319919527919614859747397),(1425,106115624075417),(1426,1085491218207981728),(1427,1080994217999425708),(1428,11695690642580587036678),(1429,819744752915628076),(1430,9445881516151260446895),(1431,959372284820365376),(1432,121509793603754),(1433,968378385838825631),(1434,65288156192370657375739954),(1435,1044936278888554535),(1436,118208037331091),(1437,534845713462633787396524007474),(1438,16107405437),(1439,15772139693),(1440,2576128491667288936085706539925510),(1441,1085495068914647213),(1442,1582186419313723367543556622385158),(1443,779216205030596753),(1444,77380660686673759569330201),(1445,1040457419145388178),(1446,1053962173263740972),(1447,8191327264456268013720),(1448,37480722275692617059024940),(1449,1053962173263904832),(1450,6174711827),(1451,1139541013557887076),(1452,139104127500332),(1453,382836206641291283),(1454,2576128492272046993798200480104454),(1455,1153060609002799277),(1456,3837377677628094578708),(1457,1085497817693896828),(1458,3763460089245669244944),(1459,2576128492272047016320048250077190),(1460,123314344747336099095494722),(1461,1085497816955330684),(1462,436895898602283033),(1463,1053962173263822902),(1464,1144037464883068992),(1465,83014805782536),(1466,9408924974859943682249),(1467,140200014717072),(1468,70126220505434775140098130),(1469,1677885447),(1470,105563586273308),(1471,53332421550100),(1472,114905475432480),(1473,954852741401976978),(1474,138546988474418),(1475,8523825231),(1476,76774906892132091799175294),(1477,101167352037520),(1478,52232909922324),(1479,250093812170447533423001124868),(1480,141304223744064),(1481,515045020801515408867722403973),(1482,105784551419031454325391380),(1483,16913006748),(1484,141304224292960),(1486,46734747738132),(1487,490942942623146004),(1488,6510207008),(1490,141304359002208),(1491,2147688455),(1492,127006345191574),(1493,8855500100011272937618),(1494,34636696854548),(1495,118479416146543790589607942),(1496,139104126533676),(1497,1085496718316462281),(1498,1139541012483932224),(1499,7932991746893222142014),(1500,1135035763589218428),(1501,77077138554231571273400472),(1502,5704810515),(1503,144294679113638350865364395617479913684996),(1504,12214222855),(1505,6174711875),(1506,6510313551),(1507,7121222423708645408902),(1508,574473094970082794893888233608),(1509,386269332112014665571836854288),(1510,125357748199527),(1511,1153061708514549982),(1512,59380406591561),(1513,995412627248357523),(1514,486447590608248900),(1515,549493036313624595),(1517,7859042644861767557144),(1518,131400163344478),(1519,1067482317256261766),(1520,549500184615862322),(1521,3984965149814021595204),(1522,572024230268117079),(1523,77380660763244851725328454),(1524,9335137999113988522038),(1525,981896880563921043),(1527,72846340934460285912645768),(1528,65289926796041414078832660),(1529,1004350551364132889),(1530,38387305919409498479984711),(1531,69823350890518),(1532,72846488485888830138253452),(1533,12953444525),(1534,55528692809733),(1535,2109625640120602663034315274764292),(1536,436865108451442708),(1537,2515182218282429383216080781099012),(1538,65289927250954462520598674),(1539,572010485164728400),(1540,4058752127208774099017),(1541,109407715909654),(1542,4685909891718998056985),(1543,69826371108955),(1545,131403183644839),(1546,2576170576490284032236265043787782),(1547,51133398310982),(1548,51682885673030),(1549,572010484829044758),(1550,1067461420562292834),(1552,12027736556553041010760),(1553,9408979020804519493833),(1554,51683154124822),(1555,734173061125079064),(1556,4612172464368527310916),(1557,855785096552390815),(1558,999917329072046233),(1559,11207688247),(1560,1044962120431026231),(1561,391851654649405465),(1562,77380661303740036713791646),(1563,463922444504735766),(1564,8560226109437932765329),(1565,1153054011731607753),(1566,53332622319625),(1567,1085494519158866093),(1568,1148550411634614487),(1569,140750441652377),(1570,999917329072070854),(1571,869290396399935622),(1572,1085496718383702182),(1573,140203907358895),(1574,9445818464106941325457),(1575,68916889258320926084333709),(1576,1148557009375518910),(1577,140203907670214),(1578,468430992672432175),(1579,1085494516071473288),(1580,1153061707843117231),(1581,207996898847158477818741964804),(1582,140754468831325),(1583,140754467790941),(1584,9408924972109151084678),(1585,968391031162069145),(1586,64382716314359581811826824),(1587,127005875183766),(1588,4460688068078809726915169061851819083729092626),(1589,572010485164761120),(1590,3984965149813551693844),(1591,563009333223923732),(1592,9297843613623650861104),(1593,14361993295),(1594,9335137999664684073153),(1595,16913006621),(1596,116558433329173),(1597,1026937276964839561),(1598,40134322102277),(1599,8117526769666905841817),(1601,8265100700813488201824),(1602,1044945626817921177),(1603,172880225481474900214916565264053353627652),(1604,972894631258988677),(1605,572024229395415071),(1606,7951019038277249810684646955024390),(1607,1085480221749313693),(1608,17181450423),(1609,9445818460806594273425),(1610,7121298997547835302022),(1612,1067478470241067140),(1613,31435871780660140518457367),(1614,105011884277854),(1615,1044945627421900953),(1616,1053954475742699653),(1617,77380661263193893487378566),(1618,572024229798092847),(1619,12953510045),(1620,76473450488741795987030100),(1621,1044936280230658181),(1622,1044936280230731909),(1623,8117526754271327133829),(1624,9445881514501187780822),(1625,5903665253400882323589),(1626,9445881489759491301510),(1627,140754603065527),(1628,69827377872990),(1629,1153061708447400126),(1630,55617339782617703767531593),(1631,119858177212562),(1632,12953510058),(1633,1153054011597332625),(1634,3837359656632179630088),(1635,7231902881003271716997),(1636,10256772556582583205911),(1637,4686026994657910317094),(1638,1148557008100139191),(1639,1044936279626752133),(1640,1153060608667132061),(1641,12349530287),(1642,64986884076261718455615622),(1643,995351048690933780),(1644,66498041301226114029551750),(1645,1153027619761135750),(1646,1153061708513804422),(1647,106115221610662),(1648,127008962560183),(1649,3984965149813551734804),(1651,16913006764),(1652,1144042962843959422),(1653,468429893161000965),(1654,3579060193705750372372),(1655,15772000410),(1656,463926292661215268),(1657,139649520484417),(1658,1144036915731415198),(1659,990878240020267153),(1660,46732935462937),(1661,15906726042),(1663,1139543211641413805),(1664,122060556427421),(1665,132506923622573),(1666,127555697967141),(1667,2089281327771814240621441486815236),(1668,1148557007898992797),(1669,8117436673481881297029),(1670,9298154421375527026716),(1671,15772164271),(1672,15906726078),(1673,14698397853),(1674,96218878607500),(1675,50583642480660),(1676,436896996301971481),(1677,15772139695),(1678,1153054011731804365),(1679,69827176415279),(1680,436889297707253777),(1681,1153060609002922204),(1682,1004359347591520278),(1683,17114341546),(1684,1053966022695166087),(1685,106115086336028),(1686,9372031488361993412782),(1687,486444290798067732),(1688,50583239335955),(1689,50583239802905),(1690,486445941138948116),(1691,66498447125092136012382340),(1692,995412078767349824),(1693,47832917008409),(1694,572025878663061566),(1695,11611168925),(1696,6383339138412951937122),(1697,15503564963),(1698,138551351492662),(1699,140203907670182),(1700,1026937273474383893),(1701,122055858118742),(1702,7563944286425678323845),(1703,7084410011900531949695),(1704,463926293131075657),(1705,139654889570430),(1707,1153061708514517175),(1708,30239120105491),(1709,64381683188590769436000403),(1710,1148550411701772454),(1711,16913006727),(1712,8634058128326315778182),(1713,84023517550922875531362322),(1714,9335047913369357680668),(1715,9408979011457261248669),(1716,77380661380299579030896774),(1718,77380587593335931865243849),(1719,1153027619828211846),(1722,1148550411634352311),(1723,982954919705794484847643869190),(1725,1053965472738410592),(1726,1053962173935091798),(1730,140200014823574),(1731,3837341646082565283910),(1732,8634085144973324542048),(1733,131956697792617),(1734,9335106465118087782454),(1735,138552692867137),(1736,138552693751892),(1737,123616391595156640022708228),(1743,122060489080989),(1744,1053967671761666148),(1745,783714856385847430),(1746,534855083523274098506038673542),(1747,1053962173263577112),(1748,1153054011731837159),(1749,869290396399902854),(1751,9445881516150924845201),(1754,8523472958),(1755,79792941346134117385961476),(1758,53332153114653),(1760,887268507200036900),(1762,64079451742694310860136532),(1764,7895936133009253769302),(1765,9297888682611179692156),(1766,6789108968389319229585),(1767,132506654916791),(1769,9334975827192111595653),(1770,729669461565677652),(1774,572010484829167686),(1781,117658213859393),(1782,6308945927),(1783,7379400247656378327068),(1785,76776124651994073097543806),(1787,314473646016451012196487979058),(1799,139098690715676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475727 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd40d287ab062d 0x1ed4288837e81d7 0x4419a80eb0682 0x1f3c00987d30012) (w 0x56e30387fa81d7 0x341c3fb86010ff5 0x1f840ad87f317fa 0x3ac13987cf0fae)) (q (w 0x77c0e4804d0092 0x4443481e1039e 0x4e44a882210012 0x1f3c0098b0300de) (w 0x1fac027804b0982 0x182c139406f803e 0x3ae3fd804d0092 0x13d435f8b8f0b7d))) (q (q (w 0x1fcc2bc88a90bea 0x12c6a586ab0a7e 0x1aa43ff87e1007e 0x21a4110895101be) (w 0x1f3c63e80090022 0x1fac06984c50fba 0x1bc0098b03003e 0x1fec31b814880df)) (q (w 0x52628e852f083e 0x290c155828b083d 0x157458b8d1282b7 0x6960498d010a7e) (w 0x7c3f5814902b6 0x69e31b87fa82b7 0x1fec32481a5083d 0x1ea40a4815b034e)))) (q (q (q (w 0x7c3f58d5f065a 0x4c3ff832f0f7a 0x1aa403780090022 0x1be3768992803f) (w 0x1a9c1998b290fe5 0x1ffc3eb803f052a 0x254411080ea8293 0x1f5426f87cf01da)) (q (w 0x34c0048011003e 0x1f3c16c80131606 0x7dc1868134803f 0x12419787bd01fa) (w 0x2400882eb0136 0x246c3e7801f0026 0xc340ac40eb9122 0x1340248980826b))) (q (q (w 0x37454a895082b7 0x1240258159034b 0x7c3e781f7009a 0x4c3de801f061a) (w 0x20fa0d3c0090022 0x1ba434b868f0866 0x1ea43fd89eb0c8e 0x4135831f0596)) (q (w 0x4c00480110fce 0x7c024804b02b2 0x147c15d841e839b 0x8c63fd89eb191e) (w 0x1f2c00f81cd0002 0x4c00480110fce 0x1fbc28f8c34839b 0x1fec14a89eb0dd2))))) (q (q (q (q (w 0x21a4000809b066a 0x72400980090022 0x251a165c01f039a 0x3942c680b70346) (w 0x17b44a887f301e6 0x9bc13b82210476 0x22e44d1836f0572 0x1f8401f82950596)) (q (w 0x3ac3ea804d0092 0x2400888690fce 0x5540e487cf0026 0x1f2c069801f039a) (w 0x2400887e70f7a 0x1ea20aac1a70026 0x2544110831f0462 0x1f9c3e7801f0002))) (q (q (w 0x37400980110012 0x4c3de81a702aa 0x357c0aac0090022 0x56e110815a834f) (w 0x4400987df0f79 0x7360d3801f0012 0xe542be80ad0da1 0x1e443bd872916ce)) (q (w 0x1ccc15f860f0fba 0x46c36b84cd0e5e 0x1abc58485430fd6 0x200c58b81a31a7a) (w 0xcd41a788b91346 0x13fc0d38b55039a 0x1f8401f81550ffe 0x21a43e780930fae)))) (q (q (q (w 0x1f5400f813701a6 0x4c008800901d6 0x34c19087e681a7 0x55600980110012) (w 0x1f3c078815b12a1 0x3ac3ea80d3003e 0x55400980110012 0x34e19a8a82803f)) (q (w 0x3ae024804b13bd 0x263a09ac1350f85 0x39c4bd87c309a2 0x24c024804b01e2) (w 0x55606e809d0136 0x4d20adcb250ff5 0x1f4c0ff80490096 0x2d6c0a44049803e))) (q (q (w 0x67422081650106 0x1ffc29586c9032e 0x5e43e780930012 0x2b7a025c7d303fe) (w 0x31bc3f9850909f2 0x1f8401f86230c76 0xa2c155860d0fae 0x5bc03f8b5b083e)) (q (w 0x65c0ce87a902ca 0x44025812d065a 0x1f4c0ff80130012 0x3b44a88221003e) (w 0x345a024c7cf0092 0x21dc024404b89f2 0x7a024c01f0fa6 0xdf209ac7d310ee)))))) (q (q (q (q (q (w 0x1b5419a853f0b26 0x2f443f941498dae 0x17944e685f90fba 0x198430787f70ff6) (w 0x1f843a581490cbe 0x15ac027804d0fae 0x3743e981ff02f2 0x440048049020a)) (q (w 0x18346948135090a 0xd3c510404d803e 0x4c02687b5009f 0x41400f87d303fe) (w 0x12424280110012 0x7fc027404d826a 0x24082801f0fa6 0x4d402484850022))) (q (q (w 0x1f4c0ff8a20809f 0x12140088009020a 0x52600f8049026a 0x263408a839b177d) (w 0x13543f587dd08ee 0x14fc5c6859d0996 0x22e44d186d90426 0x7fc01f8149066a)) (q (w 0x4400481050fa6 0x13409a8951090a 0x1f5c02788030e96 0x15ac02480dd0fc2) (w 0xfe0bc87cf003e 0xfc096852b0ffd 0x3f4075403f803e 0xcd40ad404989a2)))) (q (q (q (w 0x1ffc0248b030626 0x7fc01f897b0d52 0x27404d80930026 0x1f4c3e782d9003e) (w 0x107c28b885c807f 0x1be456d8081147a 0x25443ff87a90442 0x1ef40aa832f0656)) (q (w 0x2400887d3007e 0x1f3c00f80930026 0x443de8321007f 0x1fea024c0130012) (w 0x357c18f87a9049e 0xdac00980090022 0x2600f803f0092 0x46076822b12a1))) (q (q (w 0x1b82009c33506f5 0x24f411f401f869e 0x1262e683ce807f 0xf42026c5cd0d01) (w 0x19c411f404f8b9a 0x26e2e6892e8127 0x8fa04ec5e1047d 0x178c11f40eb8bce)) (q (w 0x5262f2823e826b 0x96a0aac5eb047d 0x17343ec415b8b9a 0x69e2ff823e82cb) (w 0x8fa0e6c603047d 0x180411f42318bfa 0xae62e6889e84b7 0x8fa12cc259047d))))) (q (q (q (q (w 0x19ec11f42cb8cd6 0xe16339823e8627 0x8fa1cdc3cb047d 0x177c11f425384a6) (w 0x95e12b823e8797 0x8fa1e7c9b3047d 0x2adc11f43d18bf6 0x10be551823e883f)) (q (w 0x8fa24cc96b047d 0x2ba411f44a3961a 0x1506385823e8a23 0x8fa2a3cabb047d) (w 0x26d411f459396f2 0x1786628823e8bbf 0x8fa2f1cc49047d 0x2a3411f45e59766))) (q (q (w 0x17ae618823e8bcf 0x8fa2fccc3f047d 0x316411f45fb98c2 0x17fe5a5823e8bfb) (w 0x8fa2f4c5e9047d 0x27e411f46019a86 0x19ae681823e8c07 0x8fa338c8f1047d)) (q (w 0x319c11f46739472 0x1a06548823e8cf7 0x8fa343cd75047d 0x2dd411f46d19882) (w 0x1cce6d4823e8e17 0x8fa3a1cdaf047d 0x226c11f474592e2 0x1dee6e7823e8ebf)))) (q (q (q (w 0x8fa0abc157047d 0x29d411f47c399c2 0x1f3e5d4823e8f97 0x8fa3e9ca2b047d) (w 0x173413247d798ae 0x9fe13f823e84cb 0x8fa3eccd5d047d 0x289c11f47dd9a8e)) (q (w 0x9d613a823e8fc3 0x8fa2e6c5cd1975 0x355c11f47eb98a6 0x8fe4c2823e8fdf) (w 0x1fce33a83570dc9 0x12f23fbcc5f0929 0x11bc61c47fb980a 0x1aa453247ff8c16))) (q (q (w 0x1d92401c0410faa 0x39c60047658d52 0x152439f8578907f 0x21de695886490bb) (w 0x292448cb2b1051 0xacc4a282831726 0x1ec0b581871a9a 0x61e0048433087a)) (q (w 0x208244dc6a71239 0x337a12ec30d04ba 0x254c58d489f860e 0x157432548f18012) (w 0x1bb41a7806f1212 0x24545fd88f080df 0x242c1bd825d0a02 0x24a442f86ed00de))))))) (q (q (q (q (q (q (w 0xd3c0bc832f0656 0x1ec66c406f9126 0x192c00d816f0a3e 0x359a12ec00913de) (w 0x23c61a786ed1282 0x23f621e851f15b1 0xdf40ce81470209 0x344688c470736)) (q (w 0x173450982a50592 0x7c11584411a4e 0x1a9c478891d0cae 0x29f412e885f11fa) (w 0x26dc47f86230dda 0x217a0a3c009069e 0xdf6494825d865a 0x1a6c0fb8d331041))) (q (q (w 0x245427f89dd02a2 0x51c494837d15fa 0x224c311806f1082 0x2102037c00911fe) (w 0xdfc0e48c4712ba 0x51e004864b1252 0x1aa41bec6ab0ca9 0x245400f82c9028e)) (q (w 0x1bc4ca84ed0a7e 0xdfa0a3c893069e 0x224c1a781470b0a 0x229c0c1837e828f) (w 0x10e40a38b15093e 0x29f42768ad9087a 0x224c1a7806f132a 0x349c449834f0dc6)))) (q (q (q (w 0xcbc49441479126 0xdf2453c8410873 0x40468580a50506 0x34fc12e437d8012) (w 0x10f41be801b11e3 0x26dc689816b15b2 0x1874494834f114e 0x29600480a486fb)) (q (w 0x267a15cc0090571 0x244de48fd8012 0x246e00489529227 0x272a015c0090055) (w 0x244ab49238012 0x24e60048ae0925f 0x5421a8c00906a1 0x2420741518012))) (q (q (w 0x24ee004893a881f 0x106249ec009134d 0x241c744198012 0x22d600488b4871f) (w 0x311a2efc0090bbd 0x2466d49418012 0x25160048cd49287 0x32522fdc0090bf5)) (q (w 0x2465a49538012 0x266004809892af 0x36924aec0091ad1 0x246d549658012) (w 0x25c60048a0a92d7 0x4aa1dcc0090771 0x2450c412b8012 0x1e66004879892f7))))) (q (q (q (q (w 0x177249fc009127d 0x246b745dd8012 0xee004803a9303 0x35824c2c0091b45) (w 0x245e3498f8012 0x267e0048a72932b 0x33724d3c00917bd 0x2450049b38012)) (q (w 0x26f60048cd8936b 0x29fa1eec00907b9 0x2465149cb8012 0x1e160048784939b) (w 0x1c1214ec0090539 0x244d447058012 0x536004814c9353 0xc5a004c009103d))) (q (q (w 0x51c3768d2706fa 0x1be449834f00de 0x23f4052888106f1 0x2504141825c828f) (w 0x344c56c8441033a 0x18744948d0b11fa 0x10f4050425d8202 0x187444988a704ba)) (q (w 0x10f456c40a18d52 0x4040388d0b0762 0xc5447e84391082 0x1c605088930d52) (w 0x32fa12ec1011679 0x342c4d3437d883a 0x2c1be872d103f 0x24a412e892b0d5e)))) (q (q (q (w 0x40440f425d8c46 0x2c12e8cbf0a62 0x224c0508071083a 0x6c4788cbe80e3) (w 0x5b459e40a19252 0x187420e80a104bb 0x286354892919f6 0x541438d3f197d)) (q (w 0x9744de8b3c86fb 0x10f4220837d0036 0x1aac32a86530822 0x224c03889290142) (w 0x87a037c06f0d52 0x3e453d4071851a 0x28669f89cb0036 0x2e3a10fc0551539))) (q (q (w 0x29212ecbbd01e6 0x96413a4125824a 0x214c52342758616 0x30ba30ec8f9122e) (w 0x2e644464653866a 0x33fa30ec9170c3a 0x1e1440d465589e2 0x163c465472d8c3a)) (q (w 0x9ec2d383990b76 0xaac2e384951516 0x216467f864709e2 0x88435389110456) (w 0x1fb445588df12a2 0x163e47e831684f7 0xdfa2e3c2c50635 0x6de09981c3036e)))))) (q (q (q (q (q (w 0x2dca0e1c0ed04f5 0x96401f830300a2 0x70c648887284f7 0x23e430e8917122a) (w 0x317454341c38e5a 0xa4465988688e5b 0x32c43108b390622 0x26cc33681f50dc2)) (q (w 0x1fb631f89148523 0x19446bd86c7133d 0x26ca40fc9170c7a 0x35ec32b816f19ee) (w 0x195c20e8af88caf 0x191448a46578d8e 0x18743f6881f0cae 0x22344298919122e))) (q (q (w 0x3c441d80dd0386 0x24c399465791f2 0x1fb611c88688d8f 0x14cc6bd82911229) (w 0x20ec32b86c90a3e 0x245c30e80dd01e2 0x214c48c80411036 0xa4647c81c3111a)) (q (w 0x14cc59c87ed05a5 0x20ec42c8d3f0a3e 0x29c44828321063e 0x10440d86c909e2) (w 0x207a169c8f9111a 0x20ec42c8d3f14da 0x10440d8321063e 0xa4416988f9111a)))) (q (q (q (w 0x70e48b861d0386 0x1b1a148c8b5062d 0x1aa40e142d3974a 0x12463141c3922e) (w 0x74c54441198232 0x5820e9c143027e 0xb2c347461d80ca 0x96c37b86578c6a)) (q (w 0x206e16586208fdb 0x158649185610149 0x52240fc4c5079d 0x24c36f485384b6) (w 0x48e1cd812290e7 0x2aa2453c239168d 0x312c05248ab861a 0x2ae41a887ca9197))) (q (q (w 0x1da246fc259060e 0xcb40e148f19282 0x253c660485990b2 0x244610089a4920b) (w 0x24223eec2530fb9 0x23c63788c4b11e2 0x3212484c30f04f1 0x4844e949178c16)) (q (w 0x253e19181c29233 0x65a48cc30b1231 0x1a3a4cfccf71226 0x190c30382ab0592) (w 0x18dc6c449a58476 0x21644e589950c92 0x35ec03b867c934f 0x34fc64186490c6e))))) (q (q (q (q (w 0x5b46ad407790b2 0x320c03b897910d2 0x70c4d3815111f2 0x245442c8d3f111a) (w 0xcbc41d4077929e 0x273203bc1c300ee 0x26743a141c39896 0x292c4cd467d9986)) (q (w 0x250241dc96b04aa 0x1ae45cb48599a2a 0x223656f853a90d3 0x21a45b8832d0889) (w 0x129435244458002 0x11161918444894b 0x21a6000897f1049 0x10403086a9000d))) (q (q (w 0x229c106406190d2 0x1ec657819b02d6 0x3152106c28b0202 0x32942f98c710d32) (w 0x22ec5b388d9067a 0x26741cd433d8c1a 0x12dc46982af05ce 0x15e4486833d17e2)) (q (w 0x125c3d5896f0afa 0xa2c1068cef09e2 0x34fc401807b174e 0x218403b81e110de) (w 0x449686ab123e 0x18443480411202 0xed45dc420d888a 0x1ec08083b1041a)))) (q (q (q (w 0x218469f886f1006 0x443480411202 0x618f844500c2 0x1c030c6a9172d) (w 0x600089c70002 0x2e2003cbad1915 0x1aa45b840b988ba 0x62228001112a)) (q (w 0x83622c85030af9 0xcf6224844d0bad 0x36d21dac6ab11ad 0x273c41944458676) (w 0x125e191832111de 0x22144c485c9193d 0x13540358bef092e 0x13fc1da44978c0e))) (q (q (w 0xed65e286a711de 0xf7444245c980ee 0x1aac46b804118e6 0x23cc2e484971026) (w 0xf743538af487bb 0x23ac19e85f31186 0x238c2f7833c87bb 0x1a9c471433d87ba)) (q (w 0x2e1a1eec33d0b4a 0x23ba24bc33d0d32 0x1eae19685c98d4e 0xc8c44281ff0ed1) (w 0x1722127c24f11de 0x21441278833065e 0x125c47988eb0f56 0x93e19e85a511c6)))))))) (q (q (q (q (q (q (q (w 0xcf42d286ab11c5 0x23bc27f8574867b 0x111c19e88d707ba 0x93e12780770896) (w 0x141c24f80fd1065 0x1aa4477857509e2 0xcf62258447098e 0x17241eec4ff1789)) (q (w 0x238c2fa868a892f 0x125e2248447092e 0xcf42e4c3cd085d 0x1da444289751026) (w 0x23cc24b88d707a6 0x2e840e4824f04b6 0x2b1425a8d84867b 0x21b446d825904fe))) (q (q (w 0x112435182d90956 0x9fe12780930896 0xf7a19ec33d11d5 0xcf41c98449088e) (w 0x17d41da88e2867b 0xcd4585433d867a 0x2bd46da8ba10dee 0x1b2c00088eb076b)) (q (w 0x235a19ec56b067a 0x17d41ef83990d52 0x112422386a711c6 0x1b442e4449795ea) (w 0x23ac12d849711e6 0xcf403b83d3049e 0x93c2ef88ea867b 0x125e19e88c311e6)))) (q (q (q (w 0x24322800f1931 0x23ac3858bef0c6a 0x10440984d500d6 0x93c0e68497110a) (w 0x1aa446b88f30dd6 0x3aa004c33d1186 0x1be43c244978736 0xcac5fd8850896b)) (q (w 0x172648d81ff1066 0x23ac2358a0512ed 0xcf446181cd0b92 0x23aa2e4c6f9049e) (w 0xcf4461824f11be 0x236c55288d68d17 0x21b42e484c9099e 0x112c25a88130d16))) (q (q (w 0x236a25ac33d1186 0x1a6c12c84ab092e 0x22142228b8710da 0x112c2248009096a) (w 0x93c19e88c3039a 0x177c1da88f28013 0x1bdc3c243b591d6 0x230c12783b4888b)) (q (w 0xed60048077067a 0x17843748743125d 0xed4127800111d6 0x2619e88c30012) (w 0x221dacc1911ad 0x1bd400040098d4e 0xb2c51640018dd2 0x1da46258940896b))))) (q (q (q (q (w 0x133e26780768b93 0x1da0ffc1ff00ed 0x1bd403b468b8de6 0x148e29180768da3) (w 0x1da268c4d100ed 0x15fc03b46eb8df6 0x14ae29580768aff 0x1da0fec1fd00ed)) (q (w 0x149403b41f983f2 0x1bbe37780768a4b 0x1da230c46100ed 0x14a403b45278a4e) (w 0x148629080768a53 0x1da232c46500ed 0x155403b45598ab2 0x155e2ab80768aab))) (q (q (w 0x1da2adc55b00ed 0x160403b45898b12 0x160e2c180768b03 0x1da235c46b00ed) (w 0x161c03b446d88da 0x11c623880768b0f 0x1da2cac59500ed 0x164403b458b8b16)) (q (w 0x135626a80768b23 0x1da264c4c900ed 0x165c03b44cb8996 0x130e26180768b2f) (w 0x1da2c2c58500ed 0x145403b4205840a 0x145e28b80768a2b 0x1da28cc51900ed)))) (q (q (q (w 0x7cc03b45538aa6 0x7c60f8807683e7 0x1da0f6c1ed00ed 0x80c03b4207840e) (w 0x168e2d180768407 0x1da2ccc59900ed 0x167c03b459d8b3a 0x166e2cd80768b3f)) (q (w 0x14e203bc5a100ed 0x15ac2b245398ad6 0x159e2b585668acb 0x11ca105c56b0415) (w 0x15ac38144738ad6 0x13762b584dc8b43 0x14da29ac56b0a69 0x15ac10445378ad6))) (q (q (w 0x13662b584d88413 0x135a26fc56b09bd 0x15ac38044d78ad6 0x15ae2b586fc8de7) (w 0x3592000c6f70001 0x181c5a146f58a46 0x1bee04b89b48df3 0x1fca37ec51d1a01)) (q (w 0xc1c1c147018de2 0x48e26681228e07 0x30aa385c30d1221 0x182c45547438372) (w 0x1eae1a788f08ed3 0x5423f9c30d1075 0xcf4568483b86d6 0xe960eb83a490a3)))))) (q (q (q (q (q (w 0x21a626a82050b45 0x294437c3850d29 0x168c0dd8207114f 0x156436f48ab8b32) (w 0xfe4218800e91c7 0x94c24b43f987f6 0x125e24287388863 0x1b2239cc46b0d2d)) (q (w 0x15645e748f18a4e 0x1674062859891f3 0x24561cd8c449223 0x248a48dcaf511e5) (w 0x14842cc494f88e2 0xcf4461497788ca 0x26760048af49313 0xe6c2f2898f07e5))) (q (q (w 0x269e23584cf0aa6 0x23ac23584a31235 0x2419e824f1186 0x23cc37788ea8947) (w 0x2f14251c4a3133a 0x141c63f88329237 0x128c00488ef09e2 0x44c343886c936b)) (q (w 0x12c42518975110a 0x69c04985e711b6 0x2674479844b0892 0x246a343c8eb049e) (w 0x26243438813136a 0x44c59a88128d0f 0x21b417b88db01f2 0x179c1f482430f2e)))) (q (q (q (w 0x1f743f0827f1066 0x141c049842f0fb2 0x2e842ba88f30392 0x112c22684471972) (w 0xebc251800911de 0x93c19e88c3034e 0x235a13fc8eb0d0e 0x24477827f07ba)) (q (w 0x112c13f83b48013 0x156425b427f8892 0x13244ce88f3067b 0x9fc3f4839b0012) (w 0xffc047808d0112 0x264c48407080a 0x2261cd84c907e5 0x236236820700ed))) (q (q (w 0x292004c24f0011 0x104424408f83e6 0x1d447e424f900e 0x5d467d801684ff) (w 0x6240198441020a 0x40e0bc81028313 0x5c00c800f0ec9 0x2e6447843b596a6)) (q (w 0xfa612c874487bb 0x1f0c12c8a6b0799 0x101623285a287ff 0x286a203c00912c1) (w 0x2454444418012 0x11260048716888f 0x1c8a225c0090f05 0x24048444d8012))))) (q (q (q (q (w 0x128e00487248123 0x1c6a343c0090e51 0x243c447178012 0x1c8e00487908e37) (w 0x1c2238ac0090e29 0x2420547098012 0x143e004850e8817 0x25ca29dc0090a75)) (q (w 0x245d747258012 0x79e00481e68e53 0x32323c1c0091341 0x245b447898012) (w 0x1e5e0048c688f23 0x12a23ecc0091689 0x245c744a98012 0x1f860048c148fbb))) (q (q (w 0x1d2a3f4c009128d 0x24683474b8012 0x20ce004894c9027 0x22ca2c6c0090b19) (w 0x241d2486d8012 0x22160048c86874b 0x74a12ec00904b9 0x2444641d38012)) (q (w 0x79e05681e68013 0x112a446c63d158d 0x22ce1d187738ee6 0x269a461c20706fd) (w 0x235e1cd8c45034e 0x1bac10381f3114d 0xfec5728c7a914f 0xe6c45380890b46)))) (q (q (q (w 0x236e23581a70992 0x159a475c46b114d 0x149c1da48ef89da 0x5bc4cf48f18a2e) (w 0x246e3d9866691e7 0x65c0ce816d1b89 0x9ca4a3cdd51a7e 0x1564371494d80d2)) (q (w 0x1ce6305873892c3 0x25ce32486371159 0xdfa4bac4710d25 0x11c403b498983fe) (w 0x267e23583fa933b 0x348c29b8d0f0539 0x2686305868e853b 0x185428987090f29))) (q (q (w 0x1b6436d85791152 0x34040e481fd0a7e 0x228c270851f020e 0x16840fe461582f2) (w 0x14cc36481990002 0x364430a88ad0ca2 0x1d4481836b0646 0xd7c1ad8cef014a)) (q (w 0x22b230ac33506ba 0x1e6428f86518a66 0x19440cc470999de 0x27ac47f4651820e) (w 0xa0c1b5818f046e 0x71c06b418f8636 0x1fc3ea80a51162 0x194403d819300ea))))))) (q (q (q (q (q (q (w 0xc6c3848283031e 0x34fc30a8d9119de 0x5bc68988e506d6 0x63e3228ca881af) (w 0x8de0f982070149 0x29230ac4c90b31 0x81c38146518cea 0x454257470986a2)) (q (w 0x12be0538812822b 0x182c5764795866a 0x269e3058a0891cb 0x1da4dac35106f5) (w 0x15640468701011e 0x149c456408f88d6 0xd341bf49c78a2e 0x23f418a49cd83d6))) (q (q (w 0x23e264808e939f 0x30224efc1fd0149 0x4843af49f58be6 0x3d43da467b8cf6) (w 0x36c052475f81f6 0x36e09080f51b9a 0x122c090c2251065 0x125423c847b01de)) (q (w 0x9642f140ef891e 0x142c38d422584b6 0x38c247871909f6 0x2f5434f85a9004a) (w 0xe642de8ce30b8a 0x189c09040258bea 0x95c13b41218c5a 0x4a437d8a9a93f3)))) (q (q (q (w 0x11ac1fe4a019492 0x285445f4a058c16 0x175c50781af057e 0xe644cb8acb1502) (w 0x25020d7c3c30b4a 0x2bbc4a248bf8a8e 0x197c4fa4a0986a2 0x24b409689029417)) (q (w 0x2856083851d1427 0x33a429785331425 0x284e44b89bd142a 0x5bc3da8d4d19d1) (w 0x2504509831102da 0x225c47e80750696 0x151c0524a159a7e 0x21f467c88249433))) (q (q (w 0x168600085a09437 0x34fc5f589790f69 0x1074209831f10c6 0x147c6f94a218c6a) (w 0x28945af8cf2944b 0x6240834a278002 0x111404c88f306e2 0x5bc3648897062e)) (q (w 0x289e51286a9144e 0x2d7c51382db19d1 0x168a513c001144a 0x28ae23581f909aa) (w 0x28b651386351445 0x2354516846f0e09 0x250c6218a1a945b 0x248451688630456))))) (q (q (q (q (w 0x286e35489030d4e 0x286c44b8a21144d 0x1aa415289029437 0x191c49088630456) (w 0x289e50d86230c7e 0x289c3648a211449 0x310c5718a569443 0x1b2427886a71242)) (q (w 0x288444b86a91206 0x286e0008a1b144e 0xacc03d89b70f69 0x61c3da4a219a7e) (w 0x284a0c3cd3f02da 0x33a2512c9cb06d6 0x28920c3c16f030e 0x28540c383190542))) (q (q (w 0x23f451042a186d6 0x284a150c2a10e1a 0x61c4ca836b0326 0x367c13f81948e1b) (w 0x10f467484e90e1a 0x61e0c389950542 0x5b442c82390f69 0x34fc5c48995030a)) (q (w 0x31c052427f830e 0xb41598283086a 0x5ac3da80391a9a 0x34fc03f819902da) (w 0x26f403a858e8543 0x26a41508ce902de 0xaa20c3c18704fe 0x2fac3da807b0472)))) (q (q (q (w 0x61c209841d0516 0x23f41bf41879a7e 0x90c0d28b0e84ff 0x19445c89a30212) (w 0x61c42241a5861a 0x61e35c832f1aa6 0xa86183825919bd 0x4fa21ac6eb0d1d)) (q (w 0x2d720f3c13d03ce 0xbcc053860f057e 0xcd447e8ab30dae 0x1ed637587088e1b) (w 0x1ed442cc6eb06f5 0x1c241bd47b5860e 0x2ca384c3071732 0xbc44f440b38a8a))) (q (q (w 0x99434d869f13ae 0x151425083d308aa 0xf1c3bc891a84cb 0x1b6c34d86b50956) (w 0x15d24d4c54513ae 0x2ac2bd49bd816a 0x10a429e40a98152 0x17b44d48c3d07ce)) (q (w 0x90c32f83c10292 0x12ac2ea845b0aea 0x283417982bf0d36 0x1b6c35a8933022e) (w 0x1adc17c84a10712 0x932055c54513ae 0x10a41f380570006 0x2c7c3f0871d0e9e)))))) (q (q (q (q (q (w 0x15d4055844d0122 0x17540a4845b0bda 0x12ac12182bf0782 0x1adc35a865f05e6) (w 0x1b6c50681170d36 0xbe41c4893313ae 0xe60685450942 0x2ae4088c431061)) (q (w 0x205c444844511fd 0x45e001833b0d52 0xbe634c85d117c9 0x207229ec6a7111d) (w 0x1b6e22285d18d4e 0x1b6c41087df1081 0x62c2f78dbd0a7a 0x377417682f105f2))) (q (q (w 0xcec19a85451422 0x45e08b84770006 0x12aa0c5cc9b0315 0xbe62a2869f05f2) (w 0x12b20c5c18b05ed 0x2f92176c6a305da 0x12c417b869b0baa 0x45c08982ed095a)) (q (w 0x247208bc0030a8a 0x183c2df823104b6 0x93410985ed0cce 0x1edc3a7869f0e3b) (w 0xd0c6f684370122 0x2f9432f81490682 0x90c08b84ad0d36 0xf0400182ed05ee)))) (q (q (q (w 0x24ce2a281130962 0x15d42bd81d90a25 0x144e307866683b3 0x22a42ba85050fb1) (w 0xbc460581489353 0xa7c1994a0d8486 0x1e743b187170166 0x5f44a840b38d72)) (q (w 0x2a438b879d02fb 0x2a635c83410686 0x100c054817d0165 0x11dc30b81170c1e) (w 0x1b3c17686130d4a 0xd0c1a085451bda 0x1f62054c0030676 0x15e42ba80b502fa))) (q (q (w 0xd041a1833b0152 0xc2a28ded1266 0x2ce4de85788153 0x1de422d845d1841) (w 0xa7e3dc87170f66 0x1a7c21684290b85 0x30642558ab503b2 0x100e05985f7078e)) (q (w 0x2ad41f0842903b1 0xf860598c3d1832 0x100c1f084a70b25 0x1e4c3c78717053e) (w 0x1ecc3d887b90ef2 0xe242f686b90cce 0x2a42a28ded0942 0x197c3678a0d05ee))))) (q (q (q (q (w 0x17b408b83410686 0x2a62a2800305da 0x2d943f083db1351 0xf6e35488fa853f) (w 0x20721f0c4fd0d4e 0x37435380eb166a 0x764242898d09ae 0x7241f087150f36)) (q (w 0x11742fa83d70af6 0x17b435c84a107a6 0xf820ecc0b30782 0x1c8c214842d0b86) (w 0x2cc0ec83c70eee 0x1adc35a84ab053e 0x2a45f286990d36 0x12841c48ded05da))) (q (q (w 0xd041a1833b0a8a 0x2a649981170006 0x72440386550af1 0x1bdc36d837f0456) (w 0xa7e405882103b3 0x8bc113836914a9 0x37b4186853d0bea 0x94e129841887af)) (q (w 0x8842f68c9f11a1 0xf4c3538d8a87c3 0x24cc14f844507c2 0xc19d80a9066a) (w 0x1c1c68243e18a8a 0xf5c1f0853d0bea 0x17b408b8335053e 0x2a42a284a10712)))) (q (q (q (w 0x2a600189330676 0x7640be88bf1009 0x202c41086f706fe 0x65c019819883b3) (w 0xe2635488fe853f 0x11143ef88410a02 0x123c5908b1e87af 0xe241f0c0b308ee)) (q (w 0xd042a2844507ae 0xcec08b893303b2 0x7662a28003066a 0x24c458e85b90a6d) (w 0xaec4dd86a90d92 0x88411588490c8e 0x16341f043899126 0x1aa444480f301ca))) (q (q (w 0x168429e838912a2 0x764449825b1bda 0x45c05483410d96 0x151400183350676) (w 0x45e278876e8153 0x37dc60c80b316c9 0x11dc27f82ed1bba 0xc1a083430a8a)) (q (w 0x44c3ec41d98d5e 0x117c1e3857b1836 0x1c943c5877d0cc2 0xe262a2844d0e2e) (w 0x62c17885d50961 0xc17682f90bde 0x309439243c78a8a 0x183c3ec84590226))))))))) (q (q (q (q (q (q (q (q (w 0x2c242bc80b30aea 0xd041a1833b0a8a 0x13fc41143d78006 0x17540c54403954a) (w 0xd0c5b282f90b9e 0x62e2a282ed0682 0x151408984370962 0x197c2ea815485db)) (q (w 0x90c34d83c117ca 0x44c54f84ad0962 0x10a605485451046 0x4fc39480530dfd) (w 0x12b423f843705da 0x309c5ed444d8a8a 0x84c54f4459900a 0xcb422c8113089a))) (q (q (w 0x2e1400180dd12a2 0xbac16c8bc10152 0x10a419785451972 0x90c1e08154889b) (w 0xbb454f84b10786 0x32e432f80030226 0xe220aac5450852 0x62c3ec8ab51152)) (q (w 0xd041a1833b0a8a 0x1c1419688068317 0x2e140c580a705db 0xbac16c8bc10152) (w 0xcec40585451972 0xcbc0aa88050006 0x7ec0ce418b8852 0x127c35582ed077a)))) (q (q (q (w 0xf4c1eb84dd09e2 0x55440588050316 0xc19d84a1089a 0xb645e080a9170a) (w 0xcbc2a28cb905d6 0x2a140ec41558852 0x10a405485450806 0x1edc38e81488317)) (q (w 0x1a7c1e085d50e9e 0x12b425880910486 0x205c0898437153e 0x32e432f81550316) (w 0xd041a185450852 0xbac16c8bc10006 0x62e69f894682ab 0x7dc0c5832d10a9))) (q (q (w 0x13c427f8889106e 0x2e14001833b07ae 0xbac16c8bc10152 0xcbc2a28cb902aa) (w 0x22243ef88368317 0xcd4197818b03b2 0x62e0aa80030676 0x7dc0ecc3351645)) (q (w 0x22544808dbd1086 0x2a4001833b0316 0x1f642bc418b82aa 0x76444a42ed8166) (w 0x554001833b0152 0x96c12b82708713 0xf5e4948221061a 0xf0c4f482f11835))))) (q (q (q (q (w 0xbe4186891711a6 0x5f4110892907ae 0x15140fb896b1086 0xc19d889502aa) (w 0x5520bec3890152 0x20aa0ecc00303b2 0xbb427881d90876 0xd0c1a082eb1782)) (q (w 0x5f419780030676 0xb640548155026e 0xf1c2a041d98a8a 0x26144d28283111e) (w 0x1bcc415889319ce 0x32e432f83350d96 0x5f42a2832f03b2 0xc19d80a902aa))) (q (q (w 0x20c4269883c8153 0x15040278265078e 0xa0c32f83350942 0x32e4196882712d6) (w 0x2a40fb85450316 0xcbc001815503b2 0x11ac346400382fa 0x5f635a8be08153)) (q (w 0x1a9c0ecc6a902d1 0x2b4a17cc82b04cb 0x417c8389840a 0xbe609b80031082) (w 0x23f21e3c6ab106d 0x6965918335034a 0xc17c8b97040a 0xf64056840685f3)))) (q (q (q (w 0x254409f813d0052 0x11dc52880ed1596 0x1bac1bf40ad8226 0xf6640a871a87af) (w 0x210c1968bfb104d 0x230c0f980a50d52 0x20dc42086eb07ae 0xcd41a18341015a)) (q (w 0x44c5fb88b91056 0x2b600182f9100a 0x168c2b4849d11e5 0x273447e84710b3e) (w 0x149437581ff07ae 0x1b2c250800303e7 0x100e23585a285f3 0x11c447e4429899e))) (q (q (w 0x136c1eb85a3086f 0x7fc04c830d0dd6 0x128417c80030dd6 0x1abc64e83d6889b) (w 0x1134235859f0a7e 0x113600181ff0dd6 0x167c2ce846b09b5 0x26e355809a88b7)) (q (w 0x16ba22fc1b90149 0x24bc1b0836303ea 0x28f2253c0f5136e 0x24bc50344ab8472) (w 0x3c6e981f5130a 0x3ec093807b0956 0x5a449584a70036 0x1aa447f80411042)))))) (q (q (q (q (q (w 0x217c19088411a7e 0x1a9c57f44ab95fe 0x145c56c44ab8956 0x24bc37144ad8a4e) (w 0x135e23680a489a7 0x12aa26ec35f1a25 0x7c405244ab863e 0x130c19e41f18406)) (q (w 0x14f652e88d0867b 0x3fe48080ff1099 0x242c47f8dbd1081 0x5360a683088ad3) (w 0xde22c9c6eb1251 0x9bc2dcc06506a2 0x5822e7c30b0fe6 0x25ac185814d0b72))) (q (q (w 0xde20a6c5cf04aa 0x534185896b05f6 0x17620a6c5cf04aa 0xd4417e42fb8d32) (w 0x534185825f00ca 0x9841858cde85fb 0x25ac184414d829a 0x16e20a6c14d1332)) (q (w 0x53418582fd0296 0x53649c86e28297 0x36a130c05f1955 0x36e1858a3b04aa) (w 0xbf60a583211115 0x215c486853112e1 0x5a407e831f0646 0x52c44581370b56)))) (q (q (q (w 0xbf617e8839121e 0x222c19186a71219 0x52c17e89070b73 0xc2c128846685fb) (w 0x10f46be45cf85fa 0xacc6e48d1312e2 0x2cfc03982391bd6 0x1f1c5bb835f10ae)) (q (w 0x52c44585cf1232 0x52c445831f05fa 0x372c3b2875e85fb 0x4a44d680db01f6) (w 0x125c42240db8616 0x56406d8843106e 0x29403289d30df6 0x464527835d19a6))) (q (q (w 0xc2c094830304b2 0x223a06dc3210646 0x2edc5498a8f1372 0x12444180dd0996) (w 0x2224500815902c2 0x29408c80650df6 0xd7419a889704b2 0x293c4e98cd30606)) (q (w 0x36c094814b0616 0x46612d889281b7 0x4d206dc0db05f9 0x13544cf41298cbe) (w 0x1d4438d416180d6 0x173e1108dc085fb 0x167a2eacdd5106d 0x5822fbc5550a2e))))) (q (q (q (q (w 0x130c25e41618c16 0x19562378b068c2f 0x1a3637582370701 0x1b3e06881130905) (w 0xf3c25b81c50acd 0x21743ec46db8736 0x1adc0a78d1f0166 0x734218414f8a86)) (q (w 0x1bee353885a8863 0x339c09b81d910c5 0x137438841d99092 0x7644ac835f08ce) (w 0x212467380af13fe 0x16ac06d84a10616 0x216c3538ce683b3 0x1aac42a41d983b2))) (q (q (w 0x1376191884888cf 0x93c383c6a910a9 0x76626e886103b2 0x1c46121841b04b1) (w 0x167a38ec6f1143d 0x1d463788701046e 0xcbc4138ca703b1 0x10ac21383e68ebf)) (q (w 0x1b6e26286da8857 0x7623b1c6eb0e71 0x218442f80011922 0xd9434641d98ebe) (w 0x1d7e378885e86cb 0xff23b2c6eb10bd 0x14245cf4779806e 0x211c57989508efb)))) (q (q (q (w 0x216c42f862303b2 0x15845a6478b8c4a 0x1d44380847108ca 0xd0c2a745618ab2) (w 0x213a2a7c6d50dae 0x88428d478f91ce 0x188c11889510d7e 0x8c60ec884710b6)) (q (w 0x211c4f185bb12a1 0x1df4425853b03b2 0x146c3b1878e8a37 0x188c425885f0a76) (w 0x146e3be8137049e 0x34042cf84651699 0x1434375882703fe 0x12544f1853f09e2))) (q (q (w 0x1e3e09b824f0daa 0x125442b84f10ac1 0x4dc12786f1131a 0x1e3c43189e310be) (w 0x183c3c5885f0726 0x146a2b0c60d0d62 0x2b3228dc5610096 0xc8c424830d040a)) (q (w 0x124a2b0c85f0dde 0x1a8c16f82e11aee 0x146c2b0880685bf 0x24c2f4456190c6) (w 0x7644238243048e 0x1cc4427870f1ac6 0xe84351847b10ae 0x29c4225853b0732))))))) (q (q (q (q (q (q (w 0x12c3be89e3151e 0x764423884b0f92 0x13fc431885f0a36 0x8141c145618ac2) (w 0x217c10789e30dd6 0x5a44248807061a 0x212c3be853b0b56 0x1584242851b0096)) (q (w 0x90c23d8d628d47 0x1d8c3b4818b151e 0x217c40386230d46 0x1f2422582df0e62) (w 0x14ec2d581691092 0x211c025884b0efa 0x1584242851b03b2 0x62e1708bd68097))) (q (q (w 0xb7e23584d500ed 0x8c602586250461 0x28c44b186510d1d 0x1b5a15cc6f10572) (w 0x209c0fb8379066a 0xc3415c8863065e 0x181c11883231092 0x217c28d88070c46)) (q (w 0x189442d860f0d62 0x1724673404b8096 0x16740fc88268463 0x132c63784f10a1a) (w 0x12c2ac87ab049e 0x270c42442b98dde 0x13743778ad285c3 0x13c45f9845a8a37)))) (q (q (q (w 0x211c28d880714e2 0x215c377848503b2 0x14fc520451b8572 0x8dc1028701100e) (w 0x215c23b84dd0a36 0xae60ec88470572 0x7fc413850d1611 0x14fc21b859e89bb)) (q (w 0xdfc28dc3351566 0x13743758b0909e2 0xb8415c88630096 0x12c561885f0d72) (w 0x1ac4359844a8097 0x153c2268ce68573 0x13e4352844b0c26 0x1ae4278848909fe))) (q (q (w 0xb8615c87a305b2 0x2c8a244c38505a1 0x1024307854f0e1a 0x764423884b0f92) (w 0x2bdc578440983ee 0x1024419862f08f2 0x339c4e1812d089a 0xb6435c82e10d82)) (q (w 0x3c441380ed100e 0x1e8c42f81d9108e 0x1f2438782b90f5a 0x212c02580e501e6) (w 0x209c35c823085c3 0x102642f804b01e2 0x1882170c2e110c6 0x1bac32f89890622))))) (q (q (q (q (w 0xa3c4f344dd8a9e 0x15f40f280a7014a 0x5ac5a684dd10ba 0x1134311842702de) (w 0x4b43578b09032e 0x339c4e1886303ee 0x108420085090812 0x1c3c3a087a305c2)) (q (w 0x37435c884b0f92 0x3b440380e501e6 0x211c02580f1104e 0x2d320f2c85f03b2) (w 0x1f447e80a51a36 0x5b40b587a91a16 0x4b40ce819702de 0x1ae467389c303ee))) (q (q (w 0x209c076880701ba 0x794108804b01e2 0x1f619a83d68097 0x1b9421785590799) (w 0x796377809304b6 0x1ae41978231104d 0x8c63b288488423 0x339c41382f910c5)) (q (w 0x764423832f0422 0x44c61b428f90c2 0xbe63a6844885c3 0x218c22382b91a3d) (w 0x84411381d50ae2 0x212c3e489510286 0x211c08582d9124a 0x23042bc440183b2)))) (q (q (q (w 0x189435d86bf10c6 0x89c2d485bf0422 0x76442382d90f92 0x109e3ee87968813) (w 0x8444318d1f0a86 0x1c3c38984470572 0x42c20081390812 0x17d4242884b0f92)) (q (w 0x76442382d9124a 0x16fc6c9872a8273 0x2c2428187dd0d4a 0x4ec44242b98d5e) (w 0x4ee16c892500aa 0x1d5436086290e35 0x1c943308cb88803 0x120420085030ade))) (q (q (w 0x1abc12685a50d4a 0x1c5c04887830e9e 0x4f445c8d21057a 0x356408583f50646) (w 0xfd616c800501be 0xae627a86bf0571 0x4e42898247153d 0x128c09d87b90dfe)) (q (w 0x347c5598cb90e2e 0x230405985750af2 0x1b0442e862910be 0xc35782b90eaa) (w 0xfd416c89250bea 0x764423804b10aa 0x23ba09cc7c91096 0x7740ac413b8382)))))) (q (q (q (q (q (w 0x218c2e4885e82b3 0x76442388570006 0xde20e0c4d1098e 0x76442388b9066a) (w 0x3f40e0815d0212 0x46a0e0c30d03ee 0x15c41f084910196 0x1b7a065ccc90ae6)) (q (w 0x2d642aa85f70d0a 0x77629581f90d92 0x1da15cc04102d1 0x8c0a143e188d6) (w 0x6ca011c3a3004e 0x6a608781a90a92 0x29c22082c5083d 0x26cc49a89bf0636))) (q (q (w 0x2d64684816f10ae 0x218c374884b0c6a 0x217c242804102d2 0x216c1f78321104e) (w 0x211c16c87070d4e 0x308c5a641b383b2 0x26cc28f853308de 0xc8441381b30d92)) (q (w 0x1a9c0b488630dd2 0x217c38384850082 0x6cc0ee80ae8367 0x218c374836b049e) (w 0x121402086a702d2 0x1faa057c85f0e0e 0x10ac00441b38be2 0x2d3402b84790c1a)))) (q (q (q (w 0x147c29980a7091e 0x188c36489b309e2 0x1c7c6db83c10366 0x77442882270dfe) (w 0xc841f78bbd104e 0x2bc427820f0bea 0x5a443186e905b2 0x1f2442f86a710b6)) (q (w 0x12140ec88471096 0xdac383824f0082 0x1bfc0ea828080af 0x6b425184490ea6) (w 0x2be16c8a9f1346 0x68e0d1833905e9 0x1bfc158880112a1 0x12c23341ad96aa))) (q (q (w 0x1bbc47c41b390c2 0x15e02b89c283bb 0x10a2127c41d16b1 0xa0637b852311d6) (w 0xce62f785df10bd 0x16742d1855b09ad 0x8140b143f5846e 0x3a4413440989aa)) (q (w 0x21240e481ff027a 0x83c4c1441f80ae 0xd0c0d4442b8b56 0x1bdc42f41a9839e) (w 0x10be0258860839f 0x15644b0808d1245 0xce4424408d8992 0x15c118433980ae))))) (q (q (q (q (w 0x11061a583168463 0x18a4687870d12a5 0x13c42978b09169a 0x2124357884b0f92) (w 0x211c025885500ae 0x1e540a3444d83b2 0x254a0a3cd0f12a6 0x1ea419a822100e2)) (q (w 0x37407c89e112a2 0x263c5a6849f1912 0x212c36d844d028e 0xb6449286af0d96) (w 0x1aac42d81d9108e 0xcbc41381c1100e 0x1bdc430804b10aa 0x8c402b884910be))) (q (q (w 0x113c1a5897a828f 0x1bf40b78d130abe 0xcbc4138147083a 0x1bdc430804b10aa) (w 0x51e02b884910be 0xdcc18b813b169d 0xcbc41381c1028e 0x1bdc430804b10aa)) (q (w 0x21240ec86cb10be 0x218a0a3c23100ae 0x15c42481470ebe 0x1aa41978860828f) (w 0x27844234231904e 0xd3c43186af03b2 0x15c4248861066a 0x159c164801e889b)))) (q (q (q (w 0x12ec1bf89891282 0xc5418b816b037a 0x7040a3844d1a26 0x8c40ec80571092) (w 0x2d64668444d8d52 0xe0a26bcb4d08cf 0xc3402b884903ee 0x15c424814709bb)) (q (w 0x14260ea864c89f3 0xbd417485138216 0x1f2429dc0ed05b2 0x21540bc86b91096) (w 0x15c353885b089a 0x13e440381d9108e 0x17f4178841a8a93 0xdfc0e48941027a))) (q (q (w 0x3b419c86e10cbe 0x1a9c42d844d10aa 0x211c0a380571092 0x752178c33503b2) (w 0xba45bf816716b6 0xccc3ae875b0e6e 0x1f2417888630686 0x216c0bc86b91096)) (q (w 0x211c16c80570d4e 0x113442a80ed03b2 0x15c42483351312 0x13e44038549028e) (w 0xce626e880685e3 0xd0e02b87851091 0x1a44c8441b828e 0x1fec0de800b0b1e)))))))) (q (q (q (q (q (q (q (w 0x7641cd81cd079e 0x1bec2d580571092 0xcfa26ec44d0836 0x92442f81d30c16) (w 0x212c3e48bff0486 0x76442380e907a6 0x13ec436886283a7 0x74c5b68491011a)) (q (w 0x212c3e482d9044e 0xe7c07480571092 0x16fc11085bd0742 0x16942f781d9108e) (w 0x106c40386fb09ba 0x21540a382f1104e 0x74e311808d889a 0x125404685bb0e59))) (q (q (w 0x3a40e986c909e2 0x51c17888270df6 0x106c403844d10aa 0x2362268855085e) (w 0x51e0258b5910c1 0x51c27689bf0a75 0x211c42587c90d92 0x12c430805703b2)) (q (w 0x25045888566828f 0x20ca0e9cd0f139a 0x89c68b8d310116 0x18341f780ed149a) (w 0x51c278851f169a 0x211c16c884b0f92 0x1a9c42d817903b2 0x119a0a3c04b10c2)))) (q (q (q (w 0x21840a382f18822 0x6840b341478096 0x1c6c5ad873d019e 0x264c43140cf9066) (w 0x121c35280cf0d6a 0x1b243118c6d0b66 0x212442587c909e2 0x3b4025886100ae)) (q (w 0xb645268227045e 0x14220d0c1d9108e 0x22c5bf81a11a62 0x15c42587c9149a) (w 0x76442382d90096 0x19dc26b41a181da 0x6842f7885f0bca 0x1324353885b028e))) (q (q (w 0x12c43084cd100e 0x5e404684c510aa 0x218402b8849039e 0x23426288550096) (w 0xb643a483a4828f 0x6860eb850101da 0x212c3e48147104e 0x132425081d9108e)) (q (w 0x131442a84cd100e 0x2d2419c408d811a 0x36f441386ed05b2 0x211c046885710c6) (w 0x2124354885503b2 0x11ac3a8414780ae 0x155435386c9164e 0x212443186ed0a2e))))) (q (q (q (q (w 0x2d3219cc14700ae 0xfd423083570cf2 0x201c26a82050b46 0xb6404688571692) (w 0x1aa442a81d9108e 0x15c42488630dda 0x209a19cc339028e 0xcfe278852b15aa)) (q (w 0x215c35488550672 0x1f20a3c147011a 0x212469d8113083e 0x1f60ec884700ae) (w 0x11ac03e8869100d 0x21245cc86a910aa 0x211c0a3800300ae 0x217c046885703b2))) (q (q (w 0x21540a38003067e 0x215c0ec88470d52 0x51e217807d811a 0x23442b828f10bd) (w 0x1f603e814710aa 0x28a42df85030fb9 0x16f2046c2e701be 0x124c5cc869f0fee)) (q (w 0x216c10785f50856 0x218402b88490d4e 0x3c403e884f0096 0x51e1188855104e) (w 0x2acc261853f1221 0x218c0f9833511fa 0x217c375821107ae 0x149402b884903fe)))) (q (q (q (w 0x51c430804b10aa 0x217c108886283b3 0x704403885b0272 0x1f4427804b10aa) (w 0x7640a380571092 0x34ba025c1b310c2 0x73c1a1413981da 0x12c02b8849100e)) (q (w 0x6ce66b86c8828f 0x1a9c42d81390c46 0x15c424885f0dee 0x3b4025807d109e) (w 0x12e0258707028e 0x23fa02bc22b0b89 0xba406e88f3031e 0x1b2435388fb0456))) (q (q (w 0x55447b407d85b2 0x74c0248903096e 0xf4c47f87ed0b92 0x22b42958099061a) (w 0x137c03e851f0a66 0x264186807d0a56 0x1bdc47f407d87a6 0x250a03ec07d028f)) (q (w 0x222403e8871028e 0x41203ec04b0d52 0x65c0cc81750066 0x1d8c2cf818f09da) (w 0x310c29581ff08d6 0xdc3ff41478dee 0x2944a0846f160e 0x23dc1cd89cd0a8e)))))) (q (q (q (q (q (w 0x310c40b81471266 0x177c48186f70d4e 0x250c4384147918e 0x22b20a3c6f7028e) (w 0x1b2428f8cc3053a 0x23ec32e862319a2 0x23fc46386f70d4e 0x1b243118a1c8383)) (q (w 0x51c2f781c10a56 0x1bdc35388fb0456 0x222403e804b11fe 0x7b44ef407d8d52) (w 0xe645e180ee828f 0x3be31686270bea 0x1a720e0c2bd0495 0x11e441941cf8582))) (q (q (w 0x123a0e9c48f08f6 0x78c25141d989e6 0x138c2bd41e383a2 0x83e2a18c0e83e7) (w 0x84627384e50ae9 0x1c8a0f9c1f30af9 0x12da118c6270c5a 0x444392428f8986)) (q (w 0xf0c22a84b108fa 0xf9405a8140857b 0x1b0c15940b580aa 0x241405e88b50472) (w 0x2ccc3bf837902ee 0x324465388cf128a 0xd2451a82ff04aa 0x1aa42b44177860e)))) (q (q (q (w 0x1bdc3848177194e 0xc44b41779922 0xdea19cc8651116 0x347c229433f86ae) (w 0x324c02543438166 0x106e1b08314874b 0x107e1e18be7132d 0x128a215c98b0095)) (q (w 0xd12217cd1f0166 0x18821a2c71b0ed6 0x1152226c63d0516 0x7c403b44538d3e) (w 0x814345838088c3 0x14ac41a4467861a 0x149c68644d79772 0x106429a44d789ae))) (q (q (w 0x8640ad44dd881e 0x23d404b80c309cb 0x139e34a8d1d08e6 0x23da279c23b0095) (w 0x207227cc8190082 0x5c1c845098082 0x21a229dc019001e 0x146426b454988d6)) (q (w 0x29bc0018b988a9f 0x14fc5c086948abf 0x5422b0c09310e6 0x15a64ee86231396) (w 0x327a2b9cbfb1281 0x12a11dc6090476 0x11ac23045c996be 0x177e321804a88c3))))) (q (q (q (q (w 0x12a2fec1a70bcd 0x149c6d3460f9632 0x169450586e08c27 0x114c505462f86aa) (w 0x18bc40e86410d26 0x155440c8da708ca 0x1c743f7853f0ab2 0x297440e4453999a)) (q (w 0x31e440b84530d4e 0x19143548cd1100a 0xf0c4f6881c88a7 0x369c2ae88190d4e) (w 0x1c74493865f08a6 0x12a229c7ef199a 0xf0c4f6462f8456 0x258432f88190c7b))) (q (q (w 0x19063f7835f0dc2 0x141c24f832d08b1 0x20642ba84b309e2 0x90c1e183d5060a) (w 0x197c29f85d913da 0x205c1c98cb70dc6 0x17cc2d285f10b7a 0x31c1dc820a87ab)) (q (w 0x1e4183826704d6 0x15746d384691926 0xbfc18288190262 0x17644f682430786) (w 0x1b8c32f86750cda 0x1fbc2f985a5196e 0x188c315804b0c82 0xd7c32087ef07aa)))) (q (q (q (w 0x205c1108cf08417 0x99e35480750566 0x1aa440281db102d 0xf0c40c895d04ce) (w 0x1b8429f865f13da 0xc7c02586470dc6 0x19043f784531016 0x76e1af820b1046)) (q (w 0x2062105c5170c25 0x205c10581dd15aa 0x13c429588050a46 0x99e232869283bb) (w 0x24c39c84551021 0x1aa440b847704ce 0x155440c8da70c8a 0xbfe368853f0ab2))) (q (q (w 0xbfc36f86830d91 0x2920eec6d103ba 0xb1c2ad82ff92ea 0x19b43108bcf0dc2) (w 0x1b440ee83b98c6a 0xf5636886c883bb 0x369c2aa865d10e5 0x191432386350096)) (q (w 0x1a9c40e83d50c46 0x16045e743d58da2 0x7741ea820b145e 0x31e452b41dd8da2) (w 0x201427886a7103a 0x204429188170a56 0x295c40e43d588d6 0x1a5c39c86071022))))))) (w 0x18d440b84f10da2 0x148c63c83d50416 0x105c52b100a 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17249050865),(1,69825498636343),(3,4686022487205159837716),(4,2211045117289995720518656432685062),(7,128657491853445),(8,454910295299956761),(9,140750441873471),(11,128657491853459),(12,128657491853475),(13,131952268165252),(15,140754603065537),(17,97926090784102505085403161),(18,32644723754743981976821766),(21,8560190070743161405581),(24,70125815077935553447248005),(27,125358554259597),(29,108312969625746),(31,1085468677548081254),(32,5704785945),(35,57181517660167),(36,13423403111),(37,1409068),(38,1144045712696524903),(39,14362927207),(43,486445941139210285),(44,1188989885118226436),(45,7674566194725924208773),(48,14295761052),(51,55314001523069623900758089),(54,900803498022609028),(55,131957301878848),(56,11745394851),(59,9445732883617782431840),(62,1139505274261504064),(68,70125630574459423805980768),(69,454916894383251476),(70,20771378191898562021905826197119483908),(71,77380661380299580239257696),(72,1823983139865886726),(73,140203907735654),(76,140750441873565),(77,131955690381415),(78,130857454583910),(80,594282553597866560340203118724),(81,828762947891437715),(82,11678236816),(84,77380144857966264442232928),(85,9445633791772468674584),(86,702631366697082908),(87,144296506416699914220968294119367717732356),(89,53332622934033),(90,3837251568588969656337),(91,436899745752399889),(92,29319144566479895058849804),(101,378410941640634034892319829001836704235543),(102,55617339782617703566205001),(103,144294679113623491957709683845070506213380),(105,860235361274970137),(106,7969961822626277163157),(107,986404877163462721),(109,12282175574),(117,127556637737062),(119,269901457335741924980748951558),(127,76168304069934186304077908),(129,684629066775560221),(131,1139531112986681484),(138,391858252256043027),(139,130306959990909),(140,128105990373440),(141,10256777031044749778962),(142,10256777044239291965458),(143,716157013416116371),(144,2211032737889233837254991509766148),(145,968384431072108646),(146,824254399589310608),(147,9335038884733720404101),(148,127554489802854),(149,8892235968220457369758),(150,121504424173632),(152,968374536876777616),(153,819742003801809042),(154,130857454321766),(156,486444290798067737),(157,139652943274081),(163,95668317429856),(164,1071984267951915110),(165,12953510041),(166,1153061707239055504),(167,2576106207840035049013672077885446),(168,779210704854622272),(169,8080646800015084748953),(170,684616968858951735),(171,1044930232245616742),(172,55616491349508645068455991),(173,819750800901554279),(176,1085478024403689568),(178,100067035111527),(180,1026937271796375576),(186,14698250387),(187,16980123831),(190,572018182752714802),(195,139650929770621),(196,71636677006359489223499917),(197,549493036313665555),(199,9335137999113988767828),(208,240186362662729248202232635398),(209,3579082717203190399007),(210,106113610752055),(211,132506789159014),(212,572010482681241625),(213,534852968530387177594783252633),(214,118780356360889134873853958),(215,311992325771710000214114377734),(217,77380587570742607315804180),(219,9445602260533132845202),(222,100065961246871),(224,1324092928687398946),(225,9445881516149851037840),(229,247715023881969684),(230,15638012006),(231,468430992672546863),(233,2150163224646783453100124716187652),(234,14647169694374115295238),(236,436899197338927172),(237,633902378027270019187714105368),(238,9408979020798948540440),(241,14462684238689358585862),(242,9408924955065981911136),(243,1947269792179342745701316231856134),(246,88521357631584),(248,95668317397088),(249,53332421509152),(252,88521223381088),(254,88521223315552),(255,106113677893728),(257,88520954880096),(258,106113677860960),(259,106113677795424),(260,5940563246247708852321),(261,9335137990313465610264),(262,563003284903239712),(263,69826371133531),(264,53332421533776),(268,127555698188424),(271,3837359656632313913361),(274,132506923229286),(280,14499631789826468495405),(283,106114550341728),(285,1031434828539863193),(287,9445818463007631024230),(293,1324087980348203042),(294,1324114368627269666),(295,139104127639596),(297,986380137414033510),(299,11745419366),(300,12282290278),(301,16175145062),(302,250093812170479058623748284422),(304,1044936280230797445),(306,139096744271896),(307,9445818464107209793632),(310,120409476751519),(314,905324141422518374),(317,8892159406471599300628),(319,140750441676944),(320,626470506219282827942466207840),(324,1085496714423730339),(327,999917329072046176),(328,120409275252868),(334,42540427911505163176730027970444525665),(335,990879889489084549),(336,12953509990),(337,3726467505962992566307),(338,486444290798067748),(339,144295842370688724872495736458395047297030),(344,14499555219832951709702),(347,1085493418573504685),(348,1026937271796539457),(349,139103992914084),(350,144296839291685566582711240661426665291782),(354,128654404575399),(357,132507192090726),(361,9408979020804585734240),(362,168796006615221842187011064880922290601988),(365,1153060609002799309),(367,77380144785889424118587488),(368,3800452665382795665433),(370,1825629815405912092242252031639556),(374,1967626492089252924174547663650822),(376,1153060606586363948),(380,1328587180855132166),(381,554003234286264358),(382,1328620170230988866),(383,77380144857966260549566560),(388,106115154313369),(393,140203772993638),(412,9371909865330040381504),(414,1148536116775272544),(415,1153061705292906671),(417,172883715272948066174305816511253284372486),(418,2150158270166174264548588851150878),(424,106115691372688),(434,77077913200375331928072288),(436,16949563708187679802494784191038799876),(446,14631149731),(450,132507191599206),(452,140750441619552),(455,108312768168068),(456,109412279795844),(461,118210990497894),(465,11953868503918762827780),(466,9445818460806594043948),(469,127554354995209),(470,5111761495720761135971826446434437),(472,986405426919800972),(473,8560320691627646886052),(474,9335106463470297022591),(476,9445881522748665978976),(477,954875284611965060),(478,125357748953229),(479,1062975419631042693),(482,179226167279687),(483,125904551051292),(484,179227241136199),(485,131404995551334),(486,14362935495),(487,972895730502123622),(488,1031442525658071142),(491,1085473625820364896),(492,307041169597750338975691014172),(493,139103522553940),(494,1139540461855711328),(496,77380144785897673207316576),(497,14228324419),(500,130857253134438),(502,65965413987461547400737329299561955332),(503,55531041865733),(504,138551350525981),(506,633902377252655413823825887328),(508,579426064126848921316006887557),(511,8449509606851800621158),(512,123315045836205289259089986),(513,77380144776890473952575584),(514,77380144776890474221011040),(515,2656538328690782707716),(516,60755643707594021924831328),(517,1824016129241743426),(518,46734747377693),(519,112710814679172),(522,572010484829167638),(523,869299194036461721),(524,120407396073604),(525,17114194090),(527,633902372972501825333353947209),(531,36541956653702107743387484298068608840466979405828),(532,77380144776888824685133920),(533,8892375604548789895212),(535,970583378695953354829416611846),(536,118210990202982),(538,8892402629997260972128),(539,1085482422114967648),(540,16913399837),(541,76170444067893170131902528),(544,12953444506),(546,139104395731097),(547,163424709612943488351884935172),(548,1783450743219552262),(549,1783483732595408962),(550,139104194748589),(551,1053948427220852890),(552,499958389288804420),(554,463922444504809545),(556,7858997604460198592536),(557,5192893612737263701714228334493792),(559,105015038714000),(560,633898146086073738915277381728),(562,132505178579040),(563,1148524020603494496),(565,132505178546272),(566,114912455172192),(568,132505178087520),(569,941364485729419361),(570,4612122914322634711060),(577,14647120165776485146642),(580,8892186423675881570406),(581,3837377677628765667349),(587,139096744435777),(588,127556637876326),(593,1765436344710070278),(594,4501446958981254103063),(595,1148513023272624275),(596,19345137646807024857645062),(597,1966145),(598,1139542662825353312),(599,359033743667864827568477904900),(602,77380587593334282597826662),(604,1148550411030372542),(607,69825498669118),(609,119311441764448),(612,119311441666144),(613,119311441272928),(615,119311307448416),(616,119311307055200),(617,140754602934416),(618,119310501748832),(619,8634071641868808749084),(620,977398781111894113),(622,76170481051454408871673953),(623,977397680794959969),(626,70124486759218418149294183),(627,5192893617573409638964727592575073),(633,15369281580),(635,572010485097168925),(636,963886878691082305),(644,1026904284635766849),(647,262472305979671137239836409884),(648,1062975419295572070),(649,168796836835029769231121492334217391169542),(650,121510733455456),(651,139103053766752),(652,121510732996704),(653,5192893612131804564115552484696160),(656,121510330736736),(657,139103053717600),(658,121510330343520),(659,139103053652064),(660,121509793472608),(661,139103053258848),(666,9298154428528259072097),(667,8154442781860312612961),(668,1135028616360591457),(669,128657491853511),(670,72542928329424128685875220),(672,1071961176664260710),(675,16174669926),(676,77380144776882227078439008),(679,8634071608333704101916),(680,12913288357382577635358),(681,122610245099616),(682,140202699612256),(683,122610244640864),(684,140202699579488),(685,140202699120736),(687,1157564205407854647),(688,77380661380308919443529760),(690,1004422578033639521),(691,1144036915529629793),(692,477897146998695774997808062528),(693,1157564759124344929),(694,454914145604149284),(697,106114483232925),(703,122610379333728),(704,122610379268192),(705,122610378874976),(706,122610110439520),(707,122609573568608),(708,141302210764896),(709,121510599204960),(710,17282012708762353449240757578055598084),(711,12953272464),(712,121510061940832),(713,1157563655652343904),(714,119311038685280),(715,141301808111712),(716,9445732885817342951520),(717,8191345279406278180960),(718,9445732885817342558304),(719,9445732885816805687392),(720,1157564759191060577),(721,9445723876418527690848),(727,52594656447348684939755667),(730,50583374045209),(732,125908444250198),(739,128654404542618),(740,1153060609002799148),(742,1153061708447072359),(743,887299843549888613),(744,139098422280216),(745,247607956756579826726766428164),(746,7822149154515123339292),(750,72845344652630676185587836),(751,132507057823788),(752,1148557009375182950),(753,1085496718383169638),(754,1085496717242605670),(755,1071984269093052518),(756,1071974922304405606),(757,1044943972046716983),(763,77380661434344975260450912),(764,1085493417700860006),(765,1148550409621086310),(766,1085498366510047334),(767,1031415585207107686),(768,11611168870),(769,999917328266346598),(775,9445818464105128927276),(776,9445881516150320857160),(778,77379443800615123703898208),(779,968391031161798752),(780,9335119974268372779052),(782,7969822190145161576593),(791,11543552037),(796,139104127500388),(798,495452590638293065),(805,139104127500461),(806,1783493626454966300),(809,12819161143),(810,1085478021853487244),(811,9445872508951938793574),(819,1648378493627318318),(820,1648386740300103726),(821,132506923147366),(823,9445818463007631081647),(824,8892326056156527042662),(825,1031425480878866534),(827,139103120875677),(829,1031424930250555494),(830,77380661380291879899013156),(831,7859177755599434850368),(832,968384433957838950),(835,1805968741356404742),(837,141304358510688),(838,8892199942722040479840),(854,90716622331972),(867,1153061708514558054),(870,3579051173862111911956),(871,119989208389033215431745559),(872,141304224686176),(885,141303418986592),(887,141304358903904),(889,1157564759123951713),(890,1139532208202743836),(892,132506520682669),(895,14499438098204019703812),(896,1148550411030372527),(897,140750441865376),(898,106114483200144),(901,972883632652976273),(903,14647012050793696116740),(904,824250548412547173),(905,14794586003383372529668),(906,1806001730732261442),(907,1841997538375368710),(908,15089733908562725355524),(912,3350793),(913,1769972933713297474),(914,262470491963644309505084358662),(915,14757800630218742456338),(916,14462819345579271913478),(917,15052948535398095282194),(918,9445872506193091788820),(920,3252503),(921,1153054011731837030),(922,3350807),(924,1153054011597332576),(927,69827175915551),(929,101167351996575),(930,130857252995174),(931,29319845709387882234544132),(933,38387933104198906747781140),(934,3252519),(936,77077913330996215406927968),(938,68726658211932),(939,1153054011127627949),(940,3350833),(944,11695532999000167858180),(945,1085497266058829920),(948,1085478024068251801),(950,89070240825351),(951,130300651741276),(952,1085493415888650373),(953,1463728159052103746),(954,3285317),(956,574473094970082798742380060808),(957,132504440201318),(960,9445818460808205172941),(961,38083524784854321131028486),(962,17181450393),(963,7674588716572351758469),(964,970583378695953333385852747782),(966,116561655931021),(968,15053020599040051159106),(970,472936922368302842318548049924),(971,544517586435401577992574348369483201396754),(972,990887036314665108),(975,60453080130238292149010564),(978,1416266120433361612475860033962048335791652870),(979,900808995714924616),(981,140203907358892),(986,132504104656992),(989,1026909785281298532),(990,729668911339962396),(991,12953510038),(993,125907370434662),(997,104465954168934),(999,104465886789734),(1001,1085496718383431782),(1002,954852191243370580),(1003,1085468125779001446),(1006,30529029805961730265759748),(1007,106115624050841),(1008,314473947251642101741538902022),(1009,12064467880474358890500),(1011,864780198695960640),(1012,1807988108997664309254),(1013,140203907399782),(1014,1139543212648046694),(1015,1153061708514123878),(1018,1044930232447017093),(1021,7969961822626277163154),(1023,1085478024404041873),(1025,729663412841750553),(1031,729666712316706840),(1033,255035597656455968619560566788),(1037,1085497268340342886),(1039,968391031363125350),(1047,819744202422255670),(1049,262470491963644302907209203716),(1050,1053962173263609884),(1053,869289846576750677),(1055,53328260309014),(1062,1134996176338190460),(1064,3726679198787327787014),(1065,1085498365368909926),(1068,1085473625820561504),(1070,572024229395660831),(1079,9445818460806795616358),(1081,1153061708514443366),(1083,100059853537308),(1088,1319071),(1091,1053963823134769180),(1094,9335119974267702583350),(1096,819744746003333148),(1101,16980508772),(1102,9298212976966775767068),(1103,12953510054),(1104,8043699256026075586624),(1106,3984965150914137309189),(1107,72846340857886445178503264),(1109,5192893615759578259755803716927584),(1110,1053962173800874068),(1112,8043735291420164317268),(1113,262470492258837264976979705860),(1114,120407396147332),(1116,4161200150),(1118,1085473625283469366),(1120,1416263395516071695166875080784786096824303620),(1121,1153027620230799456),(1122,8892375604549394178212),(1125,1148550409083928720),(1131,8892299034559366611040),(1132,1135036307035963436),(1133,5192893614550467954682190646526048),(1134,68726725288027),(1135,1085478024068391014),(1136,130307496837164),(1137,1153061708313059424),(1138,77380144781395174098600137),(1139,563005484463366169),(1140,106115221610519),(1142,3984965149814424313933),(1144,9335106465118758625376),(1145,120960977182868),(1146,1044950024864448657),(1150,12953575568),(1156,8560154041396252311688),(1160,9445732885817342435424),(1161,10805788816),(1162,999917329072070758),(1163,1085478023464255641),(1165,1783486482448433198),(1169,140200686117008),(1170,55528692850693),(1175,17114325136),(1176,140754468610253),(1179,1044936279761035409),(1181,129203489095812),(1182,70125667436400930001584260),(1183,1153061708513919120),(1184,106114550341789),(1188,936836693155217541),(1189,1153027619828211857),(1190,1044945625609961617),(1191,9408924960013986291808),(1192,3691282452),(1194,77380144848955213675266193),(1195,1153061705292906653),(1197,486445941139071012),(1199,12751986845),(1202,65289927187899670227787924),(1203,828753601908318341),(1204,999920078253711519),(1205,106114550341785),(1206,122604070322286),(1207,572010485164728352),(1209,8892398116500686610516),(1210,9445818464107209302112),(1211,77380144785897674012991584),(1212,129753983197317),(1213,8892235968219853389982),(1214,56631627382820),(1215,83571407069208),(1216,140750441873561),(1217,436895897662758932),(1218,95668317429913),(1219,105014568083506),(1222,47834460618772),(1223,1053962173867958469),(1226,869289846644121754),(1227,463922444504834121),(1229,106115154436246),(1230,77380144785897670455730272),(1232,1153054011731837129),(1233,4161200166),(1235,9445881516149381341359),(1237,8560262142083443769353),(1238,101167352012950),(1239,8412580045369423429668),(1240,140750441873567),(1241,140754603090064),(1242,1153027619828457616),(1243,12751970451),(1245,9445872508951737270445),(1247,1261631),(1248,1085493416627118216),(1250,138548666179608),(1251,9335106465120100548692),(1252,106115221610646),(1255,12953403536),(1256,101167352111254),(1257,140200082071702),(1258,490945691066671136),(1259,572024229395619902),(1260,76170148613708575527903252),(1261,101167351980182),(1262,563017030879158357),(1264,7969961783589587107895),(1265,563003285440069652),(1266,716158662683558028),(1269,1148557009375428781),(1270,60480052568134),(1271,12752101539),(1272,12282355885),(1273,1787965339372404740),(1274,495452590436966473),(1275,106115624263840),(1276,1044936280364875878),(1277,1044940129259872392),(1278,1153061708514549950),(1281,572024230066839646),(1282,8892303531561588949088),(1284,968380035106267280),(1287,468414498119122961),(1288,51682885672982),(1291,71636086715060426458071173),(1292,132501755527270),(1293,1144053409747542142),(1294,486445941273698340),(1297,1153054011597390025),(1300,4612172464368527310884),(1301,77380144776882224662519904),(1305,50583239426073),(1306,12953510042),(1311,554002134774620196),(1314,752158319288533062),(1318,46732599918617),(1321,1044961019980619909),(1322,139101106503744),(1323,454914145604149268),(1324,454911396825079828),(1325,3837377677627759034388),(1326,3726679198787327729684),(1327,454916894383218717),(1329,3579096243393221804052),(1331,106114617524378),(1332,50583374045252),(1335,141304224292990),(1336,50583374045204),(1339,1139523417277759645),(1341,8855428042417100791956),(1344,463926292795432998),(1345,391847256133091353),(1346,3579091739247999885385),(1347,50583239426068),(1351,563003285440184340),(1355,52230963519519),(1356,46731391868936),(1359,3691298838),(1360,139654889734270),(1363,247711724743057416),(1366,860274950338150547),(1367,8117549272269262586003),(1368,8117346601489669456017),(1369,69827377741886),(1372,1085478023464272017),(1375,1085486270942593169),(1376,11611168908),(1380,1153054011731714253),(1381,47834460635158),(1383,129753983131781),(1387,59380540940324),(1388,131957100593356),(1395,995415928669397190),(1397,1053962173263970376),(1398,633898146455031147736273125577),(1405,1392703),(1408,12751904915),(1410,140750441676863),(1411,936859234150260876),(1412,69827377856604),(1415,869278850789572753),(1416,140754602696864),(1417,9445737374569804587130),(1422,14832853182),(1425,106115624075417),(1430,9445881516151260446895),(1431,959372284820365376),(1432,121509793603754),(1435,1044936278888554535),(1436,118208037331091),(1437,534845713462633787396524007474),(1438,16107405437),(1439,15772139693),(1440,2576128491667288936085706539925510),(1448,37480722275692617059024940),(1449,1053962173263904832),(1451,1139541013557887076),(1452,139104127500332),(1453,382836206641291283),(1456,3837377677628094578708),(1457,1085497817693896828),(1461,1085497816955330684),(1463,1053962173263822902),(1469,1677885447),(1470,105563586273308),(1471,53332421550100),(1473,954852741401976978),(1474,138546988474418),(1477,101167352037520),(1480,141304223744064),(1481,515045020801515408867722403973),(1482,105784551419031454325391380),(1483,16913006748),(1484,141304224292960),(1486,46734747738132),(1493,8855500100011272937618),(1496,139104126533676),(1498,1139541012483932224),(1500,1135035763589218428),(1501,77077138554231571273400472),(1502,5704810515),(1504,12214222855),(1505,6174711875),(1508,574473094970082794893888233608),(1509,386269332112014665571836854288),(1510,125357748199527),(1513,995412627248357523),(1518,131400163344478),(1521,3984965149814021595204),(1522,572024230268117079),(1524,9335137999113988522038),(1525,981896880563921043),(1530,38387305919409498479984711),(1532,72846488485888830138253452),(1533,12953444525),(1535,2109625640120602663034315274764292),(1537,2515182218282429383216080781099012),(1539,572010485164728400),(1545,131403183644839),(1547,51133398310982),(1550,1067461420562292834),(1556,4612172464368527310916),(1558,999917329072046233),(1559,11207688247),(1561,391851654649405465),(1565,1153054011731607753),(1570,999917329072070854),(1574,9445818464106941325457),(1575,68916889258320926084333709),(1581,207996898847158477818741964804),(1582,140754468831325),(1586,64382716314359581811826824),(1589,572010485164761120),(1590,3984965149813551693844),(1591,563009333223923732),(1594,9335137999664684073153),(1595,16913006621),(1596,116558433329173),(1597,1026937276964839561),(1612,1067478470241067140),(1615,1044945627421900953),(1616,1053954475742699653),(1619,12953510045),(1622,1044936280230731909),(1623,8117526754271327133829),(1628,69827377872990),(1630,55617339782617703767531593),(1633,1153054011597332625),(1634,3837359656632179630088),(1635,7231902881003271716997),(1636,10256772556582583205911),(1637,4686026994657910317094),(1639,1044936279626752133),(1641,12349530287),(1647,106115221610662),(1651,16913006764),(1652,1144042962843959422),(1653,468429893161000965),(1654,3579060193705750372372),(1656,463926292661215268),(1658,1144036915731415198),(1660,46732935462937),(1663,1139543211641413805),(1666,127555697967141),(1672,15906726078),(1674,96218878607500),(1676,436896996301971481),(1679,69827176415279),(1680,436889297707253777),(1681,1153060609002922204),(1682,1004359347591520278),(1685,106115086336028),(1686,9372031488361993412782),(1687,486444290798067732),(1688,50583239335955),(1690,486445941138948116),(1691,66498447125092136012382340),(1692,995412078767349824),(1693,47832917008409),(1694,572025878663061566),(1695,11611168925),(1696,6383339138412951937122),(1698,138551351492662),(1700,1026937273474383893),(1703,7084410011900531949695),(1704,463926293131075657),(1708,30239120105491),(1718,77380587593335931865243849),(1726,1053962173935091798),(1730,140200014823574),(1731,3837341646082565283910),(1734,9335106465118087782454),(1735,138552692867137),(1736,138552693751892),(1744,1053967671761666148),(1747,1053962173263577112),(1758,53332153114653),(1765,9297888682611179692156),(1770,729669461565677652),(1774,572010484829167686),(1782,6308945927),(1783,7379400247656378327068),(1799,139098690715676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475727 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204422785c71299 0x71c15284ed014a 0x151c453837f0b3e 0x348c6d3862304b6) (w 0x12c353881d0456 0x20944bf880b19fe 0x1914354881703ba 0x2b5c368820b0d92)) (q (w 0x1a9c40e822b0c46 0x25fc4058cff0096 0x82c36481dd104a 0xa9440843d58da2) (w 0x1aa440b83d508d6 0x1a9c311881d0456 0x82c67f804b0d92 0x774412897f1016))) (q (q (w 0x69c453420b8da2 0x154c2ce43d588d6 0x82e1058820889f 0x182c33e82211299) (w 0x36140e2893f08a7 0x169440885d90486 0x1b8c3f781db0bde 0x20941af86e10cbe)) (q (w 0x209437485d112fe 0x202a0edc82112fe 0x8220edc1db02ee 0x202a259c097013e) (w 0x44c41c45c792fe 0x140c5e545d1900a 0x2c4a2f8c84311ba 0x2542c746138dd6)))) (q (q (q (w 0x1ae40c38aa08c57 0x190606d8864830f 0x2a5a154c2a90095 0xb044d141b18362) (w 0xa0c0254643857e 0x27c0f789648507 0xd3c1bd41ef861a 0x12c2b983788ca3)) (q (w 0x197625588928ae7 0xcb433cc83b0095 0x1a7603288fc8cfb 0x7dc3ef833502b2) (w 0x12ac449814b10f2 0x12ac20b889282b3 0x90c34e826e882f 0x105c34ec3351346))) (q (q (w 0xb6406e82e90442 0x12ac449814b10f2 0xc3432e415982b2 0x34fc5d5415982b2) (w 0x1a7e196804a882f 0x2f4c05046a392f2 0x2861b5806f082e 0x1aa449486a30d3e)) (q (w 0x1be32e836b00de 0x18e234fc74b0f49 0x19dc2238b59045a 0x1b6436b853f057e) (w 0xa406746a38426 0x1a6c35a8493173a 0x13c40d640cf81da 0xafc36487890d63))))) (q (q (q (q (w 0x2dfc06786d70d46 0x29c08782130d3e 0x23f445c82f31256 0x22dc3fc8335069e) (w 0x3b416c82e902f2 0x18bc48e410f9252 0xdfc0fd86a70e0a 0x21e416c82e9021e)) (q (w 0x1bc47f80ed060e 0x24a432e81591042 0x6c0198106821f 0x34fc20b8a7b0c96) (w 0x12c115889a8037 0xb64174801b0067 0x23fc076830710f2 0xddc0ac882100de))) (q (q (w 0x41e32e8373136e 0x41c36284170065 0xb641748373136e 0x23fc076830710f2) (w 0x19740ac882100de 0x2a3a083c929021e 0x12c0ff85690d36 0xdac083832d0cfa)) (q (w 0x208403788ff01da 0x2502037c65d02b2 0x1bc4498b91067e 0x15ca083c4ab0d96) (w 0x43e255889300de 0x43a19fc0ed08e9 0x224c4a08357065a 0x41e08389290956)))) (q (q (q (w 0x24a41a7832d0ae5 0x43e32e806f0d52 0x1b2c537867d1251 0x105e12188f486e7) (w 0x104449837312ad 0x2084083810f11fe 0x19f2083c06f02b2 0x1bc04c856b03fe)) (q (w 0x282087c1070d72 0x1494196804b195e 0x15ac0ff810f11fe 0x1bc04c81070d72) (w 0x2654064801a80df 0x1d740b7851f03aa 0xaec199891d15b2 0x1fe414a86a714ee))) (q (q (w 0x24a41b58179116e 0x24a4019822100de 0x23fc07682e900de 0x5dc43c82d90d52) (w 0x1bc49481591042 0x2a0c485401b8cba 0x1be00181a08067 0x26619a84af11f9)) (q (w 0x12c5fd823706fe 0xb641f7832b1732 0x224c0bb887900de 0x1a9c47f891d0572) (w 0x210445b87f90d52 0xd3c2e640a18036 0x23fc02088931722 0x286050892b0d52)))))) (q (q (q (q (q (w 0x24a4083c01b1679 0x327a050c0a1021f 0x3c42808a870442 0x17cc04d88d111fe) (w 0x2e6400d88410bda 0x24a405088210f0a 0x26e2558893020e 0x2474121822717fd)) (q (w 0xf4c035823b04de 0x2084449830d0ff2 0x884255804b0142 0x234452f889a82b3) (w 0x260c248802902b2 0x2104078850112a2 0x2e640bb88790036 0x208444987850136))) (q (q (w 0x12ac08389290142 0x210435488ff0656 0x26e08389290036 0x1a9c340853d1239) (w 0x3c448589830726 0x1e1447f8b990abe 0x26c00d88410d52 0x12ac449814b10f2)) (q (w 0x28600d88410872 0x31c01b80890065 0x26c0e6806908da 0x4f2019c0a11042) (w 0x3a40898477081a 0x1aa447f801b1082 0x12ac44982a110f2 0xde05088210136)))) (q (q (q (w 0x23f41cc803311a1 0x1a9c1bf891d066a 0x2e6416c817f092a 0x23fc00d884101d2) (w 0x224c15088790d52 0x284410809b0956 0x180c46840338392 0x188c5ac81390aa6)) (q (w 0xaec48e84ad0d92 0x884084804b0d4e 0xcc4a8813d0656 0x1aa447f884101d2) (w 0x208404d82a110f2 0x2e6401b890b0142 0xce00d84ab1126 0x1aa447f85010e8d))) (q (q (w 0x39c4a881430042 0xa8443c803303ae 0x6c42084ab1126 0x43c05088210136) (w 0xce0708aa68037 0x12a01bc4df0975 0x8e402540898466 0x286323804a8137)) (q (w 0x12a070c6490095 0xacc02541078c6e 0x566155804a821f 0x12a0bfc2950481) (w 0x1e402541a18c9e 0x1fe03f804a80f3 0x12a119c2af0095 0xa541494239855a))))) (q (q (q (q (w 0x20e14a80828483 0x12a143c2870095 0xa5432d407b80f6 0xaae31d804a8527) (w 0x12a156c2950cb1 0xa54042428b8516 0xa16142804a810b 0x12a039c0730095)) (q (w 0x26ec025407580ea 0xace4e0804a855f 0x12a1b9c9f10095 0x2cfc025440d9562) (w 0x12b6560804a88eb 0x12a0a8c1510095 0x33fc02544af9662 0x157e450804a8a7b))) (q (q (w 0x12a2b9c8b10095 0xa5416245cd942e 0x180e656804a858b 0x5d2144c2890095) (w 0x2e4c0254175852a 0x18de4f7804a8c5f 0x12a31dcd410095 0xc4025464796d6)) (q (w 0x1926567804a8063 0x12a325cd3f0095 0xa5467343b38766 0x19665f5804a8c9f) (w 0x12a2d7c5af0095 0x49c025465b8ee2 0xaee15d804a824f 0x12a340c2951825)))) (q (q (q (w 0x1e64025469f92f2 0xade15b804a8d47 0x12a361c9eb0095 0x2f4c02546c58df2) (w 0x1bb668a804a8db7 0x12a37cccc70095 0x177402543ad875a 0x1bee3ab804a8bbb)) (q (w 0x12a37ec2951a6d 0x17e4025470597f6 0x1c1e657804a8bf3 0x12a335c66b0095) (w 0x55c02546018c02 0x1c263fa804a82af 0x622288c5110095 0xdf40254189852a))) (q (q (w 0x1c3614a87aa86fb 0x12a38dcaaf0095 0x25cc02544a7894e 0x1cde446804a8e3b) (w 0x12a03ec29500f9 0x1134025426184c2 0x11362b4804a852b 0x1c6a025c23b0095)) (q (w 0x1424447423b91e6 0x107e2d2841e8a13 0x5622b4c803101d 0x3c2b4471b8d06) (w 0x37744454569802e 0x1ca239ec3c10736 0x142447d474183be 0x21c402088088a13))))))) (q (q (q (q (q (q (w 0x38c248474790ca 0x642b440e388f6 0x1f340a587d08ad3 0x139413b47498f82) (w 0x204402088c689cb 0x1d4e3bc80c68e9f 0x1d5e41180411201 0x14d2241c4830895)) (q (w 0xb6443b475b88d2 0x1242a3475f86d6 0x154c2ce8237096e 0x1d9637584c30a2a) (w 0x5623b5c61f02b1 0x11943c047718506 0x243c08480368ef3 0x23f469d88b91986))) (q (q (w 0x4dc58e84e9066a 0x1aa40bb887d0a7a 0x225c000832b0142 0x24b450d88450642) (w 0x34b434b4037830e 0x1df620989311592 0x1aa43be80370a6d 0xcac050853d0e0a)) (q (w 0x286c4228321112e 0xde0c3892d0002 0xe6433586ad0575 0x1ce428b88d519d2) (w 0x1c14481877d006e 0x28429e89210d52 0xc8419588970d4e 0x24b40008a1b108a)))) (q (q (q (w 0xcac29e4037830e 0x10d616584348d5b 0x168c2cf855309b5 0x1e06183827a8eff) (w 0x25aa3c4cd1f0951 0x2c8c3c5c32d0e0a 0x20dc26384ba8f1f 0x2acc33c88390a7e)) (q (w 0xbd40c38109015a 0x21dc3af8335069e 0xdac196878b0612 0x12ea184c78f065e) (w 0x1e2e18b81bd09da 0xc542e6805d0149 0x22d424e849b0e0a 0x1e2c18b863702e6))) (q (q (w 0x20dc17581551072 0x41c07088350cf2 0x1bc40c383090dd6 0x176197832d06fe) (w 0xde402e830710ed 0x180a02ec32f06d6 0xc1c0aac37b0d12 0x9b41b988b5014a)) (q (w 0x38441a8637146a 0x9b61968107065e 0x4f411381cf088d 0x23456b85a51026) (w 0x174224dc5ed04b6 0x56c1e58a9f0982 0x126c34a87090486 0x29c062815506ee))))) (q (q (q (q (w 0x6d40de84ed0412 0x138431187c5105a 0x24941b588770c6e 0x177c41e826d0ebe) (w 0xc24402805d0392 0x41c19780e1106a 0x1abc4b6449d865a 0xf2c2e881870982)) (q (w 0x1a5454f85610cbe 0x4cc1bb824302b6 0x25406281550e12 0xdac13688770c6e) (w 0xc2402e81c90016 0x61a04ac32d065e 0x13bc25c84f11612 0xcbc07088350c46))) (q (q (w 0x2520aac32d020e 0x6ec10480a70936 0x1f14416849d02aa 0xdac43b84e10c46) (w 0x20f4136875f124a 0x201402e81c90bbe 0xcbc07088350612 0xc24259832d020e)) (q (w 0x1c1411b409580ba 0xa4402e832d012a 0x41c07088350c6e 0x4f202ec32d065e) (w 0x2b5c08481c905ce 0xc1c150830106f2 0x2451988c0812b 0x27cc42e8723085e)))) (q (q (q (w 0x91c33341558896 0x1bfc25487b7015e 0xb0421780b30122 0x55425f8543041e) (w 0x73c36b409190ba 0x2f2c1ef83c90cca 0x10bc0ef857100b2 0x4f409f87210eee)) (q (w 0x120406884010e46 0x16dc2dd86a508fe 0xb7406f82e90b62 0x20b4196885d0122) (w 0x189435d86bf0f8a 0x109a057c32f0c52 0x2b408581d50e26 0x1b0446e88770a06))) (q (q (w 0x9e40578227060e 0xdac15b860b107a 0xcb435787c5105a 0x20dc09e82e30442) (w 0x50c0108051067e 0xcbc4208309100a 0x198c161415585ce 0xb5c13e82130682)) (q (w 0x1c6438b8715023a 0x1cac39387350eb2 0x1f742e9411d81a2 0xc1c1804215842a) (w 0x42c3df887684db 0xdac08e86a5042a 0x47608487c5105a 0xc2a287891a79)))))) (q (q (q (q (q (w 0x13d463542158d5e 0x83402a8215023a 0x50c01081551062 0xcb41b5833f027a) (w 0xc2440286af0f8a 0x8617182e7065e 0x4f4199810b0ec1 0x2c440e480ed045e)) (q (w 0x1ae41b5882d0f8a 0x5dc4148785100a 0x18c420587ae82ab 0x1df458e8834841b) (w 0x14f40aa87050132 0x8bc11582bb0142 0x1d7c5268221044e 0x1e140bb88051052))) (q (q (w 0x20b441e88410dee 0xc2442141558d4e 0x210213ec155042b 0x2544110815900ba) (w 0xd2c141899b1052 0x3b40e4813d0212 0x210c33c827d100a 0xcfc11b405d82aa)) (q (w 0x72413e880500ba 0xcb40aa88430cf2 0x2df402ec1551086 0x330c6a8883082ab) (w 0x28436489b309e2 0x1a9c41e831f0002 0x20ac0208265108a 0x1760aa884300ba)))) (q (q (q (w 0x90c0b28afb1345 0x17602e884082ab 0x3740768b0f1009 0x2ec050810e84fb) (w 0x96c41e82730456 0xba411088410d4e 0x22e4121810904fa 0x17419a88fd1346)) (q (w 0x144c09e40bb85b2 0xdfc41e81c90456 0xba442086f70d4e 0x20b43e2880501da) (w 0x20ac05d82d90d72 0x2ec22288408177 0x28436340bb9056 0x2114420827d8002))) (q (q (w 0x12142d5831f0572 0x2ee70780bb00ba 0x2102148c2a11055 0x125c422835f0bc2) (w 0xa4405d882900ba 0x2ee02e80bb1052 0x2162148c309172d 0x1bac34a847111fa)) (q (w 0x1b5c19a868c856f 0xadc357865f070a 0x2ec421805d04b6 0xa0c2a042b79082) (w 0xdc411b82c1870a 0x17415b832d0cfa 0xade05d88431082 0xb0e19f81c902a1))))) (q (q (q (q (w 0x210c1b582b7065a 0x2ec10a42b78176 0x7a10ac2b7100a 0x2114049801f8de2) (w 0x17602e8841042a 0x20ac02082911009 0x17605d884300ba 0x1ac21881231279)) (q (w 0x1aa442140bb839a 0x73602e83c68247 0x18602e8061106d 0x210a10ac3cd0ef5) (w 0x17441b86a9065a 0x143c2128d86856f 0x48c41b42d7982e 0x188c0ac412380ba))) (q (q (w 0xd3c55988448603 0x2c42184c061066a 0x23c024433f8d16 0xc1c1b2408f867a) (w 0xf8219ec06106aa 0x23c41c8def099e 0x8dc32f809313da 0x17441b87010dca)) (q (w 0x18437881cd107a 0x269c47283f4811f 0xd2e37884cf08d6 0x12c41a58def03c9) (w 0x15542ac88390ba2 0x20dc233808f0a7e 0x18419e882900ba 0x1344186861c811f)))) (q (q (q (w 0x1841a7808e83cb 0xcf63058c4c811f 0x1821a5c34f00c1 0x1c3403043558972) (w 0x1e4135810e86cb 0xd9432880e1074a 0xd542ae81c3106a 0x184378834b13fa)) (q (w 0x7e00f80608387 0x1d9c09e80df0e1d 0x67c3c1834703be 0x2a0c4928453014a) (w 0x91c3b488050ba2 0x20b43e282d90492 0x18437886cb06d6 0x27b46f78675011e))) (q (q (w 0x20e42d285d90486 0x24c2f7865f0386 0x23e0e6883d003e 0x184047889f1051) (w 0x197c2d285d90486 0x20f400f80930bde 0x1b3c0be401f839a 0xa4435f88050be2)) (q (w 0x17441684bf0802 0x1d7c35c81cd107a 0x190c22487171172 0x1f1435783350dae) (w 0x211409183090362 0x29c1a48829003e 0x2672047c06111fa 0x23c37584c3040e)))))))) (q (q (q (q (q (q (q (w 0x20a429f80ad1072 0x20dc1a488fd0612 0x2114091806100ba 0x364136408f803e) (w 0xdfa0bec7bd0ebe 0x70e375819f846e 0x18400e817d1249 0x18dc18b81cd107a)) (q (w 0xa4440282b7011e 0x4a200ec1230d72 0x15bc54f8cb90486 0x87c4a88021023a) (w 0x20c412d85f5011a 0x130426283c10092 0x2b40d488390976 0x140c414875f037a))) (q (q (w 0x2bc36088dd012a 0x4ec1488805003a 0x1c1404783170386 0x48c35c86af056e) (w 0x20dc3e2801f108a 0x20f4030836b00ba 0x4240f2401d839a 0x23f41ba88b90ad6)) (q (w 0x210200fc335069e 0x860ff801d803a 0x17626783d50805 0x196a030c0f116fd) (w 0xdc00d408f80f6 0x1940924037904a 0x2560f8816302ba 0x72056c5250039)))) (q (q (q (w 0x225a03ec32b00fa 0x286c00e83210f0a 0x6c0c3892d0002 0x47626680ba815f) (w 0x1f2091c3210039 0x2bc01b407d863e 0x2be08083ac806f 0x127c092c0fd0039)) (q (w 0x4a61c984f10a0e 0x4ee2d18cf500ed 0x1da20b1c1f90039 0x22f44698335185e) (w 0x1ff465388511646 0x1bac000822b065a 0x4327801b03ee 0xcac00e417d8036))) (q (q (w 0x246a0bec17d030f 0x1c3c36a81cd9a3e 0x1a642d481d309c6 0x189c31680f304ba) (w 0x33c402b8a5b0b82 0x1f4443f822b177a 0x17d42d584850572 0x188c36441d38732)) (q (w 0x7961cc85f500ae 0x220a0fcc5a50ef5 0x193c2958a2b03ca 0x16ac24282b91126) (w 0x1ffc05241e5803a 0x4241c989d113b6 0x1dea136c4150b82 0x9b6185826d0bde))))) (q (q (q (q (w 0x1284136804f007d 0x224c320830b00d6 0x16ac24282b910ca 0x2ec0a983f884db) (w 0x1ac30585e50736 0x91c15140bb899a 0x189c14b814f1066 0x25f456b858d073e)) (q (w 0xfbc07280bb0bde 0xbac16c89510672 0x21fc115813704da 0x74c44188930fa2) (w 0x121415c817d03ca 0x4d20a9c5ab006e 0xce42a2825917ba 0x1a6401b80bb1116))) (q (q (w 0x54c44985a5034e 0x5f40f281d31106 0x16ac01b84850572 0x3bc01241358656) (w 0x3be47e8318804b 0x1bb20a9c6db0475 0x26c154417d8136 0x7960bc854e83a7)) (q (w 0x1a4a11dcd391129 0x35f2136c6d10c8a 0x1b7a148c5170a4e 0xb1c17f42a38da2) (w 0x156c31a86210dc2 0x191413342b78da2 0x1b4447182b71afa 0x220a133c2a30aaa)))) (q (q (q (w 0x1b441dc42a38e9e 0x145c2938b52856f 0x51c192801c85ff 0x191405085690bee) (w 0x24bc04b86d1056e 0x1aa44e386c88613 0xc2615b86d10612 0x134410189c70b3d)) (q (w 0x24bc15b86d10612 0x107c3538da08613 0x149c14883398be6 0x80c308859f0bee) (w 0x10410584d50996 0x1b4443982b70612 0x14c4094309925e 0x13242ec888305de))) (q (q (w 0x44c133888b0cbe 0xd7c3a3813d0286 0x29c19a848501d2 0x223c2f785a510fe) (w 0x77436888730d4e 0x80c0a38a55003a 0xc2417f859f0392 0x1b4415b892f012e)) (q (w 0x116a029c6d10dc6 0x162c2ca81dd8d52 0x15a45dd80530da2 0x1242c58465056e) (w 0x1b44439805308d6 0x27d45dd888a8407 0x223c5a988830b4a 0x12423282b70406)))))) (q (q (q (q (q (w 0x162c353887308d6 0x772101c6d100a6 0x1654101865f11c6 0x77636880530b16) (w 0x13bc6be863d1b41 0x197c33a80a5037e 0x132c30886e30dbe 0x162c353814d03ba)) (q (w 0x14c232847108d6 0x14e15b86d110e6 0x1b44029857f0d91 0x28418f8bb4829b) (w 0x14e0298555029a 0x3c00b83910fd5 0x1b4443985550032 0x134a0a6c645056e))) (q (q (w 0x155428b81bf9222 0xadc3688da103bb 0x80e322863f00a6 0x8ac0a6862315ae) (w 0x7720a6c2030142 0x6fa0eec0530da2 0x2baa0dfc0530da2 0x19d414884610672)) (q (w 0x15a402986df096e 0x6400b839116a6 0x77435488ad001e 0x6fc3688873056e) (w 0x99e0a682d28407 0x6ae2358b2d0355 0x6ac575899704cd 0x14fc2ac855b1afa)))) (q (q (q (w 0x22b41c783910406 0x6400780170ad2 0x14c15b86d116a6 0x6ae0ee814d0d52) (w 0x222a0eec9f509f1 0x7743e88889035e 0x142415185a50d96 0x1a5c0278abf0bda)) (q (w 0x197c04981f1014a 0x9b459681bb0ab2 0x1a9c2328405037e 0x53435481ab0a4e) (w 0x232a029c6d100a6 0x248c36886e30ab6 0xcfa0a6c05308e2 0x1b440298b2d046e))) (q (q (w 0xcac26b414d829a 0x28415b85170d72 0x17ec57541ab829a 0x19145ab85f50bde) (w 0x1d444a786e2835f 0x6fe0d580530da2 0x256c0eeca4d00f9 0xa9403e42038456)) (q (w 0x80c105854915d6 0x15545ab81af0456 0x191405081ab037e 0xadc029814d0c46) (w 0x13541f940538da2 0x2874575846b034e 0x284311822b054a 0x5c1c7839116ae))))) (q (q (q (q (w 0x1aa40c78019001e 0x8ac50e414d8c8a 0x6ae5ab80a10c46 0x6400b83910ef5) (w 0x7720d7c645001e 0x2fa40dfc22b05b2 0x53410581ab035e 0x295a0a6c0a116ae)) (q (w 0x148c4e38da101d2 0x1b2435384f109ae 0x1b4439c8aeb0d72 0x1b440a683890416) (w 0x1cb20a6c14d07ba 0x189c2df41ab81da 0x14ac69141af8b4e 0x164433741dd8da2))) (q (q (w 0xcac38d4267846e 0x1a4c34b861f04d6 0xdfc0ee801d086e 0x18d436482670706) (w 0x23320a6c14d0da2 0x17bc31c87390d4e 0x7760a686d10be6 0x3684133c5f515d5)) (q (w 0x1ce434b86a708ca 0x1fb40a685ed0da2 0x44105426b83ba 0x1e9c3bd816117d2) (w 0x5c1c880a10bea 0x2d5c0c78019001e 0x7743f6826b0c8a 0x99c5ab41dd829a)))) (q (q (q (w 0x1fb414086c90c8a 0x774291814d0bda 0x1ce446641dd8da2 0x7742f985ef0c72) (w 0x5360a686d10d4e 0x77644782b911f5 0x4d411581ab0415 0xc8437a86c884cf)) (q (w 0x14ac2e4426b9112 0x13c424a426d8da2 0x9b400e80f10d92 0x14c1cc86d104ce) (w 0x77413582b91106 0xdc36886350d52 0x23c416d426780a6 0x5343688267076a))) (q (q (w 0x288a133c053006e 0x53436883b50c8a 0x99c2358053006e 0x1b4439c8266829b) (w 0x4820a6c14d0c6a 0x1a9c0a64121845a 0x99e12d8696829b 0x7740b481351111)) (q (w 0x7419585c884d7 0x5bc368814d0a2e 0x53428b855309de 0x53428b86c884db) (w 0x9ac01b42818da2 0x1a9c14080a10d52 0x220a135c20b00a6 0xa460ee82b90272))))))) (q (q (q (q (q (q (w 0xa4446385f50405 0x17bc43742a383ba 0x51c10182a58bda 0x9b4151846b0276) (w 0x1b4435381dd04d6 0x5342ab8053006e 0xa8c2358599030e 0x145c35382810c46)) (q (w 0x14c01b86d1029a 0x53428b85c904d6 0x61a09dc6a90da2 0x11ac152845b028e) (w 0x188c101813b09b6 0x4d4105826d0502 0x1a9c35481dd1112 0xdc368814d0a2e))) (q (q (w 0x41437e418780a6 0xd40bf8085002a 0x16140528b07129a 0x9640c3855709da) (w 0x80c2f682a50bde 0x136c140846b0c46 0x4ec20881350416 0x53428b86a703ba)) (q (w 0x222402980370da2 0xa0200ac26d0d52 0x28200ac0150142 0x5600a8281063e) (w 0x7427c85530ced 0x21c419d83211a76 0xd60b482b9026e 0x82c14080110141)))) (q (q (q (w 0xd4432888903ba 0x14c01b814d0d4e 0x4d42e44085802a 0x77401a8889010a) (w 0x145c3538053006e 0x1aa400a86d1029a 0x66414f8082802b 0x543688382806b)) (q (w 0x20e2ab896880a7 0x54102830d00a5 0x11c40b7803480a7 0x1aa429e84110efe) (w 0x145c00a81ff00a6 0x66201ac6d1029a 0x167c27681970312 0x7fc364803508d6))) (q (q (w 0x145c00a86a90a7a 0xd6029814d0da2 0x145c01a86ad0039 0x185200ac015029a) (w 0xa1431040358aa6 0x2163ab889480a7 0x2822082c283033d 0x147400e4135860e)) (q (w 0x53600a88d28277 0x720b4c6af17c9 0x147c00e417f83ca 0x626001887a830f) (w 0x2d8c494419f921a 0x1bac02e41dd8c72 0x7fe237869680bb 0x1de264855300ed))))) (q (q (q (q (w 0x1c14052888104fd 0x80e37b80a103fe 0x72135c6eb11b5 0x1bac1c4426d833a) (w 0xa7e226801c8503 0x197c584862312e9 0xcd42cf86d709e2 0x11c410388c30c26)) (q (w 0xa7a151c6af0dd6 0xa7e1b586af065e 0x26aa152c559006d 0x4242bd814108ae) (w 0x24541cd83cf0a7e 0xda0a0c4c5034e 0x5400d42b78dde 0x24ec04d82ba85a7))) (q (q (w 0x192c06b8659076a 0x1b2c2d0831f05e2 0xb4c480812306d6 0x1fa206bc3231202) (w 0xdbc43882490362 0xd7c2f785a50bb2 0x1b8c439865f066a 0x13c42bc853f0dbe)) (q (w 0x7844d986c9014e 0x6c00a86e90142 0xdc3f283231202 0x6a0f0c8fb01ae) (w 0x96c13042bb84b6 0xdac13e8d9084c3 0x9f600d80d7006e 0x35c01b84a70245)))) (q (q (q (w 0x1a7c60e803c81af 0x375402f809b00f6 0x35c091864b0faa 0x205c13e85ef0b4a) (w 0x106a01ec8fb03c2 0xc7c01e405f8506 0xf43538d8e807b 0x35e0b28238807b)) (q (w 0x2940b7875b00b5 0x261403d89e5032a 0x48e132803680b7 0x786052892f12bd) (w 0x996039809b021d 0x1e422185cf021d 0xcd412389a280f3 0x1b7c33686e31b1a))) (q (q (w 0x6c00086c310e6 0x14fc190801d063e 0xb6e24b803684fb 0xac419a80b70945) (w 0xc7c36184f10dc6 0x2de16c800105d2 0x124418f84f10d85 0x1b0a158c2db05ce)) (q (w 0x154418f87a10d62 0x1b2c1c5847908ee 0x2de05b82b105b6 0x443981b10492) (w 0xac602282db0a7e 0x1b0c36f866d1b19 0xbbe000801d063e 0x2f044d18337016d)))))) (q (q (q (q (q (w 0xbbc0d882d90562 0xb6c13e853f0642 0x1cdc13240b7807a 0x20bc02f812703c2) (w 0x743a38891094e 0x17c20681e0824f 0x2de05b801a8363 0x6c000835f0dc5)) (q (w 0x14fc01e82db016e 0x1ec02d819c816f 0x129c02f884d130a 0x16e3258dcb006e) (w 0x16e459c808f1099 0x192c02d82b90a8a 0xc8400e836b063e 0x6c01e80411046))) (q (q (w 0x16ba05bc323016e 0x26dc1ad835d130a 0x213459c85b90312 0x16c6e582b9011e) (w 0xc8400e836b0c96 0xc8c01e80411046 0x6a02dc31f0036 0x274a047c4f10d86)) (q (w 0xc2c06d8a110212 0xf402082db03b6 0xb6a0c4c05b016e 0x32a0cec03d011e) (w 0x91412384490e62 0x92454283688197 0x6b439781e30236 0xdb44d188b90196)))) (q (q (q (w 0x15e405985750346 0x3cc16c8041033a 0x2032059c03d01ca 0x2cc5e184f10362) (w 0xb644a88bc101ba 0x1041b5831f024e 0xb6c05b8321003a 0x2ce0c4803d00b6)) (q (w 0xf416d808f1785 0x32e0ce805a811f 0x332410981ad0e5d 0xdb424889a31172) (w 0xb645e0804105ce 0x32c093857903a2 0x2dc190836b011e 0x62401e805b05b6))) (q (q (w 0x2a7c3e6408f8166 0x23a021c043008a 0x11d46504045863e 0x3e4426408f8bba) (w 0x5f405240b38202 0x1ec0cd8707036a 0x1d5c0598153109a 0x18bc05740b78c96)) (q (w 0xa2c1888bb9011e 0x54c426807b0762 0x3140e9864b0166 0x1c1c0cd80b70182) (w 0x2cc0a9884d00f6 0x7432583230eae 0x74a047c31f0642 0x54c057c84d00f6))))) (q (q (q (q (w 0xa2c00e864b0166 0x1214190808f113a 0x23e18f83230eae 0x10741458659015d) (w 0xc8c18f864b0826 0x2ee2057c321003a 0x654063816f0866 0x1d4032840d03ea)) (q (w 0x5f2059c64b1b96 0x5ac42680a500f6 0x79205bc64b02da 0x2dc3518887008a) (w 0x23c6e580af0166 0x74191831f0c96 0x24bc091408f8642 0x2be0478137062e))) (q (q (w 0x5ac052805f0245 0x23c09b831f015e 0x12aa02fc321003a 0x2be18f808f0d86) (w 0x23c05780450a55 0x6c2057c321003a 0xc8c057888701fa 0x48c18f8321003a)) (q (w 0x8ca057c08f026e 0x1d4057828b049e 0xc8400e831f00be 0x114105405f811e) (w 0x1aa4057c03d0082 0x24a202fc08f00be 0x155401b408f8c8e 0x2de0a3801c8167)))) (q (q (q (w 0x36c3e184a10799 0x3ce16988948197 0xf207ec03d1111 0x8f41df411b8572) (w 0x49e31a881a8247 0x7720a3c6051189 0x1cc37c41538b56 0x66e12d89f88313)) (q (w 0x7620cec6af0dad 0x135423041a388f2 0x7461c388b28363 0x9aa04ac30b0129) (w 0x10ec5cb41d391ae 0x7762d288a483b3 0x520aac2eb02a9 0x2dec0f341e1853a))) (q (q (w 0x7966f682bc83c7 0xda0f3c6e9006d 0xd7c01b424f8de2 0x24e049803684d7) (w 0xda13ec66d006d 0xd3c01b429d8cea 0xae618980368563 0xda15ec563006d)) (q (w 0xd9c01b42db8aba 0xbc61ab803685df 0xda17fc359006d 0xd8401b430986c6) (w 0xc8634580368627 0xda19bc6e5006d 0x1b8c01b43398dc2 0xcfe36f80368677))))))))) (q (q (q (q (q (q (q (q (w 0x13201bc6e7006d 0x1b2c2b3404d8d96 0xd2e36586f2868f 0x721a7c6cb0ad5) (w 0x61400e416d82da 0x5ae0b5801c830b 0x720c6c18d0039 0x14cc00e416f82de)) (q (w 0xd5e297801c86ab 0x7203fc07f0039 0x3d400e40f981f2 0xd66298801c81eb) (w 0x720fbc1f70039 0x7ec00e41f583ea 0x60e0c1801c83f7 0x72080c1010039))) (q (q (w 0x1ec00e40fb81f6 0x64e0c9801c80f7 0x720c8c1910039 0x7ac00e407580ea) (w 0x7a60f4801c83d7 0x721afc5190039 0x7f400e43618a52 0x7b60f6801c83fb)) (q (w 0x720cbc1970039 0x65400e41998332 0x2060bc8080803b 0x14da0cac1790a71) (w 0x5e4104436382f2 0x8260fe891282f3 0x117a1b2c9f51115 0x244419d859d053a)))) (q (q (q (w 0x18f40494367867e 0xa7419c43698cbe 0x220c31e888a86db 0x133c261865f0126) (w 0x14540598367067e 0x220a1b3c6ab111e 0x25dc26784c306ca 0x9f40498b530b4a)) (q (w 0x1aac447833f0cbe 0x41c349436586ce 0xdbe12d809c86cf 0xdde0fe835f0b3d) (w 0x1f9a1cfc1ed0149 0x2d4a07ac0fb01ea 0x11b406340fb830e 0x1ec0be80a503fa))) (q (q (w 0x22404d87e6818f 0x1f9c03180c6874b 0x5ac0b6816f06fa 0x20c6a780b2818f) (w 0x662041c35f09de 0x157c03f83610412 0xc5c18d82c70106 0x5bc0cb4083818e)) (q (w 0x82614387e6818f 0x1f9a07dc35501f5 0x7141a342c782da 0xc6a1a3c4bd038b) (w 0xd86143837d02de 0xeb609280ad093d 0x1f9a1d8c26b0671 0x2a21dac0f90202))))) (q (q (q (q (w 0x1d40cc40a9834e 0x90410d894c8333 0x1334027421b8d02 0x26b40a2826e8773) (w 0x19fc128830b165e 0x94618387ca828b 0x1b221dfc1a71899 0x191452f835586aa)) (q (w 0x11ca1e3c0150dee 0x284157810f017e 0x96c42882210456 0x6400b800f0eda) (w 0xabe00a86f7078e 0xf1e49886f704cd 0x1a9c15786391b42 0x52c0ed42af8dee))) (q (q (w 0x22b40c783c683b7 0xf1a0c7c6f7055e 0x1bdc0c78aeb0c8a 0x7dc1c1418f8fda) (w 0x3b405542af861a 0x2ae46386f701e2 0x268c4a88213019d 0x137c464806f13c2)) (q (w 0xcd418680031022 0x1c0c1bf838310d6 0x231c44c87db09c2 0x2544115853c878f) (w 0x21ac408806f030e 0x22643ed8307061a 0x7ec50c43cf802a 0x3046828a3287bb)))) (q (q (q (w 0xf7e4b580a51022 0x25c167847318e9 0x6e41ee850107be 0x5420883c706f6) (w 0x231c05583cf04b6 0x1bdc353818f119a 0xf1e0c386c88157 0x75c1c1830d102d)) (q (w 0x115c239857d018a 0x5437b8a5d04ce 0x1cb2062c53d09e2 0x2fc08783cf8442) (w 0x31447d826708e6 0x2fe00a86f70d4e 0xc342a3896b0705 0xcac37b80bf18f2))) (q (q (w 0x63c20886f7078e 0x2e0c0cb40ab8156 0x163c18d81fb0482 0x2fe20e816f02ea) (w 0xcac0c38547055e 0x63c05580a10dee 0x1dec5b740ab8d52 0x2452062cd7d0006)) (q (w 0x520c7c81f038a 0x6ec1bf40c5818a 0x2940db84c1038e 0xe143bd87ff023a) (w 0xe3c20780c50bfa 0x2ac37b893b0722 0x7163228266818b 0x714007424188c6)))))) (q (q (q (q (q (w 0x7160d386f7096a 0x7142318657001d 0x2ac06281a70dee 0x3161208018801f) (w 0x27405586f70596 0x620e2c0ab034e 0x8741e581271ada 0x178c0624127834e)) (q (w 0x1bdc0d381c5024e 0x90400b40c58156 0x69c37b85e3024f 0x716062800f0156) (w 0x35b429d8635047d 0x69c37b81c50796 0x1f4c09341c58156 0x1bdc062800f038a))) (q (q (w 0xfea007c0ab034e 0x163a062c3f318f6 0x1bdc0ff86c909d6 0x49e05581a7001e) (w 0x6dc26084ed0635 0x1dec1fb8c990016 0x3ac20e80a1058a 0x49c34280c509b2)) (q (w 0x1a9c0078411013a 0x5405581a70dee 0x26c44bd400b8d52 0x1bdc005826304be) (w 0x69c04e838501d6 0x1bdc1c1400b8156 0x2741c2800b12d6 0x2c18680ab034e)))) (q (q (q (w 0x11bc4d880a48017 0xf2c55c80a4818b 0x66c06241b7870a 0x69c0db869507d6) (w 0x1bdc1c1837b0372 0xcf2062c00b0156 0x163c18d80970436 0x1d4c1b883148337)) (q (w 0x11bc19e80690436 0x66c0b98547014a 0x107437b86a7034e 0x1aa400a830d09b2) (w 0x2ac005839b001e 0x2e09380a1018a 0x3e00b8171023d 0x2ae32284690d25))) (q (q (w 0x2ac3f6853b06dd 0xce417f82f1014a 0x2ae37b800b0126 0x2ac16d83cd06dd) (w 0xbc405283bf067e 0x2c049833905fe 0x15a45a940ab8dee 0x47e14e8336818b)) (q (w 0x49e12d825904e1 0x1a520b8c2b7067d 0x5ce12d833f0b02 0x182c23586eb0d29) (w 0xbfc17880a48337 0x1342728065034f 0x2c2444a4065859e 0x6e62e38041036f))))) (q (q (q (q (w 0x71608d83250bbd 0x247c46980e91a5d 0x47c11b41ff9046 0x5ca08fc6eb0b06) (w 0xa94147421b856e 0x92c23f8114843b 0x8b43d9874d0e1e 0x2b5c10982bf0cd2)) (q (w 0x243454083c313ea 0x5cc02485a5043a 0x543fe88bb11a6 0x186c19882b70c46) (w 0x5421e82930c1a 0xcc448f4115815a 0x4560568015022a 0x191a0b9c09302e5))) (q (q (w 0x2b428a8115065e 0x876152833e822b 0x24042fa839917c5 0xd7a116c8d3123e) (w 0x90638e823f865e 0x13c45f185c50456 0xcb4120424b8c46 0x454116824b0732)) (q (w 0x90600a84f10c46 0x10f430d823f15d5 0x542788623045a 0xcfa125c1150482) (w 0x10f41258aeb09d2 0x4b2125c241056e 0x92c083825f864e 0x4541168241118e)))) (q (q (q (w 0x90600a84f10c46 0xadc1208bcd02e5 0x265c29f817082e7 0xadc10e89070436) (w 0x5cc08a88fb119a 0x186c11f8da082e3 0x454116817302e2 0x10f431184f1002a)) (q (w 0x45412f85de822b 0x54c195835e82e3 0x8fc35588ac82e7 0x5cc0b88633087a) (w 0x1a5208ac1150bbe 0x45415b860b08d6 0x8dc178811e82e3 0x22b42b4812c823f))) (q (q (w 0x2ee457684cf09aa 0x11ac15b843d002a 0x5c430d8683022a 0x24342da88228437) (w 0x240211fc4f1025a 0x1dc11f8241865e 0x54235823b023e 0x13a40d8835f0a2a)) (q (w 0x5c414e81150436 0xca43ab411f856e 0x14541af81b1023e 0x5c414e821b09d2) (w 0x45600a82b7022a 0x25fc01ec0410079 0x47e538890c8083 0x3a4235823700ee))))))) (q (q (q (q (q (q (w 0x13c4584801506be 0xc720b8c1150c46 0x13ac0b882cf0592 0x4b441141718336) (w 0x13c400a81b902e2 0x45428a80410c46 0x4b45848900825b 0x45431184f1002a)) (q (w 0xcac2ef412d8a2a 0x540968b09045a 0x145408a862309e2 0x5cc2ef412d86be) (w 0x188c2788015045a 0x188c2788b090a2a 0x81416f4171822a 0x13a400a889502e2))) (q (q (w 0x45428a835f038a 0x188c2788b09025a 0x1bac0db412d822a 0x14541af81c5025a) (w 0x45431184f1002a 0x45e08b8114825b 0x8b40b8c32b0159 0x54c323862309e2)) (q (w 0x5ce00a812d022e 0x45c5dc861b0335 0x5cc00a843d025a 0x46c19280ac82e7) (w 0x54c3238173112a 0x5408a812d022e 0x29a410e890c822b 0xadc05488d30732)))) (q (q (q (w 0x5c4480811509e2 0x4842454117802a 0x123c24a847908f6 0x234c11685f50732) (w 0x46c44a86eb0152 0x1ff408a84f1022e 0x5c448085ab1176 0x1d8c46940a9802a)) (q (w 0x46c44a817f004a 0x240405480930596 0x1ff408a84f102e2 0x9600a85ab1176) (w 0x9b2054c16d032d 0x33aa08bc3ad077a 0x7ec1bc41218d42 0x24a4346883f025b))) (q (q (w 0x4d44e48cd30212 0x52c41183070692 0x5c61cb8796826b 0x42430b84bf198a) (w 0x12440982f500aa 0xb642d28ceb07a6 0x313c13641738942 0x5fe05684c30042)) (q (w 0x117466281f302e1 0x1ca402a817f03be 0x16941e984a102e6 0x5c607380dd05b2) (w 0x2920b9c2811251 0x131c38581ef0e0a 0xde20dbc90d0363 0x7e1408205003e))))) (q (q (q (q (w 0x6e616c82a110f5 0x16942ed80030789 0x25ec095825710f6 0x21ea095c24311a6) (w 0xde419a83531346 0x9c4121812b03d6 0x884469834f0c16 0x21340b6858e8257)) (q (w 0x1d403d88fd0c6e 0x26043b4834e838b 0x57c0848a9f0486 0x1024001890d099a) (w 0x254406e830d00d6 0x6da0afc14b10f6 0x3740a5887b0006 0x3c44808981003e))) (q (q (w 0x21ec4a8830d0656 0x131c486401f8296 0x5cc42880031202 0xcd417a810902ba) (w 0x37416c830d0ffa 0x234c0a5887b12a2 0x7c0fb8b2302be 0xd2469d887a803f)) (q (w 0x164c1bd415d866a 0x2134146831882e7 0x5e408080f90306 0x40a04bc097013e) (w 0x2940f5809f9602 0x24a2081c379012e 0x9bc0b2818384b6 0x40c01c802d04f2)))) (q (q (q (w 0x2943a181b50632 0x60a016c379012e 0x21ea081c2eb02b6 0x4f408481031392) (w 0x25c41181c901ba 0x3401c8ccf12ce 0xde401681fb013e 0x25ac14689ce805b)) (q (w 0xb407b80ff0402 0xb6480837902e6 0x20fa01cc16d062d 0x52c183882311d2) (w 0x27e1418314812f 0x10f42198787021d 0x8741e6407380e6 0x17c445409d813a))) (q (q (w 0x40e049833881ff 0xd0a0b9c3c513d9 0x23b4200418390ba 0x152c5a087170c52) (w 0xcb433541b58a9a 0x18d40008732836f 0x17c16581b7112a 0x7be03a80a4836f)) (q (w 0x8ca0f9c16b062d 0x36843dd828b00f6 0x27a100c16f02da 0xc240f9409f8626) (w 0x8160fd80a483e7 0x86e1c181fb1369 0x247210ec11305ed 0x5ac052422d8dd6)))))) (q (q (q (q (q (w 0x8b444742378b1e 0x8fe127891c845b 0x78e0f1873f0279 0x92e1ab807f04d9) (w 0x1abc27a85430305 0x98e00a891c84bf 0x99e36484eb1469 0x1b2427482b10675)) (q (w 0x1bc3c2881c851b 0x22bc3f886a911f6 0x99c43a8263078e 0x10fc0874267851a) (w 0xcac0d5853d0442 0xd5448e8445103a 0x1b22146c2671b42 0x23ec1338da10a5a))) (q (q (w 0x2ab449d4267851a 0x1d403d80a506fe 0xa140c88193031a 0xf3c1448159021e) (w 0x1074209853d06c6 0x5447d8d4904ce 0x330c466418d923a 0x125441981e1072a)) (q (w 0x88c1148d3116fe 0x5462e818d0e5a 0x1fc440e8d49123a 0x183420e8413115e) (w 0xaba0c6c8fb04ce 0x107420986c906c6 0x1aa4131818d04ce 0x5bc0cc8236831b)))) (q (q (q (w 0xac419c41918e0a 0x7860b783168327 0x2ec40c642678562 0x6341338638850b) (w 0x99c1958bb084cf 0x7ec2c74267831a 0xc5a0c8c16f0322 0x18e4055816f0132)) (q (w 0x25441428229123a 0xb640c688af01da 0x1fc40378785103a 0x20741338263115e) (w 0x21d20c6c3db0f0a 0x2bea0c6c18d02ee 0x3ac2f385eb0d02 0x1bdc48e42678736))) (q (q (w 0x1aa4022418d831a 0x6344478263050b 0x6340a8891e831b 0x4041be87ba84c7) (w 0x664136816f02da 0x2b413f828980ea 0x223c010826311f6 0x13440928116851b)) (q (w 0x17c1464117815a 0xa2614488fc851b 0x8b602f822d0519 0x31bc14182210601) (w 0x20746a480a51466 0x98c0fb81fb03d6 0x247c44788fb09fe 0x1372131c22d031a))))) (q (q (q (q (w 0x7dc1bc4287850e 0x12bc0398286851b 0x740b7816d0a6a 0x223a00ec07504da) (w 0x27c052407386fe 0x1cc0fd81eb050f 0x223c11f888f0562 0xa2c3b78232847f)) (q (w 0x4ec1ab8da100ea 0x1cc14488fd09e2 0x98c447818d123e 0x12b43dd4073847e) (w 0xc640b6818502fa 0x29447e817d8506 0x223c03981fb03d6 0x80403a80ee80e7))) (q (q (w 0xa2c083837d0466 0x4ec06340ef9b42 0x98c447824b01de 0x4041b087ba818f) (w 0x6341a780c701f2 0x1cc11f8263045a 0x7ac0be80a4818f 0x223c063837503f6)) (q (w 0xa0c257407380e6 0x5bc0b58535014a 0x3be1358474818f 0xa1a039c05f00e5) (w 0x1ca0bec1f503d2 0x1ce0c6891f065a 0x4b6669812d046d 0x63448f832f00e5)))) (q (q (q (w 0x636189836c80e7 0x7cc04f81ef04d9 0x8060f980a483df 0x9742de422d813e) (w 0x8fe1cc85f51a5e 0x58c15b8429022d 0x3845a9425d815a 0x2cc14e83670d26)) (q (w 0x7b40fe8599014a 0xadc214846b099e 0x82c41141ed815a 0x98e07080c48417) (w 0xa1e1b3860f0189 0x29a2144c0e10885 0x6061cc8a590302 0xa3e17186bd0d49))) (q (q (w 0xa4e35c816303b1 0x2cc1bb839f0b3d 0x41c070829d16a6 0x182c23587390d2a) (w 0xa4c40588e71106 0x224c07e86b90476 0x24c399429380e6 0xa4c15b801a8597)) (q (w 0x97400d4293865e 0x1bb4100425d8526 0x1f9c080807b0312 0xe5c35988330192) (w 0x884113822f0726 0x28a461486c10eaa 0x6261b0887f0fa2 0x26c01cc0390fcd)))))))) (q (q (q (q (q (q (w 0x404136420186c2 0x5b403a81fd0fce 0x9ac0f98317014a 0x7ce1b080ad06e6) (w 0x7f615b82a506c9 0x90c19b8d2510a5 0x2a0c10e8113066a 0x7cc43242a585b2)) (q (w 0x222c1e68369054a 0xadc0f6888303fa 0x1cc12e880b1126 0x7b6079832f0526) (w 0x30ea08bc163022d 0x22520f9c46b0126 0x17c0f682d3065a 0x7ce15b81f283db))) (q (q (w 0x20ca0fec77b0035 0x1484202425d848e 0xa96010837e8527 0xc5216fc2b103d9) (w 0xa92171c321020a 0xb7c17142f18642 0xb7c178832b03da 0x1dcc01141ed83da)) (q (w 0x17142df85030b4e 0x7ba011c8dd1452 0x3ec36441ef82fa 0xcfc177856485bf) (w 0x782171c27d0672 0x5f40a841e184d6 0x5f644a832f112a 0x18820f7c12503dd)))) (q (q (q (w 0x2d4c2af810704fa 0x6c0f783570276 0xbbe05d888a83df 0x3f201dc2190075) (w 0xcbc405817d03de 0xb0c07e417d912a 0x105c05241ef83da 0xcd4184831305e6)) (q (w 0x115c2ba853f006e 0x86612d80930d22 0x1d403d81650f3d 0xc5a178c10f02b2) (w 0x1f9c0b6822d0f2a 0x249410c82f10136 0x21fc432830f05b2 0x103a04dc361026e))) (q (q (w 0x2d4c179c16d04ca 0x3bc0f08317045a 0x624311809b04d6 0x26e1e9832f06c2) (w 0x2d4c03a80c30511 0xaf416d8393014a 0x222c3ee80370b7a 0x268c10e8d59066a)) (q (w 0x9e4138824304ae 0x24c12d82d90fa2 0x30e0468d34806f 0x222a01bc66b006d) (w 0x13bc29f82db05c2 0x38408380c502de 0x30c110803705e2 0x24941e9832f0fa2))))) (q (q (q (q (w 0xc3c09b886505b2 0x1afc27a850309e2 0x1e201bc1370136 0x8b45a980e108d2) (w 0x1afc01b80ef03c2 0xde197809b09e2 0x312034c0690459 0xc3c21080ef03c2)) (q (w 0x28a40148d0503a2 0x6c30588dd1852 0xa63aa888300d2 0x9dc10c809f02b5) (w 0x1e6432830f05b2 0x263c03a835717f1 0x3bc0f0822d16a6 0x1214014862300f2))) (q (q (w 0x1a400d860b06c2 0x249406140299106 0x219418782d91a0a 0x2fe203cc1370fa2) (w 0x2d4c4c7807501c2 0x26e07781e1045a 0x13d404d86bf00f1 0x182c034802909e2)) (q (w 0x4dc00d80371106 0x194c1004029865e 0x2194187827904ee 0x31201bc0690136) (w 0x220c01b83570276 0x17b42f785f50cd6 0x4dc44a832f0052 0x5f40f7801b02fa)))) (q (q (q (w 0x17c0f68073112a 0x28c1d282748053 0x29201bc30b04b2 0x25f2034c1f503d2) (w 0x31203cc3a1045e 0x8b418b861905e6 0xd8413581e101de 0x27e08487ce8137)) (q (w 0x1b2407d827d0529 0x9ca051c0a11722 0x220c035860b02aa 0x260c39683990442) (w 0x1aa407e40ef81e2 0xb2c05180ef02fb 0x3be5c8801b0142 0x1b2407d818705c5))) (q (q (w 0x36f40be41878142 0x219432084a1030e 0x3be00d8b9101de 0x144110815504dd) (w 0x75c073814312a2 0xb2c175830f0146 0x202c5c8801b0142 0x7b4039802901de)) (q (w 0x197c38883048147 0x20fc13583b10212 0x202c05188650136 0x28416585ef01de) (w 0x7b4039801b1722 0x13f411f409b8052 0x28e1cc81a317c6 0x7b401482850135)))))) (q (q (q (q (q (w 0x26e17788828053 0xa2077c64f0051 0xc2419c4155863e 0x3ec0c6827d014a) (w 0x2b5c31186c91986 0x2920c3c1e70456 0xcf419f81c70626 0x220c0c380930206)) (q (w 0x79c11587d110a2 0xa40aa80ef03da 0x55444980fd00e6 0x6aa077c0ef0d52) (w 0x13920aacad70c46 0xee41fb418793f6 0x91c10b418987fa 0x3bc19580288357))) (q (q (w 0x154405885768053 0x2c638f87a100b2 0x3be1bd894b034d 0xdfc19d81bb0409) (w 0x63612782b1031a 0xa419581c78036 0x6360c6892883c3 0xdec1c181fb034d)) (q (w 0x79e055801a834f 0x234a0f4c14b10e1 0x71c01441ef865a 0x8160f582048403) (w 0x424089881f1219 0x8fe4f9864c8433 0x3ba135c24f1251 0x9be014830d14de)))) (q (q (q (w 0xf144f6865f0325 0x1e411386ff0eee 0x31e46de8a8714be 0x2f0c2d2804714de) (w 0x79c28085ef01c6 0x38e0f6802900e6 0x43c58e843f0ae5 0x254411082b1062a)) (q (w 0x21c400d80a10a7a 0xa40718c7902ee 0x38e100826f03c2 0x8840c9c9170035) (w 0x260c1cc8a8711a6 0x9be186850101e2 0x50c0e580610161 0x29341cc8227035a))) (q (q (w 0x16d40eb80f11306 0x1ff428082d907de 0x237c00d40619176 0x25e04b887a8163) (w 0x7b4014807300c2 0x38c480826f1046 0xa40f680730402 0x4e0098d3a80c3)) (q (w 0xa403086a90319 0x166043805881c7 0x111c09f83ab153d 0x208c18680ee810f) (w 0xa403086a904d6 0x25e4a8809681df 0x5e432380bd021d 0x243419d81bb05b6))))) (q (q (q (w 0xc1c43d8ced0036 0x39c09b837b06fe 0x25c11082b104d6 0xa40f680ef01ce) (w 0x18435480e303c2 0xa419782008053 0x18612781a68053 0x1c9a04bc1850631)) (q (w 0x154089810b0d0e 0x101a071c143027a 0x73410740ef8682 0x16a43ee88c10e1e) (w 0x3c601480730b4e 0x15d40a7825d1995 0x394245848d0d4a 0x1e42d282d912a2))) (q (w 0x63603980290bde 0x6343208c5d180d 0x182c035818908ae 0x26bc67883931106) (w 0x2b5c311862d0c4e 0x1f4403981370456 0xa400a800110fe 0x62602f889502fa)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17249050865),(1,69825498636343),(3,4686022487205159837716),(4,2211045117289995720518656432685062),(5,1139543209828933734),(7,8633995048241497014419),(8,454910295299956761),(9,9445602261628281610265),(10,16980516960),(11,128657491853459),(12,128657491853475),(13,240),(14,623985858771895949948428320796),(15,76169447768054660191789092),(16,106113677393948),(17,170159130148033020083231378971841809088537),(18,72845934651164423063601197),(20,1867902),(21,8560190070743161405581),(22,76169447934719184163799124),(24,70125815077935552977215532),(25,382836206574133256),(26,77379370009135229238321248),(27,60755606809602271790759980),(28,7084405497302968959004),(29,8560176560493967851656),(30,14227611673),(31,1085468677548081254),(32,116558434132033),(33,1490951),(34,14227873857),(35,57181517660167),(36,13423403111),(37,1031434828539699244),(38,1076488965479981159),(39,14362927207),(41,1071986469458272300),(43,486445941139210285),(44,1188989886124859396),(45,138552692973633),(46,72845898158551074480111712),(47,65),(48,1085473625417433116),(50,4848075321335953630441685979963495),(51,55314001523069623900758089),(52,95668317397020),(54,900803498022609028),(55,314466089565856004926410530822),(56,11745394851),(57,1867876),(58,79724055724060),(59,77379333097628834548940896),(60,56631627522053),(61,77524495597596),(62,16979230765),(63,112709404557340),(64,918813498284212253),(65,60755606805067333531697180),(66,1135023667216056444),(67,38550938356362268801103420449024507908),(68,11074297900),(69,454916894383251476),(70,20771378191898562021905826197119483908),(71,1135037412856004652),(72,778599035955807758868416209728753886853749619722446487556),(73,132507191197798),(74,7969817694242115584096),(75,855777398494437404),(76,477902585172369931653653667844),(77,72844864870612536096522304),(78,77380034150460426097049696),(79,104465886396439),(80,139104396091436),(81,32644834507279213687021574),(82,11678236816),(84,990879888885047324),(85,139104395731046),(86,121510329843740),(87,139102449238081),(88,110513872101478),(89,122610244370528),(90,3837251568588969656337),(91,95668316930076),(92,29319144566479895058849804),(93,8892299027961693282406),(95,544759813796479999551574745116),(97,20771378191898562021905832244701872132),(98,1053962173263904920),(99,623988580773482991177500557340),(101,1031434278112796774),(102,55617339782617703566205001),(103,172883881101899266605574381552244751540230),(105,860235361274970137),(106,7969961822626277163157),(107,71333338724297258704887852),(109,12282175574),(112,132507057627180),(113,122515610669114341436731923644941487734790),(117,127556637737062),(119,314458532967777120910179377156),(120,2542451027377213601099438772563895522376597508),(121,105561438552128),(122,7084279391566741110812),(124,117107988783132),(125,9335106465118758109212),(126,14228652116),(127,14362869846),(128,117107988668444),(129,1153054008509710438),(130,9445602264932453974060),(131,132507057872940),(135,129753379078188),(138,132507057758304),(139,8412674674293616672796),(140,128105990373440),(141,125358553686081),(142,968384431071985766),(143,9298122851645766934548),(144,468429891483099141),(145,129757741654149),(146,117108257234972),(147,1085468677548310630),(148,65289853261284844677865541),(149,29780961849411855357455889395331340810342891823132),(150,869299194036674588),(152,968374536876777616),(153,819742003801809042),(154,1135025316550860924),(156,486444290798067737),(157,121510733455388),(160,596752086557575833826491629593),(162,7859177767144306942016),(163,1085493418036633764),(164,1071984267951915110),(165,12953510041),(166,1085477469681352776),(167,2576106207840035049013672077885446),(168,720644665560793132),(169,130307497607292),(170,77380586971763856875225113),(171,1044924732875259948),(172,129753781927980),(173,819750800901554279),(174,9298028312889379184665),(175,76169743096118118492110884),(176,1085478024403689568),(177,88520954478620),(178,100067035111527),(180,572025879535558743),(181,10671579164),(182,10403078172),(183,14698111004),(184,11044128833495823385714551131795180901698107757288590776159529215549652998),(185,12027772588649265938504),(186,14698045485),(187,16980123831),(188,5940563244048148340765),(190,16980115540),(191,564565645536151493110689169436),(192,454911396825079837),(193,21103969149529793234168190492096348166),(194,88521089064988),(195,8560149538897344397415),(196,596756014791510169588425138204),(197,549493036313665555),(199,65894390228326215200850017),(200,990912327497121820),(201,110513267966105),(202,1135028616360108061),(203,990879889287708700),(204,8117288053044708474908),(205,1085498365570457696),(206,69827377872958),(207,9298122883533953269857),(208,130307497500716),(209,53332421550148),(210,106113610752055),(212,572010482681241625),(213,31133455664640618435739683),(215,481942341511651364),(216,7933059324528878059564),(217,77380587570742607315804180),(218,11602063208964359515170906937417545549282594127878),(219,132506923303014),(220,1135013217291780147),(222,100065961246871),(223,1139466234753294361),(224,1324092928687398946),(225,1085473625820479584),(226,9298028285401588138012),(227,12953042972),(229,247715023881969684),(231,468430992672546863),(232,32039855012065095822385156),(233,72846193315463453087678560),(234,14647169694374115295238),(236,9298149910631490461760),(237,139101174423576),(238,486445941273698309),(241,2576168106049928837801889014923284),(242,17614360265098335764491118244803059728),(243,16980123750),(244,954869234142969910),(245,106113677910044),(247,138551887462445),(248,95668317397088),(249,1085478019571433568),(250,88520954880028),(251,106113677860892),(252,1085476374129188963),(253,106113677795356),(254,13289054310),(255,623990695950931937216267198493),(257,9335137996364068692012),(258,106114550341660),(259,106113677795424),(260,7084319920113955897388),(261,83571205996568),(262,37480722275692616723480620),(263,69826371133531),(264,53332421533776),(266,1085485171363733606),(268,623986162515875757616529612823),(269,1153027619828457500),(270,391843407506751513),(271,3837359656632313913361),(274,132506923229286),(278,79173293277212),(280,14499631789826468495405),(281,129753781731372),(283,106114550202396),(284,1062942981554798636),(285,1135028616360886336),(287,307029079380210898763318870020),(288,138552692867101),(293,7859236301294742634524),(294,1324114368627269666),(295,141303418986622),(296,106115624263782),(297,986380137414033510),(299,11745419366),(300,12282290278),(301,16175145062),(303,2576175536713696786917350842056710),(304,8892159389981005889580),(305,72846525442434518561783852),(306,129752103952428),(307,8560257634628880752685),(310,990879888884989980),(317,8892159406471599300628),(318,132507192090750),(319,140750441676944),(320,132504104411232),(321,11745452076),(323,5192893617572893166163856777682988),(325,15771983916),(326,869299194036428828),(327,563003835732869157),(328,564564738362135371138772672537),(329,77380144758874426444087392),(334,132507191599230),(335,7121015238330549968940),(336,12953509990),(337,8892199917979203248224),(338,1153027620230397980),(339,144295842370688724872495736458395047297030),(340,93469495361580),(341,130307900350508),(342,9298240007368015970349),(343,140750441619484),(345,1085493416626815020),(347,141303418437728),(348,131403384602726),(349,1908838),(352,1085471975545815084),(353,4612122914324782350361),(354,128654337433645),(355,7084279392665111887900),(361,2072672),(362,168796006615221842187011064880922290601988),(363,17614380552461513367910398302825758748),(367,77380587570815732019626012),(370,1825629815405912092242252031639556),(374,1967626492089252924174547663650822),(380,1328587180855132166),(381,554003234286264358),(382,1328620170230988866),(418,2150158270166174264548588851150878),(419,67405658196827444154982497),(421,1157563655585259617),(423,1157563658806485089),(424,106115691372688),(427,121510330736668),(428,139103053717532),(432,10939105308),(435,9445818464107142709292),(441,12282355756),(446,14631067692),(450,132507191599206),(452,140750441619552),(455,108312768168068),(456,109412279795844),(461,118210990497894),(465,11953868503918762827780),(470,7969952814325564178460),(473,8560320691627646812204),(474,7859177755599165718556),(477,954875284611965060),(484,179227241136199),(486,14362935495),(488,1031442525658071142),(490,8892235973166782791776),(491,1085473625820364896),(492,307041169597750338975691014172),(497,14228324419),(500,130857253134438),(502,65965413987461547400737329299561955332),(503,55531041865733),(504,138551350525981),(511,8449509606851800621158),(524,120407396073604),(532,77380144776888824685133920),(533,8892375604548789895212),(536,118210990202982),(538,72846488553457667418144864),(540,16913399837),(544,12953444506),(546,139104395731097),(547,163424709612943488351884935172),(548,1783450743219552262),(549,1783483732595408962),(551,77379370009135779463561312),(552,499958389288804420),(554,463922444504809545),(556,7858997604460198592536),(562,132505178579040),(565,132505178546272),(568,132505178087520),(569,941364485729419361),(570,15772139564),(577,262470492332660276116620591122),(580,8892186423675881570406),(588,127556637876326),(593,1765436344710070278),(594,4501446958981254103063),(598,10939891756),(607,69825498669118),(609,119311441764448),(612,119311441666144),(615,119311307448416),(616,119311307055200),(622,76170481051454408871673953),(623,977397680794959969),(627,5192893617573409638964727592575073),(633,15369281580),(635,572010485097168925),(648,1062975419294990380),(650,121510733455456),(653,5192893612131804564115552484696160),(656,121510330736736),(669,128657491853511),(670,1139543211641413676),(675,16174669926),(681,122610245099616),(694,454914145604149284),(707,122609573568608),(708,141302210764896),(715,141301808111712),(716,9445732885817342951520),(717,8191345279406278180960),(719,9445732885816805687392),(721,9445723876418527690848),(730,50583374045209),(739,105563317854232),(746,7822149154515123339292),(751,132507057823788),(753,1085496718383169638),(756,1071974922304405606),(764,1085493417700278316),(767,1031415585207107686),(768,10939580460),(789,12953313434),(797,6272523546190462861356),(800,864775246866546742),(801,7449534511),(803,1085497816954929196),(804,129752372387884),(807,16913006637),(810,1085478021853487244),(814,1966272),(821,132506922565676),(824,8892326056156527042662),(825,1031425480878866534),(828,869282697402032172),(829,1031424930250555494),(846,7121303501146791551031),(866,132506520682540),(870,3579051173862111911956),(871,119989208389033215431745559),(885,141303418986592),(886,96218274431020),(893,1153054011127627820),(895,14499438098204019703812),(897,140750441865376),(898,12953444396),(903,14647012050793696116740),(904,824250548412547173),(905,14794586003383372529668),(906,1806001730732261442),(912,3350793),(913,1769972933713297474),(914,262470491963644309505084358662),(916,14462819345579271913478),(918,9445872506193091788820),(921,1153054011731837030),(926,497712046936370435849636716608),(928,970583377773463007312172228614),(929,101167351996575),(930,130857252995174),(931,954868686333870134),(932,35187996164103),(933,38387933104198906747781140),(934,3252519),(938,68726658211932),(943,106115086311452),(945,1085497266058829920),(946,72845861274076723856023648),(949,1076490069085552684),(952,129754117472300),(954,3285317),(956,9445818460808205148256),(960,8892199938868245635092),(962,17181450393),(966,116561655931021),(968,15053020599040051159106),(971,544517586435401577992574348369483201396754),(986,132504104656992),(999,104465886789734),(1002,954852191243370580),(1003,1085468125779001446),(1006,30529029805961730265759748),(1008,314473947251642101741538902022),(1009,12064467880474358890500),(1011,864780198695960640),(1021,7969961822626277163154),(1031,729666712316706840),(1033,255035597656455968619560566788),(1039,968391031363125350),(1049,262470491963644302907209203716),(1055,53328260309014),(1062,1134996176338190460),(1064,3726679198787327787014),(1065,1085498365368909926),(1070,572024229395660831),(1083,100059853537308),(1091,1053963823134769180),(1109,5192893615759578259755803716927584),(1110,1053962173800874068),(1116,4161200150),(1131,8892299034559366611040),(1132,1135036307035963436),(1134,68726725288027),(1136,130307496837164),(1139,563005484463366169),(1150,12953575568),(1156,8560154041396252311688),(1163,1085478023464255641),(1170,55528692850693),(1179,1044936279761035409),(1188,936836693155217541),(1190,1044945625609961617),(1192,3691282452),(1194,77380144848955213675266193),(1197,486445941139071012),(1202,65289927187899670227787924),(1205,106114550341785),(1206,122604070322286),(1207,572010485164728352),(1214,56631627382820),(1217,436895897662758932),(1219,105014568083506),(1222,47834460618772),(1223,1053962173867958469),(1232,1153054011731837129),(1233,4161200166),(1247,1261631),(1250,138548666179608),(1255,12953403536),(1258,490945691066671136),(1259,572024229395619902),(1260,76170148613708575527903252),(1262,563017030879158357),(1264,7969961783589587107895),(1265,563003285440069652),(1270,60480052568134),(1273,1787965339372404740),(1274,495452590436966473),(1275,106115624263840),(1281,572024230066839646),(1282,8892303531561588949088),(1287,468414498119122961),(1297,1153054011597390025),(1311,554002134774620196),(1314,752158319288533062),(1318,46732599918617),(1321,1044961019980619909),(1323,454914145604149268),(1327,454916894383218717),(1329,3579096243393221804052),(1331,106114617524378),(1332,50583374045252),(1344,463926292795432998),(1345,391847256133091353),(1356,46731391868936),(1369,69827377741886),(1381,47834460635158),(1387,59380540940324),(1395,995415928669397190),(1398,633898146455031147736273125577),(1410,140750441676863),(1412,69827377856604),(1425,106115624075417),(1435,1044936278888554535),(1437,534845713462633787396524007474),(1448,37480722275692617059024940),(1453,382836206641291283),(1456,3837377677628094578708),(1457,1085497817693896828),(1469,1677885447),(1471,53332421550100),(1474,138546988474418),(1477,101167352037520),(1482,105784551419031454325391380),(1500,1135035763589218428),(1502,5704810515),(1508,574473094970082794893888233608),(1530,38387305919409498479984711),(1537,2515182218282429383216080781099012),(1558,999917329072046233),(1559,11207688247),(1561,391851654649405465),(1570,999917329072070854),(1581,207996898847158477818741964804),(1582,140754468831325),(1586,64382716314359581811826824),(1590,3984965149813551693844),(1595,16913006621),(1596,116558433329173),(1628,69827377872990),(1630,55617339782617703767531593),(1641,12349530287),(1647,106115221610662),(1653,468429893161000965),(1660,46732935462937),(1666,127555697967141),(1672,15906726078),(1676,436896996301971481),(1679,69827176415279),(1680,436889297707253777),(1685,106115086336028),(1698,138551351492662),(1703,7084410011900531949695),(1708,30239120105491),(1726,1053962173935091798),(1747,1053962173263577112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475727 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa5c0a781ab1065 0xb644a880e5091a 0x11c56b86270c5a 0x25f41c380790b4a) (w 0x1cc11580290bde 0x39403e801e81cb 0x4dc014805f0456 0x1bac157414f80e6)) (q (w 0x52c43b814f031b 0x53e00d805f0312 0x2ec441885100f9 0x8ac01480031116) (w 0x2e2a05dc7d100e6 0x219412c830b126e 0x17c44a825b0176 0x21440af88d28177))) (q (q (w 0x57e3fe802900e6 0x131c0c4c54712c9 0x24340af8901024a 0x2c43b8003061a) (w 0x8ac05d81f70296 0x6c014805f00e6 0x63444a40bb829e 0x6c02f80bb002a)) (q (w 0x40aa817c8177 0x1cc02f88950b8e 0x2934072414f8052 0x39616c80730456) (w 0x1bfc389870f02e1 0x240406f81ab18b6 0x39403e8823121a 0x9c1c38043052e)))) (q (q (q (w 0x2b5c4a8897d0c5a 0x8ac17582d90006 0x1cc2f785a500be 0xd2409640278052) (w 0x9c43b807d860e 0x6c02f822b029e 0xf5a013c0730176 0x234c4be839d0132)) (q (w 0x293448080ad0852 0x5445d822b05b2 0x21da072c6eb0042 0x82c44a80e50f6a) (w 0x17c0398027002a 0x171a013c0bb0036 0x17c0398895037e 0x5d43fd40e58052))) (q (q (w 0x4b61cd84c5031e 0x16fc02b839701e1 0x1cc2fa822b147e 0x91410f87e080af) (w 0x1ddc1f682170792 0x8c422588330fba 0x18b416c822b0052 0x115c108414f80e6)) (q (w 0x3c432f86a50d22 0xa5c0a786b7041e 0x6bc02b86230c5a 0x37c09688d30bea) (w 0x444a889251202 0x208c486825b0352 0x39400587fd1176 0x8ac17582d90006))))) (q (q (q (q (w 0x15e014801b00e6 0x3f424c873d0521 0x3ec36486a90c46 0x171c432800104b6) (w 0xa402f8895036e 0x394150887681cb 0x2ec00d805f00ae 0x440394057804e)) (q (w 0x3740bf890c8023 0xf5c19a89511506 0x8ac008890100ba 0x17c44a81b90042) (w 0x460398025002a 0x225400887b510f5 0x9c02b80150416 0xcb402f801b0176))) (q (q (w 0x1ddc33081728023 0x960c586ff1066 0x42c1268d2105f1 0x77c05c40279ab2) (w 0x2e6669820480af 0x6a05dc0d10279 0xcac00840e58502 0x1cec0b38b5a8023)) (q (w 0x1b32078c7151066 0x2da096c0e903ae 0x2b4214414f8a8e 0x17a20b3c6eb0042) (w 0x5c632f86d3185e 0x35620b9c95b1499 0x112437f874d049a 0x12b42ea417d8946)))) (q (q (q (w 0x5fe47e8075003a 0xf041218bc904e5 0x268432f89ed0bb2 0x4035860b099a) (w 0x2254441888b0142 0x1694014811b0022 0x234a0c6c0730bde 0x40af418f888a)) (q (w 0x182c0c38d0506f6 0xc34175818f00d6 0x57e0148003031a 0x984486811d11a5) (w 0x57c04d830d0156 0xa4001811b0022 0x3ec110876a8137 0x5544d080fb8d92))) (q (q (w 0x171c050800100de 0x4403988951106 0x47617580290086 0x20440aac60b0405) (w 0x920afc0111046 0x22c5bf8227019e 0x57c076806f149a 0x10c00185a5023a)) (q (w 0x1cc01483ef05d6 0x1bc16f402585b2 0x171c0db80a10002 0xa40218011112a) (w 0x62c0ea411d85d6 0x3c4067875d0b4e 0x22c5bf82270666 0x3b403781a912a2)))))) (q (q (q (q (q (w 0xf8c012811d02be 0x10c008811b0136 0x1cc01483ef05d6 0xb9c52b402585b2) (w 0x225400086c909e2 0x1cc175804310a2 0x43c03a88fc80df 0x1bc18681f706f2)) (q (w 0x21441108a5f0022 0x1be03982eb0086 0x26e03985f50145 0x188c03783e31805) (w 0x21445de82270136 0xfbc012839914be 0x1cc17582d90086 0x44014811b0036))) (q (q (w 0x90c17d86d4804b 0x1f5c13b865f0bde 0x182c18585451342 0x1904050800100d6) (w 0x4444a888310ca 0x61a037c02900e6 0x2c1bd806b0c16 0x52c43d886b0dee)) (q (w 0x1be014806f061a 0x4b44d080fb0e59 0x171c050800101da 0x6c01488951106) (w 0x1ad41ec40a38022 0x1f8a07dc0110052 0x1a94113812b08f6 0x407d823f05d2)))) (q (q (q (w 0x1e410d85a50bde 0x2dec1f1808b16fe 0x4b443b83070f02 0x1bc051815f01da) (w 0xa408d801b00e6 0x29a2037c0250022 0x2254320800118ba 0x1e40a5887680f3)) (q (w 0x4dc3a4809b0c46 0x1cc52f83990036 0x407681b280f3 0x1cc44a85c70142) (w 0x12da050c0110052 0x124004866112da 0x2d8404580fb121a 0x26c076898d04f6))) (q (q (w 0x86c00087fd1046 0xf8c0508877060e 0x68c5de807909be 0xf4c2fa839914be) (w 0x46c008802500de 0x600d802900e6 0x260e4870310e1 0x9607e801102a9)) (q (w 0x1be5738347096d 0x23dc001800912dd 0x9402484df00de 0x1bdc00584f1088a) (w 0x448080fd0a7a 0x600d80290022 0x15f431184571445 0xd2c27f80291612))))) (q (q (q (q (w 0x260e480290d72 0x188c005c77100d1 0x15b44ee832f0442 0x1cc0a880091106) (w 0x13fc01486af0022 0x2416185c68013 0xa400d811b0022 0x4414f40098002)) (q (w 0x2600480010052 0xcbc0fb817f0519 0x3f418680110d72 0xbd2012c0090002) (w 0x2fd436789ed0da6 0x18a412f81830896 0x16943528b090eaa 0xb6401486af00e6))) (q (q (w 0x42c5318cb880f3 0x89c0e88c5b0cc2 0x1afc56b808d0b7a 0x17bc03c84f50a06) (w 0x1cc16c89250b4a 0x9a415440798052 0xc400983fb0102 0xb34164890d009e)) (q (w 0x166402682070aa6 0x384083805d0b46 0x1d8c0cd81150c8e 0x11ac0b384cf0c16) (w 0x21ec00886eb0052 0x70a009c0150f6a 0x249400880990e0a 0x21ec45d82d900e6)))) (q (q (q (w 0x2ee202ec0151046 0x22aa045c0150eca 0x26e375852108ca 0x1d9404586470869) (w 0x96c00884c30136 0x70c08284888117 0x2a0c10e83350486 0x4c02e808b121a)) (q (w 0x208c3da887b05b2 0xa0400a80110dd6 0x4e00d805f01e6 0x2b415280210a35) (w 0x6c01486eb065e 0x1b4c619405d8026 0xd9c131408b8962 0x154c36a865f0d26))) (q (q (w 0x130c25b853f0b0e 0xb4204dc0110052 0x90c32f80a18506 0xcbc54089f5016e) (w 0x4407f805f1106 0x18ea051c0730b4a 0xa1c08a84ef0622 0x14fc23880bd0d26)) (q (w 0x67436c80a50cbe 0x28c19a835d06b6 0x169400886af0136 0xa403985ef0092) (w 0x11c402981308137 0x31432f810706ce 0x12dc29f85530daa 0x442618293097a))))))) (q (q (q (q (q (q (w 0x6d40f240538052 0x1a4c22b83e500aa 0xb5c58486230c52 0x27d415f865f0cc2) (w 0x220c19783c31502 0x14c07f805f10fe 0x17bc02480470136 0x1abc03984850b4a)) (q (w 0x282029c0290b8e 0x2dc1c2809b86b6 0x964050c011065e 0x6c009805d00a6) (w 0x31428a844e817b 0x2f410a84c30526 0x4c00d8053044a 0x21fc0da405380ba))) (q (q (w 0x199433080a70652 0x67436c80a5016e 0xcd41ae835b01fe 0x165c2c484b70146) (w 0x169402380490d5e 0x28e03985ef0052 0x11d406e824b0189 0xcd402f832f03c6)) (q (w 0x14fc2a98ab31a3e 0x130c25e84b70212 0x171c02486af0022 0xd12051c0a30052) (w 0x1154258847d0222 0x129205ec3c31566 0x6d422580b513e6 0x2c2431480bd0a96)))) (q (q (q (w 0xf0c332866105ae 0x220c19789f519d6 0x28c07f805f10fe 0x12142d285ef008e) (w 0xa42e386af00e6 0x3e405440a385d6 0x180405680310fce 0x130c02f80a1065e)) (q (w 0x85412c801104b6 0x4c00d80530146 0xcbc0a7405380ba 0x27d4089808a8143) (w 0x220c44588650786 0x87412180ea8117 0x171c12d886505b2 0xf3407f805f0052))) (q (q (w 0x27840de89be8147 0xa43578865097a 0x12402f80a98986 0x11c403a8948816b) (w 0x5b40b580a50722 0x2a419a83170a8e 0x2194050832f13c2 0xa430084c30d5e)) (q (w 0x28602f8011016a 0x1cc2d2805f0115 0x28405180290b8e 0x174009801b00a6) (w 0xfcc2a9898e80a7 0x26a045c4cf188a 0x14fc2cd80b704aa 0x440ce86d90cbe))))) (q (q (q (q (w 0xe4204dc0290d5e 0xc14018812f06c2 0x22c1e085db0486 0x2b404d833508ea) (w 0x133c2358011065e 0x235c2f785a50c16 0xbf40e0408b80e6 0x176436a82130a96)) (q (w 0x18a4348865f033a 0x25f42de86230c4a 0x17bc02783f30726 0xa435780730b4a) (w 0xc419a8038809f 0x180419780ad0136 0x21fc445804f04b2 0x182c267846b0022))) (q (q (w 0x174029808b05d6 0xc602f801b0026 0x17c008832f0105 0x4c02e80530062) (w 0xe4c19783ac8063 0x175c33081b5141e 0x134435783c3019a 0x1cc2fa87d110fe)) (q (w 0xe140a440398052 0xad412a803904b6 0x13444418145012a 0x12841e681f90616) (w 0x4c02f807301b6 0xe6018805d0036 0x245c632803b1409 0xc2c01c860b00d6)))) (q (q (q (w 0xe601884d10036 0xc4009832f022d 0x88452282728027 0xee2d285ef12fa) (w 0x353c2cd84ed062d 0x14542a3800f03e2 0xe3c07b81b70a76 0xe9c1d7803b02ae)) (q (w 0x58450283c10726 0x4c235860b00d6 0x17401884d10072 0x6c008802900e6) (w 0x65c03d82c6801f 0x404426401384da 0x714136403181f2 0x1ec0b6838e8073))) (q (q (w 0xd84136849f032e 0x13e0a688d08077 0x3c08d832f01e5 0x64c44140538052) (w 0xc3434e8b2280bb 0x25607280528117 0x1e8c19a8b950db9 0x1c3c08281cb08a2)) (q (w 0x1a6c23d887b1066 0x884117822702b2 0x60424987b50c46 0x1ff445d81ff16c2) (w 0x5437585f50732 0x13ec285801b009e 0x14c01480730022 0x26e04a820b01d2)))))) (q (q (q (q (q (w 0x1cc04d8a57009d 0x26e04a820b01d2 0x2d6c35286b51065 0x31b40bd84870b66) (w 0x1cc0b9822f044e 0x142c27d80e90052 0x34c48640a185b2 0x17bc1ea81d306fe)) (q (w 0x1ed443d82d90142 0x1ff404a820b00e6 0x288c31180151176 0x6c02986eb08d6) (w 0xd408f40a18136 0x11ac51181150c8e 0x28400d80150dd6 0x3a402980110136))) (q (q (w 0xd619780950416 0x23fa029c7630035 0x3c01a8095802a 0xd601a800f0482) (w 0x8bc23c847b05a9 0xe645b08493044e 0x10b43b188d30bea 0x5445d87fd0c46)) (q (w 0x168c03b8aec8137 0x13c264846b0c16 0x542da8a57121a 0x1d432a407781da) (w 0x26c09c827f009e 0xe2410580ed00ee 0x44039801b0dd6 0x19e2027c0350042)))) (q (q (q (w 0x13c01a80210022 0x1de07a8012809f 0x3c08d804f01e5 0x34144a8409b8052) (w 0x1441b98747061e 0x239c441860b1532 0x58c05b85c701da 0x1cc00d81510392)) (q (w 0x46c02780350022 0x13e014809b001e 0x23f204ac00f012a 0x8447f83d70546) (w 0x254480803501fa 0x3e014804f001e 0x65c03d816d0fa9 0x1c1411b403584da))) (q (q (w 0x1214004800e809f 0x7406383168013 0x6204ac011001e 0x65c01a807f02de) (w 0x7447e809504da 0x44004800f0cd6 0x131c58289e08033 0x3c014890b069e)) (q (w 0x35f4263806e803b 0x4ec00e866b0a76 0x92c01486af001e 0x7600881f7024a) (w 0x5bc485866b1af9 0x7401d8197098e 0x440fb81250496 0xd5c09d8da6803b))))) (q (q (q (q (w 0x1fe0b78da680df 0x7404dc025001d 0x76014800f0006 0xabc2638189069d) (w 0xc00e890d061a 0x4940fb800f0052 0x761b588770136 0x1bc125807f032d)) (q (w 0x29447e82c080ff 0x1fc050c1eb03f6 0x2440b88210cd6 0x7440b84590022) (w 0x23fa00ec0110012 0x1aa400e80ab0012 0x7a440b401d803a 0x28e00e82eb0012))) (q (q (w 0x203c18180d90331 0x224037835106ea 0x49c1128251005e 0x96410d834f007e) (w 0xa4051814b060e 0x76c00e8011001e 0x26c40b401d803a 0x344241402f8012)) (q (w 0x2c8c19a82f5097e 0x13c458487550c52 0xa400181f70012 0x13a01fc073001e) (w 0xfc136806f80ea 0x4942d282d90d4a 0x1abc039801103ee 0xcd459d403f8052)))) (q (q (q (w 0x24341868b23098e 0x34ac001803f05b2 0xa400781f7024a 0x273a01fc01d005e) (w 0x41c145823300ea 0xc640c2863a8113 0x7ec05288fd0506 0x1164044807f03d6)) (q (w 0xbc01f85ef1042 0x7403985a50022 0x3c3548024803b 0x14f44104025803a) (w 0x74012881706b2 0x52c00ec0110012 0x22405c807e804b 0x86c1a7830708b2))) (q (q (w 0x3c0128817060e 0x7401480110012 0xd200ec01d03b6 0x96004801106c2) (w 0x29414180970465 0xbe0f581fb11fa 0x1f5201ac1fb009d 0x18a404886490192)) (q (w 0x4458487550c46 0x243f2800f00e6 0x16f201fc0290d5e 0x2403987dd18b6) (w 0x4fc0ef80ee80ff 0x226085813d1172 0x25e007802900fe 0xf041a0821f02f9)))))))) (q (q (q (q (q (q (q (w 0xf4c26f80d513c2 0x23dc3f28137012e 0x21c4014800f0006 0x2aca051c0dd0012) (w 0x2a6014819d02e2 0x1b3c055c7130f2d 0x5f40ef813d0216 0x231c35280a90682)) (q (w 0x1afc05185f50b5a 0x89c01f84f50a06 0x23dc35780dd05d2 0xb6449281a90006) (w 0x21c43f280290c02 0x440048073001e 0xfc0508018807f 0x23fc008890106d6))) (q (q (w 0x9200cc009003a 0x2340714025812a 0x29431182b511ba 0x7240f581fb005e) (w 0x3c03980090022 0xbc06a8024805f 0xf4c04c804909be 0xb6449280790d4a)) (q (w 0x6a400188f70d5e 0x169409b800f0052 0x21c400c80730bde 0x2448087e5003a) (w 0x9611380968033 0x1c8c09e87411171 0x24412f80df0216 0x4458487550c52)))) (q (q (q (w 0x3c16c89250d5e 0x30a017c0730052 0x140c35f808d004a 0x24940d4802f09ea) (w 0xb640148073001e 0x9c1a088b8804b 0x3c01480050216 0x1d543148090800b)) (q (w 0x3c35780111612 0x2aa013c0730052 0x30c3ee822703aa 0x9c27a85030d7e) (w 0xc0048025000a 0x3c16c89250352 0x2542002c0730052 0x2c2401385b701be))) (q (q (w 0x1cc01482d9124a 0x1e5c3ba83a2804b 0x37c3ee83ed0b86 0x2494001800912a2) (w 0x1cc014800f05b2 0x1a9404482e4805f 0xbc11382e70b5a 0x6a400186af0012)) (q (w 0xa400782d9124a 0x140c35f80730bea 0x3c002802509ea 0x34841248724800b) (w 0x18a40858d590902 0x6a45848755004e 0x1a940048079124a 0x1abc039800f0b4a))))) (q (q (q (q (w 0x1c92012c2d90052 0x3484124856f1406 0xb940858d59027a 0x1afc56b808d044e) (w 0x1a9401284f50a06 0x142d285ef00f2 0xc0d482d9124a 0x3c35780730012)) (q (w 0x10c43b80058052 0xe200ec01d06d6 0x963008031006a 0x4401288d9110d) (w 0xe2012c019003a 0x18ec0188283040a 0x4403981c5095a 0x18ec1458886804f))) (q (q (w 0x16942f781c5004e 0x6400e8011004a 0x2ec172401980e6 0xa400485450ade) (w 0x484492401d801e 0x6603e8018804b 0x2acc68f86610689 0xa3c003801d0daa)) (q (w 0x2b5c0ee808d044e 0x1abc27a85030d7e 0x3c2d285ef008e 0x14f2003c0730052) (w 0x400ec01b06b2 0x6435c800f0022 0xe2c16c86a48033 0x43a013c867071a)))) (q (q (q (w 0x9c00c402f80de 0x22ec03e80290d5e 0x228c008801d0032 0x219200cc0090032) (w 0x1602f8043000a 0x1400ec05f1129 0x151c03440278032 0x222c33884c70076)) (q (w 0x4419188650006 0x3f4092801d001e 0x6401385c70012 0x7419188930052) (w 0x2fd465c40318032 0x220c4d0865f13da 0x18943118029001e 0xb9201ac0730c52))) (q (q (w 0x22e425f824701a2 0x3c00180091346 0x14fc61640398052 0x217401c81cf05da) (w 0xd41e98ceb0092 0xc16c888b0d4a 0x10c35f805f1a8a 0x3f400d80270b8e)) (q (w 0x1abc007834b0012 0xc42f785a50052 0x9e00c801d00e6 0x222c2de84c70251) (w 0x2c242e388650006 0x2407e80050646 0x6400e800f0052 0x1cc01885ef0b4a)))))) (q (q (q (q (q (w 0x6407e86a9004e 0x9943f340058012 0xcd43e78131025e 0x5a44458601033a) (w 0x3c00e80290022 0x1ccc32f83850032 0x6400780290696 0x56403d8208804f)) (q (w 0x37c1748221021e 0x1cc04880c905ba 0x1f44311800f0052 0x1902018c0110032) (w 0x33ac01885c700ce 0xd2c17580350d7e 0x18a431280290d5e 0x9c2f785a5001e))) (q (q (w 0x188c00c801d0cba 0xc602f8073000a 0x3144eb816f137d 0x9c0a080e11116) (w 0x17d400d85e31106 0x1abc00480fd0bda 0x171c0088259003a 0x1cc00780190052)) (q (w 0x43440f888a804f 0xb9c03f813d0212 0x8c4418227045e 0x13d43e8800901fa) (w 0xa40078b090a06 0x464139402380e6 0x234110814300a2 0x9c01180250186)))) (q (q (q (w 0x18041da80130392 0x171c58484f109ea 0x1cc00480fd0022 0x1f440188029003a) (w 0x1400c800f04b2 0x197c42988928047 0x12842a283cd0daa 0x9640118641006e)) (q (w 0x1abc00282eb0022 0x640078029003a 0x171c0038b088047 0x32f402e40078052) (w 0x88400386410616 0x3c039802315ae 0x6400e800505d6 0x7419180310052))) (q (q (w 0x6407e86a90032 0x17c43f40058012 0x2752002c019000a 0x13dc008820d16a2) (w 0x3c00281d70052 0x16f4211857c800f 0x268a003c0070a0a 0x234c12180550e52)) (q (w 0x1ff412d821904e6 0x1ad4003401980a2 0x16942f786a50f2e 0x8840a189290032) (w 0x13dc68c82e50e1e 0x89c38986ff0012 0x249419787fd05d2 0x4f4085807305b2))))) (q (q (q (q (w 0x39c00781d70052 0x14197887b000a 0x1c1978822800f 0x31da003c6a9000a) (w 0x199415340198d52 0x151408880a70cc2 0x17bc3a181790e22 0xa844fb8cdf121a)) (q (w 0x75c3fe8307026a 0xd244118073107e 0x14014800f065e 0x14003801902ee) (w 0x141978000800f 0xb2000c007001e 0x1e1404581b106ea 0x1cc197801f0442))) (q (q (w 0x4401480050012 0xcbc4864007861a 0x3c0018005000e 0xcbc43d40038052) (w 0x6a001c0050006 0xe0008003088a 0x2252003c32f0009 0xe00180070d52)) (q (w 0xe001814b0001 0xc3548c770009 0xc04d80008007 0xb643548b848003) (w 0xa443380091146 0x22ea001c05f0002 0xc002832f02ee 0x602f800110fe)))) (q (q (q (w 0x255400040038d56 0x1e3048000800b 0x2004c3a90001 0x181c000400f8d4e) (w 0x662ef80008023 0x200fc5cb0001 0x6840004023876e 0x9e3028000804b)) (q (w 0x2014c23d0001 0xaac000402d846a 0xd631980008063 0x201bc2b30001) (w 0x17fc00040398856 0xfe5b180008077 0x2021c6730001 0x1b14000404791c2))) (q (q (w 0x15637d80008093 0x202ec1230001 0xf4400040678bf2 0x1be3a2800080d3) (w 0x2039c3ff0001 0x19ec000407994a6 0x1fe1f4800080f7 0x2044c3b30001)) (q (w 0x12c000408b8a22 0x23627980008097 0x2048c7790001 0x54c00040958196) (w 0x60a38000812f 0x6a008c0110035 0x1ba04dc07f0126 0x1e3408740a184ae))))))) (q (q (q (q (q (q (w 0x276201cc0390147 0xe4c0c88c79065e 0x67a052c0030116 0x5bc22040a9865a) (w 0xc19580ab817e 0x6400d40a5814a 0x2aa052c0a5015b 0x2404411812d0006)) (q (w 0x29600180a5065a 0x654017c08d005d 0x1372055c003014a 0x2d6001805d0862) (w 0x137c25d862b0265 0x5d405480b50006 0x2ac05284eb09d2 0x137c09984ba8157))) (q (q (w 0xc5c1338175069a 0x243402382ad04b6 0x2404411887b0b6a 0x13ac05586231612) (w 0xc05284f109d2 0xeea052c41d0822 0xaec186808b00f2 0x294208804b0006)) (q (w 0x1e412980428157 0x10e0ba830d0576 0x23fa03cc0a50156 0xc02386af13ba) (w 0x10c03c80190c46 0xa2c00b4043814a 0x1740ac8009071e 0x261be808d0116)))) (q (q (q (w 0xc04680a30115 0x22b2004c0430012 0xc40478b0909fe 0xc0048623004a) (w 0x15c39440098086 0x137c46986ff13c2 0x33c1c98267177a 0x8a414c829b003e)) (q (w 0x2dfc15d82210446 0x21ec19580ed12a2 0x24043fe88231176 0x5e0018009065a) (w 0xcd447e8b371345 0x7dc15d830d1646 0x24196887b0656 0xcb404b4017802e))) (q (q (w 0x2a40048043002e 0x2c2e340098012 0x278c06e80ed0026 0x1804311808b0726) (w 0xcb4197808d13ba 0x16c11d88950d5e 0x24009c00301fa 0x19c00d4009801e)) (q (w 0xcbc1028678802f 0x1bc4c38102804b 0xb6400d8093049e 0x10e15c80a08063) (w 0x92018c0090061 0xc4438887b065a 0x79c00180090086 0x7d40608908804b))))) (q (q (q (q (w 0x234197822d02a2 0x2444a832d0576 0x94001804501fa 0x2b40174009801e) (w 0xbe0048052804b 0xcb4486815d0415 0x45423588ab0992 0x6c15d83d70dd6)) (q (w 0x84012802f01ca 0xcb404140258012 0xbe0018041010a 0x58c196860100ed) (w 0x17c44a823b005e 0x9600480250006 0x2401281f30035 0x29c3218446804b))) (q (q (w 0xcd447e88b90dae 0xbc1eb801a805f 0x25443a582290446 0x21ec017c0ed0042) (w 0xcb448088bb0416 0x2401280170006 0x5a018c00901ca 0xc601280310c9e)) (q (w 0x6c04982b70139 0x2415d80250062 0x11ac00c8696804b 0x10e00d80318dd6) (w 0xc2022c32f0049 0x5c15d801b0656 0x114195805f112a 0xe200bc0250012)))) (q (q (q (w 0xb4c00b40258032 0x4c05880098012 0x1cc01d8270802f 0x5c12c82bb060e) (w 0x22009c0090026 0xcd404f40178542 0xf0407f819d1596 0x1fc0fe80690cbe)) (q (w 0x2400180fd04b2 0x2dc01586ec8063 0x96415d8151011a 0x3f444a832d0062) (w 0xc0208009002e 0x5c1f840138026 0x4e00180410026 0x4e009809b0011))) (q (q (w 0x4c04a806b00f5 0x2532004c00f0012 0x1c14027836102b6 0x4e0048007011a) (w 0xc03e8901065a 0x4e03e8012802f 0x8dc4a682c50635 0x5bc20e800700e2)) (q (w 0x56c1628a668057 0xac20c806304e6 0x5bc0ba841d000e 0xa420c402b8012) (w 0xa60ba802b005a 0xca000c0010035 0x20cc078872100b2 0x7a015c4fd0f22)))))) (q (q (q (q (q (w 0xac24a83931a22 0x2dfc11182290132 0x183416c80ed12a2 0x45dc401f8012) (w 0x22ec411887b003e 0x1c1e9832d0ffa 0x33e443d40018052 0x4110832d1046)) (q (w 0x603e8013002e 0xc3403581871645 0x6c0fb8009004e 0x10a000c0010296) (w 0x643b14007800e 0x419680068027 0x13416783d6800f 0xfc01a859f0166))) (q (q (w 0x1bac3b1819b022a 0x84494800908d6 0xcbc000c001000e 0xc0968900800f) (w 0x5e00388230002 0x5c000832b0095 0x5c1958012802f 0x3c00389290002)) (q (w 0x59403682728003 0x43c011815900ea 0x400c8049011a 0xd0404340078012) (w 0xa6c14c80571026 0x254411082290446 0x4401240138012 0x5e000808d0036)))) (q (q (q (w 0x3c0018901065a 0x862428016803f 0x1d7c00880ed0025 0xcac0f7887b1046) (w 0x41f18021065a 0x7a009c01f090a 0xcac03e40238042 0x35a009c0130046)) (q (w 0x12400c82710f1a 0xc3400d8011011a 0x52c24280090002 0x69200fc01f0026) (w 0xcb443d832b03ee 0x3c009801f0296 0x4400380168027 0xc12040078036))) (q (q (w 0xc1c0304007800e 0x5e00980070036 0x154002808908e5 0x41838011011a) (w 0x1c120824f0032 0x5c21c80170026 0x4c0e340058042 0x192002c0050656)) (q (w 0x441c084e704fa 0x241278001061a 0x139c14e896a800f 0x41868011000e) (w 0x4c00d8009049e 0x3c002814b000a 0x8e40068080800b 0xc1c0b282cd02b6))))) (q (q (q (w 0xf9c028803704e6 0x2441c9845708e2 0x12402a808d0d1e 0x2400c86eb0022) (w 0x5400088d30be6 0x21da000c0090036 0x208c48087b5005e 0x541b583e3065a)) (q (w 0x8c002801b0006 0x1407280230656 0x261968022800f 0x2003c007038d) (w 0x1c00280090656 0x16007801d0003 0x5440ac8283016d 0x400c80f3011a))) (q (q (w 0x224c00780850586 0x4405800301fa 0x125428680f2800f 0xc07e80e91306) (w 0x224c40580490726 0x12003c001000e 0x2712002c007065a 0x14001803d015e)) (q (w 0x64046800a800b 0x6c1968c7703b2 0x400288950476 0x7805f0006) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  intro h26 h28 h30 h44 h56 h58 h59 h60 h64 h84 h88 h93 h94 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475727 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3937,(R u1 Z5 1),(R u1 Z5 1)⟩,Z801,(R u37 Z1875 37),(R u84 Z2680 84)⟩,⟨⟨(R Z295 u69 69),Z4066,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1047 u5 5) u29 29),(R u57 Z2083 57),Z2858⟩,⟨⟨Z484,Z4138,Z484,Z484⟩,(R (R Z1390 u89 89) u123 123),Z2342,(R Z3313 u124 124)⟩,⟨(R u30 Z671 30),(R Z1657 u88 88),Z2463,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3956 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,Z864,Z1905,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z331 71),Z4084,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1108,Z2170,(R u57 Z2927 57)⟩,⟨⟨Z522,Z4157,Z522,Z522⟩,(R u30 (R u26 Z1512 26) 30),Z2366,Z3359⟩,⟨(R u7 Z707 7),Z1732,Z2486,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3976 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z915 u90 90),(R u101 Z1941 101),Z2791⟩,⟨⟨(R u71 Z365 71),Z4102,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R (R Z2222 u105 105) u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1571,Z2383,Z3471⟩,⟨(R u71 Z746 71),Z1765,(R (R Z2565 u58 58) u178 178),Z3895⟩⟩,⟨⟨⟨Z182,Z4015,Z182,Z182⟩,(R u84 Z1000 84),Z2048,Z2817⟩,⟨⟨Z444,Z4119,Z444,Z444⟩,(R u57 Z1251 57),Z2276,(R (R Z3259 u123 123) u125 125)⟩,⟨Z597,(R u93 Z1594 93),Z2424,Z3603⟩,⟨Z777,(R (R Z1840 u44 44) u164 164),(R (R Z2641 u113 113) u123 123),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,Z806,(R u37 Z1885 37),(R u84 Z2689 84)⟩,⟨⟨(R u7 Z306 7),Z4070,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1056,Z2124,Z2896⟩,⟨⟨Z493,Z4142,Z493,Z493⟩,Z1426,Z2346,Z3318⟩,⟨Z683,(R u37 (R u1 Z1672 1) 37),Z2471,Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3963,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z881 26),(R u37 Z1910 37),Z2770⟩,⟨⟨(R u7 Z336 7),Z4088,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1123 u88 88) u94 94),Z2188,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z529,(R Z4163 u56 56),Z529,Z529⟩,(R u30 Z1516 30),Z2370,Z3386⟩,⟨(R u7 Z716 7),Z1750,(R u57 Z2497 57),Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4002,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z935,(R u37 (R u7 Z1971 7) 37),Z2795⟩,⟨⟨Z387,Z4106,Z387,Z387⟩,(R u71 Z1171 71),Z2254,(R (R Z3208 u94 94) u125 125)⟩,⟨Z576,(R u93 Z1580 93),Z2392,Z3495⟩,⟨Z758,Z1791,Z2586,Z3901⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4037,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1010 84),Z2053,(R Z2830 u56 56)⟩,⟨⟨Z453,Z4123,Z453,Z453⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3292⟩,⟨Z626,Z1604,Z2434,Z3610⟩,⟨Z785,Z1846,(R Z2645 u123 123),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,(R u101 Z1891 101),(R u37 Z2708 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4074,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u93 Z1067 93),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2908 u88 88)⟩,⟨⟨Z500,Z4147,Z500,Z500⟩,(R u93 Z1487 93),Z2353,Z3322⟩,⟨Z693,(R u101 (R u65 Z1698 65) 101),Z2476,Z3703⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3968,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z887 u20 20),(R u101 Z1932 101),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z341 7),Z4092,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1127 u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3110 57)⟩,⟨Z538,(R u30 Z1520 30),Z2374,Z3425⟩,⟨(R u7 Z725 7),Z1754,Z2548,Z3820⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R u84 Z945 84),(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨(R u1 Z402 1),(R Z4110 u56 56),(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1177 u88 88),Z2262,Z3227⟩,⟨Z586,Z1584,Z2408,Z3506⟩,⟨Z768,Z1817,Z2606,Z3909⟩⟩,⟨⟨⟨Z284,Z4041,Z284,Z284⟩,(R (R u84 Z1018 84) u88 88),Z2057,Z2837⟩,⟨⟨(R u26 Z459 26),Z4129,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1358,Z2329,Z3299⟩,⟨Z638,Z1638,Z2444,Z3633⟩,⟨Z791,Z1861,Z2650,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3952,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z840 65),(R u101 Z1898 101),(R Z2722 u181 181)⟩,⟨⟨(R u71 Z322 71),Z4079,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u30 Z1087 30),Z2156,(R u57 Z2923 57)⟩,⟨⟨Z514,Z4152,Z514,Z514⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2359,Z3327⟩,⟨(R Z702 u94 94),Z1726,Z2482,Z3745⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3972,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z902 84),(R u101 Z1937 101),Z2784⟩,⟨⟨(R Z360 u136 136),(R Z4096 u56 56),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1135 7),(R Z2218 u105 105),Z3158⟩,⟨Z547,Z1559,Z2378,Z3443⟩,⟨(R u71 Z739 71),Z1759,Z2557,Z3825⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4010,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z952 84),Z2022,Z2803⟩,⟨⟨(R u65 Z424 65),Z4115,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 (R u26 Z1239 26) 57),(R Z2272 u124 124),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z593,Z1589,Z2414,Z3551⟩,⟨Z773,Z1822,(R (R Z2616 u59 59) u179 179),Z3914⟩⟩,⟨⟨⟨Z289,(R Z4046 u56 56),Z289,Z289⟩,(R (R u84 Z1022 84) u88 88),(R u57 Z2070 57),Z2847⟩,⟨⟨Z473,Z4133,Z473,Z473⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2335,Z3306⟩,⟨Z652,(R (R Z1653 u88 88) u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨Z797,Z1868,Z2674,(R Z3931 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3938,(R u1 Z6 1),(R u1 Z6 1)⟩,Z802,(R u37 Z1876 37),(R u84 Z2683 84)⟩,⟨⟨(R Z296 u69 69),Z4067,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u93 Z1051 93),Z2086,Z2886⟩,⟨⟨(R Z487 u90 90),Z4139,(R Z487 u90 90),(R Z487 u90 90)⟩,(R (R Z1391 u89 89) u123 123),Z2343,(R Z3315 u124 124)⟩,⟨Z679,(R (R Z1658 u88 88) u94 94),Z2465,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z869 26),(R u37 Z1906 37),Z2753⟩,⟨⟨(R u71 Z332 71),Z4085,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1109,Z2181,(R u57 Z2928 57)⟩,⟨⟨Z523,(R Z4158 u56 56),Z523,Z523⟩,(R u30 (R u26 Z1513 26) 30),Z2367,Z3382⟩,⟨(R u7 Z710 7),Z1734,Z2487,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3978,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,Z1957,Z2792⟩,⟨⟨(R u71 Z367 71),Z4103,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1151 u151 151),Z2250,(R u122 Z3195 122)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1572,Z2385,Z3472⟩,⟨(R u71 Z748 71),Z1773,(R (R Z2566 u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4016,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1004 84),Z2049,Z2821⟩,⟨⟨Z447,Z4120,Z447,Z447⟩,(R u30 (R u26 Z1293 26) 30),(R u37 Z2278 37),(R (R Z3260 u123 123) u125 125)⟩,⟨Z598,(R u93 Z1595 93),Z2427,Z3604⟩,⟨Z778,(R (R Z1842 u44 44) u164 164),(R (R Z2642 u113 113) u123 123),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,Z807,(R u37 (R Z1888 u5 5) 37),(R u84 Z2692 84)⟩,⟨⟨(R u7 Z314 7),Z4071,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1058 93),Z2126,Z2899⟩,⟨⟨Z496,(R Z4143 u56 56),Z496,Z496⟩,(R u84 Z1428 84),Z2347,Z3319⟩,⟨Z685,(R u37 (R u1 Z1677 1) 37),Z2472,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3965,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z882 26),(R u37 Z1911 37),Z2771⟩,⟨⟨(R u7 Z338 7),Z4089,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1124 u88 88) u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z531,(R Z4164 u56 56),Z531,Z531⟩,(R u30 (R u26 Z1517 26) 30),Z2371,Z3388⟩,⟨(R u7 Z720 7),Z1751,Z2541,Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4003,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z938 u20 20),(R u37 (R u7 Z1973 7) 37),Z2796⟩,⟨⟨(R u1 Z389 1),Z4107,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),Z2256,Z3211⟩,⟨Z577,(R u93 Z1581 93),Z2394,Z3500⟩,⟨Z759,Z1799,(R Z2590 u113 113),Z3902⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4038,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1011 84),Z2054,Z2833⟩,⟨⟨(R u26 Z454 26),(R Z4124 u56 56),(R u26 Z454 26),(R u26 Z454 26)⟩,Z1341,(R u101 Z2311 101),Z3293⟩,⟨(R u93 Z628 93),Z1606,Z2435,Z3612⟩,⟨Z787,Z1851,(R (R Z2646 u113 113) u123 123),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z814 1),(R u101 Z1892 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z319 71),(R Z4075 u56 56),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1072 u69 69),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2909 u88 88)⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2354,Z3323⟩,⟨Z696,Z1712,Z2477,Z3706⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3969,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z891 84),(R u101 Z1933 101),Z2780⟩,⟨⟨(R u7 Z342 7),Z4093,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1128 u88 88) u94 94),Z2203,(R u57 Z3111 57)⟩,⟨Z540,(R u30 (R Z1524 u29 29) 30),Z2375,Z3427⟩,⟨(R Z728 u143 143),Z1755,Z2551,Z3821⟩⟩,⟨⟨⟨Z156,Z4007,Z156,Z156⟩,(R u84 Z947 84),(R u101 (R u71 Z1999 71) 101),Z2800⟩,⟨⟨(R Z410 u137 137),Z4112,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1196,Z2264,Z3231⟩,⟨Z588,Z1585,Z2409,Z3519⟩,⟨Z769,Z1818,Z2607,Z3910⟩⟩,⟨⟨⟨Z285,Z4043,Z285,Z285⟩,(R (R u84 Z1019 84) u88 88),Z2059,Z2839⟩,⟨⟨(R u26 Z460 26),Z4130,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2330,Z3300⟩,⟨(R u93 Z641 93),Z1639,Z2450,Z3635⟩,⟨Z794,Z1865,(R u60 Z2655 60),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z843 65),(R u101 Z1899 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z327 71),Z4080,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u30 Z1093 30),(R u122 Z2157 122),(R u57 Z2924 57)⟩,⟨⟨Z515,Z4153,Z515,Z515⟩,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2361,Z3328⟩,⟨(R Z703 u94 94),Z1727,Z2483,Z3746⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3973,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z903 84),(R u101 Z1938 101),Z2786⟩,⟨⟨(R u71 Z361 71),Z4099,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1139 7),(R (R Z2219 u105 105) u123 123),(R u30 Z3167 30)⟩,⟨Z557,Z1560,Z2380,Z3446⟩,⟨(R u71 Z740 71),Z1760,Z2560,Z3854⟩⟩,⟨⟨⟨Z178,Z4011,Z178,Z178⟩,Z969,Z2026,Z2804⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4116,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 (R u26 Z1244 26) 57),(R Z2273 u124 124),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z594,(R u93 Z1590 93),Z2418,Z3598⟩,⟨Z774,Z1824,(R (R Z2618 u59 59) u179 179),Z3915⟩⟩,⟨⟨⟨Z290,Z4048,Z290,Z290⟩,Z1023,(R u57 Z2074 57),Z2850⟩,⟨⟨Z477,Z4134,Z477,Z477⟩,Z1384,Z2336,Z3310⟩,⟨(R u30 Z662 30),(R (R Z1654 u88 88) u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3647⟩,⟨Z798,Z1869,Z2676,(R Z3932 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,Z803,(R u37 Z1879 37),Z2685⟩,⟨⟨(R Z298 u69 69),Z4068,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1053,Z2117,Z2888⟩,⟨⟨(R Z490 u90 90),Z4140,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R Z1393 u89 89) u123 123),Z2344,(R Z3316 u124 124)⟩,⟨Z680,Z1659,Z2468,Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,(R u37 Z1907 37),Z2758⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4086,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1112,Z2183,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,(R u30 Z1514 30),Z2368,Z3384⟩,⟨(R u7 Z713 7),Z1735,(R u57 Z2490 57),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3979,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z928,Z1958,Z2793⟩,⟨⟨(R u71 Z369 71),Z4104,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),Z2251,Z3198⟩,⟨Z574,(R Z1574 u29 29),Z2388,Z3488⟩,⟨(R u71 Z749 71),Z1787,(R (R Z2567 u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4035,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1005 84),Z2051,Z2824⟩,⟨⟨(R u26 Z450 26),Z4121,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u30 (R u26 Z1294 26) 30),(R u37 Z2281 37),(R Z3262 u123 123)⟩,⟨Z599,Z1597,Z2430,Z3608⟩,⟨Z779,(R (R Z1843 u44 44) u164 164),(R Z2643 u113 113),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,Z809,(R u101 Z1889 101),Z2700⟩,⟨⟨(R u7 Z315 7),Z4072,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1060 93),Z2135,Z2906⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,(R u84 Z1437 84),Z2348,Z3320⟩,⟨Z687,(R u37 (R u1 Z1678 1) 37),Z2473,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,(R u37 Z1913 37),Z2772⟩,⟨⟨(R u7 Z339 7),Z4090,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1125 u88 88),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,(R u30 (R u26 Z1518 26) 30),Z2372,Z3390⟩,⟨(R u7 Z722 7),Z1752,Z2545,Z3813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4004,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z940 u20 20),(R u37 (R u7 Z1974 7) 37),Z2797⟩,⟨⟨(R u1 Z396 1),Z4108,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1174 71),Z2258,Z3225⟩,⟨Z579,(R u93 Z1582 93),Z2401,Z3501⟩,⟨Z764,Z1813,Z2594,Z3905⟩⟩,⟨⟨⟨Z189,Z4039,Z189,Z189⟩,(R u84 Z1016 84),Z2055,Z2834⟩,⟨⟨(R u26 Z456 26),(R Z4125 u56 56),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1353,(R u101 Z2317 101),Z3294⟩,⟨(R u93 Z631 93),(R u30 Z1609 30),Z2437,Z3613⟩,⟨Z788,Z1852,Z2647,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z821 1),(R u101 Z1895 101),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z320 71),Z4077,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2910 u88 88)⟩,⟨⟨Z509,(R Z4149 u56 56),Z509,Z509⟩,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2356,Z3324⟩,⟨(R Z699 u94 94),Z1723,Z2479,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3970,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z894 84),(R u101 Z1934 101),Z2781⟩,⟨⟨(R u7 Z343 7),Z4094,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,Z2214,(R u57 Z3116 57)⟩,⟨Z545,Z1553,Z2376,Z3430⟩,⟨(R u71 Z733 71),Z1756,Z2553,Z3823⟩⟩,⟨⟨⟨Z159,Z4008,Z159,Z159⟩,(R u84 Z948 84),(R u101 (R u71 Z2000 71) 101),Z2801⟩,⟨⟨(R u65 Z415 65),Z4113,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1205 u20 20) u56 56),Z2267,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z591,Z1586,Z2411,Z3521⟩,⟨Z770,Z1819,Z2613,Z3912⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,(R u84 Z1020 84),Z2060,Z2841⟩,⟨⟨Z467,Z4131,Z467,Z467⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2332,Z3304⟩,⟨(R u93 Z644 93),Z1642,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3637⟩,⟨Z795,Z1866,(R u60 Z2661 60),Z3929⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,(R u65 Z849 65),(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z328 71),Z4082,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1094 30),(R u122 Z2159 122),(R u57 Z2925 57)⟩,⟨⟨Z519,(R Z4154 u56 56),Z519,Z519⟩,(R (R u93 (R Z1499 u89 89) 93) u125 125),Z2362,Z3351⟩,⟨(R Z704 u94 94),Z1728,Z2484,Z3749⟩⟩,⟨⟨⟨Z87,Z3974,Z87,Z87⟩,(R u84 Z906 84),(R u101 Z1939 101),Z2788⟩,⟨⟨(R u71 Z362 71),Z4100,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),(R u30 Z3168 30)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1562,Z2381,Z3449⟩,⟨(R u71 Z742 71),Z1761,(R (R Z2562 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4012,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z998 84),Z2029,Z2805⟩,⟨⟨Z440,Z4117,Z440,Z440⟩,(R u57 (R u26 Z1245 26) 57),(R Z2274 u124 124),(R (R Z3237 u59 59) u191 191)⟩,⟨Z595,(R u93 Z1591 93),Z2420,Z3601⟩,⟨Z775,Z1831,Z2626,Z3916⟩⟩,⟨⟨⟨Z291,Z4049,Z291,Z291⟩,Z1036,(R u57 Z2076 57),Z2855⟩,⟨⟨Z479,Z4135,Z479,Z479⟩,(R Z1388 u89 89),Z2340,(R Z3311 u124 124)⟩,⟨(R u30 Z664 30),(R Z1655 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨Z799,Z1870,(R u84 Z2677 84),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z804,(R u37 Z1880 37),(R u84 Z2686 84)⟩,⟨⟨(R u7 Z304 7),Z4069,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1054 93),Z2122,Z2893⟩,⟨⟨(R Z491 u90 90),Z4141,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u84 Z1425 84),Z2345,Z3317⟩,⟨Z682,(R u37 (R u1 Z1666 1) 37),Z2470,Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3961,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z873 26),(R u37 Z1908 37),Z2760⟩,⟨⟨Z334,Z4087,Z334,Z334⟩,Z1121,Z2185,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z526,Z4161,Z526,Z526⟩,(R u30 Z1515 30),Z2369,Z3385⟩,⟨(R u7 Z714 7),Z1749,(R u57 Z2493 57),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4000,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z932,(R u37 (R u7 Z1962 7) 37),Z2794⟩,⟨⟨(R Z386 u88 88),Z4105,(R Z386 u88 88),(R Z386 u88 88)⟩,(R u71 Z1169 71),Z2253,(R u122 Z3201 122)⟩,⟨Z575,(R Z1577 u29 29),Z2389,Z3491⟩,⟨(R u71 Z751 71),Z1788,(R u122 Z2582 122),Z3898⟩⟩,⟨⟨⟨Z185,Z4036,Z185,Z185⟩,(R u84 Z1006 84),Z2052,(R Z2829 u56 56)⟩,⟨⟨(R u26 Z452 26),Z4122,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u30 (R u26 Z1305 26) 30),(R u37 Z2287 37),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z623 u5 5) u29 29),Z1598,Z2432,Z3609⟩,⟨Z782,(R (R Z1844 u44 44) u164 164),(R (R Z2644 u113 113) u123 123),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,Z810,(R u101 Z1890 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z316 7),Z4073,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1064 93),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2907 u88 88)⟩,⟨⟨Z499,Z4146,Z499,Z499⟩,(R (R Z1443 u90 90) u124 124),Z2351,Z3321⟩,⟨Z691,(R u101 (R u65 Z1692 65) 101),Z2475,Z3701⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3967,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z884 26),(R Z1931 u166 166),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z340 7),Z4091,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1126 u88 88) u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z535,(R u30 (R u26 Z1519 26) 30),Z2373,Z3424⟩,⟨(R u7 Z723 7),Z1753,Z2547,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4005,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z944 84),(R u101 (R u71 Z1988 71) 101),Z2798⟩,⟨⟨(R u1 Z398 1),Z4109,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1175 71),Z2260,Z3226⟩,⟨Z581,(R u93 Z1583 93),Z2404,Z3505⟩,⟨Z765,Z1814,Z2600,Z3906⟩⟩,⟨⟨⟨Z247,Z4040,Z247,Z247⟩,(R (R u84 Z1017 84) u88 88),Z2056,Z2836⟩,⟨⟨Z458,Z4128,Z458,Z458⟩,Z1355,(R (R Z2325 u105 105) u125 125),Z3298⟩,⟨(R u93 Z635 93),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2439,Z3632⟩,⟨Z790,Z1858,(R u60 Z2649 60),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z833 u145 145),(R u101 Z1896 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z321 71),Z4078,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u30 Z1085 30),(R u122 Z2155 122),(R Z2911 u88 88)⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2358,Z3325⟩,⟨(R Z701 u94 94),Z1724,Z2480,Z3743⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3971,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,(R u101 Z1936 101),Z2783⟩,⟨⟨(R u7 Z344 7),(R Z4095 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1132 7),(R (R Z2217 u105 105) u123 123),(R u57 Z3117 57)⟩,⟨Z546,Z1558,Z2377,Z3441⟩,⟨(R u71 Z736 71),Z1758,Z2554,Z3824⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4009,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z950 84),Z2011,Z2802⟩,⟨⟨(R u65 Z418 65),Z4114,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1208 u20 20) u56 56),(R Z2270 u124 124),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z592,Z1588,Z2412,Z3545⟩,⟨Z771,Z1821,(R (R Z2615 u59 59) u179 179),Z3913⟩⟩,⟨⟨⟨Z288,Z4045,Z288,Z288⟩,(R (R u84 Z1021 84) u88 88),(R u57 Z2067 57),Z2845⟩,⟨⟨Z470,Z4132,Z470,Z470⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2333,Z3305⟩,⟨(R Z647 u69 69),Z1651,(R (R Z2457 u44 44) u176 176),Z3644⟩,⟨Z796,Z1867,(R (R Z2670 u20 20) u56 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z859 u89 89) u113 113),(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z330 71),Z4083,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1099 u150 150),(R Z2165 u105 105),(R u57 Z2926 57)⟩,⟨⟨Z520,Z4156,Z520,Z520⟩,(R u30 (R u26 Z1511 26) 30),Z2365,Z3352⟩,⟨Z705,Z1729,Z2485,Z3750⟩⟩,⟨⟨⟨Z88,Z3975,Z88,Z88⟩,Z909,(R u101 Z1940 101),Z2790⟩,⟨⟨(R u71 Z364 71),Z4101,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1148 7),(R Z2221 u123 123),(R u30 Z3178 30)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1563,Z2382,Z3469⟩,⟨(R u71 Z745 71),Z1763,(R (R Z2563 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4013 u56 56),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z999 84),(R Z2034 u56 56),Z2806⟩,⟨⟨(R u26 Z443 26),Z4118,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 Z1250 57),(R Z2275 u124 124),(R (R Z3258 u123 123) u125 125)⟩,⟨Z596,(R u93 Z1592 93),Z2421,Z3602⟩,⟨Z776,(R (R Z1839 u44 44) u164 164),Z2639,Z3918⟩⟩,⟨⟨⟨Z293,Z4065,Z293,Z293⟩,(R (R Z1044 u5 5) u29 29),(R u57 Z2080 57),Z2856⟩,⟨⟨Z481,(R Z4136 u56 56),Z481,Z481⟩,(R (R Z1389 u89 89) u123 123),Z2341,(R Z3312 u124 124)⟩,⟨(R u30 Z668 30),(R (R Z1656 u88 88) u94 94),Z2462,Z3661⟩,⟨Z800,(R u37 Z1873 37),Z2679,Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
