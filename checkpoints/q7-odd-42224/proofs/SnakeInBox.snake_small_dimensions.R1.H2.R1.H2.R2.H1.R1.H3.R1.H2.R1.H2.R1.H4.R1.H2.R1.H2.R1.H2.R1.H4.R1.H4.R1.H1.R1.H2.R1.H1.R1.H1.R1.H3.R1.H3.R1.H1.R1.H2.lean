import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 286739) (lf 1044928033423917192) (lf 14832853203) (lf 3277119)) (node (lf 9731940489) (lf 93694038668630720082395158) (lf 108203214782563847118798886) (lf 3449251)) (node (lf 18143619768329) (lf 1613893) (lf 1657385143260479568) (lf 16912957498)) (node (lf 87650737709102135901454371) (lf 14430134419) (lf 3227907) (lf 87650737709102135901454371))) (node (node (lf 13221568645) (lf 11068532859376786292772) (lf 139103322218709) (lf 3375445)) (node (lf 46731190509587) (lf 11585104751532957909018) (lf 7047274537) (lf 14227767303)) (node (lf 972865490711117960) (lf 1630279) (lf 2056403) (lf 2031683)) (node (lf 55528894341157) (lf 990910679573217476) (lf 3326223) (lf 55528894341157))) (node (node (lf 40133852209157) (lf 1450033) (lf 12986944728738600517712) (lf 3408225)) (node (lf 86321931657349) (lf 16980123805) (lf 7449960491) (lf 10469572636)) (node (lf 10478164982626875768844) (lf 1925339) (lf 16980599019) (lf 139652204838996)) (node (lf 8412490009117514285188) (lf 999917328870719638) (lf 3375389) (lf 8412490009117514285188))) (node (node (lf 24740957888517) (lf 3557187603) (lf 59930162274341) (lf 3506535)) (node (lf 47832447000599) (lf 106115691372719) (lf 139104127639781) (lf 16644407340)) (node (lf 14966841503) (lf 1827023) (lf 115457101795695841518534718) (lf 14966841503)) (node (lf 127005875314855) (lf 123709622509721) (lf 3178801) (lf 127005875314855)))) (node (node (node (lf 1335429) (lf 32438747504683) (lf 14698569883) (lf 3211591)) (node (lf 7674638256168252833928) (lf 93696104730989123407757334) (lf 128108608643239) (lf 3359103)) (node (lf 84628054252200188107210772) (lf 46734143692805) (lf 1007735) (lf 1572943)) (node (lf 1017906985415508131) (lf 12544200349672429731908) (lf 3424517) (lf 1017906985415508131))) (node (node (lf 13221798021) (lf 7449485359) (lf 1826911) (lf 3490133)) (node (lf 29138736029701) (lf 12953542837) (lf 57731139051561) (lf 2031751)) (node (lf 50029725442067) (lf 963883583311200390) (lf 8523800663) (lf 17047249022)) (node (lf 125905424130211) (lf 990910679573102740) (lf 3211543) (lf 125905424130211))) (node (node (lf 40134926016521) (lf 26941055115281) (lf 1859683) (lf 3514795)) (node (lf 117110136316053) (lf 864793395117523100) (lf 16846266603) (lf 16644276252)) (node (lf 6375612447) (lf 6241755205) (lf 16980599005) (lf 139652339056726)) (node (lf 1368103) (lf 48934106603545) (lf 3178785) (lf 1368103))) (node (node (lf 1302673) (lf 1482805) (lf 13134550210374361710628) (lf 3457387)) (node (lf 100615582834835) (lf 1581247) (lf 1067481769849749676) (lf 117659824472116)) (node (lf 53328528777241) (lf 53331750363153) (lf 17114833145) (lf 53328528777241)) (node (lf 8486322024707295297670) (lf 136903762026649) (lf 3473717) (lf 8486322024707295297670)))) (node (node (node (lf 1335443) (lf 10994736874783114616866) (lf 53332555817045) (lf 3424585)) (node (lf 14161191059) (lf 12752183446) (lf 1044962122311188646) (lf 3473791)) (node (lf 119307280507029) (lf 55531042021381) (lf 1007715) (lf 15033958496)) (node (lf 29140078338083) (lf 12544200349672429617172) (lf 3547567) (lf 29140078338083))) (node (node (lf 581639) (lf 7449600047) (lf 69825498701855) (lf 3424599)) (node (lf 46732801187861) (lf 16980074677) (lf 136904835915945) (lf 12886147096)) (node (lf 981886983952621714) (lf 99135754527527676485877828) (lf 7986667575) (lf 15033172047)) (node (lf 95119098552453) (lf 103367511432038939215052822) (lf 3408153) (lf 95119098552453))) (node (node (lf 92918464454789) (lf 11215841098488869093392) (lf 7181492323) (lf 3424613)) (node (lf 7822230220957885309074) (lf 34638576148511) (lf 1941613) (lf 100066832859176)) (node (lf 6375596055) (lf 15906480325) (lf 2072797) (lf 16644866148)) (node (lf 56628540153895) (lf 53332287332425) (lf 3227943) (lf 56628540153895))) (node (node (lf 927837191354318982) (lf 11363446580124630417428) (lf 128108474179749) (lf 3441009)) (node (lf 118209782161559) (lf 565315) (lf 8523735143) (lf 12886392886)) (node (lf 106113677910173) (lf 5839167571) (lf 16980582625) (lf 106113677910173)) (node (lf 89464347790445215167578120) (lf 1117015867454570648) (lf 3408183) (lf 89464347790445215167578120)))) (node (node (node (lf 2483101701) (lf 59926672416811) (lf 53332555767837) (lf 3195211)) (node (lf 1220629) (lf 31339772813337) (lf 7047274597) (lf 1572871)) (node (lf 7969714099905612644488) (lf 125907840311429) (lf 811059) (lf 2064576)) (node (lf 55528357437477) (lf 117112149942421) (lf 3211535) (lf 55528357437477))) (node (node (lf 1630343) (lf 12819226795) (lf 9371954918370892693662) (lf 3359067)) (node (lf 117108257235091) (lf 12953493661) (lf 136355080093864) (lf 139648178307096)) (node (lf 51129505521677) (lf 1794253) (lf 8523833435) (lf 2064591)) (node (lf 125905424130181) (lf 999917878962176198) (lf 3522841) (lf 125905424130181))) (node (node (lf 756683911430455428) (lf 106114751733905) (lf 15772475619) (lf 3359079)) (node (lf 17044108140563) (lf 69823216672815) (lf 7315693645) (lf 125355600674856)) (node (lf 10671579287) (lf 778319) (lf 14093884496544902529086) (lf 139653412798566)) (node (lf 100616656707747) (lf 123709622509781) (lf 3522857) (lf 100616656707747))) (node (node (lf 3288473609) (lf 1499191) (lf 1062975421309026468) (lf 3539313)) (node (lf 6715326495144419672198) (lf 1614019) (lf 69826438291503) (lf 16644489270)) (node (lf 106113677861009) (lf 14430150867) (lf 139654890193120) (lf 106113677861009)) (node (lf 92919941079177) (lf 6241869907) (lf 3522871) (lf 92919941079177))))) (node (node (node (node (lf 9518817198302440767492) (lf 1044931881915957384) (lf 14967070931) (lf 3350935)) (node (lf 10805715081) (lf 93696104730989123407855654) (lf 108203214755541699262988326) (lf 3187075)) (node (lf 18143619751945) (lf 46734412161093) (lf 1657385143260479536) (lf 1572931)) (node (lf 11208532131) (lf 1744981) (lf 3252619) (lf 11208532131))) (node (node (lf 13221601413) (lf 11068532859376786243596) (lf 139103053717709) (lf 3391829)) (node (lf 46732801122323) (lf 11585104749883086422042) (lf 57731273269289) (lf 14362402902)) (node (lf 1269787) (lf 56630687899719) (lf 1859795) (lf 2031811)) (node (lf 55528894275589) (lf 990910679573217428) (lf 3457297) (lf 55528894275589))) (node (node (lf 40134925950981) (lf 26941189365801) (lf 12986944728738600517664) (lf 3440993)) (node (lf 117108525703317) (lf 16980025517) (lf 109412288176133265261609002) (lf 10469629980)) (node (lf 8117288054694580748428) (lf 1053962173398220994) (lf 16980599003) (lf 126458199326806)) (node (lf 8412526037914533249156) (lf 1777753) (lf 3391773) (lf 8412526037914533249156))) (node (node (lf 42334217674757) (lf 3959873587) (lf 13134568226422340206660) (lf 3539303)) (node (lf 47832446984211) (lf 106115691372703) (lf 139104127590605) (lf 16912842796)) (node (lf 1318945) (lf 1958095) (lf 17114718399) (lf 1318945)) (node (lf 127005875298467) (lf 136903762043033) (lf 3375413) (lf 127005875298467)))) (node (node (node (lf 1597573) (lf 32438613270563) (lf 16846119067) (lf 3342663)) (node (lf 1812127763) (lf 93696104730988573316399126) (lf 128108608413863) (lf 3383707)) (node (lf 84628054252196339615170568) (lf 55530236715013) (lf 974947) (lf 1695936)) (node (lf 1351717) (lf 12544200349672429731860) (lf 3449251) (lf 1351717))) (node (node (lf 73735) (lf 7449468971) (lf 53332690034775) (lf 3539285)) (node (lf 46730922074117) (lf 12953542829) (lf 7047028777) (lf 2064391)) (node (lf 50031738724379) (lf 1035941177349128326) (lf 8523800631) (lf 15301640264)) (node (lf 99517413499043) (lf 1761367) (lf 3277079) (lf 99517413499043))) (node (node (lf 40134926082057) (lf 3288703017) (lf 6913040483) (lf 3539297)) (node (lf 117108525670533) (lf 1135012671294636188) (lf 16846282987) (lf 16912711708)) (node (lf 2080595991) (lf 7315628109) (lf 2072827) (lf 16644833376)) (node (lf 25841275035683) (lf 53332287348809) (lf 3277089) (lf 25841275035683))) (node (node (lf 1433745) (lf 31339638464533) (lf 13134568226422339960868) (lf 3285391)) (node (lf 118207768879251) (lf 12953575601) (lf 1135037413527748780) (lf 16644472884)) (node (lf 53328528777233) (lf 6510223377) (lf 17114833089) (lf 53328528777233)) (node (lf 1384489) (lf 136904298930329) (lf 3506485) (lf 1384489)))) (node (node (node (lf 1597587) (lf 129204227498147) (lf 53332555816989) (lf 3457353)) (node (lf 10403111059) (lf 12282282134) (lf 1071984270166769830) (lf 3506559)) (node (lf 119307817394327) (lf 97926090784102505085681668) (lf 1007699) (lf 15302393956)) (node (lf 55528894275619) (lf 119311307530437) (lf 3383707) (lf 55528894275619))) (node (node (lf 1122439) (lf 11879702695) (lf 123710025195735) (lf 3473751)) (node (lf 46732801122309) (lf 16980074669) (lf 136904835899561) (lf 117657945423896)) (node (lf 1286173) (lf 99135754527527676485877768) (lf 16712016089) (lf 2031695)) (node (lf 125905692598437) (lf 119311441748167) (lf 3424537) (lf 125905692598437))) (node (node (lf 92919001325701) (lf 106114751783081) (lf 15504023779) (lf 3457381)) (node (lf 7822230220957683957892) (lf 69823216705591) (lf 7315742821) (lf 12886278184)) (node (lf 6375858207) (lf 15906611405) (lf 2089087) (lf 16913301604)) (node (lf 56628540203047) (lf 53332287332377) (lf 3375401) (lf 56628540203047))) (node (node (lf 1187857) (lf 1387137825643986964) (lf 1062977070778040516) (lf 3457393)) (node (lf 100615985488019) (lf 581699) (lf 7449927727) (lf 12214403126)) (node (lf 106113677910169) (lf 6107603027) (lf 16980582593) (lf 106113677910169)) (node (lf 89464347826474012186542088) (lf 1117015867454554264) (lf 3424567) (lf 89464347826474012186542088)))) (node (node (node (lf 78582687194285503361908741) (lf 24741897609229) (lf 53332555702301) (lf 3244363)) (node (lf 29138736029715) (lf 31339772715033) (lf 57731273498697) (lf 1572999)) (node (lf 972865490711134356) (lf 125908377182341) (lf 679987) (lf 17047224446)) (node (lf 29139809902597) (lf 121510599237829) (lf 3244303) (lf 29139809902597))) (node (node (lf 1122313) (lf 12819226791) (lf 1843297) (lf 3539291)) (node (lf 99516339626131) (lf 16980123829) (lf 136355080077480) (lf 100066027552796)) (node (lf 85837127537679366701088780) (lf 1925325) (lf 8523833403) (lf 117661971955796)) (node (lf 125906229502117) (lf 999917878962176150) (lf 3195163) (lf 125906229502117))) (node (node (lf 24740152582149) (lf 3691421747) (lf 15504007331) (lf 3408231)) (node (lf 30238247673875) (lf 69823216672799) (lf 7315693613) (lf 16644374568)) (node (lf 14966579355) (lf 909391) (lf 14093884496544902398014) (lf 2064632)) (node (lf 127004935774371) (lf 136903762043093) (lf 3309867) (lf 127004935774371))) (node (node (lf 5435957257) (lf 34638441930775) (lf 1062977070777794724) (lf 3359091)) (node (lf 7895918115861830975622) (lf 1630403) (lf 1076488969238724782) (lf 16912924726)) (node (lf 123705863905425) (lf 14698586323) (lf 139654889996480) (lf 123705863905425)) (node (lf 128104447402149) (lf 6376087579) (lf 3359035) (lf 128104447402149))))) (node (node (node (node (lf 1106053) (lf 1044931881915941000) (lf 16846151899) (lf 3547567)) (node (lf 11879456905) (lf 93696104730989123407855638) (lf 108203214782563847118569510) (lf 3219847)) (node (lf 31338296188937) (lf 55530505183301) (lf 1657385142991847472) (lf 1597632)) (node (lf 15235063971) (lf 46734814781461) (lf 3326211) (lf 15235063971))) (node (node (lf 11074183301) (lf 3288719399) (lf 121510330736797) (lf 3424597)) (node (lf 29139004497941) (lf 94905178124557991190806554) (lf 7047258185) (lf 15301927012)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 16779067602) (lf 2064451)) (node (lf 95119098552483) (lf 972894631594852500) (lf 3490065) (lf 95119098552483))) (node (node (lf 22541666230281) (lf 3288719405) (lf 12986944728738332016672) (lf 3473761)) (node (lf 99516071190661) (lf 16980025501) (lf 16040960235) (lf 117658213859356)) (node (lf 2214846487) (lf 1679437) (lf 16980598971) (lf 16644751446)) (node (lf 8412526040113556504708) (lf 53332287348821) (lf 3473693) (lf 8412526040113556504708))) (node (node (lf 42334217805837) (lf 3691405331) (lf 13134568226422340206628) (lf 3359083)) (node (lf 84023517438318590189256710) (lf 140200686117047) (lf 139104127590573) (lf 100067638165556)) (node (lf 53328528793629) (lf 6510223437) (lf 17114587327) (lf 53328528793629)) (node (lf 127005875364007) (lf 136904298930389) (lf 3391797) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 58827831877675) (lf 9224371956933029675162) (lf 3375433)) (node (lf 82814444134824463330082835) (lf 104465886920854) (lf 1071984270166999238) (lf 3408255)) (node (lf 84628054252200188107210760) (lf 55531042086981) (lf 974931) (lf 14228652116)) (node (lf 24741763391523) (lf 12544182333624451366932) (lf 3482023) (lf 24741763391523))) (node (node (lf 188423) (lf 4228243495) (lf 69825498701915) (lf 3359063)) (node (lf 46732801155093) (lf 12953542813) (lf 136904835916005) (lf 2064519)) (node (lf 10404368998033204142098) (lf 44535120453701) (lf 7986798679) (lf 2031688)) (node (lf 125905692565667) (lf 103367511432038939215151174) (lf 3326231) (lf 125905692565667))) (node (node (lf 79790579942186610048679940) (lf 3288702993) (lf 7181475939) (lf 3375461)) (node (lf 117110136283269) (lf 1564735) (lf 16040943787) (lf 139648446742556)) (node (lf 6375596059) (lf 100344827939109294114897932) (lf 16980484317) (lf 16913268832)) (node (lf 30239321546787) (lf 53332287348761) (lf 3359011) (lf 30239321546787))) (node (node (lf 1302663) (lf 1387139475112869924) (lf 128108474425541) (lf 3375473)) (node (lf 100615985504407) (lf 1581233) (lf 1957999) (lf 16912908340)) (node (lf 53328528744465) (lf 123159329751244) (lf 17114800353) (lf 53328528744465)) (node (lf 26940786663433) (lf 1117015867454570708) (lf 3522869) (lf 26940786663433)))) (node (node (node (lf 1597603) (lf 837765199746654370) (lf 51133398294557) (lf 3490121)) (node (lf 14161207443) (lf 104465886920854) (lf 1071983720075411622) (lf 3539327)) (node (lf 119307280507017) (lf 97926681079912863791333380) (lf 1007667) (lf 15436611686)) (node (lf 29140078370853) (lf 121510330785989) (lf 3211529) (lf 29140078370853))) (node (node (lf 1237127) (lf 12819243183) (lf 8265145767599913156766) (lf 3490135)) (node (lf 86321931657363) (lf 16980074653) (lf 136355080093924) (lf 16644243480)) (node (lf 18143888236565) (lf 99135754527527676485861384) (lf 16712007896) (lf 2031823)) (node (lf 99517145063557) (lf 119311441649815) (lf 3473689) (lf 99517145063557))) (node (node (lf 92919001391241) (lf 106114751766697) (lf 15772459235) (lf 3506533)) (node (lf 7822230220957885309060) (lf 69823216705583) (lf 7315742765) (lf 11274879016)) (node (lf 12819112095) (lf 663631) (lf 69827243663455) (lf 16644882534)) (node (lf 88859811084653856798556166) (lf 48933972287513) (lf 3424553) (lf 88859811084653856798556166))) (node (node (lf 5435957261) (lf 1387139475112755220) (lf 1062977070778040484) (lf 3482023)) (node (lf 118209782145171) (lf 680003) (lf 8523735087) (lf 116560447045686)) (node (lf 106113677893785) (lf 5704933395) (lf 16980385985) (lf 106113677893785)) (node (lf 89464347826477860678582280) (lf 1794139) (lf 3473719) (lf 89464347826477860678582280)))) (node (node (node (lf 10000343173) (lf 59926403915789) (lf 139103053766869) (lf 3342667)) (node (lf 46730922074131) (lf 31339638497305) (lf 57731273498665) (lf 1597575)) (node (lf 972861642219094152) (lf 954875284410613892) (lf 13651140118577370775602) (lf 14362894422)) (node (lf 55528894308389) (lf 119311307415701) (lf 3260687) (lf 55528894308389))) (node (node (lf 40133315338245) (lf 16040452263) (lf 53332690051105) (lf 3318163)) (node (lf 117108525670547) (lf 12953428125) (lf 1925227) (lf 12886179868)) (node (lf 10478164982626875818004) (lf 1794243) (lf 8255135803) (lf 16644735060)) (node (lf 125906229436549) (lf 972895731106496662) (lf 3244315) (lf 125906229436549))) (node (node (lf 24740957921293) (lf 3959857203) (lf 15772442787) (lf 3424615)) (node (lf 47830433718291) (lf 11732412989545260630046) (lf 7315497005) (lf 16912810024)) (node (lf 12819095703) (lf 1712335) (lf 14093884496544365527102) (lf 17047683198)) (node (lf 100617059377319) (lf 119311441764505) (lf 3457325) (lf 100617059377319))) (node (node (lf 3288604689) (lf 34638307581975) (lf 1892455) (lf 3539315)) (node (lf 7896026205551422750854) (lf 1728707) (lf 1144045712696787118) (lf 12886425658)) (node (lf 8265006124671624773776) (lf 14295916691) (lf 3162371) (lf 8265006124671624773776)) (node (lf 792726454291169416) (lf 104576584825608357357961242) (lf 3391803) (lf 792726454291169416))))) (node (node (node (node (lf 1204357) (lf 1400875) (lf 14967070875) (lf 3178821)) (node (lf 11879587985) (lf 93696104703966975552176150) (lf 128108608643271) (lf 3416479)) (node (lf 84628054144109948558278664) (lf 55531042054213) (lf 1657384043480219696) (lf 1572936)) (node (lf 15235113123) (lf 51132995510293) (lf 3350935) (lf 15235113123))) (node (node (lf 13221666949) (lf 4228259887) (lf 139103053717661) (lf 3473749)) (node (lf 46731190542357) (lf 1126004372998013082) (lf 7047258153) (lf 2031623)) (node (lf 32437539397651) (lf 98531217821735768159698950) (lf 8523800679) (lf 2064579)) (node (lf 99517145063587) (lf 990909030104334484) (lf 3490067) (lf 99517145063587))) (node (node (lf 40133852274697) (lf 3288719401) (lf 12986944727638820388896) (lf 3490145)) (node (lf 117108257235077) (lf 16979959965) (lf 15906726115) (lf 126454307012636)) (node (lf 4228128799) (lf 6241787981) (lf 16846119099) (lf 16913186902)) (node (lf 8412526040113757855876) (lf 48934106603593) (lf 3490077) (lf 8412526040113757855876))) (node (node (lf 9961593105864873607174) (lf 3959840803) (lf 107598382910851810972958756) (lf 3391851)) (node (lf 84023517546408279781031942) (lf 9371810785588751483038) (lf 1135037413930598572) (lf 12886376500)) (node (lf 53328528793625) (lf 6510223433) (lf 1148555359906676926) (lf 53328528793625)) (node (lf 6715398561535624495238) (lf 123709622493337) (lf 3424565) (lf 6715398561535624495238)))) (node (node (node (lf 1335431) (lf 58827831861283) (lf 1810525) (lf 3408201)) (node (lf 10134659219) (lf 12752183462) (lf 1071984270166999206) (lf 3441023)) (node (lf 84628054252200188107194376) (lf 46734412128261) (lf 974899) (lf 14362869846)) (node (lf 29139809902627) (lf 12544200348022960848916) (lf 3514795) (lf 29139809902627))) (node (node (lf 319495) (lf 7449468967) (lf 69825498701911) (lf 3408215)) (node (lf 29139004465157) (lf 16980123835) (lf 128108608659625) (lf 17046757502)) (node (lf 10404369013426501148690) (lf 40136939708425) (lf 7986798647) (lf 2064456)) (node (lf 125906229436579) (lf 103367511432038939215151126) (lf 3375385) (lf 125906229436579))) (node (node (lf 84122371432581) (lf 3288670225) (lf 6778806307) (lf 3391845)) (node (lf 6641530511650192507012) (lf 34638576148527) (lf 9224444023324234498218) (lf 98967321215016)) (node (lf 4228112407) (lf 14832738501) (lf 2072813) (lf 139653010145376)) (node (lf 30239724216359) (lf 48934106505241) (lf 3457315) (lf 30239724216359))) (node (node (lf 1433759) (lf 1387139475112869908) (lf 125909316706469) (lf 3408241)) (node (lf 118208171548823) (lf 1581217) (lf 8523735147) (lf 139650057355316)) (node (lf 10625473221738958618640) (lf 1728595) (lf 17114800321) (lf 10625473221738958618640)) (node (lf 89464347826477860678582308) (lf 1008925627905638552) (lf 3359031) (lf 89464347826477860678582308)))) (node (node (node (lf 873787397950718084) (lf 1417261) (lf 53332555767885) (lf 3539273)) (node (lf 945840594210685075) (lf 31339772813353) (lf 1908841) (lf 10469212167)) (node (lf 720660063086346376) (lf 125908377247941) (lf 811091) (lf 2031808)) (node (lf 24741763391493) (lf 121510330785941) (lf 3162383) (lf 24741763391493))) (node (node (lf 1368199) (lf 16040468655) (lf 9371954918371161129118) (lf 3539287)) (node (lf 99516071190675) (lf 12953493677) (lf 128108541542568) (lf 16912678936)) (node (lf 51129505521685) (lf 12175328519692063703106) (lf 8523833451) (lf 2064463)) (node (lf 125906229469349) (lf 122609976533143) (lf 3490073) (lf 125906229469349))) (node (node (lf 684626317392527492) (lf 97318390276241) (lf 15369789603) (lf 3539301)) (node (lf 1237015) (lf 69823216705567) (lf 59930565189677) (lf 117659019165736)) (node (lf 14966595743) (lf 647239) (lf 14093884496544902529118) (lf 16913317990)) (node (lf 96218610196643) (lf 53332287234073) (lf 3457321) (lf 96218610196643))) (node (node (lf 2214731785) (lf 12148048020) (lf 1044961022799544484) (lf 3506545)) (node (lf 118209782210711) (lf 811075) (lf 69826438324327) (lf 117659958689846)) (node (lf 106113677893777) (lf 5839151123) (lf 16711950529) (lf 106113677893777)) (node (lf 89464347826477860678565896) (lf 6376104027) (lf 3506487) (lf 89464347826477860678565896)))) (node (node (node (lf 11074084997) (lf 11068262641749675245580) (lf 121510733455517) (lf 3440973)) (node (lf 29139004465171) (lf 11585104751532957909034) (lf 7047274569) (lf 1695879)) (node (lf 972865490711134344) (lf 1026932878448541828) (lf 2056419) (lf 15033172035)) (node (lf 29140078338053) (lf 121510330671253) (lf 3293455) (lf 29140078338053))) (node (node (lf 22541666164741) (lf 16040583343) (lf 53332689952801) (lf 3375457)) (node (lf 117110136283283) (lf 16980123821) (lf 7449960547) (lf 10469531676)) (node (lf 10478164980977407000588) (lf 1925315) (lf 17114833147) (lf 16913170516)) (node (lf 8412526040113757855906) (lf 999917878962077846) (lf 3277083) (lf 8412526040113757855906))) (node (node (lf 42334217707533) (lf 3557187619) (lf 1876069) (lf 3457383)) (node (lf 30238650343447) (lf 106115691405495) (lf 59930162339885) (lf 12886310956)) (node (lf 14966579351) (lf 1695943) (lf 14093884494345342271550) (lf 17047715966)) (node (lf 127005338443943) (lf 136904298930391) (lf 3522861) (lf 127005338443943))) (node (node (lf 82209907429036952849055752) (lf 65425170161703) (lf 108203214782563847118798918) (lf 3252619)) (node (lf 1253401) (lf 1859779) (lf 7449976881) (lf 16644522042)) (node (lf 1335331) (lf 14698602707) (lf 3195139) (lf 1335331)) (node (lf 1044931881915957412) (lf 14967087323) (lf 3522875) (lf 1044931881915957412))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173e33a86728b9b19d432f45a78cea184a261c68b09850ff634583fc83031a2c0c0451d8cfa1472261c6650985169633484c28b47199c26143fd8c720ff22cfc63b07f90d3630f834c830317340c0459b8b9e0602046c5a7011901fe2d1807e8b2f169403f40678b3e019a2c4c59700cd16162cd80668037162400d40038b0a000a196c3cb06591f8e016884889f7002c3fe443787a220b21e4c3c91115074e29781d2881b0dec206436d84c61f8a0eac02f03a90c56178831486270bc4189404d80560132193c031064d0c96018832481cf00b407340e5805a039218ec2f906390166019805880af00cc02b435d86ba0db207dc03501f503f601a80fc81f300d407c436386c613ea0f3c03703cd07a601b81e886c30d8421b431f85f20c7a27ec36309f910d61b0843488730d8421c432985f60ca2195c2fb06551fbe1b087ee911f13c4446c44b0901222e1b880e1075d16762ce80668c03156428182470aae140c0a9824f05bb180416e457f8afe000a444c05103f917fe3b4846a8bf718142ff42358d1617ea043c0870469221e22b8188910b1464232488381ea0a42440c51904e119ee345867a90ff04b4151487d88520ee2000c12d0002084243dc0f705211ed63da826e870b0e141c4466b80921722196c441065a0eb22e4c06702de165c34185c88c031804033459d8cd6167243cc25b10051966345865890ef09c42eb81ee870b145c1c2846890eb03ac1dd487386e20e2a438c36306be124a3e6c291051e03b43e6486f83ba0a3a436c4ed0ab1100620083ff077121ae06b829490d30b8c170807090cf00dc01c849290cb096c3be47b384b21eca431c50d07152186229848c90bf035c21483ba90bb06e423a457d8d0615f4001485b81b6042a42cc3bd077e0dfc21b4857884e18761d383a906f20fc219bc61d066d21561e980ad10a1214e0ce84a703ed214608785e504dd213e12d8286881b107420647b986d20cca11dc293052208ec3dc428d851a07e413b484d8c86111a329c03b031607f21e3c371078e0c1c1c6865308c5212e289838a9093037c06d8582908f0674422c25b04e1203e183880e908709c43dac51b0715175e3da85d6908307240fa483f83b21e8a41ec0e10a620a1241dc323090520e60b484468b6716cc340864310570f5c415481187ae20422dcc6810b6516462c885b88b33166403348378ec6183a41ac5e5021d20ce1918831889611fa3b5c76b04e516362c685d6905f078414745d58d021752416c0a7102120ae1b38446905303d4149461b8c360cda413c79d1035209608785d70cea16d2407c44b08c514fe2a0853f0a3e12344078490904703c41de4131860e12942354093812604c2410c0b1103f106440d481d88d2145c1c6481b87a20c1c1c848198eba15cc38d481781e20a4240ac2cd051d20460b4881090270f54408c04b021d203e11e84fc901b12bc23a480b815a0e32167c1d9051d05660e782cf050504c60ac81308b6f19242db480984ba1df23fcc453095e1fe23fec7fd0372080423a847706a2008418e480789560d9c199480581e20a4a401c52f03a20a0a400c1d1094607ca316c0ad04e9071e345862c837f06fc00481c68c03167433586008fff12cc0dc82008ffb06e418d8476886710cc1bf83b88ff703b403847f9835211d2344c6890d16178a3fbc4cb0a491fd606383a48fe713c4217855c8fe30dac28347ef82b6101c21b47ed86e20eba2afc1c903c21d542258527090115762af85090ab91fae29d829e8fd3143c28a855a8fcf1bac0ce87508fcb08f411b82028c4b1a0431247db84aa1f6a3f1c52b05a60a123f0c4f10a01186622b84748b8f186419b458f8b1e171a3efc1b704ed1f76169871a8fb706940fe47d9884e0de41d145878b5a0cdc2c3861c8faf10bc2ad47d58f7e1c423e9c5730d6d1f46101818304091f3e16f82908f9b077403847cb8f060e323e4c78304e51f1e22984728b871a1c2e147c588a611da3e1c1d905251f062f682708f7f15c438c47bd84e21dac23446538ca619d431347bb83ba0b8414a4235846a1ee60aa80708f6f094c0ee82028f6b16342f445dd8cea17723d9c25300e11ec6283846b0f5f19bc327c6870c9d1eb61bd83a28b5316a42ddc6850b751e7622386238f3a188a328c6810ca11eae37386ed0ae61baa3d4c5570f4f1e5431f45ef8bde1a2c2d747a580ce0cdc2cc86850c311e8e147829302ba03ea3d0c523072611da323c6490c8d11c6299847107491e7e1f485348f3b1a1c320479b86f20ef23ccc7950cd91976340865c8bf316442fc4797863611e23cac68b0d111e4e32e86810d1d1e462a285248cb3196424045938b2618b41d7478f88a6123a3c6c68f0be71a042f9478b8e5e15cc38347898d1e18c634086308f0f0dec29245ed8b2217b23c2c379077117962f286870b611e0e31485ea8cf719ec28e47818a5e120428c82868eff182c2d0c0670b0e16823bec19504d91dee180838c8ef3067413646298b1e18a23bbc25d04dd1dd632687738d1619623b8c68b0bdd1dbe0a0813d00c2049c09285838006019c2bf86850b31160600185830b011db6232876b8bd21da633a86528ecf096c13747658d0e188a2f3c003066e160433f861a8b17162c2f347638d0e179219fc33f002d074e0e984f309011d861b2841b088d10ae209842b0885) (ReplayFast.packedGroup 6 0xc1c234434d8822105c19b42a58cee191c223421d89de171a108c4ad08a615a429f8491091a14940f181e509fa0e0417e84c5037a11d20f9c4530b4e173c283850509a213b4239848d03770c041908330815714a43eb405b8a4e13c42ac400180b61cfc35b80010e0101fe308867080cf02b414d82710bd216340258801015a0a6c13885eb0bd216dc309858d05360f4c02f804b0956204c0f9880702ce073c334403f89520c1c40e401b814e0ae436540018eb61c642b785770e9a006c3d582b90002029c365401b8ebe0a6c39b87250d5600fc2f8801b0ec6202201fc0ad07a60b4c29d852b04c60a6c40182830eae0724397804b09560d9c393875308a612b4247849109da0c842ac88070c221a3a00dc0ad04c60a6c169853b0d460f4c29585f10bee1dc42f987630bfa1d942db83870d1e09c402f855b0ab2063c0cd8431085a13bc343807f087a17ba000c71904c60a6c2b7875f05a614ec35185770e9a0f4c29587370e4a1aac000806706da0a0c06d81cd0e5e12ac1b380ab0f2a156c2ac842d09de006c01f818d89ba018a055c3d3053616bc02f818c80cf092c39b87250d5617d42fb85f30b9e16dc347805f0ab61564277806309ba0d9428384ab0e5d000638c85770e9a0f4c2b7875f05a614ec295826305361cdc39286ab0dc60004401836d05061d5c06d81cd0e5e012c0dd84ab06ce0cd4306860f0b4e1e543b280ab0ab610f41c8400184c60a6c169853b0d460f4c29585f70ee217cc2db83870d1e017c2ad843100ce16742ed85bf0001016e02d86fd0ae61bfa02dc21d0e2e016c169856b0eb9065e005868280b71ad439986a70e7a1c8438b856b0aea1d743a5812d00b6050616086c8825b0afc370407f80ce16742ed85bf042204b41524063885a10c43d2405f808a05b4087405b87a614ec295829b04c6029c0b48419070e0504084867f021d006e14d836d01b60f4c01f867d032e006a01fc24b008a05b41b5810f0b6a01fc02f805b0bcd006e14d836d01be19f42d0803f066e0d9420b8063061e006c1a6471d8e5a1c1602584ab03ed1a26255872c870f10640b4829b0d460f4c29585af0c4218fc1c387610886111c2f9842d0d1e1564277843106d61e92343c29b021e042402287e2843b1a7438e870504390926124805d04450e1e1e9843b053605a4343421d8ae6142410e871f0e1a0e1c38345ef86ea0e2a1c3c263053614ec35180ad0a560f4c02584ab06ce17bc06f80e1070e200c31c871503921c9c38984e5095a114c23a848f031613b413886890ab11c9e0ce830704e220dc19a438780960f4c34c85f50be60e1c2d3868f02da201c2ac84f10cd11c76382871c8e3f15cc2b4871a8e3b1c7410e46af802a004c0058604843b0a6c13185730a1215a438686990e061c2436f83d30e36092c295853b0d461c7c1c3883d10060db414180db039a1c1c02584ab06ce1abc055858d0b9e01fc0fb821d0a0d02ae1b383d30c8a16d43488447102615642088417015613bc2f343878bea17dc2d385b70c8e0e1c383471f84c60a6c29d86a30a56092c38487030d32059c0b685a10e3e20f4401836d0cfa19a408081970e0e12ac40381f70e47176430b471f84961c2438185f50be6173c347855b0ab210b421f84ef066e137428384ab0e0d1c7616187aa8e0b15cc2b487dc8d5f012c14d836d01be0f4c33e866901561aba260c5a9021d000629d85f10be617f434782a10fd6156c2ac83fb09820002357c10f0b52201a351c52b039e13d4141878d0ab11a762b986b08ce702b413741bb86020c1c3a984ad03761f122d4c5a70b6903961b287a48117022c09685a901c90e1e1e9804b09560d9c4098335070e111a21bc16908320f4c33984368cfb0b4c295826305360db433e82828d17012c4034687814e043c084803f008a1a1c20c844707220d54178867d10c60a0a343c71f0e621d3c33e865e8d0b012c1eb88068cfb073c33e4683802a004c30f45098ae615c4388414184c616bc2d88771046a170c14185090282073402e876e8d0308242c1467f808a00fc1318771046a0a0c284867d839a1f8a2f7c10b0bde0db233ac0a70ae615c43838711083205a4408867386ce16e442645d58496141a121c5070baa19c20c6c04b0ba618340c68333066a0bcc1ab83090fc6073c12181f4831b07340c681f28cd30d5c3bf83268ccf12b4229847708ea19961a8831c8b2f01741b485968cbf14ac141450984c6073c10482830a120a7a324c4550a4918f612f82610b010d4e1a98351074d18ee12d82848c73096c141463585f20e9a1e4c5310791005e35680168c3f1aa431a46058d36187a301c6a30c091036357860286bf150c20643438d3e0d0a17dc03905f50ca61af832886570d7c195432786ae0c9a192c35706490c9e1798326864b0bcc19243438d3a0d0a00ac0150685002e00583428027004c1a140178e4e005a31ac723002d187e38280168c0b1c7400b46038e52005a19ec33d002d0bee17d801685fb0bf400b42f985f2005a17fc2ff002d000e30180028b5b180c2d640678c7a019a2e8c67f0ba1171e34285c68aff1a142bf45898d0616222ecc6050bb1177e30285de80371a0400d46118d0218422d1c6870b4517f634385fc811b192404645978c92165a30ac6490c69184e32486148b4b19d42d2459b8cea166a03fc67500fd)) (q (ReplayFast.packedGroup 6 0x112c26c83050fc21ebc23148f38a721e92478c61701321f02477c42f00c619a4182833091db1e9c22248eb8d1a1a4c348864f0c26173c23483350a0a062c01d824103f923a622c852491cf008408e48e5883a0e8a471c5390aad03961b580e491c303841e6883d0a360eba46fc0a510211dfe0ce877e91bb0ebc28980aa87630c841d845bf8822105c2df48db80520c7246cc367095614123bcc25b0ef1035623f86610cba185434783ad0a2622ca068c0d1000e035246bc41911ab0dc41c583ad0eca18ba469c5d70e0909260568248918312840e884f1050e230424048d182d20422467c2bb0df923362b986fc9197114c24848c98a821492461c3db0f091f2e0d182708a3b14742bb871884930a740ce82490a32145c3e5827084930674124451d8e9a10640b483d3014e230c3ab84ad0a39230e461874d07a6125c464875309661cbc36e829d0dda1c642b782b70ebe1b8c278824b054923263a6858f883205a41e980a70b1d230e3a6841902d20f4c05388c30a39231e13888c58bd616dc323810910be110a461c74d09661cbc21b86dc8a3b1cbc28e8752918317342fa48bf874622f6013831e917714542ac47fb90d20a3c14881e50ff522e62ab88b78f32140245ac5b90c8522ce294842f0aad1f8e29481c70f2a0eb43f1855691630a6c45248af87a20e4421f83030f4922b6248848d03cf08f40f348ab8c2a17da332c67f0cca11da3d4c7a9088122a62d38626914f0a6c37848a585a6098c341878d1079228e13182d310061e3433e48538256214a450c3750719227e0a28151088522760a2810a91371134231415984c60562168c26301be0b4244cc61b0d7f113c2c046978d2e1afc3d2487f8a360dd443f489785a6156244ac2e505210b4616882848ffb20943fe84d90b8d0cde26c84d308c20cdc0018375013a0e32449c739002a002c009801691230c0423c488b84ba19ca435c2db05b21662431c16b088d0876283821d06d61662393c2bb0e4d105617e82ff0a490ff61b2841708810fde1b9812b082a0fdc1fe485585ea0bc41c643f786e60fdc1c5485386e6104421683fc862b16242cc86070afe0dd41c5838d06920c520a4c1470292156a424c35b06b2155a400c53b0862200210ec5070a060d9410e48278a760b5427a85588ffb2094235830d0b8d1f5e00084bf8dba006c36d408d89da123a00dc5730da50006000875b011a006c39f42a582d210641b382a4803712fc00d824b0d471b8c15b87188b1f1cbc28ec367104d006e38c86b7003615dc3a683d30a3a1d4c15c86cb02d2106439784ab06ce111c32285cf0a0a13c43ab84ad03e5147635b85770e9a0f4c253851d0e5e012c1838367066a183c3b2864f0d4514760cc82b70dc5023604684bf8ebe08b62b78718811b1c6437686b70e7e15dc3a6808d04961b8c14e872f086e084615e86ca811b15dc3a687010dda097435b873f015a0a7413783d30a760974056829d0e6e1c9435585e30bd617a42f687950b6e184c314858d0b9e017c046872f009612ac409880703ea1f5c116860b064d023621f853b06e214a4341842f071614742ab82d705aa105c25f87a48003000410886ff0ffa02322c3c5cf0bd104f627885270aad0236375825d0d6a1cf4056829d0e661a9c39087170aea1d2c1e982bf058209bc37086c90bd6092c0b484190b6e163c31486470ec2042409e838b087e04940938371011a039c26a8586906f0424416c0d705252096269844d08c910fe1b98411071508b60b385a1045a13d4282843f0ab9200616b855a8ffb0aec38b46758f32140a108c2110ae61c32108c0010d3a19d4108424988d2195c32a85ed0c5209c428d880a811b065414e862d0bd217742f58249044608840328061011903660b38108811b02b412e820b0412083430d83370b0216841ba812701b20232357c70b0d5d1f7638883df0e1d1a8e1ea803e8ceb15cc37886750df903de07b83bc8ceb15cc351824b0cea1b7a351c25d0e3e14ec28483d30ae602b414e87dd0d46125c25687070e2a012c1b384f10a0a19b433c87950bb2164402d81f502160b340e4886a8fbb09742b980ad053a1f74351c713033a09c42f4858d0d46214a3f1c32109da12323eec25d0a120f4c2b980ad053a1f743518854831b13540c646758a120f4c2b9829d058e19d435e47dd84ba1c7c29d85090ae60a7413785e90fae1c5438384ab06ce07ca3ebc5e90b9e178c3ca84a109e2149c282843f0aad1f162e685e88f630a7441288528eff112c24e84648edf193c307474f8332119207dc28f0526057404780fa8e530c1c19a42118ae61bf42b980010d3a1bc438f87ab0a76084439447318f5e140a07bc0f706c20ee2394c71f0ae61c5427884a10a120f4c383836705860b1436f86bd049605a420c82a5854a1412108c50907a61c7c2b982110e1e0dc4294842f0e6202ac166829101ae0ebc394862e8e6314241b885730d1a1ca63b283b30e4f0b1435e43b387a6029c20c838a84230ecc10846a380961c1a1d9c57303160b0c2a786df0cfe066438942118a1215cc38384ab04221c4c183853f05861b7a108c5730d361c2c22984ad042214d41d9854b0a491a1e12586de8d0714ec055467f88a612b423a467d8a76016a2edc48d092208f427e45bf814602cc2f345b58aae1e241d6453f8496136c1b387b0870f) (ReplayFast.packedGroup 6 0x261a02bc06b00ae1eda332c66503c2261a43dc86910f601c2332c665130f1c54496c5730ead080604280570401199649b845312a613ec04a89510cc92456010820491db0a744c648eb81fe22f64ad884d8ae61b723cec1a109b625aa394c2eb05291b4612c805104091b3e49b837907b612cc258832b0b4b230c07b833907fe24d445e83a081ab0354230c6eb05321be206ac0ff071e15cc06a423388961a4447585cd130d07a60f486e505361b3a0f4c299053a1b4206ac97b0dd902ee24f84f101a900761c780bb036a118438984b304ee002400e8915004e081423b823308a607a2230c38f045a1c6c38386190e021694258853507861c642b8871106ce1c9c0b486750e1a24dc387842f08c2111233ac16908321e74053881e8c330ac438c45a58de208b438d853b0e2a112c27885270d360cac38384a505a6016c34885cd1066259438781c90e3215c4284893107ae0d9c386830711d502ee38c822d071e1c6c383850905861b7c33a8245049a02ec30281a70a9e0ac439387010c321bc4169853b02d20f5c29587090d321c0c26d84610ec2242c03184ef041a11342ac85a50d21118631f86430f2a184439440bb8e0e14241b383d7045a1c6c378852b071e02ec38984a509b6154415887270e0205a429d82d308c21c3405f89350e1e10bc47680aa88c305a41eb841908c2213233ac707045a0e3c28483670e361bc429586750c0a02ec38984a509b6141c33686710f2a184439482b10e011ca6252836707ae1bc429587090d321c0c29d82d30cfa209c40086830ab2156c38a870f09de12c449b88ef0e1a011c39440bb871e1c1c1b383d70ae208b438d869b096606dc05d82770a6a1af42a782b1017e023c048867f0e021c341f7832b0e2a14ec20c83c109e210a43d446758a56069c2a782b10e0214ec16986750c331c4c25986188ceb129426d892d0cea1c5427684b1133b116c0ed848e8ccb114c332483f802220fa4cdc38101ea0f024a9c9530a690da61b484449077126c225883a93330c1418585e682bb0a4c0ae828e92f725ec35b44618ca2189418380a708c122a618383671152206a4cbc2c70dbd26561f28710869f136c0d0876b12d509ae25283070c4a1944230826b02610c7e1be8277034e06d417e400f874a0e8c1a7831e801b0034002800f0c09264e01a8037052502ee05d8276840707fc00f820284af095c02881b10409264629183a6931f0df404783a68adb15b42b78710931b1bb42b986e693171f544c4c577131123360f0848f051e0a4c0ae88cc931315cc3a64987839225924c2c5690e31260e1698682930300ec102497f8e3e1c624bec869051d20b6416810692f70a6437d49798e1a25de2b9873e92eb0b4c33e497387460e8405f82f892e314243a64033806600dc101496f8a5621ac2cc896d8862156a4b5c44b093211924b4c52901c20b4c145878d015503ce01b87390dda0a6437d81d903ba005c43480f292cf1c6c2b9875e845b15a4116438f871e1bc2079c0f300e10a2e13182d305151f4e3e986b092cb112c24c8480871f1b9c14c86b081e703cc14842f585ea0bc41c7496383c60a4a4b0c059023d257e08d801d023d2576245832a910b2214139495b8da60a7435849598da6255e14b86f0923b0f54254891c8387001c00881c2810b07fc04282008ac707843f2828f0962158c0f0823f10ce2556248887180720ca2433c1e112a9158e0f084b1121e219c1944095851e08fc2b18293012a25543fbc7f709f91f960f08829096214d44a988710fca07844a6c955129a12424aac459051e158c27e495383c22534487495188a606e40d482fb0921253e18384a50a0a19bc3b2864f103921c6258853503c221c44a6c3b5052521c601981e1096221c448784910a3e116c149828f082a057411f805100e123fe47f8440929712c429a45b58a26155a06ac3230a520f2c21780d50a22145c2da49498e6a13842718196928f012c1eb810e928b0674130809b04e111861c6851708c50cde230833706e60e324a1c413085a110a4a0c367088122662268898927f0964129886900e203b414a493d81e20f743cd4881813209ca303c413085a11022bec3a107460c0404c888108d10c4e2be8607062505de2e8858482e305dc0b8807080f701e403d850680ef01ec03b844492771c0437f49399006074428c8480926f0f6c29a493586f20f6c1d14583839e07342c14933831611da498c37907b6230c3cd890902be0e8c497c3ff06c119d633a855880ff141c03f8334925b016c27886749257030c1d4476f8ede0cc2494c4b30a69249e0ba80c30235249625685349247103c1d149218b3216142bf863d013609ba48fc88504d92476183824892370e4c2924919894213cc282491789ea13bc3d24915803a00941004913804200a4100491186ce127c3f0490f8962124a466c563047e0b9a454c8a906690cb6323832d0711159607883bf0aca0a42418c4990a4e13c4418488f8932223a419c52909e220ca380c8cd0e01243622b847708ea138c18e490b86ce1112484c3bd0772057c04780f891bb17dc2f986150d1e2372483c3bf10b2058443d49058cfe236e46d84729207009c19c831e9203105c18183fd11ff188c1c448f38a6e23ca47ec371075923ee198847f0ee6183247cc379074123de278805b0aba14dc03148f586ce))) (q (q (ReplayFast.packedGroup 6 0x94e41487350d52187c0dc897d0427096444441078e6a1aa40f08453095e041c4148057091e187c4a884fd1226131423d41bb8e661a9c390871701fe1cb41b384a5066e10a42178745037611f40f083570dfe094c37082550425094e26d81a1086210b4252836707ae097412b83b30a02141c27a824d11de018c3078253060a193c2278466876719e433785ed0c9e09cc232846b0136113c4cc42578a76136c277844d104a0834261864c84a7136c0d084a50c2e183c2f6864f04e62094235809b1331084e217874501fe0d9c25284290376078441483d70aa60aac37f825d04a6187c167845b034a1f6c16682e1031200ec103821309fa1254190847e84a7078439a86a904ae25f20ddc45f0e6a1aa43aa832b096a269c4cd80570dc209540dd81d904a6187a19bc72d094a0d9c22f8553066e1a442e685cf07661d5425a84f10176269c2af85050e8a1b84120882903750ece1eb84a50d26184c1b386471216041419a83070e7a0ccc190830102d21b243548717087603fc2bc8857017a0ecc065861e87670784167883f08b60b841bc87f709290cde39684a506ce0f5c39a86a90e2e0cdc370825505561bfc29d825d027a1d540f083b3059a21a42ae868309da1d1441482570c3e116c0d287db092a062401d8321040e11fe199860d046a1faa1d9c2ab0dfe14ec09e882f0ea90e36056830707190cde39684a506ce1c5c4d3875503c20cdc37f835785be0a3a19bc3d708760d5c19b890a86af097426d81a1094a03fc32586410c8617b4327826b04e611ac39e8099014a0c043ad88570d910cde38b8169065f1b24160875a85d722dc2ae425783622222119c2bf0eb506ee10181ff034a187a0b0c0330dd5041e16781a9010a21a2079c4af1195034614e86ea806723b44c6803311d501b6461806d07fe03da036c93707b60de446180f707421014236878680830f6c1bc804103760e82020c3db06f224d407b8903074100ce3f280d1131a1e2c06a843b0aa603cc0198161134601041ed86cf006a1a7c01c806d10b101064bc802f0176127c278852706ce0f5c13c80ad04ae215445e844b11ea0c1c020881b04660e3447d87e10a0a144c1ba835709a608942ab834d00c610c421e85ad008e039c19a85a9020d095e24f84f106ce0f5c31385a70ed2173c2828241117a112c18382ea82c300cc079802f0f1602ec24f84f10a4e03444c6836707ae035421d8553001a1c0c38487130e1e112c367870d015a0c1c11981610482095c31385a70ed20bae19a865308d1095e183838d0a26205402d40418cde19c43b2864f0c2201041354161815a14144a7866f0ce2068c0c98765066e09aa019c78b093e13c4068898d06ce035425989a5126e20a401982570e1a02b417582410a0a20540b042eb83fe080c0d4860482c3127c278852707ae19b433c866f0ee61e542c887650ab21574288851308fe0e2c1c6832f087a20b2019c03500661a6a079c78b01a2263406a80f302c212cc4d2882905d6095c01a80338e5200ca175c0d501a21e2c4c680f302c2269441484b3126e127c1b383d70876154c2bd870d015a199430281a91219095e25985730f6e095c17f828f05d6080a12bc4b309f6005a0b0c16109e2149c01a869b0d4a0a543e78965059a1c0432e868f0cf9058648d80bb093e13c4293836707ae10ec2a983b312ca1c3c32d86610d9e193c309870d0082203a079c78b093e13c429380d101aa18843b987950902144440a855881a31e2c1b380d5039200dc0f081d906561f9429384f1093e095c25989a501e6034431086270ee61e542e784810fc2112428884d10aae2174214899b0c0903464c680f30e3203fc06a82570aa610ec3c58037134a1b3c4bc80ad09661f9424f81e1065607640ee81c906ce0f5c332860501ea266c1c082910fde058404b82e7056a0342332c4f10a4e06e433284810ee619b43f0850509a2090448a847a8ccb112428b877b08ed196632c863e81e7035412b8553087600dc4d286cf12f2078419585730e7203ca12bc91b0fca03543c580370392263412b83b3894a0d9c1eb843b0aa6149c27889a312ca196c33087730eca193c309866d0fc2010436789768083112c25280ad060e215447d8335103a00c41ab804084af26343c584a501aa078401b81c906ce0f5c21d85530e061a6438487150a4e13c44d289650d9e196c330870d0eca193c30980ad060e203c19a881d008301040c9833684a7095c43d40f381fe03542598057134a15cc3f284f10a4e199412981c901e61444289853b09021c0432d82ad0eca0ecc36540f381aa269407f84b300ae094c0ec81c90ae61f9427885270cca10ec2a986d101e6005c034899b070210a41b08557080a1a4429285cd08921202368c1b90da221ea129c4b30ae620a43db801704a61ffa3dbc2cf03520bac0ff425380a221ea02bc7b703ba094c02b801f03fd1f964c389a50fca03524d2c0d501fe2694438899e934b1e2c4d2870f135702ec38a49a98ae61d1a4d3c4db0f3a1ebc3f049a58ae61d5c4d1c573134302ec3a3499f896207844aac493012a1e8e4c987a28ccb1e2c252866512371c4c45ec5730ea519964c688ed01fe199445e490588a612342ed833b098a24121f7c45307de0ca424685db0996131448d84728ccb1e2c24f849701aa19944cf81e108a625524cfc78b093e) (ReplayFast.packedGroup 6 0x1ca41d989310d760c8405288110b521a2a1d9c6cf03d61e2c02583d700820a740c6836707de1ca41ed86690a1e15cc3a9819d0e3a1c941bc840f06ce0f5c21d83830aa6142c405842501ee12f4190868b0c2e183c30885d90c9e190c38284690882093c123830507651ca6367829d0a52143c3a384270d8a1c76052816910a10fbe0f586690a1e0fbc1ed893511f2026418083350c2e17b442343ef8a5226a2020c5530a5614a40f586cf0f160d9c1eb843b031a19a414e850f0de21c3c389871906f20f6c0ce8041081e109c35e80a502d2231a020c50f008223c449a418d87de1d6c1f78717053a1cb402584ab057e1b840ca824b03190fbe36785290a4e0fbc38a87290e1d0fbe36785290a4e1c7201bc453095a249449b878507de00dc2484729895a24da38ec92d095a24dc4d446cf8a4e1c74367892d0e5225e438e4729853a1ca438e8453095a21241e987350d9e154c48283210ae61a2c3974735815a1434287873490931c74367857712e21c72423c271033a22f2394c6cf0e3a15cc39487528d9f1c7429385530e2a1c3442386cf0e25211e3ea84ad08a61c34056829d0a1a143c1e98707120a012c19088070e6b185c30785ed0eca1cd238ec29d0a1e1cf405688470dc2065413885e90b1a1c72416c50b10591c76125871c908f1d6c15f8716907f129c23248338e961d6c418c5750e2d20b626d84a70e9d20763ad82af0e2d0636287818d03ed202e1a0841d08491bd620285248d771bec37a84270d7517962f282708d431cf436484270eb50d1e221834708890ece216843100c60ecc35584270d41109639f86cb084a107c4494735901609c418089328c17182c39a47af89621e7a385c42f11b9182e305870a8e73095c3d785008c1715cc39c436b86d6218a001c0030c15203e1f189288fff074444747f78a2604f2238c0c90f3e09dc23881af037a0df417e4181889e06023f2c10b0bca0a2a3e2c19504e90a060e8828082af098c0ab47b7852e2192132c26501b60a1a3c3c6750e1d1e1649b88708eff0f7c438428982621294328867106ce14020a7c14f02110a06144850f05011dee0f1828e8ef3179408447318a521ba2395c9570dcd1ca648e872e8ca7129c329877e8dff1dcc3ca8831027a0c8443e46d190be156a11bc23709f91b3e48e87068d8702b435a46a58e0a0d9c12146698cd2129436c469f90e2125234bc37910e119d6388870713561c6a334c4a709561caa332c3e310e1197e02487b882af0b4c32f411986c201a40ab80590231198604e85ee8cbb093c12380628ca713c43984601860e14f22f0c55b0462155a2d5c765108508e61c0887481cf16742d580e683130574147818904720b9a2ebc19b031e160207cc7e91005001e1bc87851212057c007800701f1120e24e84828b5b17e432b4483889614bc0e8828b0f8a120a046c1c90119165e29184728b13015408b453f86e614fa29ec1990a790d6e1e8835a8b0712c44a944eb852e1de2273c4e7067613aa2afc8490c010c5642a831485eb0bd4457406784b6019a29fc51310fd0a961ea82a48a7b12ac29f42f185e226621adc4a511510d561ad891681cb0d54072402f805e160a264c53111c1130e297893888ff0f4448043f78a5623021acc53d07ed018e1ac806288cf14ec4b443f387aa19d2189c2f106250ece361869686bb05ac2cb423b932608ea19bc29d12890cae25789508653091c48c4319893220ca145c297108d096629e885284af126c40742538a560a2a00ec0ff00390946018866881a3034436d41978e6a065a0ddc03712b9068e01c832a831b175c1364171810601620b0c0e1079a2342083c2411301041618581a308d1035639e83790e8900ce225849b08c9008e019871700461bfc044c2af0eb5008e019816101aa034436d81bb0ea2008c3a286a90e5a0ca405d875500a307840794023804614ec019816101aa034436d81bb0ea21c5c2a980ff020e1d54129852709e204f40e481d90d2a1a4c34885ed0bf6184c32385cd0b9e014439683d706ce127c48587e109020414268844911220cd2028c25d031606e430f80f507020a4416682a10246220404b402382c200cc06a80d10db606ec3a886a90e2e154c07f8429085e1d14083825303b2008c0dc8256804700cc06886db01aa058438b81bb0ea210bc3a280ff0aa6041c12981dd0e6a1aa443d803301a21b6c06a81610e2e06ec3a8842f0e8a03fc2a9810704a607640e4875509e2149c21884290e661a9c390807304b2014410284970e5a0d9c011844909021dcc32e866d0d1e1f8428288270b1217840c68250804703fc2a980d50066058439a8429085e1d1406886db03761d4438b8259020e094c0ec8051040a1aa44ae899b0c3e1cb41b3849700e607243aa84f10a4e1ccc353872100460de418d852508f2134426487e10cda1dcc3ca8481104e11440318345032e150c3ad40238066034436d80d50876058438b81bb0ea210bc3a280ff0aa6041c12981d90852096402882050d5225744cd861f0e5a0d9c1eb807303ba1d5429387350e661a9c390873d07e60ee41b7837f066e11e418080230632202c1ae81970c42189404484bd0f2a190c0b18171104e111c364841b00c50cde4a4875a80a31aa402882578656266c30f42538eaa097412982cf0352115c16681890cfa081c34a85fb0fd5)) (q (ReplayFast.packedGroup 6 0x18140388525018e01cc027836f02420ebc0b181c70c7e10aa0c0c25d0a760d9c0ce86990e061c24207841d084615244a087a90d5e18fc325864309da13d42778459046a1e542f68611099e12544008273040e072404f80af054606042bf812b05e2215c2cc45df8e0e1c4c3e683010a7a265a09cc6b90e1e14d438383cb124a1c4c2178497056a1af40ce82b306ce1b7c34384db0a0e19e433b85df0c8e088c4a081391215143e38b823f0a6a125c37386d30d321c0c38480ff0e1a1b1c37e8847124a1c4c383830707a20d9c01f850f0c1e1904346870f066a2004413842f0092242c22084190b91211e11f823a8d8f1c5c11f823b124a0acc3d9423b84761e1a360c6c701761b0235cc6b9108d143e078850f03760a4a287c0f10a1d216639883a30c3b107430e42fb81e2020c2878963016e031417d485780920cd2215c34708561e9211dc0f10346143a041c0f1023a046c041823a8eef1ddc37e4853885e0eba423c0f103461e6a0dac0b111ad05f60aa817d05cd069e0d381b50c0918d617e86348aab14442aa8480847f1c6c11f87110e2a1c5c1f1870f01761c1a3dac7630eca1ed240dc53b10d91db620c80b110e516fe229871286d305ac1b4444388860d1c20885c6878310bc47e438586c20f0201fc3070c9e1d940ce8469070a00fc226844f0b7d0e16183864f0eca0e1440d423f90a6211c0f0823f052603a4088876d04ed211e423871690ab02dc062861e803f007c42a4847908e0fa433283e3078620dc38d870f0e221c3438386bd0e2610bc1b88419060e0d9c47f485580d20162429c853047e1c5a11bc4910926116411b423f83c21994258823e90a71dec38b86e7108e0fa41e1871b0e1e1c44386870710931af42178371016210641c586250c862502423c3e90cca185636987110e1a1c1c38c82c70dbe20dc3008712865b0dc434686930eca18541964837895a2412418c0b50182005a3fac0b50182180a3bdc3e30e2d1db60d381b50c3d1cc62a088e88ddf006c39886ee8eaf00ec08b421184221b8a359c4d109ca1a1c283448b86361fd201bc4dd00ca088a00dc03709161a2c00d457780a6003a1c3c77b0c3d006e01b801b0d6a1d7424582e90a561be429488170e890cae0bc817300e100de245856f0ae600dc3af85270ead00de00d848b0ade15cc01b86b3065500de245876d006e15bc2b98577070d1dbe1d28021001d1d3607887ce870f14d4258849700361d7c36e86b70ea61d34397852b033a0d9c37d86b901e21cfc287838707a20c1c190876e8edb15bc2b9832b86561d7a01bc01b0ade15cc2bb8925006e1ace1f186b6806f249425686b3006e1db2405c1b90352187a3fdc11b024203bc02a80708917122c38b47e7818202d430f47cd884e24aa0bec06b02f91ef632486d8891726142454759809e0482245c48b0e871c6c29586f0810f014c4af811d010e00940fe450b8962068a03cc07900c508fe2488493051e08fc433448b89161c5a1c3c50b09520e1a245c48b0e311ae63a18936891715c424546b38d7214a4359448b89161c54293871a89171d643bf83e301e214d4245850e8f671b4c4bc89710e0e1c4c30086de8eff1c3c294871a8e8724f4245c48b10091a8635085270a521d0a3b6c66512091d6600d86b0806f24941f480368e6b220c30f472988a614921ecc3d90db223e238ec3010f8d1b6618d83170686004c00a82f88daf1d74345c56b0eb500e622b852480371a2c3ad801b0d161d742b580388d9f023c06740398d161c5a01ac03500720ef2350c6a10eb11aee22981b308ed1a8629687488d1708b400d89668cd3138c357461d88461aba003c379000e0ef2305c60b0f651796305893e8b53182c43d450f8c16241a286c60b0ff5002e305800a8027182c00940158c16005227dc60b10d1021e3058086884b182c3e6423b8c1608ea038c60b00e10fbe3b6826c8767091c12840418df614c43a3401b803601043ad4201895e0802020c01b1062006c38b8041014a0502020c01b0e961c5c29586f90a4e010436d872d04d2143c011826f0bd616dc1d9816902810ece134802307ae1d540f08836871b042442f890a804f0e8401383a2820f10742118196803714ac00d86fb003614ac1f7401b8a4e006c3ab8527003615cc38a401b8766010429480ff00360f7c3bf899f0dad006e08384b100360ecc2a980ff0656160c0f0857b00ae2532195c5290e8d041e00d80410db9006e07f83b3003612c40f084250ae60f0c134850d0a1e1c34056832b0b0620a427682010e221c4c3838023094a0c1c1b3838d0c56189c2f685a70b9e09c419a85050316041a195c5290ae61c3a100c453065613ec100442587b61e144aa401b8082006a1f7c5730de10ece29389870082252c00d86dc831b12c425686d8808309a40c680410fce14a43a286cf07060a74287872d07660f643a583ef0d4202942f2881087df14a436780410e5a1d141d983d90e960d9c1e1818d00961d6c3a884a704d21f9c38b829d01fe0fbc416812c87df143c32b86550bda184c138833501320c0430e43b38a521b3c020872d0eb606343a884a704d21f9c1c180d50e8a0a7428783b3081e1a8421080a50e9609c41eb816911890ece285850f07420e8c04c83010f7901064c580ff0aa614ac367878b009606341c1829d08760f5c1b3804107de) (q (ReplayFast.packedGroup 6 0x2564369840f05ce17ac3238707054f10bc1e58940836b1c3c43884850ce9061e25687c709c219a208cc04f12b203e4387842f0e2e1b4c37881870e26046437e86830d2a17b4275418792b21b4c378832505021c5208cc25b064a1c5408c85e305cd046629187710f2a18e42ae81c909da1a7a07cc13b0e2e1b4c02786f104760de40da86e701f20b3416986fd0a8a046404c80b9018e18143c8818108ae061c38a8713054e120c3f78321118504661bc86d3126a0e9420e84230d5e0f0408c871306021c1c159853d0dbd04661bc848b0232181207cc6d3009e08ec09d8717036a1cac37383790de20ecc04c80b9018e181407c86fd0a760f142f184eb04ea1c4c0c581950dbe139422e40f986f21e440c084570e2a1c4c07c861887671b4c11d813b07661c5a22ec67f064a1c5208cc0eb023208e21e2c7710f2a1b4431d43b3809e06d439586e706f20ecc37843c188ba1e421d9c32510b21c52173c2b305cd0a064388484836b03242a8893481f31dc407c885f0501060622d8790827715ec386813b0e1e10bc38b83b3009e1bc416986fd05621b9c36982d905b603fc0c08715036a1c4c36984a70e1a1c3c1e286990e061c24383887106ce0c1c01f83c10c1e190419a866b121506d6386870f078a013c15886e7090a0c840da84a2890b12b422981e70bb6138433f4181878a10bc0e884a1030218843b684a282771c5c1d9804f0de20b4c37e82b10dce1b4c39582d905b608ec2428707085a10a438686fd0da61bc434c87030e120f441b385cd0e2a04ec38984ad00120c842d386450b8a17a431385548b9b0f4412d86fd0d321c0c384847d03a2068c1df80d7050e17c42fb85c30ec61d94323855580ea128a242c70d0e2e0ecc02786f105a61bf415886e70da6121438a87070a1e1c3436986990e061c241e884ab06ce16b43208645007e17bc389448583a21214383418189e20602242c4a1090a143e20c84a3856a1af2242c36707a213c43d485ad0a2219621d9c3b30af50c962aa832487671c5c38686d3009e1bc411d83b309461b9c2fa842f0e1e14d415884970dfa121438a892505861eca242c42903a213c4287867d04a61a4406b85cd077e0c8424245f588320ac437e853b0ab61a4c32387070b5b0f444a044c389e21fcc25086950d2217e42e684c289471c341d984190e2e1b4c02786f10d321c0c38489590162128c21885550e2a1c1c1e8836702761854389816b095a002419085a70bea17a43138639108a16b40cd802e8c33178c14546158e2a1c3436986990e061c241e883670276111c38986450bdf12b400483210b4d128e38b804f09450ece35e83b30e4e1b9a1d9c04f0e2e0ecc251c5ef0e0e1c341e889590da61bc434c87030e120c941b3871509461c4c256845300120c842d385f50d2218e4046855c89470d9c25583d1007e0c1c2f8860f0c821a3419a863b12820ff42ae8049028a128a1d9c7070e1a0f444ac86d30de21a6438187090aaa0d9c38a813b0e2612b400483210b4e17d434883b28b4f12ac2d385cf06621acc38e43b388a612b43788639056a072437e881b091d04ee1b384ab07a210bc218803f060e04ec3078331049e0eca2f7c717009e1bc4369870d12b21c1c1e886990e061c2419284ab12161c5431f86410ee21e5401f86390aba1c4c0e484ed095a1e3a2efc55d0ab614e41aa45ad814617ba2aac50f0aaa1454401455589e2128402d850f0f26130a2a6c53b02ae1e342ad403f87a200fa287c5f30d1e17d42e681d10942155402d413b87a204ea251c41106a912264388008864b21e427885f30d1e157209dc4a7007e0c1c1b3860f0cde0cd42828331009213d4278825080eb10640588325071616f42c2837502d604bc22380750275110e0e8888c850722ec14142fb8a7624ea11dc2fb0e2208ec1e1804f0de21c3435e871707c619943878707085e0f0437383ef085e106419687190d0610ae15886fc87df0b4c30c86fc87831c1c38686d30de21db405881b50c560c8c2f687150516002438943258162210c1c583750bad08ee11d82fb87d21c5a11dc711009e08ec4ac86e7058a1c6211dc23b0da508fe24684930892072423185ad0c7108ee38c8717009e0f8c378866501fe08ec16286e684771c1c387870d0d321c0c38481330786185438a823f04750026256800885cf1df436f400380060c920f3c491091a060c0f3423f85b20b6c21781d10646128c1e08633038e169c2e6863f0cbe12142e4886b09ee110a11dc32310f222ac1e0400988a622b424880090306199a07cc7710f2a03e2027c04f0e35003e00780290749013e11f804f0e2e252c11d41818ee61e542408511027905f63fb83ae82c7031c302415d818e187a027c04f0e2104e628a851107dd013e2bd8717047e013c16281390d7a1c3420c870704760f441b3892505f61c4c3878307085e0dc447f4139858a264c0648551056209dc1d483a300520df417e818302ba0a3c173817d00d60164090404f8af61b9c3698717047e14d424b850f0d721c3c2178847124a1c4c3838871033a0f2c09c86fd04ba177c35e8163009e15340c041638d2a1a4c2f6864704e6250409b890a809f14ec2178801104e1a0c2ab82cd09de0a44147804f01d2078c29080270c09013e29a870707961a6c34c87030e120a4414780d701d203b40f281e30912) (ReplayFast.packedGroup 6 0xe4e0ce81f6871b0e4c2cb400787b624dc494850b000d0d163bc876686870f5c1c6402d913e00b2098c6230721004e0d0813080170d0c009800a829f051c0a741978e421a9c3998197068a1e921ccc08708d1099e133820b0fd50d9646d84748667067c13a40f781c20f3421780f685f3164c31f41098a76049421887e9054103de385883d02121322021c5210a82150c021403586f20f6c2a2879108a6068c01a8421066501b625283d7014a01b413a80470bd617a4323876912161d84412806280db20d413a406586f201b201ac379006a068c032879b118603dc04783ff0a8e23e4013852508ae0be2199c379086619241ec408d8a560232000c01b00010cb619683a2805700c4015833286b71e543b8853b0da20db2196c3a1004e02f417c432587b6001a18ac3db06f216920aec0b902b90c4e01482f8850b0e84236852480871b641d0402f808600ba141c0c70eb105261f183eb0dde013200ac74701e21ada005c00b002a10520a2c1450292145414241cf8f2a1dc427a81cf05050bae29582ea859f14bc167403f895200fa17bc49f0e710bae169854c809f0f6c027408785ee2262002c005010d0b9e24c89a6859f127422142818a4e1ffa135c52d1075083e25786ba836b05e42c4419b803618ea0abc01b0c7104ce12d867281cf0b3c39a408d8ee21e540ab808d0ab100b601680e682131e243f440e5870203d41dd401986ce0fca000c57b000203940268711061e1c3435883d3015a1c5c135820f0dfa0c3c16a82d700321b4c358870d02121c4c0d08996821304cc37e82d30de20b341e980ad1116178c2f582350f2a16dc3148647021206d200cc6fd04ba1c3435883d3015a1a64384819b0d7a1ddc0b488510bd618a400c426b8e220c3c358870d07a602b415a820f8d7a05a420c87b50c820c4a000c0e5059a0134388830f0e1a1ac41e980ad041e106435e87170c5a178c2f585e90f2a16dc3b480010da60ad437e82d30de2042438982e709b6265a084c6fd0a7612cc1358715027a10f408480d7052109ae22988cc800301343868711041e106435e82b50001083e38880e5009a0c3c38686b107a602b40b586410d1a18b42f185eb046a18a418a8133050206d61e9866107220e2c34c87030e12209c16b870706ce0c24223816d0b320bd42dd857f041e14fa0c3c79d0e2903960268711061e0bac358870d07a602b438b80e5082e10440da86fd1116178c2f587950b6e061a0dac50f01c9066e0ca899681cb0f4c05686990e061c243da85b10c821a34072862b0bda19cc3b3851504be1fa43788559086209ac27a86d3033606d218ac6bd02d20c4e22383670e0d0c3e358826900450bae3868711009a1ac4056862d0bd6191c2f187950c52039420c86bd082e0f4c21f85b7030e0a02173c1310e0d0a0615a86fc830f1a64381853b0ab6061c21e810f008e1c1a072c3d3087e1a6438187090716144c2ad8559086213d427780e50e0e111c0b682f484d702ac2ac805b0e1e13b42c18714847f17a42c6823a830f15640c3855a84771c14383422380ee04320dac05f1241063e20b8365088d061e218835483031ed4320416b8ec616aa00cc019015a0674022804b031e0c5209dc539085a156a026c04d0e350466258845b023100be024802e809b1c442bd804d00c204ec38787170f5e19d20b1c37b11c904ee026806107ba013c38b41358d821b12059c6f701761bca027c04f06f2230c3cd892902be0d8419c841d00f322fc47c404d8af60134386404f8a1614d2026c71700c2013c38487030d32013403c894b0dce1c5415882c30e4e13c437e86df0a760b4c131805b0d2a1a3434985fb0eca191c3f582a10412082c1068125024e04ac07280b307a21c1a059c4190f52111c0b5813500c616141c8830f0b0101360308717009e03fc1e183e30cca1c3c383842f009a1b9c15887270dfa10641f7832d0d05013638388490e0e1c0c38481eb056a0b1c37e86df05a619d425888370e26136c026407980c21c5c4a5871509e21a64381804f0a6a24a438384970e260d9c39c844b134e134c26c86df058e1af420c80b110420d6c31086270c4a1dcc2e7864303a6141403c85ac809b10bc1b38371060e23fc20884a508fe0bac27684ef091a08fc2e3844904d616541e384630c8619c405986551216141c309807d009a0cd2094c7830721028e05188a0809f013c378411983b61242030c71100c215ea032c9350346230c1de815f125d018609d823b00c2019437380c901f315441d1406580c203e438b804f0de204ec11d806505a61bf408c818110b202e40b1411981f21e1a032c9590e1e1b4c3788065023202e4063860503021bf434186950bda13ac140871282331bc4369895910b2019638784c30e29018607c870f02761c5c02786f10476018437380c905621e7c0da82770dfa125c38982c30aa2062c16986830dbe0ea434684db0602193c235406182760df41bd836f01f21c3c21787170da6013c37883830476256408c82d305b60b6437e82e70132030c06383990d7a18140bf8787030e1c4c14585e90bda17743b485cf094e067434c87030e120acc36f868709b6088c10e850708d604e403280610826167c094836706250b9e37882d30dfa096c4ac870f0da606d4389819d094e0c941d4830105660b9c36f85e909b617fa192c6f104b6))))) (q (q (q (ReplayFast.packedGroup 6 0x9ae22d80dc83c3078406e424f88fa12da123c4ad01b908fe25780dc847712c406e423788fa0d8a116c49501b9088e24980dc83ff123c06e41f5892203720f7c48d01b9073e22c80dc838b114c06e41c388fa12d20d1c47d034506ee23e84b883570a6c3f2419382da088a054c0a90f95003600686ad0ae61aa20c4c39b073e04820acc2d100be0564128868482cf006c0c4416586ce181c153842f083611141b4816506aa059c28241138656044c3dd41898ad215cc026418786f20f741d1410985b2073a081c419107103764c38754817f0b5c08440358876006c00180bf0e31000e0f5895b09b6129c001874f0cae17640ca86b1049608ea001c43b09b6129c12581eb12b61ac40ca85190e2e1c6400185d30bc618fc326818703ee09c4235871b0002026401a810306020f12001c1c7049607ac4ad86b1032a08fc225844f0a2e14640f5895b0d62065400d86990e0609c404c80a9006a02b42b4870d0e3624d4036870f07520f3421783010a7a0ebc1d680dd0005060e229880c81d70e0407583bc82fb14ec15087eb024a049c34040f992be2582019c26b0eea00ca066c529038e1e540be406d8876154c000870703561c3c05d871510e214cc2bd806d0e26114c2ed84e1071a1cc2036c43b0aa606ac43885330e0e1c3c2bd86b1020217e42c885ed00ca0f0c036826d04ea097405284a30df901b605d87150aa60194358801b0d321c240c5819d03261b4c06686f104b603dc07082db05b20a1c086806c819b078411b81fe80cb0c3c4bf40618092093c0fa40118ae215a429a84ad0966018403286d3090a004443840658e0e060c38d87110e2a068c05d89310e1d0186388871b0e0e1c540d180bb00ca1c3a021c2d306b500b629d889680231c4438381830d620f5c38d83db06f2012c00882790a560a6c03089310dfa0c8440386170c221644321802d0d7a0ad42bd402d902205a404c8923105500461ed837900221c4c22980430a49004637881830d621c1c025871107ae0f6c1bc83ab0d36117c18a8321100e185c30786110bda16442ec864f0c8600b437380f90af614d400880cd0562154424381bb031225ca016c6b1009612ac0f583d70e1206744ad8337072615f4123824f081e00b408580350e3106fe0ca81ee808715ec2a48042835f15c42b48000835b10ec2bd406185a610ec13c80ff12620f6c1bc832100c106ae1ed83df00010436023816d0219069e05281608003000438d401d803a229c369418381060f1a07cc7bf0e22020c358869b0e321c7c07c837906fa1c3c2a883a90306069c37841838f4609dc0c18312834f22c421540f981f21c62062c24f048e1e92041c0c50f7e1c642b4804d0efe1d0c1f18082818b02dc06286050f7e1c6438f8553009a149c3bf87430e2a078c40241a586f214920a6c2d7054205342ad417784ba068413640cf932211e205fc569009901861ad860d0d0900d605680a50e1a109c35e40118e2e00d43898011017e1b9c00d8025019e02e40618605035a0b2c2b8856900c21c7a067c0350e26004436980bf0dce02640c586b112b609d42f585e90b6e163438381af0d7a20443ea4035802202fc373801b004a117c0df81c312fe154c01a87bf009900d606782c70e31004600887bf0e2d004605f86e7006a069400d87110022030c02682cb0ad21c5a008c011006a069436f81a90e2602fc37380990316061c38d830f02ed061e116871682ef09d42f487690e2e12c40c3401180221c5a036c17703a9004605f86e7003600d40d28099031600440c1806d04ea17a43b486df03521c4c3c28119030d01b649b806d0186069c165406d8f460e3a01ac0bf0dce0094302808f017200d41c78717045a0a4c38d81fb061e265429a40358e321c5c0128605006a06cc15986fd0e2602fc373818b013209d42f18795017a1af405c86b100361a64381871f0a12209c0b4806d0e0d00d638b80bf004a181405e81c50592026405f86e7031609d42f586470b6e17b405e86bd01721ac4048808f0e0e1c7c2848569020206ac38780350de108ae16a829f045615620d7c0250316030c05e86b10c0a1c140d68686834f15a40d341ab82d20f5c0b0890b0e1e10a41ed83ba834f15c402641858a3e15042a186d90d5e108c271804308e614cc38b40fb84e6194428c883e817f009405f8605030a03ec1cb87190846107446486ae81f7062c06481a7004a02fc30281af0356060c0c286df0e321b4c343871309b61ac438b834b114e15c407d871106f20f6c1d083010a7a1c1a1a5c34b07b2195a1a5c4a712d611ac38a8301069613b4281867907b3176411d434b892a21c41a4c3db11f1069e05f81a6831b1dcc3b884f1094207443c041678aae157411388f282030f3421785290756192c31b870710e20a9c1b380bb12161c540b3816d031a04041d7418d8d2a195c30b86990e06144c28b83f90aae13b41aa834906960f6419a846300961c4c0c6886087b3125c25285bf09190406217864b079a1c1c48580bb0e2a05b40b382a706ce0eac43885290d2a185c34c870301ae038408086f105220b342ef83d90692114c19a84a50e250f6634a86170aba177c2768349091a125c19a43c7809a006c37343c5926a0ea438783c3085e242c38343c18dc215cc36f41bd837a06bc17e43b383060a3a0a8c151033505ee0bd832b0099) (ReplayFast.packedGroup 6 0x3423f802d01d203b421080b7022a040440580330c3e070c3e84033820200b4074800d10161d443a280ed0842062c23f81b10dc2070c26d8203039200ca05bc3f308a600340908025005a03b421080e908fe040430f80b70fa10406067856f08fe15cc4d0875e816f187c0d481c2805b1eec1958055023e00b40c2802d112a1d743a280bb08fd00b61e1805507d200b40464055801a07e402a83f9052900b63dd832b022e15bc23f802d0e7602ec3a0402d8f9e24ec3e181b508fe040405b84190736026429d802d064610bc46a4101881a02ec3fa40b7826a1b32016c419001a00940c5847f0c061d2405b849f005a1ba2006c00d0ad615bc3ad400d836a0034067c9890309003600680cf03ba0cac080811108fe105c2b980bb0e59105e00680cf03ba0cac080811108fe062605d872e822326a43a2410181e2115c20a40cf882e0fcc0fe400d85d20624006847f102e04040ee81d9052203a40768115022210841028533058e1d6c2a780cf038508de39680bb0e8906260468185809e1d6a080c417052a04540fe40cf8202033c0c48479030a154428f8455065a08dc2b3418587fe0612067c0cf084911fe174839e87931bb437180130e7d033e0dc831b019d0bf61be82fc86ef175c1f240e386ee038c1d743b187921ada13ec1c904fa0ec4111447d82ca10e448544778562233a239c1e106ad11c600d884e882b0fe44378414836b20643af40b7816e03a40da440d818202d4206446d8fc21e6433e4469824e04ac21d406d80da21c222cc0c9001e09da223c195053a092c223410b814a042a223c7050e461a12059c1af0dcd00b612e801b016209cc2f185eb0ee61e54314838b0a2e13c4240802d00b6072440a80b282fb008c21b4035806a05f20b2c03502c9031601a80c4887700d42f34399806a0e62017c035005d021e01a808685bb00d416e4439806a172203ac03500e90bc601a82f0869b00d41a64435806a25ba219c03511ed0bd601a82f4843b00d410e440b806a1e92204c0350ff9100e01a85c687e300d42d043ed806a16721f5c0350b310f9e01a861a87cb00d42c243e18d861cf21efc05103c220a443841af8ae606ba1c3c29101d20e1a0c0c3d5016209a41b38419004606040814361904e20041b38331066a0124128435b89a22442085c29d00fb092c0ca88d30f8901162ec8591008a042c08780d700fa2104149435588061bd21a3c40908161492122c4f3048a141203cc37900f10d16295835a862715bc189422b8a7608aa0a6c53b0299051614c8344807f051c0a24003800600fa084c52b021103de29880f686870f5c21941a7853a237a0bdc299034d01862558060821b0f5c086401389b6004a016c52b005904ce14c813280d701ac0bd432d887615e2163c43b07d909d621d83f084df10ec1b04185887610d20b3c43b087105861f0845882030f9c22c408d87d61162036c3df08b101961f28458809f15d422c400380061cca026c57102cd00d601a8736800315c400040358e6615cc38440038e6e14243998737087600062b985690af6116438d8717003601340328001006a151449d804f030a1c4c0bb80030bd21b4c3b4879d00d901de169808c80db01b41b1404f88b2006c0268717000200d42a2893b132e013a01ac4590e361c5c00d804d00ca000401a893b04ba14ec027842700ee0de41ed87d9065a004404c871304de178c37f844680ef1ac4032870f00da004438982c70dbe11a40bb404f80ca1c6c35886bd014a05a403b83db009e1c1c38786f10176040418a8591128e1b4a03bc6b102d2029412e80650e061a6438d826f0bd616dc32380770e1e0de40b040778036029412e826f0bc61e5440085eb0c8e05a429d83cd085e22cc4288943068e01dc1aa41618d620d0c383404f87b61c3c080859102c100d638b871b0036013422c82b30dbe0ad435e806d0036013435884590e361c5c032800100221c4c01a81a10da609d4027870e84eb029413a84698bda04020a7c14f12d9118e1e2866505a902563d1809505ad0a36064827682f305e416541b58f7606d419583f9051a045a22ec2d50cca002222dc37d037a1e8222cc9710e9505f6133817c88af015408f43f380aa0fe41f94453865605e417083f2888f09ac2924443834624f221ec25d04d906fe12581be8867011c3dc411387b624dc285879a801b0034089442b801a11c20bdc00d02f506f600681bc865b0034196431f801a0c7a212c00d0c690cae006832a884700343fd4421801a182a20bc00d0bc9105600685a88597003416542ff801a0bfa19ec00d06790cfe006833e85fb003417e43f9801a13ea1f9c00d084901c6006807087df07141238476862714cc1894385814a23420c1c82301e20f841c240dd83060372046c08d01b90f664ce80dc80a3014406e41198232037209ac47d0269079e0f380dc878f122406e43c5906e0372004c00901b90eb639880dc873f20bc06e439b88fa1a821c3c38701b90e5e39480dc841f083c06e43938d3e03721c7c7af01b90d8e4a580dc8403080406e434b90ce0372079c0f301b90cde33380dc812b025406e43158ac60372189c5db01b90c3e3e380dc85af243c06e42d5924a0372168c7e301b90b2e28680dc859319fc06e41f383e60372143c7f901b907960f280dc83bf077c06e41db83b603720f1c1e301b9)) (q (ReplayFast.packedGroup 6 0x35c3b7836f06f21d1c21783cb05f20a9a021c04d036a1e2c4bc83e9010207ac38c89890192117c0b3801b01fe06ec049893b01de0eac1bc83bb002a1bec14b84eb0086178a077c7190e4a1aac254819d08be006c1f48747134210bc1e580ef09d600b437d809902f2046c09080d70ede0dbc1d780ed8c66071c31885cf0c7e1a3c0b2409383761e2c04081b5009a1c644c480c901261d1c07681bc81df0f2c2f185eb0bd21e5432385cf02c903b61b384a9033a07ac26d80ed040d024e026878b01021c644c48367019212a43a686fb012606f2076c3cb085e0d9c33c866f0cee17b4327864704d20a9c2228519026e09ca049c093040d03264bc83e9019215cc3c5897907d203244c481b50ea60b5405d81a30e8e0de4461879b01d603bc245826f080a00e400b40c98e32004438940938b0e1eda040c9790102024c0268718812715cc36e838f07d226240c48747101e044c0fd80ef01f102061f480ff0f5607e406482bb0dba0c7c494857705de048200fc0c908b20bbc090811b038203b400f828c80b3030c1d480c302ea249c09087ad004201640408143055a024a0fdc1fb118509de06181ba821f063c0dd407b82da01ec087422780a21a5c1cb40378496065401b42259276067421e41bb83761b220a8c1510a060894113815680db15b4032806d078901a61de83bf06fe01a41374275838a0b5418981d9059109ae1eb85b3021d09a6232883f094a1b520e0c00d042609dc16582e905de0ecc3ac81c084c704ec21685e105b902861ba80a10715095600c8706837706ec35e421384261a8a121c82b116a251a0e1c9890e31007600e81f88067070c0194233856600ca10bc2170d0d08c63ed8032845f095401941c1842e070210ac217042906c60d88032831f0af40194173856e00ca04ec09d10b5054e1a581f480df01bc0b9842282a308bc1188156823f054c0a8411d91ce0472047c11f011e0482030c8d900c2197421c818e845315cc35a4213858600ca107c69d0d69081e26d85d482df0d9c1f680630816172c485860702dd080e28382290a0108060278716824709ac17f4119833212a41258367024501063978367075621c408c842f0aa60f2c10080410df60e0c1b883c50ea6129418388ff08321b2c101864f05720af41e4420388321b2c1e5862f0c1e1fb41d8833501ae05d4418875684030c540c4c56f131206243af41b3836600ca0fdc50b126d07e604186b083c7098c16987ea83bb0f7c0f0820083b313140f741c38966095410781b3040a008419b41bd855600ca0b3c06902ce03e6137833907fe01e2034c06902e6057c07c41bb8ae61b2a0d4c2bf0065065e26b84df0805060e21688e282ef10441c441718eb60d8c36e411d823605c408e40e78a460de41be837b037a11d423c86d906360cfc43881bb03c6039c44341618bda193c4424155849a1fc20a6c9790e79050613480d10d6904d623086b482230b041628110825b0004373412389b6090c38240fd874e03f41d4411783be07f208ac0250df1044637380010e2d01de29d807681fb0de413a40ed86fa0de407e40e7899a08b2048c3dd077501ae2e883e4806b152c1cb403387821b8a013c247061d009604287170d161b6c03580250e2e02443ad82bf0eb61d7435a804f006a0b0437080ed0e7a1bac0ec86b50d920294157893b004e00cc291837d06f61d4430f880b12921e5a013c6e10dd61b2435a80a5127600cc3a8854b0d921ad401180ed0e7a13c4375801b039215442a78027092e07ec39683d701761d14073831b08f2112424082910cc6035c2c88384804f009c4058525052211bc4c7402788f60c6c14880e704ea009a076c0ed0eb50406157893a81db15ac375872d009e1ad43ae8181028102460428717004a01ac35a828f0eb6013c01ac6eb05be24ec172875d0eb6008c04886950bda17ec09682df12760b943ae83f900e60b343ad86a70e42050412e80a5066600d2074c5530659009e01386cf0745024616682e50cfa1d72042c0b70e2d009638b86db03c201ac119872d010a03a43a884e7012203b44148379075a041c274835106a60e84149828f082a0ed417282e109fa08b413582ff004a084a076c1e101da1314263839281db139c08384e906a20a4c4c787a281d31b6c1cf86db00d602143a8809104661b8435a80b708e624ec172875d07f201cc16687510dd6006c12e875b01da03a42f140ed8dd605dc011804e81d314ec11a8795053e0a84115814d0ab2156c103820d024613b421483fb06be065c2a081cf099d02160f0839f047e0f7c1fc880b0109024603586db04661b84239893b01221bac05bc2bb0eb5024639e825d03420f843b5801280e31354205406b8db6003438b405582560494205400580aa00343bd800d00aa03c43e180b70c0a024437380530036047c40b800502aa07740f080710346159403540b7801a015441481e10702068c3bd882281230034041871680ab0034387403384ba0d3a006c0330ae600343974033801a1cb2016c25d04e50036006818b08fe068c016844301e21d343dd80550f8624ec195811f022e0f0c1f181610132009439086a70e7a21543f3861f01ce1bac3648895082a02444cd82cd05c6006c12e84190eba01cc0c1842904e614ec1fa85e30bd608d43ca8629054215841c8812509ee13e4181840a805b) (ReplayFast.packedGroup 6 0x1ada0a8c0170fa501ee39e83d301fe1eac1f086a70e4204ec011816f0342136c08a802502ee178c2f585e90ee21e542db86290ed2173c21f846500f6054420485110869043600086dc81b701540f1406b84ca036c0ea810d00d5062627b85a2830f0f0c1ee88530e8905fe065861e82f31adc397804b07ae05bc14581ab0bd6038430987470d0a0c84192411783a2112c12d84a7033a0a2c43b85e30bd21dcc3b482cf09fe20fa007c3dd001e15dc03781210842045c19541778f56045409a83e1108905d600b811482e31d6c07c811082c3213436d413b822204c607c801f0eb502d606080b50c3d042e36d87ab02161cb204ec63702c218ba033c3d3009604c4033809d06ed022e09d808a805f00bc0fb416f92361d420b3c3950f79057e3a884a50e5904b60f784c5062504ae00b875a824f0b4c024411d8b16194448f40f183ca0852029c3830e8a03541ee80f1023a0e9201ec2d30a76178c2f585e9046a1da40f182a104ce014c1048127024a04ac178846b09be08641cc812d007a0d720aec1a101621f2440f415985761eaa096c3eb0816065c44d40118ae60042088c0830e2d03be13b81868107004438c407f848e076401340658f2a071c00d80e1085e0f3403283af09da16d2032c1c70ee2038421780f701de11c200ec3d70096067425380a502d2069c3d882430b6216e420d864f0c86209432e890a802304b438f81110e1a0074008854b07b60194383870f0176091c0e2845b0a49007638f81110e1a1424383801d01761c3c1ed8159049e14d200ec50903f2020c38f807f0e1e21c40ae86d3012a1bc400e815e812b078404a415d80fe1c3c383815d0e2501fe0fc85090e0e0f5c1b38713094a084c26d81110e1a0de41ed83630da6085c025807f06020d241d6861c82c7058c082415f914a11da0aec1f9079e084c38f850906ce10bc07286770c8e242c0b4872682b30444386870701761c3c0fd811302be041419c841d00f1033606685ae82af0ef40af810482630f54025889d1025044608886e700021c62088c11102620e0c38c8157036e153c06e415781061c6415887d68263056438987d504aa07e2088c97f02ae07e438383d5042605740b38713096606dc3ef80990faa0d9c088854f0e4e11ec20c8057060204c20b3c4db04ae193432887730ce20c6448887dc82bb13c410989290e26136c17b83670fa90566393871882af1b4c109821709e21c1c24f81f90e321424152872682970f5c0ac40c1818206ea065c0cb037505260ba81ba8287109c0dd413d856a06ea09bc2ad0375047e16081ba82370ae40dd40b5816a06ea05ec0bd037504462a981ac820b154c13741038aa613f207cc56b036903be13f827c800b00140ee40eb848e09d2072c4a7040d038e1b9817680af0f4c08140518a62038a006c00d00ad00160028051075621c2069c0af013e10ea064c32b07ba057421140bf88320f4408580b10496065400d825d005a178c2f585e9046a1e5412c86470bba173c05f822b043a0dac01b84d502dd022e0a5808a81870294059c1110375028e34484ab0f15024e07a8379068e0d5404b839d01c902363c5872c8103107c0dd406182f20a0c165405985a60d1202ac20b041a10ea029c44d09ae1192024c29f0542082402a4015802a15bc38c85690029010e00d852b0dc9007e2b781b4802f15bc00ac01f070600540d7857301061eaa00ac1b50386007c00a801700861b74300872e8087012438c804300c1012602c87ab0342136c27882890e5d005e0da87190e4a1aac0e1801f002a01643d5801b00920204225849909e2023429a850b0e5e01341e88367060e0bdc07584d309b2024c01d8053066a005c306860f02fe1e543b2864f0306028c082843a812708bc00d8383012606c40fe81c912ca196c10887651041024e00b823103ae0cac211818f01a502361f1804c81031c64034c04100c31d1c1f1836280931b7439286ab038606d400f801500b21eac39780030cb6012437d828100e901260e181b5003e005402c87ab0d561c9436e872f0006183c253830707a20d9c19883210d1a19bc32087190036012402683e301e201a2024c367066a012407f81bd12760d84413880100c101d6001860f094e0f441838367066a0124198868d0c8217c414b807509ea13bc01f83f104a20d34153403f8036047c01f890a80eb0a5c001860f094e0f441838367066a1a3433785f1033a006c14488d90306134c26c81ed018a0b6c0ab4061885e11f202cc0ff03f2262402c821309b61d1c1f1872f06ce18040b8805b89e20bda02cc0ff03f2084c021c3ab0e5e013430080410db9005600a80430ae6007c00a83e3011a0e0c0da8753009a118a021c0830291005600a8573002a007c1c180830165005638c8753131206d438c801f0706118c27881a30a4e1cbc39286ab01fe0f441b380bb0e8e203c03486dd01ae005437d81d100861eac14b825b1146063423883f70b82174c2f186210c7e19b42f9851108a20ca4347805b027a060c16d807500c1010e0e884f10426092c46c866d0ee2094c154893a803f06d407f808112f2010c3d581f913120aec00f842b0ea501364d0872e803f07ac22f80ff03f20aec1f4872f003e11641bc89a0808725e404081eb036a006c3c580c908be013438c898900861c641f4805902ea249c061840f0242))) (q (q (ReplayFast.packedGroup 6 0x608880010e4215cc39280018006053408880130ae60444035816f000e04ec088800102e61eac006801900a60a74355801d0e5d0036012800d0022014c09d81a3009a0f6c1bc8041007a0ce403c400d82760444012800d10990006001814d00021bec00886f88003000400787ab0222004c00b80430ae6006414b816f0d6e029408b4043822215cc088806b0222005c02186dd0e8e044c0fd83b70649010e09d805300320f34217817b01c20332000c00f0f56010c37c80010df5010e00787ab0222011402185730222005c00c80530d6e02940bc4043801e1eac02282970276010c001805302de016c35a805f044a24ec2f1853b05a61dc43ca819b0156156c06b80d50e8a10a4048405f8eb6001c119405b8276003c3d586a7008a0a5c00c805302de00743964045801e1eac0888013002e004435b82990276006402986dd047624dc3a3817b00ca16ba007c007042500360f0823b001a1e140fa8223039e040a001c0530706003c0b784a70276001c00982130f56067400d81110ae61aac392807307a602b414e8249061a000c12e82710bc617ac2f487950b6e18a43b4805e800705bc029807307a60e0c00784a7000e004c10987ab04920c44186829d015a04ec08880030ae61c943558279033a24ec1ab87cf0392035c0228075089a14dc269882500b6195c28d87c080eb0a741f3863d04e221dc2f580c50b6e0362022c00300a60e0c00780070026084c3d58073053a02b41e9813b022215cc355827902de129c0ce801b0a72104421f816b0c5616c43468045029e098a039c11102a2004a035c12b0d6d017e413880100be10fc412840a800704440098573000e084c3d580530706003c35587250df6000c39740698eb606a4088400380a604ec0b7800300ea196c140405b82de129c09d84650ca219c4326801b0f2a19ec12f8261087613bc2af4053819e0442025c0bd02fd0106200803d82ae0ee2018c3d7008e05b42608342801f004c007816f00221cfc35b858f0033001c0878110801f04440b0814d001e04ec088800704261eac009800100d1003e0a6808d02de126c225813b0222003c00382130f56006c183836709e20bdc47d84d909a600c417981750032106441086210c4a1dcc32181d306d6018c2204019800e043a009c111000e06a43ad400f811a0f440a64007801e04444c4816f000e129c1258199001e04ec08884db0026005c029836701ca19b433c866f0ce21e542ec864f0c2220b403586b70df6012c34281f103920a3c1ab82cd07f224ec341807308da200441382508027001c0078111002e014c0bb816f05360462003c111001e262400984bf001e04ec088816f09b6006400b803d094a001c0208363047615cc1ed8785012a1bea020c13b0222004c0078019007a05bc26d8911008219b41bc83db0dfe0aa417d4007822200f41b3801704f214ac0038871008215cc15486b70e8e24ec217853b08ce22e40e484ed05ad010615d804c807b0aec3974019801e25e43c5813b002612fc007811102de0d9c01e83630ae601043a383e30d6e006408d403d82de136c02d813a8027003c0888989001e004c3d5813b022205bc01e806b0dba1cbc37d836705ce08ec0f08785001a054c16b403d8276003c0888013002e1eac01e816f0342136c13c825b00d61aac39286dd0e5e1adc4bd836707ae0b9c1b1823b07b61d1c217806501c203dc2d785e30c7e19340c982d905b609c4054846507ca026c35f4013801e04444c487ab00a601ac0b7813b06ce0b9c088800f007a068426d87250e7e1b74020830700260a241e886550ca213d427786130c52191c338833101c6055405a406b822215cc00740538f16003a01ec16f094a0004397400f82221d6c02781110eb605640b784db0e5a0d9c0af800f049604ec283866f0c9e19e42f686710cda07ac25d819900f6194c41f87b7023a03ec22485110a2e1be40a0809900a610bc1e582d0801f1d6c08882bb009e1cb41b3813b022a14ac36d807b0eb6057c353872102de136c3d581a104b60b9c03586b5011e00f449d8545015e11ac2328825060a0c2c22485110a2e113c04f800f085e0f2c0608413010e034c04e805081830f2c09d842f02de068429584db01660a9c31f8643038e047413d83ae813f1a9c390809904e6178c2f585e9034a1e5432385cf013e1d12057c11504b604ec29586db0e5a057c35387210c9a195c32a86510f2a17b4323867104e60264007809f8796059201ec16f0e5a0d9c09d82e7022a096c0d086db00f6057c35387210a7600f401682d3013202bc04f800f015602cc34a8413083617ec06d400f870604443a280d5001d02ce05587a7054d01ae0b7836702760b9c12d81a10a56136c01183d704da047409c85e30bd617a432186710d1e1dc42db876902aa080c01f846b08ca10d4185844f00d615fa047c0b30eb501ee39e872d022205bc3ad807b0c02013a03dc75b0222013c08880b70e7a1cb41e88367027604540c7816f060e057c390811109b61eac03d81a10026096c35a82890caa19440ae814909da13d427786130c52191c3388331066a038c0aa83210076023c16383ab016b0c9c128860908620ff4201408f8db6023c09080c1016a048c0ed822c831f04ec088875b02de136c396873d04ae19443388911009d03ee2c580fa831b08f408141778452) (ReplayFast.packedGroup 6 0x141412284dd09aa0934219840b00c6051c48540038e7a000400481a3000a00043ad854b001209e435a872d022a07ac05d81a90e8a035408580390286000a002c93d046d000e025800106f2068c04980fd084a006400280f51336000c2038096801303a400587ab000213c435387210e5a1cf437c849f01760d9c0d4825b0e8a01bc157893b05a614ec004846d0d2a1a4426e84d50bf6173c093824d0a09002e09a80e900161eac35387210d6a1cb437c81a90002127c1b384f104b605a405283d70a4e1d9c0a288510bc617ac2f480df008e1e5432385cf03061d843f0824500e1002e08f80e8801325d400040038a3e003400540018022020c00885730022020c00880790002026c29a801b002201e40018535078601b4000821300121cfc20c86b70e5e029c0b4836710561904322876507220c0403a8007097e092c25580428007004403c8001013614d400d801100f2005429a801f00da000c3d5800900261adc086817d0e5d0056008898900221eac00a801300121adc3978181003d0026004811b01060042004c01100f2000404d80830a6a002400dc66503de0c4c19d84c500bd00260088083001201e44c48535003e000c3d580010136006c35b810d0e5e008c0ca824b088e020419084d106260cec02f401b8022043c04140098022002408d80828013004404180150012262200ac01100f2000404d85350152199418980c1067601fc00e831c80130044041801f000200443d58015002625ec35b872f015a006c00486dd0642111a00dc6fb0022020c03c801b003a01d401082ed0409006e008808300021eac03c809b011a062c42285e300ee04dc49d401580261adc0088001010600cc03d83ab00120c843d580ad03d21aac39286fb0dba1cbc25586850062183430b81090b22019a009c0010e7d004604288330e2e1eac008802500d206543ad80010e7a1c84353824b055e24ec12e832f01621064016872d0bc617ac2f483d1046a18a42ee8359109602841c58391006e145c18480550442087c15184d500ba049423482f50396166a008c8330eb600bc3ad871705761be429580010e7a1c8435387ab04b601a4396881d12760b4c29d801101fe004c36d8297101212ac2f180bf0ee208d43ca836d0542260c0454013903a24ec29d86f905a6000439e872d07a21eac12d875b011e106405880b30e8a00540098044802b027c04e809903160c04094827280270dfc01a4011903a24ec39687ab0df214ac000873d01361ad409a83e1114a04cc2f185eb0ee216dc30980770296027c36d4001804e00543ad820102e21d6c014872d00fa01a42a580e310e2019402283670e8a0f2c3d5801b01361c5c2178089127614ec009840f0002041c3d480b3002213b416683b300e5004e35387210eb6152c01480e30e8a0094051872d00fa1eac00d8717023e00fc01382e9070e004c0638061074e0a441b780d7030d00fe1e580ec80531d6c0428029040100be07c8716805305c4396875b0f560d9c03486f90e421a9c38b8029023e012436d80a30496013c3a2802f11b2141c27784dd020210bc14b853b05a6260c17580b30d2a0734209803e809f01a43ad87ab052e009c1ee8379009e24ec02c85e30f6d01263ad8717008a047c3d5825b0e5a1c843538069013e027404c80af00a601ac25e8745055e10bc1e5893b0a760b4c4c180b30d2a1a4c20d85fb0c8e0da402440298eb61eac38b872d06ce1be439086a700d20fd40438745085e00a436d80a3052e092c01788d90a0e13bc26e811f055e24ec4c182eb0d2a073401fc5ed01a61f12017c24b052e06541e5842f0cda19e433b8771038e1e542ec864700a200fc01781be805321c41a0871701220634014408781ba1d6a03ec75b00ca01f2039c4cf01e208b2037c14301dd01ae01380b907ba08e40378162809f0de404d87908053027c013809b03de07fc1ec887103be0322013c04f0106009c03c809b0f0a14d400f81ef062603641a084c500fe01ac0394027809e00a4013408189561a92014c08300f2026c3c2812d0a69009e02780790136021c0408087004e00a403c8083013602543c2853505fa07bc1898341099601ca040c78503cd01f60228080809f013c13c875b0a96083c06281150e2e0aec39687ab01a206a4061807c8103152c06280ab019900161bc808101ea266c00280968127004c06580fc81030cf404080bd012603f2032c37b0069013e0b8875b0e2e013c3ad87170576019206ec54b01c501963ad87170d6a1be406e81350f561cb403286b50216047a032c3d70a96027c071874500ca038445285af070a04f449d40e38136069206ec1a90e2d036604d81f503de079426581028003059c000407f80fe0002066c397000101b60368000818b089c00040c181d6000205ac1b3000100ce0198000804f009c00040af9016000201cc039000100d601a80008157039c00040a988ba0002004c0090001027e11f8000813b0374000409b838a000204cc30f000102561438000812303cc000408d866e0002043c2c9000101ee1e3800080f3091c000407587de0002039c7bd000101ae1c6800080bf0d94000405b850a0002029c6d9000101164a48000808707cc000401d8372000200cc3170001004e18d8000802311e4000400f88f60002006c4550001001e0db8000800b056c0824003800a)) (q (ReplayFast.packedGroup 3 0x2c000802300061eac2b9849f09e21cfc056810f02d2106421b82a50a3a09ac36e8241007602d410240098002068c0018009001b230c1bc83db126e00f4020840500b5002e3c58002801315cc0264003830a1b5c000800301d21a9c39087ab0e5a127c05d8745001206a400580250e9a24ec05f811e80170004390872d07a206a400287650bfa1d8c2e1836709e21a9c29386f904b6047c058841904e602841c8838b109610fc0cf81910606145c3d480db0b0210ec21885bd09aa0624097821b027d0016000849f0c1e1904337868d00090026001872d0f5603a435a8181023d0016000852709e2060c1b389110056) (q (ReplayFast.packedGroup 2 0xa94053805704960e4432284bf0602173c003835b001d004608d8002801302dc001c0030012007a005c04d0001002600480170005002600189890012083c35b40098022002c00480030f56004c0c089768027008c1eb800300261c9439f80050ec604dc3d5888b0e01004e2b980028023000c2b986b70012) (ReplayFast.packedGroup 1 0x44406781310002005c0044001800200240018173034615cc3c586b70e4a002c278849f06ce0f5c002800d0eca25e4008851d0832))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h60 h62 h89 h92 h94 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1020 u92 92),(R u101 Z2307 101),Z3610⟩,⟨(R u71 Z361 71),Z1362,Z2616,Z3861⟩,⟨Z551,Z1712,(R (R u56 Z2880 56) u64 64),(R Z4063 u62 62)⟩,⟨Z833,(R u121 Z2106 121),Z3321,Z833⟩⟩,⟨⟨(R u65 Z65 65),(R Z1098 u30 30),Z2367,Z3707⟩,⟨Z447,(R Z1470 u30 30),(R u56 Z2654 56),Z3921⟩,⟨(R Z598 u92 92),Z1765,(R u121 Z2940 121),(R Z4097 u60 60)⟩,⟨Z882,(R Z2164 u122 122),Z3390,Z882⟩⟩,⟨⟨Z156,Z1182,(R Z2456 u64 64),Z3759⟩,⟨Z477,(R u94 Z1542 94),(R u37 Z2716 37),(R Z3968 u100 100)⟩,⟨(R Z678 u30 30),(R u101 Z1901 101),(R u121 Z3136 121),Z4139⟩,⟨Z913,(R Z2222 u123 123),Z3451,Z913⟩⟩,⟨⟨Z264,(R u57 Z1245 57),Z2560,Z3791⟩,⟨Z503,Z1584,Z2784,(R Z4014 u60 60)⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1999 71) 101),Z3237,(R u71 Z751 71)⟩,⟨Z952,Z2256,Z3545,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1025,(R u101 Z2320 101),Z3644⟩,⟨Z386,Z1366,Z2624,Z3880⟩,⟨Z569,Z1727,(R u57 Z2919 57),(R Z4068 u32 32)⟩,⟨(R Z859 u89 89),(R Z2138 u58 58),Z3332,(R Z859 u89 89)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1139 7),Z2382,Z3713⟩,⟨Z454,(R u94 Z1527 94),Z2663,(R Z3934 u60 60)⟩,⟨Z606,(R Z1813 u100 100),(R u57 Z3011 57),Z4102⟩,⟨Z894,(R Z2169 u122 122),Z3424,Z894⟩⟩,⟨⟨Z160,Z1194,Z2488,Z3763⟩,⟨Z482,(R u94 Z1547 94),(R u101 Z2734 101),(R Z3977 u60 60)⟩,⟨(R u7 Z714 7),(R u37 Z1910 37),(R u128 Z3187 128),Z4146⟩,⟨Z917,Z2227,Z3469,Z917⟩⟩,⟨⟨(R u71 Z320 71),Z1288,(R Z2565 u58 58),Z3806⟩,⟨Z522,(R u128 (R u94 Z1636 94) 128),(R Z2802 u120 120),Z4026⟩,⟨Z771,Z2029,(R u128 Z3291 128),Z771⟩,⟨Z969,Z2265,Z3568,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1046 u5 5),Z2330,Z3654⟩,⟨(R u65 Z422 65),(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2644 u123 123),Z3884⟩,⟨Z576,Z1732,(R u57 Z2923 57),(R Z4072 u32 32)⟩,⟨Z869,(R Z2143 u58 58),Z3339,Z869⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1149 7),Z2392,Z3719⟩,⟨Z459,(R u94 Z1533 94),Z2682,(R Z3945 u32 32)⟩,⟨(R Z651 u69 69),Z1839,(R u57 Z3015 57),Z4118⟩,⟨Z902,Z2195,Z3433,Z902⟩⟩,⟨⟨Z179,(R Z1203 u32 32),(R u57 Z2499 57),Z3778⟩,⟨Z489,Z1565,Z2753,Z3982⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),(R u128 (R u94 Z3200 94) 128),(R Z4155 u60 60)⟩,⟨Z926,Z2234,Z3501,Z926⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1312 u58 58),Z2583,Z3828⟩,⟨Z529,(R u37 (R u1 Z1666 1) 37),(R u56 Z2811 56),(R Z4035 u32 32)⟩,⟨Z787,(R u57 Z2067 57),(R u128 Z3302 128),Z787⟩,⟨Z993,(R Z2274 u100 100),Z3574,Z993⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1080,Z2342,Z3663⟩,⟨Z440,Z1397,(R u56 Z2648 56),(R Z3909 u32 32)⟩,⟨Z594,Z1757,(R u57 Z2927 57),(R (R Z4077 u32 32) u62 62)⟩,⟨Z877,Z2152,Z3384,Z877⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1169 71),Z2433,Z3733⟩,⟨Z470,(R u94 Z1538 94),(R (R Z2698 u100 100) u120 120),Z3959⟩,⟨Z667,(R u101 Z1891 101),(R u57 Z3117 57),(R Z4129 u62 62)⟩,⟨Z906,(R Z2217 u123 123),Z3439,Z906⟩⟩,⟨⟨(R Z190 u100 100),Z1225,(R u121 Z2525 121),Z3784⟩,⟨Z494,Z1571,(R u56 Z2765 56),Z3993⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1973 7) 37),(R Z3233 u64 64),Z4161⟩,⟨Z945,Z2250,Z3515,Z945⟩⟩,⟨⟨(R u7 Z340 7),Z1341,(R Z2592 u122 122),Z3832⟩,⟨Z540,(R u101 (R u65 Z1692 65) 101),Z2824,(R Z4047 u60 60)⟩,⟨Z801,(R u121 Z2093 121),(R u128 (R Z3311 u120 120) 128),Z801⟩,⟨Z999,(R u37 Z2281 37),Z3579,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1021 u92 92),(R u101 Z2313 101),Z3613⟩,⟨(R u71 Z365 71),Z1363,Z2618,Z3866⟩,⟨Z557,Z1723,(R (R u56 Z2881 56) u64 64),(R Z4065 u32 32)⟩,⟨(R u65 Z840 65),Z2117,Z3322,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1102 u30 30),Z2372,Z3708⟩,⟨Z450,(R Z1472 u30 30),Z2657,Z3924⟩,⟨Z599,Z1773,(R u121 Z2942 121),(R Z4098 u60 60)⟩,⟨Z884,(R Z2166 u122 122),Z3395,Z884⟩⟩,⟨⟨Z157,Z1183,(R Z2458 u64 64),Z3760⟩,⟨Z479,(R u94 Z1544 94),Z2722,Z3969⟩,⟨Z700,(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),Z4142⟩,⟨Z914,Z2223,Z3452,Z914⟩⟩,⟨⟨Z266,(R u57 Z1248 57),(R Z2562 u58 58),Z3792⟩,⟨Z509,Z1585,Z2796,(R Z4015 u62 62)⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),(R u128 Z3246 128),Z758⟩,⟨Z958,Z2259,Z3563,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1028,(R u101 Z2322 101),Z3651⟩,⟨(R u1 Z398 1),Z1367,Z2630,Z3881⟩,⟨Z570,Z1728,(R u57 Z2920 57),(R Z4069 u32 32)⟩,⟨Z864,(R Z2140 u58 58),Z3333,Z864⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1145 7),Z2383,Z3715⟩,⟨Z455,(R u94 Z1528 94),(R u56 Z2666 56),(R Z3935 u62 62)⟩,⟨Z609,(R Z1814 u100 100),(R u57 Z3012 57),(R Z4108 u100 100)⟩,⟨Z895,Z2170,Z3427,Z895⟩⟩,⟨⟨Z161,(R u56 Z1195 56),(R u57 Z2490 57),Z3764⟩,⟨Z484,(R u94 Z1552 94),(R u101 Z2740 101),(R Z3978 u62 62)⟩,⟨(R u7 Z716 7),(R u37 Z1913 37),(R u128 (R u94 Z3188 94) 128),(R Z4150 u60 60)⟩,⟨Z918,Z2228,Z3472,Z918⟩⟩,⟨⟨(R u71 Z321 71),Z1302,(R Z2567 u58 58),Z3823⟩,⟨Z523,(R u128 Z1641 128),(R Z2805 u120 120),(R Z4031 u60 60)⟩,⟨Z773,(R u56 Z2031 56),(R u128 Z3294 128),Z773⟩,⟨Z970,Z2268,Z3569,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1056,Z2333,Z3656⟩,⟨(R u65 Z424 65),(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2645 u123 123),Z3885⟩,⟨Z579,Z1734,(R u57 Z2924 57),(R Z4073 u32 32)⟩,⟨Z873,Z2145,Z3341,Z873⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1161 71),Z2409,Z3721⟩,⟨Z460,(R u94 Z1535 94),Z2688,Z3952⟩,⟨Z652,Z1843,(R u128 Z3095 128),(R Z4126 u60 60)⟩,⟨Z903,Z2198,Z3434,Z903⟩⟩,⟨⟨Z181,Z1213,(R u121 Z2516 121),Z3780⟩,⟨Z491,Z1566,(R u56 Z2754 56),(R Z3984 u32 32)⟩,⟨(R u7 Z725 7),(R u101 Z1939 101),Z3211,(R Z4156 u62 62)⟩,⟨Z935,Z2236,Z3508,Z935⟩⟩,⟨⟨Z334,(R (R Z1313 u30 30) u58 58),(R Z2588 u122 122),Z3829⟩,⟨Z531,(R u37 (R u1 Z1672 1) 37),(R u56 Z2813 56),(R Z4038 u100 100)⟩,⟨Z790,(R u57 Z2070 57),(R u128 Z3303 128),Z790⟩,⟨Z994,(R Z2275 u100 100),Z3575,Z994⟩⟩⟩,⟨⟨⟨Z61,Z1082,Z2344,Z3665⟩,⟨Z443,Z1402,Z2650,(R Z3910 u32 32)⟩,⟨(R Z595 u92 92),Z1758,(R u57 Z2928 57),(R Z4078 u32 32)⟩,⟨Z878,Z2154,Z3385,Z878⟩⟩,⟨⟨Z141,(R u71 Z1172 71),Z2435,Z3741⟩,⟨Z472,(R u94 Z1539 94),(R (R Z2699 u100 100) u120 120),Z3963⟩,⟨Z674,(R u101 Z1892 101),(R u57 Z3118 57),Z4132⟩,⟨Z908,(R Z2219 u123 123),Z3443,Z908⟩⟩,⟨⟨Z259,(R u57 Z1239 57),(R u121 Z2529 121),Z3786⟩,⟨Z496,Z1572,(R u56 Z2766 56),(R Z3996 u60 60)⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),(R Z3234 u64 64),(R (R Z4165 u60 60) u62 62)⟩,⟨Z947,Z2252,Z3524,Z947⟩⟩,⟨⟨(R u7 Z341 7),Z1347,(R Z2593 u122 122),Z3833⟩,⟨Z541,(R u101 (R u65 Z1698 65) 101),(R Z2855 u120 120),(R Z4048 u62 62)⟩,⟨Z802,(R u121 Z2096 121),(R u128 (R Z3314 u120 120) 128),Z802⟩,⟨Z1000,(R u37 Z2291 37),Z3589,Z1000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1022 u92 92),(R u101 Z2316 101),Z3620⟩,⟨(R u71 Z366 71),Z1364,Z2619,Z3868⟩,⟨Z563,Z1724,(R (R u56 Z2884 56) u64 64),(R Z4066 u32 32)⟩,⟨(R u65 Z847 65),Z2126,Z3327,(R u65 Z847 65)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1135 7),Z2373,Z3710⟩,⟨Z452,Z1473,(R u56 Z2659 56),Z3928⟩,⟨Z602,Z1788,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z4099 u62 62)⟩,⟨Z891,(R Z2167 u122 122),Z3397,Z891⟩⟩,⟨⟨Z158,(R u56 Z1186 56),(R Z2460 u64 64),Z3761⟩,⟨Z480,(R u94 Z1545 94),(R u101 Z2729 101),Z3972⟩,⟨(R u7 Z710 7),Z1905,(R u121 Z3138 121),(R Z4144 u60 60)⟩,⟨Z915,Z2224,Z3455,Z915⟩⟩,⟨⟨Z267,(R u57 Z1251 57),(R Z2563 u58 58),Z3801⟩,⟨Z515,Z1586,Z2797,Z4017⟩,⟨Z762,(R u56 Z2025 56),(R u128 Z3247 128),Z762⟩,⟨Z961,Z2261,Z3564,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1032,Z2325,Z3652⟩,⟨Z410,(R (R Z1388 u89 89) u92 92),(R Z2641 u123 123),Z3882⟩,⟨Z571,Z1729,(R u57 Z2921 57),(R Z4070 u32 32)⟩,⟨Z865,(R Z2141 u58 58),Z3335,Z865⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1146 7),Z2385,Z3716⟩,⟨Z456,(R u94 Z1529 94),Z2675,(R Z3936 u62 62)⟩,⟨(R Z621 u5 5),Z1819,(R u57 Z3013 57),(R (R Z4111 u60 60) u100 100)⟩,⟨Z897,Z2191,Z3430,Z897⟩⟩,⟨⟨Z162,(R u56 Z1198 56),(R u57 Z2493 57),Z3775⟩,⟨Z486,Z1553,(R u101 Z2742 101),Z3979⟩,⟨(R u7 Z720 7),Z1931,(R u128 Z3198 128),(R Z4151 u62 62)⟩,⟨Z919,Z2230,Z3477,Z919⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1310 u30 30) u58 58),Z2570,Z3826⟩,⟨Z525,(R u128 (R u94 Z1647 94) 128),Z2806,(R Z4032 u62 62)⟩,⟨Z776,(R (R Z2058 u100 100) u120 120),(R u128 Z3296 128),Z776⟩,⟨Z976,(R Z2270 u100 100),Z3570,Z976⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1070 u69 69),Z2336,Z3658⟩,⟨(R u65 Z428 65),(R (R Z1392 u92 92) u123 123),(R Z2646 u123 123),Z3886⟩,⟨Z581,Z1735,(R u57 Z2925 57),(R Z4074 u32 32)⟩,⟨Z875,Z2148,Z3352,Z875⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1163 71),Z2430,Z3722⟩,⟨Z467,(R u94 Z1536 94),(R (R Z2694 u100 100) u120 120),(R Z3957 u60 60)⟩,⟨Z653,Z1844,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4127 u60 60)⟩,⟨Z904,Z2205,Z3436,Z904⟩⟩,⟨⟨Z184,Z1219,(R u121 Z2519 121),Z3782⟩,⟨Z492,Z1568,(R u56 Z2757 56),(R Z3987 u100 100)⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1962 7) 37),Z3225,(R Z4159 u60 60)⟩,⟨Z940,Z2238,Z3510,Z940⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1314 u30 30) u58 58),(R Z2589 u122 122),Z3830⟩,⟨Z535,(R u37 (R u1 Z1677 1) 37),(R u56 Z2815 56),Z4041⟩,⟨Z796,(R u57 Z2074 57),(R u128 Z3306 128),Z796⟩,⟨Z995,Z2276,Z3577,Z995⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1095,Z2361,Z3670⟩,⟨Z444,Z1408,Z2651,Z3914⟩,⟨(R Z596 u92 92),(R Z1760 u100 100),(R (R u57 Z2929 57) u58 58),Z4088⟩,⟨Z879,Z2158,Z3386,Z879⟩⟩,⟨⟨Z154,(R u71 Z1174 71),Z2439,Z3756⟩,⟨Z473,(R u94 Z1540 94),Z2700,(R Z3965 u32 32)⟩,⟨(R Z675 u30 30),(R u101 Z1898 101),(R u57 Z3124 57),(R Z4137 u60 60)⟩,⟨Z910,(R Z2220 u123 123),Z3445,Z910⟩⟩,⟨⟨Z261,(R u57 Z1242 57),(R u121 Z2532 121),Z3787⟩,⟨Z497,(R Z1574 u32 32),(R u56 Z2769 56),(R Z3997 u62 62)⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1988 71) 101),(R Z3235 u64 64),(R Z4166 u60 60)⟩,⟨Z948,Z2253,Z3531,Z948⟩⟩,⟨⟨(R u7 Z342 7),Z1358,Z2594,Z3841⟩,⟨Z545,(R u101 (R u65 Z1703 65) 101),(R Z2856 u120 120),(R Z4050 u32 32)⟩,⟨Z808,(R u121 Z2100 121),Z3317,Z808⟩,⟨(R Z1017 u92 92),Z2299,Z3591,(R Z1017 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1023,(R u101 Z2317 101),Z3632⟩,⟨(R u71 Z368 71),Z1365,Z2623,Z3875⟩,⟨Z568,Z1726,(R (R u56 Z2885 56) u64 64),(R (R Z4067 u32 32) u100 100)⟩,⟨(R u65 Z856 65),Z2135,Z3328,(R u65 Z856 65)⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1137 7),Z2374,Z3712⟩,⟨Z453,(R Z1499 u89 89),(R u56 Z2660 56),(R Z3933 u60 60)⟩,⟨Z605,Z1791,(R u57 Z3010 57),(R Z4100 u62 62)⟩,⟨Z892,(R Z2168 u122 122),Z3408,Z892⟩⟩,⟨⟨Z159,(R u56 Z1189 56),(R Z2461 u64 64),Z3762⟩,⟨Z481,(R u94 Z1546 94),(R u101 Z2732 101),Z3975⟩,⟨(R u7 Z713 7),(R u37 Z1907 37),(R u121 Z3150 121),(R Z4145 u62 62)⟩,⟨Z916,Z2225,Z3456,Z916⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1253 57),Z2564,Z3803⟩,⟨Z519,Z1603,(R Z2801 u120 120),(R Z4019 u32 32)⟩,⟨Z765,(R u56 Z2028 56),(R Z3263 u123 123),Z765⟩,⟨Z964,Z2262,Z3566,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1041,Z2329,Z3653⟩,⟨(R u65 Z415 65),(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2642 u123 123),Z3883⟩,⟨Z572,Z1730,(R u57 Z2922 57),(R Z4071 u32 32)⟩,⟨Z866,(R Z2142 u58 58),Z3337,Z866⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1148 7),Z2388,Z3718⟩,⟨Z457,(R u94 Z1530 94),Z2677,Z3938⟩,⟨(R Z625 u5 5),Z1822,(R u57 Z3014 57),(R (R Z4112 u62 62) u100 100)⟩,⟨Z899,Z2193,Z3432,Z899⟩⟩,⟨⟨Z178,(R u56 Z1201 56),(R u57 Z2497 57),Z3776⟩,⟨Z487,Z1564,Z2748,Z3981⟩,⟨(R u7 Z722 7),(R u101 Z1936 101),(R u128 (R u94 Z3199 94) 128),Z4152⟩,⟨Z922,Z2232,Z3483,Z922⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1311 u30 30) u58 58),Z2577,Z3827⟩,⟨Z526,(R u128 (R u94 Z1648 94) 128),(R u56 Z2808 56),Z4033⟩,⟨(R Z779 u32 32),Z2064,(R u128 Z3297 128),(R Z779 u32 32)⟩,⟨Z992,(R Z2271 u100 100),Z3572,Z992⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1076,Z2340,Z3660⟩,⟨(R Z436 u89 89),Z1396,Z2647,Z3897⟩,⟨(R Z593 u92 92),Z1755,(R u57 Z2926 57),(R (R Z4076 u32 32) u60 60)⟩,⟨Z876,Z2150,Z3382,Z876⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1165 71),Z2432,Z3724⟩,⟨Z469,(R u94 Z1537 94),(R (R Z2696 u100 100) u120 120),(R Z3958 u62 62)⟩,⟨Z665,(R u37 (R Z1888 u5 5) 37),(R u57 Z3116 57),(R Z4128 u62 62)⟩,⟨Z905,Z2214,Z3437,Z905⟩⟩,⟨⟨(R Z189 u100 100),Z1220,(R u121 Z2523 121),Z3783⟩,⟨Z493,Z1569,Z2760,Z3991⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1971 7) 37),(R Z3232 u64 64),(R Z4160 u62 62)⟩,⟨Z944,Z2241,Z3512,Z944⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2591 u122 122),Z3831⟩,⟨Z538,(R u37 (R u1 Z1678 1) 37),Z2817,Z4042⟩,⟨Z798,(R u57 Z2080 57),(R u128 Z3309 128),Z798⟩,⟨Z996,(R u37 Z2278 37),Z3578,Z996⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1097 u30 30),Z2362,Z3674⟩,⟨Z446,(R Z1469 u30 30),(R u56 Z2653 56),Z3920⟩,⟨(R Z597 u92 92),(R Z1761 u100 100),(R u121 Z2939 121),Z4089⟩,⟨Z881,Z2161,Z3388,Z881⟩⟩,⟨⟨Z155,(R u71 Z1175 71),Z2444,Z3758⟩,⟨Z476,(R u94 Z1541 94),(R u37 Z2712 37),Z3966⟩,⟨(R Z677 u30 30),(R u101 Z1899 101),(R u121 Z3132 121),(R Z4138 u62 62)⟩,⟨Z912,(R Z2221 u123 123),Z3446,Z912⟩⟩,⟨⟨Z263,(R u57 Z1244 57),Z2541,Z3789⟩,⟨Z499,Z1580,Z2772,(R Z4002 u32 32)⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),(R Z3236 u64 64),(R Z4167 u62 62)⟩,⟨Z950,Z2255,Z3534,Z950⟩⟩,⟨⟨Z360,Z1359,Z2615,Z3854⟩,⟨Z546,(R u101 (R u65 Z1704 65) 101),(R u56 Z2863 56),(R Z4062 u60 60)⟩,⟨Z811,(R u121 Z2102 121),Z3319,Z811⟩,⟨(R Z1018 u92 92),(R u101 Z2304 101),Z3596,(R Z1018 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
