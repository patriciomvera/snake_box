import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 1333122667058085896) (lf 126459138850916) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 1925315) (lf 62129722712165)) (node (node (lf 1433745) (lf 11274616839) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 1531272257522401300) (lf 141303419347153)) (node (node (lf 118209782210711) (lf 131952670539816) (lf 118209782210711) (lf 118209782210711)) (lf 1499305) (lf 15101239453) (lf 208915598884972)) (node (node (lf 6509830173) (lf 13893107776) (lf 6509830173) (lf 6509830173)) (lf 9445602264933595480224) (lf 130307497435301) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (lf 10994736874783114616866) (lf 1679501) (lf 132507057873125)) (node (node (lf 11879456905) (lf 1695879) (lf 11879456905) (lf 11879456905)) (lf 62126769446929) (lf 103367511432038939215052822) (lf 679987)) (node (node (lf 32437673631771) (lf 131952938975276) (lf 32437673631771) (lf 32437673631771)) (lf 9224227824150620029082) (lf 53332690001951) (lf 1720442135247568958)) (node (node (lf 2886000675) (lf 15033172035) (lf 2886000675) (lf 2886000675)) (lf 55531042021381) (lf 9076870068535266394278) (lf 3244331))) (node (node (node (lf 581639) (lf 3195245) (lf 581639) (lf 581639)) (lf 130304007577771) (lf 62127843385361) (lf 8855504637150434525356)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 6510288981) (lf 7986798679)) (node (node (lf 88521223397517) (lf 138550545711156) (lf 88521223397517) (lf 88521223397517)) (lf 103915996946589) (lf 12986944728738332016672) (lf 3227907)) (node (node (lf 95119098552453) (lf 126457259802696) (lf 95119098552453) (lf 95119098552453)) (lf 8412670172895966150788) (lf 132506789404901) (lf 3375425))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (lf 3288719399) (lf 6107603027) (lf 1076488969238724782)) (node (node (lf 117108525670547) (lf 138548935098396) (lf 117108525670547) (lf 117108525670547)) (lf 169328347856916) (lf 12765696389844703002650) (lf 8389615723)) (node (node (lf 6375596055) (lf 12482797626) (lf 6375596055) (lf 6375596055)) (lf 106115691405471) (lf 15772459235) (lf 3244303)) (node (node (lf 10847144907794593103878) (lf 16913129596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 99135754527523827993837576) (lf 132506789159081) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 138553901154406) (lf 11879653543) (lf 11879653543)) (lf 5436448837) (lf 68726792478765)) (node (node (lf 1695919) (lf 12080021511) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 14295916693) (lf 9445818464107209818288)) (node (node (lf 2214780949) (lf 102266124582956) (lf 2214780949) (lf 2214780949)) (lf 105565331554472) (lf 16980287693) (lf 16980599021)) (node (node (lf 4362346513) (lf 125357211287616) (lf 4362346513) (lf 4362346513)) (lf 811075) (lf 1062975421309026468) (lf 3178785))) (node (node (node (lf 11074084997) (lf 3391845) (lf 11074084997) (lf 11074084997)) (lf 129205167038635) (lf 778319) (lf 130307900350637)) (node (node (lf 14027202705) (lf 14362402902) (lf 14027202705) (lf 14027202705)) (lf 132503030849709) (lf 9076798002144061571222) (lf 2023635)) (node (node (lf 10404368998033204142098) (lf 105565196386356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187757) (lf 6376054815) (lf 17249050817)) (node (node (lf 11208532131) (lf 15435874371) (lf 11208532131) (lf 11208532131)) (lf 117111747322053) (lf 9076870067985174806694) (lf 3457325))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (lf 130304007577765) (lf 101553901350691461298487312) (lf 62129856929895)) (node (node (lf 46732801122323) (lf 105563585773596) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 119311441764553) (lf 16577781975)) (node (node (lf 12684861595) (lf 1597622) (lf 12684861595) (lf 12684861595)) (lf 9298023808194401697948) (lf 141302345490641) (lf 3350935)) (node (node (lf 125906229502117) (lf 14228774996) (lf 125906229502117) (lf 125906229502117)) (lf 98531217785703672605851654) (lf 16175145191) (lf 3506497))) (node (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 14430150867) (lf 62129856946225)) (node (node (lf 117110136348821) (lf 102265856147496) (lf 117110136348821) (lf 117110136348821)) (lf 12685058213) (lf 1794203) (lf 1007707)) (node (node (lf 12819095707) (lf 13893058618) (lf 12819095707) (lf 12819095707)) (lf 1581121) (lf 15772442787) (lf 3211543)) (node (node (lf 127005338427555) (lf 126458065109076) (lf 127005338427555) (lf 127005338427555)) (lf 128106595147913) (lf 7449976939) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (lf 11879653513) (lf 5167947789) (lf 68727060930637)) (node (node (lf 5435957261) (lf 12482723847) (lf 5435957261) (lf 5435957261)) (lf 26941055115281) (lf 119311307415701) (lf 974947)) (node (node (lf 5972959253) (lf 109962706092076) (lf 5972959253) (lf 5972959253)) (lf 11585104751532957843482) (lf 1135030266031145164) (lf 16980484285)) (node (node (lf 87046201075363972919820304) (lf 13422362691) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1859779) (lf 108203214782563847118798918) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13221601413) (lf 13221601413)) (lf 1053944578930204834) (lf 1827023) (lf 132507057823917)) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 1777753) (lf 2056371)) (node (node (lf 120409073885339) (lf 12080242740) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 1008928926708908190) (lf 17248952545)) (node (node (lf 11476983971) (lf 16912449603) (lf 11476983971) (lf 11476983971)) (lf 117111478853765) (lf 57731273498665) (lf 3391797))) (node (node (node (lf 40134925950981) (lf 3482023) (lf 40134925950981) (lf 40134925950981)) (lf 6936768500368374268044) (lf 123709085524113) (lf 7584210991)) (node (node (lf 3556941829) (lf 10469629980) (lf 3556941829) (lf 3556941829)) (lf 12282388643) (lf 15101272277) (lf 2023657)) (node (node (lf 6936696433977169445004) (lf 14228570196) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362592315) (lf 9445746397715736690848) (lf 3547567)) (node (node (lf 8412526040113757855906) (lf 15034081376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8486430125394151096454) (lf 16175145189) (lf 3227973))) (node (node (node (lf 9887797112474236461060) (lf 3383707) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819243183) (lf 14430134419) (lf 62129722499121)) (node (node (lf 954862087519248530) (lf 109962437656616) (lf 954862087519248530) (lf 954862087519248530)) (lf 12282388647) (lf 15101288661) (lf 16980598971)) (node (node (lf 8191210140627843104918) (lf 125356808634426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441187619047604256) (lf 59930430971973) (lf 3408153)) (node (node (lf 8486285992611741450374) (lf 125358687682646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8560262142083443769480) (lf 16846266603) (lf 3178833)))) (node (node (node (node (lf 873787397950718084) (lf 3375457) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438747504683) (lf 1679557) (lf 68726792429613)) (node (node (lf 5436088337) (lf 1597575) (lf 5436088337) (lf 5436088337)) (lf 62125695672337) (lf 52232775721031) (lf 1007699)) (node (node (lf 1261056275651919880) (lf 117659287601196) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 105015911211163) (lf 53332690034775) (lf 7449862207)) (node (node (lf 123705863938193) (lf 14227767363) (lf 123705863938193) (lf 123705863938193)) (lf 55531042054213) (lf 108203214782563297027211302) (lf 3457321))) (node (node (node (lf 7231862348606289805445) (lf 3457383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351139265060642858) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 12013707411) (lf 16107233392) (lf 12013707411) (lf 12013707411)) (lf 132504104607889) (lf 53332287348809) (lf 1126035161941164210)) (node (node (lf 10477894764999764770828) (lf 123157382692916) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139100906021021) (lf 1585320401457315920) (lf 1157563658807279808)) (node (node (lf 95119098552483) (lf 116561655005256) (lf 95119098552483) (lf 95119098552483)) (lf 125908377182341) (lf 62129454227529) (lf 3522869))) (node (node (node (lf 4899282953) (lf 3252619) (lf 4899282953) (lf 4899282953)) (lf 8707709974640019669132) (lf 8265082710607389065360) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 123155772080156) (lf 46732801187861) (lf 46732801187861)) (lf 6863008549520194945170) (lf 1794139) (lf 1908953)) (node (node (lf 2080595991) (lf 15436529766) (lf 2080595991) (lf 2080595991)) (lf 4228341791) (lf 6778806307) (lf 3195149)) (node (node (lf 1368103) (lf 15436734566) (lf 1368103) (lf 1368103)) (lf 44535120437257) (lf 15638241449) (lf 3342663))) (node (node (node (lf 112711552966797) (lf 3506559) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 1531272257522516036) (lf 13577312605488510795824)) (node (node (lf 5838659603) (lf 117659019165736) (lf 5838659603) (lf 5838659603)) (lf 12282290327) (lf 14698586269) (lf 2072701)) (node (node (lf 6509830175) (lf 12885450816) (lf 6509830175) (lf 6509830175)) (lf 12953575585) (lf 1603340847750594628) (lf 3522841)) (node (node (lf 26940786663433) (lf 125359358771296) (lf 26940786663433) (lf 26940786663433)) (lf 1925325) (lf 16040943787) (lf 3375445))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 10920940892388331929608) (lf 131956697071716) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1925339) (lf 68727060930667)) (node (node (lf 1695889) (lf 11275395112) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 14564368595) (lf 9445818464107210014928)) (node (node (lf 819742003734659206) (lf 138549740404776) (lf 819742003734659206) (lf 819742003734659206)) (lf 1581237) (lf 16980385997) (lf 25502392428)) (node (node (lf 35736342732817) (lf 116561118134336) (lf 35736342732817) (lf 35736342732817)) (lf 565315) (lf 1062977070778040516) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (lf 10994736881380318601250) (lf 1695823) (lf 139104396091627)) (node (node (lf 14026940553) (lf 14227767303) (lf 14026940553) (lf 14026940553)) (lf 91882494582086001678942224) (lf 119311441748167) (lf 13651140118577370775602)) (node (node (lf 50029859676187) (lf 138550008840236) (lf 50029859676187) (lf 50029859676187)) (lf 9224227824150619963546) (lf 6510338079) (lf 1720439936224313406)) (node (node (lf 3422871587) (lf 15033983072) (lf 3422871587) (lf 3422871587)) (lf 97926090784102505085681668) (lf 8781695141208057757862) (lf 3309867))) (node (node (node (lf 1122439) (lf 3309933) (lf 1122439) (lf 1122439)) (lf 103915460059301) (lf 62128917192721) (lf 9298240007368015970476)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 5973385289) (lf 2023655)) (node (node (lf 10805813403) (lf 12483739706) (lf 10805813403) (lf 10805813403)) (lf 139100905971885) (lf 1585320401054597152) (lf 3252619)) (node (node (lf 125905692598437) (lf 131954818023496) (lf 125905692598437) (lf 125905692598437)) (lf 1630279) (lf 15638257893) (lf 3408193))) (node (node (node (lf 756683911430455428) (lf 3391869) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228259887) (lf 5704933395) (lf 1974385)) (node (node (lf 117110136283283) (lf 94569274638376) (lf 117110136283283) (lf 117110136283283)) (lf 169328347856916) (lf 1827035) (lf 8389615707)) (node (node (lf 6375858207) (lf 13087752250) (lf 6375858207) (lf 6375858207)) (lf 105015911309487) (lf 15369789603) (lf 3260687)) (node (node (lf 96218610196643) (lf 117661971955796) (lf 96218610196643) (lf 96218610196643)) (lf 99135754527527676485877768) (lf 15638012073) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 138554572243056) (lf 11879653541) (lf 11879653541)) (lf 7315529805) (lf 68727060930661)) (node (node (lf 927837191354318982) (lf 12080701492) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 117112149942421) (lf 9445818464106941382832)) (node (node (lf 1543675913) (lf 105564659515436) (lf 1543675913) (lf 1543675913)) (lf 1531963) (lf 14295867549) (lf 16980598973)) (node (node (lf 6509830161) (lf 126456722931776) (lf 6509830161) (lf 6509830161)) (lf 1614019) (lf 1062977070777794724) (lf 3359011))) (node (node (node (lf 13221568645) (lf 3424613) (lf 13221568645) (lf 13221568645)) (lf 129205167055019) (lf 909391) (lf 139104127639725)) (node (node (lf 7674638256168252833928) (lf 15033171975) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 9076770979996205891734) (lf 2023603)) (node (node (lf 10404369013426501148690) (lf 12080144436) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187741) (lf 105784551419033653416149022) (lf 141304224686305)) (node (node (lf 11476967587) (lf 15436636262) (lf 11476967587) (lf 11476967587)) (lf 125907840344261) (lf 1908841) (lf 3522861))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (lf 130304812916909) (lf 123709085556937) (lf 7584211051)) (node (node (lf 1946329093) (lf 10469531676) (lf 1946329093) (lf 1946329093)) (lf 12148170915) (lf 14564384981) (lf 16577781943)) (node (node (lf 10805813389) (lf 13423263816) (lf 10805813389) (lf 10805813389)) (lf 9298023808194401632412) (lf 15101272273) (lf 3449251)) (node (node (lf 125905692565637) (lf 14362001487) (lf 125905692565637) (lf 125905692565637)) (lf 98531217821735768159698950) (lf 132506789404873) (lf 3522881))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 14698586323) (lf 62129856913489)) (node (node (lf 117110136283269) (lf 105564391079976) (lf 117110136283269) (lf 117110136283269)) (lf 12685058197) (lf 14967070931) (lf 1007675)) (node (node (lf 14966579355) (lf 116560715481146) (lf 14966579355) (lf 14966579355)) (lf 1441187619047604256) (lf 8634112179769926238370) (lf 3227927)) (node (node (lf 127005875298467) (lf 131955623329876) (lf 127005875298467) (lf 127005875298467)) (lf 8560262142083443769540) (lf 7315742763) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 14027432133) (lf 68727060930605)) (node (node (lf 2214731785) (lf 12483354682) (lf 2214731785) (lf 2214731785)) (lf 62125695672361) (lf 14295802005) (lf 974931)) (node (node (lf 5972959241) (lf 11543371820) (lf 5972959241) (lf 5972959241)) (lf 11585104749883086422042) (lf 1008926177527169180) (lf 1153060609606910140)) (node (node (lf 106113677910173) (lf 13423370312) (lf 106113677910173) (lf 106113677910173)) (lf 1613893) (lf 108203214782563847118798886) (lf 3375401))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (lf 1053944579064422562) (lf 1958095) (lf 139104396091597)) (node (node (lf 5570256915) (lf 15435874311) (lf 5570256915) (lf 5570256915)) (lf 132504104607917) (lf 53332287348821) (lf 1859795)) (node (node (lf 120409073868947) (lf 13893009460) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 1843297) (lf 17248952513)) (node (node (lf 12013854883) (lf 16913031292) (lf 12013854883) (lf 12013854883)) (lf 125907571875973) (lf 62129454243913) (lf 3424565))) (node (node (node (lf 2751602697) (lf 3506545) (lf 2751602697) (lf 2751602697)) (lf 8707709976289488486564) (lf 132505178546321) (lf 7449960551)) (node (node (lf 5704425477) (lf 13892812828) (lf 5704425477) (lf 5704425477)) (lf 12282388627) (lf 14564368585) (lf 2023641)) (node (node (lf 2214846487) (lf 14362787926) (lf 2214846487) (lf 2214846487)) (lf 4362592303) (lf 1859683) (lf 3178761)) (node (node (lf 8412490009117514285188) (lf 15301640271) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8486466157489704943750) (lf 132506789388489) (lf 3342661))) (node (node (node (lf 9887797121270329483268) (lf 3408255) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 14698569875) (lf 13577312605488510992464)) (node (node (lf 954862087049461892) (lf 11274936360) (lf 954862087049461892) (lf 954862087049461892)) (lf 12282388631) (lf 16980386011) (lf 16846250171)) (node (node (lf 2214846493) (lf 126456320278586) (lf 2214846493) (lf 2214846493)) (lf 1441187619047604256) (lf 13134568226422340206660) (lf 3424537)) (node (node (lf 8486322021408760414342) (lf 126458199326806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8560262142083443753096) (lf 15906726059) (lf 3211601)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (lf 58827026571307) (lf 15906480325) (lf 59930162339885)) (node (node (lf 5436219409) (lf 13422362631) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 103367511432038939215151174) (lf 1007667)) (node (node (lf 1261056276323024904) (lf 123156845821996) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 138001528610971) (lf 6510338139) (lf 1720442135784570974)) (node (node (lf 123708011454621) (lf 14228676692) (lf 123708011454621) (lf 123708011454621)) (lf 46734143692805) (lf 128108608643271) (lf 3506473))) (node (node (node (lf 73735) (lf 3506535) (lf 73735) (lf 73735)) (lf 11068532859376786292748) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 10403111059) (lf 16912449543) (lf 10403111059) (lf 10403111059)) (lf 7084346957107568115856) (lf 6510288983) (lf 2023543)) (node (node (lf 10477894764999764770828) (lf 125356405981236) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 106115557073053) (lf 12986944728738332016672) (lf 3162371)) (node (node (lf 99517413499043) (lf 117661166649416) (lf 99517413499043) (lf 99517413499043)) (lf 8412670172896167502018) (lf 62129454227497) (lf 3359035))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488437388) (lf 8855446076609906966672) (lf 1080995317913796814)) (node (node (lf 46732801122309) (lf 125354795368476) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 6376087635) (lf 140753999036632)) (node (node (lf 4228112411) (lf 16107618416) (lf 4228112411) (lf 4228112411)) (lf 11732417495893935505438) (lf 7181492323) (lf 3326221)) (node (node (lf 56627600613411) (lf 16107044943) (lf 56627600613411) (lf 56627600613411)) (lf 48933703852041) (lf 128108474212521) (lf 3375433))) (node (node (node (lf 918820095555379332) (lf 3539327) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226791) (lf 1531272257522515988) (lf 13577312605488242360368)) (node (node (lf 5838725143) (lf 123156577386536) (lf 5838725143) (lf 5838725143)) (lf 9076653868811560468630) (lf 16980336797) (lf 208915598884972)) (node (node (lf 53330676293663) (lf 13087801408) (lf 53330676293663) (lf 53330676293663)) (lf 17248559295) (lf 1603340847951945796) (lf 3195163)) (node (node (lf 1333091880732508168) (lf 126458870415456) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1794255) (lf 15772442795) (lf 3391829))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1333122667527872520) (lf 138553766936676) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 1053962173398220994) (lf 68726792478821)) (node (node (lf 1433759) (lf 11543085063) (lf 1433759) (lf 1433759)) (lf 35737416622125) (lf 119311307530437) (lf 9445818464107210014896)) (node (node (lf 963857191810515078) (lf 98967589650476) (lf 963857191810515078) (lf 963857191810515078)) (lf 1482921) (lf 15101173917) (lf 141304224768237)) (node (node (lf 53328528777233) (lf 117660629778496) (lf 53328528777233) (lf 53328528777233)) (lf 581699) (lf 1062977070778040484) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 102816082665643) (lf 663631) (lf 132507057873069)) (node (node (lf 11879587985) (lf 14228185172) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 9076798002144061571270) (lf 2056439)) (node (node (lf 32437539397651) (lf 12215287860) (lf 32437539397651) (lf 32437539397651)) (lf 9224218816401005428890) (lf 6376087639) (lf 17249050865)) (node (node (lf 6644129827) (lf 15301640259) (lf 6644129827) (lf 6644129827)) (lf 97926681079912863791333380) (lf 9076843046387410583718) (lf 3391789))) (node (node (node (lf 1237127) (lf 3342701) (lf 1237127) (lf 1237127)) (lf 130303739125925) (lf 101553310987325458780586000) (lf 9298226494919463764140)) (node (node (lf 3556941843) (lf 12215091228) (lf 3556941843) (lf 3556941843)) (lf 3557187603) (lf 6510288969) (lf 2023639)) (node (node (lf 10537361557) (lf 12886392896) (lf 10537361557) (lf 10537361557)) (lf 139100905971869) (lf 15101321425) (lf 3293443)) (node (node (lf 125905424130181) (lf 138551887888456) (lf 125905424130181) (lf 125905424130181)) (lf 56630687899719) (lf 128108608659657) (lf 3440961))) (node (node (node (lf 900799099506311300) (lf 3416479) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449485359) (lf 6107619411) (lf 62129856946281)) (node (node (lf 99516339626117) (lf 98967321215016) (lf 99516339626117) (lf 99516339626117)) (lf 169328347856916) (lf 1794259) (lf 8389615675)) (node (node (lf 12819112095) (lf 109963645616186) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 15772475619) (lf 3326223)) (node (node (lf 127004935774371) (lf 123159530176596) (lf 127004935774371) (lf 127004935774371)) (lf 99135754527527676485861384) (lf 8855486620552901755048) (lf 3539273)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (lf 11342749833) (lf 5436448781) (lf 62129722662989)) (node (node (lf 1187857) (lf 1490951) (lf 1187857) (lf 1187857)) (lf 62126769446959) (lf 14564368581) (lf 9445818463007429755056)) (node (node (lf 2214780937) (lf 11543273516) (lf 2214780937) (lf 2214780937)) (lf 11585104751532957909034) (lf 16980287645) (lf 17249050861)) (node (node (lf 6510092321) (lf 131954281152576) (lf 6510092321) (lf 6510092321)) (lf 1630403) (lf 1892455) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (lf 129205167022243) (lf 1712335) (lf 139104396091621)) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 9076798002144061472918) (lf 2056419)) (node (node (lf 102815008792731) (lf 13087703092) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 123710025195735) (lf 141304224686273)) (node (node (lf 12013838499) (lf 16107044931) (lf 12013838499) (lf 12013838499)) (lf 112713432342661) (lf 62129454243941) (lf 3178801))) (node (node (node (lf 2751537157) (lf 3441009) (lf 2751537157) (lf 2751537157)) (lf 130304812884133) (lf 132506252353741) (lf 7584211047)) (node (node (lf 3557007381) (lf 13087506460) (lf 3557007381) (lf 3557007381)) (lf 12148170899) (lf 15101272279) (lf 16577650871)) (node (node (lf 12684894365) (lf 1491023) (lf 12684894365) (lf 12684894365)) (lf 9298023808193998979228) (lf 17248821457) (lf 3482023)) (node (node (lf 125906229436549) (lf 14362992726) (lf 125906229436549) (lf 125906229436549)) (lf 127008023060679) (lf 15638257865) (lf 3547567))) (node (node (node (lf 24740957888517) (lf 3539325) (lf 24740957888517) (lf 24740957888517)) (lf 7449600047) (lf 14295916691) (lf 62129856913457)) (node (node (lf 810733704834072708) (lf 11274838056) (lf 810733704834072708) (lf 810733704834072708)) (lf 12148056213) (lf 16846151899) (lf 16980599019)) (node (node (lf 14966579351) (lf 117660227125306) (lf 14966579351) (lf 14966579351)) (lf 175926223028272) (lf 1876069) (lf 3277079)) (node (node (lf 127005875364007) (lf 138552693194836) (lf 127005875364007) (lf 127005875364007)) (lf 7969930299079227113608) (lf 109412288176133265261609002) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 1712333) (lf 62129722466349)) (node (node (lf 3288473609) (lf 12885426183) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 972894631594852500) (lf 974899)) (node (node (lf 1261025489326342152) (lf 13892943916) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 103916399648939) (lf 1135030266031079580) (lf 7986864191)) (node (node (lf 123705863954589) (lf 1695811) (lf 123705863954589) (lf 123705863954589)) (lf 46734412161093) (lf 108203214755541699262988326) (lf 3408169))) (node (node (node (lf 13221666949) (lf 3408231) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 1712209) (lf 139104396091565)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 48934106603593) (lf 1859763)) (node (node (lf 981871590655615122) (lf 116560312827956) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399599773) (lf 53332690018385) (lf 17248821441)) (node (node (lf 15235113123) (lf 13422420040) (lf 15235113123) (lf 15235113123)) (lf 125908377247941) (lf 62129454243881) (lf 3473717))) (node (node (node (lf 4899086345) (lf 3539313) (lf 4899086345) (lf 4899086345)) (lf 8707655931444491223180) (lf 132506252353681) (lf 7449960495)) (node (node (lf 5704687637) (lf 116558702215196) (lf 5704687637) (lf 5704687637)) (lf 12550824099) (lf 15101272265) (lf 2105577)) (node (node (lf 4228128799) (lf 15033876576) (lf 4228128799) (lf 4228128799)) (lf 4362592287) (lf 6913040483) (lf 3326217)) (node (node (lf 8412526037914533249156) (lf 15302516836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1646665) (lf 132506789388457) (lf 3211591))) (node (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (lf 11745452199) (lf 8043744303020015894674) (lf 13577312605488510992432)) (node (node (lf 954862087519248516) (lf 13892911144) (lf 954862087519248516) (lf 954862087519248516)) (lf 12819292327) (lf 15101288605) (lf 16846119099)) (node (node (lf 35736342749213) (lf 131953878499386) (lf 35736342749213) (lf 35736342749213)) (lf 175926222913568) (lf 1603340847951945826) (lf 3473689)) (node (node (lf 8486322024707362447494) (lf 131955757547606) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12175328519692063703106) (lf 16040943843) (lf 3244369)))) (node (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (lf 32438613270563) (lf 13758931085) (lf 68726792233005)) (node (node (lf 11879456909) (lf 13422878792) (lf 11879456909) (lf 11879456909)) (lf 62126769446953) (lf 103367511432038939215151126) (lf 811091)) (node (node (lf 1261056276323008520) (lf 125355869110316) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 7010609527555859234970) (lf 53332690034719) (lf 1720442135784570942)) (node (node (lf 864779649745649808) (lf 14362001475) (lf 864779649745649808) (lf 864779649745649808)) (lf 55530236715013) (lf 127008828350631) (lf 3522857))) (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (lf 1351139265060642828) (lf 62128917192777) (lf 130307497500845)) (node (node (lf 12013723795) (lf 16912539772) (lf 12013723795) (lf 12013723795)) (lf 8855301943827497287824) (lf 5973401673) (lf 974951)) (node (node (lf 1279039888305635348) (lf 126455917625396) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 139101174472877) (lf 1585320401457315872) (lf 3187075)) (node (node (lf 125905692565667) (lf 123158724870216) (lf 125905692565667) (lf 125905692565667)) (lf 7822338331541218279556) (lf 57731139051561) (lf 3277119))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 1728595) (lf 1080995317913600174)) (node (node (lf 83418980840616371454885892) (lf 126454307012636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 169328347856916) (lf 6376087579) (lf 2056315)) (node (node (lf 6375596059) (lf 16912924796) (lf 6375596059) (lf 6375596059)) (lf 106115691405495) (lf 6913024035) (lf 3162383)) (node (node (lf 56628003282983) (lf 16107823216) (lf 56628003282983) (lf 56628003282983)) (lf 99135754527527676485877828) (lf 16175145161) (lf 3408201))) (node (node (node (lf 9961593105864873607174) (lf 10469212167) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 12544182333624451366932) (lf 13577312604388730732592)) (node (node (lf 10256777031044682629126) (lf 125355600674856) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1499317) (lf 15101239501) (lf 208915598884972)) (node (node (lf 2214830097) (lf 109964048269376) (lf 2214830097) (lf 2214830097)) (lf 12953559217) (lf 125909316706469) (lf 3244315)) (node (node (lf 1333122667527872550) (lf 131956428636256) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 1925327) (lf 9224444023324234498218) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 131956831289446) (lf 11342766245) (lf 11342766245)) (lf 1679437) (lf 59930565189677)) (node (node (lf 1695903) (lf 11543830572) (lf 1695903) (lf 1695903)) (lf 62125695688749) (lf 14295916741) (lf 8892402629997261095088)) (node (node (lf 963870385950048390) (lf 12215222316) (lf 963870385950048390) (lf 963870385950048390)) (lf 1581225) (lf 16980385949) (lf 17249050875)) (node (node (lf 53330676293661) (lf 123158187999296) (lf 53330676293661) (lf 53330676293661)) (lf 680003) (lf 1044961022799544484) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (lf 102815948431523) (lf 647239) (lf 139104127639781)) (node (node (lf 14027071633) (lf 14362001415) (lf 14027071633) (lf 14027071633)) (lf 106114751783085) (lf 8191327264458147414166) (lf 2023651)) (node (node (lf 50031738724379) (lf 102266661453876) (lf 50031738724379) (lf 50031738724379)) (lf 9224227823600260169882) (lf 52232909938719) (lf 17249050849)) (node (node (lf 10699552943005631823907) (lf 15302418532) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 97926681115943859833552900) (lf 9076870068535266164902) (lf 3440941))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (lf 130303739125901) (lf 101553901283135817486237712) (lf 1957999)) (node (node (lf 5704425491) (lf 102265050841116) (lf 5704425491) (lf 5704425491)) (lf 3959840803) (lf 123709622509781) (lf 2023607)) (node (node (lf 10537361549) (lf 1491011) (lf 10537361549) (lf 10537361549)) (lf 139100905906333) (lf 17248821471) (lf 3326211)) (node (node (lf 99517413499013) (lf 14227767375) (lf 99517413499013) (lf 99517413499013)) (lf 98530627489893313900199942) (lf 128108608659625) (lf 3473729))) (node (node (node (lf 900812293645844612) (lf 3441021) (lf 900812293645844612) (lf 900812293645844612)) (lf 7449468971) (lf 5839151123) (lf 62129856946257)) (node (node (lf 117108525670533) (lf 12215189544) (lf 117108525670533) (lf 117108525670533)) (lf 20669964308) (lf 2056411) (lf 1007723)) (node (node (lf 10671579287) (lf 12482895930) (lf 10671579287) (lf 10671579287)) (lf 864796144030826654) (lf 15504007331) (lf 3227925)) (node (node (lf 127005875314855) (lf 125358553464916) (lf 127005875314855) (lf 127005875314855)) (lf 128107132035271) (lf 1925227) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (lf 15637749925) (lf 7315497029) (lf 62129722662957)) (node (node (lf 3288473613) (lf 1491079) (lf 3288473613) (lf 3288473613)) (lf 35737416605737) (lf 14564368533) (lf 1007735)) (node (node (lf 2214764553) (lf 13087637548) (lf 2214764553) (lf 2214764553)) (lf 11585104751532957909018) (lf 16980222109) (lf 17249050813)) (node (node (lf 53330676293649) (lf 138551351017536) (lf 53330676293649) (lf 53330676293649)) (lf 1728707) (lf 61029808136231) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3506533) (lf 11074117765) (lf 11074117765)) (lf 1053937981860438178) (lf 1695943) (lf 132507057823949)) (node (node (lf 3422724115) (lf 15301640199) (lf 3422724115) (lf 3422724115)) (lf 132503030833321) (lf 9076798001593970114710) (lf 2056403)) (node (node (lf 102814874558611) (lf 109963242962996) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665325) (lf 123710025162911) (lf 141304224555201)) (node (node (lf 15235063971) (lf 16107724912) (lf 15235063971) (lf 15235063971)) (lf 125908377215173) (lf 57731273498697) (lf 3375413))) (node (node (node (lf 4899020805) (lf 3457393) (lf 4899020805) (lf 4899020805)) (lf 130303739076749) (lf 132506252353737) (lf 62129856897071)) (node (node (lf 5704491029) (lf 109961632350236) (lf 5704491029) (lf 5704491029)) (lf 12550856883) (lf 14564384969) (lf 2105591)) (node (node (lf 12684861589) (lf 1695926) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 123709622460577) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 15033172047) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7896134315035445444742) (lf 15638257833) (lf 3178821))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (lf 11879702695) (lf 14698602707) (lf 62129856716849)) (node (node (lf 954848892909928580) (lf 13087604776) (lf 954848892909928580) (lf 954848892909928580)) (lf 846776247694688404) (lf 14967070875) (lf 16980599003)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 175926223028256) (lf 59930162520133) (lf 3375385)) (node (node (lf 6715398561535624495238) (lf 123159664394326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8560262138234951729288) (lf 16040960235) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (lf 25841543503907) (lf 15906513101) (lf 68726792429645)) (node (node (lf 5435957257) (lf 12886007872) (lf 5435957257) (lf 5435957257)) (lf 62126769446957) (lf 1761367) (lf 1007715)) (node (node (lf 1261056276323024916) (lf 116559775957036) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 138001394393259) (lf 1826911) (lf 7986733119)) (node (node (lf 106113677893777) (lf 1695939) (lf 106113677893777) (lf 106113677893777)) (lf 55530505183301) (lf 108203214782563847118569510) (lf 3424553))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (lf 1351106279510458380) (lf 53331750395977) (lf 132507057627309)) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 5973401685) (lf 1728691)) (node (node (lf 1286173) (lf 117659824472116) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 53332689952801) (lf 141303419248833)) (node (node (lf 8338730055520019054755) (lf 13893173320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125907840311429) (lf 57731273269289) (lf 3506485))) (node (node (node (lf 40134926016521) (lf 3359091) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 7449927727)) (node (node (lf 29139004465157) (lf 117658213859356) (lf 29139004465157) (lf 29139004465157)) (lf 12550824083) (lf 1008925627905638600) (lf 2105561)) (node (node (lf 6375612447) (lf 15302312036) (lf 6375612447) (lf 6375612447)) (lf 4228341807) (lf 7181475939) (lf 3178765)) (node (node (lf 8412526040113757855876) (lf 15435874383) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 44535120453641) (lf 15638241481) (lf 3227975))) (node (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 1744981) (lf 111225344864161882050265136)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 12819292311) (lf 16980336853) (lf 1135045110511911098)) (node (node (lf 4362346527) (lf 138550948364346) (lf 4362346527) (lf 4362346527)) (lf 12953575601) (lf 1603338648727339076) (lf 3490073)) (node (node (lf 1384489) (lf 138552827412566) (lf 1384489) (lf 1384489)) (lf 1695949) (lf 16846282987) (lf 3342673)))) (node (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (lf 58826892337187) (lf 1941709) (lf 110016824881924623630434348)) (node (node (lf 10805715081) (lf 1695751) (lf 10805715081) (lf 10805715081)) (lf 62125695639569) (lf 103367511405016791359471638) (lf 811059)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (lf 9224227824150620029098) (lf 6510338135) (lf 1720442135784439870)) (node (node (lf 1335331) (lf 14362894422) (lf 1335331) (lf 1335331)) (lf 55531042086981) (lf 9076870068535266394310) (lf 3195179))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (lf 97318390292645) (lf 53331750363153) (lf 139104127393965)) (node (node (lf 14161240211) (lf 92369446043676) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 53332287332425) (lf 974935)) (node (node (lf 1279039888305586188) (lf 131953475846196) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 139101174472861) (lf 1585320401457250336) (lf 3195139)) (node (node (lf 125906229436579) (lf 125357748158536) (lf 125906229436579) (lf 125906229436579)) (lf 8412634141899923931268) (lf 62129453998121) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (lf 3288719403) (lf 5839167571) (lf 1080995317645164718)) (node (node (lf 99516339626131) (lf 131951865233436) (lf 99516339626131) (lf 99516339626131)) (lf 20669964338) (lf 6107586587) (lf 1024123)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (lf 106115691405487) (lf 15504023779) (lf 3211535)) (node (node (lf 10846892702916925472774) (lf 16912449615) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 99135164195684672269221896) (lf 16175145129) (lf 3424585))) (node (node (node (lf 1302673) (lf 10470088732) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 1531270608053633044) (lf 141303419363565)) (node (node (lf 118209782145171) (lf 126455112319016) (lf 118209782145171) (lf 118209782145171)) (lf 1581239) (lf 16980386005) (lf 25502392442)) (node (node (lf 4362346525) (lf 12885549120) (lf 4362346525) (lf 4362346525)) (lf 17248559293) (lf 130307766132901) (lf 3277083)) (node (node (lf 10920940892388331929608) (lf 138553498501216) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1794243) (lf 1941613) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2efe5288114977b130406a82dc97770b2419782ee90af16ec10247b190ae1ec25dcc1d905f52ede08d8bb596960dd25d9c43f07c52ec624a86b705dd2ebe40e85428e031a6c34f8701105a15d25d6c45f096a0e6423e8ac70ae5219634c847a8ff71fec1f088650fb92dc61cc8b708f631ec43fd8bab85c61a8423d4ac5900a1e66562879897531c04400c80108f52e9e0ec8202974b1bf45d1ca7d0cf92e862ec8586973f0f142ca4b9d85620a9c0454199833201f25cdc1810a852b3e37d882d959e20b25ccc4c516f92d662628b588ef3182c37e477390b61dca3a8c7510ef11d7e3af807c972f1eb43ee42dd85ba294408e4b95878a2e4e2aa85909723173436d474d8e9a1e625c7c07d0fe221743ae4b8d945208123cbc85b0f2d2e2e2e085849713033c5ac4b87950a150a5c2c20517070dcc514ca290f2d2e0621e818d07ca0dcc5bfca290fbd2df621e85428fd71fac1fa4b7b82fe0dba5bcc18d053a0164102811d0f3221443ba4b7790ae1fea5bac57b16e720a43ca4b718aaa15ca5b7c3990b7215ea5b6c1d903f92dae025820496d313040c6811696cf15dc34e847c96c712fc5b14b6587322ad25b1c39909012d660c08b5896c31a945afc4d516bb175c36d4b5b89862d6602c811c8b8f171c2c24b5781aa11f25aac3ab0b052d4e31c858496a30ed42c44b4f80f2096a3bbc8230eed286e2b08a1a969b0ecc2c34b4b94521dca3a5c7b30f6a1d2c3a68867105a2cfa5a4c337045209625a3c5bf087a0f8a5a2c55f0d920f342e285a4963b1b0c2e68b1c968716ac2bd4b4194620db259fc5750d2e1bf253bc69b0d2a29da57ac71308322bd259ec18d150e1bf2402c0d505cd075e438880483a3074400581d6967702dc59cc4e902691ef63b188470f792cde2af83af0b8a161a59ac1c50772161a599c6590aca167a296c52d08de1292598ca43164521be43788710f5d2cbe2fb86b88fcf15842c1473d8e7a1f9c1fa4b2d8c9a147c3904b2b85820b7a594c5550ae92c9e42f873e964b110c33e4b238dbe1bf2590c85b10cd2c7e2f7865d04fe09e418f4b1d879a2b7458dc6b30b4913be04a809306e505ae0b584ef0a612c6622f849c962f0f8404b83dc962b0354261872385c21a8423e47218e461a3c3904b138dd60c32588c6950d361c7a587c6970d3615dc56aca2305bd1d3e3a782e50d361a8437f847f1003219c3fec85b0ff91d3e3d987b70e961d3c433880115a92c3634d86fe96172c0c0458b09825a0d941904b03844a2c0a583c3af0b052c163268672954704bc55147e98fd20fd2581c363063d1e163a7878496032624316898c95ff089c1924afd8d2a0b8a1b0c35f06c12bee28f871e95f30a940454adf95be04e257bc5dd0db52bd637686ef080921265388860906721244194af3949e11f2578caa906e92bbe326859295db20b43a68aeb8f6a0b9a574c55f0b052b9e31d85848f0321943c04ae586ea2b8e55482e695c318b42c24adf946e0dd256ec3cd0d9212aa56dc6df0c321bf256cc34f064d2b5e37286fe95ab11fc34c86fe95a71b0c36283d295a31a941904ac1847a2b0437e4acf90a221a2109c3af0b0d078e0dc82a503c6084a566c7b905c52b2e00c8ac987160e341f7436186c2022a563c82d10a21ffa0b2c27102ca022a562c74d0f692b0e216842f07e11e1e3a88786958321a43d4c8510f512afe33e857b157b212c414c86510512aee31a871295730fc41f7841307812ade3a5881c956b117c23e4ab3879a1692558c7690ef7217c3bd47a590ca1e92540ca810ff52abe31d8712955b0dac555c2dd15531eb43e1479f90be1e7a51bca370f01266e4cd8018954f113c1f84aa5914a27240454aa388da0302415c85b1055258e4b18893003129de53b836c95431b0c2e186da953f1c6c54eca7110312a6e31c84190b112a662b18586952f15a435c484990e2212254ac07d07ea1d7c42f87e895270bf44a54a91943e0dd2547c469151b0e4c24a4a8b8d6612142c34a898ba21b6a543ca3106e92a163e4882190462082541c53d10c7218c540c865103529fe23484aa94fb28bc4254a7b8cea1c6c53cca71109129de38e8a5794ae21ba41bc85b106d29d60c3853c94e7209c538c87110dd29be41b885b10e929b637886b894d7059c05d810294d3193433a4a678a3e14f2532c17f06e9298e28b871a8f971f2c38d875110f529862af85a094bf21d452ec85b1011296e23586b894b306341b94a5790e21f023dcc7510f71295623484a494a70464528c7b110af21943b846a38d461bfc42b887110c1293e52087b6949b215c351475380fa016c3ae885d0ea5292e07482ee8ecb1f643a4c07d0e921d92524c075011529162e88a44948f18c40e48584948b18c42c24a43942e219a520c74f100128fe16082e0947b12c4266847b08be26ea119c25b04ae06ac1194a3b831a28d251cca3106dd28de43287c2946b0dbc519c6ff14631f0c517c86510c528b623986b8945721c44194a2990b61f12513c00500fa1cfc42f875e8e8700143a0c7430e8128962ba8a238f6a2886428882c943f1d443e54a1d90ca1fea50dc4f30a06101250cc00507ea1d0442c87ea942f1d2c3d94a158dca1bf23d6c8650f6106663ae885d0f5906560cc81950115284e19d819b070110062008018942310ec2a14a0f8a3214f2506c29706d9) (ReplayFast.packedGroup 6 0x203e006880e98d3005440a4c6788c611ea632c86f0e392e5e1718b9707c9318e00b8015001a2102630c4cf12f9317e00b8015001a213a62ec79d0fc9316e26686da98b330fc62bc7c30f5a0b7a62ac36918a70b6c1844c5181aa0b82627c5cd189b133c36d4b8180b20a742df8b8098971d843ba4c4988762a52623c82116f931163618b90988706345be480f802a005c4074c418d6612925bec4c116f930fe147836c975f06042608baf163d30f61e683ec9877005c00a8962987301645a34823802e00544114c3780b213145a348a5802e229261ac7290e4e261a619c219144d0e6e1cd8480975f10f43b98bae98630a4c33e4c2f8cfa30b63cb884c9827109c3b283ca97d3173446e4b0b8b86157c569c5870b0a106c1de4ad18d861c944d9c5c90db526be19a807504a126ae4d089cf1156289a4d3c28d0c062a524d1c2270efa005a4cfc2d7182600524cdc2d7180a142c09780150de60c824cbc4510155264e25384a90d920f424bdc5610d71252616b82d507fd091e1238245007124b616182c50e85243e37a88a906410ac6096836506390a9e19482a7056222d2477c6ab15a123362ac8a4c917323f43058900916b0d84045812d063922c616a83248b4f1abc24a45a38b461a9c2d348a982660ffa452c01510e1227611282270f7e022a44cc25704a218943188017001a0752443c981045200344c08227045200544274883898a2de243fc3351615006645c801890b722b442d4859917a2162428c88f10a1213e44b884e9083222c4204871914a266a41fc8a9107d20e645a8838904721fc411481591622052408c8831021203e443880e901722744054405914210121c6c0490719217e13f8be890bb10bc56943d3885e0f4a1e7c42f079d0f4621783d08f7f22843df43cb884e0f2a1e4c42707910f1e21383c687970e141e543c9870a0f221e3c385078d101644c8404802f005c202400d801a101200ac015080900664d7801890b7268c00c485993660062428c9490031213e4bd8018908324b400c483f933e006241cc9ab0031208e4668018902b269c00c481191de0062407c90f0031202e4c980188f7f265c00c43ff87fe00621c6c38d00310e3e1c7801887170e2c00c4391872200623a3c7bf0e8d1d6e3df875a8eab1efc3aa43f5902a0fd2002c81500091e3e42c878e8ed721643b5476790b21d9a3ebc8590fad1fa642f87e88e7f217c39f47cd90be21023acc85f0eb101f642e807c8f3b1f343ce47ab8f9a1eaa3efc85b0fbd1fb6411880a8fc7208c3f147e190a2213a3c5c85110711d8642887e08bdb21c42f6475d90e21d720d3c871034d17b641f85ec89c32044270475d901e13821fac7ed07e9069e3c581a680fb1d7403e47458ec201f2002c74500091d1e3a3800497d317bc33f865c97132f9c5f44b798b7e2de2585c2cf161528f626a8a3c963f12fc5c44af587162bd2564c433163d2ae65648ab88ea700ec3a94a1b8722286a58ec4cf16392d263158b4896070b3c58141e1807e07820efc03f03bd111e2128446874b0e0c1d2452b885214aa1d3c383074d0e8e1c183a280b700ec02d43cb80820f2a1e4c04107910f1e02083c6888b10942224449884a112207ec03d01f92f562198bd4864710b41914ad3871a2b4a1dec38b0779018e021806280cb010c0324459885a116222dc42d08b5115e2168456820b01140824103808a040a0fac04703e907c602381f083df011c0f74531886214c223ac38f08e90eee1c583ba877f0e2c1df465b8866196a32ec4330cb9197e219865e8ad70e442b543d3871a0f4a1e7c38d079d1986219866083e7011c0f943d1871a0f42083c045020d019e021806697a709e45e94b3b828a2cea0b5c43102d529ae0228a6a964f219437f47bb8d920f342cf46b18d6201f23b4c005164e1da23b1c71d0cea0a2c38d867502c60a7c1adc76306b51cfe39f800482cb21c43dd40a5814a0592615c69f0ae930a637a8320949b21c452642a9856a0aa4045431382520c4a613c227063d1df6379831e8e8300143a0877c984b1acc2d04c2390ce1bfa610c5170949307e22f89f4983b107c21082569837290c173480190021bfa60cc6b30d5e17f260bc2cf066a304a60ac2cf18271bcc114831e9823105420f8688981f18c42c541b383661ae2606c5290a4a2a523c4c07d0eba21743c44c0b8c6230260e1858a980f191c34244ad81b22c82253c4a70d5212b2423c6df0dfd1ef636483cd09591cf639e87ce8ec71ef403e46b1908e1d8a191c41508b50c7619186b10639301627384e906412fee4b7851f12d92fa65f48bfa87830e2c1e04c03879a1292600c2e30f3207f25ffc3930b152ff622f847a8f671b7c3d94bfb8d161a3420f85ef08092fe62728bf789c612925fac419082a0faa5f9c64714c52fc61c983ea97df0cac4624bed8e022fae3a582de97d30e2c1c683ea97cf10cc216868a97cb1a442ba4be38dfe1a6423c4be188be127a5efc43d0cf92f762af859e97b7174c2c14bd98d2a1a4c5e24b2185c21ece3d98b210dfd2f5e07b851709512f562af85610cc12f4e2fc822e97a306e41138250979f089c0db4bcd88ca146424d4bcb90ce1bea55bc6df0e3d1cee42e873b00091f4642c87d0901314f455b8808979328ac4304bc794561e4a5e2c2e11787293c23d4bc1943e0dba3f7c7ef07e9)) (q (ReplayFast.packedGroup 6 0x37c643387029bdf1dcc40e4ded8b6e0f1436083e107c60e4c21a85830d06154c32385909bd7377c30c8ace9bd31afc28f871a9bcf1bf453e86729bcb182c6f1c6fd1487290c16f4cef8d7e075c538849b19de1c6a1cac4bf090234bc1ca8a949bc335645218ad68557160c2c28037077a0fe422682aa9bbf18642ba4ddd8d8616942cf8ddb84fa07ba62dc6c518b5376623e8b770231375e067817f16b537562308db59b6a1bfa6e9c61305262e926e8c73516bd2a7e54f85389b8712dc37d886110ce21ac0eb87fd1042370a6e7c8c501ca21426e6c0ff08e22b7255ac4b71569372e1a080df05dd1fee2618385070e0e0c49587fb16ad37263b087fe94cb0a745324dc7896e2ff20b9c12102e604f26e2c3cd0b3e169465e827d080619726e0c4c10c1616ec02c83991b81370e22f86bf0a3e11ec24e81090a79370621e86fb07ca1f7c4334dbf925e173449e4dbd898211ea6ddc6e5031a0a746dcca870dfd36de14e8b3c85571a3434182ab0cc136d643387fd08f136ce4de83cd13dd36c61478b3c9b5336846d4416182a6058429e4daf84d609940fe4dad83c208026d5c69d0b2915663f585590e850c4e3508463062536a66d38a9502ee0d541b74da785120d4c1b64da58d96159c0f585a09b4720a450e83a116cd195632a871c9b430a6c0c483749b3f184437d4d9d870e0e0c23c4d9b8392241a6ccc5590ae9365e2af85c50b09365667b8d5d1529364e32485909b2306243a24d8f9a1a046a6c6c5630721362e2b185889b130e7c30f4b6d96da1682686cd0d0405353e6998d4f0c1a1fa25c7cb8f0889361e4f08017001a005442c4d858a2e1c7a6c1c18d06dd360614e836c914b27244524c699afa31a26bfcc5f0c6626320bec05302fa047200cc6350c7e00626bec62d0c7200664ee8017001a005400c4c69940627543198017001a31a26b4c6351ad135ee490862d123935e637686ef18c535de149829d12152ee61a78bb89aeb1d0c6734d7380a6062408e4185830a150a646c67d191a110c3af4d71830e0dba6b7c03d0076046a6b6c425085619ea6b5c409090135a631d8a029acf0e3c1c886b89acb0a2c13481fc9ac7109421485409ac301341024d5f887614e26aec387070611f26adc6c90b8a32826acc0d5147d355e230851b0eb91da622f84630ed203f23c4c75f18ce1cfa0abc15502ae1c7a0c8c7890321355621584290e35354e1c38389149934ae37585231a55323633e8675087632326a8c6eb06ae194438e4d4f9a6615ec1cf87e89a9b04fc2408069072600e26a1c8f51a85352e32385a09a9321dc3c585909a8f0bf44724d458c1a1faa6a1c00d002e00544084d4186a232ca69fc6eb149934f617e894098fb035463e4c43853a06346218374997732ec33d4d3b8f860db269cc2ff12b92f7e2df8bde9a6f1e3c0f04d358c9a1af438d4d338c0234c62ab85749a5f118423d4d2d8c96180433a4d2b86b21c7a694c26b03c12f6e1d58bda9a4f20843cd4d25875617142c14a7b8b6a193453d4d238aea07f42a981d90b410216042807f0579348653c86749a3f0a7464c4d1d86a230fa452c00d11492dee1a88b7a8e7b1cf41d14d1b85fe250a391c577106220bc3dc8a410e45346617f89569a2f0bfc4ad4d158aea17342aa89729a270bfc4ac4d1198e21e54687c7ad05cd34360ec80f705f5342e17f895e9a13242c17f89069a0f25f4682c2ff1295317e4c08c5e98fb130c63e4d0392ea17744b24d01900a29445ad4cff81aa33f651f87ad0f8633ee1a8836e904700344114cf98f6e29045ab4cf7807a00ec08c4cf5898612dc4dd4cf381f21d0a65eccbd095533c632686bd19d533be1e186470b3d33b63e08a710e4133ae3eb892d078e0b8c2c8878b0f6933a614e818d15c9339e1a983550e8933961e28cda99c720a42bb4ce18f82337e5388cd299bb15542d8857496c7033c5b18b1e99b70f842bb8cd990521f725b1c771143a2d8a66bc6390c4e318a66ac93719a71bac1a88afa993b0a7464e4c639266318a668c18d02fe2362667c94f002e003400a8850999b0a740c68c4306e5313e3628c4e9997256c664c2fd127d331e4a18cc585fa249a661c8210a79330624e8c4783ae1dba429c43d0cf6311c4294cbf957a19d265ec1010a62129265dc82110a532e626080cf08f532de02c897c996b157c2e1858499671bac6444c438f9220846214cb18d5a1abc2d282f9095532be2e1855f099e0f345a2859f008e0be40f681eb15ba197423884010bde32b61d9858299570bf44974ca985fa24e2653cafb12a532962cf85a504fa1972651c1fd040a076402585a507de154c1c9857699430f342af8b450b3e09f432e81ef0bde06a42c24a5f8e36297c24d4abf8526183c21e8abe993f0e642bb4c9d86a20db264dc6470ce932663758351192f0db452b8c88992b0d4414e836d19271f0c3d68b2a992320a44258a68991f10dc63a4c8d8c961fa2645c55f0ec21f8433e867b0bfe191c2c1859f07260f0c1ee4afb8d7e2bea644c6bd0c9a1c72643c7450fae0f22642c7df1099320e2aa8594990307641004c7f899e2d7263ec5bd07322d9a63dc7df10e930ee0068c3a98f312c426186db0b9a259263bc5cd0b4131d628d8523152931ce029818b023931c602c85bf040931be148806b047931b64fe8ad113f531ae48a89210c66) (ReplayFast.packedGroup 6 0x18ec7414e878d7e3a1c54a83c90dce192c52f4e7f8dce39fa743c7d90fae1d2467386510e413a1622f849a9d07070c65a4e8186a60a341b94d458c02351265dc443031e0a8465d85409cff1ba454a4e178a3e31d4609839707b914de14e84430a6e385c3b24e7d81ee129a73cc5650d7139c6374871a9cbf25cc2d5889307860f442c885d70aaa25c2624c443189103d672f80f49c631a742bc4d0194561642645c0d51a0103d64a182fd124e23a407a8e708e1717442c184130c671a3434182730cc103d6645897512d21bbc3768c3b0c661c2c718841512d6035407a89710ba22bd207acd1b12be1c444b7818d191625d407a8ae512ca0a0c2ee868c9ce3346c4af871112de250c17e892711d2063464589751ce239e41ba828f121218d43898347118e033417387b70eee2d644b28e7b8bba2d0a73cc94305fa249c3e187ad05ce201473bc0cd12d639d628688c69ce3346c4af871112de06344b68bfb097639c41ba8e7399861f22738cd1b12be1c444b7818d191625d414789090c6a1c4c1a388c71cdf14f406688251c8b1ee417340f5991625d4388896f1c8a03d44b58b63118d39b620c8e6b806e0ef268ac5af0aaa3452419c8330cf539a654283729917398464589429ccf10f42df867a9caf183c33a4e518b5639aa5c8c6c309a62e42645cd1b12be0a74388896f0d8e322c2d585bf05fa1b6c4b2892709a625ac0c68e669c83287423d4c8b9a36257c14e871112de06347208d1b12be1c444b7818d1cae1b1c14e8e5106ea1f0c3e287c70f5a1e5c3ef8e6912e239ac17e86db124e12c42c7896509a620144b5458f887a016433d8c8b04062d1c2c789729cd7175c2e1896512e610f426280590cf6080c2c78b469cd3183c4848343068e249c4638e65819a0b9a728cd1b12be1c444b7818d1cae17fc14e8e5101ea25ac46380cf05fa2b944934e578d8e346c4af829d0e2225bc73282fd0db6249c0c68e5712ca134c4b58e6781aa2b92732cd1b12be0a74388896f1cae25942eb85cd12e225cc72dc55514d2212c41485749caf063414e843d1c8219f2419c8330b21391672886231c6129461738a5116b138f65fd85389a2b338c4034cf98b2220ec41b87ed10ea126c34c8de898f320ac4268b0481eb25a438984fb0a1e395a078c0f1001203d2626c6ed0e252d0e3628c4c958f0a4c63847119a361c9c3888ac712d613447324ac78e221c9c56389730d861b6c26a896512860c0417e88e9124e2d0c4b885bd0d8631e25a1c7270e22316c56389730d861b6c44984d5079e33e431686270abe3292563cb4309aa259467c87270bfe1c4462d896d158e25c431689750c76242471e895f1a2a398270acaa918a12b1e2d78ac696871c443938e64958f155422f84b5073215cc56384788e2333e43938b430e2238f268ac2971a2a249c1a288c71c2a375a68ac805198f1ed43a68c70968713fc4b5897119f217fc5a188310f7220146634b438b562d0c1cc8d1512c933e667c84ff12d533e672d897112be33e466386d10b561c9c7228e6712e617344b28c79873231e4391c0d50e45399e73085550b56399c4ba85dd12ca2c561cc8577106220bc3dc8a411629399e2aa80d505ce1ed450b8a210f8a15d43078909068e29944634cf992e21c9c7228cf912ca1354732c6db0d8e250a67cc72718b633e44b64e63949a1eba67cc4b50732117c67c88c7019e2ad440187511bae398267cc34519f139164b48e450e2533e667c89269cb713fc4b58e5b1cc323a472fc3011285396e39389691436396c4ba85d10b0a160c62d839312da117c72f892712861b1c36d84b119f333e44024e5f8e4e0ba471e4e5b83ee1c9c4b48a1b1c7a257c72d89650bae2d7c2c286c71cbb0ba41844e5b976a141c4634bb5853a05fc5da4e598bae160a72bc6ed187539561dc80330b15394e1e28a5e9ca31c4c3768e309c9f135436d4e4d8e4e316a718c96909ee38c2725c181022d2bd6316871315ea1ab42c14e498832162a5dacbb51bad391e3e2836a9c7b25a471e8e458dde1bb42818c3a9c7b1c4c2798e3c970313145c0481f8ec2207a721c29d18e1390671683749c7f06f40e584009c7b25a43138639187538ee51482029c7303dc71bc517132538d65c683749c5f25bc25884cb1c5d38ce50f8d829c63142461d4e2f97f614f2570c5d515c10dc61b8867d1c5b1f843e34e2b86de2aa46ac4e298d8a132c52a4e2384ea388a16ec0d105ba007c7074e279c4a2164613c2d5184d389616b812f0641388e0d8822e9c431cc436d85c90bba0f4270fc9031c3b0c044ae4e1b8f821f143e38a2b0ee61f842c8811d07ae19ea70cc7ad143a2c5270bc3730f161f1a70ac771143a384e0678dc69c2319342c847238e461a7c34e8e0f95e60b8a0adc13d027e056c03987590ebd38364a08e0b85fa2572704c3c70fae1faa3b2c5930b2207743b24e0785c61edc702c7771042045c5eb853c8ecb1d941e34e03889e0fca698c4190b4d032e02680cb0239181e3038d3088cf11942338a188a4f127c25084670e86149a700c22d036d17c62fb85f10d1137fe16882d30715149e3f585270e8937f607d80f9144d37ee1d785871b831acc24a4a87950e1c0a66cc43d098601643058dc107321a5c2b98cd907c937e636f864d0d7a1c6c6fbca790ce537d65918a7d0ce937ce3058b311009))) (q (q (ReplayFast.packedGroup 6 0x18443018ec7108d3b2e3e18ec98f5a2012763c86d10ce287c3fe8d2f1b512ea636f8ba89d8b21b4761c7b910093b062af858307262bce57982e69d7721b437f4e5397f625bc07a89770e6a257c3988975060223a4423886d143e299473b4d0b81860b9a232c4650a4a1afc3268e5297f72fec6854e3d86a60d5454a4bfb831a03d44bb8e3d0eea3a54448896112ce2fec4ba8ec10dfe1c0c34786990dc63aec40c882503ae287c1ba82a1134e147c07d849c9d8321ac4108eba9c7b14cc3ba84971d2a03d44bb8bfb12ea184421d8ec110d6208471e4ec181ea2c8c4bb4ebf860223a275ec6030dc21bf275dc7751d2a06345334eb98ca2192c54a4eb788be3ad606a847a97f714cc3ba84971d2a03d44bb873312be2fec0c68eb38dbe2a0e54186fe9d5f29c455b4eab8f720b7a717c36f1696046a687c0f512ee1b7c7178c8f90c61bfa61dc43d0b662c12484c1810a791dd63ba8965121225d4399895f0e6225bc0c680f512ee25b474a86c706020bf436b88e9124e01641ef88c7823a343c3b843df92de063436f8eab12d611a402c8969112225844b380c3019a1254463841909f20e4c37f8cbd187621b4433886b0786179c50f87df10420f7c6d38da1191e14f23bac0f512ee24244ba86df0e66257c398896f12da3a54363889112c2259c26782fd124e0c044748eaf01a21bfc4368a1f0f721dd416f8d83125a339a757c18d0dbe3aac4b584691d5d3ac63028b229d5f1bfc756ce0510d53aae06a86ff10ce21ac3fe8e051d53117423d490992da24246854dc99b920f92720ce4110353a8e30585b91749242607a8977121225bc17e8301124e23a47518a65118e14044b58ea781aa3a9660d8846958b2b147214ea381ea25dc5ffc6df1465242675189710daa03d44bb8e950d8e063448482fd0602249c474829d06ea1f0c3e287c70f921eb451787970fbe163c4b28bff12d62c346284bff88d20ebc24a80c31c09163e3f085bf0b1d24260c680f512ee133c265896512d610f4621854311d2206c50e8a2f0e061bfc2ff86130d32242423c81c317fd3a8e07a89770c160bf436f8b230602249c43388e9105616ec6158de49d430db43e287971c853a7e02b84411d3a321433d4bc98c9a0d4c0ee8c8914df29bc2cb4b958c162e545e48b229d3b16cc1e283e29d371bec4318538972716b435e864d17252e5635f864d172939863058e609d3314cc39c4e9786ea19f40c484449d2b03d44bb82ff12be0bf4493830111d222444b089670dbe3a4e08886fe9d23339c1b7411190da287c3dc82e705be0344088892d1d1f0dbc6d08ce68eeb28cc6d0476f945e1bfa3b0c0590b6e0f1425c86c1112225844b3818d02361dbc3b8877503ae28ac5178761179a127c25083e30d321a742908437087e164454a80f50bd21bec4bb4e518f8e1f843e287df0f2e1764474829d1ca13a360668e778a02231a727c5dd1c9d2a662e88a989cc30a742d5864d1be9346e16886cb03d60bea651c5b10dbe2de2650c6c30db52de62aa8dea94bb10f42a040f581ea250a388c4ab094a05b4335c0b5020514de5558d8281eb1c4468d895f01ea1c944ba853712de0c0417e88e9124e13145bc80d51ced14de730853712ca03d436786d50e4a25d40fb85b50b7625cc4b8866b14ba32bc6504a5d9a36257c07a872512ea0a74388896f14ba21ec50f818d194529763888bfb1a36257c390835514b9328e68d837512bd2976388896f1a36257c07a872512ea25b45fd889112c2259c3908de906a61b9c3748c491d1d19ae07a872512ea14dc2da89730b7625c42af89650d9e1b5468d895f0e2225bc323866b0b3e0f0c1e6896d17f61afc748863b0b060e4c1d7896b0966117c24d8807143a11e229bc0f50e4a25d468d895f0e2225bc730829d031a3a6c68d895f0e2225bc07a8537128606341a983550e4a25d44b28a5d1cc20a7424b889112c2259c3cb882b106e328c4b9864d06ea1f043e38a710fc219ec35e864d088610ec3b286970ab631d438d45379a36257c07a872512ea259452e8e61053a125c388896f1122259c4a18a590f821f0c3e287c714e220a43cb87e1194625cc32686bd19121c8433d86970a4614da651cd1b12be03d43928975053a1b3c36b86d5079a32bc65189709d0f322434b85909ceb19bc62486e70e39297607a872512ea346c4af8e951126259474983d30b1a0f0c07a896d0d7e1c445fd872512ea346c4af896f112225844b38e991cea25ac22f849b101a201c0eb8a5d0f3a287440c88751d2e357c1aa835312860c0417e88e9124e081406a80531a5e3a1a73ac96d0e2203d45fd8e931d320f0c39289751a36257c4b7889112c2259c73a835506a606347468e9b8f8a0dd2746c18d0d7e297424d8bcd0d323a6c38d864b18923a32548ca9110493a6e548887a9ceb03d435f872512ea346c4af871112de22444b089671d2e297424d86990e3e21ec50f8373030e39d274cc711097625ba749c0f512da1c445fd86d70daa1c9468d8e9312bd3a5e3e2881d10ea0dcc3908afb02f6194432586e9189214e2749c9751d263a5614e8e609d2725bc0c6837509761f143e487971042150421a83f10096250c180820511d13a4648482971d1f063425d8e8d86ea2a16542854095032a0429e4e8b8abe0fe43138e89996a39ae73585828eaf01f43ab80709d07) (ReplayFast.packedGroup 6 0x1f8441086730a86192c328818b1c2d3d363dc882498f3183c63c8f4a9d13157c2cf8ca507f217bc74443cf80920f3a6e4cdc908f13d2e3078f089e93182c4ab85ff0c2632d40e189069e8f16cc3268cf8990716bc64144af88e203fc2574f45887e063c2a14b9f8b5e15545cf4f43872e0e7450c4f418a3e2bec34c849a980f17fc6034f3f8dbe1c6a781c68d1e061a2a794c3f91e510dc60c6843d06e1218e262843d10c53cf6462833b120d2f8e50e8a2f17c53cee28584f900193ce624a8419077d218e0c0854310c61c0a79bc6fd0d32127a79ac60b159e3c32799c393143a2d5a798c5ff0b052c9e26082c1164d3cbe3098b229df302ec77c4b2781aa2c9a5f9c60b14fb19d453e86fa8bdb0f343dd8bf30949077e2aa86bd14561b7c54a87450c0a194c2f6878f0b3206840ef4f2d8d7a0d4c32b871c88e711cc00a4f2b882e116a20dc3c108361a32720c1871c813b1e36f860b1d8d21d6259851f0dbe219c40e88750df614e43338de89e53100c2894f278c1637d2792c0cf10013c8e37882c906660c82790c9ff0e4a27f278fc41b07813c764f6872513d53c6e4c18297122d3c663058e531e190b4616882d3109d3c5e78b87330e52282a78bc98d0e4a263a78ac7310e6a2632593cb2705c93c4e4c1872913d93c464338ada9e1f09dc1174f0d8c163c22785c5230e3d3c262aa85ad0ae93c1e20485789c83390429e466f8dbe147c7838de90cde19a474d4f0790e621e451788210df619c429c4f05930e1ccc4fe4f038bde1982780c5550b5a164a77fceff13ca12ec4f14eff898212dc4f74efd870e0e0c23f4efb831a3baa77cc16702093bde01583c0964f1edc50b8a4110ce2c9a77ac2d107193bce6d989e511f627e4681c4c30b7a340a778c00900260752597cb2f0cb93bbe1cc85b90cf6212c776ca1d10522d9a469c7ad145e3b8c16f482391a6208a2fcc2cf0d86157c2e185a5194a167c0f586f30bde17e435c8cb50b060c9c05f8037071d20ee36f86bf0c1616e44b8864b0ca21bf47518861087211045388c0d0e3d20de41b887510761fb435f849b0d321c6a67cc3c50d7e12e428f8cf90d2e1a7452f4eeb80b2131408e4ee98de21bd46c3427b84ee09ec0db4ee7802a00340764a4b8682292a730c2c51cc13b9628d853c8ab310f429c45578aae1562771c69b0df90e8e39d87cf0745098e13185430a7a026c0b187449dc317045744edb832e3b6a76fc6590aca1eea76ec6590aca168276dc193011536ae6d5849a9db310f43a94ed7877a0fe43854ed58dc2182437e4ed3831a0dd2763c5ad12cd3afe3058b229d1b13045e14e778ca62a52660ca571b05269e1508611134d14860bc85211982046a6d4c16d0205348639a8c5a88270acc31885830b0a1a340e584130779258e1c9804b07dd0b2e16582cd12c5343e0c68cc5898214f204fc4d50e62113c1f583f10056018c04f80a10aa2138c5c44c85831a2bec08d875110f531f638f8a9d0a792fee26586c51c5229fc5e4c16d177f138c29849758e62316a4b9c1c9196925c6690871c92db031c069873e87cb19f464283e492d7030c08a49679912193469040f581ea250a4b2ca2f0f2925865388c888b1f1b8c5e6858f0dfd23a6354849491271b8c37f48918d8626ca3e5c6df0df629f458247758536063c1ba458f945e201a28cc5210a322a5207ac0f519890f7e1498ba281eb3afc07a897705fe257c36f877518fa25ac363889112c2259c1ef89750b1e23a414e896f12ca13442df80590db639444b88aa112e619346fa86110c061d844b6846917f61e4c10247618d7a19342df829d097a0f142328e9f179236a460687ca87bf0bfc4af877518fa25ac36383df0b921b6c268896f031a343a1efcc7d12d60bfc4af889312de063468786c70eea31f44b58ecd12ca224c4b784c505fe257c0c689730b6e016407a8977112225844b386db0ba23b1c4b882890536155446380d107be25b41e287611da637f416182de91271b1c3ba8c7d12d63b344b2889307a2016417f895f09a22efc4b684bd1da239da5dfca7f01ee3b547468bbf05cd3b560bf8e769da71b043d787b70f6a28ac3bb874d0b22165408d82051b5e076c14d8dfc9da303340bf88c69d9f0b9c16f80d112593b362698af69d8f16ac71a4e958ebe1d1439f892d1cc303141704e518c16215c3ca87ad105230ae61582de91d331f44b587750d8e163c4b784d10db60c0447482ff12be03d44bb8b9116ba25cc73089708b1f0bfc4af830111d20a7407a897718fa25ac3ba86c7031a0dd43e188290b1e25942698b9116ba1b6c4b989710b562ca63058b288b1f0a740c683750f8a1f7c3cb87c700b2131421e88571ca2163c4b84e51831a16ac07a897706ea1f1c72887e112e2182c33e4ba397461c0a63ecc7d096203d44bb8bc381aa2f0c72fc86d10ce1ee43fe8baa9787035458686ff18a21a645e14d0387321c8a63ec7750d8e1b6c17f895f060223a43ba86c71d2a25cc63e89710ba22d7472f4c7d8b5603d44bb8555100a1edc3da8a41144215d463e860b1a053a562e485cd1cbf25d456289649ca720ac6f84bfb94e228ac4b986bd01ea25dc36f864d0e36397c6104b0f8af62c3c5674ba98b7607f23bacbfb12de1dd4729896b08be03d44bb873512be1cc44ba8e95112225844b382fd0602249c47480d51752)) (q (ReplayFast.packedGroup 6 0x15c5d94f7f9e8e24027bec7ad145e2c341704f7789ee14246674f7586ea0dbc17382df0536339c06bc0d7125929460668a5095ff0cd409886f512922bfa6d1c0d31b45319e0638c669ee70a7c1458c749e231ba428d871b0cce14e2749c78d03c12afe1cc8abe936708b445845cb942e3c4222cc94b1a06254215bcb3105cd0aae30c8ac084db1c7c136871a83bf15c415b81df12a20aac7498f7485571ccc0ef8951060e239c4d982ab0bba174422c42ab87f21be4201851112a20c1c47382db01aa0aac26a8dd1089e2e241598805120e07442e542ab860e239c4a8894b1a06255c2b08c5b05560f3c32c859e93670fe40ef86f9080614444a886a70d86217418386d1013e239c155845992960ae668189568557188415542b78e66077c280850b1632255415c86df108e26cc430886d05060adc1598a710f3a3ddc35386c50d86254c4ac8de91ee6191c4ab85d10c422c1c22c4f7791ce3b344a5805903f608140ec85ab0b6e3b744ac42b9857226ce3998f7707020d3c0ef850112aa211c4308a710dbe2bec4a986c509962fec76689b29ef31e741024f7783be223c4a78edb0286065c7bb8f791286290e1608a4315ad3dee2b082129ef30d84115831c9eef077c58c895103363dd674689548b971edc3da8a411442371c2e589529d2713d42828cce9a6328745d541df83be2572458c6f31161172e2e589570ac21744626c6210b09172e30c8d0319ba252c2e5895883bf1cb427d850f03be31346674b198a1613e466747878dea04c4190477d8be61df22b8c30312490ea638981df8a1e13ec3118cce811f0d444a186f112ba077c28f808f031a1b74541410b88be371c58c8479021615c410241df86a2250c37886f30dea333c1b486ad0a66254c0ef895717b61ce463f41df92a6133c1a889430de2257437986f5199e023c0c68407129a22344a3835506a61b7435286af0dfe2a0c430886d10d6145c28d87170e3228ac50f8821094a150c1e183cd12b215542c885b103be026c769408f86a2250c378895d0de61bd4667894d111a0d541a986ad0a6612c425d84c50982254c4a5895117f60ea41e68d310786142c20f841512b2030c462808f1cb2255a047c4bb0962063436e86ff10c221b45158a1f0ea21e1c5c9813d027e3a4c1f9804b1da6045404780b10edb1ac43b680fc9ee7155447389070b6237aa757cd831d5e1f02749c5dd0bc6282c480895b13b626b445b86dd05fa3a4c49f4af793d63c7457b4f718002013406880fd02293dbe3dc8ece9edb016408d4f4386de1f043e18a710f5a1c7434a82de9e7718bc3108d8696e72dcc5b74bcf85aa159c0dc8bce95d73cec79c47118b7a0812276c4ed1c1915162348a550e2205b479c8009020513b67b685d1140a17242ef89030bba0f444e286c512ba340c4f6846914aa13b42a285f189c632f2276c95d05fe3db42ef89030ba2281416d85c90bba0f444e285ab1e861b141848d0300b2040407f82f313da29547b784ed0f6a2bac59580c301ea34c477444ed89da1d3410282830be2361c27e85309edf281468189ed14aa11a402c82db1412155435c8f6f15d61d34510820519ba15dc14185ff07261a2424a85f509c615ac6c3800b0a1603b27b7ca5508d2033447084e30a0232f27b6c6c50db53dae2d885550e9a288466e85770bfe0e4c34683f305062daa7a1c6c515ee1b144e28f4314fe27b436d85d10bbe28144818d031c193d0e36289b393660f427a0c6370c4a361a782c2290c4a19642fe4efd81b2117c2598bc49d8337042c14e75884a39d2744c6c31d113a7e14f8e9e9ca316ec728470b8c5e1c2a189c461062533662dc8cd88ed30e1c3b44e2190ba3882099c00f0265372e2b48dca9c3710bc21985a28ec735543b14d5d8b66386a3c4cd5d0f111cde2e28ec0872b3bf41ca45ed8d9217b2155c737055537163668dc490a716fc4294caf8d9632ba131cd6304c53a7e2df8e9e86271a641894d658b76359255fc5bf157d3b861c18f429d731afc7a04eb788563ae2624c4251891146621485189bfb00f46fe4a7b8d7a29ea606c4291819297e35f8a5e98eb10a463a4b298b6a2ca21d1c3830745119637484649c4f0cd47134467870e119a3b4c03d0ed132f63668cbc99631b3465848b5865622d24d1c2d51345393e2608eb6813f177404f4e21809238826eac6e31ba904ce37a813296e316bc5b84b8b8abe2e2a700c7311c9d372e16a8e00859b0b346e54d578dd2355a692c55f1a492f6e3178bda982701046094c6b803231aa257c6cd095d3b7e78a8f048b97172c76f4d7d8c5a3b8200cc62b003135ee3138d7c9ad335a46bd4c7f8d8a31fa407c915101d3ba63798ee885970b24165485d809221721e9c04907a50f4602483d0932f01d44cb4d9388c2118c3a387d90fde0f1c6c94f698b6a0a740fe4f678e4a2aea3ccc79905bd3d9641e879d03f93b5e0e68ed70b053d8e35385d704252a360618a8c9ec308a41924f5f875e125222cc4590d053d7631587129eb710f42d983dc83a7074c1774f598bfe1c0a7abc4f109fa005a7aac39d0aed3d4e4978f47126d3c3e3058b0e921f15542d7857489d705bc2758530826704cc16b80130012100c4878f0f064937de6fb87209ea30ebc2ed87e69e9f1bb431387129c2f16e421e84c50dbe182c37d8e9b10ce21a443585230fbe) (q (ReplayFast.packedGroup 6 0x17341e94f89866a019426981470d660b5411386af063e093c1048a4b002209440db82a705ea0c22104c22705aa06e45e88209036d019628080649e6b06f42bf82589b9729c436f8c88965329cc5944c2f8e0621b43dc82df0e02255a2f2c93f053a23921b8c36d11a61f0a0f1c2d5044e0cd418f832502d2093c008800b15fe0aa40f1889880cb0b5452582270022002c57f833500ca268c18e8079025a0dc41548bd111310dc619a801100162bfc03289a3184e1ab45a882d50d5237c4113831d1df204b41b880790dba14342f28c2f1b963cd25a8c1bd0c7a2d4279ac95512ae25744ad894b1d4710f47514dcb9a360bec0d482590bfe15fc6e589ff13f227f479a89fa9b972cf44e28a0b1f2227da617c065066a089c008800b15fe268c1418c1c972b23ec14e89fc8bcb26147c48d1b12890dc65ce8c1c84f71b5c1c040658a1a089c19a8011049e01941418271054e17940b4808b055a0aa41b88259037a09ec4c3898d12fa263c4c488eb0c1616e4638843d185d09ee19a824f044e0dc412c81af037a019400885e502d20aa418d82a7050637c428686a905aa002c57f827a907724fc4978c7111c909ee35c834f0e7220ec1b687c10f8e29c43f0850b0906005c36d85fd0b56191c5ca89f713ea27c4305827a972b2e5433d843d135e27125cac9af14150dc6032801100162bfc124837105ea372c20f8016935f1b7c57d483b915626844e789bd13fe27e44fe883b13dd0dc6008800b15fe15fc2ff80650bca05a4154827101160ab411382a705060d3c1b880c3135e2e544aa49af935e261a6f8c4690996051a5cac36d0f8a1f1c3b987e1172a252c21e88b50cf92e564808efb138526be4ad894b087a22d433e8855143e0db44a248b58cc616042dc88fc8bcb089c008800b15fe0cd4458850b002d15fe31488b486e3089c0088065014a093c19a815102d22a1a13dc9ef13ea26ec1b8898480cb093c35482d51496089c008800b15fe0cd403281e304ae094444c857f035206bc2f2827b0d5e1b640a3427b8d722b242d48469079d093e113801100162bfc19a82d500f201d400b83610ad222c4379816910fe0d9c13d827f049e17f20f1c2270022002c57f833505aa06e45e889af00f2005c2b488b104f637c2032c2270022002c57f8335172a06e45e889af00f2019400b81e3116237c60b4808a972b0d3c28686a905aa292c113801100162bfc19a8df105620d741b1808b00ea26bc44c81a9037a06bc39c86db09960f3c2d287051b2e3e3c5ca89ff138a282c7c8cf4714113e3e4fb89f513e23c644f94b959f123e3c7c689bd13f22e544fe4f8f938224f45008a07053a01647284f8d8d823e2e28f8eae9f13261c4c6897d1e8e262a6f8c00b00ce0b54525822700222bfc19a830906f20d8403a8257113237c40554f7f8c7e18ac00b4df1882e115a354c6a90da6051a44cc2570c6e2262525c1bb149522d631e80168e0b23ec47888f91efe23fa0a3c2270022002c57f833505aa1c142858017134615a445886f302d21ae436388b5150e051c12b862b0c4a2f440a382570bfe29241c986c30d8e37c27c2c93f191224f279bca71194f329c4aa4df19b2e37c2771c8fd1206240478c88fe9be325744ab8e530af52a1e1388a869b2f365c6f88a010b6a280a6f8c5b10b76281a6cbc8fd120216b447f4b75844e0cd416a801104f60944543c2a706cd29260a28494916b0ebc5434705844e00440058aff066a0b5438288b5037a158c13d8a87076a005c31488b104b205a45244a878ac606f42c4850b0c52005a45ac2270022002c57f83351e72142c0a287f99162005a382c01100162bfc19a850b134516062c085bb0b7e26fa2c0ca030b7a270a2bec98d12fa263c4c488eb0b7a182c5ba8c7083d306a40d881e9135e22d2239c3b101ce1252086c6d70b86157c18082ff05fa24e4382804703d611cc08685810b062c1c01b838b13ca373406a89ef1dfe15f2086c6d706020bfc382898705fa27f4657810d13dd16062c086310d02073c01483f288e71b5c18082ff0e0a0bc40f580470b860bf449c86c30abe27446cb82130b0e11cc2ff89e507260ecc1c589ff01aa37344f78ab50e6f1ff46f847058b860bf449c83d50d86157c2d28b450b420f0c0248db30e0a365c109858710be279477f83930766035455a8dff0ff2200c17d81d70f7203dc57e8be08e0b170c361855f0b421c1433f87390bde19fc2c086390cba020422d83f30052018a382c5c30d86157c1ea85a51b662d1417e8705127104361b485c3061224e447d81d9021a27fc49c84970abe1c34382cb0713ca3bfc06a857d88be1cda239c55f1b2e161c38286390c4e0ecc35c8473071504362e1855f021a365c10985870bfe27941c980d5156a200c3fe87b910ce3b8c170410d8b860a742af810d1f1217fc543410d853a043406a810f13ca07ec58387950bfe234a086c6d7053a0b9c3d787b70f6a285c0eb8a410e9a1f1443381fb06da012c08681130afa0fbc2c183c30bfe3e0479b457d9c8626f433183930afa0ebc4f28ab513de3e142da8caf13f53e160c48177053a273c45581fd040a3e14134804d022627ec0ed87889f130a741ba8ae50f8a03543cb89e51c862c1c4de4f87819a05fc5724f85853a1b1424b8e4303fa26f46d981d90b9a16927c1c41f0e253e0634786fc9767) (ReplayFast.packedGroup 6 0x15f42ff8925066a08244a2457d8bfe089c19a82b105fe15f432e82091bee260a104c5bb044e2be41a78c270dba1bf46f288670d3e20ac104465d925224d44978b6f10621e74721457d802617342d085a50bde0f3432e827f020a346a1e0c065066a00440058aff044e093c0dd81af0152095c14182a704e62cfc648860b0b7615f449a86df07820d3c56785cd0b42169432383cd12e22dce35f893687830a0c2c681b9037630541e08da50b9a36fc5b9883a8afb089c0d781bb1e6a095c64885bb0c160a0c0dc86f917ca0f046d285cd0afa2be41a78c270dba1bf46f288670d3e20ac2ba457d930625f41cc857c97cb16ec30586f3182a17f41a786470cea1b7c425897110522f92648c28313d624fc4c68bcf0c8e0f0460a834f17a30db453b8c56979f36942e68df0967f089c127833504ae09cc59f895a950f089c127833504ae00440058aff150e268a5c0ca87063d2b3e49a860b125e2b3c5b74b3f8376089c008824f066a095c15381b904e6021403281af01522a1c61386f3078216842e685ab124a25444a583991e1d09ce1138011054e06e40dd833505520ac418440a9849e089c008800b15fe0cd40548bcf04b2095c0dd82a903c60ac4378895c815300440058aff01523dfc69c8335044e00440058aff01523dfc127827317a209440dd81af035201944f685ff1e6a307400b85ef120625044c78a0b053a28145948a0912ba1b1c2d085cd167d2ca62dd8c9119b909ce005833500222bfc113824f1e6a02a47bf85ff05aa0924139890307ce04b4192841f1dd109ce1418a05141616ec11382d504e607f459481d9105606dc426856714d22822139c795105233742ba8a090aa606dc0f5895c8153019419a801100162bfc113824f1e6a0b54009825904ae06a40dd81b905060a9c05489ed1176277c4d88a0514162504481898f0b762e0450482730c9a257436382b11dde0d3c61382fb0d5e1b7408280d51a06125c4e284cf19d61e4c610ca2b14e22e4c69a83c3184133ae35e8555040a35840298ceb19cd3bbe0088227066a093c12b8283054e263c7778ef38f820db2777c335049e089c12c801100162bfc79a8a050372240c4ae86bd0c9a26c445d81af145629c47808c890e42077436e86e710fe17f40468017080e31d428289fe84e709cc32f4b81866a093c11382590022002c57f806504ae06bc0d482d500261b0c5c08df98b9a16842d28273079a11d435c86f30cb92e060548335049e089c12c81b9120606ec4a0801100162bfc79a8a0500ca27b459fcd0313890f06139865c8153089c008824f066a095c1538259037206ec0d7806500162bfc79a82d500261bc418f832504e205a415e80a101522cfc5c0892911d626244c1850f06ce0f0400b86c70bfa1ae432f8475187a37de681897c967f089c127833504ae0044153825903720b54378831f04e20af405480a1064a05a40dd81af00ca002c57f8f3500262cfc4f5893f1202143c1b383c1002e1b1c2fe86b90cbe11d461e8df19a06270a5c0c335044e00441278257054e1bc412c81b905aa0c7c13882bd015202841928169069e0a0c0dd81af035201940058aff1e6a067c00985070a1e0f0400b85e70bfa191c1b3865f0d8e1ae422e8475092e30f45c089bf13ce27e466688fc97032e0447888e511ee23ec25f843d01aa3bba5c0cdf1125e24d449c8399170137c66f88d36987b133c61e4df18b7629643e087c30f8a1f1c53887ad143a1e5c3f087211cc208146b08d6d0cea19ec28d803b0c1a14d475a8999143134de4f28ef30b4a340c2e689bc979f3dfc7a04b3f866a00440058aff044e093c79a8a0514061bc400c81e303760962594c1fd0aea07642a981b6960b34dc6734af98b7636043e18a4b905228bc59f49af8dbe28cc1b64967983a268a127c01100162bfc19a8079049e268a42fc1e5179d1aa614182a91202105e3268f2687cf00445e882ad15f1082612b85ff0ae9051e36f8c8912ce21cc14e88291e1a2622032c2d5044e004419a86a91be2019426981470d661abc18f8325049e05a47c481a91f26095c1f3814304110f9e2e68b9110be1682104c01100162bfc16a8a4b0a1a37c403284d3028e1abc1138335063e078c1278f350d6608241a7850107ce23ec47c88fd1206240447f89af14e63c321f3c06509a600440058aff05aa292c2868df1028e1abc1138335063e078c1928169049e3cd435982091f26095c1f38501009617fc1a7841706ba2c144fb89f513e61b7c5948c88960b2c144ad86df165226bc64489fa965321cc41489591e1a255a20bcf8f1b2e0d3c20b8b0593fe282c5028a09165a29cc66e44179f1a105c14e82050f2e1f146c04417930e26244c58b29135d0f9e19a806509a6051c16a82270d5e0c7c1278487002237c419281691f26095c2ff8f8903521aa4359820900162bfc79a834f1496078c2868f91086a105c00b85ef07ce0fbc2d485ab1f2e265c582835d1f1e37e46fb89ff1f32282a6fbcdf71f1b27f44c68f8d140d37de7ca89871bee262a7cac29d1f292c161a78df9160a27fc50589f71f3328246fbc51f0c9a37da582c95312aa1b7c57d887310ee20a43f08959160a33745014df991f623e4481890111fe147c6fc4f978a023caa7cac67d10aa287c1b643e787ce16841e94f9389a609c404580a10152121c7c8c3f307da))))) (q (q (q (ReplayFast.packedGroup 6 0x28c456d40a58b9a1eea033c06510be050c473806500ce02941398637028608244ad40a583d2019605282fd00c902a60af811680cb02a419a8227014a00441278067056206ec0db819b0506051c1a78c270dba002c57f8f3507ce365c032826f0a0a078c0fa82510dfe21b43dc879d05ce043c102426f91fa1aa447f425184a224ea0facdb903e9094620b893c83eb26244c583711319066e19a82270335078e4f5893f1d1a27f20ddc2a90c6e095a0a3c335049e089c05282b107ce02a4008800b15fe3cd40db8335028e17fc12b8283135e26244c58ec7131906e616f82e701b624b20a3cd970df23b8c0a383c10afa280a0a3c98b028e2632052c0a5036f089c19a8011054e066e60e8066814b019c19a8227049e02940dc841f04b102964738227066a00440cd81b7014a0c7409682a912b506de0cd81f700ce02a419a801100162bfc113824f1e6a095c12885ff0c6e06ec6cb8c2f127d02960cd8067066a089c12780a504b218dc4ad40a580220294141834f033602a419a824f0376256c0f1831b02a2030c4a289251efa34ea0cdc1f7066a0044113824f05aa198c0cd81bb04a202140fa81b70d5a2e020fac26f03e90dc63058b28833702a419a8011049e002c57f82271e6a24940fb86631b2e255c3058c2e80cf0cd4008800b15fe089c1278017134615a445886f3025a019c12b85fd055209c432f8067044e0cd4008800b15fe005c458812d02862a1a033c335049e089c008800b15fe005c458812d07ce268c1a780a91e6a0dc41f4819b11fa23ac033874f11fd066e16a82270022002c57f80170ad2066c0dd81b7066a268c12788b1025a0bd45ba419b866a093c113801100162bfc00b88b1025a0f9c312837107d2066c19a801100162bfc113824f1e6a365c2dd80671311066e1f483710bfe0cd4008800b15fe268c1a780a9044e093c79a85a91252066c0a3898a8b530fa4008800b15fe17fc19a824f044e268c1a780a91e6a019c1ae85a88e9f3c3436f8961104d16a64ab85a91e1225622d4c8271b9625621f4c3710022002c57f80170c4a0cd44d1898d06ba256a1b8c01100162bfc00b862506e20cd41278227116204b41f3890101523cd450185ff07d224fc0cd857d940e11667298cdc87d30cd412782270022002c57f8017116204b44d1856903760bf45ba43718022002c57f80170c4a0cd41278227116204b41f389a30ad23cd4054837107d2050c0cd88e503762dd21f4c6f91dc50f061b483c086e30cd412782270022002c57f8017116204b41f38f350c4a0dc46cb80a906d217fc4d1834f0783051c57c8a0086e300440058aff002e1894104c1e900ce217c2b3824f044e0cd416a8371041209440db826f05790dc6005833500222bfc0a18067010201fc1b3841f13450d7e50f8a5883d3050c19a801100162bfc113824f1e6a255a0cdc143066a00440058aff044e093c79a8957066a089c008800b15fe093c79a80a90286066c0f482730bfe30bc2dd895a84e71b0c1278227066a09640d483c0849313542e683f2841306a403386c3041107a642f82db049e089c008800b15fe0cd40f188990de6005c31b827304b1066e42f88e70287159c03283350022002c57f822705aa004c15881eb0d96050c1548df9066a089c158801102860aa416a856703d606dc0dd86cb00ce217c0058aff049e3cd40cd893b127e0824472419b866a089c158801102860aa416a856703d606dc124806500162bfc1278f350d96019c42f80a903360f0450189e713122b144df419b917223f447b890111e2394c5b741438336089c008800b15fe0cd460e81430ff1066e113824f066a095c36581eb0ace02a437c80650022002c57f8c1d06be005c37985ef10fe36942d4819b07d2265a0cdc2d5066a00440058aff044e093c79a885f03d6159c0db81bb113201940548371033607a406a88f683d3093c19a801100162bfc1138f3500ca02a416a856703d606dc0dd885f11320dc460e89a3069e095c00b85ef0bfe07a21b8c227066a095c16a856703d606dc0dd86cb10be24ec49f857d11c9066e42f83350022002c57f8227049e3cd412b8c1d002e17bc16a856703d606dc0dd889900ca02a44d1834f0bfe066c0f4c1e914062f3c4f541e985aa089c2b381eb036e1b2c19a8067015200440058aff049e3cd41048989053a0dc20cdc8fd11ee23c41cc874e80cf089c008800b15fe0cd4153806706ba259a033c85f11ce0b54113824f066a00440058aff1e6a019442f82a704a206ec44c89710336095c0f4856700261b0c39a8a1306c203cc0a8831b159219742c0806701561ae421a845d167e11644ab4be59a06252a59fc93b126a24bc02c84c3073237224b8c01100ca002c1138335054e2bfc05486f906bd19763618c7686bf3074288419b866a00440058aff044e0a9c42f824f04a206ec44c8f3500ca095c78f85ff03d20b542b380a903363b6c0cb8f2b00c60d7c613831d0d4a1b744b88b3f1df20bec32e4b3f892e2cfc4fc89391a6e23ea59fc2570bfe2cfc47b8acf11c92cfe12b85ff167e24ec49a8cd9187a24ba59fcacf13ce2b3c4e388a31332163470b8c3d13712b3e06a84c11cbe1bea4b8ca0313d624fc48089fd1b86340c4fa8c3d138519764aa89511b86254a104c24f00ca02a40d781bb03720cd4008800b15fe089c1e082491132) (ReplayFast.packedGroup 6 0x29ec4368867087a27643ce882b136e173469143e9804216ec28f84bb02161b1c00e84330e52260414e818d165214f44ec882510361e7441486d51a45042e1f3801d00420fa44ea860b13c21c9c39489d1130212ec14e818d0d7e147c29e8819104a206c0eb879d143a042c28689c887d307dc010842f010610b408189d907fa0fa44e88f4707ee07be0f789b687d3040c4ec8251126600740fb8021132a227c21187270e6a27844c086df0c06184437f8761022226dc5e185d707d227221fec2511266007425883fd13a21c9c26889e1178627221fec4b104a224cc00e80211e8e147c4db84d31392117c75a87fd103a21d429e89e1031a1ca44c043f78042040c2eb89d91e8e26da1f3c3e704a224cc1fb83fb07fa208c01083db853a3e1a1e0c1bf039a11b41c743bb88be147c72043718c9a16d4149831b8c2637d2153c24505dd00764a7801d06e107be1f58ac30766018a0a6c1b103dd00764a7801d02970bfc4c0401d803a052c010829d0c9a2f420a5c021003a19342da829d07f60ff41fb835101ea052c4f08ee9029a19d42ff871306720eea0a6c94f0d8e0d3c1a880f503ee00742c6814b13c216a410a83f71dd20d541a980210b6a0a7444f842310aa212c3d5879d10520534029804d054e245411b819d1f0e1d5a153c3370e2617fc31d8cdd13a9067630a831a829b008414e820482970074010864d0b6a0a740a583c10cf5052e010801d0c9a16d414e8f2713aa253c363814b088611044e88b5f136d052e010829d003a16d4153864d1bea184c48a8f2713aa180c30885ff0dbe0d541a986bd129e020c0fb866301120da415e8995113e10bc2118087085a10c454a83db0e36146c60689d1139a1334257855104e606740a6814b04b50f6e010829d1ef221ea153c0210c9a37d430186110dbe0d541a98995113e108c1538a950e921fdc1e0867b07b634d43b7887287b7265444f842f0862146c6068445139a0f641ed8e291baa27221e0c6df0ede212a153c093012e0dd4123ce2d0cf50076010829d132a227c21189d9020627542dd82470dbe3c3c3058e511bca2e9400e801f125a025c673424793b2008414e83fb07fa0fdc4f082a7069e0d441a9835501ea3ba412383bb9f0e208a123c94f059e008408189d50b760a7433189951142227c211808701060ff41fb83390a1a141c7128321063e1c4c4e489d1023e2cec2ff8641113a091c3c9879706bb355c4268c8c848f040c4ea8021053a0fdc42b8ba9009607641238e1b0b9a0eea153c9d90206275400ec021053a265444f836d0f861f143d6879705be0b9c42b8ba905860b1453b801d0e7e194474941038b860f02010c2a713022774081873113a20634010842d08661b5434382830e4a278436f8db882070d744ea802113ba227c211842d08661a0c34485ab0bbe17242ee828311ea27644db855500b2040c4e686c1078a12f44a782fd126608143c987950f36075c51587ad10521f8c2ca85911cc233742bb8f5507c6076c2f4840b08ce3b8431bc5250935040e4ee85dd136e177c47a86d90da20d744ea842f010e10c471484a5094e27242388d0306e2040a2bec1d91c750d7601089dd085a10cc2e886870d061ccc39289e10dbe260439889d105060aee5198ed2805700ac0314273839606f43df424b84a6096c03b889c83cf07245dd402184e617fc4ee83fb07fa079c4ea8c690c623cec4a785d10782276448a81f70112020c36f82ff13020aec5f3873113a20bf41478995113e108c4998b23158221844368a71143e1ee4796836d06ea0b7c1738355031e0b0c1628021144d079e13981e70bfe27741fe83f70ada092c48a86450afa17244a782fd0d8e27640fb893319ba20c450f87b9165603d42d4834f06ba30fc4c045a9859e1bc41fd8089010e0c7c1938339026a02ec00981f105f515f62b683fd07ee191439281f70112020c21684330d160a9c15d424b84e607dc0f385ff13ba10bc1fd8089086600647a0824b0afa27642e486c30b3e386c35686b50ace07bc17e893305ea2c8c18f886d12d21ee4595457d8bfe11621f4c42f010610b426983eb15860ec4031424b87f63d042ff824b085a10cc1f489d10e621a2c2e4845913b10fa64ca889f08460fec1fe83f7164621b44338a1f0f7220ac1f48be70e6626042be8933165603d419a8823030e3dd22bec3fb07fa0fdc1a0832f104625a40c38cfa87d3172466e89d8878310bc21981e98d862f720f3c9dd07f60ff410a81e7003231ac63481e907820a9c0448083085a10cc15d87250d150f0647a85ff0b92276466e883107820f9e153898087831eac18d437185fa24ca0f3c9e103ce0a9c10a8915130217fc591886d0f5609cc18dc28f04710ac65188b22854f0bfc4a741e783ce277431889d513c217fc59188671056253c66e8241860223d20f3c9e113ba276415389d507fa0fdc32282410bfe10bc21985c90d86386c5f3859f0e62154c4e882b103ce253a158c6df085e10b447a86fd10ce20ac2ba85790b7a0e4c4db83eb099e134c4e68dc313910a9e1fe86310b82388c70d427383d223d2137ccdd14462caa128c2fd129d093e56a8cdc8413143475a89c883eb0c04183894483d30fec1fe83f70602333a0f1c30106cd06ee3078f4b0b5a32fa0dbcf4b105621342d6819b8c1e0a5c534414789aa13341e7414386da)) (q (ReplayFast.packedGroup 6 0x4341fe8995135f0bfc4d1c95d09fe25524cac98f11eb13fc4c343fd8d761afc1fd810d0d7a260433183fd08ee14cc262899511ea268c5fd842d078603345ac8c4b1871268e17f899491eb1afc47a499791ea132c4b886da932b1aec35f83fb021a1af44c0866307fa131434a8985131e11a4265850d1192259e06681811c0d0ff668383fd172214cc39389669303256417f898a87fb341c2e68b9107fa25c63948d3887fb25144c2897d08d2132c1fe4969878629fa4b1c0cd164125860ec87b50e9a0802499ca7f05f21692458c0470b49043635e89611a26258408682b985fe2542086c9610572198c34986950d760354458855f0b860434260893312c632942cf85ef0b060e4c70749638d7e0f3447a49339162170c08684c112660ae44b086631d120f0c61c8d049267035434a8932821b22c42e189610572198c35f86bb021a3a241e78d2112c2245617f8954821b15b41ea8dd1021922c606a896105721afc35d88b112c624544b3896913e2255c29789f892d31a4434a85bb0c162894171496793fe27dc297895c92c725844b18d031a09258e68c896185720fec35f86bd0d261a5435d898b128a26144c180d512c2262468182e312fa1edc2978a41130e130475a49619306035444a897f0cc61a3c34a86bb0b8625844c38c5b0a5e30d44be8e89131e016426185bf078612b457e87b70f6a1ddc3f1874d16b604641f18153088206441458c7092c3170c4c180d50cc61a542608caf12fa3a2402c83c3168e24ce56687e485730fec35f86bd0572262c4c289831266228625888a0926703544c6893313122a8476f84c117b124ce06a81f70d261a5468182e312fa1edc3fc8a411b7a261a15cc6bd0d7e0ae417f8932929f26ec4f18d0313e124ce4ae8ea712a10ae6689891511ea0ae417f833f12b6252c46285c912ea29444aa42b9803a1ca448a82ff12b6252c4a885c915ea0ae23dfca030f7e270a48ac729189e23d617f8952913f1a4444f48b18982228606a8bd8913f183c44ec5bb0ae921d60588129156203f22fac6930d2a035462884c30f6e285c520886708fa2c8c1c98f308a9317444ba452f8b9a316c1d6c4cd1b9a0eb42e6852e875b007426683cd0a5a17342d18b1d0b4a17d40228567072200341d6844b07d514be00e83cd1962373402381eb05e207b417c8d670f7a14bc2a4808b00ba0fc2086c9ef12aa26f44fc84cf021a2a821fdc64507f5217e2e48c5a8ff30f3404f47f58b76215c4b185768ec30f345a282f50bf1103640187b918a10fee20684b107f61afc34986950ec227bc265874f13c91d8625886930d2a134426689e30e9f03545e2441793fe13344fb440d8d7e1af43498695081a1d844fb8a0912ba1e64505829d082e2384280850509ea27b46c380d50aca1fd45028aa10a8e1fe43a789c48ff32d1417c87bc8feb035434a86bb0b76340c60089c503b2173455947998e6213b23b0c4ff0a0e1af435d87270db61d843cc841717d2233a3ccc7270db61e644e08e01140d1e6656885cd13851d8602c879915a22a843b0829d14061efe68189ea8f3327a406a84c317b11d8635d86db0b561a543cc8204881b0fec35e86930d2a27ec4ff8ad118da103420b88d90a1a279406a874f89862f12341c0371bfd105e34a80cd15562992206c1f707f62e544aa86bf13de1af44fd86bb137a36cc2e68caf13f216ec2068bf71979103634a86bb0d6611a42d289e503b2035460043fb8d7606341fd84b1098a1304322840d13721a0c57b440d8c8a0fec26084c5096214cc35f86bd081a1a2420b846913ee1aa628688d68d13100c27b83e8882f10b4354850d13ee282434489c4881b1a5406685370e2e0d541fd84c5031a1afc17184170f6e0a3c14e829b0eee1e14410813f0a7e103422387f50fe61dac3ac8f7100e51aa621688dd11ae233c344c3cd19791a0e14e84168c8b1a542d4c7b305bd15466b489230c62282a211c18d0d263ad440187fd143e207421144af8d1e10ce54186ff0e2e28e2218c4cb15a1006678e891700321c4a217cd690a1a1c4c39288de885b25744a8850d1189108e29e871706e5105e34a8c5706e90ff615e8dc487f7063434a82df0f6e285c41087c51b061c5c29e43f78ed603f21f3c3e707d327b4470850b09f2361a1f3c6f106363c7448b8abb13d50c6e28684f70a12208a15ec6b3079a13242f88a5484e70e645ab425196e22af43394247848e0dca125c729065a1c4a120c3c51eb5082637386e91c122e4a0c2c18f05420dd20a5c4430309042e21e85b30f95040e2d6841681af0a5c18d408989a637ea043c3c5093500764a7801d0481020e30887028043035c173401d929e0f9c1288933003a07dc0108663114210bc0448087010610c40858e29095e27240a589d10e4e1cd44f08981057a0a746f989d5020627642da864d193237d407a85ff0c26245413983350495052e0a5810b085e10c471489c9098214cc00e8251126603541f380210cc60fec1b488830e7226dc26784a7197a03dc22e8b690ee22874104410b821627320f7c18d02230a745488a5c8217094449983e7003a265444f8423021607bc4e887270e6a27844c086df0df604445e18501139107be0fb8021085e020c21683e913aa040c1fb89d907fa3d1c0f743e98a3e12ec08586c7004210cc2dd83e913c21b7c33786fb1d36) (q (ReplayFast.packedGroup 6 0x2efa6dec7b91ee906c616781b09b732b8c1b74db39ea624fa6d4ca7103ae2adc4e289f7078a3ae26d2c71d1e5a194c63a4d7f9cc62caa6bac9fd172a32626b4c3471ece1bb43778d158a1e216a2c7c93512760e6468a417b8dbe147c4238a830b1e21ac0bd818f10422a5421b853896df1bc45b74a5794ae33ea698c7ad1a6134ee7b388de9a6f0a3c1b68d219a421f0241fc6ed107d34863e18a710f5a2c4416f4d1d870a0e1c4ce81f18a3e126a0d8c1b103e1128601e80410941344e31685d30b0906c617d81b1063d07c617d831f04ea07c2675c51f19b3061c5414cbf851e0dd25fec0d917f9060e0ba81830e89321e28f8e84884f109c6434c9f807a01045f088a68043008416f4c938e8a339c1448372992313dc2848483185e1ae4202800d002e00541c8497793ee334c4bb4c8d82f614f263bc82d0af52bce1cc8af298db061c7594c6b8b863a2262bc037039d2f9e1a88ce11ae1036e22f8be6815f0a3c3d787c105be0b9c1b680af0586036c6ba4c518582334c755887a90030a3c57244ad81b21b7c25686a11001312e19a80f4987b148c55b4c3996562aa468e41ed8d9607b41b182fa8beb2cac07a4433831a1a3c260843281830b4c23880ff0bea030261ac4f90a16318a617c6ed1cf107ae2b381ea90a7063408688e5127e1794666871510a5300635f89e297ef1afc4dd4be981c603ac6b34b73821a2dca5f3c0d91c812abe2798cce8c2b0cf4557452f880a14ba037c61500de08f25eec4190a212f661dc8bd7839616225e7c6bf13e92ee635e8a08973b1afc4f74b818d7e27da573c1c315cd2aae349868f10d21ffc55586fa902b003400a801710292dd627c8a8496df0cdc38941eb83d61692555c4790bfe2aaa59fc693073212fc23c4b318d7a2562590cac111892c7635f895295ff173c2f183d095fb0db45dc81fa95e31a445784af9806e140c1de4af786a203d257ac18719f92bc62de8c9e95d718b46be8e6d17152b3635e86bf13e52b265428ae8958713c45c4499f89e2267a560c4fb0a1e333a43ac15910e92af63138588957738944284ab38a12216a558c339064129561698ef4933f13f4263899f001a00541c68a5495570e4c574483f801a005400b883e90b70054006801710b52a4600b81ce950f00340e74a8587720ed42028015002e0e2a53dc3b50c7a162a534c017101528c64c686231afd01160228049095513b651884cf09d928c64818a251389289e3478778944b281468189ec9447279450dc50711a9284e4e28abb1221057e0af811a93c30a5c76949dd85ea16924ecc50918bd14ee7a6853a922b24544c349d5938212f44f949d193a223c42d788fe93a316f42d889c0939b0634542836e8a8b11a42a284aa93931acc243858880cf36a4252401d803a019a032c01d00c926de00e8aea8aff00742bf4899803a22624cfc01d1ead266e00e8f34932f00747734995803a2bd2006c01d0019005600e801492cf00744cd4963803a267a450c01d1739005e00e801685530074154487f803a286a3a7c01d10fd0d8600e8360811700740454195803a0652341c55f0c622c1a322ca2505bd17d60b584a8876f18f40e583b70b1514be00e8c15133e00346b3443181aa2da2211c0f5075b324c67d4273822e2f5c52e410d821a09cc35f8953099622844a842dd860223e2086c30104e612c408686bf0d261a5447c84cb0e9e23da139c10d0d7e1af434a83ad04e625644a988e712a2173c16e8e4d12ba314450b886716463d244ba895a85bb0eb4139895101aa1a4c347895509820b74400895c85bb0eb4139895112aa1af44ac810d11ce2534568830712b60b744a2440d852e2bc46284273821a1af449983010846103435d86bf021a10c41d686930d2a240447b852f0e6223c455084c304e5108e206810d075a0c0448088f711f62b447468902881b1aec35f810d0862108c29783ad060223dc206810d075a0c0447b80d50d761afc21884230a5e23c44ca89030c8a23f42af85f4881b23c426186930d2a1c9c550827391fa10341394423821a0eb418088f311ee23ec16e82ff11d50b7626086931d6a1ff440e88030ea2287c06a810d0d2a06347408b6908460b7408e854302c20a8476c43ad821a1afc35e84310d060eb44ac88e712b6173c4ba8ad112aa2fec183895d079a25144b1894a875b043435e89330d761af408686bf08620eb43418301120217244ba8ad105fe23ec48188eb12c7063426284ae8d071a3c34a868312ce13fc280895d12c623124b3c683021a239c35e86bf086225642e78307128a1aec36d866308d211dc34a895517f61ce40c683cd0df2252c21684c5019a381a341c6bd021a24cc086868f0d2a0c0434184ff0a02240c4b188be8d070c0435d86bd021a1afc21883ad0cc61a0c234810d0d7a1a5435d88f311da220447d84c51c2e240c2868967117d1a0e23486450db60c0417f873911fa13dc383870d0abe32f465a8ae90d72012434149958d2a265c2e78994932f1a5435d86db06021c9c4cac9030c162cc417046458b9e170c47e43ad926619144ca86db06020eb447849958c8a0c041fd88f092670c0447f46458b9e1734478443191f20c044a9410d8c8a04321fec5650de63c121fdc2bd079a24ca086c10d07f61afc35e86bb13020ff421889970b92345a218c985131e10c44c643fd87f6) (ReplayFast.packedGroup 6 0x69648b89e513c21f0c3d687a51e36271c4cc88a317a2192c3288c591a6e3b3c161851b1de9000e37c826300060a8c4fe8f21115a35a419b88d919a225bc6ac86eb06a20b043d78a1702ca1f14589836b1356097c6ac87b70eee03544d089cf05362d6c4de85dd16863bfc4f781170196117c6fe81a51afd22b615180d5123622b468a4ae3851e2b8c1b548ad81aa04dc19c88ad12de3564375835105821ebc3db8a1702ca1ddc52087c516260c3c10c89551156273c36383011b5623ec258828f1ae60dac0bb86b10efe11ec506c46108c604a2151ca0d066e0d1c4b783510545283606a891b141a03d419c8d1599a220044d54a0d9ab20d4450b87c51419000e13180031db222b637c8f2113fa27e445688fb01aa0b9c3db8a411a0626f42ee8b431b8e27ba0e0ceb511b1000e13181c1069e0d444aa80f5000614bc66886631d921f0c7cc83748007246c14b800308033e1c46c400392360a5c1a7895506a203d437882cf063e08541a980d5115626844e7813708020c0447d880105ce062408987b519ce3e7c3a6878f000635840fd85b503c110061a880f50de20d3c4aa82cf064204c436380d5100a1edc5208d150de20c7c2fd8ea90d710706331826301aa22ac4d089cf054607044b78d591c561bac16087af0f6e285c0c4817702ca29c452087c5061e32cc6a8871f06da283426e89fb0e922e5448d8e7f1d06205c4fc852b073e2ad2151ccd10545070606a81c11f36246c40287b5142e1d343e284009f3737c44d5c8fb115b0c044aa41c1826e22b448d8ec90f8621cc0e048ad81aa283469887c288032554378850f003a198c45683011f6507064aa88d90de2143c00e80d5115a22ac4d0874f011a3ec40bb84fb10b63c147db84010396006c0e089f911f616ec391839f13561edc520847b1a5e1a647cd49ab85c6398434d82c30e3a19444d54fb78de20074456885b1e0a2d2403b84009f6b18ac11482529f6723ec5ca8373022613ec42b885b1e0a27e478084009f63198c1b98f9986022e527cac30111f5036e3b580da84c73eb41aa818d0982035469887c30ee2206c1ba8f9504c5036e06d8f989a7734ec4604faf8886150a297c6f10a1e007436382cf182e2ac4098852e9f5b0634151cecb06dd06660cc82a29f570c044804fa98602256a7d3c30111013e96483830111c53e8e2918eb69f4334c440d4f9f852e0d4c1aa8ce7125a0b7c3da87a9046e06743ab4af5819a2bd27cec5610b093e6e75b871c96231f045388b1084c72da429e82630a3e1dac7ccc0fd1f2f0b140644387870e0e0c5ab89989927130406a818d149e14f4649851f0ed63e5c4018c67175603f43db877708613e5e3dc87511cc203f42184f95807a10c44514d8d8bae162c2c283b31b190f061d783c1166d2ec61d78bb107830f0424a41e58b9e159c0f24f9397c21f541e4417582ea3e22743c64d145629c47434abd8ac22af22e5c5cb05bd37fe6ff88d69f2325647c7c95b12a63d1c4a54f8d8efa333a7c4c0210e89166638c85989eff219c718c82b0ffa38c423c4ee782d20d9a646c98306720d1c07a8f1b1931293e2918c8c831f293c24040c981923b9a04dc18f06e6026c2a14f75885610a439041bb8c9a06ea06dc51f0966036a0f2c1e50b4936ae37c89fd1e422a223f6c60b0b7631dc37d478b90f221dc3f6878b1b552f263628495075e0f447148bc909553dc616b86b89b5712e42db83c51b55156628f84b90ab13d362b48f4c9e830c7c7a083249eb73d9c4ad4f379e6e1f027abc5671e993d4e2eb8b069e9b0b545364187830e28e27a4c5c30abe1b0c7558ca50c4e32d2518c71309f628c273fceb71cfe1c727a0c16902693696326829d0a3e148c1b982470f8210f4221843b145629c43b286971b4933b614e864d19da0dca79cc725151128b616b8a2c9e6b3e0c38984fb0c462292798cf1f120a24fc75c8f669e5724f4568893e9e3f0d141a389049e1b0f3c7474f098e4a143c38984fb0c46318a782c2d7025e3d8400a4f0189f6143c03b81cb1692003277ac7a10fd6088c0ce43a98e4a0ea2777c22915813b9e2318bc49d8f1c947634a758a3e29d255ccab9006e0fba275c7bd15ba05ac35b84ea9db7025c2a14d13879a1b242e2855f1ab63aac6894ab389ee2aca734c29d1cd2297276cc6f913fa3c84763c5d1132933ae36f8cea947328e442341cd837e07321dfc031077d3a3e36185c31d1d3ae62878d789d6b35a448d4eab8b4a167c0d48dda9d470b245364e8f8abe37742d2800b03522c2a744c63b16dd2f761d08576807301dc0a8803909d22f720e6c1cd10a13a161a889429cf33ce401b84949cdb2ecc28c4e5f8dca35fa636c8c318da2502729c3af0bb60fba6d9cdb31279394600683bc9c7737146e54d7f858235fa322c69b0d2e191270dcbc70b2d29d62598a749c1f28144e988af134a2efc46d4e09992a27d2703c33712093486690836e9bff237446f8f47119d37e614e8ea29bef3df44394d0b8f72342c24a49d989ee27626f9c86d1b8b287c3dc8dc49be32b8c61f4dc9941237246e54cd58c8e1c82493ccd5124d374619789229b9721b44234dc98f72287c45989a913ae3712275c4eb0641371601081839b4e060c7474dc38aaa16c46ef45d3875e174c1f54dbd947e257a56bca2f15ad2efe0c3884710da287c6de416f82de)))) (q (q (ReplayFast.packedGroup 6 0x85e1ba8a37027908561ec825f042901c614b8137031a0dcc260818d0f9220845088ee50f8628743d287c114e20a5c5278543088639fc12f86dd0d321b9c633871308f61fbc2ff80d30eb61d1c0388217047516661c483830af226921fbc409081638c210ac4470fe61fc43f4807d0dce19520b3c28f0e21030600180c111ca016e1808924803f007c02d40c1800624e40c684c1126222240fb80c102ce179449f837518861f043e187c50f9229c43c087731042166419c88c3019e05f453a8b69042a04f45278ce701620fda2ccc92f127e03d449386eb06a232cc36284cf0e3a3e1438f8dbf0c8e0f343dd85171881059e0c684c11262222439281671186033c0ad8dd7125e39ec3e9415b819e1dc43b98781143a1f1409f848106ea0dbc6d38da100461044147815a82cf1c9419c8f1f01ea0a3c3758351187e1f043e28a710f2e1c7449386470d8a39ec4978059040a1c440fd85ab0b6e24ec0ec8a61127903060fb800312720634260859901e2230c067878908f208541a78351124a03d436386f1059e0c840b583bb126e133c06081670b9a0f3427584a505f22c6a0b3c6f1059e0c840d8816716711f4e1dd8936842b000c10a89388f13033c26087251d8e24ec1dd8b63126e39ec4974599800624e40c681f70b3211e41ea893f0bca08541a78351124a03d436382cf0de23894558852f063e05ac09889050f1224ec2dd860f1cb624f46df87bd059e11d477c8c2f1a3607b411747bd8d8e133c1e687bd03d6129417c8bd318491e2644585d719ae363428781ab18c621042fd8cac88f324fc2f2892f1076349c5be4215927e07dc2f2818d098224c4495888914b233343e087c30f9224bc5388a1d10423b942a1853d086a10ec221851f042a097c49b893d1b7e1a6426783cd17e211e22ccceb91e11032636680c080af015c10240038006261c4c184c101922f0c4c74313860223aa06dc63f18bd0326001887100060c4c4c680db0df2261c4c184c101aa22544bf8789119216644af82c106ae0d6417187b70eee290463987451e2e1dac06a80c91b8e03f44c281191cf632da3c4c98d0df2130406a8d310ee22d644be8f171cf620144c287558f6e29046e345998de20c4c37c800306723c5c5184395859e2512189c00301b6260c43880d5130e20143db8a411b8e2614260847b0d3a117463384810f5e0594698887310361e543b888350cc60d3c44a897f18e61d54456898911920e544af8d5106b225143a4875f0e8a1f643e9877b0ed60c4c07e811900b201344be83a50f120f1c6578d5f034216644c5439586720e523aac0d5098234c43b88c7310e6206c3ca889512f225fc2dd8d030e4625f41d0839f1aca1d5440187ff0f7228841718d330d3e24b444e8f110fd51d5626080d5112a25e44bf8d2f175611ec6e387b70f6a11744c28a210d8a133c6a78e0502f21d7a1cac6f11c4a12041c98129112e189c55e85611c7e160c6bb85d7012f31c44be405b898212042a1811d012e35ac1ec844700b61d543fb41298a1e13ec62f40db8006261c4c186f9100a1ebc3db816514e2036c4c68f1710e20354260877718e62904697889512fe11ec6338dc708ba1a8434c89850e3e1c7429188ad11920e544af830f162604a4133877b0ebd0e563788339072922b6362877703022d646308e04872b3b1c38989890bfe093c681898b189e25f206dc98701aa20143db88210f5e29c452084c11a5e22544bc897f08f6371c34c89850e3e1c7436285230ca2192c06d8c4912fa150c0c5839490e323ac3d8c3011289097e38e8fa30e3d036e23d8dc708ba1a644c2871f1912133c28b8c031315000e00180db13ca27b40d2895104be27b439ec9c71332228c218c7b306d73b3c6738bff1b4106965ff8d8281b7000c39e800306d63a347d6895d034a0d5474689df1176130406a87b111c234c43e187710306036c21847b19d1a03540c688011246130406a88710f6231ca438ce8d069e063467f80f513be22ec26080d519ce21c41718aa9115921c650588bb136203543508871125a28142a8801b009a1744713811d0d5a1dc47998582915b035417187b71042324a438c0d50d4224b402683a1023a2ddc5ab436b80060dac39ecea713fd0dae00180d51d1a257467481a58602240a046cecb1b01000e37c800313ca06340468f1d13d6108c4f2818d04c62354066836b066e06921b5c26311aa0334378818d1ece0692131c6f106723cd2046c00313ca02341b580f504c62bd446a4263868e098c48b436b866e0ce478d8f8711a90236001808d11aa25441ed825e8547085467641a5922e200411b408d800602340d2834f06a2254429780f4834b000c0d280f5192a08de11588f6834b0694001822b860225420d2c00313ca360c3e387e10f8a1e5c3e188290f5a1f04538808d031a23dc629829d05ce390c06180d11a42069428f89e2842b16d46d241a593721b1c00e89c71332133c06088711e02279c2dd8ba91a5a07640ce8c890e3a27a432385cd079a168a0cec6970dd215dc2ba860d0e79023600189171e3606941a7835106aa0d4c4a880f5059e1bc45848321063e04c412f821513ca27843e187a5026e06344e388a31002067411b80d10eae02342878aa5045622920d2c003122e069407a826392a20c0461c88f6834b000c4a8830b0006069412fc30111ed) (ReplayFast.packedGroup 6 0x3a9c472406580ca1e961c287a48fe73b1437f438585fa256a032c065070a3a9c49e438580ca1fcc14e8c99070a03d24b7c5b5053a3da410281dd12db014c02c8b8e90671e544258c71040a19ec0298b8e870b1b7c14e85b5070a1dd66aa8a791ad90e1614e85b50c9a37d430886df0ed60d541a988ad003e14cc3ba838507060e244958475106620f441a8a1f1c3236845c748ad808200ec01f8e1b04051dd675385b50c9a1b7c3b58775069e035c1668c17146619342da829d1bea1b7c3b587750c22180c00f8da11c7a1364424c50518c50b36753890480cb0bf4032895883cf13d428281039e0a1bcc00a40658dbe16d432680d70eda019448340df918a0b346e78bba80cb231414e8d1f020603d44ab806503ce037c6e747f39d4e24923ddc4c317851e96753893e8f1305fc51c47838b6a0eea3bac6df0eda3a9c461476d946629923b5c29d192d1a2e22f84b51b69199e21c8c0c8cab2b6c30c886710562dc2325c2971cad17562ea862d10fe160a2f0c44d077913be56d861918ed11e62f08aa688eb0e141c48590810f117c25a808687ef21fc57043d9878a19342d984650cf619d42c8840b0882156c54a43bb8c1e396a1aec3331ba10aee0c4875e803f0da423b8003003e01c449c425f86022392129ca9d14b908564108d62806318c42e8858b169e096c01883bc803f0da423b801f04a503f601e876c803f0da423b81a50006007c07e83bb0dbe0aec260818d0a8610d417e894d128e223418288e706a203d41aa835305060a6c147829d120e097c4ad832f12ae174410a42798dbe1a2c34686470bfe09e438e421583920852129c003003e382c07e42158c62291c3438253044a2f52072c01d03ce291c07280df072103f61ae892501fa0c0410a894107771b7c647421591ca25040c68d0f0a3e24dc10a893f0bca11e411983ba842b2504687851f126e13040c6854311ca0d4c1aa893112562224331884710da219c50f87510ffa1dd4633825f042a24ec21b8c7f125d03f61ae89250e720c0449286c712821b7c36b86d5191e239433189251282130468785170a3e24dc151884710da219c3a887fd18ce03f450f8da081fb13040c68543086a343c28f835306aa24c449588891116339c12f875f0ed624ec07e821516d2046c21b896d009624bc0cf83f307662b2a1ddcc7f12750d760d28940854711c407f84a884f3212437d425f8e921fdc36f8ee50a86097c54a84470c0a0e647bf86fa84bf185c1fb8bca84671b7c30585bb0df62fcc43587191042343a10bc2fb0d961b344f9421586a60d5467387490ed61fdc07e8f6d088d073660e84211822030613c8232803f007c03880c0810b2f84623811880e30bf44aa401f8182007c19980f5010a033c1a88070810b0d143ad4071831a130410a401f831a1304060808500e20d3c1a8835506a603d4791811f028a033c10b813d052e0a3c3c187810ee61ff440d811d003e12020a2c2fd0546026c7918145052e3c8c08f82c90de20c7c11a82fd05de22344a68947118a0c140d58e250262239c5e981cd1106255c4a5860f0b76396c12f89590aea1b0c2e685531d461eec23a42a39e46047c16486f1063e08d406180d3018e0bf4177888d129a026c4a388c5060a06ac14b8e2511ce2f4c0e68957157e183c2dd894b1cb6256436185cd04be15d42bd8d23073e1e4c6ab855684bf209c415835c80e306342608071019e08566b887f3042901c603880f505fa097c04dc7890135097e0c684c106de1f244108ee50f8a1dcc37587c114e21c746958f750f8628746a88a1104be13bc325816884bf13040c6836f0f92208450882970f8a1dcc6b787c30f4a034c12f85430eae199c11e40718de201c417e809a80e301c4061818d09820a5c1b982a30c960f621d4c2fd11cd0a8e06182158f9220840c684c10caa0852038c2fd0de201c404dc95b07522312038c4c1031a0a5c1b987c910421f143b98d6f0f8229c47ba830505920bbc17e8947118a239c1518071199a256436786d512962b0429e85650a3e3aac1e68952810b1304060809b069e0d4407a86f105923c8c18f816b047604dc06783bb016e0bf40778907038e00b41828f67180a2cec2898085083e096a1ddc2c90de20bf4177890714d606ac0e3824510a21c4c05f86cf0dae0eec254895284770b24378823a828b05143adc2fd1189026e04d80c08c970634639829b0ee6391a277c64b1b290f6617e8169860a239a04dc18d098205a41ec87f309de1d6c04d47f38f8a1f243b988211db604721ecc4c1031a097c06787f284bf0a842218b8706e505a6182816901ea0bf40c6825f16f61e240c683d906e5097e26086eb18fa148c3e087c30f8a1f245388a1d0ee620846b78215019e097c3f9c2fd0fa70d9c3c4c6ed1641097e3758c7d0a3628446ce825e8eb737bc08e46558a46293c63e881b143a21920b4c65502d1085626085431dca1f043e187c514e228743b982148cab1bc417e830507b3239c14e836682d31bc40c684c106e61f043e187c50f9229c450e87731042293c2a1816908860bf41b341698982150c7728d6f05921bc410a80cf02d208ee17e823b063d08562608d6f1eea047424088651ad60e0c10a416989823b947ba82c90de2033c17e8d9d02d20d9c5088e7e86cf3d6c48341698de209741b38169064a08ee4838eef1189)) (q (ReplayFast.packedGroup 6 0x1d3455a81fb07260a3c2a88ae880af282400f81a308ee28944ef89b111761cc402b8477144a174402c8d0301aa12dc3318df105510b1e3d787b714561f8c6f640578d8e174400f873106a203d416780591a0612dc331805705533b0c2a887e5107a37b213cc0311c19068e29984170f3227da0cac3f90e15056e761880280633a9c01840af90c221b45388a1f156e36846d385290e89023636f85a90dfe1a7c433882b0aed015e2db828f011a20340eb879d00ae02ba046c34f078a16dc25a845f010e127c38c80f705f607647b28596806300c41d488e48063007c03280310d8638040328031011a0da418485c9003e25d42e486c3079e07ac046892f0dbe007c39884770db606542af859f0b4a191c0ad871d10f621cc50f8a2f187e0db45918905050617fc522868d15d2072c2f0415b8b921b0c17c82f103b22224498815b11860d4407a81a3120a088619a88488347016436f8235051e068c110886d164617fc62b8b8a84430a3c50f879d15f9068e57485ff0dfa25940fd4195911224c4497815b1186172400f8731127616f41cc84ef120a06541cc84c3003e068c5f187c283470db4141854b04f106561a7835101ea0b3c19a8664811b1724361801f05fa38044ba84771e1a1b7c0464031803e0194018810f89aa388404f40c789ea031a072c5b10aaa338c3e140c7889e13542ee873106da0a0c5c4403180ca031c0d18925003e17444ba873112a603944ac84b70dbe117c792801f0e6211dc462894b0ba201640878a1f187e0db4483828303920d0401840e5896e1b7c22f8f251d0a2564447894b118a16dc02c80e5021e065448341a385fa24bc2e8801f0e620bf449e8975126e0f1402c85b70d8e1b6c258893111121b7c0ad88c3021e287c0d18c3f06da241414186310d1a1a1421a864707c631ec38e41a38e62174417e834f06a203d41678195120a18c419a8c170c661e1c2268c62832b0a3c7bc410f8fca20f44368f591bd9031e0328369021e0c2400f81a3032a25d42d580c712ad037e06f88c4818f0f444a58959073213bc362801f099a125c3c488c5111a251c06f80c701e9037e19880df120d06564ab89d11296254c4ac8059096e06520d1ce8512ae25644a6888d12961954483815b065e037c462419592960e642aa8ce512a5043e1e88065021e0bf4497893b127a195448287891186222449586c7003e068c49b84cd018e065407a40c789860e6402c8655044229c455b85171cfa16c42aa80c701a6368c3b881188443218442340c79baa1b7c00f853302ca29c455b871d1e5a145c32984a508ba376452680c7058e1cfc00288130f4614ac110815d06210656296888b066a007416682f706c60d9425581950552022c238838f08aa01d4055802711320c640a841a392760e6402c84c30b621554498892b0dbe11dc22f83c50b1e0f845f087db0fca1f745158a71149a287c6d18b9f1e5a068c6d08dfc821f1b1c1e8801f069e0d4407a82fd127a2224498893b125e130c02c8655120a043c49b84cd0a5a0b34461815b8986056a087c93b073216c42aa8477078a163c1f080870fb61c64680408d92ae252c4a983990d150196087890314161d84032808c8dd305dc6c840658ec2043c48180651d9622ec4ef8ec3003e0d3c1a880f512ba22f450586e90bf20f0c1aa835301aa0a742998da10e92201440b87b50e9a126c4fb804718e2271224dc80d1006117c25b849b0a4a28c2374c35101ea257416789df136222ec361858d140a16ec1aa8353069e035414e88051d8626ac3d787b51062339c3af874d0f1e353c5d48d610dd211840f0892d11991d860878e0c840716ec3e387e10f8a1e5c3e18829053a192c30786471a45043e08787a482b705fc0ad8dd6821f1b7c08783a90fe62392023c761008e2d12087c6df00ca0a740878425085635543ba887b10e621dc2d585bb0f7228bc3f089d31e5e19e42af89130bfe16140e488051261043e7538065021e080a424c2cf05ea19963c382cd982e2122101c6df053a0db43e087c30f8a29c451787970e3a2c8c32386650c16293c0f3c93b038f0bf44ab410f821e019206fc01d01be071c0f38850821f1b0c2c6801f0a66044c1018957124a170c08785ff0c26366c65a410f803e14cc2c6811312ae157c446835506a60a7436f86fd10c221b443381d7143e1ff46d083750e92043c3ec85bf0792252c6ad8a7512a5080e00f85330b1a044c1a880f50dbe1db410182fd118629dc2ff8613196a0b340e581bd066a079c4204a77803e1b7c1a880f50a661634089820305fa2224445855f0b860d541a9829d0d861bf4430886d10ce075c50f87fd1b420dd408785bf125e109c3b0893714eb117c25b8a6197c2042423d496d828e31aa087c6df0dfa219c3fe886d0f3a37d45d28647021e2e9c2d041138c16044a101c2fd1275044e14e86df0dfa21b450f83751b42219c41587fd0f3a0d541a985bb1b322e940878203007e2c12087c03b0226043c6b5896c949f1b0c2e1855f16d928de1c189a50b763c3a032c065120622ec4ef8a0b1412257417e8833128128ce02c82029463371c29548338c9a0a74419836d14ee3852419c64d0b6a0a7440287b50fc219d433d840b106526ae0c48da100a61f143b987971a1a0452419c01f0a660a742da864d01aa0d4c1aa82e70f5a20ca032c0650752) (q (ReplayFast.packedGroup 6 0x1ca0e2c7b9004105d6430886d14e2287c38e866d06d9015e14b8b411e5d00c600f84770062015c2ec817507ae1cc4180825107ee18b42ea81c5084e0f541de844d0417082c346417580ae00c400f84770b1a0f5c398854907a609441fb85d5038a21fc0ba43d7803e00c402b85d904a20f5c20d830112b6241c14b85071f0e23121ebc87f15cd0946018830108363a9c4ae4175832a0ef426a820d08f1056e2c28ad30c7a18a4006405780ae05d44ab4057803e015c018841b04a2177c1808e4d07ae056c21343f58c6a2dba1ebc01f00ae00c412885df1c9a0c0420d84770b1a0f4c1eb894b07bb177c1fa43d78732130c06a8e19106a201c3ee8c9f073216bc2aa894712a60f145d680870b222c5c1ee86530cae102c60642518836015c018825107ae0c04213c01f0e4e252c26a842687af007c018830102b639342e7895884a3007c02b841b006209440ba83d71c9a178c4a543d7803e05d42aa872707ae03d437582c11ab21ebc5388a4d1a82307a1ebc01f12b606dc4838b6f0c5618fc5574251803e015c20d8175073238644398771106a1c9c4ad8d4101ea141c06a84c30b5e256c462864d036e2e4c0bf8907023a2dbc1eb85ff04a10fd626a844f08f20fac20c8ef685770c1402d405780620aec01880570bbe007c20d83f512ea007c018830102b6252c26a8731084f31144ac415b873203544a9815b15690fd601885df003e25d40ba858d0062177c00f873108ee0f4c21384d507e9109e67a8427129603540ad8b64884f15544dd85af1629106e0ba8031081b0c1449243f5889e0fac23c821100be106a02bc03100ae3ea20bac3010061015e02b803102ea0aee180895682eb00c470e8031060205d2146c177057505d63058b2310da1ee4402892481df287c3dc836d06de0a84146817480af0c14018c01f08ee00c40778057021e0aa202bc0570062007c1d488e507ea03d467f817f084d0fd602b8477003e00c407783a911ca035448087270a0e3a2445f88e302fe0a5c20683750d3e31543638b5f11e207ec26188ff0c9a3572077c057003e00c447e80ef11ca035440287b70f6a290451083f51202043c47884c307322d9447c8e4d0b562d9a1fac805142e1f1439383f501ea2dec213c507117d0fd62838065077722fc471824f852e3e1a077c057075101965b785030c5613cc6a14057803e00c4393836900ca1354622810f00ae2d7c5b086c706121c9c0778333054e03d2077c7131f0613cc3138cce80af007c0328031021e1c9c26a8c450df2365c02b83bb01ea1bac1a882c11ab203bc3d787b502ca354c5108c95162622dc4ed8a07049e15542f58d7f17ba15dc2308463073e1fbc1fa87471086087430f43bb803e00c402b80d50e4e019426a8c45021e365c28383bb1406281c46f880502fe1ed45108cdd0bfe2dbc40089208777007c283829d07763e1c46e43bb853a007c39385070c9a22b41dd842713a620ca213c29d16523e1c2ff8b6f11810eee14e878304333e1c46d40578062007c03284d5021e0f5423b805701ea007c39384d5188a0f5410c82fd054f256c68f895881df280468f8a0280af1c9c378850707761c4c7c184f3084e015c16481d30c5600540068f4101de0a9a0f0c55503c1086649f8d1f0431074e32085f303a5109e2ff8235051e19042f981d3127624fc2dd8e5b0431074e16483251e82002400980b703a50eee1998337127624fc2f289050b760eec10ccdbf194224f2032c01f00621c9c23b80650a5626d444d8219055207ec4e1883313810866295801f00620194393865513861a2c07a8665119e086448883470c65086600f89bf100a1ebc0b286eb06a20b04186830f0caa270c3dc889b136a0354299847715c608640bb81890e921ac440b877f141a35fc2aa89c1084e2b4424d84cd129d199600f803100ca14ac4df88050f5e059434580f50dd60d44160830d061e19544e187b514421edc520889b136a035437c817f02421994556828905361d24422870b147a2b42385c9c113a2155413785770bd63622345c52b003e00c4032865513861c9c37c86f10a0e233c0bf866514260cdc488466580ca03544004655853a3e1c28388ce8a57007c018806500b2130c681845508ee0aa42838ed111b511562838455158a237a22ac05909863b42032c01f006211dc22a8279125e0aa4032427988ee09e42958a9284f31c9c13c452b88ee1c9c0fd86550cca03d420b85070a55199637885070e263e0c31384f31af62ed44114655868a0ccc07a84170a57237c68f88dc88ab115429584ee8c671be450986ed0dde140c2f0c015001a29a2295c0310a5624ec00f85518732130c28388c3019e375c3b88a1d090114ae0e386630aa214ac2c7c2fd013515461a2875b0a570e642de84c3019e375c776877088ab1154277ca93125d115601882cd003d105e6eb8b4b16f50b3603282fd059a256a18cc63f199d0c461a78e850de20b24791831f0e263e0c27485f3199d0b365da82cc80cb24fc5da8064859b141c46242a98ba218b443f858515f2160a13cc5d10c5a152417e887f1e1a3b5c2c241fb92da2a8202bc9050de22dbc7c1862b00ad019628388c280af13cc6314031803e0194087827900ca00c4481895d08ee271451285d100b2340c00f81a3092e0f3c06a86630d8e015c2af85a503b220143db87b51482) (ReplayFast.packedGroup 6 0x1e4449c47998c16390c4b28b228467134411947618c160ac4532417b8c6616341e88761030605ec4a5418389961b142a2417b929a251c0c18953111a23140bd850112a9060e4a68947111a060c4a947618ec218ca3b6c17f0dbe38bc5db811b05361dc4517876d0df91d862c683d10ec21e943cc8caa8f4b132c3d1c4690be317c471447998dbe1e243c18ca90f2306343c5c51f150505ee35e817b1f151e2626284bd13dd1e0e17e89368ec31b1c2c683d109a20bf449780590ec229fc07b871708d205fc3bfc6df01be211c1c9886d092a1d444b5476d9d62224c30b8e3c8ec324c44958889126e060c38bc5011185060e0bf84bd00b21b7c06f8847073a21844368a2b143e1d4422681830236076c67946338c66043401889ed046e043401889e7137201644cc88a30e2e00162de85a9011a211c16182c5073a21b40028a1f0f3a1e446d38dac8e2f043401889b913ce26644e388a305191c560868ecf125a398a146c5bd0dbe16a4046884705860b141ce886110da1cfc3a18a71143e3cb46d0828d1d2118de38584590c0a0f142de808d021a16a442382c3058a218477081d70c6d1c2e35085a88d9b16f41cb8617161d18ce319805b060a18ce34886330d9a24d449d892f11ca24e459f87ff14422bc2366c5731c160bf4365c43312a91ac630c8db08d231a4439886330d7a1a4c5b9885f12791a4e39882fd1662217c58e46918be61a3e00f8cca8c6700c42f9c9350ae70bf44a844eb9802007c5e744518ac231321f2c03707150e6637585f2847722dc4d689db0dbe08ea1afca6f0e390bde27f895c8477140437f8df311bd08ce398889084431cc454441c98dbe16ec6f2860b0e0105ee1a985b7078a33e4329817a82d322c42fc415b8a1613e40814145835e2fa206fc5b10aaa15dc41686fe808316c45bc403f808200fc2ca401f803e00e60868030803f007c4928301003e00c449286bd127a2dcc34880df0cc6179447280391272214c52c8dbf125e1f0c3e284cf195e0f3441487970fea24ea01cc01f11ca00c435e8b730072198c72682cd1b7d037e57b801f0062043449283010062043400f80390de2037c46183390a0e24e40c686bd127a24945b981450cc61794472885306e624bc3e184cf195e20a4275893b05ee227c2978904828b037c01c86f1003e198c1a78031021a1af45b988c3124a24f419c852f059e0c7c190850702d624e418088530c6624ba058c159016203f206fc0df003e00c4086805a81bf051400f80390f861f1450e877300621a4c08686bd16e632e447289391bae037a0a2c01f02fe198c018810d0bca0dd206fcdbf1c99029e2fd81b50ad5007e17e816905fa0a740fb8039014e007c3488b31163a255406f8ccd14b2252c3e187c50b9a344c26783cd10521e5c3fa895682270e4c5b583ee81bf00e417e80a7003e255406f88c5068a11dc1a7835506a63a140a2823a81bf1304349829d019e32e472088030e2e0d7a053c2fd05b600e4331803116622c7472685cd059a252a02ec00d002e359a01cc031021a037c492825f0cc600c406f8b730d7a043449e8925128207dc14e803901ea0d446dd836d00ae24e43e187c5120a133451787971f02289c2ff893b196a072c0de883b1b9a210201cc0df0cc600c4086868f12821db4461829d03ee2dcc35e893d124a1aec23b811300ae241401c85c3008e157c635892f0786130c42985bf00b224e411085a10c8e017433a85ff15d20e4c41d8c5d07c101763f08aaa8073037c018810d0d1e25043b688c30226015c4828335003a2dcc35e893d1116249423b893b0c16056c6df892f099e0f346e68cb110821d3c02e83f115720fbc22880a7006a00e20adc5bb053a1afc35e8691098601640ad41138cc600c408680df124a0b3c34789410eda230c0fb8b730d7a24f435f834f0e2a044c49d85c3008e24bc42985bf1272035c482801d066a305c1108787042e318c07f83b71081044e018829d021a037c49889410d7a08cc089415b873215cc1f28831105e20ac2208a1f0fc621341b983e10cea05dc3288c1281bf0bf40b482fd00622cc44ae829d01be3a1402b890706da1f0c5178f81144e17fc4b9895681bf198c018868f05fa25743b68369163a2cc40ad805701be1ce44aa8c4f199a252a0adc68f0eda231419882c903ee2c74598866308ee0d3c38a87870d62255c2e1855f1ab6252c2df80d7120e07240ad46b18d1e1db414e8691046616ec6f580df12a91a2e19c8337118105ee25c817a8ccb117c3324425884a25ba1fdc6cb07f51a2614987828d07043472f41ef898a07ba290c4bb0a4119b62598bfc8a5712cc295417b8d7e05ea332c6931b2519567698e968c8312ec64243fb89920fea319c5cd0f7917ce0868d7e803300644f6452181f614822eac6bd1d0d155e360878a87130e242ab42bd8d960af22e0c5ad18f114be19c852e84c71434131452b8d7e321a24dc5c31d15118e19b8fb4810f1b040434461859e2c22226c6c1173d040e19a8102888b13343cc44278b821a0a20ec56316a10a8e36682a283cb1b0c0f2441b89fe2aca0f6c2cf03d907ae36581ea881711dc344424b8de2092a1ecc3d511690efe3168f3a828f051c7104275883a0efa0a6c27502990f5e1998e06877b287c1ba829d11da0712128c07d0fe219341ec86750cf6102c22240738046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e62368f70854f03a400283690bf203d4411830911ce0d44153823312b60a741b687c50f2e390c4a542a7854e13442e882210d4e291c2808802904717e407a835101d2134400286c704420bf42f2836d0f8a1e5c41d45f981d200142fc83690612134441182330ba208843538a470a02239c401c907051e252c4ac88c500b216dc401482391ce256c14e894b00b216fc28088c5100705fc71a45f981d2001426886c704420b3c17e888b11ca24fc2f288231006170c2af86b908d20f3c4ee85f890071b7c49e8803069e1daa411c6f30dea13f46314803925e16fc02c82cf0d8e1b7c1e8893d0a02230c0bf8a650f821f1453887730f2e34d46c78517097a38a449b40e986d203a44018809821a000a401c0e90be600c43658031086632a2074c0e900091b366328b2a81d303a4086803104561b323ffc10d0edf00c411546cd821a00c447b86cd0dbe3aec08680311332271c4518a1f0f72369c1b7873d9d9e1ba2366c10d00621cf447b4637943e1ee46d086339d9e339a074c0e905ba15241fecb1d06c700c44a842dd92a20a3600f895a81d31b1c07482211992007c17e89348347007c14e8a65137228a463840e9899a0bf4027c93516e600c2002c0051c3e03a400289c505b618cc1b481f700b2013c4ff818d098a0eb476880f50612238450289c50b7a07dc45e82db03460d3c1b28363170a022c141828f053a248c505807511c20cd423b840b07d208a444c41a3940a27142de88e108ee38d41478923182e0fa2027c04f0346097e5058259853a00f67c3803c809f016425e8ed1007b14044704005800a255c16e80e90c66013c2658005137e274c4d288af0d8a11a4022849700b200f44fc825906aa0d4c0ccc36b098a063402c87b7142e1ddc3e28efb0236368406280fc807b03a43198809000b18cc02784cb0d8a11a407486df06d200140c1894b07a200f44738aff0db606644aa8739031a131404688c5146a25544468947129a1b7c1aa83531d0a097c4838619022a2cf212fc3fd163106660a3884912b500f616d836903ee0c22002c633009e1b7c0748005033200f41808a3b11f500f631980e9009e001401e4199800a0d541a9803d06023e5447884c511da220447986df10921dbc3e1881b1da604547a28198822b2b6c14a886d1ede1d12046c0cd1d5a211a01ec25f099611a4424885f0b5e023442383931a1621b2002c6df007a0a340028a3b1379001601e828d0f4a0f442c684cb0d8a11a402280590b7a04540028259821a0962146c7990ffe1e64146850111a10a362de81150f320a3201ec03d0f4a0f0c1e8858d0c6e26d44c8889b0861001645580048c6f132c23485bd00b21b7c41184ef184500f60e4803d138608cc401403d8dbe04342de8115007a355443d85010f72399446841158706023201ec5bd00b21b34146817f019a0b9c3db874b0eee181408a803d0f790a360e487150466140443e828d11b9013e31b804f12ae0b7618088fc809f03a431982dd009e1fd63fa894a809f252c02784298f32204a027c849129a251c446895312b612f41198959009e3b4440942dd8c6e10a416e825e842b1b7c6aa89cf10f2063410a48458dbe28ec4f742dd85ba1e247ca88438dbe1e4241bc43f1c7910a631b80e90c66097c2148799108510ae52180f4885310a418088ec8853043416e84bd10923e9c42f8555078a16bc422842b085220dc2c8485f9f5608cc49948498c1616e45f64845809e3b44421c3011067140445f47158a02237a027c5550dbe013c02a8ce70e161c52416c95312aa207e0868f8a8c6f03a436f86330c6e26fc4f884bd10121e444fc4809934a22bc4e98e3b101114a636f836f1a423d0c71a87c30a52195c14d87ad1d9e1d12404c50111b51db63d68ece8c6f03a4086876d0c6e26d44c8889b137626f428f84311d5d18de36f8809147601643c488ab1342273c4f786370009202602c87890dbe20242c6881f104512866b78c470941208e45589a1000920263c486df1012207e0c6878b102f272c4ce88a7086120263c488ab139e27bc31b89fa8edb03a40e486330eda270c11988030f321ffa401c9c108b2181430b889b132226d43de87ff8a02233a3decf871b8a0a6c43688931c791db6319876d01d11e660bf80cd1b711db60e4876d046608ea3b6c76d0f32140425e887d11a218dc46e47998a02235a3b6c0591da2275425e89cb133a229c14644ef898a01643b987df1df62a341f040e981d225740748d3c83cf0a3c71a40e981d2079a206c29d186e2dfc52c427590122f320bdc541103e0f8a074c17b01d21034473425f860223c20bdc0e905fa097a074c4ef02f607dc36f863306d21ef43cc84cb08d21b140c1804507a2200c3ff83090eda03a212cc4c5029b06347578e391c5d03a60fb895b12aa23142e486b101d2241c4db84951cf20d043128edd04ea053412c476d80b21b7c4a68947111a2554262876d19b1200e0a388031027140446248038ec2256a3ccc7990fe91ffe36f8df912a91fd63c487f392a61b7c3c889548f332564119879912b51ef60bd86330f7a1fcc17e893d11861b7c3cc893f046624e43588905034a0d4407a83fd18691fce26586c708d2011402c81370ec20bf4444892b126224f449f823312721314636876d9c721db23dec17b0c661e0c17e893d097a1b7c3cc893f0466) (ReplayFast.packedGroup 6 0xefc564417b8062043469e414d977200c44f680e989960662056c025011a27fc00280ad01ea25dc1a88cc0815b2e0401889ed13fe27dc28f83cf138a13140c680ad141225742af85c30d8627fc1b48641059e03a40a68ae903120efa0a6c3b5090a3ba435c40e9941605a41a78e68815b27dc28f8b81138a0164262818d117626c44ef83c50b6e3d1c0bd8cf91416257421a8437087e191c32985d10d8e0b3c0568da90f82360a056c18d069e38f426c8bcd077e203434387510f3a0a0c6c7408d804a3874012890312ba009404689ed09a2271400286c70442282c06b80f5059e02b407483d10abe20ec55040e988d214b427e8d871dd225ea056c9c5079e2e0405689f681af0a741a88ea0815b1b1c04689ed09a208845058533015a035c50485c30abe0bd206bc5bf053a0f142ea8ef2815b12f450585bf053a22ec4d889df069e0d541a981691412193474f8e430f261e5c515884d04a1023600f8031141611145c04025800a03a406b8025011a03d41a883010a522552046c5d9060202b426584690d8a2fec18283d10abe2cd44aa818d124a252c262808d118a053414a86b8829b1bcc58c40ad86021fd2012c0d701d20014056802501ea0d4410a855b08d21b140228955031a239c4a58059098a053210ac0250d8e0854234804505fa09d452184ae8a5321246c144af925e131449c427588d2290c1a888e5125e24e402c818d029b12bc0a642158aae14a2012c369004a085423486c517f60f442e1855f06120b2435c86f30dea2a1424a82ed0b0d08560128369079e085436185c30abe2a842cf8eab0e7219fc65a4215842a255458e8540842b155c58e821506aa0d4c473894b128e22344a9895512b201640c68274804b0da436382cf004a11a40cc85c30abe0bf455086b90e721bcc37a8a8515d212542c3862f0c6200cc548419988d20f442f8402586d20f3c2ab8641004a0bf4472819906bd190616786c70b86157c550859f0e7219fc32c8ae90bf32a140c4c6f514b500962ab8025033206222abc7890cae26f2012cacd0dbe32a40c68657042a17e43c182fd0a3e2bec495892f127a21ec43c8059078a16dc2ab87510fc619041f08bb303ba076c77580251bf9195e3c484bb137517e61a983551952063456682150f06147c25082fd125624bc49e805904e902b606b80e9000a12c426580ad01ea14a42adcb1d06a225542a0ceaf0a3e254a294c3510a520d7c6a345298d8e0d441e786df0a52170c2af859f0c8e150408686cc8a830d446548d830f8229c417e89268a530d4456681890a523abc28f87828a530d440c48ca8815b132c25880ad0fe50a9e37a8a8484eb147c1e285b704ea05ec67c8437087e39da056c4cb079e12c436f86c7015a043410a82a706be06242e1855f0b3e191c38e887b143e1ee46c18da706de22ac4d0873c86bf23ec40f88f883131b7c51d810d042a1b7c45589a1137a27bc4fd876b078a16dc29481890cae07741af4189831205dc02c86e900fa1fc476787b7142e1f8c43383e107c62c8c20784488a5316dc02c8528854f12c426581998dbe066447d879111f106660868215054e210c1a98355137626744538198854f043410a88ab134210c208dc55b0b21037602c8ed0815b1b1c26583cf0bf2170c2af81eb0b3e191c0568ca905fa2dcc3ba40ad859e132c25884770dbe200c654818d054e0bf44448931125e239449b80590a3e37a443d88790ea2208477d811b0a82030c05680f7087e339c3b380dd00362a8c420480399521e0c36f851f1bd22a7448445f989962b342fc82fd19521dd67c589368bf312c42658acd042a32a40c682fd111224ac49788e5126e24f402c85b70a3e0f1467c827502f6194c21b8836854f0bf446140d781d20014153877501ae17e407a885f0602204a2fcc5d90abe2cd42688aa104661b0c18081c5079e20ec14ac2d705aa0e320e2c6c303ca329442886f30bf1035e00280e90eea176418082a707a221dc06b81c501ea217c40941c5860210a4035c4d10602256c11086a7038a1404462817f019a01aa0e2c1c3148901ae462888d128e25341a782db06d2241c1a688ef023e071414a806b15bd07161a9835519ce07144368b231daa224c30e8a9481af035c4ac86df191221ec4398a1f145e0dbc1b68b23129625344a3888d12a605dc4d384bd08c9035e4a5894d128e22344ac89530b66193406b89070386140440188c490ef38a42a38c5a900703340bf864d0b66043425e88031bea0dd42ff8d5d0aa61612401c3550542200c6734775854e0b6c074800506d21dd407a830910be1344363822110463254419485f82fe033467e484995ae1f0a3bac2a705b603a400283690612134436382cf04421dd42e1855f154220ec1e782f58b4a0bd40b4483b88d21ae43798547133d05a62af85c30d8e05a23bac4d10d8e08843ba8823847624023bac7750a02208c47f89d7135222cc71d88dc90471b7c3b58c89117e21ec0bf8bc08eeb208c16785010ee9208e41188ff0b7e2702411c5b30b6a23c23bac34f07a21b1c3ba88ff13ae26a445988dd053a033453289ab0f86339c3d680208eeb2ffc1aa86df0eea23cc44088ed11e222fc0bf80cd06ea0a84673880311f238a428b8df71a69200e25e8465134e2c8c0e2886c8eeb193408686df053a29944568775119610c2153c2bb054d)) (q (ReplayFast.packedGroup 6 0x14be0c683ac8a53016414e8c9d0f821f14538879719a6215c4fc425182f62dcc0188251068713fc47b425182f613fc12842539c1224da128cb73006224d464a81ee82f72a4c0bd825104a60d0c47c852591f60dce0c68cd3178221ea1a1c37306851126376841a86e7198c09b83450b1d0d0e02c8cd105fa0d0c4628be712a90d0e22483431ece142427b883e84a709442ab837311f2240447d851f19a60634129437384a201642c08373026e0d1417e8525170a06344aa4525851e0a743e943738dd6334429283730f8229c417e8ca68a4b0a745ca89f517ce237a275c95706ce241a224c9f106ce2462128c4ff02f711240bd855709ae0942257cb9d00622792128c25115a22b340bb425189d607bc01888f713c609444f2444997ee00c44dc4367851e2e0c38841ef89d600c44f5417b82f61a4c0bb417b89d605de018857282cf05dc23b817b06ce1c94131816707b1071606688c682cf05dc0bd84ff06ce1c9423b826319a207140b388f903de22fc21fc51f019a35c4588853682cf1c9423b82630de2059c38986230f320c6a0b3c05906de1f143cc879711b6059c34541c58de207147c187130c4613dc631436782ee05ec27f85570a1a0d9c1ecc92f0f32233a1b3c367127e1e6446f436787b20a1447e88f911f6147c0c68a5d1032209440d8a71143e20a457d872106e61a5c3348574850b143417a42518a3e063473441c584ea0f5a0d7c17f019a2b8a0bdc1770de20ccc27f82fd0aae255c473894b12a625542de8059031a147c73481e706cd05de06e8b73006224d40bd89b881bb0bf41fe4055800a0d4407a805501ba176418281770d8a0854726846917f60f442af8f57166a29b416b838c82ef2dcc018805b04560c044a58953097a13fc4aa818d0a3e05dc39282631cde23120bbc3cf0bb23e442af8b3503890376002835101ea01541b480dd02ee0404088830882d30f445fd411188d2132c36282cf14da157c27f81988203040408686bd126a24f400f8aeb127d0376002835101ea0da40888309069e01540888b7302020a1436382cf0a1a13fc06e85d10e4a3ce43168e890a1213dc24684830b16160c0a181af150d03762ab83cf069e05a438282511386037446f42518e0a0a74128843f1bfe0334441443f853a1002142c9250d8e0b3c27f8939050a3ce428484f70906050c6314285879e05a46d9410180620da447b893500061c9c2838e8911aa245c0bf8065819a200202ac065060a04043628215099613fc1808957124a15144aa83d115a2256c28688c512960634446894706a616e426280cd118e0b9c02a87b70f6a20845108a5d142234cc63a42158ffe016a080c0650202143403283050202016c27f855719a20c044a98955118a147c7374101860a2dcc3b7406586d201940bb810111e224bc086803113720f6c39289c30a1a0a74128410180ca05dc1a781a30a1a0854142836907b613fc080805905ea085a1edc4cb08d213fc36286db06120b3c3d28a6d0b360f4210bc6f90e4a3c8446f84c51da1040637884cb08d213fc362849711ce238c16787a5066e29b419083d10b3a05ac2c682170546040459c42f587b20a7402c8cd11c690a16286846909961b1414288bf02fe033417381ef0f6e1314702428580b20a3c7c388db0b7a079c27f8cd0842b1bc449288e51276085402c85bd120a0f5c2978f67118624fc2f28b8d14c9068e3788369050a043400180310a0e393447b88d50b5601640bf81a303ce1efc48b83371ecd0a163788935042a007c48283d71ece24fa0bbc34f05fa3c8c0bb888f14d61c9c39286d702d60a344c9846912a107be27f88fa82f70da447b89e30006016425e85071da223520bbc2fd06660c42032c6f106a60d541a7811116e600c40bb806511e224bc4dc89110a1a0cdc7b388cf07b6270a032cb73050a05ec2868065098a063437882f50a3e12840f788f311da22fc47183371ece240452e8825143e1ee40c2c1851f1107be26286f101ba07bc3458d3a85eb23e406e88d680cb0bd425e806501ba10fa032c8fb11c61c9c032443f89fe236217ac4ff13dd05ee5b9803113c612f40bd42858de22494472893b120a0f5c36382cf00b216f42978f670642230c49f85e51df229942be82fa82ef04445b9803102ee23c449789b9051e1434128cf87119d085610a818d04e905de0888b73006205dc25e817b0a1a09440c6851f04ea0a1473788be852b330c3db428580b20a3c7688e350b7a236a13ac8e5127616f402c81e684a304445b9803102ee12f40bd850d04a227e447d85bd00b233440f3425182222dcc0188177097a13fc0bd421591ca24ec49c85bd00b2079c283817f118505ee018836911ee24d402c8ed11436000a0bbc9e311f224dc1478f870d51044617e833311ce252c4a98311097a1c9c392807112b6063428f8110829b30fc62c8d371be21f0c16182c50a4a034451787471646187430487ee82871bcc4bd411581ea0d4451c40ad95b6050c4368285022a287c0bb836e811b0d4c1aa8adb10da045450f87b900fb1cf41ba402580fa1fc42244005804a3874012808d000a240c056814d01ea25743758351138a01644ff84c5031a22f41b4836f1c5e1f0407b8a7105fa250408680030e3e132c2348e36829b25743628369059e05342e1855f02f627b426584690db61ae439c86f30dea) (ReplayFast.packedGroup 6 0x5dc17485d709aa0bac6fd4177800a05141c2817b02ee03d470583050dd60d440c781a1053a0db43e18a2f0ef224741a088da834322fc1a088e2831f1bac5bd87c3145e1de40e3417b82ee0da411a8501069505de198875b065e00140a2817f02ee0d7448e89210ec23e920bbc005028a0e141828005052e0dd43e387e10f8628bc4148f2f140a240c30785bb03ce19f4325857b009610d43268393049228220b4c1690ae5047608e800482d300140a2868e82cf059c46183351209059e198832f11810516182810e823b24d4492801f006224fc35e8b73127a0c043fc40d78d761b1c1b14055831e0b9a01cc35106e500666fe8526800b001400c80d7060200e402a850d124a04463cc88c4820324944a98955087e231206bc019042a00e6182801980aa00141b4811d0d8a006401c88f1016623dc265846909fe3ce447d8901031a131421e80d711ca0c2408681110f4603d41e886eb19f627342e1855f0f82145c53884a90e3a0be46a540d780720ea2059c0310752043447240398032047402a800506d200e42658469016613fc184811101ea035c497885f0a1a233a06bc6eb0d8a3ce4022805901ae05dc4fe818d098a33ec71787c101ee29c46c28992816704743628019000a00e42658f3900aa13fc17e89551b061f143cb894b1c86256a01cc019023a1b1424b8055000a0da40598101007203d40a285491e7212c40d186eb00b200c434a810d127206346c18e2f082e1f043e4816510420c3c7728874828b00e41b481450346007c018885313f9051639384cd03f603a40d789ea81d3007c0bb80308167006400280b30c5a3b1c17e82e9196a2cc41b140b3800a006405980550382098c4f589e5053a16fc21e840d031a091c1e1864d18d627a2059c2790ae500660028055003202cc1b480e911ca043400187990a1a22fa074c019075102ce1d488e5021a05ea00cc11d000a0da40a280190166059c2658ad101d20c220b3c0b300320514331811d000a0da401c8167031a05a407a81a1034724d4086855a8343105c67f827482d3068c01c416793f227946818938816700640028145023a02cc2658ad102d102ce00c814500aa001454980b301ea2a4c2b98663082e0bf404d8345118902ce02c86f106663d9c038818d05fa13aa00cc005028a198c08e86c5099a39340a38ad10b5614b40b38177006213fc02a80050072016400c80f50dd6279c49a88a3138e27a459582c10aaa09bc1cc87af0f6a05943a68a2116260c3c10085770bd602cc26f81a11dc105de08686bd1e55006602c86f90de2141c0bb810d0062279c46a817f06ce245c19b801882ef24ec2a88934807324bc01c89b882cf00140a2869309fe05da0a2c11d00aa00140b3814501ea085c29b81d3050a24bc29789bc842f16041468a930996143466884690d8a016410b89fd11be13146b88e2f0f8a03dc4b484ee842f01c420683c317f505161b4814503a60f6c28683d900b20bd410b893e83a716040e0825103a5051637886c505920a3426584691d46011415481451cf10aa626586c508d2011416483330de20bbc5fd8be91eae0f42146c581038209444f5826385fa0a32128c059003e0a742a089e482cf0474002816701ea094427f85330a52070422a82cc84a30bf427f82dc82cf1c9c1b4816707b6068c0e041d38f7e24fa0e0c9b9003e270a0b3c7270a0e1bc419982fd09fe3e0c389828d09e6229431581d2823b01540028167023a03d40e088f90d7e00c429241c1879e0da41288b730062098c2ab855b05520d0c6c181c10f82337c4dd441b95a212346be43438c5a174433189550d8e36ac20d81e9891a1f9a0e0cb7306860dcc02c862d0e4a174437581c10f821f145158a710fbe37b438e89fb0c8e07a20e0cb7b187e07021a1c05916e61bac49b89ef058206346c18e2f0f821f140b28a710ee60c3c38f8efb09ba033443a42a98552035c4dd89bd19c23272154c9f506e627f2131c251055213fc5b9803104c509461a182511d8e0bf41a28cd10dd63cdc1b7425184a20d0e1a182a989fe0aa21a1c27909fe098e1e781ef18d606be68f89e8823b1bc408e88f111f21afc25e803111ee06bc47d818d11ce1b1c16782631e72142427b848312f6350a131c8f911f6147c47883cf12021c1452e85c30abe167c2178818835f1afc0bdc031068504761e7817b020211dc27f811d125e26ec4de851f12961b1c2a289c30e4a098c74481ae8a8b063414e8ced14b227043e085c30abe167c217ca7119a9047627f855708ee0164217872504c633441b787c50f921dcc410811d0a8a033446b8a6711b1151649b8a67127110be27f85570a8a24fc4fa89fd0a3e1bc42b6858f12420cdc3cc842e8b1f06342bece73197d151627f85450a1a33422a2c29d0b7e01645c24541831a2e120d7c8cf035e24420bdc6f106663b1c0bd8251879e0bf47a48f9112a905ee39384ff04f23e0c38984f30c4e22920b3c055000a059c07a817b16e600c4128892f137626e462884ff137909460bd8b730062094447c852591ee13fc292425184a205ec2a286630a82063466889391ad230e448d4541875a24dc49c8be704eb09d42a0455b800624d22a2c53302f62dcc01884ff0a51150679888c28a5324d442f8a2284a305ec12885570a6e14a447c88fb087a147c4e645298a52094a29bc93f13fa))) (q (q (ReplayFast.packedGroup 6 0x12541c980e484a306341d680f5117626c44ef89f70976147c0e98923066a2384126cdc5048f209429e41d38a3e15f20a6c16705b6001402b81a106d205340e98309041717341fd41d380ae059c0e9820b11e6220447688fd048e360c3cc80ad109222fc62588e2848f23b444088f306a2023407a88e3066a08de0f388be84171b7c1058a3b13a6269445784308417063436f86b1075a03d40f38237041628ea11bc913066a2342105c6df0d62079c105822b066a2214218422b90fa10c20f3c847019a306a0e9c6df11f627e44fd81d30aaa01043cc891b11b21c2c19a868301e905360a681e711e6220447688fd11f20d7c01c84bb011a03d467588e3066a22fa0f3c14d031a079c45789a513a627c47078039103e03d419a891d06d62aa465f41e7831a1b7c35883ad01ea079c10bc4bb0f15082e46583351219079e4e5899d114e24645df833511ad053647d89ef115626844e789f903a605343cc891b11b20cd421541d3939e26844558351011a18dc07a891b10da0cd45918eb103a623620b3ce0d0416001402b805b0dbe079c49d88e5127224fc3588e7b02ce24da105ce0d00ae0da439c81a100b6079c49d88e50612015c49c86df0d62059c49b8889126200142ee83fb127a06942d885550d7a1b7c3588167031a00141ea835506a6211c430886d10ce21ac5158a1f105620846d087650e921c643fb853f088e185c7834167807212ec07a8ceb02cd079e17e805712aa239c4ab86df03ce1bfc7428e3310d9080e01c895283cf0cbc0e3c6df0d62241a0d0c05706d2202402b80d705fa25740bbc95102eb1b2c01840d7926a24e44a08433006101ae4f68b810061016e02b800506d2198c00f873900b6175c63f806b06022c7406b855b09a62e441d786db07a60fbc088c20d1ec5035e182806b800a016c2eb805706d2198c39c806b05b6043400184d30db61b1c184406b800a015c1b486630e72016c2eb806b09a61b6c3638f6305d22492035c01f0be5016e02b83690cc61ce4002805b0bc601ac5a1830112ba080c742882c80d70aec02dc05706d2198c39c800500b62e440358177140a240c504829d0d12347c7c3892301ea0cd4470406b80ae0da43318739000a016c5c8806b05fa031e4ab895d1e322562035c94112763c6449e405b803e27b44f389e511ee1b7c3058db680af001402d810d0062015c393806b018e175c27f89eb089e043c316820b07ed031e035800500ae016c0868031018e13fc26a8727188a178c72683d307ba27aa063c06b000a015c02d810d0062043c27f89ea80d7001402b872700d613fc06b8b5e80d7015c27f806a80fb0a747c3868b11b606dc46e406b800a135402b8727188a016c086803106d227a44f38c8d036e235448b885f066e03d202bc0571c3a079a02bc111000a071c0f3830100b6211c4368a1f00ae01ac3cc80c7118901ae0358e8480af1b7c00281c70222211c4308a7103ce0c042f1807d00ae322448381a112b101f602d810d0dbe00140e38111108e21845388d5510da1ee450f81e70602178c1a9888d128e01f448381c314f6084c2b084f1199d04460f3830112ba079c180805b05b60da40ba811101ea0d2474280051092031a088c21702ea016c00281e706020b6c1b48957022208d456d834d10da287c063c0c712b5085e0ba8005038e079c18085e300b613544ab895b129a22344a3808d089e1cc448382af158505d60f3830100b6080c07a8e8512ae0b0436f810d0c1605d2101c20300ae044210ac6df1aaa274c4398a2f0ef1044648383350221080e4ab894d111a251c0d7808d03f7231419a890683cf071c02d8005021e079c4118a0a815f3b3c05741e7838e016c0f382591205079e0e3800503ce175c02d810d0dbe211c430886d14e235540fd821506a2080c07a42158dbe015c64488e3034223fa101c05b038e211c436810d0dbe21845388d5503f623b444087b9143e0d4c03e88e3066a399445f407d852e01f20fdca1f1b0229940fd86370a0221f20fdc5011195079e00281c7021e016c0f38a0b1202280c0fd87990e2907ee4d688b713b618dc436871516463ac40e941e7800a071c087805b07aa05dc4ef89b11176281448185bb053a32547c380f511c20cd4491860f0d120bdc50486c70b9a080c6c08da11b4e0d543af87490fee079c41888550af619f4204865483cf1ee43ce8e6105be3584161873e82ef043436f817701ea0d4416081e711fa22e40bac77902ea2faa0f3c849193905de0bb88f3110223b447e81af117e0cd4471808d00ad06be36f877910da1ee450f817f0f320dd4740835505423e220bbca37039222bc4e9817710da2c8c7978611123a06bc19a88da838f016c08680310456016c086803113da071c4f5810f0009074e30b87bc838f016c0868031046e26644e388a3038305dc6e541af9d7a299444987c30eda1faa0c7c6df021a00c44cc89c711461de4436823702ef287c31b8d8080b71a4427f8691000a13540bb817b00b624fc22781470ba5016e348817700b60014348817702f6175c29985010cc61794472800512821b7c444836911860d3453287c114e2068449e8f8506aa063a0d0c3af166e0934574418f8f8e1f843e287970c9a16d433a867b0c2210920bdc00502f624fc02d810e82f7250402d86df12761de44368a1f11ca299438b4177800a) (ReplayFast.packedGroup 6 0x3dac34687c70f6a0a0c6d0863306d9010e002803d00860124032c5cd079a21da024c005028a000401e804300920bf401c4049899e1b1423480450bae31fc5d88547133e0bb47bd404385b605a201ec03d009227fc481804312820da4002800313ee314407a851f0976063445d89b113be134c5b98031000234844ae834f0d8e01ac5c881d30e72248c3318c1500ca0f9a035c90313ee314407a895d059e147c0c68d21069e22ec4d889df000a0254470806b08e6259c1f488590de62a5a04ac51f097601960c6824c80af0ebc1f783eb0146018c01480271bf5012636f803d00ae23ec02488f880af010c01e8057012a019440f8844812b1b7c40b804900c901ae357846d036211840824065815e211a02bc6df126e012449c403d80860da418480651206001402b810f14160a74021803d12810196363800500ae043c26a8043000201942e6806b075e2ba404a80c706da0dbc2f2817f10660a7411d40c78b9a0ebc57485ff056102560028b37075e0d3c1a880f5059e1df403e85a70dea13f4280899680fb0b3c3be8321063e3be40d5824503da08ba035c00500ae043c0218b7302f6016c479888111da23f47d581af1065019602b800509aa0f4c03285d7075e2d7c2a683ea80cb001402b810f00862dcc0bd8ee300b708ec51b81c9042a22bc0e0405780862dcc08e806b0062271c4cc88a311ee001408781c103dd010e02182fd009f03944ae4049831a085a021c00501ba134c17e80430d8617340278b370abe0bb475580490781013e02182fd11ce2574002814512b600142e686c3053a255c2dd860b1d7e3c9c43688670c8e1e744158d228087001400082fd028a037426983d30072175c1d783ef07d6010c0518bb101d6018a01cc0c712b50006002805b000200e42f1804e80730014000805b06d200e40328309000a016c00086c500720da402b84cf01d2068c036809500fa03d41a885371b061f043e18a710f5a350459583d5127a36fc1fd407d88d20634002833706720b3c53682bd1b2e045403e88e3117e093c480411592760f5c49e893f13c238b40cd4095800a0004267805b00721b1408a80658e1e31fa01cc00500021b1402d8057066603d41a886eb00720bf46c187c114e201945fd83cd16621c744ac864d12b601b63928ecc80cb0bf402d8001000a1c3c73d82dc8073015c02d833301ea00140008039009f1c3c5a140398bba17346ba89fa8003016c02b800507aa013c0fb8065163a05244928955031a254c01c84bb0a3e03d4250894d066e0ce44838101118a0d541a980cd1da23e1c17380950f6e1d4c3af878510420004036877b141e04ac09c4149860a013a032c301009f016c0028369009e134c03285d70e1e1b6c3638e5d1ec5019602d8149029e24940b388e7031a108c0c683370672241c03288c482cf015c4aa414f80b6015c19980f5040625520a4c005009e134c02d86c705fa04540a481750db61c940a788f9120200e407a833706720eea0a7c16f031a0cdc19c814f02ce12ec14e8f8703a61a2a0bac149000a013c26986c705fa045402d85dd0b9a05d447c88fd11fe240401c81b701ea0cdc4714175831a01f40b7c0f50072094a03ec337067201f40b3c92100ca237a0a7c91900ca235a0a4c005009e134c36382fd022a063402d88e5126e00e425d851f01ea15f41eb411580b61be402b88fb13f224e408a86db0e4a3c845ca8c951f0e03d419c88d8822b015c47d805b000a17742e689fd172a27ec64a8f8703761a2c07a404f80ae0454001c36916e6000c027411580ae12bc02d833305fa03d458e80390062278a059c0b311ed016e02d8e1d000a016c2f1805706d2059c269814908d22d0c5fd83050e720f3408a83af1792053c605834c822b015c180830512aa06344928957022a251c446894d02de1e6405681fa82df251c446894d011a241c19a81e71189053625d8a668293016c180805701cb25540c689530976147c759405b80b6015c002836901ca175c0a489ff1416053426983af02de11a424a82eb029e25041848349069a23841678631181e3d4c72a82430d5a03b43cc80b715b105be00283af09a6175c4fb803901ea257436382cf16ba05d41e9855f15d22f6c1df8ee914b5053602b89ed006204340a6895c8293001407285d700ae0da40b384d3075e052463f84690e721254175814f06120d241a682cf0c62303c7a98e5504861ab407680b7054605bc193414982ce1b7c0728057000a0da40d0810d108e21844368a71143e3554057818d1b0633ec1a780f50292239c44689470c6d052616d83af09a6175c36382cf16ba1ce40ba83d3084e157c574834d0c4219fc0a781490cba169c7118326815f043436f886114e2355443687b911f627bc45589a10c6e02ba0d0c00502ce134c07285d700b60da40d0892512b609440ba804907a60bac1e042519d9a0ba47b141a1875e134c2eb86c705fa2d7449f817507a6109c574834d0c4230d20bac3af0ba60fbc229868100c63954760416780ae0da40b385730345059e0188175021a053617e80d681cb016c02b800507aa06842698167021a05344ef89b1117627fc5028903141606342ee83ad12ba03d4128849708d20fec50485550b620394491833511c21e646e28f8706aa0d4c418883d05361d7c66e85770eca1f3420786530c3d03964008cbf0186)) (q (ReplayFast.packedGroup 6 0xe03988e700e60da4184800500e2010c0018bfb079a134c3628469008a00f402d8c7f17920bb438680e31b19016e021803d00060014038804700e62fec1e68955078611a46cb805b12b60a7452c87c10baa2562039c00300e211a4002803d008e1b1426980430002082c05388fb11fe24040c680730bae31fc3d18bc90a1213dc38687071caa02cc6a1407388d201cc04a80f514ae32ca053c00300e211a4362800509a6010c01e80a70bae31fc3d18bc905fa142427b850d0e1a1c1c72a8997016729544bd40a78086001401e8071008e000c23486c509a6000403982fd0166025407a86eb0a6e0a7452c87c10f8629c43d68b2b1f09025623482cf14da143416786f1012a15ac00981b509ee3d0204ac2cf080617ec7a08325016e0322039c34f06a203d437882cf14da029c18f407186d201c4184809500e201cc02188fb11f2147c0c68d2111c90256038807311ca010c47d88f90a3e12ec0c6803d000a000c363806d1f5623b444088f30a1a22fc03e82a119ce0ef4123407d86a60d540c68ed30f861f243d688211f5e3e22039c073000a00f400186c700da01c403e818d018e01cc03e829d14b21f24410818d029a01f401e8003053a0634038850d01ad01f600186c7000a010c01e806d00e202ca039c00500e61734001803d00020d3c1a880f50de202541d78b3700fa2ba204ac0050086000c038803d0d8e01b41a7835101ea143405d82cf00021bc41908ef905f6076406e89f5127e26b445b89db012a237a06ec29d01ba086449d40dd853a3b4c3e287971751035e49b88d7019a2b9205dcb95080224e2039c043000a00f400186c700da01c400083d300ae01cc05d88fb11f223fc4808cc1165902ee6cb84770166063405d80c793ea24fc28f8d2081772dcc00283d5053a29643e087c30f8a1f1c0eb8a7110521e5c3f08f75017612ec5968afb1a3a28043738d61033902ee7ba899d13e627c46448d611a5a0672059cb9512723e1c28688d880e70d3c1a880f50de20b3c1908ef9036101c617e88e700060bf4021803d00e6143403840af869e3e34742405789a6175c02b4073800600f400080050e4a01b435287130c463dda038ccd100e2254c4ad88c50976147c7398a6480b7010c01e8001000a0d3c0388e85011e0c44164831f0d9e029c7514003808600f400283690006133c02d82fd01d2068a02dc005007a000c16e80478e4a39ea001c04301ba000a021c03d000a14cc26a810f09fe02cc16e82fd01d204744f5829d1f0e288a01ec043000a00f402d80471282043401889ed06d20c244ff818d08d222f426786c5000201cc09b8473075a0fa420580f50de60b3c35c84610ad214c4151839080e7010c002803d00b6011c4a0810d006227b41b48309041628244ff818d08d2240c45d89b113be133c362800111c201cc50285d718fe2f2439c80bb0f3101ce06688010b6215541738dc51f0e1e643db883105120a6c1aa878519ba15dc3af813f081e1d64039405b8086011c4a0810d006227b4481803d088a097a023ce0b0087001401e83690086011c024830904160da40238005007a010c024830908d2133c00080af0a1611cc04f805b11e6220447688fb11ca23f408680c71b0602b4757884911c6145c07a801d05462042063c8ed110223cc1a78351011a03d447182cf182a1e1c6a1409f88d2133c239850b18fe1e8c5e4873909f203841c68563002e18847a9405b800a142c26784690002016c0d286df127227ec4fc810d0082155448d870b09f20e6435180df10b603d415f83930de608a4524832480b711a400284cf08e6142c36280450dbe00041a7835101ea0b3c02d8787018e027c40a86f31c4a1ae42b48d66813f0b3c3c384690d62027c4b380df071a0e4c00b8a491365031e1a788ab1342273c49c89f910b6023460a891a815f011c06380af046e2392063c04319a20da40238005007a01241848469099e1b1400085d718fe2f2439c8a39017700141a7835101ea0b3c602851517b618bc3568e55064206c405d80ec815f010c6688369008e00f418486df01ae02bc46188cb11a208ac51a40af809211a400284cf0d8a00040578187069e0d4407a82cf00b60f0c06340d793f2383c49d40c7815e211c430886d1456287c76980c71b9224f2063c6bd0b6215542ca81d903f20bec07b877e815f22ac4d089cf1c7624e202dc2cf08d238a465e816b185101261b481a30062043406b40478086001401e8369008e2fec02d8048813f247c00e8103107101ae483801d0206214202dc3cd08d2133c63f83af17921ce407580e305da2a641c64049800a00f402182fd008e2fec1e684690d8a000402d804911cd016e002803d099e010c17e804708d21b14000850b08e613e44aa818d147200141a783511d0a023c1658ccf0d7217ec18f4049918a255c024818712a90126002834f1d0a255416481c7011e309c35c831f045215aa023c04305fa05da021c005007a0da4021804700b60194024405b88d2133c2eb8c7f075e140418484950a8e153415183f3004e03b2024c005008e043c021817b1dc6043402d40478086001401e811d021a00c447b804913d20f3404f89eb031e279c64a80f5008e356a024c10d0062266445189c7000a133c02489e70a9207044f54049821a00c44cc88a3138e00140e4845913d617fc22785dd0e62) (q (ReplayFast.packedGroup 6 0x262c04fc09f19462622002c4d3060223ac2ee86c70dbe125c28f80af1312186456d800510c221b443383930f7220ac16f82e719ba1a84061898b1b8233ba057c3010d8e0b3c02b83af015e0f4a071cf15131a05d41678edf1012242c78b86df12fa05dc4c283cf0a3e02a44c4817b13160f1405686ad0ac605fc46480a7109e04bc071832482ff060475940ad8ba21b1c167817f015a160a0bfc6c7059e0ee40b386b914b611742368a8514be213c310822d0c8e30620bdc5d10d8e0b3c057855f166617e20bbc97d101205dc4c480a995b621b443383010f7220ac47582df0d3e02a20bbc46909961b1c1678199015e157c0b386b882eb25144af8f1705fa05be521892882d720240b4c2fd1251059e37982a682bf0bf44a2415d97f626120aac29f05162a520a7c6f30d7105261ac830f02ba1c7a08dc6490235001630c8adb10da219c3dc882b000a0b7a0a2c5d9181104e641e87e50ada263458085d11bda106c4c541158f72042607482e6820b35dc63841018e4e2022077c22d063d03a606a80cd1306143446440dd82020374074811513121ec447582ed1252030c08e82e712fa1edc3da87770e9a03bc4648b5911e9037606180dd05da24a41738a1710ce1c3c08240e9931a04544c485d101d204244c7411d89a6015c42e8b5c822b1ec417680330ada075406e81d11de224a40768347022904263168493091e160c3538f3881bb0bb449480dd00661ec40e881d51de204240768115931e030c00e81118006257a087c357061a099c38e41098a1a03b206ec0dd131a3b1c0804105908e263a081c0e11191037606e810181d2263a077c03301c2213c63881bd1aed03a6176892901863a92072cf471309038e3568561046208bc13b832081bf132c1e740dd81860bb427f892905ce1ee4051c50d0926028c46440d78d8e2512063c2e510561a7c44e40bb8de63d0205bc293175102ce412855912f9028e4c38181104a05344c286c50912123c09b883d104a261c331889703022e644be80b3017614fc28b8e2909520f0c1e680b513162e4c4c485d716ba1ce405b870d0646028c72a8d8d159606fc07640bb92fa261443d883d130e25fc4bc84350a6a10ec05b8b9118fe262c4c482091a6902de33187390e1a142427b8c5f016e17342eb898b13122e4c4a283c3197902de1f583c3079a262c5c989890ac22c1a059c6c50912123c41e8825130e198c2a1853d086a145c71484a907860f3405a898b172626242eb8b5d07e61ce4013870d109e03b40df858a814f263478b86df1d761ec447586df021a1ee416f82e70d421bfc430886b014e075c410897d09a611cc2348985029a147c25d81090939029e02c84c50f72251436382df05861a7c15f879d0ea2006c086889512fe25e4430886714e220ac0548989077202bc4c585b7040208140ee82911d2a029c61e40af8ba2157c57480ad8c4218bc0c48c5e815316f46ef40a782aa057a04dcb75092902563148f9c811f107c321408d898a09ca03ec16101f901ce37d8697113901c6160894280db1ebc3db81d7148201b201ec6e5007901b622f86c1078a2982035c2c11789017e20c863915d1016e202801500b9013e0aa80a88093253c47c40458de63d82021ce6b0b0900f61608e63147d00c600e8906800b1a7c2bc40038f6628fa000c0050006178c01884cf060a00f42348b43000213fc5fd83cd00862f2428484f70a1a1c347a889968087001400180310d8a0c1401e8301000213fc0368bfb07860f3449286f9129a22344a3895712b225544ad818d172620f450f87b91d02010c07780388087251c446894d06aa061401cc47708590006018803d08d200142678001075e1254061800306020c144ae8ea51249000600280030062133c01e8301007211a4182895d124a2534446894712ae255400080ad0f32360c46288490a1611cc07a84f900d5000600280030062133c01e8301128e22344a68305124a11a4000834f1d0a023c0468907184e079c4628473157500e600280030bc600c401e830110ee25d41e68038807b000c0188005099e0c142f18369007a03a472681a2807b00f40018305009100f600183050ffe0472018c043009e13fc01e895312aa12ec28f8031031a39cc1b74031807a001402286c30086013c036895b09fe25544a3888d129a000c182892512a61be458e8031085a12ec0c6807d054201c2027c03d12ba013c0018045000a010c01e8b9100b6255c1d78b37041a1534124405b800601140218305007a2494119895b128e22344a681af1025011600280030bc600041e9804309a6016c27f8045075e3b1c72983eb00c20c8a022c045000a0004021805b09fe00f402f895b01361c9403681370d561a940808f830e2613dc057405f80be00f44ab80450086016c27f80730a1a0402039c03d008a24944ac864d12a612ec28f85ad1976251c446894d031a016c37c8b1d006210b4038c35306aa147c14a8f8880bf010c02d84ff007a255202dc03d009e001402184d307a6000c2f1805b075e394c1f5811109a6178c2a686da80b700f402183d312ae016c02f80450852249202fc045000a134c00185e300020d3c742895d111e24944a6888d128e256c046844f0e62380423c89070d4a23bc02f8211184e22a45c4405b807a256401e895d1e32255a022c3050005010e1fe803d8602) (ReplayFast.packedGroup 6 0x1964a2897d00b2261c262858d000a125c3d283c3168e1f943ef87b90ea21e7440e816900b216fc262889512fe25e4730820505160a7c03e8e17023203a44c7403380ca082a016c63d0c52317a005c987000a198c352800b15422d744c583d112fa00967a3815c80171c1c39c4005800a002a00ccf4712f9002e01687b111d62634012895f0582002c4c485d1030a00cc25886d31316157c00c89831d9a1344265897d130e26141e780e30b3e263c32386e505be21bc6f44019801626244c6802512be0b0416f87b7148202a406a89870a92371c4c2400b8f6223ac4c689450016260c681813912fa261c2ee84d50309002e3d888eb004a257c16082df0f6a28843a687af14e22514363810d131a3b344be80590b7a08040ec809b130e002c36c80af099600cc1e7898b1666168c323851f1e7e27644c7400b928a26343638ecd12fa04343d888eb004a257c16082df0f5e1ed451085bd0136261c262800b112a25fc4bc88911316155400c80ea8137002c4c684d10466262c2aa8577072613fc24a898f08ba1b9452640258f6223ac005898d112a25fc04d88c9128a1b1c06682e7014e1edc3da897d0eee29045108b59130e02b44c485bd1a06260c26882331316155401280eb8aee2a3c4c240ad8a9208844c284d11c26260a053c98d0bba029a04dc7b111d626344a286c7059e05ac07586d90066262c056809b079e2ccc62f86f502ee157c27286b882ef25f44c48d0309f2260a075c9450f6223ac005898d030a16ac2e885c90bba26244c583d112fa340c4c180eb130a14043d240eb9a06260c02c8555021a22544bf8979097a0f140ad81dd03b6336c1c9839d092a117428089870032148474a80eb1765026e700809a82eb128c1e7416b8a0a142c404415b8b6e11345e3820081b718ac06d41478abe2a8424286b8827311dc299816a806700cc016411581a60e6a081c5b7146503ee26984d51e51026e269880880670614053897d015e026c268898301aa00ca04dc987014e25f40c280af092e12c44c6889512fe25e426b80fb13120064084809b131d00662aa8059078a16dc08687af0f6e1ed40eb8a2b0fc62884641859117660f8c4878f5503b607742f484370031026e4c3897d0b6e12c444a897f12f2040c16f82e705821c04066895f0c32232448583350135040e2aa83c50b6e04343d787b70f6a1d2c0eb8a2b0fc62884302861719062ecc7aa81db03ba006207dc0a712fa0614057847700b212c4002898d112a25e42b680e3131e03ec50b82c710ce3d6207dc059078a16dc16f82e70d420b0c16280d10e761f3c07583e307c210dc1d340eb821a1f6c0eb81f081c701640028115027102be4c280ad899a132c404409b892e007426b815b01362512053c18509a61354404400b801600b2050c0a10102114c7814035903a0532005c005131a002c4be80a7006a2022053c00b12fa263406b8e00806b035c766400b806a261c002898d015a26242e880a7098a05ec06e8989001626342658491130a2a64071851f109e263c0bf8102815b02b4053c94505fa00d405340ad928a1b1c01a898707aa030c002898d060223ac2628059015a132c234889105fa0f4449484ab01ee294c17340ad928a0c0447580590b7a00d44c384c50016030c44a897f12f226140af8929015a0b9c0bc818103161edc3da88c90eee1d3451080e102320814100884f04c2067c3a28dfd0f1e07847aa406d8306132c44883d0806b057c0368983006a26240bb892880db00d44c485330016030c4c6889512fe134411981471316251436382fd060224a44758025130a29fc07f850101d900961e284bd00b204342d78555118e0b9c3d787b70f6a28ac3bb87e30e9a164408c83e107c603ec1cb80991b5e009201ac98d006a260c26880d7044100d63d8815f125211dc4c685d107aa002c07980f1002600d4585855f039e18c42828042806b26344758549130a030c4c58033896a0b9c0368c8a801726340198035015e261c00589890ba211442c585870c5e1a9c006822109a2251417e84f501e1002e005802d82be24a2005c2db01d6263c2b6898d004e00d4057898702ea25f401680330016030c0bb898301ce08cc4c585af030e1b442ef88eb00b20b9c3da874d1442081466e8dc3050617fc485825b04aa0d2418a8317045215ac52d84fd110d061e2688185800a05ee06b86da82eb13540ba4177928a0c0468188ea81d702bc4c380350066038c0af892901d625120bac5dd1c0503ae4c686c706023804475897d1a0613fc4c140e3931a262458085d10b1502be06180a9130603ac0738929119206044a280ad800a263436383011d9a23ac4be8059098a231a054c15f08ee14cc053c809125100164a28f17000a232417e81e71251000e0618002813f290c4af4005800a0bf4494898d1e2a202404f895f058216a478b409f803a0cd40ad809b909e01dc27c850b112e317c44386f30c4a095c15a874e800b251417e89451e2a263449488091dbe1c9478b817512161b7c04f80e3069a029c05789850a3e00144be83cf015226240bd898b078a02b435985630ac2213c07086d7013502be40481770602082c05788ea813f202426284bb12fa26142ee830107f623ac4c581e7013e2322071cf15131a202476f872502ea242c78b80e30bba0c0447581e7119200144c283fb015f))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c63142a98dde1bb4284800c854f000462f420f8dda1bbc54286ad041e1c242c140ed826e03b2107c6ed0dde2a14356820f0e12162214ec6ed0dde2a1416d829d05521bb437785d9054e14246a142a98bae3412153c1470dda294418d42a58dde1bb445288f70bae143c4dc88d500b207c4262812085430a4c688429d8dde1bb435685830b0e18e431d829b802e2a1a0cdc19b03062c1a039c60b00e5043e375810e82931bac0a442978dca379201ec10d007901962da806480171cb400542958a661452148c5330a250a362998510851314cc22d42858a66115a141c5330a61091627a824484f313cc122427789e2091213ac4c7048909ce2a6824484e3152c122426f8a9e0912131c44f0489096627e82448417141412241f18a0609120f1c44b048907562808244838b141c122414789fe091209cc7350489041e266824481cb134412240df8e4e0912064c72f048902ee20f8e4880171cac00540b38c720712051c1c3020d027626a8244813700044bf82ff1299025e0f080df0db500ce15f82c10d721bd407a400b800221c4019800501362624331873910120b6c0fb8097023a0c2448586c7013a06ac0c1800b079e062c0f8818d0bee18a417881470b0502764be8005048a003c7a387a51309026e019808d931e0014040c1c910e101ee072897c80670914404807b0de203d4040803280f70914404807b01ea1434019c005119203340c0803309a6132c4be8985128a02cc18087511dd623aa019c181019a0b04012898905c21ebc3db877710422514046898508d200ca046c0cd05820b843db882103020532019c0d70dd60014610808d006625f203dc3951012143403d88091192027427b809a813b033412280051012027426984cb0146261203dc809000a091403d890b013a134c265897d130a3d1c0d1820a813b0274404407b90120cdc286807a81473914059409d928a00944c4813906250206286880880f71bc440482db16de142427b89d90dae221c012809d08c6095c017807b010201fc05182d705aa213a051c01d063e078c0ea409d901209145b786d7004a13dc284888713b223240c080cd000a02743db87b91042028c5cc814d12fa261423486c5092a3d341d8822f05ae258c064804504e23b9a04ec6f105b60b8c15f8945003a0c7c05d8b0306ca002412c808b03aa02745a4404f809e3c2a12fc6470ec5096e25e8e9c84a31c041284259855a0a940454255883210541f9425383061ae2128c74b05c9093e0d181af14b60072126c66300023b7a124c33d0e5a18d4224871283fb0a4c0fe424787563962122c0011229090e0008f171d1a3b7a00ec013044e00747a041a588d2069435c4007800e0f9202ec00700b908f60038d8c8477001c71f4237800e359a119c007129108c600388a0845f001c1c5422d800e0e42115c00707fd0886003838e8433001c4c94217800e0d82045c007011508560c181ab0b0d00c64a180311189077e4a288c503be256a0abc52302ae14f20bdc0cd1c95019e2658067095505a62c6817a81431634050400b801605a2019c03302d1041e0838168828f051c0b4405f80be05a2108c89102d10836622816883cb07940b4420b992205a2104ceab02d1080e747816883f716344e841eb83d605a2052c0a502d107e632e816883e717b40b441f1994a05a20f7cae902d107b624d816883c32e440b441958b1a06520e9cddd02d1071e6e68168838b34940b441c1996a05a20dfcc4f02d106de56e8168836b2a840b441b1879a05a20d7c56702d106ae2e18168834b1b240b441a38d8605a20d0c5cf02d106762e68168833717140b441998b4605a20c7c5a102d106362d281688317167c0b441898b1a196a0c3c58d0cbd06162b281688307157c0b4417f8b1a0f4a008c58d03e5003e2c683d0800f0044003800f02fe0bfc447417f8002213a0bdc27f0cc1024e04983e280e721ac417807282f329044324177867a3d720b5c61307bd05a6000898082bb1b8c37d40358ffa00d2044c5d7011104262bf8d8a812f263c00286130dbe1bf443687b9012e0b9c40280cd130614044644097800a263c30986df0dfa21b43dc82df021226243ce829303ee198c4048739023a025a09cc0b70009042630785bb0d3e15d4418882b0f72219c3078b230212263a05bc60f0b760a4c086889512f205742ba8827106220ac53887b90f3a21347308b2b016e358409c869b05861cfc3c6860f0b761a2469487628273183c2dd815d0aea20c43dc813902d1057630785bb0d3e05740b4cbeb131d05762aa898b0aa6183c2dd829302ba1ed43a687e118e202dc4be81d9193619720aec69f027303a4171412183020712083c55f0b8d03e62dc800481d703e47c940e3821a0b0469f40db8dd60c3c5898121024a30ca057c33d1ecd02b605a8106814f01c416f409b81b6242a03ec61b047a10442bd40658c9e07742cb402589fe01f42e185d90bae0194012407d81361ec447580a700fa0092053c72702f5026e04d856113b1026e583862713b1009601280050cc623ac7a4800b079d00964be8987000a262c1e8802480fb25f402c8987000a16fc36380650abe002c4c283cf016616943ce8c8080cb261c4be800513160f447a387a31309002e2658469000a198c362894500ca2624550855f0b861e8c00587390d7229541dc870d0b05) (ReplayFast.packedGroup 6 0x28e051829a82ef05dc14d408f846a023a0a2c145053500b6016829a820b08d408240af815e0a6a04ac09505350116022829a86b70edc14d43578afe0a6a1aac41d05350d4e4cd829a826708d4099435188260a6a1a6c2351c4508ee11d829a869708d46bb423184620a6a1a4c23517a50d1e60a829a80eb01d414d423f847e0a6a114c22905350d16314829a80ef01dc14d4227844e0a6a0e7c235039d095e12b829a80f301e414d43438c7a0a6a0e8c23503a10d0631a829a867b18ec14d4337866e0a6a0e5c1cb05350cee19d829a866b0cd414d433986060c62199c01f0c290cc668b8318844b089414d42b18a3e0ac2084c10905350ace2ff863b056619d2010ca2f00410ace149829a839b18fc19e872d05660732197c2931cad0ca63078c30864718c414d42658cfa0994339431f85660ca41c040db81b606d216ec13905b90c6e00089888633000400241bd8c26378a02ec1bd053500567af86b708da11ac20f805c801b005c0068015071908863628220862f257400082ff131d0ac6540866c84db0b0477e41c383860a6a04cc46b005a2722049c09901250526136814905610ba62ae82e8854b1b14152431597ae0a6a189c5ef03150c46159829a861f0ca414d43058bfe183c5b7829a846f1adc357846f08e20c7c613823704520edc0064301867a0a6a17ec51b1ce10a6614c8b2485f70bfc2b840ef8de60b5407742f58ac60b5435c4253803e094a179ca150ec50086041889300423af41574003875e11a40018494829f1b1c0c2814e82db05b414142e983b62bba0aec60b0b7e1eb44148a2f1cc236642bd8d3302ba0ba20f7c1ab03dd0b7607286da85571b843248a7c854f027410640919d7e218443688670f5620ac048427584ea29fa110c001130905e62368220829314f404c85388017002c1fa41278c322fb2039c4c101aa182c0398179159d04960d58183031d036e150809d0405024653881650dbe183c14985bb1ba637ac155889f0c0e366403e857b1bea1a7c34e80911aa2008c0a48eb705ba036c09287190eb90496092812705e10306060825684c700044c140a184c600ae1f583f1014200aa152c1070db50a8604e8107079d08be149822e848f0334150422f98e2317461b420f8fa20aba102c62b063107a612c8277199d04a604e8b5c822b039406f86da81f724a400280fb0bfe18ec08a8983004a12c436980e50996134c36c898512fa0f3c21e812910e106563a182a8825335dc2df810500b21e6c3cb87e3109a3a7433b81830c8e062a08ac929022a04a44c280fb0c76242c06a8477020206544be87b106120b9c36387b716ba2904336809c832b00141508870825311dc0808c7f12fa1b1407d863b1216035400282a111d6176436d82ad020d045649480fb0c4e04a446440fb81d21ec44758005022a040407d81b50b6a007c389898303d223241a383391aee03d459587b70f6a29043a68195040a175c65b41e9822a040407d81b5003e260c3d888eb05ce1edc3bb8a41032a175c368897d001e07a44c28bf9163e07c462f8561041e130c23d420f88ba12ac35c82f3128907a622f84b508f5065636d86a70d8a160c4c28393156903ee08a89830f6223ac25886d901f604a446480d91a621dc417387b7148211ec22f8985099e041c58f897c80ab160c1c9805481f712c400f81010e26260c1fc8561008631fc07d89850672117c06a806b01e9045601286d903d2276200fc00103ea000400f815f0606007e1078115126a0a94107801f0dda1bbc45286ad05e904560008195022a24a41178001037a091c4be86ed0dde0a9c0008005025207c415688c8822b08bc0ca81bd048e1bbc376833d1d8e0bec08a8d4311e2240428781f1055a22fa123c01f045e1bbc37686ad0bae091c2c18015000d045600f820f0d5a04542c184190085045617d85ab03561bc407a82c101aa0b8c3db87b50eee29043a68d0500b2130c5ad8119040211ec08a815303b61da217dc195067a3b1c6bc88e5127e091c28781f1125e2ebc4614195832a0bde000892905fe24920cac001032a23ac15ac2ff11cd06560ca829b800234220cac22f0dda1bbc14d8247056a341400f820f02021bc407a86ad032a06ac17ac4190b05065659587b50e9a06545638d16856b000437880f5058200146bb82b512f9091e00f86ad048d026e04d8d4482ab026c0aa40db8136036a178c09b143102c604d80b081fb026c07e42ef81360e22176c09b06b50bae04d866485d3026c77042e58136385a16ec09b0ead0b3604d84668597026c6fe419181360642164c09b15290b1604d8d4e857b026c3f442bb81361d22158c09b0ebd0abe04d87ea8553026c3a240098012004c0e7401f8dda1bbc2b68c690c7200540068017041e229400f884f05520c0c66b42a9845e1bbc3768639002a003400b856d18d2083c452801f109e18ec16d8307039d08be37786ed0de21ab42b680f5053a0b0415482af056218e4634863b002a005c0068d43101e08bc14985870bae202c15ac0d5198e0b92158c20f0dde1bb435685890b0a175c20c8e5082031ca408042af841e1bbc37686ad15362292154c30705510ab626180d9087a3e845cd42a980021bbc37686ad18be17645a9429d853a2494181800112890a7617e800105fe24a2107c5090dda1bbc154820f002a005c000884f053a)) (q (ReplayFast.packedGroup 6 0x340c4be80d5021a25e444a8827106220ac5158a710f72213473082e3147e1a6c16187470fb20f1c0db85bb17261acc12f80a484df057c3d888eb000a16ec49480d515da15ea0dbca710d8e02742dd826f0daa30843b181b1036e191c17c819884df1b1c04e8c21037d05462c58245005904de09b8294826b04dc09a405182a201420e2c1c500a1082e1058050848b091402841938326014203ac07500a101de03b805081cf039c0284197832e0142136c50d00a109a6195805084bb0cfc02840e181c2014203cc07900a10946285805082af143c028413182620142096c12d00a105060a08050825f04bc028414982ae0522127c69d05d5093630182aa849712cc158424985aa0922033c6c500cd09061608296846b16ec194422b8b760cba10ec6bd05d1084602e835683f713045cd41e98dea28b200ec2d50039053e167814e812f217404b40e9800203a20adc56102b504960d1812483ab000478941d18572098a034c7ad00d1073619a8050837b04e415241b98c260ada0d3c19f06660bda0cfc2db01f506460058d1682fb103c2048e9a82e7002c1984169931a16fc4be415b868a0d720a9c4fb00a104fe27c8050826728bc58682de82570ecc18a40cf819e033449a41218dbe06f2050c97d0142263a08bc28f06962632050c0a11319042623484c91ebd03c606f82a6818300044be8f47044102c619d8050815f07540284069945e01a2050c2930c262f7a042c0d904a101c625c824080431eb4010406f852601ba036c35d02f101a644980831d7a06e41574051800201a4464404d82720a9a021c6df14c5010614f851880570174084400b8cc60c6433182ff06060bdc015800b026e01341b481df12ae3cf419f85cb062d002e33182ff06060bdc0158137009a002c399836900821744021850d03be254c4ae837d06561b7c07a82df0f5e285c53888671bd2301c50a402b85fe2314399800b00560c1c08e806c805701a41838733001601b426985dd05fe01440f0817f005610d418182f70082254c0c080cd0976147c29d82e680db0bfc023830305ee0104528894a80d705dc7bb406985fe2312028ce7b00d9002e18182f705fe010433182b900160da40ef88c506560cfc07a8b2712b901361b4807117de077a005c2b906060bdc17f804100160126746895c80170c0c17b80cd0572010402480f504da002a024c0490082060415c84c1060604dc07882f7019a011c18387330616093c196824b03a20b9c20f8d3102423e5c3db82910ee200ec025804d0f0a290426c8133022e353409e838704560564095819f0e81002e02081810982011c18182f705fe1ccc07a80711ab201ac5de8d310f5e1edc34c869d00b2013402987710f0a045c09f813d02e601a43b480510622002c180817706821774060868480a3059410e830d034e09a405840498082060415c84c106060bdc06680470e661744316899505ce092c1be8d31024201543db80f50d0a1dc40298bd50f0a09b408b825d016204f2023c3070569010e36284cb1511010612680af0082177404e804303220102021c0a110ba1b6a020c0490082057c17b836705fe02bc12680470ba2054c152804312ba0c4419186850d1a0ae41a880d50aa61a9c2b08a8902d209bc18f80f5007a117c4a94049808e17441b38049049a0bfc057815302be0bdc0e6894a80930b1c1b3404786ce0bfc05788e702be0bdc1b382ff008e0ae45f28d1906cd011e1b382ff015e09c402381fb12ad011e1b382ff015e239c1b382ff12960d9c17f80af04e2010411a824d00da25740af82f7021a01644ab855503aa231406682e7111a251c4a981e90f5e1edc3a5815b097a0f142f381d70eee185c0ee81db00a20b3424f817d05950106331831900820214057824d06060bdc02482110bba028442e817f05ba011c27642c7815e0ad2108c0af05fe239c17f804112ba02144a5830305ee0bfc4ab8d03028e0ae2024c211020e0c0c17b827103220214057804904e20ae418182f7010a064406a82ff096e117c4ab8af31295084612682108323093415340418082064417b80850cc609c400080050572201450b886705fe2b6c4ab4271849a039410841918cc60ce2020c041015f198c18383188083198c02082ff0631010604286df015e01044ab40af815e23f2042c24d0cc61744000800505fe0c1c0a98303010a0bda021c5d1049a198c000800505fe0c1c0a982a502fe02844ca862d028e0df434681f104e2010c3538a8882a7068c16e80da810b198c0008005060e0bfc47385d1049a0a940bf81f701420bfc042894a81430934050408585fe0da4086824d0ba20a942db805912a6223425e83c5039a0ae440280d5191602143db87b502a61f8c520874d0126384c10081dd0321073617f824d0ba20a944a984bd00b2073417380cd03aa23120e6c2c70c4207a2050c09d014102be36f804111cd002e399800b015e05dc37781cd0bc10d9e331831880a30e7466d805111cd00d601a8dc681a70e840698b6686c714ac4c243618bae2d321afcb991bde3baa0bbc6ed02ed057e000830302bd0d5e1ab8584866700040af429b86660a6a0e6c1cd05350c7e18f829a8133026414d4237846e0a6a102c20505350306060829a86bb2f6414d400b80160a6a127c3f505350926127829a803b007414d423584920a6a004c2350011) (q (ReplayFast.packedGroup 6 0x8c4c7860b0b5a057c494810d112a23ac66e8827105629c4433884d0dbe19341794019839a089c00e81310649004e438829d007a098c269897d00b20014011898f0026262430580450032039421e84cb079e22540ae87951096080433981d90c8e1b640cc40138f6223ac043807b0026213a043c03d04c6132c26983cf003206ac0f5894480f7006401e826309a625f40728023000a002c1dc8215039602846168104802700640d581a3007a098c26584d3079e060c0c5818d04fa002c009846d03a60b4c5974045807a098c269800b02d221c2012c64f0fb61f7c515884d0b2e098433d4019807a098c07284cb130a00142698018804700f41318005008a009401184d3099601ea011c04502be24a401e802304c5009601e88f504c5008e01280231311011601e82630346024c08a8871008a257c375815f1252021c049803d04c625f4269810d01361ebc3db8a71104209b44ec8181030a05344c2846903e5026e0af85f5125101160d3898902be24a400280b703ee0c241678337007a098c13684f713b2053c1a3804508da0d9409a4093807a098c0a3819d12fa06844758087807a098c0af8929000a09b4074805383020d7a011c871007a098c2aa80050b5a225404380530f021eb441485f5113a3d2c2bb8305066e183406f850909ee317c0668e6103020b8c1af82bf058601141d1811f004604ea043c03d04da098a029c0050c9a212c3ca8835021a155400285ad007a098c4bc88950b22164c1e181db03ba021c300860d019a024c33d88571ac231c421a804b00a625f426983ed072615dc4188a210f723984171874305e2051c34d86a10552048c28e84e081270014043860d0c0221cc40d8979112a19c4049830501be06047b9853e812704342aa8979112a257c2fa82c10dd632cc3d78a4d1a6a0d6426d8154810f0334002884b10e604342d6889519ba20c43dc8b2b05c61a6c3b1408382da12aa032c03d04c6134c01283af0bae010c0328f530426037424a84e5083e04da032c03d04c6134c012804300161a9c74c8b5c8087175c01e8263075e134c13b804307d605fc084825901ba317c2b08586808700f413182770bae0ebc26981e318be158410980dd11d209cc5ae403d800a25e444a815f125204343d888eb010616d402185530d4e1acc032897d01e2263c054809d0c9a1b7c01e84ad004220d443985911a6a0f0c28b8499094a261201ec0050f6223ac041806512fa03c44c780a90086026c4c483710dbe193404e85d70ac616d4043817f007a08b41d981cb07d608f421a85ff1bcd00f60438985000a057c3d888eb010603c44c7804306e2193435a86ad0aa6117c36f8929021a035401e895f039a04bc190834f0e3a21cc50e8dc6810f01944be80f1131e02a402186a70dbe020c002864d013a1acc2a987b111d616d40af8929021a021c18480ff054612ac28b83c31a921c6a043c0050f6223ac04180f1131e0dc4032897d013626240218563045a0ecc05485d703960542034c0d51a610196078898f02be1eec4944043813626240af80fb02be24a44c7800512f22254034812b0f6223ac05f897d00b2130c0af892901aa1dc408c80f716b621cc3ee8807106a263c041800f000a16d40868979112a010c4c283c504b6021c08d80650126199a021c107094e1934021412b931e02fc4be815f125212fc5e14103878a16d441a87dd0236019473641018b6a040c126867b03ba110416440bf800a1ec44758083017e03c41b8898e81e3026c0d38988817f026c4c4815f1252067c05f40eb85a2251205fc0bf131e257c0af816e817f026c4c485d70106002c07582d701ae07a401680f10de608a435c85fd017e0c9c13f818681d7057c494810101b2026c4c480eb0bae038c42786f5046601742c38585072617fc19e898f01ae1ae422e873708fd040604d898901d6175c0e6810101c61bd40988233064a089c4274101839a026c4c485d705ae04bc02280f101ae07a2078c02d16aa317a075c1cb06c1038e01682110256213a069c12f0089020e06987b50e9a026c4c481ab02be24a40d1819f131e060c3d888eb00163a340418129036a25f40b482a100b232040c6408392f2026c4c4815f1252067c4c780d3142e219c0028ebd0106224c15787d701aa1ec418487b714821f8c475800b0dae2c8c0dc85ff03de07041c9805d000e2ad44c283cb038e25f40b4805909860f82069c15f100a24a2052c1010419026e3d888eb02be24a400285bb08ee25e444a80d51a0625f4052860b0c1a263c080830501d6257c16082e30f5e026c078855517ba28ac071821d049d026e3d888eb02be24a406a80a5000a182c4c7847702020c144af82c105c61edc52087af03ae03ac68185bb12f222542608d2f0e46034c04d856f0fae06c467880d51b8d06c623b815f125204044be81bf07920d8a052c15f12521ec44758d0312fa03540028477014a263c08080eb19ba22740df869f130a1d5417140eb81aa2bb2052c7b111d600140af892901aa25e444a826f07420e7c052898505ce12dc68180d50b7604343d787b70f6a075c5208a211a5e337444e82c501d60bba052c26f0726057c3d883090d8e24a44758d0312fa0014039809d01aa16ec0528cdd113a06740d885530d3e0fbc0c682e300962582052c49704de0e840af87b1061223ac002892900e6) (ReplayFast.packedGroup 6 0xbdc086860f0982035403686890e460e0c1cf807b05c61a6c34f889d104e20c4417882b14e21d44520884d009e31cc67b8d2f1d6e08aa036c00100d90206402807b8c1e1edc3da8a410e9a28843f08d2f03fa366411582c504d63a4a03bc30711ed01c6000802302e616ec036c0470009019e3ea87d9057a0aec37385231a6901860a0831c80a7182c2dd8a4b1095010e0a988a4808302c4389815305fe081200dc193003500f6005895a805b16ec3058084805700040024025839a0144190842100ee08cc14640239a320c6a00ec7e11875006e0cb808a8033285c4158c2a802b0d341a4818e802706bc0d94005800a00f41318023131e057c494801d004a00b400a897d004a0074011898f002600f41318005001625e444a85a7092a1adc234846b130a0f3c00d817903ca23ac0b48053087a12e4036816b04a200ac00c8c5f1312257c2f3860b0dca010c5d18e9b072e0a2c0204053802a007401e8263004a004c24a8469079e006c0bc81e511d611ac6e0815f1252008c4c7800504b2317c02981c91311014e0d180528037005401e8263004a004c24a8469079e11ac6e0801d0346006c036825918be0184033406d807a098c0128013092a11a44c2846b002a25f400e8023131e00144bc8895026e10f425c8407083e07bc4c4860b01f21c0c433886910d620ac3f0882104ca052c29c8d330a31019e4c4805383560c4c0f7401b807a098c0128013092a11a44c2846b002a25f4011898f000a02bc128843d0972317c00d815b1312182c07c8052803700f4131802500261254011898f015e0054234898512fa00143098703003621aa029c66f1745006e4108558802b00f4131801d033a00940d18023131e057c4948013000a002c4bc889500a6169c24a8dc108da11ac03089890336085407185ff002a17bc38185e703f2290c469886d040e06a442587b90f5623ac0e782df022e006c01482c3125a08e41f987a1086a088c133867880a700f4131801d004a008c4c7815f12520014016c0dd042a02044c44025807a098c01280050046263c1d7802c804b00941c9897d131203e4011898f00a60012021c15f12520b044be898901f20014011898f0c162b542bd4025804a00f41318a85003a068c0c1815f12520ee4011898f09ce296c119809e804b00740d1803d04c6061401280430772121c07586b880c3057c49480230119014e75f80050046263c3058c7680870014011898f005b26240af8081125100960af89290de6257c1608023131e057c2d48928803b008c4c7815f12520434009803d04c600144bc8895003a26240438043004a179c01686af0dba1bcc2d38f5f12be0e4c423897d001e0b0443088670b66059453887df021e34d428b8e29130a0f1460684bd162d0096021801d1312004c011898f007a098c0028025092a37042358c5f04b2094420f809b0b0625f42d585d9087a23ac0b5835500d90096043801d1312057c494810d007a098c0028979112a0e4c1d78a8512fa003c09f82770b66138c21e8e29130a0f1403884b90fb61f7c0128a2b103a046c0a585190a7100b600e898902be24a4011898f007a098c00287b111d600b403083af12fa003c033805313090186021801d1312004c011898f007a098c00284951e5e0182029c0590b6a0e4c02987e50fba1ee40994067808600744c48013007a098c3628469095612544bd80bd0772019a016c07b0059019e168806680f721b43ce87b902be24a43d888eb01ae00744c4803d04c6001416f82bf12f611b4234823b02fe041402b897c805b219c3ef886d0f3a1ec447580d7000a16d400e89890ac2100c021803d04c602244be8059020a00b40ad858907262514168897b08d22614029c3c5097a0f82021c7b111d6001400e898900a6010c4be809309b2030c0438023131e057c4948979112a0b9c3d787b5142e29c43a687e110ce3af4032c6df0c9a34d4644816302aa0402029c09300ca25f43d8805280cb00744c4803d04c6019409f4053818600f4131807b00a60384073884e80f700141ea80c1001e10f44758023131e00f4131809308d60374043801d1312057c494810d12f222542b1807b012a0e4c27185891c5217fc4c286fd097228bc0818e9a812b024c01e826308d600141ea80c102be24a400e89890ac600cc47585b50186001421e88eb02be24a42628059172d024e01e8263012a039c070884f003a2624049856101ba008c4c7800501422e8404c802a814300744c4803d04c6025407380930186057c4948023131e122c4a286c705a2050c0884095803a26240498561007a098c06e80a107260ee4245801d131200f413180dd015202542ec88eb000a026c4be85b3001e030c0af892901da014c02c80b9016a02dc1e284bd128a0f8436387e502861ee46de40b7807a098c4c2822104e902a604d897d02be24a4002824710e10286002801d1312008c4c78589174200b404cc37111d5024e01e8263018600744c48c5f150a024c04d897d013200b40a2825900a723ac02980048137007403289888133008c4c780050c26024c00e8989007a098c12c806510c625f2049c03d04a2098a043c7b1010e008c4c780050c2223ac2da87ca810f00744c48005087210ec021897c80c311b4030407b8046263c36e86e505ea257a030c23b013101161f783eb00c20a2200ec7b1000a)))) (q (q (ReplayFast.packedGroup 6 0xbfc05d809907aa004c066804100aa34c47cb85ff0ee222340b9818102f6011c14982e718e6032c3db87b50f0a29043d4813d070e1204697806f04720564002404185fe0102002c0050096083a029c181049501361238076809301340af80070056012409c83070175013e0058007137227ac11788f680930bdc0248041800e254201dc07301ae01d201ac2450416333a012c0b10dea04c4012803500a1005e050828c8027027c0ce825d0152054c0068017002500e60208052806f065c0c982170075004e04c818d1bb6062a003c02b000e007c0d1809301320c1c17f87290db6025c10481d3031a0224009400780560bfc04981a302be0bdc04c8007006e17fc18b86df0dfa00e443685ef0f72062c595809701ea057c01582f7007a00e41bf837b0efa0afc09040398016023a01bc00702be068c04980990166025405f8037009e073c10481a9035a0f3c05281a5011617dc27386f6800f024c0d1802b0132001c036807b060e017401c808b0dea0244006820880bb057c003895d05ee03d42ff8a1510da1ee4053403980720c1c0d1809301320c3c12481d3071a07a4006403980c2035c04840078126068c0af802b05ba0bdc04c80b3012a031c05180bf00ba0824035800702f2025c1e786d70072069404580f51486257201cc0bd05ae086407a84e3026e290c01c40018252000206cc1090001035e0e5800081ab070c00040d185660002064c29b0001028e0518000818f0d7400040c586a60002060c2110001017602e8000817f07bc00040bb81b6000205cc237000102de12980008167066c00040a99e9e0002001c0030001007e00f800080ab015400040a5824a0002050c0bb0001027e05980008137080c00040998306000202fc05f000102560e08000812706ac0004091842a0002046c11d0001022e0b3800080af015c000408995160002043c35b000102160f6800080fb31fc000407b868a000203ac587000101ce1d98000800b00141d2406d86860002035c3b5000101861dc800080a7162c00040438ac20002020c3ab000100c61d780008047176c00040198bae0002002c56d0003013400081d102be0bdc00c800512b9006601580190e5201aa002c1e70056001417f8946800b00141368040800b0bfc023895d000a15c401185b10d7a155436f801901620da40ef888d0c16014c120864d113a29cc3b140058ae2010c00c80b106d200140ef402d8162064c0cb8231042e022c112806104ad001601686df0032008c120888d006201ec00289530976147c01185bb0c1600b436f8001010e1fb437d82e5018a03440be8867074620ac6cc404380022542020c6f9000200640ea8177008500d603a8216800b132c234849507261fb2000c001000a002c68b802d00da057c17b8001000a010406c84c1030234c401a8771103621cc639817b02c2021403e82ff00e502160868d511f2e03f203ec001000a1ca4011802d098201b42dd815f05ee1c8c1cf804103020364698881b1dca0e0c3b88c7319ee05ec0b08eb703f621cc425810d01ea0c1433a828b05da39d2020c001000a0bfc016806d004616ec0af82f7021a130406a872307060e7c039804105820b8c3d787b70f6a29c43bb8a41144222346a88d2b18e634bc69982c8808300040028729003203d4378804080e72574000802d004601b4002815f05ee01cc0c8402d80fa07440008005003200b4058808502be0bdc17f830711ce077c06a80878dbe008c30586fb10da219c3dc80c6810b0004002802d038a34e2016c02300020014036808502be0bdc0168190810b00640008005062e020e06481f104f20bfc0bb8cce80fb00ac03e82fa810300c4428407d85fe00f4011806d039226ba03dc0e101ce2142038c2250501019e5fc80830949013e00081f48087055c021403b8116089418e401982e60064011806d0b760004002812705f50066000800505f60004002803b05fe252c4ae801900da05cc12381c480330004002830302e601b401182f7009e10f411a884d02e6008c2dd860f0031013e01d80011a0d013600082ff0009012e10d821f032900fe18388e68077000400281730046021c01f804b0076000403d8004809705cc3448022807f00ec0008005007e0c1c0a38902807f0004002803b00e20c0c0b986bd004616b42aa864d07aa183c17b8f4b0b8206ec413844308760a1c5158a71007e2e4c23a82fd00ce0f1c3228de88077013c01181730c1e013436f877910c221b4433886910d629c43d5879d10561f844108081033a068c04282930b76374c637889f1bbe3664303822b0472166403e857b086a154c3238651072607e40c581d903fe00ec025809107e6088c25882a10f3e31d40a4408582e60134000800500460c1c04240818dbe05cc011877910ce20ac7a5404d80020014040804d02e6008c036804f0c1e337441887b91cca0a72040c001000a0ae4000800505f6013c000800502e601b401186890b760a4c30780d90112207442687a70cea0a64696806f0ca2020445d89b118ea060466240818b76036405282ff0962251c0404089942e031a042c3a9010a0bda027c173009e008c0008005010f0bec042c2ff060e0724473404f809e071418b404f809e05cc0008005004601b4344807b92e20782038c1e1060e1ca4481404f800200141818001000a0ae403881730046) (ReplayFast.packedGroup 5 0xbfc004800d12b9002600284c505ee16cc21e864d021a1b7c004830711ce01644a887fb02162a7c301888d000a13143268f7300d2212c733400b85fe00044a5400785fe00140058001001e001c7c7400d8e520322004c0050dbe367c308801d10d1001e36284690996019a001c6131bcd0006181800500021ca403e817f0192006417f82f700060714003809d019e05cc4a88047052616d473287b70f6a254c520874d096e117c089847c8007001417b800300021ca403e817305fe193418388e70012014c4a94009800a000439481730b6a000c00f825d0e26034442584c100d1000e00280010e5201f40bf80030571001e0a380018002001c00c8139037a0c1c17f808d06060bdc4ae8951095a12dc4a940079a720bec00482ff000d0026002810d00060f0c0bf80d9008e0bfc06188471efa21b441a87b905c200f434f85b51c21000e18380568003000c17f895d000a0bfc183803d00020dc44734001803204e417f8307011a0c0c17b80010d561a9c058803b12a2378407a808101a600d2001c3030005001e7468950800734e4002800705ee000c0bf800905fe001436f803d0c9a184c37e886114e237a474689e280130064005803109a6015c12880448007001417b807d06fe0c1c1bd800300120dc412181d080130bdc74688f68007133c06c800300ae094409f80e701c203d400680ef0719001e17f895d05ee002417f80050036001c058800b060e009407a802d002a089403d8131028203140c480110025002617f800705ee00241a7801706f601f200bc0050dbe00f4644895112a621cc50e8e4e80130bdc0038047004a03d40fb8017000a001c0588019001205fc5fa828d180a1ad401d82328013001c05880190d8a02e40138009004612a4271828d05060954043807f00c5008e00c800b0045009e535812d02620a0c2544017800e02c400c84cf04f6005c07a8025964e254200bc0b1046204b4004831d015a08fc0b884e3002d008e05a866b01e601fc0398027010e0a241f940098162014401280790519001e00c800b0062134c003805700120112003c005003205fc42e80d904a204fc07380e1000e03041c6401584d200da009c1970326006c10b823100e1002606a802300da00e2003c6ad0d6a010c02d40058056001c02481a30126002c04c83070e520bfc18186db0176032402f82f709620014042809b050a0f0c0ba800d009e02dc0198013019a0b843db8a4109020e4c0488009035a0e3416c8015005e00a419684e9063a085c1bc83770155004e024809300be001c002808505fe0c1c04d8153001900160d1809300921ca436d84b106060bdc0648007060e)) (q (ReplayFast.packedGroup 2 0x164003888d128e254c01083c5097a20d43ca87dd109621cc08d84651d3a10e403240078dbe043471485171bee1c6a001c0090322002c00382f700060ab40264003800a10f42d980031a72001400f872904ba1c4c0548f830bfe054c61d88550f3a0c1c5638d428007001432686df000500260c8800b000e) (q (ReplayFast.packedGroup 1 0x34e40e28247007d001600180831a72000617b800100161eec15c4001800a000c057830705fe064400582f70002003c4d18005019a16cc326810d11ce) (ReplayFast.packedGroup 0 0x560c0c17f819100160bdc00280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h18 h27 h30 h58 h60 h63 h64 h92 h110 h122 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z994 u18 18) u28 28),Z4153,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,(R u101 Z1899 101),Z2754⟩,⟨⟨(R u71 Z321 71),Z3899,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,(R (R Z2143 u46 46) u58 58),Z2899⟩,⟨⟨Z538,Z3995,Z538,Z538⟩,(R u124 (R u92 Z1429 92) 124),(R u110 Z2368 110),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨(R u12 Z771 12),Z4069,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1656,Z2586,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1046 u5 5),(R u110 (R u101 Z1940 101) 110),Z2780⟩,⟨⟨(R u71 Z366 71),Z3920,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1202,Z2195,(R u57 Z2928 57)⟩,⟨⟨Z602,Z4013,Z602,Z602⟩,Z1496,Z2389,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u1 Z823 1),Z4089,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1732,Z2642,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3811,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1106,Z2030,Z2802⟩,⟨⟨Z436,Z3961,Z436,Z436⟩,(R u57 Z1242 57),(R u12 Z2236 12),(R u57 Z3013 57)⟩,⟨⟨Z680,Z4032,Z680,Z680⟩,Z1543,(R Z2460 u64 64),Z3321⟩,⟨⟨Z902,Z4109,Z902,Z902⟩,Z1763,Z2674,Z3614⟩⟩,⟨⟨⟨Z186,Z3873,Z186,Z186⟩,(R u7 Z1135 7),(R u57 Z2070 57),(R Z2858 u127 127)⟩,⟨⟨Z473,Z3978,Z473,Z473⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2299 u46 46),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z723 7),Z4051,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1582,(R u121 Z2519 121),Z3385⟩,⟨⟨(R Z943 u27 27),Z4129,(R Z943 u27 27),(R Z943 u27 27)⟩,Z1842,Z2692,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1001 92),Z4160,(R u92 Z1001 92),(R u92 Z1001 92)⟩,(R u37 Z1906 37),Z2762⟩,⟨⟨(R u71 Z332 71),Z3903,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,(R u110 Z2150 110),Z2909⟩,⟨⟨(R u12 Z547 12),Z4001,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u92 (R Z1441 u76 76) 92),(R u110 Z2372 110),(R u110 Z3192 110)⟩,⟨⟨(R u12 Z775 12),Z4073,(R u12 Z775 12),(R u12 Z775 12)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1058,(R u37 (R u7 Z1973 7) 37),Z2786⟩,⟨⟨(R u71 Z370 71),Z3924,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1212,Z2219,(R u121 Z2937 121)⟩,⟨⟨(R Z621 u5 5),Z4019,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1528,(R u63 Z2401 63),(R u124 Z3303 124)⟩,⟨⟨(R u65 Z840 65),Z4093,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1749,Z2646,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1115,Z2035,Z2807⟩,⟨⟨Z450,Z3965,Z450,Z450⟩,(R u121 Z1268 121),Z2251,(R u121 Z3039 121)⟩,⟨⟨(R u110 Z688 110),(R Z4037 u27 27),(R u110 Z688 110),(R u110 Z688 110)⟩,Z1549,Z2469,Z3328⟩,⟨⟨Z908,Z4115,Z908,Z908⟩,Z1788,(R u124 Z2678 124),Z3618⟩⟩,⟨⟨⟨Z247,Z3877,Z247,Z247⟩,(R u7 Z1146 7),(R u121 Z2093 121),Z2863⟩,⟨⟨Z485,Z3983,Z485,Z485⟩,(R u92 Z1325 92),(R u110 (R u101 Z2311 101) 110),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z745 71),Z4055,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1606,(R u121 Z2532 121),Z3424⟩,⟨⟨Z956,Z4135,Z956,Z956⟩,Z1854,(R u37 Z2703 37),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1013 92),(R u37 Z1912 37),Z2767⟩,⟨⟨(R u7 Z338 7),Z3907,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1194,Z2158,(R u57 Z2920 57)⟩,⟨⟨(R u12 Z559 12),Z4005,(R u12 Z559 12),(R u12 Z559 12)⟩,(R Z1471 u30 30),(R u110 Z2376 110),(R u110 Z3204 110)⟩,⟨⟨Z782,Z4079,Z782,Z782⟩,(R u101 (R u65 Z1704 65) 101),Z2615,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1074 u69 69),(R u101 (R u71 Z1999 71) 101),Z2792⟩,⟨⟨(R u1 Z398 1),Z3928,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1222,Z2223,(R u121 Z2941 121)⟩,⟨⟨Z635,Z4023,Z635,Z635⟩,Z1532,(R Z2432 u127 127),(R u124 Z3307 124)⟩,⟨⟨(R u65 Z849 65),Z4099,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1753,Z2651,Z3564⟩⟩,⟨⟨⟨Z157,Z3830,Z157,Z157⟩,Z1123,Z2055,(R u63 Z2815 63)⟩,⟨⟨(R u12 Z454 12),Z3969,(R u12 Z454 12),(R u12 Z454 12)⟩,(R u121 Z1276 121),(R u124 Z2261 124),(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z699,(R Z4041 u27 27),Z699,Z699⟩,(R u63 Z1557 63),Z2486,Z3339⟩,⟨⟨Z912,Z4119,Z912,Z912⟩,Z1814,(R u124 Z2684 124),Z3635⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3881,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1163 71),(R u121 Z2106 121),Z2875⟩,⟨⟨(R Z489 u76 76),Z3987,(R Z489 u76 76),(R Z489 u76 76)⟩,(R u92 Z1369 92),(R u110 Z2356 110),(R u121 Z3138 121)⟩,⟨⟨Z754,Z4059,Z754,Z754⟩,(R (R Z1630 u30 30) u64 64),Z2553,Z3433⟩,⟨⟨Z966,Z4141,Z966,Z966⟩,Z1869,(R u101 Z2734 101),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3758,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1025,(R u110 (R u101 Z1936 101) 110),Z2771⟩,⟨⟨(R u7 Z343 7),Z3914,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1198,Z2175,(R u57 Z2924 57)⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4009,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,Z1487,Z2383,(R u63 Z3231 63)⟩,⟨⟨Z799,Z4085,Z799,Z799⟩,Z1726,Z2620,Z3512⟩⟩,⟨⟨⟨Z87,Z3789,Z87,Z87⟩,(R (R Z1098 u18 18) u30 30),Z2023,Z2796⟩,⟨⟨(R u65 Z421 65),Z3932,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1228,Z2228,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z673 u30 30),Z4027,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1536,(R (R Z2456 u46 46) u64 64),(R Z3314 u127 127)⟩,⟨⟨Z891,Z4105,Z891,Z891⟩,Z1758,Z2659,Z3570⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3854,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1127,Z2059,Z2833⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,Z1282,Z2276,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u7 Z716 7),(R Z4045 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u63 Z1569 63),(R u57 Z2497 57),Z3373⟩,⟨⟨Z917,Z4123,Z917,Z917⟩,Z1831,(R u124 Z2688 124),Z3651⟩⟩,⟨⟨⟨Z293,Z3885,Z293,Z293⟩,(R u71 Z1171 71),(R (R Z2138 u46 46) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R u12 Z497 12),Z3991,(R u12 Z497 12),(R u12 Z497 12)⟩,(R u92 Z1375 92),(R u110 Z2362 110),Z3158⟩,⟨⟨(R u12 Z765 12),Z4065,(R u12 Z765 12),(R u12 Z765 12)⟩,(R u92 Z1638 92),(R (R Z2566 u18 18) u58 58),Z3439⟩,⟨⟨Z976,Z4147,Z976,Z976⟩,(R u101 Z1892 101),(R u101 Z2742 101),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z995 u28 28),Z4154,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u101 Z1901 101),Z2755⟩,⟨⟨(R u71 Z322 71),Z3900,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1182,(R u110 Z2144 110),Z2906⟩,⟨⟨(R Z540 u76 76),Z3997,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u124 (R u92 Z1433 92) 124),(R u110 Z2369 110),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z772,Z4070,Z772,Z772⟩,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1049 u5 5),Z1958,Z2781⟩,⟨⟨(R u71 Z367 71),Z3921,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1205,Z2198,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z603,Z4015,Z603,Z603⟩,Z1497,(R u63 Z2392 63),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u1 Z825 1),Z4090,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1734,Z2643,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3816,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1107,Z2031,Z2803⟩,⟨⟨Z440,Z3962,Z440,Z440⟩,(R u57 Z1244 57),(R u12 Z2238 12),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u110 Z682 110),(R Z4034 u27 27),(R u110 Z682 110),(R u110 Z682 110)⟩,Z1544,(R (R Z2461 u46 46) u64 64),Z3322⟩,⟨⟨Z903,Z4110,Z903,Z903⟩,Z1765,(R u124 Z2675 124),Z3615⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3874,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1137 7),(R u57 Z2074 57),Z2859⟩,⟨⟨Z476,Z3980,Z476,Z476⟩,(R (R (R Z1312 u18 18) u28 28) u58 58),(R u110 (R u101 Z2304 101) 110),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z725 7),Z4052,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1590,(R u121 Z2523 121),Z3386⟩,⟨⟨Z944,Z4132,Z944,Z944⟩,Z1843,(R u124 Z2693 124),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1007 92),Z4163,(R u92 Z1007 92),(R u92 Z1007 92)⟩,(R u37 Z1908 37),Z2764⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3904,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1189,Z2152,Z2910⟩,⟨⟨(R u12 Z548 12),Z4002,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1447,(R u110 Z2373 110),(R u110 Z3194 110)⟩,⟨⟨(R u12 Z776 12),Z4074,(R u12 Z776 12),(R u12 Z776 12)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3477⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1064,(R u37 (R u7 Z1974 7) 37),Z2788⟩,⟨⟨Z386,Z3925,Z386,Z386⟩,Z1217,Z2220,(R u121 Z2938 121)⟩,⟨⟨(R Z625 u5 5),Z4020,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1529,Z2404,Z3304⟩,⟨⟨(R u65 Z843 65),Z4094,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1750,Z2647,Z3534⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,Z1117,Z2048,(R u63 Z2808 63)⟩,⟨⟨(R u12 Z451 12),Z3966,(R u12 Z451 12),(R u12 Z451 12)⟩,(R u121 Z1270 121),(R u124 Z2252 124),(R u121 Z3040 121)⟩,⟨⟨(R u110 Z693 110),(R Z4038 u27 27),(R u110 Z693 110),(R u110 Z693 110)⟩,Z1550,(R u110 Z2472 110),Z3333⟩,⟨⟨Z909,Z4116,Z909,Z909⟩,Z1791,Z2679,Z3619⟩⟩,⟨⟨⟨Z261,Z3878,Z261,Z261⟩,(R u7 Z1148 7),(R u121 Z2096 121),Z2865⟩,⟨⟨Z486,Z3984,Z486,Z486⟩,(R u92 Z1326 92),(R u101 Z2313 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 Z746 71),Z4056,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1627 u28 28) u30 30),Z2537,Z3425⟩,⟨⟨Z958,Z4136,Z958,Z958⟩,Z1865,(R u37 Z2710 37),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1019,(R u101 Z1932 101),Z2768⟩,⟨⟨(R u7 Z339 7),Z3908,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1195,(R u110 Z2161 110),(R u57 Z2921 57)⟩,⟨⟨(R u12 Z564 12),Z4006,(R u12 Z564 12),(R u12 Z564 12)⟩,(R Z1472 u30 30),(R u110 Z2377 110),(R Z3206 u122 122)⟩,⟨⟨Z787,Z4080,Z787,Z787⟩,Z1712,Z2616,Z3508⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1075 u69 69),(R u101 (R u71 Z2000 71) 101),Z2793⟩,⟨⟨(R u1 Z405 1),Z3929,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1223,Z2224,(R u121 Z2942 121)⟩,⟨⟨Z644,Z4024,Z644,Z644⟩,Z1533,Z2435,(R u124 Z3308 124)⟩,⟨⟨(R u65 Z851 65),Z4100,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1754,Z2653,Z3566⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3831,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1124,Z2056,(R u63 Z2817 63)⟩,⟨⟨(R u12 Z455 12),Z3970,(R u12 Z455 12),(R u12 Z455 12)⟩,(R u121 Z1277 121),(R u124 Z2263 124),(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨(R u7 Z710 7),(R Z4042 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u63 Z1562 63),Z2488,Z3351⟩,⟨⟨Z913,Z4120,Z913,Z913⟩,Z1817,Z2685,Z3641⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3882,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1165 71),(R u121 Z2109 121),(R Z2880 u64 64)⟩,⟨⟨(R Z490 u76 76),Z3988,(R Z490 u76 76),(R Z490 u76 76)⟩,(R u92 Z1370 92),(R u110 Z2358 110),(R u121 Z3149 121)⟩,⟨⟨(R u12 Z759 12),Z4060,(R u12 Z759 12),(R u12 Z759 12)⟩,(R (R Z1631 u28 28) u64 64),(R Z2562 u58 58),Z3434⟩,⟨⟨Z967,Z4142,Z967,Z967⟩,Z1870,(R u101 Z2736 101),Z3690⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,Z1027,(R u101 Z1937 101),Z2772⟩,⟨⟨(R u7 Z344 7),Z3915,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,Z2191,(R u57 Z2925 57)⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4010,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,Z1489,(R u63 Z2385 63),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z800,Z4086,Z800,Z800⟩,Z1727,Z2623,Z3514⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3791,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1099 u18 18),Z2025,Z2797⟩,⟨⟨(R u65 Z424 65),Z3935,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1229,(R u12 Z2230 12),Z2999⟩,⟨⟨(R Z674 u46 46),Z4028,(R Z674 u46 46),(R Z674 u46 46)⟩,Z1540,(R Z2457 u46 46),Z3317⟩,⟨⟨Z895,Z4106,Z895,Z895⟩,Z1759,Z2660,Z3589⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,Z1128,Z2061,(R Z2853 u127 127)⟩,⟨⟨Z460,Z3974,Z460,Z460⟩,Z1288,(R u37 Z2287 37),(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R u7 Z719 7),(R Z4046 u27 27),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1574 u27 27),(R u57 Z2499 57),Z3380⟩,⟨⟨Z921,Z4124,Z921,Z921⟩,Z1836,Z2689,Z3652⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3886,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1172 71),(R (R Z2140 u46 46) u58 58),(R Z2884 u64 64)⟩,⟨⟨(R u12 Z500 12),Z3992,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1393,(R u110 Z2365 110),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z768,Z4066,Z768,Z768⟩,(R u92 Z1639 92),(R (R Z2567 u18 18) u58 58),Z3443⟩,⟨⟨(R (R Z991 u18 18) u28 28),Z4148,(R (R Z991 u18 18) u28 28),(R (R Z991 u18 18) u28 28)⟩,(R u101 Z1895 101),(R u101 Z2745 101),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z996 u18 18) u28 28),Z4156,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,(R u101 (R Z1904 u69 69) 101),Z2758⟩,⟨⟨(R u71 Z330 71),Z3901,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1184,Z2145,Z2907⟩,⟨⟨(R Z541 u76 76),Z3999,(R Z541 u76 76),(R Z541 u76 76)⟩,(R u124 (R u92 Z1435 92) 124),(R u110 Z2370 110),Z3186⟩,⟨⟨Z773,Z4071,Z773,Z773⟩,(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1051,(R u37 (R u7 Z1962 7) 37),Z2783⟩,⟨⟨(R u71 Z368 71),Z3922,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,Z2217,(R u121 Z2935 121)⟩,⟨⟨Z605,(R Z4017 u27 27),Z605,Z605⟩,Z1498,(R u63 Z2394 63),(R u124 Z3301 124)⟩,⟨⟨(R u1 Z830 1),Z4091,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1735,Z2644,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3817,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1109,Z2033,Z2804⟩,⟨⟨(R u12 Z443 12),(R Z3963 u27 27),(R u12 Z443 12),(R u12 Z443 12)⟩,(R u57 Z1245 57),(R u12 Z2241 12),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u110 Z685 110),(R Z4035 u27 27),(R u110 Z685 110),(R u110 Z685 110)⟩,Z1545,(R u110 Z2463 110),Z3325⟩,⟨⟨Z906,Z4112,Z906,Z906⟩,Z1773,Z2676,Z3616⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3875,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u7 Z1139 7),(R u57 Z2076 57),Z2860⟩,⟨⟨Z483,Z3981,Z483,Z483⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),(R u110 (R u101 Z2307 101) 110),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z739 71),Z4053,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1591,(R u121 Z2525 121),Z3390⟩,⟨⟨Z947,Z4133,Z947,Z947⟩,Z1844,Z2696,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1010 92),(R u37 Z1909 37),Z2765⟩,⟨⟨Z334,(R Z3905 u27 27),Z334,Z334⟩,Z1191,(R u110 Z2154 110),Z2911⟩,⟨⟨(R u12 Z551 12),Z4003,(R u12 Z551 12),(R u12 Z551 12)⟩,(R Z1469 u30 30),(R u110 Z2374 110),(R u110 Z3198 110)⟩,⟨⟨(R u12 Z777 12),Z4075,(R u12 Z777 12),(R u12 Z777 12)⟩,(R u101 (R u65 Z1698 65) 101),Z2594,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1067,(R u101 (R u71 Z1988 71) 101),Z2790⟩,⟨⟨(R u1 Z389 1),Z3926,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1220,Z2221,(R u121 Z2939 121)⟩,⟨⟨Z628,Z4021,Z628,Z628⟩,Z1530,Z2409,Z3305⟩,⟨⟨(R u65 Z845 65),Z4095,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1751,Z2648,Z3545⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3828,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1120,Z2051,(R u63 Z2811 63)⟩,⟨⟨(R u12 Z452 12),Z3967,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u121 Z1271 121),(R u124 Z2255 124),(R u121 Z3041 121)⟩,⟨⟨(R u110 Z694 110),(R Z4039 u27 27),(R u110 Z694 110),(R u110 Z694 110)⟩,Z1552,(R u110 Z2475 110),Z3335⟩,⟨⟨Z910,Z4117,Z910,Z910⟩,Z1799,(R u124 Z2681 124),Z3620⟩⟩,⟨⟨⟨Z264,Z3879,Z264,Z264⟩,(R u7 Z1149 7),(R u121 Z2100 121),Z2866⟩,⟨⟨(R Z487 u76 76),Z3985,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u92 Z1328 92),(R u101 Z2316 101),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z749 71),Z4057,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2541,Z3427⟩,⟨⟨Z961,Z4138,Z961,Z961⟩,Z1866,Z2722,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u110 (R u101 Z1933 101) 110),Z2769⟩,⟨⟨(R u7 Z340 7),Z3909,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,(R Z2167 u122 122),(R u57 Z2922 57)⟩,⟨⟨(R (R u12 Z567 12) u28 28),Z4007,(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,Z1478,(R u110 Z2379 110),(R u63 Z3229 63)⟩,⟨⟨Z788,Z4082,Z788,Z788⟩,Z1723,Z2618,Z3509⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3786,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,Z2011,Z2794⟩,⟨⟨(R u65 Z415 65),Z3930,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1224,Z2225,(R u121 Z2943 121)⟩,⟨⟨(R Z647 u69 69),Z4025,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1534,Z2440,(R u124 Z3309 124)⟩,⟨⟨(R u65 Z856 65),Z4103,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1755,Z2654,Z3568⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3832,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1125,Z2057,(R u63 Z2821 63)⟩,⟨⟨(R u12 Z456 12),Z3971,(R u12 Z456 12),(R u12 Z456 12)⟩,(R u121 Z1279 121),(R u124 Z2266 124),(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u7 Z713 7),(R Z4043 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u63 Z1563 63),(R u57 Z2490 57),Z3359⟩,⟨⟨Z914,Z4121,Z914,Z914⟩,Z1818,Z2686,Z3644⟩⟩,⟨⟨⟨Z287,Z3883,Z287,Z287⟩,(R u71 Z1167 71),Z2112,(R Z2881 u64 64)⟩,⟨⟨(R Z492 u76 76),Z3989,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u92 Z1372 92),(R u110 Z2359 110),(R u121 Z3150 121)⟩,⟨⟨Z761,Z4061,Z761,Z761⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2563 u18 18) u58 58),Z3436⟩,⟨⟨Z968,Z4143,Z968,Z968⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2738 101),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1028,(R u101 Z1938 101),Z2773⟩,⟨⟨(R u71 Z363 71),Z3916,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1200,Z2193,(R u57 Z2926 57)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4011,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1494,Z2386,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R Z805 u76 76),Z4087,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1728,Z2636,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1102 u18 18) u30 30),Z2028,Z2798⟩,⟨⟨(R u65 Z427 65),Z3936,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1233,(R u12 Z2232 12),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4029,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1541,(R (R Z2458 u46 46) u64 64),Z3318⟩,⟨⟨Z897,Z4107,Z897,Z897⟩,Z1760,Z2663,Z3610⟩⟩,⟨⟨⟨Z180,Z3866,Z180,Z180⟩,Z1129,Z2064,(R Z2856 u127 127)⟩,⟨⟨Z465,Z3975,Z465,Z465⟩,(R (R (R Z1309 u18 18) u28 28) u30 30),(R u37 Z2291 37),Z3105⟩,⟨⟨(R u7 Z720 7),(R Z4048 u27 27),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1580,(R u57 Z2503 57),Z3382⟩,⟨⟨Z924,Z4125,Z924,Z924⟩,Z1839,(R u124 Z2690 124),Z3653⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3897,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1174 71),(R Z2141 u58 58),(R Z2885 u64 64)⟩,⟨⟨(R Z519 u27 27),Z3993,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u124 (R u92 Z1424 92) 124),(R u110 Z2366 110),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u12 Z769 12),Z4067,(R u12 Z769 12),(R u12 Z769 12)⟩,(R u92 Z1643 92),Z2577,Z3445⟩,⟨⟨(R (R Z992 u18 18) u28 28),Z4149,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,(R u101 Z1896 101),Z2748,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z998 92),Z4158,(R u92 Z998 92),(R u92 Z998 92)⟩,Z1905,Z2760⟩,⟨⟨(R u71 Z331 71),Z3902,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1186,(R u110 Z2148 110),Z2908⟩,⟨⟨(R Z543 u76 76),(R Z4000 u27 27),(R Z543 u76 76),(R Z543 u76 76)⟩,(R u124 (R u92 Z1438 92) 124),(R u110 Z2371 110),(R u110 Z3187 110)⟩,⟨⟨Z774,Z4072,Z774,Z774⟩,(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1054,(R u37 (R u7 Z1971 7) 37),Z2784⟩,⟨⟨(R u71 Z369 71),Z3923,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1210,Z2218,(R u121 Z2936 121)⟩,⟨⟨Z609,Z4018,Z609,Z609⟩,Z1499,Z2395,(R u124 Z3302 124)⟩,⟨⟨(R Z833 u18 18),Z4092,(R Z833 u18 18),(R Z833 u18 18)⟩,Z1737,Z2645,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1112,Z2034,Z2806⟩,⟨⟨(R u12 Z444 12),Z3964,(R u12 Z444 12),(R u12 Z444 12)⟩,(R u57 Z1253 57),Z2250,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u110 Z687 110),(R Z4036 u27 27),(R u110 Z687 110),(R u110 Z687 110)⟩,Z1546,(R u110 Z2464 110),Z3327⟩,⟨⟨Z907,Z4114,Z907,Z907⟩,Z1787,Z2677,Z3617⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3876,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u7 Z1145 7),(R u57 Z2080 57),Z2862⟩,⟨⟨Z484,(R Z3982 u27 27),Z484,Z484⟩,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R u110 (R u101 Z2310 101) 110),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u71 Z742 71),Z4054,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1604 u127 127),(R u121 Z2529 121),Z3415⟩,⟨⟨Z952,Z4134,Z952,Z952⟩,Z1850,Z2700,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1011 92),(R u37 Z1911 37),Z2766⟩,⟨⟨(R u7 Z337 7),(R Z3906 u27 27),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1193,(R u110 Z2156 110),(R u57 Z2919 57)⟩,⟨⟨(R u12 Z557 12),Z4004,(R u12 Z557 12),(R u12 Z557 12)⟩,(R Z1470 u30 30),(R u110 Z2375 110),(R u110 Z3200 110)⟩,⟨⟨Z778,Z4077,Z778,Z778⟩,(R u101 (R u65 Z1703 65) 101),Z2613,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),Z2791⟩,⟨⟨(R u1 Z395 1),Z3927,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1221,Z2222,(R u121 Z2940 121)⟩,⟨⟨Z631,Z4022,Z631,Z631⟩,Z1531,Z2415,Z3306⟩,⟨⟨(R u65 Z847 65),Z4096,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1752,Z2650,Z3563⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3829,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1121,Z2054,Z2813⟩,⟨⟨(R u12 Z453 12),Z3968,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u121 Z1274 121),(R u124 Z2257 124),(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R u110 Z697 110),(R Z4040 u27 27),(R u110 Z697 110),(R u110 Z697 110)⟩,Z1553,Z2479,Z3337⟩,⟨⟨Z911,Z4118,Z911,Z911⟩,Z1813,(R u124 Z2682 124),Z3632⟩⟩,⟨⟨⟨Z267,Z3880,Z267,Z267⟩,(R u71 Z1161 71),(R u121 Z2102 121),Z2869⟩,⟨⟨(R Z488 u76 76),Z3986,(R Z488 u76 76),(R Z488 u76 76)⟩,(R Z1339 u122 122),(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z751 71),Z4058,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2547,Z3432⟩,⟨⟨Z964,Z4140,Z964,Z964⟩,Z1868,(R u101 Z2729 101),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1024,(R u101 Z1934 101),Z2770⟩,⟨⟨(R u7 Z341 7),Z3910,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1197,Z2170,(R u57 Z2923 57)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4008,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1482,Z2382,(R u63 Z3230 63)⟩,⟨⟨Z798,Z4084,Z798,Z798⟩,Z1724,Z2619,Z3510⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1097 u18 18) u30 30),Z2022,Z2795⟩,⟨⟨(R u65 Z418 65),Z3931,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1226,(R u12 Z2227 12),(R u121 Z2944 121)⟩,⟨⟨Z652,Z4026,Z652,Z652⟩,Z1535,Z2444,Z3310⟩,⟨⟨Z859,Z4104,Z859,Z859⟩,Z1757,Z2657,Z3569⟩⟩,⟨⟨⟨Z160,Z3833,Z160,Z160⟩,Z1126,Z2058,(R u63 Z2824 63)⟩,⟨⟨Z457,Z3972,Z457,Z457⟩,(R u121 Z1280 121),(R Z2271 u76 76),(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R u7 Z714 7),(R Z4044 u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u63 Z1568 63),(R u57 Z2493 57),Z3372⟩,⟨⟨Z916,Z4122,Z916,Z916⟩,Z1825,(R u124 Z2687 124),Z3645⟩⟩,⟨⟨⟨Z290,Z3884,Z290,Z290⟩,(R u71 Z1169 71),Z2117,Z2882⟩,⟨⟨Z493,Z3990,Z493,Z493⟩,(R u92 Z1373 92),(R u110 Z2361 110),(R Z3155 u127 127)⟩,⟨⟨(R u12 Z764 12),Z4063,(R u12 Z764 12),(R u12 Z764 12)⟩,(R u92 Z1637 92),(R (R Z2565 u18 18) u58 58),Z3437⟩,⟨⟨Z970,Z4145,Z970,Z970⟩,(R u101 Z1889 101),(R u101 Z2740 101),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1030,(R u110 (R u101 Z1939 101) 110),Z2777⟩,⟨⟨(R u71 Z365 71),Z3918,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1201,Z2194,(R u57 Z2927 57)⟩,⟨⟨Z599,Z4012,Z599,Z599⟩,Z1495,(R u63 Z2388 63),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z811,Z4088,Z811,Z811⟩,Z1729,Z2641,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1103,Z2029,Z2799⟩,⟨⟨(R u65 Z431 65),Z3960,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1235,Z2234,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4030,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1542,(R (R Z2459 u46 46) u64 64),Z3319⟩,⟨⟨Z899,Z4108,Z899,Z899⟩,Z1761,Z2666,Z3613⟩⟩,⟨⟨⟨Z183,Z3868,Z183,Z183⟩,(R u7 Z1132 7),(R u57 Z2067 57),(R Z2857 u127 127)⟩,⟨⟨Z472,Z3976,Z472,Z472⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R u37 Z2294 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u7 Z722 7),Z4050,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1581,(R u121 Z2516 121),Z3384⟩,⟨⟨(R Z938 u27 27),Z4128,(R Z938 u27 27),(R Z938 u27 27)⟩,Z1840,(R u124 Z2691 124),Z3654⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3898,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),(R (R Z2142 u46 46) u58 58),Z2887⟩,⟨⟨Z535,Z3994,Z535,Z535⟩,(R u124 (R u92 Z1427 92) 124),(R u110 Z2367 110),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R u12 Z770 12),Z4068,(R u12 Z770 12),(R u12 Z770 12)⟩,(R u92 Z1645 92),Z2580,Z3446⟩,⟨⟨(R Z993 u18 18),Z4151,(R Z993 u18 18),(R Z993 u18 18)⟩,(R u101 Z1898 101),Z2753,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
