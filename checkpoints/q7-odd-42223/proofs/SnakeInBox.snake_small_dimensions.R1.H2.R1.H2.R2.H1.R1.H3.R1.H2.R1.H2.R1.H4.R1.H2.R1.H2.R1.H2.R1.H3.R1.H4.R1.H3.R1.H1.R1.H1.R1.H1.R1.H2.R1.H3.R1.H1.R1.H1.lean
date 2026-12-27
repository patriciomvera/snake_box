import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424613) (lf 57349) (lf 57349)) (lf 29140078338053) (lf 9371806279240076607646) (lf 15638257893)) (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (lf 129204361715875) (lf 7315497029) (lf 141303419363565)) (node (node (lf 118207768879251) (lf 12080144436) (lf 118207768879251) (lf 118207768879251)) (lf 12953460881) (lf 794697) (lf 141304224653533)) (node (node (lf 2214846487) (lf 1966147) (lf 2214846487) (lf 2214846487)) (lf 7010609527555859234970) (lf 6510321697) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (lf 15369412773) (lf 1153027620231151776) (lf 15772442795)) (node (node (lf 14027071633) (lf 100065759117336) (lf 14027071633) (lf 14027071633)) (lf 130304812884139) (lf 778319) (lf 1007715)) (node (node (lf 88520954929301) (lf 12214403126) (lf 88520954929301) (lf 88520954929301)) (lf 12148170915) (lf 14698569883) (lf 141304358756543)) (node (node (lf 14966841503) (lf 14362992726) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 6913040483) (lf 3375413))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (lf 15503581351) (lf 55530236715013) (lf 139104396091621)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 6107619411) (lf 17114783959)) (node (node (lf 10404369013426501148690) (lf 117660227125306) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103366241173668) (lf 15101305037) (lf 141304224555201)) (node (node (lf 106113677910169) (lf 16107880534) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244535) (lf 13134568226422340206660) (lf 3375425))) (node (node (node (lf 112711552835717) (lf 12214255623) (lf 112711552835717) (lf 112711552835717)) (lf 96768164659336) (lf 647245) (lf 69826438291503)) (node (node (lf 99516071190661) (lf 100067101294636) (lf 99516071190661) (lf 99516071190661)) (lf 1450033) (lf 14765555860) (lf 17114816747)) (node (node (lf 51129505521685) (lf 16107700288) (lf 51129505521685) (lf 51129505521685)) (lf 855784546461073558) (lf 105785658223678075989245982) (lf 3416479)) (node (node (lf 1335331) (lf 17047617662) (lf 1335331) (lf 1335331)) (lf 140200686117051) (lf 13208364209916567371814) (lf 3162451)))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (lf 10773132750418740527108) (lf 175926223028272) (lf 1925227)) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 14832771277) (lf 132507191877809)) (node (node (lf 100615985488019) (lf 13893009460) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827497320592) (lf 6376104027) (lf 1153060609606910172)) (node (node (lf 6375596059) (lf 17046683715) (lf 6375596059) (lf 6375596059)) (lf 9224218816401005428890) (lf 123710025212065) (lf 3178785))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 1597507) (lf 68726792478821)) (node (node (lf 1543675923) (lf 13087473688) (lf 1543675923) (lf 1543675923)) (lf 130304812884109) (lf 1827023) (lf 2056439)) (node (node (lf 720660063086346376) (lf 123157516910646) (lf 720660063086346376) (lf 720660063086346376)) (lf 12282388627) (lf 68725718605853) (lf 9445881521099733975230)) (node (node (lf 35736342749209) (lf 15302516836) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 15504023779) (lf 3506485))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127005875298467) (lf 13758931077) (lf 139104396091565)) (node (node (lf 29138736029701) (lf 10469531676) (lf 29138736029701) (lf 29138736029701)) (lf 7449600047) (lf 1794259) (lf 16577650871)) (node (node (lf 120409073885339) (lf 16107651130) (lf 120409073885339) (lf 120409073885339)) (lf 103366241058964) (lf 123709890863261) (lf 1157564759124213952)) (node (node (lf 106113677893785) (lf 126458870415456) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211759) (lf 13134568226422339960868) (lf 3547567))) (node (node (node (lf 918828892453707908) (lf 12885426183) (lf 918828892453707908) (lf 918828892453707908)) (lf 127555161342088) (lf 12175328519692063703106) (lf 140203907735787)) (node (node (lf 10537312389) (lf 11543314476) (lf 10537312389) (lf 10537312389)) (lf 11879702701) (lf 122609976631495) (lf 16846119099)) (node (node (lf 86322065875085) (lf 1597512) (lf 86322065875085) (lf 86322065875085)) (lf 1107989974220062870) (lf 140202833862871) (lf 3383707)) (node (lf 2886000675) (lf 140200686117039) (lf 9076870068535266394310) (lf 3244381)))) (node (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (lf 15369281699) (lf 106115691421873) (lf 7449960491)) (node (node (lf 5436219409) (lf 1966215) (lf 5436219409) (lf 5436219409)) (lf 26941055131685) (lf 15906480325) (lf 141303419314385)) (node (node (lf 7895918115861830975622) (lf 126455917625396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187619) (lf 6376087579) (lf 1153060608667254972)) (node (node (lf 10805829783) (lf 14362001480) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 141302345474209) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 811075) (lf 68726792233005)) (node (node (lf 1812127763) (lf 117657945423896) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486540) (lf 132506252353741) (lf 2056419)) (node (node (lf 87971199107208) (lf 138550679928886) (lf 87971199107208) (lf 87971199107208)) (lf 1482805) (lf 12839366271999406604316) (lf 141304359002353)) (node (node (lf 53330676293661) (lf 1966287) (lf 53330676293661) (lf 53330676293661)) (lf 139100905971869) (lf 15504007331) (lf 3424567))) (node (node (node (lf 10268844169) (lf 3539327) (lf 10268844169) (lf 10268844169)) (lf 11208532105) (lf 56630687899719) (lf 130307497500845)) (node (node (lf 99516071190675) (lf 117658213859356) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 14832787653) (lf 8389615723)) (node (node (lf 120409073868947) (lf 13087801408) (lf 120409073868947) (lf 120409073868947)) (lf 1396146124410372118) (lf 16980353181) (lf 3195139)) (node (node (lf 123708011454621) (lf 126459138850916) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956063) (lf 1062977070778040484) (lf 3227975))) (node (node (node (lf 647215) (lf 1105987) (lf 647215) (lf 647215)) (lf 32438613270563) (lf 1925325) (lf 140203907735727)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (lf 16174686383) (lf 1108007568553951382) (lf 1711436586065690716)) (node (node (lf 6936696433977169445004) (lf 14362001475) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11585104751532957909018) (lf 140202699612319) (lf 3244303)) (node (lf 12013854883) (lf 140200551866551) (lf 9076870068535266164902) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 12148121765) (lf 141300197744801) (lf 15906726059)) (node (node (lf 10805715081) (lf 17046757502) (lf 10805715081) (lf 10805715081)) (lf 97318390292645) (lf 15906480269) (lf 8892402629997261095088)) (node (node (lf 1677910037) (lf 102266795671606) (lf 1677910037) (lf 1677910037)) (lf 3691405331) (lf 14832853147) (lf 1720444884831944766)) (node (node (lf 12819095707) (lf 1966152) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 9445746397716005126304) (lf 3309867))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 11745419427) (lf 1859779) (lf 132507057873069)) (node (node (lf 10403111059) (lf 16107372568) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 1080987069898670284) (lf 1859763)) (node (node (lf 32437539397651) (lf 13087752250) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 123709890977949) (lf 141304358904001)) (node (node (lf 87046200935750735069642768) (lf 17047347326) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9298023808194401632412) (lf 59930162520101) (lf 3391803))) (node (node (node (lf 95117487743109) (lf 10470088732) (lf 95117487743109) (lf 95117487743109)) (lf 15637733513) (lf 1035941177349128326) (lf 9298240007368015970476)) (node (node (lf 12147925139) (lf 16107405340) (lf 12147925139) (lf 12147925139)) (lf 12819226791) (lf 14765670596) (lf 17114833147)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 69825498701911) (lf 3285391)) (node (node (lf 123708011454609) (lf 16108011622) (lf 123708011454609) (lf 123708011454609)) (lf 69823216672815) (lf 1892455) (lf 3244363))) (node (node (node (lf 1433745) (lf 1695751) (lf 1433745) (lf 1433745)) (lf 102816082665643) (lf 1925315) (lf 8855513644349823500462)) (node (node (lf 47832447049751) (lf 139649520484396) (lf 47832447049751) (lf 47832447049751)) (lf 16174686381) (lf 794711) (lf 208915598770268)) (node (node (lf 8117414155484147122316) (lf 15301640259) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399648939) (lf 9371950412022486253726) (lf 3227925)) (node (lf 1351717) (lf 140200551833759) (lf 57731273498697) (lf 3490145))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 1581121) (lf 16175145191)) (node (node (lf 1695903) (lf 15033171975) (lf 1695903) (lf 1695903)) (lf 129205167055019) (lf 7315628109) (lf 132507192107217)) (node (node (lf 100615985504407) (lf 13087703092) (lf 100615985504407) (lf 100615985504407)) (lf 16174817457) (lf 794649) (lf 141304224653501)) (node (node (lf 4228128799) (lf 1966275) (lf 4228128799) (lf 4228128799)) (lf 9224227824150620029098) (lf 12986944728738600452128) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (lf 15369281669) (lf 9445602264933595480224) (lf 16846250155)) (node (node (lf 14027202705) (lf 102264782405656) (lf 14027202705) (lf 14027202705)) (lf 103915460010125) (lf 909391) (lf 1007667)) (node (node (lf 84122774184073) (lf 12214460470) (lf 84122774184073) (lf 84122774184073)) (lf 12148170899) (lf 9224371956933029675162) (lf 140203773386943)) (node (node (lf 8191210140627843104918) (lf 15033172047) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 6778806307) (lf 3391797))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (lf 15503646887) (lf 55530505150469) (lf 132507057823949)) (node (node (lf 29138736029715) (lf 100066027552796) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 5839151123) (lf 17114783927)) (node (node (lf 87421711769747) (lf 123157785346106) (lf 87421711769747) (lf 87421711769747)) (lf 103366241173652) (lf 16980386013) (lf 141303419248833)) (node (node (lf 123705863954585) (lf 138552827412566) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244527) (lf 13134568226422340206628) (lf 3408193))) (node (node (node (lf 112711552966797) (lf 12214919222) (lf 112711552966797) (lf 112711552966797)) (lf 127555161342116) (lf 745551) (lf 13503516619794991923246)) (node (node (lf 10268876933) (lf 102266124582956) (lf 10268876933) (lf 10268876933)) (lf 35737416622125) (lf 1761367) (lf 17114816731)) (node (node (lf 10478164982626875817996) (lf 138551351017536) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1107989974220161190) (lf 123710025195735) (lf 3449251)) (node (node (lf 2617548835) (lf 139654889193596) (lf 2617548835) (lf 2617548835)) (lf 106115691372719) (lf 13208337187768711561254) (lf 3195219)))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 1597573) (lf 1597573)) (lf 10773348923200854310916) (lf 175926223028256) (lf 7449976939)) (node (node (lf 3288473613) (lf 15435874311) (lf 3288473613) (lf 3288473613)) (lf 1053944579064430763) (lf 15906513101) (lf 132507057856721)) (node (node (lf 118209782145171) (lf 117659824472116) (lf 118209782145171) (lf 118209782145171)) (lf 1466419) (lf 6241869907) (lf 1153060609606910140)) (node (node (lf 6375596055) (lf 17047249022) (lf 6375596055) (lf 6375596055)) (lf 9224227823600260169882) (lf 141302345490641) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 565315) (lf 68726792478765)) (node (node (lf 1812111379) (lf 10201137176) (lf 1812111379) (lf 1812111379)) (lf 6936768500368374268044) (lf 1958095) (lf 2023651)) (node (node (lf 720660063086346376) (lf 125356540198966) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824099) (lf 68725987057741) (lf 9445881521099197104318)) (node (node (lf 53330676293663) (lf 15435874383) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472861) (lf 15772459235) (lf 3522869))) (node (node (node (lf 84122371432581) (lf 3383707) (lf 84122371432581) (lf 84122371432581)) (lf 127005875364007) (lf 15369543813) (lf 132507057627309)) (node (node (lf 29139004465157) (lf 13087506460) (lf 29139004465157) (lf 29139004465157)) (lf 11879702699) (lf 1728659) (lf 3080296)) (node (node (lf 102815008776339) (lf 138550948364346) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 139103322218653) (lf 1157564758318907584)) (node (node (lf 123705863938201) (lf 16107962464) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211743) (lf 130307497681093) (lf 3178821))) (node (node (node (lf 139271) (lf 12886007872) (lf 139271) (lf 139271)) (lf 127555161325704) (lf 1695949) (lf 132507192090799)) (node (node (lf 12147990677) (lf 13892943916) (lf 12147990677) (lf 12147990677)) (lf 106114751783085) (lf 122609976533143) (lf 9372081034554964132026)) (node (node (lf 103914654638229) (lf 1695811) (lf 103914654638229) (lf 103914654638229)) (lf 9076653868811560468630) (lf 123710025162911) (lf 3211529)) (node (lf 11208532131) (lf 140200686117023) (lf 9076870068535266394278) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (lf 99517413499043) (lf 106115691421857) (lf 16040960235)) (node (node (lf 9731940489) (lf 16912449543) (lf 9731940489) (lf 9731940489)) (lf 59926672416811) (lf 13758931085) (lf 141303419314353)) (node (node (lf 7896026205551489900678) (lf 16107601972) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3557187603) (lf 14967087323) (lf 2089087)) (node (node (lf 12819112095) (lf 15033172040) (lf 12819112095) (lf 12819112095)) (lf 139101174472891) (lf 1153045214564942032) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 1614019) (lf 13429720636300764741676)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (lf 8707709974640019669132) (lf 123709085556881) (lf 2056403)) (node (node (lf 87971199090824) (lf 139650191573046) (lf 87971199090824) (lf 87971199090824)) (lf 29140480991253) (lf 12839492372788972978204) (lf 141304359002337)) (node (node (lf 35736342700049) (lf 16912449615) (lf 35736342700049) (lf 35736342700049)) (lf 139100905906333) (lf 15772442787) (lf 3473719))) (node (node (node (lf 684626317392527492) (lf 10200743943) (lf 684626317392527492) (lf 684626317392527492)) (lf 15637733541) (lf 98530627489893313900199942) (lf 139104127393965)) (node (node (lf 10268876947) (lf 123155772080156) (lf 10268876947) (lf 10268876947)) (lf 11745452199) (lf 14832787605) (lf 8389615707)) (node (node (lf 981871590655615122) (lf 12885491776) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149973036613654) (lf 139103053652125) (lf 3227907)) (node (node (lf 106113677861009) (lf 16107995236) (lf 106113677861009) (lf 106113677861009)) (lf 69823216705591) (lf 1044961022799544484) (lf 3490121))) (node (node (node (lf 9961593105864873607174) (lf 1597575) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831877675) (lf 1794255) (lf 140203773485287)) (node (node (lf 30238247673875) (lf 126455380754476) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607919) (lf 1108003719927611542) (lf 208915598884972)) (node (node (lf 8117288054694580748428) (lf 14362894422) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11585104749883086422042) (lf 140202699579551) (lf 3293455)) (node (lf 12013887651) (lf 140200551866543) (lf 9076870067985174806694) (lf 3293535)))) (node (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (lf 11611185285) (lf 106115557105825) (lf 16040943843)) (node (node (lf 11879456905) (lf 85772107743256) (lf 11879456905) (lf 11879456905)) (lf 103915728511147) (lf 8707854109071898083468) (lf 9445818464107209818288)) (node (node (lf 2214797335) (lf 105565330604086) (lf 2214797335) (lf 2214797335)) (lf 3959840803) (lf 14967070931) (lf 1720444884026638398)) (node (node (lf 14966579355) (lf 16912449608) (lf 14966579355) (lf 14966579355)) (lf 103916399599773) (lf 1153045214564843680) (lf 3178801))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (lf 12282290339) (lf 1613893) (lf 139104127639781)) (node (node (lf 12013723795) (lf 138548666662936) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 1008921229322190992) (lf 1728691)) (node (node (lf 50031738724379) (lf 12482838586) (lf 50031738724379) (lf 50031738724379)) (lf 169328347742228) (lf 16980353243) (lf 141304358772929)) (node (node (lf 88521357631641) (lf 123159664394326) (lf 88521357631641) (lf 88521357631641)) (lf 9298010295745849426076) (lf 55531981545509) (lf 3440955))) (node (node (node (lf 95118293082253) (lf 11543830572) (lf 95118293082253) (lf 95118293082253)) (lf 15637815461) (lf 4899528773) (lf 9298226494919463764140)) (node (node (lf 86321931657349) (lf 138548935098396) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 14765670548) (lf 16980599019)) (node (node (lf 18143888236565) (lf 123158187999296) (lf 18143888236565) (lf 18143888236565)) (lf 105015642742935) (lf 69825364451415) (lf 3293443)) (node (node (lf 7084274890716363292816) (lf 138553901154406) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405495) (lf 61029942616103) (lf 3260747))) (node (node (node (lf 1695889) (lf 1105999) (lf 1695889) (lf 1695889)) (lf 102815948431523) (lf 1925339) (lf 9372026984762365821102)) (node (node (lf 84023517438318590189256710) (lf 100067638165556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766673) (lf 712777) (lf 141304224768221)) (node (node (lf 8117414157133615890572) (lf 15302418532) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 138001394393259) (lf 1843297) (lf 3211543)) (node (lf 29140078338083) (lf 7084410014100092207262) (lf 7047274569) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 55528357404677) (lf 35738356162593) (lf 16175145189)) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 100344827939109294114897932) (lf 132507192107185)) (node (node (lf 118208171548823) (lf 12080185396) (lf 118208171548823) (lf 118208171548823)) (lf 16174686353) (lf 598041) (lf 141304224522429)) (node (node (lf 6375612447) (lf 16912449603) (lf 6375612447) (lf 6375612447)) (lf 9224227824150620029082) (lf 123710025212113) (lf 3326235))) (node (node (node (lf 13221568645) (lf 3424627) (lf 13221568645) (lf 13221568645)) (lf 99517413499013) (lf 1153027620231053472) (lf 9224444023324234498218)) (node (node (lf 7674638256168252833928) (lf 105563317338136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130304812884133) (lf 1712335) (lf 811059)) (node (node (lf 88520954929289) (lf 13893025846) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 1810525) (lf 9445881521099734106334)) (node (node (lf 1318945) (lf 15034081376) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 7181492323) (lf 3424565))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (lf 100617059360931) (lf 11953832472922519257092) (lf 132507057823917)) (node (node (lf 29139004465171) (lf 102265050841116) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 12470404365078690807826) (lf 16577781975)) (node (node (lf 102815008792731) (lf 125356808634426) (lf 102815008792731) (lf 102815008792731)) (lf 99517749035156) (lf 15101304989) (lf 1157564759124345056)) (node (node (lf 123708011454623) (lf 139652339056726) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244511) (lf 13134550210374361710628) (lf 3440961))) (node (node (node (lf 918820095555379332) (lf 12482723847) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044931881714614408) (lf 876623) (lf 13503584176538449985582)) (node (node (lf 12147957909) (lf 105564659515436) (lf 12147957909) (lf 12147957909)) (lf 35737416605713) (lf 6376054807) (lf 17114816699)) (node (node (lf 10478164982626875768844) (lf 139650862661696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1107989974220161174) (lf 140202833862875) (lf 3482023)) (node (lf 2885984291) (lf 106115691372703) (lf 128108608413863) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 11611185315) (lf 1441187619047604256) (lf 7315742819)) (node (node (lf 3288473609) (lf 15436144742) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 14027432077) (lf 141303419347153)) (node (node (lf 118209782210711) (lf 123157382692916) (lf 118209782210711) (lf 118209782210711)) (lf 3691421747) (lf 8255152219) (lf 1153060609606779068)) (node (node (lf 6375858207) (lf 647240) (lf 6375858207) (lf 6375858207)) (lf 106115557187765) (lf 141302345474257) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 581699) (lf 68726792429645)) (node (node (lf 3422724115) (lf 10201194520) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488486564) (lf 1712209) (lf 2023635)) (node (node (lf 87971199107220) (lf 126456051843126) (lf 87971199107220) (lf 87971199107220)) (lf 12550824083) (lf 68725987057693) (lf 9445881518900173848766)) (node (node (lf 35736342732825) (lf 15436734566) (lf 35736342732825) (lf 35736342732825)) (lf 103915996946589) (lf 15369789603) (lf 3359031))) (node (node (node (lf 9731907717) (lf 3408255) (lf 9731907717) (lf 9731907717)) (lf 8486322024707295297670) (lf 1026932878448541828) (lf 139104127590605)) (node (node (lf 10182728842672787832836) (lf 10469572636) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702695) (lf 14698602707) (lf 2056315)) (node (node (lf 120407194820755) (lf 139650460008506) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973036711974) (lf 16980353229) (lf 3162371)) (node (node (lf 106113677893777) (lf 138553498501216) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956087) (lf 130307497435301) (lf 3227973))) (node (node (node (lf 647185) (lf 548871) (lf 647185) (lf 647185)) (lf 1400875) (lf 1679555) (lf 140203907735783)) (node (node (lf 12147925125) (lf 117659287601196) (lf 12147925125) (lf 12147925125)) (lf 132503030849709) (lf 1108007568553951430) (lf 2072701)) (node (node (lf 121508719763613) (lf 1597519) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 140202833862815) (lf 3162383)) (node (lf 11476967587) (lf 105015911309487) (lf 8781695141208057757862) (lf 3211615)))) (node (node (node (node (lf 1597603) (lf 3244399) (lf 1597603) (lf 1597603)) (lf 125905692565667) (lf 141300197744829) (lf 15906726115)) (node (node (lf 10805715085) (lf 16912539772) (lf 10805715085) (lf 10805715085)) (lf 59926403964965) (lf 15906611405) (lf 9445818464107210014928)) (node (node (lf 7896026205551422750854) (lf 138550545711156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959873587) (lf 14832853203) (lf 1720444884832075870)) (node (node (lf 14966595743) (lf 15301640264) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 1013431976714698912) (lf 3326247))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 10846928735012479320070) (lf 1630403) (lf 132507057873125)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488437388) (lf 132505178579089) (lf 2056371)) (node (node (lf 1269787) (lf 105565599039546) (lf 1269787) (lf 1269787)) (lf 169328347856932) (lf 15101305051) (lf 141304359002305)) (node (node (lf 53330676293657) (lf 16913129596) (lf 53330676293657) (lf 53330676293657)) (lf 7084401006900703232156) (lf 8634112179769926238370) (lf 3522871))) (node (node (node (lf 42334217805837) (lf 10201653272) (lf 42334217805837) (lf 42334217805837)) (lf 11879637129) (lf 98531217821735768159698950) (lf 9298240007368016167084)) (node (node (lf 99516339626131) (lf 125354795368476) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 14161584277) (lf 8389615675)) (node (node (lf 981886983952629915) (lf 12885549120) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642841255) (lf 9298167940976811278492) (lf 3252619)) (node (node (lf 123705863905425) (lf 138553766936676) (lf 123705863905425) (lf 123705863905425)) (lf 69823216705583) (lf 1062975421309026468) (lf 3162443))) (node (node (node (lf 1187975) (lf 589831) (lf 1187975) (lf 1187975)) (lf 10994736874783114616866) (lf 1925327) (lf 140203773485231)) (node (node (lf 30238650343447) (lf 16107536428) (lf 30238650343447) (lf 30238650343447)) (lf 12953460909) (lf 1108007568553853078) (lf 208915598884956)) (node (node (lf 8117414157133615939732) (lf 15033172035) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 8265145767599913156766) (lf 3326223)) (node (lf 15235113123) (lf 140200551866527) (lf 1908841) (lf 3318163)))) (node (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 15369347237) (lf 869299194305052832) (lf 16846282987)) (node (node (lf 14026940553) (lf 94568200896536) (lf 14026940553) (lf 14026940553)) (lf 130304007577771) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 2214797333) (lf 12214362166) (lf 2214797333) (lf 2214797333)) (lf 12282405043) (lf 16846151899) (lf 141304358985967)) (node (node (lf 12819095703) (lf 17046683720) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 1153045214430625952) (lf 3244337))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (lf 15503515811) (lf 55530505183301) (lf 130307900350637)) (node (node (lf 12013756563) (lf 139648178307096) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 1080978823360118928) (lf 1126035161941164210)) (node (node (lf 50031738707987) (lf 12482895930) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995749) (lf 14832853149) (lf 141304224686305)) (node (node (lf 106113677910173) (lf 125358687682646) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808193998979228) (lf 59930430971941) (lf 3522875))) (node (node (node (lf 112711552868493) (lf 12080021511) (lf 112711552868493) (lf 112711552868493)) (lf 15637717129) (lf 5436416069) (lf 9298240007367613317292)) (node (node (lf 99516339658901) (lf 139648446742556) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 14094467220) (lf 16980599003)) (node (node (lf 51129505521691) (lf 125357211287616) (lf 51129505521691) (lf 51129505521691)) (lf 135802505322647) (lf 69825364418591) (lf 3326211)) (node (node (lf 8264866511433774596240) (lf 139653412798566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115691405487) (lf 61029808365607) (lf 3342667))) (node (node (node (lf 1302663) (lf 1695879) (lf 1302663) (lf 1302663)) (lf 129205167038635) (lf 1053962173398220994) (lf 9372022478413690945710)) (node (node (lf 87421443301523) (lf 102266661453876) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 5839069209) (lf 139105067180253)) (node (node (lf 1302559) (lf 15435874371) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 6510338141) (lf 3227927)) (node (lf 55528357404707) (lf 9371810785588751483038) (lf 7047258185) (lf 3539297))))) (node (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 1441187619047604256) (lf 131957033582820)) (node (node (lf 927837191354318982) (lf 15301640199) (lf 927837191354318982) (lf 927837191354318982)) (lf 837765199746654370) (lf 14027432133) (lf 132507192074417)) (node (node (lf 118209782161559) (lf 12080242740) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607889) (lf 1794139) (lf 139104127525053)) (node (node (lf 2080595991) (lf 16913031292) (lf 2080595991) (lf 2080595991)) (lf 9224227824150619963546) (lf 141302345490653) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (lf 125906229502117) (lf 1153027620096835744) (lf 1941613)) (node (node (lf 1204243) (lf 10201096216) (lf 1204243) (lf 1204243)) (lf 130303739076749) (lf 1695943) (lf 1666398938913718322)) (node (node (lf 88520954912905) (lf 117659958689846) (lf 88520954912905) (lf 88520954912905)) (lf 12282388643) (lf 68725987057755) (lf 9445881521099734106302)) (node (node (lf 35736342749213) (lf 15301640271) (lf 35736342749213) (lf 35736342749213)) (lf 106115557073053) (lf 6913024035) (lf 3473717))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 127005338427555) (lf 15369609413) (lf 139104396091597)) (node (node (lf 29139004497941) (lf 105563585773596) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 1761491) (lf 16577781943)) (node (node (lf 102814874558611) (lf 126456320278586) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 139103322218701) (lf 1157564759124345024)) (node (node (lf 88521223381137) (lf 125359358771296) (lf 88521223381137) (lf 88521223381137)) (lf 69823350956091) (lf 13134568224772871192612) (lf 3522881))) (node (node (node (lf 918828891648401540) (lf 12483354682) (lf 918828891648401540) (lf 918828891648401540)) (lf 127554490237064) (lf 876635) (lf 132507192090855)) (node (node (lf 99516339626117) (lf 13087637548) (lf 99516339626117) (lf 99516339626117)) (lf 1369121227842879504) (lf 52232641470487) (lf 16846250171)) (node (node (lf 88521223397517) (lf 589891) (lf 88521223397517) (lf 88521223397517)) (lf 1107986125593821334) (lf 123710025195679) (lf 3547567)) (node (lf 6644080675) (lf 140200686117047) (lf 131407143526599) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (lf 12148056227) (lf 175926222913568) (lf 7315742763)) (node (node (lf 3288604689) (lf 1966087) (lf 3288604689) (lf 3288604689)) (lf 1417261) (lf 14832738501) (lf 141303419347121)) (node (node (lf 6715326495144419672198) (lf 125356405981236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959857203) (lf 6241869851) (lf 1139548160517701820)) (node (node (lf 10805829787) (lf 1695816) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 123709890896033) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 680003) (lf 68726792429613)) (node (node (lf 5570207763) (lf 13892780056) (lf 5570207763) (lf 5570207763)) (lf 8707655931444491223180) (lf 44535388905489) (lf 2023603)) (node (node (lf 84122707067016) (lf 16107618358) (lf 84122707067016) (lf 84122707067016)) (lf 6863008549520194945170) (lf 68725718491165) (lf 9408965512754617893054)) (node (node (lf 35736342732817) (lf 1966159) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971885) (lf 15772475619) (lf 3408183))) (node (node (node (lf 10268778629) (lf 3441023) (lf 10268778629) (lf 10268778629)) (lf 11879637157) (lf 1630279) (lf 139104127590573)) (node (node (lf 86321931657363) (lf 13892812828) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 14430134419) (lf 8523849851)) (node (node (lf 120409073901723) (lf 12885450816) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973036711958) (lf 14832738461) (lf 3187075)) (node (node (lf 123705863938193) (lf 139653010145376) (lf 123705863938193) (lf 123705863938193)) (lf 69823350956079) (lf 1062977070778040516) (lf 3211591))) (node (node (node (lf 647199) (lf 1597447) (lf 647199) (lf 647199)) (lf 32438747504683) (lf 1794253) (lf 132507192058031)) (node (node (lf 6641530511650192507012) (lf 123156845821996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460911) (lf 999917328870719638) (lf 68727732019293)) (node (node (lf 121506572181645) (lf 1695939) (lf 121506572181645) (lf 121506572181645)) (lf 11585104751532957909034) (lf 140202699612375) (lf 3211535)) (node (lf 11476983971) (lf 105015911309471) (lf 9076843046387410583718) (lf 3244383)))) (node (node (node (node (lf 873787397950718084) (lf 3260783) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436579) (lf 141300197744817) (lf 16846266603)) (node (node (lf 14026940557) (lf 17046683655) (lf 14026940557) (lf 14026940557)) (lf 59926672416805) (lf 14832738445) (lf 9445818464107210014896)) (node (node (lf 1253401) (lf 139650057355316) (lf 1253401) (lf 1253401)) (lf 3691405347) (lf 16846135515) (lf 1720444884832075838)) (node (node (lf 10671579287) (lf 15435874376) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 1153045214564941984) (lf 3195179))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 10847144907794593103878) (lf 1728707) (lf 139104396091627)) (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 132506252353681) (lf 1859795)) (node (node (lf 32437673631771) (lf 12482797626) (lf 32437673631771) (lf 32437673631771)) (lf 169328347856916) (lf 139103322218715) (lf 141304358904033)) (node (node (lf 53330676293649) (lf 17046683727) (lf 53330676293649) (lf 53330676293649)) (lf 9298023808194401697948) (lf 1876069) (lf 3359035))) (node (node (node (lf 86321394720901) (lf 10469212167) (lf 86321394720901) (lf 86321394720901)) (lf 15637815463) (lf 963883583311200390) (lf 8855504637150434525356)) (node (node (lf 10537312403) (lf 126454307012636) (lf 10537312403) (lf 10537312403)) (lf 16040452267) (lf 14832672917) (lf 8523833403)) (node (node (lf 981886983952621714) (lf 13893107776) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642841239) (lf 1826911) (lf 3260675)) (node (node (lf 123708011454617) (lf 139653278580836) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705567) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 1302673) (lf 1105992) (lf 1302673) (lf 1302673)) (lf 96218878664867) (lf 1794243) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 138550008840236) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 9076798001593970114710) (lf 1711436586065690716)) (node (node (lf 8117414157133615939724) (lf 15033983072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 138001528627387) (lf 9371954918371161129118) (lf 3178773)) (node (lf 8338730055520019054755) (lf 140200551833775) (lf 7047274597) (lf 3342687)))) (node (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (lf 12148056197) (lf 1153027620231151792) (lf 16040943787)) (node (node (lf 11879587985) (lf 98966247473176) (lf 11879587985) (lf 11879587985)) (lf 130303739125925) (lf 647239) (lf 9445818463007429755056)) (node (node (lf 10330320810210796666888) (lf 13087719478) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550840499) (lf 14967070875) (lf 141304358985919)) (node (node (lf 14966579351) (lf 14362001487) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 1859683) (lf 3326257))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 12282355879) (lf 42336097181701) (lf 139104127639725)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 1728595) (lf 17114783975)) (node (node (lf 10404368998033204142098) (lf 13893058618) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 139103053766813) (lf 141304224686273)) (node (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 95118293049477) (lf 12080701492) (lf 95118293049477) (lf 95118293049477)) (lf 15637815433) (lf 99135754491495030974873608) (lf 1957999)) (node (node (lf 10537345173) (lf 98967589650476) (lf 10537345173) (lf 10537345173)) (lf 8781505959783715651750) (lf 120960373522580) (lf 16980598971)) (node (node (lf 51129237069845) (lf 126456722931776) (lf 51129237069845) (lf 51129237069845)) (lf 135801968320663) (lf 105784551419033653416149022) (lf 3350935)) (node (node (lf 8265006124671624773776) (lf 16913399932) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405471) (lf 13208364209916567371846) (lf 3457357))) (node (node (node (lf 1433735) (lf 14362001415) (lf 1433735) (lf 1433735)) (lf 102816082649251) (lf 6241755205) (lf 132507192107241)) (node (node (lf 100615582834835) (lf 105565196386356) (lf 100615582834835) (lf 100615582834835)) (lf 132503030833297) (lf 712729) (lf 139105067180221)) (node (node (lf 2214846491) (lf 15436636262) (lf 2214846491) (lf 2214846491)) (lf 102816351084699) (lf 6510338081) (lf 3277079)) (node (lf 55528894275619) (lf 9371810785588483047582) (lf 132506789404901) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27964e985f713b1 0x13e44f3c5011321 0x26ec27d899293d3 0x22c24f4c9e913d7) (w 0x5a4f6c4f90a06 0x7b4144847988f2 0x180c121826893df 0x83c10f801693e3)) (q (w 0x17dc121899693e7 0xe6c1be82b093eb 0x1db441b879a93ef 0x1a5a4fcc07305ce) (w 0x27f62fa89fb85f2 0x20ac4ffc83f0f45 0x20f441f882a9403 0x1bcc502c6cb1407))) (q (q (w 0xc3af875c940f 0x12dc182869c8ebb 0x282e36a86f29413 0x1c2a506c7630f49) (w 0x150c3844a0f874a 0x1d4c41387d89423 0xfea509c00308d2 0x11f250ac07700f2)) (q (w 0xed250bc5370a8e 0xd3a50cc3e707e2 0x153423e4a1b81e2 0x1d9c3e34a1d8a76) (w 0x28861868336943f 0x1e9c511c81f1005 0xc3aa8752944b 0x24ec1f889208ea7)))) (q (q (q (w 0x1dba3aac30f061a 0xc03987511072 0x20b441787c4944f 0x1eb2515c40b1453) (w 0x28be3e08a2d9096 0x212c4034a31869a 0x28ce1d2841e900f 0x20f251ac2210689)) (q (w 0x28de3e1883d907e 0x150423e4a398816 0x7b41464a3b8a6a 0xcda51ec2b50562) (w 0x28344204a3f861e 0x290e32285d09483 0x291632282270ba1 0x1b2a523c7671069))) (q (q (w 0x1eb43b48a499052 0x292e18182628f5b 0x29360e281d9010d 0x22aa527c1ef0499) (w 0x80c19a4a5180a2 0x1d8441586ca94a7 0x1d7c3ba4a558f46 0x16c15a475f80e6)) (q (w 0x295e29286f08eeb 0x264252cc5250df1 0xd1a52dc8ab09fe 0x7042124a5d81d6) (w 0x20843534a5f8606 0x1da63b484bf14c3 0x136a531c1d5010d 0x20ea532c0d30996))))) (q (q (q (q (w 0x1bd44108a679096 0x189c37948218d4e 0x29ae26384ec94d3 0x1a7a3d5c7670f55) (w 0x191417f82b5012e 0x1ec641787b094db 0x13c2537c5510e1d 0x2e40874a71898e)) (q (w 0x18042f54a73832e 0x20bc4164a758b52 0x29de3028998905b 0x212253cc82f109d) (w 0x1d9c3da4a7b9096 0x202641788088f6b 0x29f619180d90685 0x1fe253fc4c709e5))) (q (q (w 0x28c420447f98ff6 0x103a540c3cd1463 0x150c26d4a83946e 0x2a1e2a8870c950b) (w 0xd3a544c54509b5 0x2a362058a8b945e 0xd8c1b3819d0221 0x1dbc41c87d6951f)) (q (w 0x1c62548c07308d2 0x1abc1a14a9387a6 0x66c0a94a9581ca 0x2a6635c85d2952f) (w 0x4ba54dc3030d39 0x29dc4ca4a9d81ca 0x2a7e2ed871694ef 0x1672550c3030d2d)))) (q (q (q (w 0x75c0984aa38e82 0x25740eb89c6954b 0x24e44338016954f 0x200641788009273) (w 0x27ce4b4887713e5 0x5a554c4cb017d 0x17d43654aab81a6 0x16842fb85c4955b)) (q (w 0x24141108994955f 0x2ace2fb86ca9563 0x174a55ac31f0681 0x159c2914ab78d6e) (w 0x1e5e41c87969573 0x1f0a55dc0d3025d 0xc0c47a4abd93fe 0xbe44b04abf91ca))) (q (q (w 0x98255fcabf05ea 0xd0a560c2f50432 0x1b2a561c32301a2 0x13c23e3c7c7148e) (w 0x20ac5594a478d82 0x1372562c7ff0ec2 0x2aae35b85ad1556 0xe12563c4c909b5)) (q (w 0x83c1a04ac987c2 0x9a40f5822c9597 0x20fc3ff4acd84d6 0x2b3e17780868fff) (w 0x1e1a568c0e50689 0x8fc13447678ece 0xf8c1b0478785de 0x2b560c9808695a7)))))) (q (q (q (q (q (w 0xc9c1b04ad7859e 0x1abc1b44ad98476 0x8fc56983e315b7 0x2b761ef808695a7) (w 0xaac156849900c9 0x2b7e186834c8933 0x1c9a570ca250b89 0xd9a571c3e70d86)) (q (w 0x992572c23b064e 0x1d042134ae78472 0x2bae40f884295d3 0xd94576c6a90709) (w 0x2bc636a86f495df 0x2aba579c7c7081d 0x18bc3794ac5958a 0x28a42074af58d9e))) (q (q (w 0x101e1e084069453 0x200c36587651061 0x20c633687268ecb 0x278436c864f0e11) (w 0x1b643844af793be 0x2bee1d7834095f3 0x1c2257ec24304cd 0x9aa57fc491091e)) (q (w 0x1892580c21905f2 0x19042e84b0384da 0x2c1e55e833a960b 0x173a584c64f0ba1) (w 0x8441334b0b8b52 0x2c3e16a8086961b 0x2c4617c821d04d5 0x21a589c27b0559)))) (q (q (q (w 0xf6c1b24b15847e 0x9a40f5826a962f 0xfa41f580869633 0x2c7653d883a9637) (w 0x1b6c58fc6dd08f9 0x2c8e35b84da9643 0x2c9611f83ed06c1 0x21a593c3f106c9)) (q (w 0x64c5874b2985d2 0x63c587c3850712 0x15662ac87189657 0x136a56ec3dd15b9) (w 0x37c2a88b2d898e 0x2cc613d8388965f 0x2cce2b486c10e51 0x21a59ac64112c1))) (q (q (w 0xd9259bc3f307ea 0x2a944424b398d86 0x2cf61f683829677 0x11a2046c08d081d) (w 0x16b42e84b3f8fae 0x2d0e0a38aa89683 0x1c3a5a2c6c906c9 0xb641344b478d62)) (q (w 0x2d2e181826a9693 0xe1259ec2791679 0x2cf4043814507de 0x2d3e35186f4969b) (w 0xd3a574c1d715d1 0x72c4ad4b5187a6 0x289419a4b538392 0x2d563518718944b))))) (q (q (q (q (w 0x15da5abc6d706dd 0x2c7a5acc19b0a3e 0x1c4438686370c8e 0x2d6e4178840963f) (w 0x1bca5aeca410de5 0x147c3974b5f8d9e 0x16842e14b61870a 0x2d96187833496c7)) (q (w 0x1d3e3a787d508d1 0x21a5b3c4b70b35 0x20c25b4c30705e6 0x38c26e48318db2) (w 0x2db628088cc96d7 0x2dbe31a85ab0b9d 0x20ea5b8c2f1010d 0x212c3d04b73945a))) (q (q (w 0x8442e848499092 0x299e53387b696eb 0x102a5bbc3cd0811 0x75c2ce4b79834a) (w 0x40c0434b7b8e86 0x158c26684ec96fb 0x199c2d785e896ff 0x19a431b86949703)) (q (w 0x11f42b185929707 0x1a7c33386431476 0x4142784b858d3a 0xbc45c3c0870ad6) (w 0x131c3628b85060a 0x13ec28288d11136 0x17d446788cb10b2 0x235446c8b6d11a6)))) (q (q (q (w 0x23342fd88d70bfa 0x70c2cb4b858d96 0x11f451d80870ac6 0x2e1a51dc6670cde) (w 0x1b1451d85eb0482 0x1414468889b098e 0x2e1425884b709f6 0x17d446788cb10b2)) (q (w 0x16a446c8b6d11a6 0x17ec46b85fd11aa 0x174a51dc6cb119a 0x13c25c2c2230896) (w 0x34c08084db0b0e 0x1a042f54b87898e 0x5c108823d0ba2 0x226c3628b85170e))) (q (q (w 0x28ec27d850511a2 0x236446a88d70b52 0x234c46685fd0bf6 0x216436585f516da) (w 0xe943864a3b9196 0x2e2626484de970f 0x1dda5c5c44709b1 0xc066874d106e)) (q (w 0x2ad61c68ab48eef 0x2e360e983010849 0x2e225c7c51902a5 0x280419a4b898a76) (w 0x2c825c8ca3b1403 0x2c7e58f870b091e 0x1bca540c30d1501 0x2e562e18b938d42))))))) (q (q (q (q (q (q (w 0x2c7638c8b1d0de9 0x2e5e01c803b06a1 0xd9a5ccc60104c5 0x70c5314b9b820e) (w 0x16a43008b7494c7 0xe7413e82b2973b 0x16ac50b8708973f 0x7bc1464a178d62)) (q (w 0x18c15a4ba185a6 0x11a43ac87da9747 0x1cf44f047598fd6 0x111c2ea47db939e) (w 0x2e9611d83628fd7 0x9825d3c6530e21 0x18142e84ba9824a 0x2eb608383649757))) (q (q (w 0x17425d7cae116c9 0x41c2794bb18c02 0x277430189e09767 0x2ede0d6840a976b) (w 0xd9a3ecc7d908d1 0x17fc2e84bb98216 0x2ef611383469777 0x1ad45dfc2210681)) (q (w 0x2f0e39f89e09783 0x2eda5e2c30313c1 0x1d8e3c187630f8a 0x24ca3c1c101017d) (w 0x1aa41df83c106c6 0x66c0ab4bc78d6a 0x167424384d89793 0x191c2e74bcb8d66)))) (q (q (q (w 0x17d42fe89e113ae 0x262c4dc8b210d62 0x1acc26c4bcd8db2 0x1b6c4c58a1d179f) (w 0x273a5e8c6d91372 0x28742ce8bd38a02 0x262c4dc8487034a 0x2c845e886db133a)) (q (w 0x2f4636c898b1372 0x17f45e6844713ad 0x1b644c589b91642 0x2f5606f84da979b) (w 0x28745ebc0e509b5 0x1acc4dc86db1316 0x1acc26d4bd98db2 0x102c11c8bc697b7))) (q (q (w 0x1d845e587c314c6 0x5c28087a3139e 0x30407180d3066e 0x26e444c898b17b6) (w 0x26745e88a1d061e 0x26e45908bd9122e 0x1b6c36f894d1316 0x75c5e547618db2)) (q (w 0x2f1e2d085de8f47 0x1b6c50e87a317a5 0x2c843b08965133a 0x1d8636c898b1372) (w 0x26723b7c76f00e5 0x141445e47a38a0a 0x1b643b08a1d933a 0x2c8652a83368ec3))))) (q (q (q (q (w 0x25341878bcb8182 0x1b644ce8bcd0dbe 0x1e8a5e6c6d9122e 0x2f3407288bd0db2) (w 0x200e5758802979b 0xbae17d82eb010d 0xd3a575c4510bc5 0x8ec5474bd181ee)) (q (w 0x3d40798a26951f 0x3d6186833481e7 0x2f4e2d285a71425 0xd225ecc8030b85) (w 0x1aec26e4bdd8746 0x9441a24bdf868a 0xb6456a4be186c2 0xcda56ac36706ca))) (q (q (w 0x154426d4be3818e 0x2f9e35684d897cb 0x1be25f4c30d06a1 0xe541a34beb8c4e) (w 0x28bc2054bed863e 0x1f763ee846897df 0x1b545f8c52d0de9 0x84093805297e7)) (q (w 0xbd420f4bf58132 0x13d4266857697ef 0x191c3844bf989e6 0x1af25fec6a917f7) (w 0x17a25ffc6bf0b62 0xd32600c6bf0cda 0x209c3e64c03877e 0x20dc3a680028f9b)))) (q (q (q (w 0x301e3678718980b 0x7da604c30f0671 0x9ec1554c0b84f6 0x187c1444c0d841a) (w 0x304636486bc981f 0x304e2d485ab0cf9 0x155c3d28a790e29 0x3c42ab84f094f3)) (q (w 0x1e945ad86f4982b 0x30664338086982f 0x300260dc3030849 0x19dc2f54c1d8b52) (w 0x18bc4e94c1f8482 0x12ac252869c9843 0x309602881329847 0x1caa5f5c84117d5))) (q (q (w 0x292395c72d0d52 0x260c23e472d80a2 0xfdc1fc8086984f 0x2b3e1808ace9853) (w 0x30ae34a85850e55 0x21a616c3911185 0x13b2617c3e507c6 0x21a28ac5150a26)) (q (w 0x1b3c60b4c31833a 0x30ce11f8362982f 0xd941b181031629 0x30d608084f0962b) (w 0x286a61bc3bf0705 0x18e434d4c39877e 0xf842114c3b8cd2 0x192c34d4c3d871e)))))) (q (q (q (q (q (w 0x310602d8170987f 0x310e28b85190709 0x1bc25adcb5b15e1 0x1ad41c04c458c4e) (w 0xe1e13c8381870e 0x13d2623c6cf0de9 0x2a92277c4ef0d5a 0x166a27ac041007e)) (q (w 0x1c9a552c4a9094a 0x8742eb4c498ce6 0x20dc3c44c4b8c8a 0x1a5a3c4c0730eda) (w 0x9a2626c7390cda 0x181434f4c4f845e 0x314e028812898a3 0x175a0f8c1f10d79))) (q (q (w 0x125434d4c558c8a 0x280c3784c578912 0x316e334872698b3 0xe0a3d2cb5b0f49) (w 0xc945adc6e704fa 0x1adc359862498bb 0x306649f8c1898bf 0xcea630c10709dd)) (q (w 0xac2631c6f51482 0xd92632c495092e 0x1a2633c6c9021a 0x1cb40998497004e) (w 0x1adc2f54c6980a2 0x20e44094c6b89e2 0x1f5e23486630fae 0xe0a636c2f7010d)))) (q (q (q (w 0x9ec1c14c6f8dce 0xbfc176808698e3 0x29864258a6098e7 0x18ca344c6890e55) (w 0x11a43ea8837101a 0x1d3441b878a88d3 0x170a3a6c0030416 0x1ac42f547d58d4a)) (q (w 0x31d62d681f6901b 0x2b5a594c2f71651 0x212c3db4ad7813e 0x1ef2425c7a10f6f) (w 0x211c1b887bd8f92 0x17823e4caf1026a 0x189c1564c778cbe 0x98263dc26d18f3))) (q (q (w 0x1d440014c7d809a 0x31fe12082de8ea3 0x320636186e50e5d 0x24ea641c5690b2d) (w 0x1ce42124c858bf6 0x1045394c8787ce 0x2d662548b5894e7 0x2f325fac03f17e9)) (q (w 0xb5c6074bcd8db2 0x116621a8458981f 0x115a33ec4ab0cf9 0x12a42ba4457886a) (w 0x15e625485788aeb 0x19ea2dac4390b69 0x10cc226467b8956 0x15de2548576889b))))) (q (q (q (q (w 0x19e2126c0430499 0xb4c52746798956 0x44e0208112949f 0x452087c041021d) (w 0x10408841158082 0x12e625284b88223 0x12f225dc4a50975 0xfc02944bd894a)) (q (w 0x32061f88c8080a7 0x3ea609c4ab1825 0xf422940fb8072 0x115601e845488a7) (w 0x111201bc0370091 0x12842af40498856 0x157e2508560888b 0x19922b0c4a30cc5))) (q (q (w 0x10bc26246638946 0x8de01d8236898b 0x27d211ac03b0469 0x181458846658bfa) (w 0x2c4618a8b5093eb 0x2cf2592c3251649 0x17dc5b14b3d864a 0x2d8e3988b8296a3)) (q (w 0x307a5c1c63f173d 0xc945774b9f8d7e 0x285e21c8a1695df 0x2caa555c4391555) (w 0x1ba45b04b2b8106 0x2c7e2198b1e96c3 0x1f5a5e9c43117a5 0xc945a647d78946)))) (q (q (q (w 0x3ce01c80f2969b 0xa3abc7570005 0x1dc403940038eb6 0x1db63b680728eb7) (w 0x1212039c77300e5 0x1f8c26244858fbe 0x1dce3f084c48ee3 0x1a9a262c7e50989)) (q (w 0x209435347df9046 0x1f8640f880a8d4f 0x1f4a242c81f0909 0x20fc3dc47d38ff6) (w 0x1f7e41f87de8f73 0x1db2353c82f0d4d 0x20dc3b9476d906e 0x1d4641c87508ee7))) (q (q (w 0x1dc23f1c839167d 0x209c3e847719072 0x1de641387788fa3 0x1e423bec8270ef9) (w 0x206440b4791904e 0x1d5e40c87568fcb 0xa3f9c7f50fe5 0x1fd403940038fea)) (q (w 0x1e063df878080e7 0x1e523c2c7bf0f09 0x1efc3cf47958f7e 0x10e621c80168f3f) (w 0x5a219c433002d 0x10dc00b446d88da 0x10a62148016886f 0x5a21ac435002d)))))))) (q (q (q (q (q (q (q (w 0x21bc00b447788ee 0x1fd64b680168f7f 0x5a3fdc96f002d 0x239c00b480b92d2) (w 0x20664c58016902f 0x5a40fc97b002d 0x25fc00b48239196 0x209e4b98016904b)) (q (w 0x5a417c903002d 0x247c00b483792a2 0x20fe45480169073 0x5a437c987002d) (w 0x260c00b48a992ee 0x4e009847c802f 0x11f2005c00b08f9 0x21cc23e4015802a))) (q (q (w 0x114e216845288fb 0x114a216c42d08a9 0x127c2164453893e 0x115643e87fa885b) (w 0x115a22cc4a708b1 0x10c5274457894e 0x10a643884288ff7 0x1efa21ac0450869)) (q (w 0x21ec3fa47bf806a 0x11f643e847c8feb 0x205a405c8771015 0x226440c481790b6) (w 0x207e444881e9033 0x2092411c8591045 0x22044134825911a 0x20be42f882e904f)))) (q (q (q (w 0x20e241bc86b106d 0x215441f483990c6 0x216644a886e907f 0x5a42dc8851151) (w 0x1f459540179122 0x21be1cd8b4c90d7 0x82a439c013106d 0x1d4c3c587d90c5a)) (q (w 0xac032420b980a 0x9ec22a80869123 0x10cc26f489584f2 0x22a635d832b1133) (w 0x17c2465c15108ed 0xd3a2f6c5ed0d56 0x1aec26f45f1861a 0x240e35984dc91cf))) (q (q (w 0x1f6248fc32b0711 0x1bcc294852f0da2 0x52c05f49518df2 0x3f619684cb01fa) (w 0x2bb24b4c32d1551 0x14d455c496d8d5e 0x25be26486e9029e 0x2924b9c6e51591)) (q (w 0x1b941c14977809a 0x25fe19283f112f7 0x260e37488cb0709 0x261e24a849109bd) (w 0x262e18883130ea5 0x11da3c1c0d30f05 0x1af2527c32d0656 0x1b1422c4ab98b56))))) (q (q (q (q (w 0x22aa564c4ef09e2 0x2cae2818aed8a02 0x2cfe45985051325 0x14144584b4d9656) (w 0x228252dca5b09f6 0x268260fc9210a0a 0x1ba42914c8989f2 0xcdc4ff87ae9917)) (q (w 0x22ca646c30d0be2 0x27b64f689bb09fe 0x323e42d8503107d 0x24a4648c5031141) (w 0x20fc27f88269927 0x263c28089a4992b 0x322664489a4992f 0x2d6e1968b5b0025))) (q (q (w 0x31be13d8c6f0029 0x54c086819b09e1 0xbd420e4c998d92 0x2c9402880869937) (w 0x34c07f80fd0252 0x14417b8260993b 0xd8c08183ed010e 0x8ec0fb86ab06ce)) (q (w 0x327e192827b041a 0x32862ce87210b29 0x328e33985af0c49 0x1114047875f0fed) (w 0x102437a81850a12 0x287c41e8c070816 0x20a441a882b14f6 0xe6c3ba4ca58d9e)))) (q (q (q (w 0xd44078812c8eeb 0x1cdc2ce4ca7845e 0x220c5134ca9896e 0xaaa655c9751346) (w 0x452656c39b00b6 0x289a657c1970172 0x4c4114cb184de 0x4c49c4cb3802a)) (q (w 0x1b743298cb5802a 0x32de38687110db6 0x32e600a8013107d 0x32ee0098015102d) (w 0x1b6c36e86530015 0x9d265ec70d0e22 0x18443ccc0030f32 0x32de65e8cb6997f))) (q (q (w 0xd02660c6b709e1 0x1582661c3210426 0x1fda40dc0731036 0x24fc65b4cc58f0a) (w 0x32f400a8872996f 0x1c44329863f12ae 0x20da439c70d0dba 0x32f600a80130016)) (q (w 0x54009800b105d 0x18dc32386dd198f 0x332648487110e1a 0x32ea665c013103d) (w 0x23d43238cbb8016 0x19243884ccd91d6 0x32da668c3a9199f 0x2c65a4cb78752)))))) (q (q (q (q (q (w 0x334e2d085e2996b 0x5400580131071 0x24246634cd5924a 0x1b5c1e38558998f) (w 0xf3c1e8875a8ab3 0x336655e840a99af 0x3362659c00b1965 0x32f266cca3f078e)) (q (w 0xf1c5db4cbd92ae 0x1b6c31d870e99b7 0x337e1f28b6899bb 0xd22670c3c70e31) (w 0x197c2f54225844a 0x2d1e5a385d499c7 0x3396217843114c1 0x339e25184a10e29))) (q (q (w 0x33a60c181850e31 0x2f0a675c64f0e1d 0x1cc44b047358e6a 0x272a5e1c73512ca) (w 0x1af2676c7410e7e 0x274a677c4370872 0xec445f4cf18c9e 0x1cc44e54cf3875e)) (q (w 0x1f6e3ed8cf58e66 0x33de1d283b1118d 0xdc267cc1b10815 0x1b7465c4cfb861e) (w 0xd0265cc8af0db6 0x21cc4724cfd863a 0x1b6c36e8cc690e7 0x236432088d491cb)))) (q (q (q (w 0x23d432088f099ff 0x33c63248cf09a03 0x191c00a800b1995 0x309a665c9d31352) (w 0x19043268c279362 0x19243298c269a07 0x32f432389609a0b 0x332e6818cca9a0f)) (q (w 0x32e2684c6410e11 0x1b7436d88af0016 0x342e0da840a9973 0x34362cb85570e31) (w 0x54005801310b1 0x6a42054d0f936a 0x344e2d685d49a23 0x108268ac1b30eb5))) (q (q (w 0x2a4266fc42719be 0x345e4d38979110e 0xdc268cc3231071 0xe8445f4d1b830e) (w 0xf9c59c4d1d8746 0x1d663ac85309673 0x274c4e3873713ad 0x34861e987169a3f)) (q (w 0x1b1c2d882490bd5 0x19a437087249a47 0x349e15f87d69a4b 0x1fc20bfc17f06e1) (w 0x1f9622285610fca 0x5fe1e2817f0815 0x108421382fb1635 0x34a62ab8c068fe3))))) (q (q (q (q (w 0x237a695c83d0de9 0x1fc2696c8c1074e 0x1e143ee47f18742 0xdbc1b8860f027e) (w 0x34be1b880b1027f 0x109a698c5ad1489 0x1c62699c2fd0742 0x1c9a69ac6cf079a)) (q (w 0xe8c4624d378cea 0x2a0e54186f89a73 0x316a69dc6b709b9 0x1b9c39b83f10d86) (w 0x34fe2b48a6a9a7b 0x3945f64d418d82 0xbfc25a8c3e9a87 0xc5c18c875085ff))) (q (q (w 0xc9c1948432862f 0x1b240838a7e987f 0x13042618a129a8b 0xd941258b7c9a8f) (w 0x1c5a5becc2f06c6 0x123c5ed4d498d46 0x15942cb49039206 0x12c42ce4d4b8a6a)) (q (w 0xbc2264d4d8a82 0x13646a8c4db1a9f 0x2f562a28bd49aa7 0x6440874d558d76) (w 0x155c0d285969aaf 0x2c5e1928b169ab3 0x86418f83950681 0xc341e6834e9ab7)))) (q (q (q (w 0x2dc61828b709abb 0xe126afc1ef0511 0x31c26b0c32d028e 0xb4c6af4c718656) (w 0xb6416d87269abf 0xf2c0d5840a9ac7 0x1a9e35388409acb 0x359e48c86d51261)) (q (w 0x2c126b4c44b0865 0x153465a4d6b8c0a 0x35be35d84da9adb 0x35c607885571591) (w 0x35a26b9c5a90bdd 0xd145ef83230642 0x85411484789ad3 0x87c10789389aeb))) (q (q (w 0x35e624785d69aef 0x1c2c58f86b10b9d 0x14ec6b64d7b8c82 0xc845474d6d927e) (w 0x1c4436d8d6c9afb 0x1b743864d7f8e16 0x360e53087a09b03 0x109a6c2c1950af1)) (q (w 0x36260e68d878602 0x191c6b68d811969 0x35b649f8d7f0c6e 0x35fe36e853b0e19) (w 0x160a6c0c4510bbd 0x14ec26d4d8b8362 0x1374012812e9b1b 0x16bc35e4d8f81c6))))))) (q (q (q (q (q (q (w 0x364e26384d89b23 0x131c5eb4d958a4a 0x2bee10c8afa97af 0x2fe435d81a118cd) (w 0x43a5fcc4ef09e6 0x13cc276819f0166 0x36661d08cfc9b2f 0x28e26cdc0e517bd)) (q (w 0x99a6cecb5f079a 0x99a6cfc0250062 0x137a6d0c021005a 0x18a43ec4da38876) (w 0x1f563ea83349b4b 0xcec19a80c91315 0x369e29284da8193 0x1a842e04da98182))) (q (q (w 0xf240db8a909b57 0x36b6204840f1aca 0x1bcc24185270fb1 0x1b4c37a4daf8dea) (w 0x13726d9c5271b63 0x37c0964db58d5a 0x80c4714db78392 0x36ee06f84e09b73)) (q (w 0x2a226dec7ff0b81 0x10ec26c4dbf81d6 0xcdc6d486f49b83 0x370e0cf810e9b53) (w 0xd426e2c52b1521 0x18c41734c4f989e 0x1be436886d31522 0x371e3b6879b0dea)))) (q (q (q (w 0x3726368862b0de5 0x149c29587dd05ce 0x1d7c3b6879b1b8e 0xcd23b6c3c90796) (w 0x684393479b83c6 0x19b435f8dc78e4a 0x15a439b87249b97 0x36ae6d586f29b9b)) (q (w 0x109a60ec5ff1839 0x6f40434dcf8392 0x374e1e689189ba3 0x17aa5d1c2f91745) (w 0x37426eac6670b5e 0x17fc5854dd1839a 0x376610182e69baf 0x17126edc1ff0ea5))) (q (q (w 0xcda6eec3350d4a 0x262c3a88ddf818a 0x36aa6f0c1ff040e 0x1ffc41e83350b72) (w 0x1b2c41a882b0f56 0x2f2c26d4dab8d4a 0x131c6d5894b0a86 0x140422e89411286)) (q (w 0x24ec35285fd09f6 0x36ae2fe893a88bb 0x20c26f1c3b50e19 0x10b2418c7310d7e) (w 0x232216c45f09f6 0x1dac2168037035e 0x32c2dd87510f9e 0xcdc19a80c5018e))))) (q (q (q (q (w 0x20cc50f87ab0fa6 0x24ec2fe86cb106a 0x1a942d085a308ba 0x1b2a01bc865126e) (w 0x1b1c1b1408d905a 0xc3448c842d8486 0x1ccc384445d8616 0x335c2e0894d0c4e)) (q (w 0x2f6c27087530876 0x117419b80c1018a 0x1ffc20483bf0a86 0x20d44158a1f0f56) (w 0x24f457981af0d96 0x7fc01b8865126e 0x17f42808943040e 0x18a46d8820a88bf))) (q (q (w 0x20f4207895102c2 0x1b2c41a882b143e 0x24dc49e80c50ea6 0x80c10381ff10ca) (w 0xcdc1df845c8b47 0x16ee50f87ab0812 0x16ec3b5c8350d95 0x17f422f894b0b46)) (q (w 0x306415b875a88bf 0x40c02881a7035e 0xefc1b382610816 0xc2c432893d08ba) (w 0xc3448c86c70486 0x117428288a288bb 0x219449b83371316 0x1b2c41a87ab143e)))) (q (q (q (w 0xc9c027893888bb 0xda41b1826101fe 0x13ec07d45a38486 0x168c48c83cb06a2) (w 0x20a451682e103f2 0x228c49d85fd0d96 0x374c4a645a3877e 0x168c35f86c70b77)) (q (w 0x168e4a382bd046e 0x180c48c824304c5 0x1dbc15d894915be 0x168c20581a7035e) (w 0x1d5c3a887930efe 0x31406383330006 0x20d45168a1f08ba 0x117c17086cb1052))) (q (q (w 0x219449b893d128e 0x7fc0fc893b0bfa 0xaec2f0445d840e 0x262c6ef445f857e) (w 0x6bc22f875b0ea6 0x287c3d5840b034e 0x1b2c4148835100e 0x1d5e36084ec8b47)) (q (w 0x24644a683cd0b45 0x250c4518d451a82 0x13ec28085051282 0xdc4328937127a) (w 0x168e10381ff0bfa 0x1d6a3bfc0c50ea5 0x16ec20447d38f22 0x228c50f8d451a82)))))) (q (q (q (q (q (w 0x13ec28288351282 0x168c28089430d96 0x219c22e85d908b2 0x252a22ec93b0bfa) (w 0x13842928543169e 0x10ec570833a8b47 0x16ee26d84d90182 0x20f42e2843b0b45)) (q (w 0x304365882b0ffe 0x250c52a83350676 0x24ec2fe845d0a02 0x6445b84037806e) (w 0x90c1348133025e 0x4cc0c8812e88bb 0x219e3628a6a8b47 0x1c9a49cc1030261))) (q (q (w 0x2d7a6e9c67707d2 0x1f2c0244a039406 0x1b1c5be47cb980a 0xea417a8ae896fb) (w 0x150c5ed870895d3 0x1a9406085c30c4e 0x238c10183350676 0x1ffc41a87ab15d2)) (q (w 0xdc49a87411056 0x32dc6dc833a95d3 0x2ba445180c70a86 0x24d43a088350f56) (w 0x1bca01bcdab006e 0x80c31783350d46 0x14a42978da495d3 0x2d3c3a98c058de6)))) (q (q (q (w 0x31406586a30622 0x301265bc33b066a 0x30163518b4f1316 0x1f646d2c5291b61) (w 0x1d4c4a8862d0c52 0x81c6028337018a 0xdc4a58cb703fe 0x20d441587ab107a)) (q (w 0xde4328937127a 0xde01b8dab0d95 0x2bd2602c6bf1ba5 0x140449d4dab97b2) (w 0x2aea01bc0371286 0x40c1b44db181fe 0xc041778c2f010e 0x36e621d84e086d3))) (q (q (w 0x9826e9c6b309bd 0x18a43794ddf83de 0xcbc6774de58da2 0x54009800b08fa) (w 0x20c04284009bcf 0xb5416c81f69bd3 0x1b7c3748d0e9bd7 0x131c2a18d529bdb)) (q (w 0x2a6e39f8a9a9bdf 0x32ca1b0cadb06c1 0x10d42f748cf919e 0x2b6e2d482230422) (w 0x2fc25dcc3291771 0xb3c6364bf18d9e 0x98c04d826698db 0x37c619384349967))))) (q (q (q (q (w 0x116258ec5571639 0x840984df38bca 0xdec15a4df5825a 0x4460cb81109bef) (w 0xdbc0f282b9144d 0xd926fcc1b7080a 0x12a43924dfb8212 0x37ec0434dfd8956)) (q (w 0x37fe1d683489bf7 0x37ee1948c2f1bf5 0x38061f486710e4d 0x10ca701c2d50511) (w 0x381626d84d901b2 0x2c12703c79f0fb9 0xe641c24b058442 0x2b2a704c6df063e))) (q (q (w 0x88c1354acb8642 0xf3c33087169c17 0x44605c81109c1b 0xd9a707c1fb0ea5) (w 0x1adc26f4e118486 0x38565c280e91c27 0x9aa5d2c3271749 0xbdc0268e178436)) (q (w 0x2a3e1938a8e9c33 0x386e131802304d1 0x387611f83f706c5 0xc261318cb30611) (w 0x387e020804306cd 0x137426d848f0899 0x170440186f89c43 0x137426d843b0a4a)))) (q (q (q (w 0x153c29e800a9007 0x2e142258e150b56 0x83c10f84369c2b 0x388c35d83449c47) (w 0x6842ba4e258996 0xce2713c7270e4a 0xfc43934e298406 0x28425d4e2b8dca)) (q (w 0x38b634b869d0916 0x38be1b3819d06c5 0x10f621e84411425 0x840128a990689) (w 0x38c66f28dae9533 0x2bae2fc85a115d5 0x38ce1cd814702f1 0x13de267810b09ed))) (q (q (w 0x334a547c011151d 0x8f42f54cd38bf2 0xbbc6e84e358b62 0x2fda6e8c41f0842) (w 0x1aec2764bf78752 0xbc05984389c6f 0xd8a71cc4d909b6 0x38ee192823f07da)) (q (w 0x38f6659805304cd 0x319e6178c67010d 0x38fe03c80530f0d 0x98a22bc04508ad) (w 0x8fc1778e3f0046 0x18046b94e3f8f0e 0x14ec2a6800a9ae7 0x112c2ea8b470b56))))))))) (q (q (q (q (q (q (q (q (w 0x37446c48c2e968f 0x374636481109b13 0xd8a63ec21b18f9 0x35ca720c3db064a) (w 0x1742721c2430d8e 0x380c1c44e458d56 0x44003847b1306 0x170a4c1c151065a)) (q (w 0x12f2701c5a10bf2 0x1ab45ea4e47890e 0x54009881897ab 0x81c2e24e499372) (w 0x150400a4e4b8882 0x4540984e4d8a6a 0x1be2727c07700a2 0x2fbc56f4e519482))) (q (q (w 0x394e31f870a97df 0x45272ac27d0711 0x363e6c781158b46 0x38472bc21f0689) (w 0x9ac166824c9cb3 0x26e40058e489cb7 0x17c0a388189c93 0x39761cd817b02ea)) (q (w 0x1aac16a82dd0c49 0x11422c4e5f8d52 0x2246249889088b3 0x37ca6f6c6e71bd9) (w 0x34c07e4df38086 0x32d649f8cb481fb 0x334265dc8eb1975 0x1b846514cd18e7e)))) (q (q (q (w 0x33c66788d009947 0x3412680c63b1a05 0x34746964d038c7e 0x34763208dd69a0b) (w 0x2ee227bc6c909ed 0x1dc4354bb98d92 0x33366818ccc90d7 0x2eea3c1c4cf0f05)) (q (w 0x1b245d94bbb8b52 0x34b63608dcc9767 0x38026e6c6c31c39 0xbdc63e4dd78e72) (w 0x260e374898298fb 0x2f8a454c32d1151 0x192c5d14be3861e 0x2a3e0078a8e9747))) (q (q (w 0x2b5256dc60115b5 0xcac6374ad59c3e 0x351e2178d4698df 0x1f2a6bec0111af9) (w 0x346fd47cb8856 0x380635b8e389bf7 0x117221ec42b0879 0x11c432e445d8c06)) (q (w 0x12ac2f646558caa 0x131c542465d894e 0x260e0068982950b 0x35f264fc00f193d) (w 0x3464e4d7d801e 0x387629d8708993b 0x34ec2e74e398ec2 0x398e35b85ce9cc3))))) (q (q (q (q (w 0x1892732c1491915 0x399e13e86390cce 0x343a734c14902f1 0x338a735c64b0c72) (w 0x19c434b4ce3845e 0x39be4818dec9cdb 0x43a738c6e10e4d 0x365c0cf8e21000e)) (q (w 0x302a739c4c714d6 0x302e19585b1041a 0x343a0dcc7890371 0x1baa3c4c6430c6a) (w 0x39d6677847908ee 0xd8c0fb82d507f9 0x149c5484e779c5e 0x37945af86f50c5a))) (q (q (w 0x14ac37c4e798d9e 0x133c61a4e7b8c5a 0xb3c04d8c30986b 0x26e01f84270842) (w 0xaaa618c6370e15 0x18d42e84e7d84f2 0x247e373891e9cff 0x20e2740c0df1925)) (q (w 0x3a0e6b08383050a 0x74449481c91921 0x3a1e28089209d0b 0x324a744c7431252) (w 0xc0c74485451b9e 0x316e3708c5a9d13 0x109c21083071635 0x3a3610f88389d17)))) (q (q (q (w 0x3a3e38c82c90e29 0xad268cc3211a31 0x19a43954e9180be 0x3a5618184229d27) (w 0x1f6274bc02b09c1 0x19a74cc7530c62 0x3a5e744817b1d2e 0x5ec74b849309c1)) (q (w 0xc0c20e4e979d12 0x38a61878e289d37 0x109c74ec7431d01 0x3a5e74b83031d3f) (w 0x3a86506884115e9 0x3a7e74b83071d3d 0x3a0a648c1331921 0x3a0e0a48cd50dce))) (q (q (w 0xcd4751c2950de5 0x1edc3d5883d06e6 0xc3c41488351056 0x24a40498c909d4b) (w 0x3a5c7448e9f02f6 0x32443a1859c9923 0x3a2474f817b012e 0x288c5a84c919d2e)) (q (w 0x17c68c83429d2f 0x3746494d1982f6 0x324469987431a32 0x29a41584c939d12) (w 0x5dc09a837304da 0x21043d087b705fa 0x34347404373941a 0x108c1df8b1b1266)))))) (q (q (q (q (q (w 0x29ec1b9805b1d3a 0x24940608a3f0f42 0xc3c6b382fd10c6 0x33444988c9311f6) (w 0xdce48c8e891922 0xcd437981f918f1 0x1edc16a8a0d1076 0x6641b880870f76)) (q (w 0x107409a830f077e 0x359c17e8863124a 0x33444988c9311f6 0x32440bd805b1232) (w 0xdce744837302ea 0x524325863919a9 0x2b7402d817713ee 0xbf47448863124a))) (q (q (w 0x20e24fbc3731922 0x5ec07480d7181a 0x20e413d838098f3 0x5a602f80d702d2) (w 0x5a40ba88a91d05 0x218c63c806300be 0x324417e837313ee 0x1a5a0b4ce851d12)) (q (w 0x375a1b9c69d0916 0x121c27048a98d6a 0x25ee1f0897a93ef 0x2cc20b4c169125d) (w 0xe6c0a486e9149e 0x31e6065898a9663 0xcda648c31f0685 0x324e4ff883d169e)))) (q (q (q (w 0x19a686c3d30699 0x34660ba8179012a 0x359e38584950e19 0x21a740c6510029) (w 0x16cc48f8deb0332 0x30346568063002a 0x2cc41cd832b041a 0x3a0e13d800f0012)) (q (w 0x37ac16e82a70c49 0x1b9c0cc886f07fe 0x2b7459b85b3123e 0xcac031805b002a) (w 0x3c0048b310736 0x18f474042a784f6 0x247c2a7801487ff 0x24598839b02ee))) (q (q (w 0x1faa0bbc27b001e 0x2a1a3f5c2150ca2 0x2b5c741486f8dbe 0x31b4606491f801e) (w 0x3c48f81770332 0x170a0bbc2a70736 0xac4155862703f2 0x3c5948c0c854f)) (q (w 0x31bc1c08063028a 0x24598839b02ee 0x28020bbc27b001e 0x302a48fc6cb061a) (w 0x305438c4a01847a 0x2ca6352834c950f 0x283451188411729 0x2af45104b318f4e))))) (q (q (q (q (w 0x102451b8af4972b 0x38bc71d80869817 0x8441068656982b 0x1b2c50189b898db) (w 0x19742f985f50d7e 0x281a637c4a70956 0x1ee43d74deb8bee 0x37ae6f589ac9d03)) (q (w 0x24fc36a862718de 0x3432637c6451352 0x19723d6c3150f5a 0x3a164d68e838c06) (w 0xa2c0f781f518dd 0x26d40428475051a 0x1adc2768c88851b 0x12a435f87371802))) (q (q (w 0x2d7c4dc4c6f894e 0x129434e8c6f1d13 0x263a637c6030956 0x20b474ec6cb0bfa) (w 0x196c14e8c6f1082 0x189c23a846b0b6e 0xa764da89ad1362 0x19142ff8d5f0cb9)) (q (w 0xa744d4465d88ea 0xa764d889ad0cba 0x197606880e108a9 0x17d4501ca030d95) (w 0x3b422a4c6f9372 0xd1c753c0d91d3f 0x3aae06084e09d53 0x10ec29286a3066e)))) (q (q (q (w 0x20f42e086f90de6 0x20d441587ab0ffe 0xc7c7544ead8d96 0x3aa475689089d53) (w 0xa3413d86270bee 0x16844da82a1053e 0x325a14fc6451352 0xa7c4d842a18e86)) (q (w 0xc0c611429f853a 0x3ab61508ea98c0a 0x3abe5bb8a3716bd 0x1cdc644c6c11911) (w 0x12a4255872b0e5e 0x3ace2fd898e9d63 0x3ade4168eb58d96 0x3ac41df84090f8a))) (q (q (w 0x3ac675789b90dca 0x1cdc4d28d651b89 0x1bcc6e489b90da6 0x287c41e8b5f0df2) (w 0x1a7475a88351056 0x3ac417082e305ca 0x21e424e84a50956 0x21026e2c60512d6)) (q (w 0x32044dc8b5f1d6e 0x3ab44ab8dc5124a 0xa7414f88eb0cb6 0x11ac25589b5051a) (w 0x189c4d884750952 0xa761cc8340851b 0x1ffc5a882031212 0x189c2fb86cb1056))))))) (q (q (q (q (q (q (w 0x3ac63b28b50853f 0x3a1275bc505115d 0x357c0f981ed053e 0x3334665828b0512) (w 0x21423a828d1a06 0x170a0f9c9b108e6 0xa7e101828d8eca 0xc7c1a081f90519)) (q (w 0x16842fb829f1212 0xa7e2fb8eb0851b 0xa7a3b2ce970f4d 0xe644848e858406) (w 0xa36313828d0c4e 0x87c22a8ac31d6d 0x170a74bcacb0682 0xc3c1018a25944a))) (q (q (w 0x37a275bc5a11d63 0x3a5c357831d1bfa 0x24fc75b89091466 0x2cc22a4e97931e) (w 0x37a410f83671d6f 0x2b2c51983410686 0x37a675889089467 0x1ad435486d91466)) (q (w 0x28ce49f85a11d2e 0x17d451983a51bd1 0x12ac39f8a9b0606 0x26b42d08627094a) (w 0x2d92519c93f1d06 0x20164028a9b8f56 0x168410185f70b86 0x10241488b509bd3)))) (q (q (q (w 0x1edc50f87ff06de 0x1b2c41488351056 0xfec39589b90dae 0x12ac1a583150782) (w 0x255c04280830952 0x2682758c5f7127e 0xff41b186c909f6 0x3ae604280830e26)) (q (w 0x263a75dc6c31bf9 0xc7475d89b91d72 0x37a44848eb1124a 0x26b431387030dfe) (w 0x1bfe49f8a331d06 0x7e410183411211 0x3ada381c6af053e 0x2b2c1a08367005a))) (q (q (w 0x37f275bc31d0686 0x24226fec6d90e62 0x1c0c75b8de99bd2 0x24fc74189ad0c4e) (w 0x1cf464b46ff8dfe 0x1bfc4928eb10e07 0x11d4665828d1466 0x3a0c4d6862708e6)) (q (w 0x1cac4dc46ff9362 0x20f42048b5f077e 0x12ac41a882b143e 0x1b044f44a338952) (w 0x18141108a4a9d6f 0x32046e289249d73 0x1bcc4dc86d5196a 0x3ad4415883d16be))))) (q (q (q (q (w 0x11d4254846b0956 0x3a0c4d6862708e6 0x196c4da8ead12ae 0x3716475847508d6) (w 0x3712756c3bf0811 0x1bfe47589b10dfe 0x371618683cd0699 0x268427f865d115d)) (q (w 0x28c232ec6c90476 0x24941e08a31862a 0xd141cc893f0cba 0xb8411786af0682) (w 0x2cc74f465d849e 0x28c4492823b06ca 0xe6449f83fd078e 0x2140418341068a))) (q (q (w 0x28c64dc8403045e 0xc7419085e90499 0x129c04284ab0d72 0x93c32e8dfd1462) (w 0xd1232ecc2305c2 0x249418e823b1d4e 0x94c4d6828d1d62 0x197420186270c06)) (q (w 0x24941708a808cbb 0x26b430182431846 0x28c6101822f053e 0x1afc1fd828d1359) (w 0x1d846fe872b1d76 0x20c25484ab1372 0x28c44844085810a 0x16dc32d80850cba)))) (q (q (q (w 0x23ac313847508d6 0x3acc4d640858806 0x197636589250486 0x3ad44d64a319d5e) (w 0x28cc51889b9183a 0x181461182e1094e 0x2144d48ccb0f12 0x1bfc313847308ea)) (q (w 0x1ad474b40859362 0x24fc6f483a50682 0x180c12989ad051a 0x1a744d4865b0bea) (w 0x2144ab83031d52 0x11d4252846b0956 0x1bfc47586271362 0xa360728d68810b))) (q (q (w 0x88443e8505115e 0xb945484a31931e 0x1bb4518865a9467 0x26d2518c47508d6) (w 0x26c40428a310e06 0x26c438180849463 0x28b46e2865c8e07 0x1cdc4dc8b5f1076)) (q (w 0x1db232ec22f192e 0x24946d68adf05ca 0x32d44d28c810a56 0x26e436a86d30e6e) (w 0x2d7c3798dc90df2 0x20ac5168a1f107a 0x26d432e8829106a 0x255c51889090e06)))))) (q (q (q (q (q (w 0x1bfc11780850542 0x12a423584ab11d6 0x21e424e847308ea 0x21631389b112d6) (w 0x249432ec0a906a1 0x7fc1038c810eba 0xcd419b8cb50fba 0x1a8c36a86d30a56)) (q (w 0x269437986f91bca 0x12a423584ab0e6e 0x21e424e847308ea 0x1eac4148a2d12d6) (w 0x3a24415883d106a 0x11cc6818e6b0c4e 0x26c404286451352 0x1bfe415883d045e))) (q (q (w 0x1c0e6ad8a0b127d 0x2d7a518c83d0c4e 0x255c4dc8dc516e6 0x8bc64b87430e6e) (w 0x90c55989ac9847 0x189c37f8c23124a 0x26a42398d031cd6 0x1bfe4d880850c8a)) (q (w 0x28c44158e9d1351 0x340c73586ff1212 0x26c4042864508e6 0x28c6556869c8dff) (w 0x2ab617c84ab094a 0x2684611c6c914d5 0x20ac41e87029bd3 0x116c6694703955a)))) (q (q (q (w 0x1ffc3f0845b8b82 0x2ab62d087af0f66 0x2b7c1df872b18dd 0x8bc2548925155a) (w 0x263c30189ad0bea 0xbe425584a50d3a 0x1b3c75d89b8955b 0x17d45034c6f8d9a)) (q (w 0x31bc25584a50d3a 0x1bfc3818909155a 0x340c73582f90c4e 0x21432289a908e6) (w 0x32044dc46ff9362 0x12ac36a86cf196a 0x11cc23a84a908d6 0x1c0c7418dea8e07))) (q (q (w 0x2ab632289a90c4e 0x2a42f888e7186d 0x7fc51087530182 0x7c21d896b10f2) (w 0x300c1c14c378a4a 0x2424104831f0462 0x1d3c3ec878b186e 0x170437c801f08fe)) (q (w 0x1eac3ff883d196a 0x1b5436986d1145a 0x20d441586a30d9a 0x1b2c14f8a071052) (w 0x1274239847508d6 0x1684147862712d6 0x26a474189ad0bee 0x1d3e55689250c8a))))) (q (q (q (q (w 0xe5449f86d5140d 0x1dfe3bf87d88f17 0x1be41cd847f119e 0x20f465a8a210b82) (w 0x1b4c36887ab0ffe 0x20ac0ff82070daa 0x1b2c14f8a07106a 0x11d4235878b1212)) (q (w 0x25ac43c849d08e6 0x24943a785f70b42 0x1bfc74189ad155a 0x340c73581f30c4e) (w 0x21432289a908e6 0x13fc6f440859362 0x219a0f9c4a70952 0x343237fc4a70952))) (q (q (w 0x8641a4474f862a 0x219e10d8e908f17 0x255c18182a10d35 0x2144d884a50956) (w 0x24fe30289a88543 0x3ab2556c57b192d 0x1cdc34d872b05c2 0x26c425284a90956)) (q (w 0x6942cc4c03810a 0x12a41708693081e 0x36044d64c37894a 0x18a44d485ff131e) (w 0x31be2fa860d0c16 0x23ac669c62f140d 0x18144d485f505f2 0x11546ef82ac9a1b)))) (q (q (q (w 0x35407383ad00a6 0x35610c807b01ba 0x115413081ef055d 0x3b406c805300ca) (w 0x8641a280d501ca 0x26a46868cd311d6 0x21403d846b0c0a 0x1c0c18e89b10bea)) (q (w 0x33a40478a9081ab 0x182c15f84830a12 0x1c5c5af8c470816 0x1b3c1e68b770e32) (w 0x21e424e8c031372 0x138c52d40e792d6 0x11561138bec83df 0x29ec50f883d01cd))) (q (q (w 0x1b2c41488351056 0x2ab44d280d5124a 0x26e206ac2a10bea 0x287c41e8c03188e) (w 0x269636588351056 0x17c40f180a90415 0x25ac43c849d15be 0x322439749a98036)) (q (w 0xcd449289a9077e 0x1b4c36887031372 0x1bd46238b4f0d9a 0x1eac41e8c930df2) (w 0x20a441a882b145a 0x269425484ab0d96 0x1dcc53047038bea 0x1d643f3860d18de)))))))) (q (q (q (q (q (q (q (w 0x127406380c30a62 0x14c6241880712d6 0x314306c1ff1425 0x2684637875908d2) (w 0xccc29888af1a8a 0x25ac43c84a7093a 0x14c624188071362 0x1c5c38a83d10889)) (q (w 0x1dce3ec860b18de 0x14c419a898b0fde 0x26c44b58879093a 0x120c3678a7b100e) (w 0x18cc6dc85c48a63 0xcd4352898b101e 0x1f9e060896b10f2 0x18cc053875d1021))) (q (q (w 0x17c0f385b9112a 0xccc15682b50fbe 0x32d41cd87e703f2 0x14244678c07078e) (w 0x14c4233850b1b4a 0x20c03d847508d6 0x25ac43e887908e6 0x15ec14785f5010a)) (q (w 0x26c42928c370ffe 0x1b3c53d80e7124a 0x300c4dc8b5f0906 0x12743b94531907a) (w 0x18ce3f786cf12d6 0x114444a84f71341 0xad42f1805f131e 0xe6c2b08235055a)))) (q (q (q (w 0x14244678e8f0e2a 0x1e4c31984671b4a 0x262c0fc8003102a 0x32d435283110626) (w 0x14c451f83370676 0x1ec23a84a908d6 0x21e425384730106 0x17d4042896b10fa)) (q (w 0x149461b88070af6 0x29ec07389251362 0x26e45af84830d9e 0x308a03dc83d1806) (w 0x22ba041c4a70952 0x233c2ca81cb03e6 0x1294254846b1b4a 0x7ce292847308ea))) (q (q (w 0x2682235c207127d 0x3514065875918de 0x11ac19d80c9115e 0x120c03d81f30c66) (w 0x39c4dc892516be 0x287c3d5883d1806 0x20d4415880714f6 0x325c2bd86cb1052)) (q (w 0x129c24e828f0e06 0x17d44d8896b10f2 0x1ee15080d51212 0x1eac41e8ae9127d) (w 0x23ac36588351056 0x26c406a890900f6 0xe641a1407b8bea 0x39e1e08cf881ab))))) (q (q (q (q (w 0x2a920f9c21917d9 0x20d450f840f034a 0x1a6c17085f50d96 0x21425589b10e7a) (w 0x1aac0fb446b894a 0x26d42358c9688e7 0x2eb203dc2a100f6 0xc741a142a18d92)) (q (w 0x11d607f836688d7 0x1f1a24ec31d0689 0x24944d68b770bf6 0x13ec4d080830dfe) (w 0x255c34c82e1131e 0x1a5439b89b90e86 0x12ac25280851362 0x35aa03dc07b192e))) (q (q (w 0x29ec60340838442 0x129606e8bdc810b 0x10da253c0e10691 0x37423544a98996) (w 0x14c663c833a8957 0x18ce1b18dd106c1 0x289a37fc52f0df1 0x1e34104470383c6)) (q (w 0x87c25340038006 0x129e0e48c9a8413 0x1dce36483251759 0x12aa3c6c3c10811) (w 0xe7438744ab8762 0x1f9e19283668f8f 0x233a3f7c3c70815 0x203e2a8853b0a9a)))) (q (q (q (w 0x236c2a7853d1a1d 0x23dc32289de9023 0x1b9c733487999e2 0x305c19a487d8b5e) (w 0x2740518268912b 0x2b6c5c28e3c915f 0x2bfc6a748eb8b52 0x136a484c4d909b6)) (q (w 0x23aa492c4d9005e 0x2b6c5cc48eb8c02 0x255e6dc85c6927f 0x4c005847d19dd) (w 0x13824b5c07b1886 0x2686074898f8892 0x2696372832b17fd 0x2b72043c07b010d))) (q (q (w 0x1ec58749a980f6 0x26c603d8a4c935b 0x285a4dac07b14c5 0x1ec58f49b980f6) (w 0x289e03d8b68942f 0x31ca526c07b15a9 0x1ec58a4a6380f6 0x2ab603d8b1a954b)) (q (w 0x30a256ac07b166d 0x1ec56b4add80f6 0x2c3e03d8c2e95af 0x327a00ac07b0029) (w 0x1ec1754b1580f6 0x2c6e03d8c9c85d7 0x4a58fc07b16b5 0x1ec005401380f6)))))) (q (q (q (q (q (w 0x2cde03d8cde8017 0x2df25adc07b16e1 0x1ec6bd4b6980f6 0x1fc603d87f096e3) (w 0x2fe222ec07b08b9 0x1ec6c44b7d80f6 0x2f7603d8e14975b 0x37ea5fcc07b18cd)) (q (w 0x1ec6f34bff80f6 0xda603d83689807 0x5da5a3c07b168d 0x1ec726417780f6) (w 0x308e03d8e8a982f 0x2b3a1ffc07b07fd 0x1ec04d4acf80f6 0x1ee03d8c148137))) (q (q (w 0x2f365e686fb17b5 0x290a311c62303ed 0x1742521c21d0b52 0x13b260ac6b70c4e) (w 0x13442ea4c299b86 0x112c4114c2f8d6e 0x131c73984f2986f 0x319e29284e09887)) (q (w 0x2cca637c54d1979 0x19b42f54c73877e 0x16a410e85d298f3 0x10402183609913) (w 0x32763388086992f 0x327e020804509e5 0x342265ac17d0aed 0x18dc6834cdf8e62)))) (q (q (q (w 0xecc6754cf192c2 0x343619286bc9a0f 0x34326a7c0151015 0x2cc0774d0d8dca) (w 0x2cc659883349af7 0x2682593c325164d 0x19442eb49a18a9e 0x16b435e4d81888e)) (q (w 0x15343268af89b13 0x5400588249b87 0x19b45714dd18026 0x542194ae38e72) (w 0x112c223847d0026 0x379e21985d29bbf 0x4c005801510b5 0x4c00a88269bd3))) (q (q (w 0x377c6c94deb8016 0x27de4fb859c9bf7 0x2c009843514d5 0x37c260bc541182e) (w 0x133c35e4df18652 0x38561cf83849bfb 0x174a27bc56f09ed 0x8fc0434e4d9bbe)) (q (w 0x204640788109ccf 0x39ce1218df11ae5 0x3a0e1f8832506d5 0x3a264e985fd1331) (w 0x1c32745c54d1bd1 0x39cc35e4e918e62 0x3a5e30085a9170a 0x37c274ec6e11571))))) (q (q (q (q (w 0x1ae412185ef1c36 0x3a9e31d85d49d3f 0x2eb25aec62f16b9 0x5a44614bad8756) (w 0x20364068d2c82d3 0x34b6301866d0bd9 0x17ca60bc535182d 0x180c40645f388ae)) (q (w 0x1ccc392480d8cda 0x182c6934ea98db2 0x2b5c01682609a4f 0x3ab60278df5025e) (w 0x4a2757c6011709 0xd9c74f8da115ae 0x3ac6027824306c2 0x4ca6fcc1ab1bf1))) (q (q (w 0x2ae46ef404b8096 0x2c3611d8b0c9d67 0x3ad670f8add1549 0x1a5a124c2490bdd) (w 0x3af634a8ebb8146 0x27c26ddc5511b75 0xe743854ebf96b6 0x3b0e29e8dde9d83)) (q (w 0x207a651c27d1945 0x3b160058013002a 0x21a763c1c7010d 0x4b4099810500a2) (w 0x3b2e009883e9d93 0x21a584c21d1611 0x28c25d4ecd8482 0x1b8c2b787248147)))) (q (q (q (w 0x27ee30189fa9d9f 0x1374768c0251c41 0x74c0e080869da7 0x112c11485d49dab) (w 0x35863728d608453 0x3b5e371856f0e5d 0x21a5eccbd90de5 0x1b8462445738ae6)) (q (w 0x3b6612183689893 0xd8276dc44b16d5 0x37c41b34edd8486 0x3ac61218eb11ae6) (w 0x3b7e37086e30029 0x3b2e00580151d95 0x39ca6fcc0ab1bf1 0x1ca2739c6b91d5e))) (q (q (w 0x11646a245738ae6 0x3b8639b89d89d5f 0x3b8e06c80ed19dd 0x3642124c5b10491) (w 0x83c73b4d918db6 0x3b96121831d0b62 0x3b9e1a2821f1c41 0xdaa68dcd1b1a5d)) (q (w 0x34be363824b07da 0x2d0e19280ff1685 0x3ba606780db104d 0x1c52775cabd16c9) (w 0x1c2a747ce8f0fae 0x40664eed8dbe 0x33629883348003 0x271a298c39d19d5))))))) (q (q (q (q (q (q (w 0x6bc3ad4ceb8c8a 0x13c00b4eef834e 0x3bce01b89449de3 0x3bd606880e119dd) (w 0x331a77bc1af0ebd 0x31040434ef98c8e 0x2332620c00d028e 0x19043a54efb88a2)) (q (w 0x3b0277ec70f0e1a 0x399c1b04ec18dbe 0x6ec7634e67992e 0x4a2763c1290377) (w 0x226277fc051038e 0x192445f4899886e 0x37e42044f0191b2 0x1edc50f83710fde))) (q (q (w 0xf1c36b8829106a 0x3b1a6fcc01b061e 0x209a763c04f01b6 0x20da781c20f043e) (w 0x216a782c20f043e 0x1e3c11a4f07819e 0xfbc56c4f098ea2 0x3c1e06d8f069e17)) (q (w 0x102404782e30371 0x87c42d4f0d8816 0x8fc1304f0f841e 0xba417b80869e23) (w 0x198a789c20d04c2 0x3bac3f74f159026 0x37b66f689ac9dd7 0x1aec5d9cdf11765)))) (q (q (q (w 0x15fe2bf840a9e2f 0x1af278cc6191bd5 0x12043e54f1b8dbe 0x4b404c8a4c9e3b) (w 0x3c7e3648107025e 0x2d92790c39511ed 0x20d43d58a3f1bf2 0x31be29d8c6e9bf3)) (q (w 0x2892791c10716f9 0x2702512c6a30d42 0x1f9c1fe4f2589f2 0x10c03e807f192e) (w 0x3c8c4f44f278082 0x37c5f24f2988b2 0x3cae01f812e97cb 0x27a2796c0d3104d))) (q (q (w 0x10d2794cf290d92 0x2ee476e8ae51d5a 0x90c36381071e46 0x3c8e3638f2713d2) (w 0x1b1c3008adb15f9 0x3c8c7944afd8486 0x3c9e27c89589e47 0x3ca606980e310b5)) (q (w 0x3cbe06880ff025d 0x16b473b837503ed 0x1372798c23b174a 0x1041078e230866) (w 0x39409783451cb2 0x388279acf2f1e67 0xd1410782210952 0x12a6027803f01ca))))) (q (q (q (q (w 0xcea79ac31d1e6a 0x78c3bb4f378406 0x14044ce4f398036 0x137279ec9cf1e77) (w 0x246279fce210062 0x3b027a0c3cd078e 0xc7c06a4f438c9e 0x3d1e015844c9e8b)) (q (w 0x1b747a4cddf09bd 0x3bf677e8cdd0d66 0x3527a5ca39188d 0x3bd618f86df1dea) (w 0x38da745c53b1d15 0xb1c1a64e378d5e 0x3d3e5ca840a9e9b 0xd32589c2131625))) (q (q (w 0x352615d82bf1a92 0xcb40a38e550025 0x89607082249cab 0x333a7a8c19902a5) (w 0x197c6354ccf8766 0x2b7c38b80f1045e 0x31ae3d7884d0be2 0x1a5a7a9c53b1bbd)) (q (w 0x14b47a540a38146 0x35c46034f4b8362 0x3d565168a7b069e 0x16c478dc32b1e35) (w 0x3d6619084329eaf 0x3d461c18f510711 0x33964c286cf19c9 0xe0c4d0827d0015)))) (q (q (q (w 0x1acc26484cb086e 0x3d6e0bb839b0d76 0x17c26b8cd710e31 0x2a1e5168a7b150e) (w 0x37a23bec77d01f5 0x1b1422b4f5d8c6e 0x84441c4f5f8bda 0x3a361078e8c9ec3)) (q (w 0x35472c80d11071 0x3561cc831f1596 0x2b2273ec2e91cf9 0x39127b1c4cf0202) (w 0x88c7b04f65843a 0x2b0c10488369ec3 0x2d645644f679596 0x2f1e2fb8bc696b3))) (q (q (w 0x77a582c5a91609 0x1dec04f80fb02fa 0x17d4095875104ca 0x7e400d81e30182) (w 0x288436580f10152 0x27fc4168d5d01ea 0x1f0c3e2822f145a 0x6c467c8bef0f82)) (q (w 0x5f61e6811702b2 0x301a7b4c04f025d 0x211c53d8a1f0afe 0x27c0ef457f9076) (w 0x3327b5c1330b46 0x37863b7875b1bc2 0x3ce27b6cf231d0d 0x37146ae8a210152)))))) (q (q (q (q (q (w 0x20a441a8a2d0f56 0x215c4648a3b1722 0x32d407d4b91861a 0x1d4401f877b1592) (w 0x131c271811702fa 0x1f045168d5d01e2 0x14ec4b383cd19f2 0x30406280cb09b6)) (q (w 0x27fc07a8a2103c6 0x33e45f787c30076 0x45c2808b910362 0x2cbc2638f6d079a) (w 0x35446c9417d93d2 0x2c163018b048ef7 0x5f465ac5011209 0x12a40808f5882fb))) (q (q (w 0x4cc096803f009e 0x28ac51d4d5181ca 0xd141108ee69e73 0x3d660ca85769dcf) (w 0x3cca7b1c00d1ec5 0x17941354f6d8952 0x87c7b5826108b2 0x13c464f8433024a)) (q (w 0x3db435783211c6e 0x14ec6a88f591ec6 0x131c59784dd09b6 0x5f44f48f5981ca) (w 0x3ccc2658ee682fb 0x266a799c0e50952 0x369c6234f6b8a02 0x14044cd857f1b4f)))) (q (q (q (w 0xf3408b8b9101be 0x15fc7a58f6a8aff 0x5f474384c7079a 0x15fe4f48cb51e46) (w 0x87c3578c9f0865 0xd241a18a7d1596 0x38625c8c4c709ba 0x77c22c8c7d0bca)) (q (w 0x13c41dc8435020a 0x1abc18f83211c6e 0x15542898f631eda 0x35442478b9102da) (w 0x39426384dd09b6 0x5f42bf85e593d2 0x4045ac878282fb 0x254a2bfc4c7065a))) (q (q (w 0x5f60be8b598a02 0x2e0c15682f700c9 0x2e0e31f839d04fa 0x36325c8c5ad16e9) (w 0x3a845294c7d8992 0x2b0c72c885a9aa3 0x36361cc831f1596 0x216a750c5ab1d4d)) (q (w 0x3441a24ea79586 0x3c3c1a44f638646 0x1d2c3238f5c9edf 0xe7c4378c7d0e1e) (w 0x21be36f80df0aa2 0x69c04780cb1955 0xcdc05481e30576 0x17c46e284090816))))) (q (q (q (q (w 0x20d45168a1f0f56 0xf34365891f1052 0x15fc4f44cab861a 0x19045c28b9d10b6) (w 0x27244e389cb0b52 0x32ac2fa85fb0bfa 0x24a4442886f11a6 0x5f44c9895b1e46)) (q (w 0x21be59789e88aff 0x1bec5ab86671605 0x31f477e87b70026 0x3d45b880d30f42) (w 0x7e41da844710b6 0x35ac5218d1d173a 0x272c2d48b850c82 0x17ec2fe89c9138e))) (q (q (w 0x21bc4698cab0bea 0xf344c9857f1286 0x24a44ad830d0662 0x363a2bfc17d1e46) (w 0xc8c190885b009e 0x1bee44280e51c4a 0x4bc0d280f11519 0x3d6437d84a90266)) (q (w 0xc544ad80e5079a 0x15fc4868d8d1286 0x15fe791817d1252 0x28b453d8a9f1b89) (w 0x177438b46fb879a 0x28b453d8a611b8a 0x32922eec30d079a 0x301c70686cb09ce)))) (q (q (q (w 0x29ec37d85dd0be2 0x1bee36783cd145a 0x1b2c437c5fb1325 0x268c37d8829151b) (w 0x131c7aa46fb9106 0x2a7c27289ba953f 0x28b453d85f1180e 0x221618683cd110a)) (q (w 0x272c4e38a4311dd 0x2d7c2fa85bd052e 0x20ec07a8b770d96 0x22143d087c11052) (w 0x301a37dc6fb1392 0x29ec2ee85f109ce 0x139e36783cd145a 0x256c79186fb1251))) (q (q (w 0x17760be857f139a 0x1bee426883d1b4d 0x2432442c62f1b39 0x5f42bf85dd0bca) (w 0x23c15d870282fb 0x15fe204840b15be 0x3d20bec17d1e79 0x2a42bf45dd95c2)) (q (w 0x3d222bfc01b0be2 0x179635986e90dce 0x1c0e529862f1ca1 0x37fa54fc5bd0d95) (w 0x262c19a4b0381ba 0x2dc6329870e965f 0x16ac2e84cab8aa6 0x18fc13e82ac9b1b)))))))))) (q (q (q (q (q (q (w 0x28ce6e48a329b1f 0x20fa6d3c2c50bc1 0x1c426ffc20f043e 0xb5c33e4e518c8e) (w 0x10ac2e389789dfb 0xc7457d4f238862 0x38bc5ad82609e7b 0x87c10780169e93)) (q (w 0x315c16b8a3c9eb3 0x26fa24bcc65092e 0xdae1b586c70d92 0x28f6267810b09e1) (w 0x291262bc6450d3d 0xd02522cbbd0d72 0xa725dec395044e 0x85c5a0429d863e))) (q (q (w 0x1d3c671871698cb 0x205a671ca2d14f6 0x3d7610c820f043e 0x3dc645183951139) (w 0x238a790c3991e41 0x238e790894b075e 0x35aa790c21f1045 0x2c0a7b9c6411372)) (q (w 0x23544788b038432 0x6bc172840c9eeb 0x3dde1078858881b 0xe645618acb1015) (w 0x39646774f799276 0x173a7bdc6b10b62 0x1cf430286411372 0x367e72d8d9e9efb)))) (q (q (q (w 0x1c2272dc73d1ee5 0x88472d4f738a8e 0x36866d08e3c9cb7 0x2fa7bfc23b04c5) (w 0x15fa084c1090286 0x1b9c00941438302 0x10c42e04e559caa 0x7a411b4f818856)) (q (w 0x5a7c2c36f1f07 0x5d40bd814700be 0x34560d48d149f0f 0x2e9a0c2c1850371) (w 0x1b744674ba78a8e 0x2c6a74f898db6 0x1b743238d4f8026 0x1f8c3c782369f17))) (q (q (w 0x3e3e3248ec09f1b 0x193e32789b91611 0x213a4dcc6c91735 0x5dc7c3408d811a) (w 0x3dc67b8889e9737 0x3d27c3c2e9010d 0x35742058a210286 0x20d45168a1f0f56)) (q (w 0x43404341439052 0xc4c19b4f918082 0x3e5602882609f27 0x3d1a7cbc5a91611) (w 0x19043c44f478926 0x39ae3248e6a8f13 0x2b2a3c5c3a10f15 0x16dc43c4f99874a))))) (q (q (q (q (w 0x926363824890f3 0x2c9a624c6bf1891 0x1b0c7414b278d86 0x2f365e687609d07) (w 0x3b5a767c6c11d9d 0xc946974ed78d82 0x3a2e2a18e8a9a5f 0x380251ec6c91479)) (q (w 0x16b43f54e018082 0x3e6e0e98c528fd7 0x3432644c6011911 0x17fc5214d0d8d86) (w 0x39ce3578e729487 0x3a4270ac6df1c29 0xe6c72a4e918db2 0x2c4e1ca8b129cab))) (q (q (w 0x363a5a1c0d71685 0xecc6554d8f873a 0x42619481089957 0x2032611c7391845) (w 0x15044fb480d8d82 0x3a7e3578e9e93ef 0x3c4a76cc6c71db1 0x147634f13801e)) (q (w 0x2df63648b7c9d8f 0x1ea72ec1771cb9 0x1804758407b9c3e 0x3a5e3638e969d63) (w 0x3b92756c0051d59 0xe6c6204ee58d8e 0x2e0e2388b829883 0x3d225cdc39b1735)))) (q (q (q (w 0x1aac7bd4e1f9c3e 0x39de1938e769e93 0x31aa798c3271e61 0xc7c5de4c6b8d8a) (w 0x3ad63618eb4977b 0x3ac203dc32500f5 0x1b547524eb18d8e 0x3cc61088f309d4b)) (q (w 0x612519c2e31465 0x6162058409011e 0x23ea7bdc6011f2d 0x3e143a740d581aa) (w 0xd3a7c2c3150dae 0x3e5e0c08ce90d46 0xd227cecacb1045 0x546774f9f9eba))) (q (q (w 0x357c1b04fa18016 0x2d423c4d5f9e7a 0xd0c5658c97005a 0xe0c7048d5f0682) (w 0x357e36f8399063e 0x7d631081f50b69 0x325c085802d19dd 0x1b241a083431596)) (q (w 0x1b1c7084b45968a 0x270c08388ba99df 0x3cf631685c09c23 0x3e142b087951039) (w 0x2d5c38b82c70c22 0x28b43db8a7b0e9e 0xec2f14795862a 0x87c7bb403d807a)))))) (q (q (q (q (w 0x17ec2fb89949eef 0x38411583449f47 0x3b406c883e9f4b 0x3ea60278e209f4f) (w 0x3eae2a7853d1ca9 0x32e27d6c49109b1 0x3a441f4faf8c8e 0x13246ef4fb181ae)) (q (w 0x30527d9c4db09c2 0x3d46d48b5f03f2 0xc3436787a11076 0x12e071804a982b) (w 0x5ca7dac0e3002d 0x377c26c4fb79e8e 0x1acc37386e91f73 0x10dc3f580149f77))) (q (q (w 0x13246ef84e101c6 0x3efe3bb833a9f7b 0x13827e0c0310865 0x34227e1c44b01c6) (w 0x1b7c2984fc58e7a 0x1f1e36f87c68a63 0x3d1c2268491055d 0x39fe2d58e7e9f8f)) (q (w 0x31aa6d5c62f1b55 0x1e844ff8a7b1a52 0x36400b4c6b8d9e 0xf347a54d2981da) (w 0x249406b84329e97 0x15145448fc989b2 0x3f3607688229f97 0x3f2a7e7c9251c09)))) (q (w 0x3d1c2704fd182ee 0x1b5c6b88b109fa7 0x102a6b8ca7b145a 0x2c1e0d680c7160e) (w 0x3f5606b80e910b5 0x82a7adcf5b1fa1 0x2d7c6f28da50626 0x3f464ff883d066e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10182728842672787832839),(1,163423802844805316831514509316),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,131952268165252),(27,837725059920863261),(30,1612345848116297735),(36,1459208065542299652),(37,87971199066245),(41,83572548509828),(57,14942214005766452543494),(61,1107988324952621200),(65,1139543212245663925),(66,1860056473481756734),(67,95668115996806),(70,3137640),(77,9445602263832204599433),(81,633898146676459638312316575948),(100,119997251088368065554096134),(102,119997251088368065554128902),(106,9334894774493177626676),(115,11806353092076055748637),(121,1582191373794443236556237485244420),(122,169328482099236),(125,10256777031044749778962),(126,102815008759955),(132,7748456757111532191891),(135,819742003801809042),(136,117658147291287),(137,963870386419859607),(138,64684246653359257172459656),(159,28683330126454147512456834814838538996538088325138),(161,7646782880923146981889001010929670),(180,869298094389772316),(187,102815948365981),(190,139653010686105),(191,96725650673923516201844767),(194,53171067177950769392573696896862978054),(220,1947304454500553425822304321011718),(221,783714856385847430),(247,1245271),(248,9224480046622017118371),(249,102816485318804),(250,126459139874987),(260,103366240968837),(261,1393944955634238029669111417706056277599240196),(274,846776247359053957),(276,1062975421308838021),(282,1324087980348203042),(283,1324114368627269666),(292,1044962120432017571),(294,1035927981531652258),(326,1031423831477264518),(334,139100771754148),(335,59380540940324),(336,968378385771675801),(339,7221003337553885376090680167538786),(373,869292046472691846),(383,9445818464105129156753),(388,72544109330914749225156772),(395,14499438109751106387972),(432,104465886920854),(436,74356059173768195860537478),(437,57430728741757866698653782),(441,9445818464106941358256),(448,855787295844155546),(451,7010609527555657932954),(511,1067479020399337635),(515,11806208973589176516640),(518,11806208975237772714001),(532,89070240825411),(534,127006345191602),(537,887298196832829572),(538,109412279795844),(539,950348591616016516),(540,1022406185653944452),(542,2150185509078721673959301611405318),(546,12913153249393756520478),(550,125358017388676),(553,179226167279687),(554,1031427131153162388),(555,1753287),(556,1884359),(557,7261984084060103718817456974274598),(558,72846303851786315970445446),(559,13208337187768711389231),(564,269902968788186869195566759980),(565,103366375415956),(566,923326993851793540),(569,9113493306615820222627),(570,9076622340864584392851),(571,986377388634980484),(572,1058434982672908420),(574,128657491853447),(578,128452353245149422426816524),(587,42540184510210216843025164645447368877),(588,465518653890705178656339263620),(590,100617461989524),(594,869294244891959449),(595,7121298999746791448729),(596,99517748945033),(597,1139511323186667673),(604,131956429430988),(605,123159329734800),(606,131955422757008),(610,1837518131762454546),(627,1022576860456646808565098930229),(631,122060220711062),(634,123708011389063),(635,9408825884121054503059),(650,1108007019066613958),(664,1139536614571597997),(684,14093884482798926438459),(687,12913288357382577635358),(688,1648378493627318318),(697,5192928283521803664847668568522886),(698,1008928926708973726),(699,1144037465621479582),(700,1144036915530088606),(703,3568541194861193425228125765881074310231269382),(721,87421443276936),(730,1053968771944571042),(733,66498668179745455781355556),(750,31435797993673398440861732),(754,1130529415316856980),(758,1071984270166769830),(760,1396149973036736534),(761,9076870067985174937766),(774,144296506903534699018170883200149044117508),(785,75868766168444007664091299),(793,7010587004609114628248),(807,9445872504003733758125),(810,1135039063399366828),(814,11437229051169768382483),(817,1648386740300103726),(818,100616521982053),(828,1080995317913796782),(829,1144046262788374702),(830,1144045712696983726),(836,77380661380303429066801329),(851,1715938534814793778),(893,1724994115936968829),(895,1711436585125912605),(897,4612140932570844381229),(917,1153061708313116862),(918,7674638256168789745804),(922,141304224292990),(934,247607956756579826726766428164),(935,1396185707433091110),(936,14499438098204019703812),(937,14647012050793696116740),(938,1148522913172201523),(939,1148539965200285894),(940,262472305979671133941301526556),(941,14610172612439680614406),(942,15089733908562725355524),(943,15089787958356128956422),(944,140754468954238),(945,1265547233579999257),(946,1391671665398423588),(947,3547421),(948,1860102652768829490),(949,3539048),(950,517249968874847473924858459855352206852102),(951,14462598659850004201478),(952,1769964137351897106),(953,968378386040152217),(954,71333523232275341860118673),(955,163418362088262686699541282820),(956,3252501),(957,1026941675749654732),(958,14647102120587623063570),(959,144294678971646624732074203901694396383236),(960,3350807),(961,968371786755547283),(962,3350811),(963,1044941228704391304),(964,1085497817693896828),(965,106115020202132),(966,1441187618846335024),(968,3252519),(970,124826276897700418307973175),(971,3219755),(972,2150098839976533167854894152990724),(973,1387137825644011555),(975,3350833),(977,17046683673),(978,169882935853115),(981,3547445),(982,572014331240570918),(984,3449143),(986,3547447),(987,3383611),(988,3416379),(990,3547451),(991,89070240825351),(995,1139540462862295213),(996,46850487745575044143079474),(997,22972247214591635689095172),(998,3252549),(1000,3252551),(1001,10883930309550351187974),(1002,107605761626497342771732516),(1003,33551602663466231138893870),(1004,14610298737421724516418),(1005,141304223744096),(1006,15053020595190753755202),(1007,1878068121400131634),(1008,3481959),(1009,14499618272979467206722),(1010,2251609940124814520603068091187230),(1011,1107988324952621206),(1013,125907840114851),(1015,1441221704109482016),(1016,77380661164108104548483206),(1017,3318111),(1018,89070240825423),(1020,3514721),(1021,126456052408487),(1023,3416421),(1024,3449189),(1025,63474066329023183728713826),(1026,196266785415204),(1027,3383655),(1028,3449191),(1029,89070240825416),(1030,9408924972110761877670),(1031,139103926198300),(1032,128657692524572),(1035,774708206148550700),(1036,1144003375592931454),(1037,274854729019061305799199555590),(1039,1026909785281298532),(1040,4612235511464171552818),(1041,729668911339962396),(1042,1035916984536039526),(1043,963859390498111574),(1046,3449209),(1047,810737003167514676),(1048,1148557009375518910),(1051,864780198695960640),(1052,819744202422255670),(1054,3416445),(1055,729666712316706840),(1060,3137845),(1061,2580789),(1068,1134996176338190460),(1069,1008895386771816544),(1075,8707709976289488380037),(1077,9224218816401005355167),(1079,123152349585504),(1081,77380587498735047969079340),(1084,130307496837164),(1086,1085496718316232877),(1090,38388006913682203868504096),(1096,108312365498509),(1098,4686035995256739479588),(1100,8117297056945496178820),(1108,9408947495604309090479),(1111,127557375934609),(1125,8080516166485946712196),(1127,1053962173263609884),(1137,851279843697311788),(1138,1139548708125704244),(1139,120959433859220),(1141,9076838541684244676754),(1153,16846004372),(1156,9445872513899271258322),(1167,57178296066084),(1170,14765670533),(1180,824246703410585736),(1183,9076838541684915880082),(1192,119697676230353639839383581),(1195,107602515179686554009092132),(1204,842257802781163667),(1205,41543364920463858403387307941611061410),(1206,1112493574183149722),(1207,123709756498079),(1209,9408708775686597656730),(1211,7674638256168252833925),(1213,9408708775686597656746),(1215,1148521271623344298),(1217,986391685037916307),(1219,130306222432404),(1221,14647012061241271173124),(1223,120960037585029),(1232,13758603397),(1234,1148544912666878115),(1236,869299743993495686),(1238,619026846056096037842839535750),(1240,1013416030708703366),(1242,1013405584475758726),(1244,968374537145335961),(1266,131956832239721),(1267,14362091606),(1268,1835222),(1269,15034138720),(1270,15034138776),(1271,52594619603403980974112900),(1272,1085494516071661704),(1273,99516876472392),(1274,132506520494216),(1275,1153045213423599764),(1276,23575861470594266571079686),(1277,9445818464107210006701),(1278,9445818464107209531497),(1279,3416373),(1280,127006143783075),(1281,69827377856616),(1282,3121256),(1283,68727664902248),(1284,9445818464106941522065),(1285,208915598770235),(1286,3449141),(1287,9445872513899807908021),(1288,1153060609606910177),(1289,2150158270771006118228631549427716),(1290,864796144299327633),(1291,9445872508952005615804),(1292,77076068507949713904205980),(1293,1396198901773951026),(1294,17046896766),(1295,3547457),(1296,169328482099220),(1297,3481957),(1298,4538385488073688784932),(1299,1085473624947933318),(1300,207262304305184),(1301,207262304419872),(1302,3383607),(1303,2629943),(1304,13873104597441314422960),(1305,517249968732870609721648218416342255255558),(1306,125906229543060),(1307,3121473),(1308,209461327675424),(1309,25234210844),(1310,122060220588179),(1311,169328750534676),(1312,3121461),(1313,132506655170733),(1314,72846340952459289916973204),(1315,1148539965200285846),(1316,3375208),(1317,1085495066498482340),(1318,9076622340864248823952),(1319,986391134744920196),(1320,79723787517976),(1321,1387164214124494893),(1322,2531432),(1323,1711489362825265260),(1324,208922041360492),(1325,1753240),(1326,846776247694688413),(1327,9445818439365110784153),(1328,1860053722890649650),(1329,1085464828586475654),(1330,14765203603),(1331,3121467),(1332,208923115102330),(1333,135254830145734),(1334,633898146455067160037731631249),(1335,1139548160517439645),(1336,135254830145686),(1337,100065961246871),(1338,1108016365720871078),(1339,15637184584),(1340,1391734888927805550),(1341,3383679),(1342,12617949331),(1343,135254360244374),(1344,4685765758938132119590),(1345,4612172457769041264672),(1346,139103322169492),(1347,8377244297794979301006968348926005),(1348,123709152272532),(1349,1445689568937787414),(1350,206723219251296),(1351,1108003168359571608),(1352,2150158270771006118235229424582662),(1353,14093884496543291498551),(1354,135802303979673),(1355,1004422574141300882),(1356,8560320674032709083269),(1357,238048227270692),(1358,99516071198856),(1359,206715501715493),(1360,9445818464107210014913),(1361,9335065932173430759584),(1362,74355948493304302486552710),(1363,8412440461270913384512),(1364,801725406134829203),(1365,8449631210636796018820),(1366,1148524020670529670),(1367,1603338098971279396),(1368,90716420767796),(1369,25233776741),(1370,106115422920868),(1371,1044961021792911524),(1372,9224480051571094864050),(1373,84122707058824),(1374,2629941),(1375,11878793260),(1376,869294245496012936),(1377,103366240968851),(1378,56631627382820),(1379,14765744276),(1380,999917328870326406),(1381,12617949347),(1382,70126110063690805182267524),(1383,106114751643782),(1384,99517749035161),(1385,106115154436246),(1386,1148522920890466438),(1387,105015240040582),(1388,104465886896278),(1389,9076838541684244783250),(1390,1148522920622030982),(1391,1396149973036736550),(1392,11400556267445663858724),(1393,9408965510005368823991),(1394,135252212474006),(1395,8560081979953923776648),(1396,14020912673430744506413),(1397,13208332683068834390054),(1398,10201341976),(1399,7010609527556194648214),(1400,208915598639163),(1401,57178967113760),(1402,1711437685778587693),(1403,77380107923936920323735676),(1404,1153061709319864540),(1405,139100369076397),(1406,1040457420286083208),(1407,1153060609606656197),(1408,1085495065693233288),(1409,99517413433497),(1410,1139543212379906229),(1411,2398355981898612973593),(1412,1139538264443338925),(1413,1062977070912282820),(1414,1044961019913592968),(1415,869299743725060230),(1416,1396185707433091094),(1417,8707705475438841536675),(1418,842273747243393177),(1419,1107991623756079254),(1420,127555161317512),(1421,842273746370896019),(1422,8227819882754800844862),(1423,65893984296366659362726035),(1424,57178161823764),(1425,15235514516),(1426,102816619552918),(1427,140200283398294),(1428,1396170314471628838),(1429,1245281),(1430,14765711508),(1431,119997251088368065553940484),(1432,37782916828106973113630756),(1433,9445881521098324631742),(1434,1139541013222129728),(1435,77380144655277889642823814),(1436,1148524020133937302),(1437,7121132345667374604384),(1438,9224218816401341014189),(1439,15033630816),(1440,1062977070777532579),(1441,842273746169569427),(1442,75565796681653314102141106),(1443,9335115476715791745157),(1444,1044940128723001480),(1445,1085495066498465928),(1446,1835160),(1447,208915598639155),(1448,1603340847884836900),(1449,725165861937872960),(1450,1720444882952634419),(1451,11585127269531094761514),(1452,12885696576),(1453,132503030710406),(1454,1391681012522328109),(1455,208915733127276),(1456,631423777755086811763161129138),(1457,9408979020804519690448),(1458,169328750534692),(1459,9445818456959444320401),(1460,69822587350213885338714246),(1461,115461875507333),(1462,10469777436),(1463,1085496718383685828),(1464,9335178522163913654445),(1465,3121463),(1466,1062977070778040483),(1467,1441221704109449264),(1468,175932665503806),(1469,8892344074404401520793),(1470,9371954913971772252310),(1471,1108009218089869510),(1472,9076883580983483097286),(1473,76473228902608187870642308),(1474,127558718603397),(1475,9445872513898734166197),(1476,139102919360660),(1477,125908847050957),(1478,1153027620230865041),(1479,995382389537726610),(1480,129757943210147),(1481,208915598770275),(1482,176475307679764),(1483,170427993702407),(1484,1040457419816485028),(1485,72543666586538431497871508),(1486,129757876101283),(1487,1148545463832297647),(1488,128655344099495),(1489,8892253984817319018653),(1490,135252682399907),(1491,9445872500153832145069),(1492,6494001601654664929431),(1493,1085497267938148516),(1494,9445872482560169451654),(1495,31435797993673398709297188),(1496,1062976521022226596),(1497,7933045808234182680708),(1498,139653614125158),(1499,1441187619047448601),(1500,118209782268051),(1501,1085497268072390820),(1502,125906632220845),(1503,125906699329714),(1504,138004078756021),(1505,141304223744064),(1506,139650930188414),(1507,1612349146651205702),(1508,1004422576154566802),(1509,81920596025394),(1510,16980598910),(1511,16846127300),(1512,11437373172956055093273),(1513,255045572327589054522597621764),(1514,135804786811033),(1515,120960708944025),(1516,37783433354957087979618340),(1517,16846127252),(1518,127558718038149),(1519,107764287570068),(1520,57430728755275262650908809),(1521,1387141124380139545),(1522,139102315061401),(1523,16577691844),(1524,1396146124611698710),(1525,230913347657820),(1526,842272647731773588),(1527,2398355982999265525792),(1528,1711437685778554909),(1529,1711436584387567645),(1530,10805747849),(1531,1153060605781328045),(1532,64986884071755370049175686),(1533,9445872513900143673549),(1534,9445872512250876231885),(1535,9076667379610173989008),(1536,9408924972660920434886),(1537,619044377214654560521313239220),(1538,9445881521098727104687),(1539,1720444885033271358),(1540,1387141124380196884),(1541,38388006913682204338290733),(1542,6936818041613744103564),(1543,131403183644834),(1544,9224389968582155886770),(1545,1144045712361414830),(1546,124527919740951148271951925),(1547,9076852050287862194391),(1548,837765198806908986),(1549,1153054008711561376),(1550,1148550411634647238),(1551,12215058486),(1552,1080989263283986477),(1553,9408924951217557471366),(1554,87971199090833),(1555,131957100593356),(1556,609131486839735705318500524178),(1557,5192928280801425517408258914754750),(1558,7121294495598011400220),(1559,1062975420973605028),(1560,9445872513900143796412),(1561,1107989974220161199),(1562,1108007568553484435),(1563,8449496083956478656540),(1564,1396220897979195442),(1565,77380661380310575825158317),(1566,77380661164111403284799648),(1567,887309743919513732),(1568,463042169349179571497212215443),(1569,9076825023190928900248),(1570,1711498158918287452),(1571,208915733127260),(1572,1153061708111863998),(1573,1085495068914647213),(1574,77077913394053208803385520),(1575,93700311102092267170971670),(1576,9445818463007228428464),(1577,720660063086346385),(1578,8892375604548789969060),(1579,77380144830940816776495277),(1580,1697925787183579228),(1581,9445881518900375281854),(1582,8670825501939333521581),(1583,1071986469458567338),(1584,999917328065290393),(1585,4612235508163019046932),(1586,1062977070777671843),(1587,13154549853),(1588,547232368000786663275567980689),(1589,6267839041529993332169660101484597),(1590,8855504637148823593123),(1591,1139539363417817152),(1592,9224227824150619988131),(1593,9445881521098324631615),(1594,8449410519962276364451),(1595,13208945174268498165798),(1596,77078097884011944036024486),(1597,6936768500367971164203),(1598,16980336788),(1599,8781690615065086386346),(1600,1148548761762881719),(1601,9445881507354093740192),(1602,102261628657722),(1603,9408924951217222058144),(1604,127008962543789),(1605,8191345281055680061594),(1606,279253417023684628),(1607,1008895387174584452),(1608,103366643851412),(1609,1878069770264682516),(1610,963859390900879492),(1611,12752183431),(1612,65894390214805522660679826),(1613,869299194305028256),(1614,9408924976504311513222),(1615,135254360342663),(1616,9408852908468268949664),(1617,9408902456312050704557),(1618,62642445476897851486942866028865372166),(1619,93697912953314442981335090),(1620,9408924968811890999441),(1621,1139548158436941981),(1622,56523776100114064710279313),(1623,117659959255191),(1624,106179065807071620372715647736749119029252),(1625,127554490237073),(1626,12080390196),(1627,63144577091456966753701091441725644806),(1628,1139548708125474840),(1629,1053962173263740972),(1630,1053962173263904832),(1631,2251510887994791519974630409420804),(1632,1108010317802823830),(1633,103366241132707),(1634,2875675),(1635,1053962173263806516),(1636,77380587593326033307598900),(1637,1139541013557887076),(1638,1139541013557887020),(1639,9445872508950931677341),(1640,1139543211641413805),(1641,563017030610755629),(1642,1053962173263822902),(1643,119688341966159519812812806),(1644,4685765761137155244052),(1645,11806488200064876650521),(1646,1139539913710731452),(1647,9408979025752724644060),(1648,14093884496543291547707),(1649,68626385329632782282582868442585980983),(1650,1860125193092489266),(1651,210015244730447),(1652,1720444884831445023),(1653,8892398119796603650144),(1654,141304224292960),(1655,127005875388566),(1656,1139541012483932224),(1657,1139514621720625180),(1658,141304359002208),(1659,1139514621720789020),(1660,1441205211435089949),(1661,11585104751532957933594),(1662,103366375415972),(1663,1139541008322428956),(1664,139104127590618),(1665,139104127500461),(1666,869298635421351964),(1667,9335178527112722489501),(1668,9445872513900143747292),(1669,1441205211435089945),(1670,1148542163887808695),(1671,1135035763589218428),(1672,1441187619047464985),(1673,1062975419295498403),(1674,119686534126683053747281926),(1675,564532698138107373520033136656),(1676,544755279439118144216222564484),(1677,3501383072076922303766703468608220092350824471),(1678,1139543212379906244),(1679,1157550457016320096),(1680,14093884496544365240375),(1681,1071984270166646947),(1682,9445881518900375281886),(1683,33551713343930673396203569),(1684,131953543364757),(1685,229256563998812),(1686,1148550411634393254),(1687,1040434330542137494),(1688,8892375604547783336099),(1689,9445818439364506919072),(1690,14093884498192558989367),(1691,77380661420849021597499567),(1692,7121294495048188510236),(1693,15235317908),(1694,9408924974309784903863),(1695,1148553160010948806),(1696,140202833797318),(1697,842272647731773593),(1698,118210789040281),(1699,262469585527588075253608267780),(1700,115463853326514027334344751),(1701,1153061707440677024),(1702,1153054010859167904),(1703,128657491853384),(1704,4686036000204541804589),(1705,125359091237068),(1706,123707071897753),(1707,819743653069250706),(1708,1153045214429700129),(1709,12550840493),(1710,11437553318590417379350),(1711,9334908288042853114006),(1712,9408695264887715373203),(1713,9445881521099733590183),(1714,1441205211435032607),(1715,1153060609606656188),(1716,1031423831477223558),(1717,1139543212245663908),(1718,9445872508948784300090),(1719,14765416596),(1720,1022603459960764456516045987895),(1721,1108012517295702182),(1722,8671001134076987064454),(1723,837769047567384634),(1724,8707908163813372436644),(1725,6641530511650326749316),(1726,9076761955202818662552),(1727,140754468692156),(1728,1044961021390069924),(1729,1391679361644118066),(1730,1144036915530088609),(1731,1153027620096704657),(1732,9224480048271284650147),(1733,106389051217826614904102941),(1734,1062978720246833316),(1735,9335110950025614958756),(1736,9335160516013486391474),(1737,14765711556),(1738,14430011485),(1739,74356870952116174965637269),(1740,869295345544568996),(1741,107764287570073),(1742,4686036004053637849120),(1743,574473698731881199075310239877),(1744,1044926384022159509),(1745,120960373129285),(1746,208915598630941),(1747,108202919607636519910105135),(1748,114859317003563826093137970),(1749,38388006927212796845596708),(1750,435579043897361967706576557386363226685446),(1751,980563363679120083354257047618),(1752,100615582802056),(1753,208915598680155),(1754,16577495188),(1755,106113409425558),(1756,14765162565),(1757,139101375537305),(1758,15385071003414905503812),(1759,123709152469149),(1760,14765670469),(1761,1153061709319807181),(1762,11437553318590417379366),(1763,9445881521099734106271),(1764,208915598762029),(1765,9445881521099398504607),(1766,140200014921903),(1767,9445602263833278390425),(1768,1053968771273293926),(1769,138003474841748),(1770,9076883580983483097254),(1771,9408965512754818982063),(1772,91882088771732427979923472),(1773,982954919004746136508650536964),(1774,107605761608481292780216356),(1775,128658230165701),(1776,51177326554227825285614408649511403526),(1777,5192923331760687189049746025447580),(1778,208915598762085),(1779,574473397570256385799292502148),(1780,1053965472738410592),(1781,1053962173935091798),(1782,4138077081123561902506967917707388),(1783,1139536065151557836),(1784,109413689352324),(1785,15637995687),(1786,87971199107205),(1787,621517233244493173341690298508),(1788,7646782886665987351421507783270406),(1789,1053968221651812567),(1790,9224480046622352752787),(1791,815242252465094680),(1792,124809335029911),(1793,13134568225872584187940),(1794,8117513247870625562756),(1795,11252991316006586122306),(1796,1139515171880214682),(1797,1044961019443609733),(1798,14093884496543895527471),(1799,982944340424173133789904551940),(1800,9297983254902872915992),(1801,124809335308436),(1802,9334908288042517373082),(1803,1044931882184147077),(1804,127554959843461),(1805,127555161342085),(1806,1153060609606910171),(1807,74357830061199821733396616),(1808,125358419640452),(1809,950359038251647110),(1810,116010624647302),(1811,633902378359595186578265948374),(1812,11363649245406598373396),(1813,9445881518900173562039),(1814,77380144857964064881901729),(1815,1107986125593821343),(1816,980563363679120080605477978178),(1817,66497819940297229112336524),(1818,1108016365787996323),(1819,122060220711091),(1820,1153060608667246718),(1821,135252481073327),(1822,1044926384022159492),(1823,1044941228704391320),(1824,1107991623756079270),(1825,127008962560183),(1826,1112518865903722660),(1827,131955422699664),(1828,1144042962843959422),(1829,107598235323386771469148165),(1830,8634121187518869880996),(1831,7896026206651068596369),(1832,9445872508950931939516),(1833,9445872513899740758189),(1834,8043699253277296402579),(1835,99517748904069),(1836,99517748945029),(1837,1139543212245655733),(1838,628940037776913478527738871934),(1839,1112518866104737967),(1840,1062977070777794708),(1841,1062977070777917636),(1842,8191345281055680061597),(1843,855784545118765200),(1844,66499000599488434212601996),(1845,1085497816955330684),(1846,77380661380311127191584943),(1847,138001259855996),(1848,9445881518900173955262),(1849,127008962437299),(1850,5152356035463125016166069095678084),(1851,5152341174138245890498852180754595),(1852,517250301749810843667535316035428029693958),(1853,1711436584656314445),(1854,6936818041063988297868),(1855,1085496718383685796),(1856,2580791),(1857,1148520721598955670),(1858,486445391383273517),(1859,12214607926),(1860,16107995241),(1861,139103926198368),(1862,819754649057902646),(1863,7748194942241065255946335701008450),(1864,1148557009375428796),(1865,9445881516151193452734),(1866,9445818439365111021728),(1867,1126026915805282487),(1868,170159296342070071981092706858645609037828),(1869,1085473625820594336),(1870,9408947492308190380210),(1871,1044962119425351856),(1872,1139539913710534820),(1873,14020088513045910085669),(1874,13909408013969573388314),(1875,67706782689431551839600736),(1876,9408979023553500029150),(1877,14765555733),(1878,860278798561755269),(1879,126458267099289),(1880,8523427186984063516806),(1881,75566940555442764048277682),(1882,1148518522240049296),(1883,17114783968),(1884,1085493417231163558),(1885,77380144857966264442298513),(1886,9445818464107210014865),(1887,8892371075657844719750),(1888,1153060608666984621),(1889,1053968221718749341),(1890,1053967671761666148),(1891,783712657094131845),(1892,7932883666001468752006),(1893,1053962173263577112),(1894,1040423333747884166),(1895,1153061708313092311),(1896,1026936176983048329),(1897,125358419640457),(1898,869290396399902854),(1899,1148548761561784510),(1900,8523265057399088816262),(1901,125908175495301),(1902,127006345191574),(1903,140204578537635),(1904,1157565307403640934),(1905,75566940339247988480319622),(1906,76775312806084401725612195),(1907,115460869079188),(1908,7895936133009253769302),(1909,4685765761137155276832),(1910,1153060608666992827),(1911,119686534126683053747314694),(1912,1080952981279621257),(1913,1026922973514604573),(1914,76473634730982207393046662),(1915,1012658528587207463445446500358),(1916,76473450488750592482508852),(1917,702618172557680668),(1918,1144045712696983723),(1919,707149264204234897),(1920,1139541008321970204),(1921,963869837133758550),(1922,864790645331607616),(1923,8264871014483444801632),(1924,163424407381511107640194809860),(1925,842273746572271766),(1926,53171067135856878937199985573459329030),(1927,1008905833407463520),(1928,824255500577439880),(1929,779214005940240520),(1930,1765480330611736622),(1931,968374537212338308),(1932,8744738593318530015318),(1933,9335160511064274591907),(1934,32945885226412326380421124),(1935,968374537145229460),(1936,6678464537692285845532),(1937,1603406818917769252),(1938,16107880545),(1939,117660629868608),(1940,1008895387241717856),(1941,84122707067015),(1942,7895936130809961939030),(1943,824258247879975048),(1944,76775866375043098162421923),(1945,12148162713),(1946,12282405017),(1947,1387164214124453908),(1948,702597280158711836),(1949,17046683745),(1950,107599010100150317097787460),(1951,125358419779732),(1952,837769594772398143),(1953,1153060608197222573),(1954,139100771754132),(1955,15302434957),(1956,69823841719803698333499526),(1957,4686035998006323896349),(1958,11437481259347111985199),(1959,2398355982999265476628),(1960,619035913036677177452637946002),(1961,1139539363954925765),(1962,8377167543998582427814083550437426),(1963,9335160513813053661347),(1964,131953543389330),(1965,8301890619914446938246),(1966,99516876472364),(1967,1112519965415366822),(1968,1031424381300129846),(1969,99516809420947),(1970,1112518865903722669),(1971,864794494696104000),(1972,84122707067013),(1973,16912449633),(1974,99517748945042),(1975,8264988121267560398944),(1976,6973553838894898053144),(1977,9445872513899808170189),(1978,8412530533263460368412),(1979,1135006622973837436),(1980,9334867736951085662266),(1981,139103724937389),(1982,1139543212245655748),(1983,1044935730676400291),(1984,1603340847951945795),(1985,1324114368627302439),(1986,6369444227231715122961091739967534),(1987,797232252404760710),(1988,1139548708125507612),(1989,9335183037310560976968),(1990,2150187984958800258229001829802018),(1991,1153060609002528941),(1992,968374536876777616),(1993,169328347611155),(1994,792724804889419921),(1995,115463853326514027334213663),(1996,139101174407331),(1997,869278850789572753),(1998,6936791009019051409436),(1999,846776245681274924),(2000,619044377214654560520776073350),(2001,15301681255),(2002,1031423832416788613),(2003,815240603197677592),(2004,1026936174030258313),(2005,995398333597196435),(2006,130306893562061),(2007,9335183037310560305176),(2008,729669461498568728),(2009,128658230182036),(2010,1080952981279645842),(2011,68916889172723393220526228),(2012,1053968221651812562),(2013,138004079018171),(2014,579425157506248653244644606086),(2015,51176616607985627868176104138421092356),(2016,887299847174111366),(2017,125908846583941),(2018,9335178533710396661980),(2019,68916040527927558104449156),(2020,8117513237424929677446),(2021,1013425375752200326),(2022,6678451023594399088668),(2023,990907378890457222),(2024,312048047639877472635784502929553055245382971746729988),(2025,125359090729101),(2026,1008895387510153312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f427ebc4cb1c41 0x3f460ff82070406 0x211c3ad87ab0191 0x136a7eccaf505ca) (w 0x31c7a74fc99f92 0x31c6464f4f835a 0x2dfc55c8dfa9fb7 0x31c66c4dfb898e)) (q (w 0x1dc43f64fdd835a 0x16942ef4771888a 0x1ba46ef45a58c16 0x3f8632185ce9fbf) (w 0x345252ec39714b9 0x287c3d5840f0192 0x2bd410188471fb2 0x36aa1e7c3cf07a2))) (q (q (w 0x287c6884fe38406 0x302c42382e31fb2 0x2ae2605caf50406 0x12dc2ca4d118dce) (w 0x18c431587dc9fb3 0x372424187589fcb 0x29727f3cb5f188e 0x14246934a5d863e)) (q (w 0x349e5af8c470906 0xc341e68f551829 0x3fa60fc833a982b 0x3a2a7f5c32d0869) (w 0x1b747dc4fed8db6 0x3f3a7dcc6b30db6 0xd3a7f7c6b70b62 0xf3c6054ff1969e)))) (q (q (q (w 0x302e35285c6879f 0x3ca7e5cf571f95 0xd341a782330462 0x18bc2fe8a0681e7) (w 0x10b44cb4ff38d9e 0x54a7fac5f70bfa 0x3844658d5f0206 0x3d147048ac31596)) (q (w 0x12ae64b84ab0732 0x38260068005107d 0x1c427fbcc770d2d 0x3847a24faf9f5e) (w 0x380a7bccf791276 0x2d7a148c2910526 0x7ec19a4ff98b7a 0x3f127fdc7531316))) (q (q (w 0x28fa7fec6dd0a6e 0x285a6c1c30f1b06 0x3df4302864f076a 0x193e39e86411cb6) (w 0x285e71980631ca9 0x5d4031805b1bd9 0xb1c38b4ded82f2 0x8e611c81f69c67)) (q (w 0x2d5a72ac6410e15 0x26ca138c31b04e2 0x381a18dcce70d9e 0x381e4fc82e710da) (w 0x396e4b8887f1521 0x1b0c6408b61152d 0x320610c834696c3 0x327254bc51f152d))))) (q (q (q (q (w 0x1cdc39487270ada 0x396e4cf8e5a993b 0x152646d85491399 0x3e8623e80131f41) (w 0x3ffe30f82d70cf1 0x154e323855315f1 0x266a2dac5b50d79 0x8142e150018bfa)) (q (w 0x250c1e08928a007 0x333e3988ccea00b 0x2c2a803c647119d 0xd0257fcaff0c9a) (w 0x1bca1a0c31d0432 0xfc41b14a399472 0x402e2b88728a013 0xfea6c1c6d51b05))) (q (q (w 0x18dc4e9500d8326 0x272a807cd011996 0x2462808cde90c6e 0x3dca809c30d061e) (w 0x2b7464e4f738c8e 0x86c01950158d86 0x15bc278404d809a 0x18dc47a5017899a)) (q (w 0xa666cd03199a 0x2540ba40038632 0x28b450d501982f2 0x406e1ff85d49437) (w 0xe145a281111abd 0x81c6ed4111864a 0x102c51785f0968b 0x357e1018e02945f)))) (q (q (q (w 0x376e19b80c31ff5 0x3d266fc6d919bd 0x262c6ed4e038406 0x1f643698dae9bb7) (w 0x407610882629b5f 0x28fa80fc0a103b5 0x34b2810caf11482 0x377c7f04d2d8486)) (q (w 0x2fcc51b8cf89fc3 0x3e1c13150238782 0x31c5104f879966 0x409e59185d0a04b) (w 0x28ba814c55f0b05 0x10e46f3502b8782 0x36326f3c21d17ba 0x3b0c26d4d8d8c7a))) (q (q (w 0x14f47344ec389ba 0x5ec43580869cd3 0x11242a7804d11ce 0x86c02f8e7d000a) (w 0x2e1423b502d8736 0x3d72817c6b90652 0x14ec681503194fa 0x340e1ce8ec10e1a)) (q (w 0x1a7a639c6e518e5 0x3b3440650338c86 0x164c0c88459096e 0x34fc6928c171906) (w 0x131c52386c1193e 0x179c33c480d8ad2 0x1c9435e83f30c36 0x1b04372831f1666)))))) (q (q (q (q (q (w 0x64480f45e78ad2 0x131c5238c830b26 0xb740434ecd8ad2 0x2ccc3928a15033a) (w 0x179c7668c170dc2 0x1b0464f8d3f1b7e 0x179e2b484c7148e 0x25244898c73145d)) (q (w 0x131c52380f1125e 0x2cce20185e70ad2 0x6b4641854511b1 0x40ac4894c17834a) (w 0x3c460b8b33125e 0x179c2b484c7148e 0x179e40681170806 0x2342599c11714b5))) (q (q (w 0xb8c2044c1789fe 0xf045e84c738792 0x179c5994bd1862a 0x376c10080c88bcf) (w 0x320e08b8b4c8193 0x4645ca45e78bce 0x3232517ca2f0816 0x28be517811b023a)) (q (w 0x1cdc5cac5051331 0x36fa2f3c5e71906 0x2ee422b4c9f898e 0x34fe18e83629773) (w 0x114622885fb0bc5 0x36fe0ea8ed502f9 0x37326edc18b0be1 0x7644d890150d6a)))) (q (q (q (w 0x9aa4d8c303190e 0x407e1108ecd8c0a 0x102415c829313f1 0x1edc50f836f02fe) (w 0x1b2c5038829106a 0x11ec2da42938daa 0x148a28ec5750a3a 0xc7472b45b58dc6)) (q (w 0x8ac10b8436a057 0x3cae0208f2aa06b 0x367a08ac115025d 0x358c1304d9f804a) (w 0x40c467e4d6385e2 0x166c2928b1ca063 0x315a58ec4b70b3a 0x8ec7894c578c0a))) (q (q (w 0x40e62a184d8a06f 0x40ee237847b0cb5 0x254a81ec6df0e19 0x13fc4ac503f8a0a) (w 0x40fe81f88a4a083 0x180c63cc6bf18f1 0x41162fe8952a087 0xb0c38b50478d96)) (q (w 0x2572161c3d506de 0x140c45243d5a08e 0x41261428382a08f 0x1eac4008c0b0669) (w 0x18bc57a88471082 0x28d618e8a349817 0x22e2709ce130ba9 0x1594754504b8106))))) (q (q (q (q (w 0x41360d8840e9d53 0x19f2827c30f14a5 0xedc1bd8375193a 0xabc15a861f05ae) (w 0x1a5c25b8e451122 0x191462b860518aa 0x226a1bdc21d05f2 0xe4c776461f94ba)) (q (w 0xdc40c4871894bb 0x1694234418987ae 0xf5e37986f50906 0x3d7a2d2c6c32011) (w 0x17d445c8dd50cce 0x327629a85411d96 0x2282776c5fd1155 0x1eac3738a211d2e))) (q (q (w 0x1bd481088471146 0x134c76588bb0d9e 0x149429a85430a82 0x115c7214f5f8182) (w 0x1b1c7dd86bd098e 0xcdc45088a30616 0x40262d48a21147e 0x3eec38c83c71145)) (q (w 0x2b2435e85570d9a 0x132c0598a5b0d8a 0x17d45c280ef016e 0x27fc53d882b0d96) (w 0x21547af90090f42 0x16a406081590662 0x3ee46844f5f969a 0x22ec39e85432013)))) (q (q (q (w 0x17f445c88b5182a 0x2d3442a84c71156 0xcd260ac5f51142 0x3fe63d0883b1ff2) (w 0x30563658c1514b5 0x3fbc776904b1169 0x412e5a688550a86 0x3f3c2cb86811c69)) (q (w 0x367429a8563034a 0x39fc31386431d96 0x131c45c82211776 0x2d3442a8a5b0d8a) (w 0x22d26cec8bb0bea 0x412c6ce90519dda 0x22843658c15113e 0x1af41908fce982b))) (q (q (w 0x227a6cec6c5098e 0x2a147ab8fa70286 0x1b1445688a710a6 0x20a42638d711146) (w 0xf3452d8b4d182a 0x3292825c8551142 0x2b240788353058e 0x1b3c60387170aae)) (q (w 0x13ec263904b1176 0x28b453d88ab14b6 0x22841e68c151052 0x15ec42a88ad10a6) (w 0x349c2044c15969a 0x287c41e8c070e2e 0x20a441a882b14f6 0x389426d4ca58d9e))))))) (q (q (q (q (q (q (w 0x69c40d4d2790aa 0x102420582bf011e 0x3b2c4238609143e 0x149429a85410dea) (w 0x197c6918fa71a4e 0x1b3c60a88ad10a6 0x176465286cb0bea 0x3d7240dcb4d114e)) (q (w 0x28cc121826301b2 0x69c292852f1a4e 0x102c6d28c4705c2 0x213450f883d0812) (w 0x17d440d871710a2 0x229c4298ca50d96 0x1b3c60a85d9115a 0x206c1df842c9037))) (q (q (w 0x349a40dcc15063a 0x206c44d80eb0a8a 0x131c52d481b969a 0x16a47dd86bd1a4f) (w 0x2274574904b916a 0x227c36388551eb6 0x20ac41e88350f56 0xf1c4518325077e)) (q (w 0x2d3445d881b194a 0x3d6e60a88a70bb2 0x81c0ff877f1fa1 0x412c41e8cb71bca) (w 0xc947ad889b1b4a 0xf1c62388a30906 0x20ac65287ab107a 0x214c3658a07106a)))) (q (q (q (w 0x1b1c2ec88ad114e 0x206c44f86cf182a 0x349c26d4f5b9176 0x1f627afcf5f1a4f) (w 0x16f4314862d019a 0x3043528956819b 0x41424abc33b066a 0x22ec40d889f1ebe)) (q (w 0xa2c0fb481b9eb6 0x19bc1088fbb1486 0x22e445a8e970cce 0x22ac52d85fd098e) (w 0x3ec419385b11c6a 0x3d6c12185f50d8e 0x206e40d889b182a 0x17f42638e971169))) (q (q (w 0x2f6c7afc8ab14b6 0x206e60a8f5b1036 0x20b436582431939 0x206c29286f51082) (w 0x30545a688bb0d9e 0x17f47dc88b49037 0x150c60a88ab1ebe 0x2d5264ecb4d1036)) (q (w 0xdac2ab8337077e 0x20fc44f80b3147a 0x30426388551c0a 0x3c6c77280ee86d7) (w 0x1c4c1b580110b62 0x29ec36385d90806 0x1b2c41a87ab1052 0x22ac27d8243193a))))) (q (q (q (q (w 0x30546c98c3f150a 0x150c52d84c7124a 0xdae42a881b169a 0x3f2c44f8a3f1145) (w 0x2a14060836b193e 0x1b1c42a8a5b098e 0x20d43d5881b182a 0xdae5a68c9d0d96)) (q (w 0x1af240dc1771139 0xf1c65248558dce 0x1b4431486f0982b 0x327e0128114993b) (w 0x294a772c6e71fbd 0x39fc7614a419482 0x288407a80c103f2 0x3c6e1cb88c69d87))) (q (q (w 0xce205ac0b50709 0x1b5c6904ae195c2 0x35c61e98d709a43 0x2cc451286a517b1) (w 0x2cc63568fa0944b 0x13625eccc7d09b6 0x2c0098433086e 0x193423ec47d002a)) (q (w 0x3d7e07b8fda9eb7 0x34da7e5ca970701 0x404c19a4d378dc2 0x4840598d569fa3) (w 0x3f6e3028b089aaf 0x1c5c05481e3197d 0xf4c588874f16ae 0x1e6265fc2c30036)))) (q (q (q (w 0x1c5c30881e50156 0xb0c00d8b5706e2 0xdae1b588b68f33 0x5e46f6805f149d) (w 0x10f479e4ded8292 0x130e26184c11a8e 0x388426e8007193d 0x1f7c72584c2993f)) (q (w 0x122425d44c38ffe 0x3cf60e984269c97 0x2d5c09b81391961 0x26a2658c6d706e2) (w 0x3f7e213841f03a6 0x412e209835d0259 0x4146267810109e5 0x414e3018e9f0859))) (q (q (w 0x415618786d714c1 0x5f25e4c51f1791 0x13342768b7f0ade 0x20ac0628c92899b) (w 0x81c0ff86cb0416 0x1bd43688da50b7a 0x2ec25bfc6f90c5e 0x142c5304bb18b52)) (q (w 0x1bcc24187590b72 0x1b541878af11bca 0x415e415883d1052 0x2a22061c0c31f25) (w 0xc0794a89898e 0x28b43ff85c1003e 0xa7c36588291056 0x50a001c5f70b42)))))) (q (q (q (q (q (w 0x14144cb40f3879a 0x3e4e28587de8287 0x276a82cc501132d 0x27740be86cf0a86) (w 0x132c80d8436a0b7 0xffc689501b8d6e 0x18d4321800a87ff 0x3a842648f5aa0bb)) (q (w 0x3742750c4d91a26 0x136a7adc6e90dce 0x145c3d58a3f0182 0x185c3798dd1108e) (w 0x417e36686b30c4e 0x14942828a65116d 0x3f04506884115e2 0x17440fc8211066a))) (q (q (w 0x1ac4446905f0b9e 0x276418789970c0a 0x27643028fe0a0bf 0x1ac482f846f08e2) (w 0x1ac47f089d8a0bf 0x418430289d8a0c3 0x251c37486e71eb6 0x14945e7505fa0be)) (q (w 0x1b2c415883d0dea 0x37dc7e34bcf8d9a 0x124c2248ddd03f2 0x23cc17c8bcf0876) (w 0x18bc3d587ff13b2 0x281c41a882b0c4e 0x274436685f50d96 0x1c7477e4bcfa0be)))) (q (q (q (w 0x7e434f86991f8e 0x1ffc4798ddd05f2 0x20d4415862f0f56 0x265c2fe86cb140e) (w 0x10ec24884870892 0x11c482f89d10d9a 0x37de2fe86ca8e3b 0x2f3c4ec871d09b1)) (q (w 0x1c7636f89db0d66 0x20325e7c73d13b1 0x299c379480d8e6e 0x1f4c7c14a6786e2) (w 0xdbc0bf82bb011e 0x1ef43c6840b069a 0xf0418a8a1f0f6a 0x6e46d28a328fa7))) (q (q (w 0x46c0c0858113f2 0x1e3420582bb011e 0x1b5437986f50906 0xf0418a834d069e) (w 0x7a43078f8c8237 0xdc41b7850f0582 0xd3408d87c10f6e 0x1bd424183c1062a)) (q (w 0x1b543e988470de6 0x16040ae875883d3 0xdbc205850f0c1e 0x28b43dc87c106e2) (w 0x1bcc24181e90f5e 0xc543e988470dea 0x20d2160c6d50782 0xb0277ec6d50fa6))))) (q (q (q (q (w 0x3e0e4d5897d1116 0x2f546aa8bdb1bf5 0x22dc4df89d101be 0x265c28284fb0bfa) (w 0x265a6aac54508b2 0x25f42348dfb8bfa 0x8545a04f8d9356 0x2d067e18a65104a)) (q (w 0x2d044e88de51f19 0x120c3138a3311e6 0x369437a86f30a4a 0x17d44d5897d1116) (w 0x265a7c6c1a70d9e 0x119c222906189f6 0x1d7c3fb881d0ac2 0x29ec6038717057e))) (q (q (w 0x26ac4458f8d1076 0x10140d381af0d9e 0x1c4c201817d0af6 0xc947fa89d088cf) (w 0x2d063228b408fef 0xc9c11d8f951d69 0x50c79a88b69f1b 0x132426a901a9f2b)) (q (w 0x3fd60a188b689ab 0x14d46ef501b81ca 0x2b3a831c4db09ba 0x4196213842107ca) (w 0x419e25586df0221 0xa2614c82cb0511 0x87c14cc0ed0691 0x41a653e8acb104a)))) (q (q (q (w 0x107a835c6c10e4d 0xf844ee506d85de 0x41be36a86cf128e 0x41c636e86db1ba1) (w 0x2bd2839c5371ba1 0x1b541e987951076 0x2ab43448424a0eb 0x1a263a1859b096e)) (q (w 0x210c21f84af0909 0x207462387530ebe 0x14bc02a8631102a 0x9cc09c87d70ac2) (w 0x2d5c13883710586 0x2a8202ac6d50e2e 0x1edc41d86f30c4e 0x156c2ae865f00aa))) (q (q (w 0x25f44458c070e2e 0x1564cb86d51356 0x31940728e251f9d 0x1bcc37a86270a4a) (w 0x223402a884d107a 0x50c45b86d5062a 0x274430283d30e86 0x23cc82c89c920ea)) (q (w 0x235c1d289db0742 0x41a41c689470746 0x32a202acf95125a 0x109455684b718d2) (w 0x75c344856d144e 0x22dc82c89c90e86 0x41a41d183a10286 0x15602a89dd111a)))))))) (q (q (q (q (q (q (q (w 0x1f92138c5690d11 0x301c38b82730276 0x2d5c0c482c306e2 0x10fe36a87b714f6) (w 0x1bd4242c52517ad 0x27741e9843f1076 0x75c02a89bf04e2 0x50c45b90591392)) (q (w 0x23cc1d188d7111a 0x3e5449683150742 0x251c1d289db0daa 0x1564ec9069071a) (w 0x1bc20a1c6d71525 0x3db2138c6d30a4e 0x12be53284db0d76 0x13fc45b455d8a86))) (q (q (w 0x276c54289bf0aba 0x257c7ca892d1f06 0x12ba02ad01b00aa 0x1544e444af81ca) (w 0x2be202ac94720b2 0xefc1a7455d8e62 0x3ccc28288b68ac3 0x15602a831f132e)) (q (w 0x2722344c31f1e65 0x2fac2e747e5979e 0x38c19d8aab141a 0x7e444a481d8182) (w 0x22de11d901c9087 0x3ad2549c04f1c15 0x1b0c5c68ed51152 0x2fae1818739190e)))) (q (q (q (w 0xa8e15180290459 0x1b2a643cfab02e9 0x1e52705c8291ff2 0xeac6e74f9587a6) (w 0x1b0455685729b9f 0xc1e18389a88ae7 0x109a70ac1451c29 0x26a2183c421060e)) (q (w 0x3fe6213842105f6 0x2e9280dcb450fb1 0x13c028882515ba 0x346280ec6c3111a) (w 0xecc5374d198292 0x40741948eb4a0d3 0xea4729501d80a2 0x41de26b81329ca7))) (q (q (w 0x32fa3ccc6d70f31 0x41cc38650798dae 0x27241d48e53174e 0xf1c3cc5073a0b2) (w 0x41f6649882aa0f7 0x41cc1d48ba720e1 0x2e9e82c89c90e82 0x3362839c2dd0cf9)) (q (w 0x2f6c6a680c1034a 0x1cf4324870920e2 0x41644e4854313b2 0x41fe47980551222) (w 0x2842736c2ed1cd9 0x272439986d90c92 0x41fc4ee88f320b2 0x26d42cc473393b2))))) (q (q (q (q (w 0x159475486710d06 0x356438c4ea98a6e 0x277436b83c71dd6 0x80c3d08a7b1d52) (w 0x37444e88537209e 0x223431b86410c8e 0x1ccc7fa90591392 0x356602a8911128e)) (q (w 0x27444f28a55209d 0x2762754c0551222 0x28444e44d599ab2 0x151c7dc507fa0b2) (w 0x41644e4907f20e2 0x27fc4158df6a0ff 0x1ccc83f89d1209e 0x265c02a8911128e))) (q (q (w 0x41643f24d599ab2 0x150c5ea8de28fcb 0xa3c3f28d590d52 0x272402a89470e66) (w 0x1cce2018ff520b2 0x37443f2c4c91211 0x150c7b98fc50c6e 0x41644e486df1422)) (q (w 0x27245e789d90e66 0x7545b34733a0b2 0x37ec1bd89d09423 0x41644e48055111a) (w 0x1b2c1bdc7330806 0xefc56a89dd194a 0x1ccc4ed897d111a 0x41644e48ff51422)))) (q (q (q (w 0x2c7c5c7838096cf 0x26d40e1853504f2 0x20925e7c59b0b26 0xe0435d80bd124a) (w 0x26d42c782790706 0x3fd482c89c9111a 0x3a4c82d4bd598e2 0x149429a86f51ba2)) (q (w 0x20ac41e8bd50b2e 0x2d9c5e7837b0d96 0x1ccc4ed8403111a 0x3fd482c89c913b2) (w 0x9f47e54b679eb6 0x21a5e7cdd1163e 0x2f3c4b7851f070e 0xe1e82c89c9111a))) (q (q (w 0xefc56a8ca513b9 0x12dc1bd86cb070e 0x1ccc4ed897d111a 0x2d9c82c89c913b2) (w 0xb746528a3086f7 0x223456a808713ba 0xefc39989db12fa 0x277482d8b1c92df)) (q (w 0x167429a8dd11876 0x684531896f03aa 0x1ccc4ed888d077e 0x3fd482c89c90806) (w 0x14d40ea859c92df 0xdec4b78bcf070e 0x41644e489d916ce 0x2494527437b9fea)))))) (q (q (q (q (q (w 0x2f3c28f851b070a 0x27242c38f5b111a 0x10221c3c37b20b2 0x287c233c40b08ce) (w 0x329460386cb10a2 0xe1c1df872113ba 0x235c7fa897d0aae 0xe1e1bd873313b6)) (q (w 0x329436584671fe9 0x119e39989db12fa 0x182c29780cd08d1 0x1c5c6d28c4716be) (w 0x1f0c53d89ff107a 0x329436584670f82 0x25f444589dd0d9e 0x276c02a89111356))) (q (q (w 0x272477080cd8e66 0x146e1df828f20b2 0x1c8682c8ee11391 0x53c29a8fd9010d) (w 0x31741c289b51ba2 0xf344968325167a 0x1c844ee8747019a 0x3d6c1bd83870a36)) (q (w 0x3fd482c89c9111a 0xa3c46b87330806 0x3f0c5328824829f 0x38c4c7437b9fea) (w 0x26d46298086870f 0xe0c1c282790172 0x209406980fd065a 0x150438e8c71070e)))) (q (q (q (w 0x272402a8911111a 0x32821c3cff520b2 0x12ce56a81d50966 0x1b2c4ec864b13f9) (w 0x12cc4ee9073194a 0xe1c1df85410a36 0x25f4446814f08e2 0x276c7fa90591392)) (q (w 0xdea0a7c8d70e66 0x274429286271722 0x20f457a8c4716be 0x119c36587c30bea) (w 0x1ccc4ed897d194a 0x75465489d8870f 0x119e82c89c91fea 0x19a430286350d2d))) (q (q (w 0x27444ec8737060a 0x276c82c89c90e06 0x374402a89110e66 0x14942a085350967) (w 0x2b54496830d08ce 0xefc1c389dd07e2 0x244482c89c9111a 0x18d4615446780aa)) (q (w 0x1c7639b86690c0a 0x1c7473f884313b9 0x1c0c4e889d90c0a 0x14d46e88525061a) (w 0x244482c89c90a82 0x1c7639989db00aa 0x17d43fb8b851049 0x210441686cb1636))))) (q (q (q (q (w 0x272469e89dd188e 0x1ccc4ed8ff520b2 0xa1431089b513b2 0x24b419283830506) (w 0x14d47ad8dd10e3a 0x272444685250a82 0xa0e2338ff520b2 0x80c31787f71449)) (q (w 0x276c02a891113a2 0x1a342e842858e66 0x2d843a346218d22 0x165c2ca86211ffe) (w 0x7b413f8a97136a 0xe0c1c28a650b5a 0xc94142905f06f6 0x100c39989db111a))) (q (q (w 0x119c7fa90591392 0x235c0a788f30506 0x1652142c0551222 0x2a5c4da85970c42) (w 0xe0c1c281ed04fe 0xdec532832b0b5a 0x1ccc4ed888d20be 0x119c7fa90591392)) (q (w 0xa0c4ec80551222 0x7b646b814f11e6 0x27441018dfb123d 0x2444142892d03da) (w 0x53e0a788f300aa 0x441958a970709 0xe041968a9683db 0x1ca40f68c0f0706)))) (q (q (q (w 0x26fa0f6c6e50e4e 0xa0e7fa877320c2 0x2dfc0ff852f1425 0x288407a80cb018a) (w 0x1b2a142cde51b4a 0x27fc415837b9bf6 0x26ac4be888b050a 0x1ccc4ed80551222)) (q (w 0x2104416837a88cf 0x1ae4759437b88ce 0x30bc72285d10a6a 0x191482f8c551682) (w 0xdec4e8821d0c0a 0x276c7fa90591392 0xdee02a89110e66 0x235c4ec8283125a))) (q (q (w 0x1ccc02a814f077a 0xdec4ec42838806 0x1ccc02a83bd11ae 0x27621bdc14f0806) (w 0x21c367851b163a 0xfb41f789dd136a 0xefc1bd892d07e2 0x235c0a783bd0506)) (q (w 0x3fd482c89c9111a 0x15439989db0806 0xa0e27d89be829f 0x3fd406f89971512) (w 0x53e0a790591392 0x235a1bdc2031815 0xe1c233c6cb1aaa 0x27244be83c7182a))))))) (q (q (q (q (q (q (w 0x251c39989db20b2 0x14942594387829e 0x7546548d4d1a96 0x417c4ec8737202a) (w 0x27244468f83125a 0x24441878ff520b2 0x276c0a7894700aa 0xe1e1c389dd0e66)) (q (w 0xe1c4e88b5d209d 0x251c36a80551222 0xe1e39989db029e 0x2d940ff85b90985) (w 0x20ac31489bf0f56 0x1b2c5038eaf106a 0x222c7c185fd125a 0x24441878ff51356))) (q (q (w 0x53c4a386d500aa 0x12ce4cb873313b6 0xe1c47989f513b1 0x119a259c4b313a2) (w 0x27741e38c15019a 0x3e0c49684b3203a 0x3fd482c89c912fa 0x53c4a3873313b6)) (q (w 0xc044d440cd870e 0x53e1c98fdf0842 0x3abc58785791421 0x109444689b107ca) (w 0x3fd40eb87430606 0x3344af90591392 0xe1c510892c870f 0x41bc37a88470f56)))) (q (q (q (w 0x3fd40eb8303084a 0x1d0c02a891113b6 0x1494066895f13b2 0x30482c89c90a6a) (w 0x1bd45b985f088cf 0x24b41df906f01e2 0xc0c1c38425025a 0x75c292853508ce)) (q (w 0x15448889db1fea 0x41644e489d90e86 0x418a1c3c0cd12be 0x3040fc85f51cfe) (w 0xcd436589d1098e 0x20a470589bf1442 0x27743ca84fb0f42 0x2ab449689472026))) (q (q (w 0xefc8378b0f1352 0x276c4468303084a 0x2dec25b80551222 0x75c3a18387132e) (w 0x41644e480cd12be 0xa0a02ac9d91fea 0x41644e485431b26 0x158c141438780aa)) (q (w 0x1134384863b1bbe 0x2a8c1c3848720e2 0x1d040eb85430b2e 0x2724066895f00aa) (w 0x265c7fa80e320b2 0xe4c75489468507 0x1c2438686370c76 0x31f45ed89f71ba2))))) (q (q (q (q (w 0x150c5d388f30506 0x1543a08ff503ae 0x41644e480cd12be 0x33627d887680ab) (w 0x3c002800d1929 0x33606688808507 0x1f9a1c3c8630d92 0x29fa233c0410086)) (q (w 0x119a259c041008a 0x1f403a8c19070e 0x33203ac86300fe 0x13e459d43878966) (w 0x2204141803f0082 0xfe43183870d92 0x1f401f83fd192d 0x1d41b683870d86))) (q (q (w 0x3caa01fc86300fe 0x1b146b9404181ca 0x13ec44688891102 0x10c43b85fb0bfa) (w 0x140443b4043808a 0x3504066407590b6 0x10c36580f31032 0x3442f84f5106e)) (q (w 0x21ec01a800f000a 0x10401f804510e2 0x38242828876806b 0x2c8201ac00f006a) (w 0xd403a403f861a 0x160078005001a 0x3614f801f0b81 0x3142007c1810815)))) (q (q (q (w 0x18d434a40358606 0x294c10187648083 0x17fc02a4043861a 0x1d64f88054808b) (w 0x181a03ec5d908b1 0x176433e407f8bb2 0x3ce2d48054819b 0x152141c5af00a9)) (q (w 0x17644f243878cda 0x119e2f4805488b3 0x152259c5ef00a9 0x17b402a44c38bd6) (w 0x9362ec824c89eb 0x1fea28dc5d90cf1 0x1b1c02a45a98bb2 0x17a630080548b5f))) (q (q (w 0x1522f5c60300a9 0x1afc02a45ed8d8a 0x90e12180548bdf 0x1522d8c5b100a9) (w 0x19cc02a45ff8cce 0x180e33b80548c03 0x152303c66f00a9 0x90402a423d847a)) (q (w 0x92e12580548483 0x152123c24700a9 0x2e7402a46219732 0x19b660080548ccf) (w 0x152337cb9f00a9 0x348c02a467398fe 0x19e662680548cef 0x15233ecb6900a9)))))) (q (q (q (q (q (w 0x372c02a468d983a 0x1b1668e80548d7f 0x152363c83100a9 0x375402a471d9776) (w 0x117622e80548e43 0x152399cc0500a9 0x35cc02a474195b6 0x1d9650080548e8f)) (q (w 0x1523b9c87d00a9 0x269402a479591d6 0x1fde49f80548fcf 0x1522f9c5f300a9) (w 0x92402a47fb9d62 0x209664480548493 0x152418cae300a9 0x2c2c02a48439d2e))) (q (q (w 0x218e624805490bf 0x152438cedd00a9 0x290c02a48779d7e 0x21f64fd805490f7) (w 0x152440ce9f00a9 0x39cc02a48899946 0x223653a80549117 0x15246bced900a9)) (q (w 0x34bc02a48eb9b22 0x244657e805491e7 0x152496cb0500a9 0x3dec02a493f9eae) (w 0x257e7218054928f 0x152216c42d00a9 0x3d2402a496f99de 0x263e71a805492fb)))) (q (q (q (w 0x1524cbcc6b00a9 0x3fbc02a49a59702 0x26c667180549357 0x1524dacaff00a9) (w 0x17646cf49bf9a5a 0x274663c80549393 0x1524ecd04300a9 0x367402a49dba0a6)) (q (w 0x1565d8805493bb 0x3ffa28ec5d90a39 0x17640fa49e58bb2 0x17662ec907283eb) (w 0x27c633883e90e55 0x10cc21b9039191d 0x30a427949f7800a 0x12ce12184b293f7))) (q (q (w 0x27da4fec5eb0b5e 0x3a2c23e49f7822e 0x40f2508c57b1403 0x14144054a318732) (w 0x1c4c508817c9487 0x100c236847708f2 0x28460028a43107e 0x3f9253ac1691235)) (q (w 0x1bcc5788ea50a1e 0x2a26415883d0daa 0x22e254bc23d09e9 0x3147fd4aa38a06) (w 0x3d451089510402 0x20d441587ab107a 0x2b8e27d899895b7 0x14044cc4afd9382))))) (q (q (q (q (w 0x2b3e0028ace95ff 0x21a4f7c00513dd 0x145554087800a 0x26a600289a89557) (w 0x289a4d6c0051359 0x145314a27800a 0x2a960028aa494c7 0x2b52556c0051559)) (q (w 0x1456e4ad5800a 0x2b5e0028ad695bb 0x2b22582c005161d 0x142364ac9800a) (w 0x10de002843688db 0x11da23cc00508f1 0x1421c4477800a 0x10ce00284328873))) (q (q (w 0x293a175c00505d5 0x144654a4f800a 0x2c2e0028b369197 0x2d6a587c0051ad1) (w 0x1433e4b1d800a 0x1fc600287f08cfb 0x30fa59bc0051ae9 0x1422e4b3b800a)) (q (w 0x2d060028bf888bb 0x388a5adc0051c09 0x141b44b5d800a 0x2d9e0028c2286d3) (w 0xa325b4c0051ce9 0x14771428d800a 0x1fee00287fa96e7 0x3b2243bc00510ed)))) (q (q (q (w 0x1476a4b7b800a 0x235e00288d696ff 0x22625c0c0051de9 0x147124899800a) (w 0x2e760028f549733 0x3f3a4bec00512f9 0x147de4b9f800a 0x26ae00289aa974f)) (q (w 0x40ba5d8c0051f91 0x147c34bbb800a 0x2f560028de6979f 0x3f025fcc0051fbd) (w 0x146b84c01800a 0x6ee00281ba980b 0x37b24eec00513b9 0x1481a4c0b800a))) (q (q (w 0x30760028dbe9833 0x207226ac00509a9 0x145f5481d800a 0x15ce002857297d7) (w 0x3fe2183c005060d 0x140a74c23800a 0x2eb60028bac829f 0x22e2002c00520c9)) (q (w 0x14ec6134c29972a 0x14046764c2b8a9a 0x33b42a1903c985f 0xcb400b4c3f9396) (w 0x17b435e4c498656 0x2bfc61f4c4d898e 0xa3c32a4c3f92c2 0x314624a8fac8cab))))))))) (q (q (q (q (q (q (q (q (w 0x4413d81771ea1 0x31ae180872c98a7 0x8e6195827f0471 0x308c5fc81c105d5) (w 0x64404f808698f3 0x15fa166c421059a 0x40c043400f801e 0xd82644cec718ff)) (q (w 0x105c5678c8f8206 0x2fae1f38bea882f 0x2c1264bcb050849 0x2fe2650c9db00a2) (w 0xf8c5bf4ca38726 0x4c2654cb0b083e 0x33be5bf8ce380a2 0x323407883e9155a))) (q (q (w 0x17dc33c4d1d877e 0x2b741fd46798bea 0x3af40d08ad5059e 0x17ac39387250d2e) (w 0x69c20542cf870e 0x1ffc4ab4d23878a 0x5f45a649578f56 0xe1c76789e89a5b)) (q (w 0x191c8088d2d19ea 0x1b641674d2f8806 0x2d342f6817d19ea 0x272c2018d2f13d2) (w 0x4747754d2f939a 0x2e8c2fb81f91642 0x3f6c6f4830f138e 0x1b7436d89431166)))) (q (q (q (w 0x1f1c4e7817d0d62 0x154466783b320d2 0x22ca08ec6490806 0x100c4e7817d1fba) (w 0x41ac6a28a149747 0x1b0c1fd872a999f 0x22ca69ece270aea 0x34f46678d4b8a0a)) (q (w 0x1f425d807900ee 0x153461d86691326 0x1b642ae8e391d16 0x250c5d1871319ea) (w 0x234c17c86490806 0xefc58f4c3b823a 0x86c1068b0710b6 0x5f46c788b303f2))) (q (q (w 0x1cc4745854d0a76 0x1b7c681839d0f8e 0xbe408e88d31876 0x3cda08ec4030c92) (w 0x28a58fc5f714aa 0x370c7458b630cd2 0x273c320860519be 0x41ac4f440a38fb6)) (q (w 0x41445b5885a96c7 0x1aac2d9843b13d2 0x24a43128c5f0bba 0x1f45b18a1906ea) (w 0xcc431b86690e16 0x80c2d08cf50dbe 0x271c2fb811d11de 0x100c0be87130146))))) (q (q (q (q (w 0x404426485ba86eb 0xdd4745855d0c8e 0x271c2d082030bee 0x2d340be87130146) (w 0x56408e88ef0806 0x1b646188e8a8147 0xed45d18e9119ea 0xcc40ac80a31286)) (q (w 0x16ea051c11d0806 0x13242d082030bee 0x337c2a99011138e 0x34b42a88cf50aba) (w 0x47447780a311a6 0x100c4e689cb1a5e 0x4761cf8a6e8147 0x1c2a1bac6c31c55))) (q (q (w 0x1cfc3248cd11fda 0x1f46a245538752 0x256c2a989ca8bbb 0x16bc19386bc8aa7) (w 0x28c2a94a198b62 0x3a2c26c4553939a 0x2fea5b1c6b30db6 0x2743964b6b8e7e)) (q (w 0x2c1458c8b7f0126 0x8ec5d2836907c6 0x2d8c5b589ca8127 0x40443844ba392b6) (w 0x2d8c5d18bfb99da 0xf8c5524ba392b6 0x1ab435d8b7f03a6 0x1445828aa49863)))) (q (q (q (w 0x1ab42698c310266 0x1c142124c318d76 0x40c0908acf083a 0xd746774c3b95b2) (w 0x1af461d83e3160a 0x38c42d85b3064e 0x30c474584dd01a6 0x272c36289c686bb)) (q (w 0x17fc34b4c318bfa 0x30ee39f83030c6e 0x30c64378c311325 0x137262fc66b010d) (w 0x27a42638ccf9796 0xd744948c31061a 0x17ac61d435d96c6 0x2e8a618c9cb16c7))) (q (q (w 0x2dea1aec95b06ba 0x35ac4e54ba396fe 0xcd44e381f90b56 0x1b2c41a87ab14a6) (w 0x30ee18688ef10de 0xc0c52f8c5f0d35 0x2e3472589cb171a 0x11c45fd895a98bf)) (q (w 0x8fc16f4bfb8db6 0x168c5bf8acf07c6 0x1c043838fa9000a 0x1c0631d86130c32) (w 0x8fc16f866b1395 0x41dc5bf84130836 0xb7e26884d71f52 0x2cec35e904b18bd)))))) (q (q (q (q (q (w 0x134426b85ab1db6 0xa0460082608e0f 0x2dfc20d80ff047e 0x3ea416f9077025e) (w 0x1c0436d870b0e0e 0x2fec67684d709a2 0x30ec494428192b6 0x1fda140c35d0502)) (q (w 0x16bc12188430996 0x256c1408c3085bf 0x250c4028aae8503 0xc0c34f8a5d0bd6) (w 0x271c10189cb19da 0x37a46ef8491090e 0x256c1ae843b0502 0x17fc312428191de))) (q (q (w 0x27321aec6db0506 0x2d342a980a30502 0x106e6e085c88503 0x106c268c5fd1325) (w 0x80c82787a71446 0xe4c31389c71286 0x33b438687091a12 0x132429d86dd1396)) (q (w 0x2ab480580868837 0x23bc20d895a8b93 0x273405185530502 0x216c78782988147) (w 0x384753428194fa 0xa0220dc0a3121a 0x28c48683a51f32 0x19bc1fd4553939a)))) (q (q (q (w 0xfee2f586c70d7e 0x3dba363c5eb09e9 0x24345658ac30836 0x1a1c6e3441b8146) (w 0x9341308267163a 0x272c67a8d6307f6 0xc8442d804f02fa 0x1ae435786b5063a)) (q (w 0x3d8c20d83990aa6 0x28c4868b4d139a 0x2d34051890d15a2 0x4bc08089e887f7) (w 0xcf4787833f0952 0x28c486841b07f6 0xe1c39240a3969a 0xfee18e8fa4867b))) (q (q (w 0x32a420dc1c1144d 0xc84191885a8aa7 0x1c1e07986bc8e03 0x201646981771fa9) (w 0xdf442d821b1959 0x16c40281711882 0xf7c1ee839102ee 0xdf646989a9039a)) (q (w 0x1ee436a8ea306dd 0x1ebc4ff8335107a 0xf7e05188ef061a 0x1c9a402cb2d13d1) (w 0x20124e6c5ef070e 0x149418683370182 0x38b416d8b7e900b 0x9ac02889a9084a))))) (q (q (q (q (w 0x1382557c30304c6 0x2fee6f48ddf0a9e 0x2fec237853d1a31 0xe443028e7f17ba) (w 0x30445980c711a6 0x1ce462389ce97f7 0x18144028bfb155e 0x271c19b883d1396)) (q (w 0x27fc19a81f914a6 0xc3405188ef0f5e 0x1be21efc3df1286 0x20f42048297100a) (w 0xc343d789ff066a 0x23bc05183df12b6 0x1f5a14bca2d0f82 0x311c5af85090906))) (q (q (w 0x1b3c60387171b92 0x11407989d087bf 0x288c26885c28faf 0x18bc1018a530f4e) (w 0x1f5c4ec89c70b3e 0xf7a3ebc30d0146 0x1b3c420884f1c66 0x22cc525817c900b)) (q (w 0xcd419b81f90232 0x1f5c4e78805141a 0x28c4ba89cb0bd6 0x2a3208cc22f061a) (w 0x1b2a3ebc9ff1056 0x18bc02148058bf6 0x4643eb80f4955f 0xc3414b834f15be)))) (q (q (q (w 0x181413147d791de 0x2abc4e3822f0606 0xc341a78adf0232 0x20b45464c318146) (w 0x21bc5904c3b8f8a 0x30ec20581810afe 0x7e44e58c3112b6 0xd3c56f81190fae)) (q (w 0x268c4ba8883052e 0x10e208cc30d11de 0x3bdc20742978b5a 0x256c1e583c91466) (w 0x11fc39c87dd0eb2 0x1b4c4e785c7139a 0x354438186cd0d42 0x25d44418dc90de6))) (q (q (w 0x1f143d38a231346 0x294c5578a0d1082 0xefc3178203061a 0x4644e589c70146) (w 0x9045d1457f91de 0x3045fd862113d2 0xc3407a833703f2 0xc0c1e989430afe)) (q (w 0x272c08c83cd12b6 0x30045328b4c8faf 0x149402a885f0cce 0x210437986f50c4e) (w 0x28c36787d7141a 0x1f5e4e5857f0c0a 0x4b424781bb0aa9 0x34c0808ed709ba))))))) (q (q (q (q (q (q (w 0x132c5a689e914ca 0x19bc4c78b8510b6 0x1f5c4e783870bde 0xefc05186ed01e6) (w 0x272c2bf86050232 0x19be5e58b2c8233 0x1f5e4c985fb007d 0x234c36986310efd)) (q (w 0x372437c820103f6 0x20f407a8ec31b52 0x1b2c41a882b0f56 0x28c4d189751106) (w 0x19bc29287d7061a 0x264c4f485fb098e 0x15fc30288ef061a 0x198a08cc1191396))) (q (q (w 0x35144f4457f8592 0x4644948b4d00fa 0x80c2fb8a248cdf 0x7ec74c477f8c5e) (w 0x282c055850f0402 0x2bc451f8b651b92 0x250c3d5883d1d4a 0x1b2c59388351056)) (q (w 0x28c4d189751106 0x1f5e08389930bfa 0x41c3eb87fb138d 0x21be22b89be8faf) (w 0x23bc33787d71396 0x19be5a681191252 0x3f8a3ebc10713d5 0x27a24dfc5f70b42)))) (q (q (q (w 0x24a43eb807d16fa 0x19bc49487d70ff6 0x38a25bec119169a 0x2c144a18f9b0182) (w 0x16bc43887ab162e 0x271c57a89bf108e 0x273c0be87d716fa 0x4644948b4d0cde)) (q (w 0x4a208cc8ef0146 0x3e6c5bf8b0517c2 0x9aa337c31d15a6 0x3cd448647d780a2) (w 0x123c2aa4b7d8232 0x2cb426e86af0a2a 0x1f40728b991e66 0x24340ac80a30dda))) (q (q (w 0xf4c21f4ba38232 0x2434185831f1286 0x3ccc47780a30232 0x121437a883b1746) (w 0x1b3c5be892909c6 0x28c08c890d139e 0x2e8e30289ca887f 0x3c3a21fc43f13d5)) (q (w 0x234c1d184a514fa 0x464486817d087e 0x2e6452c84da887f 0x2434252c83d0146) (w 0x2fe24f5c7af0232 0x74c5564bcb8606 0x313a5b3cb67083e 0x4bc2d180f1163a))))) (q (q (q (q (w 0x1b2c4e585f50952 0x250c18f84a51056 0x28c37986a30daa 0x12a626886ca894b) (w 0x24a42528841105a 0x27ac08c890d16fa 0x27ae0e98c24894b 0x272c58e868f0d7d)) (q (w 0x174c2e8826b1392 0xc84380804f1746 0x8841a286b90d6a 0x464486843f16fa) (w 0x271c31784a4887f 0x39447780a3087e 0x4665a68119121a 0x13b4395807d070d))) (q (q (w 0xc841078344887f 0x16c411e89d8894b 0x23be2fb8cd28e03 0x83c11e85eb1495) (w 0x27662d78e409393 0xaca477c6cf11dd 0x2a6a525c27d0c7a 0x11d254dc83520ae)) (q (w 0x17bc12184758652 0x1b2c08d85f71252 0x28b43e288411056 0x2d943d08a0d13fe) (w 0x216c48689c702fa 0x83410c821b043a 0x268c4ba888303f2 0x320c45984030232)))) (q (q (q (w 0x276a5bec0a31286 0x1b2c1df90050bee 0x27fc3db882b06de 0x28c4a186d50f42) (w 0x2d124edc11905f2 0x276c19b8335018a 0xcc41db82ad04da 0x1bb420189751106)) (q (w 0x46417c80a316fa 0x12144f443b791a6 0x37943ec83b7121a 0x120c31389a312ea) (w 0x369436a86f50de6 0x28c4698c831166 0x2e8415743b79286 0x31541318891090b))) (q (q (w 0x27d43028e7f00a2 0x2b4448649db85f2 0x271c1db830b061e 0x189c5be811913b6) (w 0x1b5464188b30de6 0x1b2a1dbc0a31286 0x9324f4c5fd1536 0x16b434c8eb505b6)) (q (w 0x1542e884bb0d72 0x2a6e30282f91b02 0x1814028826302fa 0x264c4f489c713ea) (w 0xedc0ac8b03121a 0x4644d1897505f2 0x1bcc3138b7d0806 0x250c36a8c831166)))))) (q (q (q (q (q (w 0x2a6a1dbc9cb0146 0x19144fa826300a2 0x5f408c89cb05f2 0x17d42018c831166) (w 0x13444e34a9b8d96 0x2df454dc6cb1536 0x20ac41e83b696fb 0x3fc59343b796fa)) (q (w 0x24a4268891e96fb 0x83410d885b16fa 0x5f41db811903f2 0x2e8e2018c831166) (w 0x216c763805f1cf9 0x5dc77f8ad51ac2 0x216a5f0c1190736 0x8bc6b08261009e))) (q (q (w 0x3c42f88351077e 0x234c0bb839b17c2 0xc3451082850182 0x4644d189751106) (w 0x22cc0be80a3076e 0x20a451684031906 0x20ac41e88350f56 0x26ea142cba31536)) (q (w 0xfc4150835189f6 0x264c1428929064a 0x5f408c82f9076e 0xa162018c831166) (w 0x28b450f800f069d 0x247c5908829106a 0x271a007c30d0d96 0xbe41314285850a)))) (q (q (q (w 0xa1410e86051377 0x22441574a9b8232 0x14442d817704f6 0xedc4fa8119009e) (w 0x191464188b305f2 0xa1410e860518aa 0xe6c4484ba38232 0x93415682af00f2)) (q (w 0x4443d8b7d0b52 0x5f417c83b71746 0x31542018c831166 0xa143228605043a) (w 0x350a0beca9b0232 0x5f448682858432 0xedc64188b30232 0x26b40ba417d9396))) (q (q (w 0x14943e443b7a032 0xc3c36a817b02e2 0x1edc53d8cbe82e3 0x408444a883b145a) (w 0x1f2618786d515e2 0x283415681f916c9 0x21c31387bb05aa 0x4d40cc8a6706e2)) (q (w 0x24a43e4852502ea 0x16c5568b05139e 0xa3c4ba888302e2 0x1b541df8119074e) (w 0x282a0b8c30f0146 0x1edc420836f18f6 0x28fc10687a1141a 0xc3c0b880c11e0e))))) (q (q (q (q (w 0xefc1be89430daa 0x2d4c58184a7121a 0xe9c0ac82f50146 0x2d3408c817d12b6) (w 0x382c2fb8f9482e3 0xab416b869686fb 0xb5e10e86450c0a 0x382a0a3c147190d)) (q (w 0x3c44e3834f145a 0x4640288f9b13ea 0xc34051817d12b6 0x1d144948b4d1e52) (w 0xf841ed89a9139e 0x256c05186ed077e 0x4641c78c9b02fa 0x2d32253c17d12b6))) (q (q (w 0xe3c17a84a717f2 0x129e0be895b0232 0x54c5c7852109bd 0x39f424c8891000e) (w 0x288419a80c103f2 0xe3c186817105ea 0x46413c817d12b6 0x180c30387448a43)) (q (w 0x27fc4158a8d0ce6 0x106413c83810a42 0x2fe40e08b7f03a6 0xbd405186ed169a) (w 0x5f44ad8119071e 0xad2290c929094e 0x20d431387ab1fd2 0x271c2fb86cb1406)))) (q (q (q (w 0x1bb4389874513ea 0x4640be895b05ea 0x2e45b046738146 0x1ce459c89730a36) (w 0x22cc0638673139e 0x1e40e98099012a 0x10b462e817111a6 0xbd41ed841f064a)) (q (w 0x5f44ad8119071e 0x6440c78aee8173 0x2a943548b3c8ce7 0x2e433981dd010e) (w 0x129c29083db064a 0x256c08c838f02e2 0xa0448640b982fa 0x256c08c838f0172))) (q (q (w 0x33ac4e540b982fa 0x189c08c8a030bee 0x25ec15689cf0146 0x1d94106827b0656) (w 0x256c17a838f0172 0x183205cc11902fa 0x1eac41e8b651b4a 0x32c06288351056)) (q (w 0x2c84365862d0c52 0x129e18786d5140e 0x148614783a12061 0x25d444184d1094d) (w 0x5c446980a31346 0x148448680b91286 0x13460be895b0232 0x4641d08acb0501)))))))) (q (q (q (q (q (q (q (w 0x129a140c17d12b6 0xdf618a86d506fa 0x25d444184d11252 0x28c05c89431346) (w 0x24344e7817111a6 0x276c45944a78502 0x21ec2fd8b21018e 0x271c10e86451326)) (q (w 0xa0448684a7061e 0x2e44a181191396 0x1722140c17111a6 0x2e8413244a78dc6) (w 0x134604b809d055e 0x121c3348de9094e 0x315c73686971c8a 0x874322860518aa))) (q (q (w 0x1ce405c811905ea 0x129e140817d12b6 0x2ab40438a5f167d 0x1a5c34f866909a2) (w 0x2e408c82f51cda 0xa040be895b0e72 0x1acc828851c89a3 0x27c46eb885b0d6a)) (q (w 0x984043804f04ee 0x2e8428288b314be 0x2e408c82f5055e 0x1f44c984a70e72) (w 0x256c55684d10bd6 0x12ea28ec28102fa 0xe8420f448d891a 0x123428e45c985ea)))) (q (q (q (w 0x21c3388d370d36 0x2ab428288b314be 0x256c39c811905ea 0x12364c9828102fa) (w 0x25c3f08c770d35 0x16a456f82af0f66 0x24a41df8261045e 0x22cc5f58b8d00a2)) (q (w 0xa0433c87390a0a 0x5f44ad811905ea 0x129c4e385eb0b42 0x134624684d11326) (w 0xe8415a80950fe1 0xbd424684d1121a 0x5f44ad87390232 0x12361408eb70502))) (q (q (w 0x27b45f38dd70ae5 0x170437b843b0a4a 0x1e9c5068a231082 0x28c36a88b317c6) (w 0x27342d085f70c4e 0x37a43718739155a 0x28e08c86390c96 0x21c4f8856f06a1)) (q (w 0x24340518a5f1326 0x5c44698aad0b92 0x256c39c80b91286 0x37a425389c702fa) (w 0x46424686390c96 0x1a2c05240a38502 0x74c02882a904d6 0x352c39c82f516ce))))) (q (q (q (q (w 0x5f44ad81191326 0x28e051848d0502 0x2d944ff882b0951 0x28c0fc8219121a) (w 0x250c08c84a7138e 0x1d2051c9cb0172 0x2ea456940b99942 0x21a08ccb7f047e)) (q (w 0x31120b8c2f705d2 0x112c47385d50a4a 0x24077417d8d72 0xe3c63c42818022) (w 0xd46281889a8553 0x26c2246d01b08d1 0x18fc44444a787a6 0x127c25185de8953))) (q (q (w 0x1346282898c893f 0x263228ec8051319 0x20a4403849f0bf6 0x201c52445738a3a) (w 0x213c416851c8c1b 0x14762b986a119ce 0x263427d8d41133d 0x147628e89b700fa)) (q (w 0x28c2b9c5011319 0x58419b451d8a3a 0x3df47fe8dde82c3 0x269c2fe8b208cf3) (w 0x24fc49e864f061e 0x299449280c11422 0x28c5f28543150a 0x131c28e85ed0a02)))) (q (q (q (w 0x29943fa464f92aa 0x17f44d38edb0cce 0x1bcc36585250c4e 0x213c41e882d188e) (w 0x26cc18d86cf109a 0x193e263851d0c9e 0x7e44d38ca70c41 0xcd470587b50182)) (q (w 0x265c5ce88511442 0x14742f589b30636 0x19e46f74621861a 0x248c1df862116c6) (w 0x75c05c84251a9a 0x131c32787430606 0x141427d88ad133e 0x14744d785010146))) (q (q (w 0x90435f80868c43 0x115c33684f50d62 0xe1c39b8a09101a 0x26bc2f58621136e) (w 0x188628080a30a3a 0x2f2a327c21d00a9 0x1fd2336c3930e7e 0x19e600a80130016)) (q (w 0x1bde398873d1a59 0x28a3d9c4951af1 0x1cec05141d183a2 0x1cf639e80a28e77) (w 0x28a2a1c5430145 0x152c05147438e86 0x73e0e780a28a97 0x28a0e5c1cb0145)))))) (q (q (q (q (q (w 0x1cdc05145458a8a 0x151e2a380a28e6f 0x28a2a0c5410145 0x161c05144b18962) (w 0x15a62b480a28b0f 0x28a2b2c5650145 0x15b405145678ace 0x162e2c580a28adb)) (q (w 0x28a2b5c56b0145 0x162405145858b0a 0x12de25b80a28b13 0x28a2c7c58f0145) (w 0x75c051458d8b1a 0x14d629a80a283af 0x28a2c8c5910145 0x14e405145378a6e))) (q (q (w 0x158e2b180a28a73 0x28a0e2c1c50145 0x6fc05141c38386 0x7660ec80a2837f) (w 0x28a0eac1d50145 0x164c051459d8b3a 0x165e2cb80a28b27 0x28a2ccc5990145)) (q (w 0x166c05145958b2a 0x15d62bd85748147 0x12e22bbc57b0aed 0x15ec25d44b98af6) (w 0x166e2bd874a8977 0x77a2aac57b0aa9 0x15ec0ee41df8af6 0x1d262bd874883bb)))) (q (q (q (w 0x1bda2bdc57b0e89 0x181462546f78e7e 0x1d2e03c8c1c8e8b 0x19ca3f0c1d318d5) (w 0x12ac08846738326 0x12ae2378fe08223 0x3e5a3f8c03b1e11 0x1b5c0c441838306)) (q (w 0xb0e36b82c28313 0x299a402c6cf19a5 0xf4c7c2480d8daa 0x220e303869c90b7) (w 0x764444c087144e 0x22ce2c9859d032a 0x1c92469c5430e19 0x15a4630490d8ad2))) (q (q (w 0x241c49689ae9247 0x1b468b898d0c42 0x118c230807100de 0x150c5cf492988ca) (w 0x13ec2808e5b098e 0x1184038806f00da 0x1884483846508c6 0x1884483820f125b)) (q (w 0x3944564943931a 0x241c1a3895b8a0a 0x250e4c689430c42 0x188448383211259) (w 0x1c6a496c98d1286 0x255449e83c7011a 0x128c49683a50732 0x17f431089070942))))) (q (q (q (q (w 0x396a250c929131a 0x1c9428084fb0ad2 0x17bc4d78731070e 0x263425089b70db2) (w 0x1184038806f00da 0x128628e846508c6 0x1702251c4fb1319 0x1c9228ec5a10bee)) (q (w 0x190434189090d5a 0x22b2494c5430b26 0x15a469244d189a2 0x2842c9492d8d82) (w 0x15042c9493d8b2e 0x131c3bd49438962 0x29ec18d89b68ef7 0x1b2c33c88291a4a))) (q (q (w 0x396c2f6877b0a6a 0x1c4037806d09f6 0x250c232846308c2 0x269c4d785fd0942) (w 0x131c3ab4679931a 0x263427d807d1cb6 0x2024427831b136e 0x1bc03685f7093e)) (q (w 0x1194231846100e2 0x269c33c85a10942 0x40410b87f4893f 0x131c5648edb051a) (w 0x13ec2828e5b115a 0x1184038806f00da 0x1884483846508c6 0x88473f406d931a)))) (q (q (q (w 0x1b6036849e80df 0x241c110895b161d 0x23418d40718c42 0x1c44c6408d8942) (w 0x11860eb812c80e3 0x26da231c4a3133d 0x1b42318569011a 0x1b42fe898c80db)) (q (w 0x2632036c071134e 0x1bea038c9070c42 0x26cc26880e51732 0x1c603884a10636) (w 0x1c44db8737135d 0x3d8a036c57300da 0x294413540718442 0x15a4276408d8602))) (q (q (w 0x181469843018d82 0x109c1f282ea8637 0x154c58544638842 0x309c06b846c88cb) (w 0xb4302821111b2 0x16dc66585d50b9e 0x1acc40784df0d62 0x127e36d86dd1bbe)) (q (w 0x1acc26f80d3002d 0x128636d86dd1bbe 0x181436d8c2b1f71 0x3bc0ac849e8947) (w 0x88400984df0942 0x193432086fd18da 0x128c2e785d3170a 0x1b746ef86b30d62))))))) (w 0x49f8db6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10182728842672787832839),(1,9866284677848356572777258909820419691067195129862),(2,1153027620096893088),(5,128657491853445),(6,107598382910852910686158853),(7,257515104660104568241916387334),(9,128657491853459),(10,128657491853475),(11,131952268165252),(26,9445818463007228428481),(27,837725059920863261),(30,1612345848116297735),(31,57178296066068),(32,77380144857965714686648528),(33,3984960646211910934573),(34,132506789388390),(36,1459208065542299652),(37,87971199066245),(38,7231902881003271716997),(41,83572548509828),(42,129757741351014),(54,79),(55,1085496718383685813),(56,125906229338259),(57,14942214005766452543494),(58,1085468127322505318),(61,1107988324952621200),(62,1630311),(63,131957033566311),(65,1139543212245663925),(66,1860056473481756734),(67,11678236816),(70,8560158535098999308312),(73,9076843025493803688089),(77,9445602263832204599433),(81,1153043564357484640),(90,75564874335441879278198931),(92,8892199938873212739686),(97,169328347652115),(100,119997251088368066158075910),(102,1144045712696524903),(106,9334894774493177626676),(115,11806353092076055748637),(121,15369789542),(122,169328482099236),(125,10256777031044749778962),(126,102815008759955),(132,7748456757111532191891),(135,819742003801809042),(136,76473782318449445920235701),(137,963870386419859607),(138,7896026202802442354824),(140,7121267467951726141593),(141,63144820938417278664254574895078760454),(142,1139548160517431453),(159,28683330126454147512456834814838538996538088325138),(161,1720444882952609847),(163,56826413383381845586116755),(167,9445872482560437911705),(176,11363613213310843101213),(180,869298094389772316),(184,11879686302),(187,102815948365981),(190,940903647464734996543281537146),(191,96725650673923516201844767),(193,14094708658021261910047),(194,53171067177950769392573696896862978054),(196,14094726672420039966751),(220,1947304454500553425822304321011718),(221,95668317429913),(223,88521357631584),(225,88521357598816),(226,106113677910112),(229,88521223381088),(231,88521223315552),(232,106113677893728),(234,88520954880096),(235,106113677860960),(236,106113677795424),(238,5940563246247708852321),(239,7084274890716363227233),(244,6287856492972325566014228819009542),(246,633902378211769004919182688412),(247,1245271),(248,9224480046622017118371),(249,102816485318804),(250,125359560679527),(260,103366240968837),(261,1393944955634238029669111417706056277599240196),(274,846776247359053957),(276,1062975421308838021),(282,1324087980348203042),(283,1324114368627269666),(284,1017916331868324003),(286,11208515686),(288,11745419366),(289,12282290278),(291,96218475946086),(292,1044943977483362406),(293,100617059360870),(294,819750800901554279),(312,1711436585126076507),(320,810737553594581141),(321,15772442726),(322,102816485318809),(324,1053939631060721826),(326,125906229428377),(328,107598198429884878544019499),(329,2535558715561082000561052422635526),(331,125909316288644),(332,103366241058949),(334,139100771754148),(335,59380540940324),(336,968378385771675801),(337,8412566576908249350285),(339,7221003337553885376090680167538786),(340,1153027620029702297),(352,309515840307734590580920344582),(353,14094726672420039966767),(358,77378373754336014241161367),(359,633902378359595188228338483302),(363,77380144817407475758522541),(367,1126025813206368358),(373,106114751766686),(383,9445818464105129156753),(384,1148536116573945952),(387,9445818439364976795808),(388,72544109330914749225156772),(395,14499438109751106387972),(397,1085493416425791651),(414,77380661420849022000414822),(416,103366375415981),(424,85772108308508),(430,9335137998565373460582),(432,104465886920854),(436,9076667379610375471257),(437,684616969194315800),(441,9445818464106941358256),(442,1153061708312830135),(445,4686036000205548462125),(446,21104029984373460365516191634693529606),(448,855787295844155546),(451,140203907735654),(475,619036517499586984766352867476),(487,21104029984373460365543212132409221126),(490,206723488415808),(491,4237628892841911326405083743123093334044196908),(495,7748821341412801909143127047127085),(509,1031424932129742981),(511,8449590678241492107427),(515,11806208973589176516640),(518,11806208975237772714001),(523,9482495749231985606809),(525,1085473624947957913),(532,89070240825411),(534,104465887019110),(537,108312768168068),(538,109412279795844),(539,116009349562500),(540,124805442584708),(542,2150185509078721673959301611405318),(543,633902378211998707193755615422),(546,12913153249393756520478),(550,125358017388676),(552,13208332681419566948390),(553,179226167279687),(554,1031427131153162388),(555,1753287),(556,131956697014375),(557,7261984084060103718817456974274598),(558,8892154886382385430630),(559,13208337187768711389231),(560,869278850789572704),(561,9445602263833748283552),(562,9445818439364976763033),(563,9076870068534930620518),(564,269902968788186869195566759980),(565,103366375415956),(566,112710814679172),(569,9113493306615820222627),(570,1107986124788408467),(571,120407396073604),(572,129203489095812),(574,128657626185932),(578,584378427566128469632441680012),(582,148380726074083326152151943372592503734278),(587,42540184510210216843025164645447368877),(588,465518653890705178656339263620),(590,100617461989524),(591,16980599013),(594,12148039828),(595,8377244302933504330179503731466295),(596,9408979017502763098214),(597,8892384613399527178445),(599,14765432985),(600,132505178579040),(601,9076843043636752343142),(603,132505178087520),(604,131955422756961),(605,114912656490593),(606,131955422757008),(609,9076870068534930358374),(610,1837518131762454546),(614,9076784490794282647705),(618,8449559140399112691844),(627,1022576860456646808565098930229),(631,122060220711062),(634,1071984267951915110),(635,9408825884121054503059),(650,1108007019066613958),(653,1080995317913337959),(654,1603340847884836932),(656,106115154485421),(664,1139536614571597997),(666,14832853088),(667,139103053766752),(668,121510732996704),(672,14832738400),(673,16980353120),(674,14832345184),(675,139103053652064),(676,9298154421375527026716),(677,139103053258848),(682,9298154428527721807969),(684,14093884482798926438459),(686,1148557009375559900),(687,12913288357382577635358),(688,1396220891536703510),(689,122610245099616),(690,140202699612256),(691,122610244640864),(692,140202699579488),(693,122609976205408),(694,140202699120736),(698,1004422578033639521),(699,1144036915529629793),(700,1144036915530088606),(701,1157564759124344929),(703,1648386740300103743),(706,122610379268192),(707,141302211256416),(708,122610378874976),(709,141302211158112),(710,141302076940384),(711,121510061940832),(712,141302076547168),(713,1153043565163184224),(714,999920077515260000),(715,1153043565162791008),(716,9445732885816805687392),(717,1157564758318645345),(718,1153042464845856864),(721,87421443276936),(722,1148520721599053990),(724,100067035111527),(727,16577388646),(728,15235047526),(730,9408839397670125191322),(733,66498668179745455781355556),(740,1153027620231094445),(748,1144045712696664167),(750,118209782161511),(754,1130529415316856980),(755,140199946887193),(756,15638241382),(757,16175145062),(758,16577650790),(759,17114783846),(760,1396149973036736534),(761,9076870065235590168678),(767,132507192090726),(768,140203773485158),(769,140203772993638),(771,132507191599206),(774,2941032),(783,6899897525270080618520),(785,75868766168444007664091299),(793,7010587004609114628248),(807,129757741424742),(810,1135039063399366701),(814,11437229051169768382483),(817,1648386740300103726),(818,100616521982053),(819,129757741342822),(822,1139543209829425305),(823,7121267470699766923412),(825,846779546565091487),(827,1071984266945257574),(829,1144046262788374702),(830,7121267469050499432550),(836,12550840473),(838,1148550411500175462),(851,1715938534814793778),(863,9445881521099397914726),(866,1139543212245418086),(867,1085498365368909926),(891,17249050865),(893,1724994115936968829),(895,1711436585125912605),(896,140203907113062),(897,4612140932570844381229),(899,9224480048271284650086),(910,1085497267937640550),(912,9076883580983482564710),(917,1153061708313116862),(918,7674638256168789745804),(921,9445881521096176820326),(922,141304224292990),(923,141304358903904),(925,141304358510688),(926,141304224686176),(928,9076829499850306502758),(929,141303418986592),(930,132506520682669),(931,1108011415703437414),(932,1157564759123951713),(933,139648782508177),(934,247607956756579826726766428164),(935,1396185707433091110),(936,14499438098204019703812),(937,14647012050793696116740),(938,1148522913172201523),(940,262472305979671133941301526556),(941,14610172612439680614406),(942,15089733908562725355524),(943,15089787958356128956422),(944,140754468954238),(945,1265547233579999257),(946,102815948365926),(947,3547421),(948,1860102652768829490),(949,3539048),(950,517249968874847473924858459855352206852102),(951,14462598659850004201478),(952,29017724957496356041375762),(953,1085496715363328102),(954,71333523232275341860118673),(955,163418362088262686699541282820),(956,3252501),(957,125359091278028),(958,14647102120587623063570),(959,563006585048571949),(960,3350807),(961,968371786755547283),(962,3350811),(963,1044941228704391304),(964,1085497817693896828),(965,106115020202132),(966,1441187618846335024),(968,3252519),(970,9076829499849434087526),(971,3219755),(972,520003631430057976609522833652068470923270),(973,1387137825644011555),(975,3350833),(977,17046683673),(978,169882935853115),(981,3547445),(982,572014331240570918),(984,3449143),(985,1044961022464073892),(986,3547447),(987,3383611),(988,3416379),(990,3547451),(991,89070240825351),(995,1139540462862295213),(996,2576175532481312576006844515188742),(997,22972247214591635689095172),(998,3252549),(1000,3252551),(1001,1072092950022124671798241320966),(1002,107605761626497342771732516),(1003,1044931881580306577),(1004,14610298737421724516418),(1005,141304223744096),(1006,15053020595190753755202),(1007,1878068121400131634),(1008,936854835633987724),(1009,14499618272979467206722),(1010,9445872513899271258331),(1011,1148533366251085926),(1013,125907840114851),(1015,1441221704109482016),(1016,19949268479188367631859716),(1017,3318111),(1019,9076829505347931750502),(1020,3514721),(1021,1031424930250670182),(1023,3416421),(1024,3449189),(1025,63474066329023183728713826),(1026,572025879132938285),(1027,3383655),(1029,89070240825416),(1030,4612172441275964211226),(1031,139103926198300),(1032,128657692524572),(1035,774708206148550700),(1036,1144003375592931454),(1037,6899816456628497383448),(1038,4706086063828190778430120910037028),(1039,1026909785281298532),(1040,4612235511464171552818),(1041,729668911339962396),(1042,125907236135014),(1043,963859390498111574),(1046,3449209),(1047,810737003167514676),(1048,9408965510002818605158),(1051,864780198695960640),(1052,819744202422255670),(1054,3416445),(1055,729666712316706840),(1057,1126025815018365030),(1060,3137845),(1061,2580789),(1066,9076856554436439793842),(1068,1134996176338190460),(1069,777520047269496474970635034670),(1071,1062977070777794662),(1073,1153061708111528038),(1075,8707709976289488380037),(1077,9224218816401005355167),(1079,1148550410493419622),(1080,104465886789734),(1081,77380587498735047969079340),(1083,1085468126114545766),(1084,130307496837164),(1085,132506520494182),(1086,9445818464107209531494),(1088,1044935730877825126),(1089,77380144830929269756911718),(1090,38388006913682203868504096),(1092,633898146454972587193329123430),(1093,125906363768934),(1094,1108016365586137190),(1096,108312365498509),(1098,4686035995256739479588),(1100,990880988396667012),(1108,9408947495604309090479),(1111,127557375934609),(1113,633898146455026638637543243872),(1115,1044961019913699491),(1125,986391133604241540),(1127,1053962173263609884),(1129,1153060609606516832),(1131,869295345275969638),(1137,851279843697311788),(1138,1139548708125704244),(1139,120959433859220),(1141,9335160516012076843110),(1143,572025879065829421),(1145,842273747377504358),(1153,16846004372),(1156,9445872513899271258322),(1158,77380661420849021799030880),(1160,1031424929780793446),(1167,57178296066084),(1169,9408807860375689306208),(1170,14765670533),(1172,633902378470293667069172629600),(1174,9445881516151193395296),(1180,824246703410585736),(1182,1153043565162668128),(1183,9335160502266637869158),(1185,1153054010657841248),(1187,139103590260838),(1192,119697676230353639839383581),(1195,130881605548692380355829796),(1199,125907370434662),(1204,842257802781163667),(1205,41543364920463858403387307941611061410),(1206,1112493574183149722),(1207,100617260548198),(1211,7674638256168252833925),(1214,8375637058863494217830),(1215,1148521271623344298),(1217,986391685037916307),(1219,130306222432404),(1221,14647012061241271173124),(1223,1108016365787439206),(1232,13758603397),(1234,9076883580983482826854),(1236,106115691405456),(1237,124809335185510),(1242,77380587633865029775368294),(1244,968374537145335961),(1245,1085495065156305060),(1247,4686036001307274682413),(1252,1085473625216409702),(1254,9445881521099398168678),(1256,9408924972660584398950),(1260,869297544701984870),(1262,9224389971331270484070),(1266,131957435752551),(1267,14362091606),(1268,2535551293361492141434595558465564),(1269,106113140949137),(1271,6420241650806150021252),(1273,99516876472392),(1275,1139499775965560857),(1276,23575861470594266571079686),(1277,74356870952116174965637266),(1278,1085491768299282534),(1279,3416373),(1280,1139539363216588896),(1281,69827377856616),(1282,3121256),(1283,68727664902248),(1285,208915598770235),(1286,3449141),(1287,9445872513899807908021),(1288,9334782164709875376193),(1289,2150158270771006118228631549427716),(1290,864796144299327633),(1291,66498963701488990584733843),(1292,1126015367845797990),(1293,1860069663393112114),(1294,17046896766),(1295,3547457),(1296,169328482099220),(1297,3481957),(1298,4612172464368526991396),(1299,132504104607902),(1300,207262304305184),(1301,207262304419872),(1302,3383607),(1303,292768064330965017),(1304,1153060607593242805),(1305,517249968732870609721648218416342255255558),(1306,125906363785364),(1307,3121473),(1308,4612235516959917588512),(1309,25234210844),(1310,122060220588179),(1311,169328750534676),(1312,1715926986922541101),(1313,89070240825369),(1314,72846340952459289916973204),(1315,1148539965200285846),(1317,71032841357924768882655372),(1318,9076622340864248823952),(1319,120409074065540),(1321,1387164214124494893),(1322,2531432),(1323,1711489362825265260),(1324,208922041360492),(1325,1753240),(1326,1153060608667033787),(1328,1860053722890649650),(1329,132503030833310),(1330,14765203603),(1332,208923115102330),(1333,135254830145734),(1334,633898146455067160037731631249),(1335,1139548160517439645),(1336,135254830145686),(1337,100065961246871),(1338,846776789799190556),(1339,15637184584),(1340,1391734888927805550),(1341,3383679),(1342,12617949331),(1343,135254360244374),(1344,4685765758938132119590),(1345,4612172457769041264672),(1347,8377244297794979301006968348926005),(1348,1010273017927406318603567800365),(1349,1445689568937787414),(1351,1108003168359571608),(1352,2150158270771006118235229424582662),(1353,1044961019443748997),(1354,135802303979673),(1355,1071984267951890534),(1356,8560320674032709083269),(1358,99516071198856),(1359,206715501715493),(1360,9445818464107210014913),(1361,16107372641),(1362,9076653868811560362128),(1363,8412440461270913384512),(1364,801725406134829203),(1365,1031449122392187012),(1366,140200686117008),(1367,4612149944718035689517),(1368,90716420767796),(1369,25233776741),(1370,106115422920868),(1371,1044961021792911524),(1372,9224480051571094864050),(1373,84122707058824),(1374,2629941),(1375,11878793260),(1376,869294245496012936),(1377,103366240968851),(1378,56631627382820),(1379,14765744276),(1380,122060220809366),(1381,12617949347),(1382,70126110063690805182267524),(1383,12953460894),(1384,99517749035161),(1385,106115154436246),(1386,140200551866512),(1387,12819243169),(1388,104465886896278),(1389,62642404869983241943737470618484056070),(1390,140200551833744),(1391,1396149973036736550),(1392,257522057164172478927826354196),(1393,1966167),(1394,135252212474006),(1395,8560081979953923776648),(1396,14020912673430744506413),(1397,13208332683068834390054),(1398,10201341976),(1400,208915598639163),(1401,57178967113760),(1402,1711437685778587693),(1403,77380107923936920323735676),(1404,1153061709319864540),(1405,139100369076397),(1406,1966294),(1407,1966177),(1408,1085495065693233288),(1409,99517413433497),(1410,106115691372688),(1411,2398355981898612973593),(1412,1139538264443338925),(1414,1044961019913592968),(1415,125906229428372),(1416,1396185707433091094),(1417,8707705475438841536675),(1418,842273747243393177),(1419,1107991623756079254),(1420,127555161317512),(1421,842273746370896019),(1422,16174686366),(1423,463926290513502228),(1424,57178161823764),(1425,15235514516),(1426,102816619552918),(1427,140200283398294),(1428,1396170314471628838),(1429,1245281),(1430,14765711508),(1431,119997251088368065553940484),(1432,9224425999028509573298),(1433,1753113),(1434,1139541013222129728),(1435,1058471818124632210),(1437,108314177724548),(1440,7932969247040450445456),(1441,842273746169569427),(1442,119989614136321549866778630),(1443,9335115476715791745157),(1444,1044940128723001480),(1445,1085495066498465928),(1447,208915598639155),(1448,1603340847884836900),(1450,1720444882952634419),(1451,11585127269531094761514),(1452,12885696576),(1453,990907378890457220),(1454,116010624786578),(1455,208915733127276),(1457,1139543212648046694),(1458,169328750534692),(1460,628949711360244752949959606404),(1461,9335178533709792518337),(1462,10469777436),(1463,1085496718383685828),(1464,9335178522163913654445),(1465,9224480021880857968789),(1466,1062977070778040483),(1467,1441221704109449264),(1468,175932665503806),(1469,968369588134944916),(1470,1148520721598849171),(1471,106114550341785),(1472,9335160489621851488409),(1473,76473228902608187870642308),(1474,127558718603397),(1475,9445872513898734166197),(1476,139102919360660),(1477,125908847050957),(1478,1153027620230865041),(1480,129757943210147),(1481,208915598770275),(1482,1966105),(1483,170427993702407),(1484,14161453204),(1485,72543666586538431497871508),(1487,120960373399714),(1488,128655344099495),(1490,135252682399907),(1491,70730610047149493804277906),(1493,1085497267938148516),(1494,1153060605781270685),(1495,31435797993673398709297188),(1496,120960373244061),(1497,7933045808234182680708),(1498,139653614125158),(1499,1441187619047448601),(1500,109413689245843),(1501,8560320694924705423522),(1502,125906632220845),(1503,125906699329714),(1504,138004078756021),(1505,141304223744064),(1506,139650930188414),(1507,1612349146651205702),(1508,122608030015634),(1509,9445818439364976795801),(1510,16980598910),(1511,1044930232447172766),(1512,11437373174605591011353),(1513,255045572327589054522597621764),(1514,8560320669634528518290),(1515,120960708944025),(1516,76473782516625422851391636),(1517,16846127252),(1518,127558718038149),(1519,107764287570068),(1521,1387141124380139545),(1522,139102315061401),(1524,1396146124611698710),(1525,1148550409084133529),(1526,842272647731773588),(1527,2398355982999265525792),(1528,1711437685778554909),(1529,1711436584387567645),(1530,10805747849),(1531,1153060605781328045),(1534,9445872512250876231885),(1535,9076667379610173989008),(1536,108312969625746),(1537,619044377214654560521313239220),(1538,15237978994261218517047),(1539,1720444885033271358),(1540,1387141124380196884),(1541,544759812911009261866332618876),(1542,6936818041613744103564),(1543,131403183644834),(1544,9224389968582155886770),(1545,1144045712361414830),(1546,113945944534679554886213691),(1547,117658213384217),(1548,1031440325292630162),(1549,1153054008711561376),(1551,12215058486),(1552,1080989263283986477),(1553,9445602263834016719008),(1555,131957100593356),(1556,1966232),(1557,139104328958173),(1558,7121294495598011400220),(1559,141304224292937),(1561,1107989974220161199),(1562,1108007568553484435),(1563,8449496083956478656540),(1564,1396220897979195442),(1566,77380661164111403284799648),(1567,1139542659738067008),(1569,9076825023190928900248),(1571,208915733127260),(1572,131953946157188),(1574,1126024166086426726),(1576,15906521293),(1577,75565907353110007013286051),(1578,8892375604548789969060),(1580,1697925787183579228),(1581,9445881518900375281854),(1582,8670825501939333521581),(1584,999917328065290393),(1585,4612235508163019046932),(1586,1062977070777671843),(1587,13154549853),(1588,547232368000786663275567980689),(1591,1139539363417817152),(1592,9224227824150619988131),(1593,1441187618577834029),(1594,8449410519962276364451),(1598,16980336788),(1599,824254399589310608),(1600,846776247694762132),(1602,102261628657722),(1604,6752292043634789974149),(1605,8191345281055680061594),(1606,279253417023684628),(1607,855784545655709849),(1608,103366643851412),(1609,1878069770264682516),(1610,963859390900879492),(1611,9445602261084499345552),(1612,65894390214805522660679826),(1613,869299194305028256),(1614,1711436585059000412),(1615,8412679183392748806292),(1617,9445872482560438042777),(1618,113945944534679554886213694),(1619,93697912953314442981335090),(1621,1139548158436941981),(1623,117659959255191),(1624,28683385836118142332270315980964047803659843584004),(1625,127554490237073),(1626,12080390196),(1627,63144577091456966753701091441725644806),(1628,1139548708125474840),(1629,1053962173263740972),(1630,1053962173263904832),(1632,1108010317802823830),(1633,103366241132707),(1634,2875675),(1635,1053962173263806516),(1636,77380587593326033307598900),(1637,1139541013557887076),(1638,139104127500332),(1639,945863680867082290),(1640,1139543211641413805),(1642,1053962173263822902),(1643,119688341966159519812812806),(1644,4685765761137155244052),(1645,11806488200064876650521),(1646,1139539913710731452),(1648,14093884496543291547707),(1649,87971199107217),(1650,1860125193092489266),(1652,1720444884831445023),(1654,141304224292960),(1656,1139541012483932224),(1657,1139514621720625180),(1658,141304359002208),(1659,1139514621720789020),(1660,1441205211435089949),(1661,11585104751532957933594),(1662,103366375415972),(1663,1139541008322428956),(1664,139104127590618),(1665,1153060609606508717),(1666,869298635421351964),(1667,9335178527112722489501),(1668,9445872513900143747292),(1669,1441205211435089945),(1670,1148542163887808695),(1671,1135035763589218428),(1672,9076856556085707235506),(1673,1062975419295498403),(1674,119686534126683053747281926),(1677,3501383072076922303766703468608220092350824471),(1678,77076142303916706933153812),(1679,1157550457016320096),(1680,1720444884026351671),(1681,1441187618846138397),(1682,9445881518900375281886),(1683,14765195412),(1684,131953543364757),(1685,229256563998812),(1689,9445818439364506919072),(1690,14093884498192558989367),(1692,7121294495048188510236),(1693,15235317908),(1695,1107989974220185766),(1697,842272647731773593),(1698,118210789040281),(1699,262469585527588075253608267780),(1700,115463853326514027334344751),(1703,128657491853384),(1704,4686036000204541804589),(1705,125359091237068),(1707,100066363891861),(1709,12550840493),(1710,11437553318590417379350),(1711,107598382906348209667743789),(1712,9408695264887715373203),(1714,1441205211435032607),(1715,1153060609606656188),(1718,9445872508948784300090),(1719,14765416596),(1723,837769047567384634),(1725,6641530511650326749316),(1726,9076761955202818662552),(1727,140754468692156),(1728,1044961021390069924),(1729,4612127416274806808596),(1730,1144036915530088609),(1731,1153027620096704657),(1732,9224480048271284650147),(1733,106389051217826614904102941),(1734,1058473471150235812),(1735,9335110950025614958756),(1737,14765711556),(1738,14430011485),(1739,74356870952116174965637269),(1740,869295345544568996),(1741,107764287570073),(1744,1044926384022159509),(1745,120960373129285),(1746,208915598630941),(1747,108202919607636519910105135),(1748,114859317003563826093137970),(1749,38388006927212796845596708),(1750,435579043897361967706576557386363226685446),(1751,980563363679048020811141709890),(1752,100615582802056),(1753,208915598680155),(1754,16577495188),(1755,106113409425558),(1756,14765162565),(1757,139101375537305),(1758,15385071003414905503812),(1762,11437553318590417379366),(1764,208915598762029),(1766,140200014921903),(1767,9445872482559699689625),(1769,138003474841748),(1772,91882088771732427979923472),(1773,11437409201753074081823),(1774,107605761608481292780216356),(1775,128658230165701),(1776,51177326554227825285614408649511403526),(1778,208915598762085),(1781,1053962173935091798),(1784,109413689352324),(1785,15637995687),(1786,87971199107205),(1788,7646782886665987351421507783270406),(1790,9224480046622352752787),(1791,815242252465094680),(1792,124809335029911),(1793,1387164214258737197),(1795,2150158270771006041674036698923024),(1797,15200689142615601750066),(1798,14093884496543895527471),(1799,982944340424173133789904551940),(1800,9297983254902872915992),(1801,8707894648065009942676),(1802,9334908288042517389469),(1803,1044931882184147077),(1804,127554959843461),(1805,127555161342085),(1806,1153060609606910171),(1807,74357830061199821733396616),(1808,125358419640452),(1815,1107986125593821343),(1816,980563363679120080605477978178),(1819,122060220711091),(1820,1153060608667246718),(1821,135252481073327),(1822,1044926384022159492),(1823,1044941228704391320),(1824,1107991623756079270),(1826,1112518865903722660),(1827,131955422699664),(1828,1144042962843959422),(1830,8634121187518869880996),(1831,7896026206651068596369),(1832,9445872508950931939516),(1833,9445872513899740799149),(1834,9445872513900143747260),(1835,99517748904069),(1836,99517748945029),(1838,628940037776913478527738871934),(1839,1112518866104737967),(1840,1062977070777794708),(1841,1062977070777917636),(1842,8191345281055680061597),(1843,855784545118765200),(1844,8080520683829603762316),(1845,1085497816955330684),(1847,138001259855996),(1848,9445881518900173955262),(1851,5152341174138245890498852180754595),(1852,517250301749810843667535316035428029693958),(1853,1711436584656314445),(1854,6936818041063988297868),(1855,1085496718383685796),(1856,2580791),(1857,1148520721598955670),(1858,486445391383273517),(1859,12214607926),(1860,16107995241),(1862,819754649057902646),(1863,7748194942241065255946335701008450),(1866,9445818439365111021728),(1869,1085473625820594336),(1870,9408947492308190380210),(1872,9335083946571134697635),(1874,13909408013969573388314),(1877,14765555733),(1878,860278798561755269),(1881,75566940555442764048277682),(1882,1148518522240049296),(1884,1085493417231163558),(1885,77380144857966264442298513),(1886,9445818464107210014865),(1888,1153060608666984621),(1890,1053967671761666148),(1891,783712657094131845),(1893,1053962173263577112),(1894,1085493416090173576),(1895,1153061708313092311),(1896,1026936176983048329),(1897,125358419640457),(1901,125908175495301),(1903,140204578537635),(1906,138004078829755),(1907,115460869079188),(1908,7895936133009253769302),(1909,4685765761137155276832),(1910,83569930969112),(1911,119686534126683053747314694),(1912,1080952981279621257),(1913,1026922973514604573),(1916,76473450488750592482508852),(1917,702618172557680668),(1918,933444572316526791981420437510),(1919,707149264204234897),(1920,1139541008321970204),(1921,963869837133758550),(1922,864790645331607616),(1925,842273746572271766),(1926,53171067135856878937199985573459329030),(1928,824255500577439880),(1929,779214005940240520),(1930,1765480330611736622),(1931,968374537212338308),(1932,8744738593318530015318),(1933,7084401007450525270044),(1934,32945885226412326380421124),(1935,968374537145229460),(1936,6678464537692285845532),(1937,1603406818917769252),(1938,16107880545),(1939,117660629868608),(1942,7895936130809961939030),(1943,824258247879975048),(1944,76775866375043098162421923),(1945,12148162713),(1946,12282405017),(1947,1387164214124453908),(1948,702597280158711836),(1949,17046683745),(1950,9445602263833278357649),(1951,125358419779732),(1952,837769594772398143),(1953,1153060608197222573),(1954,139100771754132),(1955,15302434957),(1957,4686035998006323896349),(1958,11437481259347111985199),(1959,2398355982999265452057),(1961,1139539363954925765),(1964,131953543389330),(1966,99516876472364),(1967,3210012722242485723161),(1968,1031424381300129846),(1969,99516809420947),(1970,1112518865903722669),(1971,864794494696104000),(1972,84122707067013),(1973,16912449633),(1974,99517748945042),(1976,6973553838894898053144),(1978,8412530533263460368412),(1979,1135006622973837436),(1980,1139510221795295290),(1983,1044935730676400291),(1984,1603340847951945795),(1988,1139548708125507612),(1989,9335183037310560976968),(1990,9408663733091710558361),(1991,1153060609002528941),(1992,968374536876777616),(1993,15385134050510616879154),(1996,139101174407331),(1998,6936791009019051409436),(1999,846776245681274924),(2000,9224480051020600803506),(2001,15301681255),(2003,815240603197677592),(2004,1026936174030258313),(2005,995398333597196435),(2007,633901773933556339514939736088),(2008,729669461498568728),(2009,128658230182036),(2010,1080952981279645842),(2011,68916889172723393220526228),(2013,138004079018171),(2015,51176616607985627868176104138421092356),(2017,125908846583941),(2019,68916040527927558104449156),(2022,6678451023594399088668),(2024,1387210952025743396),(2025,125359090729101),(2027,125354258882692),(2030,4685765761137155219481),(2034,123315045777652445849600045),(2035,7707630123940087290875945656098844),(2037,896319142197739652),(2040,114859390407716006636478486),(2041,572025878931382317),(2043,59488145704991954259066392983726997542),(2045,983017480915911197966488092676),(2048,138546787459173),(2049,107598382910851810972770309),(2051,76473450488750592482312220),(2052,1153060609002873052),(2054,7084410014100092207265),(2055,139104127500388),(2057,102266795630643),(2059,1148553159608295574),(2063,1085493416425816200),(2064,563000534916046868),(2065,4612122903329330618397),(2066,1387138925356883993),(2067,8707908163813304991892),(2068,58493130969887786238063657035741003806),(2069,100617461858437),(2070,75565427733252792946688133),(2072,103366375415852),(2073,77380144830940816776732848),(2075,824253850504642696),(2077,1135037413527871660),(2079,12886147136),(2080,117660629598233),(2082,105560163524672),(2083,105563317608512),(2084,75566534551416262752616611),(2086,1441205211434975261),(2087,1387164214527172653),(2088,1108003719121936531),(2090,15237582615918338859061),(2094,1085497817693896837),(2099,9334908288592877379765),(2100,1139548160517316765),(2102,1153027620231151791),(2106,38388006918205594973691949),(2107,995403830282887304),(2108,4259869779082362584854504896625700583462051846),(2109,520003631430057977516217198363040351952902),(2110,1697925785169862676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c00a800b1421 0x153426f44a1997a 0x1b6c359802d0016 0x36423644a38dba) (w 0x90c44644d1842e 0x257c1218bb88aa7 0x1886258859c8ae7 0x2542326c06d17a5)) (q (w 0x1b4105467980da 0x1bf6036875a8417 0x1ca3abc06d0fb1 0x1b43b7407380da) (w 0x1d7e036875e8eb7 0x1f8a3b7c06d0fb9 0x1b43ac47d980da 0x11a603684688eb3))) (q (q (w 0x335a3eec06d1521 0x1b409f47e380da 0x1fd60368d46827f 0x1db2404c06d1a35) (w 0x1b46d6476d80da 0x241e0368cb6915b 0x38c221ec06d0879 0x1b473c495180da)) (q (w 0x6e603681b892ab 0x37e24adc06d1ddd 0x1b4786497380da 0x25ee03689f892eb) (w 0x37824c6c06d1465 0x1b40c2499380da 0x265e0368d14830b 0x381a4cfc06d1fcd)))) (q (q (q (w 0x1b450949a380da 0x26b60368fe4934f 0xa4a1e7c06d079d 0x1b4658429380da) (w 0xf5e03683d6935f 0x2b6a08dc06d0235 0x1b454449b180da 0x26de0368efc9367)) (q (w 0x7a2001c06d0005 0x1b43e941e980da 0x271e03689e88fa7 0xdf2007c06d001d) (w 0x1b4160437d80da 0x1236036848c8583 0x1a6a036c06d1b5d 0x1bf24e5c079019a))) (q (q (w 0x26ac4ee49cf8ea6 0x1243e6875693b7 0xd224f4c52b13bb 0x1b0474e49ed874a) (w 0xcf62f7833c93e3 0x1af2020c5ff0081 0x39224fac31d0b5e 0x39324fcc5410a6a)) (q (w 0x7144444a099cfe 0x2f7a444c74303b2 0x39479f81331da2 0x167402089f89427) (w 0x91c3904041808a 0x15ac40c8ddf010e 0x165c5328d930ac6 0x131c76d80450bda))))) (q (q (q (q (w 0x1282020c041096e 0xeda519c5370a8e 0x11a21dbc6e90292 0x154a524c4830c16) (w 0x2bc19b45538b5e 0x2d142dc831314c2 0x107c0ec89a8815f 0x2252528c38f1846)) (q (w 0x2e4c2e34a5f8a5a 0x1e9c5068a231082 0x2c7434e4a6781ea 0x1b042b48728950b) (w 0x2a3616a80869513 0xa4a548ca0517e5 0x287c3c6840b011e 0xc5436583c1106a))) (q (q (w 0xe9424f8e548527 0x2b6e25b80a29537 0x41d2577c62f053d 0x33d44694b0b91de) (w 0x2cf61e68a2e9673 0x2cfe0e281d9010d 0x2a325a6ca630d35 0xab404a81938326)) (q (w 0x5743ac4a8d856a 0x120c287860f0b02 0x1bd41b783710816 0x28b442387b90f82) (w 0xf040f487d30f5e 0x11a20aec3150daa 0x1b2c30784830bee 0x20b41b78da50dea)))) (q (q (q (w 0x1f0c3e287b7107a 0xf0418a86d50f82 0x90c2f589ba88d3 0xe1c1fe45818432) (w 0xfac567460f8c0e 0x10840e28ace9377 0x1fcc2224b53883e 0x216c1b887930a22)) (q (w 0x12288c3150dae 0xa223f9cb0503b2 0x1b9c1c08ab51596 0x1084567886b031e) (w 0x17120c7c31f083e 0x15a2144c2050882 0x281437c45c58a02 0x7142b580a290d7))) (q (q (w 0x110e22187dc940b 0x280a3ebc7d7010d 0x159419e4b618c4e 0x1a5c16d8c1296cf) (w 0x26a41c14b8f8ba2 0x2e760e780869727 0x1a6a5d1c3c1001d 0x3fc4884ba9963a)) (q (w 0x6c3a947fb8ff6 0x30c15c81e5132e 0x10242058b65147e 0x1edc50f87ab06de) (w 0x7961878829106a 0x2422488c5430e11 0x13ec4e28543098e 0x2ee61018ddc9213)))))) (q (q (q (q (q (w 0x36e06d80cf1031 0x7e00f801d0675 0x33c77f8109010d 0x3fc33740cf81fe) (w 0xbc4126410981a2 0x13c54983fb04ce 0xa321fdc2210012 0x162471b466f8442)) (q (w 0x140426d8c9f0266 0x2674027849d00fa 0x2e647b183211032 0x2ed433780e5068a) (w 0x101c0d28132976b 0xf041a68a2d0f82 0x101c5e28964880f 0x9ac13382e1045e))) (q (q (w 0x253440c804f176a 0xc2c18f83211266 0x3947b18345093a 0x2ed65cc8f3e880f) (w 0x101e337840701ca 0x1c825e2c7d91e29 0x21da5e9c5eb0486 0x2f7e18e82431c5e)) (q (w 0x28725f0c7431a65 0x10ec6ca4407880e 0x2fe631786f897cf 0x1b245828c331681) (w 0x14c42cd85429683 0x3cec2a14bfb9e86 0x127c4f086f71a12 0x5c43a08308983b)))) (q (q (q (w 0x38bc26582d1163a 0x154c2f482df1116 0xb462d782431086 0x289416fc5fd1339) (w 0xb7e16f86ca8613 0x225c4838841105a 0x20ac16f47419312 0xc2216fc74113fe)) (q (w 0x10f23a0c2030c5e 0x1ffc59085c1018a 0x1a8c35086d10da6 0x17f43658a071056) (w 0xc2618481ff133a 0x123418980c51641 0x1b2c415883d1b4a 0x18b4314848d8b7a))) (q (q (w 0x1eac41e89069087 0xb7a445c8351056 0x225c314862d091a 0x1f2a16fc7411312) (w 0x1be4062847f087a 0x1ffc41e8b210b82 0x1a8c35086d10da6 0x10f63658a071056)) (q (w 0xb7e44b82df0611 0x27ea184c407122d 0x130a246c6bb0646 0x80c512474181e6) (w 0x175417d88909847 0x18f42d58a4b055a 0x37f2525c27d071e 0x90c4ec4c258646))))) (q (q (q (q (w 0x2a863a18aa093b3 0x1fca611c62f1845 0x1d0c20f47f38e86 0x3d0a3f9c3030fe6) (w 0x3e3a618cbfb0dee 0x3b42364c338dee 0x28a451d4c3b81b2 0x32942ed800e9453)) (q (w 0x1b3c1e68dc50e2e 0x31064148a7b145a 0x31163a181d70849 0x373a625c73f2011) (w 0x252446283030e7e 0x1742627c8a3126a 0x2dc05a4c5781e6 0xbbe1778b7e816b))) (q (q (w 0x3c6a62fcd391269 0x2efa62fcc5f071a 0x3ec2635c31f071a 0x206e451889b1036) (w 0xbcc2f5824104c5 0x31b61e68ca485e7 0x22fa63bc1850285 0x1bdc46a8e031a06)) (q (w 0x22fa63cc6df11b2 0x31e263dc85712ea 0x31e646c86f71e86 0x31e446282c318ed) (w 0xf346ae80f918f6 0xc3442b84f9118e 0x20a453d87b7145a 0x28ec41a87ab143e)))) (q (q (q (w 0x98c30288d481f3 0xcd445f81f9209e 0x109c3a783a9045e 0x75c3368303189e) (w 0x236437b80f90806 0x28b4186811709f2 0x28ec41a87ab1052 0x2d5c14a879881f3)) (q (w 0xf4c5b28a3f1416 0xc3442b88c9118a 0xc0c5c78262852b 0x235446c86050e86) (w 0xc3419a81f91c06 0x189c51d88350f56 0x10744f589a8971f 0x2e3c45f82f5071e))) (q (q (w 0x1c4c19b8b5f0182 0x20ac41e8295061a 0x1edc53d88350f56 0xa560eb8a3b1052) (w 0x236c14a8c41118d 0x232427c8a3b01f2 0x23c0dc40f990ae 0x3ce438b86610306)) (q (w 0x23241e68ca516ee 0x29ec51686cf10ae 0x28ec41a8a1f1052 0x231462f83068373) (w 0x156c4044295918e 0xf4c18a8b110286 0x75c46c8743052a 0x2d7c24181b9118e))))))) (q (q (q (q (q (q (w 0x45c46484f9188e 0x28b436780f91182 0x20f44148a7b0f6e 0x6e646d8a3b1056) (w 0x208c79080e113d9 0x6e41d28ac31f32 0x299214ac0f91182 0x150c270455b8a86)) (q (w 0x1b5c18a817e8cc3 0xa7467988c512ea 0xf3442b820f1596 0x348416381849013) (w 0xa74462874f0286 0xa761e6811710ae 0x202414e855b1e41 0x28b43db8a7b143e))) (q (q (w 0x231c51d8829106a 0x3e446081b9052a 0x236207cc4f9022e 0x1d0c74a41b98e7a) (w 0x3e427f889a852b 0xa762ab859681f3 0x26a2404c4fb1209 0x380c66648bf896e)) (q (w 0x1d4c4ad4b8fa01e 0x313e0698fb492b7 0x180430d8b0908b1 0x151c29b8725184e) (w 0x31de4f085f5179a 0x22415d818112f5 0x17c456f84090816 0x1b3454483bf15aa)))) (q (q (q (w 0x277c08d86f51292 0x23d44c0888f18ee 0x21043e287a1145a 0x27fc41586cb141a) (w 0x27044f085690d82 0x266263bc52515c6 0x3a243278c798bf6 0x1f6c4ef86f90c4e)) (q (w 0x210447a852518ee 0x27fc41586cb141a 0x31ee0788be898ef 0x22e42638c4f09b5) (w 0x31e43b289990a0a 0x252457189c111ea 0x1e8451689810236 0x1f144ff882b0d96))) (q (q (w 0x320e4478a0d1082 0x320c4ef87db15ed 0x1b2c47a8c771d12 0x330257bc9ff1056) (w 0x270410e8b091c8a 0x17b43a04b098bea 0x8bc2fa865f0bb6 0x277c43c8b088e83)) (q (w 0x1c5c38d86cf0aae 0x37140788e890e82 0x23d457b83cd1aba 0x27043d08a7b145a) (w 0x27fc41586cb15c6 0x340c47a471b95fe 0x2cb479247418dbe 0x41341708d8f1856))))) (q (q (q (q (w 0x3040fc83cd0fb6 0xc345108335001e 0x23d43658835143e 0x3a245d189490e82) (w 0x1d0638d888f1302 0x35c40d80e913ed 0x15445c78c0b01be 0x1b7c1ce86ed20d2)) (q (w 0x1d0446c80d782ee 0x2e8c4a4871b11ea 0x1d0644789811d12 0xaac1c0814502e1) (w 0x40b47348c2704fa 0xe6c6b0801700be 0x10f24fbc6e502ee 0x27dc46c843d9086))) (q (q (w 0x7e40ff8207077e 0xcd400789e10182 0x1d044ef8c411442 0x3a243658ba31292) (w 0xc344c0888f13a6 0x10da3a0c71b11ea 0x78426d8a651f86 0x1be433c85250ea6)) (q (w 0x1b042e28a6a95ef 0x79c0f184511382 0x1f43658829100e 0x23d4313864f0bf6) (w 0x405c6ef41e79332 0x36342f788251382 0x3c42fa85fb09f6 0x28b44168be90d96)))) (q (q (q (w 0x79c57b883b1082 0x409445c899911ea 0x1d340f181f90e36 0x223c4c087410b6e) (w 0x2d1c5c18c2a83cf 0x277c43c8531073a 0x7e43a088f503ce 0x58469541e791b2)) (q (w 0x277c5f787af0d9e 0x27845fd83cd1b8a 0x3143a681e703c6 0x100c4c0888f11b2) (w 0x16dc38d88f5061a 0x58600d80c10e82 0x309c1968fab076d 0x5dc6c68d8117aa))) (q (q (w 0x27dc4f041e78736 0x1b2c0078c41077e 0x260444781e70bea 0x56406b89df0e82) (w 0x58447a871b06da 0x21e206bc1f90182 0x2604447864f0582 0x2e8c63c874111ea)) (q (w 0x260444780d71292 0x58638d80f481af 0xc340b080d7066d 0xb8c37e40d78e36) (w 0xb74806416185ca 0x76a0f3cadd15aa 0x754043436d82d6 0xed614783b4876f)))))) (q (q (q (q (q (w 0x1c9449e81e70b2d 0x10da0f3c6c11512 0x7fc21e45c58996 0x20d43d58907040e) (w 0x2e6c4a4443d8d96 0x271c2a281cb01be 0x20ac41e843d11b2 0x3a2461186cb11ea)) (q (w 0x26644c0888f13a6 0x1d060e180868e37 0x13ec4e0482583aa 0x2c264cc8b2d13ef) (w 0x223c14985fb0581 0x36944d34b479302 0x7ec062883d0c62 0x2c8441589b10402))) (q (q (w 0x2e0e18686cb123e 0x2e146248c4d15f9 0x1b9c5c185f50bf6 0x223c06b8b471292) (w 0x16ac30488d91302 0xb4430e85529707 0x154c2ee89f68aa7 0x14d46138b83125e)) (q (w 0x266420185410a8a 0x26e44fb45538e36 0x2e0e4cc83270476 0x17ec7dd8c491899) (w 0x13ec59089491382 0x2e0c497830d168e 0x2c2400b80c10b5a 0x26642a98fc314ca)))) (q (q (q (w 0xc022a9cc290e36 0x2bfc2a94301898e 0x1c6e74486ca8aa7 0x3143d5874d16c9) (w 0x1b2c59088350196 0x16b410a85d10bea 0x156c7e18a1103c2 0x1f6c1878fdd1172)) (q (w 0x14c448888d91292 0x16dc24f88791a0e 0x2bfc2a18981111e 0x21e647a855313be) (w 0x3334488907b0fb5 0x28fc0608c7d17b6 0x2604447830f16ca 0x154c4ef8aff0a86))) (q (q (w 0x1eac4148a7b0f6e 0x2c546274a11906a 0xc945b8863f17b2 0x252436f839d0f8e) (w 0x277c2a186cb1422 0x35c49788f50aa6 0x30a443c8e8915fe 0x158c5f28a5a81af)) (q (w 0x277c2a184c91cca 0x20aa31fcaff0aa6 0x80c38d883512ae 0x18fc8078d010e37) (w 0x150c1cf8a6f0c4e 0x277c36f80d715fe 0x16dc38d439f8aa6 0x277c06b8aff0a86))))) (q (q (q (q (w 0x1fc231fc6270aa6 0x3834228833b0402 0xc4c4038a7b0f56 0x20d435186a50622) (w 0x27043658b211052 0x343436485fb13c2 0x35c4c0834b0b5e 0x27042fd8c4c8e37)) (q (w 0x24bc18684fb1642 0x172c62486bd0e36 0x266426c89250182 0x274c80784c918fa) (w 0x1b7c57f85430c7e 0x28622e5c55313be 0x1b7c6a28c4f00fa 0x30a42a184c709b6))) (q (q (w 0x25244978ae31382 0x18fe57f855313be 0x3a245968b91189d 0x3c4e088b90bea) (w 0x18fc1e68ae31e9e 0x23642e589110fb6 0x223c4a486df073e 0x277c57f85431302)) (q (w 0x84422c439f8aa6 0xb843c98263046e 0x103411782bb00e6 0x1f141a68d230812) (w 0x7843d08a0d145a 0x37c6278a3f11b2 0x26045d185f50182 0xc3c06b83c1111e)))) (q (q (q (w 0x2bfc2a18b09073e 0x22e2039c55313be 0xe7c1e08073145e 0x158c24f8eb280e7) (w 0x37c42788b211d12 0x351408389250182 0x131c6c986c9165a 0xc3c2a989df0a86)) (q (w 0x22e4039892f073e 0x1ce57e8aff172a 0x1384723809d0265 0x4640288c96873f) (w 0x2e457e455384c2 0x21c408385cb91ae 0x12e439d463f960a 0xb423c846d0cf6))) (q (q (w 0x1074151872d0266 0x1fec46b80b9171a 0xc9c31f81d300f2 0x1ae412185f30652) (w 0xb423c42a38b5e 0xf9c1ab867b0252 0x90c2d785f30546 0x74c03c88d70172)) (q (w 0xc9c19486b90c7e 0x4a40168bb28547 0x74c35d82a3020e 0x19ec2f942a38c7e) (w 0x172a2f9c4790872 0xa8e12182a31372 0x87c4dc83e70be5 0xc742168109041e)))))))) (q (q (q (q (q (q (q (w 0x16bc31f80790546 0x2e646b80b90486 0x14412e88810cf9 0x37aa05cc8d70172) (w 0x11b4083810989f6 0x21c423c880b08ee 0x19f45828329064e 0x2e4130804f00a2)) (q (w 0x3bc205cc24311ae 0x3112151c329064e 0x2c1440582a30a02 0xca4193804f00a2) (w 0xa8c12a83688547 0xbc59d42a38d5e 0x2b3c0e0893886d3 0x38c42c45cb8546))) (q (q (w 0x4641ac81308be7 0xa8e15185cb04c2 0x33b21acc5130ae9 0x1d0c4ef45cb89f2) (w 0x26422e5c5cb09f2 0x172c708863f985e 0x19f627d899c8cf7 0x26fc53b471b938a)) (q (w 0x24140fb827711d2 0x19ec38d84fb1016 0xd140818087022e 0x1aac1b080ff0246) (w 0x14475a8b05154a 0x105c1318261009e 0x1cb605c82a31372 0x26fc4de86051381)))) (q (q (q (w 0x209c0fb827711da 0x19ec38d872d1216 0x40c0918345010e 0x2a941b086ab01fe) (w 0x13c0288eb5160a 0x105c13189b904c2 0x105e15180b9022e 0x2dfc4f58c7f0259)) (q (w 0x25dc34889c08cf7 0x21c413826b004e 0x40c0838123159e 0x19ec5bf823b01fe) (w 0x3cb238dc417047e 0x4c46fa80511682 0x2dfc11d82a30e36 0xa8e20b823f0cf6))) (q (q (w 0xa8a38dc0e3104d 0x34c405472d89f6 0x2dfc11d8df50e5a 0x1cb620b823f0cf6) (w 0x3fc11d80e31015 0x105c11f872d0cf6 0x462151c2a309f6 0x2e34043411985de)) (q (w 0x323a20bc10306b6 0x142a98acf0822 0x105a002c2a30232 0x105e002823f0546) (w 0xa8c0288255192d 0x243a002c0050232 0x4c2151c9130c0a 0x1608c8417000a))))) (q (q (q (q (w 0xd8208cc0d30e35 0x141288051160a 0x2b4c5bf8128882f 0x19ee016880a8aa7) (w 0x1438dc6bb1e7d 0x2c14209804a8e5b 0x1cfc232872d06c6 0x86c47489bf1336)) (q (w 0x2fac4ce8995005a 0x1412980b900fe 0x9bc09b84428827 0xdc44d784c104e6) (w 0x1e843db905516ae 0x27ac0608ae10672 0x266c39f8bad119a 0xefc58289bf0112))) (q (q (w 0x7841068ba511d2 0x1b5c23a84131016 0x7e4720893b061e 0x21d400282530bea) (w 0x1f46a2899112ce 0x2fac4ce89950b42 0x2442137c0b900fe 0x2d44313827389f2)) (q (w 0x24ec60487a71446 0x26fc4cd866d0e7e 0x34c405820d11d2 0x3cfc0fc80c1005a) (w 0x267413786ad0d52 0x144ca807f17d6 0x2e403e8d451322 0x3fc069855284df)))) (q (q (q (w 0x9be13789048673 0x104e0028211041e 0x202c10f822304dd 0x9be00283390826) (w 0x1404209c1d70265 0x110e1378005005a 0x12dc232cc690b39 0x1fc6228743160a)) (q (w 0x96c05c820d0422 0x2c12260c1d7000a 0x75c622874315b6 0x130423b8579002e) (w 0x75c209893901be 0x3514002825b09f2 0x1c4c19c80b900fa 0x2eb428084c084b7))) (q (q (w 0x26f44df89c30e7e 0x83410888ed00fe 0x96c4138f031216 0x1f46a2826f000a) (w 0x96e22183390172 0x27141088beb00fd 0x13ec00280b9104e 0x2e403e8d450672)) (q (w 0x1fe137844304b6 0x202c12dc4fb104d 0x24e45678b1904df 0x2e42ee878716fe) (w 0xf9464744438672 0x140f58b19159e 0x26744df85ca87cb 0x13ec48288e9132a)))))) (q (q (q (q (q (w 0x36ac31f89c28983 0x26f447685fb0b42 0x13062608991138a 0x15d428d8dd30e5d) (w 0x12e423784710912 0xd7c5c684c117d6 0x21c134897706b6 0x154c2098103159e)) (q (w 0x88c01680290436 0xce46008443043e 0x140fc80b90bba 0x1fc1f2878716fe) (w 0x2e6014897680ff 0x41c07f802304dd 0x8e002807f082e 0x24c137c6ad1e7d))) (q (q (w 0x14011821104ba 0x1603f84170246 0xd841f78e7f0515 0xb2c58e82f90206) (w 0x8ec1088c75116e 0x34c05f4023864e 0x95471781990d5a 0x1fe07f8329163a)) (q (w 0x664131823f010d 0x282203fc05100fe 0xd9473386ab029a 0x1440698aa900fe) (w 0x8c40580ff0652 0x212c5b2407f809e 0x24ec18786d706e2 0x4d40cc808707da)))) (q (q (q (w 0xd841df80d31552 0x267403f81f904a2 0xca407f89051d6a 0x13c028880b00e2) (w 0x266455d807f8046 0x17dc4ca80ff0bea 0x38c09740938bf6 0x202c5498b1d0206)) (q (w 0x2654011807f0126 0x17d42fd85f71332 0x40c76388cc8127 0xb8458e82f1209a) (w 0x254c011880b1526 0xefc70a414d800a 0x102449d899b0616 0x80c8278ae9066a))) (q (q (w 0xbe482688e9119a 0x2b478e425185c2 0x2d4400f82558622 0x80c58f8bb9066a) (w 0x1ffc41a87ab10ea 0x385a145c6cb1056 0x83413142cb809e 0xb2c405823b0673)) (q (w 0x1eac128828b11d2 0x5344ca882b107a 0x24c3658835143e 0x38ea128c00512a6) (w 0x7e45b2893b04de 0x2c74043823f04c6 0x287c3d5814d04a2 0x53604986cb106a))))) (q (q (q (q (w 0x2b144cd843b0cc1 0x3ad4474899d11de 0x202c4ca8327041a 0x9a470d81f900fe) (w 0x2c74043823f04c6 0x70c096426f829a 0x5360a6826f0206 0xc140ea84b70171)) (q (w 0x201c37b8ff68173 0x1dfc41486271336 0x23a42d08ab3053e 0x8bc111821b132a) (w 0x2c6413481f91016 0x9be028830504d6 0x28fc0918b251275 0x20d411f87ab04d2))) (q (q (w 0x9443658b1d010e 0x24c137814d0182 0x23a417c833884a3 0x202c4ca823b0516) (w 0xce6049804f00fe 0xd7e1358b190cf5 0x2c7408181c30261 0x534128833906be)) (q (w 0x99a0a6c09304de 0x40aa128c23b041e 0x944405826f81c2 0x202c1078ad084a3) (w 0x241418e8251009e 0x39424e414d829a 0x754099425193e6 0x26e44c88eb509f2)))) (q (q (q (w 0x1eac18983348673 0x7424088350f96 0x2c7c14f8ac50d96 0x24c0f0820d11d2) (w 0x9ca1afc1f910ea 0x189c4c886f70946 0x23bc14f85dd1336 0x9ce10d88e903f2)) (q (w 0x9cc4ce871b0671 0xd7c4058c01005a 0x181453b825304ba 0x9761288905029a) (w 0x12a139ca5514a5 0xa844c884f903aa 0x9cc18587551d6a 0xedc099404b8126))) (q (q (w 0xa8627c80e30b46 0x13c15085dd1321 0x23a417c8261047e 0x28fa025c04f0096) (w 0xc3c1e38b650f32 0x23a4619893b0543 0x2d4219cc96710ea 0x2c7c5298bb904aa)) (q (w 0x1ffc41a87ab0406 0x4ca12ac6cb1056 0x266c21e88cd0376 0xbe4130823f0672) (w 0x1eac41e825511d2 0x20d441587b714f6 0x267436580e31052 0x24c00c804f0096))))))) (q (q (q (q (q (q (w 0x53453b896710ea 0x144a98251120a 0xa844ce404b84ba 0x29ec3d58f8d1276) (w 0x20d417c8b150f6e 0x1dfc36588e91052 0x254c4b388750126 0x7412a42a1800a)) (q (w 0x761018b1f158a 0xc9c7c683051d69 0x1eac19c899a84ab 0xa8400e87b714f6) (w 0x26743658829106a 0x974025880b04aa 0x53453b8251120a 0x21d400289530126))) (q (q (w 0xc9c75a401d9332 0x5361748f108097 0x1fa128cdb10039 0xa2c4ca899914ee) (w 0x241203fc2510126 0x3d8a03fc07f1e6a 0x2c9404342518432 0xf1c67d414b8296)) (q (w 0x1d2c0a5425d8dae 0x1c4c12e893b1636 0x2aa409a800512a6 0xa2e19480d301fe) (w 0xa861df8b790251 0x1b0c75a836500a2 0x287c069828b133a 0x1b2c41488350f6e)))) (q (q (q (w 0x94448280ff0652 0x1fc474800512a6 0xd9200ec093003a 0x3fc19486c30542) (w 0x1b2c41a8a1f01a6 0x1d2c098407f80a2 0x14407f807f04a3 0x30744f1407f8126)) (q (w 0x6c0fd875d1366 0x413c51f8b6513ae 0x1eac4c48897014e 0x1fc75a86cb106a) (w 0xd92145c0930652 0x21c05f83ef0d5a 0x253405fcb250296 0x1fc75a80ff0516))) (q (q (w 0x2fa0a5c0d30652 0x169c3a640bf8652 0xff2145c45115d6 0xd843f88199056e) (w 0x2714145822f03c6 0xd2c06585dd1552 0x3fc19480a7000a 0x33a145c989112e)) (q (w 0xca44dc84cf047e 0x33c27d89c4819f 0x28fc5b2828b11ba 0x52c06980bf129a) (w 0x20a441a88070f56 0x3fc03f8eb50d96 0x1fe00e80930652 0x33e59283ef010d))))) (q (q (q (q (w 0x984099823f076d 0x2c7412a8827009e 0x14402588268297 0x52c039404b809e) (w 0x4cc01389768297 0xb8428081d50b16 0x1cdc039402795e6 0x1cbc1ba80270362)) (q (w 0x1b941f886c30cbe 0x9c30685e0804f 0x16945d2822f104e 0xc3c75a894107e2) (w 0x12c361830b0d4a 0x12c2d1814a804f 0x1eac19a81f90a02 0x2c8406086cb106a))) (q (q (w 0x1c4c03f801d0126 0x1fc00e8093004e 0x140449140278e26 0x9e00e807d004e) (w 0x52e41381191ed1 0x30451f80cf1281 0x694098812d00a2 0x52c56c83bf0816)) (q (w 0x7dc1088fa8819f 0x38ec13f86ab0d5a 0x28fa13fc23b064e 0x1edc3f7825d02b6) (w 0x20d43d58a1f1052 0x976028808682b7 0x256a13fc13304fe 0x1a8c18982011c1a)))) (q (q (q (w 0x9fc06083370676 0x22da13fc1e1034a 0x1cc4c989bd0c0a 0xb8417282e307a2) (w 0x23b413f8af30816 0x29ec4b8887f162a 0x20d43d58a1f1052 0x9fe365815b1282)) (q (w 0x38ec1308c011b69 0x2bcc04382e1047e 0x13c09981a50e96 0x40c13f88270232) (w 0x20d43d58a1f019e 0x2714365815b1282 0x4bc04c80be819f 0x33c07f80d31636))) (q (q (w 0x2714365815b1282 0x21c7858826819f 0x2d0c06f8eff1d8e 0x3c2c0a5427f964a) (w 0x4b402880bf03be 0x2fe13f8005025e 0x4bc09680510e81 0x94205fcb25017e)) (q (w 0x2b641f7808700a2 0x2c9c59280bf0232 0x17d458689bc817f 0x144ac80cf163e) (w 0x52c43b80728297 0x2c5446885a511da 0x37c091890b0476 0x256406080e50232)))))) (q (q (q (q (q (w 0x2fc0818325000a 0x11d412484388297 0x16bc12185eb13fa 0x115c4c885fd019e) (w 0x77e0028959009e 0x77c22e85f7019d 0x21da128c00512b2 0x2c840d285f71272)) (q (w 0x52c4a0830f19b2 0x271412881df0182 0x2564039800512b2 0x24c067414b800a) (w 0x52c4de845712be 0x242a067c00512b2 0x3c62067c0cf1e6a 0x86c43382ab1cd2))) (q (q (w 0x209c0b8805f1342 0x2d0c1cd81770206 0x6120a5c0df017e 0x287c4b987190586) (w 0x20a441a87b714f6 0x61618783c70dae 0x270c73786270239 0x23b41018c230faa)) (q (w 0x1eac3ff89410296 0x1b2c41a882b030a 0x3cd4485897110fe 0x25644e2811701be) (w 0x47606788d1000a 0x47608e85fd1321 0x2f740a5c60500e5 0x21c0a58cb283bf)))) (q (q (q (w 0x8ec10885ad0472 0x2fc08181df104e 0x1b2c0c289411686 0x26f422b895f0126) (w 0x234479a890b023a 0x21fc08b89c5019e 0x2fe002895912e2 0x2fc002802712b1)) (q (w 0x4ca067c26f1216 0x33c46881bb1dd2 0x13c22b895f00f2 0x52c35c8b84819f) (w 0x9bc485800512b2 0x33e06780bf1d6a 0x1c4081c07f1215 0x144ac80cf104e))) (q (q (w 0x115c4af80bf0e26 0x12c70f89c0819f 0x44193823b0422 0x33e05f86c3019e) (w 0x333a08ecb651215 0xc7448586bb0616 0x33c4de89910bf2 0x2fc36186b90966)) (q (w 0x21bc4e0414b88ae 0x279c05c41df817e 0x1dc4e08b1d04d6 0xc144e040b980a2) (w 0x2fc75a80511632 0x209c7978acc8473 0x1dc4e08b1d00a2 0x8e405c80bf1d6a))))) (q (q (q (q (w 0x2e605f8eb5019e 0x9ac41382190205 0x2e481b82f71c32 0x3ad403b805103be) (w 0x1c4c00289590296 0x1640264103817e 0xcc02b8c8880b3 0x1fc013882711a2)) (q (w 0x94c08c849d1216 0x256411f823b04b2 0xce05f8713000a 0x2ba44688dbb1385) (w 0x2564815890b004e 0x20d43d580bf000a 0x17ac365882b107a 0x17d406789bd1382))) (q (q (w 0x4744a040578206 0x9542d281f91e06 0x2fc3618475064e 0x209c08c8056823b) (w 0x1b2c41a87ab023a 0x17ac01984750bea 0x2fc36181031382 0x15e10682548067)) (q (w 0x3ba402f804d1911 0x12c41388d1029a 0x144ac807f004e 0x162026c0bf0e26) (w 0x2fcc0ea405981c2 0x2df406881291282 0x14402c882701fe 0x2bec75a88d11386)))) (q (q (q (w 0x134485831d1606 0x15c365882b107a 0x11d4413404d817e 0x15c02682530436) (w 0x27042f5803311da 0x2fc36181030bea 0x2e843488e708067 0x3b1c3ba80a506b6)) (q (w 0x53436181bb1912 0xbe4157826104d6 0x9c24e890a809b 0x197c313804d11a2) (w 0x201c3ff85e10b82 0x8bc36588291056 0x1d413080930b42 0x2fc002895905f2))) (q (q (w 0xbc21d80cf137a 0x12c4e080330056 0x300421988ed017e 0x174242404d8066) (w 0x36c202bc4710922 0x1661948eb500a2 0x2fa026c0bf009a 0x12dc052405980b2)) (q (w 0x9c4f388d10396 0x9e05f800512b2 0x2704013902b1215 0xa3c75a80b904ae) (w 0x2fc0258243009a 0x164219802b005e 0x17dc5d740278066 0xc9448589410406))))))))) (q (q (q (q (q (q (q (q (w 0x90c2d08027063a 0xcc21d80cf137a 0x1ad43934027809a 0x387c343869315ba) (w 0x99c13086c3060a 0x11d40258c011382 0xcc05f86c3004e 0x3c0c5d7890a804f)) (q (w 0x17dc4e08e1f03f2 0x16944a081df0b42 0x44193823b0096 0x26f4019843b004e) (w 0x9e05f86c3019e 0x9c08385dd10e1 0x7541aa8a4c8057 0x1b240838df51d5a))) (q (q (w 0x4c2017c0270056 0x3182019c05103aa 0xcc04381a100fa 0x3c5c4dc823f0486) (w 0xac0138107005e 0xd547568f16805f 0x12e0158027020e 0x90a026ca2b0d95)) (q (w 0x9c02589b90bba 0x9a025c4f9004f 0x5bc2ce40599012 0x144052813308ca) (w 0x13ec00e405d83aa 0x24e21d8ac480ff 0x33cc46d40a589c2 0x2fe1e0804c8173)))) (q (q (q (w 0x1892067cb892075 0x65c29140d18506 0x16cc31186bc8207 0x476319896c8233) (w 0x4a6192838f1c82 0x52e4928d7b09b5 0x1d0c0a6cb3f0849 0x53639d814c82df)) (q (w 0x65e0e585450b2d 0x6ee29d86dd0fc9 0x21520eac4cb1eb9 0x1cdc4e641df8506) (w 0x9462d781de8473 0x23a212ac3c70099 0x2a3c5b942578a0a 0xc745ae834501ca))) (q (q (w 0x96626384cb0d5a 0x13ec47442678d66 0x95e12b889d004e 0x3c72137c4fb004d) (w 0x1f541888313003e 0x1e6a13fc3351bba 0xa2e06187f10622 0x8d2150c1f918ad)) (q (w 0x114c2ef85e3058e 0x30c3a887cf0f1e 0x81c0ff88070f56 0x1b2c5628829106a) (w 0x16842fb850509fe 0xb2415f8408856f 0x8e63728238857f 0x102215fc2bf0cc5))))) (q (q (q (q (w 0x16842f0845f058a 0xbde2a28b2c85d3 0x7e406085251c25 0x1eac5b28a3f15e2) (w 0x189c415883d106a 0xca667688d2860b 0x1a7219cc3271b11 0x71451343558bd6)) (q (w 0xb36166841e838b 0x1d0c21081c5083d 0xd7e18c865c838b 0xd8636886d30ead) (w 0x32ea1b2d07916c9 0x34941c389431d9e 0x23d436085690e6e 0x15a43608a6b00fa))) (q (q (w 0xdd627d88ed0a02 0x1b2c415883d188d 0x1a642fd85fe876f 0x23d44788b1d0c6a) (w 0x4141db85f50bfa 0x161c2c688f71592 0x227428085250a86 0x13ec47684c70a0a)) (q (w 0x263c340866687cb 0x3cc5c28a65102e 0x17ec47a88f10bda 0x13ec47685f50bfa) (w 0x237a1f6c505113a 0x238406080e5007e 0x141444e84db04ae 0x95e27d88ed098e)))) (q (q (q (w 0xf9447c43ed87da 0x150429a8cbb06ea 0x1a5a1f2c50107da 0x282431a83ed849e) (w 0x17b407985ff0e42 0x17f42fd88f511e2 0xdd447c83b70bea 0x150429a88f71976)) (q (w 0x23b428085250a86 0x98a1bac3e509f6 0x8f433383e58d0a 0x299440b8211131e) (w 0x23d447885ed1db6 0x22742fa85fd0bf6 0x13ec47684c70a0a 0xdd412b43ef86ea))) (q (q (w 0xe1c397425787de 0xfbe37b900886eb 0x15d2105c0c50415 0x167220bc7270342) (w 0x29cc564439f873e 0x2b245398c8a8887 0x196222ec4c90ac6 0x3cc2e985d5008a)) (q (w 0x16b419586bc88cb 0x95e12b88e888eb 0x1072240c0511351 0x10762f883bf159e) (w 0x2442242c6010e5d 0x1c0ab44a38db2 0x143c241813e82af 0x1bd40c380b108d2)))))) (q (q (q (q (q (w 0x1b540f483710de6 0xd3c3e1883d0f6e 0xf0418a87c1145a 0x61e202800e827f) (w 0x24b20f4c3c91e99 0x17b454344698e6e 0x3e4c3ab44b3898e 0xcd462380af0b72)) (q (w 0x18a431687ab107a 0x1b2c50188351056 0x333225cce0b0d9e 0xe340c744c188f6) (w 0x133e666870a831f 0x41220a7c2ef029d 0x129a177c6e70656 0x1bdc4b044a78dae))) (q (q (w 0x143e364833889ff 0x8b428dc24104c1 0x154e37b8910845b 0x156c5e48fb71b75) (w 0x37c2a881970396 0x162e28188aa832f 0x24422d1cebb0975 0x1c144a9849f0a02)) (q (w 0x13fc38445a5966a 0x13fe59a849f0b4a 0xcd20dfc1bf1739 0x2b3c34b45a58402) (w 0x17bc1c385eb059e 0x105c69242cf8d7e 0xb1411a44178cd2 0xb161648da6846b)))) (q (q (q (w 0x6ae0d581b70eb5 0x24c445080d51231 0x6de2fe828881ab 0xa2648e802f114d) (w 0xc745d28fa71dcd 0x16ce1018b2e8b4f 0x169c45e889f0fc6 0x1b242638a6b0ad2)) (q (w 0xd2c144802f1162 0x1cdc21f45b9877e 0x131c45e86c10ad2 0x228445888b9079a) (w 0xf34184443f877e 0x16cc06a43099c06 0x24cc3f18805078e 0x2502184c3090512))) (q (q (w 0x380c1e0890b0d12 0x10fc1848301124e 0x419a184c07d0b72 0x18bc505443f8732) (w 0xb9428283088b67 0xf40db8af3009a 0x20ac40387ab0ffe 0x17f43658829106a)) (q (w 0x6de27d85010b42 0x1b6c36e84a10ec1 0xea44a543099222 0x31c79b45b9871e) (w 0x177e5f18ef28b97 0x109a2f1c4c71809 0x208a2fcc4211376 0xa6653e8f210532))))) (q (q (q (q (w 0xea4460904f04ad 0xea412b460d99ee 0xa6656582988c47 0x303c14382d30985) (w 0x2dfc1f4906c850f 0x6c454142d38bf2 0x66c4f2838a8bf3 0x66e56a87290e4e)) (q (w 0x95a2fcc52d0bf1 0x14b46c546339d82 0x19762b68ace8c7f 0x2daa1c7c38f04ad) (w 0x18dc77c46618a9a 0x19ee17e82568cc7 0x1f9c626832d105d 0x1e52343c4c70dca))) (q (q (w 0x95a2b9c5730486 0x2f9c2e0469198aa 0x1afe28289048d27 0x1c6e18a83d316ad) (w 0x1cb648785fd1209 0x1a0430388250145 0x20bc333898f0d06 0x17f448784c71db6)) (q (w 0x30d448285010bf6 0x227c36585f51216 0x17ec48247418d7e 0x1d04489474b8bda) (w 0x1d0648586cb0e96 0x1bec10880d3105d 0x3b6c1e68c071412 0x158c487891701e6)))) (q (q (q (w 0x14042fd85fd0ad2 0x155c48984c7120a 0x17d435f889f0e82 0x1bee48588ff0d96) (w 0x60418c877d02c1 0x27441178353069a 0x102420582a31226 0xc6607985b710ba)) (q (w 0xdd42748edb0d0d 0x3cc37285ed0d1a 0x28b418c83bf1226 0x242c41a8a1f1052) (w 0x26dc47e8c6d122e 0x240447f86fb10ba 0x1a843494319822e 0x18bc2fe86f30df2))) (q (q (w 0x20ac41e87ff1216 0x179c44f43538df6 0x240463689170632 0x243c37d88ff0696) (w 0x263218cc90506a6 0x102c67486310a12 0x280c6038b77188e 0x20a453d83cd0d9e)) (q (w 0x20ac41e8835143e 0xefc2928ff086a7 0x13bc39481e701e2 0x28b42b489130e6e) (w 0x1f4415883d1052 0x245c372890b0d82 0xa4c47e86fb06a6 0x240448283190bf6))))))) (q (q (q (q (q (q (w 0x2414280885d11fe 0x103c1e5898c83cf 0x1bfc3b743198816 0x25d43af8da5135a) (w 0xd4e20482e51b92 0x10920f3c80903cd 0x1ca21bac1d70e76 0x53639d814d0cba)) (q (w 0x13a6687854b119d 0x13a627485470a91 0x274126cb190499 0x152625d88af00f2) (w 0x95a2a5c69d06e6 0x16c421c421d843a 0x1a1e3d28b648cbb 0x5400580130869))) (q (q (w 0x85610a82568d27 0x13d205bc0b701dd 0x1c842ff85ed08ae 0x1bfe1868a5e8df7) (w 0xf4c5888e8106e1 0x40223a0c6cf062a 0x13a23a5c6c51ea6 0x14942cb44e98a72)) (q (w 0x3d453c830d112a 0x131c50945398d9e 0x292438b475183ae 0xdc440687b9109a) (w 0x1d561e986cf061a 0x16523bac6051ec9 0x1dec59684b10242 0x1e1e02c88fa8efb)))) (q (q (q (w 0x1af23c7ca6d04ad 0x191412b4793949e 0x244439e88b88c8b 0x17dc50147958c4e) (w 0x464765479b86d6 0x364c1ad8fa70a82 0x86418e85a709ba 0x3efa3d2c6c9098e)) (q (w 0x222c18983110f56 0x227c36584b9106a 0x10ec2df84410f4a 0x18bc12b8853114e) (w 0x206c63344419156 0xc3c19988431926 0x1b2c25c8ac51056 0x214c45387a5113e))) (q (q (w 0x158c220862f04ae 0x1b2403e8a7f14d6 0x17dc3cd88ab0a02 0xe6c44d47a586d6) (w 0x7e442188a3056a 0x229c25c8ac5061e 0x95c31385f710a6 0x7d473b47c38c5e)) (q (w 0xabc1ca835b1f4e 0x8641a085a7093a 0x1e947a387c3113e 0x29ac53f85630882) (w 0x100c455807d0a02 0xdac2fb85b70e26 0x18bc12b82f90c4e 0x1b2426388b90f36))))) (q (q (q (q (w 0x3e9c64041f594b6 0x3dc444f831f1626 0x1b2c1498c411146 0x95c17c81f51142) (w 0x17dc3cd86270c5e 0x22e41b58853114e 0x296c03e851483eb 0x39147d38ddf1646)) (q (w 0xd0663285d10bae 0x281c220c5fb1155 0x88403783410c4e 0x1104007406f8c0a) (w 0x229c1e6806f113e 0x22d4367836b10a6 0x318a037c8b903ea 0x364c0fc80c10a4a))) (q (q (w 0x296c2eb8e6309ba 0x84473f43418c0a 0x158c0858ecb107e 0x14043648a6b14fe) (w 0x111c4558a5b00fa 0x25aa220c6050896 0x228c67c8bbb077e 0x408444d83bd0502)) (q (w 0x3b2c29a853d0a2e 0x100c44f83410c86 0x1b243028b6f0e8a 0x287c26384dd0182) (w 0x364c29286f5108e 0x1bc450844114b6 0x7d445a836b1172 0x2b2a1a0c8bb0d9e)))) (q (q (q (w 0x13741a08fa71e62 0x110452d84c70d92 0x7d445a806f1142 0x22e41b587130806) (w 0x1dec52d406f9176 0x1320fac59d0962 0xf1c2fb81f5034a 0x28c480488a3116a)) (q (w 0x1bc45c836b0e7a 0x2bb42a1434195da 0x3a121a0c06f0682 0x1b7c61982570f2a) (w 0x20d450f87ef1146 0x7d42fb81a50d96 0x2bb42a183ef116a 0x1bc1a0889f0dee))) (q (q (w 0x3422037c36b1172 0x56c0c243418e7a 0x18dc32384a082b7 0x89e1138256830b) (w 0xcf639b85690679 0x9fa17fc2ff04ad 0x17dc280836b8406 0x20ac3ff88350f56)) (q (w 0x20ec08d44419566 0x46e3dd87b70f62 0x5fc15cc2b912f5 0x1e34047811b06de) (w 0xf0436a813f0816 0x6ec765411b862a 0x1cc432386410c6e 0x4fe03788bd1172)))))) (q (q (q (q (q (w 0x22921b7c73d0945 0x1a0c3958aad027e 0x3b2c2b2873d096e 0x164a09fc6470c6e) (w 0x3b2c2b2813f0e7a 0x150c1b786470c6e 0x2e1c1d28fae827f 0x191c65c88d286df)) (q (w 0x128e39e85430e22 0x2fd42d0822d167d 0x24942dd81f50502 0x17f452d84c709b6) (w 0x128c1d583031156 0x95c80488b50406 0x150c1b7889f19a2 0x4fc45e806f114a))) (q (q (w 0x158c2cb413f8e7a 0x4fe09f88b883eb 0x4fa116cb05083d 0xebc12b428195da) (w 0xebe03788a486df 0x1cfc17e849719a1 0x41e217ec6530752 0xea651687b714f6)) (q (w 0x29f47d38dff13d9 0x13d2251c3a51f32 0x3bec4684517845e 0xffe1ff82568b4f) (w 0x95a2ebc8250c41 0x1e360eb864397c2 0x4c609880b30265 0x3de44d80f711a1)))) (q (q (q (w 0x131c360856909e1 0x1afe35f889e8f2b 0x246a3cdc0c1007d 0x10cc26e47a5804e) (w 0xaae15582568f63 0x1eee2fb888b0d95 0x36940ff82070415 0x1eec64e8c930df2)) (q (w 0x20ac41e877f0a5a 0x9fa105c5f70d96 0x20ac3ff88350f56 0x20a45168b970f77) (w 0x1f0e18685f70d96 0x114c3698bc5178d 0xd7c3e880af0466 0x259c3bb84b900da))) (q (q (w 0x1eac40384f90c5a 0x20a45168b97106a 0x379410381ff061a 0x20f428085030f86) (w 0x1b62fb86cb1056 0x17041388f8113d1 0x16846f2806d0df2 0x1b2c415883d0ffe)) (q (w 0x14043e182070bee 0x6360c68dda80db 0x8ce16382c915bd 0x95a0a7c14f1945) (w 0x7045bd427184f2 0x40409640818102 0x34a47ac89ec8383 0x9e67cc83a514fa))))) (q (q (q (q (w 0xb1e110831f0689 0x5a164cf590691 0x2702229cacb1586 0x266428084fb05ee) (w 0x1f0e1108b0e85ef 0x107607881050839 0x258217bc0df05ed 0x165a3e5c91300e6)) (q (w 0xbdc61447cf8ad2 0xee4147811a85ef 0x24bc26d854313be 0x223c0728f351732) (w 0x244c4a482f71302 0x1323e8c96100e6 0x1f4461447e5835a 0x1f9e35c897c8fa3))) (q (q (w 0xb22229c20908a5 0xb265658a7d1a52 0x258403989130fa2 0x140c14688b88fa3) (w 0x1cc48982210fa2 0x3cd4489428d92c2 0x1323f8caa300e6 0x1fc449783c11d12)) (q (w 0x1f440d88949051a 0xa364b082f711b2 0x165a3e8c5410295 0x2b3c1dd856d0a86) (w 0x1cec16981d705ea 0xb4c68e837485a7 0x178c4fb42d38662 0x22e416989e11332)))) (q (q (q (w 0xa3419b87a1172a 0xb4e4a482f7062a 0x75c2a18ced073d 0x14a40af8754873f) (w 0x2ab44f0837d0f92 0xeec14782f5084a 0x25244c0888f0136 0x277c23089eb0662)) (q (w 0x22e40eb8413073e 0x30417b88d9018e 0x311a04dc28d05a6 0x1ee441e837102be) (w 0x27841e98b110f5e 0x277c36a809b0e76 0x22e423080f1073e 0x236416980c1018e))) (q (q (w 0x252418a828d05ee 0x57e5cc8a128137 0x244c169c0e51851 0x26c48987c30136) (w 0x277c6108a0686fb 0x13c209439f9d12 0x252436a839e8eab 0xb241d0825706fa)) (q (w 0x26c489827913be 0x141445c409b851a 0x26c4978999000a 0x95a04dcaff051a) (w 0x19343b442799626 0x311c292852f09b6 0x314065883d1b4a 0xfc414882b0182)))))))) (q (q (q (q (q (q (w 0x236444786cf0d96 0x14497830d05ee 0x2e5445c807312c2 0x97c722819a851b) (w 0xdd46248051159e 0x22e43aa84130e76 0x26c1f086e5172a 0x18c47fd83608337)) (q (w 0x7e4280819a84bf 0x1b2c41a87ab066a 0x2664002892f061a 0xa344f089d30182) (w 0x22e4313807312c2 0x24bc1868b21172a 0x25845ca88b9000a 0x2afc1ba419b80e6))) (q (q (w 0xf840cd862f0416 0x2604447828d13c2 0x258404d82f711b2 0x31e45ca88b900e6) (w 0xa16142809a8337 0x95c61080e5058d 0x26c0cd8913050a 0xd120cdcb951172)) (q (w 0x26c18f820f05a6 0x20f43a98678850b 0x2bbc415820503fa 0x66c4c0888f0d96) (w 0x274c22c82f711b2 0x2e5445c80a700e2 0x2e5472c88b883fb 0x5a102c09b063e)))) (q (q (q (w 0x5e0fe8205050a 0x26c00b8d5b04ad 0xa3439d89e0802f 0x223c4e984590416) (w 0x258417b88d91302 0x7f600b891300e6 0x32c415883d15ed 0xfc36580c1018a)) (q (w 0xaa40fe89990bf6 0x26c4c0888f04ae 0x24bc17b88d90336 0x244c0398961000a) (w 0x7f65ca88b9002e 0x260444789b10d95 0x66c17b88d903fa 0x1cc4b08005125e))) (q (q (w 0x2e5445c80171226 0xe4c61f401798f2 0x66e03989610136 0x114a0fec01713be) (w 0x277c0fe89130732 0x2e5445c809b002e 0x17a41508334802f 0x20d431389d30f56)) (q (w 0x223c3658a070972 0x7f636780171302 0x3b9427d8c4d1381 0x217c102c9991892) (w 0x189c74480f3170a 0x7f42fa80170136 0x2584002892f061a 0x8142e9420b80e6))))) (q (q (q (q (w 0x5c04d80f3170a 0x7e474481fd0bea 0x2d7c42387ab066a 0x24bc18681fd0416) (w 0x27840398961000a 0x1cec399814c83fb 0x1b941f08aff0bde 0x25840cd89df03fa)) (q (w 0x5e00b809b00e6 0x5c48986890135 0x1ce1f8842c802f 0x243200bc0171851) (w 0xe34166409b8d82 0x5361ed8e41162e 0x95a0cdc28f0779 0xeb412b41fd8742))) (q (q (w 0x82e1cd8256840b 0x95a142c3a704ad 0x86412b428d85f6 0xa8617c82568433) (w 0x95a109c21304ad 0x86c12b420d841a 0xb261ca82568437 0x95a166c39d04ad)) (q (w 0x192412b42a5854a 0xbde325825685a7 0xeea17cc63904ad 0xa3c1dc42fb851e) (w 0xad615a825686fb 0x95a156c2ad04ad 0x194412b43958ca6 0x18603082568737)))) (q (q (q (w 0x95a031c06304ad 0xabc12b42b18562 0xace1598256855f 0x19a1cec28f13dd) (w 0xbd412b4067851e 0xe7e1d9825685eb 0x95a13dc27b04ad 0xa3c32b405f80be)) (q (w 0xe9e147865a8743 0x19621d6c63d04ad 0x9f412b43b3851e 0x1a6147806884fb) (w 0x95a176c2ed04ad 0x9dc12b429b8536 0x16e02d825684ef 0x95a1dcc28f1599))) (q (q (w 0x2b0412b43bb8932 0x104e5808256877b 0x95a229cbed04ad 0x298c12b445998ba) (w 0x18e661e82568933 0x95a31ecc0d04ad 0xbac12b464999a2 0x192e64d825685d7)) (q (w 0x95a326cd4304ad 0x2cdc12b46519a66 0x195e57d82568ca7 0x95a32ccbf704ad) (w 0xa3c4c1465b9b32 0x1d4e3f582568cf3 0x95a3aacc7104ad 0xa9c12b47699cba)))))) (q (q (q (q (q (w 0x1fae7358256854f 0x95a22ac45504ad 0x5dc12b478b8f16 0x1fc643d825682ef) (w 0x95a3fdcd8104ad 0x32ac12b48059e26 0x205e5228256901b 0x95a413cbbd04ad)) (q (w 0x1f1c12b4843928e 0x14c629882568f8f 0x95a425cba704ad 0x1d1412b48559f8e) (w 0x219e6c682568e8b 0x95a437cbcf04ad 0x39f412b48719a06 0x7b614781ec90f3))) (q (q (w 0x95a43dc87d04ad 0x394c12b47738ee6 0x1d963b2825690fb 0x95a447ccc304ad) (w 0x193c12b44d589aa 0x17262e482568c9f 0x95a16bc2d704ad 0x148412b4147828e)) (q (w 0x118e23182568a43 0x95a0b8c17104ad 0x314c12b489da0d2 0xc6e18d8256915f) (w 0x95a112c22504ad 0x12a412b42a98552 0x22de54682568953 0x95a2c0c58104ad)))) (q (q (q (w 0x30cc12b48bd9f1e 0x237e618825691af 0x95a470ca1704ad 0x292c12b42298452) (w 0x23b6528825691d3 0x95a478cb7104ad 0x7cc12b48f5969a 0x125e24b825683e7)) (q (w 0x119202bc05704ad 0x4a412b4465851e 0x16e62dc82568253 0x33a02ec28f00b9) (w 0xa3c14340cf851e 0xa3e1658256850f 0x95a165c77504ad 0x9ec159425785fa))) (q (q (w 0x1bac24884930592 0x1acc26c8b9f08fa 0xbf636d887c8567 0x3e9a248c5c51c41) (w 0x290c41f449381ca 0x2da23bac0130016 0x39fa43ec0ed01b2 0x13ec46848f78c0a)) (q (w 0x1dd2486c8cd11f3 0xa2c2f04775802a 0x20543bb82bf05d2 0xc44056898b087a) (w 0xcec19a842b003e 0x287c3bf891f158a 0x201c01e88350f56 0x20f46f285a11052))))) (q (q (q (w 0x7e2fb86cb1056 0x2b62bf82350bc1 0x13422f808f1bb1 0x20d450f85a10812) (w 0x9a211ac5f70d96 0x10cc2e9424d849a 0xa2e60085ce84d3 0x2f2a15fc027124d)) (q (w 0xb455542e9871a 0x191434885cf1cc2 0x25a40a88eb2887b 0x1a620a8cee5065a) (w 0x39ec1b0445f9826 0x764183436192a2 0x36142ce43079352 0x113423784b11286))) (q (q (w 0x29d22bfc4d9124a 0x100c1869013185a 0x1a4632f85168bc3 0xc344bd8a410ed9) (w 0x2f4a3bfc3cb0792 0x14d43bd48158b5e 0x181471f816e9247 0x12c4819492d8606)) (w 0x181c120888c925f 0x111b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10182728842672787832839),(1,1204380453838667315629469122786234045867098118),(2,12953510041),(5,128657491853445),(6,107598382910852910686158853),(7,31434506572966152534138886),(9,128657491853459),(10,128657491853475),(11,240),(14,100615582441544),(15,38085775467805537710022692),(17,8892375604547917471897),(19,12282175574),(21,104465886814294),(23,100615582384214),(25,84122707042400),(26,9445818463007228428481),(27,837725059920863261),(30,1612345848116297735),(31,57178296066068),(32,348491351604534915182358469637847099687008),(33,3984960646211910934573),(34,132506789388390),(36,1459208065542299652),(37,12282175585),(38,57178967228448),(41,83572548509828),(42,129757741351014),(43,507614962566603453970093580332),(44,100617394790452),(45,86321394720812),(46,77378927093588587142971437),(47,86321126219820),(48,112709405286444),(49,112710479093804),(51,918813498284212269),(52,918820095353978925),(54,309516143387879327719340867605),(55,83571407069208),(56,125906229338259),(57,1148520721599053926),(58,1085468127322505318),(61,1107988324952621200),(62,1630311),(63,100615582441559),(64,968380033428299924),(65,1139543212245663925),(66,1860056473481756734),(67,11678236816),(70,8560158535098999308312),(73,108308808376356),(77,9445881521099197046880),(81,1153043564357484640),(82,990873288795004964),(86,498232874088405701899555497595469298057250),(87,68629448161616872110954949991909859334),(90,9224227824150619791507),(91,6641634096640846635140),(92,6973684497164993396764),(95,468410099334307872),(97,169328347652115),(100,119997251088368066158075910),(102,1144045712696524903),(103,8744783632063045730349),(104,9224444023324234039398),(106,6715173321073532239896),(107,131945757843500),(109,9371675658906017898622),(115,11806353092076055748637),(121,15369789542),(122,169328482099236),(123,7895909108656132816919),(124,702631366697082908),(125,10256777031044749778962),(126,102815008759955),(129,75566055071195379098968215),(132,1053962173935091785),(135,819742003801809042),(136,76473782318449445920235701),(137,963870386419859607),(138,7896026202802442354824),(140,74357608821868127157780643),(141,37781367125941306433830918),(142,611599810320227596148336279704),(148,58337681401427614082727980),(152,87971199082632),(159,139098422247448),(161,1720444882952609847),(163,56826413324833400558870572),(165,8117513247320467243159),(166,9445840957363046506677),(167,1153060605781303449),(168,609135718080099855669629452435),(171,981886983952621701),(173,933445175451212475894826467334),(174,309517956813362631720034557958),(175,1026920231581458580),(176,14610114067294798987270),(180,869298094389772316),(183,8892199942721503608928),(184,11879563308),(187,102815277228076),(190,940903647464734996543281537146),(191,96725650673923516201844767),(193,14094708658021261910047),(194,9335137999113988604031),(195,257511477845707195262494318598),(196,14094726672420039966751),(198,1396168114978594847),(199,1153027620231143605),(201,105014837387408),(203,77380587534760544373514336),(205,9298023808193998848045),(213,14462684238689358585862),(219,3800484182883068911648),(220,1157564202924900380),(221,140754468765915),(223,95668317429856),(224,968361891083747475),(225,88521357598816),(226,1085473625820594272),(229,88521223381088),(231,88521223315552),(232,106113677893728),(234,116010624786476),(235,106113677860960),(236,106113677795424),(238,5940563246247708852321),(239,9076856545638803193958),(242,7646770497895939762241768792465414),(243,7084360440960562659373),(244,11437481260996379426863),(246,633902378211769004919182557229),(247,1245271),(248,9224480046622017118371),(249,102816485113900),(250,9445723878068264894560),(254,106115557138476),(258,103915996815404),(260,103366240968837),(261,103916399468588),(262,11074297900),(265,99516876611628),(266,125905155678252),(268,12148056108),(269,11074052140),(270,15369281580),(274,846776246016712748),(275,125906229436460),(276,1062975421308510252),(278,9445602263833748308112),(281,1396176911071617071),(282,886456950291107167129871753253),(283,1324114368627269666),(284,9408924949568222445664),(286,11208515686),(288,11745419366),(289,12282290278),(291,96218475946086),(292,1044943977483362406),(293,100617059360870),(294,8560109002102114680935),(296,8670915573381856641126),(298,572014331643256864),(299,76473450475223849004122156),(300,137453114941621),(301,963859390498111561),(302,95668116070537),(303,51177813443485912893596544747530403844),(307,14161469621),(308,70126147164337937719640196),(311,12282175561),(312,102816082649132),(313,468429890140913709),(315,96218744381484),(316,8707705475438841454636),(317,102815814148140),(318,129205167022124),(319,881506399096678752654555643910),(320,16979787800),(321,15772442726),(322,106115556941868),(323,609136625364710828609026965549),(324,432392847724298264),(325,71335183677961893095686290),(326,106114751537196),(327,1044931880841945132),(328,107598198429884878544019499),(329,4612154428526722211846),(330,8892199942722308800608),(331,125909316288644),(332,103366240993308),(333,103915728494636),(334,1153042461624107103),(335,59380540940324),(336,16174686252),(337,128105185050676),(338,130304812818476),(339,7221003337553774560498457678463020),(340,1153027620029538348),(341,6936768498718703976492),(342,8707709976289287110700),(343,8707655929794820931628),(344,8707709976289286914092),(345,5152356036976053367297404705210412),(346,8707709976288884260908),(347,255046175978788067306157318150),(348,1807979101248653754374),(351,117658012532790),(352,37782695296021511952326662),(353,14094726672420039966767),(354,13208337187768711503919),(355,125906632220820),(356,103916399665196),(357,1112521614951227436),(358,139100906020908),(359,9445881521099398545510),(360,1126025813810405478),(361,139104396091436),(363,77380144817407475758522412),(367,9371513511723756068893),(372,9445818439364909637785),(373,106114751643692),(374,132503030849580),(375,1058450378654703779),(377,1085473624813764710),(378,12953460780),(379,132507057627180),(380,132507057872940),(381,9298010295745849294893),(382,1153060608599924780),(383,9445818464105128927276),(384,140202162569312),(386,113949707990238812447399989),(387,77380144655279539246030944),(388,9445872506201079021664),(395,14499438109751106387972),(396,517282369375181913734801562681486497546246),(397,1085493416425709612),(404,1139548157631758432),(412,9224480048271284691107),(414,9408965510004294336608),(416,9335178533710396620896),(424,85772108308508),(425,4237577169921611907014013183625775077092687878),(426,9445818464105330507878),(428,1004424227301081185),(430,9335137998565373460582),(431,1396146123604926483),(432,14611532742962621194306),(434,34896853230272789315777056027194406594002173468678),(436,108314177724565),(437,881506399096678752654555717638),(438,58035412935928474223419536),(439,139100905971756),(441,9445818464106941358256),(442,9408708776785370882144),(445,4686036000205548462125),(446,9298023808194401501229),(448,855787295844155546),(451,140203907735654),(455,106115557187628),(458,139104127393836),(461,130307497500716),(462,6420237143906712584237),(463,139100905775148),(464,8855504637150434525229),(467,9298226494919463764013),(468,68623971311841864571679445136055640070),(470,130307900350508),(471,105563317854232),(473,9298240007368015970349),(474,7084401006900703100973),(475,69827377823836),(476,70126110063690802766315565),(477,465518653779997688217465815084),(478,869294245026005036),(487,2576175535201395697160257873846278),(490,206723488415808),(491,517288683208241128711558074111705192349740),(495,7748821341412801909143127047127085),(498,8892407134146643935396),(502,77380144857966264441954469),(503,139104396026076),(509,72846340952455439746900071),(511,8449590678240888119340),(515,17047134334),(518,11806208975237772714001),(521,1085495065692930092),(523,5192928283521803781966000845144161),(525,1085473624947957913),(526,6288079349686518037779490145755189),(532,89070240825411),(534,104465887019110),(537,108312768168068),(538,109412279795844),(539,116009349562500),(540,124805442584708),(542,8892375604548789805100),(543,1139515171880231093),(544,3800484196076403138566),(545,8191322758107861573784),(546,12913153249393756520478),(550,125358017388676),(552,13208332681419566948390),(553,842272647127662636),(554,1031427131152957484),(555,1753287),(556,8670825501939333521452),(557,7261984084060103718817456974274598),(558,66499000721085625829359712),(559,5152328797761643518937548941820078),(560,869278850789572704),(561,9445602263833748176940),(562,623992510409806742201983352877),(563,9076870068534930620518),(564,1148550411902967904),(565,103366375415956),(566,112710814679172),(569,9113493306615820222627),(570,9224480048271284723875),(571,120407396073604),(572,129203489095812),(574,128657626185932),(576,869299743993569417),(578,77078245480484180512456806),(582,74356870898064183277281432),(584,125355198414980),(585,99516675170328),(587,42540184510210216843025164645447368748),(588,132503030710316),(590,100617461989524),(591,16980599013),(592,9335106463470297022591),(593,1139516820744765464),(594,12148039828),(595,1022612829947937540303772672055),(596,9408979017502762516524),(597,8892384613399527178445),(599,14765432985),(600,132505178579040),(601,1022603456898550883340836593717),(603,132505178087520),(604,314474552747727214167479173126),(605,114912656490593),(606,131955422757008),(608,139104127639596),(609,9076870068534930358374),(610,1837518131762454546),(614,9076784490794282647705),(615,9445872513898599907372),(616,8449532123199462088836),(618,8449559135450303594540),(627,1022576860456646808565098930229),(628,8634071608333704101916),(631,122060220711062),(634,1071984267951915110),(635,9408825884121054503059),(639,1139536612692566080),(647,9224403479381037998243),(648,3501638967407853273494117010178284368358129694),(650,1108007019066613958),(651,1071984267951390759),(653,792729752691605606),(654,1603340847884836932),(656,106115154485292),(664,1139536614571597868),(666,14832853088),(667,139103053766752),(668,5192693037735405904450106994106404),(672,14832738400),(673,16980353120),(674,14832345184),(675,139103053652064),(676,70125409195505694079246433),(677,633898146676441596422794305633),(681,1139548160853377120),(682,9298154428527721807969),(684,14093884482798926438459),(685,139098489774176),(686,1148557009375559900),(687,12913288357382577635358),(688,1396220891536703510),(689,122610245099616),(690,140202699612256),(691,122610244640864),(692,140202699579488),(693,122609976205408),(694,140202699120736),(697,1108011414696689766),(698,1004422578033639521),(699,1144036915529629793),(700,1144036915530088606),(701,1157564759124344929),(703,633902075796017814904631869536),(704,1085468127657771052),(706,122610379268192),(707,141302211256416),(708,122610378874976),(709,10201342024),(710,141302076940384),(711,121510061940832),(712,141302076547168),(713,1153043565163184224),(714,999920077515260000),(715,1153043565162791008),(716,9445732885816805687392),(717,1157564758318645345),(718,1153042464845856864),(721,633898146676459638311309901921),(722,1387137825644060677),(723,963856089077047324),(724,100067035111527),(727,16577388646),(728,15235047526),(729,1711436584656003117),(730,9408839397670125191322),(732,869298640253304876),(733,66498668179745455781355556),(738,14161297540),(740,1153027620231094316),(741,11363649242107526488089),(747,77380144776884424826626144),(748,1144045712696664167),(750,118209782161511),(751,11364221272378262659097),(752,869294787197820956),(753,1860104852127309879),(754,1130529415316856980),(755,140199946887193),(756,15638241382),(757,16175145062),(758,16577650790),(759,17114783846),(760,1396149973036736534),(761,9297888680411887976572),(764,4612172460517820334109),(767,132507192090726),(768,140203773485158),(769,140203772993638),(771,132507191599206),(774,6247608613922237261277643745484828),(775,72846599040244785240850534),(783,6899897525270080618520),(784,9445818454209524400224),(785,139101174472748),(793,1153060608666984492),(796,77380661164111403284693036),(798,6936818041613072826412),(799,106390084249006641032732701),(801,8892199937772626903084),(802,132507057823788),(804,1139543211641413676),(805,869299194304921644),(806,842272647127703596),(807,129757740843052),(808,9445818439364506812460),(809,1058471817587605548),(810,1135039063399366701),(811,139100369076268),(812,1153060605781327916),(813,869295345544495148),(814,124804368728166),(816,1139548160853123265),(817,9335137999113988505652),(818,100616521982053),(819,129757741342822),(822,1139543209829425305),(823,15369412761),(825,846779546565091487),(827,1071984266945257574),(828,986391685037711405),(829,132504104607788),(830,17046683735),(835,563000534916046884),(836,12550840473),(838,1148550411500175462),(840,1044943972651024423),(841,128657491853511),(851,1715938534814793778),(863,12080840756),(866,1139543212245418086),(867,1085498365368909926),(891,17249050865),(893,1085496718383169638),(894,1783450743219552262),(895,38388006895662307666591773),(896,140203907113062),(897,4612140932570844381229),(899,9224480048271284650086),(909,1414200105942573098),(910,1085497267937640550),(912,9076883580983482564710),(917,1153061708313116862),(918,125356406022196),(921,9445881521096176820326),(922,141304224292990),(923,141304358903904),(925,141304358510688),(926,141304224686176),(928,4686035977114931642390),(929,141303418986592),(930,132506520682540),(931,1108011415703437414),(932,1157564759123951713),(933,9445872508951871660134),(934,247607956756579826726766428164),(935,1396185707433091110),(936,8412683677646460231776),(937,125907840032812),(938,9224227824150619906092),(939,1783483732595408962),(940,32040076413534073833144348),(941,1765436344710070278),(942,15089733908562725355524),(943,1841997538375368710),(944,140754468954238),(945,1265547233579999257),(946,102815276777516),(947,3547421),(948,628940037776854930082711453740),(949,3539048),(950,63140865341164277717481730080164151302),(951,1837526928123854914),(952,29017724957496356041375762),(953,1085496715362746412),(954,128657491853464),(955,163418362088262686699541282820),(956,3252501),(957,125359091278028),(958,596756015898616605217167433824),(959,170157966931473175581349521817321548677126),(960,3350807),(961,968371786755547283),(962,3350811),(963,98966314598452),(964,1085497817693896828),(965,106115019997228),(966,8892199937772157141036),(967,633898146455067160037127495724),(968,3252519),(969,75566940541932514921898116),(970,140202162176096),(971,3219755),(972,520003631430057976609522833652068470923270),(973,81920596041781),(975,3350833),(977,17046683673),(978,864775246866546742),(981,3547445),(982,572014331240570918),(984,945844992122962052),(985,1044961022464073892),(986,3547447),(987,3383611),(988,3416379),(989,113945095876349279642877958),(990,3547451),(991,89070240825351),(993,15369412756),(995,1139540462862295084),(996,2576175532481312576006844515188742),(997,16107700404),(998,3252549),(999,9445881504604978675808),(1000,63476169505571957623677024),(1001,130870721438240493372104710),(1002,107605761626497342771732516),(1003,8560081979404167921817),(1004,1769972933713297474),(1005,141304223744096),(1006,262470491963644309505084358662),(1007,1878068121400131634),(1008,936854835633987724),(1009,14610393299268996825094),(1010,468410099535421465),(1011,1022416631484268646),(1013,1085497816954929196),(1015,1441221704109482016),(1016,132506519912492),(1017,1085473625686335584),(1018,32039744327097051387052036),(1019,9076829505347931750502),(1020,3514721),(1021,1044961021389996076),(1023,3416421),(1024,3449189),(1025,63474066329023183728713826),(1026,747687158945480748),(1027,3383655),(1028,12080308276),(1029,89070240825416),(1030,1139548158436810796),(1031,139103926198300),(1032,128657692524572),(1034,132506923229286),(1035,72846340952459289916768300),(1036,1144003375592931454),(1037,5608481266640972120088),(1038,4706086063828190778430120910037028),(1039,1026909785281298532),(1040,4612235511464171552818),(1041,729668911339962396),(1042,95668317397088),(1043,125906632220716),(1046,3449209),(1047,810737003167514676),(1048,9408965510002818605158),(1051,864780198695960640),(1052,819744202422255670),(1054,3416445),(1055,729666712316706840),(1057,139103589679148),(1060,3137845),(1061,70730610047149492462043180),(1066,68916040527925908434092076),(1068,1134996176338190460),(1069,777520047269496474970635034670),(1071,1062977070777794662),(1073,1153061708111528038),(1075,1058473471150161964),(1077,68726725345372),(1079,1044926384022208556),(1080,1153060609606508588),(1081,77380587498735047969079340),(1083,1085468126114545766),(1084,6936818041063384121388),(1085,9445818464107208949804),(1086,628949711360244754600300920981),(1088,1044935730877825126),(1089,77380144830929269756911718),(1090,38388006913682203868504096),(1092,72846340857886445178503264),(1093,933444572279579254039859404806),(1094,1108018014853652582),(1095,103366241050668),(1096,108312365498509),(1098,4686035995256739479588),(1100,990880988396667012),(1102,1139548160517185580),(1108,9408947495604309090479),(1110,53171270007002193249724695823788670982),(1111,75565907353110007013204012),(1113,633898146455026638637543243872),(1115,71333670860272776332451884),(1118,1153060609002528812),(1119,8892272001965815717984),(1125,986391133604241540),(1127,1053962173263609884),(1129,1153060609606516832),(1131,139104395681836),(1135,9372085526057144770604),(1136,66498963701480193887723564),(1137,851279843697311788),(1138,1139548708125704244),(1139,120959433859220),(1140,71032841380442766415462444),(1141,9335160516012076843110),(1142,9445602263283522076716),(1143,572025879065829421),(1144,9335178522163913654316),(1145,842273747377504358),(1146,77380144857966262831267884),(1147,132506923606180),(1148,117658213752860),(1153,16846004372),(1155,7708078258234492957876059268947974),(1156,633902076238838756257603256393),(1158,14362574876),(1160,1153060609606910048),(1167,57178296066084),(1169,1026941125993791584),(1170,14765670533),(1172,633902378470293667069172629600),(1174,72846230109866360719999072),(1175,77380144830940816575168608),(1182,1153043565162668128),(1183,9335160502266637869158),(1185,1153054010657841248),(1194,63140905975318706502330627941512380422),(1197,1338799979950018800216235059494916),(1199,125907370434662),(1207,100617260548198),(1213,1807988108997664309254),(1215,1148521271623344298),(1219,130306222432404),(1221,14647012061241271173124),(1223,1108016365787439206),(1227,14610114065644726198278),(1231,940872817863780186873699606556),(1232,13758603397),(1233,262470491963567748312358699024),(1234,9076883580983482826854),(1235,262470491963644302907209203716),(1236,106115691405456),(1237,124809335185510),(1241,123324343008709994086834221),(1242,77380587633865029775368294),(1247,4686036001307274682413),(1251,309515538740393999324317917212),(1252,1085473625216409702),(1253,5192925804921273150651017595068519),(1254,9445881521099398168678),(1255,163421989087109479419942584324),(1260,106115422937190),(1261,1126020867551567974),(1262,32039854976034099578814468),(1267,14362091606),(1269,106113140949137),(1272,9408897949412814897330),(1274,9224389965831564861542),(1276,1144042963044647008),(1277,74356870952116174965637266),(1278,1085491768299282534),(1279,3416373),(1280,1139539363216588896),(1281,69827377856616),(1282,9445701354021337686112),(1283,68727664902248),(1284,8892375604550803603620),(1285,208915598770235),(1286,3449141),(1287,9445872513899807908021),(1290,864796144299327633),(1292,1126015367845797990),(1293,1860069663393112114),(1294,17046896766),(1295,3547457),(1296,169328482099220),(1297,3481957),(1298,4612172464368526991396),(1299,132504104607902),(1300,702597279219187740),(1302,3383607),(1303,292768064330965017),(1304,1153060607593242805),(1305,9335106465118758625376),(1306,125906363785364),(1307,3121473),(1308,4612235516959917588512),(1309,25234210844),(1310,122060220588179),(1311,169328750534676),(1313,89070240825369),(1315,1148539965200285846),(1316,33551713334925124348428332),(1321,1387164214124494893),(1323,1711489362825265260),(1324,208922041360492),(1325,1753240),(1326,1153060608667033787),(1328,1860053722890649650),(1330,14765203603),(1331,37782916814578032423903268),(1332,208923115102330),(1333,135254830145734),(1336,135254830145686),(1337,100065961246871),(1339,15637184584),(1341,3383679),(1342,12617949331),(1343,135254360244374),(1344,4685765758938132119590),(1346,9445818464106941382814),(1347,8377244297794979301006968348926005),(1348,9445881521097653338208),(1349,1445689568937787414),(1352,563007134535999517),(1353,1044961019443748997),(1354,135802303979673),(1355,1071984267951890534),(1356,8560320674032709083269),(1357,9445872508951535820981),(1358,99516071198856),(1359,206715501715493),(1360,8892402629997260972128),(1363,8412440461270913384512),(1364,801725406134829203),(1365,1031449122392187012),(1366,140200686117008),(1367,4612149944718035689517),(1368,90716420767796),(1369,25233776741),(1370,106115422920868),(1371,1044961021792911524),(1372,9224480051571094864050),(1374,2629941),(1375,11878793260),(1377,103366240968851),(1378,56631627382820),(1379,14765744276),(1380,122060220809366),(1381,12617949347),(1383,12953460894),(1386,140200551866512),(1387,12819243169),(1389,9445818455306016006240),(1391,1396149973036736550),(1394,135252212474006),(1395,8560081979953923776648),(1396,14020912673430744506413),(1398,10201341976),(1400,208915598639163),(1401,57178967113760),(1402,1711437685778587693),(1403,517267249974780945074441979129290299588612),(1404,1153061709319864540),(1410,106115691372688),(1411,2398355981898612973593),(1413,4686036000204944498733),(1416,1396185707433091094),(1422,16174686366),(1424,57178161823764),(1425,15235514516),(1428,1396170314471628838),(1429,1245281),(1430,14765711508),(1432,9224425999028509573298),(1433,1753113),(1436,1148557009979146336),(1437,108314177724548),(1438,571992890495377433),(1439,106114550341728),(1440,968380035039117456),(1442,119989614136321549866778630),(1444,1044940128723001480),(1445,1085495066498465928),(1447,208915598639155),(1448,1603340847884836900),(1449,1153027620231151712),(1450,1720444882952634419),(1451,11585127269531094761514),(1452,12885696576),(1453,990907378890457220),(1455,208915733127276),(1456,130300651741288),(1457,1139543212648046694),(1458,169328750534692),(1459,77380661420846271743967328),(1462,10469777436),(1463,1085496718383685828),(1466,1062977070778040483),(1467,1441221704109449264),(1468,175932665503806),(1469,968369588134944916),(1471,106114550341785),(1472,9335160489621851488409),(1474,127558718603397),(1475,9445872513898734166197),(1476,139102919360660),(1477,125908847050957),(1480,129757943210147),(1481,75564985015906321535680656),(1483,170427993702407),(1484,14161453204),(1487,120960373399714),(1488,128655344099495),(1489,31434506572964503266697222),(1490,135252682399907),(1492,9445818464107209818270),(1493,1085497267938148516),(1496,120960373244061),(1498,125356473622676),(1499,1441187619047448601),(1503,125906699329714),(1504,138004078756021),(1505,141304223744064),(1507,1612349146651205702),(1509,9445818439364976795801),(1510,16980598910),(1512,11437373174605591011353),(1513,1108018015256371302),(1515,120960708944025),(1517,16846127252),(1519,9076883552392757444710),(1521,1387141124380139545),(1524,1396146124611698710),(1528,1711437685778554909),(1530,10805747849),(1532,1711436584656273453),(1534,9445872512250876231885),(1535,9076667379610173989008),(1536,108312969625746),(1537,619044377214654560521313239220),(1538,15237978994261218517047),(1539,1720444885033271358),(1544,9224389968582155886770),(1546,113945944534679554886213691),(1547,117658213384217),(1548,1031440325292630162),(1549,1153054008711561376),(1550,139654957146238),(1551,12215058486),(1553,563007134804385837),(1554,9224480046622352777363),(1562,1108007568553484435),(1563,8449496083956478656540),(1564,1396220897979195442),(1565,112712089878677),(1568,933445177627932783490850267142),(1569,9076825023190928900248),(1570,8892199942721503436896),(1571,208915733127260),(1573,1139543212245614785),(1574,1126024166086426726),(1576,15906521293),(1579,1062977070777532518),(1580,1697925787183579228),(1581,9445881518900375281854),(1583,851279839670779932),(1586,1062977070777671843),(1589,125907034923189),(1590,113945944534679554886213687),(1591,1139539363417817152),(1593,1441187618577834029),(1597,1396198901304172582),(1599,824254399589310608),(1602,102261628657722),(1606,279253417023684628),(1608,103366643851412),(1609,1878069770264682516),(1610,963859390900879492),(1612,65894390214805522660679826),(1615,8412679183392748806292),(1619,93697912953314442981335090),(1623,117659959255191),(1625,127554490237073),(1626,12080390196),(1630,1053962173263904832),(1634,2875675),(1635,1053962173263806516),(1636,77380587593326033307598900),(1637,1139541013557887076),(1638,139104127500332),(1642,1053962173263822902),(1644,4685765761137155244052),(1645,11806488200064876650521),(1646,1139539913710731452),(1648,14093884496543291547707),(1649,87971199107217),(1650,1860125193092489266),(1654,141304224292960),(1656,1139541012483932224),(1657,1139514621720625180),(1658,141304359002208),(1660,1441205211435089949),(1662,103366375415972),(1663,1139541008322428956),(1666,869298635421351964),(1669,1441205211435089945),(1670,1148542163887808695),(1671,1135035763589218428),(1672,9076856556085707235506),(1673,1062975419295498403),(1679,1157550457016320096),(1680,1720444884026351671),(1683,14765195412),(1690,14093884498192558989367),(1693,15235317908),(1695,1107989974220185766),(1700,115463853326514027334344751),(1703,128657491853384),(1704,4686036000204541804589),(1705,125359091237068),(1707,100066363891861),(1711,107598382906348209667743789),(1714,1441205211435032607),(1715,1153060609606656188),(1718,9445872508948784300090),(1719,14765416596),(1723,837769047567384634),(1726,9076761955202818662552),(1727,140754468692156),(1729,4612127416274806808596),(1731,1153027620096704657),(1737,14765711556),(1739,74356870952116174965637269),(1741,107764287570073),(1744,1044926384022159509),(1745,120960373129285),(1746,208915598630941),(1748,114859317003563826093137970),(1749,38388006927212796845596708),(1753,208915598680155),(1755,106113409425558),(1756,14765162565),(1758,15385071003414905503812),(1762,11437553318590417379366),(1764,208915598762029),(1766,140200014921903),(1775,128658230165701),(1778,208915598762085),(1781,1053962173935091798),(1785,15637995687),(1792,124809335029911),(1793,1387164214258737197),(1797,15200689142615601750066),(1799,982944340424173133789904551940),(1806,1153060609606910171),(1815,1107986125593821343),(1819,122060220711091),(1820,1153060608667246718),(1821,135252481073327),(1822,1044926384022159492),(1828,1144042962843959422),(1831,7896026206651068596369),(1832,9445872508950931939516),(1835,99517748904069),(1839,1112518866104737967),(1853,1711436584656314445),(1855,1085496718383685796),(1857,1148520721598955670),(1858,486445391383273517),(1859,12214607926),(1860,16107995241),(1862,819754649057902646),(1863,7748194942241065255946335701008450),(1869,1085473625820594336),(1872,9335083946571134697635),(1874,13909408013969573388314),(1877,14765555733),(1878,860278798561755269),(1881,75566940555442764048277682),(1884,1085493417231163558),(1886,9445818464107210014865),(1890,1053967671761666148),(1893,1053962173263577112),(1894,1085493416090173576),(1897,125358419640457),(1901,125908175495301),(1903,140204578537635),(1906,138004078829755),(1907,115460869079188),(1909,4685765761137155276832),(1910,83569930969112),(1920,1139541008321970204),(1922,864790645331607616),(1935,968374537145229460),(1937,1603406818917769252),(1939,117660629868608),(1945,12148162713),(1946,12282405017),(1949,17046683745),(1950,9445602263833278357649),(1951,125358419779732),(1952,837769594772398143),(1954,139100771754132),(1955,15302434957),(1957,4686035998006323896349),(1967,3210012722242485723161),(1968,1031424381300129846),(1969,99516809420947),(1971,864794494696104000),(1973,16912449633),(1974,99517748945042),(1976,6973553838894898053144),(1978,8412530533263460368412),(1979,1135006622973837436),(1980,1139510221795295290),(1983,1044935730676400291),(1988,1139548708125507612),(1989,9335183037310560976968),(1992,968374536876777616),(1996,139101174407331),(1998,6936791009019051409436),(1999,846776245681274924),(2000,9224480051020600803506),(2001,15301681255),(2003,815240603197677592),(2004,1026936174030258313),(2009,128658230182036),(2013,138004079018171),(2017,125908846583941),(2022,6678451023594399088668),(2024,1387210952025743396),(2025,125359090729101),(2027,125354258882692),(2030,4685765761137155219481),(2037,896319142197739652),(2041,572025878931382317),(2048,138546787459173),(2049,107598382910851810972770309),(2051,76473450488750592482312220),(2052,1153060609002873052),(2055,139104127500388),(2057,102266795630643),(2063,1085493416425816200),(2064,563000534916046868),(2065,4612122903329330618397),(2067,8707908163813304991892),(2068,58493130969887786238063657035741003806),(2072,103366375415852),(2079,12886147136),(2080,117660629598233),(2082,105560163524672),(2083,105563317608512),(2086,1441205211434975261),(2088,1108003719121936531),(2094,1085497817693896837),(2107,995403830282887304),(2110,1697925785169862676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23da0c5c18b0abd 0x8541ff493983f2 0x1c2c35a8656842b 0x2b221b7c2d306de) (w 0x2e8c46243ff898e 0x251e46b88d88caf 0x8647b182251f39 0x146c02783ba844b)) (q (w 0x192c0e98b7f04e2 0x3e446843bb85ea 0x25262f785ed11ba 0xbdc47ac4b111e9) (w 0x1cac37188cf0ada 0x1cdc1c389cd10c6 0x1c5c1df816e92a3 0x255e367865f0c0e))) (q (q (w 0x386070804f0265 0x7b24b4c56d05d5 0x18e24b5c3e10e76 0x1cec59f872912d2) (w 0x231231cc3e10dca 0x160416488c30236 0x236446488570172 0x226c28288cc8b03)) (q (w 0x20444b6c4af12d3 0x28b41a6822f0e42 0xf0418a8a3b1052 0x25ce37685eb1292) (w 0x183c40889ab0985 0x90c4b78bd3033a 0x230c2d7831d085a 0x23141be86ed12e6)))) (q (q (q (w 0xa642c088d90bd6 0x17f46d5460f918e 0x23542cf88cd03f2 0xb4412c86bd1966) (w 0x90c46e837700f6 0x17ac2d78073085a 0x236c18f858111b2 0x231c14c860f0732)) (q (w 0x179c344889a80e7 0x230c51d8c6d11ba 0x183c1cc88db00e6 0x1ce46388c90532) (w 0x3640768a431f4d 0x7cc3b2807b81ca 0xb464a488c284b3 0x1f1a0dac1b51135))) (q (q (w 0xb4c37687731022 0x348449f88c486ef 0x236c468865f098e 0x252462080f9131e) (w 0x20a453d88c910ae 0x1c0446e85eb1476 0x1b5c1e381e48b03 0x230c013896883cb)) (q (w 0x231c03988c10b02 0x183e27184568bcf 0x160446189fd0bce 0x16c446380731182) (w 0x56e0f2815a8b03 0x1c720f2c58111b1 0x12a440745818c8a 0x1e4a254c8df0a62))))) (q (q (q (q (w 0x237436688c50bde 0x171450186f31416 0x1fec31388db119e 0x193c4218867170a) (w 0x20ac41e80f30bd2 0xd7a298c1e51476 0x179e3c88b45046e 0x98a168c5af05a1)) (q (w 0x90c46c85eb0542 0x179c1b0464f83f2 0xf240ff88d912a2 0x3c46e88d5077e) (w 0x232442b8c6d0a62 0x20ac41e8829145a 0x20d43d58a2103f2 0x1cc46088c71476))) (q (q (w 0x215c46b86568a63 0x236c2f3c8d91192 0x231c03988c10a62 0x2362298c64f1186) (w 0x23321bbc8db06ee 0x2362298c5310bfa 0x14c446a85818b02 0x8a42e2453183f2)) (q (w 0x14942f286270d7a 0x1a8c5a780c10de6 0x236c19a833b0616 0x20ac41e80f30952) (w 0x2d9446282d103ca 0x28ec41a87ab0a62 0x12c2254c0731182 0x1844c5849b06c2)))) (q (q (q (w 0x171446780190892 0x149446488570992 0x1a8c3798627169e 0x2364292877309b6) (w 0xcd419d8b4f0182 0x23140f2882b107a 0x20d43d5853116ca 0x235403988c11476)) (q (w 0x2d9446283770952 0x28ec41a87ab0a62 0xa2a030c0731182 0x1af4022871d0996) (w 0x189c07985e511b2 0x2d3c37988d50a4a 0xb44415883d15d2 0x1a8c1858b65118a))) (q (q (w 0x1eac19d80c1066a 0x2362145ca3b106a 0x1c1c2e2844b0d8a 0x1b7c19a830b05a2) (w 0x2d94462828b11b6 0x230451d88350f56 0x233c21d80ce86ef 0x189c32386370b8e)) (q (w 0x642e240cf91aa 0x203c28188eb0eee 0x1bdc06787091222 0x236c36f837711b2) (w 0xc4418980c10516 0xcec462830b0d4a 0x232442b8b65066a 0x20ac3ff88350f56)))))) (q (q (q (q (q (w 0x6646082d11476 0x66c4d986791189 0x236467f8a0911b6 0x1d740fc80551476) (w 0x17a45c28823014e 0x80410188d501e6 0x640fd88c910ae 0x1cc460806103ca)) (q (w 0x18667a89108033 0x1f72039c54307dd 0x1a843698631058a 0x33e6e486f50df2) (w 0xb8c0b080c906a5 0xa2e27d88cc83cb 0x7940d4889b005e 0x215c0c384051186))) (q (q (w 0x20d43d58a1f1192 0x236c51d882b107a 0x61e46388d900e6 0x237439b86c303d9) (w 0xf440d4c8c51186 0x7961df83c50796 0x230c0f6c79b158d 0xbbc01184ab002a)) (q (w 0x3f0c53288230b5a 0x26cc292889b118a 0x5843af80cf0192 0x79417182e50c0a) (w 0x215c2058a29077e 0x20a440380191192 0x20f441a87ab143e 0x236c4638a3b1056)))) (q (q (q (w 0xcc446c80730336 0x230c0f68a08819f 0x208c2d680230422 0x7963028fc314ca) (w 0x233c0f6c9390669 0x14942a08535169e 0x20d43d5889b03ca 0x236c51d882b107a)) (q (w 0x6a20f2c8d900e6 0x265c3f18c730786 0xefc0f280c90366 0x215c06781870812) (w 0x20d43d58a1f1192 0x1cc0cd88c71476 0x2332064c33111b2 0x2db400c80c90bf6))) (q (q (w 0x2cb419c807a8193 0x2362067c4c70d92 0x61e24f85430682 0x23144868fbb019d) (w 0x14942848c07078e 0x23044648c47133e 0x231c0c388db0192 0x20ac41e882914f6)) (q (w 0x137c11584d0819f 0x233c31385250baa 0x1b8437986f51bbe 0x1ac435986cd0dc6) (w 0x6a603e83008337 0x230a0d9c8dd121a 0x267c06785091a6a 0x29ec41e81b3188e))))) (q (q (q (q (w 0x232451d88291056 0x231c0c388db0032 0x61e0728350819f 0x33e06488c1019e) (w 0xdf435c808311b1 0x8841a482c7068a 0x20e06488c1019e 0x46c30280b9102d)) (q (w 0x2314464885711b2 0x231c51a88c308aa 0x8c463d40c98106 0x29c462874d02a2) (w 0x1adc2d684391746 0x174422585fb0036 0x233416580f51442 0x236432286050e8a))) (q (q (w 0x16dc00c88c910ae 0x2304041821d118e 0x1eac4148a2d0192 0x296a067ca3b106a) (w 0x42e0a8810b01fe 0x78c22884f711a1 0x56c00d88dd0e9a 0x42c4628a3f16ca)) (q (w 0x1adc2d68439014e 0x17446ef844b0b3e 0x1d14466807d0596 0x2364322860511ee) (w 0x16dc00c88c910ae 0x2304041821d118e 0x1eac41488070192 0x33c4618a3b106a)))) (q (q (q (w 0x1d4c76f86bc8193 0x89c03d831d09aa 0x212c07740cf8d86 0x135432984cb09a6) (w 0x28fc4628d0d0996 0x230451d88350f56 0x33e0608229019e 0x1f453f845111a1)) (q (w 0x2cc741822f119a 0x324c40840b38d86 0x208c492810b8a4a 0x1eac51f88c50166) (w 0x20a441a882b100e 0x16b403d88c11476 0x33c2cf86b70b56 0x32406080830032))) (q (q (w 0x29fc2d383d68167 0x1f470085070bf6 0x23643a28ddf119a 0x23143e388db0d9e) (w 0x56c403883d0216 0x230451d88291056 0x1aac2d585ad00f6 0x16dc00c88c910ae)) (q (w 0x3240608083118e 0x2eac46c40cf91ba 0x20d43d5833b03f2 0x33c06480c11476) (w 0x301c2848a48819f 0x42e5af86cf0e2e 0x230403d831b11b1 0x32404180b3019e))))))) (q (q (q (q (q (q (w 0x209c60288c48167 0x3e446088d1098e 0x20a404188dd019e 0x33e05988c31476) (w 0x1d4c76f86c10d79 0x3dc26a83210b5a 0x54607280ed00f6 0x8740a88a3f1181)) (q (w 0x20c18a83c1069e 0x20a451680c90182 0x230c51d88350f56 0x33e06788c70166) (w 0x3240a8c0c11441 0x230c51d88350f56 0x209c46040b38166 0x20c06788c50166))) (q (q (w 0x2cc32288d88167 0x16fc15b40838106 0x1a8c42b80b3940e 0x20d43d5833b1642) (w 0x17dc01f88c91476 0x32600c808311aa 0x32444d828b0055 0x2d143ce8235077e)) (q (w 0x2c8419d88c30626 0x17dc4648857007e 0x201c04188d50032 0x28ec41a87ab1052) (w 0x251c46d402b918e 0x30451f88c50056 0x32651d88350f56 0x20c46a85f70bcd)))) (q (q (q (w 0x33e46d88c70032 0xefc2ee81b50815 0x1b0c4088c5b082e 0x38e43b0855d00c2) (w 0x1bdc462815b11ba 0x232442b82d311ae 0x28ec41a8a1f0032 0x33c46188db118e)) (q (w 0x292067c8c111b2 0x149428587df0666 0x642d086d30dea 0x20ac41e808311aa) (w 0x2432052c02b1476 0x8d439b83bf1512 0x1e7c46e801f0d9a 0x1d643b78c470dea))) (q (q (w 0x64464862d11b2 0x20f46f28829100e 0x23544638a3b1056 0x32406780a50106) (w 0x11fc3ac401f9182 0x29400f85c10df2 0x642d085f71192 0x33c6f280c90ffe)) (q (w 0x230451d882b107a 0x170200fc08311aa 0x642d085f71b72 0x235451d882b0ffe) (w 0x2bc13f40a58106 0x294377850102b7 0x20a400c85f70a4a 0xd843ff88350f56))))) (q (q (q (q (w 0x20ac04188d5107a 0x29642b88c91476 0x7fc11a806d0159 0x2946238b4f066a) (w 0x1dbc3ec879f1026 0xd846d98e7b0f22 0x33c0158de5003e 0x201c3d5883d0192)) (q (w 0x28ec41488351056 0x17dc46388c91182 0x20c46a80190b42 0x1b540f988c4803f) (w 0x28ec415883d0dea 0xae00f8187003e 0x127446282931185 0x17dc46388570c9a))) (q (q (w 0x39400c808311aa 0x368c56240a5803e 0x39405281f903aa 0xac29285031136) (w 0x7c04188d50032 0x7c05c82248057 0x1c42015c02b06a2 0x7c67985430372)) (q (w 0x230a056cf010056 0x234407c80b9a062 0x1b3c37885251b26 0x17dc3ff85c10876) (w 0x28ec415883d0b42 0x236c04188d50032 0xa064c01f015a 0x230c1df8ad50112)))) (q (q (q (w 0x2374372897f0eaa 0x1ec0f0827b0192 0x231405284531136 0x215c14f8a0b03f2) (w 0x20c46a80191192 0x28ec415883d0662 0xe00f80ad11b6 0xa84229827900f5)) (q (w 0x215c14988c50432 0x7c00c85f7118e 0x235400188d90c4e 0x2e405688db0106) (w 0x1f3c4864003803e 0xc0460b40a58e6e 0x2f1c412844f1136 0x12c434d865f0ce2))) (q (q (w 0xefc1708c5b119e 0x2940d2840b1452 0x338446e87370d86 0x14943ac85090a0e) (w 0x18b446186f511b2 0x282c14986d50c4e 0xc1648de5118a 0x20f401580ad11b6)) (q (w 0x20ac4038a7b143e 0x7c51d8829106a 0x17dc46388c910ae 0xe04188d50032) (w 0x7e57c8637200d 0x189c317855d11b5 0xae001808311aa 0x236a00fc731003d)))))) (q (q (q (q (q (w 0x17dc015801f140e 0x149400c808311aa 0x7e46c850d0a0e 0x127427081f90125) (w 0xac46c409381ca 0xd146be807a8057 0x24e18e86c30126 0x1f343f48dc90a65)) (q (w 0x12623f804913ba 0x10ec0248d9311f1 0x1ffc41e85c1001a 0x17dc4648a3b1056) (w 0x20c46a80190b42 0x7c01585250006 0x2f4444d400d8a4a 0x24c46280e51186))) (q (q (w 0x7e421d839909c2 0x3a142e185c11182 0x2ce40d4802b11a2 0x2fe446d85430db2) (w 0x20ac51687ff107a 0x17dc4638a3b1052 0x20c46a80190b42 0x365b6800d0006)) (q (w 0x6dc518836b1181 0x23641e3873d118a 0x642fb8857009a 0x150c3ff88350f56) (w 0x20f457a88db16da 0x23740018a3b1056 0x231c04188d5001a 0xefc1cc8110803f)))) (q (q (q (w 0x231436f83cd1186 0x20f457a88db078e 0x23740018a3b1056 0x231c04188d5001a) (w 0x236431385528057 0x1b7c01588c11d0a 0x236c00c83c7118a 0x28ec415883d15ea)) (q (w 0x235400688dd0006 0x665b688c70106 0x236439e85430539 0x20ac41e8af511b6) (w 0x20c46a80031476 0x23745b6801f034a 0x294c460401f801a 0x1b5c46988c50732))) (q (q (w 0x7c38c8b550d9a 0x20d43d5882914f6 0x2db446c873d0032 0x20ac41e8af511b6) (w 0x3446e80031476 0xca2001c08311aa 0x1c6446d86cd074a 0x3f32006c003180e)) (q (w 0x12ac467401981b2 0xb44079804503be 0xe6c1d688ce803f 0x132c10a88230452) (w 0xab2015c6b70992 0xcac7728b93051a 0x1261c78d1304f6 0x174404b873908bd))))) (q (q (q (q (w 0x1d1430288910f1e 0x2362041c2f5056a 0x66c5058627059e 0x20f420188c118be) (w 0xc39d8a3b1056 0x111c1d9409396da 0x15411c88630ba6 0x3cc17d83e10bd2)) (q (w 0x7e419880030e76 0x28ec41a87ab066a 0xc3419a81f90b02 0x28ec41a87ab1186) (w 0x2960498b6d0dda 0xc052883111b1 0x23146ef8304814b 0x1b9437186e10de6))) (q (q (w 0x20f404980a50d9a 0x152049ca3b1056 0x2d9450581f90c4e 0x20ac41e88350f56) (w 0x1ccc31c40a59476 0x2b639d896b0dca 0x2362052c0a51189 0x14944ed84570d1a)) (q (w 0x20ac41e86f50336 0x230446286d51476 0xb4404980ad014a 0x2362049cb6d0006) (w 0x230405286e9003e 0x7e35a86b31782 0x23443138a571b25 0x208c07c82290896)))) (q (q (q (w 0x1af4192832d1186 0x28ec415883d08ea 0x237436780f305a2 0x22bc61b40ad8126) (w 0x1aec26484cb0056 0x2a82015c01f015a 0x236438a80450cbe 0x267c31380ad8a12)) (q (w 0x2940158c4716be 0x29ec00188c91182 0x28ec415883d1052 0x24c46e86cf16da) (w 0x208c115817c8057 0x20f419083230032 0x230a00cca3b1056 0x132c60c80f919fa))) (q (q (w 0x6462686bd11a2 0x3cc168801f0056 0x7e04988dd0d9e 0x300469f824b17fd) (w 0x230c42f8ebd18ca 0x11438e83bf0cbe 0x3438a81430e86 0x317c4cf850911b2)) (q (w 0xc20188c903fa 0xb445b6882914f6 0x2d7c3138c470d9e 0x20f404988dd003e) (w 0x267a006ca3b1056 0x2304052838f015a 0x311c5af8627001a 0x24c46e86cf003e)))))))) (q (q (q (q (q (q (q (w 0x20a453d80031192 0x2db451d882b107a 0x1af436485e0801b 0x189426383791b52) (w 0x13ec2d5865f11a2 0x141c2848ddf0e2a 0x232417d899f1dca 0x1eac4148a7b0006)) (q (w 0x23045b686ed106a 0x2d7c3138c470d9e 0x233451d882b107a 0x30459688f8803f) (w 0x7c1c788c5147e 0x20d43d58003119a 0x20f462385251182 0x243200fca3b1056))) (q (q (w 0x311c292801f1b26 0x6cc51d882b107a 0x25b200fc00d16da 0x317c36a86f50a4a) (w 0x20f40018403003e 0x2efa00fca3b1056 0x2db40d986cf0032 0x1d72006c01f001a)) (q (w 0x8040fd8759027a 0x2d9457889b31d4a 0x20ac41e88350f56 0x30c5e5889a8033) (w 0x28ec41a87ab0006 0x1d0c18381c48057 0xf8460388dc8127 0x20a453d8003077e)))) (q (q (q (w 0x32641c240a59476 0x3eec05a830b0bc2 0x23442638b2d1b52 0x142405288cd09f6) (w 0x149437787590a0e 0x20f441a87ab0006 0x64462801f1056 0x18c4315800d1182)) (q (w 0x215c4648a3b16da 0x2d3c2d2825e815b 0x231401580ad0dea 0x1d0c00688c10032) (w 0x215c318862b11b2 0x20d43d580031192 0x2db451d882b107a 0x13f44664019803e))) (q (q (w 0x8040fd88d10eee 0xcdc19a83e11512 0x1a8c36688dd0056 0x343798b5f1182) (w 0xc46488570e86 0x7c5b688350f56 0x20f400c8a0b118a 0x3646c8a3b1056)) (q (w 0x191410e82d70105 0x3446c87430cf6 0x360018b6d003e 0x7b200ccced1221) (w 0x297446088c5061e 0x1eac001873f1536 0x236c31d8a3b106a 0x236200fc8d9001a))))) (q (q (q (q (w 0x236c00f880f07de 0xc0c001400d801a 0x5bc4548dcc803f 0xc00f86c307ce) (w 0x2f1c0d485a6803f 0x201c395865f070e 0x3446a8a3b1052 0x305a015c0030e72)) (q (w 0xdd444d802b0ad2 0x3da015c0030606 0xd3c0788ce30f2a 0x2ab44628b3f062a) (w 0xac1df83e107d2 0x28b4001801f1186 0x23342808a3b1052 0x282c2de84b8803f))) (q (q (w 0x1c6a015c30f16ca 0x196c15688c304da 0x2bd4313867b1a0a 0x20a43db80030de6) (w 0x237401588c10dae 0x20f400688d5003e 0x28ec41a87ab1056 0x2bd410c88571192)) (q (w 0x7c46e802b1182 0x20ac41e800d11aa 0x232451d88350f56 0x2044728408390ae) (w 0x236c39f86db1f12 0x18dc40840ad8006 0x1cfc056870b0e1a 0x1834056c00311b6)))) (q (q (q (w 0xc201808311b6 0x235451d88350f56 0x2bd446d4083801a 0x20f40018393071e) (w 0x3446a8a3b1056 0x20c462801f11ba 0x2ba414c88c0816b 0x20ac41e88350f56)) (q (w 0x2b400688d51476 0x23244aa40b9816a 0x3446a882b107a 0x29ec1df87170466) (w 0x2940c688570d9e 0x7c46e80b5015a 0x20a451683db1186 0xc4d480891476))) (q (q (w 0x2b6a006c083118a 0x155c006874303b2 0x231400189a9014a 0x3605a80ad0106) (w 0x20f441a87ab1b51 0x1b3c51d80899056 0xa64460830d015a 0x3e446884c7016a)) (q (w 0x1a62052c01f11ba 0x2d7a061c2b504a6 0x25405080c30c4e 0x19cc11f81dd019a) (w 0x1422c8e9b0252 0x29446187f313b2 0x20f414c88c1001a 0x20c4628a3b1056)))))) (q (q (q (q (q (w 0x7c46e80b5015a 0xe00180b90cf6 0x10642f880f119c5 0x2362006c3bf1352) (w 0x7e0e880038006 0x4cc096805118fd 0x19f40174083904a 0x1514001402f9266)) (q (w 0xbe0178a1c8143 0x2874017804b1265 0x1d84484899c805f 0x29679d8c1d0fb6) (w 0x3ec6c187810989 0x4ec09b80b10b42 0x834200837105e6 0xbec40c856b0daa))) (q (q (w 0x131c564894d0006 0x26a406080df01a6 0xcc756812d138a 0x2b7c078822f09f6) (w 0x1e8451687b70be2 0x45c017830d0696 0x245c05289e31e76 0x2b64ce83bf080e)) (q (w 0xdc43ef813b0989 0xbcc3dc85a109f6 0x1d742f884010f5e 0x31436a80f1033a) (w 0x304001894d025a 0xaa40fc820703fe 0x380c19a8a21050a 0xd2c4c48897015a)))) (q (q (q (w 0x2944f1802f061a 0x109c4ce8407122e 0x2b61818425077e 0xb640ce89a90801) (w 0x304131812d13d6 0xd2c19a8a2103f2 0x101c48b802f061a 0x84406d82fa8163)) (q (w 0x4b413189a9043a 0x2b7c078822f0066 0x2c43d08a2d0be2 0xefc05689d70c0a) (w 0x245c1818427084a 0x29479d802f080e 0x23dc2ff83ec815b 0x17b44fc87210c6a))) (q (q (w 0x13ec4eb89c50082 0x1b2c2fa85fd0bf6 0x2b1c72440419e76 0x24bc47b89f90163) (w 0x15143b440b58c0a 0x380c5d18003129a 0x262444b85fd05be 0x245c0178a210182)) (q (w 0x188405840b9880e 0x2e44eb88f713f2 0xcd451081f90182 0x259402088350f56) (w 0x3cec017830d015a 0x101c48b80a513c6 0x8445734041933a 0x70c58e8ecc815b))))) (q (q (q (q (w 0x181c2c7869c8163 0x247c40c85fb14ca 0x2b405881f90446 0x70c58e899d0c0a) (w 0xc16f89d7104a 0x278c020802f0396 0x3cec2038917014a 0x181c2e68696815b)) (q (w 0x247c2e285fb09ba 0x49c05a81f90422 0x18144ce80ad009e 0xc58e82df13ae) (w 0x1040e581c3104a 0x2944f18f3b005e 0x10600b8407122e 0x1eac3a180b912c9))) (q (q (w 0x17f43658835002e 0xb7c00181cb133a 0x245c05289e31e76 0x3eca056c041080e) (w 0x2b44eb854511ee 0xcd40fc8f3b002e 0x1eac51080c1061a 0x101c48b802f106a)) (q (w 0x189c4fc90268163 0xc0628af711ee 0x7e400d80c10162 0x1eac41e83351442) (w 0x262444b88351056 0x278c79d802f061a 0x18142038917014a 0x2c605689d7002e)))) (q (q (q (w 0x17fc3128c350739 0x161c7728a090c6a 0x1374446853513f2 0x2e1426385ed165a) (w 0x3cc3f889c5129a 0x26742fd84fb0582 0x275c3028989112e 0xbc05886cb015a)) (q (w 0x1d0c4b280a513c6 0xbe79d8041002e 0x8f4333868f04c5 0x38c2fd88190422) (w 0x1814017899d01a6 0x2c436580ad13ae 0xbe50e8041002e 0x1dd2020c2850005))) (q (q (w 0x17145d840a58982 0x37c00140ad8006 0x149429684e10163 0x2fc400140b58876) (w 0x30e02784348173 0x32617a8623084d 0x33e02881311c9d 0xba06dc1cb0005)) (q (w 0x69c1a940df96ce 0x1f04639840b176e 0x3de3d78a2d107a 0x5ba07cca271889) (w 0x301c08c83bf048a 0x155c2b18a270dd6 0x29ac19f810d0672 0x1b2459684f3173e))))))) (q (q (q (q (q (q (w 0xbc1c683a5098e 0x3ac00140fb863a 0x23ec0f38914821b 0x5c410d82aa8223) (w 0x4a60ac84e8824f 0x18209bc5851751 0x24a209ec6d90c6e 0x353a0bec6d90e7a)) (q (w 0x15a42b28deb09f6 0x184323813d02fa 0x191c500413d8db2 0x168410185ba82fb) (w 0x141452d8995098e 0x17ac2ec8c45027e 0x4f4181869f0d36 0x12c4324873d2012))) (q (q (w 0x61e500854702fa 0x17ac2ec8c450d7d 0x61c181869f0d36 0x4f439e8a010962) (w 0x150c388418782fa 0x5f439e8187074a 0x61e0eb842682fb 0x5f431b86db0031)) (q (w 0x5f62fe8d4e8033 0x5f4665419b9d8a 0x12c423e417d8c8e 0x17d45b1817d0d3e) (w 0x1cf42a183030032 0x1cf42a190091f46 0x20945bd40198032 0x11c431b830882fb)))) (q (q (q (w 0x272c0ed41a98e7a 0x18842c98195163a 0x4f40178a330e7a 0x15fa0d9c4b10c8e) (w 0x6ca0dac13d0e7a 0x1c441d881b517ae 0x1cf448886b31466 0xbc0d484a10c8e)) (q (w 0x52a0d9c019027a 0x29fc310816b0242 0x1acc0d9857f165a 0x191c5fe87111222) (w 0x1f40d484a11466 0x4f401780190e7a 0x4842a190088243 0x17b422b41218e7a))) (q (q (w 0x6a64c78a9702d7 0x44a0d9c5eb0d3d 0x44e0c88d57165a 0xc2425881210365) (w 0x4f40178019030a 0x188418441218e7a 0x640c2873d0a86 0xed20d9c13d005e)) (q (w 0x20945ed82ed01ca 0x150c3888073032e 0x61439e89110dbe 0x48409e802f0032) (w 0x6541b640738366 0x27c039859317b6 0x1c4425881210366 0x6142a183091222))))) (q (q (q (q (w 0x4f4017873d0032 0x14dc80481ba8033 0x220a039c73d0032 0x243a090c5f50bee) (w 0x26f209ec905036e 0x141449d419589f6 0x31c0508b2c832f 0x53443e41b38182)) (q (w 0x10d42638d97063a 0x26a0a6c0d901da 0x1caa04dc6e10c02 0x165c5568b3f0c06) (w 0x353a0dac73b127a 0x6d40dcc5350a82 0x15a4180807d0136 0x1414281873b1666))) (q (q (w 0x1f42ff89988137 0x43a0dac5351a9e 0x43e0ce83570176 0x67404384b71331) (w 0x4620e1c5050a06 0x53419f81c5847a 0x2f8c35f8ee716a6 0x24ec57888470f56)) (q (w 0x140c08b86b50dce 0x14144cd85ed098e 0xa0c626414d8136 0x7560d983368397) (w 0x27d449d8c05183d 0x7560ea86bf063e 0x211c3d581cb0616 0x45c0a68c471076)))) (q (q (q (w 0x266c14184c70a06 0x53604d802f0a0a 0x1b2c1ad85f50985 0x21042f1882d1242) (w 0x72e2f68af11076 0x140c59f81c30145 0x70e2f684c709e2 0x70c1ee81cb1275)) (q (w 0xbc27881b5029a 0x14942f684c70136 0x151400185431336 0x140c29a8d4f0506) (w 0x10920dac07d0a0a 0x29ec38c83bf159e 0x15ac2c48c471076 0x266c36781b50aae))) (q (q (w 0x141428185250a86 0x24820dac09b005e 0x31c49d8a2113b2 0x45c4ed86bf17c6) (w 0x70e28288470f56 0x16dc02a8be31561 0x1b9c30b877b1276 0x141442387ab0386)) (q (w 0x31946f981188387 0x4664928b5b042e 0x1e842ab8a7b1d1d 0x1afc0a58be31592) (w 0x185c3bd893b0232 0x131c4b386b50dce 0x18240ac86cf0bda 0x1f4623852f0a52)))))) (q (q (q (q (q (w 0x313208cc1170a0a 0x131c5968925016e 0x17fc43d40b793b6 0x70c08c80b683bb) (w 0x6d403e81170506 0x7960ac809b005e 0x56408b89db0295 0x158c2f684c709e2)) (q (w 0x92c26141ed8a06 0x1ac43bd8113008a 0x12f459f860703da 0x13c449e85930b2e) (w 0x45c0f28d4f0ac6 0x17b426385050a06 0x24820f2c1b500fa 0x1e842fa85e30cee))) (q (q (w 0x353c51f8b210c3a 0x165c35f8563061e 0xc0e88bb101d6 0x127c49d899b03ca) (w 0x2f6c3bd80c11f76 0x14142818117036a 0x6d604d802f098e 0x1afa0f2c8891331)) (q (w 0x20d43d58a21031e 0xf7406085f50d96 0x1bac4798c1f03ca 0x11bc04d81170dda) (w 0x2cfc282890308e2 0x63e28185410b3a 0x266c00cc0191331 0x164c275818f03cb)))) (q (q (q (w 0x11bc2a084d9090e 0x131c2828503036a 0x6d62a08b8a831f 0x26c01781c30231) (w 0x140c0c78ced1336 0x1d0c4cc41198a0a 0x70e2828503031e 0x7b651f8c050f41)) (q (w 0x365c535858717b5 0x1aa426385030386 0x72c0a641c3822e 0x266c49d861d0006) (w 0x3b946ef85250a8a 0x2f6c26e8563093e 0x365c53f8a6b1886 0x140c08b81c3031e))) (q (q (w 0x1aa435884c70a0a 0x2bc20a6c09b005e 0x266c49d8c051076 0x137424f8ee50a4a) (w 0x1f46cb8c4317b6 0x141408b8c1f029a 0x26c01786a9098e 0x2f8c77386be829b)) (q (w 0x24ec57888470f56 0x15146a780030dce 0x2f6c48185250a6a 0x63e45585030d6a) (w 0x1b2c7d18bd31d11 0x1f920e5cab90387 0x24ec4ed83c70bee 0x126410982790566))))) (q (q (q (q (w 0x15ac0da899508e2 0x2e7c2b4802f0dda 0x2cb40758003098e 0xefc21642018a82) (w 0x18bc47789211472 0xc0d68201110a 0x2e7c596832101d6 0x131c0da89950a82)) (q (w 0x8062b4802f0d9e 0x33841878a7b1c15 0x7e458342158d9e 0x13841c58855077e) (w 0xc0778153031e 0x24193827b02ee 0xf3c2a0846f0022 0x26544b381170d7e))) (q (q (w 0x2643a8503036a 0x3044d088e108d9 0x20f4483833b0006 0x11bc428884d0f56) (w 0x3be3dd86ca8023 0x1c5432f86990bea 0xf3c17b86cf0022 0x17d405985ea8023)) (q (w 0x20b454f8b5e8167 0x1c54426884f107a 0x4405986990cbe 0x248449d84b10012) (w 0x8544cc849905ee 0x21d419883cf167a 0x6d44ca854112ce 0x1b3c2b58557098e)))) (q (q (q (w 0x45c52d8569005e 0x8044cc40098a06 0x11bc00486bf18a2 0x140c08b8a5b098e) (w 0x26281846f03ca 0x46281846f0031 0x12e4490830b1681 0xc09080c7007e)) (q (w 0x289c0e88b3f03b2 0x12c43a18a050b3a 0x26544b388751332 0x6626381b50a82) (w 0x131c5cf81fd111d 0x266c00c86bf0a82 0x296c04d802f0022 0x276a059c1170a06))) (q (q (w 0x83c55a86eb0a3a 0x18bc57a88411002 0x2e7c26c843b0166 0x444cd80190d7e) (w 0x11c4237809b005e 0x140c0da89950a82 0x4608b8a5b098e 0x221447780751241)) (q (w 0x444a98999035a 0x131c28181b5132a 0xd8a00cc11714b6 0x84c1fe86c900ae) (w 0x2e7c13c81130642 0x1e40c88541098e 0xbdc24d814b013e 0x27c04c80950032))))))))) (q (q (q (q (q (q (q (q (w 0x12c42ca819103b6 0x140c2a0802f1332 0x296c26380091592 0x444a98003022e) (w 0x15e19e89988033 0x131c00487d11591 0x296c281801112a6 0xc842164079822e)) (q (w 0x164c2ca871f0226 0x2e7c4ed84d9090e 0x64180807d00f2 0x2456485030a82) (w 0x296c263801112a6 0x3ac5964019822e 0x7dc0fc8eea80f3 0x5dc12382771276))) (q (q (w 0x29ac21a807d0b62 0x126c3648b3b147a 0x2cf403182f71242 0x1e8c0d281bf079e) (w 0x12c44a185950e6e 0x268403c86bf1332 0x15044b388750032 0x131c28181b5132a)) (q (w 0x254c004811714b6 0x140c23781e50022 0x140c03989988013 0x24ec7ee89528023) (w 0x353c75982510232 0x15a42b1807d005e 0x52c0018a3d14fe 0x2ec41b4880b0d7e)))) (q (q (q (w 0x2cb449284d9173e 0x2426385030ef6 0x6608b8a5b0d92 0x296c28184691331) (w 0x16dc3bd409f822e 0x2ce08b8a5b0012 0x2104505862716e9 0x28fc5908a0d0bea)) (q (w 0x6cc772893b061e 0x26542d6850f09b2 0x296c26385030166 0x444cd8019022e) (w 0x17d411d8da08167 0x3ea075c1170d96 0x31944cc804500fa 0x2d7c4a9862719fa))) (q (q (w 0x29ec50f883d19b6 0x3ac41488351056 0x24ec10b8b2d0e26 0x1b2400c83391dca) (w 0x131c26c80090ef6 0x2cc35f80790006 0x266c281811714b6 0x1f402b40b38022)) (q (w 0x2cc01783011dbe 0x45c52d85030032 0x28bc35f40198012 0x1b8424289db077e) (w 0x1f453985b51a9e 0x15a41808a4712a6 0x131c281809b0d82 0x6460f800914b6))))) (q (q (q (q (w 0x53405b4057822e 0xbc59e895314b6 0x45c00c8c1f00ae 0x6cc0f640b38506) (w 0x2ae44ca40b7898e 0x2ec40bb832b1aa2 0xc3426385ed0166 0x24ec22e8d4f029a)) (q (w 0xbc59e8953016e 0x444cd8c1f00ae 0x140c00c811714b6 0x3e8c25c40b38012) (w 0x3ae4b38875132a 0x197c3358b3f0a71 0x23dc550874303f2 0xfc2fa89990c6a))) (q (q (w 0x353c05980eb0366 0x254c05b893b08ba 0x296c281830d167a 0x45c00c8c1f0012) (w 0x444cd8057005e 0x158c22185228167 0x2dc47b8d4e816f 0x64281814d1332)) (q (w 0x1dec2638b9f042e 0x296c00480b30d7e 0x17d463240b7822e 0x6b451c804d0c4e) (w 0xc05b8953079a 0x1afc03c877b173e 0x15c01786cf0166 0x296c2638019183e)))) (q (q (q (w 0x444cd8009022e 0x311c51b8bb68033 0x43c2424057879a 0x291c37089f100fa) (w 0x131c36085690602 0x24ec1928d1080f3 0x248450f86c919b6 0xbc6238057108e)) (q (w 0x1e6263811700f2 0x248441686c90385 0x1e462380571082 0x14d46a785450006) (w 0x266c00c85250012 0x140c08b8a5b0022 0x15c04f802e80af 0x6400485351a9e))) (q (q (w 0x1eac0ea40578a06 0x131c623883b108e 0x64292811714b6 0x254c04d802f0a06) (w 0x1ae4008899b00ae 0xbaa03cc6b50616 0xc94212842105f6 0x16242c3810f063a)) (q (w 0x29ac2798c430ad6 0x296c263807900fa 0x642a28011022e 0x1e602b89530a06) (w 0x27e063907d0d95 0x109441d83bf0109 0x26643218a2715ea 0x16242c3809f0d7e)))))) (q (q (q (q (q (w 0x3e8c53585570ad6 0x149408b8a5b00fa 0x140c00c85450006 0x15c4a9809b005e) (w 0x2164ca80111336 0x3b9c43e820f0389 0x211c3d585df0d7e 0x131c0428c4703be)) (q (w 0x444cd811714b6 0x2429a8d4f0a4a 0x140c00c85450006 0x15c4a9809b005e) (w 0x3e8c1db407980f2 0x45c52d80790bda 0x26c01780190a4a 0x444cd805712a6))) (q (q (w 0x88447b899880f3 0x6429a8d4f00f2 0x72a03cc0090a06 0xcdc490830b0d92) (w 0x20ac37387ab1442 0x311c649893b108e 0x1e435f80c72042 0x15c4a9809b005e)) (q (w 0x14d42a28d4f0006 0x444cd80190a4a 0x140c52d84c70012 0x144554009822e) (w 0xd9451f40118012 0x12444c4019861a 0x189c06084cb1f86 0x2d7c5108da90a4a)))) (q (q (q (w 0x12618686cf188e 0x3045918a770ba1 0x26540fc85250c4e 0x3d46238b5f1442) (w 0x265202bc83d15d2 0xcd425c81f90092 0x6449d830d107a 0x44490882b00ae)) (q (w 0x1edc53d88350f56 0x22ac3658829145a 0x4643a89670012 0x23a407587731d11) (w 0x3a24181828e8033 0x112c55b40498bea 0x1262fa80491db6 0x146427c87831321))) (q (q (w 0x1fec26d8d4f0a6a 0xeec04689a880af 0x17d400c805701d6 0x17141c78a210182) (w 0x7e4024880b065a 0x66455830d066a 0x202c00c81c9028d 0x7e40248a210182)) (q (w 0xe3c455830d066a 0xc3407587648033 0x1242db874c8093 0x7840bb8003018a) (w 0x6c4b388750032 0x6618683351442 0xac31385d11329 0x1264b3887516be))))) (q (q (q (q (w 0x2c8c02483a91075 0x6449d87c90a4a 0x3042fa896710ea 0xc3419a81f91442) (w 0x13942ed85108033 0x6241618d210286 0x1261e98b110e9e 0xe3c476800d0c95)) (q (w 0xbd418680491276 0xa1420e8db6801b 0x2fc427c80031322 0x29ec3db8a2d001a) (w 0x6450688410f42 0x3600488ab0022 0x340eb81c90171 0x22ac00c8a0d1082))) (q (q (w 0x3648280110012 0x2a4c5328b911015 0x149431389990606 0x442fa8c4716be) (w 0x244558d51132a 0x2b1c50489988033 0x2b244c840499646 0x1324289812509f2)) (q (w 0x98c6a78ca70a6a 0x1ecc1818e7f04d6 0x442fa80491332 0x20ec5168d51132a) (w 0xcd40fc8a210182 0xc3400c88470f56 0x241400680091156 0xbd45d082aa801b)))) (q (q (q (w 0xe340494011877a 0x12629e80028033 0x266a02bc525188d 0x4a4001407980e6) (w 0x23629f8002810b 0x1c72049c6351a9d 0x1e244ef409b94d2 0x14ec1f7409fa01e)) (q (w 0x104425b869e8167 0x5ec00140b7960a 0x3ae657812a8173 0x3ee264853509b5) (w 0xaaa087c5a30d29 0x61a089c1fd05ea 0x274c08bc3030e86 0xba08cc9950a02))) (q (q (w 0x298470541218ad2 0x1a9c37941258d9e 0x2628280088253 0x342095c737005d) (w 0x1cc00b40d184fa 0x2ca48018316828f 0x78c4e7414b869a 0x2a400d81810576)) (q (w 0x3d42f88adf011e 0x1ed45bb840b1442 0x2a61e68a1f0f56 0x2b7c0f485db07bd) (w 0x1b3c1e68717061a 0x15f407b8758829b 0x42c3058509029a 0x1bd438b8c070906))))))) (q (q (q (q (q (q (w 0x2a4423885116be 0x323207bc6cf079a 0x5a085c0f10182 0x17ac147414d8bd6) (w 0xe5c00141538542 0x5ee105800282ef 0x7ec1e480c512b5 0x383c0b0401b8036)) (q (w 0xd3415d81aa82c3 0x2fa44304181972e 0x12aa01cc0390076 0x3144d3418788e2) (w 0xb4c06b418f8196 0x227440680a48323 0x6ae2a688f0814b 0x35a0d9c8d701ad))) (q (q (w 0x140c14040d78dee 0x65a030c4c100c2 0x184017806f1fba 0x1860d980a50006) (w 0x1534052c0d70e11 0x1860308775072a 0x18429d81910149 0x2962b2802e80c3)) (q (w 0x35e013860f12bd 0x258a0c8c6af0689 0xc742164197828e 0x6d631b835c8367) (w 0x27a0dfc6450595 0x2b5c45b409f8b6e 0x8e30280228387 0x95a0e2c32b115d)))) (q (q (q (w 0x86408941cb88e2 0x34637380d08227 0x12320e8c6cf0e2d 0x18141fd41d58d5e) (w 0x78e21589dc83c3 0x15ca0f2cb991dcd 0x1449641e981ae 0x2de20a80b683db)) (q (w 0x35220fdc471092d 0x1b94017420187b2 0x84e361802e8417 0xba10ac6c1005d) (w 0x1b8c01742178dc2 0x89e2f7802e844b 0xba115c731005d 0x1ce401742338e3e))) (q (q (w 0x8e61f8802e846b 0xba122c723005d 0x19a4017424b870e 0x94e338802e84a3) (w 0xba12bc3e7005d 0x15bc017425f87c2 0x9de1fc802e84db 0xba13cc3f7005d)) (q (w 0xfac017428587d2 0xa361fa802e8517 0xba147c3f3005d 0x15c401742998cea) (w 0xace39d802e853b 0xba15bc56d005d 0x1c9c01742bb8e56 0xb0e394802e8583))))) (q (q (q (q (w 0xba162c725005d 0x1c4c2bc402f8e5e 0x33638980cc858f 0x1002165c7130aed) (w 0x1c4c3a442cf8e26 0xb5e389857a85a3 0xa16fc7130b35 0x514001416782ce)) (q (w 0x5260a48002828b 0xa176c54f0005 0x374001406380c6 0xbbe1d1800281bb) (w 0xa179c3ab0005 0xe4400142f78762 0xc162a880028603 0xa0e4c1c90005))) (q (q (w 0x73400141c7838e 0x3a60748002839b 0xa02fc05f0005 0x16c001416d82da) (w 0x6f60de800280b7 0xa0e7c1cf0005 0x8140014307873e 0x5d60ba8002840b)) (q (w 0xa0bcc1790005 0x5640aa400382e6 0x1960ac806482ab 0xbea034c15900d1) (w 0x5640ed417382b2 0xbee0ac855483b7 0xaa0acc15906f9 0x20d441587ab107a)))) (q (q (q (w 0xc2627d89588057 0x119a188c2530581 0xa6416243178bd6 0x5c412087d68637) (w 0x5c60fc820310de 0xb2e279819f0595 0x9ec0e281490711 0x284270432782f6)) (q (w 0x2b1a199c0b10653 0x2c459643398092 0x2c405084da867b 0xd0602d80b8867f) (w 0x25c31e81271195 0x25e1c4851f0b32 0x49e10a812114e1 0x254a1a6c24b0d8d))) (q (q (w 0xd461a587a509f6 0x1f2a1a9c50100e5 0xd6e201835780e6 0x353a1aec3531209) (w 0x72421343658a02 0x43a1b5c30306d3 0x190402289b50bfe 0xdb6039849f0e96)) (q (w 0x1cc1bac5011329 0x26421bbc73f06da 0x1b5c27c83d30966 0x3f4401b89210f42) (w 0x140c455814f000a 0x1c447c5870c829f 0x2d8c0a782f3060a 0x1cfc1bb820306a6)))))) (q (q (q (q (q (w 0xbcc6b6414f80e6 0x1f543138a5d006e 0x14ec1b243538e7e 0x22f432482fd0396) (w 0x53e39f8073029e 0x1cc0a783a51969 0x2394331870a8397 0xbf6664854d0a76)) (q (w 0x1c4436d854d06c9 0x72c17e8073141e 0xd920a7c73f029e 0x1cc0a786470c6e) (w 0x53e39f81cb1afe 0x40a0e5c5b103e1 0xb45c44103833e 0x300c1dc826b0062))) (q (q (w 0xdcc34e8637013a 0xdb412b825f0d2e 0xa2c5138285010e 0x92c16083a50c46) (w 0x53c113873f179a 0x191c25a869a8063 0xc62f5803083e3 0x1a4c009865d062d)) (q (w 0x21c0f88b630016 0xb041458a27050a 0x53c1258227179a 0x144c38641f18e7e) (w 0x89c5e682c503e2 0xc439f814f0496 0x7c634984668063 0x89c3588225042e)))) (q (q (q (w 0x2c0098c9484af 0x33434e4317802a 0x2c141f18411096e 0x89410b8ec486cb) (w 0x9ac25b805286ef 0x89c0f8437d8d3a 0x7c6095825701be 0xb042c281a11509)) (q (w 0xe1e2f58227058a 0x13c130802d0265 0x57e072815e805b 0xa161458285010d) (w 0x366a0afc1d702bd 0xe260728b991e7e 0xe2e00f82ef084d 0xe3611083a70431))) (q (q (w 0x33412680510509 0x1a04051439185ba 0x67c09643938d06 0x14404380e50726) (w 0x67e412867f0826 0x67c16d838d04c5 0x184c33f849500e6 0x14d43ba419f8d0a)) (q (w 0x67e3098495033e 0x28221c6c1fd0fe5 0x2c00982970442 0x67c1d3867f0a6a) (w 0x67e3098073092a 0x4c1c9c4370f61 0x14d4072800b002a 0xc5c2f689fa872b))))) (q (q (q (q (w 0x4c21b8693072a 0x125429a80150016 0xe9c0228466862f 0x10e418b838d0b5e) (w 0x2c34980150026 0x14d40cf849500e6 0xc5c2f589a4862f 0x3b4c79f8b4a871b)) (q (w 0x131c0e5847901da 0xe342f584c308ae 0x185430b8635033e 0x3b472b438d862e) (w 0xe3435789c908f2 0x3640f24317862e 0xdf218bc3170646 0x1814110901f1532))) (q (q (w 0x1b2a1bec7430606 0x22ea1c6c6cf18b2 0xe6e03983978012 0xe6c1be8fa30719) (w 0xc5c0cf86270a4a 0x57c31a8394833f 0x30420cfc19f092a 0x4ac1c3437d863a)) (q (w 0xe347d186ca871b 0x189c52c8841105a 0x29aa1c6c6130c2e 0x270a1cec121042a) (w 0xe8e1ce839f89f6 0xe344cd838700fa 0xe9c30986170256 0x6521c3c073092a)))) (q (q (q (w 0x96a1c6c07d073a 0x540098d4f073a 0xe1c17c86930016 0xb1212dc535092a) (w 0x4221c3c121042a 0x14d46a74109873a 0x14d434981088757 0x125412d86350756)) (q (w 0x48410a84ec8213 0x12dc3f0425b8d26 0x1a60b980691352 0x24e7d185fb0125) (w 0x1efc21480a9198d 0x4c65e839519aa 0x18d482e80d7002a 0x20b43658093108e))) (q (q (w 0x14d436786f11082 0x149400483af092a 0x251206bc1090c4e 0x301405481e70d12) (w 0x221c4bc892b098e 0x13ec2fe89bd12ba 0x24ea1d5c009075e 0x2a458581e70d12)) (q (w 0x259c43a89951242 0xbe440a83ab12a6 0x20ec1d780d70336 0x1b2c0498009108e) (w 0x1b3c3788841105a 0x14d408486270a4a 0x3449040d7892a 0x12cc1df8c4483cf)))))))) (q (q (q (q (w 0x17f44de88b51256 0x1cb440a81e709f6 0xc0c00486cf0336 0x13740fc881c8337) (w 0x3b2c663843708ca 0x41746ef80150026 0xc5c0cd86450c6a 0x17d441d807301ae)) (q (w 0x20b436580930012 0x149436786f11082 0x125429a81090c4e 0x1b1c0b587208027) (w 0x7540fb40158bd6 0x13741be80e500f6 0x357c4e18915098e 0x17040fc843b09f6))) (q (q (w 0x5403e85a116a2 0x17f4365882b0ffe 0x116a049c0731336 0x1ffc41488070b42) (w 0x35e2fe86cb1056 0x103417181830eb5 0xf340a584090816 0x24c406b88148297)) (q (w 0x1ffc049822f0296 0x20ac5168a7b143e 0x258c3658829106a 0x266c2fe89851126) (w 0x12dc02e409380e6 0x35e62281731352 0xc0c28288bb022e 0x2840498743033e)))) (q (q (q (w 0x1fac08486271336 0x184c30b809f13aa 0x4c68786190c2a 0x4e03984950a6a) (w 0x4c34b858d0d31 0x27e1cf899a8127 0xb1c122414b80e6 0x4c051869b0a26)) (q (w 0xb3c02e88ec82d7 0x1a6c09082dd010e 0x75c3a180130146 0x83202ec0f9144e) (w 0x7dc042820f02e6 0x13b442c86ab1cbe 0x13bc71b84bf0202 0x17ac2d0807d0fbe))) (q (w 0x1a5c01683150dae 0xb7416c82d51296 0x12dc04382851352 0x45c009805d0b0a) (w 0x75c3a18303084a 0x1cc4ea80051262 0x10b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10182728842672787832839),(1,8117288053044910587932),(2,12953510041),(4,25),(5,128657491853445),(6,7121253930212191174711),(7,31434506572966152534138886),(8,4746561748936031561914460931162156),(9,132507057758304),(10,1085498367851937894),(11,240),(12,1085473625619210336),(13,89845346122521501250102351845067845705734),(14,100615582441544),(15,106113677393948),(17,1085493416559927449),(19,12282175574),(21,933445177628090410027832483846),(22,792724804620984453),(23,9224480053219892379774),(24,139104395731046),(25,84122707042400),(26,9445818463007228428481),(27,837725059920863261),(28,170436516552711),(30,1612345848116297735),(31,57178296066068),(32,106115556016156),(33,3984960646211910934573),(34,132506789388390),(36,14832853020),(37,12282175585),(38,57178967228448),(41,83572548509828),(42,129757741351014),(43,208922041376893),(44,100617394790452),(45,79724055724060),(46,4888607948964854229368568531853408),(47,77524495597596),(48,9335178484771121963052),(49,112709404557340),(50,918813498284212253),(51,918813498284212269),(52,2810221961115799171031362120423205723563204637),(54,309516143387879327719340867605),(55,83571407069208),(56,125906229338259),(57,16980516960),(58,1085468127322505318),(60,132499473432648),(61,12148031637),(62,1630311),(63,100615582441559),(64,968380033428299924),(65,824254399589285984),(66,69290897905570678926319461215453020256),(67,11678236816),(68,13909790856226414174258),(70,139103053766684),(73,8892402627797499379808),(75,191584781024699493085332750933481635902767981960888364),(77,114856845225447782611894374),(79,16913186940),(80,14831845404),(81,1153043564357484640),(82,122610244370528),(84,130870905743551643613831174),(86,120957151772700),(87,68629448161616872110954949991909859334),(88,10268876828),(89,139104396026075),(90,689119468974743621),(91,596758434119069105568045523040),(92,8117414157133011845148),(95,468410099334307872),(97,896305396557430921),(100,1153060605781082156),(102,1076488965479981159),(103,963870386554085521),(104,8781713157802972463148),(106,6715173321073532239896),(107,348491019297446827900095394265345544265757),(109,88520954478620),(110,99516071190556),(111,77380476912861037133086816),(112,99516540985477),(115,11806353092076055748637),(116,10000310300),(117,64684246684886653922869384),(119,3837377670479926820870),(121,15369789542),(122,169328482099236),(123,2576175536411575899882096666517510),(125,14698053728),(126,102815008759955),(129,9224362949183414722711),(132,1085497817156272224),(133,680125461510414389),(134,12147925020),(135,77380144857966264442257505),(136,9298023804345707298861),(137,869294245294473260),(138,7896026202802442354824),(139,1085473625686089824),(140,1026926830530273380),(141,37781367125941306433830918),(142,611599810320227596148336279704),(144,122609975935072),(146,38388006913700347622367282),(147,118207567347808),(148,4612235516962132344882),(149,141303418437728),(152,87971199082632),(155,633898146676459633364312506464),(158,68915413009806897633927200),(159,139098422247448),(161,1720444882952609847),(162,102815008776220),(163,2072672),(164,120409073868828),(165,132505513459808),(166,1908838),(167,1139543209828933734),(168,169334790348853),(169,1085451631762128940),(170,981886983952621597),(171,981886983952621701),(172,9298023808194400591901),(173,4605644311052137225684103372483434435972603910),(174,309517956813362631720034557958),(175,1026926830060511328),(176,10967449453086248475948169479298531332),(179,88521089064988),(180,869298094389772316),(181,42540184473065970555687280342553837664),(182,121508719763484),(183,8892199942721503608928),(184,70123527397882609210400805),(185,9298010295745848385565),(186,8117414157133414563868),(187,103916399665180),(188,8117414153834476961820),(189,103916398542876),(190,968369587665141856),(191,96725650673923516201844767),(192,7951472116774661223595516512051233),(193,14094708658021261910047),(194,9335137999113988604031),(195,1085495068914893005),(196,14094726672420039966751),(197,12913288357382577635351),(198,1396168114978594847),(199,2150158270166174214993048353546246),(200,135801834078356),(201,105014837387408),(202,125358687682633),(203,105561438552128),(212,130857454297190),(213,1139548158437064748),(217,104465887043686),(218,1139543212647858278),(219,3800484182883068911648),(220,128657692295240),(221,140754468765915),(222,106113677910044),(223,135805861142572),(224,968361891083747475),(225,8707723493684836311084),(226,9224353924940186279980),(227,88520954880028),(228,106113677860892),(229,9224480037823038382182),(230,106113677795356),(231,88520417607708),(232,1720444885033402430),(235,106113677860960),(236,106113677795424),(237,7084274890716094791709),(238,9445818463007630213164),(239,9076856545638803193958),(240,8892362067358742782055),(241,3911115109379162546180),(242,12148162708),(243,7121262966548638703688),(244,135255299645542),(246,8892362073958295986272),(247,1245271),(248,4888650044669473167813821923639392),(249,102816485113900),(250,9445723878068264894560),(253,5192893616968540923307988824227884),(254,106115557138476),(256,14094708658021262041135),(258,103915995889692),(260,103366240968837),(261,16845856894),(262,11074297900),(265,16577388670),(266,16577650814),(267,16846250110),(268,12148056108),(269,11074052140),(270,15369281580),(274,16846119038),(275,16576921702),(276,1062975421308510252),(277,141304224686206),(278,9445602263833748308112),(281,141304090058878),(282,141303418986622),(283,1324114368627269666),(284,105015911309438),(286,11208515686),(288,11745419366),(289,12282290278),(290,131406606360702),(291,96218475946086),(292,1044943977483362406),(293,132507191197798),(294,8560109002102114680935),(296,132507192090750),(297,132507191599230),(298,572014331643256864),(299,9261337509270549151846),(300,102816484737068),(301,70730204196261326381629536),(302,95668116070537),(303,106115691405438),(307,14161469621),(308,70126147164337937719640196),(310,122610245099646),(311,12282175561),(312,102816082649132),(313,468429890140913709),(315,105015642677374),(316,105015642808446),(317,102815814148140),(318,129205167022124),(319,881506399096678752654555643910),(320,16979787800),(321,15772442726),(322,106115691053182),(323,609136625364710828609026965549),(324,432392847724298264),(325,106115691176062),(326,105015911112830),(327,105015911243902),(328,107598198429884878544019499),(329,4612154428526722211846),(330,8892199942722308800608),(331,125909316288644),(332,131407411535998),(333,103915728494636),(334,122610244640894),(335,59380540940324),(336,16174686252),(337,128105185050676),(338,130304812818476),(339,7221003337553774560498457678463020),(340,1153027620029538348),(341,6936768498718703976492),(342,8707709976289287110700),(343,8707655929794820931628),(344,8707709976289286914092),(345,141300197212256),(346,8707709976288884260908),(347,122606217838688),(348,1807979101248653754374),(349,1153052361390276734),(351,117658012532790),(352,9445859000902036734078),(353,9445859000900962992254),(354,9445859000902036996222),(356,103916399665196),(357,609133904986599416346117660769),(358,139100906020908),(359,7047494005754975993983),(360,1157563655585259617),(361,139104396091436),(363,1157563658806485089),(367,1157557058515492961),(372,9445818439364909637785),(373,106114751643692),(374,14832738332),(375,106115557138460),(377,139101174472732),(378,12953460780),(379,139100905971740),(380,132507057872940),(381,9298154428527721324573),(382,9445872508948784250932),(383,9445818464105128927276),(384,106115557187612),(386,16980353052),(387,139100904849436),(388,117660629672000),(392,77380476935391134193410174),(396,517282369375181913734801562681486497546246),(397,77380476935387837806010494),(403,9224214307852568068124),(404,107762072420380),(409,107762407964700),(412,14698053660),(414,120960708714524),(415,115458989359132),(416,66497856775233633371127836),(422,1085476372988543078),(424,105565398442048),(425,59156893421057185838655832784967737380),(426,9445818464105330507878),(427,139101107290208),(428,1004424227301081185),(429,139100301295681),(430,139104395624500),(431,1396146123604926483),(432,14611532742962621194306),(434,348489191467072316947604424771989727404128),(436,9445602263833278357532),(437,9445818439364976517148),(438,1153060609002872934),(439,1153060609002479660),(441,9445818464106941358256),(442,15301640289),(443,1130528864486801508),(445,4686036000205548462125),(448,855787295844155546),(451,9445858996502446194784),(452,125357480386713),(453,9445602259984987193372),(454,8412282807796164722761),(455,106115557187628),(456,4848075321335953630440586065682535),(457,89070375157892),(458,8634071634176053026912),(459,16912679036),(461,132501352710240),(462,118210788573280),(463,138552827412553),(464,8855504637150434525229),(465,9298050795153388208201),(467,9298226494919463764013),(468,68623971311841864571679445136055640070),(471,105563317854232),(490,206723488415808),(498,8892407134146643935396),(503,139104396026076),(511,14899929238),(521,1085495065692930092),(525,1085473624947957913),(534,104465887019110),(537,108312768168068),(542,8892375604548789805100),(543,1139515171880231093),(544,3800484196076403138566),(546,12913153249393756520478),(550,125358017388676),(555,1753287),(560,869278850789572704),(561,9445602263833748176940),(563,9076870068534930620518),(565,103366375415956),(569,9113493306615820222627),(571,120407396073604),(572,129203489095812),(576,869299743993569417),(584,125355198414980),(585,99516675170328),(590,100617461989524),(591,16980599013),(592,9335106463470297022591),(593,1139516820744765464),(594,12148039828),(595,1022612829947937540303772672055),(599,14765432985),(600,132505178579040),(601,1022603456898550883340836593717),(603,132505178087520),(604,314474552747727214167479173126),(605,114912656490593),(608,139104127639596),(609,9076870068534930358374),(614,9076784490794282647705),(615,9445872513898599907372),(627,1022576860456646808565098930229),(634,1071984267951915110),(639,1139536612692566080),(650,1108007019066613958),(651,1071984267951390759),(653,792729752691605606),(656,106115154485292),(666,14832853088),(672,14832738400),(673,16980353120),(676,70125409195505694079246433),(677,633898146676441596422794305633),(684,14093884482798926438459),(685,139098489774176),(687,12913288357382577635358),(688,1396220891536703510),(689,122610245099616),(691,122610244640864),(693,122609976205408),(698,1004422578033639521),(706,122610379268192),(708,122610378874976),(709,10201342024),(712,141302076547168),(715,1153043565162791008),(716,9445732885816805687392),(718,1153042464845856864),(724,100067035111527),(727,16577388646),(729,1711436584656003117),(732,869298640253304876),(738,14161297540),(740,1153027620231094316),(741,11363649242107526488089),(747,77380144776884424826626144),(752,869294787197820956),(753,1860104852127309879),(756,15638241382),(757,16175145062),(758,16577650790),(760,1396149973036736534),(761,9297888680411887976572),(764,4612172460517820334109),(767,132507192090726),(783,6899897525270080618520),(784,9445818454209524400224),(785,139101174472748),(793,1153060608666984492),(799,106390084249006641032732701),(802,132507057823788),(804,1139543211641413676),(805,869299194304921644),(806,842272647127703596),(808,9445818439364506812460),(810,1135039063399366701),(812,1153060605781327916),(816,1139548160853123265),(818,100616521982053),(819,129757741342822),(822,1139543209829425305),(823,15369412761),(829,132504104607788),(835,563000534916046884),(836,12550840473),(840,1044943972651024423),(841,128657491853511),(863,12080840756),(891,17249050865),(893,1085496718383169638),(894,1783450743219552262),(895,38388006895662307666591773),(897,4612140932570844381229),(909,1414200105942573098),(910,1085497267937640550),(918,125356406022196),(922,141304224292990),(928,4686035977114931642390),(929,141303418986592),(931,1108011415703437414),(935,1396185707433091110),(936,8412683677646460231776),(938,9224227824150619906092),(939,1783483732595408962),(940,32040076413534073833144348),(941,1765436344710070278),(945,1265547233579999257),(947,3547421),(949,3539048),(950,63140865341164277717481730080164151302),(951,1837526928123854914),(952,29017724957496356041375762),(953,1085496715362746412),(954,128657491853464),(955,163418362088262686699541282820),(956,3252501),(957,125359091278028),(958,596756015898616605217167433824),(959,170157966931473175581349521817321548677126),(962,3350811),(963,98966314598452),(965,106115019997228),(966,8892199937772157141036),(968,3252519),(971,3219755),(972,520003631430057976609522833652068470923270),(973,81920596041781),(975,3350833),(978,864775246866546742),(981,3547445),(982,572014331240570918),(987,3383611),(990,3547451),(993,15369412756),(996,2576175532481312576006844515188742),(997,16107700404),(1001,130870721438240493372104710),(1004,1769972933713297474),(1011,1022416631484268646),(1013,1085497816954929196),(1015,1441221704109482016),(1016,132506519912492),(1017,1085473625686335584),(1018,32039744327097051387052036),(1019,9076829505347931750502),(1020,3514721),(1023,3416421),(1024,3449189),(1025,63474066329023183728713826),(1026,747687158945480748),(1027,3383655),(1028,12080308276),(1029,89070240825416),(1034,132506923229286),(1037,5608481266640972120088),(1039,1026909785281298532),(1040,4612235511464171552818),(1042,95668317397088),(1046,3449209),(1047,810737003167514676),(1051,864780198695960640),(1052,819744202422255670),(1054,3416445),(1055,729666712316706840),(1060,3137845),(1068,1134996176338190460),(1069,777520047269496474970635034670),(1075,1058473471150161964),(1077,68726725345372),(1079,1044926384022208556),(1080,1153060609606508588),(1081,77380587498735047969079340),(1083,1085468126114545766),(1084,6936818041063384121388),(1085,9445818464107208949804),(1088,1044935730877825126),(1093,933444572279579254039859404806),(1095,103366241050668),(1098,4686035995256739479588),(1110,53171270007002193249724695823788670982),(1113,633898146455026638637543243872),(1119,8892272001965815717984),(1137,851279843697311788),(1139,120959433859220),(1143,572025879065829421),(1146,633898146676459623464479490092),(1147,132506923606180),(1153,16846004372),(1167,57178296066084),(1169,1026941125993791584),(1170,14765670533),(1175,77380144830940816575168608),(1182,1153043565162668128),(1185,1153054010657841248),(1195,7748477227934312613130258239766624),(1213,1807988108997664309254),(1219,130306222432404),(1223,1108016365787439206),(1233,262470491963567748312358699024),(1234,9076883580983482826854),(1235,262470491963644302907209203716),(1236,106115691405456),(1247,4686036001307274682413),(1251,309515538740393999324317917212),(1252,1085473625216409702),(1260,106115422937190),(1267,14362091606),(1269,106113140949137),(1279,3416373),(1281,69827377856616),(1283,68727664902248),(1284,8892375604550803603620),(1285,208915598770235),(1286,3449141),(1287,9445872513899807908021),(1290,864796144299327633),(1292,1126015367845797990),(1293,1860069663393112114),(1295,3547457),(1296,169328482099220),(1297,3481957),(1298,4612172464368526991396),(1299,132504104607902),(1302,3383607),(1306,125906363785364),(1311,169328750534676),(1321,1387164214124494893),(1325,1753240),(1328,1860053722890649650),(1330,14765203603),(1331,37782916814578032423903268),(1333,135254830145734),(1339,15637184584),(1341,3383679),(1342,12617949331),(1343,135254360244374),(1344,4685765758938132119590),(1347,8377244297794979301006968348926005),(1349,1445689568937787414),(1352,563007134535999517),(1353,1044961019443748997),(1354,135802303979673),(1358,99516071198856),(1360,8892402629997260972128),(1363,8412440461270913384512),(1364,801725406134829203),(1365,1031449122392187012),(1367,4612149944718035689517),(1369,25233776741),(1374,2629941),(1375,11878793260),(1377,103366240968851),(1379,14765744276),(1380,122060220809366),(1381,12617949347),(1383,12953460894),(1387,12819243169),(1389,9445818455306016006240),(1394,135252212474006),(1396,14020912673430744506413),(1398,10201341976),(1400,208915598639163),(1401,57178967113760),(1402,1711437685778587693),(1422,16174686366),(1424,57178161823764),(1429,1245281),(1430,14765711508),(1432,9224425999028509573298),(1442,119989614136321549866778630),(1444,1044940128723001480),(1447,208915598639155),(1448,1603340847884836900),(1451,11585127269531094761514),(1452,12885696576),(1455,208915733127276),(1456,130300651741288),(1458,169328750534692),(1463,1085496718383685828),(1468,175932665503806),(1469,968369588134944916),(1471,106114550341785),(1472,9335160489621851488409),(1474,127558718603397),(1475,9445872513898734166197),(1476,139102919360660),(1481,75564985015906321535680656),(1483,170427993702407),(1484,14161453204),(1490,135252682399907),(1498,125356473622676),(1505,141304223744064),(1507,1612349146651205702),(1510,16980598910),(1515,120960708944025),(1517,16846127252),(1519,9076883552392757444710),(1528,1711437685778554909),(1530,10805747849),(1536,108312969625746),(1537,619044377214654560521313239220),(1538,15237978994261218517047),(1539,1720444885033271358),(1546,113945944534679554886213691),(1549,1153054008711561376),(1551,12215058486),(1553,563007134804385837),(1554,9224480046622352777363),(1562,1108007568553484435),(1564,1396220897979195442),(1565,112712089878677),(1568,933445177627932783490850267142),(1570,8892199942721503436896),(1571,208915733127260),(1573,1139543212245614785),(1574,1126024166086426726),(1579,1062977070777532518),(1589,125907034923189),(1590,113945944534679554886213687),(1591,1139539363417817152),(1593,1441187618577834029),(1602,102261628657722),(1608,103366643851412),(1609,1878069770264682516),(1615,8412679183392748806292),(1619,93697912953314442981335090),(1626,12080390196),(1634,2875675),(1635,1053962173263806516),(1638,139104127500332),(1642,1053962173263822902),(1644,4685765761137155244052),(1646,1139539913710731452),(1650,1860125193092489266),(1656,1139541012483932224),(1660,1441205211435089949),(1669,1441205211435089945),(1671,1135035763589218428),(1679,1157550457016320096),(1680,1720444884026351671),(1683,14765195412),(1693,15235317908),(1703,128657491853384),(1705,125359091237068),(1714,1441205211435032607),(1715,1153060609606656188),(1719,14765416596),(1723,837769047567384634),(1726,9076761955202818662552),(1727,140754468692156),(1731,1153027620096704657),(1741,107764287570073),(1746,208915598630941),(1753,208915598680155),(1758,15385071003414905503812),(1762,11437553318590417379366),(1764,208915598762029),(1775,128658230165701),(1778,208915598762085),(1793,1387164214258737197),(1797,15200689142615601750066),(1806,1153060609606910171),(1815,1107986125593821343),(1819,122060220711091),(1821,135252481073327),(1822,1044926384022159492),(1839,1112518866104737967),(1855,1085496718383685796),(1858,486445391383273517),(1859,12214607926),(1862,819754649057902646),(1863,7748194942241065255946335701008450),(1872,9335083946571134697635),(1874,13909408013969573388314),(1877,14765555733),(1884,1085493417231163558),(1890,1053967671761666148),(1893,1053962173263577112),(1901,125908175495301),(1909,4685765761137155276832),(1910,83569930969112),(1922,864790645331607616),(1935,968374537145229460),(1937,1603406818917769252),(1939,117660629868608),(1945,12148162713),(1946,12282405017),(1950,9445602263833278357649),(1951,125358419779732),(1952,837769594772398143),(1954,139100771754132),(1955,15302434957),(1957,4686035998006323896349),(1967,3210012722242485723161),(1968,1031424381300129846),(1969,99516809420947),(1971,864794494696104000),(1973,16912449633),(1974,99517748945042),(1976,6973553838894898053144),(1978,8412530533263460368412),(1979,1135006622973837436),(1980,1139510221795295290),(1983,1044935730676400291),(1992,968374536876777616),(1996,139101174407331),(1999,846776245681274924),(2000,9224480051020600803506),(2001,15301681255),(2004,1026936174030258313),(2013,138004079018171),(2017,125908846583941),(2024,1387210952025743396),(2025,125359090729101),(2027,125354258882692),(2037,896319142197739652),(2041,572025878931382317),(2048,138546787459173),(2057,102266795630643),(2063,1085493416425816200),(2065,4612122903329330618397),(2068,58493130969887786238063657035741003806),(2072,103366375415852),(2079,12886147136),(2080,117660629598233),(2082,105560163524672),(2083,105563317608512),(2086,1441205211434975261),(2088,1108003719121936531),(2107,995403830282887304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2470950 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2140d0819d07fd 0x75c3a18303084a 0x15ac02e40858296 0x17c40788ac90b0a) (w 0x52c3a884c7122a 0xefc00289310f5e 0x75c3a18303084a 0x173a02ec08500e6)) (q (w 0x67409684d71556 0xa144d482dd059e 0x181425b8aa11526 0x14212805d006a) (w 0x75c3a180130606 0x1e0038fd680bb 0x266c0d285fd0099 0x3d0442c80250266))) (q (q (w 0xc7418f832109ba 0x27540728f6d0d76 0x1cc07285b7000e 0x1c33789d4800f) (w 0xf34007400780e6 0xf340d98930804b 0x40044ea4085877e 0xc7c0bb834281f3)) (q (w 0x3dfa0cdc10d0297 0x2b2c03d419d841e 0x434596839e833f 0x22ec68581ad0142) (w 0x266c3658835143e 0x9d20eac0f9009a 0x216c11886110522 0x7de3a7871b1a42)))) (q (q (q (w 0x252c0f2c31f03c9 0x1d6c3c8879703ee 0x24c410081830dfa 0x23c0ea80e51e6a) (w 0x28b44ea8893009a 0x1ffc4148a7b0f6e 0x266c07c86cb1056 0x24c447190308307)) (q (w 0xf1c0428405036e 0x266c4ea8183079a 0x22ec0d6819a810b 0x252c28089df000e) (w 0x287c5798409078e 0x2e2003c6cb106a 0x21400341839e8e 0x1ea003c0f91336))) (q (q (w 0x14040a340858eaa 0xf1c1df843f1276 0x21604281f281f3 0xcc407c800901a9) (w 0x3561e383cd000e 0xe6418f8bb5068d 0x66e67c814681f3 0x3e4072800900dd)) (q (w 0x1304250406f800e 0x1b7c0d586331afe 0x131c602892081f3 0xebc49d89911e6a) (w 0x100c004850109f2 0x1bc0a3819b0f82 0x136a037c0d5000e 0x61416f40d5821a))))) (q (q (q (q (w 0x35435984c90e1a 0x6ae17b83050806 0x3d1c0d580db0171 0x2f6c27083af0e1e) (w 0xc1417b810d0012 0x1e003840300de 0x1282037c2cd01f1 0x1c446bf86db0a9a)) (q (w 0x29ec3cc40f98e16 0x1f044b388750f6e 0x3bac28083c7061e 0x6c401b87ef19b2) (w 0x100c16980f9060e 0x6ec0c241ab8dee 0x2c45ed8709030b 0x1bdc00483af060a))) (q (q (w 0xda0dbc4030f96 0x80c0db81b11dd6 0x100c1ad87cb0356 0x61637b81848357) (w 0x17b40da837903bd 0x21d44c88441098e 0x153429d84a10a02 0x13e40c280f90e12)) (q (w 0x100c37b806f0dbe 0xd6c20187cb0356 0xcca037c35b06ea 0x100c3e540f98306) (w 0x1be003806f06ba 0x294c5ab808f0571 0x1ef43f7840902fe 0x1b5c1e38a1f0f56)))) (q (q (q (w 0x13ec4cd408f861e 0x60e498802702ff 0x224c4c29001004a 0x275448a80091176) (w 0xe5a003c00700de 0x1be0038963000a 0x277a0c2cfd30171 0x13720d5c4f9022e)) (q (w 0x20404388791e8e 0x6ac4e184c713d6 0x252c00485b91176 0xcd406081f90752) (w 0x24c4186803f14a6 0x258c4c2889300de 0x20d43d58829000e 0x38ea037c9d50d96))) (q (q (w 0x476192823f023a 0xe0a0d5c5031175 0x8d416041b584e2 0x92c16041b78496) (w 0xcb4195882e8377 0x2c024817883ab 0xaac4c382f906fe 0x1aec10d82a1056a)) (q (w 0x24aa074c05f01d2 0xa4c49541798236 0x4c32a41df93aa 0x197c5e3824a83ef) (w 0x4841ce82bb089e 0xb2404242018256 0x3741a440858416 0xa1412b81b684eb)))))) (q (q (q (q (q (w 0x1920dbc2270496 0xa615882ad0052 0xac57487731269 0x20ac41e88350f56) (w 0x43a148c94f10d2 0x1cc31b86f70bd6 0x11c44ae829112c6 0x205448c42918bfe)) (q (w 0x23e04789370152 0x23c4368c1510c9 0x20d42ff8af501a2 0x20ac41e8b5f0c4e) (w 0x3dc40a892a811f 0x1c365888712f2 0x2a04170809281a3 0x199435689211aa6))) (q (q (w 0x115c37d89a5045e 0x17f42fa85ff08e2 0x34436584e309f2 0xf345438e0a8557) (w 0x17b42638921061a 0xaac37d89910cca 0x1b3c2fa80d10bfa 0x3461ea80070d96)) (q (w 0x2a449542918522 0x23c4438979102a 0x34441a8291000e 0x34617f8086811f) (w 0xe12148c05b010d 0xdba0a2c17b028a 0x1c4e982ab8456 0xa3c0da42b993aa)))) (q (q (q (w 0xa340a241b58416 0xa3406841458416 0x1dcc06f82c11d8a 0x4ac105824b044e) (w 0xefc1e6808481a3 0xb1c7d1804c858f 0x40c445a892b035a 0x86416482590c9a)) (q (w 0xa6c2398e2e8593 0x1ec11d819d10de 0x86418e9031093a 0x221c2fa8179033b) (w 0xb244a282b912f2 0xa6e1708af282f3 0x47a12ac2550425 0x2e9407883bf0ec6))) (q (q (w 0x984023825506ce 0x22d411d81ad0536 0x127406080e500f6 0x25140bc81df063a) (w 0xae437688870592 0x2445a40478432 0x11e0238f75023f 0xd24070816d1add)) (q (w 0xc84191881f043e 0x3860868009116a 0x207a0b6c27906c5 0xd120bcc21f041e) (w 0x386070810d176a 0x2aa4160819902a9 0x5e4382861b01fe 0x127423582130d7a))))) (q (q (q (q (w 0x3d145e68b99063a 0x14ec2a68ec501ca 0xd3c0788a9c81ff 0x39c3e08a2d1f52) (w 0x3fc49583150782 0x27540038f45128a 0x3fe0728b9901c2 0x38481181e51289)) (q (w 0x3cd449540e181ca 0x22d2070c0ff01c2 0x4da070c0e10a06 0x3cca07fc2c5056e) (w 0x347c12880ff0d5e 0x150c02381f713a6 0xddc08f85351d8a 0x4ca023c0e10a82))) (q (q (w 0x24ac7d483cd16f2 0x287c0728f351732 0x47c0238c47108e 0x1494070854313aa) (w 0x2425788b4808f 0x250c1bb4047808e 0x3fe0ec8d8681c3 0x8b209bc1cd010d)) (q (w 0x118c0de81cd05d6 0xdcc25b81b682ab 0xe1a0bcc24b0d3a 0x3864de812101c2) (w 0x2e20ccc74313a5 0x6d2031c2ed00c6 0x9142cc41ad863e 0x109c1458a2683bf)))) (q (q (q (w 0x8d417781c90842 0x5ae0b5859c83cb 0x2445a83750ea1 0x327a116c04712ba) (w 0x1411680e51732 0x11c4ae8009116a 0x8b6181838a808f 0x274a122ca271e79)) (q (w 0x1b7470e425580e6 0xa6e12f82c084f3 0x247a15cc32b064d 0x2bcc007803f0036) (w 0x31406581608037 0x3c01f891f0796 0x9561ba825482c3 0x3e605080b101f1))) (q (q (w 0xb2601384fb1329 0x3aa166c0f70049 0x11340908003009e 0x347c31085971e8e) (w 0x36c050833313a6 0x5e2027c3750162 0xc0414a40eb8566 0xc0c2f580ea82f3)) (q (w 0x13e027811e81d7 0x25e444382cd12b9 0x11c487825513aa 0x1d0409a8002852b) (w 0x118427080f11e8e 0xc044a280b10142 0x9544ea82950232 0x47c06d804f1256))))))) (q (q (q (q (q (q (w 0xb2445a404f86ea 0x49a027c04f0012 0x17ec0684107820e 0x243c1df828f001e) (w 0x275408d8945008e 0x3464bc888704aa 0xb0e16181210329 0x34416182150329)) (q (w 0x46c4a2820b132a 0x221c12a89d513a6 0x13ec07040d192f2 0x6a070c9d30496) (w 0x3e8c070401b82c2 0x13c068801b132a 0x25e4023890f110e 0xe344ca401b9a3e))) (q (q (w 0x6c4ae89d301d6 0x9bc45a401b9256 0x265400d80d18012 0x11347558a208037) (w 0xb64428802d0f56 0x155c0d080870286 0x165c4e984b70962 0x2a9c17a84250b3a)) (q (w 0x25143e485250806 0x25e414a8119071e 0x9544ea801b110e 0x6644958047121e) (w 0x47c495801b052a 0xc0c06b811881c3 0xa5407089d30e86 0x24ac023804f0036)))) (q (q (q (w 0x2654068811f04aa 0x82c14783108037 0x33e4172876c808f 0x13e3e28841209a) (w 0xb0200dc3750035 0x89406f40d18ac2 0x6d414880b881c3 0x82c15c4119828a)) (q (w 0x5ec0ab8002823f 0x3d1c22682b7014a 0x4ac310859701f2 0xccc05880a101b6) (w 0x55e17b870c8287 0xe1a09fc13f1175 0x76a0b0c21704a2 0x14d40818597127a))) (q (q (w 0x250c0b08775044a 0x40e0908127098e 0x1fac12d810511e9 0xe1c359822509e2) (w 0x4160b08121042a 0x175a0cac5410729 0x1dcc0238cc70a82 0x11e105822701be)) (q (w 0x666297862d10d5 0x1d5a0bfc07302fd 0x20f45a28da51bca 0x66448f882b018a) (w 0x2c82062c6cb007e 0x37944d3818f0626 0x20f40ff82071b4a 0x1b2c0cc882b1116))))) (q (q (q (q (w 0x76e125887a831f 0xd3212ac12b002d 0x50c00b425b8486 0x5b2147d03f04df) (w 0x41140c7416d847e 0x21a44a788ff051e 0x16440b0423f8036 0x65483b811512c2)) (q (w 0xd145cc8d6f1f52 0x39479a8d9b1ec6 0x4ac08190408523 0x86414888a512c2) (w 0xc6a11fc28f047e 0x654090817d0b22 0x136c35a81150266 0x6445cc83451f52))) (q (q (w 0x4560728f631e6a 0x5a0c8c23f032d 0x201c2f883bf0402 0xc3452987a1145a) (w 0x256409380f111fe 0x8fc7828114847f 0x256410a8121186a 0x13ec00d891b0322)) (q (w 0x45681f835112a6 0x9d20b6c21302d9 0x21a0c8c219040a 0x5160bd8145036a) (w 0xd520d3c1a70eb5 0x7412d41b58496 0x17dc3e9420588ae 0x16cc14986d5108e)))) (q (q (q (w 0x8fe49088751276 0x51405cc1cf0171 0x206c2708d6f1e8e 0x3e820e7c17b0142) (w 0x92c2f589a506e6 0x31212dc0df044e 0x25c443f89910bfa 0x63c27d8966818b)) (q (w 0x20a4516803904eb 0xa3e1a585f70d96 0x119c12b86b904b5 0x92c2f581b50916) (w 0x314147822703b6 0x31600b82a108ae 0x250c03e80e10d25 0x314090839d02c2))) (q (q (w 0x38600d826f002e 0x1f41ce84fb1215 0x46c47e8905008e 0x384480885d002e) (w 0x3e2023c255022a 0x1f412540e182f6 0x4ac04f839d020a 0x69a023c047002e)) (q (w 0x1d6418c87d9035e 0x3c8c53386d308fe 0x31cc6f286f90de6 0x1e9c51182030c5e) (w 0xe450688410f8a 0x6c70187a1145a 0x30e410041058696 0x201c082809f024e)))))) (q (q (q (q (q (w 0xc3400b87a1145a 0x6c02381111c06 0xa92023c1150696 0x397c54a826103ee) (w 0xaec1628ad705b2 0x16442c482170532 0x136c0998195104a 0x27e0728b991f52)) (q (w 0x20a4403803d04e9 0x49e2fb85a10d96 0x95c12180df19a9 0x6d41a6848b05f2) (w 0x49c0ed824b0bd6 0x4ac15082bf08ae 0x49e2fe818e81bf 0x41c14488611242))) (q (q (w 0x5c0a180df09c6 0x5fc00b40df8036 0x37c49880270287 0x37e04f80470f0e) (w 0x17f449081070409 0x37c0c180171846 0x6c04f80470f0e 0x46c0e788a2808f)) (q (w 0x214c45388bb022a 0x40c062409f808e 0x6c00b812b013e 0x25a04fc0471176) (w 0x69413d81c50a6a 0xa34026807b010e 0xc7c0f981ad0bee 0x96404282c70416)))) (q (q (q (w 0xa8409588a31ee2 0x27c44f80170236 0x22ec42988a70036 0x349a042c115008e) (w 0x296a04bc0a1021a 0x5c09580970206 0xd2c04281050222 0x21602388bb022a)) (q (w 0x5ec0a2805b0171 0x284451881b064a 0x25c4e388aa812f 0x3bb40c74097914e) (w 0x25e42988a7012e 0x1f405182331431 0x3e444028bf5013a 0x35f47178121073a))) (q (q (w 0x1ec11d8ba515ca 0xc74133849d02da 0x84c04b889f0432 0x27e7768c22812f) (w 0x22ec04288a1012e 0x352051c01b008e 0x67c23540b98142 0x1ec2fb8802818b)) (q (w 0x1af40d98ba50b3e 0x3140ac820b0472 0x227c18e82670172 0x84c04b862f0146) (w 0x11c45d80851142 0x11e0a380090036 0x108a03dc5410c41 0x2482042c01f0082))))) (q (q (q (q (w 0x296a04bc92709f6 0x12dc0b540a38242 0xa2c56782b3002e 0x11c090828503b2) (w 0x3160ec80ce8173 0x7641598adb002d 0x2e605c8047050a 0x296a067c03711f9)) (q (w 0x3ac06ac07d073a 0xacc05182ba81bf 0xc0c0b78c4504a6 0x11e05c8047002e) (w 0x4fa042c2f50109 0x24c44e18f5f018a 0x5f408580328147 0x4640e381448067))) (q (q (w 0xb1413b83588173 0x1c2463782510582 0x1c340468ccc818b 0x227a075c3070e16) (w 0x89c0dd406180c2 0x1c2c6bf8cf08207 0x16c35c8144820b 0x11a083c2b10c4a)) (q (w 0x2d64023410b8a06 0x2c46b780b8822b 0x155c31f411982f6 0x5ae0c889048243) (w 0x127445182931141 0x5be429810d0c3e 0x7520bec4050301 0x23f40bd80b901d2)))) (q (q (q (w 0x14b437c40b98162 0x514192883881d3 0x5ec15a805b00be 0x16c0a2405f823e) (w 0x94413e8106823f 0x5ec1768049198e 0xa4c47e80b90416 0x41e150885d0f0e)) (q (w 0x1a8436881e31b79 0x81c415852b0a4e 0x2894365886b140e 0x5fe296886a828b) (w 0x5ba0b5c14502d6 0x5ac44f821902fe 0x1b411b4145828a 0x3c3c8835f0792))) (q (q (w 0x81c64983610eee 0x20d43d5833503fe 0x2d3c4148a2d172e 0x259c365882b107a) (w 0x5143138191020e 0xad4196811e801f 0x3c49d817b00be 0x2bc45a7833503f2)) (q (w 0x20f441a87ab0542 0x64408386cb1056 0x2007c1450c4e 0xcd413f833b0626) (w 0x443a80ae8003 0x1bbc4b383610ef2 0x1eac3ff883d001e 0x1b2c41488351056)))))))) (q (q (q (q (q (q (q (w 0x5143138191020e 0x1e7c03582e68003 0x36cc4b3876f031e 0xaf4365882b107a) (w 0x1dac50f840f19f2 0x33142af400f8362 0x58c27c80ab0282 0x244045858302ca)) (q (w 0x20f43fc8db31346 0x408c6b2882b1066 0xaf43b3852d0d96 0x1dac50f840f19f2) (w 0x1274490405f8362 0x17c3c3821901ca 0x18b43148001001e 0x22ac00b8501028a))) (q (q (w 0x30c13240018a02 0x29c1af822f069a 0x3e113824b131e 0x7fc00789670eed) (w 0x288407a81f9040e 0x211c51687ab0072 0x299a007c34b1076 0x46449d405f816a)) (q (w 0x282c37c806b8a4a 0x3a1a036c2a1001e 0x2be27c80a7804e 0x5f4814406d80da) (w 0x2d63ec88ad0fda 0x13e44b3815d00d6 0x1fe43e280391aca 0x1e843d48a0d145a)))) (q (q (q (w 0xc3400780f51b66 0x12b431686290696 0x92c03686270d32 0x1b42de80af0542) (w 0x3e2fe85f70bea 0xbb40248773198d 0x240408d80b911fa 0x644007885d0f0e)) (q (w 0x482007c5f7002e 0xefc3bf802f0122 0x287c3fc803919f2 0x211c4228967145a) (w 0x89c2fc80e91076 0x82c1a580170496 0x2d201bd023006e 0xe46b28db312ce))) (q (q (w 0x1fe43e2884109f2 0x1e843d48a0d145a 0x16f434c80f5095a 0xdc31386290c5a) (w 0x17f42fa834b061a 0x14b400b85f70496 0x240c12b4037815e 0x5942ab80c1005e)) (q (w 0x89c048808b0c7e 0x2192017c1b10a5a 0x25ea035c85d04b2 0xbe1df82bd005e) (w 0x1d9c3fc8cf91aca 0x3a44238845143e 0x2ac0a0406d8bf2 0x1db4045816502c6))))) (q (q (q (q (w 0x1d9c67c8d65081e 0x408c0d8852d143e 0xf2c545408b9b66 0x18fc2af818b1aca) (w 0x1e143f6808b0ffa 0x36cc5a7876f0fb2 0x103a045c52d09f2 0x1fe467c8d65005e)) (q (w 0x211c4228a1f0ece 0x1a6425689670116 0x1b431386290c5a 0x92c150902300d6) (w 0x2482017c1b1002e 0xdc0178787033a 0x17d400b82a1001e 0x17f445585fd0bee))) (q (q (w 0x454023801b0002 0x3e02589308003 0x42c02380011ed5 0xaec10a85748003) (w 0x12ec03b8a150582 0x153463782510d36 0xd2c43882790e12 0x5c1698abf179a)) (q (w 0x138c062402f9786 0xbc48d87a50426 0x5c1698bc3179a 0xbe0008047208e) (w 0x2e244738b3109bd 0x8ac5e680ea806f 0x29c030406b802e 0x287c073850309f2)))) (q (q (q (w 0x2acc4388835019e 0xb4c11581db00d6 0x2f3401780170556 0x6023801b0002) (w 0x1e92017c0590221 0x17c381405989f2 0x2bc3178203061a 0x80c800891e80bf)) (q (w 0x17c007802f00be 0x138c013400f805e 0x8fa02fc921040a 0x3c06e814b0a02) (w 0x6c0238001022a 0x140402f40618696 0x3dac0308047002e 0x27c44f4061808e))) (q (q (w 0x184595406b8a06 0x2b1c0054061808e 0x191c31b8037089a 0x2c45e6822b0e12) (w 0x2e00b8061060a 0xde081827710ed 0x1b6182833d1e4d 0x22c2045c2f71ecd)) (q (w 0x92c27c82c504da 0x1afc0048e85044e 0x189c32386370eea 0xc145e6822b0e12) (w 0x6c0308001002e 0x1dd2048c0470016 0x359c385808d0c6e 0xbdc5e6822b02ae)))))) (q (q (q (q (q (w 0x2c0308091002e 0x18655e80f48017 0x1f1408183bf0335 0x3d448f8a0d0bee) (w 0x2bc101822b179a 0x40d8813c811b 0x132048c0470016 0x24408183bf0e5a)) (q (w 0x2c00081b1011a 0x8ac5e680470036 0x24140404d802e 0xe5a026c04d011b) (w 0x6c026800f00d6 0x932007c001008e 0x2fc02f404d9692 0x1ae28085f71ef2))) (q (q (w 0x12ec02880371429 0x68458e81b506e6 0x40c4c782c51702 0x1ac11385eb0496) (w 0x5fa01bcbcd0456 0x14042fb899b0c5e 0x266c344823e80d7 0x6c400780370a02)) (q (w 0x6c02380010016 0x5b413b825c8123 0x89c18e8bdf085a 0x6c401b806b0122) (w 0x6c007800b0002 0x2cac0234001808e 0x2d6400b80010017 0x11e41d04001808e)))) (q (q (q (w 0x3e6424a820914fa 0x2f345078b87074a 0xa12007c0010e6a 0x200a01bc28b048a) (w 0x9aa048c4bf01ca 0x34204fcfa91e7e 0x29fc6a780f104a2 0x28b413c8661042a)) (q (w 0x13e43d086271322 0x80c1868fd10086 0x241402f80050cda 0x14045e6873500fa) (w 0x400d8047002e 0x266c557805e8087 0x10c00b8cb50a02 0x1082021c0470036))) (q (q (w 0xde01b841f0836 0x41d28735001e 0x244410400f8086 0x18bc29683150daa) (w 0x14044cd805f1276 0x11c11a81e505d2 0x17dc00780430b42 0x3e00b80010036)) (q (w 0x107c21381cd0509 0x2e007800a8087 0x6d41b989eb0975 0x8d42f5824b0606) (w 0x3e0058001008e 0x402fc031002d 0x2c400740918016 0x17f42c5400f802e))))) (q (q (q (q (w 0x2ac61181aa8157 0x3c048801b008e 0x2d6105829a801f 0x1c0c013830d1d0d) (w 0x308c055852d09f2 0x244023801b1ed6 0x3e0238cb5001e 0x2dfa055c1bd026d)) (q (w 0x2040998acf0a36 0x11e205ccf3f1f52 0x9ac22b821f184a 0x95c04e89a50506) (w 0xdcc34e83a7036e 0x92c2f583030d2e 0x2c11382351392 0x24400b800f0002))) (q (q (w 0x10417a83688017 0x188c6bf84ce801f 0x2c0008735179a 0x2447b580468123) (w 0x5c403b81b68123 0x1de12585eb06e6 0x26408986190021 0x97c14281c3012a)) (q (w 0xbd40fe85c9084e 0xbd402140958432 0x8d400b40438082 0x10e00580010086) (w 0x8d417a80770d0d 0x1dc2fb8a9080ef 0x14b411a82a9019e 0x40058cb5002e)))) (q (q (q (w 0x2bb4048801b008e 0x11c28180470086 0x11e086878a8087 0x400b82350129) (w 0xda000c00b0086 0x1b4039400b846a 0xde000800712c6 0x178400d85f704e5)) (q (w 0xde00b8037000a 0x10e000800716b1 0x270c05884c7013d 0x53c27c83030bd6) (w 0xdc00b80010086 0x18843bd89c2806f 0x1d0c02e899b09f6 0xdc06d807312c6))) (q (q (w 0xde00b8001000e 0x4036c503075d 0x1cfc182871080ef 0xa7c313806f05e6) (w 0x5c000820300ee 0x1be00d85f7006e 0x1bc048c009027d 0x53c0d5406f806e)) (q (w 0xdc000801700ee 0x5c01b839b00de 0x1eac07a80ae806f 0x6c57a8203108e) (w 0x140428188ab0002 0x304194406f806e 0x80c1bd833b0876 0x457a88470f56))))))) (q (q (q (q (q (q (w 0xde01b806f0036 0x245439f82f305f9 0x400388ff1226 0x474055406f806e) (w 0x43968a02812b 0x1bc01b801b0c5e 0x17f40a7899a806f 0x1be000801b0bee)) (q (w 0x3a1c78f887f01dd 0xcec06084f90a02 0xc3436588350f56 0x20d43d58a530616) (w 0x6c101806f0d96 0xd4a037c0170086 0x20ac3d587ff16ca 0xc42fb86cb106a))) (q (q (w 0x5c037806d0356 0xc6000801b0406 0x140c743804b1155 0x211c3d580f50a02) (w 0x6c101800117e2 0xc665a80370062 0x26a41ee80330145 0x24c40b98c45077e)) (q (w 0x1408b830300e6 0x1c0cb8037002e 0x1382019c0310002 0x17f421d80c10372) (w 0x80c512837b0676 0x2bd442387ab0c5e 0x400d89bf011e 0x311445f869c8097)))) (q (q (q (w 0xc0c2f5817312ae 0x29ec0258743022e 0x26fc57a883b002e 0xc400080330dda) (w 0x242019c0370036 0x2282037c0330062 0x2d942e580cf13b2 0x1eac07a804b0406)) (q (w 0x26fc57a8847002e 0x4101803300de 0xce01880370036 0x1cc08b830301ad) (w 0x1cb436540378e86 0x245457a8841105a 0x244c00d800100e6 0xeba018c0310066))) (q (q (w 0x1c01889630116 0x1cfc1b540338002 0x7047bb404b85de 0xd240e484f91386) (w 0xcc02582ef01ba 0xa0445d40338062 0x2019c5030066 0x1372025c01b11de)) (q (w 0x1564013406f9802 0x5dc4a9823f1276 0x2bd4280883b14f6 0x403680010036) (w 0x35dc2538e8c80db 0x2a541a4883b0fce 0x17ac57a8c9114fa 0x22e23580010036))))) (q (q (q (q (w 0x1dc036804b021a 0x1ba019c0330062 0xd241078b9914fa 0xc4019810d05de) (w 0x3db403e8e368067 0x4bc17d81010a26 0x2f5c26e8fa9091e 0x3945cc84f91386)) (q (w 0x124c1c9406d9176 0x3e64251820914fa 0x2e44e1406f874a 0x1b40728b9909f2) (w 0xcc021806f1176 0x562021c5030062 0x394035808b0d12 0x140c1d7801b0dda))) (q (q (w 0x366c455406b8002 0x2d442e081f90876 0x140431785a10bee 0x45f888411002) (w 0x2e44c8406d8036 0x124c27c8b991156 0x1ac280806d1392 0xc401980430a06)) (q (w 0x2e647d44033802e 0x57c09f404381ca 0x400381970062 0x12c035c0090066) (w 0xc7c0ac833e8097 0x3947998b990116 0x1ac37680330062 0x12e00083af0096)))) (q (q (q (w 0x12c019815f0061 0x6c7f9806a8063 0xc601888ab0002 0xc2019c7430459) (w 0xa2018c0170012 0x196406481d30326 0x1cfc33681fb001e 0x19ec31182d30c92)) (q (w 0x145416584ec8053 0x98c34582ae8097 0x13840698859041a 0xb540168065089a) (w 0x68425b808705b2 0x1ec2cb84250b3a 0xe6c0eb805d001e 0x1c0cb867b0e86))) (q (q (w 0x5c03980310002 0x206c1a089a8805b 0x214020801f1146 0x1b2c0c7802b0142) (w 0x229c00080310036 0x2445585fd10a6 0xb400b87430036 0x11e4032801080bb)) (q (w 0x3b406c8c3b17ea 0xcc32880ff111e 0x7f43c582190032 0xc402e86bf0e86) (w 0x4ec3b84011802e 0x6241b887190272 0x663db8a7b14c2 0x20ec62385250ef5)))))) (q (q (q (q (q (w 0x202448580338032 0xefc03d86cf0b42 0x415081d7084a 0x33c00288fb062a) (w 0xc4007878d0552 0x77202ec01b0e86 0x242c4918cc705f2 0x1ec482805d09f6)) (q (w 0xc43c6874303ae 0x1b3c271803280bb 0x41df874300f6 0xcc27d82be8067) (w 0x3c3c680cf1242 0x404c15081d7084a 0xc4154800500ba 0xce00d85a10e86))) (q (q (w 0xec11887f50031 0x1eb40928e0b0c52 0xfc06581991406 0x1b3c2d085f70066) (w 0x6c007878d019e 0xa840eb8425077e 0x1402e90130002 0x663a180310552)) (q (w 0x248448e8861024d 0x115c28b40338036 0x29ec2f1874f12ae 0x17ac0198e0b145a) (w 0x1402e90130032 0x1e3415480cf0542 0x6c3a18031001e 0x5c01680110002)))) (q (q (q (w 0x4600483ae801f 0x9a00cc001001e 0x48c248403380fe 0x54c124888106ce) (w 0x17ac2d780750486 0x5c15084570066 0xce01384e30062 0xc3425c403b8032)) (q (w 0x400d805d91fe 0x41da032c869129e 0xe240218e370b12 0xb40328f3317ae) (w 0x17f401d891b0032 0xc2400d800f12a6 0x196007895300fa 0x2035c0db01f1))) (q (q (w 0x246c434894f00ba 0x17600d89530bfa 0x17410c804304d5 0xa8401680650bd6) (w 0x640078031002e 0x1df4564400f8076 0x36c070405d898e 0x3d0448e88fb031e)) (q (w 0x1742ab8c07079a 0x29ec41e803d00ae 0x1b2c414882b100e 0x6c01885a10bee) (w 0x31b436540578002 0x439687871202 0x1ac0bd901280bb 0x21842fe818f0972))))) (q (q (q (q (w 0xc400d8921123a 0x12cc70540658002 0x17403283cd061a 0x4367801b00ae) (w 0x1ae404890a80af 0x19427389711881 0x20a4403803d00d6 0x6c2d085f70d96)) (q (w 0x1a440e8403d8002 0x382c5168a7b1b8a 0x17403283cd061a 0x15c22b803d0bd6) (w 0x17aa01ec0010036 0x98400982af0b52 0x2e6426d8f470826 0x39410c83890086))) (q (q (w 0xa84016800f007a 0xec00c8031002e 0x6603c8998801f 0x3e7a016c6e70389) (w 0xee0fe80e51586 0xf617680491d95 0x2dea021c1491d95 0x5c2ff80150482)) (q (w 0x614024804b0d26 0x3c00084c70bda 0x72402080b100c6 0x3c27c89e70062) (w 0x18c0218174802b 0x2bb4007403d807a 0x141404015802a 0xc402081688087)))) (q (q (q (w 0x131c7d481328093 0x12e05881c91216 0x20a41df8a1b0259 0x12c18686cb0c96) (w 0x17dc023804909f2 0x3c00d81c90162 0x12600a80310082 0x16c41f832d1725)) (q (w 0xb415682b10436 0x11ec17c86e704fa 0xa9a016c2f50082 0x26a4138838102ce) (w 0xf40de81cd010e 0x228c40d87ff005a 0x1b2c015882b1172 0x17dc023889f05ea))) (q (q (w 0x10402488531176 0x5400d85a10062 0x192445c402b8002 0xc40158049060a) (w 0xf2023c0050057 0x206c1ed802d012a 0x12e2016c0411146 0x55416b802d061e)) (q (w 0x22ec2fb8521113e 0x104007804710a6 0x400a801b0062 0x5601580430056) (w 0x54015c503001d 0x14040ad8756802b 0x4367801b0c52 0xb6007852b0a4e))))))))) (q (q (q (q (q (q (q (w 0x54007850112cd 0x40038962802b 0xc40c8872c807b 0x20a453d81d08083) (w 0x23fc47d86cb079a 0x21ec0c880410cbe 0x400782d10062 0x742020c015007a)) (q (w 0x24841e680f51092 0xc443d865f12a6 0xf4000800f05a2 0x5c31385fd0b7a) (w 0xb462340438036 0x1eac3ff883d0072 0x20a441a882b145a 0x104021802d8d96))) (q (q (w 0x189c00b802b075e 0x10600a803d0002 0x3c01881911969 0xe405480ae8087) (w 0x2d7c41d8847145a 0x3c5ac800f0002 0xac1d78043007a 0x104023c001002a)) (q (w 0xac02183ae8083 0x40168001002a 0xf400d80410bee 0xb7a015c047002a) (w 0xc1400388730dee 0x401586ed060e 0xae00a800f0062 0xeba016c4f9001d)))) (q (q (q (w 0x3a019c0090066 0x201ec01500ee 0xae01580150066 0xce01e80310321) (w 0x2404092830d015d 0x253c003803d0066 0x54015842f0862 0x5600780010036)) (q (w 0x3a00dc5010019 0xec482402b9656 0xac00785010062 0xee5ac800e8067) (w 0x344cd40338066 0x3c28083310002 0x10628081e6807b 0xf6007803d1d0d))) (q (q (w 0xc401e8029002d 0xa601d80330056 0x16401480050055 0xac00780290696) (w 0x547a5800e8053 0x3c7438001000e 0x140c1d7802d004e 0xa400780010806)) (q (w 0x2003c5b70003 0x3eec626400f8fe2 0x1bea00ac00101e6 0x26940f84029845e) (w 0x3cc02281870496 0x39fa015c001044e 0x244a016c001008a 0x1fda018c0010fe2))))) (q (q (q (q (w 0x2dec56781010482 0x2c40e48081025a 0x1d1a019c0010bda 0x1ab42e28457047a) (w 0x17a45c2833f0066 0x244a01dc00101e6 0xc465a803b006e 0x2c05a81728063)) (q (w 0x2e113824b046a 0xf600087f10f95 0x2444f80310222 0x20fc19183448063) (w 0x88471e823d0926 0x407985e9170a 0x1c425282688087 0x3cc2f48b850442))) (q (q (w 0x10c022c00101ca 0x7a2018c0310012 0x2021c0010b5e 0x190400040478442) (w 0x12e30280008093 0x202bc6450001 0x174400040598b5a 0x1762e7800080b7)) (q (w 0x2031c44b0001 0x111c00040658b9a 0x1b6111800080d7 0x2037c2110001) (w 0x18d400040758ba6 0x1e60038a7680ef 0x203dcb850001 0x3374000407f8baa)))) (q (q (q (w 0x21675c80008103 0x2045cddf0001 0x3d84000408f9db6 0x2567e180008123) (w 0x204cce7f0001 0x407c000409f90ce 0x2a651a80008147 0x2055cea10001)) (q (w 0x199c00040b58e3a 0x2fe07980008173 0x202ac0550001 0x2a4c00040c396de) (w 0x32662b8000818b 0x2065c0070545 0x2824000407180e2 0x3460f08000819f))) (q (q (w 0x206bc49f0001 0x8c00040d989fe 0x36e1f780008047 0x206ec2290001) (w 0x87400040e1837e 0x3a63e1800081cf 0x2075c1ed0001 0x10f400040ed925e)) (q (w 0x3c6635800081df 0x2079c8f70001 0x1c07b4035806a 0x2ce059800081ef) (w 0x207cc1870001 0x1c166409b8136 0x3fe6258000800f 0x2080c2970001)))))) (q (q (q (q (q (w 0x10c018400186da 0x10619880408063 0x1d403f85f516c1 0x40e007801680ff) (w 0x1eac60f8151158d 0x2d40678013108e 0x1b3c05f85eb0136 0x41e0188041002e)) (q (w 0xefc451801f02f1 0x131c2598c050a02 0x2452d8c1f001a 0xcc42f083350f42) (w 0x1112085c0170d9e 0x296c3f6818d09c6 0x21046e487d91d1e 0x14bc2948a2d14f6))) (q (q (w 0x1bfc44a87a1141a 0x307c367830d01ea 0xc408381f90216 0x3ea081c3970206) (w 0x3451085010182 0x33c04d88470f56 0x17ac3678331017e 0x29940378432801b)) (q (w 0x2d7c313805d012a 0x225450685251082 0xc3400681f901ea 0x25a006c5eb017e) (w 0x2d4067801303ea 0x1d0c0eb85eb017e 0x12040b9405d9d0e 0x24408b8c450262)))) (q (q (q (w 0x17401d81d70606 0xcc4006800f1d0e 0x13d2006c1030062 0x159c22b8087048e) (w 0x1d404f808a801f 0x3600680168077 0x12dc341800f0be5 0x22cc53281f50b2e)) (q (w 0x2d4067801301f6 0x75c05f85eb0e86 0x329c37d400f93be 0x24c405f80f91a1e) (w 0x277c2f580fb03ae 0xc3419a87a1145a 0x17600781f91262 0x174069806f0be5))) (q (q (w 0x40c0068f6b001e 0x3e008800d8062 0x1f2a02ecf4b16b1 0x2c419c808b005a) (w 0xcc405f807f00ba 0x1b2c07b8958805b 0x28b4415833d0072 0x22543d089ff0a4a)) (q (w 0xb40fc86ff01ea 0xc4006830d09f2 0x1f2a016ce87001e 0x288406080fb019e) (w 0x189c5af88470f56 0xcc40a680bf0192 0x189c05c883680bb 0x299401c8b5f000e))))) (q (q (q (q (w 0x14945168841012a 0x3d444a87a1141a 0x176186805d03f2 0x249c48c830b0029) (w 0x30427d8a3f066e 0x33c42380fb0f56 0x17ac05a809b0026 0xcc405f89210f96)) (q (w 0x299200ac05d0d9e 0x7ac12788390126 0x30c37d85ff00c6 0x2fc2f580f919aa) (w 0x1d619880fb0f96 0x5403a80d30121 0xc4006802d00ba 0xf940d44015801e))) (q (q (w 0x3ec53285f3047a 0x2fc06480cf0026 0x37140148d0e805b 0x1e840698a2d01f6) (w 0x7e403780f510b2 0x3e47b5807b005a 0x258c01285f50f96 0x3c00a89311126)) (q (w 0xc419880bf001a 0x7c40b08456801b 0x3e4125812b0056 0x560a68017017e) (w 0x52014c04b002d 0x1bb400ac00d1656 0xac00488a68057 0x140c02f83ae8057)))) (q (q (q (w 0x3e0078147001e 0x5400b822b0001 0x2344c2400f801e 0x3e021800f0056) (w 0x189c07a81f900a9 0xc3467281290f42 0x10bc00780451202 0x24744c286cf0862)) (q (w 0x68a006c043001a 0x11dc05e80bb053a 0x1af4142808716fe 0x8940288241047a) (w 0xec13582630992 0x53403d80e705ea 0x56113800f017e 0x165a015cfeb1899))) (q (q (w 0xf2016c0a50a6a 0xc4198800d002a 0x115c0058032802b 0x2fc12585eb08ce) (w 0xcc400b8227001e 0x2e00a800d0062 0x1ec4c7802b08ad 0x92c2f580bf08ce)) (q (w 0xcc43e5820b044e 0x194312402b8062 0x137413680cf1806 0xa1c19780d3186a) (w 0x115c2638c4d0396 0x3e423384c304ae 0x3c05f824b0bd6 0xcc401587cb044e))))))) (q (q (q (q (q (q (w 0x54006800b0062 0x1bdc000400b8086 0x3602f800a8003 0x2c00680010f95) (w 0x1a2000c00f008a 0x3b408b8c45018a 0x5a005c7430606 0xc0408b400d8e86)) (q (w 0xb6c066400f8016 0x245400d88fa802b 0x6c0208f6a8037 0x1a7c24485488037) (w 0x1cfc02480ff0606 0x6c00080170052 0x6c0028b2a8037 0x164106805a8037))) (q (q (w 0x152c12883908057 0x8d40148303084a 0x94c5bf40318002 0xa418180310a96) (w 0x6c00b8001046a 0x6e59580051656 0x3114018c0f30721 0x39c55086bf000a)) (q (w 0x5c181802900ae 0x1bc06740338002 0x2b42b180590077 0x131c05089250b2e) (w 0x1063a1801f007b 0xcc020800b0d7d 0x242c00b802900e6 0x158c765400b8036)))) (q (q (q (w 0x39c0768a6b01e6 0x2452d802901c2 0x19ec00d874300fa 0x1092019c001002e) (w 0x39c00286970062 0x19ec01981d70052 0x6c00b874300ae 0x1dc05b40318002)) (q (w 0xf2019c00106ca 0x7c01ec7430052 0x22200fc01b002e 0x1b3c60f86cb061a) (w 0x400488ab0bf6 0x3ac01987f28083 0x131c02040338e86 0x17ec063803e8083))) (q (q (w 0x1044cd88bb1262 0xcc000801b00e6 0x2c00f801b0052 0xf200fca5b002e) (w 0x5c01b801703ae 0x4d405080028067 0x3040288ea500ce 0x13406289410d96)) (q (w 0xdc01f80ed084a 0xa41818005001e 0x26444e182bf0bf6 0xc400f81d70066) (w 0x6c00b80730e86 0x7bc001c0010016 0x1427d81e68017 0x6c001800b0286))))) (q (q (q (q (w 0x1a7408481de8007 0xacc14284b7006a 0x354000400b8606 0x7e00d8003001f) (w 0xa400b800b1835 0x7c00181d70566 0x1cc4e040038036 0x1294405400b9386)) (q (w 0x2cac06880e500e2 0x140400080031332 0x7e07280e88037 0x2445540318006) (w 0xd607880028067 0x8bc00487ad1145 0x17ec01a8003010a 0x307c00080170066))) (q (q (w 0x5600a80008013 0x37a004c0310011 0x24019c0171656 0x27402940098062) (w 0x2a400a80210d3a 0x214181804b0146 0xc004804701e6 0xc00d800c8007)) (q (w 0x240028033002e 0x36437b81048007 0x42002c00301ae 0xe7418440098006) (w 0x2cac004800e801b 0x18c69d80dc8013 0x40401d8432801f 0x23c828833909ba)))) (q (q (q (w 0x2403e8215098e 0xbc00440118002 0x414421940158006 0x2644077802b01c2) (w 0x15c27c850100f2 0x4004801700fa 0x5c02b800f0037 0x860018952801f)) (q (w 0x4403584cd05f5 0x2cb400384dd042a 0x21d44c88e87098e 0xa4013807d12ce) (w 0xc28084f90dda 0x8400a80010012 0x3c00b86ed0a02 0x13c5068a20801f))) (q (q (w 0x544b38875015e 0x304376801b0042 0x2428080b101c6 0x74490400f801e) (w 0x3a008c0090002 0x36a007c009003e 0x1f2c280899b060a 0x258a00bc003001e)) (q (w 0xc3e5800f000a 0x3e0078f6a800b 0x29c1e6806119f1 0x353c128809903f2) (w 0xa408784f90a02 0x1bdc059854d0012 0x3c0248cb501b6 0xc00b87cb000a)))))) (q (q (q (q (w 0x22a002c009003e 0x2407780e701e6 0x33c0458d3a801f 0x5e00280fb01e6) (w 0x8418688950019 0x14940fc896300fa 0x1b4037883714ca 0x40048003000a)) (q (w 0x3427d87a4801b 0x3600180090042 0xc3e58029002d 0xc47f800d002f) (w 0xd443cd891a801b 0x17ec47f800d0037 0x2400180010042 0x22c06c8080801b))) (q (q (w 0x20dc03780ab01f6 0x142a1855b012a 0x3400d80090006 0xc47f80210bf6) (w 0x2c72006c0010012 0x944642869701fa 0x225436586870256 0x6e0008009000a)) (q (w 0x13ec012839d0015 0x6c4c280190bf6 0x27fc516882b0072 0xd2c18680f50f42) (w 0x143e5807d001a 0x2e00180010052 0x1eac41e8b4f0669 0x6e36588351056)))) (q (q (q (w 0x20c178866b0125 0x442fd801b1262 0x4c219808b0016 0x171426d84dd0a4a) (w 0x7e4037806d002a 0x3ec0148017001e 0x400480050f96 0xc00283570006)) (q (w 0x20bc02b802a8017 0xc62007c0150196 0xb437c81a50a5e 0x210431380570a0e) (w 0x4ac02d80cf0f8a 0x2884003806f141a 0x444b388751016 0x34c07181010182))) (q (q (w 0x143e5800b0162 0x24001800d0052 0x189c0fc805a800f 0x1a8c3d58a070676) (w 0x17ec3658b21106a 0x38c08080c1000e 0x4014800b01a6 0x941d140078012)) (q (w 0x6401185fb1262 0x1c44989850be6 0x1f4005800d01a6 0x2400080050f96) (w 0x38c3e5800f0006 0xc004800b01a6 0x7c001800506ae 0x12))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3778,(R u1 Z3 1),(R u1 Z3 1)⟩,Z881,Z1605,(R u84 Z2677 84)⟩,⟨⟨(R u71 Z330 71),Z3924,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1062,(R u37 Z1911 37),Z2887⟩,⟨⟨Z523,Z4020,Z523,Z523⟩,(R u84 Z1225 84),(R u60 (R u44 Z2240 44) 60),Z3198⟩,⟨⟨(R u7 Z710 7),(R Z4095 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1494,(R u44 Z2448 44),Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z905 84),(R Z1655 u92 92),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z369 71),Z3943,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1111,(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57)⟩,⟨⟨Z573,(R Z4038 u100 100),Z573,Z573⟩,(R u121 Z1270 121),(R u101 Z2320 101),Z3247⟩,⟨⟨(R u71 Z751 71),Z4117,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1537,(R u57 Z2490 57),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z950 84),Z1728,Z2790⟩,⟨⟨Z440,Z3962,Z440,Z440⟩,(R u7 Z1141 7),(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨⟨(R Z625 u5 5),Z4057,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1336 u92 92) u122 122),(R u106 Z2366 106),Z3306⟩,⟨⟨Z790,(R Z4143 u56 56),Z790,Z790⟩,Z1554,(R Z2562 u58 58),Z3614⟩⟩,⟨⟨⟨Z292,Z3905,Z292,Z292⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1873 37),Z2824⟩,⟨⟨Z480,Z4000,Z480,Z480⟩,Z1182,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3142 121)⟩,⟨⟨Z665,(R Z4075 u56 56),Z665,Z665⟩,(R Z1388 u92 92),Z2408,Z3331⟩,⟨⟨Z811,(R Z4164 u56 56),Z811,Z811⟩,Z1583,(R Z2616 u59 59),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z885 u20 20),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2700⟩,⟨⟨Z334,Z3928,Z334,Z334⟩,(R Z1072 u69 69),(R u101 Z1933 101),Z2895⟩,⟨⟨Z531,Z4024,Z531,Z531⟩,Z1232,(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨⟨(R u7 Z720 7),Z4101,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1498,Z2465,Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,Z909,Z1659,Z2758⟩,⟨⟨(R u1 Z389 1),Z3947,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1122,(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121)⟩,⟨⟨(R Z593 u92 92),Z4043,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1277 121),Z2339,Z3260⟩,⟨⟨Z764,Z4121,Z764,Z764⟩,Z1541,(R u121 Z2516 121),Z3569⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3880,(R Z162 u20 20),(R Z162 u20 20)⟩,Z958,(R u106 Z1756 106),Z2794⟩,⟨⟨Z454,Z3966,Z454,Z454⟩,(R u7 Z1149 7),(R u121 (R u106 Z2096 106) 121),(R u121 Z3041 121)⟩,⟨⟨Z635,(R Z4061 u56 56),Z635,Z635⟩,(R (R Z1340 u92 92) u122 122),Z2370,(R Z3313 u124 124)⟩,⟨⟨Z796,Z4148,Z796,Z796⟩,Z1558,(R Z2567 u58 58),Z3620⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3909,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R Z1888 u5 5) 37),Z2834⟩,⟨⟨(R u106 Z484 106),(R Z4005 u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,(R u84 Z1209 84),Z2207,(R u121 Z3150 121)⟩,⟨⟨Z683,(R Z4080 u100 100),Z683,Z683⟩,(R Z1392 u92 92),Z2414,Z3341⟩,⟨(R u1 Z823 1),Z1588,Z2641,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z894 84),Z1634,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z344 7),(R Z3932 u56 56),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1077,(R u101 Z1937 101),Z2902⟩,⟨⟨Z541,Z4029,Z541,Z541⟩,(R u57 Z1244 57),(R u37 Z2291 37),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z736 71),(R Z4106 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1529,Z2477,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u37 (R u1 Z1678 1) 37),Z2773⟩,⟨⟨(R u1 Z398 1),Z3952,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1126,Z2051,(R u121 Z2939 121)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4048,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1288,(R Z2351 u42 42),Z3292⟩,⟨⟨Z774,(R Z4125 u56 56),Z774,Z774⟩,Z1545,(R u121 Z2529 121),Z3575⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3886,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z999 84),Z1773,Z2798⟩,⟨⟨Z469,Z3972,Z469,Z469⟩,(R u71 Z1165 71),(R u106 Z2148 106),(R u57 Z3110 57)⟩,⟨⟨Z644,Z4066,Z644,Z644⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2374 106),Z3319⟩,⟨⟨Z800,Z4153,Z800,Z800⟩,Z1563,(R Z2589 u122 122),Z3645⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3913,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1028,(R u101 Z1892 101),Z2841⟩,⟨⟨Z493,Z4011,Z493,Z493⟩,(R u84 Z1215 84),(R Z2219 u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z699,Z4087,Z699,Z699⟩,(R Z1470 u30 30),Z2424,Z3385⟩,⟨(R u65 Z851 65),Z1592,Z2645,Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,(R u84 Z901 84),Z1642,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z3938,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1103,(R u101 Z1941 101),Z2908⟩,⟨⟨(R u44 Z550 44),Z4034,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u57 Z1251 57),(R u101 Z2311 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z745 71),(R (R Z4110 u56 56) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1533,Z2485,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z944 84),(R u101 (R u65 Z1704 65) 101),Z2783⟩,⟨⟨(R u65 Z424 65),(R Z3956 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1132 7),(R Z2058 u100 100),(R u121 Z2943 121)⟩,⟨⟨Z605,Z4052,Z605,Z605⟩,(R (R Z1313 u30 30) u58 58),Z2359,Z3299⟩,⟨⟨Z780,Z4131,Z780,Z780⟩,Z1550,Z2548,Z3591⟩⟩,⟨⟨⟨Z285,Z3898,Z285,Z285⟩,(R u84 Z1006 84),(R Z1814 u100 100),Z2803⟩,⟨⟨(R u106 Z476 106),(R Z3976 u56 56),(R u106 Z476 106),(R u106 Z476 106)⟩,(R u71 Z1172 71),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3132 121)⟩,⟨⟨Z652,Z4071,Z652,Z652⟩,Z1381,Z2388,Z3324⟩,⟨⟨Z804,(R Z4158 u56 56),Z804,Z804⟩,Z1571,Z2594,Z3665⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3918,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1051,(R u101 Z1899 101),Z2855⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,(R u84 Z1221 84),(R u60 (R u44 Z2229 44) 60),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z703,Z4091,Z703,Z703⟩,Z1478,Z2434,Z3415⟩,⟨Z864,Z1598,Z2650,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z882,Z1606,(R u84 Z2680 84)⟩,⟨⟨(R u71 Z331 71),Z3925,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1064,(R u37 Z1913 37),Z2888⟩,⟨⟨Z525,Z4021,Z525,Z525⟩,(R u84 Z1226 84),(R u60 (R u44 Z2242 44) 60),Z3199⟩,⟨⟨(R u7 Z713 7),(R Z4096 u56 56),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1495,(R Z2459 u64 64),Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z906 84),Z1656,(R u101 Z2746 101)⟩,⟨⟨(R u71 Z370 71),Z3944,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1119,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨⟨Z574,Z4039,Z574,Z574⟩,(R u121 Z1271 121),Z2325,Z3257⟩,⟨⟨Z754,Z4118,Z754,Z754⟩,Z1538,(R u57 Z2497 57),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z952 84),Z1731,Z2791⟩,⟨⟨Z443,Z3963,Z443,Z443⟩,(R u7 Z1145 7),(R u57 Z2080 57),(R u121 Z3038 121)⟩,⟨⟨Z626,Z4058,Z626,Z626⟩,(R (R Z1337 u92 92) u122 122),(R u106 Z2367 106),Z3310⟩,⟨⟨Z791,Z4145,Z791,Z791⟩,Z1555,(R Z2563 u58 58),Z3615⟩⟩,⟨⟨⟨Z293,Z3906,Z293,Z293⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1879 37),(R Z2829 u56 56)⟩,⟨⟨(R u106 Z481 106),Z4001,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1184,Z2170,(R u121 Z3143 121)⟩,⟨⟨(R Z676 u30 30),Z4077,(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1389 u92 92),Z2409,Z3333⟩,⟨⟨(R u1 Z814 1),Z4167,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1584,(R Z2618 u59 59),Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z887 u20 20),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z337 7),Z3929,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1073 u69 69),(R u101 Z1934 101),Z2897⟩,⟨⟨Z535,Z4026,Z535,Z535⟩,Z1235,(R u37 Z2281 37),(R Z3206 u122 122)⟩,⟨⟨(R u7 Z723 7),Z4102,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1499,Z2469,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,Z910,(R u37 (R u1 Z1666 1) 37),Z2762⟩,⟨⟨(R u1 Z392 1),(R Z3948 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1123,(R u101 (R u71 Z2000 71) 101),(R u121 Z2936 121)⟩,⟨⟨(R Z594 u108 108),Z4044,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u121 Z1279 121),Z2343,Z3261⟩,⟨⟨Z768,Z4122,Z768,Z768⟩,Z1542,(R u121 Z2519 121),Z3570⟩⟩,⟨⟨⟨Z178,Z3881,Z178,Z178⟩,Z961,(R u106 Z1758 106),Z2795⟩,⟨⟨Z457,Z3967,Z457,Z457⟩,(R u71 Z1158 71),(R u121 (R u106 Z2100 106) 121),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z637,Z4063,Z637,Z637⟩,Z1341,Z2371,(R Z3315 u124 124)⟩,⟨⟨Z797,(R Z4149 u56 56),Z797,Z797⟩,Z1559,Z2573,Z3632⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3910,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1889 101),Z2836⟩,⟨⟨(R u106 Z485 106),Z4007,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1210,Z2214,Z3155⟩,⟨⟨Z690,Z4082,Z690,Z690⟩,Z1393,Z2415,Z3352⟩,⟨(R u65 Z840 65),Z1589,Z2642,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,Z1635,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z361 71),Z3935,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1080,(R u101 Z1938 101),Z2903⟩,⟨⟨Z544,(R Z4030 u56 56),Z544,Z544⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3211⟩,⟨⟨(R u71 Z739 71),(R Z4107 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1530,(R Z2482 u108 108),Z3505⟩⟩,⟨⟨⟨Z87,Z3863,Z87,Z87⟩,Z935,(R u101 (R u65 Z1692 65) 101),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z415 65),Z3953,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1127,Z2052,(R u121 Z2940 121)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4049,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1296,(R Z2354 u42 42),Z3293⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,Z1546,(R u121 Z2532 121),Z3577⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3895,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z1000 84),Z1787,Z2799⟩,⟨⟨(R u106 Z470 106),Z3973,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u71 Z1167 71),(R u106 Z2150 106),(R u57 Z3111 57)⟩,⟨⟨(R Z647 u69 69),(R Z4067 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1366 u28 28) u59 59),Z2375,Z3321⟩,⟨⟨Z801,(R Z4154 u56 56),Z801,Z801⟩,Z1566,(R Z2591 u122 122),Z3658⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3914,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1032,(R u101 Z1895 101),Z2843⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,Z1217,(R Z2220 u108 108),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z700,Z4088,Z700,Z700⟩,(R Z1472 u30 30),Z2427,Z3388⟩,⟨(R u65 Z854 65),Z1594,Z2646,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z902 84),Z1646,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z366 71),Z3939,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1104,Z1957,Z2909⟩,⟨⟨(R u44 Z553 44),Z4035,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u57 Z1253 57),(R u101 Z2313 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z746 71),(R Z4112 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1534,(R Z2486 u108 108),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z945 84),Z1712,Z2784⟩,⟨⟨(R u65 Z427 65),Z3958,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1135 7),(R Z2059 u100 100),(R u121 Z2944 121)⟩,⟨⟨Z609,(R Z4053 u100 100),Z609,Z609⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u106 Z2361 106),Z3300⟩,⟨⟨Z785,Z4140,Z785,Z785⟩,Z1551,Z2551,Z3593⟩⟩,⟨⟨⟨Z287,Z3902,Z287,Z287⟩,(R u84 Z1009 84),(R u44 Z1820 44),Z2804⟩,⟨⟨Z477,Z3978,Z477,Z477⟩,(R u71 Z1174 71),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3136 121)⟩,⟨⟨Z653,Z4072,Z653,Z653⟩,Z1384,Z2394,Z3325⟩,⟨⟨Z805,Z4160,Z805,Z805⟩,Z1580,Z2601,Z3666⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3919,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1054,(R u101 Z1901 101),Z2856⟩,⟨⟨Z515,Z4017,Z515,Z515⟩,Z1222,(R u60 (R u44 Z2231 44) 60),Z3187⟩,⟨⟨Z704,Z4092,Z704,Z704⟩,Z1482,Z2435,Z3424⟩,⟨Z869,Z1600,(R u60 Z2655 60),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1614,(R u84 Z2686 84)⟩,⟨⟨(R u71 Z332 71),Z3926,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,Z1931,Z2889⟩,⟨⟨Z526,(R Z4022 u100 100),Z526,Z526⟩,(R u84 Z1227 84),(R u60 (R u44 Z2243 44) 60),Z3200⟩,⟨⟨(R u7 Z714 7),Z4099,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1496,Z2463,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3837,(R u65 Z65 65),(R u65 Z65 65)⟩,Z907,(R Z1657 u92 92),Z2748⟩,⟨⟨Z386,Z3945,Z386,Z386⟩,Z1120,(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z577,Z4040,Z577,Z577⟩,(R u121 Z1274 121),Z2329,Z3258⟩,⟨⟨Z758,Z4119,Z758,Z758⟩,Z1539,(R u57 Z2499 57),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z954,(R Z1734 u42 42),Z2792⟩,⟨⟨Z446,Z3964,Z446,Z446⟩,(R u7 Z1146 7),(R Z2086 u42 42),(R u121 Z3039 121)⟩,⟨⟨Z628,Z4059,Z628,Z628⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2368 106),(R Z3311 u124 124)⟩,⟨⟨Z794,Z4146,Z794,Z794⟩,Z1556,(R Z2565 u58 58),Z3616⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3907,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1019 84),(R u37 Z1880 37),(R Z2830 u56 56)⟩,⟨⟨(R u106 Z482 106),Z4002,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1196,(R u44 Z2177 44),(R u121 Z3144 121)⟩,⟨⟨(R Z678 u30 30),Z4078,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1390 u92 92),Z2411,Z3335⟩,⟨(R u1 Z817 1),Z1585,Z2630,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z891 84),(R (R Z1630 u30 30) u64 64),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z340 7),Z3930,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),(R u101 Z1935 101),Z2899⟩,⟨⟨Z538,Z4027,Z538,Z538⟩,(R u57 Z1239 57),(R u37 Z2284 37),(R Z3207 u122 122)⟩,⟨⟨(R u7 Z725 7),(R Z4103 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1527,Z2475,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,Z915,(R u37 (R u1 Z1672 1) 37),Z2770⟩,⟨⟨(R u1 Z395 1),Z3949,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1124,Z2011,(R u121 Z2937 121)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4045,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u121 Z1280 121),Z2345,Z3262⟩,⟨⟨Z770,Z4123,Z770,Z770⟩,Z1543,(R u121 Z2523 121),Z3572⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3882,(R u84 Z179 84),(R u84 Z179 84)⟩,Z969,(R Z1761 u100 100),Z2796⟩,⟨⟨(R Z462 u42 42),(R Z3968 u100 100),(R Z462 u42 42),(R Z462 u42 42)⟩,(R u71 Z1161 71),(R u121 Z2102 121),Z3105⟩,⟨⟨Z638,Z4064,Z638,Z638⟩,(R (R Z1363 u28 28) u59 59),(R u106 Z2372 106),Z3317⟩,⟨⟨Z798,Z4151,Z798,Z798⟩,Z1560,Z2586,Z3635⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3911,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1023,(R u101 Z1890 101),Z2837⟩,⟨⟨(R u106 Z486 106),Z4009,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1212,(R Z2217 u108 108),Z3158⟩,⟨⟨Z694,Z4083,Z694,Z694⟩,Z1447,Z2418,Z3382⟩,⟨(R u65 Z843 65),Z1590,Z2643,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3821,(R u65 Z33 65),(R u65 Z33 65)⟩,Z897,Z1636,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z362 71),Z3936,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1083,(R u101 Z1939 101),Z2906⟩,⟨⟨Z545,Z4032,Z545,Z545⟩,(R u57 Z1248 57),(R u101 Z2307 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z740 71),(R Z4108 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1531,(R Z2483 u108 108),Z3506⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,(R Z938 u20 20),(R u101 (R u65 Z1698 65) 101),Z2780⟩,⟨⟨(R u65 Z418 65),Z3954,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1128,Z2053,(R u121 Z2941 121)⟩,⟨⟨Z599,Z4050,Z599,Z599⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u106 Z2356 106),Z3294⟩,⟨⟨Z777,Z4129,Z777,Z777⟩,Z1547,Z2537,Z3579⟩⟩,⟨⟨⟨Z267,Z3896,Z267,Z267⟩,(R u84 Z1002 84),Z1791,Z2801⟩,⟨⟨Z472,Z3974,Z472,Z472⟩,(R u71 Z1169 71),(R u106 Z2152 106),(R u57 Z3112 57)⟩,⟨⟨(R Z649 u69 69),Z4068,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1378,Z2379,Z3322⟩,⟨⟨Z802,Z4156,Z802,Z802⟩,Z1568,(R Z2592 u122 122),Z3661⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3915 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1046 u5 5),(R u101 Z1896 101),Z2847⟩,⟨⟨Z499,(R Z4013 u56 56),Z499,Z499⟩,(R u84 Z1219 84),(R Z2221 u108 108),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z701,Z4089,Z701,Z701⟩,Z1475,Z2430,Z3390⟩,⟨(R u65 Z856 65),Z1595,Z2647,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z903 84),(R Z1653 u92 92),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z367 71),Z3941,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1106,Z1958,Z2910⟩,⟨⟨(R u44 Z559 44),Z4036,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u121 Z1265 121),(R u101 Z2316 101),Z3239⟩,⟨⟨(R u71 Z748 71),(R Z4113 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1535,(R Z2487 u108 108),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z947 84),Z1724,Z2786⟩,⟨⟨(R u65 Z430 65),Z3959,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1137 7),(R Z2060 u100 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,Z1319,(R u106 Z2362 106),Z3304⟩,⟨⟨Z787,Z4141,Z787,Z787⟩,Z1552,Z2554,Z3596⟩⟩,⟨⟨⟨Z289,Z3903,Z289,Z289⟩,(R u84 Z1012 84),(R u44 Z1829 44),Z2805⟩,⟨⟨Z478,Z3979,Z478,Z478⟩,(R u71 Z1175 71),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨Z656,Z4073,Z656,Z656⟩,Z1386,Z2401,Z3327⟩,⟨⟨Z806,Z4161,Z806,Z806⟩,Z1581,Z2607,Z3670⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3920,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1058,(R u101 (R Z1904 u69 69) 101),Z2858⟩,⟨⟨Z520,Z4018,Z520,Z520⟩,Z1223,(R u44 Z2232 44),Z3192⟩,⟨⟨Z705,Z4093,Z705,Z705⟩,Z1487,(R u44 Z2436 44),Z3425⟩,⟨Z871,Z1603,(R u60 Z2661 60),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z884,(R (R Z1627 u28 28) u30 30),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3927,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1070 u69 69),(R u101 Z1932 101),Z2892⟩,⟨⟨Z529,Z4023,Z529,Z529⟩,Z1228,Z2276,Z3204⟩,⟨⟨(R u7 Z716 7),Z4100,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1497,Z2464,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,Z908,(R Z1658 u92 92),Z2753⟩,⟨⟨Z387,Z3946,Z387,Z387⟩,Z1121,(R u101 (R u71 Z1997 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z583,Z4042,Z583,Z583⟩,(R u121 Z1276 121),Z2332,Z3259⟩,⟨⟨Z761,Z4120,Z761,Z761⟩,Z1540,(R u57 Z2503 57),Z3568⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,Z956,(R u106 Z1755 106),Z2793⟩,⟨⟨Z452,Z3965,Z452,Z452⟩,(R u7 Z1148 7),(R u121 (R u106 Z2093 106) 121),(R u121 Z3040 121)⟩,⟨⟨Z631,Z4060,Z631,Z631⟩,(R Z1339 u122 122),Z2369,(R Z3312 u124 124)⟩,⟨⟨Z795,Z4147,Z795,Z795⟩,Z1557,(R Z2566 u58 58),Z3619⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3908,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1885 37),Z2833⟩,⟨⟨Z483,Z4004,Z483,Z483⟩,(R (R Z1205 u20 20) u56 56),Z2183,(R u121 Z3149 121)⟩,⟨⟨Z680,(R Z4079 u100 100),Z680,Z680⟩,(R Z1391 u92 92),Z2412,Z3339⟩,⟨(R u1 Z821 1),Z1586,Z2632,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z892 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z342 7),(R Z3931 u56 56),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1076,(R u101 Z1936 101),Z2900⟩,⟨⟨Z540,Z4028,Z540,Z540⟩,(R u57 Z1242 57),(R u37 Z2285 37),(R Z3209 u122 122)⟩,⟨⟨(R u71 Z733 71),(R Z4104 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1528,Z2476,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,(R u37 (R u1 Z1677 1) 37),Z2771⟩,⟨⟨(R u1 Z396 1),Z3950,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1125,Z2024,(R u121 Z2938 121)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4046 u56 56),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1282,Z2349,Z3263⟩,⟨⟨Z772,(R Z4124 u56 56),Z772,Z772⟩,Z1544,(R u121 Z2525 121),Z3574⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3883,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z997 84),Z1765,Z2797⟩,⟨⟨Z467,Z3970,Z467,Z467⟩,(R u71 Z1163 71),(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨⟨Z641,Z4065,Z641,Z641⟩,(R (R Z1364 u28 28) u59 59),(R u106 Z2373 106),Z3318⟩,⟨⟨Z799,Z4152,Z799,Z799⟩,Z1562,(R Z2588 u122 122),Z3644⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3912,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1025,(R u101 Z1891 101),Z2839⟩,⟨⟨Z487,Z4010,Z487,Z487⟩,(R u84 Z1213 84),(R Z2218 u108 108),Z3166⟩,⟨⟨Z696,Z4084,Z696,Z696⟩,(R Z1469 u30 30),Z2420,Z3384⟩,⟨(R u65 Z849 65),Z1591,Z2644,Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3822,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z899,Z1641,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z364 71),Z3937,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1089,(R u101 Z1940 101),Z2907⟩,⟨⟨Z546,Z4033,Z546,Z546⟩,(R u57 Z1250 57),(R u101 Z2310 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z742 71),(R Z4109 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1532,(R Z2484 u108 108),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z940 u20 20),(R u101 (R u65 Z1703 65) 101),Z2781⟩,⟨⟨(R u65 Z421 65),Z3955,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1129,Z2057,(R u121 Z2942 121)⟩,⟨⟨Z602,Z4051,Z602,Z602⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2358,Z3298⟩,⟨⟨Z778,Z4130,Z778,Z778⟩,Z1549,Z2541,Z3589⟩⟩,⟨⟨⟨Z284,Z3897,Z284,Z284⟩,(R u84 Z1003 84),(R Z1813 u100 100),Z2802⟩,⟨⟨(R u106 Z473 106),Z3975,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u71 Z1171 71),(R u106 Z2161 106),(R u57 Z3118 57)⟩,⟨⟨(R Z651 u69 69),Z4069,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1379,Z2382,Z3323⟩,⟨⟨Z803,Z4157,Z803,Z803⟩,Z1569,(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3916 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1050,(R u101 Z1898 101),Z2850⟩,⟨⟨Z503,Z4015,Z503,Z503⟩,(R u84 Z1220 84),Z2222,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z702,Z4090,Z702,Z702⟩,Z1477,Z2432,Z3412⟩,⟨Z859,Z1597,(R u60 Z2649 60),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z904 84),(R Z1654 u92 92),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),Z3942,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1109,(R u37 (R u7 Z1971 7) 37),Z2911⟩,⟨⟨(R Z567 u28 28),Z4037,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3241⟩,⟨⟨(R u71 Z749 71),Z4116,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1536,Z2488,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z948 84),Z1725,Z2788⟩,⟨⟨Z436,Z3961,Z436,Z436⟩,(R u7 Z1139 7),Z2064,(R u121 Z3036 121)⟩,⟨⟨(R Z621 u5 5),Z4055,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1331,Z2365,Z3305⟩,⟨⟨Z788,Z4142,Z788,Z788⟩,Z1553,Z2560,Z3613⟩⟩,⟨⟨⟨Z290,Z3904,Z290,Z290⟩,(R u84 Z1015 84),Z1841,Z2806⟩,⟨⟨(R u106 Z479 106),Z3999,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1177,(R (R u106 Z2168 106) u122 122),(R u121 Z3138 121)⟩,⟨⟨Z659,Z4074,Z659,Z659⟩,Z1387,Z2404,Z3328⟩,⟨⟨Z808,(R Z4163 u56 56),Z808,Z808⟩,Z1582,(R Z2615 u59 59),Z3675⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3923,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1060,(R u37 Z1910 37),Z2886⟩,⟨⟨Z522,Z4019,Z522,Z522⟩,Z1224,(R u60 (R u44 Z2233 44) 60),Z3193⟩,⟨⟨(R u7 Z707 7),Z4094,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1490,(R u44 Z2442 44),Z3427⟩,⟨Z873,Z1604,Z2674,Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
