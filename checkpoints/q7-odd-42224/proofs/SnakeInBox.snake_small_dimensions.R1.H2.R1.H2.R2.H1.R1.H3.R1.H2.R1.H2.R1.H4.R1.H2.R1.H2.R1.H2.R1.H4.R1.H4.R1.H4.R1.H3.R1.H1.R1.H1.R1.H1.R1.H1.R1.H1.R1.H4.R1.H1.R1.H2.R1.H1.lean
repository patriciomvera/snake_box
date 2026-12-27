import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2482383 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 17047126142) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 127005875298467) (lf 1827023) (lf 7449960551)) (node (node (lf 1433745) (lf 126457259802696) (lf 1433745) (lf 1433745)) (lf 35737416622125) (lf 1794139) (lf 17114816699)) (node (lf 7895918115861830975622) (lf 140200686117051) (lf 140202833862875) (lf 3211543)) (node (lf 35736342732825) (lf 12027736546106405347394) (lf 495453140528185382) (lf 94568200896536))) (node (node (node (lf 4630814725) (lf 12482797626) (lf 4630814725) (lf 4630814725)) (lf 127555161342088) (lf 1728595) (lf 7449747505)) (node (node (lf 10805715085) (lf 117661971955796) (lf 10805715085) (lf 10805715085)) (lf 3959840803) (lf 68725987057755) (lf 140754468831452)) (node (lf 32437539397651) (lf 1581121) (lf 53332488618016) (lf 3195205)) (node (lf 106113677893785) (lf 119311039013063) (lf 860261) (lf 139648178307096))) (node (node (node (lf 40133852274697) (lf 13893107776) (lf 40133852274697) (lf 40133852274697)) (lf 26941055082509) (lf 6174711876) (lf 2023635)) (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (lf 135802505322663) (lf 105181121531399715726917660) (lf 9445881521099733975230)) (node (lf 414348759850500108) (lf 565315) (lf 6913024035) (lf 3277149)) (node (lf 12013838499) (lf 1925325) (lf 16040943843) (lf 138548935098396))) (node (node (node (lf 86321394720901) (lf 15033172035) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 9076770979996205891734) (lf 2056315)) (node (lf 14295670917) (lf 1126004372998013082) (lf 8265136760400524181660) (lf 3285391)) (node (lf 3468267126628559306774) (lf 97926681079912863791333380) (lf 130307766132963) (lf 1491079)) (node (lf 12148121765) (lf 6241755149) (lf 7315497005) (lf 138550008840236)))) (node (node (node (node (lf 1597573) (lf 1597622) (lf 1597573) (lf 1597573)) (lf 11208532105) (lf 5436448841) (lf 8523735087)) (node (node (lf 1433759) (lf 14228774996) (lf 1433759) (lf 1433759)) (lf 4362477613) (lf 14967087323) (lf 68727732019293)) (node (lf 1677901832) (lf 140200686117039) (lf 140202699612375) (lf 3178785)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 9076870068535266394278) (lf 105563317338136))) (node (node (node (lf 13221568645) (lf 13893058618) (lf 13221568645) (lf 13221568645)) (lf 32438613270563) (lf 6107619411) (lf 60480387940400)) (node (node (lf 14026940553) (lf 138552693194836) (lf 14026940553) (lf 14026940553)) (lf 12148170915) (lf 68725718605853) (lf 69827176546398)) (node (lf 120407194837147) (lf 35738289045536) (lf 141302345474257) (lf 3342663)) (node (lf 123708011454621) (lf 7969930299079227113608) (lf 128108608659657) (lf 102265050841116))) (node (node (node (lf 110511187370117) (lf 125357211287616) (lf 110511187370117) (lf 110511187370117)) (lf 97318390292645) (lf 14564368581) (lf 2056371)) (node (node (lf 12147990675) (lf 139654889193596) (lf 12147990675) (lf 12147990675)) (lf 1107986125593821334) (lf 139103053766869) (lf 141304359002337)) (node (lf 10537361549) (lf 1614019) (lf 15772475619) (lf 3318163)) (node (lf 15235113123) (lf 1925315) (lf 9224444023324234498218) (lf 102266124582956))) (node (node (node (lf 95118293049477) (lf 15435874371) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 119311441764553) (lf 8389615675)) (node (lf 1237015) (lf 35738356244527) (lf 53332690034775) (lf 3178761)) (node (lf 14966595743) (lf 125908377215173) (lf 130307766132933) (lf 1597575)) (node (lf 15369412773) (lf 14832771277) (lf 68726792233005) (lf 12886376512)))) (node (node (node (node (lf 1597587) (lf 14228570196) (lf 1597587) (lf 1597587)) (lf 15637733513) (lf 5436416017) (lf 140203773485287)) (node (node (lf 1187857) (lf 15301640271) (lf 1187857) (lf 1187857)) (lf 11879702701) (lf 14967070931) (lf 68727664902236)) (node (lf 10268893321) (lf 140200551866551) (lf 9371950412022486253726) (lf 3227943)) (node (lf 53330676293649) (lf 40136939708425) (lf 9076870067985174806694) (lf 10201194520))) (node (node (node (lf 1613957) (lf 125356808634426) (lf 1613957) (lf 1613957)) (lf 102815948431523) (lf 14698602707) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 68725987057741) (lf 141304358985967)) (node (lf 102815008776339) (lf 141300197630113) (lf 9445746397716005126304) (lf 3260747)) (node (lf 123708011454609) (lf 8560262142083443753096) (lf 128108541542600) (lf 109961632350236))) (node (node (node (lf 13490069641) (lf 13422362691) (lf 13490069641) (lf 13490069641)) (lf 1062946280693907620) (lf 52232641372183) (lf 1126035161941164210)) (node (lf 12147990681) (lf 34638576115755) (lf 139103322218709) (lf 141304291885280)) (node (lf 1302559) (lf 1613893) (lf 1876069) (lf 3309935)) (node (lf 55528357404677) (lf 5436448837) (lf 7315742765) (lf 109962706092076))) (node (node (node (lf 918828892453707908) (lf 17046683715) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745452199) (lf 119311441666201) (lf 8255266875)) (node (lf 100615582834835) (lf 69823350956063) (lf 53332690001951) (lf 3195149)) (node (lf 12819095703) (lf 125907840311429) (lf 8707908163813707907236) (lf 14228185172)) (node (lf 125906229436549) (lf 15906611405) (lf 139104127639725) (lf 1474639)))) (node (node (node (node (lf 872488965) (lf 15436529766) (lf 872488965) (lf 872488965)) (lf 96768164659336) (lf 123709085556881) (lf 1144045712696787118)) (node (node (lf 3288604689) (lf 16912449615) (lf 3288604689) (lf 3288604689)) (lf 11879686289) (lf 16846119067) (lf 1153060609606910172)) (node (lf 972865490711134344) (lf 140200551833759) (lf 53332555735073) (lf 3211583)) (node (lf 106113677910169) (lf 468414498119122952) (lf 57731273498697) (lf 123155503644696))) (node (node (node (lf 1368199) (lf 12885450816) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 1744981) (lf 679987)) (node (node (lf 1269907) (lf 126458870415456) (lf 1269907) (lf 1269907)) (lf 12148162724) (lf 51132995575837) (lf 140204578693311)) (node (lf 1286173) (lf 1153027620231053472) (lf 6913040483) (lf 3211601)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 16040960235) (lf 117658213859356))) (node (node (node (lf 24740957888517) (lf 14227767363) (lf 24740957888517) (lf 24740957888517)) (lf 1062946280693858444) (lf 51682885550102) (lf 16577781975)) (node (lf 14295670937) (lf 549473243359428634) (lf 139103322218653) (lf 3187075)) (node (lf 2080595991) (lf 55530236715013) (lf 486445941139456068) (lf 10201653272)) (node (lf 15369281699) (lf 6241755205) (lf 7315693645) (lf 117659287601196))) (node (node (node (lf 647215) (lf 116561655005256) (lf 647215) (lf 647215)) (lf 16040452263) (lf 123709622395033) (lf 16980599003)) (node (lf 100615985488019) (lf 11732696719070832476190) (lf 105784551419033653416149022) (lf 3244303)) (node (lf 35736342749213) (lf 8412670172895966150788) (lf 1892455) (lf 15436144742)) (node (lf 15503515811) (lf 778319) (lf 139104127393965) (lf 15033860192))))) (node (node (node (node (node (lf 1106053) (lf 12483739706) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 1958095) (lf 8523735147)) (node (node (lf 1695889) (lf 138551887888456) (lf 1695889) (lf 1695889)) (lf 3288719405) (lf 6376104027) (lf 16846250171)) (node (lf 1253401) (lf 106115691372719) (lf 140202833862871) (lf 3227927)) (node (lf 53328528777241) (lf 12027736550504854511682) (lf 131407277777123) (lf 12080840728))) (node (node (node (lf 306264566675865605) (lf 13087752250) (lf 306264566675865605) (lf 306264566675865605)) (lf 127555161325704) (lf 5839167571) (lf 7315529777)) (node (node (lf 11879456909) (lf 123159530176596) (lf 11879456909) (lf 11879456909)) (lf 3959840787) (lf 53332555816989) (lf 2089087)) (node (lf 50031738724379) (lf 35738356162593) (lf 123710025212113) (lf 3227973)) (node (lf 123705863938201) (lf 128107132035269) (lf 7047258185) (lf 94568469331996))) (node (node (node (lf 1188989885118226436) (lf 116561118134336) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 486415151055323172) (lf 14832804051) (lf 2023603)) (node (node (lf 10537345171) (lf 139653278580836) (lf 10537345171) (lf 10537345171)) (lf 855784546461073558) (lf 105181121517887267174711324) (lf 9445881521099197104318)) (node (lf 50579481247756) (lf 581699) (lf 15504023779) (lf 3211615)) (node (lf 15235063971) (lf 1794255) (lf 16846282987) (lf 139648446742556))) (node (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (lf 4228243499) (lf 9076798002144061472918) (lf 8523849851)) (node (lf 810733705035399300) (lf 1126002723126591642) (lf 9298167940976811278492) (lf 3293443)) (node (lf 10805829787) (lf 117111747322053) (lf 128108474425541) (lf 12483354682)) (node (lf 11611185285) (lf 7315496973) (lf 68726792429645) (lf 139649520484396)))) (node (node (node (node (lf 1204359) (lf 13423263816) (lf 1204359) (lf 1204359)) (lf 15637733541) (lf 6510223437) (lf 69826438324327)) (node (node (lf 1695903) (lf 14362001487) (lf 1695903) (lf 1695903)) (lf 3288702993) (lf 14832853203) (lf 68727664902236)) (node (lf 17593863946248) (lf 140200686117023) (lf 140202699579551) (lf 3277089)) (node (lf 35736342700049) (lf 8486466157489704943750) (lf 8781695141208057757862) (lf 10201096216))) (node (node (node (lf 1155205) (lf 116560715481146) (lf 1155205) (lf 1155205)) (lf 58826892337187) (lf 14430150867) (lf 60480119504944)) (node (node (lf 11879587985) (lf 139652204838996) (lf 11879587985) (lf 11879587985)) (lf 12148170899) (lf 53332555767885) (lf 69827176546366)) (node (lf 102814874558611) (lf 35738289045536) (lf 9445746397716005191888) (lf 3162443)) (node (lf 106113677861009) (lf 8560226109437932765320) (lf 15638257893) (lf 105563585773596))) (node (node (node (lf 13490004101) (lf 126456722931776) (lf 13490004101) (lf 13490004101)) (lf 130304007577771) (lf 14832804037) (lf 1859795)) (node (lf 14295474323) (lf 1107989974220062870) (lf 121510733455517) (lf 141304359002305)) (node (lf 14832345243) (lf 1630403) (lf 15504007331) (lf 3342687)) (node (lf 8338730055520019054755) (lf 1925339) (lf 1941613) (lf 105564659515436))) (node (node (node (lf 112711552966797) (lf 15436636262) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 119311441764505) (lf 8523833451)) (node (lf 47830433718291) (lf 35738356244511) (lf 69825498701915) (lf 3211529)) (node (lf 10671579287) (lf 117111478853765) (lf 130307766132901) (lf 13422878792)) (node (lf 15369281669) (lf 15906513101) (lf 110016824868412175078228012) (lf 1474627)))) (node (node (node (node (lf 1597603) (lf 14362787926) (lf 1597603) (lf 1597603)) (lf 11879620745) (lf 6510223377) (lf 140203773452463)) (node (node (lf 1140957193) (lf 15302516836) (lf 1140957193) (lf 1140957193)) (lf 106114751783085) (lf 16846151899) (lf 8389492828)) (node (lf 14563877015) (lf 140200551866543) (lf 1843297) (lf 3309863)) (node (lf 87046200935750735069642768) (lf 57729796874309) (lf 1908841) (lf 13892780056))) (node (node (node (lf 13221798021) (lf 126456320278586) (lf 13221798021) (lf 13221798021)) (lf 129205167038635) (lf 14430134419) (lf 1007667)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 53332555702301) (lf 141304358887647)) (node (lf 120409073901723) (lf 106115624206496) (lf 9445746397715736690848) (lf 3293515)) (node (lf 8264866511433774596240) (lf 647245) (lf 1925227) (lf 10469629980))) (node (node (node (lf 13490135177) (lf 13423370312) (lf 13490135177) (lf 13490135177)) (lf 8707655931444491223180) (lf 51682885648454) (lf 17114783975)) (node (lf 14295474329) (lf 279255615845777434) (lf 123709890928797) (lf 141304291885248)) (node (lf 2214846491) (lf 46734412161093) (lf 59930162520133) (lf 3252619)) (node (lf 1315075282931302404) (lf 6241787981) (lf 68726792478821) (lf 11543371820))) (node (node (node (lf 385041) (lf 17047249022) (lf 385041) (lf 385041)) (lf 12819226795) (lf 123709622493385) (lf 8255135803)) (node (lf 118207768879251) (lf 69823216705583) (lf 69825498701855) (lf 3326221)) (node (lf 14966579351) (lf 125908377182341) (lf 1044961022799544484) (lf 14362402902)) (node (lf 1368103) (lf 14832738445) (lf 139104127590605) (lf 1695924)))) (node (node (node (node (lf 4630585349) (lf 16912924796) (lf 4630585349) (lf 4630585349)) (lf 127555161342116) (lf 123709085524113) (lf 1144045712428351662)) (node (node (lf 5436088337) (lf 16913129596) (lf 5436088337) (lf 5436088337)) (lf 106114751766673) (lf 9224371956933029675162) (lf 140754468946156)) (node (lf 1269787) (lf 9371810785588751483038) (lf 53332622934096) (lf 3277119)) (node (lf 123705863954585) (lf 114912455614661) (lf 860263) (lf 125354526933016))) (node (node (node (lf 1630343) (lf 13087801408) (lf 1630343) (lf 1630343)) (lf 1053944579064422562) (lf 50583239802948) (lf 67076786634802)) (node (node (lf 1466515) (lf 138553498501216) (lf 1466515) (lf 1466515)) (lf 105015642841255) (lf 68725718556701) (lf 140203773386943)) (node (lf 17594132414476) (lf 1153027620231053472) (lf 7181475939) (lf 3244369)) (node (lf 3615787041520735256611) (lf 1695949) (lf 15906726115) (lf 123155772080156))) (node (node (node (lf 42334217805837) (lf 14228676692) (lf 42334217805837) (lf 42334217805837)) (lf 1433647) (lf 9076798002144061571270) (lf 16577781943)) (node (lf 12147990661) (lf 855786745484361882) (lf 139103053717709) (lf 3195139)) (node (lf 4228112407) (lf 55531042086981) (lf 486445941139456036) (lf 10470088732)) (node (lf 99517413499043) (lf 7315497029) (lf 7315693613) (lf 123156845821996))) (node (node (node (lf 1216014783430770704) (lf 117661166649416) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16040583343) (lf 1008925627905638600) (lf 16980598971)) (node (lf 118209782145171) (lf 106115691405495) (lf 105785658228184424664121374) (lf 3260687)) (node (lf 53328528793629) (lf 1630279) (lf 495453140528414790) (lf 16912539772)) (node (lf 12282355879) (lf 909391) (lf 1067481769849749676) (lf 15302295652))))) (node (node (node (node (node (lf 1204357) (lf 12886392896) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 1712209) (lf 8523735143)) (node (node (lf 1302663) (lf 139651399532616) (lf 1302663) (lf 1302663)) (lf 4362477615) (lf 6376087579) (lf 16846119099)) (node (lf 17593863946248) (lf 106115691372703) (lf 123710025162911) (lf 3277079)) (node (lf 35736342732817) (lf 127008023060679) (lf 131407143526567) (lf 12215058456))) (node (node (node (lf 1122437) (lf 109963645616186) (lf 1122437) (lf 1122437)) (lf 1400875) (lf 6107603027) (lf 60480388137040)) (node (node (lf 10805715081) (lf 125358553464916) (lf 10805715081) (lf 10805715081)) (lf 12282405043) (lf 68725718605909) (lf 69827243532351)) (node (lf 10404368998033204142098) (lf 4362584112) (lf 141302345490649) (lf 3211591)) (node (lf 106113677893777) (lf 128107668971721) (lf 7047258185) (lf 12080873500))) (node (node (node (lf 9731907717) (lf 117660629778496) (lf 9731907717) (lf 9731907717)) (lf 486415151055323148) (lf 14295916741) (lf 2056419)) (node (node (lf 12147957907) (lf 138553901154406) (lf 12147957907) (lf 12147957907)) (lf 1107989974220161190) (lf 123709890978005) (lf 9445881518900173848766)) (node (lf 50579682598924) (lf 680003) (lf 15772459235) (lf 3244383)) (node (lf 11476983971) (lf 1925327) (lf 16040943787) (lf 12081004588))) (node (node (node (lf 95118293082253) (lf 15301640259) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 9076798001593970114710) (lf 8389615723)) (node (lf 954848893111255172) (lf 9224227823600260169882) (lf 9298154428528259072156) (lf 3326211)) (node (lf 10805829783) (lf 125907840344261) (lf 130307497681093) (lf 12886007872)) (node (lf 15369347237) (lf 3984911095072614285324) (lf 68726792429613) (lf 1491124)))) (node (node (node (node (lf 1335431) (lf 1491023) (lf 1335431) (lf 1335431)) (lf 11879637129) (lf 6510223433) (lf 69826438291503)) (node (node (lf 1695919) (lf 14362992726) (lf 1695919) (lf 1695919)) (lf 4362477585) (lf 16846135515) (lf 8389607532)) (node (lf 2147688456) (lf 105015911309487) (lf 8265145767599913156766) (lf 3227941)) (node (lf 53328528744465) (lf 1646665) (lf 9076843046387410583718) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 117660227125306) (lf 11074117765) (lf 11074117765)) (lf 58827831877675) (lf 14698586323) (lf 59380607877168)) (node (node (lf 14027071633) (lf 123159664394326) (lf 14027071633) (lf 14027071633)) (lf 12550856883) (lf 68725987057749) (lf 69827176415294)) (node (lf 120407060603027) (lf 4362469408) (lf 8302034753247350751392) (lf 3195211)) (node (lf 123705863905425) (lf 8560262138234951729288) (lf 15638257865) (lf 10469531676))) (node (node (node (lf 10268844169) (lf 138551351017536) (lf 10268844169) (lf 10268844169)) (lf 130303739076749) (lf 990910679573217476) (lf 1859763)) (node (lf 14295670931) (lf 9076653868811560468630) (lf 139103053766813) (lf 141304358772929)) (node (lf 10805813389) (lf 1728707) (lf 15772442787) (lf 3178861)) (node (lf 1351717) (lf 1053962173398220994) (lf 7315742821) (lf 11543273516))) (node (node (node (lf 918820095555379332) (lf 16912449603) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819243183) (lf 123709622509769) (lf 8523833435)) (node (lf 47830836387863) (lf 69823350956091) (lf 53332690034719) (lf 3227913)) (node (lf 12819095707) (lf 125907571875973) (lf 1062977070778040516) (lf 1105999)) (node (lf 99517413499013) (lf 14832738501) (lf 139104127639781) (lf 1597620)))) (node (node (node (node (lf 873787397950718084) (lf 15033876576) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637815461) (lf 101553310987325458780586000) (lf 1144045712696983758)) (node (node (lf 3288473609) (lf 15435874383) (lf 3288473609) (lf 3288473609)) (lf 12953460911) (lf 14967070875) (lf 139105067180253)) (node (lf 88520954929289) (lf 140200551866527) (lf 53332690051105) (lf 3326247)) (node (lf 88521357631641) (lf 44535120437257) (lf 7047274597) (lf 116558433779736))) (node (node (node (lf 1122439) (lf 138550948364346) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 14698569875) (lf 811091)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 68725987057693) (lf 141304358887615)) (node (lf 120409073868947) (lf 140750441922736) (lf 9445746396616225063072) (lf 3342667)) (node (lf 8265006124671624773776) (lf 745551) (lf 7315742763) (lf 13892812828))) (node (node (node (lf 7379382255801213173892) (lf 1597519) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693907596) (lf 51682885648406) (lf 17114783959)) (node (lf 12147957893) (lf 549473243359494186) (lf 139103322218701) (lf 141304291655872)) (node (lf 4228128799) (lf 55530505183301) (lf 59930162520101) (lf 3187075)) (node (lf 11611185315) (lf 7315529805) (lf 68726792478765) (lf 13892943916))) (node (node (node (lf 647185) (lf 13422420040) (lf 647185) (lf 647185)) (lf 16040452267) (lf 123709622493337) (lf 17114833147)) (node (lf 100615985504407) (lf 69823216705567) (lf 69825364451415) (lf 3162383)) (node (lf 14966841503) (lf 7822338331541218279556) (lf 1062975421309026468) (lf 15033491552)) (node (lf 161631296610338) (lf 663631) (lf 139104127590573) (lf 14228553812)))) (node (node (node (node (lf 2483134469) (lf 17047142526) (lf 2483134469) (lf 2483134469)) (lf 1044931881714614408) (lf 1008921229322191048) (lf 7449976913)) (node (node (lf 5436219409) (lf 17046683727) (lf 5436219409) (lf 5436219409)) (lf 12953460881) (lf 1810525) (lf 140754468946140)) (node (lf 17044376608787) (lf 9371810785588483047582) (lf 53332622934048) (lf 3350935)) (node (lf 123708011454623) (lf 119310502125765) (lf 7047274569) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 6174711890) (lf 2056439)) (node (node (lf 1728659) (lf 139653010145376) (lf 1728659) (lf 1728659)) (lf 100617327796375) (lf 68725718491165) (lf 9445881521099734106334)) (node (lf 414348759850500108) (lf 140750441808032) (lf 6778806307) (lf 3293521)) (node (lf 11208532131) (lf 1679555) (lf 16846266603) (lf 125354795368476))) (node (node (node (lf 9887797112474236461060) (lf 14362001475) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288719399) (lf 8191327264458147414166) (lf 16577650871)) (node (lf 14295474309) (lf 1126004372998078634) (lf 139103053717661) (lf 3227907)) (node (lf 6375596055) (lf 55531042021381) (lf 468429893160960036) (lf 11543830572)) (node (lf 125905692565667) (lf 5167947789) (lf 8389501005) (lf 125355869110316))) (node (node (node (lf 1187975) (lf 123158724870216) (lf 1187975) (lf 1187975)) (lf 8781505959783715651750) (lf 1008925627905540248) (lf 17114816747)) (node (lf 118209782210711) (lf 106115691405487) (lf 105785658223678075989245982) (lf 3293455)) (node (lf 35736342749209) (lf 56630687899719) (lf 495453140528414758) (lf 17046757502)) (node (lf 15503581351) (lf 1712335) (lf 1135037413930401964) (lf 15436513382))))) (node (node (node (node (node (lf 1335429) (lf 1491011) (lf 1335429) (lf 1335429)) (lf 11879637157) (lf 53331750395977) (lf 7449927727)) (node (node (lf 1433735) (lf 14227767375) (lf 1433735) (lf 1433735)) (lf 35737416605713) (lf 4501428942933745877018) (lf 2072701)) (node (lf 2147688470) (lf 140200686117047) (lf 140202833862815) (lf 3326235)) (node (lf 53328528777233) (lf 7896134315035445444742) (lf 9076870068535266394310) (lf 102264782405656))) (node (node (node (lf 11074084997) (lf 12482895930) (lf 11074084997) (lf 11074084997)) (lf 58827026571307) (lf 5704933395) (lf 60480388137008)) (node (node (lf 11879456905) (lf 126458065109076) (lf 11879456905) (lf 11879456905)) (lf 12550840499) (lf 51133398294557) (lf 69826438225983)) (node (lf 102815008792731) (lf 4362584096) (lf 123710025113761) (lf 3227975)) (node (lf 123705863938193) (lf 8560262142083443769540) (lf 860233) (lf 12215091228))) (node (node (node (lf 10268778629) (lf 123158187999296) (lf 10268778629) (lf 10268778629)) (lf 486413501586505740) (lf 14832836821) (lf 2056403)) (node (node (lf 14295441555) (lf 139653412798566) (lf 14295441555) (lf 14295441555)) (lf 1107989974220161174) (lf 139103322218715) (lf 9408965512754617893054)) (node (lf 10805813403) (lf 811075) (lf 15369789603) (lf 3277151)) (node (lf 15235080355) (lf 1794243) (lf 15772442795) (lf 12215222316))) (node (node (node (lf 112711552868493) (lf 15302418532) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 123709622509781) (lf 8389615707)) (node (lf 954862087519223940) (lf 1564735) (lf 1826911) (lf 3350935)) (node (lf 12819112095) (lf 112713432342661) (lf 125909316706469) (lf 1105987)) (node (lf 12148056197) (lf 14027432133) (lf 59930162339885) (lf 12483723322)))) (node (node (node (node (lf 1335443) (lf 1695926) (lf 1335443) (lf 1335443)) (lf 15637815463) (lf 53331750363153) (lf 110621361574202983892762670)) (node (node (lf 927837191354318982) (lf 15034081376) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215908654132681342992) (lf 14832853147) (lf 8389607516)) (node (lf 10805780631) (lf 105015911309471) (lf 9371954918371161129118) (lf 3309861)) (node (lf 53330676293657) (lf 44535120453701) (lf 9076870068535266164902) (lf 109961363914776))) (node (node (node (lf 1351813) (lf 123157785346106) (lf 1351813) (lf 1351813)) (lf 102816082665643) (lf 14295916691) (lf 1007715)) (node (node (lf 14027202705) (lf 125358687682646) (lf 14027202705) (lf 14027202705)) (lf 12282388643) (lf 53332555767837) (lf 69826371108926)) (node (lf 120409073885339) (lf 141300197744817) (lf 9445746397716005191840) (lf 3244363)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 15638241481) (lf 13087506460))) (node (node (node (lf 110511187435657) (lf 139650862661696) (lf 110511187435657) (lf 110511187435657)) (lf 792728653582860428) (lf 1761367) (lf 1728691)) (node (lf 10537345157) (lf 1531963) (lf 123709890928845) (lf 141304224555201)) (node (lf 990879889489084556) (lf 1859779) (lf 8634112179769926238370) (lf 3285391)) (node (lf 55528357404707) (lf 1679437) (lf 8389501035) (lf 13087637548))) (node (node (node (lf 918828891648401540) (lf 16913031292) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 123709622509721) (lf 8523833403)) (node (lf 1252047977422446610) (lf 69823350956079) (lf 69825498701911) (lf 3178765)) (node (lf 14966579355) (lf 125908377247941) (lf 1062977070778040484) (lf 1695879)) (node (lf 125906229502117) (lf 15906480325) (lf 130307900350637) (lf 13423247432)))) (node (node (node (node (lf 1089541) (lf 15302312036) (lf 1089541) (lf 1089541)) (lf 15637717129) (lf 123709085556937) (lf 1076488969238724782)) (node (node (lf 5435957257) (lf 15436734566) (lf 5435957257) (lf 5435957257)) (lf 12953460909) (lf 14698569883) (lf 141304224653533)) (node (lf 119307817394327) (lf 140200551833775) (lf 53332689952801) (lf 3178801)) (node (lf 106113677910173) (lf 468418346611163204) (lf 7047274597) (lf 117657945423896))) (node (node (node (lf 1237127) (lf 139650460008506) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 8043744303020015894674) (lf 811059)) (node (node (lf 1237139) (lf 125359358771296) (lf 1237139) (lf 1237139)) (lf 12148170917) (lf 68725718556749) (lf 141304358756543)) (node (lf 981871590655615122) (lf 140750441922720) (lf 1859683) (lf 3178833)) (node (lf 1335331) (lf 876623) (lf 4501501009324950700074) (lf 116558702215196))) (node (node (node (lf 1155085) (lf 1695939) (lf 1155085) (lf 1155085)) (lf 1062944631225090188) (lf 47834259308566) (lf 17114783927)) (node (lf 14295441541) (lf 549473243359494170) (lf 123709890863261) (lf 141304157438144)) (node (lf 6375612447) (lf 55531042054213) (lf 59930162274341) (lf 3219847)) (node (lf 12148056227) (lf 5436448781) (lf 8389501029) (lf 116559775957036))) (node (node (node (lf 647199) (lf 13893173320) (lf 647199) (lf 647199)) (lf 12819226791) (lf 119311307448473) (lf 16980599019)) (node (lf 118209782161559) (lf 11732417495893935505438) (lf 69825364418591) (lf 3211535)) (node (lf 1318945) (lf 8412634141899923931268) (lf 1062977070777794724) (lf 15301927012)) (node (lf 12282290339) (lf 647239) (lf 130307497500845) (lf 14362771542)))) (node (node (node (node (lf 4630618117) (lf 105565599039546) (lf 4630618117) (lf 4630618117)) (lf 127554490237064) (lf 1008921229322190992) (lf 7449976881)) (node (node (lf 9731940489) (lf 17047347326) (lf 9731940489) (lf 9731940489)) (lf 864788446912544912) (lf 53332555817045) (lf 139105000063196)) (node (lf 32437673631771) (lf 9371806279240076607646) (lf 53332622835744) (lf 3178821)) (node (lf 88521223381137) (lf 110514274869385) (lf 7047274569) (lf 138548666662936))) (node (node (node (lf 40133852209157) (lf 12885549120) (lf 40133852209157) (lf 40133852209157)) (lf 26941055131685) (lf 5704925252) (lf 2023651)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 105015642742935) (lf 105180088500219139439820828) (lf 9445881521099734106302)) (node (lf 50579682598938) (lf 1597507) (lf 7181492323) (lf 3178845)) (node (lf 11476967587) (lf 1794253) (lf 15906726059) (lf 126454307012636))) (node (node (node (lf 9887797121270329483268) (lf 14362894422) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 9076798002144061571222) (lf 1144050110474928310)) (node (lf 14295670941) (lf 1126004372998078618) (lf 139103053652125) (lf 3252619)) (node (lf 6375858207) (lf 97926090784102505085681668) (lf 486445941139210276) (lf 1474695)) (node (lf 125906229436579) (lf 7315628109) (lf 8389500973) (lf 126455380754476))) (node (node (node (lf 1302673) (lf 125357748158536) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 1008925627771322520) (lf 17114816731)) (node (lf 6715326495144419672198) (lf 106115691405471) (lf 123710025195735) (lf 3326223)) (node (lf 53330676293663) (lf 12027664488512367419458) (lf 468430992672604198) (lf 85772107743256)) (node (lf 15503646887) (lf 1695943) (lf 1957999) (lf 16912908412))))))
set_option maxRecDepth 524288 in
private def p2482383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3a39ac735077129962e5869e94c719042264a618992126a4a7c2c9058e09dc4a74a5f8bae1a4a52ec63d0589296e32182b894b3014c1d64a578a7e15044714a55895a10f2529c631087929461ab8a2e949f0d442e58574949b0df42bf4a4b83ee248238bc29b0526023a147c28f0e2e01ea524c1830a41245633a88010cea21cc18f88ab0efa245251bca150fc51bde37b807a943b0a244cb4a1b86fa264e29c857a863f19d4439889f1326286c51b8885143a0c7c4614a1d8be607a450e431f863e07345198a1a948b1f0c3f18a29830228524e8c26904710c7e2d0831e932f062419648cb801e08ea18fc6751436192418f85db11b90c7e33a831f109e28dc4428a1b0c92273446385ad1196237646f87e29197191431e82890c4e17fc4e8881c863f19d451b88851436192452082b9118607340f087e3063e164c2d68a29118d0c7e33a867b1436192415c88dd1482230c439877d132e1f0c0e681e10fc6291418f889f0cee191431e88cb052a18642d085db0b12273446348cb8cea19ec50d86490572237452088c310e61df44cb87c3039a07843f188cb0f42291418f8221067a00f40bb810c863f081c18f4a458d9e22f42d085db095e291421e431f867a0cd40b38277063d237650d86490cea21cc3be82b911ba02dc0f087e31482230c0e6863d059207fc4638a478b2e28a2522c6350ab5290e211843c946f19d451b88c3143629063248a3f83d20ae251ec0e914770b9c1634a378b4628da51cc40d0a4128de1ab8a1b0c9224f40e682b88e5f1cbc1dc4a3583020c9a519c649057128c6211843a945f14e42ac4a2d81ee1182515c18f020d28a629c85db0ab524f649e855c944f0d5c4a14a25895e288e1ab844094430d442204a1f81d20b1a50ec6450b5e15ba50dc6751001286607d82c8942f03dc1634a1585120cb2509c115043128460fb82c4941f0dbc2ba47318e821b861dc86e10e61283613881c504752396322854511ca1a62505c36d0ae528263488a078c5e156a501c9dd03d6280a502c2a50591280e10f856f0ae60fbc0148374940303dc16449ff8a8619641c285a90b1927f62ef88e093f716ac10d49f9888a0dd24fbc55b13eb18bc34649f3855a0bec16f49f18172123c09b49ef83560a7419d49ed80f60be44f5c6fb0e9e1c6a4f4c5d70d19279e0f5821e93cb05a44f1c0ab011d27861b7844c93bf150c1b485a90ae527760f583730ae5276e07a808e93b305dc19349d7885a11324eac5450ad9274e024836b075927460ff85888e5702ac137808e8db31b6439583b8939f181427786ae939b14e42ad49cb882618b24e4c38b0b5a0e1a4e3c6630d1927162118454938714e42be49c18cde0b524dfc27904de08824dec60b0d5126ee4d5808f1373049c18782de935708bc4d549b786d215b24dac6050c4926ce322869e9363197416349af8d9624724d6c38508c91cb639683b893570c3416e49a98cae0b1a4d3c313062a023a4d2c6c91347140c32a86c0934308c4171495785fa255a4cfc4ef0d59261e0b182df05c6059c4c3499d8522023a4cdc311058d26660fd830d058524363ac878d121a237415c49978572032446e499585ce0ca24c9c6770cf20f324c8c3090616023a4c7c221037a088a4c6c4ad0a41262e17d82c6931307ec047498784e6023a4c2c1d9043d260e2fa856e83b7076c15c49818a8615ca4bfc65706320b1a4bec3ef07da1a624bdc1ff043d25e633a869892ef1a0417249758cc625ce2f2868c92e312ec4b7c6690d1d25b6318868e92d70b1c4b4c63d05bd259e1b4857292cb07dc15782c892c70c1c32b86be92c30c14199495f8a72165c2ae495d802a256e1a4834b0759256615282b892af0bfc047494d83f6253418189558c860b2a4a9c1f7055e0b0a4a8c26d129f059c047494d86060b0a4a5c29503f608824a4c295011d251e0eb82b8928b0aa415c43e7875e0eb41f38378925b151c4964943884610fa4a0c4bb0d2524fe1c2858c927b18d421f493b852e078410c49398a72157249bc5f50d3524d62578440926707843ee4931854e0ae242dc85b002924be3b88889011d24b606380149047208c3b1801492571b2442349158c922452494c5af03d2087a493c6550d792496326857282df05bc09b492380f60ee437b87570e59248616282c902e2040248fc4dd0d39247633a869a923710ac2304919895e245e0c4851c922b0ae406688dc92270a9416349118cf61942487c5430b561622486c2ab05520052485c18106592426215845e920f137434f4905854a07fc162858d0b1e152413d8618920710ac22d49018b961a3247fc4bb0d1d23f60e6822291f7108c47cc4bb087923de01e810a8dd301ec02186f50eaa1ba247ac06504b11bfe39486e780f61b9c37f48f3896a1472478c1c5040923be0ce81b1011d23b61a8843e84ab096412a81bf047523ae0c7832691d3062419348e7886a19420e1c1c30a9d047e0a2813f00b2048408f86df800201ec36d87570ded1b7600086df0db9239626384d50799238e00083b90dba1d4c39746e580021b9c37248e18cd21a3238bc6f50eaa1c5a46fc1e1057123760eb81e70029236e0df823707930f2400a48d9881612cc29048d7894613a428e48d58b362062469c369089923462d0859b117d233e2d08816919b0a2419248cb8572031406a81d70029) (q (ReplayFast.packedGroup 6 0x22e459788b096631e8c3ed8b2f0fb12bce4208af2965f108c58d4b2d86f617fc2c34b2b85de0bc43714b298be617b457b4b278cde0bb44cf4af78fe62bda592c5b90c2d2c8e16282c902e22c8605b8100963f063c0c087ba963b203c009800900221dda58dc4af08792c66337899e962f07c45054b158cde2b5a589c1ef05712c462c3858d04f21862587c26f0c2d15761ab855c961b127c255873496170bb41924b098c061bf2583c5430c5a18ac2e585ff0ada161c1a88b0586f60e5a581c4af03121482580c6e30e420e0257fc5390afd20ee004883a95fb13ac27989228a2f145c3164afb884e10f257bc013002200243b54af38026004400487708fdb1a7433c86a10bf217c44208af300261fb2575c82915d51ace22e84610d662bda57cc2a90f192bae5798aea95ef192c2c34af58816248a579c69d0d4219dc33c85f900112bc6325845a95df172c3164aed802600443ac4aeb8d3a1a8433b86790bf220ee009801110451bfe009883a87070fdc37f838295d30a243164ae78ae615bc1f783749577194c3088586953b0a142e7892294c30ab411881d503ee072c31f82c9058a03d4186808f009a0a6410c49f985f6272614b833292ef08c4566801292d30ad455d801092b71a1424d490588ba117c32c838891e315143284873855a0c444bb486f856a0acc1e3486b808a02c2433c64312d1218e29e863a90bf1a4c34684a9097a1994397485b85660b8a2c5c58b0c7e163a42bc135078d20ee008875c901308bc118872d011d1fb600887708f9f196c48247af810a256a00ac77500291e363bd883a8eb31d643c647778ec220223b8c7650fd91dae3af87ce8ebb1dc442d475b8ee61eba3abc7790ead1d563ad87548ea71ddc3a947498efa1d2239ec75d0e791cce3b5873290ab19e45304853806227e23b7c3ff13910f363b783cc8e3b1db438e434b80760d2a19fc767067d1da601c88f087170ffc1c5438787fe0e1a1c4c3ff07111cb63b7872c87070fdc1c1438187ee0e021bfc3f706fd0e0e1a1838287030d0c1c0437f86860dfa1e6c7690799004e00983cc801300241e6401180220f3200ac863002920ee43780148f1b1e3400a4809901200523f6c83b00291f3e3f680148f5f217c00a475790d600523aac7af00291d4e43380148e9321cc00a473d8f9e0052399c85300291cb642b80148e3b215400a43c7878e00521a5c34b00290cfe19f8014869b0d3400a43bd877a00521a4c34900290d3e1a780148e2b1c7438a47078e3a1c1a379c71d0de50ee63a483b880f71d2403d40018e920002393c7490e791c463a987108e1b1d4c38647038ea61c0a390c7530e4d1bf63ab872c8df31d5c39046f18eae1bc237ac7550de90ee639983b880f71bf403d46f58dea01ea371c6f900f50006371800094af00dc54e4a038012280a4ddc2ad1375261e1a38a5692b7022c4c3492d869e24b21f3c95b07cd23961a788e492d70ab44b54a878ca62a1a2b8c5ab0ae129862168a6093f30d244fc49d388ee274a4e6c597139927261a589c893570ab44d54999855a2662494c05312510d861a083608c1f0fec30744fd87f213f227cc3f909f113ee1fc84fa86bf0d041af441587ea1052570c31115c11cae201872a93cb10044f241db8552076a1bac34906e9015601a8054883f0ff420f441d87fa1072080c037020103fe01b80fe91e309c447846178806185a102c0390409143e200850e886f0d3421b437786920dda30ac4030c29186620186188c37100c30d41c3869e070a2a7c34f0a9d144620085108a1b1004286438b86960e2a1c3c34b070d0e261a5838894ff09d453f49f1829627c24e1c60513852b96529868e95c719641c2858694b30e1452c42e185c201ea570c6570d021b1a37dc6fb05ed26062d5898095bf150c2b746db8eae008436d800095bb011410c4adb8b962b5256cc35707312b5e30286aa95ab12b434546d18a261b424a8c0ab12a1267614c899c95a7151c0e54ad181f60b1a567c23105b92b3634182dc959712b44b74ac9808e0462563c65d01fa0b1a562c6490d81123624684890d812b0e01b80390efa195c1664ac1952e1b040fd864905892afe07b845c8ec720a43b14abd855a2aee341823305b92ae6331869093d713dc27a89228e1301ec37a87550e11118e20083fd0a65117622e864108c51d3e32c838508c51bee4f5807a85c31d3c37d42db85c2192416d4ab789de29c255ac48d091e0b7a559c82f106e13bc4164ab183c6088a1bcc34906f12abe0f289808ae307942a18570955b12745414aab81d227124c4c2c7058a03d44c44aa983f60b12553c02f01cd2a962cd85a711012a8e17385ff0d552a86245848908b52a7e0748454953b0cdc19e817112912a6e1828303011d2a6614e8948952f195c36186c1080619242e182c503fe185a54ac3170632023a549c0f702312a46211837d08ad1b1602680b08d871b1431e86c2951f15142b74a8d855a0b7a545c68f0c6210ea544c42308ad2a1e0fe86130b11279e02589e6950b177c3494a838cc61a3a3b1c763011d2a0632e865094ff171411b4a7d83d615ba53dc3570b4e24f253cc1d50462093a53bc231039529d6028822094e710a4274845294e3198c35647238ea61c8a537c1ff00a60882376c7530dd929b623084630862143a535c297066929a63348a67896a) (ReplayFast.packedGroup 6 0x324e3a980c90f79324633d8954991f1e9c646c0c9191a0aa45e44c8d8f4e032415c81d71791322e24e869c90e729fc4394c89908a0a243ec4c8789de270c30281f3181d321642182890fad320e42582890fbd320642482890fb931fe17389ce98fb0e141d64c7b889a03341a44c79806a00e41104c7785f60cd263ac5d7139903e61588a9b01f2023a639c40308021af2638c5390b2a15f207cc0f9058d31be144878098db01441114c6b95ea18842db416b82d60402634c2af04020b22633c2af0695029e10d80a7043d31963318a6694330ac450c4c638a8607ac0ec834b0b19255615382de858725541614c6186fa13bc2bd862f0d51278e0b189e28b1f19642d683850b1d2e2633d8685171109de139827703952e3e33f8655171d25160ef894498bf10d405c849a98bb294c3454c5b8cca174c3464c59887e18d42ac4c57894613ac28e4c39881a146a5d7c53b175d0b2e14e82951536023c07a82ca923703dc32e846b123512a62548c3898ab128c275851a93b7196c4ed410582b60412629c185180d314607a8118989f140c32a845a989b098412e857c989707fc32d82c498930d5c21f4c4780a6088a395c1a5032e023a04ac095012e18b20b4c3070cae0cdc19a81690e552b16562868c8bab19942ea868c96fb2dec0eb8b7c988b175c4e3496d895a25b452a4a9d851a177454e4c4386fa11620b9c74309f503fe0b980fe988318dc2bf4c3f85520aac41146b3870a1aca61ec4ad0a3930ee3e487a903c22dea61cc6670d1d30de2ee8692986b0b9c0bb833289e313c42748922958b18bc2ac416982ca05a45624c3389ea1c9a618c2ef185f0bc44914c2b8b9e30aa616c285153a248c615c6650d1930a630486031245309e012802f043d3096206859d136923ce0c188f28d6b1ad413d831a984707cc2c04c2181d22a2260fc0f7145a117432786b7058d30762ca86051325270e2ca89c29437181450d46918c5e1a4260dc3a906a2156260cc1771329305e2568692958b2b141634c1588c2116c0b980b701fd304e56b862f0af5304619586af133e05fc0c886090c0619b44918b0915ea0f7c28d4a6d88ba1184536864f02ea2b1a607c2c505ce1aba606c6f50dde0172605c40d0a3d3026144832a980f0a341964bfd8cd62ff2602c42308a5300e177828506552d262e68b48980310ac2264bff8c0a2b5c357866b15f92ff6336892297f70d541cb4bf9807a09fc10c4bf78c6a15ea5fac5490ca12fce33686a895eb104c57a4bf18bb6189a5e2c67909921a72575caeb0f9125265f88bc51536065c4a4833497e306945f7c29d06792fb62ed87c897d70dcc017857697d30334070882297cf0aa45254be58b721a625f1c1e703ae208a5f0c5430b192f7e0bf832684f309dc13c86be97b709c45ed4acf85662b3a5eec2b502560b7a5edc1c5046d2f6630e839697af07844984bd5805e03925e9c2a50589262e156898a97a30dfc5e7c7210e5d2f360b280fe979711341bbc03106ed276e54d82c5058e080c4ed46f9855e0ac41a446df81da03ac36f46eb86be1be43754b2d89de1aa2383c453165a1aa22dac441167e0d4c49142d58ab218d421d412585aa0b5c2da81250e0e1cd2492c1ef124a2c4a5dfc7bf01b62efa5e4c7a701b61dda5e3c7b101b61cca5e2ca9b066d2f0e21a82ab0ca12f0625d8a82977f1efc0648756977b098c122415385d6054c1934bbb81b603243ae48638542218a5dcc2a3084e18ea0a9c15305ad2ede29d8558976b18d42bf4bb387f60fdc29b85430af622525d8c0c901b61c725d7c72f0a7a1b725d6c7ad12452eae32d854b040216225bdc2b905560aa45bd4ba983160cb25d3c27f0c4d2e9630186aa8e630ccc5638716897f1cc425f49a9860e26a23ddc7bb0192036c00a4ba3896e17743454ba183e207bc0ef8b9f8e7a03243d14b9d87ea0fe428d4b9b85561dda5ccc345068210ea5cbc3f507f618925cacb5d12452e4e3e987cd12452e46448886512452e3e2188650935b19644d64b8d8c0215ea5c5c5470ae92d365a08b4d0bb21bf25c4c89b00260024008878c970f139c35646ff91121bfa576c6790cee1e4c0048aec970b0d442ba4b838cee19e457b47ed8fda1f2a5c0c18f06592dfe3e285f90be22bda5bec0c916f7036c4114b7982b6041a5bbc181020d2bb63c986770cf22bb25bac1870a412c263168b0908261bda5b9cb55087a13063a084c096e3032406d875896df127c28e44ed89da14725b6c6cb0d9e22f2495c92b109d2dae1e983d108812da61a6834f0ca10d8639a86d90dca1c7c150886306c12d9e1fa83f90a3d2d9644e86cb107d1d0621e83d9087d1306370874109812d8e5aa86f505c21cfc3a384f90846250c21e83d909812d862128123094e2d542434b5f96aa13e25aec345068210fa5adc17d05d60c9a5acc5f50d3d2d5e0be815d020d2d56212848308792d4e0aa81570d592d461fd83f90d510bd633784f305e92c26316862708162c225a7c66f05e618243554b4d9682157c1ad86fc936726cc2ba4b4b8b961a625a4c5d90e5d2d1e17686ac968b0bb458a47278c0a1aa2389c4150e4e1c4a5a1c51f0c421aba5a0c5cd0a76156a59fc425093e10f259ec6030b9a189a17ac2f50d592cee1b285a90ad92ce633b85ed0d3d1bfe00486fe966f0bb451a4b35867a0cdc18287169667))) (q (q (ReplayFast.packedGroup 6 0x1ed46a1869c911321dc44f83ff1a4e226c407865d0cb6223444b8d590d9e22226acc6050b36223c2778b2d0c5e18c42be8455134307cc449c0e9058522260d7833690ef349c44d840108062682396c4af14710ffe1ff880e88c7103431543ff9a4e226c69f889f1aae225c30283ff0c920b140f98c711ab6224a1ffcd27113634fc44f8d57112e18142cd8a1107fe0ff42008d5903e631c42be8581112614dc31786350e4e118c3c98d5d17760af439682c70ca2329c074842b10ee222421f8391021135761ff83fd111a0df443b8ca70e5a0ac46adca3f0fe5118e6ab88971a4e226c69f889f1ab62234277837d111e21dc367847908c5356e1ff840101ee0af41634d59858a0a943f94d5787fe100c0ff82c50c9a1642387c5d715a90006000870f03a5349e693880e9aab2f5c3ea4d278fe6349c6a988929a33032468c4d53854a28fa693cd2713d135461be84529a9f19a44f44d4d8bba12f434942fd85fa0b7a6a5c49d14c935260c3851e99470b1465182c29a8f06841994d4589de27126a1c49d14862224268888f09de35060c1851c9a7f100420186750cae1b1a69ec6310e4d34ee33d869e9a7313bc48c41bb8a7a06ea69bc0e908b134d607882c89a67197450b4d31813a248a697c2a7011627c416f4d2d83221b9a034c1e300d134ae0f1802b04b12f565ea89589a530d5c2af4463835e118a693c3c3078a10041dd84030cd2198c41d8ae1113d349632e89029a470a1c4914d2185ce0c9268fc6c3113d346e152894705720b240178d1a98e7195c6394d1b816e1cb268cc0db0e5933be26f84cd002529e636781a909b214c24d0c6cb0d85267645f8cef116d216e0b88ccd011d093642d800d046209344d08a7912a207544ce8257024e346a4d0c231049a346416d485b801a001c4d08231049a004c68c885a9a3b196c10082c49a370fc40a749778bae2ae2126c00d000e2684035824d12ed29de0fc8a769a33049c4cec00d133a29e268ac67b123d283e0ee85f7141d15362f78d14849b08c4006800713420acc03580650026255c4d3854d10b61a0c0b689bb063a09dc13d824d0b91345e2fc85f1002534562fb80129a272b5c3fe4d118bae157a687c69b07e21a72686c5f50cf21a7a4d0c12f0d0a21bc4d04d0b8cf62ce434f85f31639323609c8c8c9a13136418f869c9a0f108421e4d0581921dda681c5a51a030d5c62c4cff825e053a034c06904b12e6e1548b9a99fb1914360485b8d06216a665c685025e0b7a566c5bf15991c16170870501dd33060b882c5039609cc18d47098e12064a53bc2b30a96075453b495b825e256a5b9cb5d16e52f461a18bd097cf00345f34a61801a298265ec4ad150530462778c1086c30d041b04c2d851a30b2635c3f518d516d65cc85b496c70fe45b14b7387f22dca614c34119792d861fd8c2895eb0fd457a44f187f213c24f5c3f913d519ce3398b6095fb0fe457e4bd187f22f42655c64b199503e600580f88d67194c3594c338cda30ca5f3c00f17cd2eb63d98bac92ef0acc4bb494f9962253a501c9e71405318e2d58c62949700345254a1b8b2a286a56ec29915b90af632182bc94a316645284ca78b5e329a64fc5af193d30fe32b8caa945b19745164b3b8a862cea3d7c07f0f5d286632e8a18977719746604b7181be2eea5b6c0d116e124ae5b6892a9577152455d483b905220ea5c4c68317111dbe1538c3e807700ec3b7438b80760e2a1c4c03b071133ce31e864317ba236c16e4b8d913e002467946e5884a109c37287290e6a0dfc5c64cfb8c7e2b9a67cc5f10d3533de2ef8cae99eb1d2c27d4cf3913e004c008874899e31fbc66387f699df21fc66388ae98d7188c6354ced8192251c675c0db0e910bf617e82e3037e08da5fbc59d06fa2fda674c09b013218a25fbcbf708ad339e0ff865b17c131b614e8c6c99cb17d412c4cd385f60ab41624add83c62b72651c65d017d24fe2d6865b03fe0e1449f858d053a0a54669493f83fe16b4651893e97a313bc2758bd093cf16bc4f34ce3855e0ac43b54ca38c9a18fc0ff85ad194533862d7856c99bf176c141862693ab0da42d789d499bb0374065876a99b70dcc2ba89b30a8a132426d800897c316ac5f04cd98cee17b434d4cd785ce2c6266ac5370c6a23b42b942bd8c9e0af42324cd38c9a3342490ccb112410e1e01d838699a32a6c563808e999f029c02a821e999b0ab40fd830d0589332e2268031016e0d3a664c29d008a088a663c59d0c0a3182662c007004a309c01882230ae609ac2a182049987152c0fc858895ff166457f4a4b801e292a5c3cb8708c9330621980fb08c915762cc85390ab9103e20781910a4132fe207851e949b166429c8a4c997b0d541ac88e2997713bc4cf863108a505c61648171058932e60188374996f198c3544c938f7a036c6494cb58c0208b42db4cb383ae079c1a64cb1806e00e41644caf896a1a4a656c21b014e0a7a655c1fb062e0b12013c21b004e0882525c2af14952ac614c8045156128461578a10976b2ed422b4ca9853223d2653c04b06da0eaa652c1ff059105ae2ef89c6817f02fc0b54ca398f20b14110805115351ad60ff8589058a0b240b886b499430bbc30686aa94770ab451d4c9f809632760f582229937075c0f387489933032406d8c97802a251e1548946992b07340f489cd116d) (ReplayFast.packedGroup 6 0x13bc229440f881e147428d86ad0d5e05fc203860d17f936f66a287d89b771efc6dcc37d0f6136de31e8d929abf0c34161827105b9304601a8d5e946328c465d83f7182136d616681c505b92a7e32d8a9f03fe044c5024db3869e36c613d8d569b5f031406a87709b5b22cc6a288a89b570a94658867b018a345606a8b68953f2a7c42788471a2a1eac6d5823b908a13bc0ff865b197e18c433784550476207a6d5c1ff0cb603dc23584710592210c41e8cdb1b5312bc51188489a2b2a7c423884f1b52211468a881f0cde32fa68aca9f108e213c6d4884509de07fc32d82ad01160b1407482e70daa345423b89c5108536a60ff80f7143231a406787709b4f20f41c385a517c2212268ac845108e11ec68a8ab710992a7e3fc8a9f10021e940c48da70fce19bc1768da9133e1fda6d4c18908d611c43fa872d0fdd369e0ff865b011603dc3fb84ef1b4a11dc6d14da598161fba6d0cadd0ed52a7e0ff865b100236843fb84ef153d368e6ce87f49b4307fc07b8a1918d2367e067876a953f2c9c65f87e70c622a7c0454d9d89de271459380e901161f9a6cdc0d308f532fe27781ff0cb6267c35482e70bfe0b143268d56830f061c65f4d998a3a0eec24f86fc9b2f0bc45ef4bcf89de3012580c3f7160128c61a18cbb10b90e06277899f197628c428d866b0cda0e041e88bce9b2b1ee459387a89b271b5434e4d9181a636126c7c50f08c931a632d8c689b1b19ec34d4d8b997a24643e04d39915e34e43de4d898186033c3c64d878186033c3ad4d858186033c3ae4cc183fe0a942a581d71981360e33b8bf48403152c1004a9b801e2a6a4f7c0cd01c22da2285c9ef0a161b026c0c91b01ae0d2a66dc64d03fe280c66d4d7f806215ca0b4c30714da05a26b6c009002635b26aec1ff1aba2f8463382c892ff03d44bf4d7d83fe0b2a285c50b011d35ee0ff82cb044135e63408bdc9aef07fc1614d75809a04626b9c1ab0332023a6b8c5ab0ae535be1738326930707944c146b38b5611c41c2805313fe1acc1d681f901e60f0a6b6c0110eb135ae0cf808e9ad3002400880130ea51ae63248647058e1ae422f4d678c26355a6b2c5f50ae90806100858c9ac7023c44b8ac69ac332c444b880e930b07dc4c241b5810206d26afc04f011d35760ff8c26940716ac5014d5b808e2b2444d802f043135660618770995332a43da4d578b2200ec2c44af188da16b41c28af10b19355618889a282d31b2c33a81689a870a642fc88f49a7f1b2c34e4d2f8bda15d2013c64d03fe16340138c669a4f19f44784d1f8b56150c4ee8cdb0ca1301e26d8c069a330f641cb4d1786220ab41664cef8b4e168443f4cdb83fe319c5f04cd183f6023a63ec4330ca1319e1588c6698e7002400880130eb5301e0088009002600521b9c37306de2e261e6801100260d2259ac5470ca12c461b785f70aed266e156899a953708044904a9980261cca54ac38908b505a60b4896294db00dc01c82c294c3228c26c87b694af07cc4fdc2e70585278e05f82de81ff03fc22d49db8a42120c27e43c588560f12041c08319dd216e041885a849b020c126493f810624fa4ddc0831531269e0418d168a9b020c2a649918106278a4c4c08319b50b2e04182ca81f3020c07c4969810633424a4c0831291255e0418a6c8e57020c39549518106276a398c0830e61253e0418b348013020c004401181060042477c08312d11c5e041871691cb020c53040138106004a44fc0831535226e0418950912f020c54a488f8106269a420c083132120a60418a56901f020c4c447f38106253a3eac08311c91f3e04188ee8f6b020c4dd47938106255a34bc0830f9d023e041808e8d2b012c1b38c7c8927318c4fd44018b561002201c031089910062a18c631406333a1ffc54316722c42054c0a9015e08821fec4930ca10f1623488d287870db41a443bb8a3a0f4c28f432985da0c9a11dc0e901170ab4164408387fa1fcc041808b101d023600d86e88117349c44d83c507760a9446f808b10522e2434f82b903d217ea045c8411a4e226c15288df0faa0a24167808b0652227c33a8c730d92223c0c4818f0f6a03443c940839a4e226c3f983fd10820f0c1dd808304760ffc3ea82890802203c045889f18e61b2427089471a31022e4148841011a022c3518b450636225c32d8d5688032104603832487ff1fcc1ff82a5101d0ffe46f87f2847721046aa82891a4e0eec5c48d211a5d020e693889b10820eec26e84d10f6a223c0c483ff01062e2469f4083811a020c1e283bb10520ca413f82890faa078412a825100da001c11d43ff9a4e226c26e87b51082134444786970d2a20a4474840108060b9c1768d1e8653349c44d832907fe203a34acd2711361a5426e87b51082134444781891a7f2f5c3ea8d2f132b0a244ca4d1b831e2852603cd27113619d433d889f05da20a25bac28d1751285e32e82ad142d29e6146832a911b180c2db48898322301a1ffc2e705da34fc44f43fd87fa0ffc44f8307101d21de2098b7487ff0ff4173880f05f620a458a88970cb607fc68d87f287fb349c44d83ff11120ff43678a79111a203c43b889f0cb6356444b4a7994f20ffa1fec79307fa29e632e880e87fb18f444683fd111e21dc44f888d09de18f4693889b0d3a127428e8177066d0ff643b889f1a4e226c1fe840114f2)) (q (ReplayFast.packedGroup 6 0x226c0568c9f04460ec40738567017a1942617c14b0712255c61787f694e713bc53987fc985f364c65d8c2f05620abc65080d705da208a65dc2ad185f13bc61780e9058e0b9c65d88e91b75364e6e087fc810734dc0a580831b261fea6cac0f712ae2594067834a9b27014c06185af130a033c4ae4d37806e00e4042808714da022c18d408382960e244ab8083147722bc45f887f146313bc231c59f06fa295a041c08303ca034c2fa86d51a6d020e0a5838912ae034c552846309de020c4538c831b2a370c0748a3b1461020e36a8083198e2c9c41240838cf6364c687869b099a17b404180090022375a231c87b1162322430284629a6f24dc35086450cee19e426f857500120dd25e7c7b71b762f3a52bcd3714ad37b621084529bd71efc66387b092af03dc4ab4de98cb603dc4ab8c691bcf03146f2c0d5069537860ad84549b93125c21b4d979b92229a650c8e90f4926f606880d90f562cbc42141c78cf60ab432e80f70856022c6588b69038e244246bcb270fcd0eee0c484ef065a365c193851f0776235c4de4b6f8cc613bc54184b10942328465b8d970c16248c0c8832d013a147a54fc4eb16dd103e3278c671459052e0a58a9f109e378445a88bd1002103c23b88ab0846034458d87c2837306e42bf4de383aa08641488299011d378645e865d01ee11ac238896511560e2440080d10f8624642738bbb1bbf03543a44ddb93d61c9a6e0c7f70fde37043fa41b582ce06d418d4d399a7222926ebccc70e652e1e0fd821882972e1c152814b018a37466ac82b89b571814417866f0d5535660eb81e7002934c606a8014970f052c3fc477593321dd4023804d002a023c18789528297044c0a542f383ae079c3b8414b85e6052c5c38845081e11dc421842301a234c25c3ca9f054a19742358471058e210c1c482e701a21eac2578b8708790bce08982f29887075c0f3875c8a2b075c0f3875a85e7052c28a82f3188613bc4a38c61818a03543ad4c4388ee16d60688947018a03543aa89190eb914560a582f3081f036423d42f3854a2a7c32e846b08e2259465882c70712034417984e708ca2eec06a834c85e70b9c17988a710f21edc42c8887081e12d435688a90cde36ac41542f385e61ab4331866f118a36ac41942f38d5a1abc33783fb0a2a36ac3d4882510420bca28ac6af07f629c443688830f820bce257840e82972a7c0a5876505e6139c27788450cba03dc235847112ca210c1c48465177610841a680cf1a610bce0a58a9f10960bcc07480f7108a14544218477188620f228ac9c510890bce0a58a9f109614543d582f3108a16d44218477107a167c1be8a5788a618c431a86ad14ae15fa2dacb2f10890bce23582f3108514560a5851501a6210a28ac14b153e212c1798845139e0b9c4a9851485e72a7c425883f0cba11c44b2883d18c20b9c50b82c7103e0ac433782f505e61dc4354860b019e1eac25781870b69318654f8471071219745c38c611a632c6c3d54c618cba259428ac0cf1ab1052e0a58a9f18c2374469880e901ee374c1fc84eb09e613bc459885d0cc61a345418515153a0cb26e9c7fd0fde310c3fb4dd188e211dc45088a7115213bc33187269a6331840a58a9f1a6211ec6e880d31bb537460698a73118a31943df4d319ba2375a630c14b153e318407480f71a6211dc45088a71b3713bc69ecd3d08a934c623d8ddf1ba63784617cc2f1b362202617cdbf185e115422c863108520fdc6dd86ad0d5232840c482f10c160cb428f83bb1a6130be43d87b90312061c6cb832705de30ba6efcddf1bc313bc3fb4ddf9b86377c35682ed104a310c4164ddf8c6219bc6eec455105931860a58a9f18c211c423b88a1114e221c42c84ef1bba1edc0c48c57065a0c9c28f83bb1b2e26f6177809d17fa26f44914ddd9b0a376663f895298c3052c6308dd91bb713bc6eb87f69bb33184277814b1ba21fda630c14b153e318445388811b86374c6cdc7bf0312302a630c14b1b36375c5394c2f87762d9c3dc8bfd0dce315c354860b0e6929ce3f587f10fde1e943fb837d0b3e0624630860b0c1a32ec5398187077630ba6ebc46b0f6e0624194832710560b9c50b4d9b829637446cd4dd58fce2c9c3fb4dd38cf6247e36a891e9ba3197423589651b09372665e88c48297052c6db4dc5997a22ca6dbccbd0ffd362665e8d888297044c0a54d959a8a22c20a5cd951b8a11c40a5838103121e921c0cdc90fed052e6ca8dc508e20e0417382ed029620b42118db7093a10f20a5c14b05850e066ca863d1b8a11c41c68a9f1ba221a444a88b11b9e0e026e8cdc508e22acc6e280cf018636542388dd109de1d6c47288cd0fb1052e31e864305820b7c0a58db69ba318f43568631087a373e24e8d929b9b2664047800b000600343ad8dc989de147424e8db69b2b37142388a9f1b920ab46e687f709de24646ca4dcd855e0ac46cf4ab39b9a2d145594cd194da33441614dcd8c0a1aba6e4c471058e0b9c3fb89cf0ff9371e0618d9e9b8b10e423d80f70cba2a7c6e28dc9055a371c6e5c2ed0fcd372621c8a9f1b8a11ec07b865d058e0b9c6e3c389170e10f425787a4970f10843188b869b8b10e423d80f70186033c6e282af0ed5371632e82c903ee1daa6e1c833168f19bc5a34dc186fa2f3a6d5c2a50572044c50281bd1b5536fe1a1834510ba) (ReplayFast.packedGroup 6 0x2ace0f1821c933b07ac4ce4a738f8e1f9446f80d5173528ee06787768107020c4ecc9d90fc927960c48c0893b3251c4dec0d5018a1dda4cec1d90eed255e2778c3882db0b740b682e2922317c41e648e786da15da458c60513c922062d18357072d21f65b08bfd0d55216e35786ad0cda2d820b6c16d026d211e0df87768ecb0ad4473472d83220a1c19545b58992301a0bfc17f1a590f0e1538b128777026c3844381854e244211dc5f10022002439941c78bea36320a5c2ed1005020e041814b01b220020a5c0831156020c400814b018a22f40e387c3095e08ec52188b4847719744ce41c781a22002041c1c7108e020c0a583811bd208ea1c0c1c7108e020c1c0865d137a21121c0c14b010603140e3884b108e1d944ce838b108a13bc231883d1b0229ca0e3c083054a052c0e38035008e013406c83810cb637a40ff880f140a05c442d80f1011e33046d94381838e020c1e180c50cba014c023803d0e5a16d451d838107761dd64a387568e5b1974029804703d233ec10880d102220b0c173872d11721dd46d5472d8e5a13bc1dd88a712321efa396c8a110f61ee434bc1890e590f0e04180c50296071c029838912ae00f40418d53078616d645c88a310fa22b445b859706fa2b621e1c053009a011c01a83c309de16d4453846310f116d6152880f05ce16d43ab81f710b62c6441945b589de118c4ec43c3808e1d6c0888964838f020c0a580c501b20f0c0e385ad0d2e25ec0eb81e70695071e0628b4b1bd203640e388a310fa22b451388b6838f196c0ff8de9140a03a40628b4b01b22f3c450887b038e22ba1e1c14b0106031444083c30cba035464b838b01aa0f9c2d788b109de16d21f3c0c5075a0f9c494898506da00e41a443c39102052c04180c5054a34dc4ce838b1b020f0c45b88b91ab2166c3028c71168a07cc417821910b609fc14c86270bb61f6a1e1c8b109de0f0c2778a73854a23443028c0f03e627962be862f0e4d22c61c680c51116217445888a1115e14e42cb80d10f7203540c484af0eb611040db843d0a420f441ae86e4933b03dc4ab89651bc9220604180c5054a22046e8865d133a13bc1dd83c3914e24641e143bb998e0eea4ecc0d112321ec24cec8a110f610340688b030f710eee2778879123203441dd48818712052c04180c512ae220445c88a310fa22b41be8a8901d22594698488182960e244ab8083054a354c4ce838109de321c4538881081a146c25783c381a21efa1c0c8a110f6071e0688a250f71020e04187f8836b276408c419f8cba03dc4b289e48107052c04181b50eca067c42681c718ca1eaa0e3c84b0cc6052c0e3884509de1c9a0e3c65d070106d6041814b038e196c69b83c3036a034c5398ab301d22f3a559c1ff0cb635dc63482c91ab60ac43ae8cbd0f19071e04181b501a6020c0e38ab3006a01340298dd518fe03a44cc808f061e254c6174ab38106071c5398ab301d213bc6cb8dbf16dd31fe53984ef1ba52ace04181c714e613bc63f814b185e00344a982e719762acc6e14c7f8106071c0698a7309de365c6df8c7f01d22dbe6d6845907ee2dba63fc965185f36246c24a739b8a22820e3c14b0cba0e040dac7a5032b31943ff40838296020c3b28195033f0f0c11d41958296212c0da884509de06543d58b2f1086035c6c980c71bb21dc20cac4ef01a6210c55584ef08c620f40298119033e065463f8cd0836b212c0a5865d12ae0e041c4865d01ee052c0298119036a07cc4ab837b038e26e66e08848810726e45398082979f13bc22a8631197d2d2e0ff865b0b56318c4bd4a738296196c69b83c30fee13bc3d2818914e60ab45a387e694e707fc32d82c902e20b140788a73008e01343b5808f0a9636c2539c65b03fe0b141738da50b5a088413f832a9373052c041865b1a6e0f0c06981ff0cb6368c3fb43c383fe196c07b8957143235dc4b28d5b06950e060618d9481070e041e180830cba0e2c31e814b137213bc3fe87a514e614e42cb818900a6147c28e8405093a0ea41a886d5169615624dcc0830cba1fda432c05314ad0e061e180830cba0e2c0a583811372014c4328a5786d216bc1d649b98cba29cc3fb43bb8f6236ec2cf8a5687030f0c041865d0716052c69c83bb00a616bc1d6898506da1dac078811902ee0e021ddc7f70ffa2f3c6df818916ce0eea1e1c083078630bc32e87fd0fee26e46ea4d6b893a290a617c65d185d0f0e041865d0716052c6b5805301861d7c3fd85af075a26141e149b989de014c4dc8d9381d234f26b5c0830cba1ff43f78a310fed29f653e83750ad926e60a58119033e05dc32e863d0c8626e46e64d5f938a11641be8878997718f432189b90232357c6b54083810632ec3fe87f71baa0ab46434cbb9b2603dc0a58cbb00a604640da81f30106255c1bd87fd1b8314e46cec5970afd06d604581b50585364e0a580c31b2a034c06187f70fea36740fb8d9e9977020c0a5838912ae30be3fe87ef0fee165c1be84ef14ad020e69b814b010630bc65d838b1b02219645f889110ca1ef41dd88ae9b03014c2d78985075e0eb41b6895d0df203c408c80ad0fe532ee0a581c70ff527960638d80838f014c07b81191a6e27940da889b1976327c06381c693cb014c07b8119058e0b0c327840f03f6117c4f28c9e997716bc02980f702320ab433d8a170fe6)))) (q (q (ReplayFast.packedGroup 6 0x10942538486930f1a1c6a1893087bb0614196414387ba050a352c4c10d5a2d5c6e9405980b21ffc40d805907ce1a941528987118a07fc32d82c901d20c9413f82890fc2078410c803d0211261e02c83e70d4a0644289860515ae1abc193818116e51a9644c81910a260b9c17682ef05e220d440d82a718962314302859b13421a9435484f5181a108c0c08943020e04343a080eb08a2006c4c3857a9343312c462877b113222cc32e8ac7199a0b1404781f3012222c4170874716bd0f9e02c87ff00b2206c3cf83e7113221b40c886a3064234dc4598423064a0c9c146828501a21f040bc89a1197e1aaa4d0c2a50ef617fc30288c503fe196c5028d5701e234521f3c79f032210e417382ed05de0bc441a881b055a312c462859b07ce1ffa352c60505ce18bc352857d134234f21f3c2ad189623143028a17071622cc44c886d1a560a245f88d8b0c5623044418405194e0f9a53cc5ab15bd016602c8b7a8f9b062c53c405985da2f040b5805918761f9a02cc0590f9a1fac3318ba316a20bc45418c2b153a1294196818b18611f363318ba302d62d4417882ef150612945eb8c2b0f9a2e4c6168ba880b301645bdc6631b61016617382ed05de0bc45e08059190d2cae5958d2b0f4a1f144728dc696571e0c3bf8b2b0f01016633189e91506129402c87e70f522db641881e916f50166615866317462d445b68058990f1e1464387e496db0a346168bad0fd603443c54059855a05ac3318b510322144c6e8832d0e1202445b68a6d101e196c3fe80590fbd2db65b68782898319ac33684c09ba71aac356860916c5130631884c0953b198c3468a9d094a2a0a6e8c6630322144c302859b065a23fc1dd862a96db1e743bf87810f0e29dc5b64a018cba28023eac5f50faa260a2ddc5bb0a9d2bb646f87d8953305f457649a78022002454c423b8fa2269c11d4dcf8bf22c725a1c1570e1125f63e080c9168513e61a083470ab10d863a584f880b31efc1268bbe807f25f41bc402380b2074401f8022854719bc21186ab0d5a316430184f506b60d741b082a302420b5a643c66311fe321a5f8c28917e137362c8837b08ad3456322854b1a290f9e23c80530b5e0f9a6e2c1e912613706498869f039a172c4e64d378cba03dc69b89651bcd34de237865d01ee28b469b896501aa03141a64db786860d1c2bd4dad884635426c5c37d0c0a1674619862b0c4e15ec1ea84110a7e248a353c4630b3e0df435385809a871e1c3cf867b192200bc16e80b9037e1d6269cc1e70ea934ae1528d2385723266062899983c2075c0f3873c8f331e1c5eb878085030a04691419193321a8c19087f901061e640c88c9915d72c7c193419193321a8c19087f905da20bc57588bb032232f60e6893095d72f045754aed83161bda4ccc6a30642020c4cc878311d626643518321197a1ffc17687e701061e0c33d8dcf0fe22bb2679c67b055a0b7c55e867b0ebe04bc3da8d4315ed26664cc88eb19e50c766ca8d2b04b2094407283f300da08bc05c807f063a3242679c3210d46020c4cc88e9091e1dfa606c7c10192251c5a1cdc10f8126664cc81cd126225640a54a9f91be1f824ccc6a3064210e44cc4a5b886603ec22f4999810606446db8a9f05ce0bb45a1823d1a7232f43bd881b106a0a9460688b31b5a13bc0748d8b058e266452d802f19e53036152865d058e03a45154b4385da303465e82ed0fc22d0c41a84af0f8209340648dc181b61e32606c79f0f021e1c5e0877f165709345b64a9f91d634e2123c4df1b8106461238191153e2cac0c08b37105e0a9c19382e719220ae405c8d589657091c54f8aeb928e1eea260c4c114a50a1e3d680c901b60cfa123cb2b03222a7c5758dc5095612bc24e82ef05e20bb4173818f16ce2e04143810d181a091c5becb7d0f51091e33d82a705ba1a7c11285cb048d303600c8c0c95d72cac1768dc5093a1b5434e867b15d537160c88b431655365615288de9687063c5b38aec80df01bc67f4b2b91d60642571c35d0dd2043254fc7f90322063c54f87f10fd6365c57182ed0fce19ec6e78aed85e2063c28e852115f613bc2098b2b0e0603bc0834ae386560a345a1472d91d61fe2247c94716d9064604187990f061e2c36a848f03221274255849f0d3a1a843308aed1b2a17e43968780891f0b9c17687850f0e0ab433d8c910d361a74687848f159a35b20c8c78b03222cfc21e84410c62108c3558ad71b2a1e5c2ff879d06b60d4c3cd878f0a8616b45714c6f98de0c926e1c2650af91ad62a18cdb0d6937062f9869e9b7719ec34e4d958d5636543564d238baa348a6d9c1f3138536c635583250c3e271a6d7c72306bd36ae2f8823304a133fe2668cfe9b470d6c2204d978956102c2904b4398060cac43e84f3168536562798b609b272ff44918b610a7616da6c4c4df1b0b17e434f4d39997a1e7a5b9c6310cd62dca5fcc10d17f20caa698c66d09d61ab21a2c345068210fc42c4d2f928e03146ef492d81ae24b2609c605182534b60ea81f90439331e3188cbf8e822ff2585c289161532ee2a28d2e992f251c0f3878c990f03443d34c7f9bd61ee21bbc377180130be4a38c0f81aa03143c64c078b46176c2068ae8979f168c2ac49938b2e264a0c8c191065602742904b6f928e031406a875c96331fa4581c9471b5d2b661fd83f90d5d) (q (ReplayFast.packedGroup 6 0x1942376c53f0af51ad606680e10f191a962018c7a8cbf03843aa454f81d210a422a44b9890610a422943598b5e24b44b3431d8cf62d62019c03306910a8e00f87f48297032c06e8758821303840668758803f01bc00f8a350295007e00f80971b95007e00f81090295056632d81ff05990426173801f00b219ec04b87a50fca2f7408487c5049a050e67981e30ed5042604b80590322007c3d284d90cf60b9c3f282ad199626843fd85a10fe20bbc178806f14ca2fc430287fd0cb607fc16680e90211007e0378181003e0c9a05ac159016a1c1200fc0970fca0ab43f882f105ce01bc0c08c0300b219ec196828d05121bdc37882df0236007c0a14097812e0a8c0a582ed16f90a8e04b806f03022cdc143c2871b2a200a143ca150f91025e143809702972d7403787cd15b2064428980590d0e1a9204bc09700b20a9c1738c4b02950426083810918b234040c5808c850f025c02c867b054e01bc0c881030d4610e4190813903022ddc6018b5d01d212e43e6832b04fe0a241ac84870f8e204c15181e1102e233c6d58287063a1a7a143c5cb0bf2340458e880b09fe0a1a243c65b19490d66076848714850a1e236874e812f016403781910a26040c21c80970a9e2b644a38bbf050e0d6456b454f8cf60a9c35182e70a9e052c2e3c9b10cba0ae44a38a6d01f600bc5b4454f8cf60a9c16e8c91017e030409e87a70cbe136466583811a1611462e381c90a9d04f633d82a705ba324435a82b9128e29b401780b90791025e0378b5d0302300c02c8321012e2b643e6832b051204f440c86050ddd04f66ca86ed190612745298ad6812f1144227806f16ee03a45ae8181021a300c15381910a26016417382f11922046c4d8880d11aa206430281430c56025c09e414385e201bc5ae818118060644289828d02851bbe56b86af16ae331a228c06f16ee060402c832109720cac14484511b2a1bb46b587d888a3235440c88131826181422886ae8ddb19ec1538d950fbe0ae46e081e9190112e60378b7701d206040868c0300b219ec15382e705e2324416e811b0dda0a34144813b027e006424e84b90d3e017c56686ef0d6a203437a46ed921601ba35acd9517b60b0a30fc7450dda010a0a5c2e702963244153867b12620b7401780b9108d03060608dc8894f00240098b688133323c3f2406f813201bc3c28325051229ca243c4a709721302123c2470f890a8e2d58982848f164c2cd85a115bd026624382a3048e0644289806f064a0a241428ad9168636543f3866f0131121e03782470546233424387c50f4a09345cd42a3848e01644ec806f03220c84192827f05120a8c2c9859b0b4e29bc59581e50faa088c35a805315490a8e56c828903222d0c6ca87e70cde1aac3568d130bfe187c273865b03fe243c3fd8d010fde0a8c57887f696871a8c19087c90f8a2d143ef80d51982031439e40998d5a0c9c19280991685091e03782468dcb108c3724cf39b2a33ca35ac65b0d69345632d8d7a997f196c65f4cb58ba232d254dc6571ac1296632d8a9a90fb16b452c44c195b221f21acc6630981008e1ac80229a1b2d9c6cc450b8caa142a677c63f1a291ad62d586b48e6329b439843bb87ea0eea5d7c2af1b690d1e1a38bae9983196c6604cdb8006356a662c65b1a3d32fe2d58d5c996b19c465a4cab83d6331260fc65d183d32660068de2990f196c6be4a9b855e2a6a013c643004d1ae632b86b895e319645784a5988e22962501c54314051a562d6869498f3190c66d4aaf8b562aba637c2af1a3930ee2668d0c941f151c5074bc1806e32aa5cdc0d11b8d296e32e8a5a8b6b13442da4b738cae345a4cdc6571335080632d8200953b0a945cd49d993b201bc02c819106422a7446683250b4e166c2c9867b04fe31e459588e514de2d642fa81e509aa131c2bb8dab001200441a44a6f8b2623445378cee965709fc6418a6f0fa12b7e3fd87fd1307150c4c14a9d8b26166c2d0879d0f36150c4c18c6e93b30164037824703220c941938289051a0a140bc89d89477013410c49d9890e1f1433d8139055a276426a84c715ee08cc17180b902d9276633d8b590ff61a7c3f58ad90b9617e42f88af7090221f425c870986b60b52243cc991261091e1928289030b1e046ca878280df01640c8851305ce0bb417782f1030a121c3c28803101a1e9c33d84d903462f7451d87c70512276419685a7119e2354384880b133a091c2a18d710122342c1b6806e94772f745678a3a93b30a2419683bb14ca18b2243c185090e0bb43c387a901a21f9a243c18500b20b9c17682ad0cf60644243898718961e943fe84d90c0a166c5958ccb17e21fec4d0cb290d3d06160c2873793b21e120c2c2f105de0bb417380590322144c351832113421e1c41387e7104236541528d3718961f2441688330512166c19681850e6d268617682e7055a121c50b8c4b130e1fdc3fe8c530b361fc43f582f105de064428987370646268239bc6f50e6e18146c586270c560f5420a49a185e20bbc3f886f70de20b9c156867b065a0a2416f811b003f108c4a187410276007c02f4987855a312c6e2893101aa251c69580c50ea607345238756890f0ab44c3878287c700dc07e808e827b0b843a38cc716be1aa42438b6109722dac09e83e30c59050e1708747198e2d7c354848716c212e40a18440890f) (ReplayFast.packedGroup 6 0xa1c18f814305d60ba417389a5016a1fc43f587f9031e222468d86e70f8a091c3a58393093a127c5868b5909fa1fec60585cd15c62eda1c9c51d167e13f205ac2e7003e0c7c17485e9003e0c7c4d28815101a32343d3818f132e041c14680b507250be600884a6850f007417387ff1166206c32a82a5136228440748b7712f9050e00e818b05ce007c14387ff0fe21fdc3f389a50ff21f944448d1b17021f1412f8acf13da056c5bb87a51af2050a143c01d03160b9c17c8835105a2694417818f050d0be600e82e702060be41ed88b31922106605f813c87b70a9c00e818b05ce171a17cc2f907b6063c40a43db87b60b9c648811b05f2323c1c9881487b70be400e88bb17ae346c3f042f9803a062c17382f90caa140c1ed86c706470a9c16e85c504ea0c8a17cc2a711661b24687869b0d3a0b742df82f887b70b9c00e818b13461b2440d4393895e04fa17cc4c718e5062e33a86811069007600f818b003a20020c5c01d03161fe4565801d03161fe43f882f8848b0fe4314423382aa2de20c5c01d0fd61fc40c586810fce0ba41758232831700743f587f10a2609140c5842518562b6437e8739068608cc61682e912161f9c3d28a4312860e4c34483da8687056c0af89c4831700743f587f1048a195c17387f70a061b1c2ff818b065a10946158ad90dfa2a6400e832d03021e9413282e90fce0f6c20c859b0685106631786270afa172c34485d70bbe1ff454587fb0f8a0d442b843db8ebe27a434687fb0b96177c3e281e519510d0e2d085a70ffa1fec3f78a6f19cd062e00e875f05ce09fc12f82890f8a0f6c3d2818b05d61f9c15687b5157a09346658bdd034e019457b876b083221aa0c5c01d0315091600e87e483171fc43f5823280c3222c122401d803e00740c580610cfa19fc330863d0c92191417384d70f760ba417589e9003e2b0c50882c7187e03a41ed8c2b15b2109434685cb0bbe0d0c07d8861133200246b483490ae90d0e57689c515120fe41a1823290c3358c07d8091077a036c5d647bb803a018433088ff0f5227a45b6471b893a1a3a112c5df182d018600e801f00c2062e41b82e905d62074152801f106e19a4438889d084a1a3c25b822511b9018626b806105d20bac33482a50f76062c4f484250d1a30ac56c8b910bbe1c6a3ddc32d0cd20a94212868f0d1a12dc146828913d2173c5c8871b96262e4a314c3f709f730144454061803a209c030882f05f3063c5c0825f05f2057c61e42f9895a007c17c406189ae0b9c00e80610a2620844138657054a007c2f4882d084a30ac56c86fd0e8613ec50f89c48bd30a942e3406189ae195c00e82e702aa056c0af83db138a1ea441685030d8e195c1528c4b142226c461f80fb07c6185c5f18823065a28542dc85c500c209fc12987c8844b1754140822489af135c17482eb101a201c11944d7803a200a119cad9084a30ac61682259752248a0a7c0fb1361007600e82e7029d05be0c78b66829f007c44e8681076e0ed41d9807900ee01d41fd83f5029e2e4c0b789550f66046c0c084bb027d05be5678bb0829f0a242ef862880bb12540b7401d85ce007c38d81770302063c00e814f00ba0a9c173801f0e3605dc0c0818f003a053c16f818b02fa0b3c08189ed04b6089422780bf0466266c3d34233829e2f741198acf13362f22119cbdd0f8e195c5d780db0e7908960bb8181031e007c0a782a705ba040c1128b1f0f461e9c3dc823309ad0896153814f05ba0b7c1128acf0f76053c1538bdd159e0b741198bc90bd221823a7c0db16d117a615384d78a062b84191cc4b0c2d089615387db0fb21f1c32a85030d8e2d5c651401d803e2d0c38d8323031605f416782e7003e08944f6825b04c6090c2ea84250316060400f84d710e2007440e44d784861754212818b0302007c2f487ad09ad17a615382df17ba040c22780bf05ba08f42f48ac30cae2ebc11b80db079117a612185d5084a201c26b42258e360c8c0c58181054e0b9c00f82dd044a17a4438881d084a1754121801d8e6a1bcc3a7801c8bd30a9c17382dd044a1c6c191818f031606042f487ad084a175412184d68bd30a9c17382df02062f742f48813017e195c5d7886181b61d6a2f4c2a705ce0b7411285e910c2205421285d504861cd4379801d0bca23e22f4c655054e332c16e8225047a140c36385c514fe004c1e78b5d084a175426bc7350de6177c00e424590ba248a121c4b70bd1053e34086830d0a22f43f187c3171a093426b806b029e02e4675405d8fc61f0c5678bdd19d500761228243003a01725bec65714212d5e2e28bda872701cc13386290c4e0e4c20a4b51839a25622f4c5e90d251c6e19682890e352d0e33086810d1a20743a7c5e50e9e230a47cc74f116d1c6e5a183db91fe18c447c42f985f20f6c38d45e38bc61a4a5a1cbd7128e2cae5cf80db0f452bc62128ad918590f6e212868f0d262a2c5cc866507b61b8256fc4b706b62a2a56cc4b7186d27065a88663113108a615082291381211e3418846959b007c3ca8aa596de1fd2537c7fd070a1fda532c00b00061d624ecc2a51a6523562ca88d49343172c6704983880611341b18b88925b192c2a586a491ab18145f848cf81b603244a3875c908f16fc17147d593d6216a3a7c2ad147d0f7e1ef84be8e0b1a0c4784425894a109421e46ef8d0a))) (q (q (ReplayFast.packedGroup 6 0xb1c0e0802f016e1d5a3bac7bf00ae20cc17d82a50ef227cc16e877503f602e64988d9503ce02e446d47758f7e015c41989f305f60a941618ca301e22bb44ac43a1930e19ec0a14057854a0ae40178057019a2baa08fc6cf09a21a7202bc7bf054a047c46282b9005e1de402b88a7128e2efc3ab80b7129a0e8459986cf09af0cf419b830513750e863bc87cf1665047e334895903c207a43ef8973117d015e32e87bf00ae20cc17d89310bd200bc0e0875680af25644a38bbf059e28ec3ba88a70cba1efc1528779005e1d5c2f48a1905ce0c14183889f118e19bc4dd82091b2a28fc3ef811f067a015c45c86cf118a12ec3474057918e10cc3ce88a70cba144c25781830d5a139c26b8a5b17760e8405880570289047e0488177036222e425788c70cde225443482290d56182408f477581c203343ba4af18bca2b12425c0d5007e0ea23dfc84b0f7e2bc445347bf9096037c3df8b0d01c2036406687570f3a07dc0c0879d020e03a416182e717f122b645688e8961b075c0f380cd0ead2bc600e8a3b0f392bb606a8aeb83ae1d5a51dc2a50572031401787748b8b0abc0fb8a3b153514662ef8c2b0d1a1a4c31686670a3217122a6c54d17152b8e2eb8bce8f6b194c3da4ae180a616b410f48e78b5e239a446c66f045a2232568c1eb199103ce21980f308c12b2e18389d887bb30ac2548d4d124630b41ee4ac3821e02dc5e64a9f837a355a54cc0cd01c2251c3a44a95922a1a721e6c3cd002600240088349069a1132020c041031a042a47cc8f90571237646e8958951f19942e9868a8e771c8c39d4a8b8d020b7417c86be94df2dc43db4a3d85da2dea51bc24d0f0128ae32c842b0ca20aa43524a1f89de11624f6c01f0f290b4632b82d08777189c3168607077526c61d584050c55269650e877e9347037c3bf4943928e0422376c6010dd9244e2548325064e05e461648f991ba1fa2479c3bf079617ea46ec0cd05e522f635486af04be2ff245dc1f7193122b60c784b515062e0412f8a6911e614845b3815f013a27b20a7c2a5029d1cb63968958914727f43c648898f761e1a0fec1fd1acd21ce62d85d50fb921c62cb87528d1f1a3c33487c91062218e2f2869290c30594080482f909a1f2c40f88490f77179447047b58cfa2fd22b3c5670ca107060de81c105891e8e0d68d730105171e1be859f0afd04160aa810487c3007419088a90b8e1b5c00e87d710b2221c35183210a2632142ef890b142a2dd4466817d0baa1a3434986670cd212fc4f683e11779171e00e87f5003a22a43da87a30cae1f5c08182a517ce177c466868d05ce198433482c70d7e171c41547b58f46007445487d70f6a346c45147b58f6a27f441547b58d0235523d1c01d10211d3e17388cc8e5b03344cc46db8bde2a3a338c6490d8d18a625a8a388bd30ac456845c7817e21ca2e2c3d3097d10666ca87c882870ab416f85c70831007600f81431002007c0a185c5064600743e145c5803e050c40e457199aa15fa274c4910a21135e23f8a9484771f442fc823a828700740a1448d876200ec1d443939136029411043438cae023c44b86130d7d00760c0801c850312ac6d141438686050c246401d803a0c9a0a1c3430f4a0a0400f8142868700741c98aeb0726007c140831f0686195c25382a50192251c3a74393803e0a043648d09003a0e4c1928d9505121e8a1c9c01f05021b2468487a685030a041c987fe891b0074396439385021fc43f5801d07250b4618882c485030b4415282810f82032464b82b885030b4400e848d0f5a1ecc193832502fa0a046ca87a2891b0a9400e88cd01921232253c2a5196112364cc82b887b7151c5c242d190360b44403880d003a0c945ad8af085a30b4400e88351042209c1c9c327064a05f45784343803a0d0a168c01d05a10d0e475881485a31e9c46687c7049a036c682428184861094140401d803a007c40083430302007400f82d11b2a28da1a1c01d003e33b43e14323854a032464d82b885a3007400f881c8183166c2be40b587ee0fe4602408d88422c6a00ec01f016a108c00e831f01821fc43f5808d0ff2063c1a1832d04be2c6c3d28b751a36365c4f686f70f8a091c16884e909e219c42d987eb0fe2362457b84cd18761a7c3fd85cb0a76218c5a68bb717721b6a168c25f0686108c602851d0a3e302c686849f160219c429f863b05a231aa046c0b5003a03043f286570fe2007c18f82e70d921b0427381430f4a108c6f0818116ea3014485825f021a250c1c8808c84eb16845f840c1889e0b9c13a80c106462c7c19682891b2a2cc2191c01f0cae0c7c36486c109ce2aac48942878d7e1a742468d0f050e1a6a060c27505ce007c32b831f089e10e409c814306862dd41c989c509ce1b1c0608a2b09ae20ba143c5b9031509d614386c9191a108c40a8b1b0f4d03061538c9105ba332c06085c504ea0e040e482371b12062a17cc5c504ea185a143c01f063e322c521418b879a0be200ec0b5003a0b9c3ff82870cae0a941a183db16ee27140c5818f094d062e5ba84e7003a195c17384d703160c8c36344d7803a0ba45b14323864620d2253c32d05122a7a1edc2a5143d0e4e1528a3c850f007440d40b586420a1c05a87f710260e4c3dc8181065a36546444393803e0a940a188ad031e0cb41448aec82871b2468440b5803e) (ReplayFast.packedGroup 6 0x2abe2a58587055e19420bcc2eb02f20c9a3bcc77905bd2a8e1978579153f03d41614a938c0a166c1be8c2313f52a2e19982df024e15e24ffc1ff13fd2a1e3038dc294ff2a8c1624a79866e09ac0b280ab011d093614e86c482db003c118824d02d929de2bc833294db086c10c8051007128ae215858d0ca1135e6a38ca28007000c26b48b9800622e2453c003114d045e00181168173000c05c47a380061e8a4f7c003145500ce00180328727000c1c9434380060d0a496c00312590d6600183588d4b000c35249ad800626b24ddc0031b01247e001891e8d67000c3594991800635ca285c0030a151df6001877c92d3000c4f7476780061d9a4aec00313210b2e00182ca929f000c6594949800625a2482c00312911cae001872a8df3000c37c46538006194a463c00316d122f6001894e90af000c42b486f800621ba38bc0030e2d202600188088693000c1a4434f80060d3a1e3c003078d227e001895c8793000c1e4434d80060d321dec0030779226e0018904912f000c44f488f8006226a420c003112d20ee001888e901f000c42047938006203a3bcc0030f25023e001808e8af3000c4dd44a783f2129a1c0c4f316a6147215bc46908b504f604187490cea1dac08fc0030eee2a7432b8b688107000c19080150eb21a8c04183bd078e0f2453b88c6802b00543c6813d056d005609e87490ed600740818b710eaa06044568327020e005417380e9023e29b41638776856f1d245368380827b0adc001801d0ed60ef41e383c916e21d540c08b37064e041c41d82e701d204f43bb42b78ed61e343bc875b003a1d742bc8015115a0ada3bcc76b003a1c7419f8b710eaa06044858107064e097c07683dc8703000c00e875d069a0d3c3b5838110462a745b486750e922cdc15bc0df0ea9047e08f87590ee200743ae8a79153a038a08fc749023e000c36686490c860ef41e383c910761dbc18080e30d8206a428388bc823f000c324834f06921de453c80e3056e047c3c686690d1a27a42e585750ea529e606f876a8ef3000c3a486cd01ca06a419e8779066d29de28984750b6a0f32536c6570eed299632e8a2d01ee11bc6c749fb86fa167c3028bf701d227ec60940ff81fe11822bcc00306960d342338c4f0e92144c1e486a5093a16d4541878c88a315e458742f98af211420fec57905f1015e0fe805694b32a7c02b4a3b94f2015a515ca2b00ad1ed63da8056940715e454549ff95c2015a4fcc57916490d0e1a18056925b24b402b415982b2015a4f8ccc300ad277e6e680568b7715e42dd49ad99de015a243c48700ad2606625805692f7339c02b49779302015a4b9cd2d00ad256e2bc8c7e92af369c02b49519696015a49fcc6900ad24be6c18056923f321c02b491194b2015a359c6b300ad243e4878056920f31e402b4027804e015a46dcd7700ad23466628056918b2abc02b42018402015a43ec87d00ad1df668a80568ef732fc02b47739406015a3b6cd5700ad1a5634a80568ed331bc02b44938926015a1ffc3ff00ad100620080568ecf24fc02b4763935a015a3b0c5791a251d7e53b80568b1f163c02b470797c2015a357cc6300ad196e4bd80568cb31c1c02b465392a2015a30dcb3b00ad185e5d580568c2b2aec02b4613960e015a308ca8700ad16c64ef80568b5b27fc02b42038406015a0fcc1f900ad0e161c280568b57184c02b45a98c22015a2a5c54b00ad07fe0ff80568b23194c02b458d8cb2015a2c5c5ab00ad16262d680568b0f196c02b45858b52015a2c1c5790ed115262bc8616840b15e410245438b22015a253c58b00ad0f9e2c4805687bf163402b438b8b0e015a1c4c5790c290ce62bc88d0838715e430d41b58b06015a0c8c58500ad022e2bc81c2810f152402b40858a86015a03ec579071500e62bc85b0806f15e41c44035852e0ce2006c5d70c49002e1738ad680071d84005865b00ae00dc01c82c305ce000c32b8b150ef9002e3af84a70ec1000e3b08087010a01f401c80370ec6022c3b080370072021403e80870ec62dcc3be800d0006002c32d865d0ee6231417382fb0ee206443bd8035156e005201ac77b00ae0034001800b07be1d540da8103006a0f9c3ae41b5801a06d21efc1390a26198c3b987670eda007c54186ad0d56271c27a860b07bd06463be800d0016000c3b880570c7a19044ab87550322236c26c89070c0a1abc46684e70e7a256c6c4891083231df4006800b00061dc4043808500fa064448f892e92af1df4006800b00061dc44ab80830369255e00688db006a06d651a8a64806b00d401b84750369236e00680030016231e00f875c918b29b43b04045808a2aca45fc6810d7e1b0445f8a7f05ba0b6c15a805c917f003c159805d05bd22f64dd83389173014c07b87df129a35ca453c67b13f226ac6b948958b961a4a434c2fb055a0b723cec4ad0f39061e2068c5512ae13bc259851f030e05ec5b088bd0c55219633a8d3e908f175c6574629831218a2419c1e51ac9045e6b9811712991ff623b886480af015c3fe481996c222f431347df88e22a4a3e7c2fb1a8d1efe0238c9c8f3b175c62e44a18cce128434542ff8c7e33f217ec2a712620bfc4f8884705f91de618589ba8eeb12ec4bb475781221052124c4af1491015e02b8818846f0924134823680af0a943df805710660bec3ba863d1262)) (q (ReplayFast.packedGroup 6 0x221c1db83b5076601e403b807506ce2e4421d8b9706a2268205ac9590fe101861fa806110ea1ecc3f840618b0a0edc1da83b300f201dc03a80b500c216341c285ad03f2114c23682b7113a1854281845b086210cc1a6869516cd02d600680b5110d0fee024845307f61b3404b43fb8fe220fc024824510ea1b4c1db807500f201dc1d983b5001a221c05a8061003a1e441b38b9107f60fdc359859b0b0207cc49442458fe2003444383b7076a0ecc03c807700ea09145c887b383d2169c44043f586ce2242006c7f10092226400683f907ea146c25a80df0f650d9e024889907f60fd42eb8b62812f270444e400d901a012444c8097001a224204bc097101a1fc447888750f6a249c1b3888a924f01240b7c8990a0605ba478c7f103d222061fd83f707ea2ecc1cb8a4f0c491f4e24484910899025e0248899012e2204445880d07f60fd431285cb0bbe1f4c1b38b529103224402488990bae2e5c406c80d0b422242406c59b0fe21ed42d388748f6b07a42d8471d8b0a02144db40978092226404b865502df2cc444e40978fe2119c21583b7076a0ecc03c807700ea240c0b78097006e1ed45c883c506d2133c2628b6701c203342a2871d0552077c47885bd0ae91ed60248899001b0fec1fa800c812f05bc3f8846708560e1443a82b7113a1ed41a880968f6b113407080cd099e131438e8b6705521ed215bc049138108061c282b682df166c2d3838510e9025e1fb83f5072d0126024845302de025c44e86750caa1b2428186c10d7a09ec4fc869a812f080441f845302de1fc404b88870856134423389470d4908063f884530d9e0804406482789aa1a82406c4530d9e05bc44e8915135e140c5b985b9124d114e22987910fe2251c1db83b5076601e403b807507ea203438e80cd0192221c1248bac901b1fc41db83b5076601e403b807501c2036c4438bad095e2e72229c7f1128e03141d6c0d50e3905be024888b02de0d9e1fc83f708a505be2cd804982de227433a804910ea0d9c0b7889d0cea012443a86c91686172c59d869e86cf2d2c34d424587ee0fd4440416f848a05bc15c87f0848b1fc4152880c82df012443a816f0b4a1fc41fd83f503c21f4c2ed86248403261c2e58b6d0d3505be1db83b5076601e403b807517221fc40f487f107f20fec354866f1262209a024c7f102de1624024416f8b0e2032024c20111160124122888714c220fc1fc83f701c2033406c80830f220aa42a5816f0b6a37b4328420194c220fc0248245110e2bb41c2842b01b21e4407080cd164a080400a424594c2025c41f404994c220fc5ba8887003a1e44024847104890126530883f16ea221c00e8791113a0edc1da83b300f201dc03a8b7916ee0aac154871d009202d4030838508b618541d6850906ce2d9a5bbc89d16ea221c5bc86750ca202144488a6116ee20fa5bcca61107e0edc1da83b300f201dc03a864f016a01841c284310c2a2d9c5b4889116ef16841fd8bf111be1f4a5bac0d9113a1e445ba86c916e12dd6530816f107d2bb623b847302de1e42530ca6115da2db459d869c95db29845768b6d16e71a7468784c716cd2bb653086770d36172c5768b9696e316d45b2c4d10d3929863f886cf16762982576c7f1076e0ed41d9807900ee01d42d08b91147e07a44a3808505562bac38e4a6186422d944c385cb16da1a7a4c3c3b7076a0ecc03c807700ea0fe41fd86a9172e19bc2d088271b8a2e4240ccb9710311f6e2eb8aec8287261c0a1416582ce0592126c1ab049916d623985b48f4702043d1451389a2298223dc51308f511fe289847e8367144c0d944e38a26138a270c51309c111f6289847c8dab144c36a46d78a261b5a20fc513083d1076289841c8a1f144c287450d8a261432299c5330fb514b629687da8a6314c43ed452f8a5e1f6a295c52b0fb514d629a87da835b06b43ed41b183621f6a0cdc19b0fb506760ce87da89ff13fc3ed44c7898e1f6a262c4c50fb506be0d787da88cf119c3ed446f88de1f6a236c46d0fb511e623c87da8a5314a43ed45278a4e1f6a20dc41b0fb5148e29187da8a0b14143ed45078a0e1f6a280c5010fb5140e28187da899f133c3ed44d589aa1f6a20bc4170fb5134e26987da8347068c3ed41a7834e1f6a26cc4d90fb5149629287da88eb11d43ed44d189a21f6a364c6c90fb51b3636687da835306a43ed46cf8d9e1f6a239c4730fb52db61fc83fb0cc219d4354889c96d317cc30d4b6780260044004871c96c7168431245b58c8e19dc33c85b487bf16341c283de96a7079451d4b4b8b962d0e2d38b96967712745ce4b3187f20fec65b445388a618d4598435988ee0d62599c01f110d2cc61fb83fb0af5284e14c8291011d25ae4c881fb142625320b2c16502c625aa592c58d070a3052501c2ad0622195c501483b91ea20ec6bc4b1f81e2266a129ca0d04a52c3e1588d34961b28441738a34960f161c669473b8bca250220ac3d106be1cec20a4aed8b421a3431785590ab61a4c6a6885f004212ec6d74aeb8b5e282a45bc2a5090d205615682d086b3014c1ac81d903d6031c44f47f98a8e0d3a3edc8150ff236544ac82a51aa61f6c6ac88b7016e176c64a8486930719ec63b82fb13e60cdc14a895c8b6b16d44c144938b0e07fc468842f09252b862f689d49577076465d4ab7912e1e4a559c9910231) (ReplayFast.packedGroup 6 0x67c3fe892d80fa217a495c42f06990c7e00e8439159a0c7a493c1ad083614ca491c4750a5d052e3c3877f146e052a48bc9a30f29146e1c7851a92270a544c8490f83d62baa486c0850add241606c80e1121923c606680e10779238e337899f0f721ab427586ab0bfe0bd43d68ad703fe2d3c30184c107062bd42c78bfb0f6122760b487c31102227432e85870f72270c27781f31126271244ec8e3138607cc44e48e383fe22765e987a491031b3c440484f87fa1d1a32fc0cd0cbd20de0ff8b06903b0aac63e40ff8c9e0aac07f44d780a62212249c2fb09ae27ca243c5af12cd0c8e2c381ff11a20d9c2c58493120e05c4217826f14261abc65640b99002022e69787a1103a022c6ca83231489022e676884f103a022c4648837017218f4498898b016e326a05cc81d054a0bec69789f310d2328c0fd80b881171f0c427881d054a34bc54c8d5312b2251c4558bd5063e02f405b8487113a2cbc45a865d0ca216ec04586d98d3e0f0436c489d925622063d9872e906f220441b48998cba225c5548948910319a4440881d054a2c4c4f488c284d709ac102489186fa14e41ab857b17b2294230ec4050c3a306a445c7df01ee1e8c3f948879a9e20da440c9fd0fc50d0e1a18ab690eb033c061874890cb134434c4343855e0ac43a442038b220d0c047864904060b1242fc77b01e2254241fc59f06fa15ea413c1650fe9146628c8324901f0f041ba8cba82cb05946a98810901b0d9c40847cb898e135437f47af854a25fa341c4e7122e140a218c65d098e12242188aa108ca03dc23f423789aa1a620b2c165102108b61538335066e15e43d781630d060b6c4988947046d0596116882b0f960bec63b833702ca15e23e5c743190a08b441582a7114a16843eb85db0f9622ac31386051262121c3f8c0b718851f2e153831114062602289c539012216842ed89cd0ab218b40e681d1082a0e3c1c68aff007207cc053422d845a1f2c28947db8616203c2bc81b106791f2e39788110f67225c0d880028243048409186e08e5f0cd419b819d0af1144e11688430e5e2dbc3ca87430fae2c2c45583e1122a144a397c7430fae28a4397422d96de1d0c3eb822d0f6e1e5468d8843120a2042116c7950e861f5c50e8183108604e445285a10e861f5c42c89fd115208b4455891510ca26bc68785fb0db30f2c270422d91b2176c17a8b4f18ae126414586d9045a125a175c2eb17bd1e4618c85070d811e062ba864d147d1d1612c8251014209ce0b382728e873654408473f833a06c40474735922a24da261c4c307fe1cfa397cb6f0f2909ce139808e8dfb014410e43678b0e0d9a37dc66315ad1bde0fb8ad28deb17841fd45138a261a72027c04f112e34ca375c42d098a234a374c2a50b0e194204fc09f04310806273858d08560802373c723076d010e375804282c303b40b046dd925a27ba28cc32d02aa177c313851904ce0f721b8c5f11b9d006600c83d700bd0a8e36e83b4848b17fc1c5416f82de09141b881e90fd105be48a837102de07a4151400d801a1f6a0c3c00d030d146600685188dcb00345a443dd801a0f72371c00d12251b8600688e28dbf003461846d9801a364a359c00d17f90d1e006834682ff00340bf4695801a1bea30ac00d0dc90a3e006828e8adb003461444fb801a30b2272c00d17fd04960068124897f003436f4499801a2c2224bc00d1245116e00684be88a700345a6443b801a2e521dcc00d07710ffe00686d887fb003437043fb801a1bf21fcc00d0e690fde00686e685c3003417043f5801a1bda03dc00d00f50fb600686f4876f003439743b5801a1b8a1d9c00d10bd0d9600686e8848b0d94122438592f607fc50c838686cf07fc4874245848a0dc448a86790cee198431e86490c8a004400980330ada162c1058ad705ce0b144ce4365876624541b881eb03b20ef4330863d0c920d942c585af06cd0d961228385122a19d4330863d0c8a15b41a883ed06ca1fbc2d3840d072e0dec1ff8cf10e4e139c5dd87e4876707a41b843858d9e209a122c3710cf209121b8ca330cf21914594856f0b1628cc33c867715ee1914594857506ca24541b886610c7a19241b3c7ef0ec20b9c3f28a11058e2a4c1de80fb0fed0ade31e8649156d020e579801100260024041416f8cee19e41b9864502de15b42b9824583d22ca2071c13901c505be33b867906e619140b7857514822ca20b7c1eb03b2082c0f4863d0c921dac05b82c90fc902d620d83a8812f12441fe4079892e126432840778f0200743e5407583d224ca030c607050618aa024c4fd001a1d143a187210dfa0dfc376400d88a60fdc1fc800d110e13ec024816f00c2091443a4061876e0ed41d9807900ee01d41b38b91012e20fc15b889d00c21fc40068887003a1e440298385016a11b41fd804903d216bc494822304d6081406882a90a8e2e3c2b983650736139429542b7801a2cca04bc46d07f601241d682b7101e025a15bc3fb08da012444c82b7113a195436086610cfa19fc5b384170e3614aa1c2c46d0fe20fec0068887054a197452d83850f22007441f83ad1292225c0fd8bd2875b106c0d88532870b1fc432e80f712ca0eb205ac46d016a1fc402489c1113a195422d8433129d02d62368049016a116c32a8096816b02d4236845d07f6192c2108ac30a5e1274030859b001a))))) (q (q (q (ReplayFast.packedGroup 6 0x85a10ac20b041a11d44a58991044207cc4b080c7004e067c3ad83c707921ccc28682cb01d2142c183865713521524338420d8416031c013819f129626442be8c5101d215e44c782210e661d6c0f982ca8417009c0cf807d018e252c4c8847713a6314444f8579131d01c601381990b2608541058563117216bc03e802f0b8611dc0638071075210142be80e9041a09f41b183890eb6366c3a443898332073401381d507120b9c17d83a3077a176c3f183e98c0a262a1dec8c3162a20c21d1c9cd136a230a1c4c1ab06650d8e44b841f077a0fa45318a10841b009c45c807d08ee0ea406381af0836105c44b820d0a52298c50883c9078e0f3213ec3070cae0b0c50880f507920f1c1de8891079a1b2c06984e280e3031c23b85af1172066410582150b260d4401986f907460d8c0df81d5071201c41838b7c80e322e40138199039a01c40d58991056e225c13e85ff05ba24e446188af106209363378b2c80e3034c038824d05810e2601381af18a2112c06985350a5a01c43668511049a0f2c44b808f071209f22e1c1990ac622e42d7802f0416228445285c30332073401389cd18ea176c45487d7114e0754415875d02d203c44558cd70585170e0cc8563035e08440788c430fe9158e0cc820b004e170c43a86a70332009c2b1875c90eb009c15880f1058626a417382fb1156171e58a882a8b87009c01b81990416085448d80c710ea170c2e383c70e920c1c32b80390586334c0f280f510461cf444886cb1145224632b830715820cec28681ae8b8721d40638027006e246c2e181991122158c3ad4891804e066410589fa90eb009c0cc86a783d600e22e1c19910f2031c2e3873303d6170a2e3c19903b2170e01c80268afb2534559456383b200e2104c1990412013444b82c28ac3256c3e144d78b3610c223dc37d176a35442e3858102ba18bc30382d707ee048c67a44318c0a2b5c317857c8423014c23c8118833306641088002842f375c3a44211922625aa106c33b18a215e20ccc0270332083410b81fb1322135c03e81f70862084423d88b489af03dc6ba889888f726a436686cb183e03c4459875b12da035c4504211841a085c0fd8199132210c4108847b1352135c08c42118862009c106821703f626440fb81f303320e342cf82cb01d226a408c8ac9009a08443a488970f26031c4558cfb1122230a218c21703f615843518027041a085c0fd899103ee07cc0cc81191592014c0268211112e1e4c2188733018e33ec2e144318d4e158c106821703f626440cc887502323144218487580a6013444c887a8ac71a8c013820d042e07ec4c881f703e606641c6856302322b240268211112e22643c9875b0c7e031c573877c8ac7085c0fd8561932211ee07a8431857e29da20ec04d0583225c19942179546085c10c420d822e009c160846f0d9a11e423a86cf041a0ccc173889705f6013410c822303ee164c14a832f083a083c43c8a931155107637d8874841f23ec1078c130f850cbe45a8b151059083e47d8db8841b0b04367847508f21b342378199004e15e414e8aa3065e03d43c981f3041e083431f841d1afe33ea20ec0270b861df451386a711850b060cc802711920b0414e8aa3153622640fb847b01ae142a160c027119200dc08b81990666225c1828307009a1b4410c822303ee0b0401c816f083a231c05e86510ac2158c4d980c708f610c4532441d806200ac435841d07d60fa44d9450b806e246c28548c9804e22e403e847700a60664464827f053a2a8c54d81f303ee083c48f88b51142361c2cd86050f7226c42578a20923f009c458c59b1161232623b88b900a6009c08b8333188e086418385930b5e07cc0fb877d11631cec443c8ab10ea221a3bec77d1169221e59787c28efb270c457473b89de22c2353ca93004d194e367820c8a17031c28545c390fe270c442450b8eb61ccc51887488687122428642cb86fa171c31a8456841b34cc4d482c30da207cc23a88ab115221e445086630d4e2b5a0ccc20d033208644b582bb06650a564648883152622ca0ccc20d055e0ac415286490c861934013857905960664182820f18a20d0c28585730529142e01886f8852b2e6c14a844381ae1daa14ac2950af20a5c13f80e700621fec3e287f50f4a110c39d86cb0ffd110e2cd850b0d821afc03e85070bfe26c423d43438c860b2c10782a50c9a0d0c018857310020a9432182cb03e6009c4e187fa8687190c165820f03e60a7415782b10c9a009c37c83430ae618146388752841b190c10b820d0595085e026889712d60cca013c1ff123e009c10c804d112e044446d4027923e110c0268217004e194a221c94f010207340ff858712a2260450082c905ce0c1c078897f03aa152c52c85ff0c320f2c2dc85c3133a110c3be859310be20dc4a4892f188a221a497c98b1191110e2c3892f08861a7a4cec437155d262e3558a070cde2fb24bfc1ff12a228044c083070b0e0b24078894f010200bc4bf49878ffe175c2ad497f87920d3c30c876c92a3253c03f864f05620abc4a880f711b60c1c0178c67078e29924a8c2af056219344a7808103fe161c3b68951060e186401783c892a3253c0d5891f0665253e48f889711b6043c1994949918220c44fe87dc87c725ec42f83670ef6241c4c08387009a09ec1f14933835a066c04747fd80a6) (q (ReplayFast.packedGroup 6 0x2b600280f711b60b0c0f98d330cba17a44ec809b12ca03cc29c85970afe0dec15e84e7015a00144ec819f0fe903ce07980051a6619344ec8471081e243c3fd40f38136001407b88db13b2067c1618d330cba17a44b28037057a139c3fa80ad9b3e24643d2409b800a197407b8965004e03cc3b880cf01ae1eac42180ad107a059c237817f004e026a0bfc027000a197407b896501e61dc406787ab01ae210c0b3846f095e02b441e803702fe11942738c3882ff009c237808d0f55059e01380050cba03dc4b280f30ee202b406b8843019e1eac023811902fe336c0b381fb03fe023c01b81ad011a28b20bfc0f71a66236c3278037145902b6018802f008e03dc01387df08e202b44248c9f0b5e239c44780ab076233441f5841f033502b602387df006221f4238802f01ee14e40568d330586193c0f98a2d06f63672056c04719b6223c0b381f303f6088c0478593015a0ea41bd857e81e70014013865d01ee0ac450c84330bd207cc0ff817f00a61f7c238888b0fe6223c07986b9015a0dec4dc85af0446159c1d8417f804e0014063884301861eac50c81ff03e6197421982b101ee20f401b8a2d08ca11bc27384af0b3625b44268a25109205bc32885370afe146c49a409b8ef636a2007cb9b0f49001600788af041e05fc00281f7055e165c29c809b0fb20d440cc41158a961684106400582fe045432b8005161e00c41a4400582fe003c45781ff0a7200141a885950333176c2ac400582fe003c08a86570fb206641588b1f161e2a6c14c80050412081a002c005018e0de2103c3c107de019c129419982fe0d24018817f801e22bc0cc803b0b260454013884504161f6464485db041e00e402982071536084c04881f3071a14e442e8c710afe156431686010c0e0dfc30e83d10e4a1ca423b847907f60fdc0bf88a1093e13b2109c1150cae2c3c0cc800f041e00e4029803b15360b243fb8515043202bc08983a8841f009c10587d9108a003c45781990b26045432b81ff161e081c10689ad0fed08363b685ff17e1082e08a8657041607fc587809b0c9a0abc02b875b15ba210404780f511b5026e08a8657161e026c54d817115ba22ec3ad420b8332003c08a803900a61fdc3d788bb18c106661038198841307843fb41998332045454d804d00661fda103c2a50fed003e007811500a6217c03e85af0b360824111827f04160db437c820715360a643ec420b875615dc2028aee841307a43fb4207822a195c0298027108a16bc4c2836d0df21d6c078874f058d003e103882d022a195c0cc800f055e07dc0ec8547013630fc0b88ad3193208e43ec85bf0412228469384450ae908261e08007087227f41ba8abb116506660cc875b018a1fda103c1150cae0c4458f8a110eb6066606a87f6822f327c0578ca6822b22d43fb8027108a036400f88a08137011c02681170eb501c603880c50fdd01c603888850332026c08a82070e660abc0fb85c51536087c1688299007220943e88ad313a20f041ba89fd1976220a103c0d50fdd070e1488b86813701c44428199022a026a0ccc047009a1ccc08bc2af153504560e681150e6607640ea887f148e1f4208ac1e70fdd026e08a81f70135045603888850cae086410f803901ae1ccc1578ad315360b4414c89d1078216fc6938853171501c6013883d003e21e4038809b81ae1cca038c027107a007c43c819f10f61814428859b168a209447287d1119a0a2417782f10c560cb431383d5013617443598dda806707dc0eb821e805b07ec04740278332009c1098209022a1072013c199004e081c106802d117203dc32e8a01143200dc2be82c312ca193c232802f08de0c1c1e3850e805b081c106857900e20664016857d01d203c40198117005e0f1c3ad84231a8a29543a4878d0d96224208bc207041a15e4110819903ae07640ea8071005a15f407885930872009c0e6810f154e0ccc3e782e7060e0ef41f48800806700cc08b81af0005045e103820d0af208840cc81d703b2164c01381cd0d9e1fec29c89868067066401681af005e15f4078802700fa081c106857900e20734019875b022e1d4c2ae87330752106c160411780e2066401780f101d2081c10685790442009c2d78a910e6500b6103820d0af208842c98071004e066408b802d056203c4587894d058626a431f863d01860b9c17d81c3042e11e401c81e50ad608d42e4820b052a083c197420b8d9e082a10bc207022e00b407882c305f60b9c15889a900e210e4013832f139e221a08bc19903ae076408b8207041a15e41108027007211e419982e7060e0bec19789cf100100b608b8207041a15e411080270332085c16081eb005a0e9401c4217840e044c01382c305ce0c1c17d8749162a208a10aca470f8900b6016886a840f081c18382e7033200bc0fb81f3004e085c10a80c5011621c4218421585f60c1c1738215004d085e17d830705ce066401381e9042b200458a87e684171a6426a84c70021081e0cc81fb1322081c199407180e2252c4c882150416085c3ae82b101e204644d482b704fa0b0a15bc8ab004e0b9c17d85c684fb066410381f31352009c699833b114222c41088652842f00bc0cc420b842a0664017820a842b06640de898f0af208361828a9e8417083423a820b018e009c0cf819907921d6c10a829d040e114415b8aa312c6) (ReplayFast.packedGroup 6 0x14dc29c85ff03fe1db2023c06f001e040c01e8acd1002195c3fd80571536210432482b1055e1afc360876b0a0e011c047820303f609bc10c81cd03c60852037c00f020600f456688010fea1fec02b86c90ffe16842eb806f021e2a6c15688e10fcd043e2eb8005089e013414c809b1a2215640e6853903fe086204dc04d06a20d5c3f7847908361232037c00f007a040c566880100ae1fec2d087f50d921ffc2eb87eb0f8a21cc14489fd0d1a1094121862d0fce18bc1fd82ad0ab21ce454d83570ead00f60078057000a113c06b80c70ed600f403780f51176026c087811502ea1fec2cb853900fa1f1423a80390bb6306a0bac41b00710456007810f013600f406b80c70ed601bc07a88bb0f8a07dc21c87fb00ae088413f8512821f00f406b80c70ed601bc07a88bb0f8a07dc00787fb000a113c2c38114815317fc13a409b80de03d406b80c70ed607dc002844f011e026c2c3854b0ed209ec3b6409b80ae001400787fb007a035c063876b00de03d422782af15362004047809b188a1ffc2688593021e07dc23a80a90f2609b410c81cd02ea0d44226864709d21a7c29685cb080a26d20bac95f0ff502a602b800f0ff600f406b80c70ed601bc07a82af153620040478c450ffe13440fb84750c7e298c1a880a9043209a40e540a9839a257a037c03d01ae031c3b581f7055e015c23a800f0ff6059c08c87f3058624fc0cd82730c7e22ec0e587c5039a291a01ec0d7018e1dac15781b7001e1fec3f58005007a014c02681110fde2a6c49f88010a7216641be846309ea2bfc2bd83990c1a182c1aa802d83ea1c541fc400f801e00b406b87f4805b00b400780d700de16bc3f78005001e011c42f837d0b26015c3f587f50846007c0cc8dad0dda0574053c74116aa022e1fd817280df0014007804710be113c03e81eb00ae087c0f981fb00de023c0b3811708ea1fbc3fa859d06fa15c2037c00f008e07ac10f81fb10be015c03f80d700621fd42bb801f13f220042838206801f003c002844f020601bc3fa87fd070e1fbc549897a801f015c00288010cae022c0f981f703fe1dac15880f1163e2a6c16387e7012206b40b3800f05ce084423a87ef0b361fd4211837d188211ea045c8010cae2c3c3b582af12ca07642a380a7187e2a6c1688ad30b5e02a202bc005089e022c07480f102ea015c3fe83870fde25ec16581f319e2200432b80d70ed60abc0ec8547187e2a6c1688ad3015305fc11c85bf0782349c4298574814f0abc0ec80a71535015e0028057100213bc04580e908aa2c9c31887e7165a1ab415682e70c0a260204dc1fb000a113c4df821f04420734509826d0f8a291c2c3876d0c9a260202bc175011603c432b820900ae195c3fd808b009a026c0ff865b02fe07343e285a10bb6156c5f885370bfe0f9a04dc7fb000a05d404580f1089e01f404d87ef149a07cc0bf8c070f89026e026847713a60ebc3b581f70151015e32b8175011603d4078805700a6035c069876b0f4a284445d8189013508264208a110885081e32b88410ce22a6a02bc7ef000a195c3fd808b01ea113c60380390f8a07fc0bf808f1536193402b417f81ea03c40268add11761daa0bac7f5011603c40ba817f057e08241038da082ff05d4040810301161fd4002802d159a20043fd80e902fe03c40138a110ed616844e284e7152e1b5c33a86c70bfe2fc43e28add03e631c40ff42098f8a022c002802d0ff603a4173819e840f05d4026808b0fea001401687fb01d205fc07a8a1111760b9c3e2819f8b42176c1448c090a2e27120bac10301161fd4002802d159a2004074817f01ea03c4047884103f628440ba876a805b03d407880e9000a113c0cc80530b5e217c4c2807d0ed607ac08b802d043d066622783870fde2a444bd417f8fea195c6a2880082eb001402387f5011603a42278103159a1fec4008657187e193432480570b2e271427386c70bfe09bc5f8821903c61f12045c08b12a6003c0ba87f5095e001452187f482eb022c4a98174815b33743d2408b811607dc002800f015a2cbc3fa4175818e110a07bc6370c5e0b5a061c2d30c660b62056c0c7011607dc221408b800a022c18683170159022e04580f70ed62c3c32b80c7018503de0028965127e195c061880101ee0c3c047804d0f46046423b8a310fdd03de00280ad91ae2002045c08b1082001c007818915ba026e4ca87c48117035c06140058206001407b865d013605d4238846b011600dc0ff8a05159a200400280f70cba05d4238808b006e07fc502896514320d2c04d80ad05ce03cc4208add019e1e944f287c4811700140ba846b02fe031404d808b01871fd400f8800811705fc00280ad018a030c07b865d033211940ba846b0d6e209c04587a482ff001407b865d02ea11ac4b2817f0eba022c5cd8754811703cc257809b000a007c07b865d0332119404586831001022e341808a8333001432784330cba03dc4b28647118e05fe06a80cf01e602b41738ca1013505d6056817502ee35bc04d4175815a001407b81191592014c026840f140207ec0ff8175011d03ce05680050cba03dc23780f3081e28040fd81ff02ce1fcc047821102eb05d401b8abe82cf01340d6811881e7001423780ad0cba03dc5648cdb035a0aec3f940ad800a197407b8d330c9e02b4237840f08be2b2428281ad19a1))) (q (q (ReplayFast.packedGroup 6 0x8f42fe445f8be201da22ec5ef00ed116611e85fa846308c403b4297852e01da14fc23d053d08e611e823884ab095403b425784ae01da035c06b00ed019e033807688af17dc03b44438bf201da128c25100ed096612c8076886717d403b41e383c601da0eac1d500ed07b60f6807683c3078403b429b853601da218c27b0a9110a632689ac883b0a9461f440f97ae01da1bcc37900ed08be117807686b316bc1ac424f849e01da200c65d055e28440fb8899060a014464c43ff800a20121f9c3ff0e9a17aa1f4c66b1749046605b811887cf153403b43d793b6147a09bc857026d0f5636683d487a3195c14343af8b9634ea198c785050f0e943c583af0f120f443ca81630f0e0fa41f983e7050e1e843378b4f05ea0cc43cd83d705ce225c698809108a60fd21ebc3310f360f5c3c7835712790a1e1d787890d960c1c143878287e70ebc3c48215074a166c1d7878902c61e1c3c5866f169e0bd43028727057a061419c8af506c618ac2f0828b15f90fa60e689590f050f9e2d385a10f1e083c3cd43d783fe1d9c4c087970c9a13bc3b685ff0d510f463c180cd12090ebe1d78782877b073437e43af874a365403b848f13490a1e1528675050d0e961d78077077a0f443d083d50f120a2469083bd07a21e8448a869b0d3a0e942dc86bf0cae1e121eac7db0e5d0ebe1de83d1122a1e8448e85f1075d0f460ed878911021e121e3c89706690ef636486cf0f420ec60ed8788841f01bc10743af8d3a0e9626384d51ad90e8e2e585df0aea07be0f7807683e307c42c28a0a85b311cc46941db83b62c2c3c1878713da24c40eb810883b701dc3c18d950f09072e0ed8076828b2d6403b413f8cba0b02049c42b085e24ac1c386af039500660c1810d028a04fc28e8521012600641eb848505b10e86268869e84c318b41308624857f1fd400e82be8733003c3f241e58b5e079462341dd83ba01da1c7c013001200441a54389803a1e6a1c2c54b069d0de60b7893686eb079403b436d8bbe189a1b1caf50c490ce629f8cb486630d9c2c381ff120e29fa197c7fb0b4a1fba187c425109e2d7a076c0ed10310c361c281ff08010b461be86ed189a13c416842f9803a1e0a0ccc1990c4d0b6637983f885af251c32f42d38a720d5c1ad861482d305a43e0866913d21ef20b4c7bd0f4e1e944a389591a7205a444080cd0f861edc44e85a105ce225c04888e2842b05a405c4163910205a401382ad13060bec41b867b074221a44f9821519460b5c0b18bdb07820f2c2f68b390a8a127427082d313aa158467887a104d2221216bc02705f60ab433d89f3194607cc4348169106e0e8444082f906720b4c3be873b10010b4e17d82ad0cf627cc4c182150cba2b1c2f48079026d058e5ac829703ca33941f98937055a0bec4f982151b562ad41998163002204da14ac5a505290b461be8d5108b210a407684968593219433b867901062452160c46712050afe007878285770aec29042bd89d62fca15dc4830a3d0ade14589ca853307640e542958bb628ba126c60504990a462f08624842b085417d82ad151509f646787f484e72abc3f2420d8cba0832138cb3f0dc109be32280870d36343c2fd426d8c921a72134c1831471094e25a8a48848b1b3c26886770d39090e3678b70846b175c2d08ac4844711cc375421f86be006c0864213803a2b320dec547056619420cdc5cb0ad215941228624833315645db85390c1d01de03b87c6813b189c04e862480eb01d451d411582de1a7203bc7c503321f4410f80770b4a01d203bc11503321f4410f81cd033601dc44080750fc20d5c6884115843e01dc08a87e3060e195c0e087c5054a090c4d44115822a03a410f819b0f8a266407d8dbc822b06643e8821f039a066c08a82b1055e1cf453d81eb0fb9045603b81bd0d4606640cd8439058e0b2418282130fb2009c0ff847f006e0452109c1990fa228c40ff41bd83321f442c3865d14621f620ccc19b04461f6421182350426087c12982c3037a2c6c0cc4253843e1f1405b8998848700bc05b873c844708d4121821e842701dc111821f0426090e32e81c10bd200bc39e42138fb2084c10f81cd033601dc01787c5046a090c19b86cf0fc223ec5d08b9f0fba31d4488424380ee06c40ce8b2119a108d603b8223860e1f8c17d87c9044319bc1738ad700dd00f62118479010223b401e421f92b21f1210bca790669085643482ad06621cac13884928427009c03b406f83fe1624037409d813a0a3a107c58703fe241c162420d855e2cd2105c9811b660b12104c5390c0a30742ac838f0c49081e2338c00840710ac32082a501b2292c4b441cb8a8e121a03bc07703371f5c3e28947033501de3e28d2b00ed06b62eb89f515c5066e06680e10e79066659587c482e70df425c84571aa20fec076817282ff13244eb417589de19620b3c3b108d201f208ac46108ba1244287409f83ca027c672410f9946219a04dc4670db901be18288970af229d2031c0790935015e2f985ed0021011e1c38542807b023c60881ad016a04641bd8c20801f015c007804700de00f40318166807b015c007803d000a1fd421187fb08f231243f74063809a01fc45d8a13035a03c40bf876b03fe2ac40318175016101be3e28005089e015c00787fb007a1fd4023809b02062b3440086570b42176c227855917e2) (ReplayFast.packedGroup 6 0x87c0cc44a78972050c05c8a1d094d133632b81d5055e07dc2e281710ac9132e0e5875c894f1b24413414382861a1c35183210da6209a0a1c7f50286233425c41439152129c415867b05ce050c40844b98ad61fd2253c32105da23343fa84918a1a0792246c2ad02b1116e28180b8887f035406289470ea510963248a5c87570a5c12740018b4600042af8b410ad9059e0b383aa83bf151c0ef8966883b03c43a94417899a00f21fec42d0cf21ba21f3c2ad0ddd0f6e3318b2c83db132c01e402583da009401583d988c60a5c506824e870b19341c2802f05710f5627f8c5e87a7133c4f043cd8a56105c1e686fe837315040dc43a38ac621321a3c1ff0b0e2482191c9f1094e16341c3431f9092084c452430d893a1f2c52182a085af131c26a8af28543131c26a8c7284f30ab43f241e5900a007c40840df81be00f20d4c36904460f9a027c2a51596197402741a381a2290c257803c833f009c40d404f809e222a0cdc1a30079064e0c68095021905160b7814481a7034c01e416992f60e1c22780050619024e4bd858b03fe02142c388d113ba024a079c0270b0e02140ff858b06461dcc0798b0f0d5e2b9a092c47900a604920a9c4d3007903ce079844f08f2014c49689ba826f06a401ec03d0f6e0b5c3d2413386a22c140cd41318d9e219208fc2a9166904265f3807481670f6422d4067856a0b7416f822f026a04c4047848d0aca019c12c40738b3601ca045c4b908b60f4c68c407581b203340708015021101ce144851880b30a5c0f2403d811600f402c84910f5500f63e1807307aa1eac00e877f00ea1ea43d2803d01aa152c08f407580e61e9404587c1007a19a447089e90b9601d43de407381161f0401e89fd0f5201cc00e87ab016604dc3e18591026504de045816b0f8104ce18086cd0a5102ce04582250f8101ce04587c1007a1eb43bf80b30f8601cc09987aa80e7177c144842515b230ac192832d182e0ff41dc81550e161d440c980730c1e33a2099c03d0b22022c3e089fd0f52177c1808529182e1b32059c08b0f8227f43d485df0f4a198c5d1868b0bda12943de85a10266157c2ad835d068e02cc04580590f561e9401e80d50eaa171c3d34133997a1e9208fc0c50ea9022e01e811f0f4e022c41b87aa808b04cc42b8565008a023a08fc7a901161eac01e87a70b0e009c0b4820f0619022e18f87a5003e1f0c00e877f0f4e0a9406282b901aa075c08f407f8d8e1b044fc85490db21b2201ec4910f56007c3e187a5011601fc3e086c90f4e12443d5801d0efe0a9432b831f08720354002841d153624cc062811f03ae17144b280af01d2044c299803d09ce357a045c4910f5600743bf87a70f4a007c3e1807f0f82035469580050cae0c7c062811f03ee28444b282e701d2067c3de89291b722a2201ec1370cae00f4045884104f21b0416184e7155504de32b8790824b3144045c03d011d01fe24887ab003a1dfc092801f182e1f0c47087a90f4e0ab40028a9b011601fc01e408b89221eac00f81250f5a1ec46dc8dad15121a4c346842502ba12dc332808a824b2b942ef87a5024a14dc31a85390f7a23b41d1412589221eac34481370f521e9425284b70b9600743bf8bb9024a18e41508153087e005c1a8835d0f7a07bc2ba80c517160d3a0a9c7a50efe129425b85cb0f5a1b842e987bd03de035421f80c507b61d52092c4910f5600743bf87ad02a618ec092842305ce1ee44ec87a6826f12443d5801f0f8600743bf87a706221a043d28955018a141406a87af026d124624885c90f82271c2f544918b961e942e487c10bbe175c3de894509220aac3aa802f00621e022f6c945018a03543aa45eb8f860f561ea85c912da1f022e4c7a50b92354c3d345c982d21ea40b187a68b8f0bec3b443e783ba0f9a2bfc1d903f2087227ec15d09f903ae0758106889311242b94509800a204a17fc47714fa142417f45638f3e0074454447b8f1e007443c4477802615fa034c2df08ee158c03482dd024e11ea2e1c5f309aa25e21b5c36b08e6134422642038b0e0a941018aaf12d10d2e1a5873288e32b6c2ba434d83de10cc2ba434b86960d342e1875b08e228b43bb45c381b21d740688b2f0ea916761528a9d01aa1e122ccc2970679165640288110b2700743c2438987122292169c35d05a515fe0088009002a1d622a2c0d902110e261c48848880319dc2a243ef87de0fc42264077880201da0f2c1e500ed027e04f8076847b08f4479426f847a09ba0e1c1c300ed15f6672807686e30dc403b457b9b0a01da2b8c73500ed15ae3a180768ad31d1403b43e1847a0f820b6c16d00ed159e11e8c848acb284c03b4563907601da2b0cb5300ed15764628076808b011403b454d92e601da2a5c75f00ed0bf611e82fc8a8b33e403b4035806a01da29ac83300ed14a611e88be8a3708f43474517917601da28ac23d105d144e36d807680d301a403b4511847a2d5a18ec31d00ed071e0e380768a1b365403b43c3878601da285cb1100ed1416567807689e32b7403b44ed941e01da275ca6b00ed13a646f807689c708f4656449f917a01da249c92500ed12465898076891f1cc403b448d91de01da242c9c900ed11fe38b807688f7202403b447791ea01da237cabd00ed11ae4d5807688c724ec03b406580ca01da125c24b00ed0a4e149807688c3)) (q (ReplayFast.packedGroup 6 0x3ac50d811b017e04d4601820107d21f342a5876b002e000429e855906aa125c4f5816084030b9c24687e481af0c843f38b3701ad07b619085c30fce0bb45a38b37064e23a427383b102ee1344491415986420a24196818101af1f9400783b0818f16a42e280c70642084c2da84d108e61fec2d080d71a760e8406785cb010610b40bf83510ab214dc29c81ed0fc9035e23988d504ea17fc2c488cd05ce1f9415685870c2e07fc0ac858f17821db2063c0c716161f9a063c213064216d426882010fd61f9c3fb82ed168e2d145a783e909ce13d427b80c703b61f3424b87e5079e0e84041842d18be0dac557876a818f031c06b876b064a09fc02985890a9908063f38b47168a08022e2c2130b5217140ed818f0b920ca619487e68b93063c1908a150b8f14642e145c58b520e621d0c67708be0e822e1c67b019e36345e285ab88be020a2d4c58d0425168e28280748b23143440d458d928e01d22c2c44b197115fe0ed857b803a00a22b7c45b073a1402160c45b073a0b02118c39b046115a61528a8088ef00241c7801300220d3c2a1430986160c2404743e788ee2bca1f2c0850dd10ebe1cd830709fd016e2f384b300b60d541f2431b825e27ca13bc1a1067907b62c383e6838f0dd4285851315ee071c264831c838f0dd4285851315ee1a140e380930fc9071e3ff83750a16144c57b87eb0cc610b4342860515ae0bc417786a907ba139c0f68568838b00a43f58073051228a43ff862709ba0eba0dfc321038e0c7428c84d082e307240df81c5058a05c413b831a8a2f072c3f4411181b21fa207ac0f50222145a0d6c84906ae06b2187c42b08ce0e7422d830f113515a6097849a8acf037449543ef8b96177c1ba856e85c7032c06e877084630c4426941fd862202e40fe82dc82db08c40b6812f05c500b62ee802c81730d9c18880b886ef10ac1f783768ac717fc27385008a8f137434e452d8bfe1332058c4e709fd00f601e80510836019405841e383aa078c3b8452b80d60962294c959128e00bc3b880b7116d138606d80c90ee110c6280843109fd06ce2ed8a5082e70df43768172827304e40d941a782721382072c13901c9039e09c80e680db04e4036403d834e00f226cc4d90079065e0cb803c80cb019401e40dd81ba00f206dc0db0079051e0a3803c829b053401e41a5834a00f20d0c1a10079137626e803c8197032c01e40c9819200f2068c0d1007901ae035803c89bf137c01e412f825e00f20a4c149007904a6094803c824f049c01e412d825a00f2095c12b0079146635186d48a1f1a8c368431b8d460c6a283c6a30a1d140e351861881731b1c05c45018d7a02e227fc6c10171134e35f80b8899b1b0c05c44b98a0e02e2253c6cd0171122e2d480b886270c4c05c4315862a02e2185c30b01710c2618480b8862f0c5c05c4319863202e222ec5ab01710c0618080b8860f0c1c05c44358d6e02e21f6c6bb01710c4618880b887c31ac405c43d18d9602e21dfc59101710eae33f80b8873f19f405c439d8caa02e21cdc65701710d9e34080b8861f11a4484430d96ba0c3a053c6350c29027e5ae80a680870a5c04f401b8036010a07fc64301fd0bfe2e8888c85971a143b242bf83c20eaa0b6c2b302d907c604281f0853f11e4493427d911e15a203fc4c700fd092e0f588e6847319742f4421d854a2602109c2130051085e014884283b3134418641998d3a2d9434d845f0619050e28080b8822f115c22e847681e702e41e88784819f136c2bd40ab8d9202e204bc2a517a6085c163407f8d9e19e434e4067857e1f92014c811012e00a43ca818f142a017628687f4805300a415287f48053025c190805d104e050c05c86570052066454d806705ce01fc05588e91b2200f2055ca9b009a30fc26681f703b2261456985af0472203c36b407f833200a404b81430172195c54d806705ce23a4034c0cf0079019e002844f00fa0b1450882c703e603a4078806680bb050c05c865700520664156831100ba1e5458f8793142e001403e8815133628440f980e900cf1d74165811710f101760148321012e06640a180b9015603cc02e86d7104d01761ba8311055a1a0432b843300ce01a416f846b00ba01fa079cd1b012d02ae04b827f1701028e1ba82ad04621bda04bc1430172209c36488a90fea00a442c80730ad500a60cc80290b0a02140a180b90b22243c05180ab0dfe025c4f8821d0eb902ae0cc8143017216a440640a3833200a40a180b916d2186c22b83e10f2a014c42f8810812f050c05c8591033203cc38385a90052021448785850c220fb419083bf049621bc3288097086a122c357875d147615cc2a5839d073e0e6c230857f053e028c0558cff0a5a287401e424b828602e42c8819901e61c1c2d48029010a243c2c28611043a1abc3ae8a3b0ae60e7c2bf881118ce2b4c11c824a843b0fb40cc8085028602e42c884350ca20ac440840f383fe2042014c8110332162c253887907da050c05c832106ce07fc4bd80f30bfe16a41c385a70052159c13e88cd0c4e1b242e182e70b960bfa014c58b010a0dd42ae8a3b15ce00a42e58ba70439129e43c8143017216440cc858b081a169c309828906ea15740998a3a87db050c05c88270d6220340ccc8a5097206642d0827d91520a2442c85188333129c13e803c80f70fb403d871f0ea2) (ReplayFast.packedGroup 6 0x76c22d839b0fd20a940be851483b71454156831106ce07564f181da82e30e6c0ea40bf900a0e6c0d682730fd20a9428a81db02e202fc0be429b8b720f320f6cadf0bca2bec16a8a09151e1a2c1ae81cf0cce1b820d6c111042e09cc005829b100a0e6c00281ad109a24542ed8d03107a1fa413c81ed1ad614045f28430835b085c0058839035a0e3400680d10fd106b60d6883c853709cc055884d0fd20344149c4bb150909e6211805308f2139c602845506f603a410885271095066648a819884e7095c3f4426b97ce03343b842578a1a20120eac1fb03a902fe22d80be8463353c3c3422f9042125a116c4bd0bc507b61cd850109fe0a7c22e8319011d075e25d8a5e82e30e6c1b38161062205c417241a7922a069a0e0c3a50f3d055e06e815681e303c404741a781562d920cec4d90d3905b61ab8af082c30d9c118403f86ce00fa0abc367007e04ac3b5410180060c1c25380270736067439f81fb129a0b1421282b1075e116c080410b855a333408581a5053a0cca0a7c39b094e04dc183833b0af212e427f84cd0c920e7c2288980828f0c44237414185ce1212078c22f028e0b6a05ac33d066e0c2c23f40af89b202ac54a400b80161fea017c177034a065c08380e919a100a60178028807f0acc0b64029888614aa005c029109200fc460800b1102205a019c67b1b760bf46c6400b801600ca012c45f0049002e0148849007e230405a80af114a10fc3cd81831472290c529887f115e205c4ac802f01ca1d9c0a7800b042902d625780b4807f00fc21f879a807f00a44248817054a050401f80af114a12ec0d385df12e220c417d88fb115e19742478ccd0e7d00fe01f88170282058401488490382129c33182e715ae075c2278a7107d207840ff88b701e2118c074815711ed075e0818911192507060b080291092050409b848482c300a44248141026e00fc253881702c20ccc13f821d0363166c302836c82c300a442482fb02c1069e0148849007e050455c84a680df01bc10e4141902e256440b82a5005221240178141060e0e6c16381c1016e1d4a0a0c03f0d0e143a093c3070439042e3bc8127011d025e449810a807f05040148849102e225c04b8663007e000c53381a4828305040b08029045a212204bc0291092025c40b4141807e00a44248141034e0c041848831053629a40d2833c834f00a44248335066e0a4c23f895d032e29a441882a706ce0b7a04bc3070736025a0a0c03f00522124331881714ce04f624f8197034a11fc1e34113834a023a078c0f1114a2e8c186403f807e205a078c0cd057203841548752816b2294057c0cd128e03843a9404d83622fba01fc02910921cbc01487b3109100ee14e8308807308f40d3403380660aa46494033857203240eb4029828204f40f680290066230425d851b102e0c840f68389054e0c7c1cd831103b6284407880d50ea500ce40b832103da0c7c1c482a50736035412b81ed00520c841c480050846113c06a831f0736245418c8317011e013413580ab126600fc06281d70ea625940fb8033022603a410c803b016a02bc01c853308520fb44ef426b827a0b9c4f2814084af0b1c508841c83db050409e80d903d9091e188821c84030b9c27f41ed94521e6a0edc39b06220b1a0ebc1e703ae1d4a0eac317058905f61b3831101720b740b8c511058904f6190813c82c327f4418415986ce0c5409a40c786ce0c4c0634141864205041c480d5018a072c3a94141839601d209ec0d101be0e2209ac12705bd04b61cf84fe82470c1c1cd84d28177193458b80ba8237206c1cd8a1100e903ae1b385a281770aac57c405b880e016a058c45b09fd005e190801d042e005c154807480bf16e422c40178c9203ac00b869d002e0c8413c87e701d6007410b86490c86127426884dd031e28d459b851d05ce02c200bc12d0642046c13c87e701d61fac00e82170176060451a8b3718a605e417480ab065a0fd43f288d9048e1bc4158876b002e017c09a849d09b6132429081410012188c31081230b660d8a09ac12d04f20c843f380bb146a1f94158876b002e0ba4629817907ee1d2c0758b370156060400e82170c9e040c201812f071a0d94086412f8fde11f4206844f07ad02ee0968321003a085c05d80dd0ed504b615787e4823703ac190801d042e0a243f2890b05620abc06e813c81d703ac67187e4821f0ad4159876a81d709e4190801d0ffe1f9c0758b5b05d21fac1ee80dd042d03ae190801d042e28d406e40d7810a0efc486846109160e7c1c5856f070d031e11782dc800f001c613826b0f7d020e15681fb021e3332035c9470d6900062d487ff0b52031c10983210002137406b87e71616020c34f86490c7a2e0c03580dd01961dac0ea87e502e2095a041c0d70fce2d1c273800106422c2c5a2821309ba117c2218b83010610b424d812d01ba09cc3b540d78426000426e8321065e1fbc3fd867b0a8e1a7c28c85cb01ae046c3fb80d305122cf446a82750c121fac0ed8ae90812104407589eb0402153c36f411b88ce0dda06bc67b0426137434f85470642033c06b842d025e2f2c292885481d70fa4144827515d20cac304840902fa1f5206bc0cf0b550006190832f0fde1fac3fd821302b207b428c84d101ae19ec69d83a1019e172c0418481085a2f2c23a84670a4a076c3fb849b0302)))) (q (q (q (ReplayFast.packedGroup 6 0x1410a87e48033002c002800d004e006402280670042206a033c005001a0f4448a869b0d3a251c1f880d5007203341e48458808b001401dc0270fc9006600c80d301a21ffc3ce87f4803306841e88337007609da002c00d0016001400c804500ce20f40468079122a1fa4512807b042d023641e840d0016176c2d288390a7227340e7805b0ab2294415b86250c5a098410b8601048204443c48183057615b424b811d0275019e0228019000a0034005806700f333dc426406780ce245403c82170fd201ee101880480f32c643c48067095e060c5978d41020e211427380e9011a1d8a033c38d107202f400dc5390b42176c0c189cd039e156446c82b700ce006c086406785a62c6a022c019000a287400640218bca32ba00cc0190fd2001400580210a522012010c5a10bb614e42ad81cd003b2564402401980320084022858d042e00740794045801a0064005800500ce10e403885db05121e0c0c78ae9081a104c205832b04ea099c119807a8043002c002800d003200840228d1b0f3d011602285db01be0412022cd1b0f0500860068005109a1fa406f88390016168410b84ad03d900660848b18800b09cc002800d001602c40ab80190a1a07840a487848033055c3f2891500ce062446c8783002e1fac21c85a1019e01143f388e902f20cb4629825f076a0fdc391874b003216cc2e68bb716820f9c1a8802106be05fc1c6812e80330fe42518018808b0e6c18881470a0a11ac16f83e7092a01e405c81fd036a0644022415782060e642ce84e8816309cc00680050016168408480b10253143404c40b1922a019c26e80cf0f061a7c34e87e5002e063c2e5845f0736062c21680b10ca2156c0e68015020e07dc0e480e902520b3421a88548293005c15c4129825205242b2824e824b11f45e5410f8a1a1fa2063c49d0a4102f658c8788816b07fc58781e313fd00161398005003a085c05a87ff01be206c1cd8b0d00e902d6139800d0016001400e8217031e005c2eb88ad0b421b5c06f87eb11c21f9c1b3803f02b202f40638565024a0e6c0b08147021e15243f780b503fe16241de4125801a002c0928c75040a073453641258fd616842eb83bf021e1fbc05a858900a223f2087c40d1816158c3124005821e00143cf80d90ffd001610b800d021e1e7c13980671036068c002410f84e60034005810f024a10e43c18847122d04962eb8104821f211c084c0d10731041660b8216809301243b140399a1e1a6c01c869c81970e6c14340158196037400a40b5894228242af855b096214ec373821e808f192c2158046816314dc29c83bf0ca1017e34d8d0f00bd01c62d0800a801b003425380710e5d02be1ce80b0815325040b24071801a0c24253804c80d3129c0d780b4807b119c22d830f158614ba006c03d034e00f4057800d0b1a1ffa006c07100d200f400580af03022854054800c81670e6c08440a9830227a419686310cce19a43328285051a297c11a822d064e12741a8834107f60b9c10383f501d6057c0ad8ddc801b06041968a3504be12a462d87eb0bae16846a6823507ba0ecc4fb83b900420034082870d0ea20e541c881d30c4a06e43074071807a10e4054800b0b4201c2054c0af00d2005c005803d01be175c3f288e10fce0d9c188815705bd01c62f2868d0cce218c2ea84f901662bc2006c23506820032034c03d015e01a42c6878280d302bc1cc80d9007b02bc01e8915015602a4034839d08b61d3c27f4069807a002c2d080a9015e0a242ed8217003a0e9405589150a1218b45f884050bfe0e64034827908f214cc60c84cc80d3108c034839b0a02139c4e280e9116e354403840a9807a02bc10b801d074a043c002844f0151043e0578217007a007453983a4815302ac0cc4069944e202a01ec0af042e0074005803d00d21e0c054839d08b6164c152801d038205f444440a9815e01a40058217003a07043c18593054a27a433086690f0e0c440ea4069807a085c054844f000a01a440d40a9801602bc03481250736003c15281710152043c44140a9871a0d5c1c3829503fe2c3c21480a90a85049661787e480d302bc005812500d2003c152817113d2043c3348071048e2092092c1250fc901a62d0816c807b002c0578217003a01a40e085d71a06238423d87870b260c4415681d706ce04d405e8565007901a603480050336003c1528171021e289c441419b801e04960eb80d080d301a440d410f9266049400240bf881e20d2034c1d701a201a205ec159018e023a034c5d711c21f9c68187ef017a01a408740bd833605640638565011e019420d86c4815f002c1398805015e02f4055884d0bca25040ed8216817b20141cd81ad04e602f421c80bf122a1344432823d0366116c233856f05360dda0d9c7e901c209aa05ec0af100a0e6c139800b042e075c4268915017a116c2b784ff04f60c6404787e903661a642dc89f908b207fc1f58a190a620bcc052888f043106ce402800b015e085c0eb884d122a02f43f4856f093a0b5c2e08d070ad102f60058273035a2014057821703ae213448a839b0fd221141528171053e1a6411e81b3107a02f427f8501063227e4047858903fe106c1c98530817b0a941cd8be709ce0a9c2dd8651017a10da153caab116d06ce15281b303fe2c8a14fcd6b1089076e46e87e8815f02bc0d6880504e6) (ReplayFast.packedGroup 6 0xbe002802f00b601ac01088a880d7028402d802f11022042017c0b9005e028400c806b001603b451180a701861b3c03f80870802135452182a1071e11b4274888101fd029e44186cf00fe08ec05340ed81420064035849d010e030e00c859100d5029e0f0829709d609f419e40878d9e021a035c0b90ffe029c050402f818600bc050801900d5030e0508019097601ae01381af00d6206a05cc0050eea002a050c00500b6084c3f4805b000a0064248407583961512035c6cf0b31016e002800b00b63114000405b806601ac02d87e880d7006403a806b0d9e1344043c26d09d101d63ff86cf09a22f145bf86a08043198c01040338066002a037c7e705da1fa202dc019019a038428b8770808f0ca43f4404580ea1dc201ccc6d113100864f4800a803300640104033988a0012010c0210066011c05c806b115100ce01980390d9e011c010800b0bb6251c6818165048a134435088f108b100e600585db0042011c681894700e2103431285ff008a00e40668385017a0ff40ff8587040623c433b84768073002c2ed8021008e340c02280bd12b21fc445b4033808e001400080390065011600280710016176c1044039800a002c03880210002176c0238b03087234a40e689590b2900ce10b88dd000a000440240218072008402380331106206c0378045001614e4002860500e2176c4e681cf13861564313862519be07d41ad828b0e2500ce0238039004201c4002800b0bb61b3c440872f100e323c05e82e70066200c33780a1045219cc62c835d06b6048437080f717710136367804d128e06bc06280d5105208443994039800a000441e88050072011c152800500b608740ff8587164616241ef858f010e09ec281405b808e002c2ed8b51139900e600280011606011a010c04700b6002c2ed894700f6008405e82a512b2073401c89cd116e02dc1a3403992b2079c0e68947139a22dc3b38038817b251c4088049819a03843bb40218016176c4a3807b0092008464782a512b2073406489cd068d01264a3800b0bb600846478959039a079c06489cd0ece1cca010c0710016176c00284f9167e0adc0108b1b095e18c431a842718b20e042ad835d16c2073c37080490b6d01ee01389bc80b7011c0028001100a0a9458183b100b623e410b405b8016176c0388005056e000441c8b3f0042016c42284ef01da351202dc047054a0014000883d1072002c227865d04160b9c1f483b70e420dfc60e8589116e07fc07d858f05e609ec2714047800a000403d87e90ffe029c3f5838d000a01c400585db081a309415b82610c5a189413f85ff0c0602e43fa87e5004e07fc2c38837008e1f9c17a80bd079e016c1aa84dd072e04942278382817b2bf442d8c350a3d02e600585db1a050116002800b00e2176c3028539139a189c022862480f7001400087e90ffe01ec053c8810fc901ee3f7807b000a01c400585db0fd61ffc3f28163004e1f9c3c1866f05ea2d3c15b83b50e22029c0e781d103ea270c3b38b010fee12fc50f40a7800a01c400585db139a156c2c487670b0e14dc31a81750fed0286002800b0a760bfa03dc00500021fa2024c22704560a8a022c55903a20a2c20a403981f61cca015c9c70009008625585e70e11006600289750015003612c8251014200ac09c806d01ca02241e088ca800b0084006800b108e003401080050032002c2eb8c1701be032406d84ca800b00840068005096a00be52f800a800b001400c8039005e1f9201cc021001a002c423802100320014005803900920a5c1188301008a0cca024cd4f0342034c4158301090901161808197034a03c201cc00b00421e740064021808a00e4006800b00d622a403d879f004201c45128883095e060c4368107165e3504074815d1166139c58d8281167e108402440a583c20a5c275833d06020c2413e80a1014a0afc2df83d8811b072c4be407b801a00640228039000a01ac45481e1052e002c43680d101aa0314257878d036e2894038888300f624d41ae835b014e10f201cc019000a00340058071007202340c183d10802245434e849d0d36172c6878d4110ee28e42908405017215ac5e28013001200441c789a70b3213ac1a48309088e02941d440b983062cbc16a8b3f020e04341ae861f09f902361e880b0807300e4198864309d101ee2c48c46808b01143ff405f891210c201cc3d10b3213ac0d5830880430064002802100721e7c40d802f860e00bc2424039800a067c010c005003208541e889150d361a7420b83708033002c01c805f000a006403d800d0042049c40d405f800a006403d8127191d00e603d8019077e001400683d1122a1a6c34e83f104de017c22c84d30a020c2c1a1881d011a00e451582a901c20f22011c1970225006e01388108033002c05c807b0032003405e80210bb6165c3cf886d0306006c4e6840d004607340e7805b1262302c15d82b70c4a18b413088350c0208fc090849702be030a05ec00d0016001403d80b90bb630343dd8c170132037c03c882a816302c414e85790612065c19b40b1866a02c419e40b9922a001403d83d11a1e1a6c005800d003211642cb869d093a172c04680391286060c27c8a39003502c60d28308811b251c06480db079101ee002800d001601143ff80210f761f9c3f2807986020d9c1cd810a80cf12bc57d8270808b)) (q (ReplayFast.packedGroup 6 0x3341a440458276043c225869e80331a14090400b803203f4005403d81c20112017c0b907ce00f40174045819a011207ec007022e03f42c48159024a0784495817511e216f423040078b0e049a000c007000105f63fc8000817702ec000417587ca00020b7c9e7000105b60df800082d30f4c0004161841a0002051c0a3000105761f1800082b3077c0004093812600020abc4710001052e0d4800082930d34000414786ea00020a2cae10001016602c8000827710cc000413586f20002002c00507e504ce18e8000825f0b64000412b828a0002093c169000104960f8800080af015c0004115822a0002021c043000104860de8000823f0a64000411d8afa000208bc71d0001044e66c8000821f05bc000410d84460002085c487000104262b88000820f217c0004105921e0002081c359000103fe2c58000810b021400040fd8b62000207dc5ad000103de4bb800081e314d400040ef84960002076cad10001035e3828000818f371400040c39aa6000205eca57000102e61b98000816b0f1400040ad93aa000204dc4ed0001026666a8000812f2624000409592ce0002046cc9f000101d6655800080e3124c000406b97d60002033cb290001019651f800080c72774000405d8ae6000202dc1eb000100f622b8000806717cc000402f8aea0002015c577000100a60f4800080430da4000400f8b5e0002005c0190ffe00bc3f4800f0002002c2ef868d0cc2024a005c0010fd21e0c00b8587010a00840058029022e1582005c7e90f0622b4015800a80431fa451e8020805f009400c402b800216c40ee80a6804b00042c3820f02d100663f2801901b200043da8001010a162c4ee81e9199e07e42a2401980321ffc081802480530eac0a184c5085a018a012c001010a162c4ee81e90ae616c4667836f089207e422285850d49006600c87e5004a037c015802f00021ed4042858b13ba07a40148573070e0dbc06685850692026c01e83e1064500be00084b503d2225451d402b820600040f783bf010a162c4ee855d0a16144c1f383ab085a2f0c08f8348805300041df80850b1607a451d857307160dbc2458460804b1f94000866303d2240451d40218fce0004042858b13ba071c2b0854b0ed60efc16581168033026400c8021094e1f9401280010f6a02142c581e90ae60dbc06b4025894e0292010c02119ee0032010c001096a09a43f7836919ee157200cc001010a162c1f789c6801b00041e1894514d22fa2005c0010fde15842ae85a7081a04ca002c551000300040058019001a21643f580cd01c2072c19f4001800a0084000400b801a002c552800b005e001402d802b004a00cc40f824d07fd00960178005004a3194014402b80b6002c015802f000a009400c858707fe07fc05a844f107a255c0c3405b8056009c0054033805e00642e380048057002c06c87e48017003400580190fea1434032400b80ca002c3f480190a19002e017801900ca00cc0128183000a002c62b802b0e5a058c03887e711b20bd45a7808d090a016c4e1860503e6027421285cb0b9a1a7c57a80c680b7009401780190b0e07fc4c08a1105860ac443080fd0ed613c409c403380ea1e0a015c065000a00bc01280190e5a0652012c00d004a085c0178019000a00ac34384dd000214643f6402b8066009401580288067009402d8029800a00044264025801a009442c80df0fd50096006802500d6006402e4025800a002c033802f004a0064038868706420034014866f169e0bd4019860513261c9c15e809d0bb217345e88afd098602460c68a388067009400c8029059e00cc22f84430b9601ac2c3800500ce00bc03882f5169e0c840ff8091005e0064002809d051e17fc24c848108ed0246048818d012a225c04b4033804a137403580190d3e192433b829713020c0c0198896811b00bc00282e7112e34c40464029804a0064014806a814f037c056406b801a204406f87e480cb003405e87e48067019412a4025804a00cc40d4067803200340178005014e019c03580270f2a0a1c32e8797049a052a053c0670b0e01ac013828680d7019c012c0190049019e03380d30f09019e408800d800a006421c800d068a019c109810e80cf029c002800b005e168421c8213167e01ac2578183163624d443b8a5311b218e41ae838101da2d84355869504ca097c1318b3d0c4e019c2ab81ba80d70014005802f0b420064006806b00520bd43378b3f014e0a0406180ed082606340c9851f020e1b942aa84ef0e0602e2076c005001600bc2d082f5169e2cfc21c821300320a3c59e84968187002c002802f0b420a0417a8b4f0cde2cfc0538b4108a624f421d8af50e0206340c9851f020e154c27780b9977203ba014c029081e1062035c019001a009601780050a1e04f2006c0050872079440380a702060014017843900322cfc0358099095e060c43b8a5311b20e045b086ab05ce1f9414b81e1126213a41998a9d004a0032035c06b103500a63f382ad05f619ec2378a8d026a141418d812b08fe1dac0148af6814f006439b8185000a10e41098b19004e1cda050c0d50ede348a046c091098101ae0028663005e1c3c005405b8bae002a017c0a1006600bc02d88810ffd016e3f2802f800a016c109806b005e0064043c1cb09c101ae0028021003200bc03584d9010d01ae01780190119) (ReplayFast.packedGroup 6 0x1fd456b86a902be0ce45af8b550096213a022c10f08ce1344098842b0806019c1ea80e2804f009c3ff40438006008c3fb8007000604843ff8663000200dc393805109ce1fd42338d250fc9008e09287ff0046009e00385df0cc606c456b872715720a0c145815f09060fdc1b04023824a1ffc3318137000e00460a08ad6800b128c259849680071f9401387e5000a000c00880cb0306043c1e8839b060e13fc27380011b49000e00087e5004e001418387ff0fde1e0c206825300061f9c4fe8147052e0ccc0bb81a5004626340e187f501ba015201ac0070c0a0af42068c250c5601842f085d10516139424b8afd02aa302a004c28f000e097412f84d6800b00d400480070c0a0af42cd8db700021fbc2068c250c56001401d8782800b172c00087ef081a043c34382490d3e127426f84171872024457b84f3088216cc1a9849705060012004c035001201140cf86630bbe2b52004c04300110116004850f032a04f201ac7f5008a00d40038163021e00043f787e70b3e19bc2068cf1085605843b089b505ce172c11c876b00b6025a022c035004e010e287800700021ffc3f78783081a309412985df027900d600480351022001c00086050b36010c069880b100e103415e80448087001c087813b00c6033c14b8147023a025c128806d0b06010a022cc250c5601842f085d105162bf424b817b181500d60048035000e043c00087ef0f0609a46a58c24806b002440880070002024c2e58c25101500260ca850f01fa206c0038147052e18142cd83210df632dc17384f3006a008c12d809d0b96053412c400180020e34004804f009a0112027c009008a036406a80c516de251c02e804f03461d6a022c03b0011002e00383cb00bd0026000810f001604943678033008a01fc34d811300ae0024072404b96d60a42022c2430001002e03a800a8073011406680e102f9009632180648017000400580f3004a0004005801107a2043c0c187e5075e139c28e84af0fe900960038001001600441e8810f0fca0c1c091814508a2152419d8081011204e2008c3d10171002e003801100160c843fb84ef0b360934393862f0cd619b469e8dbf139e056c543869515ea3522008c00b0fca001c19086050b3636fc15e80830fee13bc126873b139e2cb469e826502b60bdc33583630dea1c62005c7e500ee001c302859b1b6e001c30282bd0b36197400081630fce088417a8b4f067208e450883630ed6172c07740018002004461780070016003c008802918da0c2400080c7106a02ec038804b1152009419c881b073600e40b882c71166023c074842302a2027c4e2400b800e000402588a9001600440078029018e20d4302866f15ae0b9c40d8099018207cc161816f016e0392025c07900231ffc000c0110002012c012806901b2177c00584a70151012e02c8010800300440008103002100060138007004a06bc23c800b001e014c00080e680230044025806b004a129c0b2800b09762a14038406b80960044012806b0015014600384bb0cc62b5c3938ab902be173c2ee805080d7001c33186fb0e4e05ac0af81e112b2204425d8ba31572173c028c8fb0619012e012804b0022002c3fa84bb094e25bc3f388fb06020d9c05787f680972a0c008800b09761fd2008c079000e021403e8025001602340358025099e129c239810d0042002c00780bd074e014402585230612133407180110b7202b2046c0250016198c38d806b825e192c217806a810b00940428aad01690216239842b02d2043425382c108b60e741d6838f061204b2035c10501c500960128085033d0096005808500d622cc0128079165e22a2042c025001600a40638959011901e608f80850c7e19143268968804b1ffc03c800b096a1f94542802480d701ac3ff8039103501ae03580ed00730a940078029007103b603580c7001602365348802810b00a4085406b80d601e64b687f480ef003c14b814700ee0234636876b05622262035c7e50016001c23480b50042003c03c80e300d6012c07683f1083e059a03cc23914b60c1418387d30a0d01660b58058801701d400587fe8037008423981530296159c226400b800e006c19087eb00f2002c3fa87e5029e198c2ef81b10e4e2b5c55c828b0506057c34a84a5096e0ce424b407981061f9200dc079004e01e400d8085044a206a042c05900f1006e069801a80f301e403ac0c300bb003c014807500ca193402e40798ffe02142568079012b25bc3f34083801e0a5c0a3821b18da07ec44b8023090901e63f2800385f601e404180230a1e000a042c00b1152021406380710bbe03da038c50d001e01d4038408580161fd2012c11f001e0a5c0a3808d04360254636834f03f618fc07c400b823e029a003c085004a002c04282a50b0e07fc00380fb1645002e042800b004b057402981068017009400580ff81fe085a012c025010900ce0878033046d039e08c80e6824f1b3c6c68dbb098e019a092c6cf021e0672090c6cf0269045e06d876e81ff0be43f440fd82d6206a07bc8e1182e20aa03ac065128e0aac03a83488173043c687810f02261a7420b8af6810b1f9407f8065128e00a41558075069203da031c4dd025500be1d5802e8017018c042800a8127043c26e869e810b043c0494045808a0522031c06300521f92031c7e501ee03fc0428063128e))) (q (q (ReplayFast.packedGroup 5 0x166c3f580031472103424e81330fce314c193832d05d60ba400282e10a7e1d1c16883d6801f00840074013801a002c25a88ad0c521e3c01086930b96051c007c00f0055002e3c1800700c61ffc0058003003600dc16084390fde1fdc3f5859f06fa1bb40458095001a000c01f801480171e0c000800d031e018c36b8003028e004c3f78c0b09ce1f941cd800b073e08044754013801a047c00a40118002052c01e400d80020044004400b800e000400184310c8a00ba001c0010762000c0058a290002002c1d88003001a0046014801c801b28a4004400b8002000c1d8800b0302003400880070af600e45a280be8023001c33186fb065a0bb417782f10d1a0a342e785dd0952103c117400d8002001c00183b1001606042bd87eb168a300c3f3816d0ffe0f7417886fa80170024000825680070004001802901be25640f24003800203fc00080070b36181400183b1087200245a281c50fcd002600087e880070004001857f010e1fa2001c0df000e00041d880630ffe198c001801b006e1fbc56b800900de1f9405180148013001c302859b1b6e198c35484e715ae10e4004813f0fee30cc1be883f0dda160404585410d220994016400980022012001c00700020ec403187ff0c0a0f6c3fb8009031e005c02380030fc90026000800700c61ffc30283db0fee10ac331859b0d5213cc27388050cba002c01b87ef08ca1034074862b00820022005c001023e0b8a001c65d0856035c053809b0032004a000c00301860004001894700f5000600680030002206c08783d10d3a044c6878b1d004a002a000c00d000600c425380350062000c00080c70f0d000600384a70022166c0018001006e012c41080b1014a2a142ef868d1a9a12ec318816502e6009a008c003002200d64fe80a4806300c420680350cd229a40224035800600d41298cf70f3100d602680028063010c5348010801b001c001800d1036201c000880b0b36031c03288030c9a2a74337803115ae03c401a82e70d9e1cba008c0030002031c412400d8022003400180c700a2200c40889fd03960122008c00d026e000c00889fd009b045c032404b818e000a006c663001a011425a8a8500060364050897116dd00363318045096a2a1433180030d0e01140f084e90a1e1934155800d01ca05940188156801b00340014045800603244a380290572037c06d864d14de0d240ab4043800600044a380c9178d00ee08981d880470b9c29640038006008c25381010fc9009e160882c8047008c00380010fde2a4c3f24011800e198c00840238006008c021803b000e181400087ef0b3e1fdc3f58003004e049c3f3866f008a) (ReplayFast.packedGroup 4 0xa000c697000100460628002801f0354001400b803e0002004c8ff0001001e25d8000800b000c1cc8008800300140008216800b002c00280068017036400140078006000408840058732000e000800b001a15ec00280030746032c2ca400580020014005821705260014007800d001615ec003859b0512177c50a832502aa0eea002c00b000200142868594801f0004005896d042d002e003800d0016003c0e0878b087201cc007800b000e00140088003006e0b0400680b30f09002e005800d0302285400380050072003c0088013000600dc160800d0166206a009c007001a002c0078003000a004451a82e7095206041968037058202cc075880302f225bc40384bd09f5003e006800b143a003c00280390f3e002c006800314d223a43c382e701d5003e005800d143a00340028039001622b40c48003064e0b9c08d400b81be001600080ff001e001c0058005001a000c3ff810f015621942cd82890b96019c19286270286008a007c007001a001421c87eb00e5002e00587ff001a00140018d1b01e5002e003800d00161e2c002843900e5002e0028d1b001900160008003000a002c3ff80ab006604ec164400b8f06003400581810fd60cb451a825f04660f72002c00b00261ffc09d8783000a1fbc0a3800e800b001c006818911b2)) (q (ReplayFast.packedGroup 2 0x1c542400180360014008800d0016000c08481cb001e02ac00080128007006c002840f001a0024005801d0736000c00c8964803b206c004c00b000a0044003896f0012353441086610dc6200c17382a5001e0e6c50888c6803704a40024003981e000a00cc0f50005005e6178002802b034400140138696) (ReplayFast.packedGroup 1 0x340058001000e0a244cb80030156043c19282e7015e00ec08a4003800e000400180170009001e00a80048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482383 : (runProg 6 (evenMask 217) (s2482383,get4 s2482383 0) p2482383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h27 h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h94 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482383 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4033 u26 26),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z958,(R u101 (R u71 Z1999 71) 101),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z321 71),Z4109,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1184,Z2276,(R u121 Z3144 121)⟩,⟨Z541,Z1583,Z2411,Z3424⟩,⟨Z770,(R Z1788 u3 3),(R (R Z2619 u59 59) u179 179),Z3941⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4051,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u84 Z1021 84) u92 92),Z2064,(R u56 Z2869 56)⟩,⟨⟨(R u71 Z362 71),Z4132,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1253 57),Z2332,(R (R Z3210 u94 94) u122 122)⟩,⟨Z605,Z1606,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3633⟩,⟨Z796,Z1849,(R u60 (R u56 Z2658 56) 60),Z3959⟩⟩,⟨⟨⟨Z159,Z4069,Z159,Z159⟩,Z1088,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z431 65),Z4156,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1385,Z2353,Z3260⟩,⟨(R (R Z676 u30 30) u142 142),(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3746⟩,⟨(R u65 Z845 65),(R u101 Z1892 101),(R u101 Z2738 101),Z3978⟩⟩,⟨⟨⟨Z284,Z4089,Z284,Z284⟩,(R u7 Z1139 7),Z2220,Z3105⟩,⟨(R u74 Z486 74),(R Z1497 u94 94),Z2377,Z3324⟩,⟨(R Z728 u143 143),Z1735,Z2568,(R Z3906 u27 27)⟩,⟨(R u84 Z901 84),(R u37 Z1914 37),(R u56 Z2769 56),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4037 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z999 84),(R u56 Z2023 56),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z330 71),Z4115,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1197 56),(R u101 Z2304 101),Z3166⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1588,Z2420,Z3469⟩,⟨Z774,Z1814,Z2642,Z3945⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1028,(R u57 Z2076 57),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z367 71),Z4138,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1270 121),Z2339,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z629,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2475,Z3651⟩,⟨Z800,Z1866,Z2676,Z3964⟩⟩,⟨⟨⟨Z182,Z4073,Z182,Z182⟩,Z1103,(R u74 Z2158 74),(R u121 Z2941 121)⟩,⟨⟨(R u74 Z472 74),Z4167,(R u74 Z472 74),(R u74 Z472 74)⟩,(R Z1391 u92 92),Z2361,Z3293⟩,⟨(R u74 Z683 74),(R u101 (R u65 Z1692 65) 101),(R u121 Z2525 121),Z3756⟩,⟨(R u65 Z856 65),(R u101 Z1899 101),Z2748,Z4001⟩⟩,⟨⟨⟨Z290,Z4093,Z290,Z290⟩,(R u71 Z1158 71),Z2251,(R u57 Z3112 57)⟩,⟨Z493,Z1555,Z2383,Z3351⟩,⟨(R u71 Z740 71),Z1752,Z2579,Z3914⟩,⟨(R u84 Z905 84),(R u101 Z1933 101),Z2773,(R Z4019 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4041 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z1006 84),(R u56 Z2030 56),Z2843⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,(R u84 Z1209 84),(R u101 Z2313 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u74 Z574 74),Z1592,Z2434,Z3501⟩,⟨Z778,Z1822,Z2646,Z3949⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4059,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1054,(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨Z386,Z4142,Z386,Z386⟩,(R u121 Z1277 121),Z2343,Z3239⟩,⟨Z637,Z1652,Z2485,Z3666⟩,⟨Z804,Z1870,(R (R Z2694 u120 120) u124 124),Z3968⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4079,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1124 u94 94),Z2188,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u74 Z478 74),Z1458,Z2367,(R (R Z3311 u120 120) u124 124)⟩,⟨Z705,Z1712,Z2541,Z3824⟩,⟨Z883,(R u37 Z1906 37),(R u56 Z2757 56),Z4005⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4101,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1167 71),Z2258,(R u57 Z3123 57)⟩,⟨Z522,Z1563,Z2389,Z3373⟩,⟨(R u71 Z748 71),Z1757,Z2590,Z3922⟩,⟨Z910,(R u101 Z1939 101),Z2788,(R Z4023 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4045 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u84 Z1017 84) u92 92),Z2052,(R Z2856 u120 120)⟩,⟨⟨(R u7 Z342 7),Z4128,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1220 84),(R u101 Z2322 101),(R Z3205 u122 122)⟩,⟨(R Z597 u92 92),Z1598,Z2450,Z3608⟩,⟨Z790,(R (R Z1842 u44 44) u164 164),Z2650,Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4065,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1073 u69 69),Z2117,(R u57 Z2928 57)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4148,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2347,Z3253⟩,⟨Z652,(R Z1656 u94 94),(R u57 Z2490 57),Z3690⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),(R u101 Z2729 101),Z3972⟩⟩,⟨⟨⟨Z264,Z4085,Z264,Z264⟩,(R Z1128 u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨(R u74 Z482 74),(R (R Z1471 u30 30) u157 157),Z2371,Z3318⟩,⟨(R u7 Z716 7),Z1728,(R (R Z2562 u58 58) u178 178),Z3896⟩,⟨(R u84 Z894 84),(R u37 Z1910 37),(R u56 Z2765 56),Z4009⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4105,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1174 71),Z2267,(R u121 Z3137 121)⟩,⟨Z531,(R Z1579 u27 27),Z2404,Z3385⟩,⟨Z761,Z1763,Z2594,Z3930⟩,⟨(R u84 Z947 84),(R u37 (R u7 Z1973 7) 37),Z2799,(R Z4027 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4034 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,(R u101 (R u71 Z2000 71) 101),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z322 71),Z4112,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u56 Z1186 56),(R u37 Z2278 37),(R u121 Z3149 121)⟩,⟨Z546,Z1584,Z2414,Z3425⟩,⟨Z771,(R Z1791 u3 3),Z2621,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4052,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R (R u84 Z1022 84) u92 92),(R u57 Z2067 57),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z363 71),Z4133,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1254 57),Z2333,Z3211⟩,⟨Z609,Z1614,Z2463,Z3635⟩,⟨Z797,Z1856,(R u56 Z2659 56),Z3961⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4070,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R (R Z1098 u30 30) u150 150),(R u74 Z2150 74),(R u121 Z2938 121)⟩,⟨⟨(R u74 Z467 74),Z4157,(R u74 Z467 74),(R u74 Z467 74)⟩,(R Z1388 u92 92),Z2354,Z3261⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3752⟩,⟨(R u65 Z847 65),(R u101 Z1895 101),(R u101 Z2740 101),Z3979⟩⟩,⟨⟨⟨Z285,Z4090,Z285,Z285⟩,(R u7 Z1143 7),Z2221,(R u57 Z3106 57)⟩,⟨(R u74 Z487 74),(R Z1498 u94 94),Z2379,Z3325⟩,⟨(R u71 Z733 71),Z1749,Z2570,Z3908⟩,⟨(R u84 Z902 84),(R u37 Z1915 37),Z2770,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4038 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1000 84),(R u56 Z2025 56),Z2817⟩,⟨⟨(R u71 Z331 71),Z4116,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 Z1198 56),(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1589,Z2427,Z3472⟩,⟨Z775,Z1817,Z2643,Z3946⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4056,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1030,(R u121 Z2093 121),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z368 71),Z4139,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1271 121),Z2340,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z631,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2482,Z3661⟩,⟨Z801,Z1867,(R u84 Z2677 84),Z3965⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4074,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1106,(R u74 Z2161 74),(R u121 Z2942 121)⟩,⟨(R u74 Z473 74),(R Z1392 u92 92),Z2362,Z3294⟩,⟨(R u74 Z685 74),(R u101 (R u65 Z1698 65) 101),(R u121 Z2529 121),Z3757⟩,⟨Z859,(R u101 Z1901 101),Z2753,Z4002⟩⟩,⟨⟨⟨Z293,Z4094,Z293,Z293⟩,(R u71 Z1161 71),Z2253,(R u57 Z3116 57)⟩,⟨Z497,Z1556,Z2385,Z3352⟩,⟨(R u71 Z742 71),Z1753,Z2580,Z3916⟩,⟨(R u84 Z906 84),(R u101 Z1934 101),Z2778,(R Z4020 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4042 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1008 84),(R u56 Z2031 56),Z2850⟩,⟨⟨(R u7 Z335 7),Z4121,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1210,(R u101 Z2316 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z576 74),Z1594,Z2435,Z3505⟩,⟨Z780,Z1830,Z2647,Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1058,(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨Z387,Z4145,Z387,Z387⟩,(R u121 Z1279 121),Z2344,Z3245⟩,⟨Z641,(R (R Z1653 u92 92) u94 94),Z2486,Z3668⟩,⟨Z806,(R u37 Z1873 37),Z2700,Z3969⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4080,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1125,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨(R u74 Z479 74),(R (R Z1468 u30 30) u157 157),Z2368,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u7 Z707 7),Z1723,Z2547,Z3854⟩,⟨(R (R Z885 u20 20) u26 26),(R u37 Z1907 37),Z2758,Z4006⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4102,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1169 71),Z2260,(R u57 Z3124 57)⟩,⟨Z523,Z1568,Z2392,Z3380⟩,⟨(R u71 Z749 71),Z1758,(R Z2591 u122 122),Z3924⟩,⟨Z917,(R u101 Z1940 101),Z2796,(R Z4024 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4048 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u84 Z1018 84) u92 92),Z2055,(R Z2857 u120 120)⟩,⟨⟨(R u7 Z343 7),Z4129,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1222,Z2325,(R (R Z3206 u94 94) u122 122)⟩,⟨Z599,Z1603,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩,⟨Z791,Z1845,(R u60 (R u56 Z2652 56) 60),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1075 u69 69),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4151,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1378,Z2348,Z3257⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R Z1657 u92 92),(R u57 Z2493 57),Z3691⟩,⟨(R Z833 u145 145),(R u101 Z1889 101),(R u101 Z2732 101),Z3973⟩⟩,⟨⟨⟨Z267,Z4086,Z267,Z267⟩,Z1129,Z2217,(R u121 Z3040 121)⟩,⟨(R u74 Z483 74),(R Z1494 u94 94),Z2372,Z3319⟩,⟨(R u7 Z722 7),Z1729,(R (R Z2563 u58 58) u178 178),Z3898⟩,⟨Z895,(R u37 Z1911 37),(R u56 Z2766 56),Z4010⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4106,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1175 71),(R Z2270 u124 124),(R u121 Z3138 121)⟩,⟨Z535,Z1580,Z2406,Z3386⟩,⟨Z762,Z1765,(R (R Z2615 u59 59) u179 179),Z3936⟩,⟨(R u84 Z948 84),(R u37 (R u7 Z1974 7) 37),(R Z2802 u120 120),(R Z4028 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4035 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,Z2011,(R u56 Z2811 56)⟩,⟨⟨(R u71 Z327 71),Z4113,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u56 Z1191 56),(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1585,Z2415,Z3427⟩,⟨Z772,Z1799,Z2633,(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4053,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1023,(R u57 Z2070 57),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z365 71),Z4134,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1265 121),Z2335,Z3227⟩,⟨(R Z621 u5 5),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2467,Z3644⟩,⟨Z798,Z1861,(R u60 Z2661 60),(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4071,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1100 u30 30) u150 150),(R u74 Z2152 74),(R u121 Z2939 121)⟩,⟨⟨(R u74 Z469 74),Z4160,(R u74 Z469 74),(R u74 Z469 74)⟩,(R Z1389 u92 92),Z2356,Z3262⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u37 (R u1 Z1677 1) 37),(R u121 Z2519 121),Z3753⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),(R u101 Z2742 101),(R Z3999 u26 26)⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,(R u7 Z1146 7),Z2222,(R u57 Z3110 57)⟩,⟨(R u74 Z488 74),Z1499,Z2380,Z3327⟩,⟨(R u71 Z736 71),Z1750,Z2573,Z3910⟩,⟨(R u84 Z903 84),(R Z1931 u166 166),Z2771,(R (R Z4017 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4039 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z1002 84),(R u56 Z2028 56),Z2824⟩,⟨⟨(R u71 Z332 71),Z4117,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u56 Z1202 56),(R u101 Z2310 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1590,Z2430,Z3491⟩,⟨Z776,Z1818,Z2644,Z3947⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4057,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1032,(R u121 Z2096 121),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z369 71),Z4140,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1274 121),Z2341,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z632,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2483,Z3663⟩,⟨Z802,Z1868,(R u84 Z2683 84),Z3966⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4077,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1121,(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨(R u74 Z476 74),Z1393,Z2365,Z3300⟩,⟨(R u74 Z689 74),(R u101 (R u65 Z1703 65) 101),(R u121 Z2532 121),Z3810⟩,⟨Z864,(R u101 (R Z1904 u69 69) 101),(R u56 Z2754 56),Z4003⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4099,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1163 71),Z2254,(R u57 Z3117 57)⟩,⟨Z500,Z1557,Z2386,Z3353⟩,⟨(R u71 Z745 71),Z1754,(R Z2588 u122 122),Z3919⟩,⟨Z907,(R u101 Z1936 101),Z2784,(R Z4021 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4043 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z1009 84),Z2033,(R Z2853 u120 120)⟩,⟨⟨(R u7 Z340 7),Z4122,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1213 84),(R u101 Z2317 101),Z3192⟩,⟨Z577,Z1595,Z2439,Z3506⟩,⟨Z785,Z1831,(R u56 Z2648 56),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1070 u69 69),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z398 1),Z4146,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1280 121),Z2345,Z3246⟩,⟨Z644,(R (R Z1654 u92 92) u94 94),Z2487,Z3670⟩,⟨Z808,(R u37 Z1879 37),(R u37 Z2710 37),Z3970⟩⟩,⟨⟨⟨Z189,Z4083,Z189,Z189⟩,(R Z1126 u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨(R u74 Z480 74),(R (R Z1469 u30 30) u157 157),Z2369,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u7 Z713 7),Z1724,Z2548,Z3866⟩,⟨(R u84 Z891 84),(R u37 Z1908 37),Z2762,Z4007⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4103,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1171 71),Z2262,(R u121 Z3132 121)⟩,⟨Z525,Z1569,Z2394,Z3382⟩,⟨(R u71 Z751 71),Z1760,(R Z2592 u122 122),Z3926⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u37 (R u7 Z1962 7) 37),Z2797,(R Z4025 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4049 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1019 84),(R Z2058 u120 120),(R u56 Z2862 56)⟩,⟨⟨(R u7 Z344 7),Z4130,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1225 84),Z2329,(R (R Z3207 u94 94) u122 122)⟩,⟨Z600,Z1604,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩,⟨Z794,Z1846,(R u56 Z2653 56),Z3955⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,Z1076,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4152,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1381,Z2349,Z3258⟩,⟨(R (R Z674 u10 10) u142 142),(R (R Z1658 u92 92) u94 94),(R u57 Z2497 57),Z3694⟩,⟨(R u65 Z840 65),(R u101 Z1890 101),(R u101 Z2734 101),Z3974⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4087,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1135 7),Z2218,(R u121 Z3041 121)⟩,⟨(R u74 Z484 74),(R Z1495 u94 94),Z2374,Z3321⟩,⟨(R u7 Z723 7),Z1732,(R (R Z2565 u58 58) u178 178),Z3902⟩,⟨Z897,(R u37 Z1912 37),(R u56 Z2767 56),Z4011⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4107,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1177,(R Z2274 u124 124),(R u121 Z3142 121)⟩,⟨Z538,Z1581,Z2408,Z3388⟩,⟨Z764,Z1773,(R (R Z2616 u59 59) u179 179),Z3938⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z1988 71) 101),(R Z2803 u120 120),(R Z4029 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4036 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z997 84),Z2022,(R u56 Z2813 56)⟩,⟨⟨(R u71 Z328 71),Z4114,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1196,(R Z2299 u173 173),Z3158⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1586,Z2418,Z3449⟩,⟨Z773,Z1813,Z2641,Z3944⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4054,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1027,(R u57 Z2074 57),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z366 71),Z4135,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1268 121),Z2336,Z3231⟩,⟨Z628,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2470,Z3645⟩,⟨Z799,Z1865,(R u60 (R u56 Z2664 56) 60),(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4072,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z1101 u30 30) u150 150),(R u74 Z2156 74),(R u121 Z2940 121)⟩,⟨⟨(R u74 Z470 74),Z4161,(R u74 Z470 74),(R u74 Z470 74)⟩,(R Z1390 u92 92),Z2358,Z3263⟩,⟨(R u74 Z679 74),(R u37 (R u1 Z1678 1) 37),(R u121 Z2523 121),Z3754⟩,⟨(R u65 Z853 65),(R u101 Z1898 101),(R u101 Z2745 101),(R Z4000 u27 27)⟩⟩,⟨⟨⟨Z289,Z4092,Z289,Z289⟩,(R u7 Z1149 7),Z2250,(R u57 Z3111 57)⟩,⟨(R u74 Z491 74),Z1553,Z2382,Z3328⟩,⟨(R u71 Z739 71),Z1751,Z2577,Z3913⟩,⟨(R u84 Z904 84),(R u101 Z1932 101),Z2772,(R Z4018 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4040 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1003 84),Z2029,Z2832⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4119,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1203 u20 20),(R u101 Z2311 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u74 Z573 74),Z1591,Z2432,Z3495⟩,⟨Z777,Z1819,Z2645,Z3948⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4058,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1051,(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z370 71),Z4141,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1276 121),Z2342,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z635,Z1641,Z2484,Z3665⟩,⟨Z803,Z1869,(R u84 Z2689 84),Z3967⟩⟩,⟨⟨⟨Z185,Z4078,Z185,Z185⟩,(R Z1123 u94 94),Z2170,(R u121 Z2944 121)⟩,⟨(R u74 Z477 74),Z1447,Z2366,Z3306⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1704 65) 101),Z2537,Z3823⟩,⟨Z871,Z1905,(R u56 Z2755 56),Z4004⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4100,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1165 71),Z2256,(R u57 Z3118 57)⟩,⟨(R (R Z519 u3 3) u27 27),Z1562,Z2388,Z3372⟩,⟨(R u71 Z746 71),Z1755,(R Z2589 u122 122),Z3920⟩,⟨Z908,(R u101 Z1937 101),Z2786,(R Z4022 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4044 u27 27),Z35,Z35⟩,(R u84 Z1012 84),Z2048,(R Z2855 u120 120)⟩,⟨⟨(R u7 Z341 7),Z4123,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1219 84),(R u101 Z2320 101),Z3198⟩,⟨Z579,Z1597,Z2444,Z3545⟩,⟨Z787,(R (R Z1839 u44 44) u164 164),(R u60 Z2649 60),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),Z2112,(R u57 Z2927 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4147,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u74 Z1322 74),Z2346,Z3247⟩,⟨(R Z647 u69 69),(R (R Z1655 u92 92) u94 94),Z2488,Z3689⟩,⟨Z811,(R u37 Z1880 37),(R Z2722 u181 181),Z3971⟩⟩,⟨⟨⟨Z247,Z4084,Z247,Z247⟩,(R Z1127 u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨(R u74 Z481 74),(R (R Z1470 u30 30) u157 157),Z2370,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 Z714 7),Z1726,Z2560,Z3868⟩,⟨(R u84 Z892 84),(R u37 Z1909 37),(R u56 Z2764 56),Z4008⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4104,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1172 71),Z2264,(R u121 Z3136 121)⟩,⟨Z529,(R Z1574 u27 27),Z2401,Z3384⟩,⟨Z758,Z1761,(R Z2593 u122 122),Z3928⟩,⟨(R u84 Z945 84),(R u37 (R u7 Z1971 7) 37),Z2798,(R Z4026 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4050,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u84 Z1020 84) u92 92),(R Z2061 u120 120),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z361 71),Z4131,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1232 u120 120),Z2330,(R (R Z3209 u94 94) u122 122)⟩,⟨Z602,Z1605,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨Z795,Z1848,(R u60 Z2655 60),Z3958⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,Z1077,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z424 65),Z4153,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1384,Z2351,Z3259⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1659,(R u57 Z2499 57),Z3742⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),(R u101 Z2736 101),Z3975⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4088,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1137 7),Z2219,(R Z3050 u124 124)⟩,⟨(R u74 Z485 74),(R Z1496 u94 94),Z2375,Z3322⟩,⟨(R u7 Z725 7),Z1734,(R (R Z2567 u58 58) u178 178),(R Z3904 u26 26)⟩,⟨Z899,(R u37 Z1913 37),(R u56 Z2768 56),Z4012⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4108,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,(R Z2275 u124 124),(R u121 Z3143 121)⟩,⟨Z540,Z1582,Z2409,Z3390⟩,⟨Z768,(R Z1787 u3 3),(R (R Z2618 u59 59) u179 179),Z3939⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z1997 71) 101),Z2806,(R Z4032 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482383 ok2482383)
