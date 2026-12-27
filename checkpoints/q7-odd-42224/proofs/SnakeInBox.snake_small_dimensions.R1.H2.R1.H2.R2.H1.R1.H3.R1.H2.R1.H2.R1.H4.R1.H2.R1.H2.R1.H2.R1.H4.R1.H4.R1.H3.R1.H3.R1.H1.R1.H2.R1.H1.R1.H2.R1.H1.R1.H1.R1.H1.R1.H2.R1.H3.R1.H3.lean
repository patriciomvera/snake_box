import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2353593 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 35738289045536) (lf 3211543) (lf 141839281831940)) (node (lf 46732801122323) (lf 1695943) (lf 13892780056) (lf 46732801122323)) (node (lf 12819095703) (lf 69825498701911) (lf 12885549120) (lf 12819095703)) (node (lf 1062946280693907596) (lf 1144045712696787118) (lf 1062946280693907596) (lf 1062946280693907596))) (node (node (lf 7231862348606289805445) (lf 112713432342661) (lf 3277117) (lf 7231862348606289805445)) (node (lf 10256777031044749778962) (lf 46734747664404) (lf 1278036) (lf 10256777031044749778962)) (node (lf 106113677910173) (lf 53332488618016) (lf 16913031292) (lf 106113677910173)) (node (lf 1369129474381430800) (lf 68727732019261) (lf 1369129474381430800) (lf 1369129474381430800))) (node (node (lf 86321394720901) (lf 745551) (lf 3244383) (lf 86321394720901)) (node (lf 7969714099905612644488) (lf 119311441666201) (lf 15033761888) (lf 7969714099905612644488)) (node (lf 441375855776923683) (lf 129757741613220) (lf 16912449615) (lf 441375855776923683)) (node (lf 311318) (lf 69827176415294) (lf 311318) (lf 311318))) (node (node (lf 1695919) (lf 7315628109) (lf 1105999) (lf 1695919)) (node (lf 990879889489084564) (lf 12839492374438441861196) (lf 16912842876) (lf 990879889489084564)) (node (lf 828755251310133384) (lf 139104127639781) (lf 138553498501216) (lf 828755251310133384)) (node (lf 69823350956079) (lf 3187075) (lf 69823350956079) (lf 69823350956079)))) (node (node (node (lf 1089541) (lf 141300197744817) (lf 3178785) (lf 1089541)) (node (lf 10182836929063844724740) (lf 6510223437) (lf 15302066200) (lf 10182836929063844724740)) (node (lf 1318945) (lf 105785658228184424664121374) (lf 123158187999296) (lf 1318945)) (node (lf 3288719399) (lf 7449747505) (lf 3288719399) (lf 3288719399))) (node (node (lf 1630343) (lf 1630279) (lf 3227973) (lf 1630343)) (node (lf 117658348609670) (lf 51682885648406) (lf 1884316) (lf 117658348609670)) (node (lf 88521223381137) (lf 141302345474265) (lf 1638484) (lf 88521223381137)) (node (lf 106114751766697) (lf 68727664902204) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 112711552966797) (lf 1679555) (lf 3309935) (lf 112711552966797)) (node (lf 7969822190145161560200) (lf 6376104027) (lf 17047027838) (lf 7969822190145161560200)) (node (lf 125905692598437) (lf 130857387475110) (lf 14362001492) (lf 125905692598437)) (node (lf 12416516248) (lf 140754602934462) (lf 12416516248) (lf 12416516248))) (node (node (lf 3288473609) (lf 14832738501) (lf 15033491552) (lf 3288473609)) (node (lf 2214846487) (lf 139103322218701) (lf 1638452) (lf 2214846487)) (node (lf 11745468587) (lf 139104127590573) (lf 17047519358) (lf 11745468587)) (node (lf 12953575583) (lf 3285391) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 4630814725) (lf 1153027620231119008) (lf 3260709) (lf 4630814725)) (node (lf 10201768068) (lf 941365585509941392) (lf 1376412) (lf 10201768068)) (node (lf 35736342700049) (lf 140202833862815) (lf 139650862661696) (lf 35736342700049)) (node (lf 16040468655) (lf 8188084306) (lf 16040468655) (lf 16040468655))) (node (node (lf 92918464454789) (lf 110514274869385) (lf 3195211) (lf 92918464454789)) (node (lf 13745371906056) (lf 122060287959238) (lf 1376308) (lf 13745371906056)) (node (lf 123705863938193) (lf 9445746397716005191840) (lf 17047289982) (lf 123705863938193)) (node (lf 864788446912512144) (lf 17181941996) (lf 864788446912512144) (lf 864788446912512144))) (node (node (lf 385055) (lf 1794243) (lf 10201653272) (lf 385055)) (node (lf 88521223397517) (lf 1810525) (lf 1638572) (lf 88521223397517)) (node (lf 3154436131) (lf 7449960547) (lf 16912449620) (lf 3154436131)) (node (lf 12752076954) (lf 141304358772929) (lf 12752076954) (lf 12752076954))) (node (node (lf 5436219409) (lf 14832738445) (lf 17046757502) (lf 5436219409)) (node (lf 4228112407) (lf 1135030266232520908) (lf 14362001460) (lf 4228112407)) (node (lf 97318390292645) (lf 1957999) (lf 97318390292645) (lf 97318390292645)) (node (lf 17114325167) (lf 3227913) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 13221601413) (lf 1630403) (lf 3326251) (lf 13221601413)) (node (lf 2080579607) (lf 5704933395) (lf 1597596) (lf 2080579607)) (node (lf 10625612834976808763408) (lf 53332689952801) (lf 14362894422) (lf 10625612834976808763408)) (node (lf 8781505959783715651750) (lf 8523833451) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 92919001391241) (lf 972888033719779464) (lf 3342667) (lf 92919001391241)) (node (lf 119307817394327) (lf 999917878962077846) (lf 1376335) (lf 119307817394327)) (node (lf 123708011454609) (lf 15839568036) (lf 14362992726) (lf 123708011454609)) (node (lf 3557064724) (lf 2089087) (lf 3557064724) (lf 3557064724))) (node (node (lf 1187975) (lf 5436448837) (lf 1105972) (lf 1187975)) (node (lf 121506572230797) (lf 53332555767885) (lf 14362706006) (lf 121506572230797)) (node (lf 126455515504774) (lf 130857723322538) (lf 138552827412566) (lf 126455515504774)) (node (lf 1564735) (lf 1157564759124213952) (lf 1564735) (lf 1564735))) (node (node (lf 7674638256168252833928) (lf 647239) (lf 10200973336) (lf 7674638256168252833928)) (node (lf 10805829787) (lf 1135030266232406172) (lf 16912449588) (lf 10805829787)) (node (lf 130303739125901) (lf 140203773485287) (lf 130303739125901) (lf 130303739125901)) (node (lf 35738356260897) (lf 3260687) (lf 35738356260897) (lf 35738356260897))))) (node (node (node (node (lf 1106053) (lf 35738154827808) (lf 3227927) (lf 1106053)) (node (lf 46730922074117) (lf 1827023) (lf 10201235480) (lf 46730922074117)) (node (lf 14966579351) (lf 69825498701855) (lf 13893107776) (lf 14966579351)) (node (lf 1062944631225090188) (lf 7449976913) (lf 1062944631225090188) (lf 1062944631225090188))) (node (node (lf 1122439) (lf 125907571875973) (lf 3326269) (lf 1122439)) (node (lf 118208171548823) (lf 50583239688212) (lf 14362574934) (lf 118208171548823)) (node (lf 123705863954589) (lf 123710025212113) (lf 17047249022) (lf 123705863954589)) (node (lf 97318524526761) (lf 68727731888189) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 95117487743109) (lf 876623) (lf 3277151) (lf 95117487743109)) (node (lf 7969822190145161576596) (lf 123709622395033) (lf 1867944) (lf 7969822190145161576596)) (node (lf 1351717) (lf 131407143297191) (lf 16913129596) (lf 1351717)) (node (lf 106115288604825) (lf 69826371108926) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 927837191354318982) (lf 14027432133) (lf 1695879) (lf 927837191354318982)) (node (lf 990879889489084556) (lf 139103322218715) (lf 17047060606) (lf 990879889489084556)) (node (lf 828759099802173576) (lf 130307900350637) (lf 139653010145376) (lf 828759099802173576)) (node (lf 8523341871) (lf 3195139) (lf 8523341871) (lf 8523341871)))) (node (node (node (lf 2483101701) (lf 141300197695665) (lf 3277089) (lf 2483101701)) (node (lf 10182981044251920580612) (lf 6510223377) (lf 15436283928) (lf 10182981044251920580612)) (node (lf 35736342749209) (lf 123710025195735) (lf 15302393920) (lf 35736342749209)) (node (lf 4228243495) (lf 60480387940400) (lf 4228243495) (lf 4228243495))) (node (node (lf 1122313) (lf 21878128711) (lf 3211591) (lf 1122313)) (node (lf 1253401) (lf 47834259308566) (lf 16912711804) (lf 1253401)) (node (lf 106113677893785) (lf 141302345474257) (lf 1867976) (lf 106113677893785)) (node (lf 97318390276241) (lf 68727664771132) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 918828891648401540) (lf 1794253) (lf 3252619) (lf 918828891648401540)) (node (lf 10671595675) (lf 14967087323) (lf 1409076) (lf 10671595675)) (node (lf 125905424130181) (lf 15503769766) (lf 15033172052) (lf 125905424130181)) (node (lf 1564827) (lf 140203706269886) (lf 1564827) (lf 1564827))) (node (node (lf 5435957257) (lf 15906480325) (lf 1867911) (lf 5435957257)) (node (lf 4228128799) (lf 123709890863261) (lf 647220) (lf 4228128799)) (node (lf 15772000427) (lf 130307497500845) (lf 16913318012) (lf 15772000427)) (node (lf 17114341567) (lf 3326211) (lf 17114341567) (lf 17114341567)))) (node (node (node (lf 10000343173) (lf 1153027620231053472) (lf 3211559) (lf 10000343173)) (node (lf 10470203524) (lf 1008921229322190992) (lf 1409180) (lf 10470203524)) (node (lf 53328528744465) (lf 140202699612375) (lf 1638595) (lf 53328528744465)) (node (lf 12819226795) (lf 8523849851) (lf 12819226795) (lf 12819226795))) (node (node (lf 92919001325701) (lf 972891882211819716) (lf 3244363) (lf 92919001325701)) (node (lf 17593863946248) (lf 999917878962077846) (lf 12886278208) (lf 17593863946248)) (node (lf 123708011454621) (lf 9445746397716005126304) (lf 688207) (lf 123708011454621)) (node (lf 33538661720085) (lf 17181941980) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 647199) (lf 1925315) (lf 1278087) (lf 647199)) (node (lf 121506840682651) (lf 53332555817045) (lf 1409103) (lf 121506840682651)) (node (lf 161631296610338) (lf 16040960235) (lf 17046683732) (lf 161631296610338)) (node (lf 68723839311925) (lf 141304224555201) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 11879456905) (lf 15906480269) (lf 10470227992) (lf 11879456905)) (node (lf 6375596055) (lf 1008927827197264028) (lf 15033172020) (lf 6375596055)) (node (lf 97318390292621) (lf 8523735147) (lf 97318390292621) (lf 97318390292621)) (node (lf 17114325151) (lf 3162383) (lf 17114325151) (lf 17114325151)))) (node (node (node (lf 11074183301) (lf 1613893) (lf 3178801) (lf 11074183301)) (node (lf 5838675991) (lf 6107619411) (lf 1638556) (lf 5838675991)) (node (lf 10625756950164884619280) (lf 53332622934096) (lf 15033983072) (lf 10625756950164884619280)) (node (lf 1450033) (lf 8523833435) (lf 1450033) (lf 1450033))) (node (node (lf 110511187435657) (lf 972891882211819656) (lf 3178845) (lf 110511187435657)) (node (lf 119309428007061) (lf 122060220711062) (lf 1695912) (lf 119309428007061)) (node (lf 2617548835) (lf 129757741613220) (lf 15033172047) (lf 2617548835)) (node (lf 4228177943) (lf 69827243663423) (lf 4228177943) (lf 4228177943))) (node (node (lf 1433745) (lf 6241787981) (lf 12886007872) (lf 1433745)) (node (lf 121506840682637) (lf 68725987057749) (lf 15033794656) (lf 121506840682637)) (node (lf 6789194545579406164104) (lf 1941613) (lf 139652339056726) (lf 6789194545579406164104)) (node (lf 4362592303) (lf 141304291655872) (lf 4362592303) (lf 4362592303))) (node (node (lf 1543675923) (lf 778319) (lf 105563317338136) (lf 1543675923)) (node (lf 12819112095) (lf 1826911) (lf 17046683700) (lf 12819112095)) (node (lf 130304007577741) (lf 131407411994799) (lf 130304007577741) (lf 130304007577741)) (node (lf 35738356162593) (lf 3326223) (lf 35738356162593) (lf 35738356162593))))) (node (node (node (node (lf 1597573) (lf 106115691389105) (lf 3277079) (lf 1597573)) (node (lf 46732801155093) (lf 1958095) (lf 117657945423896) (lf 46732801155093)) (node (lf 14966841503) (lf 69825364418591) (lf 12885590080) (lf 14966841503)) (node (lf 1062946280693858444) (lf 7449976881) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 1237127) (lf 1026932878649893058) (lf 3350935) (lf 1237127)) (node (lf 86871620378758) (lf 1761367) (lf 15033663584) (lf 86871620378758)) (node (lf 106113677910169) (lf 141302345490653) (lf 1638479) (lf 106113677910169)) (node (lf 106114751783085) (lf 68726792364093) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 95118293082253) (lf 1486246157188972620) (lf 3318163) (lf 95118293082253)) (node (lf 7969822186296669536392) (lf 123159866687688) (lf 1884328) (lf 7969822186296669536392)) (node (lf 160531180961796) (lf 15973802182) (lf 17046683727) (lf 160531180961796)) (node (lf 12886417576) (lf 141304358887615) (lf 12886417576) (lf 12886417576))) (node (node (lf 1187857) (lf 14832771277) (lf 1106004) (lf 1187857)) (node (lf 990878240020267148) (lf 123709890977949) (lf 12885426228) (lf 990878240020267148)) (node (lf 828759099802157192) (lf 139104127639725) (lf 1884388) (lf 828759099802157192)) (node (lf 8523341855) (lf 3227907) (lf 8523341855) (lf 8523341855)))) (node (node (node (lf 2483200005) (lf 869299194036617376) (lf 3178789) (lf 2483200005)) (node (lf 86321931657349) (lf 123709085556881) (lf 138548666662936) (lf 86321931657349)) (node (lf 53328528793625) (lf 140202833862875) (lf 15436611648) (lf 53328528793625)) (node (lf 7449468967) (lf 1007699) (lf 7449468967) (lf 7449468967))) (node (node (lf 145136608681988) (lf 127008023060679) (lf 3227975) (lf 145136608681988)) (node (lf 18143619768341) (lf 51682885550102) (lf 17046929534) (lf 18143619768341)) (node (lf 123705863938201) (lf 141302345441441) (lf 1884360) (lf 123705863938201)) (node (lf 106114751766673) (lf 68726725247036) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 253969) (lf 1925325) (lf 3187075) (lf 253969)) (node (lf 14698127515) (lf 14832853147) (lf 12886310976) (lf 14698127515)) (node (lf 125905692565637) (lf 130857387475110) (lf 1867860) (lf 125905692565637)) (node (lf 12819194011) (lf 141304359002337) (lf 12819194011) (lf 12819194011))) (node (node (lf 3288604689) (lf 13758931085) (lf 1884295) (lf 3288604689)) (node (lf 6375612447) (lf 139103322218653) (lf 1695796) (lf 6375612447)) (node (lf 15772016811) (lf 139104127393965) (lf 17047535742) (lf 15772016811)) (node (lf 140200686117039) (lf 3350935) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 11074084997) (lf 1153027619828400288) (lf 3227943) (lf 11074084997)) (node (lf 1237015) (lf 5839167571) (lf 1278004) (lf 1237015)) (node (lf 53330676293657) (lf 1843297) (lf 1695939) (lf 53330676293657)) (node (lf 12819226791) (lf 8389615723) (lf 12819226791) (lf 12819226791))) (node (node (lf 110511187370117) (lf 7969930299079227113608) (lf 3260747) (lf 110511187370117)) (node (lf 17593863929864) (lf 122060287959190) (lf 1597608) (lf 17593863929864)) (node (lf 106113677861009) (lf 9445746397715736690848) (lf 1695828) (lf 106113677861009)) (node (lf 4026966052) (lf 16980476124) (lf 4026966052) (lf 4026966052))) (node (node (lf 647215) (lf 1925339) (lf 1376391) (lf 647215)) (node (lf 86322065875085) (lf 68725987057755) (lf 1695916) (lf 86322065875085)) (node (lf 127005338443943) (lf 15906726059) (lf 123159664394326) (lf 127005338443943)) (node (lf 173731159212093) (lf 141304291885280) (lf 173731159212093) (lf 173731159212093))) (node (node (lf 11879587985) (lf 8707854109071898083468) (lf 11275534360) (lf 11879587985)) (node (lf 6375858207) (lf 1135030266232520860) (lf 1867828) (lf 6375858207)) (node (lf 130304007577771) (lf 8523735087) (lf 130304007577771) (lf 130304007577771)) (node (lf 1581121) (lf 3211535) (lf 1581121) (lf 1581121)))) (node (node (node (lf 13221666949) (lf 178125984538628) (lf 3178813) (lf 13221666949)) (node (lf 5838659603) (lf 50583239802948) (lf 1278031) (lf 5838659603)) (node (lf 10625756967207516225552) (lf 53332622934048) (lf 1867971) (lf 10625756967207516225552)) (node (lf 4362477615) (lf 2072701) (lf 4362477615) (lf 4362477615))) (node (node (lf 110512261177481) (lf 972891882211803272) (lf 3277149) (lf 110512261177481)) (node (lf 119309428072601) (lf 123709622509769) (lf 1376340) (lf 119309428072601)) (node (lf 6644080675) (lf 15369535652) (lf 1867855) (lf 6644080675)) (node (lf 507942) (lf 69827176546398) (lf 507942) (lf 507942))) (node (node (lf 1302663) (lf 6241755205) (lf 1597575) (lf 1302663)) (node (lf 121506572181645) (lf 68725987057741) (lf 1867948) (lf 121506572181645)) (node (lf 828759099802173604) (lf 8389501035) (lf 15302656096) (lf 828759099802173604)) (node (lf 4362592287) (lf 141304157438144) (lf 4362592287) (lf 4362592287))) (node (node (lf 1220629) (lf 909391) (lf 13087473688) (lf 1220629)) (node (lf 10671579287) (lf 53332690034775) (lf 13087801408) (lf 10671579287)) (node (lf 792728653582860428) (lf 140203773485231) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 35738289143856) (lf 3178773) (lf 35738289143856) (lf 35738289143856))))) (node (node (node (node (lf 13020217476) (lf 141300197744825) (lf 3326231) (lf 13020217476)) (node (lf 46732801122309) (lf 1712209) (lf 123155503644696) (lf 46732801122309)) (node (lf 8191210140627843104918) (lf 105784551419033653416149022) (lf 117660629778496) (lf 8191210140627843104918)) (node (lf 1433647) (lf 909393) (lf 1433647) (lf 1433647))) (node (node (lf 1368199) (lf 918844288368394372) (lf 3178821) (lf 1368199)) (node (lf 117657945956486) (lf 51682885648454) (lf 1867932) (lf 117657945956486)) (node (lf 123708011454623) (lf 123709890961617) (lf 1695944) (lf 123708011454623)) (node (lf 106114751783081) (lf 68727664902236) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 95118293049477) (lf 1695949) (lf 3285391) (lf 95118293049477)) (node (lf 7969822190145161576584) (lf 123159866572952) (lf 16912810108) (lf 7969822190145161576584)) (node (lf 95119098552453) (lf 15973802150) (lf 17047347326) (lf 95119098552453)) (node (lf 12886417560) (lf 140754603065534) (lf 12886417560) (lf 12886417560))) (node (node (lf 2214731785) (lf 15906513101) (lf 14362402902) (lf 2214731785)) (node (lf 990879889489035404) (lf 139103053766813) (lf 1597492) (lf 990879889489035404)) (node (lf 163834346455083) (lf 139104127590605) (lf 16913301628) (lf 163834346455083)) (node (lf 12953575599) (lf 3260675) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 4630683653) (lf 1153027620231119024) (lf 3227941) (lf 4630683653)) (node (lf 10470228117) (lf 123709085524113) (lf 139648178307096) (lf 10470228117)) (node (lf 53330676293663) (lf 140202833862871) (lf 138551351017536) (lf 53330676293663)) (node (lf 12819243183) (lf 811091) (lf 12819243183) (lf 12819243183))) (node (node (lf 84122371432581) (lf 8486430125394151096454) (lf 3162443) (lf 84122371432581)) (node (lf 17593863946260) (lf 122610110881943) (lf 1409192) (lf 17593863946260)) (node (lf 106113677893777) (lf 8302034753247350751392) (lf 16913072252) (lf 106113677893777)) (node (lf 106114751733905) (lf 141304224653533) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 647185) (lf 1794255) (lf 3219847) (lf 647185)) (node (lf 88521223397525) (lf 122060556427418) (lf 1597612) (lf 88521223397525)) (node (lf 1368103) (lf 1925227) (lf 1884244) (lf 1368103)) (node (lf 1400987) (lf 141304359002305) (lf 1400987) (lf 1400987))) (node (node (lf 5436088337) (lf 15906611405) (lf 16912539772) (lf 5436088337)) (node (lf 2080595991) (lf 139103053652125) (lf 688180) (lf 2080595991)) (node (lf 128654538801323) (lf 1135037413930598604) (lf 139654889193596) (lf 128654538801323)) (node (lf 140200686117023) (lf 3178761) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 11074117765) (lf 1614019) (lf 3162411) (lf 11074117765)) (node (lf 1677910035) (lf 6107603027) (lf 12886179904) (lf 1677910035)) (node (lf 53330676293649) (lf 53332690051105) (lf 1597524) (lf 53330676293649)) (node (lf 16040452263) (lf 8389615707) (lf 16040452263) (lf 16040452263))) (node (node (lf 110512261111941) (lf 936859236700815496) (lf 3293515) (lf 110512261111941)) (node (lf 101715094462613) (lf 118761685827734) (lf 1638568) (lf 101715094462613)) (node (lf 123708011454617) (lf 15839568068) (lf 14362001487) (lf 123708011454617)) (node (lf 4026966036) (lf 140754468831452) (lf 4026966036) (lf 4026966036))) (node (node (lf 1216014783430770704) (lf 1053962173398220994) (lf 1409159) (lf 1216014783430770704)) (node (lf 121506572230805) (lf 68725718605909) (lf 1409108) (lf 121506572230805)) (node (lf 95668787273862) (lf 16040943787) (lf 15302574166) (lf 95668787273862)) (node (lf 173731159187508) (lf 141304291885248) (lf 173731159187508) (lf 173731159187508))) (node (node (lf 14027202705) (lf 663631) (lf 11543969816) (lf 14027202705)) (node (lf 3468267126628559306774) (lf 1135028616763637916) (lf 1884212) (lf 3468267126628559306774)) (node (lf 95119232770189) (lf 13503584176538449985582) (lf 95119232770189) (lf 95119232770189)) (node (lf 35738356260913) (lf 3244303) (lf 35738356260913) (lf 35738356260913)))) (node (node (node (lf 13221798021) (lf 125907840344261) (lf 3244349) (lf 13221798021)) (node (lf 5838725143) (lf 50583239802900) (lf 1695900) (lf 5838725143)) (node (lf 88521357631641) (lf 53332622835744) (lf 1884355) (lf 88521357631641)) (node (lf 4362477585) (lf 68727732019293) (lf 4362477585) (lf 4362477585))) (node (node (lf 110512261243017) (lf 647245) (lf 3211615) (lf 110512261243017)) (node (lf 6789122479188201341064) (lf 123709622509721) (lf 14362673238) (lf 6789122479188201341064)) (node (lf 6644097059) (lf 129757741613220) (lf 1884367) (lf 6644097059)) (node (lf 507926) (lf 69827176546366) (lf 507926) (lf 507926))) (node (node (lf 1433735) (lf 7315497029) (lf 1638535) (lf 1433735)) (node (lf 720662262378037388) (lf 68725718556749) (lf 1884332) (lf 720662262378037388)) (node (lf 792726454291169416) (lf 8389501005) (lf 15436873824) (lf 792726454291169416)) (node (lf 8523358271) (lf 3162371) (lf 8523358271) (lf 8523358271))) (node (node (lf 46730922074131) (lf 1712335) (lf 13423018008) (lf 46730922074131)) (node (lf 12819095707) (lf 69825498701915) (lf 13423345728) (lf 12819095707)) (node (lf 1062946280693907620) (lf 140203773452463) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 35738289143840) (lf 3195157) (lf 35738289143840) (lf 35738289143840))))))
set_option maxRecDepth 524288 in
private def p2353593 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x35a061c0630c8e032c0e8817102ea172428e404385860e742d08209040a010c2d1828304fe0cd2021c0250046165201dc03b00860e742d0820d03860e7406185810c29010e01d80ab0086117423180d78b6a163c06b816b03a1024e10d85e280870e742d0803b0af20cac10681c309760b0c30982c30b1e05ac0e880d9000e05f400a801f047900ee161839d0b4200ec0218207004a000c01180930181081e1ce80c30b45010e05582eb05ca010c22e84630b6a095c03e80dd0372050c0c2835502f9010e1ce803b0586168416881eb0b46151c1c98043074e01f406e835b0c6606e2061c247049e0bda021c1d9050609fc19a81bf040e0254061403b85861684147803b00f218a4022804305960cd41038093019105be15c82d102de18c42698477010a06e414f82a3071a0a5c00883a706ba10be1af842f048918c61ce862d05ea16bc3188639024218d40d481a508aa018a31ac5af0c6218fc31a84548c7f16bc31f46398b5e18c4168839d05ea18b430486390352069422a864180c6032c0e8817102ea05cc00380df0012007403e833f053e0a8c1c68297074e097c29e821d06ba0f8421346398b5e18c410681c90c7e18d601180270b3611aa318c39d05ea04bc0d680450c82190a2d7c39d0c5a0b440ec862b0b4607ac230846908a211c40de81bf010a06e41518393077e004409d83a707060dd42d781130bdd18ae1ce82f5025e06b431a416f873a18b430482f505721684315845709b618c431c8645095e069c0e1803f00c6084406583d503a217e405f816f02060f2a322c1af095d18e626d8631073a168410681c3095d18c60ec8639037a13640a785d109bd18ae1ce82b90b4218ac32286310352069422a839d0c5a182417a864980c6191e06581d102e617e406f463185720e7431585a1041a070c22a82b9073a1684322863687f3111c1fc462b873a168416886450c56081431880250046031c05f82c100fa1794233462b8c8a18c40118645073a0bd42d0862d0c620094234863d01820b0423381eb08e20c043154645873a0bd42d081ad00760114321c07904ca0bc416680df073a18f417a4641825e00f40e4820c8c6b011431e80df059a18d42be463f873a0bd431e862f85ea18b431780d30242018c0b481d08c7b0b4403e80dd03720a7c0a1838d030a18ee1ad83a68c2f185c151463983b207ac2e784e28c6f182417a85f90c5f182417a86190c5e18d613782f08c67050c0c24631873a18b42d1462f8c5a182417a861905e209c406f85b90301186616686188c5b091c12782f08c57076430284710b4518a603c8271008a0bda313c08508e518960f582128b6b009401184530b6a1142311c085053d188603383fa8c3f02142f242b9857212ca30ec0950381186e22d84fd000d18662f580de8c2f086c1a0460f828e060a2f5c047000d172e1c683a685730b4415c847b010a06e414f82a302860e3410d850b0bd60e9a15cc50d007e133422d850309fa0b441ce82b90a0e0a5414e821b0a160cee0a4833c8647052419d42b985720c8a2d0c12b026e0bd2191c2c1045a168417882cb05610ae6161822d0b96168411d85f304ae0c8c147837b0c1e0ae22d0c26904ca08ca2c8c22d068a0ae41b885908203084410a81010b41185625a858f0921184e10b8219046518460d785a08c1f028c0314581849a1602306c3ab0c170e3414e42ab852a0aaa304c24904a20bc217cc15506fe0d1a17ac2f904960bd21abc393075505be1ab816e8c0f01140038031028e01e40be828d02d6095a17ec147000d0a6e14d82fd054d18161c983c08c07011409480e68853112c2144601810a04621f8c44b07e117fe0e98510887310e412245fd810a02d22fdc0b5037200ac0a1815a8bf3023400345f7807e08e22fac2db053d17ce11683448bdb17b42f8c38d053d17be04c80970b0917b615183a7043617ae1ad833e8bd3026c0df441b835a069403141a18342106c02b43f587ea015a2f3c36d0bad179614a829e886710cc12245e3852a0a722f0c317015d177e08a80ae8bbb01f42edc1430371176604282a0886b02140dc43e9848a0fa421a45d7809206122eac2230679174e0b581828ba308b41a545cf872616ca1fec07500c5022e000808b07be11341fe45cd829a001a2e5c30b056110be10e842f089a109a1f0c3e1085e09122e4c217067d01a603480670401171e14a82a88b8b04ac09685088b87068c0ad45b5858616d22dcc1690b71170611682ba886310c412245bf8196041a2bfc1f10afd16f61e685bb861e0f222dcc0cb00c516de16d82a28b6b04b406045a383ce168a2d9c301078116c60f681ef00c516be16d83208b5b074c24645ab83a613822d4c3690671169e16782568b4b001c10b82190471168e0f480628b43069c031459f852a0a822cec3690761166e0a4815e8b33070c0d4815a8a2f145c003459788ca14d40314595858604dc063459380ae09141fa844f0861164617d83bc8b1f0bac172825687f7015c01683f3089a0fba1f6c05707da0fea2c6c1270272018a2c5c21b0541162608a81fe8b0f01140c245858002015c1f1844f07e9160e04a81be87cb000412283e5089610ca2c0c25505ed15fe0f9806288370fcc226841a8afb07340c0457b8262048c03145798266084a2bbc253000d15d604d82aa8ae7027c2b8c1dd037d) (ReplayFast.packedGroup 6 0xbf622783fe80af113402b42f7889a105a122c4370489015e1f9805685730fdc02b400187ce0002149c3eb000109fe1288618845f0d942e9422784fa0dda112c27b060d081e13d83088333085c113415984fe0a4a054c0250151029601280a482af009c0ab4153804e0562053c2170449028e1428380812f08641174093804a029a03ac5f1075500f601e849f007a066403a80a3007a12b40cc8473010a06e40a1809700860a8c1ad821b0125025e1038393010a06e424e82db094a025c0f184a909360ae425182bd02a50ae604d859f015e02c4008862084a70a5404d82a8814718941e884a505b6028a0ccc03d033201d2124c22d0bed066624881c3041a07642d181bd037e00e40a7809502b6177405f41538ba2091c2c8407787f2015a01ec03d00ee00ec28a85eb01ce0244009801d050209fc11b8526820b05540cc4097810a0e4c0de81bf077e18142f4813b012e06340a9810508260a8c227801101ff0f8c000403d80ee01d401d80ff041a072401d8077073a00f410b824904a6001423e8091010a039c07081b9008a032c0a1806302d205fc19e836e852300c40ad403d85fa00f2141c39304e903fe07f85a280ef01d401d8077050609fc148832f0586149a148c39d0522070c25d4291842a08340f583d4840f07940df80f30c0901de03a8207041a070c01d84b500ed09d616d83a684e30b6c0dc81430bd9081e01d8075040e168a11ec2db075500f601e85eb047903fe022827101ce006c04840fb800205141ef844d081901de2f5829080eb125c03a81c708f6116c27e803b01f60ae42f5807709fa140c22d85eb010a06e40a180ff030605a42bd850905b605d6151821b0682142a07fc50309fa05d40e880cd01fd01de22d850309fa039c07180cb019a024400d801d05ee060c0b4816b00c6095c03b827485ef033428184fd01ff03fc28542b988f6021422d850309fa00ec0dc8143007a0d6c2f5817d047a05a42bd8509051f0b6c2e585f4847b0a3c07380e302fa03341aa809104ae004c133807881f7116c28184fd007608f40c780fa847b076423d823d021202140de814f0bf612ca11ec47b03b2021422d85030a0213f401d85e9037a06fc0dc8099028609c402480450afe14441c983bf0c0a0bec11e82db020908f61d3835b02fe07340b585a6820b063409d82d7060e1104225841502a501d608284fd0a06116c11e85eb057201d408f8063034612ca15cc45b09fa00ec148c5f901cd091e04a814f038108f622d850309fa08f4094811f00c605a40e880d102fa1734285423d88b6140c27e803b048e0a440a1823d0371091e22d84fd0076091a148c5eb051f038c2dc817c848f17e4301423d80fa17ac0734105820a00ec0c7845b0a0613f407dc0fb00c606ac25940ff86d60d8c12b40fb81f603fc2f580e2820b041422d8503073a08f409681290afe0f6211ec10508b6140c01d839d040e15fc1eb4105820a12ca103c0450c0617741384105807608f410383150209081e12381d908b6140c2848207021204a4190857f0a220e4c1df8383074d081e0ec8509037a053c123845b0a0613f401d82fd04e20114023857f0a220e4c3028301074e141c1ad850d0a161744103427181c6093e0e6817c848f00ec16d823d020b171428481d908b6140c27e824705f60414302851103e20c343038062848f0cc419982c30176180c0738049052108f60ec845b09fa06f417e814f02b908ce13782710301010e1c983a6807700ec02184d082330d4c1e34101810a06da021c23300760464080849b0a4e11fc22f8513010a010c2c7816b0bd6176c0be4233873a04042d0811900760b44293845f0a26126c11981a5035a168c32042338a4e144c2c7845f04660d8c29542338b1e05ac2f58180823300ec08c84d082df0dc41e540c38186015a08cc03b02020e74316860905ea0b440b781190b5e117c0d681a500c60484320411988be0e742d081ad034a0bd43168609023219220b7c03b020205bc1638233004a00a42348451010a17d414a82b708cd08ce1ce82f50c7a182408c862f025e083430c81c905e209bc17e85d682df040401d845f02dd081e2eb8227068105be1ce82f50c7a168430486370c320bc41328629005e001a08cc39d0c5a18ac2d14101807613fa06bc0570232030e1f9844d081100f62f5818480770b4415c816f007600f426984cf09aa11dc04280a30b1e0d3c0dc829f05460e3414b8011085e0e9a01ec2d1007a028e239808503720a7c1518143071a086c1d3835b01270d04253403d807a06a422a81a90976010e0d681a50266018c2d180cb03a205ac0b9858f01be0014048403d85a200f422e846308a2163c04281b902d60a7c0a1817f071a18ea01ec133007a072410a820d07a212ec09985a3008a0b4431e80df039a15f40be835b02860e9c0dc8393010a123a01ec2d1073a00f413f82810902021414f82a3052a086c29c82bd046500f61728133007a010c2d185790656184c2c7816b03a20364003814702f900f6147803c808704cc17283270652084c2d1803d807a18a201dc03b073a168402184af09aa115c16182d1034e06bc0e1803f00c6165408080a306561364049823c80870e742d084af038600fc2ca8095041a07640df403b808600ec0d48490808700ec0d484bb007606940d68043073a168405580c308ba)) (q (ReplayFast.packedGroup 6 0xf6c34646918c120fda347c08d0c351a362ce8643876617d432183b08cf7032c33d468b80e20c7a344c4f90cda139a21dc2ff08751a1604680068d071a0c34246878066023434180bf0d0b047c0314683807204a405f4681892a1824255440f823e103a33ac6310ce90c5e18b81fe8cff01bc06b467d83f20c7233dc11f01bd19e617380e08cef02341f545c5860214d215cc2790571146618085b30b8a178c18d8399073608ac12c85188ceb128427384aa8ce70b44338c3db076519be02383f88cdb16ac265466b8962074c263466987b616722fdc3610bf5199e087831c8ccb02341fb4663811a0f9a330c08d07f1197e073802105de029a32ec08d005e04a4060426984d20bc219fc14d067d196e09a812500c5126604684988b5305242d4465983b606740fe440f8252018a1c4c16b081d09fe13f83888caf129c26e82e706ca191232ac16f071501060a580410041194e046802f019111160a78229088918d61d985f5076212b431a84e28b5b16b423d465186da14fe177853e8c9f02ac30a81b6869b0de41a6464d8a0a074c2a8464b86c20cfa324c00507cd191e00280068c8b00141ec464386c20b9c2174641800a0f8a31fc1d3036d18f62ff81b68c77009401482b68c73158c17684ac8c23050c30840a5814a0ac2308c35b06710186030861081f3018407c459f80c2167a002c0610009106e030841a834b01840d2457f80c215fa2d8c0610b611636030858c8b4701842d1406380c2018a2bdc0610af518de2b581d30a1918d617383650a8d08ce024817d0466006c07346338b561332318c4ab03a6125a2ffc5ff0add18be04285de8c5b0b941c4453f87b60eda12dc31d04b60c7a142c19f04010a0608b819f040501860308281050a0d3429f462b82561032030c28100c20a141a281528b0b06a401e435f8276161208dc35f023518a61af83ac8c4b011c0724621810206da30cc047011a039a1f6c11707d918562a680850911184e01d85048c13074c2734607810203fa2fdc3db076117e6100811503fa17de2d684788beb0ec413783b28bdb000c1bb407f80fe10b22f5c1e703a1177617683b28bb7033407142dd82d205f208dc2dd0759030e061811a87130334167427784ee0e22208c19f0821089613d82248a8709f42a1442384ee108a1a0c14b0681140e2a2859289ab0e5c281429183560a42217c4d5085d025e01480968baf039c2e9c04707ad151e2a3800507ad12060e984810add17361b283b08b5f01bc036838a8683088c01b85af06810a460a382908b170e3c2c5833c8b9706bc01881648b93007419e45c5860216cc1c682a68b730e4c1de416382ba00540b145b5828e059201bc037044608da2d7c26702b1127e16883b2888b0dc41a4443d887a0fd418183c080e70574039816087fb127c22240f981f20ff21d3c5f1074d169e1bf81ed078d167e097812100c501ae0358067063d16561b9838a8b1f10fc1034103813602cc07585e8814b040c052458185b60c72041c07f010603fa2bec1df03790b5616a8397075515e60fe82030a3a076c08b859286bb0d742bc4411833a10442c98579872a0ea22a1c37506e6164a29ec295010a17d229cc013003605821c4c38908460e641df45278732149a29ac295054d07860f0819d0401149e1cd85928a4700ac0cd815a88470a2c211452184520ab228fc14d0aed14760ee810f03fd146e0ef81be8a330c24219451786fa0f1a28ac1df0781144e18083bc88830a9c22083bc8a070b5c1d544fd835a161a276c0e901e60c72273c2db06ad133e088820289770b7c1af83a6896b09dc13d831a893b14f42c94499808e0082221c543000a0fda201c535080510f60f281e307e90b2607880ae84bb0974164443b85a60c72170c11504ee09ec18f42a185120b6418d425d853e097415042c987d210f417042258592015c03b843b0886089414a859f053e0974170448189c615a423ec3690769119607f843f0449118e08580f3015d0b2614b82c9053d117607580ed07810476061811c88a709f413d83bc889f12ec0028382889b0c7c1c483c288970a5c169829e843f087c19b444786c20ed21ffc50307fd111600283de888308a41b88344884b13b42124437822a12920abc22d0ba20d140cb815688630b4c16c843885730ae4184822a885f00141c0442d85320a7a212c00507d5108e144859288330bec18e44178886089220ac33d067209ac0cc40a981fa02a2209c04502f910460ce835d0b25103e1bc8358881b06a40e1820c881300c403c41a5834a06b42d1806301960742203c53502d6100e00283f887ff001430d400788d2001a1fbc46f07ed0fce22883f287d711641f543f988ca145a1f3c46707cd0f8e23683e287bf114c1ef43d988d60f621ebc47107ad0e0e22a83828703115c1c0437788be0dda12bc46304ad08660148218812f0a0404b422b84f208aa12bc45d04ad00160028256800f146c00343f78a42001a1f9c47d000d0fae273800687cf146400343e38a3e001a1efc499000d0f6628e800687af148c0034383896a001a1c0c4cf000d0dde289800684a3094400342198432001a10bc217000d0a4e212829286df10942114335884a1062199c425080d091622282448003111c0004331888e1042197c44b081d0c9e22584028613112c2164307889e10c207fc44f01fd) (q (ReplayFast.packedGroup 6 0xe4c1ab84bb05ae07f40ff845d08210bfe16885e285fb0dac1b18424858b0d9c21742a585d20db41db429386ca0b8c1fe40ed839a037a061c0ed01850a261c281fc84ef039c02383ea84d703a4028425d83f202ba0cfc17903a105d600c819880030ee40fa8000823f0bbc13b40ff84ba17c2000c00109e605d408a843b09d6047c0ef8201033e03fa0bac001006a11e2000c001006a11ec284850504d60a24287808502860b6c1c9827506b605d2135c001052614141ed849f04d50a4e0008505051300d421a847a84ef0d9c1da426b806a11ec04282a3092e19c4135821b0286192c285426b85de0b9c1ff422180d602ca0f0c4690c8e08bc023857683130d940b5817e82a30b9c2ed411f85b20a2419040ff83c208042e28303089903e6177807b86da0ed2034c10f07e5000600080690a96193418b855080d3000401a806900f60404243407b820218242464069800200d42d681d3010a15842a081150bbe02d421a800b03be06f42fc806901fd0006000854b0ce601ea03fc0b50a46080203dc035090e021403f84350c461794151838d052e00442be851b0132145409d8464800319cc01a807b0002120c0ef8588800301ec0db8085000101ee01a807b08e6124c07c82d108fa129a07fc13b031217ba07cc4a10c5e02540428115063a179417d84a309361704254407b8ce601ea062c00b027617ba03dc03500f6077c2be80c5022a1a3424440c582a203fa03dc39b05fe19f41e04051801a06fc03d80c4806b00d42b180510aa613ec288856f05b615142ff8621036e06d411e860d0a3a0eb40438395072e097c06283070af2076c0fd807107e902e602682aa80a3014401a80b9095903160fe81ff037a01b40c4835e8173138c1eb8147008e08bc04486510a8d014601a84c8809b10ac1154035809a00d428485610a7602ac27981df03a606fc028857c814f050c0da4035809a029c252804d006a136c01f8685000e051c023822f0042088432380cd05ce0392053c04d006a129426d8685000e00cc0a3810f008e0084053826b0a7d01460fe81ff031201b407480c2809b013402885050aa20c5c0e984ee80a3013401a80f90172047c02881df0cea182428d846f0d220254019808d008e051c32e80c504d1047e13b8688817302e407cc4e5092e03e428540b98172014605584f905b6014205cc68104ee1a440018033011a011c0a380b90d0209dc08f869084ef1824270411f828e09a2044c0cd05ce1262026c035009a022428281df037e025425084d707f219840018033028e011c32e80c1018b042408f820100c6066c16e4089818a02220c6c0cd05ce0b3a044c4cd0cd2142a028c08900a1000604481b7010e0002062c0ab018a0224339805183be06340a8805081ff080407f832080a306f402881be82a30c0c33340ff831209da062c1df009a00d4055851b012a03fc04484d9094603142e1866307ce00040198147008e0b44060822f01ca04240668201000a066c2f340ff854a02ac07f80c50b8619cc000c1df04fa15f428d842d09da0284000840502a201dc0c6c117040201c6038832081ff17ec26e404d809a13bc02684e5009a03fc04484f081ff0b0402684e88113077c28c405184fa014414f838d05320efc202818d00ed014613e807b0142100420282fd00ee02240c6800f0d1d013601a8625009a141428d857d012a053c250866107f200cc0a38047021e00841178051058217b4110831f0806042433c4051828e00cc023802100060ddc32f404d8c4a00d405583310a0201341628507007e0c042e38497088a027c0f184e705a2186c0a3808d008e1264010822f019a08841ff404d858213fa000c293000203fc20280a100a20134276843d073210c2198c03506620b140ef86250afa053c28c85ed8946198c01f84a307ce051c0238021045e08840b08649017a19e21bbc0bd0d06029c0d185e686630b041528625006a02ac28d857d012a053c062849b066202341bb45c380120f6213ec27d04f60f0a198c49b0bda0ddc01981470cbe02f42e18682818b15f428d81df06d2031409d8607036e147404380810142051419884048c0f06cc1da82d1085a13b415180a100221a4c20040c58afa146c0ef81b9010e02041da82d1096a13b406280a105fe1004202860702a201dc08b820104ee0c82312c62509ad111618084450a19189626681df0c4a0b0426845fb892619c417382ef0bf610ba312c51909b115ce2238062817302e405e8683088f068c16e4423885e111c26e431f8602077c28a8399073606f42b983c3063e063421143178726077c1ab83170a2917162a18527077d0a6614a8299014110b6040842c888b06f42e284450785043e23e82e705de011c0a6822f000900d62598035092103160ef83c304fa077c1e083c3071a0e641cd81bd0ce20634168831b063a0a7412c810f087100d60e2867f0a36025425b8383011a00d40624499811a18921f6c0350931043e08783ec8d1f182c1df467f898212cc25b81df097a0b0428c84be89cf0c7433f831a81f3143c1c9803b09ce09d4319835b0d1e116c30d814d008e060c0c280e701ca05a407c4679819a19e2345c06d0d1514662e285b304f208ac1cc839b0a3210ac16c83068cbf011c32f4269808e039c06f8021059a09a2349c0ff053206fc03d829e8933088c0a684988d1b) (ReplayFast.packedGroup 6 0x6a4127808f02cb00fc0e18164849f131426f85650a9e13dc08781f508da11f42b580cf0b09035604780cf01960354048841b0036093c10940cf819e026213bc215042206b42d1426d8952097604683e2844b02142a741fd838603aa0f9c59f013205a4068818083c3137c0ebc04707c5067617784a8830f157c1e982a507660ec417183650c81058e0d484de82c300742a7415d8a3a0142088c09901c5043e286801d091612a42b2852d09be0fb41f1410b88fa137a01bc621006d02ee01f8160816f02ec05b82b681d7085410781350b4502860e081bd01e20282062c45b08b2074c23740c380d2120a04fc16b034a060204cc59f02d217aa03fc2a9054e027c15c407386c60ce2018c147018500b6039831702b90076034802d099200b4034803109f607d42ff801d022a18e4240401d83ea02ac0e38069005a13ec042801d00fd025e08783d6805b025c0168099018a10da04cc09701d60074100819d02220262075c02d012e03161e68493054a0ecc14983b0805b025c00e802d022a031427980850bd206e426d81e10aa903160fb8096805b00741008111033a0312005c00b0059031604b81f70133007413b8099010a06fc2fe81bd018a06e204cc277003a0e7401881d7084201dc04c81be812f00c40fa80970c62125204bc0310cd600c407581d3012e158408a8085003a07d405581c700ff06f40dc814f028601fa04bc03101d6074c0fa8633010a007405581c7012e11bc2bf81f303e202ac0de81b9029e050c14880910185025e07581f50156071c018863303a600741fb8047037e17a404a80970ab1041e17582e504ad030e031857b0356030a075c0310cd603ac279801d03ea02ac1f581c7037a17e40a7819b02c503ae018866d003a03ac335845907d6011c0a384470af6042c2bf80630622032c2c181068217051c02381ab0b0e10242098355051a1092075c30d0c5900c603480eb0202042c01884f2821712540fb810b020213e2085c101003a13ac0ff81fd0216061a018c589003b00c4034801d044a07e427d808504b90896018806901d7040427d401d806201a40fa801d0ade03ac11283af0ab612b4271867106ca0db41858546844b03ac0fa8031044a09ae18a83da844b00c4034801d0ade18e41da40eb80d200c400e86350add00c61128031010a03ac12ec09b015d096613c827b0a6903ae075822583f209b2075c25d01d6128c26c83e7021e155a075c27d0062076412e85bd010a02ac0ed81dd04ee096404a81b90bfa002c11280eb07f60a2c035832105f60b4415a82bb04d611f4163822d0ac908961fd828b06420b44112427d83b209742de8031010a129426d81b903c3050c07c80eb03c109b6080803084bb0074018808503b207d405581c703b6077412c83f7036e07e431985fd0c62131c004809b0ab2025402380970ac20f742a083c905f601ac1fd40978b760c3c1e582bb056a0af4194832d012e039c1a1853884b3021412e8100806300c414a809b0aea0704114814f069613da103c28b064100c624a81d9040e13c42de83eb09ee12c427484f5045a0d0418182230061081e00e84f883ef0f342ee41b1852e0a7a0b7c4ab05d61582075c31303190076034801d09f601a4042839d03ea18f2026c0eb059100de26a83e4803b0e740ec81f504fa07e40e9801d04da13ca00ec27d03a607641ce83eb062a13ac0fc81f7003a0e341ca839707420e8c14e803709e2026c2e3820705f6096432a4037861e05bc01b401d83a60074278829501360aac05782e1009900760e98495073a19b41f5804708b207d418783cb06e200dc1ad84f5029a060c0c281690af600740d5866a803b011c0a6818302d2061403181b101960c8c00e80de806f0e2c14384f70cd613d4274822d006d09f60ed81dd020213ac13e42e1810604fe09f8390851314dc2c9427d82ea13541ae8411099e164a13bc2e10a7509b62c082fb07ba0f22103c06903ba094c1038307087d04fe09f81c0830f1354208817585be18a207fc45307261502077c26d02e9000600080690906128409680ff00d207d407780690512154207fc2ed01ef135c330866f01cd03be32684ee81db000c1f94001877207d401a80010905030e02280ed0825007e00f821680d300841ce80690002077c07f827d022201f40428459092a0bb426582770af604240c381ff03ae108403b80ef0186026407b40ff80d2044413e8001062a00841ce80fe86170c2c0c6406980d200040108357025a0bb418f826b0cf202341c0435780420cc624884930b52129a034c473004211dc0348488863f11f430c83d881df03bc0df40c381e606fa036c1ff03fa01b4061405183660142181c14b0b9101060018686806300c4020424985820922142c2e708f909ae211811f09b90896253847d092500860008315050a1504010826b010a077c08880ff81fe0f04231822484d70a1427c4021850a0c0c00081f5091a13e413585ab0c6204b4332831f0ab20fdc0198147008e008407382ff84360bfa18fc665025a0afc1fb80330a360254060426b83be150428d81ff036e09ac0da4285850a074c144c1df05110c5e0d18062850b0e4c0ef83bf06e213dc1a3814f03790446088828485130e4c1df828907510c0e18184c681ff0e641cd80fe844b0efc1e08375044903fe1c680fe860712c40ef84b903a6)))) (q (q (ReplayFast.packedGroup 6 0x103a00fc003003d03ae00180ea82bb000c2c2402d800600b20adc00304fd055e001865a80c3000c03041558006167a0a9c0030a3d0466001841a822b000c10b410d80060942085c0030b49041e00181a4807b000c01e4105800615fa076c0030b6103a600185a280c7000c03140d38006032c069841b039e08ca072c3f3003a0fe2052c0a5056d00c61c4803081b3092401840d5868e00c2062c5a7006102f62f98030816f110401840ad82ae00c2048c105006101c617c803080bf1644018405d8ba200c202cc1550061012e116803080730dfc018403586f200c2014c37b0061009e1a48030804b0d2c0184023868a00c2001c03508b200940018029020e00e40db807d015a11640128035000600e40da814303ea009c0118109025a080c0e380d4807307d406281f7007100a601280390052009c1a680308007000c1ef402580060f7c02c805f00ba165c22c802500fa06e40a18003012202f422d4025806a116c09984590006009404281b90286012c1e9807108dd029e16b81b08097116401280850372050c01a845b0266000c0258071807603840738381019a012412b816b00e205fc0d4845480e30d8c235404b88b604cc02c800308de0bb41db80e704e6029c0254025806a116c0998023004a0434228405781d207fa01cc03908e100d60018057016e001c01a846f00e203640ec81eb08e2173c08a40d980e2015c00183df070218ac22a40bd8702042c22a40718006001c1fc803508de0b6c230861b017a076c0ee80d901ca08f426a83ad072a097c2bc859303f601c2072c03501890366001800707f20b6c01480250bc6183423381f908320aea05ec003000e00d423784590006186c23081d3036e05740da403580060f7c02b80ed017a01f433b8003006a015a06ac19b02b6115201ac3810372050c01a80d901a902f6076800307be115c05b805702a602f408480030c36009c011845501ca08040cd811902b503960a981d901f2058c12b82e7019a0ed40cf80e482c70d940b583b502c3034c0e8415388ae015c0a9803501b2039c024867904ae0d941da40d985ce0bbc12b8365045e05ac06c81d106b20f141d84153800611541c08119829211aa076c0ed08b1045623382c108bd03b602b800307be04ac011802501da050c0dc807d021b02fc0e1845481db115c00183df01da11aa085c02700461662076c285023e095c1b08338815b039c07080cd04ae012422b405781da02dc001800700ae0fe4163845902160214014802306420a8c143821b046d029e053846e80af11640768057015a000c003811508b6009c01181b9028611540af81a908ad015e0df81c10006001c0768113021a062c08a83f908b2118402b83ef00ee102c30080b1001606e2087c113044102de05b863b08cd02de02f805d00b2165c05b80ed021e17940428458821f000c00380b701da18ec23382d107f2007416d825308b611bc18083b3079e0f5a05bc003000e0fe408580030046009408780c100fa031c1fc80290bca02dc233410f80060fe4003802900460094084810f063a0c8417d82870566119c2f1821b046a117a087c00307f2001c085c2d105b611bc06ac0030702029e23e846a8073000c03483f8806300c4286810b0a9e15ac01884f70076137c01c84a8811f070c0758211035e168a01cc0390abe023c018850d026e0352018c4df0072157c04784a9025a11b412e83e3008e039c33d82e505d6153c03480050ada05ac053832500620f2c1a9837d0302018c0d584c4814f12a401c855f011e04b412e83e3008e039c17581f509ee043c31b854f00d215b4172800502d600c408c80a7030500c625480390abe023c12e83e3008e153c034856d0cf611b40f880310989043e25484df011e00e42af812d05da035612e81d701cd023e2a7810f0ad6122c00e850d09ee035401c855f08da12a409984df011e082c01e408f8916007428680390abe13dc087856b095204cc01d846d03ae023a087c48b003a042c28640d581aa1312085c4df0072061a06ac4f7091600e42af846d0a9e007428680d507a615ac2548133049d03562a7848b003a14340b1848b003a143427b80850072157c2368215041e06e4084858d028617f40ca802b02b5023e07380d5022100e6262808f007215ac25482e705de137c320836507c605ac0f0860e8073137c1ce810b0916023c18a810f05ea11b412e81e1088e19ec0a98063035600e40af410f89ee029c085848b09ee043c31b826d011e12a409584df03ae037c166867b07c60584137864106c615920b0c46d0836075c0478315030206141788169002a099403c8062821f023c0ce808f09520b9c32084a9021e137c236836503ae027a087c10f0a9d042e04782d109ee042c0b0854f086a0a8c0a1821b09520b9c17786410c961592085c08f021613dc2b581f50076153a0b0c22509ed042e0b0850c811f023c2b240fd828e111a047c54f098a12a427b846d011e122c00e80850a1a042c2b582db074e0d6c26f81a903e61612047c4f7011e12a423680fd04f606d40a184df0c06078433d857284f713dc085863684f3021c0db40fd811e12a4236812b038609e405f8095037e0764070820d01fa018213cc4a90256023c019803901ce09e42b5811f08fa012a13cc1f509ee11b4127c58509bd023e2a784df021e159429684c50292) (q (ReplayFast.packedGroup 6 0x135c00c84dd013201a427181f500aa12bc249801b00e2058a020c04109c5013609380988033135c03484e3003207cc1db81f7092500661da84d70996124c03484e305a20b9c177804d085e00d402f8057003a06f40ed8077080a006202fc14f01a9006621681bd0142076403f82fb0031015e2768570809b045c1034041892607dc037401b8cf202340864019806a0f2a00bc4d70023006c27184cb0022124c03e808508ee01a4266812b0076039c1c08019002e0cf426e401b895e132c0088493010a11dc03e801b009a06d200dc493010a11dc0408087036613540ba835d04a204ec0de81c103b203c404a807102c60e0402081c3099a196412282410486019400d8062809b0e74319866d025607ac0e1803b00ad008e08e821c802302c414780c7095e124c09980230022138c0f881eb0426095c0308093003708042df4011804611dc06780b109960e9c1d182df014e031c0fa801b009a078c0288011012a1364268821100bd006e2f4801a8047132c0dc8143018e124c09984af0386134405d82470045031e1ce80c7019f06dc26540c78cda1332058c4dd06b6132c0db81b9074a050c30b40af810a10d415181430436192c26e409986c20b12037c1f30765019e11a858e804f00cc2da4023807e083c063401181360a542ec8085037202c4057801100ce03fa004c009019e078c18080230aa2009c14a83010a6a0b64169806f0456144c2158399046901be1dd80f28047035c05580cf03be0c042dc809900461414250806f02560b4407b40d7819e035c06e848281af0264087402383c607940ef830101ae008a087c00906021234129855081e70e441a8822b061206aa06bc1e303ca0ae205bc1a702ad027600484f909de026606781e303ca0c0416d807f8a6a01bc15c402780de0a5403f4009819e077c00480b7013a00240798027016e02640a1852b02ca06a426e40998012050c05b833d06720d9c10d835b06c2026429484030116043204cc0cf03c60c0414a85350542178c03f822b05a60264145842b0b2a08d205bc143096e130c0eb833d0672088c1b0810d089d027628585a90999009e23a84890b5211da004c0f3019e078c0f281df06020024289838d07360e64153802700de08ac215823504b609842d7402781ae093a011c29b021d002618080cf03be078c1dd8371004e07041b983870636027401180088117052c2ea4023873a059c17b8335083a09240ea81b509dd002618080cf004e03cc01180b704320e3c14a80090282022c0dc84ee80df01bc18e4027829e06ec2908026821f150c06bc0d704b503ce06780dd83c60794180809b055a043c15c40cf860216cc1e1838d06e206f4153814f0452009a037c06f06350266180868a80a302bc02880b080370e4c30283bf037e0dcc0798237082d004e27184ad00260f5c023809f06c615a2009c0dd033a026406780130a8e033408880470219004e02480e301960f5c00d8233002606140b4826700f2018a04cc0dd0bae0264068812507ae05342b440dd83ce02640aa826f0a8e0b2c0ad81e7013207d406e815082ab079c04c81f502aa13f407481cd03a205cc0a8415583ea05540f381d102ee07a20f3c0cd03ce151a0f4c0fd030e07d40a841e781a60f5a0e6c5d30309055628880e9008a079c0aa81e9023205440e680cd07ae08cc2a341518a22044427d81510a8e0bbc131415182a2098e2b7803b0aa509762eb84e284b302341eb42398476098c11c41318262018a093c2170765001e093800700c5095e0ff83c8823b10a40d5405180ce0472027c04f00a100de027803684a3013c1f2406d809e01b2127c04f0a4d035e02780d68343013c0d04249809e10c2122c04f0821090e0278578823b013c08e4241809e164a11fc04f048908f602783e0846f013c1f44235809e0c1a0d8c04f087101de02780768357013c21940ff809e0fea02ac477003a1332029c2110561013e29281b101fe090c027805500a608fc12082350512012c29981b10a8206ac10881ff056103fe07f8544846b096429941b18486013c02a823f0482014c24e81b1097105760fa815c845b0c541ea4225862a0bca110c31505e1056618a83dc82730c540ac40078272001a091c123000d049e0938006843f0b94003421785c6001a09bc137000d085615f800684230af4003420f8586001a105c32b000d0806188800683ff0c3c00341fd864a001a0fdc2eb000d07e61748006825b04b400341318262001a0fbc2ed000d07ce1e6800683e30f4400341338266001a0f0c3d3000d075e1b3821e836316a426941af82920ce20d5c2db0969069604d82ac828b06dc0da800d0289068e1b28030833f00742a84171820a0f2a083c10702f90496090815502320b72003c007098103f60b8810681d706ac0d18062800f12940928509000e03ac279400789b6055404c80d101fa001a075c0eb09b614240d4819e824b049424384db0aba052426d80eb073a129434280070066011c134844702c501460da81b700a206fa070c16b06c6060a02bc20d00ae03820cfc03d0a950676083811902e6032c0884125803a152a075c4c10ac2136c2d4855c80af032c030405180ae0142047c19b01d6049408c40038006023a067c003019d066e0018276832b000c0fe4187800607ca088c0030221027e001809e8133000c04c41638006) (ReplayFast.packedGroup 6 0xa04ac489011300040034005800e04cc002406183ea0e4c030408381be001a040c0e7000d01e6078833c801300242ac40618106001a02fc2e7000d0126024800680b701840034031819a001a017c22300bd00a60b5850e802b026c2a4400180020e0c08a815507b100160fa803b02ba00f2000c047011a00a40008089014a027c1d880e703ee00c41354001808e023433d802901be073c049800500c600bc00a80e70396000400a804700b601e403fc4e50c26143a03cc0fd0172082c03c405b859a088406984b28003018c023808d01be024c05581f50002000c0e28653017e02a4157821502b20f22002c047011a00a407380df059a073c33d80930396016c044800503f60524069819100fe05641e3407f8156000c00084b280b700a4046804701be073c03f80a500b501fe04b835880b70234023802901ce037c017805b000603c4168835b0086159a02dc24d00b6073c166837d010201fc1ac83af044100be023808d0052039c06f82cd039e043c083835b04de0014098802f04420b44055807f00060004021850e80ff016c03f81fd010100be023808d0052039c06f82cd039e043c13780050262041c33d809300c600bc0e280bf019202a41108214812703ac06380ce8053058c04a80290126022604480f90009024e09584b3098600a40b1809d00060084049804701ae03c40a5810f019a02de07b84028127036c06b80f10126058204ec12902c6041404e80d702c10276261802902c6011c06b80f102de043c07b8004812f064407f4095808e0252040c1050a2d00a60b1816d00520d640528163025202040018105025a145c0958158812b031c0a8408182c605b40148359025a04ac05580a506b6000428782830a0900a6014816280ff0df40b8407b8966007425e4033801212fa009c09d00f601fc1d94003816e1324001801300660f5a001c003041e14c2009c0bb012e15bc27d8013036e01f406081b5012a00340e0813b01f602042a940bb8006024204bc003000e18e4096825904b9000e001856f0ad2025c0034003873a08b405d80030a2102ee27d801305aa0a0432c851d06ba046c281400f85b6003a05bc0b7091d02460968006809b013400340878266001a03dc1f900f5001e00384a0802301540084007892a0cc42558087095a008424b80bb0922001c0488472800f124405d83310956021c2568021092e02140dc80d9028601540848007016a0164015815e8177124419884ab010e12b42538021092e08b402a81950c4e09c2043c3310956021c239808501760b6c2db83a70922086c253835b00d902ee0438473066212ac00e849703d607c41e480c50402001c08c803c812304dc06c40878772021c24b8491066212ac06c813502ae015407680390121021e19884ab03a6188426a835d02ea06ac11f8449065e02ac0db81b50cb20514043813d044e04ec0de81c103ba02ec12282410722080c2d7839f001d024606b809082ef035c0314173877208b209ec13d01f502de2a9801d016d05be066814b021905ae0cf848c82d312fc23a853d098d01be037854c8127064c0c780ce80df01bc285401181260042013c0270021059e17e8010809b0134008407b80f60042070c0e1002105960d1801082bb0674008408f811e0042083c107002103ae075801081fb03f4008415b835e00420aac33b002100c6018801082a7066c00840d381a6004204fc09f002105462238010805b00b4008407380e6004204bc097002103e607c8010829b06240084089811200420a5c499002105261198010828f0a440084141880e004209cc40d0021046608c8010807b00f40084131845e0042093c59b002104960bc8010823b05ec008411782e60042088c3630021011e0238010821f060c00840ff83020042024c049002103de1b5801081eb05fc00840f3830a0042078c14d002103760d6801080db0c8c0084045808a0042033c06d01ea019a06cc15d0021035e0b48010819f05f400840c7828e0042009c39d002617fa05dc29705320ccc0d840b98022046410940b780261442058c59d0021020e0418010815f05ac00840a7818611ea052c365002102762e6801081330db4008407588fa0042011c5a90021003e26a83ab075a183403a839504be003c011409382920592041c03b04ea06741ad8187007901fe10b864480ef026c04180b880c3087c0304071850a0042037c01d091101960a4801080c301840fc816e80c3110c0fb83fc80bf0cfc0084057803a11e202ac1a9002101360fb847c8083048c098401f82a6004200dc369002100660048548802f0274278401189a2135c026801109b2005c004801b09b9005e0208019099a138c1e783b30bea007c00c84cd044a0b2c0f583c88023132c249801709ae004427082c108ee084400c84cd00ae0f3c271801109c2006402a84dd023e021422581d506de017c0d88249054202bc17d818d085d017e1a7839906e610bc1de82fb0319015e26b8011003e138200bc4d7009a005c2494003832a02dc0014017802e007e32184dc802f12bc00b801f0096029200fc04b0032133406c803f03860e0400f82390476172c09c4017803213340f0801680ab005c26584d70032133426e81b7036a0404249807d028611dc095867901320ce2026c01109c1006e00c84cd03c201341d840198032005e00b84e08033))) (q (ReplayFast.packedGroup 6 0x3c01d8080801f003c01783f8801f02ac05a800f0805003600481f50002072400684c7010e07d40a980ad00be021c24185490bd207641068119009e031406680cf02820742006c4ef09f211e41c98017015a13c2000c0890001001e32c809f0c4206dc0ba84d506ba019c00681ab006e0c24193813b045614d405040018022006c009800900e600740148019008200840008006804301cc08081b708f601f402382d100dd007602b84e48037004c00480110036024403980210a1e1394003c07f000d006e00880730026002405c8029038e139403f8065000e034402080590059001e01e80eb018a001c077811d00d9004e004801b0022004c01f820f0116042a009c0730046007401480190082004c23d85f7090a18fc26a827900fa011c0ba835d05a208f42f184270439004e0328073010a040407380bb0bca0a540094023812e012c029401d81160faa00dc009002201a403f809d00e602e405380290726005c283808b017e0372008c0090021005e14a809b04a617a418281e300a204fc03b4011810e07d406e8055015602d406f800f01ae00f4201400f819a00c2004c009001e01c401184ff00e602b4283801b00ea0bfc060400f801201c4039850f09660194057809304360d6c16d860b04e900260048063001e0044263401581c60fda008c009001e12c400884b703ea00ec05480ad02d2031c027803c802312f4007c009001e004400c8017002a156403c80f90919006601c80b0802f13e427882db0bc6086c06d40118022005c013835b01be0b6c06c83a7018e021423f4017817a00e406f801580d60362008c4e900ba053c06e80d70c3a0072007c009001e14a402a854903ea004424185e9002a07040a7818b016e009406a802b045208c41b8810301660694036811306320d6c0d0838a801f037405580b5080614a402e82470039002600480230066002401180ad096d00260048073001e143c259839304ea0d6c06e40098012010c00b80190a5e13a4030852880870d6c05580b5014a010c16d8402804f019402a80e100d9006606e80ac8013009c1ad804502e6012400c828300110126024808f038612da013c027002f005c00c80610011009e022825504960254013804d0b420b3404c80c301060234086409983ea13a401d84bc804f01540e18026812b025405e402780da009c0cc404d808a031c071810c808b0114168804d06b6010c06f4045809a00c601880450192032c0748098817f019402480be81c303bc079404d81ba07240b9804c8163016406a40a5815602d42214063814a02c2026c06302a5002e026800a805f00bc005406f80de002a032c06500150046008800a803f007c005401b8036002a011c023001501b6036800a81bb056c005407580ea002a06dc1550015035e0b3800a816302c400540d381c2002a045c08b0015030619b800a817f105400540bb8b16002a05bc127001502d6088800a815f0cf400540ab81ee002a049c3390015018e06580c9023203a403180d7012603fa051c0e307d5013e0278118813b0244069809c810300f406e8119018a03a406d40478102011c072409d8102011c30d409980c6035c0e84049817a012404ac05d032e028a049c0c103a101e606381c30272076405b81bd029e051c1fb406b8196027200ec0ab00960aea001c087017602a41098119017e000a009c3a30721002e00580710025002e2a6850b0016159c27a803b0026002c2b3854d05b613d400e84890c2a10d41d3814306b6130c06c80550192032c0bb80f4803b031c03c806a802700742a6850b010e004c005856709ea017e01d803d02320824027c0c501b5004e009801d803a1224027809100f201ac02f84c280f302341ec406b81e2020202fc0cd019e191405783d903a2011c0628092809f076427a8001009d004e28580870a9a142c0a9800b0ace13d4009821300aa130a009c2050079002e005850b00e2002c285806900f2004a024c3530179002e27a800b0c9e0252005c54d09ea03b40f08095010a06e40a181f5073a075420f83f1098601540a680490c8a017c01882cf076a0bec0228109016a01ac005404981320122022c031008a001c074812503a103e6042809b0c3e178412940f1808e0f6204ec0c900c500d601a809c81db0ec41d985f50cad039e00e850681c7011c046808081bf131c297856701160fda061c04707ed02e600e80c2816f02e405b8062808b011400340db800e045c0e84049809203ca069c08d0c35001e071800681a3048c00340cf83f6001a066c21f000d032e0908006808b01140034047808e001a046c08d000d03260978006818f04ac00340c58196001a060c0d1000d028e1dc80a280070f2400140bf8402000a05dc1f1000500d601a8002817307bc00140b783da000a055c313000500e601c8002815307ac00140a5879e000a034c06900e5027e00081b480df06d430883ac80830104003401d803a01ca000c06f000101e60f980028003001c00081d302d5003e0078073003a0224246407180e6001c007801d00de0004246406f80e601e400381f500de0bbc173816500e21912037c075000201ba038c0710046047c227407980d2000a007c073003a003c0e98007000211e2007c00f00e7153403c807301e20fe2039c33900e602da03cc54d0a5204341118078813b02bc1ac409783fe) (q (ReplayFast.packedGroup 2 0x240008005001a000c263807300f612cc335800680070014001400d800a00242778003003a024405180cd019e035c01a84248007002400140058002003c0008009001a004400284c68023000425e400d89d20004006800f80d212ca006c00100120034258800f010e030c00a805b003e034a007c08703ea) (ReplayFast.packedGroup 0 0x90016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2353593 : (runProg 5 (evenMask 217) (s2353593,get4 s2353593 0) p2353593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h3 h14 h22 h27 h28 h33 h44 h52 h56 h58 h60 h64 h89 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1268 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1279 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1280 89) 93) 121)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2353593 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3424,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z450,(R u101 (R u71 Z1997 71) 101),Z3950,Z450⟩,⟨(R u71 Z748 71),Z2388,Z4068,(R u71 Z748 71)⟩,⟨(R Z1126 u94 94),(R Z2856 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩⟩,⟨⟨Z87,Z1751,Z3602,Z87⟩,⟨(R Z515 u3 3),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3971 u14 14) u106 106),(R Z515 u3 3)⟩,⟨Z787,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4100,Z787⟩,⟨(R (R Z1203 u20 20) u22 22),Z3167,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩⟩,⟨⟨Z284,(R u37 Z1879 37),Z3753,Z284⟩,⟨Z594,Z2258,(R Z3992 u20 20),Z594⟩,⟨(R (R Z833 u25 25) u145 145),(R (R Z2593 u116 116) u122 122),Z4128,(R (R Z833 u25 25) u145 145)⟩,⟨(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z332 71),(R u37 Z1913 37),Z3919,(R u71 Z332 71)⟩,⟨(R Z701 u94 94),(R Z2353 u14 14),(R Z4015 u22 22),(R Z701 u94 94)⟩,⟨(R Z1020 u116 116),Z2784,Z4151,(R Z1020 u116 116)⟩,⟨Z1562,Z3318,Z1562,Z1562⟩⟩⟩,⟨⟨⟨Z35,Z1641,Z3469,Z35⟩,⟨(R Z461 u14 14),(R u56 Z2025 56),(R Z3954 u50 50),(R Z461 u14 14)⟩,⟨Z758,Z2406,Z4072,Z758⟩,⟨(R u7 Z1135 7),(R u56 Z2869 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1765,Z3635,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z545 u73 73) u91 91),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3975 u14 14) u51 51),(R (R Z545 u73 73) u91 91)⟩,⟨Z795,Z2473,(R (R Z4105 u36 36) u106 106),Z795⟩,⟨Z1219,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1219,Z1219⟩⟩,⟨⟨Z293,(R u101 Z1890 101),Z3824,Z293⟩,⟨Z598,(R u37 Z2278 37),(R Z3998 u20 20),Z598⟩,⟨Z903,(R (R Z2643 u113 113) u116 116),(R Z4132 u106 106),Z903⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R Z3260 u123 123) u125 125),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1936 101),Z3926,(R u7 Z340 7)⟩,⟨(R u7 Z710 7),Z2369,(R (R Z4022 u36 36) u90 90),(R u7 Z710 7)⟩,⟨(R u93 Z1051 93),Z2797,(R Z4157 u50 50),(R u93 Z1051 93)⟩,⟨(R u93 Z1582 93),Z3324,(R u93 Z1582 93),(R u93 Z1582 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1655 u94 94),Z3493,(R u1 Z45 1)⟩,⟨(R (R (R Z490 u73 73) u90 90) u106 106),(R Z2060 u120 120),(R (R Z3960 u14 14) u20 20),(R (R (R Z490 u73 73) u90 90) u106 106)⟩,⟨Z775,Z2418,Z4078,Z775⟩,⟨(R u71 Z1165 71),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨Z179,Z1848,Z3663,Z179⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z2217 u105 105) u123 123),(R (R Z3981 u20 20) u90 90),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z799,Z2484,(R Z4113 u36 36),Z799⟩,⟨(R Z1233 u120 120),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z1233 u120 120),(R Z1233 u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R u101 Z1898 101),Z3896,(R u7 Z314 7)⟩,⟨Z680,Z2329,(R (R Z4005 u22 22) u36 36),Z680⟩,⟨(R u27 Z928 27),(R u37 Z2712 37),(R Z4138 u106 106),(R u27 Z928 27)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z3300,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1940 101),Z3938,(R u7 Z344 7)⟩,⟨(R u7 Z722 7),(R Z2376 u106 106),(R Z4026 u90 90),(R u7 Z722 7)⟩,⟨Z1103,Z2806,Z1103,Z1103⟩,⟨(R u93 Z1594 93),Z3353,(R u93 Z1594 93),(R u93 Z1594 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1698 65) 101),Z3525,(R u65 Z68 65)⟩,⟨(R u27 Z499 27),(R u57 Z2074 57),(R Z3967 u14 14),(R u27 Z499 27)⟩,⟨(R Z779 u14 14),Z2444,Z4088,(R Z779 u14 14)⟩,⟨Z1177,(R u57 Z3116 57),Z1177,Z1177⟩⟩,⟨⟨Z184,(R Z1868 u116 116),Z3670,Z184⟩,⟨Z579,(R Z2221 u123 123),(R Z3988 u20 20),Z579⟩,⟨Z804,(R (R (R Z2589 u113 113) u116 116) u122 122),Z4117,Z804⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z3211,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z319 71),(R u37 Z1906 37),(R Z3904 u90 90),(R u71 Z319 71)⟩,⟨Z687,Z2340,(R Z4009 u22 22),Z687⟩,⟨(R (R Z969 u81 81) u91 91),(R (R Z2748 u113 113) u125 125),Z4145,(R (R Z969 u81 81) u91 91)⟩,⟨Z1553,(R Z3313 u124 124),Z1553,Z1553⟩⟩,⟨⟨Z386,(R u37 (R u7 Z1971 7) 37),(R Z3942 u90 90),Z386⟩,⟨(R u71 Z733 71),(R Z2381 u106 106),(R Z4032 u90 90),(R u71 Z733 71)⟩,⟨Z1112,Z2843,Z1112,Z1112⟩,⟨Z1609,Z3386,Z1609,Z1609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3425,(R u65 Z19 65)⟩,⟨Z455,(R u101 (R u71 Z1999 71) 101),(R Z3951 u106 106),Z455⟩,⟨(R u71 Z749 71),Z2392,Z4069,(R u71 Z749 71)⟩,⟨(R Z1127 u94 94),(R u56 Z2862 56),(R Z1127 u94 94),(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1754,Z3604,(R u71 (R u65 Z115 65) 71)⟩,⟨Z526,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3972 u14 14),Z526⟩,⟨Z788,Z2463,Z4102,Z788⟩,⟨Z1209,Z3168,Z1209,Z1209⟩⟩,⟨⟨Z285,(R u37 Z1880 37),Z3754,Z285⟩,⟨Z595,Z2267,(R (R Z3993 u20 20) u50 50),Z595⟩,⟨Z864,Z2639,Z4129,Z864⟩,⟨Z1437,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1437,Z1437⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1932 101),Z3920,(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z702 u94 94),Z2358,(R Z4016 u22 22),(R Z702 u94 94)⟩,⟨(R Z1021 u116 116),Z2786,Z4152,(R Z1021 u116 116)⟩,⟨(R u27 Z1571 27),Z3319,(R u27 Z1571 27),(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1650,Z3472,(R u1 Z38 1)⟩,⟨(R Z462 u14 14),(R u56 Z2031 56),(R Z3955 u51 51),(R Z462 u14 14)⟩,⟨Z764,Z2409,(R Z4073 u50 50),Z764⟩,⟨(R u7 Z1146 7),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨Z141,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),Z3644,Z141⟩,⟨Z546,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3978 u14 14),Z546⟩,⟨Z796,Z2475,(R (R Z4108 u36 36) u50 50),Z796⟩,⟨Z1220,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1220,Z1220⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1891 101),Z3854,(R Z296 u69 69)⟩,⟨(R u93 Z628 93),(R u101 Z2304 101),(R (R Z3999 u22 22) u90 90),(R u93 Z628 93)⟩,⟨Z906,(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z4133 u106 106),Z906⟩,⟨(R u93 (R u89 Z1485 89) 93),(R (R Z3263 u123 123) u125 125),(R u93 (R u89 Z1485 89) 93),(R u93 (R u89 Z1485 89) 93)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1937 101),(R Z3928 u50 50),(R u7 Z341 7)⟩,⟨(R u7 Z713 7),Z2370,(R Z4023 u90 90),(R u7 Z713 7)⟩,⟨(R u93 Z1058 93),Z2798,(R Z4160 u51 51),(R u93 Z1058 93)⟩,⟨(R u93 Z1583 93),Z3327,(R u93 Z1583 93),(R u93 Z1583 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1656 u94 94),Z3500,(R u65 Z63 65)⟩,⟨(R (R (R Z491 u73 73) u90 90) u106 106),(R Z2061 u120 120),(R (R Z3961 u14 14) u22 22),(R (R (R Z491 u73 73) u90 90) u106 106)⟩,⟨Z776,Z2420,(R Z4080 u36 36),Z776⟩,⟨(R u71 Z1169 71),(R u57 Z3106 57),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z181,(R Z1865 u116 116),Z3665,Z181⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z2218 u105 105),(R Z3984 u20 20),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z800,Z2485,(R Z4114 u106 106),Z800⟩,⟨Z1305,(R (R (R Z3207 u94 94) u122 122) u125 125),Z1305,Z1305⟩⟩,⟨⟨(R u7 Z315 7),(R u101 Z1899 101),(R Z3898 u14 14),(R u7 Z315 7)⟩,⟨Z682,Z2330,(R Z4006 u22 22),Z682⟩,⟨(R (R (R Z940 u3 3) u20 20) u51 51),(R u101 Z2729 101),(R Z4139 u106 106),(R (R (R Z940 u3 3) u20 20) u51 51)⟩,⟨Z1513,Z3306,Z1513,Z1513⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1941 101),(R Z3939 u14 14),(R u71 Z366 71)⟩,⟨(R u7 Z723 7),(R Z2377 u106 106),(R Z4027 u90 90),(R u7 Z723 7)⟩,⟨Z1105,(R u56 Z2808 56),Z1105,Z1105⟩,⟨(R u93 Z1595 93),Z3382,(R u93 Z1595 93),(R u93 Z1595 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1712,Z3545,(R u65 Z69 65)⟩,⟨(R u27 Z503 27),(R u57 Z2076 57),(R (R Z3968 u14 14) u36 36),(R u27 Z503 27)⟩,⟨(R Z780 u14 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4090,(R Z780 u14 14)⟩,⟨Z1182,(R u57 Z3117 57),Z1182,Z1182⟩⟩,⟨⟨Z185,(R Z1869 u116 116),Z3742,Z185⟩,⟨Z588,(R (R Z2222 u105 105) u123 123),(R Z3989 u20 20),Z588⟩,⟨(R u1 Z814 1),(R (R Z2590 u113 113) u116 116),Z4118,(R u1 Z814 1)⟩,⟨(R u27 Z1358 27),Z3226,(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1907 37),Z3910,(R u71 Z321 71)⟩,⟨Z693,Z2341,(R Z4010 u22 22),Z693⟩,⟨Z1017,Z2753,Z4146,Z1017⟩,⟨(R u27 Z1558 27),(R (R Z3315 u120 120) u124 124),(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩,⟨⟨(R u1 Z389 1),(R u37 (R u7 Z1973 7) 37),Z3945,(R u1 Z389 1)⟩,⟨(R u71 Z739 71),Z2382,(R Z4033 u90 90),(R u71 Z739 71)⟩,⟨Z1118,Z2845,Z1118,Z1118⟩,⟨Z1614,Z3390,Z1614,Z1614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1637,Z3427,(R u65 Z23 65)⟩,⟨Z456,(R u101 (R u71 Z2000 71) 101),Z3952,Z456⟩,⟨(R u71 Z751 71),Z2401,(R Z4070 u106 106),(R u71 Z751 71)⟩,⟨(R Z1128 u94 94),(R u56 Z2863 56),(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1759 u106 106),Z3613,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z540 u73 73) u91 91),Z2170,(R Z3973 u14 14),(R (R Z540 u73 73) u91 91)⟩,⟨Z790,Z2464,(R Z4103 u36 36),Z790⟩,⟨Z1210,Z3178,Z1210,Z1210⟩⟩,⟨⟨Z287,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3756,Z287⟩,⟨Z596,(R (R Z2270 u106 106) u124 124),(R (R Z3994 u20 20) u51 51),Z596⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4130,(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u124 124),Z3246,(R (R (R Z1442 u90 90) u91 91) u124 124),(R (R (R Z1442 u90 90) u91 91) u124 124)⟩⟩,⟨⟨Z334,(R u101 Z1933 101),(R Z3922 u106 106),Z334⟩,⟨(R Z703 u94 94),Z2359,(R Z4019 u90 90),(R Z703 u94 94)⟩,⟨(R Z1022 u116 116),Z2788,(R (R Z4153 u50 50) u51 51),(R Z1022 u116 116)⟩,⟨(R u27 Z1572 27),Z3321,(R u27 Z1572 27),(R u27 Z1572 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1653 u94 94),Z3488,(R u1 Z43 1)⟩,⟨Z477,Z2052,Z3958,Z477⟩,⟨Z765,Z2411,(R Z4074 u51 51),Z765⟩,⟨(R u7 Z1148 7),(R u57 Z2924 57),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z1799,Z3645,(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z547,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3979 u14 14),Z547⟩,⟨Z797,Z2480,(R (R Z4109 u36 36) u51 51),Z797⟩,⟨Z1222,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1222,Z1222⟩⟩,⟨⟨(R u7 Z304 7),(R u101 Z1892 101),Z3866,(R u7 Z304 7)⟩,⟨(R u93 Z635 93),(R u101 Z2311 101),(R Z4002 u22 22),(R u93 Z635 93)⟩,⟨Z909,(R (R Z2646 u113 113) u123 123),(R (R Z4134 u50 50) u106 106),Z909⟩,⟨(R u93 Z1487 93),Z3293,(R u93 Z1487 93),(R u93 Z1487 93)⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z1938 101),(R Z3930 u51 51),(R u7 Z342 7)⟩,⟨(R u7 Z714 7),Z2371,(R Z4024 u90 90),(R u7 Z714 7)⟩,⟨(R u93 Z1064 93),Z2799,(R Z4161 u51 51),(R u93 Z1064 93)⟩,⟨Z1588,Z3328,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1658 u94 94),Z3501,(R u65 Z64 65)⟩,⟨Z493,(R u57 Z2067 57),(R (R Z3962 u14 14) u90 90),Z493⟩,⟨Z777,Z2435,Z4084,Z777⟩,⟨(R u71 Z1172 71),(R u57 Z3110 57),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z182,Z1866,Z3666,Z182⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z2219 u105 105) u123 123),(R Z3986 u20 20),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z801,Z2486,(R Z4115 u106 106),Z801⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R Z3209 u94 94) u122 122) u125 125),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z316 7),(R u101 Z1901 101),(R Z3900 u20 20),(R u7 Z316 7)⟩,⟨Z683,Z2332,(R Z4007 u22 22),Z683⟩,⟨Z950,(R u101 Z2736 101),Z4140,Z950⟩,⟨(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R Z3311 u120 120) u124 124),(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R (R Z1524 u14 14) u22 22) u29 29)⟩⟩,⟨⟨(R u71 Z368 71),Z1957,(R Z3940 u20 20),(R u71 Z368 71)⟩,⟨(R u7 Z725 7),(R Z2378 u106 106),(R (R Z4028 u50 50) u90 90),(R u7 Z725 7)⟩,⟨Z1106,(R u56 Z2815 56),Z1106,Z1106⟩,⟨Z1606,Z3384,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1735 u33 33) u36 36) u50 50),Z3598,(R u65 Z70 65)⟩,⟨(R u27 Z509 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3969 u14 14),(R u27 Z509 27)⟩,⟨(R Z782 u14 14),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4092 u50 50),(R Z782 u14 14)⟩,⟨(R u56 Z1191 56),Z3158,(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨Z186,(R Z1870 u116 116),Z3746,Z186⟩,⟨Z591,Z2254,(R (R Z3990 u20 20) u106 106),Z591⟩,⟨(R u1 Z821 1),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z4120 u50 50),(R u1 Z821 1)⟩,⟨(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z327 71),(R u37 Z1910 37),Z3914,(R u71 Z327 71)⟩,⟨Z696,Z2343,(R (R Z4011 u22 22) u50 50),Z696⟩,⟨(R Z1018 u116 116),(R u56 Z2755 56),(R Z4147 u50 50),(R Z1018 u116 116)⟩,⟨(R u27 Z1559 27),(R (R Z3316 u120 120) u124 124),(R u27 Z1559 27),(R u27 Z1559 27)⟩⟩,⟨⟨Z440,(R u37 (R u7 Z1974 7) 37),Z3947,Z440⟩,⟨(R u71 Z742 71),Z2383,Z4066,(R u71 Z742 71)⟩,⟨(R Z1123 u94 94),Z2847,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3412,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1639,Z3430,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z460,Z2011,Z3953,Z460⟩,⟨Z754,Z2404,Z4071,Z754⟩,⟨Z1129,(R u56 (R u52 Z2865 52) 56),Z1129,Z1129⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1760 u106 106),Z3632,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z543 u73 73) u91 91),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3974 u14 14) u50 50),(R (R Z543 u73 73) u91 91)⟩,⟨Z794,Z2472,(R Z4104 u36 36),Z794⟩,⟨Z1213,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1213,Z1213⟩⟩,⟨⟨Z290,(R u101 Z1889 101),Z3823,Z290⟩,⟨Z597,(R (R Z2275 u106 106) u124 124),(R Z3997 u20 20),Z597⟩,⟨Z902,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4131,Z902⟩,⟨(R (R (R Z1443 u90 90) u91 91) u124 124),(R (R Z3259 u123 123) u125 125),(R (R (R Z1443 u90 90) u91 91) u124 124),(R (R (R Z1443 u90 90) u91 91) u124 124)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1934 101),Z3924,(R u7 Z339 7)⟩,⟨(R Z704 u94 94),Z2365,(R Z4021 u90 90),(R Z704 u94 94)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),Z2796,(R Z4156 u50 50),(R (R (R Z1047 u5 5) u22 22) u29 29)⟩,⟨(R u93 Z1581 93),Z3323,(R u93 Z1581 93),(R u93 Z1581 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1654 u94 94),Z3491,(R u1 Z44 1)⟩,⟨(R (R (R Z489 u73 73) u90 90) u106 106),Z2055,Z3959,(R (R (R Z489 u73 73) u90 90) u106 106)⟩,⟨Z768,Z2414,Z4077,Z768⟩,⟨(R u71 Z1163 71),(R u57 Z2926 57),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z178,Z1814,Z3661,Z178⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2203,(R (R Z3980 u20 20) u22 22),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z798,Z2483,(R Z4112 u36 36),Z798⟩,⟨Z1225,Z3198,Z1225,Z1225⟩⟩,⟨⟨(R u7 Z306 7),(R u101 Z1895 101),Z3868,(R u7 Z306 7)⟩,⟨Z679,(R (R Z2325 u105 105) u125 125),(R Z4004 u22 22),Z679⟩,⟨Z917,Z2700,(R (R Z4135 u51 51) u106 106),Z917⟩,⟨(R u93 (R u89 Z1490 89) 93),Z3294,(R u93 (R u89 Z1490 89) 93),(R u93 (R u89 Z1490 89) 93)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1939 101),Z3936,(R u7 Z343 7)⟩,⟨(R u7 Z716 7),Z2375,(R (R Z4025 u90 90) u106 106),(R u7 Z716 7)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2800 u120 120),Z4167,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1589,Z3351,Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 (R u65 Z1692 65) 101),Z3517,(R u65 Z67 65)⟩,⟨(R u27 Z496 27),(R u57 Z2070 57),(R Z3965 u14 14),(R u27 Z496 27)⟩,⟨Z778,Z2439,(R Z4086 u106 106),Z778⟩,⟨(R u71 Z1174 71),(R u57 Z3111 57),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z183,(R Z1867 u116 116),Z3668,Z183⟩,⟨Z575,(R (R Z2220 u105 105) u123 123),(R (R Z3987 u20 20) u36 36),Z575⟩,⟨Z803,(R (R (R Z2588 u113 113) u116 116) u122 122),Z4116,Z803⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R Z3210 u94 94) u122 122),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u101 (R Z1904 u69 69) 101),(R Z3902 u22 22),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z685,Z2335,(R (R Z4008 u22 22) u106 106),Z685⟩,⟨(R (R Z964 u81 81) u91 91),(R u101 Z2742 101),(R Z4141 u50 50),(R (R Z964 u81 81) u91 91)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u29 29),(R (R Z3312 u120 120) u124 124),(R (R (R Z1525 u14 14) u22 22) u29 29),(R (R (R Z1525 u14 14) u22 22) u29 29)⟩⟩,⟨⟨(R u71 Z370 71),(R u37 (R u7 Z1962 7) 37),(R Z3941 u22 22),(R u71 Z370 71)⟩,⟨(R Z728 u143 143),(R Z2380 u106 106),(R (R Z4029 u51 51) u90 90),(R Z728 u143 143)⟩,⟨Z1108,(R Z2832 u51 51),Z1108,Z1108⟩,⟨Z1608,Z3385,Z1608,Z1608⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1750,Z3601,(R u65 Z71 65)⟩,⟨(R u27 Z512 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3970 u14 14),(R u27 Z512 27)⟩,⟨Z785,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4094 u51 51),Z785⟩,⟨(R u56 Z1202 56),Z3166,(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨Z187,(R u37 Z1873 37),Z3752,Z187⟩,⟨Z593,Z2256,(R Z3991 u20 20),Z593⟩,⟨(R u1 Z827 1),(R (R Z2592 u113 113) u122 122),(R Z4123 u51 51),(R u1 Z827 1)⟩,⟨(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 Z1911 37),(R Z3916 u36 36),(R u71 Z328 71)⟩,⟨(R Z699 u94 94),Z2346,(R (R Z4012 u22 22) u51 51),(R Z699 u94 94)⟩,⟨(R Z1019 u116 116),(R u56 Z2767 56),(R Z4148 u51 51),(R Z1019 u116 116)⟩,⟨(R u27 Z1560 27),Z3317,(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨Z444,(R u101 (R u71 Z1988 71) 101),(R Z3948 u36 36),Z444⟩,⟨(R u71 Z745 71),Z2385,(R Z4067 u36 36),(R u71 Z745 71)⟩,⟨(R Z1124 u94 94),Z2850,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3413,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2353593 ok2353593)
