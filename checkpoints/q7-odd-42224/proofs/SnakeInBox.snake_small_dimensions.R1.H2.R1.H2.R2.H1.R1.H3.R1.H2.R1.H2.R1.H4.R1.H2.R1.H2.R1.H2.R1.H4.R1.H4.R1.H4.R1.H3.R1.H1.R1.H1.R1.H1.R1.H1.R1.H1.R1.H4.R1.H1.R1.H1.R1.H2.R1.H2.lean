import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2479482 : Store4 := (node (node (node (node (node (lf 286739) (lf 7449485359) (lf 14967087323) (lf 141304358985967)) (node (lf 5436219409) (lf 140200551833775) (lf 53332555735073) (lf 3195205)) (node (lf 86871888846994) (lf 468418346611163144) (lf 860233) (lf 138548666662936)) (node (lf 123705863905425) (lf 114912724066449) (lf 60480388137040) (lf 14362001475))) (node (node (lf 1122439) (lf 3288719405) (lf 68725987057741) (lf 141304291655872)) (node (lf 12013723795) (lf 1153027620231053472) (lf 9445746396616225063072) (lf 3244381)) (node (lf 2214846491) (lf 745551) (lf 15906726059) (lf 139648446742556)) (node (lf 1368103) (lf 14430134419) (lf 1859795) (lf 123158724870216))) (node (node (lf 13490069641) (lf 12282388627) (lf 123709890928797) (lf 3162383)) (node (lf 118207768879251) (lf 55531042086981) (lf 7315693637) (lf 3219847)) (node (lf 12819095703) (lf 5436448837) (lf 68726792429645) (lf 1491011)) (node (lf 11812520072) (lf 1761367) (lf 8523833435) (lf 16913129596))) (node (node (lf 647185) (lf 67074370387994) (lf 69825364418591) (lf 3244321)) (node (lf 119307280507017) (lf 8412634141899923931268) (lf 9076870068535266394310) (lf 16912539772)) (node (lf 53330676293657) (lf 663631) (lf 7449927727) (lf 13893107776)) (node (lf 128654538793122) (lf 119311441666201) (lf 141304224768237) (lf 138553498501216)))) (node (node (node (lf 1335429) (lf 7449600047) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 10805715081) (lf 1144019320927797406) (lf 53332622835744) (lf 3227975)) (node (lf 2214830107) (lf 119311039013061) (lf 15638241481) (lf 105563585773596)) (node (lf 8265006124671624773776) (lf 1008921229322190992) (lf 59380607877168) (lf 15301640259))) (node (node (lf 1122313) (lf 3288702993) (lf 68725718556701) (lf 3195139)) (node (lf 204819) (lf 565315) (lf 6778806307) (lf 3211615)) (node (lf 4228112411) (lf 12175328519692063703106) (lf 1941613) (lf 13087637548)) (node (lf 15503515811) (lf 6241820755) (lf 17114783975) (lf 139651399532616))) (node (node (lf 86321394720901) (lf 135802505322663) (lf 139103053717709) (lf 3326223)) (node (lf 100615985488019) (lf 117111747322053) (lf 1062977070778040516) (lf 1491079)) (node (lf 35736342749213) (lf 6241755205) (lf 130307900350637) (lf 1695926)) (node (lf 127555161342088) (lf 51682885550102) (lf 17114833147) (lf 123159530176596))) (node (node (lf 1302673) (lf 4362592303) (lf 123710025195735) (lf 3309861)) (node (lf 118757524684936) (lf 12027664488512367419458) (lf 9076870068535266164902) (lf 12215058456)) (node (lf 88521357631641) (lf 1712335) (lf 140203773485287) (lf 125357211287616)) (node (lf 7315267629) (lf 123709622395033) (lf 1153060609606910172) (lf 139653278580836)))) (node (node (node (lf 1335443) (lf 11745452199) (lf 53332555817045) (lf 9445881518900173848766)) (node (lf 14027071633) (lf 4362584096) (lf 141302345474209) (lf 3244363)) (node (lf 121506840682637) (lf 8560262142083443769540) (lf 7315742819) (lf 10469629980)) (node (lf 352291) (lf 6107619411) (lf 8188084306) (lf 16912449603))) (node (node (lf 84122371432581) (lf 106114751783085) (lf 123709890978005) (lf 3293443)) (node (lf 696345) (lf 1614019) (lf 15504023779) (lf 3342687)) (node (lf 6375858207) (lf 1925325) (lf 68726792478821) (lf 116559775957036)) (node (lf 100617059360931) (lf 119311307530437) (lf 16577781943) (lf 14362992726))) (node (node (lf 95118293049477) (lf 1107989974220161174) (lf 8265136760400524181660) (lf 3227927)) (node (lf 7895918115861830975622) (lf 117111478853765) (lf 129757943210180) (lf 13422878792)) (node (lf 53330676293663) (lf 14832771277) (lf 130307497500845) (lf 15302312036)) (node (lf 3020251171) (lf 9076770979996205891734) (lf 17114816731) (lf 139652204838996))) (node (node (lf 1695919) (lf 69823350956063) (lf 140202833862815) (lf 3326247)) (node (lf 2080612379) (lf 7896134315035445444742) (lf 7047274597) (lf 109961363914776)) (node (lf 123708011454623) (lf 1712209) (lf 1144045712696787118) (lf 13422362691)) (node (lf 96768634470540) (lf 1008925627771322520) (lf 140754468831452) (lf 96768634470540)))) (node (node (node (lf 9463472261) (lf 16040452263) (lf 68725718605853) (lf 141304358772929)) (node (lf 188435) (lf 141300197630113) (lf 8302034753247350751392) (lf 3227987)) (node (lf 990879889489084556) (lf 8560262142083443769480) (lf 7181459499) (lf 123155772080156)) (node (lf 368675) (lf 14430150867) (lf 2023603) (lf 13422420040))) (node (node (lf 110511187370117) (lf 106114751766673) (lf 121510733455517) (lf 3211529)) (node (lf 47830433718291) (lf 1613893) (lf 15504007331) (lf 3285391)) (node (lf 14966595743) (lf 1925315) (lf 7315693613) (lf 126455380754476)) (node (lf 11879637129) (lf 120960776315090) (lf 8389615723) (lf 15302516836))) (node (node (lf 918828892453732493) (lf 8254906395) (lf 69825498701911) (lf 3244315)) (node (lf 1677910025) (lf 125907840311429) (lf 495453140528414758) (lf 14362402902)) (node (lf 53328528777233) (lf 13758931085) (lf 1957999) (lf 12885450816)) (node (lf 129204361732267) (lf 119311441764553) (lf 8389607532) (lf 138552827412566))) (node (node (lf 3288473609) (lf 106115691372703) (lf 8265145767599913156766) (lf 3178801)) (node (lf 10404368998033204142098) (lf 44535120453701) (lf 7047274569) (lf 117657945423896)) (node (lf 106113677893777) (lf 6510223433) (lf 7449747505) (lf 1597519)) (node (lf 1433647) (lf 8255152219) (lf 69827176546398) (lf 1433647))))) (node (node (node (node (lf 141841429446674) (lf 4228243499) (lf 14832853203) (lf 141304358887647)) (node (lf 9731940489) (lf 140200551833759) (lf 53332622934096) (lf 3227973)) (node (lf 119857371906203) (lf 468418346611146760) (lf 128108608659657) (lf 139648178307096)) (node (lf 123708011454617) (lf 123709085524113) (lf 60480388137008) (lf 14362894422))) (node (node (lf 1237127) (lf 4362477615) (lf 53332555702301) (lf 141304157438144)) (node (lf 12013756563) (lf 1153027620231053472) (lf 1859683) (lf 3277149)) (node (lf 2214846487) (lf 876623) (lf 16846282987) (lf 12215222316)) (node (lf 161631296610338) (lf 14698569875) (lf 1859763) (lf 125357748158536))) (node (node (lf 13490135177) (lf 100067571941522) (lf 139103322218701) (lf 3211535)) (node (lf 100615985504407) (lf 11953868503918762827842) (lf 486445941139456068) (lf 10201653272)) (node (lf 14966579351) (lf 6241787981) (lf 68726792233005) (lf 1597622)) (node (lf 15570698406) (lf 51682885648454) (lf 1040507) (lf 17046683727))) (node (node (lf 647199) (lf 8187625498) (lf 105784551419033653416149022) (lf 3178789)) (node (lf 87971199107208) (lf 8412670172895966150788) (lf 9076870068535266394278) (lf 17046757502)) (node (lf 53330676293649) (lf 647239) (lf 8523735087) (lf 116561118134336)) (node (lf 1417261) (lf 123709622493385) (lf 141304224768221) (lf 139653010145376)))) (node (node (node (lf 1597573) (lf 11879702699) (lf 16846119067) (lf 9445881521099734106302)) (node (lf 11879456905) (lf 1581121) (lf 53332488618016) (lf 3342663)) (node (lf 6241361947) (lf 128107132035269) (lf 128108541542600) (lf 10469531676)) (node (lf 8265006124671624741008) (lf 1728595) (lf 1007715) (lf 15302418532))) (node (node (lf 40133852274697) (lf 4362477585) (lf 68725718491165) (lf 3227907)) (node (lf 237587) (lf 581699) (lf 7181492323) (lf 3244383)) (node (lf 6375596059) (lf 1695949) (lf 7315742821) (lf 109962706092076)) (node (lf 12282355879) (lf 6241820741) (lf 17114783959) (lf 14227767375))) (node (node (lf 95117487743109) (lf 135801968320663) (lf 121510330736797) (lf 3178773)) (node (lf 118209782145171) (lf 125907840344261) (lf 129757943210210) (lf 12886007872)) (node (lf 53328528793629) (lf 7315497029) (lf 139104127639725) (lf 14228570196)) (node (lf 15570698376) (lf 9076798002144061571270) (lf 16980599019) (lf 125358553464916))) (node (node (lf 1433745) (lf 4362592287) (lf 140202833862875) (lf 3211559)) (node (lf 972865490711134344) (lf 12027736546106405347394) (lf 9076870067985174806694) (lf 105563317338136)) (node (lf 106113677910173) (lf 1695943) (lf 140203773485231) (lf 126456722931776)) (node (lf 486415151055323148) (lf 1008925627905638600) (lf 140754468946156) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 12819226795) (lf 68725987057755) (lf 9408965512754617893054)) (node (lf 14027202705) (lf 4362469408) (lf 141302345441489) (lf 3260747)) (node (lf 87971467575436) (lf 7969930299079227113608) (lf 7315742763) (lf 13892812828)) (node (lf 811043) (lf 5839151123) (lf 2056439) (lf 16913031292))) (node (node (lf 9731907717) (lf 12953460911) (lf 139103322218715) (lf 3326211)) (node (lf 696349) (lf 1630403) (lf 15772459235) (lf 3309923)) (node (lf 10805829787) (lf 1794255) (lf 68726792478765) (lf 117659287601196)) (node (lf 127005875298467) (lf 121510330785989) (lf 16577650871) (lf 15033172047))) (node (node (lf 112711552966797) (lf 1107986125593821334) (lf 1826911) (lf 3277079)) (node (lf 7896026205551422750854) (lf 125907571875973) (lf 1892455) (lf 1105999)) (node (lf 35736342732825) (lf 15906513101) (lf 139104127393965) (lf 15436529766)) (node (lf 7181017131) (lf 9076798002144061472918) (lf 2072701) (lf 123159664394326))) (node (node (lf 927837191354318982) (lf 8523341871) (lf 140202699612375) (lf 3162411)) (node (lf 1946378259) (lf 8486430125394151096454) (lf 57731273498697) (lf 10201194520)) (node (lf 88521223381137) (lf 53331750395977) (lf 1144045712428351662) (lf 13423370312)) (node (lf 129754184655018) (lf 1794139) (lf 2089087) (lf 129754184655018)))) (node (node (node (lf 13221568645) (lf 16040583343) (lf 53332555767885) (lf 141304224555201)) (node (lf 221203) (lf 106115624206496) (lf 9445746397716005191840) (lf 3277139)) (node (lf 120956816408716) (lf 8560262142083443753096) (lf 4501501009324950700074) (lf 125354795368476)) (node (lf 827427) (lf 14698586323) (lf 2056419) (lf 13893173320))) (node (node (lf 13490004101) (lf 12953460881) (lf 139103053766813) (lf 3227913)) (node (lf 1252017190694215698) (lf 46734412161093) (lf 15772442787) (lf 3342703)) (node (lf 10671579287) (lf 1925339) (lf 8389501005) (lf 138550008840236)) (node (lf 15637815463) (lf 118761551708356) (lf 8389615707) (lf 15435874383))) (node (node (lf 918828892453707908) (lf 4161093658) (lf 53332690001951) (lf 3277083)) (node (lf 17593863946248) (lf 125908377182341) (lf 468430992672604198) (lf 15033491552)) (node (lf 53330676293661) (lf 15906611405) (lf 7449960551) (lf 13087801408)) (node (lf 129204227498147) (lf 119311441764505) (lf 8389607516) (lf 139652339056726))) (node (node (lf 5435957257) (lf 140200686117047) (lf 9371954918371161129118) (lf 3326257)) (node (lf 87421711769747) (lf 468418346611163204) (lf 860261) (lf 123155503644696)) (node (lf 123705863938193) (lf 53331750363153) (lf 7315726417) (lf 1695939)) (node (lf 3288719403) (lf 6241869851) (lf 69827176546366) (lf 3288719403))))) (node (node (node (node (lf 1106053) (lf 4228243495) (lf 14832853147) (lf 141304358887615)) (node (lf 10805715085) (lf 864796144030826654) (lf 53332622934048) (lf 3342661)) (node (lf 119857371898002) (lf 119310502125765) (lf 15638257893) (lf 94568469331996)) (node (lf 123708011454609) (lf 1008921229322191048) (lf 60480387940400) (lf 15033172035))) (node (node (lf 1368199) (lf 35737416605713) (lf 68725987057693) (lf 3162371)) (node (lf 14161240211) (lf 140750441808032) (lf 6913040483) (lf 3293533)) (node (lf 4228128799) (lf 745539) (lf 16040943787) (lf 105564659515436)) (node (lf 11745419427) (lf 8043744303020015894674) (lf 1728691) (lf 126457259802696))) (node (node (lf 7379382255801213173892) (lf 100617327796375) (lf 123709890863261) (lf 3244303)) (node (lf 118208171548823) (lf 11953940561512800755778) (lf 130307497681093) (lf 10470088732)) (node (lf 14966841503) (lf 7315529805) (lf 110016824868412175078228012) (lf 13423263816)) (node (lf 127555161342088) (lf 51682885648406) (lf 1007723) (lf 17047347326))) (node (node (lf 647215) (lf 67074370387994) (lf 105785658228184424664121374) (lf 3195173)) (node (lf 972865490711134344) (lf 1630279) (lf 8781695141208057757862) (lf 85772107743256)) (node (lf 87045020344130017658339344) (lf 778319) (lf 69826438291503) (lf 117660629778496)) (node (lf 3288703019) (lf 123709622493337) (lf 139105067180253) (lf 126459138850916)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 9224371956933029675162) (lf 9445881521099733975230)) (node (lf 14026940553) (lf 35738356162593) (lf 123710025179345) (lf 3162443)) (node (lf 6241394717) (lf 128107668906181) (lf 1925227) (lf 13087506460)) (node (lf 1335331) (lf 5839167571) (lf 1007699) (lf 15435874371))) (node (node (lf 145137145610249) (lf 11215908654132681342992) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 696339) (lf 680003) (lf 6913024035) (lf 3277151)) (node (lf 4228112407) (lf 1679555) (lf 8389501035) (lf 11543371820)) (node (lf 15503581351) (lf 50583239802948) (lf 17114783927) (lf 14228774996))) (node (node (lf 95118293082253) (lf 855784546461073558) (lf 139103053717661) (lf 3227925)) (node (lf 118209782210711) (lf 112713432342661) (lf 127558718603460) (lf 1105987)) (node (lf 35736342749209) (lf 7315628109) (lf 139104127590605) (lf 14362787926)) (node (lf 1400875) (lf 8191327264458147414166) (lf 16980599003) (lf 126458065109076))) (node (node (lf 1433759) (lf 8523358271) (lf 140202833862871) (lf 3227943)) (node (lf 118757994471560) (lf 12027736550504854511682) (lf 1908841) (lf 10201096216)) (node (lf 106113677910169) (lf 1827023) (lf 140203773452463) (lf 138551351017536)) (node (lf 130304007577771) (lf 1008925627905638552) (lf 140754468946140) (lf 139653412798566)))) (node (node (node (lf 1597603) (lf 16040452267) (lf 53332555816989) (lf 141304359002337)) (node (lf 7674638256168252833928) (lf 141300197744817) (lf 141302345441441) (lf 3293515)) (node (lf 990879889489084556) (lf 8560226109437932765320) (lf 7449960547) (lf 116558702215196)) (node (lf 11476983971) (lf 6107586579) (lf 2023651) (lf 17046683715))) (node (node (lf 110510650499205) (lf 12953460909) (lf 123709890977949) (lf 3350935)) (node (lf 1243039678521868306) (lf 1728707) (lf 15369789603) (lf 3244397)) (node (lf 10805829783) (lf 1925327) (lf 8389501029) (lf 123156845821996)) (node (lf 127005875364007) (lf 121510599237829) (lf 2056315) (lf 15034081376))) (node (node (lf 918820095555379332) (lf 1107989974220062870) (lf 53332690034775) (lf 3326231)) (node (lf 1253401) (lf 125908377247941) (lf 61029808365639) (lf 1695879)) (node (lf 53328528777241) (lf 14832738501) (lf 1067481769849749676) (lf 16912924796)) (node (lf 10994736874783114616866) (lf 9076798001593970114710) (lf 68727732019293) (lf 125358687682646))) (node (node (lf 1187857) (lf 8523341855) (lf 140202699612319) (lf 3195179)) (node (lf 6107144219) (lf 8486466157489704943750) (lf 860263) (lf 13892780056)) (node (lf 106113677893785) (lf 5436448841) (lf 7449976913) (lf 647235)) (node (lf 1062946280693907596) (lf 6376104027) (lf 69827243663423) (lf 1062946280693907596)))) (node (node (node (lf 13221601413) (lf 1450033) (lf 68725987057749) (lf 141304291885280)) (node (lf 679955) (lf 140750441922736) (lf 9445746397716005126304) (lf 3178845)) (node (lf 120957017759884) (lf 647245) (lf 16040960235) (lf 126454307012636)) (node (lf 827437) (lf 14295916691) (lf 2056403) (lf 116561655005256))) (node (node (lf 10268844169) (lf 864788446912544912) (lf 123709890928845) (lf 3293449)) (node (lf 1252047977422446610) (lf 55530505183301) (lf 1876069) (lf 3252619)) (node (lf 12819095707) (lf 1053962173398220994) (lf 8389500973) (lf 139649520484396)) (node (lf 15637733513) (lf 120960574963908) (lf 1024123) (lf 15436734566))) (node (node (lf 253969) (lf 8187789354) (lf 69825498701855) (lf 3326235)) (node (lf 88520954929289) (lf 8412670172896167502018) (lf 495453140528185382) (lf 15301927012)) (node (lf 35736342700049) (lf 15906480269) (lf 8523735147) (lf 109964048269376)) (node (lf 129204361715875) (lf 123709622509769) (lf 68727664902236) (lf 125359358771296))) (node (node (lf 3288604689) (lf 140200686117039) (lf 1843297) (lf 3350935)) (node (lf 120407194837147) (lf 360328107062231048) (lf 7047258185) (lf 125354526933016)) (node (lf 123708011454621) (lf 5436416017) (lf 7315726385) (lf 14227767363)) (node (lf 3288719399) (lf 6376087579) (lf 69827176415294) (lf 3288719399))))) (node (node (node (node (lf 1204357) (lf 7449468967) (lf 14967070875) (lf 141304358756543)) (node (lf 11879456909) (lf 1144019871287591070) (lf 436900847076114464) (lf 3211591)) (node (lf 1286173) (lf 110514274869385) (lf 15638257865) (lf 12215091228)) (node (lf 8264866511433774596240) (lf 941365585509941392) (lf 60480119504944) (lf 15033983072))) (node (node (lf 1630343) (lf 4362477613) (lf 68725718556749) (lf 3187075)) (node (lf 945853788618670227) (lf 1597507) (lf 7181475939) (lf 3342685)) (node (lf 6375612447) (lf 876635) (lf 9224444023324234498218) (lf 11543273516)) (node (lf 12282290339) (lf 1744981) (lf 1126035161941164210) (lf 138551887888456))) (node (node (lf 1155085) (lf 105015642742935) (lf 139103322218653) (lf 3260687)) (node (lf 118209782161559) (lf 11953940565911115702338) (lf 130307766132933) (lf 11543830572)) (node (lf 1318945) (lf 5436448781) (lf 139104127639781) (lf 1491023)) (node (lf 15570616456) (lf 47834259308566) (lf 1007707) (lf 117661971955796))) (node (node (lf 1216014783430770704) (lf 1564735) (lf 105785658223678075989245982) (lf 3227941)) (node (lf 118757994471574) (lf 56630687899719) (lf 9076843046387410583718) (lf 94568200896536)) (node (lf 87046200935750735069642768) (lf 909391) (lf 110621361574202983892762670) (lf 123158187999296)) (node (lf 7315234859) (lf 119311307448473) (lf 141304224653533) (lf 138553766936676)))) (node (node (node (lf 1335431) (lf 16040468655) (lf 1810525) (lf 9445881521099197104318)) (node (lf 11879587985) (lf 4362584112) (lf 141302345490649) (lf 3195211)) (node (lf 414348759850500108) (lf 128107668906121) (lf 7449976939) (lf 109961632350236)) (node (lf 319523) (lf 6107603027) (lf 811091) (lf 15436636262))) (node (node (lf 145140366835721) (lf 11879702701) (lf 105181121517887267174711324) (lf 3285391)) (node (lf 237593) (lf 811075) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 6375596055) (lf 1794253) (lf 7315742765) (lf 13892943916)) (node (lf 15503646887) (lf 121510599237843) (lf 16577781975) (lf 14362001487))) (node (node (lf 112711552868493) (lf 1107989974220161190) (lf 139103053652125) (lf 3211543)) (node (lf 6715326495144419672198) (lf 125908377215173) (lf 129757741859012) (lf 1597575)) (node (lf 53328528793625) (lf 14027432133) (lf 139104127590573) (lf 15033876576)) (node (lf 3154485291) (lf 9076798002144061571222) (lf 17114816747) (lf 138552693194836))) (node (node (lf 1695903) (lf 69823350956079) (lf 123710025162911) (lf 3309863)) (node (lf 1269787) (lf 127008023060679) (lf 7047274597) (lf 13087473688)) (node (lf 123705863954585) (lf 1958095) (lf 1076488969238724782) (lf 139650862661696)) (node (lf 130304007577741) (lf 1008925627905540248) (lf 139105000063196) (lf 139654889193596)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 68725718605909) (lf 141304359002305)) (node (lf 1204243) (lf 141300197744801) (lf 9445746397716005191888) (lf 3342667)) (node (lf 120957017759898) (lf 8560262138234951729288) (lf 7449960491) (lf 117658213859356)) (node (lf 1017911383730471075) (lf 102157552558725185994768402) (lf 2023635) (lf 17047249022))) (node (node (lf 10268778629) (lf 11879686289) (lf 139103053766869) (lf 3178761)) (node (lf 1237015) (lf 1859779) (lf 15772475619) (lf 3211631)) (node (lf 12819112095) (lf 1794243) (lf 7315693645) (lf 125355869110316)) (node (lf 8486322024707295297670) (lf 990910679573217476) (lf 8523849851) (lf 15301640271))) (node (node (lf 918828891648401540) (lf 9076653868811560468630) (lf 69825498701915) (lf 3195163)) (node (lf 2214797335) (lf 117111747289221) (lf 495453140528414790) (lf 14228185172)) (node (lf 35736342732817) (lf 15906480325) (lf 1135037413930401964) (lf 17047142526)) (node (lf 96218878664867) (lf 123709622509781) (lf 68727664902236) (lf 126458199326806))) (node (node (lf 2214731785) (lf 106115691372719) (lf 140202699579551) (lf 3309867)) (node (lf 6107127827) (lf 1646665) (lf 7047274569) (lf 116558433779736)) (node (lf 123705863938201) (lf 6510223437) (lf 7449976881) (lf 1695811)) (node (lf 129754184654988) (lf 6241869907) (lf 69826438225983) (lf 129754184654988)))) (node (node (node (lf 107761535877253) (lf 35737416622125) (lf 53332555767837) (lf 141304291885248)) (node (lf 10403111059) (lf 140750441922720) (lf 9445746397715736690848) (lf 3195229)) (node (lf 1302559) (lf 745549) (lf 15906726115) (lf 138548935098396)) (node (lf 160535408902178) (lf 14698602707) (lf 2056371) (lf 117661166649416))) (node (node (lf 110511187435657) (lf 12282388643) (lf 139103322218709) (lf 3326217)) (node (lf 100615582834835) (lf 55531042054213) (lf 7315693667) (lf 3187075)) (node (lf 14966579355) (lf 1679437) (lf 7315497005) (lf 12886392896)) (node (lf 15637815433) (lf 120960776315076) (lf 8523833451) (lf 16912449615))) (node (node (lf 385041) (lf 8187789338) (lf 69825364451415) (lf 3178785)) (node (lf 119307817394327) (lf 7822338331541218279556) (lf 131407143297191) (lf 15436144742)) (node (lf 53328528744465) (lf 1695823) (lf 8523735143) (lf 12885549120)) (node (lf 128654538801323) (lf 123709622509721) (lf 8389492828) (lf 126458870415456))) (node (node (lf 5436088337) (lf 140200686117023) (lf 53332689952801) (lf 3178821)) (node (lf 120407060603027) (lf 468414498119122952) (lf 7047258185) (lf 126454038577176)) (node (lf 106113677861009) (lf 6510223377) (lf 7315529777) (lf 14228676692)) (node (lf 4228259887) (lf 4501428942933745877018) (lf 69826371108926) (lf 4228259887))))))
set_option maxRecDepth 524288 in
private def p2479482 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16f412f49a388fa1872429c08f10a5268620e85da933f12d40cb4995932a24f24cec0b10dd5266e06582509333013408e46258006067c31286bf0cc5265e432875f0eb226562138417015a0ea42de85910bb2064c28888069327076c0cb4659883a2192315c0f9000618ac32c4991806e03aa4c7c5b3019a09424c6c59f0c19262e291860d0356167c127498980460084071498781661c224c2c0c70799260e2db85dc930300f4071497f807a03b24bec8d701c925e64bc806692f7120c17c83c282cb019c0b289798c821afc32f49778ad2182a1e9c36d06d2127a1e6c3cd0b2e0f4a332c6c10cc925d62d782ef07a525ce01f80ec8d73189c33f46478d72191a4b8c40f10c925be22c893685c70ac4171496d81820f3a4b5c40f127925a605b889690eb094412780c310e9259e27a85010f49259613385590bf5258e0a0807292c3100c20083ca92bf010c076495d84f209dc039495b84762132291c5ad0c1e18341b7859f0a46093c0d7856e92b3091c0e0495785020a0c03949558706127a4a9c0c701d525461c682e7078d184601e80948c1f18442c9860e929f12cc265494d8bb616341d6494b871a0f1a4a4c01b0381251e1bc8588928b06b42b684e2928712c427049418076071a49fc53d0bbd24f62db85da927701040e44939872211541e149378b6e17f249ac6bf0c4a000a341c6bd0d0524ce02181c8926302dc1e3463b8d7a18ea497c3d107a60e7c23d492d846a0a72495c44d077a0efc1cc83ee925316f4493c4250bb51a5e34b8328924b14a42f7492387b22202490c44d0771247e1cc83d90771247621b840c90a3094c128821710a1246e2d084ea9233103c47c49178a6a177a48ac593049d244e0218316922312ac256880691e70afc479490f86f20c0a43cc45307a908e617384da846308e411880728cf308b433c8066901717243e285cb0f2e1ffc3e8880b10f21674484490d91c21cf2321c64300cd242e11388fc92130b541de490785ce241625284d6908f17243e285cb0f2e1ffc3e8880b10f2167442348ab8b921ffc3e883e71155211e1de8357108d240e09f81049203031c07448e58a9a239247fc55311b1082e10581de91fb056c14948fb86b2133a47cc37909151a46348832891ef054c14848f5871a0eb2479c4a5098523c606383d091af027c46b48ef82ea0472476c59b11d7142426548e98196094a473c0c704a1239616584c88fff17243ff80b30e411ffe3ff85e30bc217243cb87c510f2239c3b7859b01621c0c0ba88e491cf166c145862101621c0c0bb88e5823a0d6402984cf11c71cf446fc19d0fd11ffe2e487970f8a21e42e580b301621c8438187ff11ba1dbc46f85f091c3089c14948df8b921e5c2e587c50ffe21e41ae8553023a1cf41138147052523760ba85f111b70d7408e40dd81ba0702455c5c90f2e1f1443c85cb0b3a22aa351c1a7049d1a4e351862f865218bc34948d980a607da0cac211032a078246bc13b0209235616984cc91a712c428284ca91a322dc0e384cb099a0d5c00d82de903705bc40d48cf818e094a466c4b10b5e0bbc28184e6919714f440148c98a0a070a45ec4371179231e0bf823b0545231629a85d8918704e4460c08f00e5192e00180b50c4a1afc32548bf85aa0eda45ec39b077922ee25882cf0a06133245cc5010e1d22de16d84cc916b11a41cf83ca9167030c03948b1828e0a42457c39b076d22b625984c89157202c16483b68d1b023c10780728c4f189c34683289153031c17783d0914f157c22c85fe914b1b0431448a3845622861bf8588913f0bd428382f0913b16dc2ec489b8a1e14542614899827e101c23d4897871a0f1244ac2ff00f60bea449c4a509b122462e1825c911f05d40bb8766911b103c1de488b859e1322444c55f0b01221e2cd85ee910b185c417468f8d1e0ca2441c46d0b561832440c44d10ff0e641dc487d88b217f243dc5a1077121e62e585cd067921de13e827f00e521d60d5807290e712c426448718a9e132a437c4b1099921b61ab83550bd121ae0d781c690d317242f4486785de16bc1e848658b7a176a431c5950995218616784cc90bf069c11f825290bb09ec2d6860a90b7005c42cc2b105660c5a427c1ab109e09dc42bc59904a921560d3823f0499214e1068851826e01ca427c27704992136119807290970e6c1dc484986320c5c1a782e2908f17ac2f885cb101521162d083ba908710a42ef484185de139a32bc6c10cad20fe2a785ea907b0f9c07446758d8219d23bfc77f002d20ee1ce80a6907318543b348378ac2156c41ac0670652190c360868e906716841d884cc906311342f6482f8b9217aa416c39907a120ae20f815b090920a6258850509c5209e09d809f019d20961cc83ce904711342f7482187320f2a40fc5290bb120761ce83b8903706040394819881e177a40bc04d03ed1926345863580ce18d43244815832a06da409c171030a01ca408c1610521203e0ad8290901b000c03386290d82190a316c0030c5718b4315480b886e112419e480980d201ac142480780060ca431586bd0d21201621f85e88c67000c31a8632900716f42ec46798c821afc33c480182fa0a8219cc339002d1ffe21d844f06791ff61bb842309151fee20a845509091fe627a87528fef0b3c1db47f589f613d43f247f389f61d423f8c227051d) (q (ReplayFast.packedGroup 6 0x17fc2df89ca94eb170441a4a73857a0bea538c58f09ad29be21b83b894db17042fc4a6b85a20eea33bc37f0ced29a629c85829493173421b85ec909b29a4524895d02d6213414e4a6982f2299e11d82a494cb086c2b74a5194a21822531c4b109cd29862d283b894bf16f43aa4a5d82a20a4252dc2170432182a52cc57505f5295e17486890d2126ee24d84a108e226ea459c95d049e09440da88b294ab0e441c9880694a708fc12082b0908b0b3c42284cc94a3156426b4a4f88b217e2526c4c30b1e0eb2525c0cb0742219a41bc5890b060dfc1bb88369493257414f4a3b8f6628ea523c04703a607aa090c26b0522048412f4a45894e130a521c58f09b5290634884a90c5928fe3858834947b014408e46758cea190a40bc817053504a6131825d025203e251dc785106928e60ae8292946f08742c14a3583261642519c55d0bf51a4e349842c946314ec2eb4a2f86c20d942414a2d855a0aa41d64a2b86c20d9c2c04a298962140c2654a278e5a1c9c41a4a258f6e1e2441a4817902e2572511c15d0c61288625a84ce943f014400f4a1d8d6e159a50dc7c1002a002c00986dc8eb71eb43ad4a198b9617344e44a1783421362377c6ef0e4928560b082929427056424549cf8b12273c1bf86429423185c30d87e2907320e43b74a0f86c20d9c2c34a0d856a0adc2d34a0b86c20d942444a098f86185c3af4a0786ee106c2414a05829a09ac1484a038a9e17ba1ffc45707fd02f645280bc9403049409385fc93ff0d9c1b285f893fb0ab4157859093db170c22e89ec939f16242c18377139d27ee2e1827384e6158c2fd4887910e133a4fcc2b9003d27de29485e893eb14dc34849f384da17f24f8c26d13b127be2af85f893db09d42fe49eb8596140c26449e98b96151c2f7475b80161d6a4f3c58304ce156430549e5820a04524f1c2a5053e09e411849c98ec227224e0c00b1381278613782710c61277e2e1826d10f9277628e856e8d8f1d2400a800b00261b1a4edc5c310f927662e189ac93af138427382190ae12756107856e93a7104420d869693a309b4147437386f60dcc4e549cf8aba1a3a4e6c2e505f5272e22b845d1069246e48d83d4938b002c4e249c9802a004c00586c08ddf17b42e685f10aa6152c3b089c7002a1bba33bc3771069000e001867703a9271e2f685f10b9617342a9800a938b004c00a869e938714a42c449c1802a004c359475b802a1d6a4dfc6ad08c526f61fe862a839f073c406464986c6192417649af844e162209dc4cd09960d5c16f40d38b5215a4270409f8276027c069491d8b3a0ee2488c7dd0336227e3c287b310192056111852d10691e5e153867d10191e4e11a829a8f1f0f341e785af05e51e2e25985a68f0f0d641de478386b60d5c1de477f806602523bdc4a70b211de622b84590d2e18bc3208633095216423b9c5a507791396272859509d11d6e00986c48e530ac41de470d803a0152377c0130d81005e36d80168dbb1b8439446d78d861bba363c6c90e191b0636586c08d8b1b5c3bf46bf8db21afa35ec6df0d791ace36286b28d5f1b7435746a58dc61a9234fc6c70d3d1a6e368869a8dab173448e46d386d6227a19ec6d5067919f6369867c8567009c15942a78d9a0a9a3a1c21b12211b3e012881485eb0dac17a42f186d60bc2179c36b05e51a6636a869885db0d8c17642eb86c60baa174c36305d10bb615582ec85d70aac17542e985560ba219ec6cf0679005600a833c8017002c19e401380260cf200bc787002d1ca63c980168ddf1bbc00b470d8e86005a360c75b002d1afe3c180168d7b1e3c00b46b38e1a005a357c78b002d1a963cb80168d3f1ca400b469b8ee6005a34cc77b002d19f63bc8016866f0cdc00b42b38566005a153c2a7002d0ad615a8016865b0cb400b42b18562005a15bc2b7002d19ee33e867a8ce319f4338465d8cfa197232ac67d0ca918fe33e863e86531abc19440038d5e000a34ac6af0d4918f6357863c872f1af41cb466d8d7a19b2333c6bd0ccd194635e86508c9b1af432646898d7a1a22347c6c10d1d18a636086288d031b0434f46738d821a02033c6bf00cd191635f8672895f1acc25743978d320e5a320c69b072d0ca634a832880cf190403346318c8a019a001c63100052446302851d0ae1234600588d090b30abc488484990b2212246ec44f11b925162d4894493571414439491d8736247244fc2b3113d0e5e1568396895f0abc25742c585520b122b3c3670acd119e1b2846688c70d94231446586ca1192163c2a9058d0b0e15482c28d1b0dbc34648c386da230a16fc2b105bd01160108044870f0da41c3438986d20e221c2c3690709034601180d081a7008c06940cf8046033a40ac211102915be1b7856e836f00940db447b86da11ea1d2c2b507490b7615882dc85c30ac4170457186de15c22b9c36f0ae511e61b6847885eb0acc17a42f185660bc2179c2b305e522661b68898904f008c413499786da0da44d74995932e26ac4ca49bb870601ca4dcc55f11252656059870b0e2221944ca841d0e0e1c8438c89b784f61864151491385de244a323c64700cd229600188a50c9d26d605886f490df141443749b381621ba2314c629000526c601981c0935f12643da49ad8abe17ea4d5c997134a0a6a4d4c4530c25269e20e85d6934b25c4133811701de) (ReplayFast.packedGroup 6 0x12125d5c36d06de17242d68612975316344f74ba7816e0f225d2c0bf04a5239e2d988e69747111c2f84ba18b921f143bb835f173f27b413685c304be0a3c148809b10192e561b5836d07ae2e525cec21d17252e6e0b1863497330dac1b7859b0b2613aa067c5ab019d2e5e1b6836f172d0f4e0c183d2972f09ec3074b958b6620825c9c267051d2e461678310923716bc48d4b8f8c3605f4223849c971b185c3074b8b8f9602c437e4b89815a22964528a8c970f14d44c14b838a922e0a5c2c5530a9600525c1c55100290d6e2f5835b0bd92e0608b811b010a015a5bfc43708921b1a5bec54f0b9a17ba5bdc5750ac6122c241815f13952de616d877296ef098c0f385d88233015c07e811896b701440fb49638b361832045c021054a0a7c106808b12c525b61d0896c8a83150421085de969f0504127819704260a1a31fc63f0d1525e64bc8166935326a453f477993fa1de252bc2ab14ad22a62d988a8931b16b44c64b4786d60dbc2724b11883a24f23bcc3650ef12a861158aa0941f0d845884837941e20da572ca0b15c92c561548b4686e70d941b94a9b86ce2a6a33bc3610ced2abe1b28aae93770f4c4dd49cb86ca272a52bc36514ad2bbe0068b14954b0aa45774a9780122a5a52ac5c1154928fe1568a5492831c4451f4851967a2142468c94111a122a61f088a8920f13bc483498d850626324d8c237136123ce2cc8b5a89e713cc4794b318a122cc2594c50916512cde2d68b3691e316cc47849eb896227aa474c5b311d128462d98b4e9073284441c40d3896e034a4e2c72f13891c361ac870c8da7009c36942f5804e0bd2179c02705e52dd6147829304d2058c3184b698f8a002c5b44b738b2a04ea5b8c2cf07752dbe2a585ea96db0b9c5b5c37909ee0bea5b4c7c5002a004c3524b118afe2c425b3c34f070d2d9627b82e714e329c41e34b638a120b4c598835309a12d860d785b114c52c4e11d8b129633153c0fb498f847626c2420c5070b6206bc177884109ce08ec119898e908306bc2838b191081295e22c845714ad250628489409633168c2ca81af0a0e2c62264c509099122b6167850911592d7e16d84cf110e12cc21b84490015298e2828a6296bb172c2a385ea96b7169412283d4931f168c4c742f1804e0bc24c7c95d131e01ca583cb07008a071a50bca17049d2d6622785f096af0a7414f823315ad230627b855f11812d5625c81a909c52d4e17083bc96a316dc2fd4b4f8742032c1ea4b4d86f6122211cc4f3094a08e25a5caf915652d261bd8302968f0af4403414184a605041274b45828a0f525a1c89907a9146e2db85f883a7156c0e9851a964b0cc45924b418482034259fc3bb07720d541704b3d804600941294b3b884a177a59cc1c3160e08f259bc1ab0502093a59ac2370066072a351c23f0d452cce2d083bc9487290c1e34b3180760b4c18a4b2f833218b2596c53d11392c6658c824f039201044ae4b2b835e138c127825302822a522b2c26f0aca17ea594c03b03950d4e1a98388964f14a444e4b25867611422c2c5590b092c8e3b282270e652c863b582270e712c7e3b482270e6d2c7611f82410d812c6e17783169633008401281c8962b09044ae8b1500e52c5e25284ef09b12c560648250962701040e54b118cee15e428d480d82c60a3412e819103f62032587c3e7077d2c3623585d10c192c2e11f81b304a52c2611f82b2960f070c04581c6960b02cc581c0af0ded2c062db892691d3090447449c181661f4242bc7131381093642b824c91830b9c22c84d70b1617e2099c133118113a62d7850705de13a257fc213042e065a57ec54f110923ee1ae88fa95f70054009800b067a090c5064af98b7214c42ec4af786f2120a520c4a714812bd62ce83bc84ab08ec119895d00e6030c12a483d817e20f2579c0c70b660f6c4164aed8186039a55cc5a915d9106620c8ab895e3105422b8482916716c44594aef926a19fc1614aed8ada09f43054aeb82ae29f2574c0c301d52b9e076813501d12b960ff848b090a0204098863095c701e41814ae1840207f426c4adf835e16c41274add8086072a56cc19b15b12b6e0cd862c95b302ac3144ad782f205ac039407b80f201ec2c44ad582ea0a92346c27b0b5a0a7c14e898d0d192ab655685d895a701ec03b848895a3290c1e14acf81fa1032566c19915512b2e2dc85330bb12b260a382a2958f14d444e4815845614ec40a4ac585ce0f22561c6a908c92b0620984210d1d2afe55585da819f11b41e583cd0b3a0e8406781410c192af625184c29577104c55cc5bb0bb52ade2108ab58a76177a559c5db0bb20d3420986909563051c0714aaf88b6115441a4a5188a62942556c58b09852aae20783b89553190c0548628931b04d409c898c954f02441894aa588be27ba551c2b907792a7e2968a9e9543088c40a8835153f16e42ec4a9d859e134254dc5630aba20d254cc37909ee222254bc05103ee07c429081e0952b181410d82869527068426e4a9189ee2a3e2b08586951b026405d4a8b89ee0b9c1804a8989de157c48249b989de26e2483c55f120d2a1e2c585dc950b0ae42614a83883a177a4c6c98d04a12a064d6858b09ad24be1e683d1125e16940a2898e94ff0de42444a7d84560a4a53ac5bf14e929ee1c683c293eb14ac4fa4a7987320eda53bc55f135a))) (q (ReplayFast.packedGroup 6 0x28e60d08a1384ce09324f1c0a30819271e3e787310b9220fa4dac4491391265e2298a7e92bb16841d984ce8bc7122c1fa846681171ffc2f1891d0fa101be037808a908301bc420495b80de256a4abc06f170924be0378b82902f01bc40b413380de04ca495c06f16bd09560378254923701bc5ab48b380de2bea43bc06f15dd2136037884c90eb01bc497485380de2b5a428c06f1165206e03789e2801701bc005401380de004a409c06f138d08c60378230802b01bc00a47c580de25723e0c06f10a51ef603789568f7301bc43b47b580de21d23d6c06f10a11dde037881a8ec301bc409407380de01ca3a4c03b059a2c6a202c54b16d1044e089811d080a04121c0c035059a0e0418d472f85ae0efa389c01b05c11a6628286988deb08740e5469989622344583436d852e09421b5c7d50a9e1cca1b4c485068612221afc7cf0e3e112c21c8a1a8667113421b844910ad0cae136829084c300dc00f407182c22382037c06f04ce01c43b082610f8209b434c40a59546130a037c36b04c21f0403887610f5a1c4c22687f10e5e0da41b6828f052208ac11181470e9201bc37a814d02c21ed424e86150f8a02942da89ad0f7a06bc5cc40a584c21f043bb835f14061ee40cd8aa880df01c43b08291028e0dac13087c10f5a1c4c22687f10e5e0ccc037832b023a045c028891b07ce0f943da8ba114060b841de80a50209246e13087c1065603b448e83bf0086280c17047ad84c21f04148814702a6056c37a87b507ca10fc4cb436b86d61eb243fc22b14711ec628085888d331f145d587488c3b058c53e436b80e21d8413087c1016602b43a4836b04ce09b45d587c486d71c4c13087c106d20db41478291028e0dac3da8447093a045c30a80ef0f8a0dbe2e1825e86d7088c115877706be0544321880d0cae18a42e380f9066b064412d4071866a01c43e2827b0e910a261bf8a1280e30cd413382610f820dac199807100de0db42f9836f0f620a244ec8a110f7a04140d7891b1732031c37a80af01621c4c3d6844d10620a5c08b436f86de09843e0836d06d22e3c389861b015e02cc37a887f0f590dbe19a826713b61ed219ac2610f820cd434c861d0c3626d43d8874906de1f142d8892b0f7926d64da83348c3b1bd430e89b58b661d2230ec61d0f6a0dbc3e287b108b2164c13087c10bda103c2428147053d187613087c106d20db430e469986de1f1419a82610f821d242d985b10f621ef4495861b0d3124ae2af84f50f6a1164527858b0b1a13641e281a10f3702dc126469983060a7a1b7c2610f820db41b78b8c883f107c47c4335866a1d22332c3790b0d1246319868a87a705d43c9433584c21f041b5836906da2eac3e286a309221ef427a855f066a167c2ce85b5049e27bc0d08b1709ba1ee41e986f50cca28441e580af0d321c4c5988b8f07e20b6c495433584c21f045d587c509221ef42af84f506d60db419a81a109b21374251858b13de0f4c37a866511e6169c1cc80b10f59199637a82610f820da41b687b108b21ed430ecb8f015e1c4a1e9c4910f7a09843e08bab0f8a18743d8845905ce1ed43cd861b07d20f4a30ec36b06da031c4798250866b09843e08bab0f8a12443de855f09ea1a8c1b58071066a0da412781e104821a6430e87b916621e6c13087c10cca08742c185870a520de42f5861b0f69199612680b703820a6c0148037028e036c37a461d833a1cbc11a81f100320702248c36b06de06bc12785a309d5098630e86650ec216f424886f50bb617640ba840f0a5214f439782350f2607cc08b8267039a03bc130449189221ed433287610eee0d7c03883350b7a2a7c2ed85d90842104c294853d0d2e1cbc11a81f303c206344a1c0a90c65187624887b512521c4a248c4910f8a19943b086190c3921fe1f283d28c3b12443e286650ec22e5c3a444918cca1d842e9836906da17cc4a1861d177212440c1897109320f7c1f48bba892312444da87ac89232ee42f985d3128618745df8b910f362f2c2488b470f7a2f2443f87b097230dac1b4850917212f2e2f985d3128618745df847d12d6265a5dfcbb90be6174c4a1861d07ae0f8c5ddc7b10f362f245dd4b95846a26524a1c94312e202cc3898bbf172a1bd25dfc9430b6e19943b0836906da05d424e89a10f692e5605889438f5a1d245df87b1158e1ee42db86650ec20dac1b685b3172a250c41087b507b21e6c1bc8b470f7a157c4d6858704ce087414e4bbf8b6e2f2c3de8b47177d2f2e5e4879b0abe16dc1b4836d149e1ed41f1896b092d2f262af84f50b6e0b9c5b284dd135a02dc0d08267049a1d225e3c5d90a762f1612f828f0242176c1fd8aa092870dac1b784ed09ea250c3de46658b7a19945dfc8c50f7119963328bbb8f7a2d1e2828b47035e1d22332cbbd0f722eec2de828b0ba60db41b784f50bb214a429d852d0242176c5df826704d21d242d686130b3623b4267879b057219941498bc50c46183a5e2c77706be2f1441a807f00ee0c0a5e2c41707ea0fdc3d68b950f622f0e17383c28ccb14f43bb835f0456205432183f70cca2f062c884ad033d2efe2de81210eee0d7c12f828f07f620525dec5bd11892eee4f887c497732b1c3dc4bb7803a07d2215c53b0856177a5dac20300052ece29e85d892370dac1b6836f12352ec60ba829a975f116444b4bad82aa) (q (ReplayFast.packedGroup 6 0x38c0a3816908c115961ed83e10fa20bcc05987210b66031c42f86e311322efc3528037186e038c036814708c32ff45a2426f8356070210bc2170ece09c43ef826f016e031c3e9898707ce1f2444b84610aca2fd605987188acb1d9c3d980d5020e170c136832b0aca305a5a6c2d317ce2d8a4c3c7d30f4213e4173855f14e109be3ef826f130e010c5a64ad1977e30724c3c7d30f661e841f584f905ce261c38c80ab1472117c2308ad105220a3c0a3815701c600a418082ff0682216426d8ae1031e227a568c2670bee2a4c1264ac58c5219ac0d14987874e1e1406a81070b8609b412f825d03222fd2137c3e105e616cc42f8899184e005a10bc27104de2b1422984590eca16cc06383db07c21d8c17983d50b4a085c4c34ac584de09c43b58ad1016e031c3b28bf70ec60f9c562875c97ef225c3b24ad184de09c43b58ad10e122fdc3b280b30ec60f9c3ae84f905ce28e61e1858d0b1e17f451c84da97ef0f6c618876295a309bc138876b17ee1d8c1ed83e70eca1d7427c82e713b6099c12681a115a12fde13782710ed60e9c618876507d6010c4538267049a06ac3658bf6986316cc42f8c3104ce2d1c1268251035609043608987186f00dc5fb4c1d82d201ca5d4c64d016909be13780c706e5277e22c880d97520f121b9c95506ca116461c426f901a09bc1f083e713be1f1a137c80d04e2255461b845908ae0d9460e87d70f021e7c38b84f902b602ac148826704de17dc12681a109b212ac1b9848b0846216261bc95508b20d94229827105e630dc61cc781173d30de2d983d50b4a085a60ec3db183a1c5261ac147065530c62e185fc8e530ad43944bbf807a2efa5fbc0e3167b05a45fb489984822262406cb3d07c230c44aa83650b8609b44064ab1956212125dfc17301c5083610681c0968b2d1c5df824c967b09c41d383eb018e16cc1798b3d1689309e01b8b4d84da22c25a2c3a707d6031c2d9825104a6069c133827105e622645a28b4d184d22c645880e2968b0e9c1f580c70b660bcc10b8b3d8b4a0f54229895493e7001401b80e3028e05cc0b4807303562ff412649558b8627ca10bc0c70b662cf4128825312aa22640d3821701c600dc01e82b5168a01ca619c43b174130c615582ad0f0211641e1480d865620341474c2f80ee25e2616c44f16d130ae173870e985308941494c278d6602cc3624c2584362f72138c2710ece1dbc6128c1f8eca170c60f4c25835e031c4748c0116161b04002803701c61f040e04c218eba0bc427f8a630ed109c613887e318421c64611c5c304da0cac084825e984309c43f187b301aa041c2e1826d18330cac4fd8c18969b0a4401b8ab084e32d340d782710e42056c1498291043a099c60080e1038109c61388c1d82b60caa5a6c107035e16c406a8c0904e21e543e18b4d07d60bc43ed83a714c61fa4310861d033a066c32583930132026c1e28b1b08b61fbc2de86758b22097c13184a704d219d40ea4b4d818e2d34600815117f909c660481af0b6203541388b4d07d60bc41d38a6313be307260fc459035e16c443e85f904ce156412785a317b930763c087d50b8609b412f819b17e93026021850710d52d360d784d30782031c1f088e918022c2c133828f0522051c0b180e3005200dc604869a82b305645a64c1b8292055c3184c198242305e147807d12f109c61388a5c982b116453d4c138c4217b2585c5b116153026280837904463022406c0ad1019255606f81730f5922661d080cb014e2264508488388da031c1ef83cf0b3a0f34013861517be220c10d89550f79304606383db15e60bcc5e5c04301d1225617f8895005923462d181af11a22f2a0d9c3e10365303e3788bfb857e243a525c449115118fe17d830305da18fc0164975818e0f6c579899116111a3613d8b470d1922a6005801517f50e062b682810c2506ce06382ef1152292c28188cd12ea034c1cf8025036a06cc23b82b500e60e040054c0d828e23e25f1c1af17c6298c584825298170b6c1dd4c098c920c02603c1af04a9044e0268112980b140c17782cb062d25de2e78976967f00dc0218b3e98070b6c2674c01835e09325ffc17f02da01ca5fec267052122061ed888097f7004c36b4bf981ce03b4062803d00e52fde0b9807297eb026c3254bf38016004c00a86ae97e31cd42a58ba097df15b45ee49558eee25525f6c54f099d2fae59e87bd0f692fa60d381c697cf012400f4be58f162e5a018c03101d900fe01f8be4901b05444064be582e603b25f1c037035e09345eb87c101c5234628288d097c300dc07440cf87ba033a5efc5c90c2a18225eec4eb0da6138a346c6170b921a325edc6170bd92f662a384ce97af06bc0e14bd58b9e1e2a182c3b9060a0ef25e9c505096222dc5e585a697a311245d04bcf86920bea5e6c50109f61e8a5e5c1af1612298a1afc3a706660d7a5e4c2b911792efe0d58072977711cc5084bb988922eae21b8b689613090458440cf85de033a5c2c44317092e86009800b002a005a446c88d10c92e6600980150d792e5e16d82d5067a2e46009801505612e3e009801500161af25c6c449170b15344344b838c2e20c25afc4b50b4d2d5e16883be8d1b1a3442e4b47804600941264b1b908e20c258bc7c9088e1c5257dc7e3088e1c82577c5ed0a9610ec3ad4ad7825a036a551c2410d89) (ReplayFast.packedGroup 6 0x314423e80b3051e088c58885c30bfa301e148828f00fa3182595c5b116552dde2de8b7697c716c45f141d38a5e074a5f5c5ad17d5244e2838912970717245c1408b8b92022a4dacb1113692dee2ae8b7a969f08fc5a74b2b8a0a2caa18cc361063129061578a4097a716c45e94be38a0a2f8a0e9c5c503a52f9e0028c36969b003c5a64a6b8b62301a441c5ad110500ce0198be692270f8448947498a0e1d22064c241019123461f38a6a8b33166446843818b5a0e025bec43b16f926060bf898091bf10fc46f4b858c2a2e12045c08b108d25de2d4897689230d642484c65896221c2604c03d0381033601180cd00e5055e0ab8292961715dc5854bd185723192585c7550f7e09b45e887eb0e021e44628847d035e0a3c1488c090456088c0a38b0b0fb20bc45b087e717ee25e40938123112d2c2e1ef80c711d22c2c4c886dc97a3314423e855f0bfe0a3c14881270456088c5e84c67895a16422bbc26d0b6e15da632c40f11e9233e2d988ce97ef0a3c148822b04462fda4e2c54d1389318e2a986c698c3049c4bc4a23829a288a3cbc00b0f2d317e15482af0985118e028811481f71ac423140c9819203ec0534a69844e29a262ec07f02cd316e1ef898498b30aac15784d698af0e345e14c55882e176a629cb470f6a00f40c080ec98a317cc14583a7184931262278c4885fb0bf418184f905d930966128c4f812231364ce87629897154c4e44b2b896223445954c498a9a17ba623c3970b2131160d089b88aef17ec14785771139310e227843b115131062278c3f8aa617ba612c091184a1bec61ec0b10f9130960488bfb184a30d63d58b9e984b02c404886f3173d307e0cd864f0ce60b122e0c5c108ae17f25fdc77d01621bb2572c03705b6287a048cae501221d5a5fbc14915b12a062af8a8095cb2b94048874e93a3089c4e84bd989662f625e8c0b312f129be1cd8a6e97371d34460874495b32b6432144fd89fa14e41bc89ae9687051c53f490589e22412588c36706ca17fa572c0910e7e1d1c3a08b9e95a3116457b4ac185a613424daca9b14ea17ea4c3c38b0b21031606283cc807300e460f48df886e2f4243ac1511735194e60989e90acb16742e68b970779124600e82e086e71244175431980fe25e217fc74b16221d5217cc3a11686029a048c3730ede1f8c329872102b602442d881af05260874148826718021a8c05f86a5042f00dc0e0409186e61dbc10b82f90ca61c843f182ff0aca0bd402186e301d203b457380bf0312024418c831311be0b4439e8bf70d490bfe3f687a905e62bcc3ed815b09f20a4417380ab11fa0e9c3ca82ff016e0f1c1c5858f0772136c207818f0c5a2b92329c3730ede085c17c86e30ca616c40d78875136a02fc0618c0905e2298c3f4819d0e7a261c01b86a5047e12e45a749878dc603b40b98bcb00e5194e08387e3074e1b8c3f685650fb6194c3d48043007e03b45738073028e24360d58293043a0702329c79501aa13e417382ff016e0f1c2c78393130d0dee560864285f30dcc3e883730fc6085c17c85b1035e21d41bd802900861ea41788a630fd213fc5fd437b86e602cc390821706e61dbc37180ed15ce051c0b980731796243217cc3730fc602cc39086e30f86085c06a87ed0aca1f6c1c682f90052010c3d484f905ce0f0c4a5830108b602dc1bd8a8d01ce194c56881f90c8d0be61b982170fc615943ed82f9081e10743f787ff18252f2e0d58bca85f30e3447a82b901d203b405b8147078e122c17282f906e20c4c3d44c1f85a6287a20fc15b083d2fde0d38b4c86e7085c1b98c1f10ea30945fb8766984b06bc2d886db006e00f461a80bf0186005c0398c250d4530d62d88b0b04a6090400b4c1f86e61f7c4f8876697ef30d40764bcb845e07024dac0e901ce2efc01b87ad0b4a294c1dd4373842e0dcc4da8875183d26d610b876b17ee1d9422c89b517961d72613c50510d5309625c8c2486e7085c613837310eb06bc2d880c710ea23a442f8be1056530c63e580b30e352f2e6188bca9877010c61cc2cf0a120c5a618c0b71019309e10b856506e53076021850917d20c6418b82d310b6294c05f80eb01221eb25fbc2170ac92e9e05f80e8947311644dac4f905ce2e9c51c497b87160f0a43ac0c710e920de21b89b48d7304b41e2468b871a25ec47a45658b66031c43a808901d20bcc01c8b08811316cc06380e901ce02243d64461889a24742f743c985a2007a138c68b05d1092e2d28b0911e1085e10b876f0fc609c42b287db0fda092c3e883e70f520bfc3f687d107ce1ea4173893909f202dc07083c9078e29c422d858f09b606843f687a905ce13e43e187950382071c10e850b106e2dac2ad84bd06961ae416342ff85ce24e427c879501aa0bfc390815b01560a44133824d0342136c2c784ad07860f1c22d88a485ff0b9c3e1879501aa041c230802905fe0c041a08bf7182f0e4c04c83c697ef21644c3c64b1133063c26d424b842e1dbc138856505ea0e9c05983eb0e42010c3b786e308c202fc0618987049622643528b4d0e7a2fa446fc50911bd2d360e0822f046e01ca44ccb4d0fd222640e349878ede010c23080c3017e261c35286a304ce2fdc3f8873c97ef069c0e0822f050d261e06180430dc62d343f48899033a1cf459a80730356071a44cc30d033a287c39e4461977e)))) (q (q (ReplayFast.packedGroup 6 0x280c02b48878a9a221a608c28b17331eec3c68b95015a1ce4481cb2f12052e1e5c381750dbe038c07680c307d6256c28481ca970f1b7c2d980c71302217c4278bff10ee038c01b86bc96c708242c3495387c2254a5abc3e718d92c3e0d381c2952f0e641ed83b88baf16ec20985d6948f151c5c749638b2a258a4abc5cd0b962e3a4a7c429170d239621f85ec90e30a9414f827912b51ab65d987388cab2c443e6426f8dbe02cc38e87530b5a15ec1378237045e1ef403986a301862f9c35e426f8afa1af454b803704dd15f611f81a718122faa2bdc0bf04822efc5f5446781661f34608875282f71d4c36f846702f61f140be879288cf111c4b887ea86a7176c1a68c8d075233b208cc4ed08fa0c6c233857b0f9a0d4c08c859b0b9a23945c7457b859e113458741198d5a010c36f817518922e3c21d81cb162604644ad446789da119a1a9c7f509da2d5c1a984678a8e253a1a9c76b01621bfc059871d16ae255c27687f512ce11f418d86bd16221fb42e48c490f761e343568739164223843f8861d015a051c0a88467171e0fcc21d83a301fe15ec206845304d2281c41a431b80860b4c019889106a62d8c18d83e105e915ee21d80ff148e0452233c7f516221fb42e4850112ce13b405886ff0a5215f42bd828f0526049432a84670a1a14bc39c86ad96fa310401c8b988cab0cfc29f873916fa21c401c84b31731119e3f685c90f761e34649848308ce0e3c1d682b909a1119e05886970d2218bc32a86890d5a02ec175894b08cd2d5e28084fb0f761e343f58a9f13422ad467749578fea12d40c684ed0ed61eec3c688710e722c8447080ad02a218b45ba46f58ed617bc37a87a507ce2d5c40e86bd07ce29bc1df8957059e1ce43d8c19d0fc91bd6294850106f226bc39c854b0aa6326c67182f7001622f4537801b07ca1f7c28583790dea1ec2671c9e905b622f40054c9b99360bdc36f87e505c222f41de859d073a0ad4632819d0e71326e4f48b99117a173453782b90bde0f9426387df06f214043d8821d039600a418147b18b9a17bc29487b0876f0edc5108bd90736338a637c53d153e17642ef85890b76120464d492f925e28825e3c5bd178d2b3605887cd0fda1eec3c685c9089a21fc501873913c31fc4470814d15990dce4f0829118de0a3a05cc3c5078602e41b94cef883a16ec313894d0cfe0b12225c44b05922c3a676c5110b212ed643285bd153e02a42ec853b0d260fec1318bb504bd32360568c8c99d70ea42c849998086141c0e3417b82f62662674c0b119cf16f44328af90bb20d343498c7d897e2b061fb85909203010c1ed890092072b2c63e8c550d2122d61cf83cb116a11cc04848918a122b0228bc4071205073e2e1859081830e8406083d081e3170c12f889101e203cc0e7427384e6224412f85fb0a2e064404d800299cb2a7c20c842b106a2a840ab4b9185a20b245c84cdf87c6022c66f83e3011610fc1df82c90772169466e82d1059e0e7443d87e90d4a33940ce873d03b6264c2938219035215ca672c3e3087e0efc1dc808b0592169466e82cf0a96238a671c54d0679337e21f8cde89df129427784c299c3312c3924cdf8c2a17b219ec33d002a002c00982b1056a0eda66eca6f0772336e2cb87f899b316742e685cb077a1e0c00582e0926316941c5893104a5335e2a88549139133562de859099a700ac0af80da99a314a45ad4c4b8a96312a5efca4b0bd904ae13a825f025617f2586c5830b12158418c4a6597be29945864ccf83d2161a525c4371495333656585df08421a42638c55b18e1332e20c828f052205245504bdf88d62f7a599cb33099d33262de8659125217640cd864b196712fc6594cc7908e17246124cc5889a17c2661c5f10bda17344ab4cc1865e0cec2aa4cbf8bf217fc0ff8a74997b069c5a64cbb804200dc3944bef835a2fba65cc13501a12f162de8bc4996f06045ff8090996b0b9c27c84da95af049456b4c2982ba30a2659c09d0b2132c615582ad078d32be23283c4995b02c43e788cb0e6132ae13387f095df310457785ea995306bc56f85a309cd0f2602883c8994f15244a7499b8482266a652c06b046e2a5a651c1910c5932860c883fb0c550f2601d83c890f321e453f4c9f85560aa43b88b6b0f19327634885bb15652b361348acc99370d0c3494c99831e1892567c475159d325e2d680730f7a15b43054827873e11cc4134137826e0a1264ac12f08c9324e20785ee90db21b42a68872992313d426c4c6186c60d9453d48db91b617ba292cc410ff1085629282150add1fe619e8c608fe71fe461b87f298c3004c63044458e3e11143f04c8f86ca3222646cc55100d320e3d78c82991714f45414c8986c6321e53d87ae990b05845054c838f0220d263ec4270a86177a55ac427156931562dd8c5483a307444484c199622320c63e87ab04da11f460c4c83962209b43e5877d0f562fda640c4c3069a0eb263fc00d000a1b5a63ec5f30516024462886f698f72b1c3e74c798a52132263bc8df0bd931a62ce85cb0b9a31a263ac5470eb5209e1ea8827081914ce2a185330d2d31ce24883bc98e312ac26b439187ea0e441e14c6f8446288a636c509108931ae16d83be89ef157c27b84d698d32e5c1db4c6592ae17ba588c0b1162131860058015141930662e18c18986f14146324b1184da) (q (ReplayFast.packedGroup 6 0x1b7c4ad42f982f601dc3ef83e50f9a080c3b583530fd6186c059871d088e0be21a9c17b00ee1f7c1f287cd04061dac0c18b98840705ec1b787eb0b7a01dc3ef87bb0f1a080c1f287cd0bb2176c1d48a3506a5080e1b787eb0ea61eec3c68577178e1fb4134826b0406339438e420380ee1f7c0bd8177040603b235bc5bd0bb2066c1a94655815a240a31fc17b00ee1f7c1f28c6b103a1af22fbc0ab0c5a306a233c0bb112d0dbe03b87df06de17dc23387cd16221fb42d6875288cf164c472436f86de01dc3ef861508cd17de1b785f70f6205ec03b87df0bd6211c4ab865508860f9463445f786de01dc3ef85f70c7e1ec45c28a468c7f0cec53245f786de119e4e887ec86df0dbc3f685c900ee1f7c30a873908ce152c2a98b8f086617b2233c36f0fda172403b87df0c2a20143e680b317461c721b7c26d0b861e34139417b82f61fac2de8bb302f61fac1b786ff0b7a02bc1d380770f761e342ec85db153e14ec34983f70b22064c5da417b82f61dac1b780770fbe1e3423386150fda12be13685c30fe209ca233c6ff095e02bc38e8acd13a2119a257c7e5033a119e37f878d015e1c7458d826d023105ee0bd86ff0dbe02bc38e884d0ea505ee37f85f700ee1f7c30d87eb0c321fb42db85d90a7a05ec39c436f910e1f32137c043018e254c4278bfe821b16b42e4827b0c2e183203bc4af0dfe11f41b787eb00ee1f9408687cd01661c740ce873908ce09bc04844678e721e3411a83d315aa099c30b87ed0233170c139410d80ee1f941b787eb021a113438e81190ed6056c25786ff021a103c3dd878d17ee187447e81ff08ce2b643eb845b090904661b787eb021a10dc2248b8f00ee1f9425786ff0f1a1b7c0ce8739046a152c44287ed0b8609cc0f9826703b22ffc14d407786de1fac0868077086e11245c78547115a1e941bc84af0dfe103c4b388f9028e0464014863f0605046621b8449171e2f641da80ec80ef0dbc3f5810d0f9a02cc38e843b089e2e3c2a384b300ee23ac3d24077821a0dbc3f587cd081e02cc38e843b089e2e3c25786ff02320de447c80770c7f0ae45ec4077860623d403b863e8cf701dc18041198232259a257c4af0bef02bc38e44af86de1fac086844d01621f321b7c97102190be646e89570bd9080e01e890d04822faa086c2030cf61fac1b787cd021a1c7429482f90b92208a101c67b0fd60dbc3e682030fea043438e87e50f761e340ce819b0e721adc1458b83046a1fb447f89571046152c5c783f3117a0ae42fb84c30b8627ec4f683770b1e12bc4e78ae30cf11ade10187e503361fd43dd878d0ed6228c35b86ff02c2204450a80a903fe18a4554863915ae04c453f802e8d6f0dbc3e6867b0fd611f404885c90de919ee1018bbd0fc91496292854b10450be6086871d04061f9423e85290a721ce46628461104618842cf859d0b26255c2e683bd00a60b2408e811b05e605d40b5810511ae0be41f745f78f761e3452284c3033a066c2c5858f0e7212bc1bc83030b12160403c8201139629fc2fe8a01051a19e2257c5f308fa1e343d289230fae116443e80b904ce1bfc1e9809086df080c086871d074e12bc23e85f3184a02c437f8175022e03bc3f2819d0e720f4c133836e8acf107448b44af840602c437f87ed0fca06741378738821b043405987cc86372b6c318410d821a02bc37f422d950a22f2086ca970fae0c6c1f3810d0f4905661bc8af115a21164211848902b2052c54d8cbf0b0d04363c687bb04061f94194876b06f208b43f584af0fda2b4422c810d091112be2e48bda8653056c47e861d14fe088c22d8ad88637080c3f2822d0fd62474537819d0e7217bc2a58553171d08b629a8b3a84071aec3f5820312521c72101c6bb0fd60c6c3e684bd0f761e3410182cf077a0e2c43285bd0842104c54f85910652064c257420390ea0a2c35d87eb063612f43dd878d0dbe1e944b38379121221942de842108262a7c55986970d1e1a0c344867b058e0c0c17d82ed045a07e4429811701de097c1018262845b1adc54f822d0b0e159c4b782750bee2b4c321422d80f208b2484c53d0b12160411085d78bae2a7c44e85df08421a3c50e48758d761fac3dd878d0ed6187454f887506f709ac134837b10c921d63b586bb0fd61eec3c68bc68d770c6c3e689250ed621d41df83bd0b422fb439c86bb00e20f9c37f4875924a0c6c3e68909059e280c35dc76b12ce1e941bc847d0f761ce459087f100e226bc470858704121bfc297887501221aec2f98566924b0c6c3e6890914061ce4608871d17061fb44f489251892338c5c78b81117a03bc16787a512ce170c1bc826303ca162206fcbff01be213a61dc3e71875304618d87cd1212280c39c84bd0f761e3405786ff033202ac5ab86330c5a24d43d289670d0a18dc1bc8c110b1208841148631005a052c18187fd058d30463dd878d0a5214bc29f85e90d22185c57887ec921316744848956970f27a45be8a03172e2bd218dc31b110f02c437f431b8ea6221c059871d08fa02442bd890d074e0c6a486c5ad0dbe00dc01e86bd0f7a1a8a18dc47d01221dac36f831b028e243459e431b88fa038c07687530af6031c1f5850906362fa435e4887874e02cc38e847d110e2e1c3a9488781661c740ba8029008600dc01e87a512ce0de418182b9023a30443f5888712ae) (ReplayFast.packedGroup 6 0xa540e485090fba12940e74295852a20a432fc0c304990bf613787d305ba1e84021855f09ea06840d584d910de162c4d682670166038c38c80c310522ec216ec55f09ea0b9c54987ea84df09bc06380210b8627644f7826708a6239c479824c842f1d9c16e874f047e09040d7871d042e005a16ec2dd0ece1d3c2d7871d18110b760d7874e84c31f243f080b10df60bf413087dd0ea61cd416e84ed0a021e8402185b10e9d0b7611380b10f0a1fc414980ad024a02cc0cc856d126a14a432f8c5d0b1109863e482fd0fc231443ff87e301621bec25e80b3033a1c6439a8c4111921d3c2bd81af0fca08fc00b82dd00a20982464c19d11921cd2466c1af0fc9232662887e301621bec059874f02261c6217ec7e10f92314427a87e301621bec17e87dd094a067439a80b30e321d3c2bd8113119208fc29480170986014401b89f8919315ec089823f002e32945ad822f11872f9c1fec0c300e5044e2bd8b3717d621d4034811285fb1f2462887e305fa16b43a742fd89ea1f2462887e301621bec3c287b311861cd411387f1015a0a4c133812501661c6458685290a5e14fc3a782690332079c44f8319185e15ec403862900ea171c343864f0d462fac13180bb002e168c1fe8891099e225c3d082b905f9230e3e48c510ffe1f8c05886fb0e9e2fd42a787c91882280c5be840f17422f6465382b90a1223d416f87d316b6329406381bb0f7a093245dc965049d184611d861090e30e6427385a6800b0014438426f800a09ba06fc00501bd228e0028cb6910f00145c84875800a2cf23e6c0050f9921ce0028c1c8e530014394471d800a1c72437c00517fd21b60028bf88d9f001436746c3800a1b0a40bc005102d04ce002813284ab001412a486b800a246a426c0051099214e002885290cf0014529485b800a26ea2d7c0050b5d21460028a0c9037001440d4231800a08c2158c00505610ade00282b6866f001419b4841800a216a19cc00506710ad600282b4865b0014196478f800a1e3a3e2c0050f891f0600287c08f7b00143de47b9800a1ee23dac0050f6920b600288c28eef00143bb4761800a1d82039c00500e520a6002895a85f306a417c482798522782299c5bd0bb221945bb83fb0a6520161ec83ca8fdb00143f6417b800a0a2c3fa86d70be602441968337067220140bd47f58fea219400280b10d8a103c394480588fa0f9446f833c8feb02c43fa86c48fdb0ce43f647f5800a0ce405787ed86be1ca23f5c2e709f2157c5b280b714262a02269c4d313a90856269821480df2fbc03747e5933201ba3efc4d313b91f5e2698c9e8f9b325c03747bb995201ba3d8c86d00dd1e965aa806e8f1b2b7c037476b96c201ba3a9cc3700dd1d26595806e8e8730840374739984e01ba38eca6b00dd06ce0d9806e8dff301403746f5905201ba2ccc59900dd033e067806e8dc72f5c03746e1980201ba1c0c38100dd1b7e4bb806e8db72f4c03746d990de01ba368c91300dd1b3e5f1806e8d9b2f7403746cb8e9201ba364c8c900dd1a6634c806e8d87210403744e989d201ba35eca6300dd1aee55c806e8d5b275c037463f90e601ba2d8c86b00dd16be428806e8b5327ac0374577945201ba069c0d300dd15ce4a2806e8adf26ac037456d91a601ba2b4c8bb00dd142e466806e8a0f219c03741b5836a01ba0d6c1ad00dd137e26f806e835306a403742ef85de01ba282c56d00dd140e2b4806e897312e403741af835e01ba275c5a900dd139e2d7806e89cb141403744e38a0e01ba270c5b100dd12de281806e8963134c367436f89a615ba0dbc4d3036d0d4e275806e85f3139403742f589c601ba179c4e700dd09ce270806e84a7134c2b94203896e01ba013c4b100dd009626982f48047134c285402189a60bca007c235054100362d58826800b1b2400285b100de008c012824d04ce16b44ec86e2800b1b240078005001a09cc01086a504f62d1a010c5c304e6080c36482f9004e0094007800500460034129824d0b46167c1338021052e262463f80af135a1acc36f88230e8613aa010c023004a0934129859f004e00840078005001a20c435980af0d862bcc36c80e304ce003c002800d030621f400b42f9804609cc007800d000a1b1401082f90d8602cc07181750d650be6007800d000a02c43624273801e003400282f90d81080e37082f90d9609cc364802500460934133827b0dc61b64010802306a6038c0078005001a060c10143538b7a1b340078c7f127a02bc054825d04be04ac65042f9804a1b24011802103822e7412642738dc216f43648027001e001400682730d8a0be436080b10d862c2c35289a10db611b462d42f98d92009c012802304a609342d2826704f60f543718453126d09ce2de86c9004e003c0028023001a20b4579839907ae0f6463f83d5002e1b442298517015e1acc2ed840f1686045a101c96f002d05ee58886c480ef057c244406f84061dac13980770fbe186c0bd818305f203b403780e684e71d4c3f5857706a601dc3ef817b04061dac0c189b70fda2b1c3f2836f0f9a1fac03b87df04061dac0bd8183136e1fb42db82f90f1a24f4401840f0a7a18fc11f8abf04e6165c1338c528aef1d4c17c80770fbe05ec101876b03062bb21b7c7eb0b7a0dbc35643a9837209321b7c0770fbe05ec101876b03062e521a9c2030ed6))) (q (q (ReplayFast.packedGroup 6 0x8bc0994297852e0ed41d780af0e410ed60db83b5052e1fbc1878016876b0a5c05883af0fa2188458d43af802e0a5c187c16106550a5e00b80910dda1bcc5cf8702836f02440db82970e061bcc3768b9f002d0a5e14b82ad055e073c3ca4297802e06dc0ddc1611416204454f861d06f506de048876f189e005c37580a9113a14a449e834d08260e9c2db87590ebe231454f87690d2215b42af8a4f10b2311a078c237045e01ca06ec86f03560374427401781e2005c38c85bd061e078c3d987850bb214d429d852d0bb6106434886670b7a042c1da819e802f005c3b381b7037621aa109c529100506ee07881bb002e1d9c187823503e607c4294804d0f7222743f141bb802e1d9c18781b7046a084c42982a4836f005c3b381bb052e06da0ddc0f110060c3c00b8767046a0a6c18780170ece08d42948b5b0376214c0bc83d3075e1f721e9c1f30422070c0e0850900890ebe29a80f083770c3c00b8767111e0f4c0dbc9a501e1005e07885d30516188c07885bd0bb214a423c87dd002e0c3c11b822f00e608741d786fb05160a3c3a78267018609340dd81b6802f03c41d786fb0b7a11e43ee85d90a52159427285af038200f400b874e8b5f03c414583af0df602442de84790fba2a7c2ed840f0bb20d34294830f0f661e143a781ab002e01d40348bc7024209a46728a3b0e320fcc43a804d0af6279200bc28b012215f42d6830f17d61ef42d1859f0482182c2678017042a2eda2b2c28b0386072c01e81b790c615b4265859b0b4612d40488beb14b606da283c6b719cd07d60ca81f489df09045d24479918a03c21d7c0f110fe1ecc3c285bd178e281443283af04d22aa41fd83b58322098a1d7c0f1153e21fc3d98785178e281440182690a7628ea1d4c50911a90e060bf897e861f03c4465873484ab0b3c61d802507320eea10bc2cf108a20cc1de41eb804e169a060c2ef018107661ec850681e31f8410b81d901e210dc2e685ef0e9e0cbc19d855503d60e6c21b85cd04aa29bc45e83ef05b613142d988670b4d095636d87a1077a0cd416d84c504aa1f4a0f5c2cf117903c60ec82170fc203c41c08735089a06743ee89e90aca31245d0410d91be0ee2078c1d903d61f8410b873501e204345cb830e821b1d9c39a810d0e9e1c741878359835e1b22086c0f10e6a1d3c15c810d0b960c3c1d983b5066a00943e984b31876302c3d0825590ce169c2d682dd0fc5043619a810d0a52151c27787dc821b1f4c2e585e910720b743d0819d04a903c63b380f10219095645687dc81e31cd4078874e83a3151c45640f184aa037c078829b1052030c1d480e281e3113438c87850f66099c13d87c50fc601d40e880f084ab0eec2d28597075e0954076803d04ef1f143da42558b2e1694437817f04ee1ed2086c7670e6a1d3c08683e718da0c3a086c3bd077e0e643d0839d0b2e169406f810d002e217c0d380e104aa0702086c7d3006e038c0618479021a1f8c16e85af035e263a187c19d0fb907660f587670fc2085c0ec88df061e1c4c2ce85cd1742154c1de823506b207da389c76703b2237c2f7855317421d3c2f785530a52280c11a88bd0fba0ae427781af0fca070401b82e0861f0c3c1c0c719015e1bea187c7e1042e07ac3b381d9046a23fc5d085cd16fa208c3ee852909f60c3c116434789720d1a187c7e1042e07ac0ec8767046a23fc5d08b7d0fba17341cd88df094612943a781af09c207040e185a707720c3c3898772868f138411f85a683b31d9c2e58b6f1072152c2e588230e32170c0ec43359202008457941d98a9608d405786fb03e607340ec886f0f26099c12e426f894a234c56c826915c20a3a0f5c2170fc207ac1378719089a0a2c3a784e1035e0cd43ee84fb033a1cd41c085290a96154c1a38ba109c60e6c45e87eb860a0ae455e82f2870309bc38c828b0fd633121a3c44d0a96154c5d085cd073622f46098acf09220b8408d8ca5080e0e0403943358ea615a42b686f50e6a1e842948559044e14042c1426f83d609bc3a9873515d61fc4469826903320d1a137c7850f661f745fb80ab15d6234c42e41eb83d62374137871911a60cd2137c44d10d209ba19acaeb09ea27c413780ab0e9e211c19a85ad04ce09a4305889f11cb15640c7819309b123760f5828b0fd71fac310433591a62bac14782910446042419a889e91a709ac0a482908fd717242f788df10461c6457587850f6602ac3a787eb0fba2fdc135885d84d224423f5c5ad0b9217bc5ec892b12ba219c5ea43478156227a0f5c4f50f0a1ecc294885d0bce1fac39a819d044e1fc43ee82930b06162409285470a9a156c104807f17420fcc1cd883506ea0d1c3d081eb0fee0f9c0c88aa90df51fae29484f503c61faa42ec52909ea09bc2e4874f0b5a1f2439a87eb8a9e154c3ee8bf1094a08b23e4c22713ce1fc217ec54b18ed09be4f887e2842f0bf43f0821704de331c2f5426f8f9202cc38c82fd0fc2085c66387eb0fba067439a854b0aa609ba3f5c5470fd50bf661e82170f921f8437d88d3105208cc3a7884d0e3a09e4061824d10ba0bf43f1485d8b9221741b787df164a21a2469cad50e3202cc3e448c98a8e21a23f5cc4904df30cc2f64261816602b400189bd04c9085e3e4821701621bea10bc74f04c21d9c3f08839042e1f2413787d3071a0b743d0804305fa) (ReplayFast.packedGroup 6 0x1b2e0308cca8d9301845e246bb80c2201a35bc06117ed1ad60308a228d5b018460346a180c22b6234bc06114e91a560308a408ceb018433a416580c20592349c061173d1a460308c1a8d1f01844bc467980c219e233ec06116e919a60308b4a8ca7018458a464780c2274a321c061154118d60308a768c630184559462f80c22aa2313c061147d179603089ce8acb018441a454580c21a4a285c0610c4d11e6030862e88170184347440980c21a5a202c0610c690fb6030864687bb0184321406780c2019a1e6c0610d210ebe030863086db018440a435580c22162165c44f16b2014c16542d9835e1bd213bc2d9064617342e5859b04ee1d6c009801500160ac426785e10d8e17342e580b3109a215a165c11b023a235c1b642778b3615342678355069e0b2c47d82d90646202c2e485cd0ada008413b8b5902360474429816b06c6235c0ba847b07e2213c1e68b9a84ef0f742bb83af0b26167c13b43dd960a0d9a1d7c707073f02cc3a543678e2a02c437242d986ce166c40585cd0b9616d42c989c90a9a133c476856d05b21d7439f89ad04ce0b74351876513360cb21b3c323101617342e58b110eb615344f8856c86c327240098015001605ea191c5cb0b9a2e5c2ce859b099e17941de43218812102c2d3431d88160412069c0b10dcd02462b082210b0d01861d7806080cb0e0c0c2801680c301841b0406387ba0f2a030c06108f21e62030c4b706460c8418e806500c601841b38c8309ce0bbc28581a901220f742b287c301a6111c1e5839f07420ad436583ec86cf194c63087aa812302443df8653080a1eaa1b0c7b701221efc1b383610a6a1512329c32306420c74032806300c211e41d787990ca628ac27d85691449194e23c8799075e02443df832306420c74032806300c214a429a8a250c4712dc013888a8c430bbc402461b87ae0ee230cc44713090b3625c81a905991856086861187a617b2095c5c3025516c61458b948b5f11345c340c187c203022bbc17f0c210436067810c894301ac451447d87a62c5a1f5c47d07d50fc623e83f0830f11f40c3418988fa06220c5c47d0315114623e845087df11f41f7449f88fa188224ec47d0c450e2623e8388870b11f41c2447b88fa11ea00bc49f002d126624c80168937127400b44978936005a24ac497002d124e25080168303060400b4185830a005a0b7c16f002d05c60b8801688d311a400b4435886a005a219c433002d10c621880168307060c00b43d787ae005a247c495002d0f7e1ef801687bb0f7400b43e987d2005a246c48d002d11c6249801687070e0c00b446f88de005a236c471002d11ae2358016888f11b400b443d887a005a221c443002d1106220801682ef05dc00b443f888e005a1f2c48f002d0f8e1f2801687a710fc00b43b58c2a005a1b2c619002d05f60be801686c7186c00b40cf87c6005a048c4790f320ebc06781b3076a27a41f685cd01221eac1cd86db0e8d024604883af08f21e6406781b3076a27a41f685cd004e138c1b2836314f61ebc27382ef0bda185c35643b5875e11e43cc80cf03660ed41f685470aed0ed62078433145e005a0d9c54d0b51024623c87990ebe0ed400b8c850de6010c04885c9075e13ac06784e306ca0d8c2b487ab14f61ebc17781b307c21bfc45a80d311650ed61d780cf08f21e641e9861507690f4e1d780cf08f21e641e983b58f8615a41da43d3819e0ebc1e9802708f21e6427185f30ae6337c3d580b10de61ddc42d844701661c421f6c0150026002c33e43d388f21e641b2836307ba0f8c3d78a7b0f55033e067801708f21e642d783d30de632143af83af1416055438883ed0d861d1a1f6c01706ca0d9c1b187af07da0f0c5c1858d149e1f0a1e9c3e707c20f4a2d7c747019e005c1d784790f320d941b1836109c206bc2d786c30f5e29ec3d589311556120a2d7c0cf002e1d7c1d784790f32138c64286f3008616c2067c0cf0acb170c4ff454589f61602086c59d0b960432166c4e705de0bca067c4790f32337c3d5836506c6033c64384790f32337c3d580b10de6010c1f487c30b920ebc27584e305de1b4444188b501a6212416688b2819f11e43cc8cdf0f561f0c30a85c9075e0d9435d854519121b0c06745458ec20fa44af44798a020ebc1b18361145614a42b687b709820bea202c41d145d0f4e64787aa875f1dd418e836506c60d841d7858f094a12b4202801708f21e6427c8bc30f5e0bec2a283d3058e19fc34189350d420c8418e836506c2120c055842e8a8b0ae41b283610906103c20e87ab07320ef223cc4790f560f4e202801707a61f0c1d784a50f6e0d9c1b084f5145e161c2c0840f083a14a43df85c9140621a43968227141111e61d784a50f6e128c1b38361059e13d463c858084ab0f9c12a440588fa0ebc25284ad0b160d9c1b084f5080a1d7c2c38581044e1dd41918321063a067c33186690cce24d434a86b5015a02ac21685db0a89101627a83d30f860d9c1b08619080a1bcc3a3827b0b0e087440080af0e2110163a3818307a61f0c4db827b0b5a18644c5847110510f4e1d7858b13fd0ebe27a83ae876b2c443d543af86c60d9c26b402f805e2b5a14bc823188210120dbc35b0bda152c5d5409181220a5c37581b70eda313c0578709089a194c3b4819d0e4a304c2e68a191896014c46c811d0236)) (q (ReplayFast.packedGroup 6 0x1e7446d87a911aa236405b80c30f3e225c03980f108a626c4025824703e208540ca47c181ba01643ce88db0f520ec427a80230f46071c0e581ab0f8203c406188d48f831294395823d0a72021c4fc84c280b3236c3d48059076300dc01e869b010b08fc5f5405991b61ea406e875d0ee201640d581a70d3602145f580730b4609145738be701c60f8c3878147131a187413788e1093a1e8c395854f180502161d882db003e00cc02580850e1e1cac076822711fa0f8a1d8c0230f462cd40ce872a80b3236c3d485ad0382071c01180590d3608fc351899f17d61f0411b820b0a422f5451081ef876203b202cc1c70046070446d87a905b6007c0438beb0b461dcc26788fb081e07bc4328059089a1e9a46dc0dd13e21d720cac5ad0c26173c0ca48d9866a031c3ce88d597ce02cc38748b5806e072a44fc5c3149d20d60c1851487030aec2b241bd89ea157c4d6858b09b1037e02183e901d5037606f8005106a037206fc0df037a06ac437838107fa039a14ac7c5053506f614a889f038106e60de8b7281bf037c45a8829052a030c0dc80e2916b037c14d87c5007a070412380e2915b08e451c87e8914721f4394458f85ce32d42c783c6913f00f43e280dd05351b3e3f388cb0e6d03363b5873905b21b3c2cc878d05e200f410d80cc911f0234076488b8b8609b412e488387a6173445e861105c2123c51e45318bb214c43d08630842f142410b487d85b62cca1a2c34b068a0bea435c18102de01ca42ec59706b2069c173893090b7010c4808c3b10b3009439c4849873a0ad23ffc7f9089e236a112c0b1074e1ffc13b8c18843f1efc0cc862d0cfa089410f83ae8d0f0e7416882b48beb0f8c1e9881c8a2b0fa44af44d589aa0bac52786870b7e102a26ac5f509a90c16172897b060913562c884d50a2a0bac421c689079920d6119886e85f3009c27288b705f20cda419c49f0be113562c584d5149d209e02183e701d919262e1887d0e2e17f422b85fb0ab227b438589ad035e27ec2ae89b50c9219dc2748a730e1d20061b18800902b11e44df480b8a1618da0dbc847036e17aa402c43b1859194e29a819b09f617642c585b90b76130c2ef884301560d243298aa48f9b1424430437b85160d6427a837a86b313840d782d909ca0d642cc8141041e03c459c437b82121fbc40587950fb600943e685f705260a3c381816318761ea4402837a901704243f78795066a06ec38147cd8f2a1f6c01285f70e0630ec3d482e7100a202c2ed87cd16d5202e173858b15c232d460b8807831e2b12402c5b90a2217622fbc79503751446288850f08c5042613b87950bee1cf42a7875310461c8405788d315d602ac3818109066a2d5c13487db0f520f743148193031e32d22fbc227074e1e541498147051e1c7413382690e0606645ab85f712ea239a2fbc7a90f2a1f6c178876b0bee0b9c60b864a900303d43e147e585ce129415f84d714b213ca064c0bf177e032403947cd87560d2425e87950fa20b1c19a867f0fb600942858c3b07ea0fdc5e187a88f9302b459747b387a617a23d5c23f04821a92348c45d08ae272c29b85e480cf019c28b87d109d61a4437b87ab04ce1d2c0d7878d0dc21a8c2cf82410b32030c36287cb0f9a26c40ce87308f570a3c10e874b035e15f40e0803d006e2a8c5f546918efa2814054869104d21ad43e5871d138e1cd640185290ad91ad656d86b514fa0eba348c0a90efa09742de828f05221fc44e382230d6a2b6c3e5425d84ba0a3c14880a903f6064431686b48a2f1df4257446389f20b9c26b426f89e209ba033c77d09ea27c43e880670f9e172428b87cb08c602ac469810915d61cd2084c28f0522088c08486911946096a39ac77d04ce09a43a583dd0b5a18a4472860a8ccb1fc40cc82690e69118e3e784630b921c544e3847d089e10ec3f882270eb6099c3a584b30a8e16b4265860b0a121564332879c8a2f27c43e880670f9e067439885170b922bac3d54517833a1cc44f887d100ce1f3c2e484f50efa09bc3d544638b9221a4294854f0e621f242d6874a80cf1df42de88cb10ca200c4628121069a1b24134846304560db403383f70cc62f02231c77d100621941a686c90e9609a413387b3081e16f40908a9f119627c43e8829308c628540ae85450c5e0fdc6334463828e1c5439886f70b5a15ec4c586a30a2e118c36247198e320a3a3f1c33105be2f6224ac55f13de1604229837109291f8616c874a8fbb10cc221875a8fa7110c2f447b984fe1ee44148185054903d63e28185000903ce07980f50d751f0e14e829f02e220a23dfc26b14b91ede141846d0c191ece46986f304d21b2a3d7c171030a01ca34ec42f0a161a723d5caef0e291e866598ada85b3138416c47998b6e26b23c3c40708f51e161cd84310fed1dde12888e7016e25443ed477597021e1c08d476784ee27a462480128ec3020c0e0462189ce0e64310475f833a1d42161c2c30e9f1a0c1e647198526049429e85830e32082437947478a96318a39ac62d075d1cb62ac827280c3018464e450780c2141a32ac0610ca909be030826e86e701841b9415980c205622fbc0610bed175e03085d68a670184299471d80c2209a18dc06106351c660308c6e86530184194437b80c20dea389c06119191c460308ccc8dff01844fa46fb80c233a2379c06119c9) (ReplayFast.packedGroup 6 0x217c025802111e6114c02486c517ce1c5409c8238809301245f382a705620ce419b832d0d5e19640568a1b043e2fb434f404990561acc01b8b4301c500fe00885b3018e217c06e803f0d820904474899b011206ac0d783e1004200ca01fc0c7006e00fc035806d035608345a2403f81ba031c5f3870901ba031c01b80e907b602cc3b14033818e0e8406480a7142204f42038102802300443ea80490066013c0d3823f09e2129401f873305720212024c04f047e069c01f873306f616b400887d501ba1d9425c84fb0091013e00887d5033a013a042c5390985013e019801106f616b43998085048213bc5f5803d046e013c00382e1107a0b8a027c33106ae013c0fa40858e6600cc1bd80850562024c0e089b101e21ef432f40938e660dec0428033179600440d780930e2e21d446180ed166a0c340114093835e00443ea80dd0eca1e04047c26f0456055c13740338066024a024c6cd0ab229a2019c37b0b5a00cc0d784ef007e168c11f806f0d7e26c43de807301861b8201fc37b0b5a13bc0428beb028226c465e86be806700fc00880dd0eca00cc011804307d22b9c10a403f80660044011804306f600fc1f387c701661c5c2bd8049143e1afa024c23f022500fe01980110046010c36987d506f60c4c0248717011e1f1c2b387d90b92310401f408f889600fe01f8388809303743b280110faa18743c0826e80670dec2f980dd0eca00cc0f78beb00d200f40478315197a2cd40244315811e00441bd8beb0faa1ccc01e879f01ba1d9429c84fd030203b41f184f30f8d023e1bd8beb007a004404787d483df090411f86bf03de2cd4049c0930e6507be120823f0d7e00cc178837b0b5a03743b287bd0f76024c39988b5045e230c2994093802206743ea403380221f541bd804300662fac2cf85a5048208fc35f88d10f8e23340128317062a0fa405985670712067438b87d918821cca019c04300221f54019808f835e072411b819d0e6500ce0218025062a024c0e5401180220dec0218739004a142427a81cb043a023c169886700662fac11b8732811f0c542688371138500ce1bd85ad008603743b2850917d20b4c43386bf017e32ac128401186f616b40198011047e069c25a808517d62cdc0a0899f169a07040ef8733011e14841d887c717aa07bc26743b1866200241d388cb05be2f643ec403385e21dac1bd85f301ba1d94019804982121afa019c2f10ed61e7c1bd80dd0eca00cc5f585a30b4a01243e382db116e302c26784ed07c604e429483790e2e26bc572873280930dec5f5859f0f7a00dc178876b0b5a03743b2878102721c5c05688c300da06ac5e581c10e66083c10f86130c160f9410a4033806e0bc43b5806b00660ec438b8875177e03b4178876b0f8e0ec438b804900d621d401b837b01ba1d941f580ad0c321dfc238848d12b2148a30cc0750f0208dc399866511c204943f8403385e21dac1bd80dd0eca0b6c019853382721c5a250cb2901262cc21d8c37b01ba04e43b2437b86f603743b287db01aa1e041c9c26d0b861a4c2fe89fb0d590dee06e876518461f6a11cc0b30efa30d43e84139809600842f985ad021204e419a80c710be08e447e815b016608743628037101e070413388e7132e23ca11cc3df0c3104e62f98109010a16b402584f501661f1c11c88fd02b6203c09c821d04ce16d42c581c1034213642ac89a8847302141f18ae7047104e62f9810900960dec5f5823f0d7e167c2d187bd01661f1c05580850f0216b447e821f043a1ccc0e081cb1796091403980e30272184c3ef8c0300450dee05987c7015602143c0807500d208e410f826f02b6249c39987d50fb232f42a786bf123221f211cc08507c60852042c037007a021435f421581ba03b40a38181052601cc5e58b2284170b9c658816f878e0e4c11c41498f2a082c10a87db05ce02ac0b786a5029202dc11c4149831a02ac173879501aa215413382910292229411c416f81560b9c3ca803702de08e405b80e28473290c5388207100d05be05582e70f2a051c149829104ce07fc0b780b7100e290a0b7c4a1049a2d140d0816f115a02cc1bd87d0842b0cd44e0420b8e42082c3ed80c70b66217c4f986a484171e5406a82e70416305c0cc86290c96193c62b894b025e02ea105c0d505ce1e5460b83b08213012c27a80d5012e09041058beb0f2a042410a872104721f6c1d8c1b9031e18943f2864a8473090446783a10356032210ac795017e090404b80dd01661f4419a883b0fb606e40d0818f049a2b1409e81f9050d06e665a8239095a1892084c24104162fac3ca80bf012e001c025819d0fd2066410f86330a661fbc08487d101661c840bb87f101c6099c3bb81b90499082e01e80bf04161284071420b807a016605f82410b5a0854128404b809603743ae80bf0482016410587a90b5a091e5f58251007a085613388b08417090405f883b01de03743ae85c304da097a02cc0dd0eba01643ce4195833a1e8a02ccb110f5202cc2bd870e8097236c3d483b100b2012c34d823f034e15f45f581c7046e008c395899f04160cc416f88cb17b21e9a025c05911b61ea41d880dd0eba13d43e0804b032a1caa025c8db0f520ec45e5804a832b1e743d4877101aa089c05987f10caa1c3c14987a7028e049413b80e301da031c1f5843f076a27dc586404b80b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c08c40eb835e138c07540cb81961cec1258bbd0e6d092e189873d01961cec2db873105c6092c2cb84e10b66157c4f78733149e117c166432d8b0616040ff8081810219e2166c73b0e621c9c4328803153e2afc1a6854507c60b32171c73b0b4a090411f869f05b62232125c24b0e7a0b8c3c6855f049e068459384dd09b2128c2d383990e660b9c39582cf0991092e27a818189c206bc2cc824e81971cc4189873d05c6092c065839b030225742f740cb81a61cf41718335065a0ddc065869f05b60dec2d184cf117a06021bdc5a703d6128c27a855f142d032e12085a703d6128c27a855f09b2068412b80b70196277c3994377847e2d7a19cc44d11de2ec40438ce300ad0cd61e98363106217a43828181015e0e6c37383e307710cb606984e10b6613d42af87330b86293c1e98363106217a43828529015e12541f186e686530d8c308412d8abe13d42f785ed0a520d8c444858308b2229c527808106ee07fc406812d0d2d092e39883130e7a034c39b84fb065213842d9855f0e66092c12680b7101a1164400432981a60374373873705c61a8c18a85a504821a7c0578705089a208c3b98783003a155408e811b06760c860b5810485c7167c2c982e304ee1cdc18ac78d188a093a171c5930b3e0b8a189c73101a6037437385ad04f60c4c39d8b83015e1c12189c6a30ba616f417182410d3e23142ed8737081e2de2171c73b0b7a034c35180dd0dce1c9c3c6824f09ea17640d085290a6a02a439b88650c4a103c0c988a3042e136c4cd872b05ce1cca166c0af0dcd0a9e432840f166509e61da843f10d1092e0d08893035d00be054887f0d6a066c0a68629052218e4017420789ae136c10381a2841b0e6430d41678152201a069c7250e4e08343988b1101a602c439e80110782092c13c872b09fe02b40598adb0fca1c1433081af014e024c0e0807502e62efc10e80ed016e0a4c1f58897024e059a13cc0d300220e3439384fb0336233405684a50c6616442e385c508120b04640424b841a1cc4069801107821c94588873d0e6e092c02185090e722fa401280b30e0a15ec0e3869f03561284461424b8e6e083439880d300220f04393872b05e21dac0568278841b1c9c10686e700220f04125873b177a1cdc42d872b05e20a9c3b5424b841a1b9c166824b09e213fc466872a859b0044393873710b60d6439582a785ce305c13ccc990371092e39286e704961efc39386930e7a0a9c395804307ce016413c85a5047e234434f42a78e4a1b9c008824b03361efc39386930e7a0e9c15381070c96027404d8099182e0f141738455035e029c049807506f2070433a821d0b8a1624147853704d2289a153c7250e4e0ca438242798e4a1c9c5f58b3700ea00f4076814710ea0a44382825b84d21a82125c6e707a60f8c48e872504961cf412d8c230e09096e3928727020e0e4a125c3b50c2108363928727041a08e60548a050336057601982690d6900ce50280a911ee09742e38291051e0574317862b0065083610682390e4a1cdc1258727015e02a4502862503220974148828f04b6171c07c865702ba088c1ee424b84ee099c136873d0b5a0ed43d9860d08d6060211cc20d0ba60e9c392872702c21a4c149873d015e02a42d685c90e0a2814148844d04ce09a411586b507ba1cdc34082170e56140447c837914fe114c1fa8613085e15641a68580841b1c94106873a842b02bc37d420d8b7a176429480af0e0a1c9c12e826b0bb6103c054820d0a0e1cdc312887d031a064434f8263073a03bc3ba420d8bb617641a68727142a104c32141fb87721a1c1df41f589c60b320f7c4b50f9906062a389c482df10dc457415781ba1b9a0a4c5a50b2e0e741cc8cb904a104f628480cf108904e62848a9c82071d8458c40eb84f21f14414893a81c30c8420640df876a17b2064c3e705a22a9c01840c788d610cc24d40c385e20d4a049c03d006e010c00885f317d61ef405385a510ce093427a804b016e038417383bb1296024a053c1af09c200441e08beb0f7a168c126806f07f9024e008877d0fa21ef412680b702dd02260d18671081102162d285970f6901262058ac2807f162c12f403383f6096a008c011018e16cc04283e1006600840d7885f11d200fc159403380220224024824111d206ac01940898092004406385b301120f540a2808507b6013c42f80930d8a0cdc059847b0d662efc3de40938022031c01f4089802216941d085b3018e217c2ce8851007f00dc0248267116200fa042c049010a051c5fe803e810b012400880c701d62644021803d0496233c0d581af011201ca027c049002216cc06383df009e092c46781ab035e02143d6807301be02260a280211309021601e818101d5013e00883df018e2f82024c0110b66031c47385a500920f7c12583cf132211bc0c08b448093012400880c70dc213c4252824d034200fc19a84bd09b2239c2d284db05ca23c41f0804b009e0afc44d88f308a60aac06a8c190b66266c0a480ad033611dc3198b450c8e00f4558404f8022239c2d28049018e1b8427884a5049a068401f8335097a136c17288f107c2035460c81ab0b66266c42f86c50fa22f9c09c87148093012400880c70dc20cd412681ab11ce168c021895307c221d412583a91861012601f8011018e1b8419a824d0356239c2d185b31336) (q (ReplayFast.packedGroup 6 0x1bc41ee85010452148a31ec6330bd9096e469825a8b0b089c47087f1028e099c24d860f06e21612319c433088622a2315c0cf0fed0e4e3768c230725186e50180ca8c3316cc1894615873221240f782f08b33089c03888fd0dc9164e3b780710e05159e1e985ee840308042c444c58a6a13ec1bc84c5040308042c042c598aa176c2ef894d0b720d2c16245398a122b7200ec4cf003a2c62299c2c705f514c62198bf28a432df406542b3802a002c00982b28a3f12e415b44f38df202c43e344ed8f3a10743d344d784ee20fa222c4d70886111226bca1b087e215a26ac53d0b05132633b858083a712ac0e944c785b213840d78599117513162808946896b116c35c447180fe19ea1e1c459149e0c142ff858d09aa0f0a22bc421146110460d7869886bb0b9c5288c56867f114c1b8849a817b02f438f85bd118a1c6a05ec71b017a1c1a19cc5ed16de0cca05ec0dd0dca067406582350d1a2004390833f05360d7405e833886bb03740d784e10f1a09343518241026a1acc4c78186867f13ec13387c500ea192219cc9b90342070a05ec33f0a1209dc40083310b8627f44f6828b0abe27644fd8a4f04ce02f4065823514060ce414d840f181a1c3a05ec1e3015202c40cc802b017a1c3c669862e867f13b4400833113da170c145835d0e36157c4ec89fb149e099c3ea85b30d46266c35783e503c60cfa1f2c28b0196020411a8cd086bb008c17b84ed10020cc42e189fd051606744f685c30abe27ec5448305149e020417486890dfd0cc634683310e4203741abc0af0e050cc634684f506ae1fa447184a50d1a0d5c06e870301620cc43e8435781ba1c0c1458339067f02c4015433984ee08d42a78a031632044440b43318d1a1fa411a88ff109a0cc429485e109862f2414b4331889a17bc5ad859d04922d4a190c2a90e9e0b1a18ec7b30b9617341b0884686270f5c41043038606122a182c45714d90c0e1fa848885a305440b183dc859310441d64271840a068a0f2c207112a18f433741958b5a16ac3a6413f84ee10fc501412d965e1c4204fc07b005900ae015844d001a032c04f875d0ee22e0c3d4819504ee27a4624832119c62e5c5c0839b01fe1ca43a2834706ee16cc096879e813f00ac065809f08e207940868471089a11541f2409f813e00ac138813f09ad09c604f802b089a032c09f82491046155422682491046147428f8b8304e2165c226891f170606743f487510faa170c22c830513de06bc1a9429984522282138c249123e0ef4168875f10ce169c270819d0fd204143ea42498b3a172c2e68887077904fe1678320813f00ac065809f027e0924164844d019e0efa124c49f0b9231240f2413f8592113457a8830820b157c44f409f85920cc4197844d077a1dcc2cb859d073a1ffc411816b06ba041408d402b801a032c015809f01bd00ae01580df833a1f2a015c7630f3a00ac3f085590c2e1f441b1889f0f8e1b0c3a5402b8e960d8c30b87d10abe227c27a877d01ba1bdc4fd8167033213744a18270801b032c00687630efa1d2c06e88010d1a1bdc3e8850106f206740cc89430d0a27ec4f6862f045200ac5a485890a7e0b1a04fc277049631242f5843b18e9020e19f89c880330ef425a83be801b00345c180df089a0bdc1818019104616742c982770b9a24741de8491023a046c477816b10a605e414c813f11ae0fbc18e83d5000e00840228057835a070200cc2f7060611342f08313003227a46718b8106422e5c1cd80ff0e52020c44088ef00ae01ac0ef8249013e2602124c339047e0ddc124899e8107113417b8303062600646718b8113d20c845cb80ff0e5229bc1cd84c70bc20fbc1ab811d00ae021c04184c50b660dda262c529170607140d48a990ead0d5e22682f706060c4c1908ce3098e05e414c804503950c862268ce313d222f41de8767002a0ad2189c44d06ae0d743c183bf11de12d200cc2f71982113418983bd077e0e641ce83ef11de05d408b801900ae01a4082401982ea045c660801911ae038a189c2f7089a1244170811d0236001c1904303889a092c2f88cd91061003606f844d019613cc15c84c90772148441188310a520d5c24f83790a020bec18185890b020b94014821d0ab2067458f89e9172e338c26384c50eea071418980ff05ce1b043b281a707b60032290ca190b920d5c41944c9889a032c2ce839b099113ce22688bd077a1674264c1e507cb31244f489c881bf113406584c901be27a40f2c19d0ed1037e27988311046113429084f31062037c3b788230a52113406589c914de0e6c280875907c60f94375840d01de170c09589fb04c606640f2862f0a470df42c4452186ae0d741df848f023913ce13b84d78ed2067406544c9889a0d8c194859d0b96173426480150026002c39444c9889a1e0c2f844b587320fba24ac02b0cf112360d6893288e30d8c30a446f8a6a13ec556445f90d6126222ac0cf0f09029627884a50149112e0588c18880f1674086827718e5037e21f80de827f04fc3c343cf8b7a14c21d8c581040219e2153c5bd103e0a9a1bdc3b517190cd629484c7098a1cb42c0431389d609ca065c0cb0e450b163a782c485c716e4166c5bb079902062c180810b01092e13b85ec83d709dc0f541578b86099c4d680ea81a70fa44b940cb81a6032c058815681970c4c065873d04ce) (ReplayFast.packedGroup 6 0x6bc0538749080613bc15d871a80df0894037832f074b01641d38b110e4213ac05886e505161c1c0d780a700221d2427783c10e360e9415dc19d068e0aea197cb110e4201bc02c80b10dca0a2c383833b065e13ac0d780a70e9213bc034803d0aaa1a4415dc65f0d6501be02c822516221c8427580b10dca174c2f6835b00de1824306850310ae100c38387bd035e0d1c01e84ef0d661ce42aa865e80df01641d38b110e4213ac145840108a21114223846d0a3a1b7c10186cd00de06bc14240d38a5211ac2c2405986ce1c2458887210e0e1c4438f80b10dca1c2c05680d305760164314861d08fd0166021818d0332066c02c871b0d66153c448447f86ce1c2405886e50e0e02b40698011071a193c25a815105a202ec44b847f09ea088c54744b585260a440ff84b507b90aee1b3870901a61c1c30e870f06f213e405886e50e1600446158b6d151624e463882bb101600b21aec5ad0f6d034e1b3870916221c8438385ad01621b9400883c1004a0d741f4804310e61c6c0ce86d310d62ba4069807286bb0d9c38480b10dca1c1c008838d0e221c7c39083b50b5a0894385870f185613d45e1835d129604bc2568b888e231c44401472380221c1a388c8650baa1c1620b8427015a0d5467543678e0e0e9c06e83668d2b064c34a86248a8706a40e2412d825a2b2c59785430c611bee0548adb0cd319a42a082e28dcf00443a646e18e021b5e05887ce8c831bc4058879c8a27144c13145198b2214641314527813a190225dc76f01ba1c0a0f1c01503c5076e25d81db0a4d1a6e11a82a483c7004c00587f50dad032e2e5869a814b0294065401d803a032a081c103019500360f1800c8da72f2c06546cf9632032a09fc13f01950ce619c80ca8d87078c36746bf8e8e032a35ccc3f019506de0db80ca8d5b220c06543c98792032a34fc1e31959044e08980ca85fb0bf40654297852e032a078c0f101950b2e16580ca8d372dbc06545258a4a032a007c00f01951a6647f80ca8d2f2fb4065469399ae032a348ccbd01951a3663280ca86a30d4406546879986032a33dcca5019519c665380ca8cdf1fcc06546658ea6032a330cc41019500e601c80ca8cbf26c40654657966a032a325c92d0195192657e80ca8c87206c065463d9026032a309c793019508c611880ca809b013406541d783ae032a0f6c1ed019508be11780ca80b7078c02d41db83b6032a2abc1e30aad152e2a580ca8a931524065455583c61552028c051019508d611a80ca847b078c11e41df83c6077a029c053019515462a880ca8aa7154c06541f383e6032a0fbc1f70195153e2a780ca846f08dc06545438a862cbc17145b187be125a26bc21b06dd0d4625d899280931ab4098804883bb16c40654017802e125c1a88386834b135c0654197897606940ee819682db01b40b6886c8bf707040e18043004507c60f880ca8bc716cc01545bf80221cfa2d7c5bf1465079e0f3853f01e6098a1b5c7d90faa1d941b5827706c617aa2bcc92f0195148e3e587d50fce220438d44c78bc612221f2c5ad0055061e270802a826b16042c386ff0d1218ec176830100f200b2052cb6f17bd00ae05286eb0c6600ac37b86ed026a13d40c389fb13da157c08289d9060a1be4133899b0d461b5c26383e501661b92263c4f5062b074c33b8ccf0991061e37b8331026b18cc09a868d0e0504d60c385c30269061e28084fb0de203ac37e4135835e131c37e819d019608d40e181c109c600a4607402b814a1bac1d386330dda1a3438181350dfa061c29180cb00560c54372452384ee153c11a8a03125607cc52581db0dad0c562e1812b13f6131c2af84f503a6066405583050d7614fc2644187814a1bac09a86fd04ee1a3438183a704820e743c58a4b140617bc065802b0a52148c3724135814a1bac34687030b8618cc37684fb13da27ec0ce80cb026a11340c382670f8a17f42fd80750aba19e43484187846a1a8c18a829b04821dcc42986d700362f2a09ac19d019608d44fd89ed0dda1b943508119033601d40558267158a0a6c4dc8187035e04d412640a587261c0c2e486330dda029437b80b30dca02b410f80cb0c3a121c31d8adb005a1bf45018753188613d46538bd90a120ae448786f0890f18743df84158cfa088c1d740a587261c0c2e484150dca113431e8423047e121c37e819d0196208c2928529073602941a344878c661054372844d0c7a0e4c30e86ed074e108c0c6864b013202743df87030b92280c1bb80cb0732089c37c82930cfa0f1c1e281ef0c760b9423f86f1005a2a2c3b544238dca11341d383930e06172431986ed0f7e187421180cb1882208c2d785290a961bf4454819b117a192c15c809d0136130c2c5867488471bb40ce8227043e1bf404b821711461bc42948946882b18cc376815b0c7a0a4c148826703fe09ac055821f019618cc0ad83930e061724376822b0d42101437e86250ea612b40c784d90ab215e42ad861308a6121c20a8423081118f627a850109f61bc42b486fc8c6718f406586430c921c0c32b86eb044e2e4c32186490e06211c2f585ed0c66147430585ad0dd1195e3dc87c28c7b190c32488470e0620bc2a5863c8c930e4c37588010dd1191e3e2829c8c870ed41b1870303030e4c37540eb81d60602291c6ed13f604ac0ce86fd03322c1405582170c52))) (q (q (ReplayFast.packedGroup 6 0xc5c16982c2825f1d5c027822f071a0354084879505ce2f0c4a5812f01662e240198199027d08be3f481090eae0674117870301ba013c16687d1016600cc57d8177023a145402884fb0f521eac3f284e1035e1e342778141050e1a9428f8afe859b03741e983e30bea039c1dc887b03561b4c2cb8b4f197508be3f4819d021202bc0198afb01621f4411780cf021a212c14b422f8fd206741e982cd00a61a6408e811b045e04ca166c2cd052e172c5b442cd8d5a29ba084c7950fde042438183290f5202a454f83330fd211bc4628adb057a0b32199c1090e060ccc05887d086670ccc01983290eae110419a876b041a0bc219ac3330fde0ca454f87a90a0200cc22083a70f2a08343ed82e7018e2192199c10906ad0ca60848703040e1fbc084870306521fa405887d1088218ac2d087cc86531e5410a42d7806605dc28a42c3974e1a92104c441006504263ab87ef04121fa4084885b0a2a1f440bb80b3006504263f7875701ba1dbc10487e90b7a013c1e087a905e21dac2ed840f0e0a17643e8852907c60ee4084885d1145092e02783c107d2010c42c887284131e54329850681cf21ac07680e7007a0ff2103c0af006506c613b844d0c3505f60d2849f027d04f60d881d7133d04e6207861a824f049c0b2413584ee17b45ae8bb8825b0dd42c340bd827e00ca04bc17d0065016622186b8806700cc02c80bc80ff0ae44e6833480b301fc38f80590e2a04b4199809704ee00cc3858329049617bc30b85290a9a1c8442b89ed13f60fcc09a84f50abe074c264413580b21c54096807f0e3e09dc19985ef0a9a215c1cd86db0e0d04b603f871f00b21c5409681d10e1d04b603f871f04ee025c2868547025a00cc2b6855f110a1c82096c0590e2a00cc096870b0a020de42c085870a7e08a411085eb0c2e1c8418289cb128229fc09285fe825b0d8c3d9409780b21c5403f871f04ee00cc30d835f0966192439081a506c6153c14582350d2e15b40e881f70abe13d4387870d13da27ec1bc80750cf2161a03fca9f0e6a01fc02c87150e1604f440188650e1e14ec2078545041a0fd41fb813480ff16f440f80970e1e01fc25e856d09f216f402c870b1006219455d834d025a0d543128591031e06e426c85270a1e11e2096c8030b7a000404d819f0a26199c318409780b21c5403f81390a52206402c8715059e0ef402c87150b420e6c1ce85790d66300c2a8854910ad01fe3838abb0e1601fc3728093815204b203fc0dd006700cc03f819d0e3500ce03f871b0126025c48b870b00fe1c6c37d86e50a822aec334840f006617543d0403380fe1c6c57c8033094a13c402c87150e16130c2ec8adb05720b0c2c68099077e0bdc1ed82090e2d025e03f871b01262be401984a509e201643858097040e130c2ef83490a89081e049807f0a6a1c6a04bc07f0e3600cc25285bb1582176a049c70900fe1c6c01984a509e2016438a870b0e3e025c25787210b92024c29485530a960e9204bc7090e0e016438a807f0e3600cc25284f10e16121c0cd866d0c5a081c04b80a905ca1b940088c2b07ce010c4138ae703121a4406487ec841330ac1e3415d831e1aea09acbc30e2d01fe383807f00661c2402c87150e1612bc390815d059e04d20aec07f00b21c540ae85a109660ef4153835e82bb1a5c0ae84ce826b016438a82d505b6219c09a839b1092215c0d38350826b016438a82db10ce008438785ad097a1c2c5ea8b970ba20ddc2d386b30946025c312818f196a2eec38b40b5833e000405a410189ea0cba063c3910a8a0d0c5e7407f8e12016438a80330e1613d411387f105261c640a381250e3e09dc03f85670e12089c01984f5018e04042c340c78e12166401980590e2a0de406341018e121664080853f044e0a4c01984f50ac215d41688673097a016438a82550e1e14cc1738722820300cc38482270526051c3f881250e1613d402c87190e3e01fc13b87150b06157c39080930b32251c063c2550e1d024e1da87b280ff13d438585290a8e15342c1858910ae157c2b0855b06e20fcc3908677076a031a019c70900b21c543858033012606640ce871b0ada139401385690a5222dc38786b3012e18b411387f10a020a4c2c48583024a01fc10483ae8127016438a809302021c6c2b488b8820313ec049c70901261c7c1b381348127024c2d2859f00661c2438586650e361c1c0d782410d6612bc3908101090e2b6c05486e50cbe029a080c0590e2a11f41da83bd0bd20d7416b854b0202215c23586d48127024c38341358e36066c09a409380661c241b3871b0336016438a870b026a1c7c2578721012608e421143a5845a215a09ac0590e1614d44628af908de177c2c685bb06921aec2a2840b058602a4262861d05a2175c1bc84b502690d9e2b6866502bb14a4401871e8067063438480590e2a1c2c1b38721006615a438d8707119a0572019c03309d606a40c6870b05e21af438d8707033a08fc049815d8dca02a4502815c8067063438583c10e0e00443728a0510fe00cc134862e86cf1c2c25741d987320762197c2270e310aee11a85388183138c02181f50182210202cc0590e3e2ad462a80ad0e1619542de88650d2a33aa049c1af17d6024c11b81c080df17143bd405980b20d9c384405980b20a2c05882250dca2c4439084eb00de17ac2f78707074a) (ReplayFast.packedGroup 6 0x136c2598bd900d20ae448782e8811f02b43df80b10b5a00ac01b8011090e19443168a8d196100de05885ad005608940598033031a06640cd857b0022044c2d180690d5e00dc33d808e80d3186c5e886968073006c588804f015a02cc01980b105161c043c8849d090e087c3168adb031a1f9c3aa85ad0af6004436e898b078200e401b82810599019e588804e8063006c20e8a2d0bb62aec541894d0b720d2c018840b09820b1420e850111f20de41468b6305a100c620e8abb150625341548291051e05441b6401b8e96029c00d86f702c2238400d86f7017e00cc03480a702c20a2c0338517009e00c43ce8509093a172429086610ce21d6a05fc01b160500c624e88f90b9204e200dc0a7003601a43be8011078200c42d18241047e1b1401b83a90f3a0fac17380e915ce305c122821f01e20702018c0a70516019c28b804f0b5a006c0348beb01be099c018813b0d8a02fc4078bbf006504ee5f5803d166e091c0d38be9133e14240ef87e3093900c6034801b014e145c02785ad17d6037c1338b3700220f0401284a1101e0fac01988750061037e00883c1004a093c3518251034202dc05f86c50b1e12843ce40a7803601a425e8517009e1df41458067076a1f3c2de81010bb214b429d86c90242219413486f30a8a0fdc1fd859104c612b40cf401b80d2006c25b80270a2e013c27583a9027607143ad80df0f4a029c36241c580d2145c02785030fc104ee034801b036616a42a8869f0dee010c39c874a81bf145c02784eb00d2037c35e85030036009c1d484b70ae6029c362856d099a0c1c2a1874b1612267c0ef81ec814f029c03480270a2e013c27583a30b4e09043a540df835e1d2a00dc74b00d21e7416c81af0ab2140427280270db215b409d801b0a5228dc0e240a78516145c02780670c021f84034408f8da6230a034c0df0f96110c37b8069014e145c027874b048e08dc019877d011d091e2d6823f034e15f40a080f0846f1b1401b80510da6007c4618875046e195c3bf830b0045029e3a58517009e16b412080bf048d01a622186f70a2e013c3a584eb035e029c2778069007a197c34886c488871f2c22187cf0a2e013c1458067076a1df40548adb090d110e10a87ca8877154c5ac43278b7a27f210ac3270df60854193c2a908dd0c962f983b5163507560ea85bb0bb60fdc43f8325051e0a44111814d146a18ba0eac5bb118a176429e85db07f60c9c13182690322067e0cf81d50c8a198a21cc447009d108e21181070b7a1e241f687890e390fb61f680a90c490fb6134826b0002064413180f90cb621fc1f644238b7a1e2412e44118f1212bc0274403808a1b4a200c59f12290ff637e87a3179a0ff405780331716113420085a50b2e16741cd852488030ef415c8491121e047401486d310a50ff6145800d815e02c4006803287c303743a843cf87360f8c21883b8878f04740194117822e00ca1d2c54918050dde21d803286cf16dc527435d887200ca194c7b30a9a151c1944359887a22fa0dac1b505e9057654f80a90bb6177c2c585bb0a76057426d4357895a22621a8c0af06870824106433588d216c2199c21d15910ca61e983e306790b4e2e98433088a02cc3ee406780ce1d8a165c9710ed90aae1558a7b0f010b0e07881f0852f1cfc588874a850f0e641ec8b70845f03743aa41b78dde110c2198a1919c217aa0bbc1770065016606580590a6217b20c4c54b03c505f613b861a81830b4c368408b87c2139c060404f809e022c3f7817d0cb21f420bec04f01161fbc3ab817d0e0600440c483c105e21ea40db87e90ed62db415c82a6836f013c04587ef0f2a0f3a0c4c75702fa1c0c04587ef009e1e5442d8cc90fd105f60be876f01161fbc2fb804e82fb022c027875701ba1c0c4d18286826b2134019408b8eae022c0be87e9026a08bc271819d046a1b8a09ac135009e1c0c05887d10b26127c0db417d826a1c0c1038757011604d402781890b2605f20c4c33101d504d6045804f0eae1e5406e876f026a1fa442d87d1016600cc0be813f815a087a09ac08b0eae03743b7804f093e22ac3ca8135006602cc3e883e70066203c47e81ff0086234c350882715ce01d40c44135833a17b42f5854b1009022e09a87e9009e1d5c09f81af05860a2c06e84bb033a08d405780b100661f44426808b07de0e6447482970b3e172c2e685e116d2138416542978eae06bc14b83470d4a252445e408b811624841cd8296858704d43f487a909fe013c3ab876f09fa0b0c3e889c1057e02c4019890f0e0600a400886d307820b3643a83eb01d90b0e09a87e90f52013c3b7849f09fa06da09fc1350fd21ea4027822f0ede127c27e813f036e1f4209fc4ff0eae02c43f280110e0504d609f822f0f5204fc161804f093e04d2161c7d1045e1d5c3b780b10e060044173804f0f2a13e40598a7b006605f4113837916d631c44a3861d01220d2c557422f86621d5a09fc757025f1dac17883c100221042084c76b09ca009c36d88b70c29013e0278703045e04243ab812f027e1dbc143c84d040d04fe13b879501621f443d9871d0a9d04be0278703021208bc41c82070e061e5438e813e809f0424117875701ba013c143812f0fa20f4c42d83e30bea1ea463586a510ba0ee2143c0dd06b104be3ab804f07820094117812f0f520fa4021850917d2)) (q (ReplayFast.packedGroup 6 0x14bc20540c587be09ec06240f38d7603cc2e3825e86f7014c3b2435f86be0f1a1b9c051078d0d063d383790eaa0db43b68053083e18740ad88fd101e1c04244822302621e4435084050d0a1f3c1bc834111f21ff42078533152e0b9c3ec436d81ba0d4e0578700856b085c3e684b306bd03061d083a90569022e060808a868314043d384fb0fce13d41a0870100a61db407587548683010c39c875482f7123443741198fce04ec3b6817b0e0202bc0ce82350f220d04155809702320a6a1a0c791053a04661338118825727ec095862e82f708bc3b6413b82761e44257413b86a604ec06f828b033a0b1461182cd0d0e17b431e85f11492172c0bd8553002504ee14580530302037c1a9819d0276308c1f183d306ca167418b413b81be0a2c02981810bea0f8c1e9817b0e5e29841a0813a86cb29bc34643538f1212ba1a5c3bd077212441a54351859a159c2f8891d080e0d2e24783c68683172c2a5856682870f640a143138162006a122c439033e0c4a005c00b0566005400982b706a508e6122823900e50cae0ca81ed05010ca60dd859b0362069c1598272864b0024121432387c21bf2152c1750549064e1cc83d7033e10e40c9878e8237124408d431787c608241dc43118a52132a187cb6d0ec90c2e10483be80830c5c18880410711022629d808883b31a34424414383b218840a1828d94de0a32183c2cd0bd90bf61e881430519041e164810685d305cc039409580820e0c026809485b301cc078893a822b013c26b8280820f0ddc4e4405b820e016a02ac10700a900ce08a80328237046c01942d3887e00ca168c435006505a60b4803282d705ac019404d809a00ca088c11100650146028803282f305e4019417382e600ca0bac17500650b3622680328593113c01940fd81fa00ca07fc0ff00650b162f9849e855717cc4d142a98be6187a146c5f308f5094e2f98252850717cc2b8404f8c12013a140c60d009d09fe305804e84fb183c027427b88da013a13cc365009d09b6281804e84bb11d402742478ad6013a122c27f009d08e613e804e846f0a0402742258506013a10fc473009d085623b804e840f141402741ed84f6013a0f3c607009d077e302804e83ab180c02741c58c2e013a0ddc4eb009d06c62e8804e834f173c027419f8b56013a0cac5ad009d064e1ec8824831b172402741898a5e079a0b0c7bf0cf9054e1578694829b165c498413f8b8a146200ec54f0039040e11a81028277247466e413984ee0ca208ec501121d03261c782c8806b00d4064411389660e92074c5b31335037e225801a81a7006c3b140b58bda18442f5854b05a5029e2c3858306f214f43d3406980a6121c32686670169014e06980a710fe01a4058801b00a61fc4147829101be088c0a68791080a1ac4445825d06a2035c2c685c7195e1f62069c11302a600cc074811d01a609b402740d3814e02c400d844100a603541da837b04f2232406981e2823b03a403487910e3903a6029806901be029c058801b0226054c0198441029a21fc1368269009e03a43aa411391c209ac02980df0526088c053887f00d202c400d80af065600cc0278755088203a610b85ad0f4e1e44054862f06a21f64178818f03721d540d786bc81bf02c400d80d5064600ba053c81104ce2854111816100e221fc03480530162006c14580af0066029c0d8849d01be103c10b87a70a020de453f830308a604c430783dd0ab21a042c0834d085d037e24288f908a61e9c4b187cc80d30c9c0dd832701622a7c0ea80af100614ec2a2886480bf11ac027405380a606743c4871d00a702bc058805300be01a43c487e701be02a42de8a0510ca200c312834d0322098c1fd842d01f2197435340df80a6017c03487e7157602bc211803280d3014c02f82150f2208e2029c0af006602c400d80d50516013c20880a70882037c01780690b9a0d842a9805308760474247846081bf08543c8888a814f0c3c027405f8162006c06a85c9005d01762a8854903c500be02e80df01d2044c06f805d00be029c21b80e905220a4c111802f0a9e21fc3c485f307360fcc0578a6f006628141f6862f080a17140c686b1081219dc1b484c708a60f0420683ef01fe0f2419b402f80be03a429484fb0152317c148829304461ad4098811314fe00ba089c3b505f9017e0b08153064a00ca02ec0df01d214a4027811309f6317c0548adb06e6017c02e86b48227037c074854f082103a6411820681bf0e4c05fc0bf009d029e053803301be013c057839281bf029c01980af017f0f9437440bb88921ae2053c8230cc20622047c01b016200dc31940698b96152c411801b006e10fc58885f100cf0ed4027403981561aea01bc03700721d0409f801a807300dc00d803100ce089401c80b3006602c43a080a7090a120c0a88069032a02ec25e808e81771d442908c49116619c41bc85090e89029e01880370e82006c112840f0c36023e056848715b61d4201bc031007200da034c0ad145a120c44b868b11ea02ec5c48341183d00de3df801b0162019c2d6802b00220f0444b82ab0036019c0588037171100c600d8031007202c438084870f7e02b432887550176225c00840398062114c00d80b3006602c458880ad009e187401c8225011e121c344863b0e82087c3168adb005a063c0c987510cde14843328c490d8e) (ReplayFast.packedGroup 6 0x152c10f86d501fe03f439f83470d8201441af800900d6062a011c06f01a60264046801b0dd6027c1e08141004a1cfc011875d07ce010c573883d0da601cc34880350d81008e00d84a505ee0de465a8a8b0046068401481c682830f0437580d309f606340dd873f035e2334277875d06f20504366855904da161c2c08837043a14a42f481df0f1a2c744a48772828306bc0dd85a309720adc09f81410cbe01ca04fc5bf0dd501be058808d00361d64375873f0b7e0e3404e875d119a006c27d84a50b22171c0378759015a066c56d86bb0dfe106c04f40c982e605a4039409f8582293204ec4fb057e02b4064811d03362b6c49a86ff0c6e027a04cc19d00a60674046801b026a082c3808791093a1d5404e80990c3a09ba04ec7550022026404e87a707ce010c4138ae70da60ba204ec79105ce079a04cc0110c3a06543c881af0f7e066c0f0809d0136026433a83c50b6a114c027828104360894078814884170234018819c83cf187460b81e18f7e2b6c20a419d833a006a0e4c3b10b1106765de876c803f01444a4801e8323065401540c38b420e640614189894612940dd85a6830b093c5a0824c82e313ec00d414586b622ca046c08d04f205143e140f5846a03d20b0c18507c625fa0a2c08d047209e41d2410b8b7a097c2ee80ef0216103c08b40f5812e0a8205ac1bb034e09b413f408d816a02340a28053003603d45de870081eb051405a801b01ea1d540b087910d6e2bac12d416187c608240738a61027d03d605a83e3003611bc48b82b9081e0efa05ac01b033a03d403380b481eb03d4090c19d003503d607a80d30162006c0ab812a81eb006c0a280f5078200443aa815701a503d606980b101ea2ef409540f582e200440ab812101ea1e9a090c0ad0f2213ec1c68195057e1f9447a81af15b6058427d82bf0fca02b426184a30b161b3409085590b0608ac111831a82e3055c3aa41618dfe12fc1fc859082af14d427d8c5f015a231455a8adb05c505266048072828b006c0ce8144827f065409f40b5831a02d20a2c1350eda019c0db413f83560dba09acbbd003500e620c8038811b0634046412b8c661c02046c0670c21016616985ec803701641c7801a80b301643f3801b011a10943b4812982b62cec245857f052502363a8801b011a1da406e81e0811b1e242578751011a1da4068c279000b00140f6827901ba06540b887af0356213c127840104820cac21c80d0811b023402c86c2811b02343a880530dfa03d602183e90da6039a046c751011a1da406e86fd015e006a046c751032a006c02986fd01661f2c1f1808d00b21f9c3d180530dfa004400d8789179a10ac36582670f1a094405b820a811b01643f385a50b7a2afa00dc0590d86006a019c19504f2025c0f682a3105209ec140827d0b3e069c269878c803700cc09a801a80ef099c30940338ed2006c02c87e70f1200cc0ba86fd0b7a115c55d80a9153e1aec20481910cba04a2019c769003601643f387890b7a0f8437e80a90bb62aec2078421022e03bc54f826303221aea00dc78900ee12bc03b80530dfa006c10483e314c205dc019808d0ea206544bf87b4811b014c37e817703ce12643a88225046e223c039401b80b21f9c2de8077027e006a03bc769012e184c04687cb04121da404b875100ee1f12046c769012e04aa019c0f500a61bf40bb814904120f8c185849709262474229834f00661d444aa80530dfa017c5f9819504fe091c073403381ea014c37e8177029208241f1849708a6124c3a88955028a05dc02f823700e60134046897d0065052607a80590fce006c2de813f8ea2014c37e80590fce00441c685910bb602b420b842702a503d63b48097001e1da407a8750825701640ee87e680ef01341e34059829201dc3b48059044e04ac01b83a700a61bf42e987890a4623840a3816302a21fc40b08269033219443168a8d0136027441383c5027e0b0c29f8aae8293016403b8769121604ae03b876900a61bf43a8812b179a13d4466412b8ba601dc3b4813b0ea2065402c822700ce063402986fd0f120a4c0a387f104ce09a4135819904fe156428a85870b061e8c1ba837d063214bc0c485c70ac9016603b876900a61bf43c4812b00b2056c3a8801101560a4c11582230f7e1fec3fe862502a615940c885c504c6283c085848a805b00b408e40598ba601dc3b4813b031a019c02c412b80ee1da40958135806e0e9c034412b8ba601dc3b4813b031a019c1194077871e04d41b181c505161e243a8814901ba1bf419881990faa04ac22c837f00ed05263a88135038a0c8c06a83e50f960b3411a83d702ae0a6c0a3817902d605240398b45035602dc06d8029077a0ee418681c887cb02c419143d78ea204d41fe8362852b179c0fb8111009a0a52198c0d506622e2a09ac135071f02bc1914135826a1d42198c00d059a247c3d1429d83da06341c7832b000a0cc4103882d05390b0e3d18bcd128d078605786fc801300240f082c2866b10cc0c1833487a3025c30943c989ea157c26a43b58f36036a118c64302d605e41188646876705e403943a5830a299a1d1c23b04710dbe11b824e846717ac2f6835b0a960ddc5f941bf84f2060c01e8239054620a411981bf04f609f43ef836f10c60e4e0d38280871f07b40ca827e87130ecc16d886717c90e0e2f283dd0a7e)))) (q (q (ReplayFast.packedGroup 6 0xa200dc73f0052002400d8121046a008c4dc81a10bf5008e001800902e20004011874502b21d341cc805680470f9c011402980d601ec00180090052043a03dc0010012000c580835280d71ba4014c0af0003014400080d30006048400480290ba60b3409d82c50ddd00a60148001013e01aa014c001005201ae004813b0ed90006000800b855e0ab40e7800880030144001800900360a2c09084fb13da27ec00584a51372157c08281cf060a020437f866d072e00040d1400b813a002405c800313f627b40908231046a002c14a80de801702e40058051035e002400d80c3000613ec4fd89ed02420354145808100f6156433c85e50b120c7c1bc806b0f3a13a406540df835e006c294853700d610042f7400b8012006c0618003013a04840b885d3051601442e189fb13da002c2af890513de0c1404085370a56295c4e5869d02be23e2065c4e1046a06bc077400b813a0484065854b0aa614a405c84e10012030c001817113da27ec14581af00f6000c0908009010219e42ac85e507e6002a03dc07502be01ec3e283b48197027416680b9024217bc2cf82350f1a03b43e2406b8006002413387c50b8201aa05cc0510e96002400d80c30006027427d85d302420a2c06580df0b8627ec4f680810abe15740cd80b902be0f7433c86290bca03dc1ca83fe8173000c47c80b881bf002400d80c30006027416680510a5214dc29585ef16f616d42fc80a90ef1032e004801b0186000c04e84fb0ba60a2c090810d003e27ec4f680810abe15740cd80b906f229fc181858908b2037a05cc003001201443a280cb08b20da431380b881bf125406f410d813a0b3400d85d300a214a41a6852b0bde1a742da8c7c81df0a6c0b5818481db01340fb409d813a04d43aa40c38006002407780c301da037408640ef8186138407680dd005503b6061809d82420272061c0c301da1ba4166812102ea0f1c1b980ef092222f41de859d03b103be16683e704920d940fd40ed80a21d2a06fc00306f2006c180811d05da0af442140c38dd2000c0908009055603b2028c0b100a102760018009055608c2028c0b30186002400d8003074e037c0288759030216fc04e875d020a2332028c0c30006014400480ef0e02043e0c3810d805616cc08286f881df0374061c009074e0a5c004801b000604842e189fb13da1d040cd86e902ea184c13385af021e17f2042c5ed06ee0512035c075136900a629a801a800701ac001802901a6025c090801b0012050c63d4003800601460ab801a800704840148085001201ac06f876d05a6006c3ac873f016204ac0bb8011071a02b40e785c313f6045c1e384a5094e12a400180ef00a201342708265163a099c3da4085826a002401480970242050c08c4029801200a4035808501fa1f3a042c0c300d600a4400874a8053021401480db815e04aa014c10d0052030c09080da821b030c090842901b703740c181430ea9030e03580b301a50216004894f003501b6057818080d7002400d8ac700d604cc004813b0eda04341e980cf024217bc5378ce080d70504099801b01b6002409d873f001204ec3b683d307c605243ae801b0022241c07383b9123a13840d7806b00da02143d98a9501850526090884b19c104ce00d80db0265050e1b1869a8283002400d8141158e04ea0a0c13502661db41e9812b024202bc0db835106960e6c67041338012048408c836310020f4c52486bf0be103f62db80fc8237258417e83ca81330b2404c410f8012170c090826081fb231400d40db958e0022065c7550e96050c3a64087810e0f1a04fc89d001102360cf81b1043e0a02014c9170035007e0a7815f09020722004c135013e023408d809f011a032c3808121001208d43aa819503da1a8c309814702d605e40398b45027e06ac05b824101b61b74014801e81af02dc06b88788197002404f808d045d02960dd820304da0bd2046c121001202340e2818d019617b419c840f01fa02945d6845306562dfa04fc09f021e046e004836d0ea9043e04f8b0501fb048400481c50d36192c0bf8238813f027c3e780fd01ff02c438040fd8012027c11740ed846a0a9204fc0090242071414e81c5031a17ac2f683770d7d02661bb875a80df07140c6830680af0f6c59f816d01da20a402b886e8047010c271802301d9011e0b583b2806b03743a5402395ce20a40bd4013833e06340e2823b105208e4009401582ea071414f83a30549004e10a8280801304840048099011a006c01184fb02b60a4c1158223052200dc0c680bb006a09ac055819b002610dc2f7852918be0c6a009c01500261e5a01ac18d02b60a44149822b044608742a585ef081e09ac0fb8047021e09644fe86a08047002404c801b09f6008c0c6802f011d008e00d818d0ba6023401b82cd01762a5c2f785290a9600d415c84c3094612940dd8023035e2334366811b05c21244103835f0266252201ac8bd0ee6336c1de4023831a0b342f7854b0a5202ec00d88b3073629bc45e82b9098606241f3811b05c203fc1924009804602bc00d8009094a026403780d309f6063416685ef0a5208b46704009804602bc00d808d004600240dd80d5013201bc06984fb031a0b342f7852919c20e6c01a84e30e7e06bc3f583bc806b0fbc1dc4009811a008c03780d3013202bc1cc80d5031a174c16685ef19c2) (q (ReplayFast.packedGroup 6 0xe0a004c01b009e1384004807f0055002602780270011023664a894a804f233406640098036013c013800901a61b843208bfb0a0205cc172807f156a2a7c62a83cd0c7622541d582b9012a177a03fc00900c702c406940278012006c370807f009e029400484e3011a034c2708027035e05cc03182e509e6252c5fd8655016e02d412b822505b102d60c48b08814b006c00480d3006e2672046c4e1004e081c0da407f8012006c037c0d30162060200dc01b009d017e02f82d1092d013e03780a500fe032c03380eb0376068c04680b5050a202409b827b009e09b445984330936125c1c38309028903ae0d1809f0fa502d603381bb03460a0405a805f1165018e0fa806280ff01fc065c06f014a0164004839e81830164057863280b30d8c0d1805881470d8c0d240958a5207ba045cb2d0ea9018e0dd802708720bbc0608062810b09e411a80f5012a08e203dc9b30e9501be037800900f501be037808b00121d2c05981c5034606ec0db808481170024037808d0e961d54645808a811b06ec1038108811702cc02381dc80df01bc03fc009052d01ee01b873e80df01bc145807b02d614a404f80df0416023406a87410d8e02cc1f9808b00fe1d32045c459182a2ebc503808b0a020de453f82990402048c0b2408b87860bac2ae884280ff139c045807f0e8902364d9807b80121d2a037c00905fd002e0498754800f001c19240098016002202dc1a300f5002602d817b0292002417881bb0346009c0bf827304da01bc08c8171013e22ca037c05b037605ec013817f01d600240a482f102ae06a442481d904e6068c21b833701461b540ea85ec801300240bd805b037601bc1ed81a3011a112445980df02d502360508a7880e70b3454b406f886e2a5a02dc05b02f601bc065808d05e200241e983e3026617d408e807302d504760bf833b066e073c0cd408d801205ec1e98a9680e7027c06f836080df05ec02d81a302fe0b140b48a49036e0d8202dc17b001205640e2805b07c6060c037811280b70564046817b038a06ec0df81a30012009c111817f01d60054178816905e6016c1398385043215dc136823900e622cc12e8280811b056400483db073204740bd81c5037606fc0d1822302fe00540b4838500b615dc11c808d016a22ca0acc17b001205641e983e301960d8c0c18113092605bc4bf8b6682b305ec14581bf00120354111816b0a52037c0b687410e9a1d1422c85c306f214042fc89db0ac609d4244829902b205920b6c17f0346009c273887102da078c121416d80120f6c273816c83c71e940e7c1a90506083c0e1416d92da05b414641bf840605ea0d6c2cd02f905ee00580a4821306b40bd40a58eaa009c0bf8233100501be02f8431092d002e004814901990026005806f001101ee04f80df0ff1002603d800911961c0203dc053001201ec465876c801300240058027035e05fc08480a5036306c40df4009801601bc004419383460b342f7406f83460422004c00b00de002c029800900361db203dc01b0015006603d8018813b219c035406f80360602005c09d00161ba4101814900a602bc006806f0eb906160e281a481970f4c0e7819d019e061406f833c814303dc08c409d8dd2091c0a4820300a600343a2400b8492091c00581490376009c0bf80eb160e032c0d4809d10920ac40f182f109be064c19480a10b4d078e0bf81bb004e0904139400b8492091c0a481bb004e05fc0758b0703c606a40d8839b001610c402f89e3066d0926123824881272aec049424982921d140dd807f8a020de40b5807f0289091e0048754848305fc013816b0196147404e855683c7032c09a8118837f04640f180b900d500060df800084770e24000423386220002060c0c1000108b615a80008117022c00040bd817a000209cc3590001044e09c800080d3044c000405d80ba0002001c00300d10336066800080ff01fc000410982120002111cb570001087e125800084370a1c000413d827a00020e8c1d10001085e15d8000842b000c1b5420b8a9e0002101c665000106960d2800083f7000c29941ef8ade000200ec01d000107ae601800082fb05f400041e796e20002081c103000107860f7800083bf1b3c00041d983d600020e7c623000107260018320836f2d7400041b3854e00020d1c2770001067622a800083370be4000418d800618920c5c217000106261d48000830f09540004185836600020bfc4e5000105ee37a800082e71dac0004027804e00020b8c63f000105ae2b6800082d31ec400041578d7a00020a4c5690001051636c800082870edc00041418d26000209dc891000104d63388000826731ac000412f98720002090cbd900010476605800082332e5c000411790c60002087c92b00010436430800081fb2ca400040f793d20002076c78b000103ae45b800081c3152400040df8a8e0002065c4cd0001030e00182c681731544000409f8a9a000204ec2d5000101ee16d800080d7133c000405789a20002028c4b3000100a6167800080471424000401b800203ac097400b8362017c218839b01c10026000802709ca0c4444e4003897a0006001800b0001000e00480fd027500060288029000200d406940018052000c0048023000204142df4001804600a400d80030012000427085bf035e23341e0875d0e860562011c01b01ba) (ReplayFast.packedGroup 6 0x5659680090036006400580a309ea157c00a87a705ce2d9454084dd016e099c0d0824d0ea9005600c800b002a0214004801b05ba02bc3784019801600643738013004e2cb40128033816600d2013c009165a006c0108af30eaa0d8c19a8112804b016411740138146004c117401d801216dc2af8b5113de106454f842b0039004e0c18013001100660058025004e00643ec803b00b1009e01d8009051608543cc826707a100960058025004e2cb406d402780b20d0c59686e0804b009400580a3004e0d4c2db85db08522c0a013c0250016028c1a9800b0b6e176c207820c804b002c0518343002a1b82009c5b70025007609888148033002429e85b7079226b44f78983044208a409883f5080a03ea00ac5b7012e0024009c0771359002e00580dd001600740098033015e0642009c0090036004c49483408027006c00580dd003a06540f686a300260054004837909ea02443eb88cb0e0202a40cc81670c5a009405887d900321f3a012c009151603642c7401980121c04010839901d2035c36e8cd300320ebc207814f11f10056004837901ba06540f6801b004208d414d814702f2011c2458a7f027e06ac369840f08a616940778045079600641f840138016037400d801d03da1e9c02a823510ca0a6c20784ed02f2011c00c840280170074005803d0012061427a8015004a0de4048801b0fae02cc05581990c5a24d433f81d30026099c11c80f300ea1ff40a583ae802700241bc81c509ea004c3a682e7004e07ea01ec01d00160214019402d833e169a013c00906f213d41a287fd06661622009c1c50346067c00982810546114c5a1400b803a002c00d8025007a0024013802500361f5c06a8755001213d429e8c8b156e2a7c55d82990816018431c8683018600b201ec0090fae0de427a8341084a2adc54f8abb124e0a24245858b029615945708a908017021401e86e90012006c3eb800a807b002400d87d7004a00f43808213046a07cc0e687010b7a2a7c32c863104c6026c5d4403d8eaa002400d87d714be115c0588a9f157602a431881c902a62db4623401f80120de427a8a7f003e120a013c009046a05d43098239007a01340e084b103e1007600480270abe13d462c801d0082013c004855f060a0de454c8587012214fc29782290c6a15944e5812514fd0106145817d081e0104027c0dd0049010600484f50abe0de457b85870916117403e802b8cf200240fe81ff03790076004801d004e00ac02088c1074e02c42f184f28083006c05886f0805726cc00e4027803a00ac013822f0b6e14f44d3402b8012006c2af84f5004e015405381e91531009e01582ab0036009c118402b812a0072012c01b0e89007601580350012006c015879d09f201fc012802107e21bdc2af88c106f201943e3858702fa16cc10e840f023623e42d083a102aa0074020402b804a037403f80250012013c51c8a990a52064c01d85b3015e00aa027c0090abe13d462c801b0de202bc02781ac80ff002400d802501ba157c27a82ab18b20c14013823100aa029c54c8221045214f429f852f13961a7457b4027804e002202ac7a70de21dc40494025804a01fc3a580090036157c27a805501161d143a08379060a0202045c009003601cc5cd40558012068c10581ad017608d40ef810f03e60154258810281032a642c380910a7e14bc11489cb0aca052c53f407f810a00943a580090036064c2948a990e890096012874a80f30b9c0fd4025804a002400d802796020d02012c2ab01161d5400482350abe0c1427a8c5900360a2c2db87990a36115c133845d001e011c0fc80810a5214b40f981f70cee272c0eb81110b0e01fc03c82b916921d1200dc027106a009c06e80270132009400d839f0029006e00480430046072c10e82170abe13d462c83050b0e0dfc00d40998012061c013407b815e0162013c0250182009401380bf004a009c0578033838a068c183835b0bda06dc1bb8099016222a2013c033004e002408284f2806700cc01285b3005602bc05a80658012157c27a8c59009f00242af830509ea27b44fd83148083002410581a301321b1411f813d04a6076a019c07b004f009401380330012041401dc0af0df100ce166818a804f07440118029123e0f6421b844905660102012c027004a1c040578032804b0094013c027106900960128b0500650096004804f004a009c06781e1025e00ec42481e6809f009c027896b123d013e06783990272067413c82450872067c03282b304720e4a013c027045e009c0198425127e085a013c04f00662c140198425010a24fc0134085815e1ba2027c75506da00ce02782d7009e00cc38080a50dad00ce027808501722cb401940b9816a0216465809703ba002404b84f5051602142db855f0f3217e409880b90a520cb205cc02300ae00a43a540a58412062a027c04f01ba013c05280b919161d5205cc217009d029600480a5030e1f3a052c8cb042d013e02780ff009e322c05280b5804608d40e18b1303561f140238612814b013c04ac6590ea9013e02787cf0dee1df4049874b100614a401182350276045c58781f31626070c362821110ed01fe1de8597077a1dcc2d0859d073621240f5806901721fe2027c22d005206ca013c1e1004608d407e81c3021a2c4c15b81ab0b2a21da004c04f004e002200dc9fb13da))) (q (q (ReplayFast.packedGroup 6 0x41c00f88f505720482010c0010012005400f838d0166068c3ac84f50bde03dc294809f13920a641f9873f00421d741738bc306f22db4638845b01220e02010c00b0046010c0058001038e072c0d580c9010e08f200fc00b000216fa00ec015016602f200dc0b30029001e00a80b3002a000c000800b0032006c10581a30bde103c08382c900a2048409a82b900460eb447a82df07161d9400880070059006e00a80b30035006600087590eda006432a8014803300043b68019003a002400a80010026002c3ac84f5016602b454f8ab518aa05dc00783cd0816265417286510d5203c408f80c508ca119c3b2401d800200643b682cb0552002c00a80090b6e157c27a80b302ee265410e89ef067e161a00cc001002a19643b6400585ce001200bc0150f3e0e3466a4015800600040694003802e0024005800307a60f3c1f183bf0232044c03383b90b2e298402d85f502661ca40d18015032e094c4e881da802f002c00484f500060f3c1f18187003e005c21e801914361d5400880e705ce06ac16e814d034e065411d83ba8033002c0098009000608242078187003e008427a83a7153e25ac2ed8419085609142c581c90dce32d4173818f03c9005e004800b030e007c00183cf07c62074099820d077e0ee453087290dce0ae408c838b05ce0bec5e1819706e2114c22f4015802a002c000800307c60f4c2fa81330d82050c1e780a0802b00040058009002e000c1e783e30eda00643ac873f0b7e039c17381ab002a05340ca823707720eec200823a802f002c0008003079e0f8c18b8209061616941ce813302320ac40cb80e70e7d000e001801702b6238400b8003003a002c0008009030e056c149822b052207fc10581a30fae1ff400f837911f229fc181840f026215942f484050956156c16286b108c6131a00ec00b0012000c00e81870681005e00484f5001600240008019003a1db41d385bf05ce2db449c8c710572072445e81210105000e00583a7004a000c0138073059a062c005800909ea089c149816302a2007c3738379128e0b9c048853f002e0eba013c00900160094001822709ea00741d3818705261e9c0a8816306f2251c048853f075e005c17380110ea9000e0018025801600040048013003a00643b684f9035a01cc3b282e706f224e46388b6d0122009429f83490532122c0938482803b002c00484f5074e007449f8a9f156e2aec2078a97004a0cbc0c387d6804b00041d3875900321d94285867f0049007600e8003084a04a2012c00906f201e200fc00b0012012c3a24003874e000a00ec019074e0024000800b06f21d6427a8a9f156e2aec285867f03f60b9c2df40198002002c00481870eb9005e341863b01862254009c0d50015003600484f5044e14f4470828f024a2c32005c00100120034005808f00620c4c095871101a5003e00483570e25002e007800b001a014c095400f8012004c1d3800d00a60062005c017001e0034009800b00e202fa00cc6ed0201005e004800d002e1bb400983a70201005e00980710019004e000800b003a004c007806701d6082c18e401380120074009800b002e1bb427a8a9f0856006401086f1048a1be41738357007100660ce805d00310076006801d001e068c01740198052006200ec929002500660118056802700241d3800b035a003c00980a50042091400b86ed0de21be400482e710062194288834d0722151200bc0530019003e007870080270e9c001800d8002003405786ea801b0004375800b0026018c004800109ea1d641d38209031600843ae82450eca0b9c63880c7002e0034000893f0ed9005e004800109ea1d640d6815d0ed9004e0008c4d00021bac05780010dd6005c0008013001e0b340c5800d0eb9005e0048001002e1d741bc81ad0eda127437584f50eb2002c00c8195004a00742298a7f0906007c0a7815f0826108429684090aca02a432e856101f2161c0ff803f15c100960ca81a701c20024000806900a2027403580ed05720e64187401d8012002c08a859b0361005e00080290316008c02b835d0281002e000806d000206040318001002e06040298b2d001e0b340c5800d0015006e00080bd058a069200bc00100de00240008181035a003c00b80a50042002c02980010012157c27a8c590b6e17e422989ad074e006430c837b14aa0b9c2318c7109ba031c2568a87040a022200cc0010e7d005e000818100a6000400481ad001e157c1b3837b073216dc27a85f908ba114c39f85b30436008400583d506f202dc2c38cd30055004e00087590125003e00080530ed9002e00080530eb900160468a7a8003001406e800b0026001400c80010472003c0b0803280030024000818304f2006c01088c7054620a413d80c504fa005c2ac83e301c602dc00d801d00b202cc00487c716ca1e7200ec0090f4e2d943ec40198016001400988cb030609e40ee8235054608e40b08034800b004c00580d10016001409580af00160014007c0590ea90016005801304f2001404288cb0016025c0098279001e08d41338239009a07dc294810a802b002416e801c8027002c00c80150026002406e84f50abe060c00d8c590eaa0d8c3a282e714aa13dc5408c7109ba12b41338271054619ac10e812d0815004e0058015165a004a00ac01900160054095807b0012006c3d382dd0ea9) (ReplayFast.packedGroup 3 0x22007c4f50011001e1738008800b000c00a800b0012000400280ad006e001c3c88755031a0b5c0c781b90095001e00180090026002c00a800109ea0f0401b8177015a2c441938ab518aa2a7c3898355001e063c1738c91002e15841f48043009225a4072400580161b9c00580110eaa002c0018009002a000427a8b11033e00dc21c83df015a0c9c55a8c55153e054c00782e50796297c4c34001802a008400380190166002c00080150012068c3ac82d302ee007c011806701d617a406f89c907e6017c3e483e90d5600143ae40238012002c000801f02ee1cfc16e85150eb900860038019002a00040598021081e)) (q (ReplayFast.packedGroup 2 0xc00e40058036000400780050fe2089c1498125002a000c008800d0eaa06540058009000e11c41348018802304941138011004214f43aa400580360012006c0130019000e00180368017087c00540118022002a004c0090096002a010c013161a002200fc0130631005658880148033004c34740178ac2) (ReplayFast.packedGroup 1 0xd8001000e089c0018015000a019c0d1800f05a617a4294828f0526160c2c48125002e007a003c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479482 : (runProg 6 (evenMask 217) (s2479482,get4 s2479482 0) p2479482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h3 h26 h27 h28 h29 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h94 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2479482 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1139 7),(R u101 Z2304 101),Z3239⟩,⟨(R u7 Z344 7),Z1597,Z2450,Z3633⟩,⟨(R (R Z646 u69 69) u93 93),(R (R Z1843 u44 44) u164 164),(R u60 (R u56 Z2664 56) 60),Z3958⟩,⟨Z802,Z2050,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4087⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z1186 56),Z2343,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u65 Z427 65),(R Z1656 u94 94),Z2487,Z3745⟩,⟨(R u7 Z707 7),(R u37 Z1879 37),(R u101 Z2736 101),Z3979⟩,⟨Z917,(R u121 Z2106 121),(R u121 Z2942 121),Z4107⟩⟩,⟨⟨(R u84 Z186 84),(R u121 Z1277 121),Z2368,Z3382⟩,⟨Z523,Z1729,(R u18 Z2560 18),Z3868⟩,⟨(R u71 Z748 71),(R u37 Z1906 37),Z2770,(R Z4036 u27 27)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),Z2170,(R u57 Z3117 57),Z4129⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R u29 Z1471 29) u30 30) u157 157),Z2401,Z3471⟩,⟨Z581,Z1761,Z2641,Z3936⟩,⟨Z777,(R u37 (R u7 Z1962 7) 37),(R u56 Z2813 56),Z4069⟩,⟨(R (R Z1075 u69 69) u93 93),Z2258,Z3186,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1149 7),(R u101 Z2320 101),Z3258⟩,⟨(R u71 Z365 71),(R Z1605 u93 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u10 Z653 10),Z1855,(R u84 Z2689 84),Z3965⟩,⟨Z808,(R Z2061 u120 120),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4091⟩⟩,⟨⟨Z141,(R u56 Z1198 56),Z2348,Z3319⟩,⟨(R u26 (R u10 Z443 10) 26),(R u37 (R u1 Z1666 1) 37),(R u57 Z2497 57),Z3752⟩,⟨(R u7 Z719 7),(R u37 (R Z1888 u5 5) 37),Z2753,Z4004⟩,⟨(R u84 Z947 84),(R u10 Z2124 10),(R u121 Z3036 121),Z4113⟩⟩,⟨⟨Z284,Z1385,Z2372,Z3390⟩,⟨Z531,Z1749,(R Z2588 u122 122),(R Z3906 u27 27)⟩,⟨Z761,(R u37 Z1910 37),Z2786,(R Z4040 u27 27)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121),Z4133⟩⟩,⟨⟨(R u71 Z320 71),(R u29 Z1555 29),Z2409,Z3495⟩,⟨(R (R Z596 u74 74) u92 92),(R Z1787 u3 3),Z2645,(R Z3943 u27 27)⟩,⟨Z785,(R u101 (R u71 Z1988 71) 101),Z2843,Z4073⟩,⟨(R u18 Z1089 18),Z2267,(R Z3205 u122 122),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1167 71),Z2330,Z3262⟩,⟨(R u71 Z369 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2477,Z3665⟩,⟨Z693,Z1865,(R u37 Z2706 37),Z3969⟩,⟨(R u18 (R u1 Z817 1) 18),(R u57 Z2076 57),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4099⟩⟩,⟨⟨Z178,Z1210,Z2356,Z3325⟩,⟨(R u26 (R u10 Z456 10) 26),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3757⟩,⟨(R u7 Z725 7),(R u101 Z1892 101),Z2758,Z4008⟩,⟨Z954,Z2145,(R u121 Z3040 121),Z4117⟩⟩,⟨⟨Z290,(R Z1390 u92 92),Z2377,Z3425⟩,⟨Z541,Z1753,(R (R Z2593 u82 82) u122 122),Z3916⟩,⟨Z768,(R u101 Z1933 101),Z2798,(R Z4044 u27 27)⟩,⟨(R u29 Z1028 29),Z2220,(R u121 Z3143 121),Z4139⟩⟩,⟨⟨(R u71 Z332 71),Z1563,Z2418,Z3506⟩,⟨(R u29 Z602 29),Z1813,(R u60 Z2649 60),Z3948⟩,⟨Z794,Z2011,(R Z2856 u120 120),Z4079⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z2275 u124 124),(R (R Z3210 u94 94) u122 122),(R (R Z1123 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1174 71),Z2339,Z3300⟩,⟨(R u10 (R u1 Z389 1) 10),Z1652,Z2483,Z3701⟩,⟨(R Z702 u94 94),Z1869,(R u37 Z2719 37),Z3973⟩,⟨(R u26 (R u18 Z869 18) 26),(R u121 Z2093 121),(R u121 Z2938 121),Z4103⟩⟩,⟨⟨Z182,Z1222,Z2362,Z3352⟩,⟨Z497,Z1712,(R u121 Z2529 121),Z3823⟩,⟨(R u71 Z740 71),(R u101 Z1899 101),(R u56 Z2766 56),Z4012⟩,⟨(R u84 Z1002 84),(R (R Z2166 u74 74) u122 122),(R u57 Z3110 57),Z4121⟩⟩,⟨⟨(R Z297 u69 69),(R u29 Z1463 29),Z2388,Z3445⟩,⟨(R u10 Z548 10),Z1757,(R (R Z2616 u59 59) u179 179),Z3924⟩,⟨Z773,(R u101 Z1938 101),Z2806,Z4065⟩,⟨Z1053,Z2251,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4145⟩⟩,⟨⟨(R u7 Z340 7),Z1585,Z2430,Z3545⟩,⟨(R Z621 u5 5),Z1819,(R u60 Z2655 60),Z3952⟩,⟨Z798,(R u56 Z2028 56),(R u56 Z2869 56),Z4083⟩,⟨Z1129,(R u37 Z2284 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u7 Z1143 7),(R u101 Z2307 101),Z3245⟩,⟨(R u71 Z361 71),Z1598,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨(R (R Z649 u69 69) u93 93),(R (R Z1844 u44 44) u164 164),Z2676,Z3959⟩,⟨Z803,Z2055,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4088⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1191 56),Z2344,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u65 Z430 65),(R Z1657 u92 92),Z2488,Z3746⟩,⟨(R u7 Z710 7),(R u37 Z1880 37),(R u101 Z2740 101),(R Z4000 u27 27)⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u121 Z2109 121),(R u121 Z2943 121),Z4108⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1282 u90 90) u93 93),Z2369,Z3384⟩,⟨Z525,(R Z1734 u2 2),(R (R Z2562 u58 58) u178 178),Z3896⟩,⟨(R u71 Z749 71),(R u37 Z1907 37),Z2773,(R Z4037 u27 27)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 (R u29 Z3118 29) 57),Z4130⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),Z2404,Z3488⟩,⟨(R (R Z593 u74 74) u92 92),Z1763,Z2642,Z3938⟩,⟨Z778,(R u37 (R u7 Z1971 7) 37),(R u56 Z2815 56),Z4070⟩,⟨Z1076,Z2260,Z3187,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1158 71),(R u101 Z2322 101),Z3259⟩,⟨(R u71 Z366 71),Z1606,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u10 Z659 10),Z1856,(R (R Z2694 u120 120) u124 124),Z3966⟩,⟨Z809,Z2064,(R u57 Z2923 57),Z4092⟩⟩,⟨⟨Z159,(R u56 Z1202 56),Z2349,Z3321⟩,⟨(R u26 (R u10 Z446 10) 26),(R u37 (R u1 Z1672 1) 37),(R u57 Z2499 57),Z3753⟩,⟨(R u7 Z720 7),(R u101 Z1889 101),(R u56 Z2754 56),Z4005⟩,⟨(R u84 Z948 84),(R u10 Z2135 10),(R u121 Z3037 121),Z4114⟩⟩,⟨⟨Z285,Z1387,Z2373,Z3412⟩,⟨Z535,Z1750,(R (R Z2589 u82 82) u122 122),Z3910⟩,⟨Z762,(R u37 Z1911 37),Z2788,(R Z4041 u27 27)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),Z2217,(R u121 Z3136 121),Z4134⟩⟩,⟨⟨(R u71 Z321 71),(R u29 Z1556 29),Z2411,Z3500⟩,⟨(R Z597 u92 92),(R Z1788 u3 3),Z2646,Z3945⟩,⟨Z787,(R u101 (R u71 Z1997 71) 101),Z2847,Z4074⟩,⟨(R (R Z1100 u30 30) u150 150),(R Z2270 u124 124),(R (R Z3206 u94 94) u122 122),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1169 71),Z2332,Z3263⟩,⟨(R u71 Z370 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2478,Z3666⟩,⟨(R (R Z699 u74 74) u94 94),Z1866,(R u37 Z2710 37),Z3970⟩,⟨(R u18 (R u1 Z821 1) 18),(R u57 Z2080 57),(R u121 Z2935 121),Z4100⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1213 84),Z2358,Z3327⟩,⟨(R u26 (R u10 Z459 10) 26),(R u101 (R u65 Z1698 65) 101),(R u121 Z2519 121),Z3773⟩,⟨(R u71 Z733 71),(R u101 Z1895 101),Z2762,Z4009⟩,⟨Z958,Z2148,(R u121 Z3041 121),Z4118⟩⟩,⟨⟨Z293,(R Z1391 u92 92),Z2382,Z3427⟩,⟨Z545,Z1754,Z2594,Z3919⟩,⟨Z770,(R u101 Z1934 101),Z2799,(R Z4045 u27 27)⟩,⟨(R u29 Z1032 29),Z2221,Z3158,Z4140⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u29 Z1568 29),Z2420,Z3517⟩,⟨(R u29 Z605 29),Z1814,Z2650,Z3949⟩,⟨Z795,Z2022,(R Z2857 u120 120),Z4080⟩,⟨(R (R Z1124 u82 82) u94 94),Z2276,Z3211,(R (R Z1124 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1175 71),Z2340,Z3306⟩,⟨(R u10 (R u1 Z392 1) 10),(R (R Z1653 u92 92) u94 94),Z2484,Z3703⟩,⟨(R (R Z703 u74 74) u94 94),Z1870,(R Z2722 u181 181),Z3974⟩,⟨(R u26 (R u18 Z873 18) 26),(R u121 Z2096 121),(R u121 Z2939 121),Z4104⟩⟩,⟨⟨(R u84 Z183 84),(R u84 Z1225 84),Z2365,Z3353⟩,⟨(R (R Z514 u3 3) u27 27),Z1723,(R u121 Z2532 121),Z3825⟩,⟨(R u71 Z742 71),(R u101 Z1901 101),(R u56 Z2767 56),Z4015⟩,⟨(R u84 Z1003 84),(R (R Z2167 u74 74) u122 122),(R u57 Z3111 57),Z4122⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),Z2389,Z3446⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1758,(R (R Z2618 u59 59) u179 179),Z3926⟩,⟨Z774,(R u101 Z1939 101),(R u56 Z2807 56),Z4066⟩,⟨Z1056,Z2253,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4146⟩⟩,⟨⟨(R u7 Z341 7),Z1586,Z2432,Z3551⟩,⟨Z626,(R (R Z1839 u44 44) u164 164),(R u60 (R u56 Z2658 56) 60),Z3953⟩,⟨Z799,Z2029,(R u56 Z2871 56),Z4084⟩,⟨(R u7 Z1132 7),(R u37 Z2285 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1146 7),(R u101 Z2311 101),Z3246⟩,⟨(R u71 Z362 71),(R Z1600 u93 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨(R (R Z651 u69 69) u93 93),Z1846,(R u84 Z2677 84),Z3961⟩,⟨Z804,(R Z2058 u120 120),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4089⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1196,Z2345,Z3317⟩,⟨(R u65 Z431 65),(R (R Z1658 u92 92) u94 94),(R u57 Z2490 57),Z3747⟩,⟨(R u7 Z713 7),(R u37 Z1882 37),(R u101 Z2742 101),Z4002⟩,⟨(R u84 Z944 84),Z2112,(R u121 Z2944 121),Z4109⟩⟩,⟨⟨Z189,Z1381,Z2370,Z3385⟩,⟨Z526,(R Z1735 u2 2),Z2573,Z3898⟩,⟨(R u71 Z751 71),(R u37 Z1908 37),Z2778,(R Z4038 u27 27)⟩,⟨(R u84 (R Z1019 u82 82) 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 (R u29 Z3123 29) 57),Z4131⟩⟩,⟨⟨(R u7 Z316 7),(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2406,Z3489⟩,⟨(R Z594 u74 74),Z1765,Z2643,Z3939⟩,⟨Z779,(R u37 (R u7 Z1973 7) 37),Z2824,Z4071⟩,⟨(R u18 Z1077 18),Z2262,Z3192,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1163 71),Z2325,Z3260⟩,⟨(R u71 Z367 71),Z1614,Z2466,Z3661⟩,⟨(R u10 Z665 10),Z1858,Z2700,Z3967⟩,⟨Z811,(R u57 Z2067 57),(R u57 Z2924 57),Z4093⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R Z1203 u20 20),Z2351,Z3322⟩,⟨(R u26 (R u10 Z450 10) 26),(R u37 (R u1 Z1677 1) 37),(R u57 Z2503 57),Z3754⟩,⟨(R u7 Z722 7),(R u101 Z1890 101),(R u56 Z2755 56),Z4006⟩,⟨(R u84 Z950 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3038 121),Z4115⟩⟩,⟨⟨Z287,(R Z1388 u92 92),Z2374,Z3415⟩,⟨Z538,Z1751,(R (R Z2591 u82 82) u122 122),Z3913⟩,⟨Z764,(R u37 Z1913 37),Z2796,(R Z4042 u27 27)⟩,⟨Z1023,Z2218,(R u121 Z3137 121),Z4135⟩⟩,⟨⟨(R u71 Z330 71),(R u29 Z1557 29),Z2414,Z3501⟩,⟨(R (R Z598 u74 74) u92 92),(R Z1791 u3 3),Z2647,Z3946⟩,⟨Z790,(R u101 (R u71 Z1999 71) 101),Z2850,Z4077⟩,⟨Z1106,(R Z2272 u124 124),(R (R Z3207 u94 94) u122 122),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1171 71),Z2333,Z3293⟩,⟨Z386,Z1641,Z2480,Z3668⟩,⟨(R Z700 u74 74),Z1867,(R u37 Z2712 37),Z3971⟩,⟨(R u65 Z849 65),(R u57 Z2083 57),(R u121 Z2936 121),Z4101⟩⟩,⟨⟨Z180,(R u84 Z1219 84),Z2359,Z3328⟩,⟨(R u10 (R Z462 u2 2) 10),(R u101 (R u65 Z1703 65) 101),(R u121 Z2523 121),Z3813⟩,⟨(R u71 Z736 71),(R u101 Z1896 101),(R u56 Z2764 56),Z4010⟩,⟨Z961,Z2154,Z3105,Z4119⟩⟩,⟨⟨(R Z295 u69 69),(R Z1392 u92 92),Z2383,Z3430⟩,⟨Z546,Z1755,Z2606,Z3920⟩,⟨Z771,(R u101 Z1936 101),(R Z2802 u120 120),(R Z4048 u27 27)⟩,⟨(R Z1046 u5 5),Z2222,Z3166,Z4141⟩⟩,⟨⟨Z334,(R u29 Z1569 29),Z2424,Z3519⟩,⟨(R u29 Z609 29),Z1817,(R u60 (R u56 Z2652 56) 60),Z3950⟩,⟨Z796,(R u56 Z2023 56),(R u56 Z2862 56),Z4081⟩,⟨(R Z1125 u82 82),(R u37 Z2278 37),Z3226,(R Z1125 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1182,Z2341,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u10 (R u1 Z396 1) 10),(R (R Z1654 u92 92) u94 94),Z2485,Z3742⟩,⟨(R (R Z704 u74 74) u94 94),(R u37 Z1873 37),(R u101 Z2729 101),Z3975⟩,⟨(R u26 (R u18 Z882 18) 26),(R u121 Z2100 121),(R u121 Z2940 121),Z4105⟩⟩,⟨⟨(R u84 Z184 84),(R Z1232 u120 120),Z2366,Z3357⟩,⟨(R (R Z519 u3 3) u27 27),Z1724,Z2541,Z3854⟩,⟨(R u71 Z745 71),(R u101 (R Z1904 u69 69) 101),(R u56 Z2768 56),Z4016⟩,⟨(R u84 Z1006 84),(R (R Z2168 u74 74) u122 122),(R u57 (R u29 Z3112 29) 57),Z4123⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),Z2392,Z3449⟩,⟨Z577,Z1759,(R (R Z2619 u59 59) u179 179),Z3928⟩,⟨Z775,(R u101 Z1941 101),(R u56 Z2808 56),Z4067⟩,⟨Z1062,Z2254,(R (R (R Z3183 u30 30) u58 58) u190 190),Z4147⟩⟩,⟨⟨(R u7 Z342 7),Z1588,Z2435,Z3613⟩,⟨Z629,(R (R Z1840 u44 44) u164 164),(R u56 Z2659 56),Z3954⟩,⟨Z800,(R u56 Z2030 56),(R u56 Z2872 56),Z4085⟩,⟨(R u7 Z1135 7),(R u37 Z2291 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1148 7),(R u101 Z2317 101),Z3247⟩,⟨(R u71 Z363 71),(R Z1603 u93 93),(R (R Z2459 u64 64) u176 176),Z3644⟩,⟨Z652,Z1848,(R u84 Z2683 84),(R Z3963 u27 27)⟩,⟨Z806,(R Z2060 u120 120),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4090⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u56 Z1197 56),Z2346,Z3318⟩,⟨(R Z436 u74 74),Z1659,(R u57 Z2493 57),Z3749⟩,⟨(R u7 Z714 7),(R u37 Z1885 37),Z2748,Z4003⟩,⟨(R u84 Z945 84),Z2117,(R (R u121 Z2945 121) u122 122),Z4112⟩⟩,⟨⟨Z247,Z1384,Z2371,Z3386⟩,⟨Z529,(R Z1737 u2 2),Z2579,Z3902⟩,⟨Z758,(R u37 Z1909 37),Z2784,(R Z4039 u27 27)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 (R u29 Z3124 29) 57),Z4132⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1553,Z2408,Z3491⟩,⟨(R (R Z595 u74 74) u92 92),Z1773,Z2644,Z3941⟩,⟨Z780,(R u37 (R u7 Z1974 7) 37),Z2832,Z4072⟩,⟨(R u18 Z1083 18),Z2264,Z3198,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1165 71),Z2329,Z3261⟩,⟨(R u71 Z368 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2467,Z3663⟩,⟨(R (R Z676 u30 30) u142 142),Z1864,(R u37 Z2703 37),Z3968⟩,⟨(R u18 (R u1 Z814 1) 18),(R u57 Z2070 57),(R u57 Z2926 57),Z4094⟩⟩,⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),(R u84 Z1209 84),Z2354,Z3324⟩,⟨(R u26 (R u10 Z452 10) 26),(R u37 (R u1 Z1678 1) 37),Z2511,Z3756⟩,⟨(R u7 Z723 7),(R u101 Z1891 101),(R u56 Z2757 56),Z4007⟩,⟨(R u84 Z952 84),Z2144,(R u121 Z3039 121),Z4116⟩⟩,⟨⟨Z289,(R Z1389 u92 92),Z2375,Z3424⟩,⟨Z540,Z1752,(R (R Z2592 u82 82) u122 122),Z3914⟩,⟨Z765,(R u101 Z1932 101),Z2797,(R Z4043 u27 27)⟩,⟨(R u29 Z1025 29),Z2219,(R u121 Z3142 121),Z4138⟩⟩,⟨⟨(R u71 Z331 71),Z1562,Z2415,Z3505⟩,⟨Z599,Z1799,(R u56 Z2648 56),Z3947⟩,⟨Z791,(R u101 (R u71 Z2000 71) 101),(R Z2855 u120 120),Z4078⟩,⟨Z1118,(R Z2274 u124 124),(R (R Z3209 u94 94) u122 122),Z4167⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1172 71),Z2335,Z3294⟩,⟨Z387,Z1642,Z2482,Z3670⟩,⟨(R (R Z701 u74 74) u94 94),Z1868,(R u37 Z2716 37),Z3972⟩,⟨(R Z859 u82 82),Z2086,(R u121 Z2937 121),Z4102⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1220 84),Z2361,Z3351⟩,⟨Z493,(R u101 (R u65 Z1704 65) 101),(R u121 Z2525 121),Z3820⟩,⟨(R u71 Z739 71),(R u101 Z1898 101),(R u56 Z2765 56),Z4011⟩,⟨Z969,(R Z2164 u122 122),(R u57 Z3106 57),Z4120⟩⟩,⟨⟨(R Z296 u69 69),Z1393,Z2385,Z3443⟩,⟨(R u10 Z547 10),Z1756,(R (R Z2615 u59 59) u179 179),Z3922⟩,⟨Z772,(R u101 Z1937 101),(R Z2803 u120 120),(R Z4049 u27 27)⟩,⟨Z1050,Z2250,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4142⟩⟩,⟨⟨(R u7 Z339 7),Z1584,Z2427,Z3524⟩,⟨(R u29 Z618 29),Z1818,(R u56 Z2653 56),Z3951⟩,⟨Z797,(R u56 Z2025 56),(R u56 Z2863 56),Z4082⟩,⟨(R (R Z1128 u82 82) u94 94),(R u37 Z2281 37),Z3231,(R (R Z1128 u82 82) u94 94)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z1184,Z2342,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u65 Z424 65),(R (R Z1655 u92 92) u94 94),Z2486,Z3743⟩,⟨Z705,(R u37 Z1875 37),(R u101 Z2732 101),Z3978⟩,⟨(R (R u18 (R Z887 u2 2) 18) u20 20),(R u121 Z2102 121),(R u121 Z2941 121),Z4106⟩⟩,⟨⟨Z185,(R u121 Z1276 121),Z2367,Z3359⟩,⟨Z522,Z1726,(R u18 Z2548 18),Z3866⟩,⟨(R u71 Z746 71),Z1905,(R u56 Z2769 56),(R Z4035 u27 27)⟩,⟨(R u84 Z1015 84),(R (R Z2169 u74 74) u122 122),(R u57 Z3116 57),Z4128⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),Z2394,Z3469⟩,⟨Z579,Z1760,Z2639,Z3930⟩,⟨Z776,Z1958,(R u56 Z2811 56),Z4068⟩,⟨(R (R Z1073 u69 69) u93 93),Z2256,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4148⟩⟩,⟨⟨(R u7 Z343 7),Z1589,Z2444,Z3632⟩,⟨Z632,(R (R Z1842 u44 44) u164 164),(R u60 Z2661 60),Z3955⟩,⟨Z801,(R u56 Z2031 56),(R u56 Z2875 56),Z4086⟩,⟨(R u7 Z1137 7),(R Z2299 u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z1137 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479482 ok2479482)
